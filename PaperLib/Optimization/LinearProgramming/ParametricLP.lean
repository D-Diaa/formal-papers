/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Benders.Basic
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiparametric Linear Programming: Active-Set Sensitivity and Critical Regions

Reusable optimization infrastructure for unconstrained-variable inequality linear programs and
right-hand-side multiparametric linear programs (RHS mp-LP) over linearly ordered fields `K` and
`ℝ`:

1. **Unconstrained-variable inequality LP duality (`min {d ⬝ᵥ y | G *ᵥ y ≤ β}`)**: primal and
   dual feasibility and optimality (`IsFeasible`, `IsOptimal`, `IsDualFeasible`, `IsDualOptimal`),
   KKT pairs (`IsKKTPair`), gap identity, weak duality, complementary slackness, and unconditional
   strong duality from primal optimality or bounded feasibility via `Matrix.farkas_affine` and
   `Matrix.exists_mulVec_le_iff_not_exists_dual`.
2. **Right-hand-side multiparametric LPs and invertible active sets**: `RhsParametricLP`,
   active constraint submatrix `activeSubmatrix`, active-basis LICQ invertibility
   `HasInvertibleActiveSet`, explicit coordinate-free inverse `activeInv` via
   `LinearMap.toMatrix'`, affine policy matrix `policyMatrix`, offset `policyOffset`, and unique
   active-equality selection `policy`.
3. **Critical regions and the Basic Sensitivity Theorem**: polyhedral critical regions
   `criticalRegion`, half-space matrix representation via `Matrix.halfspacePolyhedron`,
   closedness, convexity, `TauCeti.IsConvexPolyhedron`, constant-multiplier sensitivity
   optimality, strict-multiplier uniqueness, topological interior persistence under strict
   inactive slack, global convexity of the optimal value function `valueFun` via
   `PaperLib.Optimization.convexOn_infimalValue`, and the `2 ^ Fintype.card m` active-set bound.
4. **Two-dimensional witnesses and sharpness counterexamples**: nondegenerate `Fin 2 → ℝ`
   joint-satisfiability witness together with boundary-infeasibility, multiplier-support, and
   non-LICQ non-uniqueness counterexamples.

## Main declarations

- `PaperLib.Optimization.ParametricLP.IsFeasible`,
  `PaperLib.Optimization.ParametricLP.IsOptimal`,
  `PaperLib.Optimization.ParametricLP.IsDualFeasible`,
  `PaperLib.Optimization.ParametricLP.IsDualOptimal`,
  `PaperLib.Optimization.ParametricLP.IsKKTPair`,
  `PaperLib.Optimization.ParametricLP.primalObj_add_dualObj_eq`,
  `PaperLib.Optimization.ParametricLP.weak_duality`,
  `PaperLib.Optimization.ParametricLP.complementary_slackness_iff`,
  `PaperLib.Optimization.ParametricLP.exists_isDualOptimal_of_isOptimal`,
  `PaperLib.Optimization.ParametricLP.exists_isOptimal_and_isDualOptimal_of_feasible`,
  `PaperLib.Optimization.ParametricLP.exists_isOptimal_and_isDualOptimal_of_bddBelow`.
- `PaperLib.Optimization.ParametricLP.RhsParametricLP`,
  `PaperLib.Optimization.ParametricLP.activeSubmatrix`,
  `PaperLib.Optimization.ParametricLP.HasInvertibleActiveSet`,
  `PaperLib.Optimization.ParametricLP.activeInv`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.effRhs`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.policyMatrix`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.policyOffset`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.policy`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.policy_eq_iff_activeSubmatrix_mulVec`.
- `PaperLib.Optimization.ParametricLP.RhsParametricLP.criticalRegion`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.criticalRegion_eq_halfspacePolyhedron`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.rhsConst_sub_policyOffset_active_eq_zero`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.policyMatrix_sub_rhsParam_active_eq_zero`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.mem_criticalRegion_iff_inactive`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.criticalRegionSet`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.ncard_criticalRegionSet_le`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.convex_criticalRegion`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.isClosed_criticalRegion`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.isConvexPolyhedron_criticalRegion`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.isOptimal_policy_of_mem_criticalRegion`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.isDualOptimal_const_of_mem_criticalRegion`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.eq_policy_of_isOptimal_of_pos`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.mem_interior_criticalRegion`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.feasibleParamSet`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.valueFun`,
  `PaperLib.Optimization.ParametricLP.RhsParametricLP.convexOn_valueFun`.
-/

public section

open scoped Matrix
open Set Topology

namespace PaperLib.Optimization.ParametricLP

/-! ### 1. Unconstrained-variable inequality LP duality -/

section InequalityLPDefs

variable {m n K : Type*} [Fintype n] [CommSemiring K] [PartialOrder K]

/-- Primal feasibility for an unconstrained-variable inequality LP `G *ᵥ y ≤ β`. -/
def IsFeasible (G : Matrix m n K) (β : m → K) (y : n → K) : Prop :=
  G *ᵥ y ≤ β

lemma isFeasible_def (G : Matrix m n K) (β : m → K) (y : n → K) :
    IsFeasible G β y = (G *ᵥ y ≤ β) := by rfl

@[simp, grind =]
lemma isFeasible_iff {G : Matrix m n K} {β : m → K} {y : n → K} :
    IsFeasible G β y ↔ G *ᵥ y ≤ β := Iff.rfl

/-- Coordinatewise inequality for a primal feasible vector. -/
theorem IsFeasible.le {G : Matrix m n K} {β : m → K} {y : n → K}
    (hy : IsFeasible G β y) (i : m) : (G *ᵥ y) i ≤ β i := hy i

/-- Primal optimality for `min {d ⬝ᵥ y | G *ᵥ y ≤ β}`. -/
def IsOptimal (G : Matrix m n K) (β : m → K) (d : n → K) (y : n → K) : Prop :=
  IsFeasible G β y ∧ ∀ y', IsFeasible G β y' → d ⬝ᵥ y ≤ d ⬝ᵥ y'

lemma isOptimal_def (G : Matrix m n K) (β : m → K) (d : n → K) (y : n → K) :
    IsOptimal G β d y =
      (IsFeasible G β y ∧ ∀ y', IsFeasible G β y' → d ⬝ᵥ y ≤ d ⬝ᵥ y') := by rfl

@[grind =]
lemma isOptimal_iff {G : Matrix m n K} {β : m → K} {d : n → K} {y : n → K} :
    IsOptimal G β d y ↔ IsFeasible G β y ∧ ∀ y', IsFeasible G β y' → d ⬝ᵥ y ≤ d ⬝ᵥ y' :=
  Iff.rfl

/-- A primal optimal vector is primal feasible. -/
theorem IsOptimal.isFeasible {G : Matrix m n K} {β : m → K} {d : n → K} {y : n → K}
    (hy : IsOptimal G β d y) : IsFeasible G β y := hy.1

/-- A primal optimal vector minimizes `d ⬝ᵥ y` over all primal feasible vectors. -/
theorem IsOptimal.le_dotProduct {G : Matrix m n K} {β : m → K} {d : n → K} {y : n → K}
    (hy : IsOptimal G β d y) {y' : n → K} (hy' : IsFeasible G β y') :
    d ⬝ᵥ y ≤ d ⬝ᵥ y' := hy.2 y' hy'

end InequalityLPDefs

section InequalityLPDualDefs

variable {m n K : Type*} [Fintype m] [CommRing K] [PartialOrder K]

/-- Dual feasibility for `min {d ⬝ᵥ y | G *ᵥ y ≤ β}`: `0 ≤ lam` and `Gᵀ *ᵥ lam = -d`. -/
def IsDualFeasible (G : Matrix m n K) (d : n → K) (lam : m → K) : Prop :=
  0 ≤ lam ∧ Gᵀ *ᵥ lam = -d

lemma isDualFeasible_def (G : Matrix m n K) (d : n → K) (lam : m → K) :
    IsDualFeasible G d lam = (0 ≤ lam ∧ Gᵀ *ᵥ lam = -d) := by rfl

@[simp, grind =]
lemma isDualFeasible_iff {G : Matrix m n K} {d : n → K} {lam : m → K} :
    IsDualFeasible G d lam ↔ 0 ≤ lam ∧ Gᵀ *ᵥ lam = -d := Iff.rfl

/-- Every coordinate of a dual feasible multiplier vector is nonnegative. -/
theorem IsDualFeasible.nonneg {G : Matrix m n K} {d : n → K} {lam : m → K}
    (h : IsDualFeasible G d lam) (i : m) : 0 ≤ lam i := h.1 i

/-- Dual equality constraint `Gᵀ *ᵥ lam = -d`. -/
theorem IsDualFeasible.transpose_mulVec_eq {G : Matrix m n K} {d : n → K} {lam : m → K}
    (h : IsDualFeasible G d lam) : Gᵀ *ᵥ lam = -d := h.2

/-- Dual optimality for `max {-(β ⬝ᵥ lam) | 0 ≤ lam, Gᵀ *ᵥ lam = -d}`. -/
def IsDualOptimal (G : Matrix m n K) (β : m → K) (d : n → K) (lam : m → K) : Prop :=
  IsDualFeasible G d lam ∧ ∀ lam', IsDualFeasible G d lam' → -(β ⬝ᵥ lam') ≤ -(β ⬝ᵥ lam)

lemma isDualOptimal_def (G : Matrix m n K) (β : m → K) (d : n → K) (lam : m → K) :
    IsDualOptimal G β d lam =
      (IsDualFeasible G d lam ∧
        ∀ lam', IsDualFeasible G d lam' → -(β ⬝ᵥ lam') ≤ -(β ⬝ᵥ lam)) := by rfl

@[grind =]
lemma isDualOptimal_iff {G : Matrix m n K} {β : m → K} {d : n → K} {lam : m → K} :
    IsDualOptimal G β d lam ↔
      IsDualFeasible G d lam ∧ ∀ lam', IsDualFeasible G d lam' → -(β ⬝ᵥ lam') ≤ -(β ⬝ᵥ lam) :=
  Iff.rfl

/-- A dual optimal multiplier is dual feasible. -/
theorem IsDualOptimal.isDualFeasible {G : Matrix m n K} {β : m → K} {d : n → K} {lam : m → K}
    (h : IsDualOptimal G β d lam) : IsDualFeasible G d lam := h.1

/-- A dual optimal multiplier maximizes `-(β ⬝ᵥ lam)` over dual feasible multipliers. -/
theorem IsDualOptimal.dotProduct_le {G : Matrix m n K} {β : m → K} {d : n → K} {lam : m → K}
    (h : IsDualOptimal G β d lam) {lam' : m → K} (h' : IsDualFeasible G d lam') :
    -(β ⬝ᵥ lam') ≤ -(β ⬝ᵥ lam) := h.2 lam' h'

/-- Karush–Kuhn–Tucker optimality pair `(y, lam)` for `min {d ⬝ᵥ y | G *ᵥ y ≤ β}`. -/
def IsKKTPair [Fintype n] (G : Matrix m n K) (β : m → K) (d : n → K)
    (y : n → K) (lam : m → K) : Prop :=
  IsFeasible G β y ∧ IsDualFeasible G d lam ∧ ∀ i, lam i * (β i - (G *ᵥ y) i) = 0

lemma isKKTPair_def [Fintype n] (G : Matrix m n K) (β : m → K) (d : n → K)
    (y : n → K) (lam : m → K) :
    IsKKTPair G β d y lam =
      (IsFeasible G β y ∧ IsDualFeasible G d lam ∧ ∀ i, lam i * (β i - (G *ᵥ y) i) = 0) :=
  by rfl

@[grind =]
lemma isKKTPair_iff [Fintype n] {G : Matrix m n K} {β : m → K} {d : n → K}
    {y : n → K} {lam : m → K} :
    IsKKTPair G β d y lam ↔
      IsFeasible G β y ∧ IsDualFeasible G d lam ∧ ∀ i, lam i * (β i - (G *ᵥ y) i) = 0 :=
  Iff.rfl

end InequalityLPDualDefs

section InequalityLPDuality

variable {m n K : Type*} [Fintype m] [Fintype n] [CommRing K]

/-- Exact duality gap identity when `Gᵀ *ᵥ lam = -d`:
`d ⬝ᵥ y + β ⬝ᵥ lam = lam ⬝ᵥ (β - G *ᵥ y)`. -/
theorem primalObj_add_dualObj_eq (G : Matrix m n K) (β : m → K) {d : n → K}
    (y : n → K) {lam : m → K} (hEq : Gᵀ *ᵥ lam = -d) :
    d ⬝ᵥ y + β ⬝ᵥ lam = lam ⬝ᵥ (β - G *ᵥ y) := by
  have hneg : d = -(Gᵀ *ᵥ lam) := by rw [hEq, neg_neg]
  have hpair : (Gᵀ *ᵥ lam) ⬝ᵥ y = lam ⬝ᵥ (G *ᵥ y) := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [hneg, neg_dotProduct, hpair, dotProduct_sub, dotProduct_comm β lam]
  ring

variable [PartialOrder K] [IsOrderedRing K]

/-- **Weak LP duality** for unconstrained-variable inequality LPs:
for primal feasible `y` and dual feasible `lam`, `-(β ⬝ᵥ lam) ≤ d ⬝ᵥ y`. -/
theorem weak_duality {G : Matrix m n K} {β : m → K} {d : n → K} {y : n → K} {lam : m → K}
    (hy : IsFeasible G β y) (hlam : IsDualFeasible G d lam) :
    -(β ⬝ᵥ lam) ≤ d ⬝ᵥ y := by
  have hnonneg : 0 ≤ lam ⬝ᵥ (β - G *ᵥ y) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam.nonneg i) (sub_nonneg.mpr (hy.le i))
  rw [← primalObj_add_dualObj_eq G β y hlam.transpose_mulVec_eq] at hnonneg
  exact neg_le_iff_add_nonneg.mpr hnonneg

/-- **Complementary slackness characterization**: for primal feasible `y` and dual feasible `lam`,
zero duality gap `d ⬝ᵥ y + β ⬝ᵥ lam = 0` holds iff `lam i * (β i - (G *ᵥ y) i) = 0` for all
`i`. -/
theorem complementary_slackness_iff {G : Matrix m n K} {β : m → K} {d : n → K}
    {y : n → K} {lam : m → K} (hy : IsFeasible G β y) (hlam : IsDualFeasible G d lam) :
    d ⬝ᵥ y + β ⬝ᵥ lam = 0 ↔ ∀ i, lam i * (β i - (G *ᵥ y) i) = 0 := by
  rw [primalObj_add_dualObj_eq G β y hlam.transpose_mulVec_eq, dotProduct]
  simp_rw [Pi.sub_apply]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hlam.nonneg i) (sub_nonneg.mpr (hy.le i))]
  simp

/-- A KKT pair `(y, lam)` certifies primal optimality of `y`. -/
theorem IsKKTPair.isOptimal {G : Matrix m n K} {β : m → K} {d : n → K}
    {y : n → K} {lam : m → K} (hkkt : IsKKTPair G β d y lam) : IsOptimal G β d y := by
  have hgap : d ⬝ᵥ y = -(β ⬝ᵥ lam) :=
    eq_neg_of_add_eq_zero_left ((complementary_slackness_iff hkkt.1 hkkt.2.1).mpr hkkt.2.2)
  exact ⟨hkkt.1, fun y' hy' ↦ hgap.trans_le (weak_duality hy' hkkt.2.1)⟩

/-- A KKT pair `(y, lam)` certifies dual optimality of `lam`. -/
theorem IsKKTPair.isDualOptimal {G : Matrix m n K} {β : m → K} {d : n → K}
    {y : n → K} {lam : m → K} (hkkt : IsKKTPair G β d y lam) : IsDualOptimal G β d lam := by
  have hgap : d ⬝ᵥ y = -(β ⬝ᵥ lam) :=
    eq_neg_of_add_eq_zero_left ((complementary_slackness_iff hkkt.1 hkkt.2.1).mpr hkkt.2.2)
  exact ⟨hkkt.2.1, fun lam' hlam' ↦ (weak_duality hkkt.1 hlam').trans_eq hgap⟩

end InequalityLPDuality

section InequalityLPStrongDuality

variable {m n K : Type*} [Fintype m] [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Strong duality from primal optimality** for `min {d ⬝ᵥ y | G *ᵥ y ≤ β}` over any
linearly ordered field `K`: every primal optimal `y` admits a dual optimal multiplier `lam`
forming a KKT pair with zero duality gap `d ⬝ᵥ y + β ⬝ᵥ lam = 0`. -/
theorem exists_isDualOptimal_of_isOptimal {G : Matrix m n K} {β : m → K} {d y : n → K}
    (hy : IsOptimal G β d y) :
    ∃ lam : m → K, IsDualOptimal G β d lam ∧ IsKKTPair G β d y lam ∧
      d ⬝ᵥ y + β ⬝ᵥ lam = 0 := by
  have hbound : ∀ y' : n → K, G *ᵥ y' ≤ β → (-d) ⬝ᵥ y' ≤ (-d) ⬝ᵥ y := fun y' hy' ↦ by
    rw [neg_dotProduct, neg_dotProduct]
    exact neg_le_neg (hy.le_dotProduct hy')
  obtain ⟨lam, hlam0, hGlam, hlamβ⟩ :=
    (G.farkas_affine ⟨y, hy.isFeasible⟩ (-d) ((-d) ⬝ᵥ y)).mp hbound
  have hdual : IsDualFeasible G d lam := ⟨hlam0, hGlam⟩
  have hgap : d ⬝ᵥ y + β ⬝ᵥ lam = 0 := by
    have hweak := weak_duality hy.isFeasible hdual
    have hupper : β ⬝ᵥ lam ≤ -(d ⬝ᵥ y) := by
      rwa [dotProduct_comm, neg_dotProduct] at hlamβ
    linarith
  have hkkt : IsKKTPair G β d y lam :=
    ⟨hy.isFeasible, hdual, (complementary_slackness_iff hy.isFeasible hdual).mp hgap⟩
  exact ⟨lam, hkkt.isDualOptimal, hkkt, hgap⟩

/-- A primal–dual pair `(y, lam)` is simultaneously optimal with zero gap iff it is a KKT pair. -/
theorem isKKTPair_iff_isOptimal_and_isDualOptimal_zero_gap {G : Matrix m n K} {β : m → K}
    {d : n → K} {y : n → K} {lam : m → K} :
    IsKKTPair G β d y lam ↔ IsOptimal G β d y ∧ IsDualOptimal G β d lam ∧ d ⬝ᵥ y + β ⬝ᵥ lam = 0 :=
  ⟨fun h ↦ ⟨h.isOptimal, h.isDualOptimal,
      (complementary_slackness_iff h.1 h.2.1).mpr h.2.2⟩,
   fun ⟨hy, hlam, hgap⟩ ↦ ⟨hy.1, hlam.1,
      (complementary_slackness_iff hy.1 hlam.1).mp hgap⟩⟩

/-- **Unconditional strong duality from joint feasibility** for unconstrained-variable inequality
LPs over any linearly ordered field `K`. -/
theorem exists_isOptimal_and_isDualOptimal_of_feasible {G : Matrix m n K} {β : m → K} {d : n → K}
    (hP : ∃ y, IsFeasible G β y) (hD : ∃ lam, IsDualFeasible G d lam) :
    ∃ (y : n → K) (lam : m → K), IsOptimal G β d y ∧ IsDualOptimal G β d lam ∧
      IsKKTPair G β d y lam ∧ d ⬝ᵥ y + β ⬝ᵥ lam = 0 := by
  classical
  let D : Matrix ((m ⊕ m) ⊕ (n ⊕ n) ⊕ Unit) (n ⊕ m) K := Matrix.of fun r col ↦
    match r, col with
    | .inl (.inl i), .inl j => G i j
    | .inl (.inl _), .inr _ => 0
    | .inl (.inr _), .inl _ => 0
    | .inl (.inr i), .inr i' => if i = i' then (-1 : K) else 0
    | .inr (.inl (.inl _)), .inl _ => 0
    | .inr (.inl (.inl j)), .inr i => G i j
    | .inr (.inl (.inr _)), .inl _ => 0
    | .inr (.inl (.inr j)), .inr i => -G i j
    | .inr (.inr ()), .inl j => d j
    | .inr (.inr ()), .inr i => β i
  let rhs : (m ⊕ m) ⊕ (n ⊕ n) ⊕ Unit → K :=
    Sum.elim (Sum.elim β 0) (Sum.elim (Sum.elim (-d) d) 0)
  have hsol : ∃ z : n ⊕ m → K, D *ᵥ z ≤ rhs := by
    rw [D.exists_mulVec_le_iff_not_exists_dual rhs]
    rintro ⟨w, hw0, hDw, hwrhs⟩
    let u : m → K := fun i ↦ w (.inl (.inl i))
    let s : m → K := fun i ↦ w (.inl (.inr i))
    let v : n → K := fun j ↦ w (.inr (.inl (.inl j))) - w (.inr (.inl (.inr j)))
    let t : K := w (.inr (.inr ()))
    have hGu_eq : ∀ j : n, (Gᵀ *ᵥ u) j + t * d j = 0 := fun j ↦ by
      have hj := congrFun hDw (.inl j)
      simp only [D, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero] at hj
      have hGu : (Gᵀ *ᵥ u) j = ∑ i : m, G i j * w (.inl (.inl i)) := rfl
      have htd : t * d j = d j * w (.inr (.inr ())) := mul_comm _ _
      linarith
    have hGv_eq : ∀ i : m, (G *ᵥ v) i + t * β i = s i := fun i ↦ by
      have hi := congrFun hDw (.inr i)
      simp only [D, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, Pi.zero_apply, zero_mul, ite_mul, neg_mul,
        one_mul, Finset.sum_const_zero, zero_add, Finset.sum_neg_distrib] at hi
      have hs : (∑ x : m, if x = i then -w (.inl (.inr x)) else 0) = -s i := by
        rw [Finset.sum_eq_single i]
        · simp [s]
        · intro k _ hki; simp [hki]
        · intro hi'; exact False.elim (hi' (Finset.mem_univ i))
      have hGv : (G *ᵥ v) i = (∑ j : n, G i j * w (.inr (.inl (.inl j)))) -
          ∑ j : n, G i j * w (.inr (.inl (.inr j))) := by
        simp [v, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      have htβ : t * β i = β i * w (.inr (.inr ())) := mul_comm _ _
      linarith
    have hwrhs_eq : w ⬝ᵥ rhs = u ⬝ᵥ β - v ⬝ᵥ d := by
      simp only [rhs, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        Pi.neg_apply, mul_zero, mul_neg, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib]
      have huβ : (∑ i : m, w (.inl (.inl i)) * β i) = u ⬝ᵥ β := rfl
      have hvd : v ⬝ᵥ d = (∑ j : n, w (.inr (.inl (.inl j))) * d j) -
          ∑ j : n, w (.inr (.inl (.inr j))) * d j := by
        simp [v, dotProduct, sub_mul, Finset.sum_sub_distrib]
      rw [huβ]
      change u ⬝ᵥ β + (-∑ x, w (Sum.inr (Sum.inl (Sum.inl x))) * d x +
          ∑ a₂, w (Sum.inr (Sum.inl (Sum.inr a₂))) * d a₂) = u ⬝ᵥ β - v ⬝ᵥ d
      rw [hvd]
      ring
    rw [hwrhs_eq] at hwrhs
    have ht_nonneg : 0 ≤ t := hw0 (.inr (.inr ()))
    rcases lt_or_eq_of_le ht_nonneg with ht_pos | ht0
    · have ht_inv : 0 ≤ t⁻¹ := inv_nonneg.mpr ht_pos.le
      have hy' : IsFeasible G β (t⁻¹ • (-v)) := fun i ↦ by
        rw [Matrix.mulVec_smul, Matrix.mulVec_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        have hsi : 0 ≤ s i := hw0 (.inl (.inr i))
        have hi : -(G *ᵥ v) i ≤ t * β i := by linarith [hGv_eq i]
        calc t⁻¹ * -(G *ᵥ v) i ≤ t⁻¹ * (t * β i) := mul_le_mul_of_nonneg_left hi ht_inv
          _ = β i := inv_mul_cancel_left₀ ht_pos.ne' (β i)
      have hlam' : IsDualFeasible G d (t⁻¹ • u) :=
        ⟨fun i ↦ mul_nonneg ht_inv (hw0 (.inl (.inl i))), funext fun j ↦ by
          rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
          have hj : (Gᵀ *ᵥ u) j = -(t * d j) := eq_neg_of_add_eq_zero_left (hGu_eq j)
          rw [hj, mul_neg, inv_mul_cancel_left₀ ht_pos.ne']⟩
      have hweak := weak_duality hy' hlam'
      rw [dotProduct_smul, dotProduct_smul, dotProduct_neg, smul_eq_mul, smul_eq_mul] at hweak
      have hmul := mul_le_mul_of_nonneg_left hweak ht_pos.le
      simp only [mul_neg, mul_inv_cancel_left₀ ht_pos.ne'] at hmul
      rw [dotProduct_comm β u, dotProduct_comm d v] at hmul
      linarith
    · obtain ⟨y₀, hy₀⟩ := hP
      obtain ⟨lam₀, hlam₀⟩ := hD
      have huβ_nonneg : 0 ≤ u ⬝ᵥ β := by
        have h1 : (G *ᵥ y₀) ⬝ᵥ u ≤ β ⬝ᵥ u :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hy₀.le i) (hw0 (.inl (.inl i)))
        have h2 : (G *ᵥ y₀) ⬝ᵥ u = 0 := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          have hGu0 : Gᵀ *ᵥ u = 0 := funext fun j ↦ by
            have := hGu_eq j; rwa [← ht0, zero_mul, add_zero] at this
          rw [hGu0, zero_dotProduct]
        rw [dotProduct_comm β u, h2] at h1
        exact h1
      have hvd_nonpos : v ⬝ᵥ d ≤ 0 := by
        have h1 : v ⬝ᵥ (Gᵀ *ᵥ lam₀) = (G *ᵥ v) ⬝ᵥ lam₀ := by
          rw [dotProduct_comm v (Gᵀ *ᵥ lam₀), Matrix.mulVec_transpose,
            ← Matrix.dotProduct_mulVec, dotProduct_comm]
        have h2 : v ⬝ᵥ (-d) = v ⬝ᵥ (Gᵀ *ᵥ lam₀) := by rw [hlam₀.transpose_mulVec_eq]
        have hGv0 : ∀ i : m, (G *ᵥ v) i = s i := fun i ↦ by
          have := hGv_eq i; rwa [← ht0, zero_mul, add_zero] at this
        have h3 : 0 ≤ (G *ᵥ v) ⬝ᵥ lam₀ := Finset.sum_nonneg fun i _ ↦
          mul_nonneg (hGv0 i ▸ hw0 (.inl (.inr i))) (hlam₀.nonneg i)
        rw [dotProduct_neg] at h2
        linarith
      linarith
  obtain ⟨z, hz⟩ := hsol
  let y : n → K := fun j ↦ z (.inl j)
  let lam : m → K := fun i ↦ z (.inr i)
  have hy : IsFeasible G β y := fun i ↦ by
    simpa [D, rhs, y, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hz (.inl (.inl i))
  have hlam0 : 0 ≤ lam := fun i ↦ by
    have h := hz (.inl (.inr i))
    simp only [D, rhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, neg_mul, one_mul,
      ite_mul, Finset.sum_const_zero, zero_add] at h
    have hsum : (∑ x : m, if i = x then -z (.inr x) else 0) = -lam i := by
      rw [Finset.sum_eq_single i]
      · simp [lam]
      · intro k _ hik; simp [Ne.symm hik]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    change 0 ≤ lam i
    linarith
  have hGlam : Gᵀ *ᵥ lam = -d := funext fun j ↦ le_antisymm
    (by simpa [D, rhs, lam, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Fintype.sum_sum_type] using hz (.inr (.inl (.inl j))))
    (by
      have h := hz (.inr (.inl (.inr j)))
      simp only [D, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fintype.sum_sum_type, zero_mul, neg_mul, Finset.sum_const_zero,
        zero_add, Sum.elim_inr, Sum.elim_inl, Finset.sum_neg_distrib] at h
      have hG : (Gᵀ *ᵥ lam) j = ∑ i : m, G i j * z (.inr i) := rfl
      change (-d) j ≤ (Gᵀ *ᵥ lam) j
      rw [Pi.neg_apply]
      linarith)
  have hdual : IsDualFeasible G d lam := ⟨hlam0, hGlam⟩
  have hle : d ⬝ᵥ y + β ⬝ᵥ lam ≤ 0 := by
    simpa [D, rhs, y, lam, dotProduct, Matrix.mulVec, Fintype.sum_sum_type] using
      hz (.inr (.inr ()))
  have hweak := weak_duality hy hdual
  have hgap : d ⬝ᵥ y + β ⬝ᵥ lam = 0 := by linarith
  have hkkt : IsKKTPair G β d y lam :=
    ⟨hy, hdual, (complementary_slackness_iff hy hdual).mp hgap⟩
  exact ⟨y, lam, hkkt.isOptimal, hkkt.isDualOptimal, hkkt, hgap⟩

/-- **Unconditional strong duality from primal feasibility and boundedness below** for
unconstrained-variable inequality LPs over any linearly ordered field `K`. -/
theorem exists_isOptimal_and_isDualOptimal_of_bddBelow {G : Matrix m n K} {β : m → K}
    {d : n → K} (hfeas : ∃ y, IsFeasible G β y)
    (hbdd : BddBelow ((d ⬝ᵥ ·) '' {y | IsFeasible G β y})) :
    ∃ (y : n → K) (lam : m → K), IsOptimal G β d y ∧ IsDualOptimal G β d lam ∧
      IsKKTPair G β d y lam ∧ d ⬝ᵥ y + β ⬝ᵥ lam = 0 := by
  obtain ⟨δ, hδ⟩ := hbdd
  have hbound : ∀ y : n → K, G *ᵥ y ≤ β → (-d) ⬝ᵥ y ≤ -δ := fun y hy ↦ by
    rw [neg_dotProduct]
    exact neg_le_neg (hδ ⟨y, hy, rfl⟩)
  obtain ⟨lam₀, hlam0, hGlam0, -⟩ := (G.farkas_affine hfeas (-d) (-δ)).mp hbound
  exact exists_isOptimal_and_isDualOptimal_of_feasible hfeas ⟨lam₀, hlam0, hGlam0⟩

end InequalityLPStrongDuality

/-! ### 2. Right-hand-side multiparametric LPs and invertible active sets -/

/-- A right-hand-side multiparametric linear program
`min {cost ⬝ᵥ y | constraintMat *ᵥ y ≤ rhsConst + rhsParam *ᵥ θ}` with parameter vector
`θ : q → K` and unconstrained-sign continuous variables `y : n → K`. -/
@[ext]
structure RhsParametricLP (m n q K : Type*) where
  /-- Constraint coefficient matrix `G : Matrix m n K`. -/
  constraintMat : Matrix m n K
  /-- Nominal right-hand-side constant vector `r : m → K`. -/
  rhsConst : m → K
  /-- Parameter perturbation matrix `R : Matrix m q K`. -/
  rhsParam : Matrix m q K
  /-- Objective cost vector `d : n → K`. -/
  cost : n → K

section ActiveSubmatrix

variable {m n K : Type*}

/-- Row restriction of `G : Matrix m n K` to an active constraint subset `act : Finset m`. -/
def activeSubmatrix (G : Matrix m n K) (act : Finset m) : Matrix act n K :=
  G.submatrix Subtype.val id

lemma activeSubmatrix_def (G : Matrix m n K) (act : Finset m) :
    activeSubmatrix G act = G.submatrix Subtype.val id := by rfl

@[simp, grind =]
lemma activeSubmatrix_apply (G : Matrix m n K) (act : Finset m) (i : act) (j : n) :
    activeSubmatrix G act i j = G i.1 j := by rfl

/-- Invertibility (active-basis LICQ) of the active constraint submatrix `activeSubmatrix G act`:
its linear map `y ↦ activeSubmatrix G act *ᵥ y` is bijective from `n → K` to `act → K`. -/
def HasInvertibleActiveSet [Fintype n] [CommSemiring K] (G : Matrix m n K) (act : Finset m) :
    Prop :=
  Function.Bijective (activeSubmatrix G act).mulVecLin

lemma hasInvertibleActiveSet_def [Fintype n] [CommSemiring K]
    (G : Matrix m n K) (act : Finset m) :
    HasInvertibleActiveSet G act = Function.Bijective (activeSubmatrix G act).mulVecLin := by rfl

@[simp, grind =]
lemma hasInvertibleActiveSet_iff [Fintype n] [CommSemiring K]
    {G : Matrix m n K} {act : Finset m} :
    HasInvertibleActiveSet G act ↔ Function.Bijective (activeSubmatrix G act).mulVecLin :=
  Iff.rfl

/-- Inverse matrix `G_A⁻¹ : Matrix n act K` associated with an invertible active set `act`. -/
noncomputable def activeInv [Fintype n] [DecidableEq m] [CommSemiring K]
    (G : Matrix m n K) (act : Finset m) (h : HasInvertibleActiveSet G act) :
    Matrix n act K :=
  LinearMap.toMatrix' (LinearEquiv.ofBijective (activeSubmatrix G act).mulVecLin h).symm.toLinearMap

theorem activeSubmatrix_mulVec_activeInv [Fintype n] [DecidableEq m] [CommSemiring K]
    (G : Matrix m n K) (act : Finset m) (h : HasInvertibleActiveSet G act) (v : act → K) :
    activeSubmatrix G act *ᵥ (activeInv G act h *ᵥ v) = v := by
  let e := LinearEquiv.ofBijective (activeSubmatrix G act).mulVecLin h
  change e (LinearMap.toMatrix' e.symm.toLinearMap *ᵥ v) = v
  rw [LinearMap.toMatrix'_mulVec]
  exact e.apply_symm_apply v

theorem activeInv_mulVec_activeSubmatrix [Fintype n] [DecidableEq m] [CommSemiring K]
    (G : Matrix m n K) (act : Finset m) (h : HasInvertibleActiveSet G act) (y : n → K) :
    activeInv G act h *ᵥ (activeSubmatrix G act *ᵥ y) = y := by
  let e := LinearEquiv.ofBijective (activeSubmatrix G act).mulVecLin h
  change LinearMap.toMatrix' e.symm.toLinearMap *ᵥ e y = y
  rw [LinearMap.toMatrix'_mulVec]
  exact e.symm_apply_apply y

@[simp]
theorem activeSubmatrix_mul_activeInv [Fintype n] [DecidableEq m] [CommSemiring K]
    (G : Matrix m n K) (act : Finset m) (h : HasInvertibleActiveSet G act) :
    activeSubmatrix G act * activeInv G act h = 1 := by
  ext i j
  have hcol := congrFun (activeSubmatrix_mulVec_activeInv G act h (Pi.single j 1)) i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcol
  rw [Matrix.mul_apply, Matrix.one_apply]
  simpa [Matrix.mulVec, dotProduct, eq_comm] using hcol

@[simp]
theorem activeInv_mul_activeSubmatrix [Fintype n] [DecidableEq n] [DecidableEq m] [CommSemiring K]
    (G : Matrix m n K) (act : Finset m) (h : HasInvertibleActiveSet G act) :
    activeInv G act h * activeSubmatrix G act = 1 := by
  ext i j
  have hcol := congrFun (activeInv_mulVec_activeSubmatrix G act h (Pi.single j 1)) i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcol
  rw [Matrix.mul_apply, Matrix.one_apply]
  simpa [Matrix.mulVec, dotProduct, eq_comm] using hcol

end ActiveSubmatrix

namespace RhsParametricLP

section PolicyMatrices

variable {m n q K : Type*} [CommSemiring K] [Fintype n] [DecidableEq m]

/-- Affine policy gain matrix `G_A⁻¹ * R_A` for active set `act`. -/
noncomputable def policyMatrix (P : RhsParametricLP m n q K) (act : Finset m)
    (h : HasInvertibleActiveSet P.constraintMat act) : Matrix n q K :=
  activeInv P.constraintMat act h * activeSubmatrix P.rhsParam act

lemma policyMatrix_def (P : RhsParametricLP m n q K) (act : Finset m)
    (h : HasInvertibleActiveSet P.constraintMat act) :
    P.policyMatrix act h = activeInv P.constraintMat act h * activeSubmatrix P.rhsParam act :=
  by rfl

/-- Affine policy offset `G_A⁻¹ *ᵥ r_A` for active set `act`. -/
noncomputable def policyOffset (P : RhsParametricLP m n q K) (act : Finset m)
    (h : HasInvertibleActiveSet P.constraintMat act) : n → K :=
  activeInv P.constraintMat act h *ᵥ (P.rhsConst ∘ Subtype.val)

lemma policyOffset_def (P : RhsParametricLP m n q K) (act : Finset m)
    (h : HasInvertibleActiveSet P.constraintMat act) :
    P.policyOffset act h = activeInv P.constraintMat act h *ᵥ (P.rhsConst ∘ Subtype.val) :=
  by rfl

end PolicyMatrices

section AffinePolicy

variable {m n q K : Type*} [Fintype q] [CommSemiring K]

/-- Effective right-hand side `rhsConst + rhsParam *ᵥ θ` at parameter `θ`. -/
def effRhs (P : RhsParametricLP m n q K) (θ : q → K) : m → K :=
  P.rhsConst + P.rhsParam *ᵥ θ

lemma effRhs_def (P : RhsParametricLP m n q K) (θ : q → K) :
    P.effRhs θ = P.rhsConst + P.rhsParam *ᵥ θ := by rfl

@[simp, grind =]
lemma effRhs_apply (P : RhsParametricLP m n q K) (θ : q → K) (i : m) :
    P.effRhs θ i = P.rhsConst i + (P.rhsParam *ᵥ θ) i := by rfl

variable [Fintype n] [DecidableEq m]

/-- Optimal affine policy `θ ↦ policyMatrix *ᵥ θ + policyOffset` induced by active set `act`. -/
noncomputable def policy (P : RhsParametricLP m n q K) (act : Finset m)
    (h : HasInvertibleActiveSet P.constraintMat act) (θ : q → K) : n → K :=
  P.policyMatrix act h *ᵥ θ + P.policyOffset act h

lemma policy_def (P : RhsParametricLP m n q K) (act : Finset m)
    (h : HasInvertibleActiveSet P.constraintMat act) (θ : q → K) :
    P.policy act h θ = P.policyMatrix act h *ᵥ θ + P.policyOffset act h := by rfl

@[simp, grind =]
lemma policy_apply (P : RhsParametricLP m n q K) (act : Finset m)
    (h : HasInvertibleActiveSet P.constraintMat act) (θ : q → K) (j : n) :
    P.policy act h θ j = (P.policyMatrix act h *ᵥ θ) j + P.policyOffset act h j := by rfl

/-- `P.policy act h θ` equals `activeInv *ᵥ (effRhs θ ∘ Subtype.val)`. -/
theorem policy_eq_activeInv_mulVec (P : RhsParametricLP m n q K) (act : Finset m)
    (h : HasInvertibleActiveSet P.constraintMat act) (θ : q → K) :
    P.policy act h θ =
      activeInv P.constraintMat act h *ᵥ (P.effRhs θ ∘ Subtype.val) := by
  have hsub : P.effRhs θ ∘ Subtype.val =
      (P.rhsConst ∘ Subtype.val) + activeSubmatrix P.rhsParam act *ᵥ θ := by
    ext i
    simp [effRhs_apply, Matrix.mulVec, dotProduct, activeSubmatrix_apply]
  rw [policy_def, policyMatrix_def, policyOffset_def, ← Matrix.mulVec_mulVec, hsub,
    Matrix.mulVec_add, add_comm]

/-- A vector `y` satisfies all active equalities `G_A *ᵥ y = (r + R *ᵥ θ)_A` iff
`y = P.policy act h θ`. -/
theorem policy_eq_iff_activeSubmatrix_mulVec (P : RhsParametricLP m n q K) (act : Finset m)
    (h : HasInvertibleActiveSet P.constraintMat act) (θ : q → K) (y : n → K) :
    activeSubmatrix P.constraintMat act *ᵥ y = (P.effRhs θ ∘ Subtype.val) ↔
      y = P.policy act h θ := by
  rw [policy_eq_activeInv_mulVec]
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rw [← heq, activeInv_mulVec_activeSubmatrix]
  · rw [heq, activeSubmatrix_mulVec_activeInv]

/-- Every active constraint is satisfied with equality by `P.policy act h θ`. -/
theorem constraintMat_mulVec_policy_eq (P : RhsParametricLP m n q K) (act : Finset m)
    (h : HasInvertibleActiveSet P.constraintMat act) (θ : q → K) {i : m} (hi : i ∈ act) :
    (P.constraintMat *ᵥ P.policy act h θ) i = P.effRhs θ i := by
  have hact := (P.policy_eq_iff_activeSubmatrix_mulVec act h θ (P.policy act h θ)).mpr rfl
  simpa [activeSubmatrix, Matrix.mulVec, dotProduct] using congrFun hact ⟨i, hi⟩

end AffinePolicy

/-! ### 3. Critical regions and the Basic Sensitivity Theorem -/

section CriticalRegion

variable {m n q K : Type*} [Fintype n] [Fintype q] [DecidableEq m]

/-- The critical region `CR_A` for active set `act`: all parameters `θ` at which the active
affine policy `P.policy act h θ` satisfies every constraint `G *ᵥ y ≤ r + R *ᵥ θ`. -/
def criticalRegion [CommSemiring K] [PartialOrder K] (P : RhsParametricLP m n q K)
    (act : Finset m) (h : HasInvertibleActiveSet P.constraintMat act) : Set (q → K) :=
  {θ | IsFeasible P.constraintMat (P.effRhs θ) (P.policy act h θ)}

lemma criticalRegion_def [CommSemiring K] [PartialOrder K] (P : RhsParametricLP m n q K)
    (act : Finset m) (h : HasInvertibleActiveSet P.constraintMat act) :
    P.criticalRegion act h = {θ | IsFeasible P.constraintMat (P.effRhs θ) (P.policy act h θ)} :=
  by rfl

@[simp, grind =]
lemma mem_criticalRegion_iff [CommSemiring K] [PartialOrder K] {P : RhsParametricLP m n q K}
    {act : Finset m} {h : HasInvertibleActiveSet P.constraintMat act} {θ : q → K} :
    θ ∈ P.criticalRegion act h ↔
      IsFeasible P.constraintMat (P.effRhs θ) (P.policy act h θ) := Iff.rfl

/-- Explicit matrix inequality characterization of `P.criticalRegion act h`:
`θ ∈ criticalRegion ↔ (G * K_A - R) *ᵥ θ ≤ r - G *ᵥ h_A`. -/
theorem mem_criticalRegion_iff_mulVec_le [CommRing K] [PartialOrder K] [IsOrderedAddMonoid K]
    {P : RhsParametricLP m n q K} {act : Finset m}
    {h : HasInvertibleActiveSet P.constraintMat act} {θ : q → K} :
    θ ∈ P.criticalRegion act h ↔
      (P.constraintMat * P.policyMatrix act h - P.rhsParam) *ᵥ θ ≤
        P.rhsConst - P.constraintMat *ᵥ P.policyOffset act h := by
  rw [mem_criticalRegion_iff, isFeasible_iff, Pi.le_def, Pi.le_def]
  refine forall_congr' fun i ↦ ?_
  have h1 : (P.constraintMat *ᵥ P.policy act h θ) i =
      ((P.constraintMat * P.policyMatrix act h) *ᵥ θ) i +
        (P.constraintMat *ᵥ P.policyOffset act h) i := by
    rw [policy_def, Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply]
  have h2 : ((P.constraintMat * P.policyMatrix act h - P.rhsParam) *ᵥ θ) i =
      ((P.constraintMat * P.policyMatrix act h) *ᵥ θ) i - (P.rhsParam *ᵥ θ) i := by
    rw [Matrix.sub_mulVec, Pi.sub_apply]
  rw [h1, h2, effRhs_apply, Pi.sub_apply]
  exact ⟨fun hle ↦ sub_le_sub_iff.mpr (by simpa [add_comm] using hle),
    fun hle ↦ by
      have hsub := sub_le_sub_iff.mp hle
      simpa [add_comm] using hsub⟩

/-- Over `ℝ`, `P.criticalRegion act h` equals the matrix half-space polyhedron
`(G * K_A - R).halfspacePolyhedron (r - G *ᵥ h_A)`. -/
theorem criticalRegion_eq_halfspacePolyhedron (P : RhsParametricLP m n q ℝ) (act : Finset m)
    (h : HasInvertibleActiveSet P.constraintMat act) :
    P.criticalRegion act h =
      (P.constraintMat * P.policyMatrix act h - P.rhsParam).halfspacePolyhedron
        (P.rhsConst - P.constraintMat *ᵥ P.policyOffset act h) := by
  ext θ
  exact mem_criticalRegion_iff_mulVec_le

/-- Over `ℝ`, every critical region `P.criticalRegion act h` is convex. -/
theorem convex_criticalRegion (P : RhsParametricLP m n q ℝ) (act : Finset m)
    (h : HasInvertibleActiveSet P.constraintMat act) :
    Convex ℝ (P.criticalRegion act h) := by
  rw [P.criticalRegion_eq_halfspacePolyhedron act h]
  exact Matrix.convex_halfspacePolyhedron _ _

/-- Over `ℝ`, every critical region `P.criticalRegion act h` is closed. -/
theorem isClosed_criticalRegion (P : RhsParametricLP m n q ℝ) (act : Finset m)
    (h : HasInvertibleActiveSet P.constraintMat act) :
    IsClosed (P.criticalRegion act h) := by
  rw [P.criticalRegion_eq_halfspacePolyhedron act h]
  exact Matrix.isClosed_halfspacePolyhedron _ _

/-- Over `ℝ`, every finite-constraint critical region `P.criticalRegion act h` is a
`TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_criticalRegion [Finite m] (P : RhsParametricLP m n q ℝ)
    (act : Finset m) (h : HasInvertibleActiveSet P.constraintMat act) :
    TauCeti.IsConvexPolyhedron (P.criticalRegion act h) := by
  rw [P.criticalRegion_eq_halfspacePolyhedron act h]
  let A := P.constraintMat * P.policyMatrix act h - P.rhsParam
  let b := P.rhsConst - P.constraintMat *ᵥ P.policyOffset act h
  let g : m → ((q → ℝ) →ᴬ[ℝ] ℝ) := fun i ↦
    (LinearMap.proj i ∘ₗ A.mulVecLin).toContinuousLinearMap.toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (q → ℝ) (b i)
  have hset : A.halfspacePolyhedron b = {θ : q → ℝ | ∀ i, g i θ ≤ 0} := by
    ext θ
    simp [g, Pi.le_def]
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

omit [Fintype q] in
/-- On every active row `i ∈ act`, the policy constant residual `(r - G *ᵥ h_A)_i` vanishes. -/
theorem rhsConst_sub_policyOffset_active_eq_zero [CommRing K] (P : RhsParametricLP m n q K)
    (act : Finset m) (h : HasInvertibleActiveSet P.constraintMat act) {i : m} (hi : i ∈ act) :
    (P.rhsConst - P.constraintMat *ᵥ P.policyOffset act h) i = 0 := by
  have hact := congrFun (activeSubmatrix_mulVec_activeInv P.constraintMat act h
    (P.rhsConst ∘ Subtype.val)) ⟨i, hi⟩
  have hrow : (P.constraintMat *ᵥ P.policyOffset act h) i = P.rhsConst i := by
    simpa [policyOffset_def, activeSubmatrix, Matrix.mulVec, dotProduct] using hact
  rw [Pi.sub_apply, hrow, sub_self]

/-- On every active row `i ∈ act`, the critical-region matrix row `((G * K_A - R) *ᵥ θ)_i`
vanishes identically for all `θ`. -/
theorem policyMatrix_sub_rhsParam_active_eq_zero [CommRing K] (P : RhsParametricLP m n q K)
    (act : Finset m) (h : HasInvertibleActiveSet P.constraintMat act) (θ : q → K)
    {i : m} (hi : i ∈ act) :
    ((P.constraintMat * P.policyMatrix act h - P.rhsParam) *ᵥ θ) i = 0 := by
  have hθ := P.constraintMat_mulVec_policy_eq act h θ hi
  have h0 := P.rhsConst_sub_policyOffset_active_eq_zero act h hi
  rw [Pi.sub_apply, sub_eq_zero] at h0
  have hpol : P.rhsConst i + (P.rhsParam *ᵥ θ) i =
      ((P.constraintMat * P.policyMatrix act h) *ᵥ θ) i +
        (P.constraintMat *ᵥ P.policyOffset act h) i := by
    rw [← effRhs_apply, ← hθ, policy_def, Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply]
  have hdiff : ((P.constraintMat * P.policyMatrix act h) *ᵥ θ) i +
      (P.constraintMat *ᵥ P.policyOffset act h) i =
      (P.rhsParam *ᵥ θ) i + (P.constraintMat *ᵥ P.policyOffset act h) i := by
    rw [← hpol, h0, add_comm]
  rw [Matrix.sub_mulVec, Pi.sub_apply]
  exact sub_eq_zero.mpr (add_right_cancel hdiff)

/-- Critical-region membership reduces solely to primal feasibility of inactive rows `i ∉ act`. -/
theorem mem_criticalRegion_iff_inactive [CommSemiring K] [PartialOrder K]
    {P : RhsParametricLP m n q K} {act : Finset m}
    {h : HasInvertibleActiveSet P.constraintMat act} {θ : q → K} :
    θ ∈ P.criticalRegion act h ↔
      ∀ i, i ∉ act → (P.constraintMat *ᵥ P.policy act h θ) i ≤ P.effRhs θ i := by
  refine ⟨fun hθ i _ ↦ hθ.le i, fun hθ i ↦ ?_⟩
  by_cases hi : i ∈ act
  · exact (P.constraintMat_mulVec_policy_eq act h θ hi).le
  · exact hθ i hi

/-- Collection of all critical regions of `P` realized by invertible active constraint subsets. -/
def criticalRegionSet [CommSemiring K] [PartialOrder K] (P : RhsParametricLP m n q K) :
    Set (Set (q → K)) :=
  {R | ∃ (act : Finset m) (h : HasInvertibleActiveSet P.constraintMat act),
    R = P.criticalRegion act h}

lemma criticalRegionSet_def [CommSemiring K] [PartialOrder K] (P : RhsParametricLP m n q K) :
    P.criticalRegionSet =
      {R | ∃ (act : Finset m) (h : HasInvertibleActiveSet P.constraintMat act),
        R = P.criticalRegion act h} := by rfl

@[grind =]
lemma mem_criticalRegionSet_iff [CommSemiring K] [PartialOrder K] {P : RhsParametricLP m n q K}
    {R : Set (q → K)} :
    R ∈ P.criticalRegionSet ↔
      ∃ (act : Finset m) (h : HasInvertibleActiveSet P.constraintMat act),
        R = P.criticalRegion act h := Iff.rfl

private noncomputable def activeConstraintSubsets [CommSemiring K] [Fintype m]
    (P : RhsParametricLP m n q K) : Finset (Finset m) :=
  @Finset.filter (Finset m) (fun act ↦ HasInvertibleActiveSet P.constraintMat act)
    (Classical.decPred _) Finset.univ

private noncomputable def criticalRegionFinset [CommSemiring K] [PartialOrder K] [Fintype m]
    (P : RhsParametricLP m n q K) : Finset (Set (q → K)) :=
  @Finset.image _ (Set (q → K)) (Classical.decEq _)
    (fun p : {act : Finset m // act ∈ P.activeConstraintSubsets} ↦
      P.criticalRegion p.1
        ((@Finset.mem_filter (Finset m) (fun act ↦ HasInvertibleActiveSet P.constraintMat act)
          (Classical.decPred _) _ _).mp p.2).2)
    P.activeConstraintSubsets.attach

private lemma criticalRegionSet_eq_coe_finset [CommSemiring K] [PartialOrder K] [Fintype m]
    (P : RhsParametricLP m n q K) :
    P.criticalRegionSet = (P.criticalRegionFinset : Set (Set (q → K))) := by
  ext R
  rw [mem_criticalRegionSet_iff, Finset.mem_coe, criticalRegionFinset,
    @Finset.mem_image _ _ (Classical.decEq _)]
  constructor
  · rintro ⟨act, h, hR⟩
    have hact : act ∈ P.activeConstraintSubsets :=
      (@Finset.mem_filter (Finset m) _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ act, h⟩
    exact ⟨⟨act, hact⟩, Finset.mem_attach _ _, hR.symm⟩
  · rintro ⟨⟨act, hact⟩, _, hR⟩
    have h : HasInvertibleActiveSet P.constraintMat act :=
      ((@Finset.mem_filter (Finset m) _ (Classical.decPred _) _ _).mp hact).2
    exact ⟨act, h, hR.symm⟩

/-- An RHS mp-LP with finitely many constraints has only finitely many critical regions. -/
theorem finite_criticalRegionSet [CommSemiring K] [PartialOrder K] [Finite m]
    (P : RhsParametricLP m n q K) : P.criticalRegionSet.Finite := by
  let _ : Fintype m := Fintype.ofFinite m
  rw [P.criticalRegionSet_eq_coe_finset]
  exact Finset.finite_toSet _

/-- The number of distinct critical regions of `P` is at most `2 ^ Fintype.card m`. -/
theorem ncard_criticalRegionSet_le [CommSemiring K] [PartialOrder K] [Fintype m]
    (P : RhsParametricLP m n q K) :
    P.criticalRegionSet.ncard ≤ 2 ^ Fintype.card m := by
  calc P.criticalRegionSet.ncard
      = P.criticalRegionFinset.card := by
        rw [P.criticalRegionSet_eq_coe_finset, Set.ncard_coe_finset]
    _ ≤ P.activeConstraintSubsets.attach.card := Finset.card_image_le
    _ = P.activeConstraintSubsets.card := Finset.card_attach
    _ ≤ (@Finset.univ (Finset m) _).card :=
      @Finset.card_filter_le _ Finset.univ _ (Classical.decPred _)
    _ = 2 ^ Fintype.card m := by rw [Finset.card_univ, Fintype.card_finset]

end CriticalRegion

section BasicSensitivityKKT

variable {m n q K : Type*} [Fintype m] [Fintype n] [Fintype q] [DecidableEq m]
  [CommRing K] [PartialOrder K]

/-- **Basic Sensitivity Theorem (KKT persistence)**: if `lam₀` is dual feasible with support
contained in an invertible active set `act`, then `(P.policy act h θ, lam₀)` is a KKT pair for
every `θ ∈ P.criticalRegion act h`. -/
theorem isKKTPair_policy_of_mem_criticalRegion {P : RhsParametricLP m n q K} {act : Finset m}
    {h : HasInvertibleActiveSet P.constraintMat act} {lam₀ : m → K}
    (hdual : IsDualFeasible P.constraintMat P.cost lam₀)
    (hsupp : ∀ i, i ∉ act → lam₀ i = 0) {θ : q → K} (hθ : θ ∈ P.criticalRegion act h) :
    IsKKTPair P.constraintMat (P.effRhs θ) P.cost (P.policy act h θ) lam₀ := by
  refine ⟨hθ, hdual, fun i ↦ ?_⟩
  by_cases hi : i ∈ act
  · rw [P.constraintMat_mulVec_policy_eq act h θ hi, sub_self, mul_zero]
  · rw [hsupp i hi, zero_mul]

end BasicSensitivityKKT

section BasicSensitivity

variable {m n q K : Type*} [Fintype m] [Fintype n] [Fintype q] [DecidableEq m]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Basic Sensitivity Theorem (primal optimality & affine optimal value)**: for every
`θ ∈ P.criticalRegion act h`, `P.policy act h θ` is primal optimal with affine objective value
`(policyMatrixᵀ *ᵥ cost) ⬝ᵥ θ + cost ⬝ᵥ policyOffset = -(effRhs θ ⬝ᵥ lam₀)`. -/
theorem isOptimal_policy_of_mem_criticalRegion {P : RhsParametricLP m n q K} {act : Finset m}
    {h : HasInvertibleActiveSet P.constraintMat act} {lam₀ : m → K}
    (hdual : IsDualFeasible P.constraintMat P.cost lam₀)
    (hsupp : ∀ i, i ∉ act → lam₀ i = 0) {θ : q → K} (hθ : θ ∈ P.criticalRegion act h) :
    IsOptimal P.constraintMat (P.effRhs θ) P.cost (P.policy act h θ) ∧
      P.cost ⬝ᵥ P.policy act h θ =
        ((P.policyMatrix act h)ᵀ *ᵥ P.cost) ⬝ᵥ θ + P.cost ⬝ᵥ P.policyOffset act h ∧
      P.cost ⬝ᵥ P.policy act h θ = -(P.effRhs θ ⬝ᵥ lam₀) := by
  have hkkt := isKKTPair_policy_of_mem_criticalRegion hdual hsupp hθ
  refine ⟨hkkt.isOptimal, ?_, ?_⟩
  · rw [policy_def, dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  · exact eq_neg_of_add_eq_zero_left
      ((complementary_slackness_iff hθ hdual).mpr hkkt.2.2)

/-- **Basic Sensitivity Theorem (constant dual optimality)**: the nominal dual multiplier `lam₀`
remains dual optimal across the entire critical region `P.criticalRegion act h`. -/
theorem isDualOptimal_const_of_mem_criticalRegion {P : RhsParametricLP m n q K} {act : Finset m}
    {h : HasInvertibleActiveSet P.constraintMat act} {lam₀ : m → K}
    (hdual : IsDualFeasible P.constraintMat P.cost lam₀)
    (hsupp : ∀ i, i ∉ act → lam₀ i = 0) {θ : q → K} (hθ : θ ∈ P.criticalRegion act h) :
    IsDualOptimal P.constraintMat (P.effRhs θ) P.cost lam₀ :=
  (isKKTPair_policy_of_mem_criticalRegion hdual hsupp hθ).isDualOptimal

/-- **Strict-multiplier uniqueness**: if `0 < lam₀ i` for every `i ∈ act`, then `P.policy act h θ`
is the unique primal optimal solution for every `θ ∈ P.criticalRegion act h`. -/
theorem eq_policy_of_isOptimal_of_pos {P : RhsParametricLP m n q K} {act : Finset m}
    {h : HasInvertibleActiveSet P.constraintMat act} {lam₀ : m → K}
    (hdual : IsDualFeasible P.constraintMat P.cost lam₀)
    (hsupp : ∀ i, i ∉ act → lam₀ i = 0) (hpos : ∀ i ∈ act, 0 < lam₀ i)
    {θ : q → K} (hθ : θ ∈ P.criticalRegion act h)
    {y' : n → K} (hy' : IsOptimal P.constraintMat (P.effRhs θ) P.cost y') :
    y' = P.policy act h θ := by
  have hopt := isOptimal_policy_of_mem_criticalRegion hdual hsupp hθ
  have hgap : P.cost ⬝ᵥ y' + P.effRhs θ ⬝ᵥ lam₀ = 0 := by
    have hval : P.cost ⬝ᵥ y' = P.cost ⬝ᵥ P.policy act h θ :=
      le_antisymm (hy'.le_dotProduct hθ) (hopt.1.le_dotProduct hy'.isFeasible)
    rw [hval, hopt.2.2, neg_add_cancel]
  have hcs := (complementary_slackness_iff hy'.isFeasible hdual).mp hgap
  rw [← P.policy_eq_iff_activeSubmatrix_mulVec act h θ y']
  ext i
  have hi_zero := hcs i.1
  rcases mul_eq_zero.mp hi_zero with hlam_zero | hslack_zero
  · exact False.elim ((hpos i.1 i.2).ne' hlam_zero)
  · change (P.constraintMat *ᵥ y') i.1 = P.effRhs θ i.1
    exact (sub_eq_zero.mp hslack_zero).symm

end BasicSensitivity

section InteriorPersistence

/-- **Interior neighborhood persistence over `ℝ`**: if `θ₀ ∈ P.criticalRegion act h` satisfies all
inactive constraints `i ∉ act` strictly, then `θ₀ ∈ interior (P.criticalRegion act h)`. -/
theorem mem_interior_criticalRegion {m n q : Type*} [Finite m] [Fintype n] [Fintype q]
    [DecidableEq m] {P : RhsParametricLP m n q ℝ} {act : Finset m}
    {h : HasInvertibleActiveSet P.constraintMat act} {θ₀ : q → ℝ}
    (hstrict : ∀ i, i ∉ act →
      (P.constraintMat *ᵥ P.policy act h θ₀) i < P.effRhs θ₀ i) :
    θ₀ ∈ interior (P.criticalRegion act h) := by
  let S : Set (q → ℝ) :=
    ⋂ i : {i : m // i ∉ act},
      {θ | (P.constraintMat *ᵥ P.policy act h θ) i.1 < P.effRhs θ i.1}
  have hopen : IsOpen S := by
    refine isOpen_iInter_of_finite fun i ↦ ?_
    have hcontL : Continuous fun θ : q → ℝ ↦ (P.constraintMat *ᵥ P.policy act h θ) i.1 := by
      have hlin : ∀ θ : q → ℝ, (P.constraintMat *ᵥ P.policy act h θ) i.1 =
          ∑ j : n, P.constraintMat i.1 j *
            ((∑ k : q, P.policyMatrix act h j k * θ k) + P.policyOffset act h j) :=
        fun θ ↦ rfl
      simp_rw [hlin]
      fun_prop
    have hcontR : Continuous fun θ : q → ℝ ↦ P.effRhs θ i.1 := by
      have hlin : ∀ θ : q → ℝ, P.effRhs θ i.1 =
          P.rhsConst i.1 + ∑ k : q, P.rhsParam i.1 k * θ k := fun θ ↦ rfl
      simp_rw [hlin]
      fun_prop
    exact isOpen_lt hcontL hcontR
  have hsub : S ⊆ P.criticalRegion act h := by
    intro θ hθS i
    by_cases hi : i ∈ act
    · exact (P.constraintMat_mulVec_policy_eq act h θ hi).le
    · exact ((Set.mem_iInter.mp hθS) ⟨i, hi⟩).le
  exact interior_maximal hsub hopen (Set.mem_iInter.mpr fun i ↦ hstrict i.1 i.2)

end InteriorPersistence

/-! ### 4. Global convexity of the optimal value function and active-set cardinality bound -/

section ValueFunction

variable {m n q : Type*} [Fintype n] [Fintype q]

/-- Joint feasible set `{ (θ, y) | G *ᵥ y ≤ r + R *ᵥ θ }` of an RHS mp-LP over `ℝ`. -/
def jointFeasibleSet (P : RhsParametricLP m n q ℝ) : Set ((q → ℝ) × (n → ℝ)) :=
  {p | IsFeasible P.constraintMat (P.effRhs p.1) p.2}

lemma jointFeasibleSet_def (P : RhsParametricLP m n q ℝ) :
    P.jointFeasibleSet = {p | IsFeasible P.constraintMat (P.effRhs p.1) p.2} := by rfl

@[simp, grind =]
lemma mem_jointFeasibleSet_iff {P : RhsParametricLP m n q ℝ} {p : (q → ℝ) × (n → ℝ)} :
    p ∈ P.jointFeasibleSet ↔ IsFeasible P.constraintMat (P.effRhs p.1) p.2 := Iff.rfl

/-- Projected feasible parameter domain `Θ_feas` of an RHS mp-LP over `ℝ`. -/
def feasibleParamSet (P : RhsParametricLP m n q ℝ) : Set (q → ℝ) :=
  Prod.fst '' P.jointFeasibleSet

lemma feasibleParamSet_def (P : RhsParametricLP m n q ℝ) :
    P.feasibleParamSet = Prod.fst '' P.jointFeasibleSet := by rfl

@[grind =]
lemma mem_feasibleParamSet_iff {P : RhsParametricLP m n q ℝ} {θ : q → ℝ} :
    θ ∈ P.feasibleParamSet ↔ ∃ y, IsFeasible P.constraintMat (P.effRhs θ) y :=
  ⟨fun ⟨p, hp, hfst⟩ ↦ ⟨p.2, hfst ▸ hp⟩, fun ⟨y, hy⟩ ↦ ⟨(θ, y), hy, rfl⟩⟩

/-- Optimal value function `Z(θ) = sInf { P.cost ⬝ᵥ y | G *ᵥ y ≤ r + R *ᵥ θ }`. -/
noncomputable def valueFun (P : RhsParametricLP m n q ℝ) : (q → ℝ) → ℝ :=
  PaperLib.Optimization.infimalValue P.jointFeasibleSet fun p ↦ P.cost ⬝ᵥ p.2

lemma valueFun_def (P : RhsParametricLP m n q ℝ) :
    P.valueFun =
      PaperLib.Optimization.infimalValue P.jointFeasibleSet fun p ↦ P.cost ⬝ᵥ p.2 := by rfl

@[simp, grind =]
lemma valueFun_apply (P : RhsParametricLP m n q ℝ) (θ : q → ℝ) :
    P.valueFun θ = sInf ((fun y ↦ P.cost ⬝ᵥ y) '' {y | (θ, y) ∈ P.jointFeasibleSet}) := by rfl

/-- Joint feasibility set of an RHS mp-LP is convex. -/
theorem convex_jointFeasibleSet (P : RhsParametricLP m n q ℝ) : Convex ℝ P.jointFeasibleSet := by
  intro ⟨θ₁, y₁⟩ h₁ ⟨θ₂, y₂⟩ h₂ a b ha hb hab i
  have h1 := h₁ i
  have h2 := h₂ i
  have heq : (P.constraintMat *ᵥ (a • y₁ + b • y₂)) i =
      a * (P.constraintMat *ᵥ y₁) i + b * (P.constraintMat *ᵥ y₂) i := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; rfl
  have heff : P.effRhs (a • θ₁ + b • θ₂) i =
      a * P.effRhs θ₁ i + b * P.effRhs θ₂ i := by
    rw [effRhs_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      effRhs_apply, effRhs_apply]
    linear_combination -P.rhsConst i * hab
  simp only [Prod.smul_mk, Prod.mk_add_mk]
  rw [heq, heff]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Feasible parameter domain `P.feasibleParamSet` is convex. -/
theorem convex_feasibleParamSet (P : RhsParametricLP m n q ℝ) : Convex ℝ P.feasibleParamSet :=
  PaperLib.Optimization.convex_fst_image_of_convex P.convex_jointFeasibleSet

/-- Global convexity of the RHS mp-LP optimal value function `P.valueFun` on `P.feasibleParamSet`,
assuming fiberwise boundedness below. -/
theorem convexOn_valueFun (P : RhsParametricLP m n q ℝ)
    (hBdd : ∀ θ ∈ P.feasibleParamSet,
      BddBelow ((fun y ↦ P.cost ⬝ᵥ y) '' {y | (θ, y) ∈ P.jointFeasibleSet})) :
    ConvexOn ℝ P.feasibleParamSet P.valueFun := by
  refine PaperLib.Optimization.convexOn_infimalValue P.convex_jointFeasibleSet ?_ hBdd
  refine ⟨P.convex_jointFeasibleSet, ?_⟩
  intro ⟨θ₁, y₁⟩ _ ⟨θ₂, y₂⟩ _ a b _ _ _
  simp only [Prod.smul_mk, Prod.mk_add_mk, dotProduct_add, dotProduct_smul, smul_eq_mul, le_refl]

end ValueFunction

end RhsParametricLP

/-! ### 5. Two-dimensional non-vacuity and sharpness witnesses -/

section Witnesses

private def witnessG : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 => -1
  | 0, 1 => 0
  | 1, 0 => 0
  | 1, 1 => -1
  | 2, 0 => -1
  | 2, 1 => -1

private def witnessR : Matrix (Fin 3) (Fin 2) ℝ := witnessG

private def witnessP : RhsParametricLP (Fin 3) (Fin 2) (Fin 2) ℝ :=
  ⟨witnessG, ![0, 0, 1], witnessR, fun _ ↦ 1⟩

private def witnessAct : Finset (Fin 3) := {0, 1}

private lemma witness_hasInvertibleActiveSet :
    HasInvertibleActiveSet witnessG witnessAct := by
  rw [hasInvertibleActiveSet_iff, Function.bijective_iff_existsUnique]
  intro v
  refine ⟨fun j ↦ -v ⟨j.castSucc, by fin_cases j <;> simp [witnessAct]⟩, ?_, ?_⟩
  · ext i
    rcases i with ⟨k, hk⟩
    fin_cases k
    · norm_num [Matrix.mulVecLin_apply, activeSubmatrix_apply, witnessG, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
    · norm_num [Matrix.mulVecLin_apply, activeSubmatrix_apply, witnessG, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
    · simp [witnessAct] at hk
  · intro y hy
    ext j
    fin_cases j
    · have h0 := congrFun hy ⟨0, by simp [witnessAct]⟩
      simp only [Matrix.mulVecLin_apply, activeSubmatrix_apply, witnessG, Matrix.mulVec,
        dotProduct, Matrix.of_apply, Fin.sum_univ_two, neg_mul, one_mul, zero_mul, add_zero] at h0
      dsimp
      linarith
    · have h1 := congrFun hy ⟨1, by simp [witnessAct]⟩
      simp only [Matrix.mulVecLin_apply, activeSubmatrix_apply, witnessG, Matrix.mulVec,
        dotProduct, Matrix.of_apply, Fin.sum_univ_two, zero_mul, neg_mul, one_mul, zero_add] at h1
      dsimp
      linarith

/-- Positive `Fin 2` witness: joint satisfiability of all hypotheses of the Basic Sensitivity
Theorem (`HasInvertibleActiveSet`, `IsDualFeasible`, support containment, strict positivity on
`act`, and interior membership) with distinct parameters `(0, 0)` and `(1, -2)` attaining distinct
unique optimal policies. -/
theorem exists_basicSensitivity_witness_fin2 :
    ∃ (P : RhsParametricLP (Fin 3) (Fin 2) (Fin 2) ℝ) (act : Finset (Fin 3))
      (h : HasInvertibleActiveSet P.constraintMat act) (lam₀ : Fin 3 → ℝ)
      (θ₀ θ₁ : Fin 2 → ℝ),
      IsDualFeasible P.constraintMat P.cost lam₀ ∧
        (∀ i, i ∉ act → lam₀ i = 0) ∧
        (∀ i ∈ act, 0 < lam₀ i) ∧
        θ₀ ∈ interior (P.criticalRegion act h) ∧
        θ₁ ∈ P.criticalRegion act h ∧
        P.policy act h θ₁ ≠ P.policy act h θ₀ ∧
        IsOptimal P.constraintMat (P.effRhs θ₁) P.cost (P.policy act h θ₁) ∧
        ∀ y', IsOptimal P.constraintMat (P.effRhs θ₁) P.cost y' → y' = P.policy act h θ₁ := by
  let lam₀ : Fin 3 → ℝ := ![1, 1, 0]
  have hdual : IsDualFeasible witnessP.constraintMat witnessP.cost lam₀ := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [lam₀], funext fun j ↦ ?_⟩
    fin_cases j <;>
      norm_num [witnessP, witnessG, lam₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hsupp : ∀ i, i ∉ witnessAct → lam₀ i = 0 := fun i hi ↦ by
    fin_cases i
    · exact absurd (by simp [witnessAct]) hi
    · exact absurd (by simp [witnessAct]) hi
    · norm_num [lam₀]
  have hpos : ∀ i ∈ witnessAct, 0 < lam₀ i := fun i hi ↦ by
    fin_cases i
    · norm_num [lam₀]
    · norm_num [lam₀]
    · simp [witnessAct] at hi
  have hpolicy : ∀ θ : Fin 2 → ℝ,
      witnessP.policy witnessAct witness_hasInvertibleActiveSet θ = θ := by
    intro θ
    symm
    rw [← witnessP.policy_eq_iff_activeSubmatrix_mulVec
      witnessAct witness_hasInvertibleActiveSet θ θ]
    ext i
    rcases i with ⟨k, hk⟩
    fin_cases k
    · simp [witnessP, witnessG, witnessR, activeSubmatrix_apply, Matrix.mulVec, dotProduct]
    · simp [witnessP, witnessG, witnessR, activeSubmatrix_apply, Matrix.mulVec, dotProduct]
    · simp [witnessAct] at hk
  have hCR : ∀ θ : Fin 2 → ℝ,
      θ ∈ witnessP.criticalRegion witnessAct witness_hasInvertibleActiveSet := by
    intro θ i
    rw [hpolicy θ]
    fin_cases i <;>
      simp [witnessP, witnessG, witnessR, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  let θ₀ : Fin 2 → ℝ := 0
  let θ₁ : Fin 2 → ℝ := ![1, -2]
  have hint :
      θ₀ ∈ interior (witnessP.criticalRegion witnessAct witness_hasInvertibleActiveSet) := by
    refine RhsParametricLP.mem_interior_criticalRegion fun i hi ↦ ?_
    rw [hpolicy θ₀]
    fin_cases i
    · exact absurd (by simp [witnessAct]) hi
    · exact absurd (by simp [witnessAct]) hi
    · norm_num [witnessP, witnessG, witnessR, θ₀, Matrix.mulVec, dotProduct]
  have hne : witnessP.policy witnessAct witness_hasInvertibleActiveSet θ₁ ≠
      witnessP.policy witnessAct witness_hasInvertibleActiveSet θ₀ := by
    rw [hpolicy θ₁, hpolicy θ₀]
    intro hEq
    have h0 := congrFun hEq 0
    norm_num [θ₁, θ₀] at h0
  exact ⟨witnessP, witnessAct, witness_hasInvertibleActiveSet, lam₀, θ₀, θ₁, hdual, hsupp, hpos,
    hint, hCR θ₁, hne,
    (RhsParametricLP.isOptimal_policy_of_mem_criticalRegion hdual hsupp (hCR θ₁)).1,
    fun y' hy' ↦ RhsParametricLP.eq_policy_of_isOptimal_of_pos hdual hsupp hpos (hCR θ₁) hy'⟩

/-- Sharpness witness 1: outside `criticalRegion`, `P.policy act h θ` violates primal feasibility
(`y₀ ≤ 2` fails at `θ = (3, 0)`). -/
theorem exists_notMem_criticalRegion_not_isFeasible_fin2 :
    ∃ (P : RhsParametricLP (Fin 3) (Fin 2) (Fin 2) ℝ) (act : Finset (Fin 3))
      (h : HasInvertibleActiveSet P.constraintMat act) (θ : Fin 2 → ℝ),
      θ ∉ P.criticalRegion act h ∧
        ¬ IsFeasible P.constraintMat (P.effRhs θ) (P.policy act h θ) := by
  let G : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1
    | 2, 0 => 1
    | 2, 1 => 0
  let R : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1
    | 2, 0 => 0
    | 2, 1 => 0
  let P : RhsParametricLP (Fin 3) (Fin 2) (Fin 2) ℝ := ⟨G, ![0, 0, 2], R, fun _ ↦ 1⟩
  have hact : HasInvertibleActiveSet P.constraintMat witnessAct := by
    change HasInvertibleActiveSet G witnessAct
    have hEq : activeSubmatrix G witnessAct = activeSubmatrix witnessG witnessAct := by
      ext i j
      rcases i with ⟨k, hk⟩
      fin_cases k <;> fin_cases j
      · rfl
      · rfl
      · rfl
      · rfl
      · simp [witnessAct] at hk
      · simp [witnessAct] at hk
    simpa [HasInvertibleActiveSet, hEq] using witness_hasInvertibleActiveSet
  let θ : Fin 2 → ℝ := ![3, 0]
  have hpol : P.policy witnessAct hact θ = θ := by
    symm
    rw [← P.policy_eq_iff_activeSubmatrix_mulVec witnessAct hact θ θ]
    ext i
    rcases i with ⟨k, hk⟩
    fin_cases k
    · simp [P, G, R, activeSubmatrix_apply, Matrix.mulVec, dotProduct]
    · simp [P, G, R, activeSubmatrix_apply, Matrix.mulVec, dotProduct]
    · simp [witnessAct] at hk
  have hnot : ¬ IsFeasible P.constraintMat (P.effRhs θ) (P.policy witnessAct hact θ) := by
    intro hfeas
    have h2 := hfeas.le 2
    rw [hpol] at h2
    norm_num [P, G, R, θ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h2
  exact ⟨P, witnessAct, hact, θ, hnot, hnot⟩

/-- Sharpness witness 2: dropping a strictly positive dual multiplier coordinate from `act`
prevents any dual-feasible multiplier from being supported in `act`. -/
theorem exists_not_isDualFeasible_support_fin2 :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ) (act : Finset (Fin 2)),
      act = {0} ∧ ¬ ∃ lam : Fin 2 → ℝ, IsDualFeasible G d lam ∧ ∀ i, i ∉ act → lam i = 0 := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := -1
  let d : Fin 2 → ℝ := fun _ ↦ 1
  refine ⟨G, d, {0}, rfl, ?_⟩
  rintro ⟨lam, hdual, hsupp⟩
  have h1 : lam 1 = 0 := hsupp 1 (by simp)
  have hj := congrFun hdual.transpose_mulVec_eq 1
  simp [G, d, Matrix.mulVec, dotProduct, h1] at hj

/-- Sharpness witness 3: when active constraints are parallel (violating `HasInvertibleActiveSet`),
the active submatrix fails invertibility and optimal primal solutions are non-unique. -/
theorem exists_not_hasInvertibleActiveSet_nonunique_fin2 :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (β : Fin 2 → ℝ) (d : Fin 2 → ℝ) (y₁ y₂ : Fin 2 → ℝ),
      ¬ HasInvertibleActiveSet G Finset.univ ∧
        IsOptimal G β d y₁ ∧ IsOptimal G β d y₂ ∧ y₁ ≠ y₂ := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then -1 else -2
  let β : Fin 2 → ℝ := fun _ ↦ 0
  let d : Fin 2 → ℝ := fun _ ↦ 1
  let y₁ : Fin 2 → ℝ := ![0, 0]
  let y₂ : Fin 2 → ℝ := ![1, -1]
  have hnot : ¬ HasInvertibleActiveSet G Finset.univ := by
    intro hbij
    have heq := hbij.1 (a₁ := y₁) (a₂ := y₂) (by
      ext i
      rcases i with ⟨k, hk⟩
      fin_cases k <;> norm_num [activeSubmatrix_apply, G, y₁, y₂, Matrix.mulVec, dotProduct])
    have h0 := congrFun heq 0
    norm_num [y₁, y₂] at h0
  have hopt : ∀ y : Fin 2 → ℝ, y 0 + y 1 = 0 → IsOptimal G β d y := fun y hy ↦
    ⟨fun i ↦ by
        fin_cases i
        · simp [G, β, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
        · simp [G, β, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith,
      fun y' hy' ↦ by
        have h0 := hy'.le 0
        simp only [G, β, Matrix.mulVec, dotProduct, Matrix.of_apply, ↓reduceIte,
          Fin.sum_univ_two, neg_mul, one_mul] at h0
        simp only [d, dotProduct, Fin.sum_univ_two, one_mul]
        linarith⟩
  refine ⟨G, β, d, y₁, y₂, hnot, hopt y₁ (by norm_num [y₁]), hopt y₂ (by norm_num [y₂]), ?_⟩
  intro heq
  have h0 := congrFun heq 0
  norm_num [y₁, y₂] at h0

end Witnesses

end PaperLib.Optimization.ParametricLP
