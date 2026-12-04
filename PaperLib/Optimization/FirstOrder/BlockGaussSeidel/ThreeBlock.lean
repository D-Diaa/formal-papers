module

public import PaperLib.Optimization.FirstOrder.BlockGaussSeidel.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Constrained Three-Block Cyclic Nonlinear Gauss–Seidel Methods

Constrained three-block cyclic nonlinear Gauss–Seidel (block-coordinate descent) iterations and
Tseng's (2001, Theorem 4.1(c)) cluster-point global optimality, first-order variational
stationarity, and sublevel-singleton convergence theorem with uniqueness required only in the first
block:

1. **Constrained three-block cyclic Gauss–Seidel iteration**
   (`PaperLib.Optimization.IsThreeBlockGSSeq`, `PaperLib.Optimization.threeBlockGSStep`,
   `PaperLib.Optimization.threeBlockGSSeq`): all-time feasibility, restriction congruence
   (`PaperLib.Optimization.IsThreeBlockGSSeq.congr_on`), classical recursive sequence construction
   (`PaperLib.Optimization.isThreeBlockGSSeq_threeBlockGSSeq`,
   `PaperLib.Optimization.exists_isThreeBlockGSSeq_of_isSeqCoerciveOn`), three-substep monotone
   descent (`PaperLib.Optimization.IsThreeBlockGSSeq.apply_succ_le_mid2`,
   `PaperLib.Optimization.IsThreeBlockGSSeq.apply_mid2_le_mid1`,
   `PaperLib.Optimization.IsThreeBlockGSSeq.apply_mid1_le`,
   `PaperLib.Optimization.IsThreeBlockGSSeq.apply_succ_le`,
   `PaperLib.Optimization.IsThreeBlockGSSeq.antitone_obj`), and cluster-point existence
   (`PaperLib.Optimization.IsThreeBlockGSSeq.exists_mapClusterPt_of_isSeqCoerciveOn`).
2. **Tseng (2001, Theorem 4.1(c)) three-block optimality and stationarity**: blockwise global
   minimization and full objective convergence at cluster points on first-countable topological
   spaces (`T2Space` in blocks 2 and 3) with compact initial sublevel set and block-1 subproblem
   uniqueness (`PaperLib.Optimization.IsThreeBlockGSSeq.isMinOn_blocks_of_mapClusterPt`), joint
   first-order variational inequality stationarity on products of closed convex sets
   (`PaperLib.Optimization.fderiv_nonneg_of_isMinOn_threeBlocks`,
   `PaperLib.Optimization.IsThreeBlockGSSeq.fderiv_nonneg_of_mapClusterPt`), and full-sequence
   convergence under a unique cluster point or singleton stationary sublevel set
   (`PaperLib.Optimization.IsThreeBlockGSSeq.tendsto_of_unique_mapClusterPt`,
   `PaperLib.Optimization.IsThreeBlockGSSeq.tendsto_of_subsingleton_cluster`).

## Main declarations

- `PaperLib.Optimization.IsThreeBlockGSSeq`, `PaperLib.Optimization.isThreeBlockGSSeq_def`,
  `PaperLib.Optimization.isThreeBlockGSSeq_iff`, `PaperLib.Optimization.IsThreeBlockGSSeq.mem`,
  `PaperLib.Optimization.IsThreeBlockGSSeq.congr_on`,
  `PaperLib.Optimization.isThreeBlockGSSeq_congr_on`.
- `PaperLib.Optimization.IsThreeBlockGSSeq.apply_succ_le_mid2`,
  `PaperLib.Optimization.IsThreeBlockGSSeq.apply_mid2_le_mid1`,
  `PaperLib.Optimization.IsThreeBlockGSSeq.apply_mid1_le`,
  `PaperLib.Optimization.IsThreeBlockGSSeq.apply_succ_le_mid1`,
  `PaperLib.Optimization.IsThreeBlockGSSeq.apply_succ_le`,
  `PaperLib.Optimization.IsThreeBlockGSSeq.antitone_obj`,
  `PaperLib.Optimization.IsThreeBlockGSSeq.apply_le_init`.
- `PaperLib.Optimization.threeBlockGSStep`, `PaperLib.Optimization.threeBlockGSStep_def`,
  `PaperLib.Optimization.threeBlockGSSeq`, `PaperLib.Optimization.threeBlockGSSeq_def`,
  `PaperLib.Optimization.threeBlockGSSeq_zero`, `PaperLib.Optimization.threeBlockGSSeq_succ`,
  `PaperLib.Optimization.isThreeBlockGSSeq_threeBlockGSSeq`,
  `PaperLib.Optimization.exists_isThreeBlockGSSeq_of_isSeqCoerciveOn`,
  `PaperLib.Optimization.IsThreeBlockGSSeq.exists_mapClusterPt_of_isSeqCoerciveOn`.
- `PaperLib.Optimization.IsThreeBlockGSSeq.isMinOn_blocks_of_mapClusterPt`,
  `PaperLib.Optimization.fderiv_nonneg_of_isMinOn_threeBlocks`,
  `PaperLib.Optimization.IsThreeBlockGSSeq.fderiv_nonneg_of_mapClusterPt`,
  `PaperLib.Optimization.IsThreeBlockGSSeq.tendsto_of_unique_mapClusterPt`,
  `PaperLib.Optimization.IsThreeBlockGSSeq.tendsto_of_subsingleton_cluster`.

## References

- P. Tseng, *Convergence of a Block Coordinate Descent Method for Nondifferentiable Minimization*,
  J. Optim. Theory Appl. **109** (2001), no. 3, 475–494, DOI `10.1023/a:1017501703105`.
- L. Grippo and M. Sciandrone, *On the convergence of the block nonlinear Gauss–Seidel method
  under convex constraints*, Oper. Res. Lett. **26** (2000), no. 3, 127–136,
  DOI `10.1016/s0167-6377(99)00074-7`.
- M. J. D. Powell, *On search directions for minimization algorithms*, Math. Program. **4** (1973),
  193–201, DOI `10.1007/bf01584660`.
- D. P. Bertsekas, *Nonlinear Programming*, 2nd ed., Athena Scientific, 1999.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  DOI `10.1007/978-0-387-40065-5`.
- S. J. Wright, *Coordinate descent algorithms*, Math. Program. **151** (2015), 3–34,
  DOI `10.1007/s10107-015-0892-3`.
-/

public section

open Bornology Filter Set
open scoped Topology

namespace PaperLib.Optimization

/-! ### Three-block cyclic Gauss–Seidel iteration and monotone descent -/

section ThreeBlockGSBasic

variable {α₁ α₂ α₃ : Type*}

/-- Predicate characterizing a constrained three-block cyclic nonlinear Gauss–Seidel sequence
`x : ℕ → α₁ × α₂ × α₃` for `g : α₁ × α₂ × α₃ → ℝ` over `X₁ ×ˢ X₂ ×ˢ X₃`:
`x 0 ∈ X₁ ×ˢ X₂ ×ˢ X₃`, and at each step `k`, `(x (k + 1)).1 ∈ X₁` minimizes block 1 given
`((x k).2.1, (x k).2.2)`, `(x (k + 1)).2.1 ∈ X₂` minimizes block 2 given
`((x (k + 1)).1, (x k).2.2)`, and `(x (k + 1)).2.2 ∈ X₃` minimizes block 3 given
`((x (k + 1)).1, (x (k + 1)).2.1)`. -/
@[expose] def IsThreeBlockGSSeq (g : α₁ × α₂ × α₃ → ℝ) (X₁ : Set α₁) (X₂ : Set α₂) (X₃ : Set α₃)
    (x : ℕ → α₁ × α₂ × α₃) : Prop :=
  x 0 ∈ X₁ ×ˢ X₂ ×ˢ X₃ ∧
    ∀ k : ℕ,
      (x (k + 1)).1 ∈ X₁ ∧ IsMinOn (fun z₁ ↦ g (z₁, (x k).2.1, (x k).2.2)) X₁ (x (k + 1)).1 ∧
      (x (k + 1)).2.1 ∈ X₂ ∧
        IsMinOn (fun z₂ ↦ g ((x (k + 1)).1, z₂, (x k).2.2)) X₂ (x (k + 1)).2.1 ∧
      (x (k + 1)).2.2 ∈ X₃ ∧
        IsMinOn (fun z₃ ↦ g ((x (k + 1)).1, (x (k + 1)).2.1, z₃)) X₃ (x (k + 1)).2.2

/-- Definitional unfolding of `PaperLib.Optimization.IsThreeBlockGSSeq`. -/
theorem isThreeBlockGSSeq_def (g : α₁ × α₂ × α₃ → ℝ) (X₁ : Set α₁) (X₂ : Set α₂)
    (X₃ : Set α₃) (x : ℕ → α₁ × α₂ × α₃) :
    IsThreeBlockGSSeq g X₁ X₂ X₃ x ↔
      x 0 ∈ X₁ ×ˢ X₂ ×ˢ X₃ ∧
        ∀ k : ℕ,
          (x (k + 1)).1 ∈ X₁ ∧
            IsMinOn (fun z₁ ↦ g (z₁, (x k).2.1, (x k).2.2)) X₁ (x (k + 1)).1 ∧
          (x (k + 1)).2.1 ∈ X₂ ∧
            IsMinOn (fun z₂ ↦ g ((x (k + 1)).1, z₂, (x k).2.2)) X₂ (x (k + 1)).2.1 ∧
          (x (k + 1)).2.2 ∈ X₃ ∧
            IsMinOn (fun z₃ ↦ g ((x (k + 1)).1, (x (k + 1)).2.1, z₃)) X₃ (x (k + 1)).2.2 :=
  Iff.rfl

/-- Characterization of `PaperLib.Optimization.IsThreeBlockGSSeq`. -/
@[grind =]
theorem isThreeBlockGSSeq_iff {g : α₁ × α₂ × α₃ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {X₃ : Set α₃} {x : ℕ → α₁ × α₂ × α₃} :
    IsThreeBlockGSSeq g X₁ X₂ X₃ x ↔
      x 0 ∈ X₁ ×ˢ X₂ ×ˢ X₃ ∧
        ∀ k : ℕ,
          (x (k + 1)).1 ∈ X₁ ∧
            IsMinOn (fun z₁ ↦ g (z₁, (x k).2.1, (x k).2.2)) X₁ (x (k + 1)).1 ∧
          (x (k + 1)).2.1 ∈ X₂ ∧
            IsMinOn (fun z₂ ↦ g ((x (k + 1)).1, z₂, (x k).2.2)) X₂ (x (k + 1)).2.1 ∧
          (x (k + 1)).2.2 ∈ X₃ ∧
            IsMinOn (fun z₃ ↦ g ((x (k + 1)).1, (x (k + 1)).2.1, z₃)) X₃ (x (k + 1)).2.2 :=
  Iff.rfl

/-- Every iterate of a constrained three-block nonlinear Gauss–Seidel sequence lies in
`X₁ ×ˢ X₂ ×ˢ X₃`. -/
theorem IsThreeBlockGSSeq.mem {g : α₁ × α₂ × α₃ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {X₃ : Set α₃} {x : ℕ → α₁ × α₂ × α₃} (hx : IsThreeBlockGSSeq g X₁ X₂ X₃ x) (k : ℕ) :
    x k ∈ X₁ ×ˢ X₂ ×ˢ X₃ := by
  cases k with
  | zero => exact hx.1
  | succ k => exact ⟨(hx.2 k).1, (hx.2 k).2.2.1, (hx.2 k).2.2.2.2.1⟩

/-- `PaperLib.Optimization.IsThreeBlockGSSeq` is invariant under objective functions agreeing on
`X₁ ×ˢ X₂ ×ˢ X₃`. -/
theorem IsThreeBlockGSSeq.congr_on {g₁ g₂ : α₁ × α₂ × α₃ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {X₃ : Set α₃} {x : ℕ → α₁ × α₂ × α₃} (hx : IsThreeBlockGSSeq g₁ X₁ X₂ X₃ x)
    (heq : EqOn g₁ g₂ (X₁ ×ˢ X₂ ×ˢ X₃)) :
    IsThreeBlockGSSeq g₂ X₁ X₂ X₃ x := by
  refine ⟨hx.1, fun k ↦ ?_⟩
  obtain ⟨h1, hmin1, h2, hmin2, h3, hmin3⟩ := hx.2 k
  have hk2 : (x k).2.1 ∈ X₂ := (hx.mem k).2.1
  have hk3 : (x k).2.2 ∈ X₃ := (hx.mem k).2.2
  refine ⟨h1, isMinOn_iff.mpr fun z₁ hz₁ ↦ ?_, h2, isMinOn_iff.mpr fun z₂ hz₂ ↦ ?_,
    h3, isMinOn_iff.mpr fun z₃ hz₃ ↦ ?_⟩
  · change g₂ ((x (k + 1)).1, (x k).2.1, (x k).2.2) ≤ g₂ (z₁, (x k).2.1, (x k).2.2)
    rw [← heq (show ((x (k + 1)).1, (x k).2.1, (x k).2.2) ∈ X₁ ×ˢ X₂ ×ˢ X₃ from ⟨h1, hk2, hk3⟩),
      ← heq (show (z₁, (x k).2.1, (x k).2.2) ∈ X₁ ×ˢ X₂ ×ˢ X₃ from ⟨hz₁, hk2, hk3⟩)]
    exact isMinOn_iff.mp hmin1 z₁ hz₁
  · change g₂ ((x (k + 1)).1, (x (k + 1)).2.1, (x k).2.2) ≤
        g₂ ((x (k + 1)).1, z₂, (x k).2.2)
    rw [← heq (show ((x (k + 1)).1, (x (k + 1)).2.1, (x k).2.2) ∈ X₁ ×ˢ X₂ ×ˢ X₃ from
          ⟨h1, h2, hk3⟩),
      ← heq (show ((x (k + 1)).1, z₂, (x k).2.2) ∈ X₁ ×ˢ X₂ ×ˢ X₃ from ⟨h1, hz₂, hk3⟩)]
    exact isMinOn_iff.mp hmin2 z₂ hz₂
  · change g₂ ((x (k + 1)).1, (x (k + 1)).2.1, (x (k + 1)).2.2) ≤
        g₂ ((x (k + 1)).1, (x (k + 1)).2.1, z₃)
    rw [← heq (show ((x (k + 1)).1, (x (k + 1)).2.1, (x (k + 1)).2.2) ∈ X₁ ×ˢ X₂ ×ˢ X₃ from
          ⟨h1, h2, h3⟩),
      ← heq (show ((x (k + 1)).1, (x (k + 1)).2.1, z₃) ∈ X₁ ×ˢ X₂ ×ˢ X₃ from ⟨h1, h2, hz₃⟩)]
    exact isMinOn_iff.mp hmin3 z₃ hz₃

/-- Equivalence form of `PaperLib.Optimization.IsThreeBlockGSSeq.congr_on`. -/
theorem isThreeBlockGSSeq_congr_on {g₁ g₂ : α₁ × α₂ × α₃ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {X₃ : Set α₃} {x : ℕ → α₁ × α₂ × α₃} (heq : EqOn g₁ g₂ (X₁ ×ˢ X₂ ×ˢ X₃)) :
    IsThreeBlockGSSeq g₁ X₁ X₂ X₃ x ↔ IsThreeBlockGSSeq g₂ X₁ X₂ X₃ x :=
  ⟨fun h ↦ h.congr_on heq, fun h ↦ h.congr_on heq.symm⟩

/-- Third substep descent inequality (block 3 update):
`g (x (k + 1)) ≤ g ((x (k + 1)).1, (x (k + 1)).2.1, (x k).2.2)`. -/
theorem IsThreeBlockGSSeq.apply_succ_le_mid2 {g : α₁ × α₂ × α₃ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {X₃ : Set α₃} {x : ℕ → α₁ × α₂ × α₃} (hx : IsThreeBlockGSSeq g X₁ X₂ X₃ x) (k : ℕ) :
    g (x (k + 1)) ≤ g ((x (k + 1)).1, (x (k + 1)).2.1, (x k).2.2) :=
  isMinOn_iff.mp (hx.2 k).2.2.2.2.2 (x k).2.2 (hx.mem k).2.2

/-- Second substep descent inequality (block 2 update):
`g ((x (k + 1)).1, (x (k + 1)).2.1, (x k).2.2) ≤ g ((x (k + 1)).1, (x k).2.1, (x k).2.2)`. -/
theorem IsThreeBlockGSSeq.apply_mid2_le_mid1 {g : α₁ × α₂ × α₃ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {X₃ : Set α₃} {x : ℕ → α₁ × α₂ × α₃} (hx : IsThreeBlockGSSeq g X₁ X₂ X₃ x) (k : ℕ) :
    g ((x (k + 1)).1, (x (k + 1)).2.1, (x k).2.2) ≤ g ((x (k + 1)).1, (x k).2.1, (x k).2.2) :=
  isMinOn_iff.mp (hx.2 k).2.2.2.1 (x k).2.1 (hx.mem k).2.1

/-- First substep descent inequality (block 1 update):
`g ((x (k + 1)).1, (x k).2.1, (x k).2.2) ≤ g (x k)`. -/
theorem IsThreeBlockGSSeq.apply_mid1_le {g : α₁ × α₂ × α₃ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {X₃ : Set α₃} {x : ℕ → α₁ × α₂ × α₃} (hx : IsThreeBlockGSSeq g X₁ X₂ X₃ x) (k : ℕ) :
    g ((x (k + 1)).1, (x k).2.1, (x k).2.2) ≤ g (x k) :=
  isMinOn_iff.mp (hx.2 k).2.1 (x k).1 (hx.mem k).1

/-- Combined blocks 2 and 3 descent inequality:
`g (x (k + 1)) ≤ g ((x (k + 1)).1, (x k).2.1, (x k).2.2)`. -/
theorem IsThreeBlockGSSeq.apply_succ_le_mid1 {g : α₁ × α₂ × α₃ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {X₃ : Set α₃} {x : ℕ → α₁ × α₂ × α₃} (hx : IsThreeBlockGSSeq g X₁ X₂ X₃ x) (k : ℕ) :
    g (x (k + 1)) ≤ g ((x (k + 1)).1, (x k).2.1, (x k).2.2) :=
  (hx.apply_succ_le_mid2 k).trans (hx.apply_mid2_le_mid1 k)

/-- Full-step monotone descent inequality: `g (x (k + 1)) ≤ g (x k)`. -/
theorem IsThreeBlockGSSeq.apply_succ_le {g : α₁ × α₂ × α₃ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {X₃ : Set α₃} {x : ℕ → α₁ × α₂ × α₃} (hx : IsThreeBlockGSSeq g X₁ X₂ X₃ x) (k : ℕ) :
    g (x (k + 1)) ≤ g (x k) :=
  (hx.apply_succ_le_mid1 k).trans (hx.apply_mid1_le k)

/-- The objective sequence `fun k ↦ g (x k)` along any constrained three-block nonlinear
Gauss–Seidel sequence is antitone. -/
theorem IsThreeBlockGSSeq.antitone_obj {g : α₁ × α₂ × α₃ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {X₃ : Set α₃} {x : ℕ → α₁ × α₂ × α₃} (hx : IsThreeBlockGSSeq g X₁ X₂ X₃ x) :
    Antitone (fun k ↦ g (x k)) :=
  antitone_nat_of_succ_le hx.apply_succ_le

/-- Every objective value along a constrained three-block nonlinear Gauss–Seidel sequence is
bounded above by `g (x 0)`. -/
theorem IsThreeBlockGSSeq.apply_le_init {g : α₁ × α₂ × α₃ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {X₃ : Set α₃} {x : ℕ → α₁ × α₂ × α₃} (hx : IsThreeBlockGSSeq g X₁ X₂ X₃ x) (k : ℕ) :
    g (x k) ≤ g (x 0) :=
  hx.antitone_obj (Nat.zero_le k)

/-- Single-step classical update operator for constrained three-block cyclic Gauss–Seidel:
sequentially minimizes over `X₁`, then `X₂`, then `X₃` (falling back to the current block
coordinate if no minimizer exists). -/
@[expose] noncomputable def threeBlockGSStep (g : α₁ × α₂ × α₃ → ℝ) (X₁ : Set α₁) (X₂ : Set α₂)
    (X₃ : Set α₃) (p : α₁ × α₂ × α₃) : α₁ × α₂ × α₃ :=
  let z₁ :=
    @dite α₁ (∃ z₁ ∈ X₁, IsMinOn (fun z ↦ g (z, p.2.1, p.2.2)) X₁ z₁)
      (Classical.propDecidable _) (fun h₁ ↦ h₁.choose) (fun _ ↦ p.1)
  let z₂ :=
    @dite α₂ (∃ z₂ ∈ X₂, IsMinOn (fun z ↦ g (z₁, z, p.2.2)) X₂ z₂)
      (Classical.propDecidable _) (fun h₂ ↦ h₂.choose) (fun _ ↦ p.2.1)
  let z₃ :=
    @dite α₃ (∃ z₃ ∈ X₃, IsMinOn (fun z ↦ g (z₁, z₂, z)) X₃ z₃)
      (Classical.propDecidable _) (fun h₃ ↦ h₃.choose) (fun _ ↦ p.2.2)
  (z₁, z₂, z₃)

/-- Definitional unfolding of `PaperLib.Optimization.threeBlockGSStep`. -/
theorem threeBlockGSStep_def (g : α₁ × α₂ × α₃ → ℝ) (X₁ : Set α₁) (X₂ : Set α₂)
    (X₃ : Set α₃) (p : α₁ × α₂ × α₃) :
    threeBlockGSStep g X₁ X₂ X₃ p =
      let z₁ :=
        @dite α₁ (∃ z₁ ∈ X₁, IsMinOn (fun z ↦ g (z, p.2.1, p.2.2)) X₁ z₁)
          (Classical.propDecidable _) (fun h₁ ↦ h₁.choose) (fun _ ↦ p.1)
      let z₂ :=
        @dite α₂ (∃ z₂ ∈ X₂, IsMinOn (fun z ↦ g (z₁, z, p.2.2)) X₂ z₂)
          (Classical.propDecidable _) (fun h₂ ↦ h₂.choose) (fun _ ↦ p.2.1)
      let z₃ :=
        @dite α₃ (∃ z₃ ∈ X₃, IsMinOn (fun z ↦ g (z₁, z₂, z)) X₃ z₃)
          (Classical.propDecidable _) (fun h₃ ↦ h₃.choose) (fun _ ↦ p.2.2)
      (z₁, z₂, z₃) :=
  rfl

/-- Classical sequence constructor for constrained three-block cyclic Gauss–Seidel starting from
`x₀ : α₁ × α₂ × α₃`. -/
@[expose] noncomputable def threeBlockGSSeq (g : α₁ × α₂ × α₃ → ℝ) (X₁ : Set α₁) (X₂ : Set α₂)
    (X₃ : Set α₃) (x₀ : α₁ × α₂ × α₃) : ℕ → α₁ × α₂ × α₃
  | 0 => x₀
  | k + 1 => threeBlockGSStep g X₁ X₂ X₃ (threeBlockGSSeq g X₁ X₂ X₃ x₀ k)

/-- Definitional unfolding of `PaperLib.Optimization.threeBlockGSSeq`. -/
theorem threeBlockGSSeq_def (g : α₁ × α₂ × α₃ → ℝ) (X₁ : Set α₁) (X₂ : Set α₂)
    (X₃ : Set α₃) (x₀ : α₁ × α₂ × α₃) :
    threeBlockGSSeq g X₁ X₂ X₃ x₀ =
      Nat.rec x₀ (fun _ p ↦ threeBlockGSStep g X₁ X₂ X₃ p) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (threeBlockGSStep g X₁ X₂ X₃) ih

/-- Initial iterate of `PaperLib.Optimization.threeBlockGSSeq`. -/
@[simp, grind =]
theorem threeBlockGSSeq_zero (g : α₁ × α₂ × α₃ → ℝ) (X₁ : Set α₁) (X₂ : Set α₂)
    (X₃ : Set α₃) (x₀ : α₁ × α₂ × α₃) :
    threeBlockGSSeq g X₁ X₂ X₃ x₀ 0 = x₀ :=
  rfl

/-- Successor recurrence of `PaperLib.Optimization.threeBlockGSSeq`. -/
@[simp, grind =]
theorem threeBlockGSSeq_succ (g : α₁ × α₂ × α₃ → ℝ) (X₁ : Set α₁) (X₂ : Set α₂)
    (X₃ : Set α₃) (x₀ : α₁ × α₂ × α₃) (k : ℕ) :
    threeBlockGSSeq g X₁ X₂ X₃ x₀ (k + 1) =
      threeBlockGSStep g X₁ X₂ X₃ (threeBlockGSSeq g X₁ X₂ X₃ x₀ k) :=
  rfl

/-- Whenever every block slice subproblem over `X₁`, `X₂`, and `X₃` admits a minimizer and
`x₀ ∈ X₁ ×ˢ X₂ ×ˢ X₃`, `PaperLib.Optimization.threeBlockGSSeq g X₁ X₂ X₃ x₀` is a valid
`PaperLib.Optimization.IsThreeBlockGSSeq`. -/
theorem isThreeBlockGSSeq_threeBlockGSSeq {g : α₁ × α₂ × α₃ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂}
    {X₃ : Set α₃} {x₀ : α₁ × α₂ × α₃} (hx₀ : x₀ ∈ X₁ ×ˢ X₂ ×ˢ X₃)
    (hmin₁ : ∀ p₂ ∈ X₂, ∀ p₃ ∈ X₃, ∃ z₁ ∈ X₁, IsMinOn (fun z ↦ g (z, p₂, p₃)) X₁ z₁)
    (hmin₂ : ∀ p₁ ∈ X₁, ∀ p₃ ∈ X₃, ∃ z₂ ∈ X₂, IsMinOn (fun z ↦ g (p₁, z, p₃)) X₂ z₂)
    (hmin₃ : ∀ p₁ ∈ X₁, ∀ p₂ ∈ X₂, ∃ z₃ ∈ X₃, IsMinOn (fun z ↦ g (p₁, p₂, z)) X₃ z₃) :
    IsThreeBlockGSSeq g X₁ X₂ X₃ (threeBlockGSSeq g X₁ X₂ X₃ x₀) := by
  have hstep : ∀ p ∈ X₁ ×ˢ X₂ ×ˢ X₃,
      let q := threeBlockGSStep g X₁ X₂ X₃ p
      q.1 ∈ X₁ ∧ IsMinOn (fun z₁ ↦ g (z₁, p.2.1, p.2.2)) X₁ q.1 ∧
      q.2.1 ∈ X₂ ∧ IsMinOn (fun z₂ ↦ g (q.1, z₂, p.2.2)) X₂ q.2.1 ∧
      q.2.2 ∈ X₃ ∧ IsMinOn (fun z₃ ↦ g (q.1, q.2.1, z₃)) X₃ q.2.2 := by
    intro p hp
    dsimp only [threeBlockGSStep]
    set z₁ :=
      @dite α₁ (∃ z₁ ∈ X₁, IsMinOn (fun z ↦ g (z, p.2.1, p.2.2)) X₁ z₁)
        (Classical.propDecidable _) (fun h₁ ↦ h₁.choose) (fun _ ↦ p.1)
    have hz₁ : z₁ ∈ X₁ ∧ IsMinOn (fun z ↦ g (z, p.2.1, p.2.2)) X₁ z₁ := by
      dsimp only [z₁]
      split_ifs with h₁
      · exact h₁.choose_spec
      · exact absurd (hmin₁ p.2.1 hp.2.1 p.2.2 hp.2.2) h₁
    set z₂ :=
      @dite α₂ (∃ z₂ ∈ X₂, IsMinOn (fun z ↦ g (z₁, z, p.2.2)) X₂ z₂)
        (Classical.propDecidable _) (fun h₂ ↦ h₂.choose) (fun _ ↦ p.2.1)
    have hz₂ : z₂ ∈ X₂ ∧ IsMinOn (fun z ↦ g (z₁, z, p.2.2)) X₂ z₂ := by
      dsimp only [z₂]
      split_ifs with h₂
      · exact h₂.choose_spec
      · exact absurd (hmin₂ z₁ hz₁.1 p.2.2 hp.2.2) h₂
    set z₃ :=
      @dite α₃ (∃ z₃ ∈ X₃, IsMinOn (fun z ↦ g (z₁, z₂, z)) X₃ z₃)
        (Classical.propDecidable _) (fun h₃ ↦ h₃.choose) (fun _ ↦ p.2.2)
    have hz₃ : z₃ ∈ X₃ ∧ IsMinOn (fun z ↦ g (z₁, z₂, z)) X₃ z₃ := by
      dsimp only [z₃]
      split_ifs with h₃
      · exact h₃.choose_spec
      · exact absurd (hmin₃ z₁ hz₁.1 z₂ hz₂.1) h₃
    exact ⟨hz₁.1, hz₁.2, hz₂.1, hz₂.2, hz₃.1, hz₃.2⟩
  have hmem : ∀ k, threeBlockGSSeq g X₁ X₂ X₃ x₀ k ∈ X₁ ×ˢ X₂ ×ˢ X₃ := by
    intro k
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      obtain ⟨h1, -, h2, -, h3, -⟩ := hstep _ ih
      exact ⟨h1, h2, h3⟩
  exact ⟨hx₀, fun k ↦ hstep _ (hmem k)⟩

end ThreeBlockGSBasic

section ThreeBlockGSProper

variable {E₁ E₂ E₃ : Type*}
  [NormedAddCommGroup E₁] [ProperSpace E₁]
  [NormedAddCommGroup E₂] [ProperSpace E₂]
  [NormedAddCommGroup E₃] [ProperSpace E₃]

/-- On proper normed groups `E₁, E₂, E₃`, if `X₁, X₂, X₃` are closed and `g` is continuous and
sequentially coercive on `X₁ ×ˢ X₂ ×ˢ X₃`, then every initial point `x₀ ∈ X₁ ×ˢ X₂ ×ˢ X₃`
generates a constrained three-block cyclic Gauss–Seidel sequence via
`PaperLib.Optimization.threeBlockGSSeq`. -/
theorem exists_isThreeBlockGSSeq_of_isSeqCoerciveOn {g : E₁ × E₂ × E₃ → ℝ}
    {X₁ : Set E₁} {X₂ : Set E₂} {X₃ : Set E₃}
    (hX₁ : IsClosed X₁) (hX₂ : IsClosed X₂) (hX₃ : IsClosed X₃)
    (hcont : ContinuousOn g (X₁ ×ˢ X₂ ×ˢ X₃))
    (hcoerc : IsSeqCoerciveOn g (X₁ ×ˢ X₂ ×ˢ X₃))
    {x₀ : E₁ × E₂ × E₃} (hx₀ : x₀ ∈ X₁ ×ˢ X₂ ×ˢ X₃) :
    IsThreeBlockGSSeq g X₁ X₂ X₃ (threeBlockGSSeq g X₁ X₂ X₃ x₀) := by
  refine isThreeBlockGSSeq_threeBlockGSSeq hx₀
    (fun p₂ hp₂ p₃ hp₃ ↦ ?_) (fun p₁ hp₁ p₃ hp₃ ↦ ?_) (fun p₁ hp₁ p₂ hp₂ ↦ ?_)
  · have hcoerc₁ : IsSeqCoerciveOn (fun z₁ ↦ g (z₁, p₂, p₃)) X₁ := by
      intro z hz hnorm
      refine hcoerc (fun k ↦ (z k, p₂, p₃)) (fun k ↦ ⟨hz k, hp₂, hp₃⟩) ?_
      exact tendsto_atTop_mono (fun k ↦ le_max_left ‖z k‖ ‖(p₂, p₃)‖) hnorm
    have hcont₁ : ContinuousOn (fun z₁ ↦ g (z₁, p₂, p₃)) X₁ :=
      hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun z₁ hz₁ ↦ ⟨hz₁, hp₂, hp₃⟩
    exact hcoerc₁.exists_isMinOn hX₁ ⟨x₀.1, hx₀.1⟩ hcont₁
  · have hcoerc₂ : IsSeqCoerciveOn (fun z₂ ↦ g (p₁, z₂, p₃)) X₂ := by
      intro z hz hnorm
      refine hcoerc (fun k ↦ (p₁, z k, p₃)) (fun k ↦ ⟨hp₁, hz k, hp₃⟩) ?_
      exact tendsto_atTop_mono
        (fun k ↦ (le_max_left ‖z k‖ ‖p₃‖).trans (le_max_right ‖p₁‖ _)) hnorm
    have hcont₂ : ContinuousOn (fun z₂ ↦ g (p₁, z₂, p₃)) X₂ :=
      hcont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
        fun z₂ hz₂ ↦ ⟨hp₁, hz₂, hp₃⟩
    exact hcoerc₂.exists_isMinOn hX₂ ⟨x₀.2.1, hx₀.2.1⟩ hcont₂
  · have hcoerc₃ : IsSeqCoerciveOn (fun z₃ ↦ g (p₁, p₂, z₃)) X₃ := by
      intro z hz hnorm
      refine hcoerc (fun k ↦ (p₁, p₂, z k)) (fun k ↦ ⟨hp₁, hp₂, hz k⟩) ?_
      exact tendsto_atTop_mono
        (fun k ↦ (le_max_right ‖p₂‖ ‖z k‖).trans (le_max_right ‖p₁‖ _)) hnorm
    have hcont₃ : ContinuousOn (fun z₃ ↦ g (p₁, p₂, z₃)) X₃ :=
      hcont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        fun z₃ hz₃ ↦ ⟨hp₁, hp₂, hz₃⟩
    exact hcoerc₃.exists_isMinOn hX₃ ⟨x₀.2.2, hx₀.2.2⟩ hcont₃

/-- On proper normed groups `E₁, E₂, E₃`, if `X₁, X₂, X₃` are closed and `g` is continuous and
sequentially coercive on `X₁ ×ˢ X₂ ×ˢ X₃`, then every constrained three-block cyclic
Gauss–Seidel sequence admits at least one cluster point `xBar ∈ X₁ ×ˢ X₂ ×ˢ X₃`. -/
theorem IsThreeBlockGSSeq.exists_mapClusterPt_of_isSeqCoerciveOn {g : E₁ × E₂ × E₃ → ℝ}
    {X₁ : Set E₁} {X₂ : Set E₂} {X₃ : Set E₃} {x : ℕ → E₁ × E₂ × E₃}
    (hx : IsThreeBlockGSSeq g X₁ X₂ X₃ x)
    (hX₁ : IsClosed X₁) (hX₂ : IsClosed X₂) (hX₃ : IsClosed X₃)
    (hcont : ContinuousOn g (X₁ ×ˢ X₂ ×ˢ X₃))
    (hcoerc : IsSeqCoerciveOn g (X₁ ×ˢ X₂ ×ˢ X₃)) :
    ∃ xBar ∈ X₁ ×ˢ X₂ ×ˢ X₃, MapClusterPt xBar atTop x := by
  have hcomp : IsCompact {p ∈ X₁ ×ˢ X₂ ×ˢ X₃ | g p ≤ g (x 0)} :=
    hcoerc.isCompact_sublevel (hX₁.prod (hX₂.prod hX₃)) hcont (g (x 0))
  have hmem : ∀ k, x k ∈ {p ∈ X₁ ×ˢ X₂ ×ˢ X₃ | g p ≤ g (x 0)} :=
    fun k ↦ ⟨hx.mem k, hx.apply_le_init k⟩
  obtain ⟨xBar, hxBarL, ns, hns, hlim⟩ := hcomp.tendsto_subseq hmem
  exact ⟨xBar, hxBarL.1, MapClusterPt.of_comp hns.tendsto_atTop hlim.mapClusterPt⟩

end ThreeBlockGSProper

/-! ### Tseng (2001) Theorem 4.1(c) for three blocks with uniqueness only in block 1 -/

section TsengThreeBlock

/-- **Tseng (2001, Theorem 4.1(c)) Three-Block Optimality at Cluster Points**:
on first-countable topological spaces with `T2Space` in blocks 2 and 3, closed constraint sets
`X₁, X₂, X₃`, continuous objective `g` on `X₁ ×ˢ X₂ ×ˢ X₃`, compact initial sublevel set, and
uniqueness of minimizers **only in block 1**, every cluster point `xBar` of a three-block cyclic
Gauss–Seidel sequence `x` satisfies `xBar ∈ X₁ ×ˢ X₂ ×ˢ X₃`, `g (x k) → g xBar`, and blockwise
global optimality in all three blocks `1, 2, 3`. -/
theorem IsThreeBlockGSSeq.isMinOn_blocks_of_mapClusterPt
    {α₁ α₂ α₃ : Type*} [TopologicalSpace α₁] [TopologicalSpace α₂] [TopologicalSpace α₃]
    [FirstCountableTopology α₁] [FirstCountableTopology α₂] [FirstCountableTopology α₃]
    [T2Space α₂] [T2Space α₃]
    {g : α₁ × α₂ × α₃ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂} {X₃ : Set α₃}
    {x : ℕ → α₁ × α₂ × α₃} {xBar : α₁ × α₂ × α₃}
    (hx : IsThreeBlockGSSeq g X₁ X₂ X₃ x)
    (hX₁ : IsClosed X₁) (hX₂ : IsClosed X₂) (hX₃ : IsClosed X₃)
    (hcont : ContinuousOn g (X₁ ×ˢ X₂ ×ˢ X₃))
    (hcomp : IsCompact {p ∈ X₁ ×ˢ X₂ ×ˢ X₃ | g p ≤ g (x 0)})
    (huniq₁ : ∀ p₂ ∈ X₂, ∀ p₃ ∈ X₃, ∀ z ∈ X₁, ∀ z' ∈ X₁,
      IsMinOn (fun b ↦ g (b, p₂, p₃)) X₁ z →
      IsMinOn (fun b ↦ g (b, p₂, p₃)) X₁ z' → z = z')
    (hcluster : MapClusterPt xBar atTop x) :
    xBar ∈ X₁ ×ˢ X₂ ×ˢ X₃ ∧
      Tendsto (fun k ↦ g (x k)) atTop (𝓝 (g xBar)) ∧
      IsMinOn (fun z₁ ↦ g (z₁, xBar.2.1, xBar.2.2)) X₁ xBar.1 ∧
      IsMinOn (fun z₂ ↦ g (xBar.1, z₂, xBar.2.2)) X₂ xBar.2.1 ∧
      IsMinOn (fun z₃ ↦ g (xBar.1, xBar.2.1, z₃)) X₃ xBar.2.2 := by
  obtain ⟨ns, hns, hlim⟩ := hcluster.tendsto_subseq
  have hX_cl : IsClosed (X₁ ×ˢ X₂ ×ˢ X₃) := hX₁.prod (hX₂.prod hX₃)
  have hxBar : xBar ∈ X₁ ×ˢ X₂ ×ˢ X₃ :=
    hX_cl.mem_of_tendsto hlim (Eventually.of_forall fun j ↦ hx.mem (ns j))
  have hg_sub : Tendsto (fun j ↦ g (x (ns j))) atTop (𝓝 (g xBar)) :=
    (hcont xBar hxBar).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun j ↦ hx.mem (ns j)⟩)
  have hg_ge : ∀ k, g xBar ≤ g (x k) := fun k ↦
    le_of_tendsto hg_sub <| eventually_atTop.mpr ⟨k, fun j hj ↦
      hx.antitone_obj (hj.trans (hns.id_le j))⟩
  have hg_full : Tendsto (fun k ↦ g (x k)) atTop (𝓝 (g xBar)) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le (hg_ge k),
      fun b hb ↦ ?_⟩
    obtain ⟨j₀, hj₀⟩ := (hg_sub.eventually (Iio_mem_nhds hb)).exists
    exact eventually_atTop.mpr ⟨ns j₀, fun k hk ↦ (hx.antitone_obj hk).trans_lt hj₀⟩
  have hmin₃ : IsMinOn (fun z₃ ↦ g (xBar.1, xBar.2.1, z₃)) X₃ xBar.2.2 := by
    refine isMinOn_iff.mpr fun z₃ hz₃ ↦ ?_
    have hineq : ∀ j, g (x (ns (j + 1))) ≤
        g ((x (ns (j + 1))).1, (x (ns (j + 1))).2.1, z₃) := fun j ↦ by
      have hpos : 0 < ns (j + 1) :=
        (Nat.zero_le (ns 0)).trans_lt (hns (Nat.zero_lt_succ j))
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hm]
      exact isMinOn_iff.mp (hx.2 m).2.2.2.2.2 z₃ hz₃
    have hlim_succ : Tendsto (fun j ↦ x (ns (j + 1))) atTop (𝓝 xBar) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have hg_sub_succ : Tendsto (fun j ↦ g (x (ns (j + 1)))) atTop (𝓝 (g xBar)) :=
      hg_sub.comp (tendsto_add_atTop_nat 1)
    have hpair : Tendsto (fun j ↦ ((x (ns (j + 1))).1, (x (ns (j + 1))).2.1, z₃)) atTop
        (𝓝[X₁ ×ˢ X₂ ×ˢ X₃] (xBar.1, xBar.2.1, z₃)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hlim_succ.fst_nhds.prodMk_nhds
            (hlim_succ.snd_nhds.fst_nhds.prodMk_nhds tendsto_const_nhds),
          Eventually.of_forall fun j ↦
            ⟨(hx.mem (ns (j + 1))).1, (hx.mem (ns (j + 1))).2.1, hz₃⟩⟩
    exact le_of_tendsto_of_tendsto hg_sub_succ
      ((hcont (xBar.1, xBar.2.1, z₃) ⟨hxBar.1, hxBar.2.1, hz₃⟩).tendsto.comp hpair)
      (Eventually.of_forall hineq)
  let y : ℕ → α₁ × α₂ × α₃ := fun j ↦ ((x (ns j + 1)).1, (x (ns j)).2.1, (x (ns j)).2.2)
  have hy_mem : ∀ j, y j ∈ {p ∈ X₁ ×ˢ X₂ ×ˢ X₃ | g p ≤ g (x 0)} := fun j ↦
    ⟨⟨(hx.2 (ns j)).1, (hx.mem (ns j)).2.1, (hx.mem (ns j)).2.2⟩,
      (hx.apply_mid1_le (ns j)).trans (hx.apply_le_init (ns j))⟩
  have hy_lim : Tendsto y atTop (𝓝 xBar) := by
    refine Filter.tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
    obtain ⟨pTilde, hpTildeL, ψ, hψ, hpTilde_lim⟩ := hcomp.tendsto_subseq fun r ↦ hy_mem (φ r)
    refine ⟨ψ, ?_⟩
    have hcomp_idx : Tendsto (fun k ↦ φ (ψ k)) atTop atTop := hφ.comp hψ.tendsto_atTop
    have hx_sub : Tendsto (fun k ↦ x (ns (φ (ψ k)))) atTop (𝓝 xBar) := hlim.comp hcomp_idx
    have hp21 : pTilde.2.1 = xBar.2.1 :=
      tendsto_nhds_unique hpTilde_lim.snd_nhds.fst_nhds hx_sub.snd_nhds.fst_nhds
    have hp22 : pTilde.2.2 = xBar.2.2 :=
      tendsto_nhds_unique hpTilde_lim.snd_nhds.snd_nhds hx_sub.snd_nhds.snd_nhds
    have hg_y_lim1 : Tendsto (fun k ↦ g (y (φ (ψ k)))) atTop (𝓝 (g pTilde)) :=
      (hcont pTilde hpTildeL.1).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hpTilde_lim,
          Eventually.of_forall fun k ↦ (hy_mem (φ (ψ k))).1⟩)
    have hg_lo : Tendsto (fun k ↦ g (x (ns (φ (ψ k)) + 1))) atTop (𝓝 (g xBar)) :=
      hg_full.comp ((tendsto_add_atTop_nat 1).comp (hns.tendsto_atTop.comp hcomp_idx))
    have hg_hi : Tendsto (fun k ↦ g (x (ns (φ (ψ k))))) atTop (𝓝 (g xBar)) :=
      hg_full.comp (hns.tendsto_atTop.comp hcomp_idx)
    have hg_y_lim2 : Tendsto (fun k ↦ g (y (φ (ψ k)))) atTop (𝓝 (g xBar)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hg_lo hg_hi
        (fun k ↦ hx.apply_succ_le_mid1 (ns (φ (ψ k))))
        (fun k ↦ hx.apply_mid1_le (ns (φ (ψ k))))
    have hg_pTilde : g pTilde = g xBar := tendsto_nhds_unique hg_y_lim1 hg_y_lim2
    have hpTilde_eq : pTilde = (pTilde.1, xBar.2.1, xBar.2.2) :=
      Prod.ext rfl (Prod.ext hp21 hp22)
    have hmin_pTilde : IsMinOn (fun b ↦ g (b, xBar.2.1, xBar.2.2)) X₁ pTilde.1 := by
      refine isMinOn_iff.mpr fun z₁ hz₁ ↦ ?_
      have hineq : ∀ k, g (y (φ (ψ k))) ≤
          g (z₁, (x (ns (φ (ψ k)))).2.1, (x (ns (φ (ψ k)))).2.2) := fun k ↦
        isMinOn_iff.mp (hx.2 (ns (φ (ψ k)))).2.1 z₁ hz₁
      have hpair : Tendsto (fun k ↦ (z₁, (x (ns (φ (ψ k)))).2.1, (x (ns (φ (ψ k)))).2.2))
          atTop (𝓝[X₁ ×ˢ X₂ ×ˢ X₃] (z₁, xBar.2.1, xBar.2.2)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨tendsto_const_nhds.prodMk_nhds
              (hx_sub.snd_nhds.fst_nhds.prodMk_nhds hx_sub.snd_nhds.snd_nhds),
            Eventually.of_forall fun k ↦
              ⟨hz₁, (hx.mem (ns (φ (ψ k)))).2.1, (hx.mem (ns (φ (ψ k)))).2.2⟩⟩
      have hlim_le := le_of_tendsto_of_tendsto hg_y_lim1
        ((hcont (z₁, xBar.2.1, xBar.2.2) ⟨hz₁, hxBar.2.1, hxBar.2.2⟩).tendsto.comp hpair)
        (Eventually.of_forall hineq)
      rw [← hpTilde_eq]
      exact hlim_le
    have hmin_xBar : IsMinOn (fun b ↦ g (b, xBar.2.1, xBar.2.2)) X₁ xBar.1 := by
      refine isMinOn_iff.mpr fun z₁ hz₁ ↦ ?_
      have h1 := isMinOn_iff.mp hmin_pTilde z₁ hz₁
      rw [← hpTilde_eq, hg_pTilde] at h1
      exact h1
    have hp1 : pTilde.1 = xBar.1 :=
      huniq₁ xBar.2.1 hxBar.2.1 xBar.2.2 hxBar.2.2 pTilde.1 hpTildeL.1.1 xBar.1 hxBar.1
        hmin_pTilde hmin_xBar
    have hpTilde_xBar : pTilde = xBar := Prod.ext hp1 (Prod.ext hp21 hp22)
    rw [hpTilde_xBar] at hpTilde_lim
    exact hpTilde_lim
  have hmin₁ : IsMinOn (fun z₁ ↦ g (z₁, xBar.2.1, xBar.2.2)) X₁ xBar.1 := by
    refine isMinOn_iff.mpr fun z₁ hz₁ ↦ ?_
    have hy_g : Tendsto (fun j ↦ g (y j)) atTop (𝓝 (g xBar)) :=
      (hcont xBar hxBar).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hy_lim, Eventually.of_forall fun j ↦ (hy_mem j).1⟩)
    have hineq : ∀ j, g (y j) ≤ g (z₁, (x (ns j)).2.1, (x (ns j)).2.2) := fun j ↦
      isMinOn_iff.mp (hx.2 (ns j)).2.1 z₁ hz₁
    have hpair : Tendsto (fun j ↦ (z₁, (x (ns j)).2.1, (x (ns j)).2.2)) atTop
        (𝓝[X₁ ×ˢ X₂ ×ˢ X₃] (z₁, xBar.2.1, xBar.2.2)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_const_nhds.prodMk_nhds
            (hlim.snd_nhds.fst_nhds.prodMk_nhds hlim.snd_nhds.snd_nhds),
          Eventually.of_forall fun j ↦ ⟨hz₁, (hx.mem (ns j)).2.1, (hx.mem (ns j)).2.2⟩⟩
    exact le_of_tendsto_of_tendsto hy_g
      ((hcont (z₁, xBar.2.1, xBar.2.2) ⟨hz₁, hxBar.2.1, hxBar.2.2⟩).tendsto.comp hpair)
      (Eventually.of_forall hineq)
  have hmin₂ : IsMinOn (fun z₂ ↦ g (xBar.1, z₂, xBar.2.2)) X₂ xBar.2.1 := by
    refine isMinOn_iff.mpr fun z₂ hz₂ ↦ ?_
    have hineq : ∀ j, g (x (ns j + 1)) ≤ g ((x (ns j + 1)).1, z₂, (x (ns j)).2.2) := fun j ↦
      (hx.apply_succ_le_mid2 (ns j)).trans (isMinOn_iff.mp (hx.2 (ns j)).2.2.2.1 z₂ hz₂)
    have hlim_lhs : Tendsto (fun j ↦ g (x (ns j + 1))) atTop (𝓝 (g xBar)) :=
      hg_full.comp ((tendsto_add_atTop_nat 1).comp hns.tendsto_atTop)
    have hpair : Tendsto (fun j ↦ ((x (ns j + 1)).1, z₂, (x (ns j)).2.2)) atTop
        (𝓝[X₁ ×ˢ X₂ ×ˢ X₃] (xBar.1, z₂, xBar.2.2)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hy_lim.fst_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hlim.snd_nhds.snd_nhds),
          Eventually.of_forall fun j ↦
            ⟨(hx.2 (ns j)).1, hz₂, (hx.mem (ns j)).2.2⟩⟩
    exact le_of_tendsto_of_tendsto hlim_lhs
      ((hcont (xBar.1, z₂, xBar.2.2) ⟨hxBar.1, hz₂, hxBar.2.2⟩).tendsto.comp hpair)
      (Eventually.of_forall hineq)
  exact ⟨hxBar, hg_full, hmin₁, hmin₂, hmin₃⟩

/-- Blockwise global optimality on convex sets `X₁, X₂, X₃` implies joint first-order variational
stationarity `0 ≤ fderiv ℝ g xBar (z - xBar)` when `g` is Fréchet differentiable at `xBar`. -/
theorem fderiv_nonneg_of_isMinOn_threeBlocks
    {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {g : E₁ × E₂ × E₃ → ℝ} {X₁ : Set E₁} {X₂ : Set E₂} {X₃ : Set E₃}
    {xBar : E₁ × E₂ × E₃} (hxBar : xBar ∈ X₁ ×ˢ X₂ ×ˢ X₃)
    (hX₁_conv : Convex ℝ X₁) (hX₂_conv : Convex ℝ X₂) (hX₃_conv : Convex ℝ X₃)
    (hmin₁ : IsMinOn (fun z₁ ↦ g (z₁, xBar.2.1, xBar.2.2)) X₁ xBar.1)
    (hmin₂ : IsMinOn (fun z₂ ↦ g (xBar.1, z₂, xBar.2.2)) X₂ xBar.2.1)
    (hmin₃ : IsMinOn (fun z₃ ↦ g (xBar.1, xBar.2.1, z₃)) X₃ xBar.2.2)
    (hdiff : DifferentiableAt ℝ g xBar) :
    ∀ z ∈ X₁ ×ˢ X₂ ×ˢ X₃, 0 ≤ fderiv ℝ g xBar (z - xBar) := by
  intro z hz
  have hf₁ : HasFDerivAt (fun z₁ : E₁ ↦ g (z₁, xBar.2.1, xBar.2.2))
      ((fderiv ℝ g xBar).comp (ContinuousLinearMap.inl ℝ E₁ (E₂ × E₃))) xBar.1 := by
    have hinj : HasFDerivAt (fun z₁ : E₁ ↦ (z₁, xBar.2.1, xBar.2.2))
        (ContinuousLinearMap.inl ℝ E₁ (E₂ × E₃)) xBar.1 :=
      (hasFDerivAt_id xBar.1).prodMk (hasFDerivAt_const (xBar.2.1, xBar.2.2) xBar.1)
    exact hdiff.hasFDerivAt.comp xBar.1 hinj
  have hf₂ : HasFDerivAt (fun z₂ : E₂ ↦ g (xBar.1, z₂, xBar.2.2))
      ((fderiv ℝ g xBar).comp
        ((ContinuousLinearMap.inr ℝ E₁ (E₂ × E₃)).comp (ContinuousLinearMap.inl ℝ E₂ E₃)))
      xBar.2.1 := by
    have hinj : HasFDerivAt (fun z₂ : E₂ ↦ (xBar.1, z₂, xBar.2.2))
        ((ContinuousLinearMap.inr ℝ E₁ (E₂ × E₃)).comp (ContinuousLinearMap.inl ℝ E₂ E₃))
        xBar.2.1 :=
      ((hasFDerivAt_const xBar.1 xBar.2.1).prodMk
        ((hasFDerivAt_id xBar.2.1).prodMk (hasFDerivAt_const xBar.2.2 xBar.2.1))).congr_fderiv
        (by ext <;> simp)
    exact hdiff.hasFDerivAt.comp xBar.2.1 hinj
  have hf₃ : HasFDerivAt (fun z₃ : E₃ ↦ g (xBar.1, xBar.2.1, z₃))
      ((fderiv ℝ g xBar).comp
        ((ContinuousLinearMap.inr ℝ E₁ (E₂ × E₃)).comp (ContinuousLinearMap.inr ℝ E₂ E₃)))
      xBar.2.2 := by
    have hinj : HasFDerivAt (fun z₃ : E₃ ↦ (xBar.1, xBar.2.1, z₃))
        ((ContinuousLinearMap.inr ℝ E₁ (E₂ × E₃)).comp (ContinuousLinearMap.inr ℝ E₂ E₃))
        xBar.2.2 :=
      ((hasFDerivAt_const xBar.1 xBar.2.2).prodMk
        ((hasFDerivAt_const xBar.2.1 xBar.2.2).prodMk (hasFDerivAt_id xBar.2.2))).congr_fderiv
        (by ext <;> simp)
    exact hdiff.hasFDerivAt.comp xBar.2.2 hinj
  have htan₁ : z.1 - xBar.1 ∈ posTangentConeAt X₁ xBar.1 :=
    sub_mem_posTangentConeAt_of_segment_subset (hX₁_conv.segment_subset hxBar.1 hz.1)
  have htan₂ : z.2.1 - xBar.2.1 ∈ posTangentConeAt X₂ xBar.2.1 :=
    sub_mem_posTangentConeAt_of_segment_subset (hX₂_conv.segment_subset hxBar.2.1 hz.2.1)
  have htan₃ : z.2.2 - xBar.2.2 ∈ posTangentConeAt X₃ xBar.2.2 :=
    sub_mem_posTangentConeAt_of_segment_subset (hX₃_conv.segment_subset hxBar.2.2 hz.2.2)
  have hge₁ : 0 ≤ fderiv ℝ g xBar (z.1 - xBar.1, 0, 0) :=
    hmin₁.isLocalMinOn.hasFDerivWithinAt_nonneg hf₁.hasFDerivWithinAt htan₁
  have hge₂ : 0 ≤ fderiv ℝ g xBar (0, z.2.1 - xBar.2.1, 0) :=
    hmin₂.isLocalMinOn.hasFDerivWithinAt_nonneg hf₂.hasFDerivWithinAt htan₂
  have hge₃ : 0 ≤ fderiv ℝ g xBar (0, 0, z.2.2 - xBar.2.2) :=
    hmin₃.isLocalMinOn.hasFDerivWithinAt_nonneg hf₃.hasFDerivWithinAt htan₃
  have hsplit : z - xBar =
      (z.1 - xBar.1, (0 : E₂), (0 : E₃)) +
        ((0 : E₁), z.2.1 - xBar.2.1, (0 : E₃)) +
        ((0 : E₁), (0 : E₂), z.2.2 - xBar.2.2) := by
    ext <;> simp
  rw [hsplit, map_add, map_add]
  exact add_nonneg (add_nonneg hge₁ hge₂) hge₃

/-- **Tseng (2001, Theorem 4.1(c)) Joint First-Order Stationarity**:
on normed spaces with closed convex sets `X₁, X₂, X₃`, continuous objective on `X₁ ×ˢ X₂ ×ˢ X₃`,
compact initial sublevel set, and uniqueness only in block 1, every cluster point `xBar` where
`g` is Fréchet differentiable satisfies `xBar ∈ X₁ ×ˢ X₂ ×ˢ X₃` and
`0 ≤ fderiv ℝ g xBar (z - xBar)` for all `z ∈ X₁ ×ˢ X₂ ×ˢ X₃`. -/
theorem IsThreeBlockGSSeq.fderiv_nonneg_of_mapClusterPt
    {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {g : E₁ × E₂ × E₃ → ℝ} {X₁ : Set E₁} {X₂ : Set E₂} {X₃ : Set E₃}
    {x : ℕ → E₁ × E₂ × E₃} {xBar : E₁ × E₂ × E₃}
    (hx : IsThreeBlockGSSeq g X₁ X₂ X₃ x)
    (hX₁_cl : IsClosed X₁) (hX₁_conv : Convex ℝ X₁)
    (hX₂_cl : IsClosed X₂) (hX₂_conv : Convex ℝ X₂)
    (hX₃_cl : IsClosed X₃) (hX₃_conv : Convex ℝ X₃)
    (hcont : ContinuousOn g (X₁ ×ˢ X₂ ×ˢ X₃))
    (hcomp : IsCompact {p ∈ X₁ ×ˢ X₂ ×ˢ X₃ | g p ≤ g (x 0)})
    (huniq₁ : ∀ p₂ ∈ X₂, ∀ p₃ ∈ X₃, ∀ z ∈ X₁, ∀ z' ∈ X₁,
      IsMinOn (fun b ↦ g (b, p₂, p₃)) X₁ z →
      IsMinOn (fun b ↦ g (b, p₂, p₃)) X₁ z' → z = z')
    (hcluster : MapClusterPt xBar atTop x)
    (hdiff : DifferentiableAt ℝ g xBar) :
    xBar ∈ X₁ ×ˢ X₂ ×ˢ X₃ ∧ ∀ z ∈ X₁ ×ˢ X₂ ×ˢ X₃, 0 ≤ fderiv ℝ g xBar (z - xBar) := by
  obtain ⟨hxBar, -, hmin₁, hmin₂, hmin₃⟩ :=
    hx.isMinOn_blocks_of_mapClusterPt hX₁_cl hX₂_cl hX₃_cl hcont hcomp huniq₁ hcluster
  exact ⟨hxBar,
    fderiv_nonneg_of_isMinOn_threeBlocks hxBar hX₁_conv hX₂_conv hX₃_conv hmin₁ hmin₂ hmin₃ hdiff⟩

/-- If `x` takes values in a compact sublevel set and `xBar` is the unique cluster point of `x`,
then the full sequence `x` converges to `xBar`. -/
theorem IsThreeBlockGSSeq.tendsto_of_unique_mapClusterPt
    {α₁ α₂ α₃ : Type*} [TopologicalSpace α₁] [TopologicalSpace α₂] [TopologicalSpace α₃]
    [FirstCountableTopology α₁] [FirstCountableTopology α₂] [FirstCountableTopology α₃]
    {g : α₁ × α₂ × α₃ → ℝ} {X₁ : Set α₁} {X₂ : Set α₂} {X₃ : Set α₃}
    {x : ℕ → α₁ × α₂ × α₃} {xBar : α₁ × α₂ × α₃}
    (hx : IsThreeBlockGSSeq g X₁ X₂ X₃ x)
    (hcomp : IsCompact {p ∈ X₁ ×ˢ X₂ ×ˢ X₃ | g p ≤ g (x 0)})
    (huniq : ∀ z, MapClusterPt z atTop x → z = xBar) :
    Tendsto x atTop (𝓝 xBar) := by
  refine Filter.tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  have hmem : ∀ r, x (φ r) ∈ {p ∈ X₁ ×ˢ X₂ ×ˢ X₃ | g p ≤ g (x 0)} := fun r ↦
    ⟨hx.mem (φ r), hx.apply_le_init (φ r)⟩
  obtain ⟨z, -, ψ, hψ, hlim⟩ := hcomp.tendsto_subseq hmem
  have hclust : MapClusterPt z atTop x :=
    MapClusterPt.of_comp (hφ.comp hψ.tendsto_atTop) hlim.mapClusterPt
  rw [huniq z hclust] at hlim
  exact ⟨ψ, hlim⟩

/-- Full-sequence convergence when the stationary set inside the initial sublevel set
`{p ∈ X₁ ×ˢ X₂ ×ˢ X₃ | g p ≤ g (x 0)}` is a singleton `{xBar}`. -/
theorem IsThreeBlockGSSeq.tendsto_of_subsingleton_cluster
    {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {g : E₁ × E₂ × E₃ → ℝ} {X₁ : Set E₁} {X₂ : Set E₂} {X₃ : Set E₃}
    {x : ℕ → E₁ × E₂ × E₃} {xBar : E₁ × E₂ × E₃}
    (hx : IsThreeBlockGSSeq g X₁ X₂ X₃ x)
    (hX₁_cl : IsClosed X₁) (hX₁_conv : Convex ℝ X₁)
    (hX₂_cl : IsClosed X₂) (hX₂_conv : Convex ℝ X₂)
    (hX₃_cl : IsClosed X₃) (hX₃_conv : Convex ℝ X₃)
    (hcont : ContinuousOn g (X₁ ×ˢ X₂ ×ˢ X₃))
    (hcomp : IsCompact {p ∈ X₁ ×ˢ X₂ ×ˢ X₃ | g p ≤ g (x 0)})
    (huniq₁ : ∀ p₂ ∈ X₂, ∀ p₃ ∈ X₃, ∀ z ∈ X₁, ∀ z' ∈ X₁,
      IsMinOn (fun b ↦ g (b, p₂, p₃)) X₁ z →
      IsMinOn (fun b ↦ g (b, p₂, p₃)) X₁ z' → z = z')
    (hdiff : ∀ z ∈ X₁ ×ˢ X₂ ×ˢ X₃, DifferentiableAt ℝ g z)
    (hstat : {z ∈ {p ∈ X₁ ×ˢ X₂ ×ˢ X₃ | g p ≤ g (x 0)} |
      ∀ w ∈ X₁ ×ˢ X₂ ×ˢ X₃, 0 ≤ fderiv ℝ g z (w - z)} = {xBar}) :
    Tendsto x atTop (𝓝 xBar) := by
  refine hx.tendsto_of_unique_mapClusterPt hcomp fun z hz ↦ ?_
  have hz_mem_L : z ∈ {p ∈ X₁ ×ˢ X₂ ×ˢ X₃ | g p ≤ g (x 0)} := by
    obtain ⟨ns, -, hlim⟩ := hz.tendsto_subseq
    exact hcomp.isClosed.mem_of_tendsto hlim
      (Eventually.of_forall fun j ↦ ⟨hx.mem (ns j), hx.apply_le_init (ns j)⟩)
  obtain ⟨-, hvi⟩ := hx.fderiv_nonneg_of_mapClusterPt hX₁_cl hX₁_conv hX₂_cl hX₂_conv
    hX₃_cl hX₃_conv hcont hcomp huniq₁ hz (hdiff z hz_mem_L.1)
  have hz_in : z ∈ {z ∈ {p ∈ X₁ ×ˢ X₂ ×ˢ X₃ | g p ≤ g (x 0)} |
      ∀ w ∈ X₁ ×ˢ X₂ ×ˢ X₃, 0 ≤ fderiv ℝ g z (w - z)} := ⟨hz_mem_L, hvi⟩
  rw [hstat] at hz_in
  exact hz_in

end TsengThreeBlock

/-! ### Coupled three-block convergence witness -/

section Witnesses

/-- **Positive coupled three-block convergence witness**: on
`Set.univ ×ˢ Set.Ici (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1` for
`g(x₁, x₂, x₃) = (x₁ + x₂ - 1) ^ 2 + (x₂ + x₃ - 3 / 2) ^ 2 + x₁ ^ 2 + x₂ ^ 2`, `g` is `C¹` and
sequentially coercive on `X₁ ×ˢ X₂ ×ˢ X₃`, block 1 has a unique global minimizer for every
`(x₂, x₃)`, the coupled geometric-decay trajectory
`x 0 = (0, 7 / 10, 1)`,
`x (k + 1) = (3 / 10 - (3 / 20) * (1 / 6) ^ k, 2 / 5 + (1 / 20) * (1 / 6) ^ k, 1)` satisfies
`PaperLib.Optimization.IsThreeBlockGSSeq` with strict initial descent
`g (x 2) < g (x 1) < g (x 0)`, and converges to `(3 / 10, 2 / 5, 1)`, where
`fderiv ℝ g (3 / 10, 2 / 5, 1) ≠ 0` while joint variational stationarity and global optimality
hold. -/
private theorem coupled_smooth_threeBlockGS_witness :
    let g : ℝ × ℝ × ℝ → ℝ :=
      fun p ↦ (p.1 + p.2.1 - 1) ^ 2 + (p.2.1 + p.2.2 - 3 / 2) ^ 2 + p.1 ^ 2 + p.2.1 ^ 2
    let X₁ : Set ℝ := univ
    let X₂ : Set ℝ := Ici 0
    let X₃ : Set ℝ := Icc 0 1
    let x : ℕ → ℝ × ℝ × ℝ := fun
      | 0 => (0, 7 / 10, 1)
      | k + 1 => (3 / 10 - (3 / 20) * (1 / 6 : ℝ) ^ k, 2 / 5 + (1 / 20) * (1 / 6 : ℝ) ^ k, 1)
    let xBar : ℝ × ℝ × ℝ := (3 / 10, 2 / 5, 1)
    ContDiff ℝ 1 g ∧
      IsSeqCoerciveOn g (X₁ ×ˢ X₂ ×ˢ X₃) ∧
      IsThreeBlockGSSeq g X₁ X₂ X₃ x ∧
      g (x 2) < g (x 1) ∧ g (x 1) < g (x 0) ∧
      Tendsto x atTop (𝓝 xBar) ∧
      fderiv ℝ g xBar ≠ 0 ∧
      (∀ z ∈ X₁ ×ˢ X₂ ×ˢ X₃, 0 ≤ fderiv ℝ g xBar (z - xBar)) ∧
      IsMinOn g (X₁ ×ˢ X₂ ×ˢ X₃) xBar := by
  intro g X₁ X₂ X₃ x xBar
  have hg_smooth : ContDiff ℝ 1 g := by
    have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ p.1) := contDiff_fst
    have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := contDiff_fst.comp contDiff_snd
    have h3 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := contDiff_snd.comp contDiff_snd
    have ha : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ (p.1 + p.2.1 - (1 : ℝ)) ^ 2) :=
      ((h1.add h2).sub contDiff_const).pow 2
    have hb : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ (p.2.1 + p.2.2 - (3 / 2 : ℝ)) ^ 2) :=
      ((h2.add h3).sub contDiff_const).pow 2
    exact ((ha.add hb).add (h1.pow 2)).add (h2.pow 2)
  have hcoerc : IsSeqCoerciveOn g (X₁ ×ˢ X₂ ×ˢ X₃) := by
    rw [isSeqCoerciveOn_iff_isBounded_sublevel]
    intro c
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max (Real.sqrt (max c 0)) 1, fun p ⟨hpX, hpc⟩ ↦ ?_⟩
    have hp1 : ‖p.1‖ ≤ Real.sqrt (max c 0) := by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      have hg1 : p.1 ^ 2 ≤ g p := by
        dsimp only [g]
        linarith [sq_nonneg (p.1 + p.2.1 - 1), sq_nonneg (p.2.1 + p.2.2 - 3 / 2),
          sq_nonneg p.2.1]
      exact (hg1.trans hpc).trans (le_max_left c 0)
    have hp2 : ‖p.2.1‖ ≤ Real.sqrt (max c 0) := by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      have hg2 : p.2.1 ^ 2 ≤ g p := by
        dsimp only [g]
        linarith [sq_nonneg (p.1 + p.2.1 - 1), sq_nonneg (p.2.1 + p.2.2 - 3 / 2),
          sq_nonneg p.1]
      exact (hg2.trans hpc).trans (le_max_left c 0)
    have hp3 : ‖p.2.2‖ ≤ 1 := by
      rw [Real.norm_of_nonneg hpX.2.2.1]
      exact hpX.2.2.2
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le (hp1.trans (le_max_left _ _))
      (max_le (hp2.trans (le_max_left _ _)) (hp3.trans (le_max_right _ _)))
  have hpow_le : ∀ k : ℕ, (1 / 6 : ℝ) ^ k ≤ 1 := fun k ↦
    pow_le_one₀ (by positivity) (by norm_num)
  have hpow_nonneg : ∀ k : ℕ, 0 ≤ (1 / 6 : ℝ) ^ k := fun k ↦ by positivity
  have hx2_nonneg : ∀ k : ℕ, 0 ≤ (x k).2.1 := by
    intro k
    cases k with
    | zero => dsimp only [x]; norm_num
    | succ k =>
      dsimp only [x]
      linarith [hpow_nonneg k]
  have hx_mem_3 : ∀ k : ℕ, (x k).2.2 ∈ X₃ := by
    intro k
    cases k with
    | zero => exact ⟨zero_le_one, le_rfl⟩
    | succ k => exact ⟨zero_le_one, le_rfl⟩
  have hx0_mem : x 0 ∈ X₁ ×ˢ X₂ ×ˢ X₃ := by
    refine ⟨trivial, ?_, zero_le_one, le_rfl⟩
    rw [mem_Ici]
    dsimp only [x]
    norm_num
  have hgs : IsThreeBlockGSSeq g X₁ X₂ X₃ x := by
    refine ⟨hx0_mem, fun k ↦ ?_⟩
    have hx1_eq : (x (k + 1)).1 = (1 - (x k).2.1) / 2 := by
      cases k with
      | zero => dsimp only [x]; norm_num
      | succ k =>
        dsimp only [x]
        rw [pow_succ]
        ring
    have hx2_eq : (x (k + 1)).2.1 = (5 / 2 - (x (k + 1)).1 - (x k).2.2) / 3 := by
      cases k with
      | zero =>
        rw [hx1_eq]
        dsimp only [x]
        norm_num
      | succ k =>
        rw [hx1_eq]
        dsimp only [x]
        rw [pow_succ]
        ring
    have hx3_eq : (x (k + 1)).2.2 = 1 := rfl
    have hmin1 : IsMinOn (fun z₁ ↦ g (z₁, (x k).2.1, (x k).2.2)) X₁ (x (k + 1)).1 := by
      refine isMinOn_iff.mpr fun z₁ _ ↦ ?_
      rw [hx1_eq]
      dsimp only [g]
      have hid : (z₁ + (x k).2.1 - 1) ^ 2 + ((x k).2.1 + (x k).2.2 - 3 / 2) ^ 2 + z₁ ^ 2 +
            (x k).2.1 ^ 2 -
          (((1 - (x k).2.1) / 2 + (x k).2.1 - 1) ^ 2 + ((x k).2.1 + (x k).2.2 - 3 / 2) ^ 2 +
            ((1 - (x k).2.1) / 2) ^ 2 + (x k).2.1 ^ 2) =
          2 * (z₁ - (1 - (x k).2.1) / 2) ^ 2 := by ring
      linarith [hid, sq_nonneg (z₁ - (1 - (x k).2.1) / 2)]
    have hmin2 : IsMinOn (fun z₂ ↦ g ((x (k + 1)).1, z₂, (x k).2.2)) X₂ (x (k + 1)).2.1 := by
      refine isMinOn_iff.mpr fun z₂ _ ↦ ?_
      rw [hx2_eq]
      dsimp only [g]
      have hid : ((x (k + 1)).1 + z₂ - 1) ^ 2 + (z₂ + (x k).2.2 - 3 / 2) ^ 2 +
            (x (k + 1)).1 ^ 2 + z₂ ^ 2 -
          (((x (k + 1)).1 + (5 / 2 - (x (k + 1)).1 - (x k).2.2) / 3 - 1) ^ 2 +
            ((5 / 2 - (x (k + 1)).1 - (x k).2.2) / 3 + (x k).2.2 - 3 / 2) ^ 2 +
            (x (k + 1)).1 ^ 2 + ((5 / 2 - (x (k + 1)).1 - (x k).2.2) / 3) ^ 2) =
          3 * (z₂ - (5 / 2 - (x (k + 1)).1 - (x k).2.2) / 3) ^ 2 := by ring
      linarith [hid, sq_nonneg (z₂ - (5 / 2 - (x (k + 1)).1 - (x k).2.2) / 3)]
    have hmin3 : IsMinOn (fun z₃ ↦ g ((x (k + 1)).1, (x (k + 1)).2.1, z₃)) X₃
        (x (k + 1)).2.2 := by
      refine isMinOn_iff.mpr fun z₃ hz₃ ↦ ?_
      rw [hx3_eq]
      dsimp only [g]
      have h2_le : (x (k + 1)).2.1 ≤ 1 / 2 := by
        dsimp only [x]
        linarith [hpow_le k]
      have hlin : 0 ≤ (1 - z₃) * ((1 - z₃) + (1 - 2 * (x (k + 1)).2.1)) :=
        mul_nonneg (sub_nonneg.mpr hz₃.2) (add_nonneg (sub_nonneg.mpr hz₃.2) (by linarith))
      have hid : ((x (k + 1)).1 + (x (k + 1)).2.1 - 1) ^ 2 +
            ((x (k + 1)).2.1 + z₃ - 3 / 2) ^ 2 + (x (k + 1)).1 ^ 2 + (x (k + 1)).2.1 ^ 2 -
          (((x (k + 1)).1 + (x (k + 1)).2.1 - 1) ^ 2 + ((x (k + 1)).2.1 + 1 - 3 / 2) ^ 2 +
            (x (k + 1)).1 ^ 2 + (x (k + 1)).2.1 ^ 2) =
          (1 - z₃) * ((1 - z₃) + (1 - 2 * (x (k + 1)).2.1)) := by ring
      linarith [hid, hlin]
    exact ⟨trivial, hmin1, hx2_nonneg (k + 1), hmin2, hx_mem_3 (k + 1), hmin3⟩
  have hdesc : g (x 2) < g (x 1) ∧ g (x 1) < g (x 0) := by
    dsimp only [g, x]
    norm_num [pow_zero, pow_one]
  have hlim : Tendsto x atTop (𝓝 xBar) := by
    have hpow0 : Tendsto (fun k : ℕ ↦ (1 / 6 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have hshift : Tendsto (fun k : ℕ ↦ x (k + 1)) atTop (𝓝 xBar) := by
      have h1 : Tendsto (fun k : ℕ ↦ (3 / 10 : ℝ) - (3 / 20 : ℝ) * (1 / 6 : ℝ) ^ k)
          atTop (𝓝 (3 / 10 : ℝ)) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow0)
      have h2 : Tendsto (fun k : ℕ ↦ (2 / 5 : ℝ) + (1 / 20 : ℝ) * (1 / 6 : ℝ) ^ k)
          atTop (𝓝 (2 / 5 : ℝ)) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow0)
      exact h1.prodMk_nhds (h2.prodMk_nhds tendsto_const_nhds)
    exact (tendsto_add_atTop_iff_nat 1).mp hshift
  have hcluster : MapClusterPt xBar atTop x := hlim.mapClusterPt
  have hfderiv_ne : fderiv ℝ g xBar ≠ 0 := by
    have hslice : HasFDerivAt (fun t : ℝ ↦ g (3 / 10, 2 / 5, t))
        ((fderiv ℝ g xBar).comp
          ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ))) 1 := by
      have hinj : HasFDerivAt (fun t : ℝ ↦ ((3 / 10 : ℝ), (2 / 5 : ℝ), t))
          ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) 1 :=
        ((hasFDerivAt_const (3 / 10 : ℝ) (1 : ℝ)).prodMk
          ((hasFDerivAt_const (2 / 5 : ℝ) (1 : ℝ)).prodMk (hasFDerivAt_id (1 : ℝ)))).congr_fderiv
          (by ext <;> simp)
      exact (hg_smooth.differentiable one_ne_zero xBar).hasFDerivAt.comp 1 hinj
    have hderiv_quad : HasDerivAt (fun t : ℝ ↦ g (3 / 10, 2 / 5, t)) (-1 / 5) 1 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (2 / 5 : ℝ) + t - 3 / 2) 1 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).const_add (2 / 5 : ℝ)).sub_const (3 / 2 : ℝ)
      have hmul : HasDerivAt
          (fun t : ℝ ↦ (3 / 10 + 2 / 5 - 1 : ℝ) ^ 2 +
            ((2 / 5 : ℝ) + t - 3 / 2) * ((2 / 5 : ℝ) + t - 3 / 2) +
            (3 / 10 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2)
          (0 + (1 * ((2 / 5 : ℝ) + 1 - 3 / 2) + ((2 / 5 : ℝ) + 1 - 3 / 2) * 1) + 0 + 0) 1 :=
        (((hasDerivAt_const (1 : ℝ) ((3 / 10 + 2 / 5 - 1 : ℝ) ^ 2)).add (hlin.mul hlin)).add
          (hasDerivAt_const (1 : ℝ) ((3 / 10 : ℝ) ^ 2))).add
          (hasDerivAt_const (1 : ℝ) ((2 / 5 : ℝ) ^ 2))
      have heq_fn : (fun t : ℝ ↦ g (3 / 10, 2 / 5, t)) =
          fun t : ℝ ↦ (3 / 10 + 2 / 5 - 1 : ℝ) ^ 2 +
            ((2 / 5 : ℝ) + t - 3 / 2) * ((2 / 5 : ℝ) + t - 3 / 2) +
            (3 / 10 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2 := by
        funext t; dsimp only [g]; ring
      rw [heq_fn]
      convert hmul using 1
      norm_num
    intro hzero
    have heval : (0 : ℝ) = -1 / 5 := by
      simpa [hzero] using hslice.hasDerivAt.unique hderiv_quad
    norm_num at heval
  have hcomp : IsCompact {p ∈ X₁ ×ˢ X₂ ×ˢ X₃ | g p ≤ g (x 0)} :=
    hcoerc.isCompact_sublevel (isClosed_univ.prod (isClosed_Ici.prod isClosed_Icc))
      hg_smooth.continuous.continuousOn (g (x 0))
  have huniq1 : ∀ p₂ ∈ X₂, ∀ p₃ ∈ X₃, ∀ z ∈ X₁, ∀ z' ∈ X₁,
      IsMinOn (fun b ↦ g (b, p₂, p₃)) X₁ z →
      IsMinOn (fun b ↦ g (b, p₂, p₃)) X₁ z' → z = z' := by
    intro p₂ _ p₃ _ z _ z' _ hz hz'
    have h1 : g (z, p₂, p₃) ≤ g ((1 - p₂) / 2, p₂, p₃) := hz trivial
    have h2 : g (z', p₂, p₃) ≤ g ((1 - p₂) / 2, p₂, p₃) := hz' trivial
    dsimp only [g] at h1 h2
    have hid1 : (z + p₂ - 1) ^ 2 + (p₂ + p₃ - 3 / 2) ^ 2 + z ^ 2 + p₂ ^ 2 -
        (((1 - p₂) / 2 + p₂ - 1) ^ 2 + (p₂ + p₃ - 3 / 2) ^ 2 + ((1 - p₂) / 2) ^ 2 + p₂ ^ 2) =
        2 * (z - (1 - p₂) / 2) ^ 2 := by ring
    have hid2 : (z' + p₂ - 1) ^ 2 + (p₂ + p₃ - 3 / 2) ^ 2 + z' ^ 2 + p₂ ^ 2 -
        (((1 - p₂) / 2 + p₂ - 1) ^ 2 + (p₂ + p₃ - 3 / 2) ^ 2 + ((1 - p₂) / 2) ^ 2 + p₂ ^ 2) =
        2 * (z' - (1 - p₂) / 2) ^ 2 := by ring
    have hsq1 : (z - (1 - p₂) / 2) ^ 2 = 0 := by nlinarith [hid1, sq_nonneg (z - (1 - p₂) / 2)]
    have hsq2 : (z' - (1 - p₂) / 2) ^ 2 = 0 := by nlinarith [hid2, sq_nonneg (z' - (1 - p₂) / 2)]
    linarith [sq_eq_zero_iff.mp hsq1, sq_eq_zero_iff.mp hsq2]
  have hstat := hgs.fderiv_nonneg_of_mapClusterPt isClosed_univ convex_univ
    isClosed_Ici (convex_Ici 0) isClosed_Icc (convex_Icc 0 1)
    hg_smooth.continuous.continuousOn hcomp huniq1 hcluster
    (hg_smooth.differentiable one_ne_zero xBar)
  have hmin_global : IsMinOn g (X₁ ×ˢ X₂ ×ˢ X₃) xBar := by
    refine isMinOn_iff.mpr fun z hz ↦ ?_
    dsimp only [g, xBar]
    have hid : (z.1 + z.2.1 - 1) ^ 2 + (z.2.1 + z.2.2 - 3 / 2) ^ 2 + z.1 ^ 2 + z.2.1 ^ 2 -
        ((3 / 10 + 2 / 5 - 1) ^ 2 + (2 / 5 + 1 - 3 / 2) ^ 2 + (3 / 10) ^ 2 + (2 / 5) ^ 2) =
        2 * (z.1 + z.2.1 / 2 - 1 / 2) ^ 2 + (5 / 2) * (z.2.1 + (2 / 5) * z.2.2 - 4 / 5) ^ 2 +
          (3 / 5) * (z.2.2 - 1) ^ 2 + (1 / 5) * (1 - z.2.2) := by ring
    linarith [hid, sq_nonneg (z.1 + z.2.1 / 2 - 1 / 2),
      sq_nonneg (z.2.1 + (2 / 5) * z.2.2 - 4 / 5),
      sq_nonneg (z.2.2 - 1), hz.2.2.2]
  exact ⟨hg_smooth, hcoerc, hgs, hdesc.1, hdesc.2, hlim, hfderiv_ne, hstat.2, hmin_global⟩

end Witnesses

end PaperLib.Optimization
