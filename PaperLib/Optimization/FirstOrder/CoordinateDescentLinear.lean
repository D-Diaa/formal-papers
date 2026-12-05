/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import PaperLib.Optimization.FirstOrder.DescentRecurrence
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Global Linear Convergence of Exact Cyclic Block Coordinate Descent

This module establishes the Luo–Tseng global linear convergence rate for exact cyclic block
coordinate descent on orthant-constrained composite convex optimization problems
`Φ(x) = g(A x) + ⟪q, x⟫` over `orthantPolyhedron S = {x ∈ ℝ^N | ∀ j ∈ S, 0 ≤ x j}` under
standard Lean axioms. It provides:
1. Partial nonnegative orthants (`Optimization.orthantPolyhedron`), polyhedrality, and exact
   coordinatewise Euclidean projection (`Optimization.hilbertProjection_orthantPolyhedron_apply`).
2. Composite linear objectives (`Optimization.compositeLinearObj`) and gradients
   (`Optimization.compositeLinearGrad`, `Optimization.hasFDerivAt_compositeLinearObj`).
3. Exact cyclic block sweeps (`Optimization.IsBlockExactMinStep`,
   `Optimization.IsCyclicBlockSweep`), monotonicity, Pythagorean step-norm identity, and active
   boundary identification (`Optimization.IsBlockExactMinStep.coord_eq_zero_of_grad_pos`).
4. Global R-linear convergence (`Optimization.cyclicBlockDescent_linear_rate`), a rank-deficient
   boundary-active witness (`Optimization.exists_cyclicBlockDescent_rankDeficient_witness`), and a
   quartic sublinear counterexample
   (`Optimization.exists_quartic_cyclicBlockDescent_sublinear_counterexample`) showing `σ > 0`
   cannot be omitted.
-/

public section

noncomputable section

open Metric Set
open scoped RealInnerProductSpace

namespace Optimization

/-! ### Partial nonnegative orthant polyhedron and projection -/

section OrthantPolyhedron

private theorem norm_euclideanSpace_sq {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    ‖v‖ ^ 2 = ∑ j : Fin N, (v j) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Partial nonnegative orthant `{x ∈ EuclideanSpace ℝ (Fin N) | ∀ j ∈ S, 0 ≤ x j}` constraining
the coordinates in `S : Finset (Fin N)` to be nonnegative. -/
def orthantPolyhedron {N : ℕ} (S : Finset (Fin N)) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ∀ j ∈ S, 0 ≤ x j}

theorem orthantPolyhedron_def {N : ℕ} (S : Finset (Fin N)) :
    orthantPolyhedron S = {x | ∀ j ∈ S, 0 ≤ x j} := by rfl

@[simp, grind =]
theorem mem_orthantPolyhedron_iff {N : ℕ} {S : Finset (Fin N)} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ orthantPolyhedron S ↔ ∀ j ∈ S, 0 ≤ x j := by rfl

/-- The origin lies in every partial nonnegative orthant. -/
theorem zero_mem_orthantPolyhedron {N : ℕ} (S : Finset (Fin N)) :
    (0 : EuclideanSpace ℝ (Fin N)) ∈ orthantPolyhedron S := by intro j _; simp

/-- Every partial nonnegative orthant is nonempty. -/
theorem nonempty_orthantPolyhedron {N : ℕ} (S : Finset (Fin N)) :
    (orthantPolyhedron S).Nonempty := ⟨0, zero_mem_orthantPolyhedron S⟩

/-- Every partial nonnegative orthant is convex. -/
theorem convex_orthantPolyhedron {N : ℕ} (S : Finset (Fin N)) :
    Convex ℝ (orthantPolyhedron S) := by
  intro x hx y hy a b ha hb _ j hj
  have hx' : 0 ≤ x j := hx j hj
  have hy' : 0 ≤ y j := hy j hj
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; positivity

/-- Every partial nonnegative orthant is closed. -/
theorem isClosed_orthantPolyhedron {N : ℕ} (S : Finset (Fin N)) :
    IsClosed (orthantPolyhedron S) := by
  have heq : orthantPolyhedron S = ⋂ j ∈ S, {x : EuclideanSpace ℝ (Fin N) | 0 ≤ x j} := by
    ext x; simp
  rw [heq]
  exact isClosed_biInter fun j _ ↦ isClosed_le continuous_const (EuclideanSpace.proj j).continuous

/-- Every partial nonnegative orthant is a convex polyhedron. -/
theorem isConvexPolyhedron_orthantPolyhedron {N : ℕ} (S : Finset (Fin N)) :
    TauCeti.IsConvexPolyhedron (orthantPolyhedron S) := by
  let a : S → EuclideanSpace ℝ (Fin N) := fun j ↦ -EuclideanSpace.single j.1 (1 : ℝ)
  have heq : orthantPolyhedron S =
      {x : EuclideanSpace ℝ (Fin N) | ∀ j : S, ⟪a j, x⟫ ≤ (0 : ℝ)} := by
    ext x; simp only [mem_orthantPolyhedron_iff, mem_ofPred_eq, Subtype.forall, a, inner_neg_left,
      EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul, neg_nonpos]
  rw [heq]; exact TauCeti.isConvexPolyhedron_halfspaceInter a fun _ ↦ 0

/-- Explicit coordinatewise formula for the Euclidean projection onto `orthantPolyhedron S`:
coordinates in `S` are clamped to `[0, ∞)` while unconstrained coordinates are unchanged. -/
@[simp]
theorem hilbertProjection_orthantPolyhedron_apply {N : ℕ} (S : Finset (Fin N))
    {hne : (orthantPolyhedron S).Nonempty} {hcomp : IsComplete (orthantPolyhedron S)}
    {hconv : Convex ℝ (orthantPolyhedron S)} (z : EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    GameTheory.hilbertProjection (orthantPolyhedron S) hne hcomp hconv z j =
      if j ∈ S then max (z j) 0 else z j := by
  classical
  let p : EuclideanSpace ℝ (Fin N) :=
    (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ if i ∈ S then max (z i) 0 else z i
  have hp_apply (i : Fin N) : p i = if i ∈ S then max (z i) 0 else z i := rfl
  have hp_eq : p = GameTheory.hilbertProjection (orthantPolyhedron S) hne hcomp hconv z := by
    refine (GameTheory.eq_hilbertProjection_iff hne hcomp hconv).mpr ⟨?_, ?_⟩
    · intro i hi; rw [hp_apply]; split_ifs; exact le_max_right _ _
    · intro y hy; rw [mem_orthantPolyhedron_iff] at hy; rw [PiLp.inner_apply]
      refine Finset.sum_nonpos fun i _ ↦ ?_
      simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, hp_apply]
      split_ifs with hi
      · rcases le_total (z i) 0 with hzi | hzi
        · rw [max_eq_right hzi]; nlinarith [hy i hi]
        · rw [max_eq_left hzi]; simp
      · simp
  rw [← hp_eq, hp_apply]

end OrthantPolyhedron

/-! ### Composite linear objectives and Fréchet gradient -/

section CompositeLinear

/-- Composite objective `Φ(x) = g(A x) + ⟪q, x⟫` formed by composing `g` with a continuous linear
map `A` and adding a linear functional `⟪q, ·⟫`. -/
def compositeLinearObj {N M : ℕ} (g : EuclideanSpace ℝ (Fin M) → ℝ)
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (q x : EuclideanSpace ℝ (Fin N)) : ℝ := g (A x) + ⟪q, x⟫

theorem compositeLinearObj_def {N M : ℕ} (g : EuclideanSpace ℝ (Fin M) → ℝ)
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (q : EuclideanSpace ℝ (Fin N)) :
    compositeLinearObj g A q = fun x ↦ g (A x) + ⟪q, x⟫ := by rfl

@[simp, grind =]
theorem compositeLinearObj_apply {N M : ℕ} (g : EuclideanSpace ℝ (Fin M) → ℝ)
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (q x : EuclideanSpace ℝ (Fin N)) :
    compositeLinearObj g A q x = g (A x) + ⟪q, x⟫ := by rfl

/-- Gradient map `x ↦ A^*(∇g(A x)) + q` associated with `compositeLinearObj g A q`. -/
def compositeLinearGrad {N M : ℕ} (gradG : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (q x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) := A.adjoint (gradG (A x)) + q

theorem compositeLinearGrad_def {N M : ℕ}
    (gradG : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (q : EuclideanSpace ℝ (Fin N)) :
    compositeLinearGrad gradG A q = fun x ↦ A.adjoint (gradG (A x)) + q := by rfl

@[simp, grind =]
theorem compositeLinearGrad_apply {N M : ℕ}
    (gradG : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (q x : EuclideanSpace ℝ (Fin N)) :
    compositeLinearGrad gradG A q x = A.adjoint (gradG (A x)) + q := by rfl

/-- Fréchet derivative of `compositeLinearObj g A q` at `x`: if `g` has gradient `gradG (A x)` at
`A x`, then `compositeLinearObj g A q` has gradient `compositeLinearGrad gradG A q x` at `x`. -/
theorem hasFDerivAt_compositeLinearObj {N M : ℕ} {g : EuclideanSpace ℝ (Fin M) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (q x : EuclideanSpace ℝ (Fin N))
    (hg : HasFDerivAt g (innerSL ℝ (gradG (A x))) (A x)) :
    HasFDerivAt (compositeLinearObj g A q) (innerSL ℝ (compositeLinearGrad gradG A q x)) x := by
  rw [compositeLinearObj_def, compositeLinearGrad_apply, map_add,
    ← ContinuousLinearMap.innerSL_apply_comp]
  exact (hg.comp x A.hasFDerivAt).add (innerSL ℝ q).hasFDerivAt

end CompositeLinear

/-! ### Exact cyclic block coordinate descent steps and sweeps -/

section CyclicBlockSweep

private theorem inner_nonneg_of_hasFDerivAt_of_segment_le {N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {x gradΦ d : EuclideanSpace ℝ (Fin N)}
    (hderiv : HasFDerivAt Φ (innerSL ℝ gradΦ) x)
    (hseg : ∀ t ∈ Ioo (0 : ℝ) 1, Φ x ≤ Φ (x + t • d)) : 0 ≤ ⟪gradΦ, d⟫ := by
  by_contra hlt; push Not at hlt
  let φ : ℝ → ℝ := fun t ↦ Φ (x + t • d)
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hφ_deriv : HasDerivAt φ ⟪gradΦ, d⟫ 0 := by
    have hf0 : HasFDerivAt Φ (innerSL ℝ gradΦ) (x + (0 : ℝ) • d) := by simpa using hderiv
    simpa [φ, Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hpath
  have hev_neg : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t⁻¹ • (φ (0 + t) - φ 0) < 0 :=
    hφ_deriv.tendsto_slope_zero_right.eventually (Iio_mem_nhds hlt)
  obtain ⟨t, ht_neg, ht_Ioo⟩ := (hev_neg.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  simp only [zero_add, smul_eq_mul] at ht_neg
  have hnn : 0 ≤ t⁻¹ * (φ t - φ 0) :=
    mul_nonneg (inv_nonneg.mpr ht_Ioo.1.le) (sub_nonneg.mpr (by simpa [φ] using hseg t ht_Ioo))
  linarith

/-- One exact block minimization step over block `b : Fin m` of `blockOf : Fin N → Fin m`, keeping
coordinates outside block `b` fixed and minimizing `Φ` over `orthantPolyhedron S`. -/
def IsBlockExactMinStep {N m : ℕ} (S : Finset (Fin N)) (blockOf : Fin N → Fin m)
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ) (b : Fin m)
    (xPrev xNext : EuclideanSpace ℝ (Fin N)) : Prop :=
  xNext ∈ orthantPolyhedron S ∧ (∀ j, blockOf j ≠ b → xNext j = xPrev j) ∧
    ∀ y ∈ orthantPolyhedron S, (∀ j, blockOf j ≠ b → y j = xPrev j) → Φ xNext ≤ Φ y

theorem isBlockExactMinStep_def {N m : ℕ} (S : Finset (Fin N)) (blockOf : Fin N → Fin m)
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ) (b : Fin m) (xPrev xNext : EuclideanSpace ℝ (Fin N)) :
    IsBlockExactMinStep S blockOf Φ b xPrev xNext =
      (xNext ∈ orthantPolyhedron S ∧ (∀ j, blockOf j ≠ b → xNext j = xPrev j) ∧
        ∀ y ∈ orthantPolyhedron S, (∀ j, blockOf j ≠ b → y j = xPrev j) → Φ xNext ≤ Φ y) := by rfl

@[simp, grind =]
theorem isBlockExactMinStep_iff {N m : ℕ} {S : Finset (Fin N)} {blockOf : Fin N → Fin m}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {b : Fin m} {xPrev xNext : EuclideanSpace ℝ (Fin N)} :
    IsBlockExactMinStep S blockOf Φ b xPrev xNext ↔
      xNext ∈ orthantPolyhedron S ∧ (∀ j, blockOf j ≠ b → xNext j = xPrev j) ∧
        ∀ y ∈ orthantPolyhedron S, (∀ j, blockOf j ≠ b → y j = xPrev j) → Φ xNext ≤ Φ y := by rfl

/-- One full exact cyclic block coordinate descent sweep from `x` to `x'` updating blocks
`0, 1, ..., m - 1` sequentially via `IsBlockExactMinStep`. -/
def IsCyclicBlockSweep {N m : ℕ} (S : Finset (Fin N)) (blockOf : Fin N → Fin m)
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ) (x x' : EuclideanSpace ℝ (Fin N)) : Prop :=
  ∃ z : Fin (m + 1) → EuclideanSpace ℝ (Fin N), z 0 = x ∧ z (Fin.last m) = x' ∧
    ∀ b : Fin m, IsBlockExactMinStep S blockOf Φ b (z b.castSucc) (z b.succ)

theorem isCyclicBlockSweep_def {N m : ℕ} (S : Finset (Fin N)) (blockOf : Fin N → Fin m)
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ) (x x' : EuclideanSpace ℝ (Fin N)) :
    IsCyclicBlockSweep S blockOf Φ x x' =
      (∃ z : Fin (m + 1) → EuclideanSpace ℝ (Fin N), z 0 = x ∧ z (Fin.last m) = x' ∧
        ∀ b : Fin m, IsBlockExactMinStep S blockOf Φ b (z b.castSucc) (z b.succ)) := by rfl

@[simp, grind =]
theorem isCyclicBlockSweep_iff {N m : ℕ} {S : Finset (Fin N)} {blockOf : Fin N → Fin m}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {x x' : EuclideanSpace ℝ (Fin N)} :
    IsCyclicBlockSweep S blockOf Φ x x' ↔
      ∃ z : Fin (m + 1) → EuclideanSpace ℝ (Fin N), z 0 = x ∧ z (Fin.last m) = x' ∧
        ∀ b : Fin m, IsBlockExactMinStep S blockOf Φ b (z b.castSucc) (z b.succ) := by rfl

/-- Every intermediate state of a cyclic block sweep starting in `orthantPolyhedron S` remains in
`orthantPolyhedron S`. -/
theorem blockSteps_mem_orthantPolyhedron {N m : ℕ} {S : Finset (Fin N)}
    {blockOf : Fin N → Fin m} {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : Fin (m + 1) → EuclideanSpace ℝ (Fin N)} (hz0 : z 0 ∈ orthantPolyhedron S)
    (hstep : ∀ b : Fin m, IsBlockExactMinStep S blockOf Φ b (z b.castSucc) (z b.succ))
    (i : Fin (m + 1)) : z i ∈ orthantPolyhedron S :=
  Fin.cases hz0 (fun b ↦ (isBlockExactMinStep_iff.mp (hstep b)).1) i

/-- Objective values are nonincreasing along intermediate states of an exact cyclic block sweep
starting from a feasible point `z 0 ∈ orthantPolyhedron S`. -/
theorem blockSteps_antitone {N m : ℕ} {S : Finset (Fin N)} {blockOf : Fin N → Fin m}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {z : Fin (m + 1) → EuclideanSpace ℝ (Fin N)}
    (hz0 : z 0 ∈ orthantPolyhedron S)
    (hstep : ∀ b : Fin m, IsBlockExactMinStep S blockOf Φ b (z b.castSucc) (z b.succ)) :
    Antitone (fun i : Fin (m + 1) ↦ Φ (z i)) := by
  have hnat : ∀ n (hn : n ≤ m) (r : ℕ) (hr : r ≤ n),
      Φ (z ⟨n, Nat.lt_succ_of_le hn⟩) ≤ Φ (z ⟨r, Nat.lt_succ_of_le (hr.trans hn)⟩) := by
    intro n; induction n with
    | zero => intro _ r hr; cases Nat.eq_zero_of_le_zero hr; rfl
    | succ n ih =>
      intro hn r hr; rcases eq_or_lt_of_le hr with rfl | hlt
      · rfl
      · let b : Fin m := ⟨n, hn⟩
        have h1 : Φ (z b.succ) ≤ Φ (z b.castSucc) :=
          (isBlockExactMinStep_iff.mp (hstep b)).2.2 (z b.castSucc)
            (blockSteps_mem_orthantPolyhedron hz0 hstep b.castSucc) (fun _ _ ↦ rfl)
        exact h1.trans (ih (Nat.le_of_succ_le hn) r (Nat.lt_succ_iff.mp hlt))
  exact fun i k hik ↦ hnat k.1 (Nat.le_of_lt_succ k.2) i.1 hik

/-- An exact cyclic block sweep starting from a feasible point does not increase the objective. -/
theorem IsCyclicBlockSweep.le_of_sweep {N m : ℕ} {S : Finset (Fin N)} {blockOf : Fin N → Fin m}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {x x' : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ orthantPolyhedron S) (h : IsCyclicBlockSweep S blockOf Φ x x') : Φ x' ≤ Φ x := by
  obtain ⟨z, hz0, hzl, hstep⟩ := isCyclicBlockSweep_iff.mp h
  rw [← hz0, ← hzl]; exact blockSteps_antitone (hz0.symm ▸ hx) hstep (Fin.zero_le _)

private theorem blockSteps_coord_eq_after {N m : ℕ} {S : Finset (Fin N)}
    {blockOf : Fin N → Fin m} {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : Fin (m + 1) → EuclideanSpace ℝ (Fin N)}
    (hstep : ∀ b : Fin m, IsBlockExactMinStep S blockOf Φ b (z b.castSucc) (z b.succ))
    {b : Fin m} {j : Fin N} (hjb : blockOf j = b) {i : Fin (m + 1)} (hi : b.1 + 1 ≤ i.1) :
    z i j = z b.succ j := by
  have hnat (n : ℕ) : ∀ (hn : n ≤ m), b.1 + 1 ≤ n →
      z ⟨n, Nat.lt_succ_of_le hn⟩ j = z b.succ j := by
    induction n with
    | zero => intro _ hle; omega
    | succ n ih =>
      intro hn hle; rcases eq_or_lt_of_le hle with heq | hlt
      · exact congrArg (fun t ↦ z t j) (Fin.ext (by simp [Fin.val_succ]; omega))
      · let b' : Fin m := ⟨n, hn⟩
        have hne : blockOf j ≠ b' := by
          rw [hjb]; intro heq; have hv := congrArg Fin.val heq; simp [b'] at hv; omega
        exact ((isBlockExactMinStep_iff.mp (hstep b')).2.1 j hne).trans
          (ih (Nat.le_of_succ_le hn) (Nat.lt_succ_iff.mp hlt))
  exact hnat i.1 (Nat.le_of_lt_succ i.2) hi

private theorem blockSteps_coord_eq_before {N m : ℕ} {S : Finset (Fin N)}
    {blockOf : Fin N → Fin m} {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : Fin (m + 1) → EuclideanSpace ℝ (Fin N)}
    (hstep : ∀ b : Fin m, IsBlockExactMinStep S blockOf Φ b (z b.castSucc) (z b.succ))
    {b : Fin m} {j : Fin N} (hjb : blockOf j = b) {i : Fin (m + 1)} (hi : i.1 ≤ b.1) :
    z i j = z 0 j := by
  have hnat (n : ℕ) : ∀ (hn : n ≤ b.1),
      z ⟨n, Nat.lt_succ_of_le (hn.trans (Nat.le_of_lt b.2))⟩ j = z 0 j := by
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      let b' : Fin m := ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hn.trans (Nat.le_of_lt b.2))⟩
      have hne : blockOf j ≠ b' := by
        rw [hjb]; intro heq; have hv := congrArg Fin.val heq; simp [b'] at hv; omega
      exact ((isBlockExactMinStep_iff.mp (hstep b')).2.1 j hne).trans (ih (Nat.le_of_succ_le hn))
  exact hnat i.1 hi

/-- After block `b` is updated at step `b.succ`, every coordinate assigned to block `b` remains
fixed through the remainder of the cyclic sweep and agrees with `z (Fin.last m) j`. -/
theorem blockSteps_coord_eq_last {N m : ℕ} {S : Finset (Fin N)} {blockOf : Fin N → Fin m}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {z : Fin (m + 1) → EuclideanSpace ℝ (Fin N)}
    (hstep : ∀ b : Fin m, IsBlockExactMinStep S blockOf Φ b (z b.castSucc) (z b.succ))
    {b : Fin m} {j : Fin N} (hjb : blockOf j = b) : z (Fin.last m) j = z b.succ j :=
  blockSteps_coord_eq_after hstep hjb (show b.1 + 1 ≤ m from b.2)

/-- Pythagorean step-norm identity for a cyclic block sweep:
`‖z (Fin.last m) - z 0‖ ^ 2 = ∑ b : Fin m, ‖z b.succ - z b.castSucc‖ ^ 2`. -/
theorem blockSteps_norm_sub_sq_eq_sum {N m : ℕ} {S : Finset (Fin N)} {blockOf : Fin N → Fin m}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {z : Fin (m + 1) → EuclideanSpace ℝ (Fin N)}
    (hstep : ∀ b : Fin m, IsBlockExactMinStep S blockOf Φ b (z b.castSucc) (z b.succ)) :
    ‖z (Fin.last m) - z 0‖ ^ 2 = ∑ b : Fin m, ‖z b.succ - z b.castSucc‖ ^ 2 := by
  rw [norm_euclideanSpace_sq]
  have hrhs : ∑ b : Fin m, ‖z b.succ - z b.castSucc‖ ^ 2 =
      ∑ j : Fin N, ∑ b : Fin m, (z b.succ j - z b.castSucc j) ^ 2 := by
    rw [← Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [norm_euclideanSpace_sq]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hrhs]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (blockOf j)]
  · rw [PiLp.sub_apply, blockSteps_coord_eq_last hstep rfl,
      blockSteps_coord_eq_before hstep rfl (i := (blockOf j).castSucc) le_rfl]
  · intro b _ hne; simp [(isBlockExactMinStep_iff.mp (hstep b)).2.1 j (Ne.symm hne)]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- First-order variational optimality for an exact block minimization step: if `Φ` has gradient
`gradΦ` at `xNext`, then for every `y ∈ orthantPolyhedron S`,
`0 ≤ ∑ j with blockOf j = b, gradΦ j * (y j - xNext j)`. -/
theorem IsBlockExactMinStep.sum_grad_mul_nonneg {N m : ℕ} {S : Finset (Fin N)}
    {blockOf : Fin N → Fin m} {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {b : Fin m}
    {xPrev xNext gradΦ : EuclideanSpace ℝ (Fin N)}
    (hstep : IsBlockExactMinStep S blockOf Φ b xPrev xNext)
    (hderiv : HasFDerivAt Φ (innerSL ℝ gradΦ) xNext)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ orthantPolyhedron S) :
    0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ blockOf j = b), gradΦ j * (y j - xNext j) := by
  obtain ⟨hxNext, hout, hmin⟩ := isBlockExactMinStep_iff.mp hstep
  let yB : EuclideanSpace ℝ (Fin N) :=
    (WithLp.equiv 2 (Fin N → ℝ)).symm fun j ↦ if blockOf j = b then y j else xPrev j
  have hyB_apply (j : Fin N) : yB j = if blockOf j = b then y j else xPrev j := rfl
  have hyB_mem : yB ∈ orthantPolyhedron S := by
    rw [mem_orthantPolyhedron_iff] at hy hxNext ⊢; intro j hj; rw [hyB_apply]; split_ifs with hjb
    · exact hy j hj
    · rw [← hout j hjb]; exact hxNext j hj
  have hd_inner : ⟪gradΦ, yB - xNext⟫ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ blockOf j = b), gradΦ j * (y j - xNext j) := by
    rw [PiLp.inner_apply, Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.sub_apply, hyB_apply, RCLike.inner_apply, conj_trivial]
    split_ifs with hjb
    · ring
    · rw [hout j hjb]; ring
  rw [← hd_inner]; refine inner_nonneg_of_hasFDerivAt_of_segment_le hderiv fun t ht ↦ ?_
  have hpt_eq : xNext + t • (yB - xNext) = (1 - t) • xNext + t • yB := by
    simp only [smul_sub, sub_smul, one_smul]; abel
  refine hmin _ (hpt_eq ▸ convex_orthantPolyhedron S hxNext hyB_mem (by linarith [ht.2]) ht.1.le
    (by ring)) fun j hne ↦ ?_
  rw [hpt_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hout j hne, hyB_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne]; ring

/-- Active-boundary identification for an exact block minimization step: if `j ∈ S` belongs to
block `b` and `0 < gradΦ j`, then `xNext j = 0`. -/
theorem IsBlockExactMinStep.coord_eq_zero_of_grad_pos {N m : ℕ} {S : Finset (Fin N)}
    {blockOf : Fin N → Fin m} {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {b : Fin m}
    {xPrev xNext gradΦ : EuclideanSpace ℝ (Fin N)}
    (hstep : IsBlockExactMinStep S blockOf Φ b xPrev xNext)
    (hderiv : HasFDerivAt Φ (innerSL ℝ gradΦ) xNext)
    {j : Fin N} (hjS : j ∈ S) (hjb : blockOf j = b) (hpos : 0 < gradΦ j) : xNext j = 0 := by
  have hxNext := (isBlockExactMinStep_iff.mp hstep).1
  let y : EuclideanSpace ℝ (Fin N) :=
    (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ if i = j then 0 else xNext i
  have hy_apply (i : Fin N) : y i = if i = j then 0 else xNext i := rfl
  have hy_mem : y ∈ orthantPolyhedron S := by
    rw [mem_orthantPolyhedron_iff] at hxNext ⊢; intro i hi; rw [hy_apply]; split_ifs
    · exact le_rfl
    · exact hxNext i hi
  have hvi := hstep.sum_grad_mul_nonneg hderiv hy_mem
  rw [Finset.sum_eq_single j] at hvi
  · simp only [hy_apply, ↓reduceIte] at hvi
    nlinarith [(mem_orthantPolyhedron_iff.mp hxNext) j hjS]
  · intro i _ hne; rw [hy_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]; ring
  · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjb⟩) hnot

end CyclicBlockSweep

/-! ### Auxiliary lemmas for global linear convergence -/

section LinearRateAux

private theorem le_of_sq_le_sq_of_nonneg {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  nlinarith [sq_nonneg (a - b)]

private theorem γ₁_step_algebra {μBlk Cloc s Δk Δk1 : ℝ} (hμ : 0 < μBlk) (hC : 0 ≤ Cloc)
    (hdesc : μBlk / 2 * s ≤ Δk - Δk1) (hΔ : Δk1 ≤ Cloc * s) :
    μBlk / (μBlk + 2 * Cloc) * Δk ≤ Δk - Δk1 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith

private theorem γ₂_step_algebra {μBlk ε₁ Cfar s Δk Δk1 : ℝ} (hμ : 0 < μBlk) (hε : 0 < ε₁)
    (hsmall : ε₁ < Δk) (hhalf : Δk / 2 < Δk1)
    (hdesc : μBlk / 2 * s ≤ Δk - Δk1) (hfar : Δk1 ^ 2 ≤ Cfar ^ 2 * s) :
    (μBlk * ε₁) / (μBlk * ε₁ + 4 * Cfar ^ 2) * Δk ≤ Δk - Δk1 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg Cfar, show (ε₁ / 2) * Δk1 ≤ Δk1 ^ 2 by nlinarith]

private theorem descent_lemma_on_closedBall {M : ℕ} {g : EuclideanSpace ℝ (Fin M) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)} {R L : ℝ}
    (hg_deriv : ∀ y, HasFDerivAt g (innerSL ℝ (gradG y)) y)
    (hL : ∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin M)) R,
      ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin M)) R, ‖gradG y₁ - gradG y₂‖ ≤ L * ‖y₁ - y₂‖)
    {y₁ y₂ : EuclideanSpace ℝ (Fin M)} (hy₁ : y₁ ∈ closedBall 0 R) (hy₂ : y₂ ∈ closedBall 0 R) :
    g y₂ ≤ g y₁ + ⟪gradG y₁, y₂ - y₁⟫ + L / 2 * ‖y₂ - y₁‖ ^ 2 := by
  let d := y₂ - y₁
  let ψ (t : ℝ) : ℝ := g (y₁ + t • d) - g y₁ - t * ⟪gradG y₁, d⟫ - L / 2 * t ^ 2 * ‖d‖ ^ 2
  have hψ_deriv (t : ℝ) : HasDerivAt ψ
      (⟪gradG (y₁ + t • d) - gradG y₁, d⟫ - L * t * ‖d‖ ^ 2) t := by
    have hpath : HasDerivAt (fun s : ℝ ↦ y₁ + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add y₁
    have h1 : HasDerivAt (fun s : ℝ ↦ g (y₁ + s • d)) ⟪gradG (y₁ + t • d), d⟫ t := by
      simpa [Function.comp_def] using (hg_deriv (y₁ + t • d)).comp_hasDerivAt t hpath
    have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪gradG y₁, d⟫) ⟪gradG y₁, d⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradG y₁, d⟫
    have h3 : HasDerivAt (fun s : ℝ ↦ L / 2 * s ^ 2 * ‖d‖ ^ 2) (L * t * ‖d‖ ^ 2) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert ((hp.const_mul (L / 2)).mul_const (‖d‖ ^ 2)) using 1; ring
    convert (((h1.sub_const (g y₁)).sub h2).sub h3) using 1; rw [inner_sub_left]
  obtain ⟨c, hc_Ioo, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ
    (fun t ↦ ⟪gradG (y₁ + t • d) - gradG y₁, d⟫ - L * t * ‖d‖ ^ 2) zero_lt_one
    (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hψ_deriv t)
  have hc_mem : y₁ + c • d ∈ closedBall (0 : EuclideanSpace ℝ (Fin M)) R := by
    have heq : y₁ + c • d = (1 - c) • y₁ + c • y₂ := by
      simp only [d, smul_sub, sub_smul, one_smul]; abel
    exact heq ▸ (convex_closedBall 0 R) hy₁ hy₂ (by linarith [hc_Ioo.2]) hc_Ioo.1.le (by ring)
  have hlip : ‖gradG (y₁ + c • d) - gradG y₁‖ ≤ L * (c * ‖d‖) := by
    simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc_Ioo.1.le] using
      hL (y₁ + c • d) hc_mem y₁ hy₁
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = g y₂ - g y₁ - ⟪gradG y₁, d⟫ - L / 2 * ‖d‖ ^ 2 := by simp [ψ, d]
  rw [sub_zero, div_one] at hc_eq
  linarith [real_inner_le_norm (gradG (y₁ + c • d) - gradG y₁) d,
    mul_le_mul_of_nonneg_right hlip (norm_nonneg d),
    show L * (c * ‖d‖) * ‖d‖ = L * c * ‖d‖ ^ 2 by ring]

private theorem inner_compositeLinearGrad_nonneg_of_min {N M : ℕ}
    {S : Finset (Fin N)} {g : EuclideanSpace ℝ (Fin M) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)}
    {q xStar : EuclideanSpace ℝ (Fin N)}
    (hg_deriv : ∀ y, HasFDerivAt g (innerSL ℝ (gradG y)) y) (hxStar : xStar ∈ orthantPolyhedron S)
    (hmin : ∀ y ∈ orthantPolyhedron S,
      compositeLinearObj g A q xStar ≤ compositeLinearObj g A q y)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ orthantPolyhedron S) :
    0 ≤ ⟪compositeLinearGrad gradG A q xStar, y - xStar⟫ := by
  refine inner_nonneg_of_hasFDerivAt_of_segment_le
    (hasFDerivAt_compositeLinearObj A q xStar (hg_deriv (A xStar))) fun t ht ↦ ?_
  have hpt_eq : xStar + t • (y - xStar) = (1 - t) • xStar + t • y := by
    simp only [smul_sub, sub_smul, one_smul]; abel
  exact hmin _ (hpt_eq ▸ convex_orthantPolyhedron S hxStar hy (by linarith [ht.2]) ht.1.le
    (by ring))

private theorem optimal_grad_orthant_props {N M : ℕ}
    {S : Finset (Fin N)} {g : EuclideanSpace ℝ (Fin M) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)}
    {q xStar : EuclideanSpace ℝ (Fin N)}
    (hg_deriv : ∀ y, HasFDerivAt g (innerSL ℝ (gradG y)) y) (hxStar : xStar ∈ orthantPolyhedron S)
    (hmin : ∀ y ∈ orthantPolyhedron S,
      compositeLinearObj g A q xStar ≤ compositeLinearObj g A q y) :
    let dStar := compositeLinearGrad gradG A q xStar
    (∀ j, j ∉ S → dStar j = 0) ∧ (∀ j ∈ S, 0 ≤ dStar j) ∧ (∀ j ∈ S, dStar j * xStar j = 0) := by
  intro dStar
  have hvi (y : EuclideanSpace ℝ (Fin N)) (hy : y ∈ orthantPolyhedron S) :
      0 ≤ ⟪dStar, y - xStar⟫ := inner_compositeLinearGrad_nonneg_of_min hg_deriv hxStar hmin hy
  have hxS := mem_orthantPolyhedron_iff.mp hxStar
  have hnonneg (j : Fin N) : 0 ≤ dStar j := by
    have hmem : xStar + EuclideanSpace.single j (1 : ℝ) ∈ orthantPolyhedron S := by
      rw [mem_orthantPolyhedron_iff]; intro i hi
      simp only [PiLp.add_apply, PiLp.single_apply]; split_ifs <;> linarith [hxS i hi]
    simpa [add_sub_cancel_left, EuclideanSpace.inner_single_right] using hvi _ hmem
  have hout (j : Fin N) (hj : j ∉ S) : dStar j = 0 := by
    have hmem : xStar - EuclideanSpace.single j (1 : ℝ) ∈ orthantPolyhedron S := by
      rw [mem_orthantPolyhedron_iff]; intro i hi; simp only [PiLp.sub_apply, PiLp.single_apply]
      simp [show i ≠ j from fun heq ↦ hj (heq ▸ hi), hxS i hi]
    have h := hvi _ hmem
    rw [sub_sub_cancel_left, inner_neg_right, EuclideanSpace.inner_single_right] at h
    exact le_antisymm (by simpa using h) (hnonneg j)
  have hcomp (j : Fin N) (hj : j ∈ S) : dStar j * xStar j = 0 := by
    let y : EuclideanSpace ℝ (Fin N) :=
      (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ if i = j then 0 else xStar i
    have hy_mem : y ∈ orthantPolyhedron S := by
      rw [mem_orthantPolyhedron_iff]; intro i hi; change 0 ≤ if i = j then 0 else xStar i
      split_ifs; · exact le_rfl
      · exact hxS i hi
    have h := hvi y hy_mem; rw [PiLp.inner_apply, Finset.sum_eq_single j] at h
    · change 0 ≤ ⟪dStar j, (if j = j then 0 else xStar j) - xStar j⟫ at h
      simp only [↓reduceIte, zero_sub, RCLike.inner_apply, conj_trivial, neg_mul] at h
      linarith [mul_nonneg (hnonneg j) (hxS j hj)]
    · intro i _ hne; change ⟪dStar i, (if i = j then 0 else xStar i) - xStar i⟫ = 0; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  exact ⟨hout, fun j _ ↦ hnonneg j, hcomp⟩

private theorem norm_sub_proj_le_of_cyclic_sweep {N m : ℕ} {S : Finset (Fin N)}
    {blockOf : Fin N → Fin m} {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gradΦ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {z : Fin (m + 1) → EuclideanSpace ℝ (Fin N)} {K : ℝ}
    (hstep : ∀ b : Fin m, IsBlockExactMinStep S blockOf Φ b (z b.castSucc) (z b.succ))
    (hderiv : ∀ b : Fin m, HasFDerivAt Φ (innerSL ℝ (gradΦ (z b.succ))) (z b.succ))
    (hK_nonneg : 0 ≤ K)
    (hlip : ∀ b : Fin m,
      ‖gradΦ (z (Fin.last m)) - gradΦ (z b.succ)‖ ≤ K * ‖z (Fin.last m) - z 0‖) :
    let xNext := z (Fin.last m)
    ‖xNext - GameTheory.hilbertProjection (orthantPolyhedron S) (nonempty_orthantPolyhedron S)
        (isClosed_orthantPolyhedron S).isComplete (convex_orthantPolyhedron S)
        (xNext - gradΦ xNext)‖ ≤ (m : ℝ) * K * ‖xNext - z 0‖ := by
  intro xNext
  set p := GameTheory.hilbertProjection (orthantPolyhedron S) (nonempty_orthantPolyhedron S)
    (isClosed_orthantPolyhedron S).isComplete (convex_orthantPolyhedron S) (xNext - gradΦ xNext)
  have hcoord (j : Fin N) :
      |(xNext - p) j| ≤ |gradΦ xNext j - gradΦ (z (blockOf j).succ) j| := by
    have hxj : xNext j = z (blockOf j).succ j := blockSteps_coord_eq_last hstep rfl
    have hpj : p j =
        if j ∈ S then max (xNext j - gradΦ xNext j) 0 else xNext j - gradΦ xNext j := by
      simp [p, PiLp.sub_apply]
    have hzb_S := mem_orthantPolyhedron_iff.mp (isBlockExactMinStep_iff.mp (hstep (blockOf j))).1
    have hgrad_coord (t : ℝ) (ht : j ∈ S → 0 ≤ t) :
        0 ≤ gradΦ (z (blockOf j).succ) j * (t - xNext j) := by
      let y1 : EuclideanSpace ℝ (Fin N) :=
        (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ if i = j then t else z (blockOf j).succ i
      have hy1_mem : y1 ∈ orthantPolyhedron S := by
        rw [mem_orthantPolyhedron_iff]; intro i hi
        change 0 ≤ if i = j then t else z (blockOf j).succ i
        split_ifs with hij
        · exact ht (hij ▸ hi)
        · exact hzb_S i hi
      have hvi := (hstep (blockOf j)).sum_grad_mul_nonneg (hderiv (blockOf j)) hy1_mem
      rw [Finset.sum_eq_single j] at hvi
      · change 0 ≤ gradΦ (z (blockOf j).succ) j *
          ((if j = j then t else z (blockOf j).succ j) - z (blockOf j).succ j) at hvi
        simpa [← hxj] using hvi
      · intro i _ hne
        change gradΦ (z (blockOf j).succ) i *
          ((if i = j then t else z (blockOf j).succ i) - z (blockOf j).succ i) = 0; simp [hne]
      · intro hnot; exfalso; apply hnot; simp
    set g1 := gradΦ xNext j; set g0 := gradΦ (z (blockOf j).succ) j
    rw [PiLp.sub_apply, hpj]; by_cases hjS : j ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjS h]
      have hx_nonneg : 0 ≤ xNext j := hxj ▸ hzb_S j hjS
      have hg0_nonneg : 0 ≤ g0 := by linarith [hgrad_coord (xNext j + 1) (fun _ ↦ by linarith)]
      have hcomp : g0 * xNext j = 0 := by
        linarith [hgrad_coord 0 (fun _ ↦ le_rfl), mul_nonneg hg0_nonneg hx_nonneg]
      rcases eq_or_lt_of_le hx_nonneg with hx0 | hxpos
      · rw [← hx0, zero_sub, zero_sub, abs_neg]
        rcases le_total (-g1) 0 with hneg | hpos
        · rw [max_eq_right hneg, abs_zero]; exact abs_nonneg _
        · rw [max_eq_left hpos, abs_of_nonneg hpos, abs_sub_comm]
          exact (show -g1 ≤ g0 - g1 by linarith).trans (le_abs_self _)
      · rw [(mul_eq_zero.mp hcomp).resolve_right hxpos.ne', sub_zero]
        rcases le_total (xNext j - g1) 0 with hle | hge
        · rw [max_eq_right hle, sub_zero, abs_of_nonneg hx_nonneg]
          exact (show xNext j ≤ g1 by linarith).trans (le_abs_self g1)
        · rw [max_eq_left hge, sub_sub_cancel]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjS, sub_sub_cancel]
      have hg0_zero : g0 = 0 := by
        linarith [hgrad_coord (xNext j + 1) (fun h ↦ absurd h hjS),
          hgrad_coord (xNext j - 1) (fun h ↦ absurd h hjS)]
      rw [hg0_zero, sub_zero]
  have hsq : ‖xNext - p‖ ^ 2 ≤ ∑ b : Fin m, ‖gradΦ xNext - gradΦ (z b.succ)‖ ^ 2 := by
    rw [norm_euclideanSpace_sq]
    have h1 : ∑ j : Fin N, ((xNext - p) j) ^ 2 ≤
        ∑ j : Fin N, (gradΦ xNext j - gradΦ (z (blockOf j).succ) j) ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [← sq_abs ((xNext - p) j), ← sq_abs (gradΦ xNext j - gradΦ (z (blockOf j).succ) j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
    have hrhs : ∑ b : Fin m, ‖gradΦ xNext - gradΦ (z b.succ)‖ ^ 2 =
        ∑ j : Fin N, ∑ b : Fin m, (gradΦ xNext j - gradΦ (z b.succ) j) ^ 2 := by
      rw [← Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [norm_euclideanSpace_sq]; exact Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hrhs]; exact h1.trans (Finset.sum_le_sum fun j _ ↦
      Finset.single_le_sum (f := fun b : Fin m ↦ (gradΦ xNext j - gradΦ (z b.succ) j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (blockOf j)))
  have hsum_le : ∑ b : Fin m, ‖gradΦ xNext - gradΦ (z b.succ)‖ ^ 2 ≤
      ((m : ℝ) * K * ‖xNext - z 0‖) ^ 2 := by
    have h1 : ∑ b : Fin m, ‖gradΦ xNext - gradΦ (z b.succ)‖ ^ 2 ≤
        (m : ℝ) * (K * ‖xNext - z 0‖) ^ 2 :=
      (Finset.sum_le_sum fun b _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hlip b) 2).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul, xNext])
    have hm_le : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · nlinarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0]
    exact (h1.trans (mul_le_mul_of_nonneg_right hm_le (sq_nonneg _))).trans_eq (by ring)
  have hbound_sq := hsq.trans hsum_le
  nlinarith [sq_nonneg (‖xNext - p‖ - (m : ℝ) * K * ‖xNext - z 0‖), norm_nonneg (xNext - p),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hK_nonneg) (norm_nonneg (xNext - z 0))]

private theorem exists_hoffman_bound_orthant_optSet {N M : ℕ}
    (S : Finset (Fin N)) (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (dStar xStar : EuclideanSpace ℝ (Fin N)) (hxStar : xStar ∈ orthantPolyhedron S) :
    let X : Set (EuclideanSpace ℝ (Fin N)) :=
      {z ∈ orthantPolyhedron S | A z = A xStar ∧ ⟪dStar, z - xStar⟫ = 0}
    ∃ c > 0, ∀ x ∈ orthantPolyhedron S, ∃ xOpt ∈ X,
      ‖x - xOpt‖ ≤ c * (‖A x - A xStar‖ + |⟪dStar, x - xStar⟫|) := by
  intro X
  let F := WithLp 2 (EuclideanSpace ℝ (Fin M) × ℝ)
  let eLp := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin M)) ℝ).symm
  let pairCLM : EuclideanSpace ℝ (Fin N) →L[ℝ] F :=
    eLp.toContinuousLinearMap.comp (A.prod (innerSL ℝ dStar))
  let target : F := WithLp.toLp 2 (A xStar, ⟪dStar, xStar⟫)
  have hpair_apply (z : EuclideanSpace ℝ (Fin N)) :
      pairCLM z = WithLp.toLp 2 (A z, ⟪dStar, z⟫) := rfl
  have hX_eq : {z ∈ orthantPolyhedron S | pairCLM z = target} = X := by
    ext z; simp only [X, mem_ofPred_eq, hpair_apply, target, inner_sub_right, sub_eq_zero]
    refine ⟨fun ⟨hzS, hEq⟩ ↦ ⟨hzS, congrArg Prod.fst (congrArg WithLp.ofLp hEq),
      congrArg Prod.snd (congrArg WithLp.ofLp hEq)⟩, fun ⟨hzS, hAz, hd⟩ ↦ ⟨hzS, by rw [hAz, hd]⟩⟩
  have hne : ({z ∈ orthantPolyhedron S | pairCLM z = target}).Nonempty :=
    ⟨xStar, hxStar, by simp [hpair_apply, target]⟩
  obtain ⟨c, hc_pos, hc⟩ := TauCeti.exists_hoffman_bound_inter_affine
    (isConvexPolyhedron_orthantPolyhedron S) pairCLM target hne
  refine ⟨c, hc_pos, fun x hxS ↦ ?_⟩
  let hpoly := TauCeti.isConvexPolyhedron_inter_affine
    (isConvexPolyhedron_orthantPolyhedron S) pairCLM target
  let xOpt := GameTheory.hilbertProjection {z ∈ orthantPolyhedron S | pairCLM z = target}
    hne hpoly.isClosed.isComplete hpoly.convex x
  have hnorm_le : ‖pairCLM x - target‖ ≤ ‖A x - A xStar‖ + |⟪dStar, x - xStar⟫| := by
    have hsq : ‖pairCLM x - target‖ ^ 2 = ‖A x - A xStar‖ ^ 2 + |⟪dStar, x - xStar⟫| ^ 2 := by
      rw [show pairCLM x - target = WithLp.toLp 2 (A x - A xStar, ⟪dStar, x - xStar⟫) by
        rw [hpair_apply, ← WithLp.toLp_sub, Prod.mk_sub_mk, ← inner_sub_right],
        WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
    have hsq_le : ‖pairCLM x - target‖ ^ 2 ≤ (‖A x - A xStar‖ + |⟪dStar, x - xStar⟫|) ^ 2 := by
      rw [hsq]; nlinarith [norm_nonneg (A x - A xStar), abs_nonneg ⟪dStar, x - xStar⟫]
    exact le_of_sq_le_sq_of_nonneg hsq_le
      (add_nonneg (norm_nonneg _) (abs_nonneg _))
  exact ⟨xOpt, hX_eq ▸ GameTheory.hilbertProjection_mem _ _ _ _ _,
    (hc x hxS).trans (mul_le_mul_of_nonneg_left hnorm_le hc_pos.le)⟩

private theorem sweep_telescoping_sum {m : ℕ} (f : Fin (m + 1) → ℝ) :
    ∑ b : Fin m, (f b.castSucc - f b.succ) = f 0 - f (Fin.last m) := by
  induction m with
  | zero => simp [Fin.last]
  | succ n ih =>
    have hconv : ∑ i : Fin n, (f i.castSucc.castSucc - f i.castSucc.succ) =
        ∑ i : Fin n, (f i.castSucc.castSucc - f i.succ.castSucc) :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    have hih := ih (fun i ↦ f i.castSucc); simp only [Fin.castSucc_zero] at hih
    rw [Fin.sum_univ_castSucc, hconv, hih, Fin.succ_last]; ring

private theorem norm_last_sub_succ_le {N m : ℕ} {S : Finset (Fin N)} {blockOf : Fin N → Fin m}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {z : Fin (m + 1) → EuclideanSpace ℝ (Fin N)}
    (hstep : ∀ b : Fin m, IsBlockExactMinStep S blockOf Φ b (z b.castSucc) (z b.succ))
    (b : Fin m) : ‖z (Fin.last m) - z b.succ‖ ≤ ‖z (Fin.last m) - z 0‖ := by
  have hle_sq : ‖z (Fin.last m) - z b.succ‖ ^ 2 ≤ ‖z (Fin.last m) - z 0‖ ^ 2 := by
    rw [norm_euclideanSpace_sq, norm_euclideanSpace_sq]; refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [PiLp.sub_apply]; by_cases hjb : (blockOf j).1 ≤ b.1
    · rw [blockSteps_coord_eq_last hstep rfl,
        blockSteps_coord_eq_after hstep rfl (i := b.succ) (by simp [Fin.val_succ]; omega),
        sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [blockSteps_coord_eq_before hstep rfl (i := b.succ) (by simp [Fin.val_succ]; omega)]
  exact le_of_sq_le_sq_of_nonneg hle_sq (norm_nonneg _)

private theorem proj_vi_inner_le {N : ℕ} {S : Finset (Fin N)}
    (xNext gradNext : EuclideanSpace ℝ (Fin N)) {xOpt : EuclideanSpace ℝ (Fin N)}
    (hxOpt_S : xOpt ∈ orthantPolyhedron S) :
    let p := GameTheory.hilbertProjection (orthantPolyhedron S) (nonempty_orthantPolyhedron S)
      (isClosed_orthantPolyhedron S).isComplete (convex_orthantPolyhedron S) (xNext - gradNext)
    ⟪gradNext, p - xOpt⟫ ≤ ‖xNext - p‖ * ‖xNext - xOpt‖ := by
  intro p
  have hproj_vi : ⟪(xNext - gradNext) - p, xOpt - p⟫ ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero (nonempty_orthantPolyhedron S)
      (isClosed_orthantPolyhedron S).isComplete (convex_orthantPolyhedron S)
      (xNext - gradNext) hxOpt_S
  rw [show (xNext - gradNext) - p = (xNext - p) - gradNext by abel,
    show xOpt - p = -(p - xOpt) by abel, inner_neg_right, inner_sub_left] at hproj_vi
  have h2 : ⟪xNext - p, p - xOpt⟫ ≤ ‖xNext - p‖ * ‖xNext - xOpt‖ := by
    rw [show p - xOpt = (xNext - xOpt) - (xNext - p) by abel, inner_sub_right,
      real_inner_self_eq_norm_sq]
    linarith [real_inner_le_norm (xNext - p) (xNext - xOpt), sq_nonneg ‖xNext - p‖]
  linarith

end LinearRateAux

/-! ### Global linear convergence of exact cyclic block coordinate descent -/

section MainTheorem

/-- **Luo–Tseng global linear convergence theorem for exact cyclic block coordinate descent.**

Consider `min_{x ∈ orthantPolyhedron S} Φ(x)` where `Φ(x) = g(A x) + ⟪q, x⟫`, `g` is
differentiable on `EuclideanSpace ℝ (Fin M)`, and on the sublevel closed ball
`B = Metric.closedBall 0 R` (containing `A x` for all `x ∈ orthantPolyhedron S` with
`Φ(x) ≤ Φ(xSeq 0)`), `g` is `σ`-strongly convex (`σ > 0`) with `L`-Lipschitz gradient (`L > 0`).
If `(xSeq k)` is generated by exact cyclic block coordinate descent sweeps `(zSeq k)` satisfying
block quadratic sufficient descent with constant `μBlk > 0` and `xStar` minimizes `Φ` on
`orthantPolyhedron S`, then there exists `ρ ∈ (0, 1)` such that for every `k : ℕ`:
`Φ(xSeq k) - Φ(xStar) ≤ ρ ^ k * (Φ(xSeq 0) - Φ(xStar))` and
`‖A (xSeq k) - A xStar‖ ≤ √(2 * (Φ(xSeq 0) - Φ(xStar)) / σ) * (√ρ) ^ k`. -/
theorem cyclicBlockDescent_linear_rate {N M m : ℕ}
    {S : Finset (Fin N)} {blockOf : Fin N → Fin m} {g : EuclideanSpace ℝ (Fin M) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)}
    {q xStar : EuclideanSpace ℝ (Fin N)} {xSeq : ℕ → EuclideanSpace ℝ (Fin N)}
    {zSeq : ℕ → Fin (m + 1) → EuclideanSpace ℝ (Fin N)} {R σ L μBlk : ℝ}
    (hg_deriv : ∀ y, HasFDerivAt g (innerSL ℝ (gradG y)) y) (hx0 : xSeq 0 ∈ orthantPolyhedron S)
    (hz_start : ∀ k, zSeq k 0 = xSeq k) (hz_end : ∀ k, zSeq k (Fin.last m) = xSeq (k + 1))
    (hz_step : ∀ k (b : Fin m),
      IsBlockExactMinStep S blockOf (compositeLinearObj g A q) b
        (zSeq k b.castSucc) (zSeq k b.succ))
    (hμBlk : 0 < μBlk)
    (hdesc : ∀ k (b : Fin m),
      μBlk / 2 * ‖zSeq k b.succ - zSeq k b.castSucc‖ ^ 2 ≤
        compositeLinearObj g A q (zSeq k b.castSucc) - compositeLinearObj g A q (zSeq k b.succ))
    (hxStar : xStar ∈ orthantPolyhedron S)
    (hxStar_min : ∀ y ∈ orthantPolyhedron S,
      compositeLinearObj g A q xStar ≤ compositeLinearObj g A q y)
    (hsub_ball : ∀ x ∈ orthantPolyhedron S,
      compositeLinearObj g A q x ≤ compositeLinearObj g A q (xSeq 0) → ‖A x‖ ≤ R)
    (hσ : 0 < σ)
    (hg_sc : ∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin M)) R,
      ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin M)) R,
        g y₁ + ⟪gradG y₁, y₂ - y₁⟫ + σ / 2 * ‖y₂ - y₁‖ ^ 2 ≤ g y₂)
    (hL : 0 < L)
    (hg_lip : ∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin M)) R,
      ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin M)) R, ‖gradG y₁ - gradG y₂‖ ≤ L * ‖y₁ - y₂‖) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ k : ℕ,
      compositeLinearObj g A q (xSeq k) - compositeLinearObj g A q xStar ≤
        ρ ^ k * (compositeLinearObj g A q (xSeq 0) - compositeLinearObj g A q xStar) ∧
      ‖A (xSeq k) - A xStar‖ ≤
        Real.sqrt
          (2 * (compositeLinearObj g A q (xSeq 0) - compositeLinearObj g A q xStar) / σ) *
          (Real.sqrt ρ) ^ k := by
  classical
  let Φ := compositeLinearObj g A q
  let gradΦ := compositeLinearGrad gradG A q
  let dStar := gradΦ xStar
  have hΦ_deriv (x : EuclideanSpace ℝ (Fin N)) : HasFDerivAt Φ (innerSL ℝ (gradΦ x)) x :=
    hasFDerivAt_compositeLinearObj A q x (hg_deriv (A x))
  have hR_nn : 0 ≤ R := (norm_nonneg (A (xSeq 0))).trans (hsub_ball (xSeq 0) hx0 le_rfl)
  have hAxStar_B : A xStar ∈ closedBall (0 : EuclideanSpace ℝ (Fin M)) R :=
    mem_closedBall_zero_iff.mpr (hsub_ball xStar hxStar (hxStar_min (xSeq 0) hx0))
  obtain ⟨hdStar_out, hdStar_nonneg, hdStar_comp⟩ :=
    optimal_grad_orthant_props hg_deriv hxStar hxStar_min
  have hdStar_vi : ∀ y ∈ orthantPolyhedron S, 0 ≤ ⟪dStar, y - xStar⟫ :=
    fun y hy ↦ inner_compositeLinearGrad_nonneg_of_min hg_deriv hxStar hxStar_min hy
  have hdStar_decomp (x : EuclideanSpace ℝ (Fin N)) :
      ⟪dStar, x - xStar⟫ = ⟪gradG (A xStar), A x - A xStar⟫ + ⟪q, x - xStar⟫ ∧
      Φ x - Φ xStar = (g (A x) - g (A xStar)) + ⟪q, x - xStar⟫ := by
    refine ⟨?_, by simp only [Φ, compositeLinearObj_apply, inner_sub_right]; ring⟩
    simp only [dStar, gradΦ, compositeLinearGrad_apply, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left, map_sub]
  have hΦ_sc (x : EuclideanSpace ℝ (Fin N)) (hxB : A x ∈ closedBall 0 R) :
      ⟪dStar, x - xStar⟫ + σ / 2 * ‖A x - A xStar‖ ^ 2 ≤ Φ x - Φ xStar := by
    linarith only [hg_sc (A xStar) hAxStar_B (A x) hxB, (hdStar_decomp x).1, (hdStar_decomp x).2]
  have hΦ_smooth (x : EuclideanSpace ℝ (Fin N)) (hxB : A x ∈ closedBall 0 R) :
      Φ x - Φ xStar ≤ ⟪dStar, x - xStar⟫ + L / 2 * ‖A x - A xStar‖ ^ 2 := by
    linarith only [descent_lemma_on_closedBall hg_deriv hg_lip hAxStar_B hxB,
      (hdStar_decomp x).1, (hdStar_decomp x).2]
  have hgradΦ_lip (x₁ x₂ : EuclideanSpace ℝ (Fin N))
      (hx₁ : A x₁ ∈ closedBall 0 R) (hx₂ : A x₂ ∈ closedBall 0 R) :
      ‖gradΦ x₁ - gradΦ x₂‖ ≤ ‖A‖ * L * ‖A x₁ - A x₂‖ := by
    have hsub : gradΦ x₁ - gradΦ x₂ = A.adjoint (gradG (A x₁) - gradG (A x₂)) := by
      simp only [gradΦ, compositeLinearGrad_apply, map_sub]; abel
    rw [hsub]
    calc ‖A.adjoint (gradG (A x₁) - gradG (A x₂))‖
        ≤ ‖A.adjoint‖ * ‖gradG (A x₁) - gradG (A x₂)‖ := A.adjoint.le_opNorm _
      _ = ‖A‖ * ‖gradG (A x₁) - gradG (A x₂)‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖A‖ * (L * ‖A x₁ - A x₂‖) :=
          mul_le_mul_of_nonneg_left (hg_lip _ hx₁ _ hx₂) (norm_nonneg A)
      _ = ‖A‖ * L * ‖A x₁ - A x₂‖ := by ring
  have hx_inv : ∀ k, xSeq k ∈ orthantPolyhedron S ∧ Φ (xSeq k) ≤ Φ (xSeq 0) := fun k ↦ by
    induction k with
    | zero => exact ⟨hx0, le_rfl⟩
    | succ k ih =>
      have hzk0 : zSeq k 0 ∈ orthantPolyhedron S := hz_start k ▸ ih.1
      have hle : Φ (xSeq (k + 1)) ≤ Φ (xSeq k) := by
        rw [← hz_end k, ← hz_start k]; exact blockSteps_antitone hzk0 (hz_step k) (Fin.zero_le _)
      exact ⟨hz_end k ▸ blockSteps_mem_orthantPolyhedron hzk0 (hz_step k) (Fin.last m),
        hle.trans ih.2⟩
  have hx_mem (k : ℕ) := (hx_inv k).1
  have hx_le0 (k : ℕ) := (hx_inv k).2
  have hx_B (k : ℕ) : A (xSeq k) ∈ closedBall 0 R :=
    mem_closedBall_zero_iff.mpr (hsub_ball (xSeq k) (hx_mem k) (hx_le0 k))
  have hz_mem (k : ℕ) (i : Fin (m + 1)) : zSeq k i ∈ orthantPolyhedron S :=
    blockSteps_mem_orthantPolyhedron (hz_start k ▸ hx_mem k) (hz_step k) i
  have hz_le (k : ℕ) (i : Fin (m + 1)) : Φ (zSeq k i) ≤ Φ (xSeq k) :=
    hz_start k ▸ blockSteps_antitone (hz_start k ▸ hx_mem k) (hz_step k) (Fin.zero_le i)
  have hz_B (k : ℕ) (i : Fin (m + 1)) : A (zSeq k i) ∈ closedBall 0 R :=
    mem_closedBall_zero_iff.mpr (hsub_ball _ (hz_mem k i) ((hz_le k i).trans (hx_le0 k)))
  have hsweep_desc (k : ℕ) :
      μBlk / 2 * ‖xSeq (k + 1) - xSeq k‖ ^ 2 ≤ Φ (xSeq k) - Φ (xSeq (k + 1)) := by
    rw [← hz_end k, ← hz_start k, blockSteps_norm_sub_sq_eq_sum (hz_step k), Finset.mul_sum,
      ← sweep_telescoping_sum (fun i ↦ Φ (zSeq k i))]
    exact Finset.sum_le_sum fun b _ ↦ hdesc k b
  have hproj_step (k : ℕ) :
      ‖xSeq (k + 1) - GameTheory.hilbertProjection (orthantPolyhedron S)
          (nonempty_orthantPolyhedron S) (isClosed_orthantPolyhedron S).isComplete
          (convex_orthantPolyhedron S) (xSeq (k + 1) - gradΦ (xSeq (k + 1)))‖ ≤
        (m : ℝ) * (‖A‖ ^ 2 * L) * ‖xSeq (k + 1) - xSeq k‖ := by
    have hlip_b (b : Fin m) : ‖gradΦ (zSeq k (Fin.last m)) - gradΦ (zSeq k b.succ)‖ ≤
        ‖A‖ ^ 2 * L * ‖zSeq k (Fin.last m) - zSeq k 0‖ := by
      have h1 := hgradΦ_lip _ _ (hz_B k (Fin.last m)) (hz_B k b.succ)
      have h2 : ‖A (zSeq k (Fin.last m)) - A (zSeq k b.succ)‖ ≤
          ‖A‖ * ‖zSeq k (Fin.last m) - zSeq k 0‖ := by
        rw [← map_sub]; exact (A.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_last_sub_succ_le (hz_step k) b) (norm_nonneg A))
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)
    simpa [hz_start k, hz_end k] using norm_sub_proj_le_of_cyclic_sweep (hz_step k)
      (fun b ↦ hΦ_deriv (zSeq k b.succ)) (by positivity) hlip_b
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_hoffman_bound_orthant_optSet S A dStar xStar hxStar
  let SPos : Finset (Fin N) := S.filter fun j ↦ 0 < dStar j
  let δStar : ℝ := if hne : SPos.Nonempty then (1 / 2) * SPos.inf' hne dStar else 1
  have hδStar_pos : 0 < δStar := by
    dsimp only [δStar]; split_ifs with hne
    · linarith only [(Finset.lt_inf'_iff hne).mpr fun j hj ↦ (Finset.mem_filter.mp hj).2]
    · exact zero_lt_one
  have hδStar_le : ∀ j ∈ S, 0 < dStar j → 2 * δStar ≤ dStar j := fun j hjS hjpos ↦ by
    have hj : j ∈ SPos := Finset.mem_filter.mpr ⟨hjS, hjpos⟩
    dsimp only [δStar]; split_ifs with hne
    · linarith only [Finset.inf'_le dStar hj]
    · exact absurd ⟨j, hj⟩ hne
  let Δ (k : ℕ) : ℝ := Φ (xSeq k) - Φ xStar
  have hΔ_nn (k : ℕ) : 0 ≤ Δ k := sub_nonneg.mpr (hxStar_min (xSeq k) (hx_mem k))
  let ε₁ : ℝ := σ * δStar ^ 2 / (2 * (‖A‖ * L + 1) ^ 2)
  have hε₁_pos : 0 < ε₁ := by positivity
  let Mstep : ℝ := (m : ℝ) * (‖A‖ ^ 2 * L) + 1
  have hMstep_pos : 0 < Mstep := by positivity
  let Kloc : ℝ := (‖A‖ * L + c₁) / σ
  have hKloc_pos : 0 < Kloc := by positivity
  let Cloc : ℝ := L / 2 * (Kloc * Mstep) ^ 2
  have hCloc_nn : 0 ≤ Cloc := by positivity
  let D₀ : ℝ := c₁ * (2 * R + Δ 0) + 1
  have hD₀_pos : 0 < D₀ := by
    have hm := mul_nonneg hc₁_pos.le (by linarith only [hR_nn, hΔ_nn 0] : 0 ≤ 2 * R + Δ 0)
    dsimp only [D₀]; linarith only [hm]
  let G₀ : ℝ := ‖dStar‖ + ‖A‖ * L * (2 * R) + 1
  have hG₀_pos : 0 < G₀ := by positivity
  let Cfar : ℝ := (D₀ + G₀) * Mstep
  have hCfar_pos : 0 < Cfar := mul_pos (add_pos hD₀_pos hG₀_pos) hMstep_pos
  let γ₁ : ℝ := μBlk / (μBlk + 2 * Cloc)
  let γ₂ : ℝ := (μBlk * ε₁) / (μBlk * ε₁ + 4 * Cfar ^ 2)
  let γ : ℝ := min (1 / 2) (min γ₁ γ₂)
  have hγ_pos : 0 < γ := lt_min (by norm_num)
    (lt_min (div_pos hμBlk (by positivity)) (div_pos (mul_pos hμBlk hε₁_pos) (by positivity)))
  have hγ_half : γ ≤ 1 / 2 := min_le_left _ _
  have hγ_1 : γ ≤ γ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hγ_2 : γ ≤ γ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hlin_step (k : ℕ) : γ * Δ k ≤ Δ k - Δ (k + 1) := by
    have hdiff_desc : μBlk / 2 * ‖xSeq (k + 1) - xSeq k‖ ^ 2 ≤ Δ k - Δ (k + 1) := by
      dsimp only [Δ]; linarith only [hsweep_desc k]
    let p := GameTheory.hilbertProjection (orthantPolyhedron S) (nonempty_orthantPolyhedron S)
      (isClosed_orthantPolyhedron S).isComplete (convex_orthantPolyhedron S)
      (xSeq (k + 1) - gradΦ (xSeq (k + 1)))
    have hp_mem : p ∈ orthantPolyhedron S := GameTheory.hilbertProjection_mem _ _ _ _ _
    have hxp_le : ‖xSeq (k + 1) - p‖ ≤ Mstep * ‖xSeq (k + 1) - xSeq k‖ :=
      (hproj_step k).trans (mul_le_mul_of_nonneg_right (by simp [Mstep]) (norm_nonneg _))
    obtain ⟨xOpt, ⟨hxOpt_S, hAxOpt, hdStar_xOpt⟩, hxOpt_dist⟩ :=
      hc₁ (xSeq (k + 1)) (hx_mem (k + 1))
    have hproj_vi : ⟪gradΦ (xSeq (k + 1)), p - xOpt⟫ ≤
        ‖xSeq (k + 1) - p‖ * ‖xSeq (k + 1) - xOpt‖ :=
      proj_vi_inner_le (xSeq (k + 1)) (gradΦ (xSeq (k + 1))) hxOpt_S
    by_cases hsmall : Δ k ≤ ε₁
    · have hlin_zero : ⟪dStar, xSeq (k + 1) - xStar⟫ = 0 := by
        rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
        by_cases hjS : j ∈ S
        · rcases (hdStar_nonneg j hjS).eq_or_lt with h0 | hjpos
          · change _ * dStar j = 0; rw [← h0, mul_zero]
          · let b := blockOf j
            have hzb_le : Φ (zSeq k b.succ) - Φ xStar ≤ ε₁ := by
              dsimp only [Δ] at hsmall; linarith only [hsmall, hz_le k b.succ]
            have hAz_le : ‖A (zSeq k b.succ) - A xStar‖ ≤ δStar / (‖A‖ * L + 1) := by
              have h1 : σ / 2 * ‖A (zSeq k b.succ) - A xStar‖ ^ 2 ≤ ε₁ := by
                linarith only [hzb_le, hΦ_sc (zSeq k b.succ) (hz_B k b.succ),
                  hdStar_vi (zSeq k b.succ) (hz_mem k b.succ)]
              have h2 : ‖A (zSeq k b.succ) - A xStar‖ ^ 2 ≤ (δStar / (‖A‖ * L + 1)) ^ 2 := by
                rw [div_pow, le_div_iff₀ (by positivity)]
                dsimp only [ε₁] at h1; rw [le_div_iff₀ (by positivity)] at h1
                exact le_of_mul_le_mul_left (by linarith only [h1] :
                  σ * (‖A (zSeq k b.succ) - A xStar‖ ^ 2 * (‖A‖ * L + 1) ^ 2) ≤ σ * δStar ^ 2) hσ
              exact le_of_sq_le_sq_of_nonneg h2 (by positivity)
            have hdiff_grad : ‖gradΦ (zSeq k b.succ) - dStar‖ < δStar := by
              have h1 := hgradΦ_lip (zSeq k b.succ) xStar (hz_B k b.succ) hAxStar_B
              have h2 := mul_le_mul_of_nonneg_left hAz_le (show 0 ≤ ‖A‖ * L by positivity)
              have h3 : ‖A‖ * L * (δStar / (‖A‖ * L + 1)) < δStar := by
                rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
                linarith only [show δStar * (‖A‖ * L + 1) = ‖A‖ * L * δStar + δStar by ring,
                  hδStar_pos]
              exact (h1.trans h2).trans_lt h3
            have hcoord_lt : |gradΦ (zSeq k b.succ) j - dStar j| < δStar :=
              (by simpa [PiLp.sub_apply, Real.norm_eq_abs] using
                PiLp.norm_apply_le (gradΦ (zSeq k b.succ) - dStar) j :
                |gradΦ (zSeq k b.succ) j - dStar j| ≤ _).trans_lt hdiff_grad
            have hxj0 : xSeq (k + 1) j = 0 := by
              rw [← hz_end k, blockSteps_coord_eq_last (hz_step k) rfl]
              exact (hz_step k b).coord_eq_zero_of_grad_pos (hΦ_deriv (zSeq k b.succ)) hjS rfl
                (by linarith only [hδStar_pos, hδStar_le j hjS hjpos, (abs_lt.mp hcoord_lt).1])
            change (xSeq (k + 1) j - xStar j) * dStar j = 0
            rw [hxj0, zero_sub, neg_mul, mul_comm, hdStar_comp j hjS, neg_zero]
        · change _ * dStar j = 0; rw [hdStar_out j hjS, mul_zero]
      have hxOpt_dist' : ‖xSeq (k + 1) - xOpt‖ ≤ c₁ * ‖A (xSeq (k + 1)) - A xStar‖ := by
        simpa [hlin_zero] using hxOpt_dist
      have hopt_vi : 0 ≤ ⟪dStar, p - xOpt⟫ := by
        rw [show p - xOpt = (p - xStar) - (xOpt - xStar) by abel, inner_sub_right, hdStar_xOpt]
        linarith only [hdStar_vi p hp_mem]
      have hmon : σ * ‖A (xSeq (k + 1)) - A xStar‖ ^ 2 ≤
          ⟪gradΦ (xSeq (k + 1)) - dStar, xSeq (k + 1) - xOpt⟫ := by
        have hsc1 := hg_sc (A (xSeq (k + 1))) (hx_B (k + 1)) (A xStar) hAxStar_B
        have hsc2 := hg_sc (A xStar) hAxStar_B (A (xSeq (k + 1))) (hx_B (k + 1))
        have hsub : gradΦ (xSeq (k + 1)) - dStar =
            A.adjoint (gradG (A (xSeq (k + 1))) - gradG (A xStar)) := by
          simp only [dStar, gradΦ, compositeLinearGrad_apply, map_sub]; abel
        rw [hsub, ContinuousLinearMap.adjoint_inner_left, map_sub, hAxOpt, inner_sub_left]
        rw [norm_sub_rev (A xStar) (A (xSeq (k + 1))),
          show A xStar - A (xSeq (k + 1)) = -(A (xSeq (k + 1)) - A xStar) by abel,
          inner_neg_right] at hsc1
        linarith only [hsc1, hsc2]
      have hres_le : ‖A (xSeq (k + 1)) - A xStar‖ ≤ Kloc * ‖xSeq (k + 1) - p‖ := by
        have hsplit : ⟪gradΦ (xSeq (k + 1)) - dStar, xSeq (k + 1) - xOpt⟫ =
            ⟪gradΦ (xSeq (k + 1)) - dStar, xSeq (k + 1) - p⟫ +
            ⟪gradΦ (xSeq (k + 1)) - dStar, p - xOpt⟫ := by
          rw [← inner_add_right, sub_add_sub_cancel]
        have ht1 : ⟪gradΦ (xSeq (k + 1)) - dStar, xSeq (k + 1) - p⟫ ≤
            ‖A‖ * L * ‖A (xSeq (k + 1)) - A xStar‖ * ‖xSeq (k + 1) - p‖ :=
          (real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hgradΦ_lip _ _ (hx_B (k + 1)) hAxStar_B) (norm_nonneg _))
        have ht2 : ⟪gradΦ (xSeq (k + 1)) - dStar, p - xOpt⟫ ≤
            c₁ * ‖A (xSeq (k + 1)) - A xStar‖ * ‖xSeq (k + 1) - p‖ := by
          rw [inner_sub_left]
          have hm := (mul_le_mul_of_nonneg_left hxOpt_dist' (norm_nonneg (xSeq (k + 1) - p)))
            |>.trans_eq (by ring :
              ‖xSeq (k + 1) - p‖ * (c₁ * ‖A (xSeq (k + 1)) - A xStar‖) =
                c₁ * ‖A (xSeq (k + 1)) - A xStar‖ * ‖xSeq (k + 1) - p‖)
          linarith only [hproj_vi, hopt_vi, hm]
        by_cases h0 : ‖A (xSeq (k + 1)) - A xStar‖ = 0
        · rw [h0]; exact mul_nonneg hKloc_pos.le (norm_nonneg _)
        · have hmul_bound : σ * ‖A (xSeq (k + 1)) - A xStar‖ * ‖A (xSeq (k + 1)) - A xStar‖ ≤
              ((‖A‖ * L + c₁) * ‖xSeq (k + 1) - p‖) * ‖A (xSeq (k + 1)) - A xStar‖ := by
            have hl : σ * ‖A (xSeq (k + 1)) - A xStar‖ * ‖A (xSeq (k + 1)) - A xStar‖ =
                σ * ‖A (xSeq (k + 1)) - A xStar‖ ^ 2 := by ring
            have hr : ((‖A‖ * L + c₁) * ‖xSeq (k + 1) - p‖) * ‖A (xSeq (k + 1)) - A xStar‖ =
                ‖A‖ * L * ‖A (xSeq (k + 1)) - A xStar‖ * ‖xSeq (k + 1) - p‖ +
                c₁ * ‖A (xSeq (k + 1)) - A xStar‖ * ‖xSeq (k + 1) - p‖ := by ring
            linarith only [hmon, hsplit, ht1, ht2, hl, hr]
          have hm := le_of_mul_le_mul_right hmul_bound
            (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
          dsimp only [Kloc]; rw [div_mul_eq_mul_div, le_div_iff₀ hσ]; linarith only [hm]
      have hΔk1_le : Δ (k + 1) ≤ Cloc * ‖xSeq (k + 1) - xSeq k‖ ^ 2 := by
        have hsm := hΦ_smooth (xSeq (k + 1)) (hx_B (k + 1))
        rw [hlin_zero, zero_add] at hsm
        have hsq' : ‖A (xSeq (k + 1)) - A xStar‖ ^ 2 ≤
            (Kloc * Mstep * ‖xSeq (k + 1) - xSeq k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((hres_le.trans
            (mul_le_mul_of_nonneg_left hxp_le hKloc_pos.le)).trans_eq (mul_assoc _ _ _).symm) 2
        exact (hsm.trans (mul_le_mul_of_nonneg_left
          (hsq'.trans_eq (mul_pow _ _ _)) (by positivity))).trans_eq
          (by dsimp only [Cloc]; ring)
      exact (mul_le_mul_of_nonneg_right hγ_1 (hΔ_nn k)).trans
        (γ₁_step_algebra hμBlk hCloc_nn hdiff_desc hΔk1_le)
    · push Not at hsmall
      by_cases hhalf : Δ (k + 1) ≤ Δ k / 2
      · exact (mul_le_mul_of_nonneg_right hγ_half (hΔ_nn k)).trans (by linarith only [hhalf])
      · push Not at hhalf
        have hΦ_xOpt : Φ xOpt = Φ xStar := by
          have h1 := hΦ_sc xOpt (hAxOpt ▸ hAxStar_B)
          have h2 := hΦ_smooth xOpt (hAxOpt ▸ hAxStar_B)
          rw [hAxOpt, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, hdStar_xOpt,
            add_zero] at h1 h2; linarith only [h1, h2]
        have hAx_diff : ‖A (xSeq (k + 1)) - A xStar‖ ≤ 2 * R := (norm_sub_le _ _).trans (by
          linarith only [mem_closedBall_zero_iff.mp (hx_B (k + 1)),
            mem_closedBall_zero_iff.mp hAxStar_B])
        have hdStar_le : |⟪dStar, xSeq (k + 1) - xStar⟫| ≤ Δ 0 := by
          rw [abs_of_nonneg (hdStar_vi (xSeq (k + 1)) (hx_mem (k + 1)))]
          have hq : 0 ≤ σ / 2 * ‖A (xSeq (k + 1)) - A xStar‖ ^ 2 := by positivity
          have hsc := hΦ_sc (xSeq (k + 1)) (hx_B (k + 1))
          have hle := hx_le0 (k + 1); dsimp only [Δ]; linarith only [hq, hsc, hle]
        have hdist_D₀ : ‖xSeq (k + 1) - xOpt‖ ≤ D₀ := by
          have h1 := mul_le_mul_of_nonneg_left (add_le_add hAx_diff hdStar_le) hc₁_pos.le
          dsimp only [D₀]; linarith only [hxOpt_dist, h1]
        have hgrad_G₀ : ‖gradΦ (xSeq (k + 1))‖ ≤ G₀ := by
          have hlip := hgradΦ_lip (xSeq (k + 1)) xStar (hx_B (k + 1)) hAxStar_B
          have h1 := norm_add_le (gradΦ (xSeq (k + 1)) - dStar) dStar; rw [sub_add_cancel] at h1
          have h2 := mul_le_mul_of_nonneg_left hAx_diff (show 0 ≤ ‖A‖ * L by positivity)
          dsimp only [G₀]; linarith only [hlip, h1, h2]
        have hΔk1_inner : Δ (k + 1) ≤ ⟪gradΦ (xSeq (k + 1)), xSeq (k + 1) - xOpt⟫ := by
          have hsc := hg_sc (A (xSeq (k + 1))) (hx_B (k + 1)) (A xOpt) (hAxOpt ▸ hAxStar_B)
          have hq : 0 ≤ σ / 2 * ‖A xOpt - A (xSeq (k + 1))‖ ^ 2 := by positivity
          have hinner : ⟪gradΦ (xSeq (k + 1)), xOpt - xSeq (k + 1)⟫ =
              ⟪gradG (A (xSeq (k + 1))), A xOpt - A (xSeq (k + 1))⟫ +
              ⟪q, xOpt - xSeq (k + 1)⟫ := by
            simp only [gradΦ, compositeLinearGrad_apply, inner_add_left,
              ContinuousLinearMap.adjoint_inner_left, map_sub]
          have hneg : ⟪gradΦ (xSeq (k + 1)), xOpt - xSeq (k + 1)⟫ =
              -⟪gradΦ (xSeq (k + 1)), xSeq (k + 1) - xOpt⟫ := by
            rw [show xOpt - xSeq (k + 1) = -(xSeq (k + 1) - xOpt) by abel, inner_neg_right]
          have hq_sub := inner_sub_right (𝕜 := ℝ) q xOpt (xSeq (k + 1))
          dsimp only [Δ, Φ] at hΦ_xOpt ⊢
          rw [← hΦ_xOpt, compositeLinearObj_apply, compositeLinearObj_apply] at *
          linarith only [hsc, hq, hinner, hneg, hq_sub]
        have hΔk1_bound : Δ (k + 1) ≤ Cfar * ‖xSeq (k + 1) - xSeq k‖ := by
          have hsplit : ⟪gradΦ (xSeq (k + 1)), xSeq (k + 1) - xOpt⟫ =
              ⟪gradΦ (xSeq (k + 1)), xSeq (k + 1) - p⟫ +
              ⟪gradΦ (xSeq (k + 1)), p - xOpt⟫ := by rw [← inner_add_right, sub_add_sub_cancel]
          have ht1 : ⟪gradΦ (xSeq (k + 1)), xSeq (k + 1) - p⟫ ≤ G₀ * ‖xSeq (k + 1) - p‖ :=
            (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgrad_G₀ (norm_nonneg _))
          have ht2 : ⟪gradΦ (xSeq (k + 1)), p - xOpt⟫ ≤ D₀ * ‖xSeq (k + 1) - p‖ :=
            hproj_vi.trans ((mul_le_mul_of_nonneg_left hdist_D₀
              (norm_nonneg (xSeq (k + 1) - p))).trans_eq (by ring))
          have hsum_p : Δ (k + 1) ≤ (D₀ + G₀) * ‖xSeq (k + 1) - p‖ := by
            have hr : (D₀ + G₀) * ‖xSeq (k + 1) - p‖ =
                G₀ * ‖xSeq (k + 1) - p‖ + D₀ * ‖xSeq (k + 1) - p‖ := by ring
            linarith only [hΔk1_inner, hsplit, ht1, ht2, hr]
          exact (hsum_p.trans
            (mul_le_mul_of_nonneg_left hxp_le (add_pos hD₀_pos hG₀_pos).le)).trans_eq
            (by dsimp only [Cfar]; ring)
        have hsq_far : Δ (k + 1) ^ 2 ≤ Cfar ^ 2 * ‖xSeq (k + 1) - xSeq k‖ ^ 2 :=
          (pow_le_pow_left₀ (hΔ_nn (k + 1)) hΔk1_bound 2).trans_eq (by ring)
        exact (mul_le_mul_of_nonneg_right hγ_2 (hΔ_nn k)).trans
          (γ₂_step_algebra hμBlk hε₁_pos hsmall hhalf hdiff_desc hsq_far)
  refine ⟨1 - γ, ⟨by linarith only [hγ_half], by linarith only [hγ_pos]⟩, fun k ↦ ?_⟩
  have hpow : Δ k ≤ (1 - γ) ^ k * Δ 0 := by
    simpa [Nat.sub_zero] using
      linear_descent_le_pow (k₀ := 0) (fun j _ ↦ hΔ_nn j) (fun j _ ↦ hlin_step j) (Nat.zero_le k)
  refine ⟨hpow, ?_⟩
  have hnorm_sq : ‖A (xSeq k) - A xStar‖ ^ 2 ≤ (2 * Δ 0 / σ) * (1 - γ) ^ k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hσ]
    have hsc := hΦ_sc (xSeq k) (hx_B k)
    have hvi := hdStar_vi (xSeq k) (hx_mem k)
    dsimp only [Δ] at hpow ⊢; linarith only [hpow, hsc, hvi]
  have hsqrt_eq : (Real.sqrt (2 * Δ 0 / σ) * (Real.sqrt (1 - γ)) ^ k) ^ 2 =
      (2 * Δ 0 / σ) * (1 - γ) ^ k := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg two_pos.le (hΔ_nn 0)) hσ.le),
      ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by linarith only [hγ_half])]
  exact le_of_sq_le_sq_of_nonneg (hnorm_sq.trans_eq hsqrt_eq.symm) (by positivity)

end MainTheorem

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def mkFinTwo (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

private theorem mkFinTwo_zero (a b : ℝ) : mkFinTwo a b 0 = a := rfl

private theorem mkFinTwo_one (a b : ℝ) : mkFinTwo a b 1 = b := rfl

private theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-- Non-vacuity witness on `[0, ∞) × ℝ` with rank-deficient `A(x₀, x₁) = x₀ + x₁` (admitting a
nonzero kernel vector), strongly convex quadratic `g(y) = y ^ 2 / 2`, linear tilt `q = (1, 0)`,
and active boundary at `x₀ = 0`: every hypothesis of `cyclicBlockDescent_linear_rate` holds
jointly. -/
theorem exists_cyclicBlockDescent_rankDeficient_witness :
    ∃ (S : Finset (Fin 2)) (g : EuclideanSpace ℝ (Fin 1) → ℝ)
      (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (q : EuclideanSpace ℝ (Fin 2)) (xSeq : ℕ → EuclideanSpace ℝ (Fin 2))
      (zSeq : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 2)),
      (∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ A v = 0) ∧
      (∀ y, HasFDerivAt g (innerSL ℝ (id y)) y) ∧ xSeq 0 ∈ orthantPolyhedron S ∧
      compositeLinearObj g A q 0 < compositeLinearObj g A q (xSeq 0) ∧
      (∀ k, zSeq k 0 = xSeq k) ∧ (∀ k, zSeq k (Fin.last 2) = xSeq (k + 1)) ∧
      (∀ k (b : Fin 2),
        IsBlockExactMinStep S id (compositeLinearObj g A q) b
          (zSeq k b.castSucc) (zSeq k b.succ)) ∧
      (∀ k (b : Fin 2),
        (1 : ℝ) / 2 * ‖zSeq k b.succ - zSeq k b.castSucc‖ ^ 2 ≤
          compositeLinearObj g A q (zSeq k b.castSucc) -
            compositeLinearObj g A q (zSeq k b.succ)) ∧
      (∀ y ∈ orthantPolyhedron S, compositeLinearObj g A q 0 ≤ compositeLinearObj g A q y) ∧
      (∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ k : ℕ,
        compositeLinearObj g A q (xSeq k) - compositeLinearObj g A q 0 ≤
          ρ ^ k * (compositeLinearObj g A q (xSeq 0) - compositeLinearObj g A q 0)) := by
  let S : Finset (Fin 2) := {0}
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (y 0) ^ 2 / 2
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ EuclideanSpace.single (0 : Fin 1) (x 0 + x 1)
        map_add' := fun x y ↦ by ext i; fin_cases i; simp [add_add_add_comm]
        map_smul' := fun r x ↦ by ext i; fin_cases i; simp [mul_add] }
  let q : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let x₀ := mkFinTwo 1 (-1); let zMid := mkFinTwo 0 (-1)
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then x₀ else 0
  let zSeq : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun k i ↦
    if k = 0 then (if i = 0 then x₀ else if i = 1 then zMid else 0) else 0
  have hA_apply (x : EuclideanSpace ℝ (Fin 2)) : A x 0 = x 0 + x 1 := by simp [A]
  have hΦ_apply (x : EuclideanSpace ℝ (Fin 2)) :
      compositeLinearObj g A q x = (x 0 + x 1) ^ 2 / 2 + x 0 := by
    rw [compositeLinearObj_apply]; simp [g, hA_apply, q, EuclideanSpace.inner_single_left]
  have hker : ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ A v = 0 :=
    ⟨x₀, fun h0 ↦ by have : x₀ 0 = 0 := by rw [h0]; simp
                     rw [mkFinTwo_zero] at this; norm_num at this,
      by ext i; fin_cases i; simp [hA_apply, x₀, mkFinTwo_zero, mkFinTwo_one]⟩
  have hg_deriv (y : EuclideanSpace ℝ (Fin 1)) : HasFDerivAt g (innerSL ℝ (id y)) y := by
    have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) y := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    refine (((hasDerivAt_pow 2 (y 0)).div_const 2).comp_hasFDerivAt y hp).congr_fderiv ?_
    ext v; rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_one]
    simp [RCLike.inner_apply]; ring
  have hx0_mem : xSeq 0 ∈ orthantPolyhedron S := by
    intro j hj; rcases Finset.mem_singleton.mp hj with rfl; simp [xSeq, x₀, mkFinTwo_zero]
  have hz_start (k : ℕ) : zSeq k 0 = xSeq k := by by_cases hk : k = 0 <;> simp [zSeq, xSeq, hk]
  have hz_end (k : ℕ) : zSeq k (Fin.last 2) = xSeq (k + 1) := by
    by_cases hk : k = 0 <;> simp [zSeq, xSeq, hk, Fin.last]
  have hmin0 : ∀ y ∈ orthantPolyhedron S,
      compositeLinearObj g A q 0 ≤ compositeLinearObj g A q y := fun y hy ↦ by
    have hy0 : 0 ≤ y 0 := hy 0 (Finset.mem_singleton_self 0)
    rw [hΦ_apply, hΦ_apply]; simp only [PiLp.zero_apply]; nlinarith [sq_nonneg (y 0 + y 1)]
  have hz_step (k : ℕ) (b : Fin 2) :
      IsBlockExactMinStep S id (compositeLinearObj g A q) b
        (zSeq k b.castSucc) (zSeq k b.succ) := by
    rw [isBlockExactMinStep_iff]; by_cases hk : k = 0
    · subst hk; rcases fin_two_cases b with rfl | rfl
      · refine ⟨?_, ?_, ?_⟩
        · intro j hj; rcases Finset.mem_singleton.mp hj with rfl
          simp [zSeq, zMid, mkFinTwo_zero, show (0 : Fin 2).succ = 1 from rfl]
        · intro j hne; rcases fin_two_cases j with rfl | rfl
          · exact absurd rfl hne
          · simp [zSeq, zMid, x₀, mkFinTwo_one, show (0 : Fin 2).succ = 1 from rfl,
              show (0 : Fin 2).castSucc = 0 from rfl]
        · intro y hy hout; have hy0 : 0 ≤ y 0 := hy 0 (Finset.mem_singleton_self 0)
          have hy1 : y 1 = -1 := by
            simpa [zSeq, x₀, mkFinTwo_one, show (0 : Fin 2).castSucc = 0 from rfl] using
              hout 1 (by decide)
          rw [hΦ_apply, hΦ_apply, show (0 : Fin 2).succ = 1 from rfl,
            show zSeq 0 1 0 = 0 by simp [zSeq, zMid, mkFinTwo_zero],
            show zSeq 0 1 1 = -1 by simp [zSeq, zMid, mkFinTwo_one], hy1]
          nlinarith [sq_nonneg (y 0)]
      · refine ⟨by rw [show (1 : Fin 2).succ = 2 from rfl, show zSeq 0 2 = 0 by simp [zSeq]]
                   exact zero_mem_orthantPolyhedron S, ?_, fun y hy _ ↦ ?_⟩
        · intro j hne; rcases fin_two_cases j with rfl | rfl
          · simp [zSeq, zMid, mkFinTwo_zero, show (1 : Fin 2).succ = 2 from rfl,
              show (1 : Fin 2).castSucc = 1 from rfl]
          · exact absurd rfl hne
        · rw [show (1 : Fin 2).succ = 2 from rfl, show zSeq 0 2 = 0 by simp [zSeq]]
          exact hmin0 y hy
    · exact ⟨by simp only [zSeq, hk, ↓reduceIte]; exact zero_mem_orthantPolyhedron S,
        fun j _ ↦ by simp [zSeq, hk],
        fun y hy _ ↦ by simp only [zSeq, hk, ↓reduceIte]; exact hmin0 y hy⟩
  have hdesc (k : ℕ) (b : Fin 2) :
      (1 : ℝ) / 2 * ‖zSeq k b.succ - zSeq k b.castSucc‖ ^ 2 ≤
        compositeLinearObj g A q (zSeq k b.castSucc) -
          compositeLinearObj g A q (zSeq k b.succ) := by
    by_cases hk : k = 0
    · subst hk; rcases fin_two_cases b with rfl | rfl
      · rw [norm_euclideanSpace_sq, Fin.sum_univ_two, hΦ_apply, hΦ_apply,
          show (0 : Fin 2).succ = 1 from rfl, show (0 : Fin 2).castSucc = 0 from rfl]
        simp [zSeq, zMid, x₀, mkFinTwo_zero, mkFinTwo_one]; norm_num
      · rw [norm_euclideanSpace_sq, Fin.sum_univ_two, hΦ_apply, hΦ_apply,
          show (1 : Fin 2).succ = 2 from rfl, show (1 : Fin 2).castSucc = 1 from rfl]
        simp [zSeq, zMid, mkFinTwo_zero, mkFinTwo_one]
    · simp [zSeq, hk]
  have hsub_ball : ∀ x ∈ orthantPolyhedron S,
      compositeLinearObj g A q x ≤ compositeLinearObj g A q (xSeq 0) → ‖A x‖ ≤ 2 := by
    intro x hx hle; have hx0' : 0 ≤ x 0 := hx 0 (Finset.mem_singleton_self 0)
    rw [hΦ_apply, hΦ_apply, show xSeq 0 0 = 1 by simp [xSeq, x₀, mkFinTwo_zero],
      show xSeq 0 1 = -1 by simp [xSeq, x₀, mkFinTwo_one]] at hle
    have hnorm : ‖A x‖ = |x 0 + x 1| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [hA_apply, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [hnorm]; exact le_of_sq_le_sq_of_nonneg (by rw [sq_abs]; nlinarith) zero_le_two
  have hg_sc : ∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2,
      ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2,
        g y₁ + ⟪id y₁, y₂ - y₁⟫ + (1 : ℝ) / 2 * ‖y₂ - y₁‖ ^ 2 ≤ g y₂ := fun y₁ _ y₂ _ ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_one, norm_euclideanSpace_sq, Fin.sum_univ_one]
    simp only [g, id_eq, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]; linarith
  have hg_lip : ∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2,
      ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2,
        ‖id y₁ - id y₂‖ ≤ (1 : ℝ) * ‖y₁ - y₂‖ := fun _ _ _ _ ↦ by simp
  obtain ⟨ρ, hρ, hrate⟩ := cyclicBlockDescent_linear_rate (R := 2) (σ := 1) (L := 1) (μBlk := 1)
    hg_deriv hx0_mem hz_start hz_end hz_step one_pos hdesc (zero_mem_orthantPolyhedron S) hmin0
    hsub_ball one_pos hg_sc one_pos hg_lip
  refine ⟨S, g, A, q, xSeq, zSeq, hker, hg_deriv, hx0_mem, ?_, hz_start, hz_end,
    hz_step, hdesc, hmin0, ⟨ρ, hρ, fun k ↦ (hrate k).1⟩⟩
  rw [hΦ_apply, hΦ_apply]; simp [xSeq, x₀, mkFinTwo_zero, mkFinTwo_one]

private noncomputable def cubicStepRoot (c : ℝ) : ℝ :=
  if hc : 0 ≤ c then
    (intermediate_value_Icc (f := fun v : ℝ ↦ v + v ^ 3) hc
      ((continuous_id.add (continuous_pow 3)).continuousOn)
      ⟨by norm_num; exact hc, by nlinarith [pow_nonneg hc 3]⟩).choose
  else 0

private theorem cubicStepRoot_spec {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ cubicStepRoot c ∧ cubicStepRoot c ≤ c ∧ cubicStepRoot c + (cubicStepRoot c) ^ 3 = c := by
  have h := (intermediate_value_Icc (f := fun v : ℝ ↦ v + v ^ 3) hc
    ((continuous_id.add (continuous_pow 3)).continuousOn)
    ⟨by norm_num; exact hc, by nlinarith [pow_nonneg hc 3]⟩).choose_spec
  unfold cubicStepRoot; split_ifs; exact ⟨h.1.1, h.1.2, h.2⟩

private theorem quartic_no_linear_rate {x0val : ℝ} (hx0 : x0val = 1 / 4)
    {φ : ℕ → ℝ} (hlow : ∀ k : ℕ, 1 / (4 * (3 * (k : ℝ) + 1) ^ 2) ≤ φ k) :
    ¬ ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ k : ℕ, φ k ≤ ρ ^ k * x0val := by
  rintro ⟨ρ, hρ, hrate⟩
  let u : ℝ := 1 / ρ - 1
  have hu_pos : 0 < u := by linarith [one_lt_one_div hρ.1 hρ.2]
  have hp1 (m : ℕ) : 1 + (m : ℝ) * u ≤ (1 + u) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]; push_cast; nlinarith [ih, mul_nonneg (Nat.cast_nonneg m) (sq_nonneg u)]
  let m : ℕ := Nat.ceil (100 / u ^ 3) + 1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
  have hm_big : 100 / u ^ 3 < (m : ℝ) := by
    have h1 : ((Nat.ceil (100 / u ^ 3) + 1 : ℕ) : ℝ) = (m : ℝ) := rfl
    push_cast at h1; linarith [Nat.le_ceil (100 / u ^ 3)]
  let k : ℕ := 3 * m
  have hbound : (3 * (k : ℝ) + 1) ^ 2 < (1 / ρ) ^ k := by
    have hpow : ((m : ℝ) * u) ^ 3 ≤ (1 / ρ) ^ k := by
      rw [show 1 / ρ = 1 + u by simp only [u]; ring, show k = m * 3 by omega, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [hp1 m]) 3
    rw [show (k : ℝ) = 3 * (m : ℝ) by exact_mod_cast rfl]
    have hmul_u : 100 < (m : ℝ) * u ^ 3 := by
      have := (div_lt_iff₀ (pow_pos hu_pos 3)).mp hm_big; linarith
    have hgrow : 100 * (m : ℝ) ^ 2 < ((m : ℝ) * u) ^ 3 := by
      rw [mul_pow]; nlinarith [sq_pos_of_pos (zero_lt_one.trans_le hm1)]
    nlinarith
  have hle_k := (hlow k).trans (hrate k); rw [hx0] at hle_k
  have hpos_ρk : (0 : ℝ) < ρ ^ k := pow_pos hρ.1 k
  have hge1 : 1 ≤ ρ ^ k * (3 * (k : ℝ) + 1) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hle_k
      (by positivity : (0 : ℝ) ≤ 4 * (3 * (k : ℝ) + 1) ^ 2)
    have hl : 1 / (4 * (3 * (k : ℝ) + 1) ^ 2) * (4 * (3 * (k : ℝ) + 1) ^ 2) = 1 :=
      one_div_mul_cancel (by positivity)
    linarith [show ρ ^ k * (1 / 4) * (4 * (3 * (k : ℝ) + 1) ^ 2) =
      ρ ^ k * (3 * (k : ℝ) + 1) ^ 2 by ring]
  have hm_lt := mul_lt_mul_of_pos_left hbound hpos_ρk
  rw [div_pow, one_pow, one_div, mul_inv_cancel₀ hpos_ρk.ne'] at hm_lt; linarith

/-- Sharpness counterexample on `EuclideanSpace ℝ (Fin 2)` showing that strong convexity `σ > 0`
of `g` cannot be dropped for linear convergence of exact cyclic block coordinate descent: for the
smooth convex coupled quadratic-quartic `g(y₀, y₁) = y₀ ^ 2 / 2 + y₁ ^ 4 / 4` composed with
`A(x₀, x₁) = (x₀ - x₁, x₁)` on `[0, ∞)^2`, the exact cyclic coordinate descent trajectory
`(xSeq, zSeq)` starting at `(1, 1)` satisfies every hypothesis of
`cyclicBlockDescent_linear_rate` (including `μBlk = 1` block quadratic sufficient descent and
`L = 12`-Lipschitz gradient on `closedBall 0 2`) except `σ > 0` strong convexity of `g`, yet
decays sublinearly with `Φ(xSeq k) ≥ 1 / (4 * (3 * k + 1) ^ 2)` and admits no linear rate
`ρ ∈ (0, 1)`. -/
theorem exists_quartic_cyclicBlockDescent_sublinear_counterexample :
    ∃ (S : Finset (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradG : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (xSeq : ℕ → EuclideanSpace ℝ (Fin 2)) (zSeq : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 2)),
      ConvexOn ℝ univ g ∧ (∀ y, HasFDerivAt g (innerSL ℝ (gradG y)) y) ∧
      xSeq 0 ∈ orthantPolyhedron S ∧ (∀ k, zSeq k 0 = xSeq k) ∧
      (∀ k, zSeq k (Fin.last 2) = xSeq (k + 1)) ∧
      (∀ k (b : Fin 2),
        IsBlockExactMinStep S id (compositeLinearObj g A 0) b
          (zSeq k b.castSucc) (zSeq k b.succ)) ∧
      (∀ k (b : Fin 2),
        (1 : ℝ) / 2 * ‖zSeq k b.succ - zSeq k b.castSucc‖ ^ 2 ≤
          compositeLinearObj g A 0 (zSeq k b.castSucc) -
            compositeLinearObj g A 0 (zSeq k b.succ)) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ orthantPolyhedron S ∧
      (∀ y ∈ orthantPolyhedron S, compositeLinearObj g A 0 0 ≤ compositeLinearObj g A 0 y) ∧
      (∀ x ∈ orthantPolyhedron S,
        compositeLinearObj g A 0 x ≤ compositeLinearObj g A 0 (xSeq 0) → ‖A x‖ ≤ 2) ∧
      (∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
        ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
          ‖gradG y₁ - gradG y₂‖ ≤ 12 * ‖y₁ - y₂‖) ∧
      (∀ k : ℕ, 1 / (4 * (3 * (k : ℝ) + 1) ^ 2) ≤
        compositeLinearObj g A 0 (xSeq k) - compositeLinearObj g A 0 0) ∧
      (¬ ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ k : ℕ,
        compositeLinearObj g A 0 (xSeq k) - compositeLinearObj g A 0 0 ≤
          ρ ^ k * (compositeLinearObj g A 0 (xSeq 0) - compositeLinearObj g A 0 0)) := by
  let S : Finset (Fin 2) := Finset.univ
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y 0) ^ 2 / 2 + (y 1) ^ 4 / 4
  let gradG : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ mkFinTwo (y 0) ((y 1) ^ 3)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ mkFinTwo (x 0 - x 1) (x 1)
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mkFinTwo]; ring
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [mkFinTwo]; ring }
  let bSeq (k : ℕ) : ℝ := Nat.rec 1 (fun _ prev ↦ cubicStepRoot prev) k
  have hb_props (k : ℕ) : 0 < bSeq k ∧ bSeq k ≤ 1 := by
    induction k with
    | zero => exact ⟨zero_lt_one, le_rfl⟩
    | succ k ih =>
      obtain ⟨h0, hle, hrec⟩ := cubicStepRoot_spec ih.1.le
      refine ⟨?_, hle.trans ih.2⟩; change 0 < cubicStepRoot (bSeq k)
      rcases eq_or_lt_of_le h0 with hz | hp
      · exfalso; rw [← hz] at hrec; linarith [ih.1, show (0 : ℝ) + 0 ^ 3 = 0 by norm_num]
      · exact hp
  have hb_rec (k : ℕ) : bSeq (k + 1) + (bSeq (k + 1)) ^ 3 = bSeq k :=
    (cubicStepRoot_spec (hb_props k).1.le).2.2
  have hb_inv_le (k : ℕ) : 1 / (bSeq k) ^ 2 ≤ 3 * (k : ℝ) + 1 := by
    induction k with
    | zero => simp [bSeq]
    | succ k ih =>
      obtain ⟨hk_pos, hk_le1⟩ := hb_props k; have hk1_pos := (hb_props (k + 1)).1
      have hsq_rel : (bSeq k) ^ 2 ≤ (bSeq (k + 1)) ^ 2 * (1 + 3 * (bSeq k) ^ 2) := by
        have hsq_le := pow_le_pow_left₀ hk1_pos.le (cubicStepRoot_spec hk_pos.le).2.1 2
        have h4_le : (bSeq (k + 1)) ^ 4 ≤ (bSeq k) ^ 2 := by
          nlinarith [show (bSeq k) ^ 2 ≤ 1 by nlinarith]
        have hexp : (bSeq k) ^ 2 =
            (bSeq (k + 1)) ^ 2 * (1 + 2 * (bSeq (k + 1)) ^ 2 + (bSeq (k + 1)) ^ 4) := by
          rw [← hb_rec k]; ring
        nlinarith [sq_nonneg (bSeq (k + 1))]
      have hstep_inv : 1 / (bSeq (k + 1)) ^ 2 ≤ 1 / (bSeq k) ^ 2 + 3 := by
        rw [div_le_iff₀ (sq_pos_of_pos hk1_pos),
          show (1 / (bSeq k) ^ 2 + 3) * (bSeq (k + 1)) ^ 2 =
            (bSeq (k + 1)) ^ 2 * (1 + 3 * (bSeq k) ^ 2) / (bSeq k) ^ 2 by field_simp [hk_pos.ne'],
          le_div_iff₀ (sq_pos_of_pos hk_pos)]; linarith
      push_cast; linarith
  have hb_lower (k : ℕ) : 1 / (3 * (k : ℝ) + 1) ≤ (bSeq k) ^ 2 :=
    (one_div_le (by positivity) (sq_pos_of_pos (hb_props k).1)).mpr (hb_inv_le k)
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun
    | 0 => mkFinTwo 1 1
    | k' + 1 => mkFinTwo (bSeq k') (bSeq (k' + 1))
  let zSeq (k : ℕ) (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
    if i = 0 then xSeq k
    else if i = 1 then mkFinTwo (bSeq k) (bSeq k) else mkFinTwo (bSeq k) (bSeq (k + 1))
  have hΦ_apply (x : EuclideanSpace ℝ (Fin 2)) :
      compositeLinearObj g A 0 x = (x 0 - x 1) ^ 2 / 2 + (x 1) ^ 4 / 4 := by
    rw [compositeLinearObj_apply]; simp [g, A, mkFinTwo_zero, mkFinTwo_one]
  have hx_snd (k : ℕ) : xSeq k 1 = bSeq k := by
    rcases k with _ | k <;> simp [xSeq, mkFinTwo_one, bSeq]
  have hg_conv : ConvexOn ℝ univ g := by
    have h1 := ((Even.convexOn_pow (by decide : Even 2)).comp_linearMap
      (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2))).smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have h2 := ((Even.convexOn_pow (by decide : Even 4)).comp_linearMap
      (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2))).smul (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [show g = (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • (y 0) ^ 2) +
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) • (y 1) ^ 4) by ext y; dsimp [g]; ring]
    exact h1.add h2
  have hg_deriv (y : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt g (innerSL ℝ (gradG y)) y := by
    have hp (i : Fin 2) : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) y := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    refine ((((hasDerivAt_pow 2 (y 0)).div_const 2).comp_hasFDerivAt y (hp 0)).add
      (((hasDerivAt_pow 4 (y 1)).div_const 4).comp_hasFDerivAt y (hp 1))).congr_fderiv ?_
    ext v; rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [gradG, mkFinTwo_zero, mkFinTwo_one, RCLike.inner_apply]; ring
  have hx0_mem : xSeq 0 ∈ orthantPolyhedron S := by
    intro j _; rcases fin_two_cases j with rfl | rfl <;> simp [xSeq, mkFinTwo_zero, mkFinTwo_one]
  have hz_start (k : ℕ) : zSeq k 0 = xSeq k := by simp [zSeq]
  have hz_end (k : ℕ) : zSeq k (Fin.last 2) = xSeq (k + 1) := by simp [zSeq, xSeq, Fin.last]
  have hstep_desc (k : ℕ) (b : Fin 2) :
      IsBlockExactMinStep S id (compositeLinearObj g A 0) b
        (zSeq k b.castSucc) (zSeq k b.succ) ∧
      (1 : ℝ) / 2 * ‖zSeq k b.succ - zSeq k b.castSucc‖ ^ 2 ≤
        compositeLinearObj g A 0 (zSeq k b.castSucc) -
          compositeLinearObj g A 0 (zSeq k b.succ) := by
    rw [isBlockExactMinStep_iff]; rcases fin_two_cases b with rfl | rfl
    · rw [show zSeq k ((0 : Fin 2).succ) = mkFinTwo (bSeq k) (bSeq k) by
          simp [zSeq, show (0 : Fin 2).succ = 1 from rfl],
        show zSeq k ((0 : Fin 2).castSucc) = xSeq k by
          simp [zSeq, show (0 : Fin 2).castSucc = 0 from rfl]]
      have hgap (y : EuclideanSpace ℝ (Fin 2)) (hy1 : y 1 = bSeq k) :
          (1 : ℝ) / 2 * ‖mkFinTwo (bSeq k) (bSeq k) - y‖ ^ 2 ≤
            compositeLinearObj g A 0 y -
              compositeLinearObj g A 0 (mkFinTwo (bSeq k) (bSeq k)) := by
        rw [norm_euclideanSpace_sq, Fin.sum_univ_two, hΦ_apply, hΦ_apply]
        simp only [PiLp.sub_apply, mkFinTwo_zero, mkFinTwo_one, hy1]; linarith
      refine ⟨⟨?_, ?_, fun y _ hy_out ↦ ?_⟩, hgap (xSeq k) (hx_snd k)⟩
      · intro j _; rcases fin_two_cases j with rfl | rfl <;>
          simp [mkFinTwo_zero, mkFinTwo_one, (hb_props k).1.le]
      · intro j hne; rcases fin_two_cases j with rfl | rfl
        · exact absurd rfl hne
        · simp [mkFinTwo_one, hx_snd k]
      · linarith [hgap y ((hy_out 1 (by decide)).trans (hx_snd k)),
          show 0 ≤ (1 : ℝ) / 2 * ‖mkFinTwo (bSeq k) (bSeq k) - y‖ ^ 2 by positivity]
    · rw [show zSeq k ((1 : Fin 2).succ) = mkFinTwo (bSeq k) (bSeq (k + 1)) by
          simp [zSeq, show (1 : Fin 2).succ = 2 from rfl],
        show zSeq k ((1 : Fin 2).castSucc) = mkFinTwo (bSeq k) (bSeq k) by
          simp [zSeq, show (1 : Fin 2).castSucc = 1 from rfl]]
      have hgap (y : EuclideanSpace ℝ (Fin 2)) (hy0 : y 0 = bSeq k) :
          (1 : ℝ) / 2 * ‖mkFinTwo (bSeq k) (bSeq (k + 1)) - y‖ ^ 2 ≤
            compositeLinearObj g A 0 y -
              compositeLinearObj g A 0 (mkFinTwo (bSeq k) (bSeq (k + 1))) := by
        rw [norm_euclideanSpace_sq, Fin.sum_univ_two, hΦ_apply, hΦ_apply]
        simp only [PiLp.sub_apply, mkFinTwo_zero, mkFinTwo_one, hy0]
        set v := bSeq (k + 1); rw [(hb_rec k).symm]
        have hid : ((v + v ^ 3 - y 1) ^ 2 / 2 + (y 1) ^ 4 / 4) -
            ((v + v ^ 3 - v) ^ 2 / 2 + v ^ 4 / 4) =
            (1 : ℝ) / 2 * ((v - v) ^ 2 + (v - y 1) ^ 2) +
            (1 : ℝ) / 4 * (y 1 - v) ^ 2 * ((y 1 + v) ^ 2 + 2 * v ^ 2) := by ring
        linarith [show 0 ≤ (y 1 - v) ^ 2 * ((y 1 + v) ^ 2 + 2 * v ^ 2) / 4 by positivity]
      refine ⟨⟨?_, ?_, fun y _ hy_out ↦ ?_⟩,
        hgap (mkFinTwo (bSeq k) (bSeq k)) (mkFinTwo_zero _ _)⟩
      · intro j _; rcases fin_two_cases j with rfl | rfl
        · simp [mkFinTwo_zero, (hb_props k).1.le]
        · simp [mkFinTwo_one, (hb_props (k + 1)).1.le]
      · intro j hne; rcases fin_two_cases j with rfl | rfl
        · simp [mkFinTwo_zero]
        · exact absurd rfl hne
      · linarith [hgap y (by simpa [mkFinTwo_zero] using hy_out 0 (by decide)),
          show 0 ≤ (1 : ℝ) / 2 * ‖mkFinTwo (bSeq k) (bSeq (k + 1)) - y‖ ^ 2 by positivity]
  have hmin0 : ∀ y ∈ orthantPolyhedron S,
      compositeLinearObj g A 0 0 ≤ compositeLinearObj g A 0 y := fun y _ ↦ by
    rw [hΦ_apply, hΦ_apply]; simp only [PiLp.zero_apply]
    nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg ((y 1) ^ 2)]
  have hsub_ball : ∀ x ∈ orthantPolyhedron S,
      compositeLinearObj g A 0 x ≤ compositeLinearObj g A 0 (xSeq 0) → ‖A x‖ ≤ 2 := by
    intro x _ hle
    rw [hΦ_apply, hΦ_apply, show xSeq 0 0 = 1 by simp [xSeq, mkFinTwo_zero],
      show xSeq 0 1 = 1 by simp [xSeq, mkFinTwo_one]] at hle
    have h4nn : 0 ≤ (x 1) ^ 4 := by
      rw [show (x 1) ^ 4 = ((x 1) ^ 2) ^ 2 by ring]; exact sq_nonneg _
    have h1 : (x 0 - x 1) ^ 2 ≤ 1 := by nlinarith
    have h2 : (x 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg ((x 1) ^ 2 - 1)]
    have hAnorm : ‖A x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [norm_euclideanSpace_sq, Fin.sum_univ_two,
        show A x 0 = x 0 - x 1 by simp [A, mkFinTwo_zero],
        show A x 1 = x 1 by simp [A, mkFinTwo_one]]; linarith
    exact le_of_sq_le_sq_of_nonneg hAnorm zero_le_two
  have hg_lip : ∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
      ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
        ‖gradG y₁ - gradG y₂‖ ≤ 12 * ‖y₁ - y₂‖ := fun y₁ hy₁ y₂ hy₂ ↦ by
    have hn (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ closedBall 0 2) :
        (y 0) ^ 2 + (y 1) ^ 2 ≤ 4 := by
      have h := pow_le_pow_left₀ (norm_nonneg y) (mem_closedBall_zero_iff.mp hy) 2
      rw [norm_euclideanSpace_sq, Fin.sum_univ_two] at h; linarith
    have hsum_sq : |y₁ 1 ^ 2 + y₁ 1 * y₂ 1 + y₂ 1 ^ 2| ≤ 12 := by
      rw [abs_le]; constructor <;> nlinarith [hn y₁ hy₁, hn y₂ hy₂,
        sq_nonneg (y₁ 0), sq_nonneg (y₂ 0), sq_nonneg (y₁ 1 + y₂ 1), sq_nonneg (y₁ 1 - y₂ 1)]
    have hcube_sq : (y₁ 1 ^ 3 - y₂ 1 ^ 3) ^ 2 ≤ 144 * (y₁ 1 - y₂ 1) ^ 2 := by
      rw [show (y₁ 1 ^ 3 - y₂ 1 ^ 3) ^ 2 =
          (y₁ 1 - y₂ 1) ^ 2 * |y₁ 1 ^ 2 + y₁ 1 * y₂ 1 + y₂ 1 ^ 2| ^ 2 by rw [sq_abs]; ring]
      have := pow_le_pow_left₀ (abs_nonneg _) hsum_sq 2; nlinarith [sq_nonneg (y₁ 1 - y₂ 1)]
    have hgrad_sq : ‖gradG y₁ - gradG y₂‖ ^ 2 ≤ (12 * ‖y₁ - y₂‖) ^ 2 := by
      rw [mul_pow, norm_euclideanSpace_sq, Fin.sum_univ_two, norm_euclideanSpace_sq,
        Fin.sum_univ_two]; simp only [gradG, PiLp.sub_apply, mkFinTwo_zero, mkFinTwo_one]
      nlinarith [sq_nonneg (y₁ 0 - y₂ 0)]
    exact le_of_sq_le_sq_of_nonneg hgrad_sq (by positivity)
  have hΦ_lower (k : ℕ) : 1 / (4 * (3 * (k : ℝ) + 1) ^ 2) ≤
      compositeLinearObj g A 0 (xSeq k) - compositeLinearObj g A 0 0 := by
    rw [hΦ_apply, hΦ_apply, hx_snd k,
      show ((0 : EuclideanSpace ℝ (Fin 2)) 0 - (0 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 / 2 +
        ((0 : EuclideanSpace ℝ (Fin 2)) 1) ^ 4 / 4 = 0 by simp, sub_zero]
    have h4 : (1 / (3 * (k : ℝ) + 1)) ^ 2 ≤ (bSeq k) ^ 4 :=
      (pow_le_pow_left₀ (by positivity) (hb_lower k) 2).trans_eq (by ring)
    have hlhs : 1 / (4 * (3 * (k : ℝ) + 1) ^ 2) = (1 / (3 * (k : ℝ) + 1)) ^ 2 / 4 := by
      have hden : 3 * (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hden]
    linarith [sq_nonneg (xSeq k 0 - bSeq k)]
  have hΦ0 : compositeLinearObj g A 0 (xSeq 0) - compositeLinearObj g A 0 0 = 1 / 4 := by
    rw [hΦ_apply, hΦ_apply]; simp [xSeq, mkFinTwo_zero, mkFinTwo_one]
  exact ⟨S, g, gradG, A, xSeq, zSeq, hg_conv, hg_deriv, hx0_mem, hz_start, hz_end,
    fun k b ↦ (hstep_desc k b).1, fun k b ↦ (hstep_desc k b).2, zero_mem_orthantPolyhedron S,
    hmin0, hsub_ball, hg_lip, hΦ_lower, quartic_no_linear_rate hΦ0 hΦ_lower⟩

end Witnesses

end Optimization
