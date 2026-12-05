module

public import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MinUpDown

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rajan–Takriti Multi-Period Minimum Up-Time and Down-Time Integer Hull

Rajan–Takriti (2005) integer-hull theorem for the single-unit multi-period minimum up/down-time
polytope over `Fin T ⊕ Fin T ⊕ Fin T → ℝ`, built on `MinUpDown` and `DifferenceConstraints`.

## Main definitions

- `PaperLib.UnitCommitment.commitU`, `PaperLib.UnitCommitment.commitV`,
  `PaperLib.UnitCommitment.commitW`, `PaperLib.UnitCommitment.commitVec`: coordinate projections
  and assembly on `Fin T ⊕ Fin T ⊕ Fin T → R`.
- `PaperLib.UnitCommitment.minUpDownPolytope`: continuous relaxation polytope of the
  Rajan–Takriti minimum up/down-time formulation.
- `PaperLib.UnitCommitment.prefixStartSum`, `PaperLib.UnitCommitment.yExt`,
  `PaperLib.UnitCommitment.consistentSubmodule`, `PaperLib.UnitCommitment.toDiffCoord`,
  `PaperLib.UnitCommitment.ofDiffCoord`, `PaperLib.UnitCommitment.consistentEquiv`: prefix-sum
  coordinates and unimodular `R`-linear equivalence on consistent trajectories.
- `PaperLib.UnitCommitment.rtYOpt`, `PaperLib.UnitCommitment.rtZOpt`,
  `PaperLib.UnitCommitment.rtPos`, `PaperLib.UnitCommitment.rtNeg`,
  `PaperLib.UnitCommitment.rtRhs`, `PaperLib.UnitCommitment.rtDiffPolytope`: difference-constraint
  representation of `minUpDownPolytope`.

## Main results

- `PaperLib.UnitCommitment.convex_minUpDownPolytope`,
  `PaperLib.UnitCommitment.unitBox_of_mem_minUpDownPolytope`,
  `PaperLib.UnitCommitment.mem_minUpDownPolytope_inter_intPoints_iff`,
  `PaperLib.UnitCommitment.mem_minUpDownPolytope_inter_intPoints_iff_canonical`: convexity, unit-box
  bounds, and canonical characterization of integer feasible points.
- `PaperLib.UnitCommitment.image_rtDiffPolytope_eq_minUpDownPolytope`,
  `PaperLib.UnitCommitment.extremePoints_minUpDownPolytope_subset_intPoints`,
  `PaperLib.UnitCommitment.extremePoints_minUpDownPolytope_binary`,
  `PaperLib.UnitCommitment.integerHull_minUpDownPolytope_eq`,
  `PaperLib.UnitCommitment.isRationalPolyhedron_minUpDownPolytope`: difference-constraint
  equivalence, extreme-point integrality, integer-hull theorem, and rational polyhedrality.
- `PaperLib.UnitCommitment.isMinUpWindow_one_iff`,
  `PaperLib.UnitCommitment.isMinDownWindow_one_iff`,
  `PaperLib.UnitCommitment.minUpDownPolytope_one_one`,
  `PaperLib.UnitCommitment.isMinUpWindow_iff_interior`,
  `PaperLib.UnitCommitment.isMinDownWindow_iff_interior`: `(1, 1)` specialization and
  interior-window equivalences.
- `PaperLib.UnitCommitment.exists_mem_minUpDownPolytope_zero_up_violating`,
  `PaperLib.UnitCommitment.not_isBounded_minUpDownPolytope_zero_zero`: sharpness witnesses for
  `1 ≤ mUp` and `1 ≤ mDown` (the half-integral decomposition witness is verified as a `private`
  theorem).

## References

- D. Rajan and S. Takriti, "Minimum Up/Down Polytopes of the Unit Commitment Problem with Start-Up
  Costs," IBM Research Report RC23628, 2005.
- J. Lee, J. Leung, and F. Margot, "Min-up/min-down polytopes," *Discrete Optimization* 1 (2004),
  77–85, `doi:10.1016/j.disopt.2003.12.001`.
- A. Frangioni, C. Gentile, and F. Lacalandra, "Tighter Approximated MILP Formulations for Unit
  Commitment Problems," *IEEE Transactions on Power Systems*, 2008,
  `doi:10.1109/tpwrs.2008.2004744`.
- B. Knueven, J. Ostrowski, and J.-P. Watson, "On Mixed-Integer Programming Formulations for the
  Unit Commitment Problem," *INFORMS Journal on Computing*, 2020, `doi:10.1287/ijoc.2019.0944`.
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer, 2014,
  `doi:10.1007/978-3-319-11008-0`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988,
  `doi:10.1002/9781118627372`.
-/

public section
open scoped Matrix
namespace PaperLib.UnitCommitment

/-! ### Coordinate projections, constructor, and minimum up/down polytope -/
section Polytope
variable {T : ℕ} {R : Type*}

/-- Commitment coordinate projection `u : Fin T → R` from `Fin T ⊕ Fin T ⊕ Fin T → R`. -/
@[expose] def commitU (x : Fin T ⊕ Fin T ⊕ Fin T → R) : Fin T → R := x ∘ Sum.inl

/-- Start-up coordinate projection `v : Fin T → R` from `Fin T ⊕ Fin T ⊕ Fin T → R`. -/
@[expose] def commitV (x : Fin T ⊕ Fin T ⊕ Fin T → R) : Fin T → R := x ∘ Sum.inr ∘ Sum.inl

/-- Shut-down coordinate projection `w : Fin T → R` from `Fin T ⊕ Fin T ⊕ Fin T → R`. -/
@[expose] def commitW (x : Fin T ⊕ Fin T ⊕ Fin T → R) : Fin T → R := x ∘ Sum.inr ∘ Sum.inr

/-- Assemble `(u, v, w)` into a single schedule vector in `Fin T ⊕ Fin T ⊕ Fin T → R`. -/
@[expose] def commitVec (u v w : Fin T → R) : Fin T ⊕ Fin T ⊕ Fin T → R :=
  Sum.elim u (Sum.elim v w)

theorem commitU_def (x : Fin T ⊕ Fin T ⊕ Fin T → R) : commitU x = x ∘ Sum.inl := rfl

theorem commitV_def (x : Fin T ⊕ Fin T ⊕ Fin T → R) : commitV x = x ∘ Sum.inr ∘ Sum.inl := rfl

theorem commitW_def (x : Fin T ⊕ Fin T ⊕ Fin T → R) : commitW x = x ∘ Sum.inr ∘ Sum.inr := rfl

theorem commitVec_def (u v w : Fin T → R) : commitVec u v w = Sum.elim u (Sum.elim v w) := rfl

@[simp, grind =] theorem commitU_apply (x : Fin T ⊕ Fin T ⊕ Fin T → R) (t : Fin T) :
    commitU x t = x (Sum.inl t) := rfl

@[simp, grind =] theorem commitV_apply (x : Fin T ⊕ Fin T ⊕ Fin T → R) (t : Fin T) :
    commitV x t = x (Sum.inr (Sum.inl t)) := rfl

@[simp, grind =] theorem commitW_apply (x : Fin T ⊕ Fin T ⊕ Fin T → R) (t : Fin T) :
    commitW x t = x (Sum.inr (Sum.inr t)) := rfl

@[simp, grind =] theorem commitVec_inl (u v w : Fin T → R) (t : Fin T) :
    commitVec u v w (Sum.inl t) = u t := rfl

@[simp, grind =] theorem commitVec_inr_inl (u v w : Fin T → R) (t : Fin T) :
    commitVec u v w (Sum.inr (Sum.inl t)) = v t := rfl

@[simp, grind =] theorem commitVec_inr_inr (u v w : Fin T → R) (t : Fin T) :
    commitVec u v w (Sum.inr (Sum.inr t)) = w t := rfl

@[simp, grind =] theorem commitU_commitVec (u v w : Fin T → R) :
    commitU (commitVec u v w) = u := rfl

@[simp, grind =] theorem commitV_commitVec (u v w : Fin T → R) :
    commitV (commitVec u v w) = v := rfl

@[simp, grind =] theorem commitW_commitVec (u v w : Fin T → R) :
    commitW (commitVec u v w) = w := rfl

@[simp, grind =] theorem commitVec_eta (x : Fin T ⊕ Fin T ⊕ Fin T → R) :
    commitVec (commitU x) (commitV x) (commitW x) = x := by ext i; rcases i with t | (t | t) <;> rfl

/-- Extensionality for `Fin T ⊕ Fin T ⊕ Fin T → R` via `(commitU, commitV, commitW)`. -/
theorem commit_ext {x y : Fin T ⊕ Fin T ⊕ Fin T → R} (hu : commitU x = commitU y)
    (hv : commitV x = commitV y) (hw : commitW x = commitW y) : x = y := by
  rw [← commitVec_eta x, ← commitVec_eta y, hu, hv, hw]

@[simp] theorem commitU_zero [Zero R] : commitU (0 : Fin T ⊕ Fin T ⊕ Fin T → R) = 0 := rfl

@[simp] theorem commitV_zero [Zero R] : commitV (0 : Fin T ⊕ Fin T ⊕ Fin T → R) = 0 := rfl

@[simp] theorem commitW_zero [Zero R] : commitW (0 : Fin T ⊕ Fin T ⊕ Fin T → R) = 0 := rfl

@[simp] theorem commitVec_zero [Zero R] : commitVec (0 : Fin T → R) 0 0 = 0 := by
  ext i; rcases i with t | (t | t) <;> rfl

@[simp] theorem commitU_add [Add R] (x y : Fin T ⊕ Fin T ⊕ Fin T → R) :
    commitU (x + y) = commitU x + commitU y := rfl

@[simp] theorem commitV_add [Add R] (x y : Fin T ⊕ Fin T ⊕ Fin T → R) :
    commitV (x + y) = commitV x + commitV y := rfl

@[simp] theorem commitW_add [Add R] (x y : Fin T ⊕ Fin T ⊕ Fin T → R) :
    commitW (x + y) = commitW x + commitW y := rfl

@[simp] theorem commitU_smul {S : Type*} [SMul S R] (c : S) (x : Fin T ⊕ Fin T ⊕ Fin T → R) :
    commitU (c • x) = c • commitU x := rfl

@[simp] theorem commitV_smul {S : Type*} [SMul S R] (c : S) (x : Fin T ⊕ Fin T ⊕ Fin T → R) :
    commitV (c • x) = c • commitV x := rfl

@[simp] theorem commitW_smul {S : Type*} [SMul S R] (c : S) (x : Fin T ⊕ Fin T ⊕ Fin T → R) :
    commitW (c • x) = c • commitW x := rfl

/-- `x ∈ intPoints` iff `commitU x`, `commitV x`, `commitW x` each lie in `intPoints (Fin T)`. -/
theorem mem_intPoints_iff_commit {x : Fin T ⊕ Fin T ⊕ Fin T → ℝ} :
    x ∈ intPoints (Fin T ⊕ Fin T ⊕ Fin T) ↔ commitU x ∈ intPoints (Fin T) ∧
      commitV x ∈ intPoints (Fin T) ∧ commitW x ∈ intPoints (Fin T) := by
  simp only [mem_intPoints_iff, commitU_apply, commitV_apply, commitW_apply]
  exact ⟨fun hx ↦ ⟨fun t ↦ hx _, fun t ↦ hx _, fun t ↦ hx _⟩, fun ⟨hu, hv, hw⟩ i ↦ by
    rcases i with t | (t | t) <;> [exact hu t; exact hv t; exact hw t]⟩

/-- Continuous relaxation polytope of the Rajan–Takriti minimum up-time and down-time formulation
over horizon `T` with dwell parameters `mUp` and `mDown`. -/
@[expose] def minUpDownPolytope (T mUp mDown : ℕ) : Set (Fin T ⊕ Fin T ⊕ Fin T → ℝ) :=
  {x | IsStartShutConsistent (commitU x) (commitV x) (commitW x) ∧
    IsMinUpWindow mUp (commitU x) (commitV x) ∧ IsMinDownWindow mDown (commitU x) (commitW x) ∧
    ∀ t : Fin T, 0 ≤ commitV x t ∧ 0 ≤ commitW x t}

theorem minUpDownPolytope_def (T mUp mDown : ℕ) :
    minUpDownPolytope T mUp mDown = {x | IsStartShutConsistent (commitU x) (commitV x) (commitW x) ∧
      IsMinUpWindow mUp (commitU x) (commitV x) ∧ IsMinDownWindow mDown (commitU x) (commitW x) ∧
      ∀ t : Fin T, 0 ≤ commitV x t ∧ 0 ≤ commitW x t} := rfl

@[grind =] theorem mem_minUpDownPolytope_iff {T mUp mDown : ℕ}
    {x : Fin T ⊕ Fin T ⊕ Fin T → ℝ} :
    x ∈ minUpDownPolytope T mUp mDown ↔ IsStartShutConsistent (commitU x) (commitV x) (commitW x) ∧
      IsMinUpWindow mUp (commitU x) (commitV x) ∧ IsMinDownWindow mDown (commitU x) (commitW x) ∧
      ∀ t : Fin T, 0 ≤ commitV x t ∧ 0 ≤ commitW x t := Iff.rfl

/-- `minUpDownPolytope T mUp mDown` is convex in `Fin T ⊕ Fin T ⊕ Fin T → ℝ`. -/
theorem convex_minUpDownPolytope (T mUp mDown : ℕ) : Convex ℝ (minUpDownPolytope T mUp mDown) := by
  rintro x ⟨hxC, hxU, hxD, hxN⟩ y ⟨hyC, hyU, hyD, hyN⟩ a b ha hb hab
  refine ⟨by simpa using (convex_isStartShutConsistent (𝕜 := ℝ) (R := ℝ) (T := T)
      (x := (commitU x, commitV x, commitW x)) (y := (commitU y, commitV y, commitW y))
      hxC hyC ha hb hab),
    by simpa using (convex_isMinUpWindow (𝕜 := ℝ) (R := ℝ) (T := T) mUp
      (x := (commitU x, commitV x)) (y := (commitU y, commitV y)) hxU hyU ha hb hab),
    by simpa using (convex_isMinDownWindow (𝕜 := ℝ) (R := ℝ) (T := T) mDown
      (x := (commitU x, commitW x)) (y := (commitU y, commitW y)) hxD hyD ha hb hab),
    fun t ↦ ⟨by simpa using add_nonneg (mul_nonneg ha (hxN t).1) (mul_nonneg hb (hyN t).1),
      by simpa using add_nonneg (mul_nonneg ha (hxN t).2) (mul_nonneg hb (hyN t).2)⟩⟩

/-- When `1 ≤ mUp`, every feasible point of `minUpDownPolytope` satisfies `v t ≤ u t`. -/
theorem commitV_le_commitU_of_mem_minUpDownPolytope {mUp mDown : ℕ} (hmUp : 1 ≤ mUp)
    {x : Fin T ⊕ Fin T ⊕ Fin T → ℝ} (hx : x ∈ minUpDownPolytope T mUp mDown) (t : Fin T) :
    commitV x t ≤ commitU x t := by
  simpa [windowSum_one_len] using hx.2.1.mono hmUp (fun h ↦ (hx.2.2.2 h).1) t

/-- When `1 ≤ mDown`, every feasible point of `minUpDownPolytope` satisfies `w t ≤ 1 - u t`. -/
theorem commitW_le_one_sub_commitU_of_mem_minUpDownPolytope {mUp mDown : ℕ} (hmDown : 1 ≤ mDown)
    {x : Fin T ⊕ Fin T ⊕ Fin T → ℝ} (hx : x ∈ minUpDownPolytope T mUp mDown) (t : Fin T) :
    commitW x t ≤ 1 - commitU x t := by
  simpa [windowSum_one_len] using hx.2.2.1.mono hmDown (fun h ↦ (hx.2.2.2 h).2) t

/-- When `1 ≤ mUp` and `1 ≤ mDown`, every point of `minUpDownPolytope` lies in `[0, 1]^{3T}`
and satisfies mutual exclusivity `v t + w t ≤ 1`. -/
theorem unitBox_of_mem_minUpDownPolytope {mUp mDown : ℕ} (hmUp : 1 ≤ mUp) (hmDown : 1 ≤ mDown)
    {x : Fin T ⊕ Fin T ⊕ Fin T → ℝ} (hx : x ∈ minUpDownPolytope T mUp mDown) (t : Fin T) :
    (0 ≤ commitU x t ∧ commitU x t ≤ 1) ∧ (0 ≤ commitV x t ∧ commitV x t ≤ 1) ∧
    (0 ≤ commitW x t ∧ commitW x t ≤ 1) ∧ commitV x t + commitW x t ≤ 1 := by
  have hv := commitV_le_commitU_of_mem_minUpDownPolytope hmUp hx t
  have hw := commitW_le_one_sub_commitU_of_mem_minUpDownPolytope hmDown hx t
  have h0 := (mem_minUpDownPolytope_iff.mp hx).2.2.2 t
  refine ⟨⟨?_, ?_⟩, ⟨h0.1, ?_⟩, ⟨h0.2, ?_⟩, ?_⟩ <;> linarith

/-- When `1 ≤ mUp` and `1 ≤ mDown`, integer points of `minUpDownPolytope` coincide with
binary consistent schedules satisfying the minimum up/down-time constraints. -/
theorem mem_minUpDownPolytope_inter_intPoints_iff {mUp mDown : ℕ}
    (hmUp : 1 ≤ mUp) (hmDown : 1 ≤ mDown) {x : Fin T ⊕ Fin T ⊕ Fin T → ℝ} :
    x ∈ minUpDownPolytope T mUp mDown ∩ intPoints (Fin T ⊕ Fin T ⊕ Fin T) ↔
      IsStartShutConsistent (commitU x) (commitV x) (commitW x) ∧
      IsMinUpWindow mUp (commitU x) (commitV x) ∧ IsMinDownWindow mDown (commitU x) (commitW x) ∧
      ∀ t : Fin T, (commitU x t = 0 ∨ commitU x t = 1) ∧
        (commitV x t = 0 ∨ commitV x t = 1) ∧ (commitW x t = 0 ∨ commitW x t = 1) := by
  refine ⟨fun ⟨hxP, hxZ⟩ ↦ ?_, fun ⟨hC, hU, hD, hbin⟩ ↦ ?_⟩
  · have hbox := unitBox_of_mem_minUpDownPolytope hmUp hmDown hxP
    rw [mem_minUpDownPolytope_iff] at hxP; rw [mem_intPoints_iff_commit] at hxZ
    have ib : ∀ r : ℝ, (0 ≤ r ∧ r ≤ 1) → (∃ z : ℤ, (z : ℝ) = r) → r = 0 ∨ r = 1 := by
      rintro r ⟨h0, h1⟩ ⟨z, rfl⟩
      have h0z : 0 ≤ z := by exact_mod_cast h0
      have h1z : z ≤ 1 := by exact_mod_cast h1
      rcases show z = 0 ∨ z = 1 by omega with rfl | rfl <;> simp
    exact ⟨hxP.1, hxP.2.1, hxP.2.2.1, fun t ↦ ⟨ib _ (hbox t).1 (mem_intPoints_iff.mp hxZ.1 t),
      ib _ (hbox t).2.1 (mem_intPoints_iff.mp hxZ.2.1 t),
      ib _ (hbox t).2.2.1 (mem_intPoints_iff.mp hxZ.2.2 t)⟩⟩
  · have bint : ∀ f : Fin T → ℝ, (∀ t, f t = 0 ∨ f t = 1) → f ∈ intPoints (Fin T) := fun f hf ↦
      mem_intPoints_iff.mpr fun t ↦ by rcases hf t with h | h <;>
        [exact ⟨0, by simp [h]⟩; exact ⟨1, by simp [h]⟩]
    exact ⟨⟨hC, hU, hD, fun t ↦ ⟨by rcases (hbin t).2.1 with h | h <;> linarith,
        by rcases (hbin t).2.2 with h | h <;> linarith⟩⟩,
      mem_intPoints_iff_commit.mpr ⟨bint _ fun t ↦ (hbin t).1,
        bint _ fun t ↦ (hbin t).2.1, bint _ fun t ↦ (hbin t).2.2⟩⟩

/-- When `1 ≤ mUp` and `1 ≤ mDown`, integer points of `minUpDownPolytope` are uniquely
determined by binary `u` via its canonical indicators `startUpVec u` and `shutDownVec u`. -/
theorem mem_minUpDownPolytope_inter_intPoints_iff_canonical {mUp mDown : ℕ}
    (hmUp : 1 ≤ mUp) (hmDown : 1 ≤ mDown) {x : Fin T ⊕ Fin T ⊕ Fin T → ℝ} :
    x ∈ minUpDownPolytope T mUp mDown ∩ intPoints (Fin T ⊕ Fin T ⊕ Fin T) ↔
      (∀ t : Fin T, commitU x t = 0 ∨ commitU x t = 1) ∧ commitV x = startUpVec (commitU x) ∧
      commitW x = shutDownVec (commitU x) ∧ IsMinUpWindow mUp (commitU x) (commitV x) ∧
      IsMinDownWindow mDown (commitU x) (commitW x) := by
  rw [mem_minUpDownPolytope_inter_intPoints_iff hmUp hmDown]
  refine ⟨fun ⟨hC, hU, hD, hbin⟩ ↦ ?_, fun ⟨hu, hv, hw, hU, hD⟩ ↦
    ⟨hv ▸ hw ▸ startUpVec_shutDownVec_consistent hu, hU, hD,
      fun t ↦ ⟨hu t, hv ▸ startUpVec_binary _ t, hw ▸ shutDownVec_binary _ t⟩⟩⟩
  obtain ⟨hv, hw⟩ := eq_startUpVec_and_shutDownVec_of_exclusive (fun t ↦ (hbin t).1)
    (fun t ↦ (hbin t).2.1) (fun t ↦ (hbin t).2.2) hC fun t ↦
      (unitBox_of_mem_minUpDownPolytope hmUp hmDown ⟨hC, hU, hD, fun s ↦
        ⟨by rcases (hbin s).2.1 with h | h <;> linarith,
         by rcases (hbin s).2.2 with h | h <;> linarith⟩⟩ t).2.2.2
  exact ⟨fun t ↦ (hbin t).1, hv, hw, hU, hD⟩
end Polytope

/-! ### Prefix-sum coordinates and `R`-linear equivalence (`R = ℝ, ℤ`) -/
section Equivalence
variable {T : ℕ}

/-- Cumulative sum of `v` over positive periods `0 < s ≤ t`. -/
@[expose] def prefixStartSum {R : Type*} [AddCommMonoid R] (v : Fin T → R) (t : Fin T) : R :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ 0 < s.val ∧ s.val ≤ t.val), v s

lemma prefixStartSum_def {R : Type*} [AddCommMonoid R] (v : Fin T → R) (t : Fin T) :
    prefixStartSum v t =
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ 0 < s.val ∧ s.val ≤ t.val), v s := rfl

@[simp] lemma prefixStartSum_zero_idx {R : Type*} [AddCommMonoid R] (v : Fin T → R) (h0 : 0 < T) :
    prefixStartSum v ⟨0, h0⟩ = 0 := by
  rw [prefixStartSum_def, Finset.filter_eq_empty_iff.mpr (fun s _ ↦ by dsimp; omega),
    Finset.sum_empty]

@[simp] lemma prefixStartSum_add {R : Type*} [AddCommMonoid R] (v₁ v₂ : Fin T → R) (t : Fin T) :
    prefixStartSum (v₁ + v₂) t = prefixStartSum v₁ t + prefixStartSum v₂ t := by
  simp [prefixStartSum_def, Finset.sum_add_distrib]

@[simp] lemma prefixStartSum_smul {S R : Type*} [AddCommMonoid R] [DistribSMul S R]
    (c : S) (v : Fin T → R) (t : Fin T) : prefixStartSum (c • v) t = c • prefixStartSum v t := by
  simp [prefixStartSum_def, Finset.smul_sum]

private lemma fin_eq_zero {t : Fin T} (ht : ¬ 0 < t.val) :
    t = ⟨0, lt_of_le_of_lt (Nat.zero_le _) t.isLt⟩ := Fin.ext (by dsimp; omega)

private lemma sum_filter_sub_prev {R : Type*} [AddCommGroup R] (f : Fin T → R) {a b : ℕ}
    (hab : a ≤ b) (hb : b < T) :
    (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ a < s.val ∧ s.val ≤ b),
      (f s - f ⟨s.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩)) =
      f ⟨b, hb⟩ - f ⟨a, lt_of_le_of_lt hab hb⟩ := by
  induction b, hab using Nat.le_induction with
  | base => rw [Finset.filter_eq_empty_iff.mpr (fun s _ ↦ by omega),
      Finset.sum_empty, sub_self]
  | succ b hab ih =>
    have hbT : b < T := Nat.lt_of_succ_lt hb
    let S₁ := Finset.univ.filter fun s : Fin T ↦ a < s.val ∧ s.val ≤ b
    have hnot : (⟨b + 1, hb⟩ : Fin T) ∉ S₁ := by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [show Finset.univ.filter (fun s : Fin T ↦ a < s.val ∧ s.val ≤ b + 1) =
        insert ⟨b + 1, hb⟩ S₁ by ext s; simp only [S₁, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Fin.ext_iff]; omega,
      Finset.sum_insert hnot, show (⟨(⟨b + 1, hb⟩ : Fin T).val - 1,
        lt_of_le_of_lt (Nat.sub_le _ _) hb⟩ : Fin T) = ⟨b, hbT⟩ from Fin.ext rfl, ih hbT]; abel

private lemma sum_filter_succ_diff {R : Type*} [AddCommGroup R] (v : Fin T → R) (t : Fin T)
    (ht : 0 < t.val) : prefixStartSum v t -
      prefixStartSum v ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ = v t := by
  let S₁ := Finset.univ.filter fun s : Fin T ↦ 0 < s.val ∧ s.val ≤ t.val - 1
  have hnot : t ∉ S₁ := by simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [prefixStartSum_def, prefixStartSum_def,
    show Finset.univ.filter (fun s : Fin T ↦ 0 < s.val ∧ s.val ≤ t.val) = insert t S₁ by
      ext s; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega, Finset.sum_insert hnot]; abel

private lemma step_of_isStartShutConsistent {R : Type*} [AddGroup R] {u v w : Fin T → R}
    (hcons : IsStartShutConsistent u v w) (t : Fin T) (ht : 0 < t.val) :
    u t - u ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ = v t - w t := by
  have hprev : t.val - 1 < T := by omega
  have hsucc : (⟨t.val - 1, hprev⟩ : Fin T).val + 1 < T := by dsimp; omega
  simpa [show (⟨(⟨t.val - 1, hprev⟩ : Fin T).val + 1, hsucc⟩ : Fin T) = t from
    by ext; dsimp; omega] using hcons.2 ⟨t.val - 1, hprev⟩ hsucc

private lemma windowSum_eq_filter_of_zero {R : Type*} [AddCommMonoid R] (m : ℕ) {f : Fin T → R}
    (hf0 : ∀ hT : 0 < T, f ⟨0, hT⟩ = 0) (t : Fin T) :
    windowSum m f t =
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ t.val - m < s.val ∧ s.val ≤ t.val), f s := by
  rw [windowSum_def]
  refine (Finset.sum_subset_zero_on_sdiff (fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [mem_backwardWindow]; omega)
    (fun s hs ↦ by
      simp only [Finset.mem_sdiff, mem_backwardWindow, Finset.mem_filter, Finset.mem_univ,
        true_and] at hs; rw [fin_eq_zero (by omega : ¬ 0 < s.val), hf0 _])
    (fun _ _ ↦ rfl)).symm

/-- Zero-extended cumulative start-up trajectory `yExt q : Fin T → R` sending `0 ↦ 0` and
`t > 0 ↦ q (Sum.inl ⟨t, ht⟩)`. -/
@[expose] def yExt {R : Type*} [Zero R] (q : ({t : Fin T // 0 < t.val} ⊕ Fin T) → R)
    (t : Fin T) : R :=
  if h : 0 < t.val then q (Sum.inl ⟨t, h⟩) else 0

lemma yExt_def {R : Type*} [Zero R] (q : ({t : Fin T // 0 < t.val} ⊕ Fin T) → R) (t : Fin T) :
    yExt q t = if h : 0 < t.val then q (Sum.inl ⟨t, h⟩) else 0 := rfl

@[simp, grind =] lemma yExt_zero_idx {R : Type*} [Zero R]
    (q : ({t : Fin T // 0 < t.val} ⊕ Fin T) → R) (h0 : 0 < T) :
    yExt q ⟨0, h0⟩ = 0 := by simp [yExt_def]

@[simp, grind =] lemma yExt_pos {R : Type*} [Zero R]
    (q : ({t : Fin T // 0 < t.val} ⊕ Fin T) → R) {t : Fin T} (ht : 0 < t.val) :
    yExt q t = q (Sum.inl ⟨t, ht⟩) := by simp [yExt_def, ht]

@[simp] lemma yExt_add {R : Type*} [AddZeroClass R]
    (q₁ q₂ : ({t : Fin T // 0 < t.val} ⊕ Fin T) → R) (t : Fin T) :
    yExt (q₁ + q₂) t = yExt q₁ t + yExt q₂ t := by by_cases ht : 0 < t.val <;> simp [yExt_def, ht]

@[simp] lemma yExt_smul {S R : Type*} [AddZeroClass R] [SMulZeroClass S R]
    (c : S) (q : ({t : Fin T // 0 < t.val} ⊕ Fin T) → R) (t : Fin T) :
    yExt (c • q) t = c • yExt q t := by by_cases ht : 0 < t.val <;> simp [yExt_def, ht]

/-- Submodule of start-up/shut-down consistent trajectories in `Fin T ⊕ Fin T ⊕ Fin T → R`
over any ring `R` (`R = ℝ` and `R = ℤ`). -/
@[expose] def consistentSubmodule (R : Type*) [Ring R] (T : ℕ) :
    Submodule R (Fin T ⊕ Fin T ⊕ Fin T → R) where
  carrier := {x | IsStartShutConsistent (commitU x) (commitV x) (commitW x)}
  zero_mem' := isStartShutConsistent_const 0
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, isStartShutConsistent_iff] at hx hy ⊢
    refine ⟨fun h0 ↦ ⟨by change commitV x _ + commitV y _ = 0; rw [(hx.1 h0).1, (hy.1 h0).1,
      add_zero], by change commitW x _ + commitW y _ = 0; rw [(hx.1 h0).2, (hy.1 h0).2,
      add_zero]⟩, fun t ht ↦ ?_⟩
    have h1 := hx.2 t ht; have h2 := hy.2 t ht
    change (commitU x _ + commitU y _) - (commitU x _ + commitU y _) =
      (commitV x _ + commitV y _) - (commitW x _ + commitW y _)
    calc _ = (commitU x ⟨t.val + 1, ht⟩ - commitU x t) +
          (commitU y ⟨t.val + 1, ht⟩ - commitU y t) := by abel
      _ = _ := by rw [h1, h2]; abel
  smul_mem' c {x} hx := by
    rw [Set.mem_ofPred_eq, isStartShutConsistent_iff] at hx ⊢
    refine ⟨fun h0 ↦ ⟨by change c • commitV x _ = 0; rw [(hx.1 h0).1, smul_zero],
      by change c • commitW x _ = 0; rw [(hx.1 h0).2, smul_zero]⟩, fun t ht ↦ by
        change c • commitU x _ - c • commitU x _ = c • commitV x _ - c • commitW x _
        rw [← smul_sub, hx.2 t ht, smul_sub]⟩

@[simp, grind =] theorem mem_consistentSubmodule_iff {R : Type*} [Ring R]
    {x : Fin T ⊕ Fin T ⊕ Fin T → R} :
    x ∈ consistentSubmodule R T ↔ IsStartShutConsistent (commitU x) (commitV x) (commitW x) :=
  Iff.rfl

/-- Forward `R`-linear map `(u, v, w) ↦ (y, z)` sending `y_t = ∑_{0 < s ≤ t} v_s` and
`z_t = y_t - u_t`. -/
@[expose] def toDiffCoord (R : Type*) [Ring R] (T : ℕ) :
    (Fin T ⊕ Fin T ⊕ Fin T → R) →ₗ[R] (({t : Fin T // 0 < t.val} ⊕ Fin T) → R) where
  toFun x | Sum.inl t => prefixStartSum (commitV x) t.1
          | Sum.inr t => prefixStartSum (commitV x) t - commitU x t
  map_add' x y := by ext i; rcases i with ⟨t, ht⟩ | t <;> simp; abel
  map_smul' c x := by ext i; rcases i with ⟨t, ht⟩ | t <;> simp [mul_sub]

/-- Inverse `R`-linear map `(y, z) ↦ (u, v, w)` reconstructing `u_t = yExt_t - z_t`,
`v_t = yExt_t - yExt_{t-1}`, `w_t = z_t - z_{t-1}`. -/
@[expose] def ofDiffCoord (R : Type*) [Ring R] (T : ℕ) :
    (({t : Fin T // 0 < t.val} ⊕ Fin T) → R) →ₗ[R] (Fin T ⊕ Fin T ⊕ Fin T → R) where
  toFun q := commitVec (fun t ↦ yExt q t - q (Sum.inr t))
    (fun t ↦ if 0 < t.val then
      yExt q t - yExt q ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ else 0)
    (fun t ↦ if 0 < t.val then
      q (Sum.inr t) - q (Sum.inr ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩) else 0)
  map_add' q₁ q₂ := commit_ext (by ext t; simp; abel)
    (by ext t; by_cases ht : 0 < t.val <;> simp [ht]; abel)
    (by ext t; by_cases ht : 0 < t.val <;> simp [ht]; abel)
  map_smul' c q := commit_ext (by ext t; simp [mul_sub])
    (by ext t; by_cases ht : 0 < t.val <;> simp [ht, mul_sub])
    (by ext t; by_cases ht : 0 < t.val <;> simp [ht, mul_sub])

@[simp, grind =] theorem toDiffCoord_inl {R : Type*} [Ring R] (x : Fin T ⊕ Fin T ⊕ Fin T → R)
    (t : {t : Fin T // 0 < t.val}) :
    toDiffCoord R T x (Sum.inl t) = prefixStartSum (commitV x) t.1 := rfl

@[simp, grind =] theorem toDiffCoord_inr {R : Type*} [Ring R] (x : Fin T ⊕ Fin T ⊕ Fin T → R)
    (t : Fin T) : toDiffCoord R T x (Sum.inr t) = prefixStartSum (commitV x) t - commitU x t := rfl

@[simp, grind =] theorem ofDiffCoord_inl (R : Type*) [Ring R]
    (q : ({t : Fin T // 0 < t.val} ⊕ Fin T) → R) (t : Fin T) :
    ofDiffCoord R T q (Sum.inl t) = yExt q t - q (Sum.inr t) := rfl

@[simp, grind =] theorem ofDiffCoord_inr_inl (R : Type*) [Ring R]
    (q : ({t : Fin T // 0 < t.val} ⊕ Fin T) → R) (t : Fin T) :
    ofDiffCoord R T q (Sum.inr (Sum.inl t)) = if 0 < t.val then
      yExt q t - yExt q ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ else 0 := rfl

@[simp, grind =] theorem ofDiffCoord_inr_inr (R : Type*) [Ring R]
    (q : ({t : Fin T // 0 < t.val} ⊕ Fin T) → R) (t : Fin T) :
    ofDiffCoord R T q (Sum.inr (Sum.inr t)) = if 0 < t.val then
      q (Sum.inr t) - q (Sum.inr ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩) else 0 := rfl

/-- Every vector in the image of `ofDiffCoord` lies in `consistentSubmodule R T`. -/
theorem ofDiffCoord_mem_consistentSubmodule (R : Type*) [Ring R] (T : ℕ)
    (q : ({t : Fin T // 0 < t.val} ⊕ Fin T) → R) : ofDiffCoord R T q ∈ consistentSubmodule R T := by
  rw [mem_consistentSubmodule_iff, isStartShutConsistent_iff]
  refine ⟨fun h0 ↦ by simp, fun t ht ↦ ?_⟩
  simp only [commitU_apply, commitV_apply, commitW_apply, ofDiffCoord_inl, ofDiffCoord_inr_inl,
    ofDiffCoord_inr_inr, Nat.succ_pos, ↓reduceIte, show (⟨(⟨t.val + 1, ht⟩ : Fin T).val - 1,
      lt_of_le_of_lt (Nat.sub_le _ _) ht⟩ : Fin T) = t from Fin.ext rfl]; abel

/-- Cumulative start-up sum of `ofDiffCoord R T q` recovers `yExt q`. -/
lemma prefixStartSum_ofDiffCoord {R : Type*} [Ring R]
    (q : ({t : Fin T // 0 < t.val} ⊕ Fin T) → R) (t : Fin T) :
    prefixStartSum (commitV (ofDiffCoord R T q)) t = yExt q t := by
  rw [prefixStartSum_def]
  have hcongr : (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ 0 < s.val ∧ s.val ≤ t.val),
        commitV (ofDiffCoord R T q) s) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ 0 < s.val ∧ s.val ≤ t.val),
        (yExt q s - yExt q ⟨s.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩) :=
    Finset.sum_congr rfl fun s hs ↦ by rw [Finset.mem_filter] at hs; simp [hs.2.1]
  rw [hcongr, sum_filter_sub_prev (yExt q) (Nat.zero_le t.val) t.isLt,
    yExt_zero_idx q (lt_of_le_of_lt (Nat.zero_le _) t.isLt), sub_zero]

@[simp] theorem toDiffCoord_ofDiffCoord (R : Type*) [Ring R] (T : ℕ)
    (q : ({t : Fin T // 0 < t.val} ⊕ Fin T) → R) : toDiffCoord R T (ofDiffCoord R T q) = q := by
  ext i; rcases i with ⟨t, ht⟩ | t <;> [simp [prefixStartSum_ofDiffCoord, ht];
    simp [prefixStartSum_ofDiffCoord]]

/-- Injectivity of `ofDiffCoord R T`. -/
theorem ofDiffCoord_injective (R : Type*) [Ring R] (T : ℕ) : Function.Injective (ofDiffCoord R T) :=
  Function.HasLeftInverse.injective ⟨toDiffCoord R T, toDiffCoord_ofDiffCoord R T⟩

/-- Left-inverse identity for `ofDiffCoord R T ∘ toDiffCoord R T` on `consistentSubmodule R T`. -/
theorem ofDiffCoord_toDiffCoord {R : Type*} [Ring R] {x : Fin T ⊕ Fin T ⊕ Fin T → R}
    (hx : x ∈ consistentSubmodule R T) : ofDiffCoord R T (toDiffCoord R T x) = x := by
  rw [mem_consistentSubmodule_iff] at hx
  have hy : ∀ t : Fin T, yExt (toDiffCoord R T x) t = prefixStartSum (commitV x) t := fun t ↦ by
    by_cases ht : 0 < t.val <;>
      [simp [ht]; rw [fin_eq_zero ht, yExt_zero_idx, prefixStartSum_zero_idx]]
  apply commit_ext <;> ext t; · simp [hy]
  · rw [commitV_apply, ofDiffCoord_inr_inl]; split_ifs with ht
    · rw [hy t, hy ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩,
        sum_filter_succ_diff (commitV x) t ht]
    · rw [fin_eq_zero ht, (hx.1 _).1]
  · rw [commitW_apply, ofDiffCoord_inr_inr]; split_ifs with ht
    · simp only [toDiffCoord_inr]; let p : Fin T := ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _)
        t.isLt⟩
      rw [show (prefixStartSum (commitV x) t - commitU x t) - (prefixStartSum (commitV x) p -
          commitU x p) = (prefixStartSum (commitV x) t - prefixStartSum (commitV x) p) -
          (commitU x t - commitU x p) by abel, sum_filter_succ_diff (commitV x) t ht,
        step_of_isStartShutConsistent hx t ht]; abel
    · rw [fin_eq_zero ht, (hx.1 _).2]

/-- Explicit `R`-linear equivalence between `consistentSubmodule R T` and
`({t : Fin T // 0 < t.val} ⊕ Fin T) → R` (both `ℝ`-linear and `ℤ`-invertible). -/
@[expose] def consistentEquiv (R : Type*) [Ring R] (T : ℕ) :
    consistentSubmodule R T ≃ₗ[R] (({t : Fin T // 0 < t.val} ⊕ Fin T) → R) where
  toFun x := toDiffCoord R T x.1; map_add' x y := map_add (toDiffCoord R T) x.1 y.1
  map_smul' c x := map_smul (toDiffCoord R T) c x.1
  invFun q := ⟨ofDiffCoord R T q, ofDiffCoord_mem_consistentSubmodule R T q⟩
  left_inv x := Subtype.ext (ofDiffCoord_toDiffCoord x.2)
  right_inv q := toDiffCoord_ofDiffCoord R T q

@[simp] theorem consistentEquiv_apply (R : Type*) [Ring R] (T : ℕ)
    (x : consistentSubmodule R T) : consistentEquiv R T x = toDiffCoord R T x.1 := rfl

@[simp] theorem consistentEquiv_symm_apply (R : Type*) [Ring R] (T : ℕ)
    (q : ({t : Fin T // 0 < t.val} ⊕ Fin T) → R) :
    ((consistentEquiv R T).symm q : Fin T ⊕ Fin T ⊕ Fin T → R) = ofDiffCoord R T q := rfl

@[simp] theorem toDiffCoord_mem_intPoints {x : Fin T ⊕ Fin T ⊕ Fin T → ℝ}
    (hx : x ∈ intPoints (Fin T ⊕ Fin T ⊕ Fin T)) :
    toDiffCoord ℝ T x ∈ intPoints ({t : Fin T // 0 < t.val} ⊕ Fin T) := by
  obtain ⟨z, rfl⟩ := hx; refine mem_intPoints_iff.mpr fun i ↦ ⟨toDiffCoord ℤ T z i, ?_⟩
  rcases i with ⟨t, ht⟩ | t <;> simp [prefixStartSum_def, Pi.intCastAddMonoidHom_apply]

@[simp] theorem ofDiffCoord_mem_intPoints {q : ({t : Fin T // 0 < t.val} ⊕ Fin T) → ℝ}
    (hq : q ∈ intPoints ({t : Fin T // 0 < t.val} ⊕ Fin T)) :
    ofDiffCoord ℝ T q ∈ intPoints (Fin T ⊕ Fin T ⊕ Fin T) := by
  obtain ⟨z, rfl⟩ := hq; refine mem_intPoints_iff.mpr fun i ↦ ⟨ofDiffCoord ℤ T z i, ?_⟩
  have hy_cast : ∀ s : Fin T, yExt (Pi.intCastAddMonoidHom ({t : Fin T // 0 < t.val} ⊕ Fin T) z) s =
      ((yExt z s : ℤ) : ℝ) := fun s ↦ by
    by_cases hs : 0 < s.val <;> simp [yExt_def, hs, Pi.intCastAddMonoidHom_apply]
  rcases i with t | (t | t) <;> [simp [hy_cast, Pi.intCastAddMonoidHom_apply];
    (by_cases ht : 0 < t.val <;> simp [ht, hy_cast, Pi.intCastAddMonoidHom_apply]);
    (by_cases ht : 0 < t.val <;> simp [ht, Pi.intCastAddMonoidHom_apply])]

/-- `consistentEquiv ℝ T` preserves `intPoints` in both directions. -/
theorem consistentEquiv_mem_intPoints_iff {x : consistentSubmodule ℝ T} :
    consistentEquiv ℝ T x ∈ intPoints ({t : Fin T // 0 < t.val} ⊕ Fin T) ↔
      (x : Fin T ⊕ Fin T ⊕ Fin T → ℝ) ∈ intPoints (Fin T ⊕ Fin T ⊕ Fin T) :=
  ⟨fun hq ↦ by have h := ofDiffCoord_mem_intPoints hq; rwa [consistentEquiv_apply,
    ofDiffCoord_toDiffCoord x.2] at h, fun hx ↦ by
      rw [consistentEquiv_apply]; exact toDiffCoord_mem_intPoints hx⟩
end Equivalence

/-! ### Difference-constraint equivalence and Rajan–Takriti integer hull -/
section DifferenceRepresentation
variable {T : ℕ}

/-- Optional difference-variable index for `y_t` (`none` at `0`, `some (inl t)` at `t > 0`). -/
@[expose] def rtYOpt (t : Fin T) : Option ({t : Fin T // 0 < t.val} ⊕ Fin T) :=
  if h : 0 < t.val then some (Sum.inl ⟨t, h⟩) else none

/-- Optional difference-variable index for `z_t` (`some (inr t)`). -/
@[expose] def rtZOpt (t : Fin T) : Option ({t : Fin T // 0 < t.val} ⊕ Fin T) :=
  some (Sum.inr t)

@[simp] lemma evalOption_rtYOpt {R : Type*} [Zero R]
    (q : ({t : Fin T // 0 < t.val} ⊕ Fin T) → R) (t : Fin T) :
    Matrix.evalOption q (rtYOpt t) = yExt q t := by
  by_cases ht : 0 < t.val <;> simp [rtYOpt, yExt_def, ht]

@[simp] lemma evalOption_rtZOpt {R : Type*} [Zero R]
    (q : ({t : Fin T // 0 < t.val} ⊕ Fin T) → R) (t : Fin T) :
    Matrix.evalOption q (rtZOpt t) = q (Sum.inr t) := rfl

/-- Positive coordinate index map `pos` for the Rajan–Takriti difference-constraint system. -/
@[expose] def rtPos (T : ℕ) :
    (Fin T ⊕ Fin T ⊕ Fin T ⊕ Fin T) → Option ({t : Fin T // 0 < t.val} ⊕ Fin T)
  | Sum.inl t => rtYOpt ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
  | Sum.inr (Sum.inl t) => rtZOpt ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
  | Sum.inr (Sum.inr (Sum.inl t)) => rtZOpt t | Sum.inr (Sum.inr (Sum.inr t)) => rtYOpt t

/-- Negative coordinate index map `neg` for the Rajan–Takriti difference-constraint system. -/
@[expose] def rtNeg (T mUp mDown : ℕ) :
    (Fin T ⊕ Fin T ⊕ Fin T ⊕ Fin T) → Option ({t : Fin T // 0 < t.val} ⊕ Fin T)
  | Sum.inl t => rtYOpt t | Sum.inr (Sum.inl t) => rtZOpt t
  | Sum.inr (Sum.inr (Sum.inl t)) => rtYOpt ⟨t.val - mUp, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
  | Sum.inr (Sum.inr (Sum.inr t)) =>
      rtZOpt ⟨t.val - mDown, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩

/-- Integer right-hand side `c ∈ {0, 1}` for the Rajan–Takriti difference-constraint system. -/
@[expose] def rtRhs (T : ℕ) : (Fin T ⊕ Fin T ⊕ Fin T ⊕ Fin T) → ℤ
  | Sum.inl _ | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr _)) => 1

/-- Difference-constraint polyhedron in `({t : Fin T // 0 < t.val} ⊕ Fin T) → ℝ` with integer
right-hand side `rtRhs T` and box bounds `[-1, T]`. -/
@[expose] def rtDiffPolytope (T mUp mDown : ℕ) : Set (({t : Fin T // 0 < t.val} ⊕ Fin T) → ℝ) :=
  Matrix.differencePolyhedron (rtPos T) (rtNeg T mUp mDown)
    (fun i ↦ (rtRhs T i : ℝ)) (fun _ ↦ ((-1 : ℤ) : ℝ)) (fun _ ↦ ((T : ℤ) : ℝ))

theorem rtDiffPolytope_def (T mUp mDown : ℕ) :
    rtDiffPolytope T mUp mDown = Matrix.differencePolyhedron (rtPos T) (rtNeg T mUp mDown)
      (fun i ↦ (rtRhs T i : ℝ)) (fun _ ↦ ((-1 : ℤ) : ℝ)) (fun _ ↦ ((T : ℤ) : ℝ)) := rfl

private lemma windowSum_diff_eq (m : ℕ) (f : Fin T → ℝ) (t : Fin T) :
    windowSum m (fun s : Fin T ↦ if 0 < s.val then
      f s - f ⟨s.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩ else 0) t =
      f t - f ⟨t.val - m, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ := by
  rw [windowSum_eq_filter_of_zero m (fun hT ↦ by simp)]
  have hcongr : (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ t.val - m < s.val ∧ s.val ≤ t.val),
        (if 0 < s.val then f s - f ⟨s.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩ else 0)) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ t.val - m < s.val ∧ s.val ≤ t.val),
        (f s - f ⟨s.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩) :=
    Finset.sum_congr rfl fun s hs ↦ by rw [Finset.mem_filter] at hs; simp [show 0 < s.val by omega]
  rw [hcongr]; exact sum_filter_sub_prev f (Nat.sub_le _ _) t.isLt

private lemma box_bounds_of_mem_minUpDownPolytope {mUp mDown : ℕ}
    (hmUp : 1 ≤ mUp) (hmDown : 1 ≤ mDown) {x : Fin T ⊕ Fin T ⊕ Fin T → ℝ}
    (hx : x ∈ minUpDownPolytope T mUp mDown) (j : {t : Fin T // 0 < t.val} ⊕ Fin T) :
    ((-1 : ℤ) : ℝ) ≤ toDiffCoord ℝ T x j ∧ toDiffCoord ℝ T x j ≤ ((T : ℤ) : ℝ) := by
  have hbox := unitBox_of_mem_minUpDownPolytope hmUp hmDown hx
  have hpref (t : Fin T) : 0 ≤ prefixStartSum (commitV x) t ∧
      prefixStartSum (commitV x) t ≤ (T : ℝ) := by
    rw [prefixStartSum_def]; refine ⟨Finset.sum_nonneg fun s _ ↦ (hbox s).2.1.1,
      (Finset.sum_le_sum fun s _ ↦ (hbox s).2.1.2).trans ?_⟩
    simpa using (show ((Finset.univ.filter fun s : Fin T ↦ 0 < s.val ∧ s.val ≤ t.val).card : ℝ)
      ≤ T by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp))
  rcases j with ⟨t, ht⟩ | t <;> simp only [toDiffCoord_inl, toDiffCoord_inr, Int.cast_neg,
    Int.cast_one, Int.cast_natCast] <;>
    [exact ⟨by linarith [(hpref t).1], (hpref t).2⟩;
     exact ⟨by linarith [(hpref t).1, (hbox t).1.2], by linarith [(hpref t).2, (hbox t).1.1]⟩]

/-- For `1 ≤ mUp` and `1 ≤ mDown`, `ofDiffCoord ℝ T q` belongs to `minUpDownPolytope T mUp mDown`
if and only if `q` belongs to `rtDiffPolytope T mUp mDown`. -/
theorem ofDiffCoord_mem_minUpDownPolytope_iff {mUp mDown : ℕ}
    (hmUp : 1 ≤ mUp) (hmDown : 1 ≤ mDown) {q : ({t : Fin T // 0 < t.val} ⊕ Fin T) → ℝ} :
    ofDiffCoord ℝ T q ∈ minUpDownPolytope T mUp mDown ↔ q ∈ rtDiffPolytope T mUp mDown := by
  have hdiff_iff : (IsMinUpWindow mUp (commitU (ofDiffCoord ℝ T q)) (commitV (ofDiffCoord ℝ T q)) ∧
        IsMinDownWindow mDown (commitU (ofDiffCoord ℝ T q)) (commitW (ofDiffCoord ℝ T q)) ∧
        ∀ t : Fin T, 0 ≤ commitV (ofDiffCoord ℝ T q) t ∧ 0 ≤ commitW (ofDiffCoord ℝ T q) t) ↔
      ∀ i, Matrix.evalOption q (rtPos T i) -
        Matrix.evalOption q (rtNeg T mUp mDown i) ≤ (rtRhs T i : ℝ) := by
    rw [isMinUpWindow_iff, isMinDownWindow_iff,
      show commitV (ofDiffCoord ℝ T q) = fun s : Fin T ↦ if 0 < s.val then
        yExt q s - yExt q ⟨s.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩ else 0 from
        funext fun s ↦ by simp,
      show commitW (ofDiffCoord ℝ T q) = fun s : Fin T ↦ if 0 < s.val then
        q (Sum.inr s) - q (Sum.inr ⟨s.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩)
        else 0 from funext fun s ↦ by simp]
    simp_rw [windowSum_diff_eq, Sum.forall, rtPos, rtNeg, rtRhs, evalOption_rtYOpt,
      evalOption_rtZOpt, commitU_apply, ofDiffCoord_inl, Int.cast_zero, Int.cast_one]
    refine ⟨fun ⟨hU, hD, hN⟩ ↦ ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ by linarith [hU t],
        fun t ↦ by linarith [hD t]⟩, fun ⟨hV, hW, hU, hD⟩ ↦
      ⟨fun t ↦ by linarith [hU t], fun t ↦ by linarith [hD t], fun t ↦ ⟨?_, ?_⟩⟩⟩
    · by_cases ht : 0 < t.val; · have hv := (hN t).1; simp only [ht, ↓reduceIte] at hv; linarith
      · rw [fin_eq_zero ht]; simp
    · by_cases ht : 0 < t.val; · have hw := (hN t).2; simp only [ht, ↓reduceIte] at hw; linarith
      · rw [fin_eq_zero ht]; simp
    · by_cases ht : 0 < t.val <;> [simp only [ht, ↓reduceIte]; simp [ht]]; linarith [hV t]
    · by_cases ht : 0 < t.val <;> [simp only [ht, ↓reduceIte]; simp [ht]]; linarith [hW t]
  refine ⟨fun hx ↦ Matrix.mem_differencePolyhedron_iff.mpr ⟨fun j ↦ by
      have hb := box_bounds_of_mem_minUpDownPolytope hmUp hmDown hx j
      rwa [toDiffCoord_ofDiffCoord] at hb, hdiff_iff.mp hx.2⟩,
    fun hq ↦ ⟨mem_consistentSubmodule_iff.mp (ofDiffCoord_mem_consistentSubmodule ℝ T q),
      hdiff_iff.mpr (Matrix.mem_differencePolyhedron_iff.mp hq).2⟩⟩

/-- When `1 ≤ mUp` and `1 ≤ mDown`, `minUpDownPolytope T mUp mDown` is the image of the
difference-constraint polyhedron `rtDiffPolytope T mUp mDown` under `ofDiffCoord ℝ T`. -/
theorem image_rtDiffPolytope_eq_minUpDownPolytope {mUp mDown : ℕ}
    (hmUp : 1 ≤ mUp) (hmDown : 1 ≤ mDown) :
    ofDiffCoord ℝ T '' rtDiffPolytope T mUp mDown = minUpDownPolytope T mUp mDown := by
  ext x; refine ⟨fun ⟨q, hq, hqe⟩ ↦
      hqe ▸ (ofDiffCoord_mem_minUpDownPolytope_iff hmUp hmDown).mpr hq, fun hx ↦ ?_⟩
  have hxC : x ∈ consistentSubmodule ℝ T :=
    mem_consistentSubmodule_iff.mpr (mem_minUpDownPolytope_iff.mp hx).1
  refine ⟨toDiffCoord ℝ T x, ?_, ofDiffCoord_toDiffCoord hxC⟩
  rwa [← ofDiffCoord_mem_minUpDownPolytope_iff hmUp hmDown, ofDiffCoord_toDiffCoord hxC]

/-- **Extreme-point integrality (Rajan–Takriti 2005):** when `1 ≤ mUp` and `1 ≤ mDown`, every
extreme point of `minUpDownPolytope T mUp mDown` belongs to `intPoints (Fin T ⊕ Fin T ⊕ Fin T)`. -/
theorem extremePoints_minUpDownPolytope_subset_intPoints {mUp mDown : ℕ}
    (hmUp : 1 ≤ mUp) (hmDown : 1 ≤ mDown) :
    Set.extremePoints ℝ (minUpDownPolytope T mUp mDown) ⊆ intPoints (Fin T ⊕ Fin T ⊕ Fin T) := by
  intro x hx; rw [← image_rtDiffPolytope_eq_minUpDownPolytope hmUp hmDown] at hx
  obtain ⟨q, hq, rfl⟩ := hx.1
  refine ofDiffCoord_mem_intPoints (Matrix.extremePoints_differencePolyhedron_subset_intPoints
    _ _ _ _ _ (mem_extremePoints_iff_left.mpr ⟨hq, fun q₁ hq₁ q₂ hq₂ ⟨a, b, ha, hb, hab, heq⟩ ↦
      ofDiffCoord_injective ℝ T (hx.2 (Set.mem_image_of_mem _ hq₁) (Set.mem_image_of_mem _ hq₂)
        ⟨a, b, ha, hb, hab, by rw [← map_smul, ← map_smul, ← map_add, heq]⟩)⟩))

/-- Every extreme point of `minUpDownPolytope T mUp mDown` (`1 ≤ mUp, 1 ≤ mDown`) is `{0, 1}`-valued
with `v = startUpVec u` and `w = shutDownVec u`. -/
theorem extremePoints_minUpDownPolytope_binary {mUp mDown : ℕ}
    (hmUp : 1 ≤ mUp) (hmDown : 1 ≤ mDown) {x : Fin T ⊕ Fin T ⊕ Fin T → ℝ}
    (hx : x ∈ Set.extremePoints ℝ (minUpDownPolytope T mUp mDown)) :
    (∀ i, x i = 0 ∨ x i = 1) ∧
      commitV x = startUpVec (commitU x) ∧ commitW x = shutDownVec (commitU x) := by
  have hmem : x ∈ minUpDownPolytope T mUp mDown ∩ intPoints (Fin T ⊕ Fin T ⊕ Fin T) :=
    ⟨extremePoints_subset hx, extremePoints_minUpDownPolytope_subset_intPoints hmUp hmDown hx⟩
  have hcan := (mem_minUpDownPolytope_inter_intPoints_iff_canonical hmUp hmDown).mp hmem
  have hbin := (mem_minUpDownPolytope_inter_intPoints_iff hmUp hmDown).mp hmem
  refine ⟨fun i ↦ ?_, hcan.2.1, hcan.2.2.1⟩
  rcases i with t | (t | t) <;> [exact (hbin.2.2.2 t).1; exact (hbin.2.2.2 t).2.1;
    exact (hbin.2.2.2 t).2.2]

/-- **Rajan–Takriti (2005) Integer Hull Theorem:** when `1 ≤ mUp` and `1 ≤ mDown`, the continuous
relaxation `minUpDownPolytope T mUp mDown` coincides with its integer hull. -/
theorem integerHull_minUpDownPolytope_eq {mUp mDown : ℕ}
    (hmUp : 1 ≤ mUp) (hmDown : 1 ≤ mDown) :
    integerHull (minUpDownPolytope T mUp mDown) = minUpDownPolytope T mUp mDown := by
  refine Set.Subset.antisymm
    (integerHull_subset_of_convex (convex_minUpDownPolytope T mUp mDown)) fun x hx ↦ ?_
  rw [← image_rtDiffPolytope_eq_minUpDownPolytope hmUp hmDown] at hx; obtain ⟨q, hq, rfl⟩ := hx
  have hq_hull : q ∈ convexHull ℝ (rtDiffPolytope T mUp mDown ∩
      intPoints ({t : Fin T // 0 < t.val} ⊕ Fin T)) := by
    rw [← integerHull_def, rtDiffPolytope_def, Matrix.integerHull_differencePolyhedron_eq]; exact hq
  have himg := Set.mem_image_of_mem (ofDiffCoord ℝ T) hq_hull
  rw [(ofDiffCoord ℝ T).image_convexHull] at himg; rw [integerHull_def]
  exact convexHull_mono (fun y hy ↦ by
    obtain ⟨q', ⟨hq'P, hq'Z⟩, rfl⟩ := hy
    exact ⟨(ofDiffCoord_mem_minUpDownPolytope_iff hmUp hmDown).mpr hq'P,
      ofDiffCoord_mem_intPoints hq'Z⟩) himg

private def rtIneqMat (T mUp mDown : ℕ) :
    Matrix (Fin 4 × Fin T) (Fin T ⊕ Fin T ⊕ Fin T) ℤ := Matrix.of fun (k, t) j ↦ match k, j with
  | 0, Sum.inl s => if s = t then -1 else 0
  | 0, Sum.inr (Sum.inl s) => if s ∈ backwardWindow T mUp t then 1 else 0
  | 1, Sum.inl s => if s = t then 1 else 0
  | 1, Sum.inr (Sum.inr s) => if s ∈ backwardWindow T mDown t then 1 else 0
  | 2, Sum.inr (Sum.inl s) => if s = t then -1 else 0
  | 3, Sum.inr (Sum.inr s) => if s = t then -1 else 0
  | _, _ => 0

private def rtEqMat (T : ℕ) : Matrix (Fin 3 × Fin T) (Fin T ⊕ Fin T ⊕ Fin T) ℤ :=
  Matrix.of fun (k, t) j ↦ match k with
    | 0 => if t.val = 0 then match j with
      | Sum.inr (Sum.inl s) => if s = t then 1 else 0 | _ => 0 else 0
    | 1 => if t.val = 0 then match j with
      | Sum.inr (Sum.inr s) => if s = t then 1 else 0 | _ => 0 else 0
    | 2 => if ht : t.val + 1 < T then match j with
      | Sum.inl s => (if s = ⟨t.val + 1, ht⟩ then 1 else 0) - (if s = t then 1 else 0)
      | Sum.inr (Sum.inl s) => if s = ⟨t.val + 1, ht⟩ then -1 else 0
      | Sum.inr (Sum.inr s) => if s = ⟨t.val + 1, ht⟩ then 1 else 0 else 0

private def rtIneqBound (T : ℕ) (i : Fin 4 × Fin T) : ℤ := if i.1 = 1 then 1 else 0

private lemma mulVec_rtIneqMat (mUp mDown : ℕ) (x : Fin T ⊕ Fin T ⊕ Fin T → ℝ) (k : Fin 4)
    (t : Fin T) : (((rtIneqMat T mUp mDown).map (Int.cast : ℤ → ℝ)) *ᵥ x) (k, t) = match k with
      | 0 => windowSum mUp (commitV x) t - commitU x t
      | 1 => windowSum mDown (commitW x) t + commitU x t | 2 => -commitV x t
      | 3 => -commitW x t := by classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, rtIneqMat, Matrix.of_apply,
    Fintype.sum_sum_type, commitU_apply, commitV_apply, commitW_apply, windowSum_def]
  fin_cases k <;> [skip; skip; simp; simp] <;> simp [-mem_backwardWindow] <;> ring

private lemma mulVec_rtEqMat (x : Fin T ⊕ Fin T ⊕ Fin T → ℝ) (k : Fin 3) (t : Fin T) :
    (((rtEqMat T).map (Int.cast : ℤ → ℝ)) *ᵥ x) (k, t) = match k with
      | 0 => if t.val = 0 then commitV x t else 0 | 1 => if t.val = 0 then commitW x t else 0
      | 2 => if ht : t.val + 1 < T then (commitU x ⟨t.val + 1, ht⟩ - commitU x t) -
          (commitV x ⟨t.val + 1, ht⟩ - commitW x ⟨t.val + 1, ht⟩) else 0 := by classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, rtEqMat, Matrix.of_apply,
    Fintype.sum_sum_type, commitU_apply, commitV_apply, commitW_apply]
  fin_cases k <;> [by_cases ht0 : t.val = 0 <;> simp [ht0];
    by_cases ht0 : t.val = 0 <;> simp [ht0];
    by_cases ht : t.val + 1 < T <;> [{ simp [ht, sub_mul, Finset.sum_sub_distrib]; ring };
      simp [ht]]]

/-- `minUpDownPolytope T mUp mDown` is a rational polyhedron for `Pi.isIntegralLatticeInt` for
every `T`, `mUp`, and `mDown`. -/
theorem isRationalPolyhedron_minUpDownPolytope (T mUp mDown : ℕ) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin T ⊕ Fin T ⊕ Fin T))
      (minUpDownPolytope T mUp mDown) := by
  let P₁ := ((rtIneqMat T mUp mDown).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
    (fun i ↦ (rtIneqBound T i : ℝ))
  let P₂ := ((rtEqMat T).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun _ ↦ ((0 : ℤ) : ℝ))
  let P₃ := ((-rtEqMat T).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun _ ↦ ((0 : ℤ) : ℝ))
  have hneg : ∀ (x : Fin T ⊕ Fin T ⊕ Fin T → ℝ) i, (((-rtEqMat T).map (Int.cast : ℤ → ℝ)) *ᵥ x) i =
      -(((rtEqMat T).map (Int.cast : ℤ → ℝ)) *ᵥ x) i := fun x i ↦ by
    simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  rw [show minUpDownPolytope T mUp mDown = P₁ ∩ (P₂ ∩ P₃) by
    ext x; simp only [P₁, P₂, P₃, Set.mem_inter_iff, mem_minUpDownPolytope_iff,
      Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Prod.forall, mulVec_rtIneqMat, hneg,
      mulVec_rtEqMat, rtIneqBound, Int.cast_ite, Int.cast_one, Int.cast_zero, neg_nonpos,
      isStartShutConsistent_iff, isMinUpWindow_iff, isMinDownWindow_iff, commitU_apply,
      commitV_apply, commitW_apply]
    refine ⟨fun ⟨⟨h0, hstep⟩, hU, hD, hN⟩ ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨fun h0 ↦
        ⟨le_antisymm (h2 0 ⟨0, h0⟩) (h3 0 ⟨0, h0⟩), le_antisymm (h2 1 ⟨0, h0⟩) (h3 1 ⟨0, h0⟩)⟩,
      fun t ht ↦ by have a := h2 2 t; have b := h3 2 t; dsimp at a b
                    simp only [ht, ↓reduceDIte] at a b; linarith⟩,
      fun t ↦ by have a := h1 0 t; dsimp at a; linarith,
      fun t ↦ by have a := h1 1 t; dsimp at a; linarith,
      fun t ↦ ⟨by have a := h1 2 t; dsimp at a; linarith,
        by have a := h1 3 t; dsimp at a; linarith⟩⟩⟩
    have heq_row (k : Fin 3) (t : Fin T) : (match k with
        | 0 => if t.val = 0 then x (Sum.inr (Sum.inl t)) else 0
        | 1 => if t.val = 0 then x (Sum.inr (Sum.inr t)) else 0
        | 2 => if ht : t.val + 1 < T then (x (Sum.inl ⟨t.val + 1, ht⟩) - x (Sum.inl t)) -
            (x (Sum.inr (Sum.inl ⟨t.val + 1, ht⟩)) - x (Sum.inr (Sum.inr ⟨t.val + 1, ht⟩)))
          else 0) = 0 := by
      fin_cases k <;> dsimp
      · by_cases ht0 : t.val = 0
        · simp only [ht0, ↓reduceIte]; rw [fin_eq_zero (by omega : ¬ 0 < t.val)]; exact (h0 _).1
        · simp [ht0]
      · by_cases ht0 : t.val = 0
        · simp only [ht0, ↓reduceIte]; rw [fin_eq_zero (by omega : ¬ 0 < t.val)]; exact (h0 _).2
        · simp [ht0]
      · by_cases ht : t.val + 1 < T <;> simp [ht, hstep]
    refine ⟨fun k t ↦ ?_, fun k t ↦ (heq_row k t).le, fun k t ↦ (heq_row k t).ge⟩
    fin_cases k <;> dsimp <;> [exact sub_nonpos.mpr (hU t);
      simpa using add_le_of_le_sub_right (hD t);
      exact neg_nonpos.mpr (hN t).1; exact neg_nonpos.mpr (hN t).2]]
  exact (isRationalPolyhedron_int_halfspacePolyhedron _ _).inter
    ((isRationalPolyhedron_int_halfspacePolyhedron _ _).inter
      (isRationalPolyhedron_int_halfspacePolyhedron _ _))
end DifferenceRepresentation
/-! ### Specializations at `(1, 1)` and interior-window equivalences -/
section Specializations
variable {T : ℕ} {R : Type*}

/-- Specialization of `IsMinUpWindow` at `mUp = 1`: `v t ≤ u t` for all `t`. -/
theorem isMinUpWindow_one_iff [AddCommMonoid R] [LE R] {u v : Fin T → R} :
    IsMinUpWindow 1 u v ↔ ∀ t : Fin T, v t ≤ u t := by
  rw [isMinUpWindow_iff]; simp_rw [windowSum_one_len]

/-- Specialization of `IsMinDownWindow` at `mDown = 1`: `w t ≤ 1 - u t` for all `t`. -/
theorem isMinDownWindow_one_iff [AddCommMonoid R] [One R] [Sub R] [LE R] {u w : Fin T → R} :
    IsMinDownWindow 1 u w ↔ ∀ t : Fin T, w t ≤ 1 - u t := by
  rw [isMinDownWindow_iff]; simp_rw [windowSum_one_len]

/-- Characterization of `minUpDownPolytope T 1 1` via `v t ≤ u t` and `w t ≤ 1 - u t`. -/
theorem minUpDownPolytope_one_one {x : Fin T ⊕ Fin T ⊕ Fin T → ℝ} :
    x ∈ minUpDownPolytope T 1 1 ↔ IsStartShutConsistent (commitU x) (commitV x) (commitW x) ∧
      (∀ t : Fin T, commitV x t ≤ commitU x t) ∧
      (∀ t : Fin T, commitW x t ≤ 1 - commitU x t) ∧
      ∀ t : Fin T, 0 ≤ commitV x t ∧ 0 ≤ commitW x t := by
  rw [mem_minUpDownPolytope_iff, isMinUpWindow_one_iff, isMinDownWindow_one_iff]

/-- **Interior-window equivalence for minimum up-time:** when `mUp < T`,
`IsStartShutConsistent u v w`, and `0 ≤ w`, enforcing `windowSum mUp v t ≤ u t` on interior periods
`mUp ≤ t.val` already implies `IsMinUpWindow mUp u v` on all periods. -/
theorem isMinUpWindow_iff_interior [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
    {mUp : ℕ} (hmUp : mUp < T) {u v w : Fin T → R}
    (hcons : IsStartShutConsistent u v w) (hw : ∀ t : Fin T, 0 ≤ w t) :
    IsMinUpWindow mUp u v ↔ ∀ t : Fin T, mUp ≤ t.val → windowSum mUp v t ≤ u t := by
  rw [isMinUpWindow_iff]; refine ⟨fun h t _ ↦ h t, fun h t ↦ ?_⟩
  by_cases ht : mUp ≤ t.val; · exact h t ht
  have ht_lt : t.val < mUp := Nat.lt_of_not_le ht
  let F (a b : ℕ) := Finset.univ.filter fun s : Fin T ↦ a < s.val ∧ s.val ≤ b
  let t₁ : Fin T := ⟨mUp, hmUp⟩; have ht₁ := h t₁ le_rfl
  have hu_diff : u t₁ - u t = (∑ s ∈ F t.val mUp, v s) - ∑ s ∈ F t.val mUp, w s := by
    have hcongr : (∑ s ∈ F t.val mUp, (u s - u ⟨s.val - 1, lt_of_le_of_lt (Nat.sub_le _ _)
        s.isLt⟩)) = ∑ s ∈ F t.val mUp, (v s - w s) := Finset.sum_congr rfl fun s hs ↦ by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact step_of_isStartShutConsistent hcons s (lt_of_le_of_lt (Nat.zero_le _) hs.1)
    rw [← Finset.sum_sub_distrib, ← hcongr]; exact (sum_filter_sub_prev u ht_lt.le hmUp).symm
  have hpart := Finset.sum_filter_add_sum_filter_not (F 0 mUp) (fun s : Fin T ↦ s.val ≤ t.val) v
  rw [show (F 0 mUp).filter (fun s : Fin T ↦ s.val ≤ t.val) = F 0 t.val by
      ext s; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
    show (F 0 mUp).filter (fun s : Fin T ↦ ¬ s.val ≤ t.val) = F t.val mUp by
      ext s; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; omega] at hpart
  rw [show windowSum mUp v t₁ = ∑ s ∈ F 0 mUp, v s by
      simpa [t₁, F] using windowSum_eq_filter_of_zero mUp (fun h0 ↦ (hcons.1 h0).1) t₁,
    ← hpart] at ht₁
  have hsum1 := sub_le_sub_right ht₁ (∑ s ∈ F t.val mUp, w s)
  rw [add_sub_assoc, ← hu_diff] at hsum1
  have hsum := add_le_add_right
    (hsum1.trans (sub_le_self _ (Finset.sum_nonneg fun s _ ↦ hw s))) (u t - u t₁)
  rw [show windowSum mUp v t = ∑ s ∈ F 0 t.val, v s by
    simpa [Nat.sub_eq_zero_of_le ht_lt.le, F] using
      windowSum_eq_filter_of_zero mUp (fun h0 ↦ (hcons.1 h0).1) t]
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsum

/-- **Interior-window equivalence for minimum down-time:** when `mDown < T`,
`IsStartShutConsistent u v w`, and `0 ≤ v`, enforcing `windowSum mDown w t ≤ 1 - u t` on interior
periods `mDown ≤ t.val` already implies `IsMinDownWindow mDown u w` on all periods. -/
theorem isMinDownWindow_iff_interior [AddCommGroup R] [One R] [PartialOrder R]
    [IsOrderedAddMonoid R] {mDown : ℕ} (hmDown : mDown < T) {u v w : Fin T → R}
    (hcons : IsStartShutConsistent u v w) (hv : ∀ t : Fin T, 0 ≤ v t) :
    IsMinDownWindow mDown u w ↔ ∀ t : Fin T, mDown ≤ t.val → windowSum mDown w t ≤ 1 - u t := by
  have hcons' : IsStartShutConsistent (fun t ↦ 1 - u t) w v :=
    ⟨fun h0 ↦ ⟨(hcons.1 h0).2, (hcons.1 h0).1⟩, fun t ht ↦ by
      have hstep := hcons.2 t ht; calc (1 - u ⟨t.val + 1, ht⟩) - (1 - u t)
        _ = -(u ⟨t.val + 1, ht⟩ - u t) := by abel
        _ = w ⟨t.val + 1, ht⟩ - v ⟨t.val + 1, ht⟩ := by rw [hstep]; abel⟩
  simpa [isMinUpWindow_iff, isMinDownWindow_iff] using isMinUpWindow_iff_interior hmDown hcons' hv
end Specializations

/-! ### Non-vacuity and sharpness witnesses -/
section Witnesses
/-- Positive fractional decomposition witness for `T = 4, mUp = 2, mDown = 2`:
`xHalf = (1/2) • x₁ + (1/2) • 0` lies in `minUpDownPolytope 4 2 2` and `integerHull`, outside
`intPoints` and `Set.extremePoints ℝ (minUpDownPolytope 4 2 2)`. -/
private theorem exists_nontrivial_fractional_minUpDownPolytope_witness :
    ∃ xHalf x₁ x₀ : Fin 4 ⊕ Fin 4 ⊕ Fin 4 → ℝ,
      x₁ ∈ minUpDownPolytope 4 2 2 ∩ intPoints (Fin 4 ⊕ Fin 4 ⊕ Fin 4) ∧
      x₀ ∈ minUpDownPolytope 4 2 2 ∩ intPoints (Fin 4 ⊕ Fin 4 ⊕ Fin 4) ∧
      x₁ ≠ x₀ ∧ xHalf = (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₀ ∧
      xHalf ∈ minUpDownPolytope 4 2 2 ∧ xHalf ∈ integerHull (minUpDownPolytope 4 2 2) ∧
      xHalf ∉ intPoints (Fin 4 ⊕ Fin 4 ⊕ Fin 4) ∧
      xHalf ∉ Set.extremePoints ℝ (minUpDownPolytope 4 2 2) := by
  let u₁ : Fin 4 → ℝ := blockIndicator 1 3
  let x₁ : Fin 4 ⊕ Fin 4 ⊕ Fin 4 → ℝ := commitVec u₁ (startUpVec u₁) (shutDownVec u₁)
  let xHalf : Fin 4 ⊕ Fin 4 ⊕ Fin 4 → ℝ := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • 0
  have hx₁ : x₁ ∈ minUpDownPolytope 4 2 2 ∩ intPoints (Fin 4 ⊕ Fin 4 ⊕ Fin 4) :=
    (mem_minUpDownPolytope_inter_intPoints_iff_canonical (by decide) (by decide)).mpr
      ⟨blockIndicator_binary 1 3, rfl, rfl, blockIndicator_isMinUpWindow (T := 4) (R := ℝ)
          (a := 1) (b := 3) (mUp := 2) (Or.inr (Or.inr (Or.inl (by omega)))),
        blockIndicator_isMinDownWindow (T := 4) (R := ℝ) 1 3 2⟩
  have hx₀ : (0 : Fin 4 ⊕ Fin 4 ⊕ Fin 4 → ℝ) ∈
      minUpDownPolytope 4 2 2 ∩ intPoints (Fin 4 ⊕ Fin 4 ⊕ Fin 4) :=
    ⟨⟨isStartShutConsistent_const 0, isMinUpWindow_zero 2, isMinDownWindow_zero 2,
      fun _ ↦ ⟨le_rfl, le_rfl⟩⟩, zero_mem_intPoints⟩
  refine ⟨xHalf, x₁, 0, hx₁, hx₀, fun h ↦ by
      have h1 := congrFun h (Sum.inl ⟨1, by omega⟩); simp [x₁, u₁, blockIndicator_apply] at h1,
    rfl, convex_minUpDownPolytope 4 2 2 hx₁.1 hx₀.1 (by norm_num) (by norm_num) (by norm_num),
    by rw [integerHull_minUpDownPolytope_eq (by decide) (by decide)]
       exact convex_minUpDownPolytope 4 2 2 hx₁.1 hx₀.1 (by norm_num) (by norm_num) (by norm_num),
    fun hint ↦ ?_, fun hext ↦ ?_⟩
  · obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hint (Sum.inl ⟨1, by omega⟩)
    rw [show xHalf (Sum.inl ⟨1, by omega⟩) = 1 / 2 by simp [xHalf, x₁, u₁, blockIndicator_apply]]
      at hz
    have hz0 : 0 < z := by exact_mod_cast (by linarith : (0 : ℝ) < (z : ℝ))
    have hz1 : z < 1 := by exact_mod_cast (by linarith : (z : ℝ) < 1)
    omega
  · have h1 := congrFun (hext.2 hx₁.1 hx₀.1
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩) (Sum.inl ⟨1, by omega⟩)
    simp [xHalf, x₁, u₁, blockIndicator_apply] at h1

/-- Sharpness witness for `1 ≤ mUp`: when `mUp = 0, mDown = 1` (`T = 2`),
`u = (0, 0), v = (0, 1), w = (0, 1)` lies in `minUpDownPolytope 2 0 1 ∩ intPoints`, violating
`v 1 ≤ u 1` and `v 1 + w 1 ≤ 1`. -/
theorem exists_mem_minUpDownPolytope_zero_up_violating :
    ∃ x ∈ minUpDownPolytope 2 0 1 ∩ intPoints (Fin 2 ⊕ Fin 2 ⊕ Fin 2),
      commitV x ⟨1, by omega⟩ = 1 ∧ commitW x ⟨1, by omega⟩ = 1 ∧
      commitU x ⟨1, by omega⟩ = 0 ∧ ¬ commitV x ⟨1, by omega⟩ ≤ commitU x ⟨1, by omega⟩ ∧
      ¬ commitV x ⟨1, by omega⟩ + commitW x ⟨1, by omega⟩ ≤ 1 := by
  let t1 : Fin 2 := ⟨1, by omega⟩
  let x : Fin 2 ⊕ Fin 2 ⊕ Fin 2 → ℝ := commitVec 0 (Pi.single t1 1) (Pi.single t1 1)
  have hs : Pi.single t1 (1 : ℝ) ∈ intPoints (Fin 2) := mem_intPoints_iff.mpr fun t ↦ by
    fin_cases t <;> [exact ⟨0, by simp [t1]⟩; exact ⟨1, by simp [t1]⟩]
  refine ⟨x, ⟨⟨isStartShutConsistent_iff.mpr ⟨fun _ ↦ ⟨by simp [x, t1], by simp [x, t1]⟩,
      fun t ht ↦ by fin_cases t <;> dsimp at ht ⊢ <;> [simp [x, t1]; omega]⟩,
    fun t ↦ by simp [x, windowSum_zero_len], fun t ↦ by rw [windowSum_one_len]; fin_cases t <;>
      simp [x, t1], fun t ↦ by fin_cases t <;> simp [x, t1]⟩,
    mem_intPoints_iff_commit.mpr ⟨zero_mem_intPoints, hs, hs⟩⟩,
    by simp [x, t1], by simp [x, t1], by simp [x, t1], by simp [x, t1], by simp [x, t1]⟩

/-- Sharpness witness for unboundedness when `mUp = mDown = 0` (`T = 2`). -/
theorem not_isBounded_minUpDownPolytope_zero_zero :
    (∀ c : ℝ, 0 ≤ c →
      commitVec (0 : Fin 2 → ℝ) (Pi.single ⟨1, by omega⟩ c) (Pi.single ⟨1, by omega⟩ c) ∈
        minUpDownPolytope 2 0 0) ∧
      ¬ Bornology.IsBounded (minUpDownPolytope 2 0 0) := by
  have hray : ∀ c : ℝ, 0 ≤ c → commitVec (0 : Fin 2 → ℝ) (Pi.single ⟨1, by omega⟩ c)
      (Pi.single ⟨1, by omega⟩ c) ∈ minUpDownPolytope 2 0 0 := fun c hc ↦
    ⟨isStartShutConsistent_iff.mpr ⟨fun _ ↦ ⟨by simp, by simp⟩, fun t ht ↦ by
        fin_cases t <;> dsimp at ht ⊢ <;> [simp; omega]⟩,
      fun t ↦ by simp [windowSum_zero_len], fun t ↦ by simp [windowSum_zero_len],
      fun t ↦ by fin_cases t <;> simp [hc]⟩
  refine ⟨hray, fun hbdd ↦ ?_⟩; obtain ⟨C, hC⟩ := hbdd.exists_norm_le
  let c : ℝ := max 0 C + 1; have hc0 : 0 ≤ c := by positivity
  have hcoord := (norm_le_pi_norm (commitVec (0 : Fin 2 → ℝ) (Pi.single ⟨1, by omega⟩ c)
    (Pi.single ⟨1, by omega⟩ c)) (Sum.inr (Sum.inl ⟨1, by omega⟩))).trans (hC _ (hray c hc0))
  simp only [commitVec_inr_inl, Pi.single_eq_same, Real.norm_of_nonneg hc0] at hcoord
  linarith [le_max_right (0 : ℝ) C]
end Witnesses

end PaperLib.UnitCommitment
