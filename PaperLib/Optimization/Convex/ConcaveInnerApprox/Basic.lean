/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.SimplexLinearProgramming
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Nat.Bits

/-!
# Polyhedral Concave Inner Approximations and Enclosing Initial Hulls

This module develops finite-sample polyhedral concave inner approximations of functions over
`Fin n → ℝ`, together with their linear programming formulation, convex-hull domain
characterization, concavity underestimation, vertex exactness, refinement monotonicity, and
canonical enclosing initial hulls over boxes:

1. **Polyhedral inner approximation LP**: `PaperLib.Optimization.innerApproxFeasible` (weights in
   `Optimization.probSimplex τ` representing `x` as a convex combination of sample points
   `z : Fin τ → Fin n → ℝ`), identification with `Optimization.simplexLPEqIneqFeasible`,
   compactness, closedness, convexity, and `PaperLib.Optimization.concaveInnerApprox` via
   `Optimization.simplexLPEqIneqOptVal`.
2. **Structural properties**: convex-hull feasibility equivalence
   (`PaperLib.Optimization.innerApproxFeasible_nonempty_iff_mem_convexHull`), primal attainment
   (`PaperLib.Optimization.exists_isMaxOn_concaveInnerApprox`), concave underestimation
   (`PaperLib.Optimization.concaveInnerApprox_le_of_concaveOn`), vertex exactness
   (`PaperLib.Optimization.concaveInnerApprox_apply_vertex_eq`), subset and `Fin.snoc` refinement
   monotonicity (`PaperLib.Optimization.concaveInnerApprox_mono_of_subset`,
   `PaperLib.Optimization.concaveInnerApprox_le_snoc`), and concavity of the inner approximation
   itself (`PaperLib.Optimization.concaveOn_concaveInnerApprox`).
3. **Enclosing initial hulls and box-scaling transport**: the `2 ^ n`-vertex unit hypercube
   corner family `PaperLib.Optimization.unitBoxCorners`, the `(n + 1)`-vertex scaled simplex family
   `PaperLib.Optimization.unitBoxScaledSimplex`, unit-box containment theorems
   (`PaperLib.Optimization.mem_unitBox_subset_convexHull_corners`,
   `PaperLib.Optimization.mem_unitBox_subset_convexHull_scaledSimplex`), coordinatewise affine
   scaling `PaperLib.Optimization.boxScale` / `PaperLib.Optimization.boxScaleAffineMap`, and
   general box containment transport (`PaperLib.Optimization.box_subset_convexHull_image`,
   `PaperLib.Optimization.box_subset_convexHull_corners`).
4. **Nontrivial witnesses**: positive and negative feasibility witnesses on `Fin 2` and a strict
   inner-approximation gap witness on `Fin 1`.

## Main declarations

- `PaperLib.Optimization.innerApproxFeasible`, `PaperLib.Optimization.concaveInnerApprox`,
  `PaperLib.Optimization.innerApproxFeasible_eq_simplexLPEqIneqFeasible`,
  `PaperLib.Optimization.concaveInnerApprox_eq_sSup`,
  `PaperLib.Optimization.isCompact_innerApproxFeasible`,
  `PaperLib.Optimization.convex_innerApproxFeasible`.
- `PaperLib.Optimization.innerApproxFeasible_nonempty_iff_mem_convexHull`,
  `PaperLib.Optimization.exists_isMaxOn_concaveInnerApprox`,
  `PaperLib.Optimization.concaveInnerApprox_le_of_concaveOn`,
  `PaperLib.Optimization.concaveInnerApprox_apply_vertex_eq`,
  `PaperLib.Optimization.concaveInnerApprox_mono_of_subset`,
  `PaperLib.Optimization.concaveInnerApprox_le_snoc`,
  `PaperLib.Optimization.concaveOn_concaveInnerApprox`.
- `PaperLib.Optimization.unitBoxCorners`, `PaperLib.Optimization.unitBoxScaledSimplex`,
  `PaperLib.Optimization.mem_unitBox_subset_convexHull_corners`,
  `PaperLib.Optimization.mem_unitBox_subset_convexHull_scaledSimplex`,
  `PaperLib.Optimization.boxScale`, `PaperLib.Optimization.boxScaleAffineMap`,
  `PaperLib.Optimization.box_subset_convexHull_image`,
  `PaperLib.Optimization.box_subset_convexHull_corners`.
-/

public section

open Optimization Set
open scoped BigOperators

namespace PaperLib.Optimization

/-! ### 1. Polyhedral Inner Approximation Linear Program -/

/-- The feasible set of convex-combination weights `μ ∈ probSimplex τ` representing `x` as
`∑ j, μ j • z j` relative to the sample family `z : Fin τ → Fin n → ℝ`. -/
def innerApproxFeasible {τ n : ℕ} (z : Fin τ → Fin n → ℝ) (x : Fin n → ℝ) : Set (Fin τ → ℝ) :=
  {μ ∈ probSimplex τ | ∀ k : Fin n, ∑ j : Fin τ, μ j * z j k = x k}

/-- Definitional unfolding of `PaperLib.Optimization.innerApproxFeasible`. -/
theorem innerApproxFeasible_def {τ n : ℕ} (z : Fin τ → Fin n → ℝ) (x : Fin n → ℝ) :
    innerApproxFeasible z x =
      {μ ∈ probSimplex τ | ∀ k : Fin n, ∑ j : Fin τ, μ j * z j k = x k} := by rfl

/-- Membership characterization for `PaperLib.Optimization.innerApproxFeasible`. -/
@[grind =]
theorem mem_innerApproxFeasible_iff {τ n : ℕ} {z : Fin τ → Fin n → ℝ} {x : Fin n → ℝ}
    {μ : Fin τ → ℝ} :
    μ ∈ innerApproxFeasible z x ↔
      μ ∈ probSimplex τ ∧ ∀ k : Fin n, ∑ j : Fin τ, μ j * z j k = x k := Iff.rfl

/-- Every feasible weight vector of `innerApproxFeasible z x` belongs to `probSimplex τ`. -/
theorem innerApproxFeasible_subset_probSimplex {τ n : ℕ} (z : Fin τ → Fin n → ℝ)
    (x : Fin n → ℝ) : innerApproxFeasible z x ⊆ probSimplex τ :=
  fun _ hμ ↦ hμ.1

/-- Identification of `innerApproxFeasible z x` with the equality-and-inequality simplex LP
feasible set having no inequality constraints and equality matrix `fun k j ↦ z j k`. -/
theorem innerApproxFeasible_eq_simplexLPEqIneqFeasible {τ n : ℕ} (z : Fin τ → Fin n → ℝ)
    (x : Fin n → ℝ) :
    innerApproxFeasible z x =
      simplexLPEqIneqFeasible Fin.elim0 Fin.elim0 (fun k j ↦ z j k) x := by
  ext μ
  simp only [mem_innerApproxFeasible_iff, mem_simplexLPEqIneqFeasible_iff,
    IsEmpty.forall_iff, true_and]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  simp only [mul_comm]

/-- The feasible set `innerApproxFeasible z x` is compact. -/
theorem isCompact_innerApproxFeasible {τ n : ℕ} (z : Fin τ → Fin n → ℝ) (x : Fin n → ℝ) :
    IsCompact (innerApproxFeasible z x) := by
  rw [innerApproxFeasible_eq_simplexLPEqIneqFeasible]
  exact isCompact_simplexLPEqIneqFeasible _ _ _ _

/-- The feasible set `innerApproxFeasible z x` is closed. -/
theorem isClosed_innerApproxFeasible {τ n : ℕ} (z : Fin τ → Fin n → ℝ) (x : Fin n → ℝ) :
    IsClosed (innerApproxFeasible z x) :=
  (isCompact_innerApproxFeasible z x).isClosed

/-- The feasible set `innerApproxFeasible z x` is convex. -/
theorem convex_innerApproxFeasible {τ n : ℕ} (z : Fin τ → Fin n → ℝ) (x : Fin n → ℝ) :
    Convex ℝ (innerApproxFeasible z x) := by
  rw [innerApproxFeasible_eq_simplexLPEqIneqFeasible]
  exact convex_simplexLPEqIneqFeasible _ _ _ _

/-- The polyhedral concave inner approximation of `φ : (Fin n → ℝ) → ℝ` at `x` generated by
sample points `z : Fin τ → Fin n → ℝ`, defined as the simplex LP optimal value
`simplexLPEqIneqOptVal (fun j ↦ φ (z j)) Fin.elim0 Fin.elim0 (fun k j ↦ z j k) x`
(totalized to `sSup ∅ = 0` outside the convex hull of `Set.range z`). -/
noncomputable def concaveInnerApprox {τ n : ℕ} (z : Fin τ → Fin n → ℝ)
    (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  simplexLPEqIneqOptVal (fun j ↦ φ (z j)) Fin.elim0 Fin.elim0 (fun k j ↦ z j k) x

/-- Definitional unfolding of `PaperLib.Optimization.concaveInnerApprox`. -/
theorem concaveInnerApprox_def {τ n : ℕ} (z : Fin τ → Fin n → ℝ) (φ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    concaveInnerApprox z φ x =
      simplexLPEqIneqOptVal (fun j ↦ φ (z j)) Fin.elim0 Fin.elim0 (fun k j ↦ z j k) x := by rfl

/-- Supremum formula for `concaveInnerApprox z φ x` over `innerApproxFeasible z x`. -/
theorem concaveInnerApprox_eq_sSup {τ n : ℕ} (z : Fin τ → Fin n → ℝ) (φ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    concaveInnerApprox z φ x =
      sSup ((fun μ ↦ ∑ j : Fin τ, μ j * φ (z j)) '' innerApproxFeasible z x) := by
  rw [concaveInnerApprox_def, simplexLPEqIneqOptVal_def,
    innerApproxFeasible_eq_simplexLPEqIneqFeasible]

private lemma continuous_innerApproxObj {τ n : ℕ} (z : Fin τ → Fin n → ℝ)
    (φ : (Fin n → ℝ) → ℝ) :
    Continuous fun μ : Fin τ → ℝ ↦ ∑ j : Fin τ, μ j * φ (z j) :=
  continuous_finsetSum _ fun _ _ ↦ (continuous_apply _).mul continuous_const

/-- The image of the objective over `innerApproxFeasible z x` is bounded above. -/
theorem bddAbove_image_innerApproxFeasible {τ n : ℕ} (z : Fin τ → Fin n → ℝ)
    (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    BddAbove ((fun μ ↦ ∑ j : Fin τ, μ j * φ (z j)) '' innerApproxFeasible z x) :=
  ((isCompact_innerApproxFeasible z x).image (continuous_innerApproxObj z φ)).bddAbove

/-- Every feasible weight vector `μ ∈ innerApproxFeasible z x` gives a lower bound on
`concaveInnerApprox z φ x`. -/
theorem le_concaveInnerApprox_of_mem {τ n : ℕ} {z : Fin τ → Fin n → ℝ}
    {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {μ : Fin τ → ℝ} (hμ : μ ∈ innerApproxFeasible z x) :
    ∑ j : Fin τ, μ j * φ (z j) ≤ concaveInnerApprox z φ x := by
  rw [concaveInnerApprox_eq_sSup]
  exact le_csSup (bddAbove_image_innerApproxFeasible z φ x) ⟨μ, hμ, rfl⟩

/-! ### 2. Convex-Hull Domain, Attainment, Concavity, Vertex Exactness, and Monotonicity -/

private lemma sum_smul_eq_of_mem_innerApproxFeasible {τ n : ℕ} {z : Fin τ → Fin n → ℝ}
    {x : Fin n → ℝ} {μ : Fin τ → ℝ} (hμ : μ ∈ innerApproxFeasible z x) :
    ∑ j : Fin τ, μ j • z j = x := by
  ext k
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hμ.2 k

/-- **Convex-hull feasibility characterization**: `innerApproxFeasible z x` is nonempty if and
only if `x` lies in `convexHull ℝ (Set.range z)`. -/
theorem innerApproxFeasible_nonempty_iff_mem_convexHull {τ n : ℕ} (z : Fin τ → Fin n → ℝ)
    (x : Fin n → ℝ) : (innerApproxFeasible z x).Nonempty ↔ x ∈ convexHull ℝ (Set.range z) := by
  constructor
  · rintro ⟨μ, hμ⟩
    exact mem_convexHull_of_exists_fintype μ z hμ.1.1 hμ.1.2
      (fun j ↦ Set.mem_range_self j) (sum_smul_eq_of_mem_innerApproxFeasible hμ)
  · intro hx
    rw [convexHull_range_eq_exists_affineCombination] at hx
    rcases hx with ⟨s, w, hw₀, hw₁, haff⟩
    have hcomb : ∑ j ∈ s, w j • z j = x := by
      simpa only [Finset.affineCombination_eq_linear_combination s z w hw₁] using haff
    let μ : Fin τ → ℝ := fun j ↦ if j ∈ s then w j else 0
    refine ⟨μ, ⟨fun j ↦ ?_, ?_⟩, fun k ↦ ?_⟩
    · dsimp only [μ]
      split_ifs with hj
      · exact hw₀ j hj
      · exact le_rfl
    · simp only [μ, Finset.sum_ite_mem, Finset.univ_inter]
      exact hw₁
    · have hite : ∑ j : Fin τ, μ j * z j k = ∑ j ∈ s, w j * z j k := by
        simp only [μ, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hite]
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcomb k

/-- Outside `convexHull ℝ (Set.range z)`, the feasible set is empty so `concaveInnerApprox z φ x`
takes the default empty-supremum value `0`. -/
theorem concaveInnerApprox_eq_zero_of_notMem_convexHull {τ n : ℕ} (z : Fin τ → Fin n → ℝ)
    (φ : (Fin n → ℝ) → ℝ) {x : Fin n → ℝ} (hx : x ∉ convexHull ℝ (Set.range z)) :
    concaveInnerApprox z φ x = 0 := by
  have hempty : innerApproxFeasible z x = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp
      (mt (innerApproxFeasible_nonempty_iff_mem_convexHull z x).mp hx)
  rw [concaveInnerApprox_eq_sSup, hempty, Set.image_empty, Real.sSup_empty]

/-- **Primal attainment**: whenever `x ∈ convexHull ℝ (Set.range z)`, there exists a feasible
weight vector `μ ∈ innerApproxFeasible z x` maximizing the linear objective and attaining
`concaveInnerApprox z φ x`. -/
theorem exists_isMaxOn_concaveInnerApprox {τ n : ℕ} (z : Fin τ → Fin n → ℝ)
    (φ : (Fin n → ℝ) → ℝ) {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ (Set.range z)) :
    ∃ μ ∈ innerApproxFeasible z x,
      IsMaxOn (fun ν ↦ ∑ j : Fin τ, ν j * φ (z j)) (innerApproxFeasible z x) μ ∧
        ∑ j : Fin τ, μ j * φ (z j) = concaveInnerApprox z φ x := by
  have hne : (innerApproxFeasible z x).Nonempty :=
    (innerApproxFeasible_nonempty_iff_mem_convexHull z x).mpr hx
  obtain ⟨μ, hμ, hmax⟩ := (isCompact_innerApproxFeasible z x).exists_isMaxOn hne
    (continuous_innerApproxObj z φ).continuousOn
  refine ⟨μ, hμ, hmax, le_antisymm (le_concaveInnerApprox_of_mem hμ) ?_⟩
  rw [concaveInnerApprox_eq_sSup]
  exact csSup_le (hne.image _) (by rintro _ ⟨ν, hν, rfl⟩; exact hmax hν)

/-- **Concave underestimation**: if `φ` is concave on `convexHull ℝ (Set.range z)`, then
`concaveInnerApprox z φ x ≤ φ x` for all `x ∈ convexHull ℝ (Set.range z)`. -/
theorem concaveInnerApprox_le_of_concaveOn {τ n : ℕ} (z : Fin τ → Fin n → ℝ)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ConcaveOn ℝ (convexHull ℝ (Set.range z)) φ)
    {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ (Set.range z)) :
    concaveInnerApprox z φ x ≤ φ x := by
  have hne : (innerApproxFeasible z x).Nonempty :=
    (innerApproxFeasible_nonempty_iff_mem_convexHull z x).mpr hx
  rw [concaveInnerApprox_eq_sSup]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  have hjensen := hφ.le_map_sum (fun j _ ↦ hμ.1.1 j) hμ.1.2
    (fun j _ ↦ subset_convexHull ℝ (Set.range z) (Set.mem_range_self j))
  rw [sum_smul_eq_of_mem_innerApproxFeasible hμ] at hjensen
  simpa only [smul_eq_mul] using hjensen

/-- The `j₀`-th standard basis weight vector belongs to `innerApproxFeasible z (z j₀)`. -/
theorem single_mem_innerApproxFeasible {τ n : ℕ} (z : Fin τ → Fin n → ℝ) (j₀ : Fin τ) :
    Pi.single j₀ (1 : ℝ) ∈ innerApproxFeasible z (z j₀) := by
  refine ⟨single_mem_probSimplex j₀, fun k ↦ ?_⟩
  rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by simp [Pi.single_eq_of_ne hne]) (by simp)]
  simp

/-- Unconditional vertex lower bound: `φ (z j₀) ≤ concaveInnerApprox z φ (z j₀)` for any `φ`. -/
theorem le_concaveInnerApprox_apply_vertex {τ n : ℕ} (z : Fin τ → Fin n → ℝ)
    (φ : (Fin n → ℝ) → ℝ) (j₀ : Fin τ) :
    φ (z j₀) ≤ concaveInnerApprox z φ (z j₀) := by
  have hmem := single_mem_innerApproxFeasible z j₀
  have hval : ∑ j : Fin τ, (Pi.single j₀ (1 : ℝ) : Fin τ → ℝ) j * φ (z j) = φ (z j₀) := by
    rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by simp [Pi.single_eq_of_ne hne]) (by simp)]
    simp
  rw [← hval]
  exact le_concaveInnerApprox_of_mem hmem

/-- **Vertex exactness**: if `φ` is concave on `convexHull ℝ (Set.range z)`, then
`concaveInnerApprox z φ (z j₀) = φ (z j₀)` at every sample point `z j₀`. -/
theorem concaveInnerApprox_apply_vertex_eq {τ n : ℕ} (z : Fin τ → Fin n → ℝ)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ConcaveOn ℝ (convexHull ℝ (Set.range z)) φ) (j₀ : Fin τ) :
    concaveInnerApprox z φ (z j₀) = φ (z j₀) :=
  le_antisymm
    (concaveInnerApprox_le_of_concaveOn z hφ (subset_convexHull ℝ _ (Set.mem_range_self j₀)))
    (le_concaveInnerApprox_apply_vertex z φ j₀)

/-- **Subset refinement monotonicity**: enlarging the sample set (`Set.range z ⊆ Set.range z'`)
cannot decrease `concaveInnerApprox` at any `x ∈ convexHull ℝ (Set.range z)`. -/
theorem concaveInnerApprox_mono_of_subset {τ τ' n : ℕ} {z : Fin τ → Fin n → ℝ}
    {z' : Fin τ' → Fin n → ℝ} (hsub : Set.range z ⊆ Set.range z')
    (φ : (Fin n → ℝ) → ℝ) {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ (Set.range z)) :
    concaveInnerApprox z φ x ≤ concaveInnerApprox z' φ x := by
  classical
  have hne : (innerApproxFeasible z x).Nonempty :=
    (innerApproxFeasible_nonempty_iff_mem_convexHull z x).mpr hx
  have hg : ∀ j : Fin τ, ∃ j' : Fin τ', z' j' = z j := fun j ↦ hsub (Set.mem_range_self j)
  choose g hg_eq using hg
  rw [concaveInnerApprox_eq_sSup]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  let μ' : Fin τ' → ℝ := fun j' ↦ ∑ j : Fin τ, if g j = j' then μ j else 0
  have hpush : ∀ F : (Fin n → ℝ) → ℝ,
      ∑ j' : Fin τ', μ' j' * F (z' j') = ∑ j : Fin τ, μ j * F (z j) := fun F ↦ by
    calc ∑ j' : Fin τ', μ' j' * F (z' j')
        = ∑ j' : Fin τ', ∑ j : Fin τ, (if g j = j' then μ j else 0) * F (z' j') :=
          Finset.sum_congr rfl fun j' _ ↦ Finset.sum_mul _ _ _
      _ = ∑ j : Fin τ, ∑ j' : Fin τ', if g j = j' then μ j * F (z' j') else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ by
            split_ifs <;> simp
      _ = ∑ j : Fin τ, μ j * F (z' (g j)) := Finset.sum_congr rfl fun j _ ↦ by simp
      _ = ∑ j : Fin τ, μ j * F (z j) := Finset.sum_congr rfl fun j _ ↦ by rw [hg_eq j]
  have hμ'_mem : μ' ∈ innerApproxFeasible z' x := by
    refine ⟨⟨fun j' ↦ Finset.sum_nonneg fun j _ ↦ ?_, ?_⟩, fun k ↦ ?_⟩
    · split_ifs
      · exact hμ.1.1 j
      · exact le_rfl
    · calc ∑ j' : Fin τ', μ' j'
          = ∑ j : Fin τ, ∑ j' : Fin τ', if g j = j' then μ j else 0 := Finset.sum_comm
        _ = ∑ j : Fin τ, μ j := Finset.sum_congr rfl fun j _ ↦ by simp
        _ = 1 := hμ.1.2
    · rw [hpush (fun y ↦ y k)]
      exact hμ.2 k
  calc ∑ j : Fin τ, μ j * φ (z j)
      = ∑ j' : Fin τ', μ' j' * φ (z' j') := (hpush φ).symm
    _ ≤ concaveInnerApprox z' φ x := le_concaveInnerApprox_of_mem hμ'_mem

/-- **Single-point refinement monotonicity**: appending a new sample point `y` via `Fin.snoc`
never decreases `concaveInnerApprox` on `convexHull ℝ (Set.range z)`. -/
theorem concaveInnerApprox_le_snoc {τ n : ℕ} (z : Fin τ → Fin n → ℝ) (y : Fin n → ℝ)
    (φ : (Fin n → ℝ) → ℝ) {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ (Set.range z)) :
    concaveInnerApprox z φ x ≤ concaveInnerApprox (Fin.snoc z y) φ x := by
  refine concaveInnerApprox_mono_of_subset ?_ φ hx
  rintro _ ⟨j, rfl⟩
  exact ⟨j.castSucc, by simp⟩

/-- **Concavity of the inner approximation**: for any sample family `z` and any objective `φ`,
`concaveInnerApprox z φ` is concave on `convexHull ℝ (Set.range z)`. -/
theorem concaveOn_concaveInnerApprox {τ n : ℕ} (z : Fin τ → Fin n → ℝ) (φ : (Fin n → ℝ) → ℝ) :
    ConcaveOn ℝ (convexHull ℝ (Set.range z)) (concaveInnerApprox z φ) := by
  refine ⟨convex_convexHull ℝ (Set.range z), fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨μ₁, hμ₁, _, hval₁⟩ := exists_isMaxOn_concaveInnerApprox z φ hx₁
  obtain ⟨μ₂, hμ₂, _, hval₂⟩ := exists_isMaxOn_concaveInnerApprox z φ hx₂
  let μ : Fin τ → ℝ := a • μ₁ + b • μ₂
  have hμ_mem : μ ∈ innerApproxFeasible z (a • x₁ + b • x₂) := by
    refine ⟨convex_probSimplex τ hμ₁.1 hμ₂.1 ha hb hab, fun k ↦ ?_⟩
    calc ∑ j : Fin τ, (a • μ₁ + b • μ₂) j * z j k
        = a * (∑ j : Fin τ, μ₁ j * z j k) + b * (∑ j : Fin τ, μ₂ j * z j k) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
            mul_assoc, ← Finset.mul_sum]
      _ = a * x₁ k + b * x₂ k := by rw [hμ₁.2 k, hμ₂.2 k]
      _ = (a • x₁ + b • x₂) k := by simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hobj : ∑ j : Fin τ, μ j * φ (z j) =
      a * concaveInnerApprox z φ x₁ + b * concaveInnerApprox z φ x₂ := by
    calc ∑ j : Fin τ, (a • μ₁ + b • μ₂) j * φ (z j)
        = a * (∑ j : Fin τ, μ₁ j * φ (z j)) + b * (∑ j : Fin τ, μ₂ j * φ (z j)) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
            mul_assoc, ← Finset.mul_sum]
      _ = a * concaveInnerApprox z φ x₁ + b * concaveInnerApprox z φ x₂ := by rw [hval₁, hval₂]
  simpa only [smul_eq_mul, ← hobj] using le_concaveInnerApprox_of_mem hμ_mem

/-! ### 3. Enclosing Initial Hulls and Affine Box-Scaling Transport -/

/-- The `2 ^ n` corner vertices of the unit hypercube `[0, 1]^n`, where coordinate `k` of corner
`j : Fin (2 ^ n)` is `1` if `Nat.testBit j.1 k.1` is true and `0` otherwise. -/
def unitBoxCorners (n : ℕ) (j : Fin (2 ^ n)) (k : Fin n) : ℝ :=
  if Nat.testBit j.1 k.1 then 1 else 0

/-- Definitional unfolding of `PaperLib.Optimization.unitBoxCorners`. -/
theorem unitBoxCorners_def (n : ℕ) :
    unitBoxCorners n = fun j k ↦ if Nat.testBit j.1 k.1 then 1 else 0 := by rfl

/-- Coordinatewise evaluation of `PaperLib.Optimization.unitBoxCorners`. -/
@[simp, grind =]
theorem unitBoxCorners_apply (n : ℕ) (j : Fin (2 ^ n)) (k : Fin n) :
    unitBoxCorners n j k = if Nat.testBit j.1 k.1 then 1 else 0 := by rfl

private lemma exists_fin_testBit_eq :
    ∀ (n : ℕ) (b : Fin n → Bool), ∃ j : Fin (2 ^ n), ∀ k : Fin n, Nat.testBit j.1 k.1 = b k
  | 0, _ => ⟨⟨0, Nat.one_pos⟩, fun k ↦ Fin.elim0 k⟩
  | n + 1, b => by
    obtain ⟨j₀, hj₀⟩ := exists_fin_testBit_eq n (fun k ↦ b k.succ)
    have hlt : Nat.bit (b 0) j₀.1 < 2 ^ (n + 1) := by
      have hval : Nat.bit (b 0) j₀.1 = (b 0).toNat + 2 * j₀.1 := by
        rw [Nat.bit_val, Nat.add_comm]
      have hto : (b 0).toNat ≤ 1 := by cases b 0 <;> decide
      have hj₀_lt : j₀.1 < 2 ^ n := j₀.isLt
      rw [Nat.pow_succ']
      omega
    refine ⟨⟨Nat.bit (b 0) j₀.1, hlt⟩, fun k ↦ Fin.cases ?_ (fun k' ↦ ?_) k⟩
    · change (Nat.bit (b 0) j₀.1).bodd = b 0
      exact Nat.bodd_bit (b 0) j₀.1
    · rw [Fin.val_succ, Nat.testBit_bit_succ]
      exact hj₀ k'

/-- The range of `unitBoxCorners n` equals the Cartesian product `{0, 1}^n`. -/
theorem range_unitBoxCorners (n : ℕ) :
    Set.range (unitBoxCorners n) = Set.univ.pi (fun _ : Fin n ↦ {(0 : ℝ), 1}) := by
  ext y
  constructor
  · rintro ⟨j, rfl⟩ k _
    by_cases hbit : Nat.testBit j.1 k.1 <;> simp [hbit]
  · intro hy
    let b : Fin n → Bool := fun k ↦ decide (y k = 1)
    obtain ⟨j, hj⟩ := exists_fin_testBit_eq n b
    refine ⟨j, funext fun k ↦ ?_⟩
    have hmem : y k = 0 ∨ y k = 1 := by simpa using hy k (Set.mem_univ k)
    rw [unitBoxCorners_apply, hj k]
    rcases hmem with h0 | h1
    · have hne : (0 : ℝ) ≠ 1 := zero_ne_one
      simp [b, h0, hne]
    · simp [b, h1]

/-- Exact convex-hull characterization of `unitBoxCorners n`: its convex hull is `[0, 1]^n`. -/
theorem convexHull_range_unitBoxCorners (n : ℕ) :
    convexHull ℝ (Set.range (unitBoxCorners n)) = {y : Fin n → ℝ | ∀ k, 0 ≤ y k ∧ y k ≤ 1} := by
  have hpi : Set.univ.pi (fun _ : Fin n ↦ convexHull ℝ {(0 : ℝ), 1}) =
      {y : Fin n → ℝ | ∀ k, 0 ≤ y k ∧ y k ≤ 1} := by
    ext y
    simp [convexHull_pair, Pi.le_def, forall_and]
  rw [range_unitBoxCorners n, convexHull_pi, hpi]

/-- Every point of the unit hypercube `[0, 1]^n` lies in
`convexHull ℝ (Set.range (unitBoxCorners n))`. -/
theorem mem_unitBox_subset_convexHull_corners (n : ℕ) :
    {y : Fin n → ℝ | ∀ k, 0 ≤ y k ∧ y k ≤ 1} ⊆ convexHull ℝ (Set.range (unitBoxCorners n)) := by
  rw [convexHull_range_unitBoxCorners n]

/-- The `(n + 1)` vertices of the scaled standard simplex enclosing `[0, 1]^n`: `0` at index `0`,
and `Pi.single k (n : ℝ)` at index `k.succ`. -/
def unitBoxScaledSimplex (n : ℕ) : Fin (n + 1) → Fin n → ℝ :=
  Fin.cases 0 (fun k ↦ Pi.single k (n : ℝ))

/-- Definitional unfolding of `PaperLib.Optimization.unitBoxScaledSimplex`. -/
theorem unitBoxScaledSimplex_def (n : ℕ) :
    unitBoxScaledSimplex n = Fin.cases 0 (fun k ↦ Pi.single k (n : ℝ)) := by rfl

/-- The zeroth vertex of `unitBoxScaledSimplex n` is the origin `0`. -/
@[simp, grind =]
theorem unitBoxScaledSimplex_zero (n : ℕ) : unitBoxScaledSimplex n 0 = 0 := by rfl

/-- For `k : Fin n`, vertex `k.succ` of `unitBoxScaledSimplex n` is `Pi.single k (n : ℝ)`. -/
@[simp, grind =]
theorem unitBoxScaledSimplex_succ (n : ℕ) (k : Fin n) :
    unitBoxScaledSimplex n k.succ = Pi.single k (n : ℝ) := by rfl

/-- Every point of the unit hypercube `[0, 1]^n` lies in
`convexHull ℝ (Set.range (unitBoxScaledSimplex n))` (valid for all `n : ℕ`, including `n = 0` where
`Fin 0 → ℝ` is a singleton). -/
theorem mem_unitBox_subset_convexHull_scaledSimplex (n : ℕ) :
    {y : Fin n → ℝ | ∀ k, 0 ≤ y k ∧ y k ≤ 1} ⊆
      convexHull ℝ (Set.range (unitBoxScaledSimplex n)) := by
  intro y hy
  by_cases hn : n = 0
  · subst hn
    have hy0 : y = unitBoxScaledSimplex 0 0 := Subsingleton.elim _ _
    rw [hy0]
    exact subset_convexHull ℝ _ (Set.mem_range_self 0)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    let μ : Fin (n + 1) → ℝ := Fin.cases (1 - ∑ k : Fin n, y k / n) (fun k ↦ y k / n)
    refine mem_convexHull_of_exists_fintype μ (unitBoxScaledSimplex n) ?_ ?_
      (fun j ↦ Set.mem_range_self j) ?_
    · intro j
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · change 0 ≤ 1 - ∑ k : Fin n, y k / n
        have hsum_le : ∑ k : Fin n, y k / n ≤ 1 := by
          calc ∑ k : Fin n, y k / n
              ≤ ∑ _ : Fin n, (1 : ℝ) / n :=
                Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right (hy k).2 hn_pos.le
            _ = (n : ℝ) * (1 / (n : ℝ)) := by simp [nsmul_eq_mul]
            _ = 1 := mul_one_div_cancel hn_ne
        linarith
      · exact div_nonneg (hy k).1 hn_pos.le
    · rw [Fin.sum_univ_succ]
      change (1 - ∑ k : Fin n, y k / n) + ∑ k : Fin n, y k / n = 1
      ring
    · ext i
      rw [Finset.sum_apply, Fin.sum_univ_succ]
      simp only [μ, Fin.cases_zero, Fin.cases_succ, unitBoxScaledSimplex_zero,
        unitBoxScaledSimplex_succ, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, zero_add]
      have hsingle : ∀ k : Fin n, (y k / n) * (Pi.single k (n : ℝ) : Fin n → ℝ) i =
          if k = i then y k else 0 := fun k ↦ by
        by_cases hki : k = i
        · subst hki
          simp [div_mul_cancel₀ _ hn_ne]
        · simp [hki]
      simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Coordinatewise affine box scaling `y ↦ (k ↦ y k * (xu k - xl k) + xl k)` mapping `[0, 1]^n`
onto `∏ k, [xl k, xu k]`. -/
def boxScale {n : ℕ} (xl xu : Fin n → ℝ) (y : Fin n → ℝ) (k : Fin n) : ℝ :=
  y k * (xu k - xl k) + xl k

/-- Definitional unfolding of `PaperLib.Optimization.boxScale`. -/
theorem boxScale_def {n : ℕ} (xl xu : Fin n → ℝ) :
    boxScale xl xu = fun y k ↦ y k * (xu k - xl k) + xl k := by rfl

/-- Coordinatewise evaluation of `PaperLib.Optimization.boxScale`. -/
@[simp, grind =]
theorem boxScale_apply {n : ℕ} (xl xu y : Fin n → ℝ) (k : Fin n) :
    boxScale xl xu y k = y k * (xu k - xl k) + xl k := by rfl

/-- The coordinatewise box scaling `PaperLib.Optimization.boxScale xl xu` bundled as an
`AffineMap`. -/
def boxScaleAffineMap {n : ℕ} (xl xu : Fin n → ℝ) : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) where
  toFun := boxScale xl xu
  linear :=
    { toFun := fun y k ↦ y k * (xu k - xl k)
      map_add' := fun u v ↦ funext fun k ↦ by simp [add_mul]
      map_smul' := fun r u ↦ funext fun k ↦ by simp [mul_assoc] }
  map_vadd' p v := funext fun k ↦ by
    simp [boxScale, vadd_eq_add, add_mul, add_assoc, add_comm]

/-- Evaluation of `PaperLib.Optimization.boxScaleAffineMap`. -/
@[simp, grind =]
theorem boxScaleAffineMap_apply {n : ℕ} (xl xu y : Fin n → ℝ) :
    boxScaleAffineMap xl xu y = boxScale xl xu y := by rfl

/-- Affine-map commutation between `boxScale` and `convexHull`. -/
theorem convexHull_range_boxScale {τ n : ℕ} (xl xu : Fin n → ℝ) (z : Fin τ → Fin n → ℝ) :
    convexHull ℝ (Set.range (fun j ↦ boxScale xl xu (z j))) =
      boxScale xl xu '' convexHull ℝ (Set.range z) := by
  have himg : Set.range (fun j ↦ boxScale xl xu (z j)) =
      (boxScaleAffineMap xl xu) '' Set.range z := by
    ext x
    simp [Set.mem_range, boxScaleAffineMap_apply]
  rw [himg, ← AffineMap.image_convexHull (boxScaleAffineMap xl xu) (Set.range z)]
  rfl

/-- General affine box-scaling transport: if `convexHull ℝ (Set.range z)` encloses `[0, 1]^n` and
`∀ k, xl k ≤ xu k`, then `convexHull ℝ (Set.range (fun j ↦ boxScale xl xu (z j)))` encloses the box
`∏ k, [xl k, xu k]`. -/
theorem box_subset_convexHull_of_unitBox_subset {τ n : ℕ} {z : Fin τ → Fin n → ℝ}
    (hsub : {y : Fin n → ℝ | ∀ k, 0 ≤ y k ∧ y k ≤ 1} ⊆ convexHull ℝ (Set.range z))
    {xl xu : Fin n → ℝ} (hl : ∀ k, xl k ≤ xu k) :
    {x : Fin n → ℝ | ∀ k, xl k ≤ x k ∧ x k ≤ xu k} ⊆
      convexHull ℝ (Set.range (fun j ↦ boxScale xl xu (z j))) := by
  intro x hx
  rw [convexHull_range_boxScale]
  let y : Fin n → ℝ := fun k ↦ if xl k = xu k then 0 else (x k - xl k) / (xu k - xl k)
  have hy_mem : y ∈ {w : Fin n → ℝ | ∀ k, 0 ≤ w k ∧ w k ≤ 1} := fun k ↦ by
    dsimp only [y]
    split_ifs with heq
    · exact ⟨le_rfl, zero_le_one⟩
    · have hpos : 0 < xu k - xl k := sub_pos.mpr (lt_of_le_of_ne (hl k) heq)
      exact ⟨div_nonneg (sub_nonneg.mpr (hx k).1) hpos.le,
        (div_le_one hpos).mpr (sub_le_sub_right (hx k).2 (xl k))⟩
  refine ⟨y, hsub hy_mem, funext fun k ↦ ?_⟩
  dsimp only [boxScale, y]
  split_ifs with heq
  · have hxk : x k = xl k := le_antisymm ((hx k).2.trans heq.symm.le) (hx k).1
    simp [hxk]
  · have hne : xu k - xl k ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    rw [div_mul_cancel₀ _ hne]
    ring

/-- Whenever `∀ k, xl k ≤ xu k`, the scaled simplex vertices mapped by `boxScale xl xu` have
convex hull enclosing `{x | ∀ k, xl k ≤ x k ∧ x k ≤ xu k}`. -/
theorem box_subset_convexHull_image {n : ℕ} {xl xu : Fin n → ℝ} (hl : ∀ k, xl k ≤ xu k) :
    {x : Fin n → ℝ | ∀ k, xl k ≤ x k ∧ x k ≤ xu k} ⊆
      convexHull ℝ (Set.range (fun j ↦ boxScale xl xu (unitBoxScaledSimplex n j))) :=
  box_subset_convexHull_of_unitBox_subset (mem_unitBox_subset_convexHull_scaledSimplex n) hl

/-- Whenever `∀ k, xl k ≤ xu k`, the unit-box corners mapped by `boxScale xl xu` have convex hull
enclosing `{x | ∀ k, xl k ≤ x k ∧ x k ≤ xu k}`. -/
theorem box_subset_convexHull_corners {n : ℕ} {xl xu : Fin n → ℝ} (hl : ∀ k, xl k ≤ xu k) :
    {x : Fin n → ℝ | ∀ k, xl k ≤ x k ∧ x k ≤ xu k} ⊆
      convexHull ℝ (Set.range (fun j ↦ boxScale xl xu (unitBoxCorners n j))) :=
  box_subset_convexHull_of_unitBox_subset (mem_unitBox_subset_convexHull_corners n) hl

/-! ### 4. Nontrivial Witnesses -/

/-- Positive feasibility witness on `Fin 2`: the center `(1/2, 1/2)` lies in the unit box and
therefore has nonempty `innerApproxFeasible (unitBoxCorners 2)`. -/
theorem exists_mem_innerApproxFeasible_fin_two :
    ∃ μ : Fin (2 ^ 2) → ℝ, μ ∈ innerApproxFeasible (unitBoxCorners 2) (fun _ ↦ (1 / 2 : ℝ)) :=
  (innerApproxFeasible_nonempty_iff_mem_convexHull (unitBoxCorners 2) _).mpr
    (mem_unitBox_subset_convexHull_corners 2 fun _ ↦ by constructor <;> norm_num)

/-- Negative feasibility witness on `Fin 2`: `![2, 0]` lies outside `[0, 1]^2`, so its feasible
set `innerApproxFeasible (unitBoxCorners 2) ![2, 0]` is empty. -/
theorem exists_not_mem_innerApproxFeasible_fin_two :
    innerApproxFeasible (unitBoxCorners 2) ![2, 0] = ∅ := by
  refine Set.not_nonempty_iff_eq_empty.mp fun hne ↦ ?_
  have hmem := (innerApproxFeasible_nonempty_iff_mem_convexHull _ _).mp hne
  rw [convexHull_range_unitBoxCorners 2] at hmem
  have hle := (hmem 0).2
  norm_num at hle

/-- Strict enclosure witness on `Fin 2`: `![3/2, 0]` lies in
`convexHull ℝ (Set.range (unitBoxScaledSimplex 2))` (hence `innerApproxFeasible` is nonempty), yet
falls outside `convexHull ℝ (Set.range (unitBoxCorners 2)) = [0, 1]^2`. -/
theorem exists_mem_scaledSimplex_not_mem_unitBox_fin_two :
    ![(3 / 2 : ℝ), 0] ∈ convexHull ℝ (Set.range (unitBoxScaledSimplex 2)) ∧
      ![(3 / 2 : ℝ), 0] ∉ convexHull ℝ (Set.range (unitBoxCorners 2)) := by
  refine ⟨(innerApproxFeasible_nonempty_iff_mem_convexHull _ _).mp ?_, ?_⟩
  · refine ⟨![1 / 4, 3 / 4, 0], ⟨fun j ↦ ?_, ?_⟩, fun k ↦ ?_⟩
    · fin_cases j <;> norm_num
    · rw [Fin.sum_univ_three]; norm_num
    · have h0 : unitBoxScaledSimplex 2 0 = 0 := unitBoxScaledSimplex_zero 2
      have h1 : unitBoxScaledSimplex 2 1 = Pi.single 0 2 := unitBoxScaledSimplex_succ 2 0
      have h2 : unitBoxScaledSimplex 2 2 = Pi.single 1 2 := unitBoxScaledSimplex_succ 2 1
      fin_cases k <;>
        simp [Fin.sum_univ_three, h0, h1, h2]; norm_num
  · rw [convexHull_range_unitBoxCorners 2]
    intro h
    have hle := (h 0).2
    norm_num at hle

/-- Strict inner-approximation gap witness on `Fin 1`: for the sample grid `z = ![0, 1, 2]` and
strictly concave function `φ y = -(y 0)^2`, at `x = ![1/2]` we have
`concaveInnerApprox z φ x = -1 / 2 < -1 / 4 = φ x`. -/
private theorem concaveInnerApprox_strict_gap_fin_one_witness :
    let z : Fin 3 → Fin 1 → ℝ := fun j _ ↦ (j : ℝ)
    let φ : (Fin 1 → ℝ) → ℝ := fun y ↦ -(y 0) ^ 2
    let x : Fin 1 → ℝ := fun _ ↦ 1 / 2
    concaveInnerApprox z φ x = -(1 / 2 : ℝ) ∧ concaveInnerApprox z φ x < φ x := by
  intro z φ x
  have hval : concaveInnerApprox z φ x = -(1 / 2 : ℝ) := by
    have hfeas : (innerApproxFeasible z x).Nonempty := by
      refine ⟨![1 / 2, 1 / 2, 0], ⟨fun j ↦ ?_, ?_⟩, fun k ↦ ?_⟩
      · fin_cases j <;> norm_num
      · rw [Fin.sum_univ_three]; norm_num
      · fin_cases k; simp [z, x, Fin.sum_univ_three]
    have hmem0 : ![1 / 2, 1 / 2, (0 : ℝ)] ∈ innerApproxFeasible z x := by
      refine ⟨⟨fun j ↦ ?_, ?_⟩, fun k ↦ ?_⟩
      · fin_cases j <;> norm_num
      · rw [Fin.sum_univ_three]; norm_num
      · fin_cases k; simp [z, x, Fin.sum_univ_three]
    refine le_antisymm ?_ ?_
    · rw [concaveInnerApprox_eq_sSup]
      refine csSup_le (hfeas.image _) ?_
      rintro _ ⟨μ, hμ, rfl⟩
      have hsum1 : μ 0 + μ 1 + μ 2 = 1 := by
        simpa [Fin.sum_univ_three, add_assoc] using hμ.1.2
      have hx0 : μ 0 * 0 + μ 1 * 1 + μ 2 * 2 = 1 / 2 := by
        simpa [z, x, Fin.sum_univ_three, add_assoc] using hμ.2 0
      have hnn2 : 0 ≤ μ 2 := hμ.1.1 2
      simp only [φ, z, Fin.sum_univ_three]
      norm_num
      linarith
    · calc -(1 / 2 : ℝ) = ∑ j : Fin 3, ![1 / 2, 1 / 2, (0 : ℝ)] j * φ (z j) := by
            simp [φ, z, Fin.sum_univ_three]
        _ ≤ concaveInnerApprox z φ x := le_concaveInnerApprox_of_mem hmem0
  refine ⟨hval, ?_⟩
  rw [hval]
  simp only [φ, x]
  norm_num

end PaperLib.Optimization
