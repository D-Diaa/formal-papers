module

public import PaperLib.Optimization.Combinatorial.Greedy
public import PaperLib.Optimization.Combinatorial.PseudoBoolean.Submodular
public import PaperLib.Optimization.GameTheory.Bargaining
public import PaperLib.Optimization.IntegerProgramming.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Convex Cooperative Games, Core Polyhedrality, and Greedy Linear Optimization

This module develops the theory of convex (supermodular) transferable-utility cooperative games on
finite player types `ι`, duality with polymatroid base polyhedra, polyhedral geometry of the
core, Shapley's nonemptiness and extreme-point theorems, and Edmonds–Shapley greedy linear
optimization over the core:

- **Increasing marginal returns**: equivalence between
  `PaperLib.Optimization.PseudoBoolean.IsSupermodular` on `Finset ι` and inclusion-monotone
  marginal returns (`isSupermodular_finset_iff_marginalReturn_monotone`,
  `PaperLib.Optimization.PseudoBoolean.IsSupermodular.marginalReturn_le_of_subset`).
- **Base polyhedron duality and core polyhedrality**: negation duality identifying `InCore v a`
  with `(-a) ∈ basePolyhedron (-v)` (`inCore_iff_neg_mem_basePolyhedron`), negation equivariance
  of greedy vectors (`neg_greedyVec_neg`), and explicit finite matrix half-space representation
  (`coreConstraintMatrix`, `coreConstraintRhs`, `setOf_inCore_eq_halfspacePolyhedron`,
  `isClosed_setOf_inCore`, `isConvexPolyhedron_setOf_inCore`).
- **Shapley's core theorems and Edmonds' greedy optimization**: core membership and vertex
  property of every marginal worth vector `greedyVec v σ` (`greedyVec_mem_inCore`,
  `greedyVec_mem_extremePoints_setOf_inCore`), unconditional core nonemptiness
  (`exists_inCore_of_isSupermodular`), greedy linear minimization along nonincreasing cost orders
  (`edmonds_greedy_min_inCore`), greedy linear maximization along nondecreasing cost orders
  (`edmonds_greedy_max_inCore`), and simultaneous attainment (`exists_inCore_min_and_max`).
- **Explicit three-player benchmarks and separation witnesses**: general unanimity games
  (`unanimityGame`) and `unanimityGameFin3` with concrete greedy min/max core computations for
  `c = ![1, 4, 2]`, non-supermodularity and core emptiness of `majorityCoalitionGame`, the
  converse-sharpness witness `vetoPairGameFin3` (non-supermodular with nonempty core), and
  `[Nontrivial]` separation theorems.

## Main declarations

- `GameTheory.isSupermodular_finset_iff_marginalReturn_monotone`,
  `PaperLib.Optimization.PseudoBoolean.IsSupermodular.marginalReturn_le_of_subset`: increasing
  marginal returns characterization of supermodular set functions.
- `GameTheory.inCore_iff_neg_mem_basePolyhedron`, `GameTheory.neg_greedyVec_neg`,
  `GameTheory.coreConstraintMatrix`, `GameTheory.coreConstraintRhs`,
  `GameTheory.setOf_inCore_eq_halfspacePolyhedron`, `GameTheory.isClosed_setOf_inCore`,
  `GameTheory.isConvexPolyhedron_setOf_inCore`: base polyhedron duality and polyhedral geometry of
  the cooperative core.
- `GameTheory.greedyVec_mem_inCore`, `GameTheory.greedyVec_mem_extremePoints_setOf_inCore`,
  `GameTheory.exists_inCore_of_isSupermodular`, `GameTheory.edmonds_greedy_min_inCore`,
  `GameTheory.edmonds_greedy_max_inCore`, `GameTheory.exists_inCore_min_and_max`: Shapley's
  nonemptiness and extreme-point theorems and Edmonds–Shapley linear optimization over the core.
- `GameTheory.unanimityGame`, `GameTheory.unanimityGameFin3`, `GameTheory.vetoPairGameFin3`,
  `GameTheory.not_isSupermodular_majorityCoalitionGame`,
  `GameTheory.exists_nontrivial_isSupermodular_inCore`,
  `GameTheory.exists_nontrivial_monotone_not_isSupermodular_empty_inCore`,
  `GameTheory.exists_nontrivial_not_isSupermodular_nonempty_inCore`: positive, negative, and
  converse-sharpness witnesses.
-/

@[expose] public section

open scoped BigOperators

namespace PaperLib.Optimization.PseudoBoolean

/-- **Increasing marginal returns**: for a supermodular set function `v : Finset ι → K`,
`S ⊆ T` and `e ∉ T` imply `marginalReturn v e S ≤ marginalReturn v e T`. -/
theorem IsSupermodular.marginalReturn_le_of_subset
    {ι K : Type*} [DecidableEq ι] [AddCommGroup K] [Preorder K] [IsOrderedAddMonoid K]
    {v : Finset ι → K} (hv : IsSupermodular v)
    {S T : Finset ι} (hST : S ⊆ T) {e : ι} (he : e ∉ T) :
    marginalReturn v e S ≤ marginalReturn v e T := by
  have hsup := hv.apply (insert e S) T
  rw [Finset.insert_union, Finset.union_eq_right.mpr hST, Finset.insert_inter_of_notMem he,
    Finset.inter_eq_left.mpr hST] at hsup
  calc
    marginalReturn v e S = (v (insert e S) + v T) - (v T + v S) := by
      rw [marginalReturn_def]; abel
    _ ≤ (v (insert e T) + v S) - (v T + v S) := sub_le_sub_right hsup _
    _ = marginalReturn v e T := by rw [marginalReturn_def]; abel

end PaperLib.Optimization.PseudoBoolean

namespace GameTheory

/-! ### 1. Supermodularity and increasing marginal returns -/

section SupermodularMarginalReturns

/-- **Increasing marginal returns characterization**: over a partially ordered abelian group, a set
function `v : Finset ι → K` is supermodular if and only if `marginalReturn v e S ≤
marginalReturn v e T` whenever `S ⊆ T` and `e ∉ T`. -/
theorem isSupermodular_finset_iff_marginalReturn_monotone {ι K : Type*} [DecidableEq ι]
    [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K] {v : Finset ι → K} :
    PaperLib.Optimization.PseudoBoolean.IsSupermodular v ↔
      ∀ ⦃S T : Finset ι⦄, S ⊆ T → ∀ ⦃e : ι⦄, e ∉ T →
        marginalReturn v e S ≤ marginalReturn v e T := by
  have hneg : v = -(-v) := (neg_neg v).symm
  conv_lhs => rw [hneg, PaperLib.Optimization.PseudoBoolean.isSupermodular_neg_iff]
  rw [isSubmodular_iff_marginalReturn_antitone]
  refine forall_congr' fun S ↦ forall_congr' fun T ↦ imp_congr_right fun _ ↦
    forall_congr' fun e ↦ imp_congr_right fun _ ↦ ?_
  change marginalReturn (fun U ↦ -v U) e T ≤ marginalReturn (fun U ↦ -v U) e S ↔ _
  rw [marginalReturn_neg, marginalReturn_neg, neg_le_neg_iff]

end SupermodularMarginalReturns

/-! ### 2. Base polyhedron duality and polyhedrality of the core -/

section BasePolyhedronDuality

/-- Duality between the cooperative core of `v` and the polymatroid base polyhedron of `-v`:
`InCore v a ↔ (-a) ∈ basePolyhedron (-v)`. -/
theorem inCore_iff_neg_mem_basePolyhedron {ι : Type*} [Fintype ι]
    {v : Finset ι → ℝ} {a : ι → ℝ} :
    InCore v a ↔ (-a) ∈ basePolyhedron (-v) := by
  rw [inCore_iff, mem_basePolyhedron_iff, mem_extendedPolymatroid_iff, and_comm]
  refine and_congr ?_ ?_
  · refine forall_congr' fun C ↦ ?_
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_le_neg_iff]
  · simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_inj]

/-- Pointwise negation of a set function negates its greedy vector over any ordered abelian
group. -/
theorem greedyVec_neg {ι K : Type*} [DecidableEq ι] [AddCommGroup K] {n : ℕ}
    (v : Finset ι → K) (σ : Fin n ≃ ι) :
    greedyVec (-v) σ = -greedyVec v σ := by
  ext e
  rw [Pi.neg_apply, greedyVec_apply, greedyVec_apply]
  change marginalReturn (fun S ↦ -v S) e _ = _
  rw [marginalReturn_neg]

/-- Double negation on greedy vectors: `-greedyVec (-v) σ = greedyVec v σ`. -/
theorem neg_greedyVec_neg {ι : Type*} [DecidableEq ι] {n : ℕ}
    (v : Finset ι → ℝ) (σ : Fin n ≃ ι) :
    -greedyVec (-v) σ = greedyVec v σ := by
  rw [greedyVec_neg, neg_neg]

end BasePolyhedronDuality

section CorePolyhedrality

/-- Constraint matrix for the cooperative core `InCore v a` in `ι → ℝ`:
- `Sum.inl C` encodes `-∑ i ∈ C, a i ≤ -v C` (coalitional rationality `v C ≤ ∑ i ∈ C, a i`),
- `Sum.inr (Sum.inl ())` encodes `∑ i, a i ≤ v Finset.univ`, and
- `Sum.inr (Sum.inr ())` encodes `-∑ i, a i ≤ -v Finset.univ`. -/
def coreConstraintMatrix (ι : Type*) [DecidableEq ι] :
    Matrix (Finset ι ⊕ Unit ⊕ Unit) ι ℝ :=
  Matrix.of fun r i ↦
    match r with
    | Sum.inl C => if i ∈ C then -1 else 0
    | Sum.inr (Sum.inl ()) => 1
    | Sum.inr (Sum.inr ()) => -1

/-- Definitional formula for `GameTheory.coreConstraintMatrix`. -/
theorem coreConstraintMatrix_def (ι : Type*) [DecidableEq ι] :
    coreConstraintMatrix ι = Matrix.of fun r i ↦
      match r with
      | Sum.inl C => if i ∈ C then -1 else 0
      | Sum.inr (Sum.inl ()) => 1
      | Sum.inr (Sum.inr ()) => -1 := rfl

/-- Evaluation of `coreConstraintMatrix` on a coalitional row `Sum.inl C`. -/
@[simp, grind =]
theorem coreConstraintMatrix_inl {ι : Type*} [DecidableEq ι]
    (C : Finset ι) (i : ι) :
    coreConstraintMatrix ι (Sum.inl C) i = if i ∈ C then -1 else 0 := rfl

/-- Evaluation of `coreConstraintMatrix` on the upper efficiency row `Sum.inr (Sum.inl ())`. -/
@[simp, grind =]
theorem coreConstraintMatrix_inr_inl {ι : Type*} [DecidableEq ι] (i : ι) :
    coreConstraintMatrix ι (Sum.inr (Sum.inl ())) i = 1 := rfl

/-- Evaluation of `coreConstraintMatrix` on the lower efficiency row `Sum.inr (Sum.inr ())`. -/
@[simp, grind =]
theorem coreConstraintMatrix_inr_inr {ι : Type*} [DecidableEq ι] (i : ι) :
    coreConstraintMatrix ι (Sum.inr (Sum.inr ())) i = -1 := rfl

/-- Right-hand side vector pairing with `coreConstraintMatrix ι` to cut out `{a | InCore v a}`. -/
def coreConstraintRhs {ι : Type*} [Fintype ι] (v : Finset ι → ℝ) :
    Finset ι ⊕ Unit ⊕ Unit → ℝ
  | Sum.inl C => -v C
  | Sum.inr (Sum.inl ()) => v Finset.univ
  | Sum.inr (Sum.inr ()) => -v Finset.univ

/-- Definitional formula for `GameTheory.coreConstraintRhs`. -/
theorem coreConstraintRhs_def {ι : Type*} [Fintype ι] (v : Finset ι → ℝ) :
    coreConstraintRhs v = fun r ↦
      match r with
      | Sum.inl C => -v C
      | Sum.inr (Sum.inl ()) => v Finset.univ
      | Sum.inr (Sum.inr ()) => -v Finset.univ := by
  ext r; rcases r with C | ⟨⟩ | ⟨⟩ <;> rfl

/-- Evaluation of `coreConstraintRhs v` on a coalitional row `Sum.inl C`. -/
@[simp, grind =]
theorem coreConstraintRhs_inl {ι : Type*} [Fintype ι] (v : Finset ι → ℝ) (C : Finset ι) :
    coreConstraintRhs v (Sum.inl C) = -v C := rfl

/-- Evaluation of `coreConstraintRhs v` on the upper efficiency row `Sum.inr (Sum.inl ())`. -/
@[simp, grind =]
theorem coreConstraintRhs_inr_inl {ι : Type*} [Fintype ι] (v : Finset ι → ℝ) :
    coreConstraintRhs v (Sum.inr (Sum.inl ())) = v Finset.univ := rfl

/-- Evaluation of `coreConstraintRhs v` on the lower efficiency row `Sum.inr (Sum.inr ())`. -/
@[simp, grind =]
theorem coreConstraintRhs_inr_inr {ι : Type*} [Fintype ι] (v : Finset ι → ℝ) :
    coreConstraintRhs v (Sum.inr (Sum.inr ())) = -v Finset.univ := rfl

/-- Matrix-vector product of `coreConstraintMatrix ι` on a coalitional row `Sum.inl C`. -/
@[simp]
theorem coreConstraintMatrix_mulVec_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Finset ι) (a : ι → ℝ) :
    (coreConstraintMatrix ι).mulVec a (Sum.inl C) = -∑ i ∈ C, a i := by
  simp only [Matrix.mulVec, dotProduct, coreConstraintMatrix_inl]
  have hterm : ∀ i : ι, (if i ∈ C then (-1 : ℝ) else 0) * a i = if i ∈ C then -a i else 0 :=
    fun i ↦ by split_ifs <;> ring
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib]

/-- Matrix-vector product of `coreConstraintMatrix ι` on the upper efficiency row
`Sum.inr (Sum.inl ())`. -/
@[simp]
theorem coreConstraintMatrix_mulVec_inr_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) :
    (coreConstraintMatrix ι).mulVec a (Sum.inr (Sum.inl ())) = ∑ i, a i := by
  simp [Matrix.mulVec, dotProduct]

/-- Matrix-vector product of `coreConstraintMatrix ι` on the lower efficiency row
`Sum.inr (Sum.inr ())`. -/
@[simp]
theorem coreConstraintMatrix_mulVec_inr_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) :
    (coreConstraintMatrix ι).mulVec a (Sum.inr (Sum.inr ())) = -∑ i, a i := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

/-- Explicit half-space polyhedron presentation of the cooperative core `{a | InCore v a}`. -/
theorem setOf_inCore_eq_halfspacePolyhedron {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Finset ι → ℝ) :
    {a : ι → ℝ | InCore v a} =
      (coreConstraintMatrix ι).halfspacePolyhedron (coreConstraintRhs v) := by
  ext a
  have hu : (default : Unit) = () := rfl
  rw [Set.mem_ofPred_eq, inCore_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  simp only [Sum.forall, Unique.forall_iff, hu, coreConstraintMatrix_mulVec_inl,
    coreConstraintMatrix_mulVec_inr_inl, coreConstraintMatrix_mulVec_inr_inr,
    coreConstraintRhs_inl, coreConstraintRhs_inr_inl, coreConstraintRhs_inr_inr, neg_le_neg_iff]
  rw [and_comm, ← le_antisymm_iff]

/-- The core `{a : ι → ℝ | InCore v a}` is closed in `ι → ℝ`. -/
theorem isClosed_setOf_inCore {ι : Type*} [Fintype ι] (v : Finset ι → ℝ) :
    IsClosed {a : ι → ℝ | InCore v a} := by
  classical
  rw [setOf_inCore_eq_halfspacePolyhedron]
  exact Matrix.isClosed_halfspacePolyhedron _ _

/-- The core `{a : ι → ℝ | InCore v a}` is a convex polyhedron (`TauCeti.IsConvexPolyhedron`)
in `ι → ℝ`. -/
theorem isConvexPolyhedron_setOf_inCore {ι : Type*} [Fintype ι] (v : Finset ι → ℝ) :
    TauCeti.IsConvexPolyhedron {a : ι → ℝ | InCore v a} := by
  classical
  let g : Finset ι ⊕ Unit ⊕ Unit → ((ι → ℝ) →ᴬ[ℝ] ℝ) := fun r ↦
    (∑ j : ι, (coreConstraintMatrix ι r j) • ContinuousLinearMap.proj j).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (ι → ℝ) (coreConstraintRhs v r)
  have heq : {a : ι → ℝ | InCore v a} = {a : ι → ℝ | ∀ r, g r a ≤ 0} := by
    rw [setOf_inCore_eq_halfspacePolyhedron]
    ext a
    rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    refine forall_congr' fun r ↦ ?_
    simp [g, Matrix.mulVec, dotProduct]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

end CorePolyhedrality

/-! ### 3. Shapley's core nonemptiness and Edmonds–Shapley greedy optimization -/

section ShapleyAndEdmonds

/-- **Shapley's marginal-worth core membership**: for any normalized supermodular game `v`
(`v ∅ = 0`) and any enumeration `σ : Fin n ≃ ι`, `greedyVec v σ ∈ Core(v)`. -/
theorem greedyVec_mem_inCore {ι : Type*} [Fintype ι] [DecidableEq ι] {v : Finset ι → ℝ}
    (h0 : v ∅ = 0) (hv : PaperLib.Optimization.PseudoBoolean.IsSupermodular v) {n : ℕ}
    (σ : Fin n ≃ ι) : InCore v (greedyVec v σ) := by
  rw [inCore_iff_neg_mem_basePolyhedron, ← neg_greedyVec_neg v σ, neg_neg]
  exact greedyVec_mem_basePolyhedron (by simp [h0])
    (PaperLib.Optimization.PseudoBoolean.isSubmodular_neg_iff.mpr hv) σ

/-- **Shapley's extreme-point theorem (forward direction)**: every greedy marginal worth vector
`greedyVec v σ` of a normalized supermodular game `v` is an extreme point of `{a | InCore v a}`. -/
theorem greedyVec_mem_extremePoints_setOf_inCore {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Finset ι → ℝ} (h0 : v ∅ = 0) (hv : PaperLib.Optimization.PseudoBoolean.IsSupermodular v)
    {n : ℕ} (σ : Fin n ≃ ι) :
    greedyVec v σ ∈ Set.extremePoints ℝ {a : ι → ℝ | InCore v a} := by
  rw [setOf_inCore_eq_halfspacePolyhedron, Matrix.mem_extremePoints_halfspacePolyhedron_iff]
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [← setOf_inCore_eq_halfspacePolyhedron]
    exact greedyVec_mem_inCore h0 hv σ
  · have hpref_zero : ∀ k : Fin (n + 1), ∑ i ∈ chainPrefix σ k, w i = 0 := fun k ↦ by
      have hact : (coreConstraintMatrix ι).mulVec (greedyVec v σ) (Sum.inl (chainPrefix σ k)) =
          coreConstraintRhs v (Sum.inl (chainPrefix σ k)) := by
        rw [coreConstraintMatrix_mulVec_inl, coreConstraintRhs_inl,
          sum_greedyVec_chainPrefix_of_map_empty h0 σ k]
      have hw0 := hw (Sum.inl (chainPrefix σ k)) hact
      rw [coreConstraintMatrix_mulVec_inl, neg_eq_zero] at hw0
      exact hw0
    ext i
    have hi_idx : ∑ e ∈ chainPrefix σ (σ.symm i).succ, w e -
        ∑ e ∈ chainPrefix σ (σ.symm i).castSucc, w e = 0 := by
      rw [hpref_zero, hpref_zero, sub_self]
    rw [chainPrefix_succ, σ.apply_symm_apply,
      Finset.sum_insert (by simpa only [σ.apply_symm_apply] using
        notMem_chainPrefix_castSucc σ (σ.symm i)),
      add_sub_cancel_right] at hi_idx
    exact hi_idx

/-- **Shapley's core nonemptiness theorem**: every normalized supermodular cooperative game `v` on
a finite player type `ι` has a nonempty core. -/
theorem exists_inCore_of_isSupermodular {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Finset ι → ℝ} (h0 : v ∅ = 0) (hv : PaperLib.Optimization.PseudoBoolean.IsSupermodular v) :
    ∃ a, InCore v a :=
  ⟨greedyVec v (Fintype.equivFin ι).symm,
    greedyVec_mem_inCore h0 hv (Fintype.equivFin ι).symm⟩

/-- **Edmonds–Shapley greedy core minimization**: if `v ∅ = 0`, `v` is supermodular, and `σ`
orders `c` nonincreasingly (`Antitone (c ∘ σ)`), then `greedyVec v σ` minimizes `∑ i, c i * a i`
over the core of `v`. -/
theorem edmonds_greedy_min_inCore {ι : Type*} [Fintype ι] [DecidableEq ι] {v : Finset ι → ℝ}
    (h0 : v ∅ = 0) (hv : PaperLib.Optimization.PseudoBoolean.IsSupermodular v) {c : ι → ℝ} {n : ℕ}
    {σ : Fin n ≃ ι} (hcσ : Antitone (c ∘ σ)) :
    InCore v (greedyVec v σ) ∧ ∀ a, InCore v a → ∑ i, c i * greedyVec v σ i ≤ ∑ i, c i * a i := by
  refine ⟨greedyVec_mem_inCore h0 hv σ, fun a ha ↦ ?_⟩
  have hbase := edmonds_greedy_basePolyhedron (f := -v) (w := c) (by simp [h0])
    (PaperLib.Optimization.PseudoBoolean.isSubmodular_neg_iff.mpr hv) hcσ
  have hle := hbase.2 (-a) (inCore_iff_neg_mem_basePolyhedron.mp ha)
  have hL : ∑ i, c i * (-a) i = -∑ i, c i * a i := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hR : ∑ i, c i * greedyVec (-v) σ i = -∑ i, c i * greedyVec v σ i := by
    rw [← neg_greedyVec_neg v σ]
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_neg]
  rw [hL, hR, neg_le_neg_iff] at hle
  exact hle

/-- **Edmonds–Shapley greedy core maximization**: if `v ∅ = 0`, `v` is supermodular, and `τ`
orders `c` nondecreasingly (`Monotone (c ∘ τ)`), then `greedyVec v τ` maximizes `∑ i, c i * a i`
over the core of `v`. -/
theorem edmonds_greedy_max_inCore {ι : Type*} [Fintype ι] [DecidableEq ι] {v : Finset ι → ℝ}
    (h0 : v ∅ = 0) (hv : PaperLib.Optimization.PseudoBoolean.IsSupermodular v) {c : ι → ℝ} {n : ℕ}
    {τ : Fin n ≃ ι} (hcτ : Monotone (c ∘ τ)) :
    InCore v (greedyVec v τ) ∧ ∀ a, InCore v a → ∑ i, c i * a i ≤ ∑ i, c i * greedyVec v τ i := by
  have hneg_anti : Antitone ((-c) ∘ τ) := fun _ _ hij ↦ neg_le_neg (hcτ hij)
  obtain ⟨hmem, hmin⟩ := edmonds_greedy_min_inCore h0 hv hneg_anti
  refine ⟨hmem, fun a ha ↦ ?_⟩
  have hle := hmin a ha
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at hle
  exact hle

/-- Every linear objective `a ↦ ∑ i, c i * a i` attains both its minimum and its maximum on the
core of any normalized supermodular cooperative game `v`. -/
theorem exists_inCore_min_and_max {ι : Type*} [Fintype ι] [DecidableEq ι] {v : Finset ι → ℝ}
    (h0 : v ∅ = 0) (hv : PaperLib.Optimization.PseudoBoolean.IsSupermodular v) (c : ι → ℝ) :
    (∃ a_min, InCore v a_min ∧ ∀ a, InCore v a → ∑ i, c i * a_min i ≤ ∑ i, c i * a i) ∧
      (∃ a_max, InCore v a_max ∧ ∀ a, InCore v a → ∑ i, c i * a i ≤ ∑ i, c i * a_max i) := by
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone c
  obtain ⟨τ, hτ⟩ := exists_equiv_monotone c
  exact ⟨⟨greedyVec v σ, edmonds_greedy_min_inCore h0 hv hσ⟩,
    ⟨greedyVec v τ, edmonds_greedy_max_inCore h0 hv hτ⟩⟩

end ShapleyAndEdmonds

/-! ### 4. Concrete positive, negative, and converse-sharpness witnesses -/

section Witnesses

/-- The unanimity cooperative game `S ↦ if A ⊆ S then 1 else 0` associated with a coalition
`A : Finset ι`. -/
def unanimityGame {ι : Type*} [DecidableEq ι] (A S : Finset ι) : ℝ :=
  if A ⊆ S then 1 else 0

/-- Definitional formula for `GameTheory.unanimityGame`. -/
theorem unanimityGame_def {ι : Type*} [DecidableEq ι] (A : Finset ι) :
    unanimityGame A = fun S ↦ if A ⊆ S then 1 else 0 := rfl

/-- Evaluation of `unanimityGame A` at `S`. -/
@[simp, grind =]
theorem unanimityGame_apply {ι : Type*} [DecidableEq ι] (A S : Finset ι) :
    unanimityGame A S = if A ⊆ S then 1 else 0 := rfl

/-- Any unanimity game on a nonempty coalition `A` vanishes on `∅`. -/
theorem unanimityGame_empty {ι : Type*} [DecidableEq ι] {A : Finset ι} (hA : A.Nonempty) :
    unanimityGame A ∅ = 0 := by
  rw [unanimityGame_apply, ite_eq_right_iff]
  intro hsub
  obtain ⟨x, hx⟩ := hA
  exact False.elim (Finset.notMem_empty x (hsub hx))

/-- Every unanimity game is monotone with respect to coalition inclusion. -/
theorem monotone_unanimityGame {ι : Type*} [DecidableEq ι] (A : Finset ι) :
    Monotone (unanimityGame A) := by
  intro S T hST
  simp only [unanimityGame_apply]
  split_ifs with hS hT
  · exact le_rfl
  · exact absurd (hS.trans hST) hT
  · exact zero_le_one
  · exact le_rfl

/-- Every unanimity game is supermodular on `Finset ι`. -/
theorem isSupermodular_unanimityGame {ι : Type*} [DecidableEq ι] (A : Finset ι) :
    PaperLib.Optimization.PseudoBoolean.IsSupermodular (unanimityGame A) := by
  rw [PaperLib.Optimization.PseudoBoolean.isSupermodular_iff]
  intro S T
  have hint : (if A ⊆ S then (1 : ℤ) else 0) + (if A ⊆ T then 1 else 0) ≤
      (if A ⊆ S ∪ T then 1 else 0) + (if A ⊆ S ∩ T then 1 else 0) :=
    PaperLib.Optimization.PseudoBoolean.subset_indicator_add_le A S T
  have hcast : ∀ U : Finset ι, unanimityGame A U = ((if A ⊆ U then (1 : ℤ) else 0) : ℝ) :=
    fun U ↦ by rw [unanimityGame_apply]; split_ifs <;> simp
  rw [hcast S, hcast T, hcast (S ∪ T), hcast (S ∩ T)]
  exact_mod_cast hint

/-- Three-player unanimity game requiring coalition `{0, 1}` on `Fin 3`. -/
def unanimityGameFin3 (S : Finset (Fin 3)) : ℝ :=
  unanimityGame ({0, 1} : Finset (Fin 3)) S

/-- Definitional equality for `GameTheory.unanimityGameFin3`. -/
theorem unanimityGameFin3_def :
    unanimityGameFin3 = unanimityGame ({0, 1} : Finset (Fin 3)) := rfl

/-- Evaluation of `unanimityGameFin3` at `S`. -/
@[simp, grind =]
theorem unanimityGameFin3_apply (S : Finset (Fin 3)) :
    unanimityGameFin3 S = if ({0, 1} : Finset (Fin 3)) ⊆ S then 1 else 0 := rfl

/-- `unanimityGameFin3` vanishes on `∅`. -/
theorem unanimityGameFin3_empty : unanimityGameFin3 ∅ = 0 :=
  unanimityGame_empty ⟨0, by decide⟩

/-- `unanimityGameFin3` is monotone. -/
theorem monotone_unanimityGameFin3 : Monotone unanimityGameFin3 :=
  monotone_unanimityGame _

/-- `unanimityGameFin3` is supermodular. -/
theorem isSupermodular_unanimityGameFin3 :
    PaperLib.Optimization.PseudoBoolean.IsSupermodular unanimityGameFin3 :=
  isSupermodular_unanimityGame _

private lemma unanimityGameFin3_eq_one {S : Finset (Fin 3)}
    (h : ({0, 1} : Finset (Fin 3)) ⊆ S) : unanimityGameFin3 S = 1 :=
  (unanimityGameFin3_apply S).trans (ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h))

private lemma unanimityGameFin3_eq_zero {S : Finset (Fin 3)}
    (h : ¬ ({0, 1} : Finset (Fin 3)) ⊆ S) : unanimityGameFin3 S = 0 :=
  (unanimityGameFin3_apply S).trans (ite_eq_right_iff.mpr fun hy ↦ False.elim (h hy))

private lemma swap_one_two_zero : Equiv.swap (1 : Fin 3) 2 0 = 0 :=
  Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)

private lemma swap_one_two_one : Equiv.swap (1 : Fin 3) 2 1 = 2 :=
  Equiv.swap_apply_left 1 2

private lemma swap_one_two_two : Equiv.swap (1 : Fin 3) 2 2 = 1 :=
  Equiv.swap_apply_right 1 2

private lemma chainPrefix_addRight_one_zero :
    chainPrefix (Equiv.addRight (1 : Fin 3)) 0 = ∅ := chainPrefix_zero _

private lemma chainPrefix_addRight_one_one :
    chainPrefix (Equiv.addRight (1 : Fin 3)) 1 = {1} := by
  rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, chainPrefix_succ, Fin.castSucc_zero,
    chainPrefix_zero]
  simp

private lemma chainPrefix_addRight_one_two :
    chainPrefix (Equiv.addRight (1 : Fin 3)) 2 = {1, 2} := by
  rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl, chainPrefix_succ,
    show (1 : Fin 3).castSucc = 1 from rfl, chainPrefix_addRight_one_one]
  decide

private lemma chainPrefix_addRight_one_three :
    chainPrefix (Equiv.addRight (1 : Fin 3)) 3 = Finset.univ := by
  simpa using chainPrefix_last (Equiv.addRight (1 : Fin 3))

private lemma greedyVec_unanimityGameFin3_eq {σ : Fin 3 ≃ Fin 3} {k i : Fin 3} (hki : σ k = i) :
    greedyVec unanimityGameFin3 σ i =
      unanimityGameFin3 (chainPrefix σ k.succ) -
        unanimityGameFin3 (chainPrefix σ k.castSucc) := by
  rw [← hki, greedyVec_sigma]

private lemma chainPrefix_swap_one_two_zero :
    chainPrefix (Equiv.swap (1 : Fin 3) 2) 0 = ∅ := chainPrefix_zero _

private lemma chainPrefix_swap_one_two_one :
    chainPrefix (Equiv.swap (1 : Fin 3) 2) 1 = {0} := by
  rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, chainPrefix_succ, Fin.castSucc_zero,
    chainPrefix_zero, swap_one_two_zero]
  rfl

private lemma chainPrefix_swap_one_two_two :
    chainPrefix (Equiv.swap (1 : Fin 3) 2) 2 = {0, 2} := by
  rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl, chainPrefix_succ,
    show (1 : Fin 3).castSucc = 1 from rfl, chainPrefix_swap_one_two_one, swap_one_two_one]
  decide

private lemma chainPrefix_swap_one_two_three :
    chainPrefix (Equiv.swap (1 : Fin 3) 2) 3 = Finset.univ := by
  simpa using chainPrefix_last (Equiv.swap (1 : Fin 3) 2)

/-- Exact greedy vector of `unanimityGameFin3` along the cyclic order `1 ↦ 2 ↦ 0`
(`Equiv.addRight 1`): `![1, 0, 0]`. -/
theorem greedyVec_unanimityGameFin3_addRight_one :
    greedyVec unanimityGameFin3 (Equiv.addRight (1 : Fin 3)) = ![(1 : ℝ), 0, 0] := by
  ext i
  fin_cases i
  · change greedyVec unanimityGameFin3 (Equiv.addRight (1 : Fin 3)) 0 = 1
    rw [greedyVec_unanimityGameFin3_eq (k := 2) (by decide),
      show (2 : Fin 3).succ = 3 from rfl, show (2 : Fin 3).castSucc = 2 from rfl,
      chainPrefix_addRight_one_three, chainPrefix_addRight_one_two,
      unanimityGameFin3_eq_one (Finset.subset_univ _), unanimityGameFin3_eq_zero (by decide)]
    norm_num
  · change greedyVec unanimityGameFin3 (Equiv.addRight (1 : Fin 3)) 1 = 0
    rw [greedyVec_unanimityGameFin3_eq (k := 0) (by decide),
      show (0 : Fin 3).succ = 1 from rfl, Fin.castSucc_zero,
      chainPrefix_addRight_one_one, chainPrefix_addRight_one_zero,
      unanimityGameFin3_eq_zero (by decide), unanimityGameFin3_eq_zero (by decide)]
    norm_num
  · change greedyVec unanimityGameFin3 (Equiv.addRight (1 : Fin 3)) 2 = 0
    rw [greedyVec_unanimityGameFin3_eq (k := 1) (by decide),
      show (1 : Fin 3).succ = 2 from rfl, show (1 : Fin 3).castSucc = 1 from rfl,
      chainPrefix_addRight_one_two, chainPrefix_addRight_one_one,
      unanimityGameFin3_eq_zero (by decide), unanimityGameFin3_eq_zero (by decide)]
    norm_num

/-- Exact greedy vector of `unanimityGameFin3` along the swapped order `0 ↦ 2 ↦ 1`
(`Equiv.swap 1 2`): `![0, 1, 0]`. -/
theorem greedyVec_unanimityGameFin3_swap_one_two :
    greedyVec unanimityGameFin3 (Equiv.swap (1 : Fin 3) 2) = ![(0 : ℝ), 1, 0] := by
  ext i
  fin_cases i
  · change greedyVec unanimityGameFin3 (Equiv.swap (1 : Fin 3) 2) 0 = 0
    rw [greedyVec_unanimityGameFin3_eq swap_one_two_zero,
      show (0 : Fin 3).succ = 1 from rfl, Fin.castSucc_zero,
      chainPrefix_swap_one_two_one, chainPrefix_swap_one_two_zero,
      unanimityGameFin3_eq_zero (by decide), unanimityGameFin3_eq_zero (by decide)]
    norm_num
  · change greedyVec unanimityGameFin3 (Equiv.swap (1 : Fin 3) 2) 1 = 1
    rw [greedyVec_unanimityGameFin3_eq swap_one_two_two,
      show (2 : Fin 3).succ = 3 from rfl, show (2 : Fin 3).castSucc = 2 from rfl,
      chainPrefix_swap_one_two_three, chainPrefix_swap_one_two_two,
      unanimityGameFin3_eq_one (Finset.subset_univ _), unanimityGameFin3_eq_zero (by decide)]
    norm_num
  · change greedyVec unanimityGameFin3 (Equiv.swap (1 : Fin 3) 2) 2 = 0
    rw [greedyVec_unanimityGameFin3_eq swap_one_two_one,
      show (1 : Fin 3).succ = 2 from rfl, show (1 : Fin 3).castSucc = 1 from rfl,
      chainPrefix_swap_one_two_two, chainPrefix_swap_one_two_one,
      unanimityGameFin3_eq_zero (by decide), unanimityGameFin3_eq_zero (by decide)]
    norm_num

/-- Concrete minimum-cost greedy optimization witness on `unanimityGameFin3` for `c = ![1, 4, 2]`:
`![1, 0, 0]` belongs to `InCore unanimityGameFin3` and attains minimum cost `1`. -/
theorem edmonds_greedy_min_unanimityGameFin3 :
    let c : Fin 3 → ℝ := ![1, 4, 2]
    let σ := Equiv.addRight (1 : Fin 3)
    Antitone (c ∘ σ) ∧
      greedyVec unanimityGameFin3 σ = ![(1 : ℝ), 0, 0] ∧
      InCore unanimityGameFin3 ![(1 : ℝ), 0, 0] ∧
      ∑ i : Fin 3, c i * (![(1 : ℝ), 0, 0] : Fin 3 → ℝ) i = 1 ∧
      ∀ a, InCore unanimityGameFin3 a → (1 : ℝ) ≤ ∑ i : Fin 3, c i * a i := by
  intro c σ
  have hanti : Antitone (c ∘ σ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [c, σ] at hij ⊢
    all_goals first | exact absurd hij (by decide) | norm_num
  have hmin := edmonds_greedy_min_inCore unanimityGameFin3_empty
    isSupermodular_unanimityGameFin3 hanti
  rw [greedyVec_unanimityGameFin3_addRight_one] at hmin
  have hval : ∑ i : Fin 3, c i * (![(1 : ℝ), 0, 0] : Fin 3 → ℝ) i = 1 := by
    simp [c, Fin.sum_univ_three]
  exact ⟨hanti, greedyVec_unanimityGameFin3_addRight_one, hmin.1, hval,
    fun a ha ↦ hval ▸ hmin.2 a ha⟩

/-- Concrete maximum-cost greedy optimization witness on `unanimityGameFin3` for `c = ![1, 4, 2]`:
`![0, 1, 0]` belongs to `InCore unanimityGameFin3` and attains maximum cost `4`. -/
theorem edmonds_greedy_max_unanimityGameFin3 :
    let c : Fin 3 → ℝ := ![1, 4, 2]
    let τ := Equiv.swap (1 : Fin 3) 2
    Monotone (c ∘ τ) ∧
      greedyVec unanimityGameFin3 τ = ![(0 : ℝ), 1, 0] ∧
      InCore unanimityGameFin3 ![(0 : ℝ), 1, 0] ∧
      ∑ i : Fin 3, c i * (![(0 : ℝ), 1, 0] : Fin 3 → ℝ) i = 4 ∧
      ∀ a, InCore unanimityGameFin3 a → ∑ i : Fin 3, c i * a i ≤ 4 := by
  intro c τ
  have hmono : Monotone (c ∘ τ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [c, τ] at hij ⊢ <;>
      simp only [swap_one_two_zero, swap_one_two_one, swap_one_two_two]
    all_goals first | exact absurd hij (by decide) | norm_num
  have hmax := edmonds_greedy_max_inCore unanimityGameFin3_empty
    isSupermodular_unanimityGameFin3 hmono
  rw [greedyVec_unanimityGameFin3_swap_one_two] at hmax
  have hval : ∑ i : Fin 3, c i * (![(0 : ℝ), 1, 0] : Fin 3 → ℝ) i = 4 := by
    simp [c, Fin.sum_univ_three]
  exact ⟨hmono, greedyVec_unanimityGameFin3_swap_one_two, hmax.1, hval,
    fun a ha ↦ hval ▸ hmax.2 a ha⟩

/-- `majorityCoalitionGame` from `GameTheory.Bargaining` vanishes on `∅`. -/
theorem majorityCoalitionGame_empty : majorityCoalitionGame ∅ = 0 := by
  change (if 2 ≤ (∅ : Finset (Fin 3)).card then (1 : ℝ) else 0) = 0
  simp

/-- `majorityCoalitionGame` is monotone with respect to coalition inclusion. -/
theorem monotone_majorityCoalitionGame : Monotone majorityCoalitionGame := by
  intro S T hST
  change (if 2 ≤ S.card then (1 : ℝ) else 0) ≤ if 2 ≤ T.card then 1 else 0
  split_ifs with hS hT
  · exact le_rfl
  · exact absurd (hS.trans (Finset.card_le_card hST)) hT
  · exact zero_le_one
  · exact le_rfl

/-- `majorityCoalitionGame` fails supermodularity on `{0, 1}` and `{1, 2}`. -/
theorem not_isSupermodular_majorityCoalitionGame :
    ¬ PaperLib.Optimization.PseudoBoolean.IsSupermodular majorityCoalitionGame := by
  intro hsup
  have hineq := hsup.apply ({0, 1} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3))
  change (if 2 ≤ ({0, 1} : Finset (Fin 3)).card then (1 : ℝ) else 0) +
      (if 2 ≤ ({1, 2} : Finset (Fin 3)).card then (1 : ℝ) else 0) ≤
    (if 2 ≤ ({0, 1} ∪ {1, 2} : Finset (Fin 3)).card then (1 : ℝ) else 0) +
      (if 2 ≤ ({0, 1} ∩ {1, 2} : Finset (Fin 3)).card then (1 : ℝ) else 0) at hineq
  have h1 : 2 ≤ ({0, 1} : Finset (Fin 3)).card := by decide
  have h2 : 2 ≤ ({1, 2} : Finset (Fin 3)).card := by decide
  have h3 : 2 ≤ ({0, 1} ∪ {1, 2} : Finset (Fin 3)).card := by decide
  have h4 : ¬ 2 ≤ ({0, 1} ∩ {1, 2} : Finset (Fin 3)).card := by decide
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h h2)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h h3)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (h4 h))] at hineq
  norm_num at hineq

/-- `majorityCoalitionGame` is a normalized monotone cooperative game that fails supermodularity
and has an empty core. -/
theorem majorityCoalitionGame_not_isSupermodular_empty_inCore :
    majorityCoalitionGame ∅ = 0 ∧ Monotone majorityCoalitionGame ∧
      ¬ PaperLib.Optimization.PseudoBoolean.IsSupermodular majorityCoalitionGame ∧
      ¬ ∃ a : Fin 3 → ℝ, InCore majorityCoalitionGame a :=
  ⟨majorityCoalitionGame_empty, monotone_majorityCoalitionGame,
    not_isSupermodular_majorityCoalitionGame, not_exists_inCore_majorityCoalitionGame.2⟩

/-- Three-player veto-pair game assigning `1` whenever coalition `C` contains `{0, 1}` or
`{1, 2}`, and `0` otherwise. -/
def vetoPairGameFin3 (C : Finset (Fin 3)) : ℝ :=
  if ({0, 1} : Finset (Fin 3)) ⊆ C ∨ ({1, 2} : Finset (Fin 3)) ⊆ C then 1 else 0

/-- Definitional formula for `GameTheory.vetoPairGameFin3`. -/
theorem vetoPairGameFin3_def :
    vetoPairGameFin3 = fun C : Finset (Fin 3) ↦
      if ({0, 1} : Finset (Fin 3)) ⊆ C ∨ ({1, 2} : Finset (Fin 3)) ⊆ C then 1 else 0 := rfl

/-- Evaluation of `vetoPairGameFin3` at `C`. -/
@[simp, grind =]
theorem vetoPairGameFin3_apply (C : Finset (Fin 3)) :
    vetoPairGameFin3 C =
      if ({0, 1} : Finset (Fin 3)) ⊆ C ∨ ({1, 2} : Finset (Fin 3)) ⊆ C then 1 else 0 := rfl

/-- `vetoPairGameFin3` vanishes on `∅`. -/
theorem vetoPairGameFin3_empty : vetoPairGameFin3 ∅ = 0 := by
  rw [vetoPairGameFin3_apply, ite_eq_right_iff]
  intro h
  exact absurd h (by decide)

/-- `vetoPairGameFin3` is monotone. -/
theorem monotone_vetoPairGameFin3 : Monotone vetoPairGameFin3 := by
  intro S T hST
  simp only [vetoPairGameFin3_apply]
  split_ifs with hS hT
  · exact le_rfl
  · exact absurd (hS.imp (fun h ↦ h.trans hST) (fun h ↦ h.trans hST)) hT
  · exact zero_le_one
  · exact le_rfl

/-- `vetoPairGameFin3` fails supermodularity on `{0, 1}` and `{1, 2}`. -/
theorem not_isSupermodular_vetoPairGameFin3 :
    ¬ PaperLib.Optimization.PseudoBoolean.IsSupermodular vetoPairGameFin3 := by
  intro hsup
  have hineq := hsup.apply ({0, 1} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3))
  simp only [vetoPairGameFin3_apply] at hineq
  have h1 : ({0, 1} : Finset (Fin 3)) ⊆ {0, 1} ∨ ({1, 2} : Finset (Fin 3)) ⊆ {0, 1} := by decide
  have h2 : ({0, 1} : Finset (Fin 3)) ⊆ {1, 2} ∨ ({1, 2} : Finset (Fin 3)) ⊆ {1, 2} := by decide
  have h3 : ({0, 1} : Finset (Fin 3)) ⊆ {0, 1} ∪ {1, 2} ∨
      ({1, 2} : Finset (Fin 3)) ⊆ {0, 1} ∪ {1, 2} := by decide
  have h4 : ¬ (({0, 1} : Finset (Fin 3)) ⊆ {0, 1} ∩ {1, 2} ∨
      ({1, 2} : Finset (Fin 3)) ⊆ {0, 1} ∩ {1, 2}) := by decide
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h h2)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h h3)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (h4 h))] at hineq
  norm_num at hineq

/-- `![0, 1, 0]` belongs to the core of `vetoPairGameFin3`, demonstrating that supermodularity
is not necessary for core nonemptiness. -/
theorem inCore_vetoPairGameFin3_witness : InCore vetoPairGameFin3 ![(0 : ℝ), 1, 0] := by
  rw [inCore_iff]
  refine ⟨?_, fun C ↦ ?_⟩
  · simp [Fin.sum_univ_three]
  · rw [vetoPairGameFin3_apply]
    split_ifs with hC
    · have h1C : (1 : Fin 3) ∈ C := by
        rcases hC with h01 | h12
        · exact h01 (by decide)
        · exact h12 (by decide)
      calc
        (1 : ℝ) = (![(0 : ℝ), 1, 0] : Fin 3 → ℝ) 1 := by simp
        _ ≤ ∑ i ∈ C, (![(0 : ℝ), 1, 0] : Fin 3 → ℝ) i :=
          Finset.single_le_sum (fun i _ ↦ by fin_cases i <;> norm_num) h1C
    · exact Finset.sum_nonneg fun i _ ↦ by fin_cases i <;> norm_num

/-- `[Nontrivial]` positive separation witness: there exists a nontrivial finite player type with
a normalized monotone supermodular game and distinct cost-minimizing and cost-maximizing core
allocations. -/
theorem exists_nontrivial_isSupermodular_inCore :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nontrivial ι)
      (v : Finset ι → ℝ) (c a_min a_max : ι → ℝ),
      v ∅ = 0 ∧ Monotone v ∧ PaperLib.Optimization.PseudoBoolean.IsSupermodular v ∧
        InCore v a_min ∧ InCore v a_max ∧
        (∀ a, InCore v a → ∑ i, c i * a_min i ≤ ∑ i, c i * a i) ∧
        (∀ a, InCore v a → ∑ i, c i * a i ≤ ∑ i, c i * a_max i) ∧
        ∑ i, c i * a_min i < ∑ i, c i * a_max i := by
  obtain ⟨_, _, hmin_in, hmin_val, hmin_opt⟩ := edmonds_greedy_min_unanimityGameFin3
  obtain ⟨_, _, hmax_in, hmax_val, hmax_opt⟩ := edmonds_greedy_max_unanimityGameFin3
  refine ⟨Fin 3, inferInstance, inferInstance, inferInstance, unanimityGameFin3, ![1, 4, 2],
    ![1, 0, 0], ![0, 1, 0], unanimityGameFin3_empty, monotone_unanimityGameFin3,
    isSupermodular_unanimityGameFin3, hmin_in, hmax_in,
    fun a ha ↦ hmin_val.symm ▸ hmin_opt a ha,
    fun a ha ↦ hmax_val.symm ▸ hmax_opt a ha, ?_⟩
  rw [hmin_val, hmax_val]
  norm_num

/-- `[Nontrivial]` negative separation witness: there exists a nontrivial finite player type with
a normalized monotone game that is not supermodular and has an empty core. -/
theorem exists_nontrivial_monotone_not_isSupermodular_empty_inCore :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nontrivial ι) (v : Finset ι → ℝ),
      v ∅ = 0 ∧ Monotone v ∧ ¬ PaperLib.Optimization.PseudoBoolean.IsSupermodular v ∧
        ¬ ∃ a, InCore v a :=
  ⟨Fin 3, inferInstance, inferInstance, inferInstance, majorityCoalitionGame,
    majorityCoalitionGame_not_isSupermodular_empty_inCore⟩

/-- `[Nontrivial]` converse-sharpness witness: there exists a nontrivial finite player type with
a normalized monotone non-supermodular game that still has a nonempty core. -/
theorem exists_nontrivial_not_isSupermodular_nonempty_inCore :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nontrivial ι) (v : Finset ι → ℝ),
      v ∅ = 0 ∧ Monotone v ∧ ¬ PaperLib.Optimization.PseudoBoolean.IsSupermodular v ∧
        ∃ a, InCore v a :=
  ⟨Fin 3, inferInstance, inferInstance, inferInstance, vetoPairGameFin3,
    vetoPairGameFin3_empty, monotone_vetoPairGameFin3,
    not_isSupermodular_vetoPairGameFin3, ⟨![0, 1, 0], inCore_vetoPairGameFin3_witness⟩⟩

end Witnesses

end GameTheory

end
