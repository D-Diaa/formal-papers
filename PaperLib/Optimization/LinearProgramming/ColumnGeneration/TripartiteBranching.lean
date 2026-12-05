module

public import PaperLib.Optimization.LinearProgramming.ColumnGeneration.DiscreteBranching

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tri-Partite Branch-and-Price Search Tree and Exact Finite Convergence

This module constructs the finite termination measure and well-founded recursive tri-partite
branch-and-price solver, establishing exponential search-tree size upper bounds and exact finite
convergence to a global mixed-integer optimum.

## Main definitions

- `PaperLib.Optimization.ColumnGeneration.nodeMeasure`: finite natural-number termination measure
  of a branch-and-bound subproblem node.
- `PaperLib.Optimization.ColumnGeneration.BranchSubproblem.branchYLeft`,
  `PaperLib.Optimization.ColumnGeneration.BranchSubproblem.branchYRight`,
  `PaperLib.Optimization.ColumnGeneration.BranchSubproblem.filterAlloc`: child subproblem
  constructors for integer-variable and local-allocation branching.
- `PaperLib.Optimization.ColumnGeneration.combineOptSolutions`,
  `PaperLib.Optimization.ColumnGeneration.branchAndPriceSolveWithCount`,
  `PaperLib.Optimization.ColumnGeneration.branchAndPriceSolve`,
  `PaperLib.Optimization.ColumnGeneration.branchAndPriceTreeSize`: recursive branch-and-price
  solver and explored-node counter.

## Main results

- `PaperLib.Optimization.ColumnGeneration.nodeMeasure_strict_decrease`,
  `PaperLib.Optimization.ColumnGeneration.nodeMeasure_strict_decrease_y`,
  `PaperLib.Optimization.ColumnGeneration.nodeMeasure_strict_decrease_bipartite`,
  `PaperLib.Optimization.ColumnGeneration.nodeMeasure_strict_decrease_tripartite`: strict
  termination measure decrease across integer, bi-partite, and tri-partite branching rules.
- `PaperLib.Optimization.ColumnGeneration.branchAndPriceTreeSize_le`: exponential tree-size upper
  bound `3 ^ nodeMeasure node`.
- `PaperLib.Optimization.ColumnGeneration.branchAndPriceSolve_subproblem_exact`,
  `PaperLib.Optimization.ColumnGeneration.branchAndPriceSolve_exact`,
  `PaperLib.Optimization.ColumnGeneration.branchAndPriceSolve_exact_noGlobalInt`: exact finite
  convergence of tri-partite branch-and-price to a global mixed-integer optimum or infeasibility
  certificate.

## References

- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988,
  DOI: `10.1002/9781118627372`.
- C. Barnhart, E. L. Johnson, G. L. Nemhauser, M. W. P. Savelsbergh, and P. H. Vance,
  *Branch-and-Price: Column Generation for Solving Huge Integer Programs*, Operations Research
  46 (1998), 316–329, DOI: `10.1287/opre.46.3.316`.
- F. Vanderbeck, *On Dantzig-Wolfe Decomposition in Integer Programming and Ways to Perform
  Branching in a Branch-and-Price Algorithm*, Operations Research 48 (2000), 111–128,
  DOI: `10.1287/opre.48.1.111.12453`.
- F. Vanderbeck, *Branching in Branch-and-Price: A Generic Scheme*, Mathematical Programming
  (2010), DOI: `10.1007/s10107-009-0334-1`.
-/

public section

namespace PaperLib.Optimization.ColumnGeneration

/-! ### 1. Branch-and-price search tree and exact finite convergence -/

section BranchAndPriceTree

/-- Finite termination measure of a branch-and-bound node `node`. -/
def nodeMeasure {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P) : ℕ :=
  (∏ l : Fin q, (node.yUpper l + 1 - node.yLower l).toNat) *
    ∏ i : Fin n, ∏ s : Fin S, (node.subAlloc i s).card

theorem nodeMeasure_def {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P) :
    nodeMeasure node = (∏ l : Fin q, (node.yUpper l + 1 - node.yLower l).toNat) *
      ∏ i : Fin n, ∏ s : Fin S, (node.subAlloc i s).card := by rfl

@[simp, grind =] theorem nodeMeasure_apply {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P) :
    nodeMeasure node = (∏ l : Fin q, (node.yUpper l + 1 - node.yLower l).toNat) *
      ∏ i : Fin n, ∏ s : Fin S, (node.subAlloc i s).card := by rfl

/-- Left integer-variable branch `y_{l₀} ≤ u`. -/
def BranchSubproblem.branchYLeft {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (l₀ : Fin q) (u : ℤ) : BranchSubproblem P :=
  ⟨node.yLower, Function.update node.yUpper l₀ u, node.subAlloc, node.subAlloc_subset⟩

/-- Right integer-variable branch `l ≤ y_{l₀}`. -/
def BranchSubproblem.branchYRight {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (l₀ : Fin q) (l : ℤ) : BranchSubproblem P :=
  ⟨Function.update node.yLower l₀ l, node.yUpper, node.subAlloc, node.subAlloc_subset⟩

/-- Local-allocation filter branch at `(i₀, s₀)` by predicate `pred`. -/
def BranchSubproblem.filterAlloc {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (i₀ : Fin n) (s₀ : Fin S) (pred : (Fin (d i₀ s₀) → ℝ) → Prop) [DecidablePred pred] :
    BranchSubproblem P :=
  ⟨node.yLower, node.yUpper, filterSubAlloc node.subAlloc i₀ s₀ pred, fun i s ↦
    (filterSubAlloc_subset node.subAlloc i₀ s₀ pred i s).trans (node.subAlloc_subset i s)⟩

private lemma node_pos_factors_of_lpFeasible {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (hfeas : ∃ z yZ yR, IsNodeLPFeasible node z yZ yR) :
    (∀ l : Fin q, 0 < (node.yUpper l + 1 - node.yLower l).toNat) ∧
      ∀ i s, 0 < (node.subAlloc i s).card := by
  obtain ⟨z, yZ, yR, hz⟩ := hfeas; refine ⟨fun l ↦ ?_, fun i s ↦ ?_⟩
  · have hb := hz.y_bounds l
    have hle : node.yLower l ≤ node.yUpper l := Int.cast_le.mp (hb.1.trans hb.2); omega
  · obtain ⟨p, hp, _⟩ := exists_pos_in_subPlans hz.isRestrictedLPFeasible i
    exact Finset.card_pos.mpr ⟨(p s).1, mem_subAllocPlans_iff.mp hp s⟩

private lemma int_ceil_eq_floor_add_one {a : ℝ} (hnot : ∀ m : ℤ, (m : ℝ) ≠ a) : ⌈a⌉ = ⌊a⌋ + 1 := by
  have hlt1 : (⌊a⌋ : ℝ) < a := lt_of_le_of_ne (Int.floor_le a) (hnot ⌊a⌋)
  have hlt2 : a < ((⌊a⌋ + 1 : ℤ) : ℝ) := by push_cast; exact Int.lt_floor_add_one a
  have hle1 : ⌈a⌉ ≤ ⌊a⌋ + 1 := Int.ceil_le.mpr hlt2.le
  have hle2 : ⌊a⌋ + 1 ≤ ⌈a⌉ := Int.cast_lt.mp (hlt1.trans_le (Int.le_ceil a))
  omega

private lemma prod_y_erase {q : ℕ} (lo hi : Fin q → ℤ) (l₀ : Fin q) :
    (∏ l : Fin q, (hi l + 1 - lo l).toNat) = (hi l₀ + 1 - lo l₀).toNat *
      ∏ l ∈ Finset.univ.erase l₀, (hi l + 1 - lo l).toNat :=
  (Finset.mul_prod_erase Finset.univ (fun l ↦ (hi l + 1 - lo l).toNat) (Finset.mem_univ l₀)).symm

private lemma nat_prod_pos {α : Type*} (s : Finset α) (f : α → ℕ) (hf : ∀ x ∈ s, 0 < f x) :
    0 < ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (hf a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma nodeMeasure_branchY_add {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (hfeas : ∃ z yZ yR, IsNodeLPFeasible node z yZ yR) (l₀ : Fin q) (ŷ : ℝ)
    (hlo : (node.yLower l₀ : ℝ) ≤ ŷ) (hhi : ŷ ≤ (node.yUpper l₀ : ℝ))
    (hnot : ∀ m : ℤ, (m : ℝ) ≠ ŷ) :
    1 ≤ nodeMeasure (node.branchYLeft l₀ ⌊ŷ⌋) ∧
      1 ≤ nodeMeasure (node.branchYRight l₀ ⌈ŷ⌉) ∧
      nodeMeasure (node.branchYLeft l₀ ⌊ŷ⌋) +
        nodeMeasure (node.branchYRight l₀ ⌈ŷ⌉) = nodeMeasure node := by
  obtain ⟨hyPos, haPos⟩ := node_pos_factors_of_lpFeasible node hfeas
  let K := (∏ l ∈ Finset.univ.erase l₀, (node.yUpper l + 1 - node.yLower l).toNat) *
    ∏ i : Fin n, ∏ s : Fin S, (node.subAlloc i s).card
  have hK_pos : 0 < K := Nat.mul_pos (nat_prod_pos _ _ fun l _ ↦ hyPos l)
    (nat_prod_pos _ _ fun i _ ↦ nat_prod_pos _ _ fun s _ ↦ haPos i s)
  have hparent : nodeMeasure node = (node.yUpper l₀ + 1 - node.yLower l₀).toNat * K := by
    rw [nodeMeasure_apply, prod_y_erase node.yLower node.yUpper l₀]; ring
  have hleft_eq : nodeMeasure (node.branchYLeft l₀ ⌊ŷ⌋) =
      (⌊ŷ⌋ + 1 - node.yLower l₀).toNat * K := by
    rw [nodeMeasure_apply]; simp only [BranchSubproblem.branchYLeft]
    rw [prod_y_erase _ _ l₀, Function.update_self, Finset.prod_congr rfl fun l hl ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]]; ring
  have hright_eq : nodeMeasure (node.branchYRight l₀ ⌈ŷ⌉) =
      (node.yUpper l₀ + 1 - ⌈ŷ⌉).toNat * K := by
    rw [nodeMeasure_apply]; simp only [BranchSubproblem.branchYRight]
    rw [prod_y_erase _ _ l₀, Function.update_self, Finset.prod_congr rfl fun l hl ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]]; ring
  have hfl_ge : node.yLower l₀ ≤ ⌊ŷ⌋ := Int.le_floor.mpr hlo
  have hcl_le : ⌈ŷ⌉ ≤ node.yUpper l₀ := Int.ceil_le.mpr hhi
  have hceil_eq : ⌈ŷ⌉ = ⌊ŷ⌋ + 1 := int_ceil_eq_floor_add_one hnot
  have hwL_pos : 0 < (⌊ŷ⌋ + 1 - node.yLower l₀).toNat := by omega
  have hwR_pos : 0 < (node.yUpper l₀ + 1 - ⌈ŷ⌉).toNat := by omega
  have hw_sum : (⌊ŷ⌋ + 1 - node.yLower l₀).toNat + (node.yUpper l₀ + 1 - ⌈ŷ⌉).toNat =
      (node.yUpper l₀ + 1 - node.yLower l₀).toNat := by omega
  rw [hleft_eq, hright_eq, hparent, ← Nat.add_mul, hw_sum]
  exact ⟨Nat.mul_pos hwL_pos hK_pos, Nat.mul_pos hwR_pos hK_pos, rfl⟩

private def nodeOtherAllocFactor {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (i₀ : Fin n) (s₀ : Fin S) : ℕ :=
  (∏ l : Fin q, (node.yUpper l + 1 - node.yLower l).toNat) *
    ((∏ i ∈ Finset.univ.erase i₀, ∏ s : Fin S, (node.subAlloc i s).card) *
      ∏ s ∈ Finset.univ.erase s₀, (node.subAlloc i₀ s).card)

private lemma nodeOtherAllocFactor_pos {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (hfeas : ∃ z yZ yR, IsNodeLPFeasible node z yZ yR) (i₀ : Fin n) (s₀ : Fin S) :
    0 < nodeOtherAllocFactor node i₀ s₀ := by
  obtain ⟨hyPos, haPos⟩ := node_pos_factors_of_lpFeasible node hfeas
  exact Nat.mul_pos (nat_prod_pos _ _ fun l _ ↦ hyPos l)
    (Nat.mul_pos (nat_prod_pos _ _ fun i _ ↦ nat_prod_pos _ _ fun s _ ↦ haPos i s)
      (nat_prod_pos _ _ fun s _ ↦ haPos i₀ s))

private lemma nodeMeasure_eq_mul_other {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (i₀ : Fin n) (s₀ : Fin S) :
    nodeMeasure node = (node.subAlloc i₀ s₀).card * nodeOtherAllocFactor node i₀ s₀ := by
  rw [nodeMeasure_apply, nodeOtherAllocFactor,
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ ∏ s : Fin S, (node.subAlloc i s).card)
      (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ (fun s ↦ (node.subAlloc i₀ s).card)
      (Finset.mem_univ s₀)]; ring

private lemma nodeMeasure_filterAlloc_eq_mul {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (i₀ : Fin n) (s₀ : Fin S) (pred : (Fin (d i₀ s₀) → ℝ) → Prop) [DecidablePred pred] :
    nodeMeasure (node.filterAlloc i₀ s₀ pred) =
      ((node.subAlloc i₀ s₀).filter pred).card * nodeOtherAllocFactor node i₀ s₀ := by
  rw [nodeMeasure_eq_mul_other (node.filterAlloc i₀ s₀ pred) i₀ s₀]
  simp only [BranchSubproblem.filterAlloc, filterSubAlloc_self, nodeOtherAllocFactor]
  congr 3
  · exact Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun s _ ↦ by
      rw [filterSubAlloc_of_ne node.subAlloc fun h ↦ (Finset.mem_erase.mp hi).1 h.1]
  · exact Finset.prod_congr rfl fun s hs ↦ by
      rw [filterSubAlloc_of_ne node.subAlloc fun h ↦ (Finset.mem_erase.mp hs).1 h.2]

private lemma nodeMeasure_bipartite_add {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (hfeas : ∃ z yZ yR, IsNodeLPFeasible node z yZ yR)
    (i₀ : Fin n) (s₀ : Fin S) (k₀ : Fin (d i₀ s₀)) (a : ℝ)
    (hfl : discreteFloor (node.subAlloc i₀ s₀) k₀ a < a)
    (hcl : a < discreteCeil (node.subAlloc i₀ s₀) k₀ a)
    (h₁ : ∃ b₁ ∈ node.subAlloc i₀ s₀, b₁ k₀ ≤ a)
    (h₂ : ∃ b₂ ∈ node.subAlloc i₀ s₀, a ≤ b₂ k₀) :
    let fl := discreteFloor (node.subAlloc i₀ s₀) k₀ a
    let cl := discreteCeil (node.subAlloc i₀ s₀) k₀ a
    1 ≤ nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦ b k₀ ≤ fl) ∧
      1 ≤ nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦ cl ≤ b k₀) ∧
      nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦ b k₀ ≤ fl) +
        nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦ cl ≤ b k₀) ≤ nodeMeasure node := by
  intro fl cl; have hK := nodeOtherAllocFactor_pos node hfeas i₀ s₀
  obtain ⟨b₁, hb₁, hba₁⟩ := h₁; obtain ⟨b₂, hb₂, hab₂⟩ := h₂
  have hcL : 0 < ((node.subAlloc i₀ s₀).filter fun b ↦ b k₀ ≤ fl).card :=
    Finset.card_pos.mpr ⟨b₁, Finset.mem_filter.mpr ⟨hb₁, le_discreteFloor_of_mem hb₁ hba₁⟩⟩
  have hcR : 0 < ((node.subAlloc i₀ s₀).filter fun b ↦ cl ≤ b k₀).card :=
    Finset.card_pos.mpr ⟨b₂, Finset.mem_filter.mpr ⟨hb₂, discreteCeil_le_of_mem hb₂ hab₂⟩⟩
  have hcard_le : ((node.subAlloc i₀ s₀).filter fun b ↦ b k₀ ≤ fl).card +
      ((node.subAlloc i₀ s₀).filter fun b ↦ cl ≤ b k₀).card ≤ (node.subAlloc i₀ s₀).card := by
    rw [← Finset.card_union_of_disjoint (disjoint_filter_le_discreteFloor_ge_discreteCeil
      (node.subAlloc i₀ s₀) k₀ a (hfl.trans hcl))]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  rw [nodeMeasure_filterAlloc_eq_mul, nodeMeasure_filterAlloc_eq_mul,
    nodeMeasure_eq_mul_other node i₀ s₀, ← Nat.add_mul]
  exact ⟨Nat.mul_pos hcL hK, Nat.mul_pos hcR hK, Nat.mul_le_mul_right _ hcard_le⟩

private lemma nodeMeasure_tripartite_add {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (hfeas : ∃ z yZ yR, IsNodeLPFeasible node z yZ yR)
    (i₀ : Fin n) (s₀ : Fin S) (k₀ : Fin (d i₀ s₀)) (a : ℝ)
    (h₁ : ∃ b₁ ∈ node.subAlloc i₀ s₀, b₁ k₀ < a)
    (h₂ : ∃ b₂ ∈ node.subAlloc i₀ s₀, a < b₂ k₀) :
    1 ≤ nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦ b k₀ < a) ∧
      1 ≤ nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦ a < b k₀) ∧
      nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦ b k₀ < a) +
        nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦ b k₀ = a) +
        nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦ a < b k₀) = nodeMeasure node := by
  have hK := nodeOtherAllocFactor_pos node hfeas i₀ s₀
  obtain ⟨b₁, hb₁, hba₁⟩ := h₁; obtain ⟨b₂, hb₂, hab₂⟩ := h₂
  let S_L := (node.subAlloc i₀ s₀).filter fun b ↦ b k₀ < a
  let S_M := (node.subAlloc i₀ s₀).filter fun b ↦ b k₀ = a
  let S_R := (node.subAlloc i₀ s₀).filter fun b ↦ a < b k₀
  have hcL : 0 < S_L.card := Finset.card_pos.mpr ⟨b₁, Finset.mem_filter.mpr ⟨hb₁, hba₁⟩⟩
  have hcR : 0 < S_R.card := Finset.card_pos.mpr ⟨b₂, Finset.mem_filter.mpr ⟨hb₂, hab₂⟩⟩
  have hdisjLM : Disjoint S_L S_M := Finset.disjoint_left.mpr fun b h1 h2 ↦
    ne_of_lt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hdisjLR : Disjoint (S_L ∪ S_M) S_R := Finset.disjoint_left.mpr fun b h1 h2 ↦ by
    have hgt := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hL | hM
    · linarith [(Finset.mem_filter.mp hL).2]
    · linarith [(Finset.mem_filter.mp hM).2]
  have hunion : S_L ∪ S_M ∪ S_R = node.subAlloc i₀ s₀ := by
    ext b; simp only [S_L, S_M, S_R, Finset.mem_union, Finset.mem_filter]
    refine ⟨by rintro ((⟨hb, _⟩ | ⟨hb, _⟩) | ⟨hb, _⟩) <;> exact hb, fun hb ↦ ?_⟩
    rcases lt_trichotomy (b k₀) a with h | h | h
    · exact Or.inl (Or.inl ⟨hb, h⟩)
    · exact Or.inl (Or.inr ⟨hb, h⟩)
    · exact Or.inr ⟨hb, h⟩
  have hcard_sum : S_L.card + S_M.card + S_R.card = (node.subAlloc i₀ s₀).card := by
    rw [← Finset.card_union_of_disjoint hdisjLM, ← Finset.card_union_of_disjoint hdisjLR, hunion]
  rw [nodeMeasure_filterAlloc_eq_mul, nodeMeasure_filterAlloc_eq_mul,
    nodeMeasure_filterAlloc_eq_mul, nodeMeasure_eq_mul_other node i₀ s₀,
    ← Nat.add_mul, ← Nat.add_mul, hcard_sum]
  exact ⟨Nat.mul_pos hcL hK, Nat.mul_pos hcR hK, rfl⟩

/-- Strict termination measure decrease along integer `y`-variable branching. -/
theorem nodeMeasure_strict_decrease_y {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (hfeas : ∃ z yZ yR, IsNodeLPFeasible node z yZ yR) (l₀ : Fin q) (ŷ : ℝ)
    (hlo : (node.yLower l₀ : ℝ) ≤ ŷ) (hhi : ŷ ≤ (node.yUpper l₀ : ℝ))
    (hnot : ∀ m : ℤ, (m : ℝ) ≠ ŷ) :
    nodeMeasure (node.branchYLeft l₀ ⌊ŷ⌋) < nodeMeasure node ∧
      nodeMeasure (node.branchYRight l₀ ⌈ŷ⌉) < nodeMeasure node := by
  obtain ⟨hL, hR, hsum⟩ := nodeMeasure_branchY_add node hfeas l₀ ŷ hlo hhi hnot; omega

/-- Strict termination measure decrease along discrete natural-variable bi-partite branching. -/
theorem nodeMeasure_strict_decrease_bipartite {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (hfeas : ∃ z yZ yR, IsNodeLPFeasible node z yZ yR)
    (i₀ : Fin n) (s₀ : Fin S) (k₀ : Fin (d i₀ s₀)) (a : ℝ)
    (hfl : discreteFloor (node.subAlloc i₀ s₀) k₀ a < a)
    (hcl : a < discreteCeil (node.subAlloc i₀ s₀) k₀ a)
    (h₁ : ∃ b₁ ∈ node.subAlloc i₀ s₀, b₁ k₀ ≤ a)
    (h₂ : ∃ b₂ ∈ node.subAlloc i₀ s₀, a ≤ b₂ k₀) :
    nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦
        b k₀ ≤ discreteFloor (node.subAlloc i₀ s₀) k₀ a) < nodeMeasure node ∧
      nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦
        discreteCeil (node.subAlloc i₀ s₀) k₀ a ≤ b k₀) < nodeMeasure node := by
  obtain ⟨hL, hR, hsum⟩ := nodeMeasure_bipartite_add node hfeas i₀ s₀ k₀ a hfl hcl h₁ h₂; omega

/-- Strict termination measure decrease along tri-partite plan branching. -/
theorem nodeMeasure_strict_decrease_tripartite {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (hfeas : ∃ z yZ yR, IsNodeLPFeasible node z yZ yR)
    (i₀ : Fin n) (s₀ : Fin S) (k₀ : Fin (d i₀ s₀)) (a : ℝ)
    (h₁ : ∃ b₁ ∈ node.subAlloc i₀ s₀, b₁ k₀ < a)
    (h₂ : ∃ b₂ ∈ node.subAlloc i₀ s₀, a < b₂ k₀) :
    nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦ b k₀ < a) < nodeMeasure node ∧
      nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦ b k₀ = a) < nodeMeasure node ∧
      nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦ a < b k₀) < nodeMeasure node := by
  obtain ⟨hL, hR, hsum⟩ := nodeMeasure_tripartite_add node hfeas i₀ s₀ k₀ a h₁ h₂; omega

/-- **Strict termination measure decrease** across integer `y`, bi-partite, and tri-partite
branching rules. -/
theorem nodeMeasure_strict_decrease {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (hfeas : ∃ z yZ yR, IsNodeLPFeasible node z yZ yR) :
    (∀ (l₀ : Fin q) (ŷ : ℝ),
      (node.yLower l₀ : ℝ) ≤ ŷ → ŷ ≤ (node.yUpper l₀ : ℝ) → (∀ m : ℤ, (m : ℝ) ≠ ŷ) →
      nodeMeasure (node.branchYLeft l₀ ⌊ŷ⌋) < nodeMeasure node ∧
        nodeMeasure (node.branchYRight l₀ ⌈ŷ⌉) < nodeMeasure node) ∧
    (∀ (i₀ : Fin n) (s₀ : Fin S) (k₀ : Fin (d i₀ s₀)) (a : ℝ),
      discreteFloor (node.subAlloc i₀ s₀) k₀ a < a →
      a < discreteCeil (node.subAlloc i₀ s₀) k₀ a →
      (∃ b₁ ∈ node.subAlloc i₀ s₀, b₁ k₀ ≤ a) →
      (∃ b₂ ∈ node.subAlloc i₀ s₀, a ≤ b₂ k₀) →
      nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦
          b k₀ ≤ discreteFloor (node.subAlloc i₀ s₀) k₀ a) < nodeMeasure node ∧
        nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦
          discreteCeil (node.subAlloc i₀ s₀) k₀ a ≤ b k₀) < nodeMeasure node) ∧
    (∀ (i₀ : Fin n) (s₀ : Fin S) (k₀ : Fin (d i₀ s₀)) (a : ℝ),
      (∃ b₁ ∈ node.subAlloc i₀ s₀, b₁ k₀ < a) →
      (∃ b₂ ∈ node.subAlloc i₀ s₀, a < b₂ k₀) →
      nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦ b k₀ < a) < nodeMeasure node ∧
        nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦ b k₀ = a) < nodeMeasure node ∧
        nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦ a < b k₀) < nodeMeasure node) :=
  ⟨fun l₀ ŷ hlo hhi hnot ↦ nodeMeasure_strict_decrease_y node hfeas l₀ ŷ hlo hhi hnot,
   fun i₀ s₀ k₀ a hfl hcl h₁ h₂ ↦
     nodeMeasure_strict_decrease_bipartite node hfeas i₀ s₀ k₀ a hfl hcl h₁ h₂,
   fun i₀ s₀ k₀ a h₁ h₂ ↦
     nodeMeasure_strict_decrease_tripartite node hfeas i₀ s₀ k₀ a h₁ h₂⟩

private lemma isNodeIntFeasible_branchY_iff {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (l₀ : Fin q) (ŷ : ℝ) (hlo : (node.yLower l₀ : ℝ) ≤ ŷ) (hhi : ŷ ≤ (node.yUpper l₀ : ℝ))
    (hnot : ∀ m : ℤ, (m : ℝ) ≠ ŷ)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℤ) (yR : Fin r → ℝ) :
    IsNodeIntFeasible node z yZ yR ↔
      IsNodeIntFeasible (node.branchYLeft l₀ ⌊ŷ⌋) z yZ yR ∨
        IsNodeIntFeasible (node.branchYRight l₀ ⌈ŷ⌉) z yZ yR := by
  have hceil : ⌈ŷ⌉ = ⌊ŷ⌋ + 1 := int_ceil_eq_floor_add_one hnot
  simp only [isNodeIntFeasible_iff, isNodeLPFeasible_iff]; constructor
  · rintro ⟨⟨hz, hy⟩, hbin⟩; rcases le_or_gt (yZ l₀) ⌊ŷ⌋ with hle | hgt
    · refine Or.inl ⟨⟨hz, fun l ↦ ?_⟩, hbin⟩
      by_cases hl : l = l₀
      · subst hl; simp only [BranchSubproblem.branchYLeft, Function.update_self]
        exact ⟨(hy l).1, Int.cast_le.mpr hle⟩
      · simp only [BranchSubproblem.branchYLeft, Function.update_of_ne hl]; exact hy l
    · have hge : ⌈ŷ⌉ ≤ yZ l₀ := by omega
      refine Or.inr ⟨⟨hz, fun l ↦ ?_⟩, hbin⟩
      by_cases hl : l = l₀
      · subst hl; simp only [BranchSubproblem.branchYRight, Function.update_self]
        exact ⟨Int.cast_le.mpr hge, (hy l).2⟩
      · simp only [BranchSubproblem.branchYRight, Function.update_of_ne hl]; exact hy l
  · rintro (⟨⟨hz, hy⟩, hbin⟩ | ⟨⟨hz, hy⟩, hbin⟩) <;> refine ⟨⟨hz, fun l ↦ ?_⟩, hbin⟩
    · by_cases hl : l = l₀
      · subst hl; have hb := hy l
        simp only [BranchSubproblem.branchYLeft, Function.update_self] at hb
        exact ⟨hb.1, hb.2.trans ((Int.floor_le ŷ).trans hhi)⟩
      · have hb := hy l; simp only [BranchSubproblem.branchYLeft, Function.update_of_ne hl] at hb
        exact hb
    · by_cases hl : l = l₀
      · subst hl; have hb := hy l
        simp only [BranchSubproblem.branchYRight, Function.update_self] at hb
        exact ⟨(hlo.trans (Int.le_ceil ŷ)).trans hb.1, hb.2⟩
      · have hb := hy l; simp only [BranchSubproblem.branchYRight, Function.update_of_ne hl] at hb
        exact hb

private lemma isNodeIntFeasible_bipartite_iff {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (i₀ : Fin n) (s₀ : Fin S) (k₀ : Fin (d i₀ s₀)) (a : ℝ)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℤ) (yR : Fin r → ℝ) :
    let fl := discreteFloor (node.subAlloc i₀ s₀) k₀ a
    let cl := discreteCeil (node.subAlloc i₀ s₀) k₀ a
    IsNodeIntFeasible node z yZ yR ↔
      IsNodeIntFeasible (node.filterAlloc i₀ s₀ fun b ↦ b k₀ ≤ fl) z yZ yR ∨
        IsNodeIntFeasible (node.filterAlloc i₀ s₀ fun b ↦ cl ≤ b k₀) z yZ yR := by
  intro fl cl; simp only [isNodeIntFeasible_iff, isNodeLPFeasible_iff]; constructor
  · rintro ⟨⟨hz, hy⟩, hbin⟩
    obtain ⟨pStar, hpStar_one, hpStar_uniq⟩ := exists_unique_plan_of_isMasterIntFeasible
      (isMasterIntFeasible_iff.mpr ⟨hz.to_isMasterLPFeasible, hbin⟩) i₀
    have hpStar_zero : ∀ q ≠ pStar, z i₀ q = 0 := fun q hne ↦
      (hbin i₀ q).resolve_right fun hq1 ↦ hne (hpStar_uniq q hq1)
    have hpStar_mem : pStar ∈ subAllocPlans P node.subAlloc i₀ := by
      by_contra hnot; have hz0 := hz.eq_zero_of_not_mem hnot; linarith
    have hmem : (pStar s₀).1 ∈ ((node.subAlloc i₀ s₀).filter fun c ↦ c k₀ ≤ fl) ∪
        ((node.subAlloc i₀ s₀).filter fun c ↦ cl ≤ c k₀) :=
      (filter_le_discreteFloor_union_ge_discreteCeil (node.subAlloc i₀ s₀) k₀ a).symm ▸
        mem_subAllocPlans_iff.mp hpStar_mem s₀
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact Or.inl ⟨⟨isRestrictedLPFeasible_filterSubAlloc_of_unique_plan
        hz hpStar_one hpStar_zero (Finset.mem_filter.mp h1).2, hy⟩, hbin⟩
    · exact Or.inr ⟨⟨isRestrictedLPFeasible_filterSubAlloc_of_unique_plan
        hz hpStar_one hpStar_zero (Finset.mem_filter.mp h2).2, hy⟩, hbin⟩
  · rintro (⟨⟨hz, hy⟩, hbin⟩ | ⟨⟨hz, hy⟩, hbin⟩) <;>
      exact ⟨⟨hz.mono (subAllocPlans_mono P fun i s ↦
        filterSubAlloc_subset node.subAlloc i₀ s₀ _ i s), hy⟩, hbin⟩

private lemma isNodeIntFeasible_tripartite_iff {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (i₀ : Fin n) (s₀ : Fin S) (k₀ : Fin (d i₀ s₀)) (xk : ℝ)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℤ) (yR : Fin r → ℝ) :
    IsNodeIntFeasible node z yZ yR ↔
      IsNodeIntFeasible (node.filterAlloc i₀ s₀ fun b ↦ b k₀ < xk) z yZ yR ∨
        IsNodeIntFeasible (node.filterAlloc i₀ s₀ fun b ↦ b k₀ = xk) z yZ yR ∨
        IsNodeIntFeasible (node.filterAlloc i₀ s₀ fun b ↦ xk < b k₀) z yZ yR := by
  simp only [isNodeIntFeasible_iff, isNodeLPFeasible_iff]; constructor
  · rintro ⟨⟨hz, hy⟩, hbin⟩
    rcases (tripartite_partition_intFeasible P node.subAlloc i₀ s₀ k₀ xk hbin).mp hz with
      hL | hM | hR
    · exact Or.inl ⟨⟨hL, hy⟩, hbin⟩
    · exact Or.inr (Or.inl ⟨⟨hM, hy⟩, hbin⟩)
    · exact Or.inr (Or.inr ⟨⟨hR, hy⟩, hbin⟩)
  · rintro (⟨⟨hz, hy⟩, hbin⟩ | ⟨⟨hz, hy⟩, hbin⟩ | ⟨⟨hz, hy⟩, hbin⟩)
    · exact ⟨⟨(tripartite_partition_intFeasible P node.subAlloc i₀ s₀ k₀ xk hbin).mpr
        (Or.inl hz), hy⟩, hbin⟩
    · exact ⟨⟨(tripartite_partition_intFeasible P node.subAlloc i₀ s₀ k₀ xk hbin).mpr
        (Or.inr (Or.inl hz)), hy⟩, hbin⟩
    · exact ⟨⟨(tripartite_partition_intFeasible P node.subAlloc i₀ s₀ k₀ xk hbin).mpr
        (Or.inr (Or.inr hz)), hy⟩, hbin⟩

/-- Select the better of two optional incumbent branch-and-price solutions by `masterObjective`. -/
noncomputable def combineOptSolutions {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) :
    Option (BranchSolution P) → Option (BranchSolution P) → Option (BranchSolution P)
  | none, b => b
  | a, none => a
  | some a, some b =>
      if masterObjective P a.z (fun l ↦ (a.yZ l : ℝ)) a.yR ≤
          masterObjective P b.z (fun l ↦ (b.yZ l : ℝ)) b.yR
      then some a else some b

private def IsPredOptResult {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d)
    (pred : (∀ i, SegmentPlan (P.allocSet i) → ℝ) → (Fin q → ℤ) → (Fin r → ℝ) → Prop) :
    Option (BranchSolution P) → Prop
  | some sol =>
      pred sol.z sol.yZ sol.yR ∧
        ∀ z' yZ' yR', pred z' yZ' yR' →
          masterObjective P sol.z (fun l ↦ (sol.yZ l : ℝ)) sol.yR ≤
            masterObjective P z' (fun l ↦ (yZ' l : ℝ)) yR'
  | none => ¬ ∃ z yZ yR, pred z yZ yR

private abbrev IsNodeOptResult {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P) :
    Option (BranchSolution P) → Prop :=
  IsPredOptResult P (IsNodeIntFeasible node)

private lemma isPredOptResult_combine_two {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d)
    (pred₁ pred₂ : (∀ i, SegmentPlan (P.allocSet i) → ℝ) → (Fin q → ℤ) → (Fin r → ℝ) → Prop)
    {res₁ res₂ : Option (BranchSolution P)}
    (h₁ : IsPredOptResult P pred₁ res₁) (h₂ : IsPredOptResult P pred₂ res₂) :
    IsPredOptResult P (fun z yZ yR ↦ pred₁ z yZ yR ∨ pred₂ z yZ yR)
      (combineOptSolutions P res₁ res₂) := by
  cases res₁ with
  | none =>
    cases res₂ with
    | none =>
      simp only [combineOptSolutions, IsPredOptResult] at h₁ h₂ ⊢
      rintro ⟨z, yZ, yR, hz1 | hz2⟩; exacts [h₁ ⟨z, yZ, yR, hz1⟩, h₂ ⟨z, yZ, yR, hz2⟩]
    | some b =>
      simp only [combineOptSolutions, IsPredOptResult] at h₁ h₂ ⊢
      refine ⟨Or.inr h₂.1, fun z' yZ' yR' hz' ↦ ?_⟩
      rcases hz' with hz1 | hz2; exacts [absurd ⟨z', yZ', yR', hz1⟩ h₁, h₂.2 z' yZ' yR' hz2]
  | some a =>
    cases res₂ with
    | none =>
      simp only [combineOptSolutions, IsPredOptResult] at h₁ h₂ ⊢
      refine ⟨Or.inl h₁.1, fun z' yZ' yR' hz' ↦ ?_⟩
      rcases hz' with hz1 | hz2; exacts [h₁.2 z' yZ' yR' hz1, absurd ⟨z', yZ', yR', hz2⟩ h₂]
    | some b =>
      simp only [combineOptSolutions, IsPredOptResult] at h₁ h₂ ⊢
      split_ifs with hle
      · refine ⟨Or.inl h₁.1, fun z' yZ' yR' hz' ↦ ?_⟩
        rcases hz' with hz1 | hz2; exacts [h₁.2 z' yZ' yR' hz1, hle.trans (h₂.2 z' yZ' yR' hz2)]
      · have hle' := le_of_not_ge hle; refine ⟨Or.inr h₂.1, fun z' yZ' yR' hz' ↦ ?_⟩
        rcases hz' with hz1 | hz2; exacts [hle'.trans (h₁.2 z' yZ' yR' hz1), h₂.2 z' yZ' yR' hz2]

private lemma isNodeOptResult_combine_two {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node child₁ child₂ : BranchSubproblem P)
    (hpart : ∀ z yZ yR,
      IsNodeIntFeasible node z yZ yR ↔
        IsNodeIntFeasible child₁ z yZ yR ∨ IsNodeIntFeasible child₂ z yZ yR)
    {res₁ res₂ : Option (BranchSolution P)}
    (h₁ : IsNodeOptResult child₁ res₁) (h₂ : IsNodeOptResult child₂ res₂) :
    IsNodeOptResult node (combineOptSolutions P res₁ res₂) := by
  have heq : (fun z yZ yR ↦ IsNodeIntFeasible child₁ z yZ yR ∨
      IsNodeIntFeasible child₂ z yZ yR) = IsNodeIntFeasible node :=
    funext fun z ↦ funext fun yZ ↦ funext fun yR ↦ propext (hpart z yZ yR).symm
  change IsPredOptResult P (IsNodeIntFeasible node) _; rw [← heq]
  exact isPredOptResult_combine_two P (IsNodeIntFeasible child₁) (IsNodeIntFeasible child₂) h₁ h₂

private lemma isNodeOptResult_combine_three {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node child₁ child₂ child₃ : BranchSubproblem P)
    (hpart : ∀ z yZ yR,
      IsNodeIntFeasible node z yZ yR ↔
        IsNodeIntFeasible child₁ z yZ yR ∨
        IsNodeIntFeasible child₂ z yZ yR ∨
        IsNodeIntFeasible child₃ z yZ yR)
    {res₁ res₂ res₃ : Option (BranchSolution P)}
    (h₁ : IsNodeOptResult child₁ res₁) (h₂ : IsNodeOptResult child₂ res₂)
    (h₃ : IsNodeOptResult child₃ res₃) :
    IsNodeOptResult node (combineOptSolutions P res₁ (combineOptSolutions P res₂ res₃)) := by
  have heq : (fun z yZ yR ↦ IsNodeIntFeasible child₁ z yZ yR ∨
      (IsNodeIntFeasible child₂ z yZ yR ∨ IsNodeIntFeasible child₃ z yZ yR)) =
      IsNodeIntFeasible node :=
    funext fun z ↦ funext fun yZ ↦ funext fun yR ↦ propext (hpart z yZ yR).symm
  change IsPredOptResult P (IsNodeIntFeasible node) _; rw [← heq]
  exact isPredOptResult_combine_two P (IsNodeIntFeasible child₁)
    (fun z yZ yR ↦ IsNodeIntFeasible child₂ z yZ yR ∨ IsNodeIntFeasible child₃ z yZ yR)
    h₁ (isPredOptResult_combine_two P (IsNodeIntFeasible child₂) (IsNodeIntFeasible child₃) h₂ h₃)

private lemma pow3_add_two_le {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ m) :
    1 + 3 ^ a + 3 ^ b ≤ 3 ^ m := by
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le'
    (show 3 ≤ 3 ^ a by simpa using Nat.pow_le_pow_right (by omega) ha)
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le'
    (show 3 ≤ 3 ^ b by simpa using Nat.pow_le_pow_right (by omega) hb)
  exact (show 1 + 3 ^ a + 3 ^ b ≤ 3 ^ (a + b) by rw [pow_add, hx, hy]; nlinarith).trans
    (Nat.pow_le_pow_right (by omega) hab)

private lemma pow3_add_three_le {a b c m : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (habc : a + b + c ≤ m) :
    1 + 3 ^ a + 3 ^ b + 3 ^ c ≤ 3 ^ m := by
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le'
    (show 3 ≤ 3 ^ a by simpa using Nat.pow_le_pow_right (by omega) ha)
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_pow b 3 (by omega))
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le'
    (show 3 ≤ 3 ^ c by simpa using Nat.pow_le_pow_right (by omega) hc)
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le' (show x + y + 3 ≤ (x + 3) * (y + 1) by nlinarith)
  exact (show 1 + 3 ^ a + 3 ^ b + 3 ^ c ≤ 3 ^ (a + b + c) by
    rw [pow_add, pow_add, hx, hy, hz, hw]; nlinarith).trans (Nat.pow_le_pow_right (by omega) habc)

private lemma exists_le_and_ge_of_isNodeLPFeasible {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {node : BranchSubproblem P}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsNodeLPFeasible node z yZ yR) (i₀ : Fin n) (s₀ : Fin S) (k₀ : Fin (d i₀ s₀)) :
    (∃ b₁ ∈ node.subAlloc i₀ s₀, b₁ k₀ ≤ naturalAlloc P z i₀ s₀ k₀) ∧
      (∃ b₂ ∈ node.subAlloc i₀ s₀, naturalAlloc P z i₀ s₀ k₀ ≤ b₂ k₀) := by
  let S_plans := subAllocPlans P node.subAlloc i₀; let xk := naturalAlloc P z i₀ s₀ k₀
  have hsum1 : ∑ p ∈ S_plans, z i₀ p = 1 := hz.isRestrictedLPFeasible.sum_subPlans_eq_one i₀
  have hnat := naturalAlloc_eq_sum_subPlans P
    (fun _ _ hp ↦ hz.isRestrictedLPFeasible.eq_zero_of_not_mem hp) i₀ s₀ k₀
  obtain ⟨p₀, hp₀_mem, hp₀_pos⟩ := exists_pos_in_subPlans hz.isRestrictedLPFeasible i₀
  refine ⟨?_, ?_⟩
  · by_contra hnone; push Not at hnone
    have hgt : ∀ p ∈ S_plans, xk < (p s₀).1 k₀ := fun p hp ↦
      hnone (p s₀).1 (mem_subAllocPlans_iff.mp hp s₀)
    have hsum_lt := Finset.sum_lt_sum
      (fun p hp ↦ mul_le_mul_of_nonneg_left (hgt p hp).le (hz.isRestrictedLPFeasible.nonneg i₀ p))
      ⟨p₀, hp₀_mem, mul_lt_mul_of_pos_left (hgt p₀ hp₀_mem) hp₀_pos⟩
    have hlhs : (∑ p ∈ S_plans, z i₀ p * xk) = xk := by rw [← Finset.sum_mul, hsum1, one_mul]
    linarith
  · by_contra hnone; push Not at hnone
    have hlt : ∀ p ∈ S_plans, (p s₀).1 k₀ < xk := fun p hp ↦
      hnone (p s₀).1 (mem_subAllocPlans_iff.mp hp s₀)
    have hsum_lt := Finset.sum_lt_sum
      (fun p hp ↦ mul_le_mul_of_nonneg_left (hlt p hp).le (hz.isRestrictedLPFeasible.nonneg i₀ p))
      ⟨p₀, hp₀_mem, mul_lt_mul_of_pos_left (hlt p₀ hp₀_mem) hp₀_pos⟩
    have hrhs : (∑ p ∈ S_plans, z i₀ p * xk) = xk := by rw [← Finset.sum_mul, hsum1, one_mul]
    linarith

private lemma isNodeLPFeasible_of_branchYLeft {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {node : BranchSubproblem P}
    {l₀ : Fin q} {ŷ : ℝ} (hhi : ŷ ≤ (node.yUpper l₀ : ℝ))
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsNodeLPFeasible (node.branchYLeft l₀ ⌊ŷ⌋) z yZ yR) :
    IsNodeLPFeasible node z yZ yR := by
  rw [isNodeLPFeasible_iff] at hz ⊢; refine ⟨hz.1, fun l ↦ ?_⟩; by_cases hl : l = l₀
  · subst hl; have hb := hz.2 l
    simp only [BranchSubproblem.branchYLeft, Function.update_self] at hb
    exact ⟨hb.1, hb.2.trans ((Int.floor_le ŷ).trans hhi)⟩
  · have hb := hz.2 l; simp only [BranchSubproblem.branchYLeft, Function.update_of_ne hl] at hb
    exact hb

private lemma isNodeLPFeasible_of_branchYRight {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {node : BranchSubproblem P}
    {l₀ : Fin q} {ŷ : ℝ} (hlo : (node.yLower l₀ : ℝ) ≤ ŷ)
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsNodeLPFeasible (node.branchYRight l₀ ⌈ŷ⌉) z yZ yR) :
    IsNodeLPFeasible node z yZ yR := by
  rw [isNodeLPFeasible_iff] at hz ⊢; refine ⟨hz.1, fun l ↦ ?_⟩; by_cases hl : l = l₀
  · subst hl; have hb := hz.2 l
    simp only [BranchSubproblem.branchYRight, Function.update_self] at hb
    exact ⟨(hlo.trans (Int.le_ceil ŷ)).trans hb.1, hb.2⟩
  · have hb := hz.2 l; simp only [BranchSubproblem.branchYRight, Function.update_of_ne hl] at hb
    exact hb

private lemma isNodeLPFeasible_of_filterAlloc {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {node : BranchSubproblem P}
    {i₀ : Fin n} {s₀ : Fin S} {pred : (Fin (d i₀ s₀) → ℝ) → Prop} [DecidablePred pred]
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsNodeLPFeasible (node.filterAlloc i₀ s₀ pred) z yZ yR) :
    IsNodeLPFeasible node z yZ yR := by
  rw [isNodeLPFeasible_iff] at hz ⊢
  exact ⟨hz.1.mono (subAllocPlans_mono P fun i s ↦
    filterSubAlloc_subset node.subAlloc i₀ s₀ pred i s), hz.2⟩

private lemma branchY_dec {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {node : BranchSubproblem P}
    (hOpt : ∃ z yZ yR, IsNodeLPOptimal node z yZ yR)
    (hY : ∃ l : Fin q, ∀ m : ℤ, (m : ℝ) ≠ Classical.choose (Classical.choose_spec hOpt) l) :
    let yZ := Classical.choose (Classical.choose_spec hOpt); let l₀ := Classical.choose hY
    nodeMeasure (node.branchYLeft l₀ ⌊yZ l₀⌋) < nodeMeasure node ∧
      nodeMeasure (node.branchYRight l₀ ⌈yZ l₀⌉) < nodeMeasure node := by
  have hzOpt := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hOpt))
  have hb := (isNodeLPOptimal_iff.mp hzOpt).1.y_bounds (Classical.choose hY)
  exact nodeMeasure_strict_decrease_y node ⟨_, _, _, (isNodeLPOptimal_iff.mp hzOpt).1⟩ _ _
    hb.1 hb.2 (Classical.choose_spec hY)

private lemma bipartite_dec {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {node : BranchSubproblem P}
    (hOpt : ∃ z yZ yR, IsNodeLPOptimal node z yZ yR)
    (hAlloc : ∃ (i : Fin n) (s : Fin S) (k : Fin (d i s)),
      discreteFloor (node.subAlloc i s) k (naturalAlloc P (Classical.choose hOpt) i s k) <
        naturalAlloc P (Classical.choose hOpt) i s k ∧
      naturalAlloc P (Classical.choose hOpt) i s k <
        discreteCeil (node.subAlloc i s) k (naturalAlloc P (Classical.choose hOpt) i s k)) :
    let z := Classical.choose hOpt; let i₀ := Classical.choose hAlloc
    let s₀ := Classical.choose (Classical.choose_spec hAlloc)
    let k₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hAlloc))
    let xk := naturalAlloc P z i₀ s₀ k₀
    nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦
        b k₀ ≤ discreteFloor (node.subAlloc i₀ s₀) k₀ xk) < nodeMeasure node ∧
      nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦
        discreteCeil (node.subAlloc i₀ s₀) k₀ xk ≤ b k₀) < nodeMeasure node := by
  have hzOpt := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hOpt))
  have hk₀ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hAlloc))
  have h12 := exists_le_and_ge_of_isNodeLPFeasible (isNodeLPOptimal_iff.mp hzOpt).1
    (Classical.choose hAlloc) (Classical.choose (Classical.choose_spec hAlloc))
    (Classical.choose (Classical.choose_spec (Classical.choose_spec hAlloc)))
  exact nodeMeasure_strict_decrease_bipartite node ⟨_, _, _, (isNodeLPOptimal_iff.mp hzOpt).1⟩
    _ _ _ _ hk₀.1 hk₀.2 h12.1 h12.2

private lemma tripartite_dec_witness {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {node : BranchSubproblem P}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hzOpt : IsNodeLPOptimal node z yZ yR) {i₀ : Fin n} {s₀ : Fin S} {k₀ : Fin (d i₀ s₀)}
    {p₀ : SegmentPlan (P.allocSet i₀)} (hp₀ : 0 < z i₀ p₀)
    (hne : (p₀ s₀).1 k₀ ≠ ∑ p : SegmentPlan (P.allocSet i₀), z i₀ p * (p s₀).1 k₀) :
    let xk := naturalAlloc P z i₀ s₀ k₀
    (∃ b₁ ∈ node.subAlloc i₀ s₀, b₁ k₀ < xk) ∧ (∃ b₂ ∈ node.subAlloc i₀ s₀, xk < b₂ k₀) ∧
      nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦ b k₀ < xk) < nodeMeasure node ∧
      nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦ b k₀ = xk) < nodeMeasure node ∧
      nodeMeasure (node.filterAlloc i₀ s₀ fun b ↦ xk < b k₀) < nodeMeasure node := by
  have hzFeas := (isNodeLPOptimal_iff.mp hzOpt).1
  rw [← naturalAlloc_apply P z i₀ s₀ k₀] at hne
  have h12 := exists_active_lt_and_gt_in_subAlloc hzFeas.isRestrictedLPFeasible hp₀ hne
  have hb₁ : ∃ b₁ ∈ node.subAlloc i₀ s₀, b₁ k₀ < naturalAlloc P z i₀ s₀ k₀ :=
    ⟨_, mem_subAllocPlans_iff.mp h12.1.choose_spec.1 s₀, h12.1.choose_spec.2.2⟩
  have hb₂ : ∃ b₂ ∈ node.subAlloc i₀ s₀, naturalAlloc P z i₀ s₀ k₀ < b₂ k₀ :=
    ⟨_, mem_subAllocPlans_iff.mp h12.2.choose_spec.1 s₀, h12.2.choose_spec.2.2⟩
  exact ⟨hb₁, hb₂,
    nodeMeasure_strict_decrease_tripartite node ⟨_, _, _, hzFeas⟩ _ _ _ _ hb₁ hb₂⟩

/-- Well-founded tri-partite branch-and-price solver returning `(solution?, exploredNodes)`. -/
noncomputable def branchAndPriceSolveWithCount {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P) :
    Option (BranchSolution P) × ℕ :=
  @dite _ (∃ z yZ yR, IsNodeLPOptimal node z yZ yR) (Classical.propDecidable _)
    (fun hOpt ↦
      let z := Classical.choose hOpt
      let yZ := Classical.choose (Classical.choose_spec hOpt)
      let yR := Classical.choose (Classical.choose_spec (Classical.choose_spec hOpt))
      @dite _ (∃ l : Fin q, ∀ m : ℤ, (m : ℝ) ≠ yZ l) (Classical.propDecidable _)
        (fun hY ↦
          let l₀ := Classical.choose hY
          let leftRes := branchAndPriceSolveWithCount (node.branchYLeft l₀ ⌊yZ l₀⌋)
          let rightRes := branchAndPriceSolveWithCount (node.branchYRight l₀ ⌈yZ l₀⌉)
          (combineOptSolutions P leftRes.1 rightRes.1, 1 + leftRes.2 + rightRes.2))
        (fun hNoY ↦
          @dite _ (∃ (i : Fin n) (s : Fin S) (k : Fin (d i s)),
              discreteFloor (node.subAlloc i s) k (naturalAlloc P z i s k) <
                naturalAlloc P z i s k ∧
              naturalAlloc P z i s k <
                discreteCeil (node.subAlloc i s) k (naturalAlloc P z i s k))
            (Classical.propDecidable _)
            (fun hAlloc ↦
              let i₀ := Classical.choose hAlloc
              let s₀ := Classical.choose (Classical.choose_spec hAlloc)
              let k₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hAlloc))
              let xk := naturalAlloc P z i₀ s₀ k₀
              let fl := discreteFloor (node.subAlloc i₀ s₀) k₀ xk
              let cl := discreteCeil (node.subAlloc i₀ s₀) k₀ xk
              let leftRes := branchAndPriceSolveWithCount
                (node.filterAlloc i₀ s₀ fun b ↦ b k₀ ≤ fl)
              let rightRes := branchAndPriceSolveWithCount
                (node.filterAlloc i₀ s₀ fun b ↦ cl ≤ b k₀)
              (combineOptSolutions P leftRes.1 rightRes.1, 1 + leftRes.2 + rightRes.2))
            (fun _ ↦
              @dite _ (∃ (i : Fin n) (p : SegmentPlan (P.allocSet i)), 0 < z i p ∧ z i p < 1)
                (Classical.propDecidable _)
                (fun hPlan ↦
                  let i₀ := Classical.choose hPlan
                  let hEx := @exists_tripartite_pivot_of_fractional_plan S (d i₀) (P.allocSet i₀) _
                    ((isNodeLPOptimal_iff.mp (Classical.choose_spec (Classical.choose_spec
                      (Classical.choose_spec hOpt)))).1.isRestrictedLPFeasible.nonneg i₀)
                    ((isNodeLPOptimal_iff.mp (Classical.choose_spec (Classical.choose_spec
                      (Classical.choose_spec hOpt)))).1.isRestrictedLPFeasible.sum_univ_eq_one i₀)
                    (Classical.choose_spec hPlan)
                  let s₀ := Classical.choose hEx
                  let k₀ := Classical.choose (Classical.choose_spec hEx)
                  let xk := naturalAlloc P z i₀ s₀ k₀
                  let leftRes := branchAndPriceSolveWithCount
                    (node.filterAlloc i₀ s₀ fun b ↦ b k₀ < xk)
                  let midRes := branchAndPriceSolveWithCount
                    (node.filterAlloc i₀ s₀ fun b ↦ b k₀ = xk)
                  let rightRes := branchAndPriceSolveWithCount
                    (node.filterAlloc i₀ s₀ fun b ↦ xk < b k₀)
                  (combineOptSolutions P leftRes.1 (combineOptSolutions P midRes.1 rightRes.1),
                    1 + leftRes.2 + midRes.2 + rightRes.2))
                (fun _ ↦
                  let yZInt : Fin q → ℤ := fun l ↦
                    Classical.choose (not_forall_not.mp fun hnot ↦ hNoY ⟨l, hnot⟩)
                  (some ⟨z, yZInt, yR⟩, 1)))))
    (fun _ ↦ (none, 1))
termination_by nodeMeasure node
decreasing_by
  · exact (branchY_dec hOpt hY).1
  · exact (branchY_dec hOpt hY).2
  · exact (bipartite_dec hOpt hAlloc).1
  · exact (bipartite_dec hOpt hAlloc).2
  · exact (tripartite_dec_witness
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hOpt)))
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx))).1
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx))).2).2.2.1
  · exact (tripartite_dec_witness
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hOpt)))
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx))).1
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx))).2).2.2.2.1
  · exact (tripartite_dec_witness
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hOpt)))
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx))).1
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx))).2).2.2.2.2

/-- Exact branch-and-price solver on `node`, returning `some sol` or `none`. -/
noncomputable def branchAndPriceSolve {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P) :
    Option (BranchSolution P) := (branchAndPriceSolveWithCount node).1

/-- Total number of branch-and-bound nodes explored by `branchAndPriceSolve node`. -/
noncomputable def branchAndPriceTreeSize {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P) : ℕ :=
  (branchAndPriceSolveWithCount node).2

private abbrev NodeLPSet {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P) : Set ℝ :=
  {v : ℝ | ∃ z yZ yR, IsNodeLPFeasible node z yZ yR ∧ masterObjective P z yZ yR = v}

private lemma bddBelow_of_imp {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {node child : BranchSubproblem P}
    (himp : ∀ z yZ yR, IsNodeLPFeasible child z yZ yR → IsNodeLPFeasible node z yZ yR)
    (hbdd : BddBelow (NodeLPSet node)) : BddBelow (NodeLPSet child) := by
  obtain ⟨δ, hδ⟩ := hbdd
  exact ⟨δ, fun _ ⟨z, yZ, yR, hz, hEq⟩ ↦ hδ ⟨z, yZ, yR, himp z yZ yR hz, hEq⟩⟩

private abbrev NodeSpec {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P) : Prop :=
  (branchAndPriceSolveWithCount node).2 ≤ 3 ^ nodeMeasure node ∧
    (BddBelow (NodeLPSet node) → IsNodeOptResult node (branchAndPriceSolveWithCount node).1)

private lemma branchY_step_spec {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (hfeas : ∃ z yZ yR, IsNodeLPFeasible node z yZ yR) (l₀ : Fin q) (ŷ : ℝ)
    (hlo : (node.yLower l₀ : ℝ) ≤ ŷ) (hhi : ŷ ≤ (node.yUpper l₀ : ℝ))
    (hnot : ∀ m : ℤ, (m : ℝ) ≠ ŷ)
    (hL : NodeSpec (node.branchYLeft l₀ ⌊ŷ⌋)) (hR : NodeSpec (node.branchYRight l₀ ⌈ŷ⌉)) :
    1 + (branchAndPriceSolveWithCount (node.branchYLeft l₀ ⌊ŷ⌋)).2 +
        (branchAndPriceSolveWithCount (node.branchYRight l₀ ⌈ŷ⌉)).2 ≤ 3 ^ nodeMeasure node ∧
      (BddBelow (NodeLPSet node) →
        IsNodeOptResult node (combineOptSolutions P
          (branchAndPriceSolveWithCount (node.branchYLeft l₀ ⌊ŷ⌋)).1
          (branchAndPriceSolveWithCount (node.branchYRight l₀ ⌈ŷ⌉)).1)) := by
  have hadd := nodeMeasure_branchY_add node hfeas l₀ ŷ hlo hhi hnot
  refine ⟨(pow3_add_two_le hadd.1 hadd.2.1 (le_of_eq hadd.2.2)).trans' (by omega), fun hbdd ↦ ?_⟩
  exact isNodeOptResult_combine_two node (node.branchYLeft l₀ ⌊ŷ⌋) (node.branchYRight l₀ ⌈ŷ⌉)
    (isNodeIntFeasible_branchY_iff node l₀ ŷ hlo hhi hnot)
    (hL.2 (bddBelow_of_imp (fun _ _ _ ↦ isNodeLPFeasible_of_branchYLeft hhi) hbdd))
    (hR.2 (bddBelow_of_imp (fun _ _ _ ↦ isNodeLPFeasible_of_branchYRight hlo) hbdd))

private lemma bipartite_step_spec {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (hfeas : ∃ z yZ yR, IsNodeLPFeasible node z yZ yR)
    (i₀ : Fin n) (s₀ : Fin S) (k₀ : Fin (d i₀ s₀)) (a : ℝ)
    (hfl : discreteFloor (node.subAlloc i₀ s₀) k₀ a < a)
    (hcl : a < discreteCeil (node.subAlloc i₀ s₀) k₀ a)
    (h₁ : ∃ b₁ ∈ node.subAlloc i₀ s₀, b₁ k₀ ≤ a)
    (h₂ : ∃ b₂ ∈ node.subAlloc i₀ s₀, a ≤ b₂ k₀)
    (hL : NodeSpec (node.filterAlloc i₀ s₀ fun b ↦
      b k₀ ≤ discreteFloor (node.subAlloc i₀ s₀) k₀ a))
    (hR : NodeSpec (node.filterAlloc i₀ s₀ fun b ↦
      discreteCeil (node.subAlloc i₀ s₀) k₀ a ≤ b k₀)) :
    1 + (branchAndPriceSolveWithCount (node.filterAlloc i₀ s₀ fun b ↦
          b k₀ ≤ discreteFloor (node.subAlloc i₀ s₀) k₀ a)).2 +
        (branchAndPriceSolveWithCount (node.filterAlloc i₀ s₀ fun b ↦
          discreteCeil (node.subAlloc i₀ s₀) k₀ a ≤ b k₀)).2 ≤ 3 ^ nodeMeasure node ∧
      (BddBelow (NodeLPSet node) →
        IsNodeOptResult node (combineOptSolutions P
          (branchAndPriceSolveWithCount (node.filterAlloc i₀ s₀ fun b ↦
            b k₀ ≤ discreteFloor (node.subAlloc i₀ s₀) k₀ a)).1
          (branchAndPriceSolveWithCount (node.filterAlloc i₀ s₀ fun b ↦
            discreteCeil (node.subAlloc i₀ s₀) k₀ a ≤ b k₀)).1)) := by
  have hadd := nodeMeasure_bipartite_add node hfeas i₀ s₀ k₀ a hfl hcl h₁ h₂
  refine ⟨(pow3_add_two_le hadd.1 hadd.2.1 hadd.2.2).trans' (by omega), fun hbdd ↦ ?_⟩
  exact isNodeOptResult_combine_two node _ _ (isNodeIntFeasible_bipartite_iff node i₀ s₀ k₀ a)
    (hL.2 (bddBelow_of_imp (fun _ _ _ ↦ isNodeLPFeasible_of_filterAlloc) hbdd))
    (hR.2 (bddBelow_of_imp (fun _ _ _ ↦ isNodeLPFeasible_of_filterAlloc) hbdd))

private lemma tripartite_step_spec {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (hfeas : ∃ z yZ yR, IsNodeLPFeasible node z yZ yR)
    (i₀ : Fin n) (s₀ : Fin S) (k₀ : Fin (d i₀ s₀)) (a : ℝ)
    (h₁ : ∃ b₁ ∈ node.subAlloc i₀ s₀, b₁ k₀ < a)
    (h₂ : ∃ b₂ ∈ node.subAlloc i₀ s₀, a < b₂ k₀)
    (hL : NodeSpec (node.filterAlloc i₀ s₀ fun b ↦ b k₀ < a))
    (hM : NodeSpec (node.filterAlloc i₀ s₀ fun b ↦ b k₀ = a))
    (hR : NodeSpec (node.filterAlloc i₀ s₀ fun b ↦ a < b k₀)) :
    1 + (branchAndPriceSolveWithCount (node.filterAlloc i₀ s₀ fun b ↦ b k₀ < a)).2 +
        (branchAndPriceSolveWithCount (node.filterAlloc i₀ s₀ fun b ↦ b k₀ = a)).2 +
        (branchAndPriceSolveWithCount (node.filterAlloc i₀ s₀ fun b ↦ a < b k₀)).2 ≤
        3 ^ nodeMeasure node ∧
      (BddBelow (NodeLPSet node) →
        IsNodeOptResult node (combineOptSolutions P
          (branchAndPriceSolveWithCount (node.filterAlloc i₀ s₀ fun b ↦ b k₀ < a)).1
          (combineOptSolutions P
            (branchAndPriceSolveWithCount (node.filterAlloc i₀ s₀ fun b ↦ b k₀ = a)).1
            (branchAndPriceSolveWithCount (node.filterAlloc i₀ s₀ fun b ↦ a < b k₀)).1))) := by
  have hadd := nodeMeasure_tripartite_add node hfeas i₀ s₀ k₀ a h₁ h₂
  refine ⟨(pow3_add_three_le hadd.1 hadd.2.1 (le_of_eq hadd.2.2)).trans' (by omega), fun hbdd ↦ ?_⟩
  exact isNodeOptResult_combine_three node _ _ _ (isNodeIntFeasible_tripartite_iff node i₀ s₀ k₀ a)
    (hL.2 (bddBelow_of_imp (fun _ _ _ ↦ isNodeLPFeasible_of_filterAlloc) hbdd))
    (hM.2 (bddBelow_of_imp (fun _ _ _ ↦ isNodeLPFeasible_of_filterAlloc) hbdd))
    (hR.2 (bddBelow_of_imp (fun _ _ _ ↦ isNodeLPFeasible_of_filterAlloc) hbdd))

private lemma branchAndPriceSolveWithCount_spec :
    ∀ (m : ℕ) {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
      {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P),
      nodeMeasure node = m → NodeSpec node := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n S q r d P node hm; rw [NodeSpec, branchAndPriceSolveWithCount]
    by_cases hOpt : ∃ z yZ yR, IsNodeLPOptimal node z yZ yR
    · rw [dite_eq_left hOpt]
      let z := Classical.choose hOpt
      let yZ := Classical.choose (Classical.choose_spec hOpt)
      have hzOpt := isNodeLPOptimal_iff.mp
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hOpt)))
      by_cases hY : ∃ l : Fin q, ∀ m : ℤ, (m : ℝ) ≠ yZ l
      · rw [dite_eq_left hY]; dsimp only
        have hb := hzOpt.1.y_bounds (Classical.choose hY)
        have hdec := branchY_dec hOpt hY
        exact branchY_step_spec node ⟨_, _, _, hzOpt.1⟩ _ _ hb.1 hb.2 (Classical.choose_spec hY)
          (ih _ (hm ▸ hdec.1) _ rfl) (ih _ (hm ▸ hdec.2) _ rfl)
      · rw [dite_eq_right hY]
        by_cases hAlloc : ∃ (i : Fin n) (s : Fin S) (k : Fin (d i s)),
            discreteFloor (node.subAlloc i s) k (naturalAlloc P z i s k) <
              naturalAlloc P z i s k ∧
            naturalAlloc P z i s k <
              discreteCeil (node.subAlloc i s) k (naturalAlloc P z i s k)
        · rw [dite_eq_left hAlloc]; dsimp only
          have hk₀ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hAlloc))
          have h12 := exists_le_and_ge_of_isNodeLPFeasible hzOpt.1 (Classical.choose hAlloc)
            (Classical.choose (Classical.choose_spec hAlloc))
            (Classical.choose (Classical.choose_spec (Classical.choose_spec hAlloc)))
          have hdec := bipartite_dec hOpt hAlloc
          exact bipartite_step_spec node ⟨_, _, _, hzOpt.1⟩ _ _ _ _ hk₀.1 hk₀.2 h12.1 h12.2
            (ih _ (hm ▸ hdec.1) _ rfl) (ih _ (hm ▸ hdec.2) _ rfl)
        · rw [dite_eq_right hAlloc]
          by_cases hPlan : ∃ (i : Fin n) (p : SegmentPlan (P.allocSet i)),
              0 < z i p ∧ z i p < 1
          · rw [dite_eq_left hPlan]; dsimp only; let i₀ := Classical.choose hPlan
            have hEx := @exists_tripartite_pivot_of_fractional_plan S (d i₀) (P.allocSet i₀) _
              (hzOpt.1.isRestrictedLPFeasible.nonneg i₀)
              (hzOpt.1.isRestrictedLPFeasible.sum_univ_eq_one i₀) (Classical.choose_spec hPlan)
            have hp₀ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx))
            obtain ⟨hb₁, hb₂, hL, hM, hR⟩ :=
              tripartite_dec_witness (isNodeLPOptimal_iff.mpr hzOpt) hp₀.1 hp₀.2
            exact tripartite_step_spec node ⟨_, _, _, hzOpt.1⟩ _ _ _ _ hb₁ hb₂
              (ih _ (hm ▸ hL) _ rfl) (ih _ (hm ▸ hM) _ rfl) (ih _ (hm ▸ hR) _ rfl)
          · rw [dite_eq_right hPlan]; dsimp only
            refine ⟨Nat.one_le_pow _ 3 (by norm_num), fun _ ↦ ?_⟩
            let yZInt : Fin q → ℤ := fun l ↦
              Classical.choose (not_forall_not.mp fun hnot ↦ hY ⟨l, hnot⟩)
            have hyZ_eq : (fun l ↦ (yZInt l : ℝ)) = yZ :=
              funext fun l ↦ Classical.choose_spec (not_forall_not.mp fun hnot ↦ hY ⟨l, hnot⟩)
            have hbin : ∀ i p, z i p = 0 ∨ z i p = 1 := fun i p ↦ by
              have hnonneg : 0 ≤ z i p := hzOpt.1.isRestrictedLPFeasible.nonneg i p
              have hle1 : z i p ≤ 1 := by
                by_cases hp : p ∈ subAllocPlans P node.subAlloc i
                · rw [← hzOpt.1.isRestrictedLPFeasible.sum_subPlans_eq_one i]
                  exact Finset.single_le_sum
                    (fun q _ ↦ hzOpt.1.isRestrictedLPFeasible.nonneg i q) hp
                · exact (hzOpt.1.isRestrictedLPFeasible.eq_zero_of_not_mem hp).trans_le zero_le_one
              by_contra hnot; push Not at hnot
              exact hPlan ⟨i, p, lt_of_le_of_ne hnonneg (Ne.symm hnot.1),
                lt_of_le_of_ne hle1 hnot.2⟩
            refine ⟨isNodeIntFeasible_iff.mpr ⟨by rw [hyZ_eq]; exact hzOpt.1, hbin⟩,
              fun z' yZ' yR' hz' ↦ ?_⟩
            rw [hyZ_eq]; exact hzOpt.2 z' (fun l ↦ (yZ' l : ℝ)) yR' (isNodeIntFeasible_iff.mp hz').1
    · rw [dite_eq_right hOpt]; dsimp only
      refine ⟨Nat.one_le_pow _ 3 (by norm_num), fun hbdd ↦ ?_⟩
      rintro ⟨z, yZ, yR, hz⟩
      exact hOpt (exists_nodeLPOptimal_of_bddBelow node
        ⟨z, _, yR, (isNodeIntFeasible_iff.mp hz).1⟩ hbdd)

/-- **Exponential tree-size bound**: `branchAndPriceSolve node` visits at most
`3 ^ nodeMeasure node` search-tree nodes. -/
theorem branchAndPriceTreeSize_le {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P) :
    branchAndPriceTreeSize node ≤ 3 ^ nodeMeasure node :=
  (branchAndPriceSolveWithCount_spec (nodeMeasure node) node rfl).1

/-- **Subproblem exactness of branch-and-price**. -/
theorem branchAndPriceSolve_subproblem_exact {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (hbdd : BddBelow {v : ℝ | ∃ z yZ yR,
      IsNodeLPFeasible node z yZ yR ∧ masterObjective P z yZ yR = v}) :
    branchAndPriceTreeSize node ≤ 3 ^ nodeMeasure node ∧
      (∀ sol, branchAndPriceSolve node = some sol →
        IsNodeIntOptimal node sol.z sol.yZ sol.yR) ∧
      (branchAndPriceSolve node = none → ¬ ∃ z yZ yR, IsNodeIntFeasible node z yZ yR) := by
  obtain ⟨hsz, hres⟩ := branchAndPriceSolveWithCount_spec (nodeMeasure node) node rfl
  have hopt := hres hbdd; refine ⟨hsz, fun sol hsol ↦ ?_, fun hnone ↦ ?_⟩
  · rw [branchAndPriceSolve] at hsol; rw [hsol] at hopt; exact isNodeIntOptimal_iff.mpr hopt
  · rw [branchAndPriceSolve] at hnone; rw [hnone] at hopt; exact hopt

/-- **Exact finite convergence of tri-partite branch-and-price**: starting from `root` with full
allocation sets `P.allocSet` and valid global integer bounds `[yLower, yUpper]` for a bounded-below
master LP, `branchAndPriceSolve root` explores at most `3 ^ nodeMeasure root` nodes, returns a
globally optimal `IsMasterIntOptimal` solution whenever `some sol`, and certifies global integer
infeasibility whenever `none`. -/
theorem branchAndPriceSolve_exact {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (yLower yUpper : Fin q → ℤ)
    (hbdd : BddBelow {v : ℝ | ∃ z yZ yR,
      IsMasterLPFeasible P z yZ yR ∧ masterObjective P z yZ yR = v})
    (hyBounds : ∀ z yZ yR, IsMasterIntFeasible P z yZ yR →
      ∀ l : Fin q, yLower l ≤ yZ l ∧ yZ l ≤ yUpper l) :
    let root := rootNode P yLower yUpper
    branchAndPriceTreeSize root ≤ 3 ^ nodeMeasure root ∧
      (∀ sol, branchAndPriceSolve root = some sol →
        IsMasterIntOptimal P sol.z sol.yZ sol.yR) ∧
      (branchAndPriceSolve root = none → ¬ ∃ z yZ yR, IsMasterIntFeasible P z yZ yR) := by
  intro root
  obtain ⟨hsz, hsome, hnone⟩ :=
    branchAndPriceSolve_subproblem_exact root (bddBelow_nodeLP_of_master root hbdd)
  refine ⟨hsz, fun sol hsol ↦ ?_, fun hn ↦ ?_⟩
  · exact (isNodeIntOptimal_rootNode_iff P yLower yUpper hyBounds sol.z sol.yZ sol.yR).mp
      (hsome sol hsol)
  · rintro ⟨z, yZ, yR, hz⟩
    exact hnone hn ⟨z, yZ, yR, (isNodeIntFeasible_rootNode_iff P yLower yUpper z yZ yR).mpr
      ⟨hz, hyBounds z yZ yR hz⟩⟩

/-- **Exact finite convergence without global integer variables (`q = 0`)**. -/
theorem branchAndPriceSolve_exact_noGlobalInt {n S r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S 0 r d)
    (hbdd : BddBelow {v : ℝ | ∃ z yZ yR,
      IsMasterLPFeasible P z yZ yR ∧ masterObjective P z yZ yR = v}) :
    let root := rootNode P Fin.elim0 Fin.elim0
    branchAndPriceTreeSize root ≤ 3 ^ nodeMeasure root ∧
      (∀ sol, branchAndPriceSolve root = some sol →
        IsMasterIntOptimal P sol.z sol.yZ sol.yR) ∧
      (branchAndPriceSolve root = none → ¬ ∃ z yZ yR, IsMasterIntFeasible P z yZ yR) :=
  branchAndPriceSolve_exact Fin.elim0 Fin.elim0 hbdd fun _ _ _ _ l ↦ Fin.elim0 l

end BranchAndPriceTree

/-! ### 2. Non-degenerate `n = 1, S = 2` tri-partite resolution witness -/

section TripartiteWitness

private lemma sum_two_ite {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) (f : α → ℝ) (c₁ c₂ : ℝ) :
    (∑ p : α, (if p = a then c₁ else if p = b then c₂ else 0) * f p) = c₁ * f a + c₂ * f b := by
  have hpt : ∀ p : α, (if p = a then c₁ else if p = b then c₂ else 0) * f p =
      (if p = a then c₁ * f p else 0) + (if p = b then c₂ * f p else 0) := fun p ↦ by
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hab
    all_goals simp
  simp [hpt, Finset.sum_add_distrib]

private def witnessV0 : Fin 1 → ℝ := fun _ ↦ 0

private def witnessV1 : Fin 1 → ℝ := fun _ ↦ 1

private def witnessV2 : Fin 1 → ℝ := fun _ ↦ 2

private noncomputable def witnessProgram : BlockAllocationProgram 1 2 0 0 (fun _ _ ↦ 1) where
  allocSet := fun _ _ ↦ {witnessV0, witnessV1, witnessV2}
  couplingRows := fun _ ↦ 1
  allocCoeff := fun _ _ _ _ ↦ 1
  globalCoeffZ := fun _ _ l ↦ Fin.elim0 l
  globalCoeffR := fun _ _ m ↦ Fin.elim0 m
  rhs := fun _ _ ↦ 1
  allocCost := fun _ _ u ↦ u 0
  globalCostZ := fun l ↦ Fin.elim0 l
  globalCostR := fun m ↦ Fin.elim0 m
  planTrajectoryCost := fun _ u ↦ 3 * (u 0 0 - u 1 0) ^ 2 - 2 * (u 0 0 - 1) ^ 2

/-- Concrete non-degenerate `n = 1, S = 2` witness where nonlinear `planTrajectoryCost` causes
fractional plan weights with integral natural allocations inside `allocSet`, stalling coordinate
bi-partite branching while tri-partite branching resolves to the exact integer optimum `2 > 0`. -/
private theorem exists_nontrivial_tripartite_resolution_witness :
    ∃ (P : BlockAllocationProgram 1 2 0 0 (fun _ _ ↦ 1))
      (zFrac : ∀ i, SegmentPlan (P.allocSet i) → ℝ)
      (zInt : ∀ i, SegmentPlan (P.allocSet i) → ℝ),
      (∀ i s, 1 < (P.allocSet i s).card) ∧
      IsMasterLPOptimal P zFrac Fin.elim0 Fin.elim0 ∧
      (∃ p₁ : SegmentPlan (P.allocSet 0), 0 < zFrac 0 p₁ ∧ zFrac 0 p₁ < 1) ∧
      (∀ i s, naturalAlloc P zFrac i s ∈ P.allocSet i s) ∧
      (∀ i s k,
        discreteFloor (P.allocSet i s) k (naturalAlloc P zFrac i s k) =
          naturalAlloc P zFrac i s k ∧
        naturalAlloc P zFrac i s k =
          discreteCeil (P.allocSet i s) k (naturalAlloc P zFrac i s k)) ∧
      (∀ z' yZ' yR', ¬ IsNodeLPFeasible
        ((rootNode P Fin.elim0 Fin.elim0).filterAlloc 0 0 fun b ↦
          b 0 < naturalAlloc P zFrac 0 0 0) z' yZ' yR') ∧
      IsNodeLPOptimal
        ((rootNode P Fin.elim0 Fin.elim0).filterAlloc 0 0 fun b ↦
          b 0 = naturalAlloc P zFrac 0 0 0) zInt Fin.elim0 Fin.elim0 ∧
      IsMasterIntOptimal P zInt Fin.elim0 Fin.elim0 ∧
      masterObjective P zFrac Fin.elim0 Fin.elim0 <
        masterObjective P zInt Fin.elim0 Fin.elim0 ∧
      ∃ sol : BranchSolution P,
        branchAndPriceSolve (rootNode P Fin.elim0 Fin.elim0) = some sol ∧
        IsMasterIntOptimal P sol.z sol.yZ sol.yR := by
  classical
  let P := witnessProgram
  have hrhs : ∀ s j, P.rhs s j = 1 := fun _ _ ↦ rfl
  have hacoeff : ∀ s j i k, P.allocCoeff s j i k = 1 := fun _ _ _ _ ↦ rfl
  have hgZ : ∀ s j l, P.globalCoeffZ s j l = 0 := fun _ _ l ↦ Fin.elim0 l
  have hgR : ∀ s j m, P.globalCoeffR s j m = 0 := fun _ _ m ↦ Fin.elim0 m
  have hv01 : witnessV0 ≠ witnessV1 := fun h ↦
    absurd (congrFun h 0) (by norm_num [witnessV0, witnessV1])
  have hv02 : witnessV0 ≠ witnessV2 := fun h ↦
    absurd (congrFun h 0) (by norm_num [witnessV0, witnessV2])
  have hv12 : witnessV1 ≠ witnessV2 := fun h ↦
    absurd (congrFun h 0) (by norm_num [witnessV1, witnessV2])
  have hcard : ∀ i s, 1 < (P.allocSet i s).card := fun i s ↦ by
    have hset : P.allocSet i s = {witnessV0, witnessV1, witnessV2} := rfl
    rw [hset, Finset.card_insert_of_notMem (by simp [hv01, hv02]),
      Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hv12), Finset.card_singleton]; omega
  have hv0 : ∀ s, witnessV0 ∈ P.allocSet 0 s := fun _ ↦ Finset.mem_insert_self _ _
  have hv1 : ∀ s, witnessV1 ∈ P.allocSet 0 s := fun _ ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hv2 : ∀ s, witnessV2 ∈ P.allocSet 0 s := fun _ ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let p00 : SegmentPlan (P.allocSet 0) := fun s ↦ ⟨witnessV0, hv0 s⟩
  let p11 : SegmentPlan (P.allocSet 0) := fun s ↦ ⟨witnessV1, hv1 s⟩
  let p22 : SegmentPlan (P.allocSet 0) := fun s ↦ ⟨witnessV2, hv2 s⟩
  have hp02 : p00 ≠ p22 := fun h ↦ hv02 (congrArg Subtype.val (congrFun h 0))
  have hcoordCases : ∀ (p : SegmentPlan (P.allocSet 0)) (s : Fin 2),
      (p s).1 0 = 0 ∨ (p s).1 0 = 1 ∨ (p s).1 0 = 2 := fun p s ↦ by
    have hm : (p s).1 ∈ ({witnessV0, witnessV1, witnessV2} : Finset (Fin 1 → ℝ)) := (p s).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h0 | h1 | h2
    · exact Or.inl (congrFun h0 0)
    · exact Or.inr (Or.inl (congrFun h1 0))
    · exact Or.inr (Or.inr (congrFun h2 0))
  have hcostEq : ∀ p : SegmentPlan (P.allocSet 0),
      planCost P 0 p = (3 * ((p 0).1 0 - (p 1).1 0) ^ 2 - 2 * ((p 0).1 0 - 1) ^ 2) +
        ((p 0).1 0 + (p 1).1 0) := fun p ↦ by rw [planCost_apply, Fin.sum_univ_two]; rfl
  have hcostLB : ∀ p : SegmentPlan (P.allocSet 0),
      2 * ((p 0).1 0 - 1) ≤ planCost P 0 p := fun p ↦ by
    rw [hcostEq p]
    rcases hcoordCases p 0 with h0 | h0 | h0 <;>
      rcases hcoordCases p 1 with h1 | h1 | h1 <;> norm_num [h0, h1]
  have hcostMidLB : ∀ p : SegmentPlan (P.allocSet 0),
      (p 0).1 0 = 1 → 2 + 2 * ((p 1).1 0 - 1) ≤ planCost P 0 p := fun p h0 ↦ by
    rw [hcostEq p]; rcases hcoordCases p 1 with h1 | h1 | h1 <;> norm_num [h0, h1]
  let zFrac : ∀ i, SegmentPlan (P.allocSet i) → ℝ := fun _ p ↦
    if p = p00 then 1 / 2 else if p = p22 then 1 / 2 else 0
  have hzFrac_nonneg : ∀ i p, 0 ≤ zFrac i p := fun i p ↦ by
    obtain ⟨rfl⟩ : i = 0 := Subsingleton.elim i 0; dsimp [zFrac]; split_ifs <;> norm_num
  have hzFrac_sum : ∀ i, ∑ p : SegmentPlan (P.allocSet i), zFrac i p = 1 := fun i ↦ by
    obtain ⟨rfl⟩ : i = 0 := Subsingleton.elim i 0
    have h1 := sum_two_ite p00 p22 hp02 (fun _ ↦ (1 : ℝ)) (1 / 2) (1 / 2); simp only [mul_one] at h1
    change (∑ p : SegmentPlan (P.allocSet 0),
      if p = p00 then (1 / 2 : ℝ) else if p = p22 then 1 / 2 else 0) = 1
    rw [h1]; norm_num
  have hzFrac_nat : ∀ s : Fin 2, naturalAlloc P zFrac 0 s = witnessV1 := fun s ↦ by
    ext k; obtain ⟨rfl⟩ : k = 0 := Subsingleton.elim k 0; rw [naturalAlloc_apply]
    have h1 := sum_two_ite p00 p22 hp02 (fun p ↦ (p s).1 0) (1 / 2) (1 / 2)
    change (∑ p : SegmentPlan (P.allocSet 0),
      (if p = p00 then (1 / 2 : ℝ) else if p = p22 then 1 / 2 else 0) * (p s).1 0) = witnessV1 0
    rw [h1]; fin_cases s <;> norm_num [p00, p22, witnessV0, witnessV1, witnessV2]
  have hzFrac_feas : IsMasterLPFeasible P zFrac Fin.elim0 Fin.elim0 := by
    refine isMasterLPFeasible_iff.mpr ⟨hzFrac_nonneg, hzFrac_sum, fun s j ↦ ?_⟩
    simp only [hrhs, hacoeff, hgZ, hgR, Fin.sum_univ_one, Fin.sum_univ_zero, one_mul, add_zero,
      hzFrac_nat s]; norm_num [witnessV1]
  have hzFrac_obj : masterObjective P zFrac Fin.elim0 Fin.elim0 = 0 := by
    rw [masterObjective_apply]; simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
    have h1 := sum_two_ite p00 p22 hp02 (fun p ↦ planCost P 0 p) (1 / 2) (1 / 2)
    have hmul : (∑ p : SegmentPlan (P.allocSet 0), planCost P 0 p * zFrac 0 p) =
        ∑ p : SegmentPlan (P.allocSet 0),
          (if p = p00 then (1 / 2 : ℝ) else if p = p22 then 1 / 2 else 0) * planCost P 0 p :=
      Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    rw [hmul, h1, hcostEq p00, hcostEq p22]; norm_num [p00, p22, witnessV0, witnessV2]
  have hmasterLB : ∀ z' yZ' yR', IsMasterLPFeasible P z' yZ' yR' →
      0 ≤ masterObjective P z' yZ' yR' := fun z' yZ' yR' hz' ↦ by
    rw [masterObjective_apply]; simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
    have h1 : (∑ p : SegmentPlan (P.allocSet 0), 2 * ((p 0).1 0 - 1) * z' 0 p) ≤
        ∑ p : SegmentPlan (P.allocSet 0), planCost P 0 p * z' 0 p :=
      Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hcostLB p) (hz'.nonneg 0 p)
    have h2 : (∑ p : SegmentPlan (P.allocSet 0), 2 * ((p 0).1 0 - 1) * z' 0 p) =
        2 * (naturalAlloc P z' 0 0 0 - 1) := by
      have hterm : ∀ p : SegmentPlan (P.allocSet 0),
          2 * ((p 0).1 0 - 1) * z' 0 p = 2 * (z' 0 p * (p 0).1 0) - 2 * z' 0 p := fun p ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← naturalAlloc_apply,
        hz'.sum_eq_one 0]; ring
    have hc := hz'.le_coupling 0 ⟨0, Nat.zero_lt_one⟩
    simp only [hrhs, hacoeff, hgZ, hgR, Fin.sum_univ_one, Fin.sum_univ_zero, one_mul,
      add_zero] at hc; linarith
  have hzFrac_opt : IsMasterLPOptimal P zFrac Fin.elim0 Fin.elim0 :=
    isMasterLPOptimal_iff.mpr
      ⟨hzFrac_feas, fun z' yZ' yR' hz' ↦ hzFrac_obj ▸ hmasterLB z' yZ' yR' hz'⟩
  have hstall : ∀ i s k,
      discreteFloor (P.allocSet i s) k (naturalAlloc P zFrac i s k) =
        naturalAlloc P zFrac i s k ∧
      naturalAlloc P zFrac i s k =
        discreteCeil (P.allocSet i s) k (naturalAlloc P zFrac i s k) := fun i s k ↦ by
    obtain ⟨rfl⟩ : i = 0 := Subsingleton.elim i 0
    have himg : naturalAlloc P zFrac 0 s k ∈ (P.allocSet 0 s).image (fun b ↦ b k) :=
      Finset.mem_image_of_mem _ (hzFrac_nat s ▸ hv1 s)
    exact ⟨discreteFloor_eq_self_of_mem_image himg, (discreteCeil_eq_self_of_mem_image himg).symm⟩
  let root := rootNode P Fin.elim0 Fin.elim0
  have hleftInf : ∀ z' yZ' yR', ¬ IsNodeLPFeasible
      (root.filterAlloc 0 0 fun b ↦ b 0 < naturalAlloc P zFrac 0 0 0) z' yZ' yR' := by
    intro z' yZ' yR' hz'
    have hlt := tripartite_left_naturalAlloc_lt hz'.isRestrictedLPFeasible
    have hc := hz'.isRestrictedLPFeasible.le_coupling 0 ⟨0, Nat.zero_lt_one⟩
    simp only [hrhs, hacoeff, hgZ, hgR, Fin.sum_univ_one, Fin.sum_univ_zero, one_mul,
      add_zero] at hc
    rw [naturalAlloc_apply] at hc; rw [hzFrac_nat 0] at hlt; norm_num [witnessV1] at hlt; linarith
  let zInt : ∀ i, SegmentPlan (P.allocSet i) → ℝ := fun i p ↦
    if p = (fun s ↦ ⟨witnessV1, hv1 s⟩) then 1 else 0
  have hp11_eq : (fun s ↦ ⟨witnessV1, hv1 s⟩) = p11 := rfl
  have hzInt_nonneg : ∀ i p, 0 ≤ zInt i p := fun i p ↦ by
    obtain ⟨rfl⟩ : i = 0 := Subsingleton.elim i 0; dsimp [zInt]; split_ifs <;> norm_num
  have hzInt_sum : ∀ i, ∑ p : SegmentPlan (P.allocSet i), zInt i p = 1 := fun i ↦ by
    obtain ⟨rfl⟩ : i = 0 := Subsingleton.elim i 0
    rw [Finset.sum_eq_single p11 (fun q _ hne ↦ by dsimp [zInt]; rw [hp11_eq, ite_eq_right hne])
      (fun hnot ↦ absurd (Finset.mem_univ p11) hnot)]
    dsimp [zInt]; rw [hp11_eq, ite_eq_left rfl]
  have hzInt_nat : ∀ s : Fin 2, naturalAlloc P zInt 0 s = witnessV1 := fun s ↦ by
    ext k; obtain ⟨rfl⟩ : k = 0 := Subsingleton.elim k 0; rw [naturalAlloc_apply]
    rw [Finset.sum_eq_single p11
      (fun q _ hne ↦ by dsimp [zInt]; rw [hp11_eq, ite_eq_right hne, zero_mul])
      (fun hnot ↦ absurd (Finset.mem_univ p11) hnot)]
    dsimp [zInt]; rw [hp11_eq, ite_eq_left rfl, one_mul]
  have hzInt_feas : IsMasterIntFeasible P zInt Fin.elim0 Fin.elim0 := by
    refine isMasterIntFeasible_iff.mpr ⟨isMasterLPFeasible_iff.mpr
      ⟨hzInt_nonneg, hzInt_sum, fun s j ↦ ?_⟩, fun i p ↦ by
        obtain ⟨rfl⟩ : i = 0 := Subsingleton.elim i 0; dsimp [zInt]; split_ifs <;> simp⟩
    simp only [hrhs, hacoeff, hgZ, hgR, Fin.sum_univ_one, Fin.sum_univ_zero, one_mul, add_zero,
      hzInt_nat s]; norm_num [witnessV1]
  have hzInt_mid : IsNodeLPFeasible
      (root.filterAlloc 0 0 fun b ↦ b 0 = naturalAlloc P zFrac 0 0 0)
      zInt Fin.elim0 Fin.elim0 := by
    have hp11_mem : p11 ∈ subAllocPlans P
        (filterSubAlloc root.subAlloc 0 0 fun b ↦ b 0 = naturalAlloc P zFrac 0 0 0) 0 := by
      rw [mem_subAllocPlans_iff]; rintro ⟨_ | _ | _, hs⟩
      · have hs0 : (⟨0, hs⟩ : Fin 2) = 0 := rfl
        rw [hs0, filterSubAlloc_self, Finset.mem_filter]
        simp only [root, rootNode_def]
        exact ⟨hv1 0, by rw [hzFrac_nat 0]⟩
      · have hs1 : (⟨1, hs⟩ : Fin 2) = 1 := rfl
        rw [hs1, filterSubAlloc_of_ne root.subAlloc (by decide)]
        simp only [root, rootNode_def]
        exact (p11 1).2
      · omega
    refine isNodeLPFeasible_iff.mpr ⟨isRestrictedLPFeasible_iff.mpr
      ⟨hzInt_nonneg, fun i p hp ↦ ?_, fun i ↦ ?_, hzInt_feas.isMasterLPFeasible.le_coupling⟩,
      fun l ↦ Fin.elim0 l⟩
    · obtain ⟨rfl⟩ : i = 0 := Subsingleton.elim i 0
      by_cases hpp : p = p11
      · exact absurd (hpp ▸ hp11_mem) hp
      · dsimp [zInt]; rw [hp11_eq, ite_eq_right hpp]
    · obtain ⟨rfl⟩ : i = 0 := Subsingleton.elim i 0
      dsimp only [BranchSubproblem.filterAlloc]
      rw [Finset.sum_eq_single p11 (fun q _ hne ↦ by dsimp [zInt]; rw [hp11_eq, ite_eq_right hne])
        (fun hnot ↦ absurd hp11_mem hnot)]
      dsimp [zInt]; rw [hp11_eq, ite_eq_left rfl]
  have hzInt_obj : masterObjective P zInt Fin.elim0 Fin.elim0 = 2 := by
    rw [masterObjective_apply]; simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
    have hsum : (∑ p : SegmentPlan (P.allocSet 0), planCost P 0 p * zInt 0 p) =
        planCost P 0 p11 :=
      Finset.sum_eq_single p11
        (fun q _ hne ↦ by dsimp [zInt]; rw [hp11_eq, ite_eq_right hne, mul_zero])
        (fun hnot ↦ absurd (Finset.mem_univ p11) hnot) |>.trans (by
          dsimp [zInt]; rw [hp11_eq, ite_eq_left rfl, mul_one])
    rw [hsum, hcostEq p11]; norm_num [p11, witnessV1]
  have hmidOpt : IsNodeLPOptimal
      (root.filterAlloc 0 0 fun b ↦ b 0 = naturalAlloc P zFrac 0 0 0)
      zInt Fin.elim0 Fin.elim0 := by
    refine isNodeLPOptimal_iff.mpr ⟨hzInt_mid, fun z' yZ' yR' hz' ↦ ?_⟩
    rw [hzInt_obj, masterObjective_apply]; simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
    let S_M := subAllocPlans P
      (filterSubAlloc root.subAlloc 0 0 fun b ↦ b 0 = naturalAlloc P zFrac 0 0 0) 0
    have hnat1 : naturalAlloc P z' 0 1 0 = ∑ p ∈ S_M, z' 0 p * (p 1).1 0 :=
      naturalAlloc_eq_sum_subPlans P (z := z')
        (fun _ _ hp ↦ hz'.isRestrictedLPFeasible.eq_zero_of_not_mem hp) 0 1 0
    have hobjM : (∑ p : SegmentPlan (P.allocSet 0), planCost P 0 p * z' 0 p) =
        ∑ p ∈ S_M, planCost P 0 p * z' 0 p :=
      (Finset.sum_subset (Finset.subset_univ S_M) fun p _ hp ↦ by
        rw [hz'.isRestrictedLPFeasible.eq_zero_of_not_mem hp, mul_zero]).symm
    have h1 : (∑ p ∈ S_M, (2 + 2 * ((p 1).1 0 - 1)) * z' 0 p) ≤
        ∑ p ∈ S_M, planCost P 0 p * z' 0 p := by
      refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (hcostMidLB p ?_)
        (hz'.isRestrictedLPFeasible.nonneg 0 p)
      have hs := (mem_subAllocPlans_iff.mp hp) 0
      rw [filterSubAlloc_self, Finset.mem_filter, hzFrac_nat 0] at hs; exact hs.2
    have h2 : (∑ p ∈ S_M, (2 + 2 * ((p 1).1 0 - 1)) * z' 0 p) =
        2 + 2 * (naturalAlloc P z' 0 1 0 - 1) := by
      have hterm : ∀ p : SegmentPlan (P.allocSet 0),
          (2 + 2 * ((p 1).1 0 - 1)) * z' 0 p = 2 * (z' 0 p * (p 1).1 0) := fun p ↦ by ring
      simp_rw [hterm, ← Finset.mul_sum, ← hnat1]; ring
    have hc := hz'.isRestrictedLPFeasible.le_coupling 1 ⟨0, Nat.zero_lt_one⟩
    simp only [hrhs, hacoeff, hgZ, hgR, Fin.sum_univ_one, Fin.sum_univ_zero, one_mul,
      add_zero] at hc
    rw [hobjM]; linarith
  have hzInt_opt : IsMasterIntOptimal P zInt Fin.elim0 Fin.elim0 := by
    refine isMasterIntOptimal_iff.mpr ⟨hzInt_feas, fun z' yZ' yR' hz' ↦ ?_⟩
    have hyZ0 : (fun l : Fin 0 ↦ ((Fin.elim0 l : ℤ) : ℝ)) = Fin.elim0 :=
      funext fun l ↦ Fin.elim0 l
    have hyZ' : (fun l ↦ ((yZ' l : ℤ) : ℝ)) = Fin.elim0 := funext fun l ↦ Fin.elim0 l
    have hyR' : yR' = Fin.elim0 := funext fun m ↦ Fin.elim0 m
    rw [hyZ0, hyZ', hyR', hzInt_obj, masterObjective_apply]
    simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
    obtain ⟨pStar, hpStar_one, hpStar_uniq⟩ := exists_unique_plan_of_isMasterIntFeasible hz' 0
    have hpStar_zero : ∀ q ≠ pStar, z' 0 q = 0 := fun q hne ↦
      (hz'.zero_or_one 0 q).resolve_right fun hq1 ↦ hne (hpStar_uniq q hq1)
    have hsum_eq : (∑ p : SegmentPlan (P.allocSet 0), planCost P 0 p * z' 0 p) =
        planCost P 0 pStar :=
      Finset.sum_eq_single pStar (fun q _ hne ↦ by rw [hpStar_zero q hne, mul_zero])
        (fun hnot ↦ absurd (Finset.mem_univ pStar) hnot) |>.trans (by rw [hpStar_one, mul_one])
    have hc0 := hz'.isMasterLPFeasible.le_coupling 0 ⟨0, Nat.zero_lt_one⟩
    have hc1 := hz'.isMasterLPFeasible.le_coupling 1 ⟨0, Nat.zero_lt_one⟩
    simp only [hrhs, hacoeff, hgZ, hgR, Fin.sum_univ_one, Fin.sum_univ_zero, one_mul,
      add_zero, naturalAlloc_apply] at hc0 hc1
    rw [Finset.sum_eq_single pStar (fun q _ hne ↦ by rw [hpStar_zero q hne, zero_mul])
      (fun hnot ↦ absurd (Finset.mem_univ pStar) hnot), hpStar_one, one_mul] at hc0 hc1
    rw [hsum_eq, hcostEq pStar]
    rcases hcoordCases pStar 0 with h0 | h0 | h0
    · rw [h0] at hc0; norm_num at hc0
    all_goals
      rcases hcoordCases pStar 1 with h1 | h1 | h1
      · rw [h1] at hc1; norm_num at hc1
      · rw [h0, h1]; norm_num
      · rw [h0, h1]; norm_num
  have hbdd : BddBelow {v : ℝ | ∃ z yZ yR,
      IsMasterLPFeasible P z yZ yR ∧ masterObjective P z yZ yR = v} :=
    ⟨0, fun _ ⟨z', yZ', yR', hz', hEq⟩ ↦ hEq ▸ hmasterLB z' yZ' yR' hz'⟩
  obtain ⟨_, hsome, hnone⟩ := branchAndPriceSolve_exact_noGlobalInt P hbdd
  have hsolEx : ∃ sol : BranchSolution P,
      branchAndPriceSolve root = some sol ∧ IsMasterIntOptimal P sol.z sol.yZ sol.yR := by
    cases hres : branchAndPriceSolve root with
    | none => exact absurd ⟨zInt, Fin.elim0, Fin.elim0, hzInt_opt.isMasterIntFeasible⟩ (hnone hres)
    | some sol => exact ⟨sol, rfl, hsome sol hres⟩
  refine ⟨P, zFrac, zInt, hcard, hzFrac_opt, ⟨p00, ?_, ?_⟩, ?_,
    hstall, hleftInf, hmidOpt, hzInt_opt, by linarith, hsolEx⟩
  · dsimp [zFrac]; rw [ite_eq_left rfl]; norm_num
  · dsimp [zFrac]; rw [ite_eq_left rfl]; norm_num
  · intro i s; obtain ⟨rfl⟩ : i = 0 := Subsingleton.elim i 0
    rw [hzFrac_nat s]; exact hv1 s

end TripartiteWitness

end PaperLib.Optimization.ColumnGeneration
