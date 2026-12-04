module

public import Mathlib.Data.Finset.Max
public import PaperLib.Optimization.LinearProgramming.ColumnGeneration.Duality

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Discrete Branching, Tri-Partite Disjunction, and Node LP Duality

This module develops generalized coordinate floor/ceiling operators on finite subsets of
$\mathbb{R}^d$, non-Cartesian stalling of bi-partite coordinate branching versus Cartesian
coordinate separation, the tri-partite branching disjunction with incumbent elimination and integer
partitioning, and branch-and-bound node formulations with LP attainment.

## Main definitions

- `PaperLib.Optimization.ColumnGeneration.discreteFloor`,
  `PaperLib.Optimization.ColumnGeneration.discreteCeil`: generalized coordinate floor and ceiling
  operators on finite subsets of $\mathbb{R}^d$.
- `PaperLib.Optimization.ColumnGeneration.subAllocPlans`,
  `PaperLib.Optimization.ColumnGeneration.filterSubAlloc`: plan subsets restricted to filtered
  local allocation sets.
- `PaperLib.Optimization.ColumnGeneration.BranchSubproblem`,
  `PaperLib.Optimization.ColumnGeneration.BranchSolution`,
  `PaperLib.Optimization.ColumnGeneration.rootNode`: branch-and-bound node and solution
  structures.
- `PaperLib.Optimization.ColumnGeneration.IsNodeLPFeasible`,
  `PaperLib.Optimization.ColumnGeneration.IsNodeIntFeasible`,
  `PaperLib.Optimization.ColumnGeneration.IsNodeLPOptimal`,
  `PaperLib.Optimization.ColumnGeneration.IsNodeIntOptimal`: node-level LP and mixed-integer
  feasibility and optimality predicates.

## Main results

- `PaperLib.Optimization.ColumnGeneration.exists_nonCartesian_bipartite_stall`,
  `PaperLib.Optimization.ColumnGeneration.exists_coord_not_mem_image_of_not_mem_piFinset`,
  `PaperLib.Optimization.ColumnGeneration.image_piFinset_eq_of_nonempty`: non-Cartesian stalling
  counterexample versus Cartesian coordinate separation.
- `PaperLib.Optimization.ColumnGeneration.exists_tripartite_pivot_of_fractional_plan`,
  `PaperLib.Optimization.ColumnGeneration.exists_tripartite_pivot_of_not_mem_allocSet`,
  `PaperLib.Optimization.ColumnGeneration.tripartite_active_lt_and_gt_nonempty`,
  `PaperLib.Optimization.ColumnGeneration.card_tripartite_left_lt`,
  `PaperLib.Optimization.ColumnGeneration.card_tripartite_mid_lt`,
  `PaperLib.Optimization.ColumnGeneration.card_tripartite_right_lt`: tri-partite pivot existence
  and strict local cardinality reduction across all three children.
- `PaperLib.Optimization.ColumnGeneration.tripartite_eliminates_incumbent_left`,
  `PaperLib.Optimization.ColumnGeneration.tripartite_eliminates_incumbent_mid`,
  `PaperLib.Optimization.ColumnGeneration.tripartite_eliminates_incumbent_right`,
  `PaperLib.Optimization.ColumnGeneration.tripartite_partition_intFeasible`,
  `PaperLib.Optimization.ColumnGeneration.tripartite_partition_masterIntFeasible`: incumbent
  elimination and exact integer-feasibility partitioning.
- `PaperLib.Optimization.ColumnGeneration.exists_nodeLPOptimal_of_bddBelow`,
  `PaperLib.Optimization.ColumnGeneration.bddBelow_nodeLP_of_master`: node LP attainment from
  boundedness below.

## References

- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer, 2014,
  DOI: `10.1007/978-3-319-11008-0`.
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

open scoped Matrix

namespace PaperLib.Optimization.ColumnGeneration

/-! ### 1. Generalized discrete floor and ceiling on finite sets -/

section DiscreteFloorCeil

/-- Generalized discrete floor of `a : ℝ` along coordinate `k` relative to
`F : Finset (Fin d → ℝ)`. -/
noncomputable def discreteFloor {d : ℕ} (F : Finset (Fin d → ℝ)) (k : Fin d) (a : ℝ) : ℝ :=
  let S := (F.filter fun b ↦ b k ≤ a).image (fun b ↦ b k)
  if h : S.Nonempty then S.max' h else a

theorem discreteFloor_def {d : ℕ} (F : Finset (Fin d → ℝ)) (k : Fin d) (a : ℝ) :
    discreteFloor F k a =
      let S := (F.filter fun b ↦ b k ≤ a).image (fun b ↦ b k)
      if h : S.Nonempty then S.max' h else a := by rfl

/-- Generalized discrete ceiling of `a : ℝ` along coordinate `k` relative to
`F : Finset (Fin d → ℝ)`. -/
noncomputable def discreteCeil {d : ℕ} (F : Finset (Fin d → ℝ)) (k : Fin d) (a : ℝ) : ℝ :=
  let S := (F.filter fun b ↦ a ≤ b k).image (fun b ↦ b k)
  if h : S.Nonempty then S.min' h else a

theorem discreteCeil_def {d : ℕ} (F : Finset (Fin d → ℝ)) (k : Fin d) (a : ℝ) :
    discreteCeil F k a =
      let S := (F.filter fun b ↦ a ≤ b k).image (fun b ↦ b k)
      if h : S.Nonempty then S.min' h else a := by rfl

/-- The generalized discrete floor `discreteFloor F k a` never exceeds `a`. -/
theorem discreteFloor_le {d : ℕ} (F : Finset (Fin d → ℝ)) (k : Fin d) (a : ℝ) :
    discreteFloor F k a ≤ a := by
  rw [discreteFloor_def]; dsimp only; split_ifs with h
  · obtain ⟨b, hb, hbk⟩ := Finset.mem_image.mp (Finset.max'_mem _ h)
    exact hbk ▸ (Finset.mem_filter.mp hb).2
  · exact le_rfl

/-- The generalized discrete ceiling `discreteCeil F k a` is always at least `a`. -/
theorem le_discreteCeil {d : ℕ} (F : Finset (Fin d → ℝ)) (k : Fin d) (a : ℝ) :
    a ≤ discreteCeil F k a := by
  rw [discreteCeil_def]; dsimp only; split_ifs with h
  · obtain ⟨b, hb, hbk⟩ := Finset.mem_image.mp (Finset.min'_mem _ h)
    exact hbk ▸ (Finset.mem_filter.mp hb).2
  · exact le_rfl

/-- Any element `b ∈ F` with `b k ≤ a` satisfies `b k ≤ discreteFloor F k a`. -/
theorem le_discreteFloor_of_mem {d : ℕ} {F : Finset (Fin d → ℝ)} {k : Fin d} {a : ℝ}
    {b : Fin d → ℝ} (hb : b ∈ F) (hba : b k ≤ a) : b k ≤ discreteFloor F k a := by
  rw [discreteFloor_def]; dsimp only
  have hm : b k ∈ (F.filter fun c ↦ c k ≤ a).image (fun c ↦ c k) :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hb, hba⟩)
  rw [dite_eq_left ⟨b k, hm⟩]; exact Finset.le_max' _ _ hm

/-- Any element `b ∈ F` with `a ≤ b k` satisfies `discreteCeil F k a ≤ b k`. -/
theorem discreteCeil_le_of_mem {d : ℕ} {F : Finset (Fin d → ℝ)} {k : Fin d} {a : ℝ}
    {b : Fin d → ℝ} (hb : b ∈ F) (hab : a ≤ b k) : discreteCeil F k a ≤ b k := by
  rw [discreteCeil_def]; dsimp only
  have hm : b k ∈ (F.filter fun c ↦ a ≤ c k).image (fun c ↦ c k) :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hb, hab⟩)
  rw [dite_eq_left ⟨b k, hm⟩]; exact Finset.min'_le _ _ hm

/-- Whenever `F` contains an element with `b k ≤ a`, `discreteFloor F k a ∈ F.image (· k)`. -/
theorem discreteFloor_mem_image {d : ℕ} {F : Finset (Fin d → ℝ)} {k : Fin d} {a : ℝ}
    (h : ∃ b ∈ F, b k ≤ a) : discreteFloor F k a ∈ F.image (fun b ↦ b k) := by
  obtain ⟨b, hb, hba⟩ := h; rw [discreteFloor_def]; dsimp only
  have hne : ((F.filter fun c ↦ c k ≤ a).image (fun c ↦ c k)).Nonempty :=
    ⟨b k, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hb, hba⟩)⟩
  rw [dite_eq_left hne]
  exact Finset.image_subset_image (Finset.filter_subset _ F) (Finset.max'_mem _ hne)

/-- Whenever `F` contains an element with `a ≤ b k`, `discreteCeil F k a ∈ F.image (· k)`. -/
theorem discreteCeil_mem_image {d : ℕ} {F : Finset (Fin d → ℝ)} {k : Fin d} {a : ℝ}
    (h : ∃ b ∈ F, a ≤ b k) : discreteCeil F k a ∈ F.image (fun b ↦ b k) := by
  obtain ⟨b, hb, hab⟩ := h; rw [discreteCeil_def]; dsimp only
  have hne : ((F.filter fun c ↦ a ≤ c k).image (fun c ↦ c k)).Nonempty :=
    ⟨b k, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hb, hab⟩)⟩
  rw [dite_eq_left hne]
  exact Finset.image_subset_image (Finset.filter_subset _ F) (Finset.min'_mem _ hne)

/-- If `a` lies in the `k`-th coordinate projection of `F`, then `discreteFloor F k a = a`. -/
theorem discreteFloor_eq_self_of_mem_image {d : ℕ} {F : Finset (Fin d → ℝ)} {k : Fin d} {a : ℝ}
    (h : a ∈ F.image (fun b ↦ b k)) : discreteFloor F k a = a := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
  exact le_antisymm (discreteFloor_le F k (b k)) (le_discreteFloor_of_mem hb le_rfl)

/-- If `a` lies in the `k`-th coordinate projection of `F`, then `discreteCeil F k a = a`. -/
theorem discreteCeil_eq_self_of_mem_image {d : ℕ} {F : Finset (Fin d → ℝ)} {k : Fin d} {a : ℝ}
    (h : a ∈ F.image (fun b ↦ b k)) : discreteCeil F k a = a := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
  exact le_antisymm (discreteCeil_le_of_mem hb le_rfl) (le_discreteCeil F k (b k))

/-- When `a ∉ F.image (· k)` and `a` is bracketed in `F`, `discreteFloor < a < discreteCeil`. -/
theorem discreteFloor_lt_and_lt_discreteCeil {d : ℕ} {F : Finset (Fin d → ℝ)} {k : Fin d} {a : ℝ}
    (ha : a ∉ F.image (fun b ↦ b k)) (h₁ : ∃ b₁ ∈ F, b₁ k ≤ a) (h₂ : ∃ b₂ ∈ F, a ≤ b₂ k) :
    discreteFloor F k a < a ∧ a < discreteCeil F k a :=
  ⟨lt_of_le_of_ne (discreteFloor_le F k a) fun heq ↦ ha (heq ▸ discreteFloor_mem_image h₁),
   lt_of_le_of_ne (le_discreteCeil F k a) fun heq ↦ ha (heq.symm ▸ discreteCeil_mem_image h₂)⟩

private lemma card_filter_lt_of_witness {α : Type*} (F : Finset α) (pred : α → Prop)
    [DecidablePred pred] {b : α} (hb : b ∈ F) (hnot : ¬ pred b) : (F.filter pred).card < F.card :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ F)).mpr
    ⟨b, hb, fun hm ↦ hnot (Finset.mem_filter.mp hm).2⟩)

/-- Left child cardinality reduction when `discreteFloor F k a < a` and `∃ b₂ ∈ F, a ≤ b₂ k`. -/
theorem card_filter_le_discreteFloor_lt_of_lt {d : ℕ} {F : Finset (Fin d → ℝ)} {k : Fin d}
    {a : ℝ} (hlt : discreteFloor F k a < a) (h₂ : ∃ b₂ ∈ F, a ≤ b₂ k) :
    (F.filter fun b ↦ b k ≤ discreteFloor F k a).card < F.card := by
  obtain ⟨b₂, hb₂, hab₂⟩ := h₂; exact card_filter_lt_of_witness F _ hb₂ (by linarith)

/-- Right child cardinality reduction when `a < discreteCeil F k a` and `∃ b₁ ∈ F, b₁ k ≤ a`. -/
theorem card_filter_discreteCeil_le_lt_of_lt {d : ℕ} {F : Finset (Fin d → ℝ)} {k : Fin d}
    {a : ℝ} (hlt : a < discreteCeil F k a) (h₁ : ∃ b₁ ∈ F, b₁ k ≤ a) :
    (F.filter fun b ↦ discreteCeil F k a ≤ b k).card < F.card := by
  obtain ⟨b₁, hb₁, hba₁⟩ := h₁; exact card_filter_lt_of_witness F _ hb₁ (by linarith)

/-- When `a ∉ F.image (· k)` and `a` is bracketed in `F`, the floor branch reduces cardinality. -/
theorem card_filter_le_discreteFloor_lt {d : ℕ} {F : Finset (Fin d → ℝ)} {k : Fin d} {a : ℝ}
    (ha : a ∉ F.image (fun b ↦ b k)) (h₁ : ∃ b₁ ∈ F, b₁ k ≤ a) (h₂ : ∃ b₂ ∈ F, a ≤ b₂ k) :
    (F.filter fun b ↦ b k ≤ discreteFloor F k a).card < F.card :=
  card_filter_le_discreteFloor_lt_of_lt (discreteFloor_lt_and_lt_discreteCeil ha h₁ h₂).1 h₂

/-- When `a ∉ F.image (· k)` and `a` is bracketed in `F`, the ceiling branch reduces cardinality. -/
theorem card_filter_discreteCeil_le_lt {d : ℕ} {F : Finset (Fin d → ℝ)} {k : Fin d} {a : ℝ}
    (ha : a ∉ F.image (fun b ↦ b k)) (h₁ : ∃ b₁ ∈ F, b₁ k ≤ a) (h₂ : ∃ b₂ ∈ F, a ≤ b₂ k) :
    (F.filter fun b ↦ discreteCeil F k a ≤ b k).card < F.card :=
  card_filter_discreteCeil_le_lt_of_lt (discreteFloor_lt_and_lt_discreteCeil ha h₁ h₂).2 h₁

/-- The generalized discrete floor and ceiling branches cover all of `F`. -/
theorem filter_le_discreteFloor_union_ge_discreteCeil {d : ℕ} (F : Finset (Fin d → ℝ))
    (k : Fin d) (a : ℝ) :
    (F.filter fun b ↦ b k ≤ discreteFloor F k a) ∪
      (F.filter fun b ↦ discreteCeil F k a ≤ b k) = F := by
  ext b; simp only [Finset.mem_union, Finset.mem_filter]
  refine ⟨by rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb, fun hb ↦ ?_⟩
  rcases le_total (b k) a with hba | hab
  · exact Or.inl ⟨hb, le_discreteFloor_of_mem hb hba⟩
  · exact Or.inr ⟨hb, discreteCeil_le_of_mem hb hab⟩

/-- Whenever `discreteFloor F k a < discreteCeil F k a`, the floor and ceiling branches are
disjoint. -/
theorem disjoint_filter_le_discreteFloor_ge_discreteCeil {d : ℕ} (F : Finset (Fin d → ℝ))
    (k : Fin d) (a : ℝ) (hlt : discreteFloor F k a < discreteCeil F k a) :
    Disjoint (F.filter fun b ↦ b k ≤ discreteFloor F k a)
      (F.filter fun b ↦ discreteCeil F k a ≤ b k) := by
  rw [Finset.disjoint_left]; intro b hb1 hb2
  linarith [(Finset.mem_filter.mp hb1).2, (Finset.mem_filter.mp hb2).2]

/-- Non-Cartesian bi-partite stalling counterexample in dimension `d = 2`. -/
theorem exists_nonCartesian_bipartite_stall :
    ∃ (F : Finset (Fin 2 → ℝ)) (m : ℕ) (w : Fin m → ℝ) (pts : Fin m → (Fin 2 → ℝ))
      (x : Fin 2 → ℝ),
      (∀ j, pts j ∈ F) ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      (∀ k, x k = ∑ j, w j * pts j k) ∧ x ∉ F ∧
      ∀ k : Fin 2, discreteFloor F k (x k) = x k ∧ x k = discreteCeil F k (x k) := by
  let p0 : Fin 2 → ℝ := fun k ↦ if k = 0 then 0 else 1
  let p1 : Fin 2 → ℝ := fun k ↦ if k = 0 then 2 else 0
  let p2 : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else 2
  let pts : Fin 3 → (Fin 2 → ℝ) | ⟨0, _⟩ => p0 | ⟨1, _⟩ => p1 | ⟨2, _⟩ => p2
  let F : Finset (Fin 2 → ℝ) := {p0, p1, p2}
  let w : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  let x : Fin 2 → ℝ := fun _ ↦ 1
  refine ⟨F, 3, w, pts, x, fun j ↦ by fin_cases j <;> simp [F, pts],
    fun _ ↦ by norm_num [w], by norm_num [Fin.sum_univ_three, w],
    fun k ↦ by fin_cases k <;> norm_num [Fin.sum_univ_three, w, pts, p0, p1, p2, x],
    fun hx ↦ ?_, fun k ↦ ?_⟩
  · simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h0 | h1 | h2
    · exact absurd (congrFun h0 0) (by norm_num [x, p0])
    · exact absurd (congrFun h1 0) (by norm_num [x, p1])
    · exact absurd (congrFun h2 1) (by norm_num [x, p2])
  · have himg : x k ∈ F.image (fun b ↦ b k) := by
      fin_cases k
      · exact Finset.mem_image.mpr ⟨p2, by simp [F], by norm_num [p2, x]⟩
      · exact Finset.mem_image.mpr ⟨p0, by simp [F], by norm_num [p0, x]⟩
    exact ⟨discreteFloor_eq_self_of_mem_image himg, (discreteCeil_eq_self_of_mem_image himg).symm⟩

/-- For a Cartesian product `Fintype.piFinset coords`, any `x ∉ F` differs from `coords k` on
some `k`. -/
theorem exists_coord_not_mem_image_of_not_mem_piFinset {d : ℕ} (coords : Fin d → Finset ℝ)
    {x : Fin d → ℝ} (hx : x ∉ Fintype.piFinset coords) : ∃ k : Fin d, x k ∉ coords k := by
  rw [Fintype.mem_piFinset] at hx; push Not at hx; exact hx

/-- For a nonempty Cartesian product `Fintype.piFinset coords`, the `k`-th image equals
`coords k`. -/
theorem image_piFinset_eq_of_nonempty {d : ℕ} (coords : Fin d → Finset ℝ)
    (hne : ∀ j, (coords j).Nonempty) (k : Fin d) :
    (Fintype.piFinset coords).image (fun b ↦ b k) = coords k := by
  classical
  ext a; simp only [Finset.mem_image, Fintype.mem_piFinset]
  refine ⟨by rintro ⟨b, hb, rfl⟩; exact hb k, fun ha ↦ ?_⟩
  choose g hg using hne
  refine ⟨fun j ↦ if j = k then a else g j, fun j ↦ ?_, by simp⟩
  dsimp only; split_ifs with h; exacts [h ▸ ha, hg j]

end DiscreteFloorCeil

/-! ### 2. Tri-partite branching disjunction and incumbent elimination -/

section TripartiteDisjunction

/-- Existence of a tri-partite branching pivot from any fractional convex combination of segment
plans. -/
theorem exists_tripartite_pivot_of_fractional_plan {S : ℕ} {d : Fin S → ℕ}
    {allocSet : ∀ s : Fin S, Finset (Fin (d s) → ℝ)} {z : SegmentPlan allocSet → ℝ}
    (hnonneg : ∀ p, 0 ≤ z p) (hsum : ∑ p : SegmentPlan allocSet, z p = 1)
    (hfrac : ∃ p₁ : SegmentPlan allocSet, 0 < z p₁ ∧ z p₁ < 1) :
    ∃ (s : Fin S) (k : Fin (d s)) (p₀ : SegmentPlan allocSet),
      0 < z p₀ ∧ (p₀ s).1 k ≠ ∑ p : SegmentPlan allocSet, z p * (p s).1 k := by
  obtain ⟨p₁, hp₁_pos, hp₁_lt⟩ := hfrac
  have hp₂_ex : ∃ p₂ : SegmentPlan allocSet, p₂ ≠ p₁ ∧ 0 < z p₂ := by
    by_contra hnone; push Not at hnone
    have hsum1 := Fintype.sum_eq_single p₁ fun p hp ↦ le_antisymm (hnone p hp) (hnonneg p)
    linarith
  obtain ⟨p₂, hp₂_ne, hp₂_pos⟩ := hp₂_ex
  have hs_ex : ∃ s : Fin S, (p₂ s).1 ≠ (p₁ s).1 := by
    by_contra hsame; push Not at hsame; exact hp₂_ne (SegmentPlan.ext hsame)
  obtain ⟨s, hs⟩ := hs_ex
  have hk_ex : ∃ k : Fin (d s), (p₂ s).1 k ≠ (p₁ s).1 k := by
    by_contra hsame; push Not at hsame; exact hs (funext hsame)
  obtain ⟨k, hk⟩ := hk_ex
  by_cases h1 : (p₁ s).1 k = ∑ p : SegmentPlan allocSet, z p * (p s).1 k
  · exact ⟨s, k, p₂, hp₂_pos, fun h2 ↦ hk (h2.trans h1.symm)⟩
  · exact ⟨s, k, p₁, hp₁_pos, h1⟩

/-- Existence of a tri-partite branching pivot whenever `∑ p, z p * (p s).1 ∉ allocSet s`. -/
theorem exists_tripartite_pivot_of_not_mem_allocSet {S : ℕ} {d : Fin S → ℕ}
    {allocSet : ∀ s : Fin S, Finset (Fin (d s) → ℝ)} {z : SegmentPlan allocSet → ℝ}
    (hnonneg : ∀ p, 0 ≤ z p) (hsum : ∑ p : SegmentPlan allocSet, z p = 1) {s : Fin S}
    (hnot : (fun k ↦ ∑ p : SegmentPlan allocSet, z p * (p s).1 k) ∉ allocSet s) :
    ∃ (k : Fin (d s)) (p₀ : SegmentPlan allocSet),
      0 < z p₀ ∧ (p₀ s).1 k ≠ ∑ p : SegmentPlan allocSet, z p * (p s).1 k := by
  have hp₀_ex : ∃ p₀ : SegmentPlan allocSet, 0 < z p₀ := by
    by_contra hnone; push Not at hnone
    simp [fun p ↦ le_antisymm (hnone p) (hnonneg p)] at hsum
  obtain ⟨p₀, hp₀_pos⟩ := hp₀_ex
  by_contra hnone; push Not at hnone
  exact hnot ((funext fun k ↦ (hnone k p₀ hp₀_pos).symm) ▸ (p₀ s).2)

/-- Simultaneous nonemptiness of strictly lower and strictly higher active plans around a pivot. -/
theorem tripartite_active_lt_and_gt_nonempty {S : ℕ} {d : Fin S → ℕ}
    {allocSet : ∀ s : Fin S, Finset (Fin (d s) → ℝ)} {z : SegmentPlan allocSet → ℝ}
    (hnonneg : ∀ p, 0 ≤ z p) (hsum : ∑ p : SegmentPlan allocSet, z p = 1)
    {s : Fin S} {k : Fin (d s)} {p₀ : SegmentPlan allocSet}
    (hp₀ : 0 < z p₀) (hne : (p₀ s).1 k ≠ ∑ p : SegmentPlan allocSet, z p * (p s).1 k) :
    (∃ p₁ : SegmentPlan allocSet,
        0 < z p₁ ∧ (p₁ s).1 k < ∑ p : SegmentPlan allocSet, z p * (p s).1 k) ∧
      (∃ p₂ : SegmentPlan allocSet,
        0 < z p₂ ∧ ∑ p : SegmentPlan allocSet, z p * (p s).1 k < (p₂ s).1 k) := by
  let xk : ℝ := ∑ p : SegmentPlan allocSet, z p * (p s).1 k
  change (∃ p₁, 0 < z p₁ ∧ (p₁ s).1 k < xk) ∧ (∃ p₂, 0 < z p₂ ∧ xk < (p₂ s).1 k)
  have hzeroSum : ∑ p : SegmentPlan allocSet, z p * ((p s).1 k - xk) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]; ring
  have hsplit := (Finset.add_sum_erase Finset.univ (fun p ↦ z p * ((p s).1 k - xk))
    (Finset.mem_univ p₀)).symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨⟨p₀, hp₀, hlt⟩, ?_⟩; by_contra hnone; push Not at hnone
    have hrest : ∑ p ∈ Finset.univ.erase p₀, z p * ((p s).1 k - xk) ≤ 0 :=
      Finset.sum_nonpos fun p _ ↦ by
        rcases eq_or_lt_of_le (hnonneg p) with hz0 | hzpos
        · rw [← hz0, zero_mul]
        · exact mul_nonpos_of_nonneg_of_nonpos (hnonneg p) (sub_nonpos.mpr (hnone p hzpos))
    have hp₀_neg : z p₀ * ((p₀ s).1 k - xk) < 0 := mul_neg_of_pos_of_neg hp₀ (sub_neg.mpr hlt)
    linarith
  · refine ⟨?_, ⟨p₀, hp₀, hgt⟩⟩; by_contra hnone; push Not at hnone
    have hrest : 0 ≤ ∑ p ∈ Finset.univ.erase p₀, z p * ((p s).1 k - xk) :=
      Finset.sum_nonneg fun p _ ↦ by
        rcases eq_or_lt_of_le (hnonneg p) with hz0 | hzpos
        · rw [← hz0, zero_mul]
        · exact mul_nonneg (hnonneg p) (sub_nonneg.mpr (hnone p hzpos))
    have hp₀_pos : 0 < z p₀ * ((p₀ s).1 k - xk) := mul_pos hp₀ (sub_pos.mpr hgt)
    linarith

/-- Strict cardinality reduction for the left tri-partite child `{b ∈ allocSet s | b k < xk}`. -/
theorem card_tripartite_left_lt {S : ℕ} {d : Fin S → ℕ}
    {allocSet : ∀ s : Fin S, Finset (Fin (d s) → ℝ)} {z : SegmentPlan allocSet → ℝ}
    (hnonneg : ∀ p, 0 ≤ z p) (hsum : ∑ p : SegmentPlan allocSet, z p = 1)
    {s : Fin S} {k : Fin (d s)} {p₀ : SegmentPlan allocSet}
    (hp₀ : 0 < z p₀) (hne : (p₀ s).1 k ≠ ∑ p : SegmentPlan allocSet, z p * (p s).1 k) :
    ((allocSet s).filter fun b ↦
      b k < ∑ p : SegmentPlan allocSet, z p * (p s).1 k).card < (allocSet s).card := by
  obtain ⟨_, ⟨p₂, _, hp₂_gt⟩⟩ := tripartite_active_lt_and_gt_nonempty hnonneg hsum hp₀ hne
  exact card_filter_lt_of_witness (allocSet s) _ (p₂ s).2 (by linarith)

/-- Strict cardinality reduction for the middle tri-partite child `{b ∈ allocSet s | b k = xk}`. -/
theorem card_tripartite_mid_lt {S : ℕ} {d : Fin S → ℕ}
    {allocSet : ∀ s : Fin S, Finset (Fin (d s) → ℝ)} {z : SegmentPlan allocSet → ℝ}
    (_hnonneg : ∀ p, 0 ≤ z p) (_hsum : ∑ p : SegmentPlan allocSet, z p = 1)
    {s : Fin S} {k : Fin (d s)} {p₀ : SegmentPlan allocSet}
    (_hp₀ : 0 < z p₀) (hne : (p₀ s).1 k ≠ ∑ p : SegmentPlan allocSet, z p * (p s).1 k) :
    ((allocSet s).filter fun b ↦
      b k = ∑ p : SegmentPlan allocSet, z p * (p s).1 k).card < (allocSet s).card :=
  card_filter_lt_of_witness (allocSet s) _ (p₀ s).2 hne

/-- Strict cardinality reduction for the right tri-partite child `{b ∈ allocSet s | xk < b k}`. -/
theorem card_tripartite_right_lt {S : ℕ} {d : Fin S → ℕ}
    {allocSet : ∀ s : Fin S, Finset (Fin (d s) → ℝ)} {z : SegmentPlan allocSet → ℝ}
    (hnonneg : ∀ p, 0 ≤ z p) (hsum : ∑ p : SegmentPlan allocSet, z p = 1)
    {s : Fin S} {k : Fin (d s)} {p₀ : SegmentPlan allocSet}
    (hp₀ : 0 < z p₀) (hne : (p₀ s).1 k ≠ ∑ p : SegmentPlan allocSet, z p * (p s).1 k) :
    ((allocSet s).filter fun b ↦
      ∑ p : SegmentPlan allocSet, z p * (p s).1 k < b k).card < (allocSet s).card := by
  obtain ⟨⟨p₁, _, hp₁_lt⟩, _⟩ := tripartite_active_lt_and_gt_nonempty hnonneg hsum hp₀ hne
  exact card_filter_lt_of_witness (allocSet s) _ (p₁ s).2 (by linarith)

/-- Subset of segment plans of `P` whose epoch allocations all lie inside `subAlloc`. -/
noncomputable def subAllocPlans {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) (subAlloc : ∀ i s, Finset (Fin (d i s) → ℝ))
    (i : Fin n) : Finset (SegmentPlan (P.allocSet i)) :=
  Finset.univ.filter fun p ↦ ∀ s, (p s).1 ∈ subAlloc i s

theorem subAllocPlans_def {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) (subAlloc : ∀ i s, Finset (Fin (d i s) → ℝ))
    (i : Fin n) :
    subAllocPlans P subAlloc i = Finset.univ.filter fun p ↦ ∀ s, (p s).1 ∈ subAlloc i s := by rfl

@[grind =] theorem mem_subAllocPlans_iff {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {subAlloc : ∀ i s, Finset (Fin (d i s) → ℝ)}
    {i : Fin n} {p : SegmentPlan (P.allocSet i)} :
    p ∈ subAllocPlans P subAlloc i ↔ ∀ s, (p s).1 ∈ subAlloc i s := by
  rw [subAllocPlans_def, Finset.mem_filter]; simp

@[simp] theorem subAllocPlans_univ_eq {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) (i : Fin n) :
    subAllocPlans P P.allocSet i = Finset.univ := by ext p; simp [mem_subAllocPlans_iff, (p _).2]

theorem subAllocPlans_univ {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) :
    subAllocPlans P P.allocSet = fun _ ↦ Finset.univ := funext (subAllocPlans_univ_eq P)

theorem subAllocPlans_mono {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) {subAlloc₁ subAlloc₂ : ∀ i s, Finset (Fin (d i s) → ℝ)}
    (hsub : ∀ i s, subAlloc₁ i s ⊆ subAlloc₂ i s) (i : Fin n) :
    subAllocPlans P subAlloc₁ i ⊆ subAllocPlans P subAlloc₂ i := fun _ hp ↦
  mem_subAllocPlans_iff.mpr fun s ↦ hsub i s (mem_subAllocPlans_iff.mp hp s)

/-- Update the local allocation set at `(i₀, s₀)` by filtering with predicate `pred`. -/
def filterSubAlloc {n S : ℕ} {d : Fin n → Fin S → ℕ}
    (subAlloc : ∀ i s, Finset (Fin (d i s) → ℝ)) (i₀ : Fin n) (s₀ : Fin S)
    (pred : (Fin (d i₀ s₀) → ℝ) → Prop) [DecidablePred pred] :
    ∀ i s, Finset (Fin (d i s) → ℝ) := fun i s ↦
  if h : i = i₀ ∧ s = s₀ then h.1 ▸ h.2 ▸ ((subAlloc i₀ s₀).filter pred) else subAlloc i s

theorem filterSubAlloc_def {n S : ℕ} {d : Fin n → Fin S → ℕ}
    (subAlloc : ∀ i s, Finset (Fin (d i s) → ℝ)) (i₀ : Fin n) (s₀ : Fin S)
    (pred : (Fin (d i₀ s₀) → ℝ) → Prop) [DecidablePred pred] :
    filterSubAlloc subAlloc i₀ s₀ pred = fun i s ↦
      if h : i = i₀ ∧ s = s₀ then h.1 ▸ h.2 ▸ ((subAlloc i₀ s₀).filter pred)
      else subAlloc i s := by rfl

@[simp] theorem filterSubAlloc_self {n S : ℕ} {d : Fin n → Fin S → ℕ}
    (subAlloc : ∀ i s, Finset (Fin (d i s) → ℝ)) (i₀ : Fin n) (s₀ : Fin S)
    (pred : (Fin (d i₀ s₀) → ℝ) → Prop) [DecidablePred pred] :
    filterSubAlloc subAlloc i₀ s₀ pred i₀ s₀ = (subAlloc i₀ s₀).filter pred := by
  rw [filterSubAlloc_def]; dsimp only; rw [dite_eq_left ⟨rfl, rfl⟩]

theorem filterSubAlloc_of_ne {n S : ℕ} {d : Fin n → Fin S → ℕ}
    (subAlloc : ∀ i s, Finset (Fin (d i s) → ℝ)) {i₀ i : Fin n} {s₀ s : Fin S}
    (h : ¬ (i = i₀ ∧ s = s₀)) (pred : (Fin (d i₀ s₀) → ℝ) → Prop) [DecidablePred pred] :
    filterSubAlloc subAlloc i₀ s₀ pred i s = subAlloc i s := by
  rw [filterSubAlloc_def]; dsimp only; rw [dite_eq_right h]

theorem filterSubAlloc_subset {n S : ℕ} {d : Fin n → Fin S → ℕ}
    (subAlloc : ∀ i s, Finset (Fin (d i s) → ℝ)) (i₀ : Fin n) (s₀ : Fin S)
    (pred : (Fin (d i₀ s₀) → ℝ) → Prop) [DecidablePred pred] (i : Fin n) (s : Fin S) :
    filterSubAlloc subAlloc i₀ s₀ pred i s ⊆ subAlloc i s := by
  by_cases h : i = i₀ ∧ s = s₀
  · rcases h with ⟨rfl, rfl⟩; rw [filterSubAlloc_self]; exact Finset.filter_subset _ _
  · rw [filterSubAlloc_of_ne subAlloc h]

theorem exists_active_lt_and_gt_in_subAlloc {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {subAlloc : ∀ i s, Finset (Fin (d i s) → ℝ)}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsRestrictedLPFeasible P (subAllocPlans P subAlloc) z yZ yR)
    {i₀ : Fin n} {s₀ : Fin S} {k₀ : Fin (d i₀ s₀)} {p₀ : SegmentPlan (P.allocSet i₀)}
    (hp₀ : 0 < z i₀ p₀) (hne : (p₀ s₀).1 k₀ ≠ naturalAlloc P z i₀ s₀ k₀) :
    (∃ p₁ ∈ subAllocPlans P subAlloc i₀,
        0 < z i₀ p₁ ∧ (p₁ s₀).1 k₀ < naturalAlloc P z i₀ s₀ k₀) ∧
      (∃ p₂ ∈ subAllocPlans P subAlloc i₀,
        0 < z i₀ p₂ ∧ naturalAlloc P z i₀ s₀ k₀ < (p₂ s₀).1 k₀) := by
  simp_rw [naturalAlloc_apply] at hne ⊢
  obtain ⟨⟨p₁, hp₁, hlt⟩, ⟨p₂, hp₂, hgt⟩⟩ :=
    tripartite_active_lt_and_gt_nonempty (hz.nonneg i₀) (hz.sum_univ_eq_one i₀) hp₀ hne
  refine ⟨⟨p₁, ?_, hp₁, hlt⟩, ⟨p₂, ?_, hp₂, hgt⟩⟩ <;>
    · by_contra hnot; have hz0 := hz.eq_zero_of_not_mem hnot; linarith

private lemma not_isRestrictedLPFeasible_filter_of_witness {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (subAlloc : ∀ i s, Finset (Fin (d i s) → ℝ))
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    {i₀ : Fin n} {s₀ : Fin S} {pred : (Fin (d i₀ s₀) → ℝ) → Prop} [DecidablePred pred]
    {p : SegmentPlan (P.allocSet i₀)} (hp : 0 < z i₀ p) (hnot : ¬ pred (p s₀).1) :
    ¬ IsRestrictedLPFeasible P (subAllocPlans P (filterSubAlloc subAlloc i₀ s₀ pred)) z yZ yR := by
  intro hfeas
  have hp_not : p ∉ subAllocPlans P (filterSubAlloc subAlloc i₀ s₀ pred) i₀ := fun hm ↦ by
    have hs := (mem_subAllocPlans_iff.mp hm) s₀
    rw [filterSubAlloc_self, Finset.mem_filter] at hs; exact hnot hs.2
  linarith [hfeas.eq_zero_of_not_mem hp_not]

/-- **Left tri-partite child incumbent elimination**: `z` is not LP feasible in `< xk`. -/
theorem tripartite_eliminates_incumbent_left {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {subAlloc : ∀ i s, Finset (Fin (d i s) → ℝ)}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsRestrictedLPFeasible P (subAllocPlans P subAlloc) z yZ yR)
    {i₀ : Fin n} {s₀ : Fin S} {k₀ : Fin (d i₀ s₀)} {p₀ : SegmentPlan (P.allocSet i₀)}
    (hp₀ : 0 < z i₀ p₀) (hne : (p₀ s₀).1 k₀ ≠ naturalAlloc P z i₀ s₀ k₀) :
    ¬ IsRestrictedLPFeasible P (subAllocPlans P (filterSubAlloc subAlloc i₀ s₀ fun b ↦
      b k₀ < naturalAlloc P z i₀ s₀ k₀)) z yZ yR := by
  obtain ⟨_, ⟨p₂, _, hp₂_pos, hp₂_gt⟩⟩ := exists_active_lt_and_gt_in_subAlloc hz hp₀ hne
  exact not_isRestrictedLPFeasible_filter_of_witness subAlloc hp₂_pos (by linarith)

/-- **Middle tri-partite child incumbent elimination**: `z` is not LP feasible in `= xk`. -/
theorem tripartite_eliminates_incumbent_mid {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (subAlloc : ∀ i s, Finset (Fin (d i s) → ℝ))
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    {i₀ : Fin n} {s₀ : Fin S} {k₀ : Fin (d i₀ s₀)} {p₀ : SegmentPlan (P.allocSet i₀)}
    (hp₀ : 0 < z i₀ p₀) (hne : (p₀ s₀).1 k₀ ≠ naturalAlloc P z i₀ s₀ k₀) :
    ¬ IsRestrictedLPFeasible P (subAllocPlans P (filterSubAlloc subAlloc i₀ s₀ fun b ↦
      b k₀ = naturalAlloc P z i₀ s₀ k₀)) z yZ yR :=
  not_isRestrictedLPFeasible_filter_of_witness subAlloc hp₀ hne

/-- **Right tri-partite child incumbent elimination**: `z` is not LP feasible in `> xk`. -/
theorem tripartite_eliminates_incumbent_right {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {subAlloc : ∀ i s, Finset (Fin (d i s) → ℝ)}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsRestrictedLPFeasible P (subAllocPlans P subAlloc) z yZ yR)
    {i₀ : Fin n} {s₀ : Fin S} {k₀ : Fin (d i₀ s₀)} {p₀ : SegmentPlan (P.allocSet i₀)}
    (hp₀ : 0 < z i₀ p₀) (hne : (p₀ s₀).1 k₀ ≠ naturalAlloc P z i₀ s₀ k₀) :
    ¬ IsRestrictedLPFeasible P (subAllocPlans P (filterSubAlloc subAlloc i₀ s₀ fun b ↦
      naturalAlloc P z i₀ s₀ k₀ < b k₀)) z yZ yR := by
  obtain ⟨⟨p₁, _, hp₁_pos, hp₁_lt⟩, _⟩ := exists_active_lt_and_gt_in_subAlloc hz hp₀ hne
  exact not_isRestrictedLPFeasible_filter_of_witness subAlloc hp₁_pos (by linarith)

/-- Root-level left tri-partite incumbent elimination from `IsMasterLPFeasible`. -/
theorem tripartite_eliminates_master_incumbent_left {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsMasterLPFeasible P z yZ yR)
    {i₀ : Fin n} {s₀ : Fin S} {k₀ : Fin (d i₀ s₀)} {p₀ : SegmentPlan (P.allocSet i₀)}
    (hp₀ : 0 < z i₀ p₀) (hne : (p₀ s₀).1 k₀ ≠ naturalAlloc P z i₀ s₀ k₀) :
    ¬ IsRestrictedLPFeasible P (subAllocPlans P (filterSubAlloc P.allocSet i₀ s₀ fun b ↦
      b k₀ < naturalAlloc P z i₀ s₀ k₀)) z yZ yR :=
  tripartite_eliminates_incumbent_left
    (subAllocPlans_univ P ▸ hz.to_isRestrictedLPFeasible_univ) hp₀ hne

/-- Root-level middle tri-partite incumbent elimination from `IsMasterLPFeasible`. -/
theorem tripartite_eliminates_master_incumbent_mid {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (_hz : IsMasterLPFeasible P z yZ yR)
    {i₀ : Fin n} {s₀ : Fin S} {k₀ : Fin (d i₀ s₀)} {p₀ : SegmentPlan (P.allocSet i₀)}
    (hp₀ : 0 < z i₀ p₀) (hne : (p₀ s₀).1 k₀ ≠ naturalAlloc P z i₀ s₀ k₀) :
    ¬ IsRestrictedLPFeasible P (subAllocPlans P (filterSubAlloc P.allocSet i₀ s₀ fun b ↦
      b k₀ = naturalAlloc P z i₀ s₀ k₀)) z yZ yR :=
  tripartite_eliminates_incumbent_mid P.allocSet hp₀ hne

/-- Root-level right tri-partite incumbent elimination from `IsMasterLPFeasible`. -/
theorem tripartite_eliminates_master_incumbent_right {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsMasterLPFeasible P z yZ yR)
    {i₀ : Fin n} {s₀ : Fin S} {k₀ : Fin (d i₀ s₀)} {p₀ : SegmentPlan (P.allocSet i₀)}
    (hp₀ : 0 < z i₀ p₀) (hne : (p₀ s₀).1 k₀ ≠ naturalAlloc P z i₀ s₀ k₀) :
    ¬ IsRestrictedLPFeasible P (subAllocPlans P (filterSubAlloc P.allocSet i₀ s₀ fun b ↦
      naturalAlloc P z i₀ s₀ k₀ < b k₀)) z yZ yR :=
  tripartite_eliminates_incumbent_right
    (subAllocPlans_univ P ▸ hz.to_isRestrictedLPFeasible_univ) hp₀ hne

theorem exists_pos_in_subPlans {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsRestrictedLPFeasible P subPlans z yZ yR) (i₀ : Fin n) :
    ∃ p₀ ∈ subPlans i₀, 0 < z i₀ p₀ := by
  by_contra hnone; push Not at hnone
  have hsum := hz.sum_subPlans_eq_one i₀
  rw [Finset.sum_eq_zero fun p hp ↦ le_antisymm (hnone p hp) (hz.nonneg i₀ p)] at hsum
  norm_num at hsum

/-- No LP-feasible solution in the left tri-partite branch can attain `naturalAlloc = xk`. -/
theorem tripartite_left_naturalAlloc_lt {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {subAlloc : ∀ i s, Finset (Fin (d i s) → ℝ)}
    {i₀ : Fin n} {s₀ : Fin S} {k₀ : Fin (d i₀ s₀)} {xk : ℝ}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsRestrictedLPFeasible P
      (subAllocPlans P (filterSubAlloc subAlloc i₀ s₀ fun b ↦ b k₀ < xk)) z yZ yR) :
    naturalAlloc P z i₀ s₀ k₀ < xk := by
  let S_L := subAllocPlans P (filterSubAlloc subAlloc i₀ s₀ fun b ↦ b k₀ < xk) i₀
  obtain ⟨p₀, hp₀_mem, hp₀_pos⟩ := exists_pos_in_subPlans hz i₀
  have hp_lt : ∀ p ∈ S_L, (p s₀).1 k₀ < xk := fun p hp ↦ by
    have hs := (mem_subAllocPlans_iff.mp hp) s₀
    rw [filterSubAlloc_self, Finset.mem_filter] at hs; exact hs.2
  have hnat := naturalAlloc_eq_sum_subPlans P (fun _ _ hp ↦ hz.eq_zero_of_not_mem hp) i₀ s₀ k₀
  have hsum_lt := Finset.sum_lt_sum
    (fun p hp ↦ mul_le_mul_of_nonneg_left (hp_lt p hp).le (hz.nonneg i₀ p))
    ⟨p₀, hp₀_mem, mul_lt_mul_of_pos_left (hp_lt p₀ hp₀_mem) hp₀_pos⟩
  have hrhs : (∑ p ∈ S_L, z i₀ p * xk) = xk := by
    rw [← Finset.sum_mul, hz.sum_subPlans_eq_one i₀, one_mul]
  linarith

/-- No LP-feasible solution in the right tri-partite branch can attain `naturalAlloc = xk`. -/
theorem tripartite_right_lt_naturalAlloc {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {subAlloc : ∀ i s, Finset (Fin (d i s) → ℝ)}
    {i₀ : Fin n} {s₀ : Fin S} {k₀ : Fin (d i₀ s₀)} {xk : ℝ}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsRestrictedLPFeasible P
      (subAllocPlans P (filterSubAlloc subAlloc i₀ s₀ fun b ↦ xk < b k₀)) z yZ yR) :
    xk < naturalAlloc P z i₀ s₀ k₀ := by
  let S_R := subAllocPlans P (filterSubAlloc subAlloc i₀ s₀ fun b ↦ xk < b k₀) i₀
  obtain ⟨p₀, hp₀_mem, hp₀_pos⟩ := exists_pos_in_subPlans hz i₀
  have hp_gt : ∀ p ∈ S_R, xk < (p s₀).1 k₀ := fun p hp ↦ by
    have hs := (mem_subAllocPlans_iff.mp hp) s₀
    rw [filterSubAlloc_self, Finset.mem_filter] at hs; exact hs.2
  have hnat := naturalAlloc_eq_sum_subPlans P (fun _ _ hp ↦ hz.eq_zero_of_not_mem hp) i₀ s₀ k₀
  have hsum_lt := Finset.sum_lt_sum
    (fun p hp ↦ mul_le_mul_of_nonneg_left (hp_gt p hp).le (hz.nonneg i₀ p))
    ⟨p₀, hp₀_mem, mul_lt_mul_of_pos_left (hp_gt p₀ hp₀_mem) hp₀_pos⟩
  have hlhs : (∑ p ∈ S_R, z i₀ p * xk) = xk := by
    rw [← Finset.sum_mul, hz.sum_subPlans_eq_one i₀, one_mul]
  linarith

theorem isRestrictedLPFeasible_filterSubAlloc_of_unique_plan
    {n S q r : ℕ} {d : Fin n → Fin S → ℕ} {P : BlockAllocationProgram n S q r d}
    {subAlloc : ∀ i s, Finset (Fin (d i s) → ℝ)}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsRestrictedLPFeasible P (subAllocPlans P subAlloc) z yZ yR)
    {i₀ : Fin n} {pStar : SegmentPlan (P.allocSet i₀)}
    (hpStar_one : z i₀ pStar = 1) (hpStar_zero : ∀ q ≠ pStar, z i₀ q = 0)
    {s₀ : Fin S} {pred : (Fin (d i₀ s₀) → ℝ) → Prop} [DecidablePred pred]
    (hpred : pred ((pStar s₀).1)) :
    IsRestrictedLPFeasible P (subAllocPlans P (filterSubAlloc subAlloc i₀ s₀ pred)) z yZ yR := by
  have hpStar_mem : pStar ∈ subAllocPlans P subAlloc i₀ := by
    by_contra hnot; have hz0 := hz.eq_zero_of_not_mem hnot; linarith
  have hpStar_child : pStar ∈ subAllocPlans P (filterSubAlloc subAlloc i₀ s₀ pred) i₀ := by
    rw [mem_subAllocPlans_iff]; intro s; by_cases hs : s = s₀
    · subst hs; rw [filterSubAlloc_self, Finset.mem_filter]
      exact ⟨mem_subAllocPlans_iff.mp hpStar_mem s, hpred⟩
    · rw [filterSubAlloc_of_ne subAlloc fun h ↦ hs h.2]; exact mem_subAllocPlans_iff.mp hpStar_mem s
  refine isRestrictedLPFeasible_iff.mpr ⟨hz.nonneg, fun i p hp ↦ ?_, fun i ↦ ?_, hz.le_coupling⟩
  · by_cases hi : i = i₀
    · subst hi; exact hpStar_zero p fun heq ↦ hp (heq ▸ hpStar_child)
    · exact hz.eq_zero_of_not_mem fun hm ↦ hp (mem_subAllocPlans_iff.mpr fun s ↦ by
        rw [filterSubAlloc_of_ne subAlloc fun h ↦ hi h.1]; exact mem_subAllocPlans_iff.mp hm s)
  · by_cases hi : i = i₀
    · subst hi; rw [Finset.sum_eq_single pStar (fun q _ hne ↦ hpStar_zero q hne)
        fun hnot ↦ absurd hpStar_child hnot, hpStar_one]
    · have heq : subAllocPlans P (filterSubAlloc subAlloc i₀ s₀ pred) i =
          subAllocPlans P subAlloc i := by
        ext p; simp only [mem_subAllocPlans_iff]
        exact forall_congr' fun s ↦ by rw [filterSubAlloc_of_ne subAlloc fun h ↦ hi h.1]
      rw [heq]; exact hz.sum_subPlans_eq_one i

/-- **Tri-partite integer feasibility partition**: every binary plan solution in `subAlloc`
belongs to at least one of the three tri-partite child branches (`< xk`, `= xk`, `> xk`). -/
theorem tripartite_partition_intFeasible {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) (subAlloc : ∀ i s, Finset (Fin (d i s) → ℝ))
    (i₀ : Fin n) (s₀ : Fin S) (k₀ : Fin (d i₀ s₀)) (xk : ℝ)
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ}
    (hbin : ∀ i p, z i p = 0 ∨ z i p = 1) :
    IsRestrictedLPFeasible P (subAllocPlans P subAlloc) z (fun l ↦ (yZ l : ℝ)) yR ↔
      IsRestrictedLPFeasible P (subAllocPlans P (filterSubAlloc subAlloc i₀ s₀ fun b ↦ b k₀ < xk))
          z (fun l ↦ (yZ l : ℝ)) yR ∨
        IsRestrictedLPFeasible P
          (subAllocPlans P (filterSubAlloc subAlloc i₀ s₀ fun b ↦ b k₀ = xk))
          z (fun l ↦ (yZ l : ℝ)) yR ∨
        IsRestrictedLPFeasible P
          (subAllocPlans P (filterSubAlloc subAlloc i₀ s₀ fun b ↦ xk < b k₀))
          z (fun l ↦ (yZ l : ℝ)) yR := by
  constructor
  · intro hz
    obtain ⟨pStar, hpStar_one, hpStar_uniq⟩ := exists_unique_plan_of_isMasterIntFeasible
      (isMasterIntFeasible_iff.mpr ⟨hz.to_isMasterLPFeasible, hbin⟩) i₀
    have hpStar_zero : ∀ q ≠ pStar, z i₀ q = 0 := fun q hne ↦
      (hbin i₀ q).resolve_right fun hq1 ↦ hne (hpStar_uniq q hq1)
    rcases lt_trichotomy ((pStar s₀).1 k₀) xk with hlt | heq | hgt
    · exact Or.inl (isRestrictedLPFeasible_filterSubAlloc_of_unique_plan hz
        hpStar_one hpStar_zero hlt)
    · exact Or.inr (Or.inl (isRestrictedLPFeasible_filterSubAlloc_of_unique_plan hz
        hpStar_one hpStar_zero heq))
    · exact Or.inr (Or.inr (isRestrictedLPFeasible_filterSubAlloc_of_unique_plan hz
        hpStar_one hpStar_zero hgt))
  · rintro (h | h | h) <;>
      exact h.mono (subAllocPlans_mono P fun i s ↦ filterSubAlloc_subset subAlloc i₀ s₀ _ i s)

/-- Root-level tri-partite partition of `IsMasterIntFeasible` solutions across the three
children. -/
theorem tripartite_partition_masterIntFeasible {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d)
    (i₀ : Fin n) (s₀ : Fin S) (k₀ : Fin (d i₀ s₀)) (xk : ℝ)
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ} :
    IsMasterIntFeasible P z yZ yR ↔
      (IsRestrictedLPFeasible P
          (subAllocPlans P (filterSubAlloc P.allocSet i₀ s₀ fun b ↦ b k₀ < xk))
          z (fun l ↦ (yZ l : ℝ)) yR ∧ ∀ i p, z i p = 0 ∨ z i p = 1) ∨
        (IsRestrictedLPFeasible P
          (subAllocPlans P (filterSubAlloc P.allocSet i₀ s₀ fun b ↦ b k₀ = xk))
          z (fun l ↦ (yZ l : ℝ)) yR ∧ ∀ i p, z i p = 0 ∨ z i p = 1) ∨
        (IsRestrictedLPFeasible P
          (subAllocPlans P (filterSubAlloc P.allocSet i₀ s₀ fun b ↦ xk < b k₀))
          z (fun l ↦ (yZ l : ℝ)) yR ∧ ∀ i p, z i p = 0 ∨ z i p = 1) := by
  rw [isMasterIntFeasible_iff]; refine ⟨fun ⟨hz, hbin⟩ ↦ ?_, ?_⟩
  · have hz' : IsRestrictedLPFeasible P (subAllocPlans P P.allocSet) z
        (fun l ↦ (yZ l : ℝ)) yR := subAllocPlans_univ P ▸ hz.to_isRestrictedLPFeasible_univ
    rcases (tripartite_partition_intFeasible P P.allocSet i₀ s₀ k₀ xk hbin).mp hz' with
      h | h | h
    · exact Or.inl ⟨h, hbin⟩
    · exact Or.inr (Or.inl ⟨h, hbin⟩)
    · exact Or.inr (Or.inr ⟨h, hbin⟩)
  · rintro (⟨h, hbin⟩ | ⟨h, hbin⟩ | ⟨h, hbin⟩) <;> exact ⟨h.to_isMasterLPFeasible, hbin⟩

end TripartiteDisjunction

/-! ### 3. Branch-and-bound subproblems and node LP attainment -/

section NodeFormulations

/-- A branch-and-bound subproblem node for `P` with bounds `[yLower, yUpper]` and `subAlloc`. -/
@[ext] structure BranchSubproblem {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) where
  /-- Lower bounds on integer global variables. -/
  yLower : Fin q → ℤ
  /-- Upper bounds on integer global variables. -/
  yUpper : Fin q → ℤ
  /-- Restricted finite local allocation sets for each segment and epoch. -/
  subAlloc : ∀ i s, Finset (Fin (d i s) → ℝ)
  /-- Containment of restricted local allocation sets inside `P.allocSet`. -/
  subAlloc_subset : ∀ i s, subAlloc i s ⊆ P.allocSet i s

/-- A mixed-integer solution `(z, yZ, yR)` to a block-allocation program `P`. -/
@[ext] structure BranchSolution {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) where
  /-- Segment plan selection weights. -/
  z : ∀ i, SegmentPlan (P.allocSet i) → ℝ
  /-- Integer global variable vector. -/
  yZ : Fin q → ℤ
  /-- Continuous global variable vector. -/
  yR : Fin r → ℝ

/-- Root branch-and-bound subproblem with full local allocation sets `P.allocSet`. -/
def rootNode {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) (yLower yUpper : Fin q → ℤ) : BranchSubproblem P :=
  ⟨yLower, yUpper, P.allocSet, fun _ _ ↦ Finset.Subset.rfl⟩

theorem rootNode_def {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) (yLower yUpper : Fin q → ℤ) :
    rootNode P yLower yUpper = ⟨yLower, yUpper, P.allocSet, fun _ _ ↦ Finset.Subset.rfl⟩ := by rfl

/-- LP relaxation feasibility at branch-and-bound node `node`. -/
def IsNodeLPFeasible {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℝ) (yR : Fin r → ℝ) : Prop :=
  IsRestrictedLPFeasible P (subAllocPlans P node.subAlloc) z yZ yR ∧
    ∀ l : Fin q, (node.yLower l : ℝ) ≤ yZ l ∧ yZ l ≤ (node.yUpper l : ℝ)

theorem isNodeLPFeasible_def {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℝ) (yR : Fin r → ℝ) :
    IsNodeLPFeasible node z yZ yR =
      (IsRestrictedLPFeasible P (subAllocPlans P node.subAlloc) z yZ yR ∧
        ∀ l : Fin q, (node.yLower l : ℝ) ≤ yZ l ∧ yZ l ≤ (node.yUpper l : ℝ)) := by rfl

@[grind =] theorem isNodeLPFeasible_iff {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {node : BranchSubproblem P}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ} :
    IsNodeLPFeasible node z yZ yR ↔
      IsRestrictedLPFeasible P (subAllocPlans P node.subAlloc) z yZ yR ∧
        ∀ l : Fin q, (node.yLower l : ℝ) ≤ yZ l ∧ yZ l ≤ (node.yUpper l : ℝ) := .rfl

theorem IsNodeLPFeasible.isRestrictedLPFeasible {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {node : BranchSubproblem P}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsNodeLPFeasible node z yZ yR) :
    IsRestrictedLPFeasible P (subAllocPlans P node.subAlloc) z yZ yR := hz.1

theorem IsNodeLPFeasible.to_isMasterLPFeasible {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {node : BranchSubproblem P}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsNodeLPFeasible node z yZ yR) : IsMasterLPFeasible P z yZ yR :=
  hz.1.to_isMasterLPFeasible

theorem IsNodeLPFeasible.y_bounds {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {node : BranchSubproblem P}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsNodeLPFeasible node z yZ yR) (l : Fin q) :
    (node.yLower l : ℝ) ≤ yZ l ∧ yZ l ≤ (node.yUpper l : ℝ) := hz.2 l

/-- Mixed-integer feasibility at branch-and-bound node `node`. -/
def IsNodeIntFeasible {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℤ) (yR : Fin r → ℝ) : Prop :=
  IsNodeLPFeasible node z (fun l ↦ (yZ l : ℝ)) yR ∧ ∀ i p, z i p = 0 ∨ z i p = 1

theorem isNodeIntFeasible_def {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℤ) (yR : Fin r → ℝ) :
    IsNodeIntFeasible node z yZ yR =
      (IsNodeLPFeasible node z (fun l ↦ (yZ l : ℝ)) yR ∧ ∀ i p, z i p = 0 ∨ z i p = 1) := by rfl

@[grind =] theorem isNodeIntFeasible_iff {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {node : BranchSubproblem P}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ} :
    IsNodeIntFeasible node z yZ yR ↔
      IsNodeLPFeasible node z (fun l ↦ (yZ l : ℝ)) yR ∧ ∀ i p, z i p = 0 ∨ z i p = 1 := .rfl

theorem IsNodeIntFeasible.to_isMasterIntFeasible {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {node : BranchSubproblem P}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ}
    (hz : IsNodeIntFeasible node z yZ yR) : IsMasterIntFeasible P z yZ yR :=
  isMasterIntFeasible_iff.mpr ⟨hz.1.to_isMasterLPFeasible, hz.2⟩

/-- Node LP relaxation optimality at `node`. -/
def IsNodeLPOptimal {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℝ) (yR : Fin r → ℝ) : Prop :=
  IsNodeLPFeasible node z yZ yR ∧
    ∀ z' yZ' yR', IsNodeLPFeasible node z' yZ' yR' →
      masterObjective P z yZ yR ≤ masterObjective P z' yZ' yR'

theorem isNodeLPOptimal_def {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℝ) (yR : Fin r → ℝ) :
    IsNodeLPOptimal node z yZ yR =
      (IsNodeLPFeasible node z yZ yR ∧
        ∀ z' yZ' yR', IsNodeLPFeasible node z' yZ' yR' →
          masterObjective P z yZ yR ≤ masterObjective P z' yZ' yR') := by rfl

@[grind =] theorem isNodeLPOptimal_iff {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {node : BranchSubproblem P}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ} :
    IsNodeLPOptimal node z yZ yR ↔
      IsNodeLPFeasible node z yZ yR ∧
        ∀ z' yZ' yR', IsNodeLPFeasible node z' yZ' yR' →
          masterObjective P z yZ yR ≤ masterObjective P z' yZ' yR' := .rfl

/-- Mixed-integer optimality at `node`. -/
def IsNodeIntOptimal {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℤ) (yR : Fin r → ℝ) : Prop :=
  IsNodeIntFeasible node z yZ yR ∧
    ∀ z' yZ' yR', IsNodeIntFeasible node z' yZ' yR' →
      masterObjective P z (fun l ↦ (yZ l : ℝ)) yR ≤
        masterObjective P z' (fun l ↦ (yZ' l : ℝ)) yR'

theorem isNodeIntOptimal_def {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℤ) (yR : Fin r → ℝ) :
    IsNodeIntOptimal node z yZ yR =
      (IsNodeIntFeasible node z yZ yR ∧
        ∀ z' yZ' yR', IsNodeIntFeasible node z' yZ' yR' →
          masterObjective P z (fun l ↦ (yZ l : ℝ)) yR ≤
            masterObjective P z' (fun l ↦ (yZ' l : ℝ)) yR') := by rfl

@[grind =] theorem isNodeIntOptimal_iff {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {node : BranchSubproblem P}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ} :
    IsNodeIntOptimal node z yZ yR ↔
      IsNodeIntFeasible node z yZ yR ∧
        ∀ z' yZ' yR', IsNodeIntFeasible node z' yZ' yR' →
          masterObjective P z (fun l ↦ (yZ l : ℝ)) yR ≤
            masterObjective P z' (fun l ↦ (yZ' l : ℝ)) yR' := .rfl

theorem isNodeIntFeasible_rootNode_iff {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) (yLower yUpper : Fin q → ℤ)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℤ) (yR : Fin r → ℝ) :
    IsNodeIntFeasible (rootNode P yLower yUpper) z yZ yR ↔
      IsMasterIntFeasible P z yZ yR ∧ ∀ l : Fin q, yLower l ≤ yZ l ∧ yZ l ≤ yUpper l := by
  rw [isNodeIntFeasible_iff, isNodeLPFeasible_iff, isMasterIntFeasible_iff,
    isMasterLPFeasible_iff]
  simp only [rootNode_def, subAllocPlans_univ_eq, isRestrictedLPFeasible_iff, Finset.mem_univ,
    not_true_eq_false, IsEmpty.forall_iff, Int.cast_le]
  tauto

theorem isNodeIntOptimal_rootNode_iff {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) (yLower yUpper : Fin q → ℤ)
    (hyBounds : ∀ z yZ yR, IsMasterIntFeasible P z yZ yR →
      ∀ l : Fin q, yLower l ≤ yZ l ∧ yZ l ≤ yUpper l)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℤ) (yR : Fin r → ℝ) :
    IsNodeIntOptimal (rootNode P yLower yUpper) z yZ yR ↔ IsMasterIntOptimal P z yZ yR := by
  rw [isNodeIntOptimal_iff, isMasterIntOptimal_iff]; simp_rw [isNodeIntFeasible_rootNode_iff]
  refine ⟨fun ⟨⟨hz, _⟩, hopt⟩ ↦
      ⟨hz, fun z' yZ' yR' hz' ↦ hopt z' yZ' yR' ⟨hz', hyBounds z' yZ' yR' hz'⟩⟩,
    fun ⟨hz, hopt⟩ ↦ ⟨⟨hz, hyBounds z yZ yR hz⟩, fun z' yZ' yR' ⟨hz', _⟩ ↦ hopt z' yZ' yR' hz'⟩⟩

private abbrev NodeRmpVar {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))) :
    Type := (Σ i : Fin n, {p // p ∈ subPlans i}) ⊕ Fin q ⊕ Fin r

private abbrev NodeRmpRow {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))) :
    Type :=
  (Σ s : Fin S, Fin (P.couplingRows s)) ⊕ Fin n ⊕ Fin n ⊕
    (Σ i : Fin n, {p // p ∈ subPlans i}) ⊕ Fin q ⊕ Fin q

private noncomputable def nodeRmpMatrix {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))) :
    Matrix (NodeRmpRow P subPlans) (NodeRmpVar P subPlans) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | .inl ⟨s, j⟩, .inl ⟨i, p⟩ => ∑ k : Fin (d i s), P.allocCoeff s j i k * (p.1 s).1 k
    | .inl ⟨s, j⟩, .inr (.inl l) => P.globalCoeffZ s j l
    | .inl ⟨s, j⟩, .inr (.inr m) => P.globalCoeffR s j m
    | .inr (.inl i₀), .inl ⟨i, _⟩ => if i = i₀ then 1 else 0
    | .inr (.inr (.inl i₀)), .inl ⟨i, _⟩ => if i = i₀ then -1 else 0
    | .inr (.inr (.inr (.inl x₀))), .inl x => if x = x₀ then 1 else 0
    | .inr (.inr (.inr (.inr (.inl l₀)))), .inr (.inl l) => if l = l₀ then 1 else 0
    | .inr (.inr (.inr (.inr (.inr l₀)))), .inr (.inl l) => if l = l₀ then -1 else 0
    | _, _ => 0

private def nodeRmpRhs {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))) : NodeRmpRow P subPlans → ℝ
  | .inl ⟨s, j⟩ => P.rhs s j
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => -1
  | .inr (.inr (.inr (.inl _))) => 0
  | .inr (.inr (.inr (.inr (.inl l)))) => (node.yLower l : ℝ)
  | .inr (.inr (.inr (.inr (.inr l)))) => -(node.yUpper l : ℝ)

private def nodeRmpCost {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))) :
    NodeRmpVar P subPlans → ℝ
  | .inl ⟨i, p⟩ => planCost P i p.1
  | .inr (.inl l) => P.globalCostZ l
  | .inr (.inr m) => P.globalCostR m

private def nodePrimalVec {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℝ) (yR : Fin r → ℝ) :
    NodeRmpVar P subPlans → ℝ
  | .inl ⟨i, p⟩ => z i p.1
  | .inr (.inl l) => yZ l
  | .inr (.inr m) => yR m

private noncomputable def nodeToZ {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (X : NodeRmpVar P subPlans → ℝ) (i : Fin n) (p : SegmentPlan (P.allocSet i)) : ℝ :=
  if hp : p ∈ subPlans i then X (.inl ⟨i, ⟨p, hp⟩⟩) else 0

private lemma sum_nodeRmpVar {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (f : NodeRmpVar P subPlans → ℝ) :
    (∑ col : NodeRmpVar P subPlans, f col) =
      (∑ i : Fin n, ∑ p : {q // q ∈ subPlans i}, f (.inl ⟨i, p⟩)) +
        (∑ l : Fin q, f (.inr (.inl l))) + (∑ m : Fin r, f (.inr (.inr m))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sum_type, add_assoc]

private lemma sum_subPlans_nodeToZ_eq {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (X : NodeRmpVar P subPlans → ℝ) (i : Fin n) (g : SegmentPlan (P.allocSet i) → ℝ → ℝ) :
    (∑ p ∈ subPlans i, g p (nodeToZ P subPlans X i p)) =
      ∑ p : {q // q ∈ subPlans i}, g p.1 (X (.inl ⟨i, p⟩)) := by
  rw [← Finset.sum_coe_sort (subPlans i) fun p ↦ g p (nodeToZ P subPlans X i p)]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [nodeToZ, dite_eq_left p.2]

private lemma nodeRmpMatrix_mulVec_eq {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (X : NodeRmpVar P subPlans → ℝ) (row : NodeRmpRow P subPlans) :
    (nodeRmpMatrix P subPlans *ᵥ X) row =
      match row with
      | .inl ⟨s, j⟩ =>
          (∑ i : Fin n, ∑ p : {q // q ∈ subPlans i},
            (∑ k : Fin (d i s), P.allocCoeff s j i k * (p.1 s).1 k) * X (.inl ⟨i, p⟩)) +
            (∑ l : Fin q, P.globalCoeffZ s j l * X (.inr (.inl l))) +
            (∑ m : Fin r, P.globalCoeffR s j m * X (.inr (.inr m)))
      | .inr (.inl i₀) => ∑ p : {q // q ∈ subPlans i₀}, X (.inl ⟨i₀, p⟩)
      | .inr (.inr (.inl i₀)) => - ∑ p : {q // q ∈ subPlans i₀}, X (.inl ⟨i₀, p⟩)
      | .inr (.inr (.inr (.inl ⟨i₀, p₀⟩))) => X (.inl ⟨i₀, p₀⟩)
      | .inr (.inr (.inr (.inr (.inl l₀)))) => X (.inr (.inl l₀))
      | .inr (.inr (.inr (.inr (.inr l₀)))) => - X (.inr (.inl l₀)) := by
  rcases row with ⟨s, j⟩ | i₀ | i₀ | ⟨i₀, p₀⟩ | l₀ | l₀
  · rw [Matrix.mulVec, dotProduct, sum_nodeRmpVar]; rfl
  · rw [Matrix.mulVec, dotProduct, sum_nodeRmpVar]
    simp only [nodeRmpMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_eq_single i₀ fun i hne ↦ by simp [hne]]; simp
  · rw [Matrix.mulVec, dotProduct, sum_nodeRmpVar]
    simp only [nodeRmpMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_eq_single i₀ fun i hne ↦ by simp [hne]]; simp [Finset.sum_neg_distrib]
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [nodeRmpMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_eq_single (⟨i₀, p₀⟩ : Σ i : Fin n, {q // q ∈ subPlans i})
      fun x hne ↦ by simp [hne]]; simp
  · rw [Matrix.mulVec, dotProduct, sum_nodeRmpVar]
    simp only [nodeRmpMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    rw [Fintype.sum_eq_single l₀ fun l hne ↦ by simp [hne]]; simp
  · rw [Matrix.mulVec, dotProduct, sum_nodeRmpVar]
    simp only [nodeRmpMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    rw [Fintype.sum_eq_single l₀ fun l hne ↦ by simp [hne]]; simp

private lemma isUnrestrictedIneqPrimalFeasible_nodePrimalVec
    {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} {node : BranchSubproblem P}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsNodeLPFeasible node z yZ yR) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (nodeRmpMatrix P (subAllocPlans P node.subAlloc))
      (nodeRmpRhs node (subAllocPlans P node.subAlloc))
      (nodePrimalVec P (subAllocPlans P node.subAlloc) z yZ yR) := by
  intro row; rw [nodeRmpMatrix_mulVec_eq]
  rcases row with ⟨s, j⟩ | i₀ | i₀ | ⟨i₀, p₀⟩ | l₀ | l₀
  · simp only [nodePrimalVec, nodeRmpRhs]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_coe_sort (subAllocPlans P node.subAlloc i)
      fun p ↦ (∑ k : Fin (d i s), P.allocCoeff s j i k * (p s).1 k) * z i p]
    exact hz.isRestrictedLPFeasible.le_coupling_subPlans s j
  · simp only [nodePrimalVec, nodeRmpRhs]
    rw [Finset.sum_coe_sort (subAllocPlans P node.subAlloc i₀) fun p ↦ z i₀ p,
      hz.isRestrictedLPFeasible.sum_subPlans_eq_one i₀]
  · simp only [nodePrimalVec, nodeRmpRhs]
    rw [Finset.sum_coe_sort (subAllocPlans P node.subAlloc i₀) fun p ↦ z i₀ p,
      hz.isRestrictedLPFeasible.sum_subPlans_eq_one i₀]
  · exact hz.isRestrictedLPFeasible.nonneg i₀ p₀.1
  · exact (hz.y_bounds l₀).1
  · exact neg_le_neg (hz.y_bounds l₀).2

private lemma isNodeLPFeasible_nodeTo {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    {X : NodeRmpVar P (subAllocPlans P node.subAlloc) → ℝ}
    (hX : LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (nodeRmpMatrix P (subAllocPlans P node.subAlloc))
      (nodeRmpRhs node (subAllocPlans P node.subAlloc)) X) :
    IsNodeLPFeasible node (nodeToZ P (subAllocPlans P node.subAlloc) X)
      (fun l ↦ X (.inr (.inl l))) (fun m ↦ X (.inr (.inr m))) := by
  let subPlans := subAllocPlans P node.subAlloc
  refine isNodeLPFeasible_iff.mpr ⟨isRestrictedLPFeasible_iff_sum_subPlans.mpr
    ⟨fun i p ↦ ?_, fun i p hp ↦ dite_eq_right hp, fun i ↦ ?_, fun s j ↦ ?_⟩, fun l ↦ ?_⟩
  · by_cases hp : p ∈ subPlans i
    · rw [nodeToZ, dite_eq_left hp]
      have hi := hX.le_mulVec (.inr (.inr (.inr (.inl ⟨i, ⟨p, hp⟩⟩))))
      rwa [nodeRmpMatrix_mulVec_eq] at hi
    · rw [nodeToZ, dite_eq_right hp]
  · rw [sum_subPlans_nodeToZ_eq P subPlans X i fun _ v ↦ v]
    have hlow := hX.le_mulVec (.inr (.inl i)); have hhigh := hX.le_mulVec (.inr (.inr (.inl i)))
    rw [nodeRmpMatrix_mulVec_eq] at hlow hhigh; simp only [nodeRmpRhs] at hlow hhigh; linarith
  · have hc := hX.le_mulVec (.inl ⟨s, j⟩); rw [nodeRmpMatrix_mulVec_eq] at hc
    rw [Finset.sum_congr rfl fun i _ ↦ sum_subPlans_nodeToZ_eq P subPlans X i fun p v ↦
      (∑ k : Fin (d i s), P.allocCoeff s j i k * (p s).1 k) * v]
    exact hc
  · have hlow := hX.le_mulVec (.inr (.inr (.inr (.inr (.inl l)))))
    have hhigh := hX.le_mulVec (.inr (.inr (.inr (.inr (.inr l)))))
    rw [nodeRmpMatrix_mulVec_eq] at hlow hhigh; exact ⟨hlow, neg_le_neg_iff.mp hhigh⟩

private lemma masterObjective_nodeTo {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d) (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (X : NodeRmpVar P subPlans → ℝ) :
    masterObjective P (nodeToZ P subPlans X)
        (fun l ↦ X (.inr (.inl l))) (fun m ↦ X (.inr (.inr m))) =
      nodeRmpCost P subPlans ⬝ᵥ X := by
  have h1 := masterObjective_eq_sum_subPlans P (z := nodeToZ P subPlans X)
    (yZ := fun l ↦ X (.inr (.inl l))) (yR := fun m ↦ X (.inr (.inr m)))
    (subPlans := subPlans) (fun _ _ hp ↦ dite_eq_right hp)
  rw [h1, dotProduct, sum_nodeRmpVar]; congr 2
  exact Finset.sum_congr rfl fun i _ ↦ sum_subPlans_nodeToZ_eq P subPlans X i fun p v ↦
    planCost P i p * v

/-- **Node LP attainment from boundedness below**. -/
theorem exists_nodeLPOptimal_of_bddBelow {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (hfeas : ∃ z yZ yR, IsNodeLPFeasible node z yZ yR)
    (hbdd : BddBelow {v : ℝ | ∃ z yZ yR,
      IsNodeLPFeasible node z yZ yR ∧ masterObjective P z yZ yR = v}) :
    ∃ z yZ yR, IsNodeLPOptimal node z yZ yR := by
  let subPlans := subAllocPlans P node.subAlloc
  obtain ⟨z₀, yZ₀, yR₀, hz₀⟩ := hfeas; obtain ⟨δ, hδ⟩ := hbdd
  have hbddRmp : BddBelow ((nodeRmpCost P subPlans ⬝ᵥ ·) ''
      {X | LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (nodeRmpMatrix P subPlans) (nodeRmpRhs node subPlans) X}) :=
    ⟨δ, by rintro _ ⟨X, hX, rfl⟩; change δ ≤ nodeRmpCost P subPlans ⬝ᵥ X
           rw [← masterObjective_nodeTo P subPlans X]
           exact hδ ⟨nodeToZ P subPlans X, _, _, isNodeLPFeasible_nodeTo node hX, rfl⟩⟩
  obtain ⟨X, _, hX, _, _⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow
      ⟨nodePrimalVec P subPlans z₀ yZ₀ yR₀, isUnrestrictedIneqPrimalFeasible_nodePrimalVec hz₀⟩
      hbddRmp
  refine ⟨nodeToZ P subPlans X, fun l ↦ X (.inr (.inl l)), fun m ↦ X (.inr (.inr m)),
    isNodeLPFeasible_nodeTo node hX.isUnrestrictedIneqPrimalFeasible, fun z' yZ' yR' hz' ↦ ?_⟩
  rw [masterObjective_nodeTo P subPlans X]
  have hcost : nodeRmpCost P subPlans ⬝ᵥ nodePrimalVec P subPlans z' yZ' yR' =
      masterObjective P z' yZ' yR' := by
    rw [dotProduct, sum_nodeRmpVar, masterObjective_eq_sum_subPlans P
      (fun _ _ hp ↦ hz'.isRestrictedLPFeasible.eq_zero_of_not_mem hp)]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_coe_sort (subPlans i) fun p ↦
      planCost P i p * z' i p
  rw [← hcost]; exact hX.le_dotProduct (isUnrestrictedIneqPrimalFeasible_nodePrimalVec hz')

/-- Global boundedness below of the full master LP implies boundedness below at every node. -/
theorem bddBelow_nodeLP_of_master {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    {P : BlockAllocationProgram n S q r d} (node : BranchSubproblem P)
    (hbdd : BddBelow {v : ℝ | ∃ z yZ yR,
      IsMasterLPFeasible P z yZ yR ∧ masterObjective P z yZ yR = v}) :
    BddBelow {v : ℝ | ∃ z yZ yR,
      IsNodeLPFeasible node z yZ yR ∧ masterObjective P z yZ yR = v} := by
  obtain ⟨δ, hδ⟩ := hbdd
  exact ⟨δ, fun _ ⟨z, yZ, yR, hz, hEq⟩ ↦ hδ ⟨z, yZ, yR, hz.to_isMasterLPFeasible, hEq⟩⟩

end NodeFormulations

end PaperLib.Optimization.ColumnGeneration
