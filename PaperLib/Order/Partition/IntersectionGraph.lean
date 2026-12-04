module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partition Linear Spaces, Bipartite Intersection Graphs, and Arboreal Pairs

Given a finite set partition `P` of a finite type `α`, its *partition linear space*
`Finpartition.linearSpace P` consists of all functions `x : α → ℝ` constant on every block of `P`.
When `α = Fin (n + 1)`, the *coordinate slice* `Finpartition.sliceZero P` consists of vectors
`x : Fin n → ℝ` whose zero-extension `Fin.cons 0 x` lies in `P.linearSpace`.

For partitions `P` of `Fin (n + 1)` and `Q` of `Fin n`, the bipartite intersection multigraph
`Γ_{P, Q}` has vertex set `P.parts ⊕ Q.parts`, distinguished root `Sum.inl (rootPart P)` for the
block of `0`, and `n` edges `i : Fin n` joining `Sum.inl ⟨P.part i.succ, _⟩` to
`Sum.inr ⟨Q.part i, _⟩`. A pair `(P, Q)` is *arboreal* (`Finpartition.IsArborealPair P Q`) when it
has no parallel edges (`Finpartition.IsSimpleIntersectionEdge P Q`) and its underlying simple graph
`Finpartition.intersectionSimpleGraph P Q` is a tree.

## Main declarations

- `Finpartition.linearSpace`, `Finpartition.linearSpaceEquiv`, `Finpartition.finrank_linearSpace`:
  partition linear space `L(P) ≤ (α → ℝ)`, isomorphism `(P.parts → ℝ) ≃ₗ[ℝ] P.linearSpace`, and
  dimension `P.parts.card`.
- `Finpartition.rootPart`, `Finpartition.sliceZero`, `Finpartition.sliceZeroEquiv`,
  `Finpartition.finrank_sliceZero`: root block, coordinate slice `L(P)|_{x_0 = 0}`, isomorphism
  from functions on non-root parts, and dimension `P.parts.card - 1`.
- `Finpartition.leftEndpoint`, `Finpartition.rightEndpoint`, `Finpartition.intersectionSimpleGraph`,
  `Finpartition.IsSimpleIntersectionEdge`, `Finpartition.IsArborealPair`,
  `Finpartition.isArborealPair_iff_connected_and_card`: bipartite intersection graph, simplicity,
  arboreality, and characterization via connectedness and `P.parts.card + Q.parts.card = n + 1`.
- `Finpartition.exists_cycle_functional_of_not_isSimpleIntersectionEdge_or_not_isAcyclic`,
  `Finpartition.not_subsingleton_sliceZero_inter_of_not_connected`,
  `Finpartition.existsUnique_of_isArborealPair`: the three parts of the arboreal decomposition
  criterion.
- `Finpartition.arborealSolLeft`, `Finpartition.arborealSolRight`,
  `Finpartition.blockVal_cons_arborealSolLeft`, `Finpartition.blockVal_arborealSolRight`:
  alternating-sum path formulas for the unique arboreal decomposition along the unique simple path
  to `Sum.inl (rootPart P)`.
- `Finpartition.treePath_eq_cons_otherEndpoint_of_out`,
  `Finpartition.strictAntiOn_edgeOfWalk_treePath_of_out_lt`,
  `Finpartition.strictAntiOn_edgeOfWalk_treePath_of_out_weight_lt`: greedy outgoing-edge
  characterization of the unique path to the root.
- `Finpartition.exampleArborealLeftFinThree`, `Finpartition.exampleArborealRightFinTwo`,
  `Finpartition.exampleParallelLeftFinThree`, `Finpartition.exampleDiscreteRightFinTwo`:
  concrete worked examples on `Fin 3` (`n = 2`).
-/

@[expose] public section

open Finset SimpleGraph

namespace Finpartition

section PartitionLinearSpaces

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The partition linear space `L(P) ≤ (α → ℝ)` of functions constant on every block of `P`. -/
def linearSpace (P : Finpartition (Finset.univ : Finset α)) : Submodule ℝ (α → ℝ) where
  carrier := {x : α → ℝ | ∀ B ∈ P.parts, ∀ i ∈ B, ∀ j ∈ B, x i = x j}
  zero_mem' := by simp
  add_mem' hx hy B hB i hi j hj := by simp [hx B hB i hi j hj, hy B hB i hi j hj]
  smul_mem' c x hx B hB i hi j hj := by simp [hx B hB i hi j hj]

/-- Definitional unfolding of `Finpartition.linearSpace`. -/
theorem linearSpace_def (P : Finpartition (Finset.univ : Finset α)) :
    (P.linearSpace : Set (α → ℝ)) = {x : α → ℝ | ∀ B ∈ P.parts, ∀ i ∈ B, ∀ j ∈ B, x i = x j} :=
  rfl

/-- Membership in `P.linearSpace` means constancy on every block `B ∈ P.parts`. -/
@[simp, grind =]
theorem mem_linearSpace_iff {P : Finpartition (Finset.univ : Finset α)} {x : α → ℝ} :
    x ∈ P.linearSpace ↔ ∀ B ∈ P.parts, ∀ i ∈ B, ∀ j ∈ B, x i = x j :=
  Iff.rfl

/-- Membership in `P.linearSpace` is equivalent to `P.part i = P.part j → x i = x j`. -/
theorem mem_linearSpace_iff_part {P : Finpartition (Finset.univ : Finset α)} {x : α → ℝ} :
    x ∈ P.linearSpace ↔ ∀ i j : α, P.part i = P.part j → x i = x j := by
  refine ⟨fun hx i j hpart ↦ ?_, fun h B hB i hi j hj ↦ ?_⟩
  · exact hx (P.part i) (P.part_mem.2 (mem_univ i)) i (P.mem_part (mem_univ i)) j
      (hpart ▸ P.mem_part (mem_univ j))
  · exact h i j ((P.part_eq_of_mem hB hi).trans (P.part_eq_of_mem hB hj).symm)

/-- The canonical block value of `x : α → ℝ` on a block `B : P.parts`. -/
noncomputable def blockVal (P : Finpartition (Finset.univ : Finset α)) (x : α → ℝ) (B : P.parts) :
    ℝ := x (P.nonempty_of_mem_parts B.2).choose

/-- Definitional unfolding of `Finpartition.blockVal`. -/
theorem blockVal_def (P : Finpartition (Finset.univ : Finset α)) (x : α → ℝ) (B : P.parts) :
    P.blockVal x B = x (P.nonempty_of_mem_parts B.2).choose := rfl

/-- If `x ∈ P.linearSpace`, then `P.blockVal x B = x i` for every element `i ∈ B.1`. -/
theorem blockVal_eq_of_mem {P : Finpartition (Finset.univ : Finset α)} {x : α → ℝ}
    (hx : x ∈ P.linearSpace) (B : P.parts) {i : α} (hi : i ∈ B.1) : P.blockVal x B = x i :=
  hx B.1 B.2 _ (P.nonempty_of_mem_parts B.2).choose_spec i hi

/-- If `x ∈ P.linearSpace`, evaluating `P.blockVal x` at the block of `i` recovers `x i`. -/
@[simp, grind =]
theorem blockVal_part {P : Finpartition (Finset.univ : Finset α)} {x : α → ℝ}
    (hx : x ∈ P.linearSpace) (i : α) :
    P.blockVal x ⟨P.part i, P.part_mem.2 (mem_univ i)⟩ = x i :=
  P.blockVal_eq_of_mem hx ⟨P.part i, P.part_mem.2 (mem_univ i)⟩ (P.mem_part (mem_univ i))

/-- Linear isomorphism `(P.parts → ℝ) ≃ₗ[ℝ] P.linearSpace`. -/
noncomputable def linearSpaceEquiv (P : Finpartition (Finset.univ : Finset α)) :
    (P.parts → ℝ) ≃ₗ[ℝ] P.linearSpace where
  toFun c :=
    ⟨fun i ↦ c ⟨P.part i, P.part_mem.2 (mem_univ i)⟩,
      mem_linearSpace_iff_part.2 fun i j hpart ↦ by simp [hpart]⟩
  invFun x B := P.blockVal x.1 B
  left_inv c := by
    ext B
    have hpart : P.part (P.nonempty_of_mem_parts B.2).choose = B.1 :=
      P.part_eq_of_mem B.2 (P.nonempty_of_mem_parts B.2).choose_spec
    simp [blockVal_def, hpart]
  right_inv x := by ext i; exact P.blockVal_part x.2 i
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

/-- Evaluation of `P.linearSpaceEquiv c` at `i : α`. -/
@[simp, grind =]
theorem linearSpaceEquiv_apply (P : Finpartition (Finset.univ : Finset α)) (c : P.parts → ℝ)
    (i : α) :
    ((P.linearSpaceEquiv c : P.linearSpace) : α → ℝ) i =
      c ⟨P.part i, P.part_mem.2 (mem_univ i)⟩ := rfl

/-- Evaluation of `(P.linearSpaceEquiv).symm x` at `B : P.parts`. -/
@[simp, grind =]
theorem linearSpaceEquiv_symm_apply (P : Finpartition (Finset.univ : Finset α)) (x : P.linearSpace)
    (B : P.parts) : P.linearSpaceEquiv.symm x B = P.blockVal x.1 B := rfl

/-- The dimension of `P.linearSpace` equals `P.parts.card`. -/
theorem finrank_linearSpace (P : Finpartition (Finset.univ : Finset α)) :
    Module.finrank ℝ P.linearSpace = P.parts.card := by
  rw [← (P.linearSpaceEquiv).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

end PartitionLinearSpaces

section CoordinateSlice

/-- The distinguished root block `P.part 0` of `P`. -/
def rootPart {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) : P.parts :=
  ⟨P.part 0, P.part_mem.2 (mem_univ 0)⟩

/-- Definitional unfolding of `Finpartition.rootPart`. -/
theorem rootPart_def {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    P.rootPart = ⟨P.part 0, P.part_mem.2 (mem_univ 0)⟩ := rfl

/-- The underlying finset of `P.rootPart` is `P.part 0`. -/
@[simp, grind =]
theorem rootPart_coe {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    (P.rootPart : Finset (Fin (n + 1))) = P.part 0 := rfl

private theorem fin_cons_zero_add {n : ℕ} (x y : Fin n → ℝ) :
    (Fin.cons (0 : ℝ) (fun i : Fin n ↦ x i + y i) : Fin (n + 1) → ℝ) =
      Fin.cons 0 x + Fin.cons 0 y := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp

private theorem fin_cons_zero_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    (Fin.cons (0 : ℝ) (fun i : Fin n ↦ c * x i) : Fin (n + 1) → ℝ) = c • Fin.cons 0 x := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp

/-- The coordinate slice `L(P)|_{x_0 = 0} ≤ (Fin n → ℝ)` of vectors whose zero-extension
`Fin.cons 0 x` lies in `P.linearSpace`. -/
def sliceZero {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    Submodule ℝ (Fin n → ℝ) where
  carrier := {x : Fin n → ℝ | Fin.cons 0 x ∈ P.linearSpace}
  zero_mem' := by
    have h0 : (Fin.cons (0 : ℝ) (0 : Fin n → ℝ) : Fin (n + 1) → ℝ) = 0 := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp
    rw [Set.mem_ofPred_eq, h0]; exact P.linearSpace.zero_mem
  add_mem' hx hy := by
    rw [Set.mem_ofPred_eq]; change (Fin.cons (0 : ℝ) (fun i ↦ _ + _) : Fin (n + 1) → ℝ) ∈ _
    rw [fin_cons_zero_add]; exact P.linearSpace.add_mem hx hy
  smul_mem' c x hx := by
    rw [Set.mem_ofPred_eq]; change (Fin.cons (0 : ℝ) (fun i ↦ c * x i) : Fin (n + 1) → ℝ) ∈ _
    rw [fin_cons_zero_smul]; exact P.linearSpace.smul_mem c hx

/-- Definitional unfolding of `Finpartition.sliceZero`. -/
theorem sliceZero_def {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    (P.sliceZero : Set (Fin n → ℝ)) = {x : Fin n → ℝ | Fin.cons 0 x ∈ P.linearSpace} := rfl

/-- Membership in `P.sliceZero` means `Fin.cons 0 x ∈ P.linearSpace`. -/
@[simp, grind =]
theorem mem_sliceZero_iff {n : ℕ} {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {x : Fin n → ℝ} : x ∈ P.sliceZero ↔ Fin.cons 0 x ∈ P.linearSpace := Iff.rfl

/-- For `x ∈ P.sliceZero`, the block value of `Fin.cons 0 x` on `P.rootPart` is `0`. -/
@[simp, grind =]
theorem blockVal_cons_rootPart {n : ℕ} {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {x : Fin n → ℝ} (hx : x ∈ P.sliceZero) :
    P.blockVal (Fin.cons 0 x) P.rootPart = 0 := by
  rw [rootPart_def, P.blockVal_part hx, Fin.cons_zero]

/-- Linear isomorphism `({B : P.parts // B ≠ P.rootPart} → ℝ) ≃ₗ[ℝ] P.sliceZero`. -/
noncomputable def sliceZeroEquiv {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    ({B : P.parts // B ≠ P.rootPart} → ℝ) ≃ₗ[ℝ] P.sliceZero where
  toFun c :=
    let cExt : P.parts → ℝ := fun B ↦ if h : B = P.rootPart then 0 else c ⟨B, h⟩
    have hc0 : cExt P.rootPart = 0 := dite_eq_left rfl
    have hcons :
        Fin.cons (0 : ℝ) (fun i : Fin n ↦ cExt ⟨P.part i.succ, P.part_mem.2 (mem_univ i.succ)⟩) =
          fun k : Fin (n + 1) ↦ cExt ⟨P.part k, P.part_mem.2 (mem_univ k)⟩ := by
      ext k; refine Fin.cases ?_ ?_ k
      · simp [← rootPart_def, hc0]
      · intro i; simp
    ⟨fun i ↦ cExt ⟨P.part i.succ, P.part_mem.2 (mem_univ i.succ)⟩, by
      rw [mem_sliceZero_iff, hcons, mem_linearSpace_iff_part]
      intro j k hpart; simp [hpart]⟩
  invFun x B := P.blockVal (Fin.cons 0 x.1) B.1
  left_inv c := by
    ext ⟨B, hB⟩; dsimp only
    set cExt : P.parts → ℝ := fun B' ↦ if h : B' = P.rootPart then 0 else c ⟨B', h⟩
    have hc0 : cExt P.rootPart = 0 := dite_eq_left rfl
    have hcons :
        Fin.cons (0 : ℝ) (fun i : Fin n ↦ cExt ⟨P.part i.succ, P.part_mem.2 (mem_univ i.succ)⟩) =
          fun k : Fin (n + 1) ↦ cExt ⟨P.part k, P.part_mem.2 (mem_univ k)⟩ := by
      ext k; refine Fin.cases ?_ ?_ k
      · simp [← rootPart_def, hc0]
      · intro i; simp
    have hpart : P.part (P.nonempty_of_mem_parts B.2).choose = B.1 :=
      P.part_eq_of_mem B.2 (P.nonempty_of_mem_parts B.2).choose_spec
    rw [hcons]; simp [blockVal_def, hpart, cExt, hB]
  right_inv x := by
    ext i; dsimp only
    by_cases h : (⟨P.part i.succ, P.part_mem.2 (mem_univ i.succ)⟩ : P.parts) = P.rootPart
    · rw [dite_eq_left h]
      have hval := P.blockVal_part x.2 i.succ
      rw [h, P.blockVal_cons_rootPart x.2] at hval; simpa using hval
    · rw [dite_eq_right h, P.blockVal_part x.2 i.succ, Fin.cons_succ]
  map_add' _ _ := by
    ext i; dsimp only
    by_cases h : (⟨P.part i.succ, P.part_mem.2 (mem_univ i.succ)⟩ : P.parts) = P.rootPart <;>
      simp [h]
  map_smul' _ _ := by
    ext i; dsimp only
    by_cases h : (⟨P.part i.succ, P.part_mem.2 (mem_univ i.succ)⟩ : P.parts) = P.rootPart <;>
      simp [h]

/-- Evaluation of `P.sliceZeroEquiv c` at `i : Fin n`. -/
@[simp, grind =]
theorem sliceZeroEquiv_apply {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    (c : {B : P.parts // B ≠ P.rootPart} → ℝ) (i : Fin n) :
    ((P.sliceZeroEquiv c : P.sliceZero) : Fin n → ℝ) i =
      if h : (⟨P.part i.succ, P.part_mem.2 (mem_univ i.succ)⟩ : P.parts) = P.rootPart then 0
      else c ⟨⟨P.part i.succ, P.part_mem.2 (mem_univ i.succ)⟩, h⟩ := rfl

/-- Evaluation of `(P.sliceZeroEquiv).symm x` at `B : {B : P.parts // B ≠ P.rootPart}`. -/
@[simp, grind =]
theorem sliceZeroEquiv_symm_apply {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    (x : P.sliceZero) (B : {B : P.parts // B ≠ P.rootPart}) :
    P.sliceZeroEquiv.symm x B = P.blockVal (Fin.cons 0 x.1) B.1 := rfl

/-- The dimension of `P.sliceZero` equals `P.parts.card - 1`. -/
theorem finrank_sliceZero {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    Module.finrank ℝ P.sliceZero = P.parts.card - 1 := by
  have h1 : Fintype.card {x : P.parts // x = P.rootPart} = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨P.rootPart, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
  rw [← (P.sliceZeroEquiv).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype_compl, h1, Fintype.card_coe]

end CoordinateSlice

section BipartiteIntersectionGraph

variable {n : ℕ}

/-- The left endpoint `⟨P.part i.succ, _⟩ : P.parts` of edge `i : Fin n` in `Γ_{P, Q}`. -/
def leftEndpoint (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) (i : Fin n) : P.parts :=
  ⟨P.part i.succ, P.part_mem.2 (mem_univ i.succ)⟩

/-- Definitional unfolding of `Finpartition.leftEndpoint`. -/
theorem leftEndpoint_def (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) (i : Fin n) :
    leftEndpoint P i = ⟨P.part i.succ, P.part_mem.2 (mem_univ i.succ)⟩ := rfl

/-- The underlying finset of `leftEndpoint P i` is `P.part i.succ`. -/
@[simp, grind =]
theorem leftEndpoint_coe (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) (i : Fin n) :
    (leftEndpoint P i : Finset (Fin (n + 1))) = P.part i.succ := rfl

/-- The right endpoint `⟨Q.part i, _⟩ : Q.parts` of edge `i : Fin n` in `Γ_{P, Q}`. -/
def rightEndpoint (Q : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) : Q.parts :=
  ⟨Q.part i, Q.part_mem.2 (mem_univ i)⟩

/-- Definitional unfolding of `Finpartition.rightEndpoint`. -/
theorem rightEndpoint_def (Q : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) :
    rightEndpoint Q i = ⟨Q.part i, Q.part_mem.2 (mem_univ i)⟩ := rfl

/-- The underlying finset of `rightEndpoint Q i` is `Q.part i`. -/
@[simp, grind =]
theorem rightEndpoint_coe (Q : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) :
    (rightEndpoint Q i : Finset (Fin n)) = Q.part i := rfl

/-- The underlying bipartite simple graph on `P.parts ⊕ Q.parts` of `Γ_{P, Q}`. -/
def intersectionSimpleGraph (P : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    (Q : Finpartition (Finset.univ : Finset (Fin n))) : SimpleGraph (P.parts ⊕ Q.parts) where
  Adj u v := ∃ i : Fin n,
    (u = Sum.inl (leftEndpoint P i) ∧ v = Sum.inr (rightEndpoint Q i)) ∨
    (u = Sum.inr (rightEndpoint Q i) ∧ v = Sum.inl (leftEndpoint P i))
  symm := ⟨fun _ _ ⟨i, h⟩ ↦
    ⟨i, h.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩) (fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩)⟩⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp [h1] at h2⟩

/-- Adjacency characterization for `Finpartition.intersectionSimpleGraph`. -/
@[simp, grind =]
theorem intersectionSimpleGraph_adj_iff (P : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    (Q : Finpartition (Finset.univ : Finset (Fin n))) (u v : P.parts ⊕ Q.parts) :
    (intersectionSimpleGraph P Q).Adj u v ↔ ∃ i : Fin n,
      (u = Sum.inl (leftEndpoint P i) ∧ v = Sum.inr (rightEndpoint Q i)) ∨
      (u = Sum.inr (rightEndpoint Q i) ∧ v = Sum.inl (leftEndpoint P i)) := Iff.rfl

private theorem intersectionSimpleGraph_adj_isLeft_ne
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} {u v : P.parts ⊕ Q.parts}
    (hadj : (intersectionSimpleGraph P Q).Adj u v) : u.isLeft ≠ v.isLeft := by
  rcases hadj with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp

/-- Predicate asserting that `Γ_{P, Q}` has no parallel edges. -/
def IsSimpleIntersectionEdge (P : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    (Q : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∀ i j : Fin n,
    leftEndpoint P i = leftEndpoint P j ∧ rightEndpoint Q i = rightEndpoint Q j → i = j

/-- Definitional unfolding of `Finpartition.IsSimpleIntersectionEdge`. -/
theorem isSimpleIntersectionEdge_def (P : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    IsSimpleIntersectionEdge P Q =
      (∀ i j : Fin n,
        leftEndpoint P i = leftEndpoint P j ∧ rightEndpoint Q i = rightEndpoint Q j → i = j) :=
  rfl

/-- Characterization of `Finpartition.IsSimpleIntersectionEdge`. -/
@[simp, grind =]
theorem isSimpleIntersectionEdge_iff {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} :
    IsSimpleIntersectionEdge P Q ↔
      ∀ i j : Fin n,
        leftEndpoint P i = leftEndpoint P j ∧ rightEndpoint Q i = rightEndpoint Q j → i = j :=
  Iff.rfl

/-- A pair `(P, Q)` is *arboreal* if `Γ_{P, Q}` has no parallel edges and its underlying simple
graph is a tree. -/
def IsArborealPair (P : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    (Q : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  IsSimpleIntersectionEdge P Q ∧ (intersectionSimpleGraph P Q).IsTree

/-- Definitional unfolding of `Finpartition.IsArborealPair`. -/
theorem isArborealPair_def (P : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    IsArborealPair P Q = (IsSimpleIntersectionEdge P Q ∧ (intersectionSimpleGraph P Q).IsTree) :=
  rfl

/-- Characterization of `Finpartition.IsArborealPair`. -/
@[simp, grind =]
theorem isArborealPair_iff {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} :
    IsArborealPair P Q ↔ IsSimpleIntersectionEdge P Q ∧ (intersectionSimpleGraph P Q).IsTree :=
  Iff.rfl

/-- An edge label `i : Fin n` witnessing adjacency in `intersectionSimpleGraph P Q`. -/
noncomputable def edgeOfAdj {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} {u v : P.parts ⊕ Q.parts}
    (hadj : (intersectionSimpleGraph P Q).Adj u v) : Fin n := Classical.choose hadj

/-- `edgeOfAdj hadj` joins `u` and `v` in `Γ_{P, Q}`. -/
theorem edgeOfAdj_spec {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} {u v : P.parts ⊕ Q.parts}
    (hadj : (intersectionSimpleGraph P Q).Adj u v) :
    (u = Sum.inl (leftEndpoint P (edgeOfAdj hadj)) ∧
      v = Sum.inr (rightEndpoint Q (edgeOfAdj hadj))) ∨
    (u = Sum.inr (rightEndpoint Q (edgeOfAdj hadj)) ∧
      v = Sum.inl (leftEndpoint P (edgeOfAdj hadj))) := Classical.choose_spec hadj

/-- When `IsSimpleIntersectionEdge P Q` holds, `edgeOfAdj hadj` is uniquely determined by its
endpoints. -/
theorem edgeOfAdj_eq_iff {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (hSimple : IsSimpleIntersectionEdge P Q)
    {u v : P.parts ⊕ Q.parts} (hadj : (intersectionSimpleGraph P Q).Adj u v) (i : Fin n) :
    edgeOfAdj hadj = i ↔
      (u = Sum.inl (leftEndpoint P i) ∧ v = Sum.inr (rightEndpoint Q i)) ∨
      (u = Sum.inr (rightEndpoint Q i) ∧ v = Sum.inl (leftEndpoint P i)) := by
  refine ⟨fun h ↦ h ▸ edgeOfAdj_spec hadj, fun hi ↦ ?_⟩
  rcases edgeOfAdj_spec hadj with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;>
    rcases hi with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
  · exact hSimple _ _ ⟨Sum.inl.inj (hu1.symm.trans hu2), Sum.inr.inj (hv1.symm.trans hv2)⟩
  · rw [hu1] at hu2; exact False.elim (Sum.inl_ne_inr hu2)
  · rw [hu1] at hu2; exact False.elim (Sum.inr_ne_inl hu2)
  · exact hSimple _ _ ⟨Sum.inl.inj (hv1.symm.trans hv2), Sum.inr.inj (hu1.symm.trans hu2)⟩

/-- Adjacency of consecutive vertices along a walk `p` at index `k < p.length`. -/
theorem walk_adj_getVert_succ {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {k : ℕ} (hk : k < p.length) :
    G.Adj (p.getVert k) (p.getVert (k + 1)) := by
  induction p generalizing k with
  | nil => simp at hk
  | cons hadj q ih =>
    cases k with
    | zero => simpa using hadj
    | succ k' => simp only [Walk.length_cons, Nat.add_lt_add_iff_right] at hk; simpa using ih hk

/-- The edge label `i : Fin n` of the `k`-th step (`k < p.length`) of a walk `p` in
`intersectionSimpleGraph P Q` (defaulting to `0` when `p.length ≤ k`). -/
noncomputable def edgeOfWalk {n : ℕ} [NeZero n]
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} {u v : P.parts ⊕ Q.parts}
    (p : (intersectionSimpleGraph P Q).Walk u v) (k : ℕ) : Fin n :=
  if hk : k < p.length then edgeOfAdj (walk_adj_getVert_succ p hk) else 0

/-- For `k < p.length`, `edgeOfWalk p k` joins `p.getVert k` and `p.getVert (k + 1)`. -/
theorem edgeOfWalk_spec {n : ℕ} [NeZero n]
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} {u v : P.parts ⊕ Q.parts}
    (p : (intersectionSimpleGraph P Q).Walk u v) {k : ℕ} (hk : k < p.length) :
    (p.getVert k = Sum.inl (leftEndpoint P (edgeOfWalk p k)) ∧
      p.getVert (k + 1) = Sum.inr (rightEndpoint Q (edgeOfWalk p k))) ∨
    (p.getVert k = Sum.inr (rightEndpoint Q (edgeOfWalk p k)) ∧
      p.getVert (k + 1) = Sum.inl (leftEndpoint P (edgeOfWalk p k))) := by
  rw [edgeOfWalk, dite_eq_left hk]; exact edgeOfAdj_spec (walk_adj_getVert_succ p hk)

/-- The `0`-th edge label of `Walk.cons hadj q` is `edgeOfAdj hadj`. -/
theorem edgeOfWalk_zero_cons {n : ℕ} [NeZero n]
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))}
    {u w v : P.parts ⊕ Q.parts} (hadj : (intersectionSimpleGraph P Q).Adj u w)
    (q : (intersectionSimpleGraph P Q).Walk w v) :
    edgeOfWalk (Walk.cons hadj q) 0 = edgeOfAdj hadj := by
  have hk0 : 0 < (Walk.cons hadj q).length := by simp only [Walk.length_cons]; omega
  rw [edgeOfWalk, dite_eq_left hk0]; congr 1; simp

/-- The `(k + 1)`-st edge label of `Walk.cons hadj q` equals `edgeOfWalk q k`. -/
theorem edgeOfWalk_succ_cons {n : ℕ} [NeZero n]
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))}
    {u w v : P.parts ⊕ Q.parts} (hadj : (intersectionSimpleGraph P Q).Adj u w)
    (q : (intersectionSimpleGraph P Q).Walk w v) (k : ℕ) :
    edgeOfWalk (Walk.cons hadj q) (k + 1) = edgeOfWalk q k := by
  rw [edgeOfWalk, edgeOfWalk]
  by_cases hk : k < q.length
  · have hk' : k + 1 < (Walk.cons hadj q).length := by simp only [Walk.length_cons]; omega
    simp only [hk', hk, ↓reduceDIte]; rfl
  · have hk' : ¬ (k + 1 < (Walk.cons hadj q).length) := by simp only [Walk.length_cons]; omega
    simp only [hk', hk, ↓reduceDIte]

private def edgeOfIndex (P : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    (Q : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) :
    (intersectionSimpleGraph P Q).edgeSet :=
  ⟨s(Sum.inl (leftEndpoint P i), Sum.inr (rightEndpoint Q i)), ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩

private theorem edgeOfIndex_surjective (P : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    (Q : Finpartition (Finset.univ : Finset (Fin n))) : Function.Surjective (edgeOfIndex P Q) := by
  rintro ⟨e, he⟩; rcases e with ⟨u, v⟩
  rcases he with ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have h1' : u = Sum.inl (leftEndpoint P i) := h1
    have h2' : v = Sum.inr (rightEndpoint Q i) := h2
    subst h1'; subst h2'; exact ⟨i, rfl⟩
  · have h1' : u = Sum.inr (rightEndpoint Q i) := h1
    have h2' : v = Sum.inl (leftEndpoint P i) := h2
    subst h1'; subst h2'; exact ⟨i, Subtype.ext Sym2.eq_swap⟩

private theorem edgeOfIndex_injective_iff (P : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    Function.Injective (edgeOfIndex P Q) ↔ IsSimpleIntersectionEdge P Q := by
  refine ⟨fun hinj i j ⟨hL, hR⟩ ↦ hinj (Subtype.ext (by simp [edgeOfIndex, hL, hR])), ?_⟩
  intro hSimple i j hij; have heq := congrArg Subtype.val hij
  simp only [edgeOfIndex, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false,
    or_false] at heq
  exact hSimple i j heq

/-- A pair `(P, Q)` is arboreal if and only if `intersectionSimpleGraph P Q` is connected and the
vertex count `P.parts.card + Q.parts.card` equals `n + 1`. -/
theorem isArborealPair_iff_connected_and_card
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    IsArborealPair P Q ↔
      (intersectionSimpleGraph P Q).Connected ∧ P.parts.card + Q.parts.card = n + 1 := by
  classical
  have hVcard : Nat.card (P.parts ⊕ Q.parts) = P.parts.card + Q.parts.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  rw [isArborealPair_iff, isTree_iff_connected_and_card, hVcard]
  refine ⟨fun ⟨hSimple, hConn, hEcard⟩ ↦ ⟨hConn, ?_⟩, fun ⟨hConn, hCard⟩ ↦ ?_⟩
  · have hbij : Function.Bijective (edgeOfIndex P Q) :=
      ⟨(edgeOfIndex_injective_iff P Q).2 hSimple, edgeOfIndex_surjective P Q⟩
    have he : Nat.card (intersectionSimpleGraph P Q).edgeSet = n := by
      rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  · have hle1 : P.parts.card + Q.parts.card ≤ Nat.card (intersectionSimpleGraph P Q).edgeSet + 1 :=
      hVcard ▸ hConn.card_vert_le_card_edgeSet_add_one
    have hle2 : Nat.card (intersectionSimpleGraph P Q).edgeSet ≤ n := by
      rw [Nat.card_eq_fintype_card]
      simpa using Fintype.card_le_of_surjective (edgeOfIndex P Q) (edgeOfIndex_surjective P Q)
    have he : Nat.card (intersectionSimpleGraph P Q).edgeSet = n := by omega
    have hbij : Function.Bijective (edgeOfIndex P Q) :=
      (Fintype.bijective_iff_surjective_and_card (edgeOfIndex P Q)).2
        ⟨edgeOfIndex_surjective P Q, by simpa [Nat.card_eq_fintype_card] using he.symm⟩
    exact ⟨(edgeOfIndex_injective_iff P Q).1 hbij.1, hConn, by omega⟩

end BipartiteIntersectionGraph

section ArborealCriterion

variable {n : ℕ}

private theorem sum_range_alt_adj (L : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range L, (-1 : ℝ) ^ k * (g k + g (k + 1)) = g 0 - (-1 : ℝ) ^ L * g L := by
  induction L with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring

private theorem even_length_of_walk_bipartite
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} {u v : P.parts ⊕ Q.parts}
    (p : (intersectionSimpleGraph P Q).Walk u v) : Even p.length ↔ (u.isLeft ↔ v.isLeft) := by
  induction p with
  | nil => simp
  | @cons u w v hadj q ih =>
    have hne : u.isLeft ≠ w.isLeft := intersectionSimpleGraph_adj_isLeft_ne hadj
    rw [Walk.length_cons, Nat.even_add_one, ih]
    cases u <;> cases w <;> cases v <;> simp at hne ⊢

private theorem walk_edges_getElem {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {k : ℕ} (hk : k < p.length) :
    p.edges[k]'(by rw [Walk.length_edges]; exact hk) = s(p.getVert k, p.getVert (k + 1)) := by
  induction p generalizing k with
  | nil => simp at hk
  | cons hadj q ih =>
    cases k with
    | zero => simp
    | succ k' => simp only [Walk.length_cons, Nat.add_lt_add_iff_right] at hk; simpa using ih hk

private noncomputable def potentialOfPair
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    (Q : Finpartition (Finset.univ : Finset (Fin n))) (x y : Fin n → ℝ) :
    P.parts ⊕ Q.parts → ℝ
  | Sum.inl B => P.blockVal (Fin.cons 0 x) B
  | Sum.inr C => Q.blockVal y C

private theorem potentialOfPair_add_of_adj
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))}
    {x y : Fin n → ℝ} (hx : x ∈ P.sliceZero) (hy : y ∈ Q.linearSpace)
    {u v : P.parts ⊕ Q.parts} (hadj : (intersectionSimpleGraph P Q).Adj u v) :
    potentialOfPair P Q x y u + potentialOfPair P Q x y v = (x + y) (edgeOfAdj hadj) := by
  have hedge (i : Fin n) :
      potentialOfPair P Q x y (Sum.inl (leftEndpoint P i)) +
        potentialOfPair P Q x y (Sum.inr (rightEndpoint Q i)) = x i + y i := by
    simp only [potentialOfPair, leftEndpoint_def, rightEndpoint_def, P.blockVal_part hx,
      Q.blockVal_part hy, Fin.cons_succ]
  have hspec := edgeOfAdj_spec hadj
  generalize edgeOfAdj hadj = i at hspec ⊢
  rcases hspec with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [hu, hv]; exact hedge i
  · rw [hu, hv, add_comm]; exact hedge i

/-- **Lemma `lm:arboreal`, part (i)**: If `Γ_{P, Q}` has parallel edges or a cycle, there exists a
nonzero linear functional `φ : (Fin n → ℝ) →ₗ[ℝ] ℝ` vanishing on every `w` admitting a
decomposition `w = x + y` with `x ∈ P.sliceZero` and `y ∈ Q.linearSpace`. -/
theorem exists_cycle_functional_of_not_isSimpleIntersectionEdge_or_not_isAcyclic
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    (Q : Finpartition (Finset.univ : Finset (Fin n)))
    (h : ¬ IsSimpleIntersectionEdge P Q ∨ ¬ (intersectionSimpleGraph P Q).IsAcyclic) :
    ∃ φ : (Fin n → ℝ) →ₗ[ℝ] ℝ, φ ≠ 0 ∧
      ∀ w : Fin n → ℝ, (∃ x ∈ P.sliceZero, w - x ∈ Q.linearSpace) → φ w = 0 := by
  classical
  rcases h with hNotSimple | hNotAcyc
  · simp only [isSimpleIntersectionEdge_iff, not_forall] at hNotSimple
    obtain ⟨i, j, ⟨hL, hR⟩, hne⟩ := hNotSimple
    refine ⟨LinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i -
      LinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) j, ?_, ?_⟩
    · intro hφ
      have h1 := LinearMap.congr_fun hφ (Pi.single i (1 : ℝ))
      simp [Ne.symm hne] at h1
    · rintro w ⟨x, hx, hy⟩
      have hx_eq : x i = x j := by
        simpa using mem_linearSpace_iff_part.1 hx i.succ j.succ (congrArg Subtype.val hL)
      have hy_eq : (w - x) i = (w - x) j :=
        mem_linearSpace_iff_part.1 hy i j (congrArg Subtype.val hR)
      simp only [LinearMap.sub_apply, LinearMap.proj_apply, Pi.sub_apply] at hy_eq ⊢
      linarith
  · rw [not_isAcyclic_iff_exists_isCycle] at hNotAcyc
    obtain ⟨v₀, c, hc⟩ := hNotAcyc
    have hpos : 0 < c.length := Nat.lt_of_lt_of_le (by omega) hc.three_le_length
    let idx : Fin c.length → Fin n := fun k ↦ edgeOfAdj (walk_adj_getVert_succ c k.2)
    let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ ∑ k : Fin c.length, (-1 : ℝ) ^ (k : ℕ) * w (idx k)
        map_add' := fun w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r w ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring }
    refine ⟨φ, ?_, ?_⟩
    · intro hφ
      let k₀ : Fin c.length := ⟨0, hpos⟩
      have h1 := LinearMap.congr_fun hφ (Pi.single (idx k₀) (1 : ℝ))
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at h1
      have huniq : ∀ k : Fin c.length,
          (-1 : ℝ) ^ (k : ℕ) * (Pi.single (idx k₀) (1 : ℝ) : Fin n → ℝ) (idx k) =
            if k = k₀ then 1 else 0 := by
        intro k
        by_cases hkk₀ : k = k₀
        · subst hkk₀; simp [k₀]
        · rw [ite_eq_right hkk₀]
          have hne_idx : idx k ≠ idx k₀ := by
            intro heq
            have hedge_pair (m : Fin c.length) :
                c.edges[m.1]'(by rw [Walk.length_edges]; exact m.2) =
                  s(Sum.inl (leftEndpoint P (idx m)), Sum.inr (rightEndpoint Q (idx m))) := by
              rw [walk_edges_getElem c m.2]
              rcases edgeOfAdj_spec (walk_adj_getVert_succ c m.2) with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
              · exact congrArg₂ (s(·, ·)) h1' h2'
              · exact (congrArg₂ (s(·, ·)) h1' h2').trans Sym2.eq_swap
            have hedges_eq :
                c.edges[k.1]'(by rw [Walk.length_edges]; exact k.2) =
                  c.edges[k₀.1]'(by rw [Walk.length_edges]; exact k₀.2) := by
              rw [hedge_pair k, hedge_pair k₀, heq]
            exact hkk₀ (Fin.ext ((List.Nodup.getElem_inj_iff hc.isTrail.edges_nodup).1 hedges_eq))
          simp only [Pi.single_apply, hne_idx, ↓reduceIte, mul_zero]
      simp only [huniq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_ne_zero] at h1
    · rintro w ⟨x, hx, hy⟩
      have hw : x + (w - x) = w := add_sub_cancel x w
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
      let g : ℕ → ℝ := fun k ↦ if hk : k < c.length then (-1 : ℝ) ^ k * w (idx ⟨k, hk⟩) else 0
      have hsum_cast : (∑ k : Fin c.length, (-1 : ℝ) ^ (k : ℕ) * w (idx k)) =
          ∑ k ∈ Finset.range c.length, g k := by
        have h1 : (∑ k : Fin c.length, (-1 : ℝ) ^ (k : ℕ) * w (idx k)) =
            ∑ k : Fin c.length, g k.1 := Finset.sum_congr rfl fun k _ ↦ by
          dsimp only [g]; rw [dite_eq_left k.2]
        rw [h1, Fin.sum_univ_eq_sum_range]
      have hterm : ∀ k ∈ Finset.range c.length, g k = (-1 : ℝ) ^ k *
          (potentialOfPair P Q x (w - x) (c.getVert k) +
            potentialOfPair P Q x (w - x) (c.getVert (k + 1))) := by
        intro k hk
        have hklt : k < c.length := Finset.mem_range.1 hk
        have hadj_eq := potentialOfPair_add_of_adj hx hy (walk_adj_getVert_succ c hklt)
        rw [hw] at hadj_eq; simp only [g, hklt, ↓reduceDIte, idx, hadj_eq]
      rw [hsum_cast, Finset.sum_congr rfl hterm, sum_range_alt_adj, c.getVert_zero,
        c.getVert_length, ((even_length_of_walk_bipartite c).2 Iff.rfl).neg_one_pow]
      ring

/-- **Lemma `lm:arboreal`, part (ii)**: If `intersectionSimpleGraph P Q` is disconnected, then for
every `w : Fin n → ℝ` admitting at least one decomposition `w = x + y` with `x ∈ P.sliceZero` and
`y ∈ Q.linearSpace`, the solution set `{x ∈ P.sliceZero | w - x ∈ Q.linearSpace}` is not a
subsingleton. -/
theorem not_subsingleton_sliceZero_inter_of_not_connected
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    (Q : Finpartition (Finset.univ : Finset (Fin n)))
    (hNotConn : ¬ (intersectionSimpleGraph P Q).Connected)
    (w : Fin n → ℝ) (hw : ∃ x ∈ P.sliceZero, w - x ∈ Q.linearSpace) :
    ¬ Set.Subsingleton {x : Fin n → ℝ | x ∈ P.sliceZero ∧ w - x ∈ Q.linearSpace} := by
  classical
  let G := intersectionSimpleGraph P Q
  let r : P.parts ⊕ Q.parts := Sum.inl P.rootPart
  have : Nonempty (P.parts ⊕ Q.parts) := ⟨r⟩
  have hex_unreach : ∃ v₁ : P.parts ⊕ Q.parts, ¬ G.Reachable r v₁ := by
    by_contra hall; push Not at hall; exact hNotConn ⟨fun u v ↦ (hall u).symm.trans (hall v)⟩
  obtain ⟨v₁, hv₁⟩ := hex_unreach
  let δ : P.parts ⊕ Q.parts → ℝ := fun v ↦ if G.Reachable r v then 0 else 1
  have hδr : δ r = 0 := ite_eq_left (Reachable.refl r)
  have hδ_edge : ∀ i : Fin n,
      δ (Sum.inl (leftEndpoint P i)) = δ (Sum.inr (rightEndpoint Q i)) := by
    intro i
    have hadj : G.Adj (Sum.inl (leftEndpoint P i)) (Sum.inr (rightEndpoint Q i)) :=
      ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    have hiff : G.Reachable r (Sum.inl (leftEndpoint P i)) ↔
        G.Reachable r (Sum.inr (rightEndpoint Q i)) :=
      ⟨fun hr ↦ hr.trans hadj.reachable, fun hr ↦ hr.trans hadj.symm.reachable⟩
    simp [δ, hiff]
  let dx : Fin n → ℝ := fun i ↦ δ (Sum.inl (leftEndpoint P i))
  let dy : Fin n → ℝ := fun i ↦ - δ (Sum.inr (rightEndpoint Q i))
  have hdx_mem : dx ∈ P.sliceZero := by
    have hcons : Fin.cons (0 : ℝ) dx = fun k : Fin (n + 1) ↦
        δ (Sum.inl ⟨P.part k, P.part_mem.2 (mem_univ k)⟩) := by
      ext k; refine Fin.cases ?_ ?_ k
      · simp [← rootPart_def, r, hδr]
      · intro i; simp [dx, leftEndpoint_def]
    rw [mem_sliceZero_iff, hcons, mem_linearSpace_iff_part]; intro j k hpart; simp [hpart]
  have hdy_mem : dy ∈ Q.linearSpace := by
    rw [mem_linearSpace_iff_part]; intro i j hpart; simp [dy, rightEndpoint_def, hpart]
  have hdx_ne : dx ≠ 0 := by
    intro hdx0
    cases v₁ with
    | inl B =>
      let k := (P.nonempty_of_mem_parts B.2).choose
      have hpartk : P.part k = B.1 := P.part_eq_of_mem B.2 (P.nonempty_of_mem_parts B.2).choose_spec
      revert hpartk
      cases k using Fin.cases with
      | zero =>
        intro hpartk; exact hv₁ ((congrArg Sum.inl (Subtype.ext hpartk) : r = Sum.inl B) ▸
          Reachable.refl r)
      | succ i =>
        intro hpartk
        have hBeq : leftEndpoint P i = B := Subtype.ext hpartk
        have hval := congrFun hdx0 i
        simp only [dx, hBeq, Pi.zero_apply, δ, ite_eq_left_iff] at hval
        exact hv₁ (by_contra fun hn ↦ zero_ne_one (hval hn).symm)
    | inr C =>
      let i := (Q.nonempty_of_mem_parts C.2).choose
      have hCeq : rightEndpoint Q i = C :=
        Subtype.ext (Q.part_eq_of_mem C.2 (Q.nonempty_of_mem_parts C.2).choose_spec)
      have hadj : G.Adj (Sum.inl (leftEndpoint P i)) (Sum.inr C) :=
        ⟨i, Or.inl ⟨rfl, congrArg Sum.inr hCeq.symm⟩⟩
      have hval := congrFun hdx0 i
      simp only [dx, Pi.zero_apply, δ, ite_eq_left_iff] at hval
      exact hv₁ ((by_contra fun hn ↦ zero_ne_one (hval hn).symm).trans hadj.reachable)
  obtain ⟨x₀, hx₀, hy₀⟩ := hw
  have hy₁ : w - (x₀ + dx) ∈ Q.linearSpace := by
    have heq : w - (x₀ + dx) = (w - x₀) + dy := by
      ext i; simp only [dx, dy, hδ_edge i, Pi.sub_apply, Pi.add_apply]; ring
    rw [heq]; exact Q.linearSpace.add_mem hy₀ hdy_mem
  intro hsub
  have heq_x := hsub ⟨hx₀, hy₀⟩ ⟨P.sliceZero.add_mem hx₀ hdx_mem, hy₁⟩
  apply hdx_ne; ext i; have hi : x₀ i = x₀ i + dx i := congrFun heq_x i
  simp only [Pi.zero_apply]; linarith

/-- Specialization of `not_subsingleton_sliceZero_inter_of_not_connected` at `w = 0`. -/
theorem not_subsingleton_sliceZero_inter_zero_of_not_connected
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    (Q : Finpartition (Finset.univ : Finset (Fin n)))
    (hNotConn : ¬ (intersectionSimpleGraph P Q).Connected) :
    ¬ Set.Subsingleton {x : Fin n → ℝ | x ∈ P.sliceZero ∧ (0 : Fin n → ℝ) - x ∈ Q.linearSpace} :=
  not_subsingleton_sliceZero_inter_of_not_connected P Q hNotConn 0
    ⟨0, P.sliceZero.zero_mem, by simp⟩

/-- For an arboreal pair `h : IsArborealPair P Q`, the unique simple path in
`intersectionSimpleGraph P Q` from `v` to `Sum.inl P.rootPart`. -/
noncomputable def treePath {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    (v : P.parts ⊕ Q.parts) : (intersectionSimpleGraph P Q).Path v (Sum.inl P.rootPart) :=
  ⟨(h.2.existsUnique_path v (Sum.inl P.rootPart)).choose,
    (h.2.existsUnique_path v (Sum.inl P.rootPart)).choose_spec.1⟩

/-- The underlying walk of `treePath h v` is a simple path. -/
theorem treePath_isPath {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    (v : P.parts ⊕ Q.parts) : (treePath h v).val.IsPath := (treePath h v).2

/-- Any simple walk from `v` to `Sum.inl P.rootPart` equals `(treePath h v).val`. -/
theorem treePath_eq_of_isPath {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    {v : P.parts ⊕ Q.parts} {p : (intersectionSimpleGraph P Q).Walk v (Sum.inl P.rootPart)}
    (hp : p.IsPath) : p = (treePath h v).val :=
  (h.2.existsUnique_path v (Sum.inl P.rootPart)).unique hp (treePath_isPath h v)

/-- At the root `Sum.inl P.rootPart`, `treePath h (Sum.inl P.rootPart)` is `Walk.nil`. -/
@[simp, grind =]
theorem treePath_root {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q) :
    (treePath h (Sum.inl P.rootPart)).val = Walk.nil :=
  (treePath_eq_of_isPath h Walk.IsPath.nil).symm

/-- For adjacent vertices `u ~ v`, either `treePath h u` starts with `u ~ v` or `treePath h v`
starts with `v ~ u`. -/
theorem treePath_eq_cons_or_symm_of_adj {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    {u v : P.parts ⊕ Q.parts} (hadj : (intersectionSimpleGraph P Q).Adj u v) :
    (treePath h u).val = Walk.cons hadj (treePath h v).val ∨
    (treePath h v).val = Walk.cons hadj.symm (treePath h u).val := by
  by_cases hu : u ∈ (treePath h v).val.support
  · right
    have hconcat := h.2.isAcyclic.path_concat (treePath_isPath h u).reverse
      (treePath_isPath h v).reverse hadj (by simpa using hu)
    simpa using congrArg Walk.reverse hconcat
  · left
    exact (treePath_eq_of_isPath h
      ((Walk.cons_isPath_iff hadj (treePath h v).val).2 ⟨treePath_isPath h v, hu⟩)).symm

/-- The alternating sum `∑ k < L, (-1)^k w(e_k)` along `treePath h v`. -/
noncomputable def altPathSum {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    (w : Fin n → ℝ) (v : P.parts ⊕ Q.parts) : ℝ :=
  ∑ k : Fin (treePath h v).val.length,
    (-1 : ℝ) ^ (k : ℕ) * w (edgeOfAdj (walk_adj_getVert_succ (treePath h v).val k.2))

/-- At the root `Sum.inl P.rootPart`, `altPathSum h w (Sum.inl P.rootPart) = 0`. -/
@[simp, grind =]
theorem altPathSum_root {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    (w : Fin n → ℝ) : altPathSum h w (Sum.inl P.rootPart) = 0 := by
  unfold altPathSum
  have hemp : IsEmpty (Fin (treePath h (Sum.inl P.rootPart)).val.length) := by
    rw [treePath_root h, Walk.length_nil]; infer_instance
  exact Fintype.sum_empty _

private theorem altPathSum_of_treePath_eq_cons
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    (w : Fin n → ℝ) {u v : P.parts ⊕ Q.parts}
    (hadj : (intersectionSimpleGraph P Q).Adj u v)
    (heq : (treePath h u).val = Walk.cons hadj (treePath h v).val) :
    altPathSum h w u + altPathSum h w v = w (edgeOfAdj hadj) := by
  let pu := (treePath h u).val; let pv := (treePath h v).val
  have hlen : pu.length = pv.length + 1 := by simp [pu, pv, heq]
  have hedge0 :
      edgeOfAdj (walk_adj_getVert_succ pu (by omega : 0 < pu.length)) = edgeOfAdj hadj := by
    rw [edgeOfAdj_eq_iff h.1]
    have h0 : pu.getVert 0 = u := pu.getVert_zero
    have h1 : pu.getVert 1 = v := by simp [pu, heq]
    rw [h0, h1]; exact edgeOfAdj_spec hadj
  have hedgesucc : ∀ k (hk : k < pv.length),
      edgeOfAdj (walk_adj_getVert_succ pu (by omega : k + 1 < pu.length)) =
        edgeOfAdj (walk_adj_getVert_succ pv hk) := by
    intro k hk; rw [edgeOfAdj_eq_iff h.1]
    have h1 : pu.getVert (k + 1) = pv.getVert k := by simp [pu, pv, heq]
    have h2 : pu.getVert (k + 2) = pv.getVert (k + 1) := by simp [pu, pv, heq]
    rw [h1, h2]; exact edgeOfAdj_spec (walk_adj_getVert_succ pv hk)
  let fu : ℕ → ℝ := fun k ↦
    if hk : k < pu.length then (-1 : ℝ) ^ k * w (edgeOfAdj (walk_adj_getVert_succ pu hk)) else 0
  let fv : ℕ → ℝ := fun k ↦
    if hk : k < pv.length then (-1 : ℝ) ^ k * w (edgeOfAdj (walk_adj_getVert_succ pv hk)) else 0
  have hsum_u : altPathSum h w u = ∑ k ∈ Finset.range pu.length, fu k := by
    unfold altPathSum
    have h1 : (∑ k : Fin pu.length,
        (-1 : ℝ) ^ (k : ℕ) * w (edgeOfAdj (walk_adj_getVert_succ pu k.2))) =
        ∑ k : Fin pu.length, fu k.1 := Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [fu]; rw [dite_eq_left k.2]
    rw [h1, Fin.sum_univ_eq_sum_range]
  have hsum_v : altPathSum h w v = ∑ k ∈ Finset.range pv.length, fv k := by
    unfold altPathSum
    have h1 : (∑ k : Fin pv.length,
        (-1 : ℝ) ^ (k : ℕ) * w (edgeOfAdj (walk_adj_getVert_succ pv k.2))) =
        ∑ k : Fin pv.length, fv k.1 := Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [fv]; rw [dite_eq_left k.2]
    rw [h1, Fin.sum_univ_eq_sum_range]
  rw [hsum_u, hsum_v, hlen, Finset.sum_range_succ']
  have hfu0 : fu 0 = w (edgeOfAdj hadj) := by
    have h0 : 0 < pu.length := by omega
    simp only [fu, h0, ↓reduceDIte, pow_zero, one_mul, hedge0]
  have hfus : ∀ k ∈ Finset.range pv.length, fu (k + 1) = - fv k := by
    intro k hk; have hklt : k < pv.length := Finset.mem_range.1 hk
    have hklt' : k + 1 < pu.length := by omega
    simp only [fu, fv, hklt', hklt, ↓reduceDIte, hedgesucc k hklt, pow_succ']; ring
  rw [hfu0, Finset.sum_congr rfl hfus, Finset.sum_neg_distrib]; ring

/-- Along every edge `i : Fin n` of an arboreal pair, the alternating path sums add up to `w i`. -/
theorem altPathSum_add_altPathSum_of_edge {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    (w : Fin n → ℝ) (i : Fin n) :
    altPathSum h w (Sum.inl (leftEndpoint P i)) +
      altPathSum h w (Sum.inr (rightEndpoint Q i)) = w i := by
  have hadj : (intersectionSimpleGraph P Q).Adj
      (Sum.inl (leftEndpoint P i)) (Sum.inr (rightEndpoint Q i)) := ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  have hedge : edgeOfAdj hadj = i := (edgeOfAdj_eq_iff h.1 hadj i).2 (Or.inl ⟨rfl, rfl⟩)
  rcases treePath_eq_cons_or_symm_of_adj h hadj with h1 | h2
  · rw [altPathSum_of_treePath_eq_cons h w hadj h1, hedge]
  · rw [add_comm, altPathSum_of_treePath_eq_cons h w hadj.symm h2,
      (edgeOfAdj_eq_iff h.1 hadj.symm i).2 (Or.inr ⟨rfl, rfl⟩)]

/-- The unique left component `x ∈ P.sliceZero` of `w : Fin n → ℝ` for an arboreal pair. -/
noncomputable def arborealSolLeft {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    (w : Fin n → ℝ) : Fin n → ℝ := fun i ↦ altPathSum h w (Sum.inl (leftEndpoint P i))

/-- The unique right component `y ∈ Q.linearSpace` of `w : Fin n → ℝ` for an arboreal pair. -/
noncomputable def arborealSolRight {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    (w : Fin n → ℝ) : Fin n → ℝ := fun i ↦ altPathSum h w (Sum.inr (rightEndpoint Q i))

/-- Definitional unfolding of `Finpartition.arborealSolLeft`. -/
theorem arborealSolLeft_def {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q) (w : Fin n → ℝ) :
    arborealSolLeft h w = fun i ↦ altPathSum h w (Sum.inl (leftEndpoint P i)) := rfl

/-- Definitional unfolding of `Finpartition.arborealSolRight`. -/
theorem arborealSolRight_def {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q) (w : Fin n → ℝ) :
    arborealSolRight h w = fun i ↦ altPathSum h w (Sum.inr (rightEndpoint Q i)) := rfl

/-- `arborealSolLeft h w` belongs to `P.sliceZero`. -/
theorem arborealSolLeft_mem_sliceZero {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q) (w : Fin n → ℝ) :
    arborealSolLeft h w ∈ P.sliceZero := by
  have hcons : Fin.cons (0 : ℝ) (arborealSolLeft h w) =
      fun k : Fin (n + 1) ↦ altPathSum h w (Sum.inl ⟨P.part k, P.part_mem.2 (mem_univ k)⟩) := by
    ext k; refine Fin.cases ?_ ?_ k
    · simp [← rootPart_def, altPathSum_root h w]
    · intro i; simp [arborealSolLeft, leftEndpoint_def]
  rw [mem_sliceZero_iff, hcons, mem_linearSpace_iff_part]; intro j k hpart; simp [hpart]

/-- `arborealSolRight h w` belongs to `Q.linearSpace`. -/
theorem arborealSolRight_mem_linearSpace {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q) (w : Fin n → ℝ) :
    arborealSolRight h w ∈ Q.linearSpace := by
  rw [mem_linearSpace_iff_part]; intro i j hpart; simp [arborealSolRight, rightEndpoint_def, hpart]

/-- `arborealSolLeft h w + arborealSolRight h w = w`. -/
@[simp, grind =]
theorem arborealSolLeft_add_arborealSolRight
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q) (w : Fin n → ℝ) :
    arborealSolLeft h w + arborealSolRight h w = w := by
  ext i; exact altPathSum_add_altPathSum_of_edge h w i

/-- Uniqueness of the arboreal decomposition. -/
theorem arborealSol_unique {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    (w : Fin n → ℝ) {x y : Fin n → ℝ} (hx : x ∈ P.sliceZero) (hy : y ∈ Q.linearSpace)
    (hxy : x + y = w) : (x, y) = (arborealSolLeft h w, arborealSolRight h w) := by
  have hdx : x - arborealSolLeft h w ∈ P.sliceZero :=
    P.sliceZero.sub_mem hx (arborealSolLeft_mem_sliceZero h w)
  have hdy : y - arborealSolRight h w ∈ Q.linearSpace :=
    Q.linearSpace.sub_mem hy (arborealSolRight_mem_linearSpace h w)
  have hsum : (x - arborealSolLeft h w) + (y - arborealSolRight h w) = 0 := by
    ext i
    have h1 := congrFun hxy i
    have h2 := congrFun (arborealSolLeft_add_arborealSolRight h w) i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢; linarith
  have hpot : ∀ v : P.parts ⊕ Q.parts,
      potentialOfPair P Q (x - arborealSolLeft h w) (y - arborealSolRight h w) v = 0 := by
    intro v; rcases h.2.connected v (Sum.inl P.rootPart) with ⟨p⟩
    have hwalk : ∀ {u z : P.parts ⊕ Q.parts} (q : (intersectionSimpleGraph P Q).Walk u z),
        potentialOfPair P Q (x - arborealSolLeft h w) (y - arborealSolRight h w) u =
          (-1 : ℝ) ^ q.length *
            potentialOfPair P Q (x - arborealSolLeft h w) (y - arborealSolRight h w) z := by
      intro u z q; induction q with
      | nil => simp
      | @cons u z₁ z₂ hadj q' ih =>
        have hadj_sum := potentialOfPair_add_of_adj hdx hdy hadj
        rw [hsum, Pi.zero_apply] at hadj_sum
        have huz : potentialOfPair P Q (x - arborealSolLeft h w) (y - arborealSolRight h w) u =
            - potentialOfPair P Q (x - arborealSolLeft h w) (y - arborealSolRight h w) z₁ :=
          eq_neg_of_add_eq_zero_left hadj_sum
        rw [Walk.length_cons, pow_succ', huz, ih]; ring
    exact (hwalk p).trans (by simp [potentialOfPair, P.blockVal_cons_rootPart hdx])
  ext i
  · have hi := hpot (Sum.inl (leftEndpoint P i))
    simp only [potentialOfPair, leftEndpoint_def, P.blockVal_part hdx, Fin.cons_succ] at hi
    exact sub_eq_zero.1 hi
  · have hi := hpot (Sum.inr (rightEndpoint Q i))
    simp only [potentialOfPair, rightEndpoint_def, Q.blockVal_part hdy] at hi
    exact sub_eq_zero.1 hi

/-- **Lemma `lm:arboreal`, part (iii)**: When `IsArborealPair P Q` holds, every `w : Fin n → ℝ`
admits a unique decomposition `w = p.1 + p.2` with `p.1 ∈ P.sliceZero` and `p.2 ∈ Q.linearSpace`. -/
theorem existsUnique_of_isArborealPair
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q) (w : Fin n → ℝ) :
    ∃! p : (Fin n → ℝ) × (Fin n → ℝ), p.1 ∈ P.sliceZero ∧ p.2 ∈ Q.linearSpace ∧ p.1 + p.2 = w :=
  ⟨(arborealSolLeft h w, arborealSolRight h w),
    ⟨arborealSolLeft_mem_sliceZero h w, arborealSolRight_mem_linearSpace h w,
      arborealSolLeft_add_arborealSolRight h w⟩,
    fun _ ⟨hp1, hp2, hsum⟩ ↦ arborealSol_unique h w hp1 hp2 hsum⟩

end ArborealCriterion

section AlternatingPathFormulas

variable {n : ℕ} [NeZero n]

private theorem altPathSum_eq_sum_range_edgeOfWalk
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    (w : Fin n → ℝ) (v : P.parts ⊕ Q.parts) :
    altPathSum h w v =
      ∑ k ∈ Finset.range (treePath h v).val.length,
        (-1 : ℝ) ^ k * w (edgeOfWalk (treePath h v).val k) := by
  unfold altPathSum
  let g : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * w (edgeOfWalk (treePath h v).val k)
  have h1 : (∑ k : Fin (treePath h v).val.length,
      (-1 : ℝ) ^ (k : ℕ) * w (edgeOfAdj (walk_adj_getVert_succ (treePath h v).val k.2))) =
      ∑ k : Fin (treePath h v).val.length, g k.1 :=
    Finset.sum_congr rfl fun k _ ↦ by simp only [g, edgeOfWalk, k.2, ↓reduceDIte]
  rw [h1, Fin.sum_univ_eq_sum_range]

/-- **Lemma `lm:x,y`, left blocks**: On an arboreal pair `h`, `P.blockVal (Fin.cons 0
(arborealSolLeft h w)) B` equals the alternating sum along `treePath h (Sum.inl B)`. -/
theorem blockVal_cons_arborealSolLeft
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    (w : Fin n → ℝ) (B : P.parts) :
    P.blockVal (Fin.cons 0 (arborealSolLeft h w)) B =
      ∑ k ∈ Finset.range (treePath h (Sum.inl B)).val.length,
        (-1 : ℝ) ^ k * w (edgeOfWalk (treePath h (Sum.inl B)).val k) := by
  rw [← altPathSum_eq_sum_range_edgeOfWalk]
  let j := (P.nonempty_of_mem_parts B.2).choose
  have hBeq : (⟨P.part j, P.part_mem.2 (mem_univ j)⟩ : P.parts) = B :=
    Subtype.ext (P.part_eq_of_mem B.2 (P.nonempty_of_mem_parts B.2).choose_spec)
  rw [← hBeq, P.blockVal_part (arborealSolLeft_mem_sliceZero h w) j]
  cases j using Fin.cases with
  | zero =>
    have hBeq' : (⟨P.part 0, P.part_mem.2 (mem_univ 0)⟩ : P.parts) = P.rootPart := rfl
    rw [hBeq', altPathSum_root, Fin.cons_zero]
  | succ i => rw [Fin.cons_succ]; rfl

/-- Elementwise form of `blockVal_cons_arborealSolLeft` for `j ∈ B.1`. -/
theorem cons_arborealSolLeft_apply
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    (w : Fin n → ℝ) (B : P.parts) {j : Fin (n + 1)} (hj : j ∈ B.1) :
    (Fin.cons (0 : ℝ) (arborealSolLeft h w) : Fin (n + 1) → ℝ) j =
      ∑ k ∈ Finset.range (treePath h (Sum.inl B)).val.length,
        (-1 : ℝ) ^ k * w (edgeOfWalk (treePath h (Sum.inl B)).val k) := by
  rw [← P.blockVal_eq_of_mem (arborealSolLeft_mem_sliceZero h w) B hj,
    blockVal_cons_arborealSolLeft h w B]

/-- Coordinate form of `blockVal_cons_arborealSolLeft` for `i : Fin n`. -/
theorem arborealSolLeft_apply
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    (w : Fin n → ℝ) (i : Fin n) :
    arborealSolLeft h w i =
      ∑ k ∈ Finset.range (treePath h (Sum.inl (leftEndpoint P i))).val.length,
        (-1 : ℝ) ^ k * w (edgeOfWalk (treePath h (Sum.inl (leftEndpoint P i))).val k) := by
  simpa using cons_arborealSolLeft_apply h w (leftEndpoint P i) (P.mem_part (mem_univ i.succ))

/-- **Lemma `lm:x,y`, right blocks**: On an arboreal pair `h`, `Q.blockVal (arborealSolRight h w) C`
equals the alternating sum along `treePath h (Sum.inr C)`. -/
theorem blockVal_arborealSolRight
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    (w : Fin n → ℝ) (C : Q.parts) :
    Q.blockVal (arborealSolRight h w) C =
      ∑ k ∈ Finset.range (treePath h (Sum.inr C)).val.length,
        (-1 : ℝ) ^ k * w (edgeOfWalk (treePath h (Sum.inr C)).val k) := by
  rw [← altPathSum_eq_sum_range_edgeOfWalk]
  let i := (Q.nonempty_of_mem_parts C.2).choose
  have hCeq : (⟨Q.part i, Q.part_mem.2 (mem_univ i)⟩ : Q.parts) = C :=
    Subtype.ext (Q.part_eq_of_mem C.2 (Q.nonempty_of_mem_parts C.2).choose_spec)
  rw [← hCeq, Q.blockVal_part (arborealSolRight_mem_linearSpace h w) i]; rfl

/-- Elementwise form of `blockVal_arborealSolRight` for `i ∈ C.1`. -/
theorem arborealSolRight_apply
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    (w : Fin n → ℝ) (C : Q.parts) {i : Fin n} (hi : i ∈ C.1) :
    arborealSolRight h w i =
      ∑ k ∈ Finset.range (treePath h (Sum.inr C)).val.length,
        (-1 : ℝ) ^ k * w (edgeOfWalk (treePath h (Sum.inr C)).val k) := by
  rw [← Q.blockVal_eq_of_mem (arborealSolRight_mem_linearSpace h w) C hi,
    blockVal_arborealSolRight h w C]

omit [NeZero n] in
/-- Predicate asserting that edge `i : Fin n` is incident to vertex `v` in `Γ_{P, Q}`. -/
def IsIncidentEdge (P : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    (Q : Finpartition (Finset.univ : Finset (Fin n)))
    (v : P.parts ⊕ Q.parts) (i : Fin n) : Prop :=
  match v with
  | Sum.inl B => leftEndpoint P i = B
  | Sum.inr C => rightEndpoint Q i = C

omit [NeZero n] in
/-- The opposite endpoint of edge `i : Fin n` from `v` in `Γ_{P, Q}`. -/
def otherEndpoint (P : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    (Q : Finpartition (Finset.univ : Finset (Fin n)))
    (v : P.parts ⊕ Q.parts) (i : Fin n) : P.parts ⊕ Q.parts :=
  match v with
  | Sum.inl _ => Sum.inr (rightEndpoint Q i)
  | Sum.inr _ => Sum.inl (leftEndpoint P i)

omit [NeZero n] in
/-- Incident edges induce adjacency between `v` and `otherEndpoint P Q v i`. -/
theorem IsIncidentEdge.adj_otherEndpoint
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} {v : P.parts ⊕ Q.parts} {i : Fin n}
    (hinc : IsIncidentEdge P Q v i) :
    (intersectionSimpleGraph P Q).Adj v (otherEndpoint P Q v i) := by
  cases v with
  | inl B => exact ⟨i, Or.inl ⟨congrArg Sum.inl hinc.symm, rfl⟩⟩
  | inr C => exact ⟨i, Or.inr ⟨congrArg Sum.inr hinc.symm, rfl⟩⟩

omit [NeZero n] in
/-- When `IsSimpleIntersectionEdge P Q` holds, `edgeOfAdj hinc.adj_otherEndpoint = i`. -/
theorem IsIncidentEdge.edgeOfAdj_otherEndpoint
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (hSimple : IsSimpleIntersectionEdge P Q)
    {v : P.parts ⊕ Q.parts} {i : Fin n} (hinc : IsIncidentEdge P Q v i) :
    edgeOfAdj hinc.adj_otherEndpoint = i := by
  rw [edgeOfAdj_eq_iff hSimple]
  cases v with
  | inl B => exact Or.inl ⟨congrArg Sum.inl hinc.symm, rfl⟩
  | inr C => exact Or.inr ⟨congrArg Sum.inr hinc.symm, rfl⟩

omit [NeZero n] in
/-- **Outgoing-edge path decomposition**: if `out : (P.parts ⊕ Q.parts) → Fin n` assigns to every
non-root vertex `v` an incident edge `out v` whose score `f (out v)` strictly decreases at every
non-root step, then `(treePath h v).val` starts with `out v`. -/
theorem treePath_eq_cons_otherEndpoint_of_out
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    {α : Type*} [LinearOrder α] (f : Fin n → α) (out : (P.parts ⊕ Q.parts) → Fin n)
    (hout_inc : ∀ v ≠ Sum.inl P.rootPart, IsIncidentEdge P Q v (out v))
    (hout_dec : ∀ v ≠ Sum.inl P.rootPart,
      otherEndpoint P Q v (out v) ≠ Sum.inl P.rootPart →
        f (out (otherEndpoint P Q v (out v))) < f (out v)) :
    (∀ v : P.parts ⊕ Q.parts, ∀ u ∈ (treePath h v).val.support,
      u ≠ Sum.inl P.rootPart → f (out u) ≤ f (out v)) ∧
    (∀ v (hv : v ≠ Sum.inl P.rootPart),
      (treePath h v).val =
        Walk.cons (hout_inc v hv).adj_otherEndpoint
          (treePath h (otherEndpoint P Q v (out v))).val) := by
  classical
  have hmain : ∀ m : ℕ, ∀ v : P.parts ⊕ Q.parts,
      #(Finset.univ.filter fun i : Fin n ↦ f i < f (out v)) ≤ m →
      (∀ u ∈ (treePath h v).val.support, u ≠ Sum.inl P.rootPart → f (out u) ≤ f (out v)) ∧
      (∀ hv : v ≠ Sum.inl P.rootPart,
        (treePath h v).val =
          Walk.cons (hout_inc v hv).adj_otherEndpoint
            (treePath h (otherEndpoint P Q v (out v))).val) := by
    intro m; induction m with
    | zero =>
      intro v hm
      have hcard0 : #(Finset.univ.filter fun i : Fin n ↦ f i < f (out v)) = 0 :=
        Nat.eq_zero_of_le_zero hm
      have hno_lt : ∀ i : Fin n, ¬ (f i < f (out v)) := fun i hlt ↦ by
        have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ f j < f (out v)) := by simp [hlt]
        have := Finset.card_pos.2 ⟨i, hmem⟩; omega
      by_cases hv : v = Sum.inl P.rootPart
      · subst hv; refine ⟨fun u hu hur ↦ ?_, fun hne ↦ False.elim (hne rfl)⟩
        rw [treePath_root h, Walk.support_nil, List.mem_singleton] at hu; exact False.elim (hur hu)
      · have hv'_root : otherEndpoint P Q v (out v) = Sum.inl P.rootPart := by
          by_contra hv'; exact hno_lt _ (hout_dec v hv hv')
        have hadj := (hout_inc v hv).adj_otherEndpoint
        have htree_eq : (treePath h v).val =
            Walk.cons hadj (treePath h (otherEndpoint P Q v (out v))).val := by
          generalize otherEndpoint P Q v (out v) = v' at hadj hv'_root ⊢
          subst hv'_root; rw [treePath_root h]
          exact (treePath_eq_of_isPath h
            ((Walk.cons_isPath_iff hadj Walk.nil).2 ⟨Walk.IsPath.nil, by simp [hv]⟩)).symm
        refine ⟨fun u hu hur ↦ ?_, fun _ ↦ htree_eq⟩
        rw [htree_eq, Walk.support_cons, List.mem_cons] at hu
        rcases hu with rfl | hu'
        · exact le_rfl
        · rw [hv'_root, treePath_root h, Walk.support_nil, List.mem_singleton] at hu'
          exact False.elim (hur hu')
    | succ m ih =>
      intro v hm
      by_cases hv : v = Sum.inl P.rootPart
      · subst hv; refine ⟨fun u hu hur ↦ ?_, fun hne ↦ False.elim (hne rfl)⟩
        rw [treePath_root h, Walk.support_nil, List.mem_singleton] at hu; exact False.elim (hur hu)
      · let v' := otherEndpoint P Q v (out v)
        have hstep : ∀ u ∈ (treePath h v').val.support, u ≠ Sum.inl P.rootPart →
            f (out u) < f (out v) := by
          by_cases hv' : v' = Sum.inl P.rootPart
          · intro u hu hur
            rw [hv', treePath_root h, Walk.support_nil, List.mem_singleton] at hu
            exact False.elim (hur hu)
          · have hlt : f (out v') < f (out v) := hout_dec v hv hv'
            have hsub : (Finset.univ.filter fun i : Fin n ↦ f i < f (out v')) ⊂
                (Finset.univ.filter fun i : Fin n ↦ f i < f (out v)) := by
              refine Finset.ssubset_iff_subset_ne.2 ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
              · rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.trans hlt⟩
              · have hmem : out v' ∈ Finset.univ.filter (fun i : Fin n ↦ f i < f (out v')) := by
                  rw [heq]; simp [hlt]
                exact lt_irrefl _ (Finset.mem_filter.1 hmem).2
            have hm' : #(Finset.univ.filter fun i : Fin n ↦ f i < f (out v')) ≤ m := by
              have := Finset.card_lt_card hsub; omega
            intro u hu hur; exact ((ih v' hm').1 u hu hur).trans_lt hlt
        have hadj := (hout_inc v hv).adj_otherEndpoint
        have htree_eq : (treePath h v).val = Walk.cons hadj (treePath h v').val :=
          (treePath_eq_of_isPath h ((Walk.cons_isPath_iff hadj (treePath h v').val).2
            ⟨treePath_isPath h v', fun hmem ↦ lt_irrefl _ (hstep v hmem hv)⟩)).symm
        refine ⟨fun u hu hur ↦ ?_, fun _ ↦ htree_eq⟩
        rw [htree_eq, Walk.support_cons, List.mem_cons] at hu
        rcases hu with rfl | hu'
        · exact le_rfl
        · exact (hstep u hu' hur).le
  exact ⟨fun v ↦ (hmain _ v le_rfl).1, fun v hv ↦ (hmain _ v le_rfl).2 hv⟩

/-- The unique simple path `treePath h v` from `v ≠ Sum.inl P.rootPart` begins with `out v`. -/
theorem edgeOfWalk_treePath_zero_of_out
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    {α : Type*} [LinearOrder α] (f : Fin n → α) (out : (P.parts ⊕ Q.parts) → Fin n)
    (hout_inc : ∀ v ≠ Sum.inl P.rootPart, IsIncidentEdge P Q v (out v))
    (hout_dec : ∀ v ≠ Sum.inl P.rootPart,
      otherEndpoint P Q v (out v) ≠ Sum.inl P.rootPart →
        f (out (otherEndpoint P Q v (out v))) < f (out v))
    {v : P.parts ⊕ Q.parts} (hv : v ≠ Sum.inl P.rootPart) :
    edgeOfWalk (treePath h v).val 0 = out v := by
  rw [(treePath_eq_cons_otherEndpoint_of_out h f out hout_inc hout_dec).2 v hv,
    edgeOfWalk_zero_cons, (hout_inc v hv).edgeOfAdj_otherEndpoint h.1]

/-- Along `treePath h v`, the `k`-th edge label equals `out ((treePath h v).val.getVert k)`. -/
theorem edgeOfWalk_treePath_eq_out_getVert
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    {α : Type*} [LinearOrder α] (f : Fin n → α) (out : (P.parts ⊕ Q.parts) → Fin n)
    (hout_inc : ∀ v ≠ Sum.inl P.rootPart, IsIncidentEdge P Q v (out v))
    (hout_dec : ∀ v ≠ Sum.inl P.rootPart,
      otherEndpoint P Q v (out v) ≠ Sum.inl P.rootPart →
        f (out (otherEndpoint P Q v (out v))) < f (out v))
    (v : P.parts ⊕ Q.parts) {k : ℕ} (hk : k < (treePath h v).val.length) :
    edgeOfWalk (treePath h v).val k = out ((treePath h v).val.getVert k) ∧
      (treePath h v).val.getVert k ≠ Sum.inl P.rootPart := by
  induction k generalizing v with
  | zero =>
    have hv : v ≠ Sum.inl P.rootPart := by rintro rfl; simp [treePath_root h] at hk
    simpa [hv] using edgeOfWalk_treePath_zero_of_out h f out hout_inc hout_dec hv
  | succ k' ih =>
    have hv : v ≠ Sum.inl P.rootPart := by rintro rfl; simp [treePath_root h] at hk
    have hcons := (treePath_eq_cons_otherEndpoint_of_out h f out hout_inc hout_dec).2 v hv
    have hk' : k' < (treePath h (otherEndpoint P Q v (out v))).val.length := by
      rw [hcons, Walk.length_cons] at hk; omega
    obtain ⟨heq, hne⟩ := ih (otherEndpoint P Q v (out v)) hk'
    refine ⟨?_, ?_⟩
    · rw [hcons, edgeOfWalk_succ_cons, Walk.getVert_cons_succ]; exact heq
    · rw [hcons, Walk.getVert_cons_succ]; exact hne

/-- The edge labels along `treePath h v` have strictly decreasing `f`-scores. -/
theorem strictAntiOn_edgeOfWalk_treePath_of_out
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    {α : Type*} [LinearOrder α] (f : Fin n → α) (out : (P.parts ⊕ Q.parts) → Fin n)
    (hout_inc : ∀ v ≠ Sum.inl P.rootPart, IsIncidentEdge P Q v (out v))
    (hout_dec : ∀ v ≠ Sum.inl P.rootPart,
      otherEndpoint P Q v (out v) ≠ Sum.inl P.rootPart →
        f (out (otherEndpoint P Q v (out v))) < f (out v))
    (v : P.parts ⊕ Q.parts) {k₁ k₂ : ℕ} (hk12 : k₁ < k₂)
    (hk2 : k₂ < (treePath h v).val.length) :
    f (edgeOfWalk (treePath h v).val k₂) < f (edgeOfWalk (treePath h v).val k₁) := by
  have hstep : ∀ k (hk : k + 1 < (treePath h v).val.length),
      f (edgeOfWalk (treePath h v).val (k + 1)) < f (edgeOfWalk (treePath h v).val k) := by
    intro k hk; have hk0 : k < (treePath h v).val.length := Nat.lt_of_succ_lt hk
    obtain ⟨heq1, hne1⟩ := edgeOfWalk_treePath_eq_out_getVert h f out hout_inc hout_dec v hk0
    obtain ⟨heq2, hne2⟩ := edgeOfWalk_treePath_eq_out_getVert h f out hout_inc hout_dec v hk
    rw [heq1, heq2]; let u := (treePath h v).val.getVert k
    have hadj : (intersectionSimpleGraph P Q).Adj u ((treePath h v).val.getVert (k + 1)) :=
      walk_adj_getVert_succ (treePath h v).val hk0
    have hu_succ : (treePath h v).val.getVert (k + 1) = otherEndpoint P Q u (out u) := by
      have hadj_u := (hout_inc u hne1).adj_otherEndpoint
      have hedge_u := (hout_inc u hne1).edgeOfAdj_otherEndpoint h.1
      have hedge_walk : edgeOfAdj hadj = out u := (dite_eq_left hk0).symm.trans heq1
      rcases edgeOfAdj_spec hadj with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;>
        rcases edgeOfAdj_spec hadj_u with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
      · rw [hedge_walk] at hv1; rw [hedge_u] at hv2; exact hv1.trans hv2.symm
      · exact False.elim (Sum.inl_ne_inr (hu1.symm.trans hu2))
      · exact False.elim (Sum.inr_ne_inl (hu1.symm.trans hu2))
      · rw [hedge_walk] at hv1; rw [hedge_u] at hv2; exact hv1.trans hv2.symm
    change f (out ((treePath h v).val.getVert (k + 1))) < f (out u)
    rw [hu_succ]; exact hout_dec u hne1 (hu_succ ▸ hne2)
  induction k₂ with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk12 with hlt | rfl
    · exact (hstep m hk2).trans (ih hlt (Nat.lt_of_succ_lt hk2))
    · exact hstep k₁ hk2

/-- Corollary of `strictAntiOn_edgeOfWalk_treePath_of_out` for `out v' < out v`. -/
theorem strictAntiOn_edgeOfWalk_treePath_of_out_lt
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    (out : (P.parts ⊕ Q.parts) → Fin n)
    (hout_inc : ∀ v ≠ Sum.inl P.rootPart, IsIncidentEdge P Q v (out v))
    (hout_dec : ∀ v ≠ Sum.inl P.rootPart,
      otherEndpoint P Q v (out v) ≠ Sum.inl P.rootPart →
        out (otherEndpoint P Q v (out v)) < out v)
    (v : P.parts ⊕ Q.parts) {k₁ k₂ : ℕ} (hk12 : k₁ < k₂)
    (hk2 : k₂ < (treePath h v).val.length) :
    edgeOfWalk (treePath h v).val k₂ < edgeOfWalk (treePath h v).val k₁ :=
  strictAntiOn_edgeOfWalk_treePath_of_out h id out hout_inc hout_dec v hk12 hk2

/-- Corollary of `strictAntiOn_edgeOfWalk_treePath_of_out` for `w (out v') < w (out v)`. -/
theorem strictAntiOn_edgeOfWalk_treePath_of_out_weight_lt
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (h : IsArborealPair P Q)
    (w : Fin n → ℝ) (out : (P.parts ⊕ Q.parts) → Fin n)
    (hout_inc : ∀ v ≠ Sum.inl P.rootPart, IsIncidentEdge P Q v (out v))
    (hout_dec : ∀ v ≠ Sum.inl P.rootPart,
      otherEndpoint P Q v (out v) ≠ Sum.inl P.rootPart →
        w (out (otherEndpoint P Q v (out v))) < w (out v))
    (v : P.parts ⊕ Q.parts) {k₁ k₂ : ℕ} (hk12 : k₁ < k₂)
    (hk2 : k₂ < (treePath h v).val.length) :
    w (edgeOfWalk (treePath h v).val k₂) < w (edgeOfWalk (treePath h v).val k₁) :=
  strictAntiOn_edgeOfWalk_treePath_of_out h w out hout_inc hout_dec v hk12 hk2

end AlternatingPathFormulas

section ConcreteExamplesFinThree

/-- Worked example partition `{{0, 1}, {2}}` of `Fin 3`. -/
def exampleArborealLeftFinThree : Finpartition (univ : Finset (Fin 3)) where
  parts := {{0, 1}, {2}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Worked example partition `{{0, 1}}` of `Fin 2`. -/
def exampleArborealRightFinTwo : Finpartition (univ : Finset (Fin 2)) where
  parts := {{0, 1}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Worked example partition `{{0}, {1, 2}}` of `Fin 3`. -/
def exampleParallelLeftFinThree : Finpartition (univ : Finset (Fin 3)) where
  parts := {{0}, {1, 2}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Worked example discrete partition `{{0}, {1}}` of `Fin 2`. -/
def exampleDiscreteRightFinTwo : Finpartition (univ : Finset (Fin 2)) where
  parts := {{0}, {1}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Positive arboreal witness on `Fin 3` (`n = 2`): `(exampleArborealLeftFinThree,
exampleArborealRightFinTwo)` is an arboreal pair. -/
theorem isArborealPair_exampleArborealFinThree :
    IsArborealPair exampleArborealLeftFinThree exampleArborealRightFinTwo := by
  rw [isArborealPair_iff_connected_and_card]
  have : Nonempty (exampleArborealLeftFinThree.parts ⊕ exampleArborealRightFinTwo.parts) :=
    ⟨Sum.inl exampleArborealLeftFinThree.rootPart⟩
  refine ⟨⟨fun u v ↦ ?_⟩, by decide⟩
  have hr : ∀ z : exampleArborealLeftFinThree.parts ⊕ exampleArborealRightFinTwo.parts,
      (intersectionSimpleGraph exampleArborealLeftFinThree exampleArborealRightFinTwo).Reachable
        (Sum.inl exampleArborealLeftFinThree.rootPart) z := by
    rintro (⟨B, hB⟩ | ⟨C, hC⟩)
    · simp only [exampleArborealLeftFinThree, mem_insert, mem_singleton] at hB
      rcases hB with rfl | rfl
      · exact Reachable.refl _
      · have h0 :
            (intersectionSimpleGraph exampleArborealLeftFinThree exampleArborealRightFinTwo).Adj
              (Sum.inl exampleArborealLeftFinThree.rootPart)
              (Sum.inr (rightEndpoint exampleArborealRightFinTwo 0)) :=
          ⟨0, Or.inl ⟨by decide, rfl⟩⟩
        have h1 :
            (intersectionSimpleGraph exampleArborealLeftFinThree exampleArborealRightFinTwo).Adj
              (Sum.inr (rightEndpoint exampleArborealRightFinTwo 0))
              (Sum.inl ⟨{2}, by decide⟩) :=
          ⟨1, Or.inr ⟨by decide, by decide⟩⟩
        exact h0.reachable.trans h1.reachable
    · simp only [exampleArborealRightFinTwo, mem_singleton] at hC; subst hC
      have h0 :
          (intersectionSimpleGraph exampleArborealLeftFinThree exampleArborealRightFinTwo).Adj
            (Sum.inl exampleArborealLeftFinThree.rootPart)
            (Sum.inr ⟨{0, 1}, by decide⟩) :=
        ⟨0, Or.inl ⟨by decide, by decide⟩⟩
      exact h0.reachable
  exact (hr u).symm.trans (hr v)

/-- Explicit left solution on `(exampleArborealLeftFinThree, exampleArborealRightFinTwo)`:
`x = ![0, w 1 - w 0]`. -/
theorem arborealSolLeft_exampleArborealFinThree (w : Fin 2 → ℝ) :
    arborealSolLeft isArborealPair_exampleArborealFinThree w = ![0, w 1 - w 0] := by
  have hx : (![0, w 1 - w 0] : Fin 2 → ℝ) ∈ exampleArborealLeftFinThree.sliceZero := by
    rw [mem_sliceZero_iff, mem_linearSpace_iff]; intro B hB i hi j hj
    simp only [exampleArborealLeftFinThree, mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
  have hy : (![w 0, w 0] : Fin 2 → ℝ) ∈ exampleArborealRightFinTwo.linearSpace := by
    rw [mem_linearSpace_iff]; intro C hC i hi j hj
    simp only [exampleArborealRightFinTwo, mem_singleton] at hC
    subst hC; fin_cases i <;> fin_cases j <;> simp
  have hsum : (![0, w 1 - w 0] : Fin 2 → ℝ) + ![w 0, w 0] = w := by
    ext i; fin_cases i <;> simp
  exact congrArg Prod.fst
    (arborealSol_unique isArborealPair_exampleArborealFinThree w hx hy hsum).symm

/-- Explicit right solution on `(exampleArborealLeftFinThree, exampleArborealRightFinTwo)`:
`y = ![w 0, w 0]`. -/
theorem arborealSolRight_exampleArborealFinThree (w : Fin 2 → ℝ) :
    arborealSolRight isArborealPair_exampleArborealFinThree w = ![w 0, w 0] := by
  have hsum := arborealSolLeft_add_arborealSolRight isArborealPair_exampleArborealFinThree w
  rw [arborealSolLeft_exampleArborealFinThree] at hsum
  ext i; have hi := congrFun hsum i; fin_cases i <;> simp at hi ⊢ <;> linarith

/-- Parallel-edge witness on `Fin 3` (`n = 2`): `(exampleParallelLeftFinThree,
exampleArborealRightFinTwo)` has parallel edges `0` and `1`. -/
theorem not_isSimpleIntersectionEdge_exampleParallelFinThree :
    ¬ IsSimpleIntersectionEdge exampleParallelLeftFinThree exampleArborealRightFinTwo := by
  rw [isSimpleIntersectionEdge_iff]; push Not
  exact ⟨0, 1, ⟨by decide, by decide⟩, by decide⟩

/-- For `w = ![1, 0]`, there is no `x ∈ exampleParallelLeftFinThree.sliceZero` with
`w - x ∈ exampleArborealRightFinTwo.linearSpace`. -/
theorem not_exists_sol_exampleParallelFinThree :
    ¬ ∃ x ∈ exampleParallelLeftFinThree.sliceZero,
      (![1, 0] : Fin 2 → ℝ) - x ∈ exampleArborealRightFinTwo.linearSpace := by
  rintro ⟨x, hx, hy⟩
  have hx01 : x 0 = x 1 := hx {1, 2} (by decide) 1 (by decide) 2 (by decide)
  have hy01 : ((![1, 0] : Fin 2 → ℝ) - x) 0 = ((![1, 0] : Fin 2 → ℝ) - x) 1 :=
    hy {0, 1} (by decide) 0 (by decide) 1 (by decide)
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at hy01
  linarith

/-- Simple-edge disconnected witness on `Fin 3` (`n = 2`): `(exampleArborealLeftFinThree,
exampleDiscreteRightFinTwo)` has simple edges yet is disconnected. -/
theorem isSimpleIntersectionEdge_exampleDisconnectedFinThree :
    IsSimpleIntersectionEdge exampleArborealLeftFinThree exampleDiscreteRightFinTwo := by
  intro i j ⟨hL, _⟩; fin_cases i <;> fin_cases j
  · rfl
  · exfalso; revert hL; decide
  · exfalso; revert hL; decide
  · rfl

/-- `intersectionSimpleGraph exampleArborealLeftFinThree exampleDiscreteRightFinTwo` is
disconnected (`{0, 1}` and `{0}` are separated from `{2}` and `{1}`). -/
theorem not_connected_exampleDisconnectedFinThree :
    ¬ (intersectionSimpleGraph
        exampleArborealLeftFinThree exampleDiscreteRightFinTwo).Connected := by
  let f : exampleArborealLeftFinThree.parts ⊕ exampleDiscreteRightFinTwo.parts → Bool
    | Sum.inl B => decide ((0 : Fin 3) ∈ B.1)
    | Sum.inr C => decide ((0 : Fin 2) ∈ C.1)
  have hinv : ∀ u v,
      (intersectionSimpleGraph exampleArborealLeftFinThree exampleDiscreteRightFinTwo).Adj u v →
        f u = f v := by
    intro u v ⟨i, h⟩; fin_cases i <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hreach : ∀ u v,
      (intersectionSimpleGraph exampleArborealLeftFinThree exampleDiscreteRightFinTwo).Reachable
        u v → f u = f v := by
    intro u v ⟨p⟩; induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hinv _ _ hadj).trans ih
  intro hconn
  have heq := hreach (Sum.inl ⟨{0, 1}, by decide⟩) (Sum.inl ⟨{2}, by decide⟩) (hconn _ _)
  revert heq; decide

/-- At `w = 0`, `(exampleArborealLeftFinThree, exampleDiscreteRightFinTwo)` admits non-unique
solutions in `P.sliceZero ∩ Q.linearSpace`. -/
theorem not_subsingleton_zero_exampleDisconnectedFinThree :
    ¬ Set.Subsingleton {x : Fin 2 → ℝ | x ∈ exampleArborealLeftFinThree.sliceZero ∧
      (0 : Fin 2 → ℝ) - x ∈ exampleDiscreteRightFinTwo.linearSpace} :=
  not_subsingleton_sliceZero_inter_zero_of_not_connected
    exampleArborealLeftFinThree exampleDiscreteRightFinTwo
    not_connected_exampleDisconnectedFinThree

end ConcreteExamplesFinThree

end Finpartition
