module

public import PaperLib.Combinatorics.FlowPolytope.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Fintype.Sum

/-!
# Postnikov Reduction Trees and the Morales–Shi Flow Bijection

Formalizes the single-step reduction of an ordered directed multigraph (replacing a path
`i → j → k` by `(i → j, i → k)` in the left child and `(i → k, j → k)` in the right child),
Morales–Shi's bijection on indegree exit flows, complete reduction trees, and Postnikov's
monomial reduction rule `x_{ij} x_{jk} ↦ x_{ij} x_{ik} + x_{ik} x_{jk}` on exponent vectors
`OrderedEdge m →₀ ℕ`.

## Main declarations

- **Graph reduction children**: `OrderedDigraph.leftChild`, `OrderedDigraph.rightChild`,
  `OrderedDigraph.edgeLengthSum_lt_leftChild`, `OrderedDigraph.edgeLengthSum_lt_rightChild`,
  `OrderedDigraph.indeg_leftChild`, `OrderedDigraph.indeg_rightChild`.
- **Morales–Shi bijection**: `reductionEquiv`, `indegExitFlowCard_eq_add_children`.
- **Complete graph reduction trees**: `ReductionTree`, `ReductionTree.leafCount`,
  `nonempty_reductionTree`, `ReductionTree.leafCount_eq_indegExitFlowCard`,
  `ReductionTree.leafCount_eq_of_eq`.
- **Postnikov monomial reduction**: `shortcutEdge`, `IsTerminalMonomial`, `leftReduceMonomial`,
  `rightReduceMonomial`, `MonomialReductionTree`, `MonomialReductionTree.leafCount`,
  `OrderedDigraph.ofMonomial`, `MonomialReductionTree.leafCount_eq_indegExitFlowCard`,
  `nonempty_monomialReductionTree`, `reductionLeafCount`, `reductionLeafCount_eq_leafCount`,
  `completeMonomial`, `monomial_completeMonomial_eq_prod_X`,
  `reductionLeafCount_completeMonomial`.
-/

@[expose] public section

namespace FlowPolytope

open Finset

/-! ### Graph reduction children -/

namespace OrderedDigraph

/-- Given `e₁ : i → j` and `e₂ : j → k` in `G`, the two edges are distinct since `src < dst`. -/
theorem ne_of_dst_eq_src {m : ℕ} {E : Type*} (G : OrderedDigraph m E) {e₁ e₂ : E}
    (h : G.dst e₁ = G.src e₂) :
    e₁ ≠ e₂ := by
  intro hEq
  subst hEq
  exact ne_of_gt (G.src_lt_dst e₁) h

section Children

variable {m : ℕ} {E : Type*} [DecidableEq E]

/-- Left reduction child `G_L`: replaces edge `e₂` (`j → k`) with `i → k`, keeping `e₁` (`i → j`)
and all other edges unchanged. -/
def leftChild (G : OrderedDigraph m E) (e₁ e₂ : E) (h : G.dst e₁ = G.src e₂) :
    OrderedDigraph m E where
  src e := if e = e₂ then G.src e₁ else G.src e
  dst := G.dst
  src_lt_dst e := by
    by_cases he : e = e₂
    · subst he
      simpa using lt_trans (G.src_lt_dst e₁) (h ▸ G.src_lt_dst e)
    · simpa [he] using G.src_lt_dst e

/-- Right reduction child `G_R`: replaces edge `e₁` (`i → j`) with `i → k`, keeping `e₂` (`j → k`)
and all other edges unchanged. -/
def rightChild (G : OrderedDigraph m E) (e₁ e₂ : E) (h : G.dst e₁ = G.src e₂) :
    OrderedDigraph m E where
  src := G.src
  dst e := if e = e₁ then G.dst e₂ else G.dst e
  src_lt_dst e := by
    by_cases he : e = e₁
    · subst he
      simpa using lt_trans (G.src_lt_dst e) (h ▸ G.src_lt_dst e₂)
    · simpa [he] using G.src_lt_dst e

@[simp, grind =]
theorem leftChild_src (G : OrderedDigraph m E) (e₁ e₂ : E) (h : G.dst e₁ = G.src e₂) (e : E) :
    (G.leftChild e₁ e₂ h).src e = if e = e₂ then G.src e₁ else G.src e := rfl

@[simp, grind =]
theorem leftChild_dst (G : OrderedDigraph m E) (e₁ e₂ : E) (h : G.dst e₁ = G.src e₂) (e : E) :
    (G.leftChild e₁ e₂ h).dst e = G.dst e := rfl

@[simp, grind =]
theorem rightChild_src (G : OrderedDigraph m E) (e₁ e₂ : E) (h : G.dst e₁ = G.src e₂) (e : E) :
    (G.rightChild e₁ e₂ h).src e = G.src e := rfl

@[simp, grind =]
theorem rightChild_dst (G : OrderedDigraph m E) (e₁ e₂ : E) (h : G.dst e₁ = G.src e₂) (e : E) :
    (G.rightChild e₁ e₂ h).dst e = if e = e₁ then G.dst e₂ else G.dst e := rfl

/-- The sum of edge lengths strictly increases in `leftChild`. -/
theorem edgeLengthSum_lt_leftChild [Fintype E] (G : OrderedDigraph m E)
    (e₁ e₂ : E) (h : G.dst e₁ = G.src e₂) :
    G.edgeLengthSum < (G.leftChild e₁ e₂ h).edgeLengthSum := by
  simp only [edgeLengthSum_def]
  refine Finset.sum_lt_sum ?_ ⟨e₂, Finset.mem_univ _, ?_⟩
  · intro e _
    by_cases he : e = e₂
    · subst he
      have h1 : (G.src e₁ : ℕ) < (G.src e : ℕ) := h ▸ G.src_lt_dst e₁
      have h2 : (G.src e : ℕ) < (G.dst e : ℕ) := G.src_lt_dst e
      simp only [leftChild_dst, leftChild_src, ↓reduceIte]
      omega
    · simp [he]
  · have h1 : (G.src e₁ : ℕ) < (G.src e₂ : ℕ) := h ▸ G.src_lt_dst e₁
    have h2 : (G.src e₂ : ℕ) < (G.dst e₂ : ℕ) := G.src_lt_dst e₂
    simp only [leftChild_dst, leftChild_src, ↓reduceIte]
    omega

/-- The sum of edge lengths strictly increases in `rightChild`. -/
theorem edgeLengthSum_lt_rightChild [Fintype E] (G : OrderedDigraph m E)
    (e₁ e₂ : E) (h : G.dst e₁ = G.src e₂) :
    G.edgeLengthSum < (G.rightChild e₁ e₂ h).edgeLengthSum := by
  simp only [edgeLengthSum_def]
  refine Finset.sum_lt_sum ?_ ⟨e₁, Finset.mem_univ _, ?_⟩
  · intro e _
    by_cases he : e = e₁
    · subst he
      have h1 : (G.src e : ℕ) < (G.dst e : ℕ) := G.src_lt_dst e
      have h2 : (G.dst e : ℕ) < (G.dst e₂ : ℕ) := h ▸ G.src_lt_dst e₂
      simp only [rightChild_dst, rightChild_src, ↓reduceIte]
      omega
    · simp [he]
  · have h1 : (G.src e₁ : ℕ) < (G.dst e₁ : ℕ) := G.src_lt_dst e₁
    have h2 : (G.dst e₁ : ℕ) < (G.dst e₂ : ℕ) := h ▸ G.src_lt_dst e₂
    simp only [rightChild_dst, rightChild_src, ↓reduceIte]
    omega

/-- Vertex indegrees are unchanged in `leftChild`. -/
@[simp, grind =]
theorem indeg_leftChild [Fintype E] (G : OrderedDigraph m E)
    (e₁ e₂ : E) (h : G.dst e₁ = G.src e₂) (v : Fin m) :
    (G.leftChild e₁ e₂ h).indeg v = G.indeg v := rfl

private theorem card_filter_eq_add_single [Fintype E] (p : E → Fin m) (e₁ : E) (v : Fin m) :
    (Finset.univ.filter fun e ↦ p e = v).card =
      ((Finset.univ.erase e₁).filter fun e ↦ p e = v).card + (if v = p e₁ then 1 else 0) := by
  have huniv : Finset.univ = insert e₁ (Finset.univ.erase e₁) := by
    ext e
    by_cases he : e = e₁ <;> simp [he]
  conv_lhs => rw [huniv, Finset.filter_insert]
  by_cases hv : p e₁ = v
  · have hnot : e₁ ∉ (Finset.univ.erase e₁).filter fun e ↦ p e = v := by simp
    simp only [hv, ↓reduceIte, Finset.card_insert_of_notMem hnot]
  · have hv' : v ≠ p e₁ := Ne.symm hv
    simp [hv, hv']

/-- Vertex indegrees in `rightChild`: `G.dst e₁` loses `1` and `G.dst e₂` gains `1`. -/
theorem indeg_rightChild [Fintype E] (G : OrderedDigraph m E)
    (e₁ e₂ : E) (h : G.dst e₁ = G.src e₂) (v : Fin m) :
    (G.rightChild e₁ e₂ h).indeg v + (if v = G.dst e₁ then 1 else 0) =
      G.indeg v + (if v = G.dst e₂ then 1 else 0) := by
  simp only [indeg_def]
  rw [card_filter_eq_add_single (G.rightChild e₁ e₂ h).dst e₁ v,
    card_filter_eq_add_single G.dst e₁ v]
  have hset :
      ((Finset.univ.erase e₁).filter fun e ↦ (G.rightChild e₁ e₂ h).dst e = v) =
        ((Finset.univ.erase e₁).filter fun e ↦ G.dst e = v) := by
    refine Finset.filter_congr fun e he ↦ ?_
    have hne : e ≠ e₁ := (Finset.mem_erase.1 he).1
    simp [hne]
  rw [hset]
  simp only [rightChild_dst, ↓reduceIte]
  omega

end Children

end OrderedDigraph

/-! ### Morales–Shi single-step flow bijection -/

section MoralesShi

variable {m : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

private theorem sum_filter_eq_add_pair (p : E → Fin m) (f : E → ℕ)
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) (v : Fin m) :
    ∑ e ∈ Finset.univ.filter (fun e ↦ p e = v), f e =
      (∑ e ∈ ((Finset.univ.erase e₁).erase e₂).filter (fun e ↦ p e = v), f e) +
        (if p e₁ = v then f e₁ else 0) + (if p e₂ = v then f e₂ else 0) := by
  have huniv : Finset.univ = insert e₂ (insert e₁ ((Finset.univ.erase e₁).erase e₂)) := by
    ext e
    by_cases h2 : e = e₂
    · simp [h2]
    · by_cases h1 : e = e₁
      · simp [h1]
      · simp [h1, h2]
  conv_lhs => rw [huniv, Finset.filter_insert, Finset.filter_insert]
  split_ifs with h2 h1 h1
  · rw [Finset.sum_insert, Finset.sum_insert]
    · omega
    · simp
    · simp [Ne.symm hne]
  · rw [Finset.sum_insert]
    · omega
    · simp [Ne.symm hne]
  · rw [Finset.sum_insert]
    · omega
    · simp
  · omega

private theorem sum_rest_congr {p₁ p₂ : E → Fin m} {f₁ f₂ : E → ℕ} {e₁ e₂ : E} (v : Fin m)
    (hp : ∀ e, e ≠ e₁ → e ≠ e₂ → p₁ e = p₂ e)
    (hf : ∀ e, e ≠ e₁ → e ≠ e₂ → f₁ e = f₂ e) :
    ∑ e ∈ ((Finset.univ.erase e₁).erase e₂).filter (fun e ↦ p₁ e = v), f₁ e =
      ∑ e ∈ ((Finset.univ.erase e₁).erase e₂).filter (fun e ↦ p₂ e = v), f₂ e := by
  have hset :
      ((Finset.univ.erase e₁).erase e₂).filter (fun e ↦ p₁ e = v) =
        ((Finset.univ.erase e₁).erase e₂).filter (fun e ↦ p₂ e = v) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor <;> rintro ⟨⟨he2, he1⟩, hpe⟩ <;> refine ⟨⟨he2, he1⟩, ?_⟩
    · rwa [← hp e he1 he2]
    · rwa [hp e he1 he2]
  rw [hset]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hmem := (Finset.mem_filter.1 he).1
  have he2 : e ≠ e₂ := (Finset.mem_erase.1 hmem).1
  have he1 : e ≠ e₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hmem).2).1
  exact hf e he1 he2

private theorem balance_leftChild_iff (G : OrderedDigraph m E) (e₁ e₂ : E)
    (h : G.dst e₁ = G.src e₂) (f f' : E → ℕ) (b : Fin m → ℕ)
    (hrest : ∀ e, e ≠ e₁ → e ≠ e₂ → f' e = f e)
    (hsum : f' e₁ + f' e₂ = f e₁) (he₂ : f' e₂ = f e₂) :
    IsExitFlow (G.leftChild e₁ e₂ h) (G.leftChild e₁ e₂ h).indeg f' b ↔
      IsExitFlow G G.indeg f b := by
  have hne : e₁ ≠ e₂ := G.ne_of_dst_eq_src h
  refine forall_congr' fun v ↦ ?_
  rw [OrderedDigraph.indeg_leftChild,
    sum_filter_eq_add_pair (G.leftChild e₁ e₂ h).src f' hne v,
    sum_filter_eq_add_pair (G.leftChild e₁ e₂ h).dst f' hne v,
    sum_filter_eq_add_pair G.src f hne v,
    sum_filter_eq_add_pair G.dst f hne v]
  rw [sum_rest_congr (p₁ := (G.leftChild e₁ e₂ h).src) (p₂ := G.src) (f₁ := f') (f₂ := f) v
      (fun e _ he2 ↦ by simp [he2]) hrest,
    sum_rest_congr (p₁ := (G.leftChild e₁ e₂ h).dst) (p₂ := G.dst) (f₁ := f') (f₂ := f) v
      (fun _ _ _ ↦ rfl) hrest]
  simp only [OrderedDigraph.leftChild_src, OrderedDigraph.leftChild_dst, ↓reduceIte, hne]
  have h1 : (G.dst e₁ = v) ↔ (G.src e₂ = v) := by rw [h]
  by_cases hv1 : G.src e₁ = v <;> by_cases hv2 : G.src e₂ = v <;>
    by_cases hv3 : G.dst e₂ = v <;>
    simp only [hv1, hv2, hv3, h1, ↓reduceIte] <;> omega

private theorem balance_rightChild_iff (G : OrderedDigraph m E) (e₁ e₂ : E)
    (h : G.dst e₁ = G.src e₂) (f f' : E → ℕ) (b : Fin m → ℕ)
    (hrest : ∀ e, e ≠ e₁ → e ≠ e₂ → f' e = f e)
    (he₁ : f' e₁ = f e₁) (hsum : f' e₁ + f' e₂ + 1 = f e₂) :
    IsExitFlow (G.rightChild e₁ e₂ h) (G.rightChild e₁ e₂ h).indeg f' b ↔
      IsExitFlow G G.indeg f b := by
  have hne : e₁ ≠ e₂ := G.ne_of_dst_eq_src h
  refine forall_congr' fun v ↦ ?_
  have hind := G.indeg_rightChild e₁ e₂ h v
  rw [sum_filter_eq_add_pair (G.rightChild e₁ e₂ h).src f' hne v,
    sum_filter_eq_add_pair (G.rightChild e₁ e₂ h).dst f' hne v,
    sum_filter_eq_add_pair G.src f hne v,
    sum_filter_eq_add_pair G.dst f hne v]
  rw [sum_rest_congr (p₁ := (G.rightChild e₁ e₂ h).src) (p₂ := G.src) (f₁ := f') (f₂ := f) v
      (fun _ _ _ ↦ rfl) hrest,
    sum_rest_congr (p₁ := (G.rightChild e₁ e₂ h).dst) (p₂ := G.dst) (f₁ := f') (f₂ := f) v
      (fun e he1 _ ↦ by simp [he1]) hrest]
  simp only [OrderedDigraph.rightChild_src, OrderedDigraph.rightChild_dst,
    ↓reduceIte, Ne.symm hne]
  have h1 : (G.dst e₁ = v) ↔ (G.src e₂ = v) := by rw [h]
  have h1' : (v = G.dst e₁) ↔ (G.src e₂ = v) := by rw [h, eq_comm]
  have h3' : (v = G.dst e₂) ↔ (G.dst e₂ = v) := eq_comm
  by_cases hv1 : G.src e₁ = v <;> by_cases hv2 : G.src e₂ = v <;>
    by_cases hv3 : G.dst e₂ = v <;>
    simp only [hv1, hv2, hv3, h1, h1', h3', ↓reduceIte] at hind ⊢ <;> omega

/-- Morales–Shi single-step bijection decomposing `IndegExitFlow G` into the disjoint union of
`IndegExitFlow (G.leftChild e₁ e₂ h)` (when `F.edge e₂ ≤ F.edge e₁`) and
`IndegExitFlow (G.rightChild e₁ e₂ h)` (when `F.edge e₁ < F.edge e₂`). -/
def reductionEquiv (G : OrderedDigraph m E) (e₁ e₂ : E) (h : G.dst e₁ = G.src e₂) :
    IndegExitFlow G ≃
      IndegExitFlow (G.leftChild e₁ e₂ h) ⊕ IndegExitFlow (G.rightChild e₁ e₂ h) where
  toFun F :=
    if hle : F.edge e₂ ≤ F.edge e₁ then
      Sum.inl
        { edge := fun e ↦ if e = e₁ then F.edge e₁ - F.edge e₂ else F.edge e
          exit := F.exit
          balance := by
            have hne := G.ne_of_dst_eq_src h
            exact (balance_leftChild_iff G e₁ e₂ h F.edge _ F.exit
              (fun e he1 _ ↦ by simp [he1]) (by simp only [↓reduceIte, Ne.symm hne]; omega)
              (by simp [Ne.symm hne])).2 F.balance }
    else
      Sum.inr
        { edge := fun e ↦ if e = e₂ then F.edge e₂ - F.edge e₁ - 1 else F.edge e
          exit := F.exit
          balance := by
            have hne := G.ne_of_dst_eq_src h
            exact (balance_rightChild_iff G e₁ e₂ h F.edge _ F.exit
              (fun e _ he2 ↦ by simp [he2]) (by simp [hne])
              (by simp only [↓reduceIte, hne]; omega)).2 F.balance }
  invFun s :=
    match s with
    | Sum.inl FL =>
      { edge := fun e ↦ if e = e₁ then FL.edge e₁ + FL.edge e₂ else FL.edge e
        exit := FL.exit
        balance := by
          have hne := G.ne_of_dst_eq_src h
          exact (balance_leftChild_iff G e₁ e₂ h _ FL.edge FL.exit
            (fun e he1 _ ↦ by simp [he1]) (by simp) (by simp [Ne.symm hne])).1 FL.balance }
    | Sum.inr FR =>
      { edge := fun e ↦ if e = e₂ then FR.edge e₁ + FR.edge e₂ + 1 else FR.edge e
        exit := FR.exit
        balance := by
          have hne := G.ne_of_dst_eq_src h
          exact (balance_rightChild_iff G e₁ e₂ h _ FR.edge FR.exit
            (fun e _ he2 ↦ by simp [he2]) (by simp [hne]) (by simp)).1 FR.balance }
  left_inv F := by
    have hne : e₁ ≠ e₂ := G.ne_of_dst_eq_src h
    by_cases hle : F.edge e₂ ≤ F.edge e₁
    · simp only [hle, ↓reduceDIte]
      ext e
      · by_cases he : e = e₁
        · subst he
          simp only [↓reduceIte, Ne.symm hne]
          omega
        · simp [he]
      · rfl
    · have hlt : F.edge e₁ < F.edge e₂ := Nat.lt_of_not_ge hle
      simp only [hle, ↓reduceDIte]
      ext e
      · by_cases he : e = e₂
        · subst he
          simp only [↓reduceIte, hne]
          omega
        · simp [he]
      · rfl
  right_inv s := by
    have hne : e₁ ≠ e₂ := G.ne_of_dst_eq_src h
    cases s with
    | inl FL =>
      dsimp only
      have hle :
          (if e₂ = e₁ then FL.edge e₁ + FL.edge e₂ else FL.edge e₂) ≤
            (if e₁ = e₁ then FL.edge e₁ + FL.edge e₂ else FL.edge e₁) := by
        simp [Ne.symm hne]
      rw [dite_eq_left hle]
      congr 1
      ext e
      · by_cases he : e = e₁
        · subst he
          simp [Ne.symm hne]
        · simp [he]
      · rfl
    | inr FR =>
      dsimp only
      have hnot :
          ¬ (if e₂ = e₂ then FR.edge e₁ + FR.edge e₂ + 1 else FR.edge e₂) ≤
            (if e₁ = e₂ then FR.edge e₁ + FR.edge e₂ + 1 else FR.edge e₁) := by
        simp only [↓reduceIte, hne]
        omega
      rw [dite_eq_right hnot]
      congr 1
      ext e
      · by_cases he : e = e₂
        · subst he
          simp only [↓reduceIte, hne]
          omega
        · simp [he]
      · rfl

/-- Single-step additivity of `indegExitFlowCard` under graph reduction. -/
theorem indegExitFlowCard_eq_add_children (G : OrderedDigraph m E)
    (e₁ e₂ : E) (h : G.dst e₁ = G.src e₂) :
    indegExitFlowCard G =
      indegExitFlowCard (G.leftChild e₁ e₂ h) + indegExitFlowCard (G.rightChild e₁ e₂ h) := by
  simp only [indegExitFlowCard_def, exitFlowCard_def]
  rw [Fintype.card_congr (reductionEquiv G e₁ e₂ h), Fintype.card_sum]

end MoralesShi

/-! ### Complete reduction trees on ordered directed multigraphs -/

section GraphReductionTree

/-- A complete reduction tree rooted at an ordered directed multigraph `G`: each internal node
applies one reduction step to a reducible pair `G.dst e₁ = G.src e₂`, and each leaf is a
terminal graph. -/
inductive ReductionTree {m : ℕ} {E : Type*} [DecidableEq E] : OrderedDigraph m E → Type _
  | leaf (G : OrderedDigraph m E) (hG : G.IsTerminal) : ReductionTree G
  | branch (G : OrderedDigraph m E) (e₁ e₂ : E) (h : G.dst e₁ = G.src e₂)
      (left : ReductionTree (G.leftChild e₁ e₂ h))
      (right : ReductionTree (G.rightChild e₁ e₂ h)) : ReductionTree G

namespace ReductionTree

variable {m : ℕ} {E : Type*} [DecidableEq E]

/-- Number of leaves of a complete reduction tree, counted with multiplicity. -/
def leafCount : {G : OrderedDigraph m E} → ReductionTree G → ℕ
  | _, leaf _ _ => 1
  | _, branch _ _ _ _ left right => left.leafCount + right.leafCount

@[simp, grind =]
theorem leafCount_leaf (G : OrderedDigraph m E) (hG : G.IsTerminal) :
    (ReductionTree.leaf G hG).leafCount = 1 := rfl

@[simp, grind =]
theorem leafCount_branch (G : OrderedDigraph m E) (e₁ e₂ : E) (h : G.dst e₁ = G.src e₂)
    (left : ReductionTree (G.leftChild e₁ e₂ h))
    (right : ReductionTree (G.rightChild e₁ e₂ h)) :
    (ReductionTree.branch G e₁ e₂ h left right).leafCount =
      left.leafCount + right.leafCount := rfl

/-- Every complete reduction tree rooted at `G` has `indegExitFlowCard G` leaves. -/
theorem leafCount_eq_indegExitFlowCard [Fintype E] {G : OrderedDigraph m E}
    (T : ReductionTree G) :
    T.leafCount = indegExitFlowCard G := by
  induction T with
  | leaf G hG =>
    exact hG.indegExitFlowCard_eq_one.symm
  | branch G e₁ e₂ h left right ihL ihR =>
    rw [leafCount_branch, ihL, ihR, indegExitFlowCard_eq_add_children G e₁ e₂ h]

/-- Any two complete reduction trees rooted at the same finite ordered directed multigraph have
the same number of leaves. -/
theorem leafCount_eq_of_eq [Finite E] {G : OrderedDigraph m E}
    (T₁ T₂ : ReductionTree G) :
    T₁.leafCount = T₂.leafCount := by
  let _ : Fintype E := Fintype.ofFinite E
  rw [T₁.leafCount_eq_indegExitFlowCard, T₂.leafCount_eq_indegExitFlowCard]

end ReductionTree

/-- Every finite ordered directed multigraph admits a complete reduction tree, because every
reduction strictly increases `edgeLengthSum`, which is bounded above by `(m - 1) * |E|`. -/
theorem nonempty_reductionTree {m : ℕ} {E : Type*} [Finite E] [DecidableEq E]
    (G : OrderedDigraph m E) :
    Nonempty (ReductionTree G) := by
  let _ : Fintype E := Fintype.ofFinite E
  have haux : ∀ n : ℕ, ∀ G : OrderedDigraph m E,
      (m - 1) * Fintype.card E - G.edgeLengthSum = n → Nonempty (ReductionTree G) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro G hn
      by_cases hT : G.IsTerminal
      · exact ⟨ReductionTree.leaf G hT⟩
      · simp only [OrderedDigraph.isTerminal_iff, not_forall, not_ne_iff] at hT
        rcases hT with ⟨e₁, e₂, h⟩
        have hltL := G.edgeLengthSum_lt_leftChild e₁ e₂ h
        have hbdL := (G.leftChild e₁ e₂ h).edgeLengthSum_le
        have hltR := G.edgeLengthSum_lt_rightChild e₁ e₂ h
        have hbdR := (G.rightChild e₁ e₂ h).edgeLengthSum_le
        have ⟨TL⟩ := ih _ (by omega) (G.leftChild e₁ e₂ h) rfl
        have ⟨TR⟩ := ih _ (by omega) (G.rightChild e₁ e₂ h) rfl
        exact ⟨ReductionTree.branch G e₁ e₂ h TL TR⟩
  exact haux ((m - 1) * Fintype.card E - G.edgeLengthSum) G rfl

end GraphReductionTree

/-! ### Postnikov monomial reduction trees -/

section MonomialReduction

variable {m : ℕ}

/-- Combine edges `e₁ : i → j` and `e₂ : j → k` into the shortcut edge `i → k`. -/
def shortcutEdge (e₁ e₂ : OrderedEdge m) (h : e₁.1.2 = e₂.1.1) : OrderedEdge m :=
  ⟨(e₁.1.1, e₂.1.2), lt_trans e₁.2 (h ▸ e₂.2)⟩

@[simp, grind =]
theorem shortcutEdge_fst (e₁ e₂ : OrderedEdge m) (h : e₁.1.2 = e₂.1.1) :
    (shortcutEdge e₁ e₂ h).1.1 = e₁.1.1 := rfl

@[simp, grind =]
theorem shortcutEdge_snd (e₁ e₂ : OrderedEdge m) (h : e₁.1.2 = e₂.1.1) :
    (shortcutEdge e₁ e₂ h).1.2 = e₂.1.2 := rfl

private theorem ne_shortcutEdge_right (e₁ e₂ : OrderedEdge m) (h : e₁.1.2 = e₂.1.1) :
    e₂ ≠ shortcutEdge e₁ e₂ h := by
  intro hEq
  have hs : e₂.1.1 = (shortcutEdge e₁ e₂ h).1.1 :=
    congrArg (fun x : OrderedEdge m ↦ x.1.1) hEq
  rw [shortcutEdge_fst] at hs
  have hlt : e₁.1.1 < e₁.1.2 := e₁.2
  rw [h, hs] at hlt
  exact lt_irrefl _ hlt

private theorem ne_shortcutEdge_left (e₁ e₂ : OrderedEdge m) (h : e₁.1.2 = e₂.1.1) :
    e₁ ≠ shortcutEdge e₁ e₂ h := by
  intro hEq
  have hd : e₁.1.2 = (shortcutEdge e₁ e₂ h).1.2 :=
    congrArg (fun x : OrderedEdge m ↦ x.1.2) hEq
  rw [shortcutEdge_snd] at hd
  have hlt : e₂.1.1 < e₂.1.2 := e₂.2
  rw [← h, hd] at hlt
  exact lt_irrefl _ hlt

/-- A monomial exponent vector `M : OrderedEdge m →₀ ℕ` is terminal if no two edges present in `M`
form a reducible pair `i → j → k`. -/
def IsTerminalMonomial (M : OrderedEdge m →₀ ℕ) : Prop :=
  ∀ e₁ e₂ : OrderedEdge m, M e₁ ≠ 0 → M e₂ ≠ 0 → e₁.1.2 ≠ e₂.1.1

theorem isTerminalMonomial_def (M : OrderedEdge m →₀ ℕ) :
    IsTerminalMonomial M =
      ∀ e₁ e₂ : OrderedEdge m, M e₁ ≠ 0 → M e₂ ≠ 0 → e₁.1.2 ≠ e₂.1.1 := rfl

@[simp, grind =]
theorem isTerminalMonomial_iff (M : OrderedEdge m →₀ ℕ) :
    IsTerminalMonomial M ↔
      ∀ e₁ e₂ : OrderedEdge m, M e₁ ≠ 0 → M e₂ ≠ 0 → e₁.1.2 ≠ e₂.1.1 := Iff.rfl

/-- Left Postnikov monomial reduction `x_{ij} x_{jk} ↦ x_{ij} x_{ik}` on exponent vectors. -/
noncomputable def leftReduceMonomial (M : OrderedEdge m →₀ ℕ) (e₁ e₂ : OrderedEdge m)
    (h : e₁.1.2 = e₂.1.1) : OrderedEdge m →₀ ℕ :=
  M - Finsupp.single e₂ 1 + Finsupp.single (shortcutEdge e₁ e₂ h) 1

/-- Right Postnikov monomial reduction `x_{ij} x_{jk} ↦ x_{ik} x_{jk}` on exponent vectors. -/
noncomputable def rightReduceMonomial (M : OrderedEdge m →₀ ℕ) (e₁ e₂ : OrderedEdge m)
    (h : e₁.1.2 = e₂.1.1) : OrderedEdge m →₀ ℕ :=
  M - Finsupp.single e₁ 1 + Finsupp.single (shortcutEdge e₁ e₂ h) 1

theorem leftReduceMonomial_def (M : OrderedEdge m →₀ ℕ) (e₁ e₂ : OrderedEdge m)
    (h : e₁.1.2 = e₂.1.1) :
    leftReduceMonomial M e₁ e₂ h =
      M - Finsupp.single e₂ 1 + Finsupp.single (shortcutEdge e₁ e₂ h) 1 := rfl

theorem rightReduceMonomial_def (M : OrderedEdge m →₀ ℕ) (e₁ e₂ : OrderedEdge m)
    (h : e₁.1.2 = e₂.1.1) :
    rightReduceMonomial M e₁ e₂ h =
      M - Finsupp.single e₁ 1 + Finsupp.single (shortcutEdge e₁ e₂ h) 1 := rfl

/-- The ordered directed multigraph associated to a monomial exponent vector `M`: each ordered
edge `e` appears with multiplicity `M e`, indexed by `Σ e : OrderedEdge m, Fin (M e)`. -/
def OrderedDigraph.ofMonomial (M : OrderedEdge m →₀ ℕ) :
    OrderedDigraph m (Σ e : OrderedEdge m, Fin (M e)) where
  src p := p.1.1.1
  dst p := p.1.1.2
  src_lt_dst p := p.1.2

@[simp, grind =]
theorem OrderedDigraph.ofMonomial_src (M : OrderedEdge m →₀ ℕ)
    (p : Σ e : OrderedEdge m, Fin (M e)) :
    (OrderedDigraph.ofMonomial M).src p = p.1.1.1 := rfl

@[simp, grind =]
theorem OrderedDigraph.ofMonomial_dst (M : OrderedEdge m →₀ ℕ)
    (p : Σ e : OrderedEdge m, Fin (M e)) :
    (OrderedDigraph.ofMonomial M).dst p = p.1.1.2 := rfl

/-- Terminality of a monomial exponent vector is equivalent to terminality of its associated
ordered directed multigraph. -/
theorem isTerminal_ofMonomial_iff (M : OrderedEdge m →₀ ℕ) :
    (OrderedDigraph.ofMonomial M).IsTerminal ↔ IsTerminalMonomial M := by
  constructor
  · intro hT e₁ e₂ h1 h2
    exact hT ⟨e₁, ⟨0, Nat.pos_of_ne_zero h1⟩⟩ ⟨e₂, ⟨0, Nat.pos_of_ne_zero h2⟩⟩
  · intro hT p₁ p₂
    exact hT p₁.1 p₂.1 (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) p₁.2.isLt))
      (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) p₂.2.isLt))

private noncomputable def sigmaReplaceEdgeEquiv {M M' : OrderedEdge m →₀ ℕ}
    (a b : OrderedEdge m) (hab : a ≠ b) (ha : M a ≠ 0)
    (hMa : M' a = M a - 1) (hMb : M' b = M b + 1)
    (hMother : ∀ e, e ≠ a → e ≠ b → M' e = M e) :
    (Σ e : OrderedEdge m, Fin (M e)) ≃ (Σ e : OrderedEdge m, Fin (M' e)) := by
  classical
  refine
    { toFun := fun ⟨e, k⟩ ↦
        if hpa : e = a then
          if hlast : k.val = M a - 1 then
            ⟨b, ⟨M b, by rw [hMb]; omega⟩⟩
          else
            ⟨a, ⟨k.val, by
              have hp : k.val < M a := by subst hpa; exact k.isLt
              rw [hMa]
              omega⟩⟩
        else if hpb : e = b then
          ⟨b, ⟨k.val, by
            have hp : k.val < M b := by subst hpb; exact k.isLt
            rw [hMb]
            omega⟩⟩
        else
          ⟨e, ⟨k.val, by rw [hMother e hpa hpb]; exact k.isLt⟩⟩
      invFun := fun ⟨e, k⟩ ↦
        if hqb : e = b then
          if hlast : k.val = M b then
            ⟨a, ⟨M a - 1, by omega⟩⟩
          else
            ⟨b, ⟨k.val, by
              have hq : k.val < M' b := by subst hqb; exact k.isLt
              rw [hMb] at hq
              omega⟩⟩
        else if hqa : e = a then
          ⟨a, ⟨k.val, by
            have hq : k.val < M' a := by subst hqa; exact k.isLt
            rw [hMa] at hq
            omega⟩⟩
        else
          ⟨e, ⟨k.val, by
            have hq : k.val < M' e := k.isLt
            have heq := hMother e hqa hqb
            omega⟩⟩
      left_inv := fun ⟨e, k⟩ ↦ by
        dsimp only
        by_cases hpa : e = a
        · subst hpa
          by_cases hlast : k.val = M e - 1
          · rw [dite_eq_left (rfl : e = e), dite_eq_left hlast]
            simp only [↓reduceDIte]
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hlast.symm))
          · rw [dite_eq_left (rfl : e = e), dite_eq_right hlast]
            simp only [hab, ↓reduceDIte]
        · by_cases hpb : e = b
          · subst hpb
            have hk : k.val ≠ M e := ne_of_lt k.isLt
            rw [dite_eq_right hpa, dite_eq_left (rfl : e = e)]
            simp only [↓reduceDIte, hk]
          · rw [dite_eq_right hpa, dite_eq_right hpb]
            simp only [hpb, hpa, ↓reduceDIte]
      right_inv := fun ⟨e, k⟩ ↦ by
        dsimp only
        by_cases hqb : e = b
        · subst hqb
          by_cases hlast : k.val = M e
          · rw [dite_eq_left (rfl : e = e), dite_eq_left hlast]
            simp only [↓reduceDIte]
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hlast.symm))
          · rw [dite_eq_left (rfl : e = e), dite_eq_right hlast]
            simp only [Ne.symm hab, ↓reduceDIte]
        · by_cases hqa : e = a
          · subst hqa
            have hk : k.val ≠ M e - 1 := by
              have hlt : k.val < M' e := k.isLt
              omega
            rw [dite_eq_right hqb, dite_eq_left (rfl : e = e)]
            simp only [↓reduceDIte, hk]
          · rw [dite_eq_right hqb, dite_eq_right hqa]
            simp only [hqa, hqb, ↓reduceDIte] }

private theorem sigmaReplaceEdgeEquiv_fst {M M' : OrderedEdge m →₀ ℕ}
    (a b : OrderedEdge m) (hab : a ≠ b) (ha : M a ≠ 0)
    (hMa : M' a = M a - 1) (hMb : M' b = M b + 1)
    (hMother : ∀ e, e ≠ a → e ≠ b → M' e = M e)
    (p : Σ e : OrderedEdge m, Fin (M e)) :
    (sigmaReplaceEdgeEquiv a b hab ha hMa hMb hMother p).1 =
      if p = ⟨a, ⟨M a - 1, Nat.sub_lt (Nat.pos_of_ne_zero ha) Nat.one_pos⟩⟩ then b else p.1 := by
  classical
  rcases p with ⟨e, k⟩
  dsimp only [sigmaReplaceEdgeEquiv, Equiv.coe_fn_mk]
  by_cases hpa : e = a
  · subst hpa
    by_cases hlast : k.val = M e - 1
    · have hpeq :
          (⟨e, k⟩ : Σ x : OrderedEdge m, Fin (M x)) =
            ⟨e, ⟨M e - 1, Nat.sub_lt (Nat.pos_of_ne_zero ha) Nat.one_pos⟩⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext hlast))
      simp [hlast, hpeq]
    · have hpne :
          (⟨e, k⟩ : Σ x : OrderedEdge m, Fin (M x)) ≠
            ⟨e, ⟨M e - 1, Nat.sub_lt (Nat.pos_of_ne_zero ha) Nat.one_pos⟩⟩ := by
        intro hEq
        have hk : k.val = M e - 1 := by
          have := Sigma.mk.inj hEq
          exact congrArg Fin.val (eq_of_heq this.2)
        exact hlast hk
      simp [hlast, hpne]
  · have hpne :
        (⟨e, k⟩ : Σ x : OrderedEdge m, Fin (M x)) ≠
          ⟨a, ⟨M a - 1, Nat.sub_lt (Nat.pos_of_ne_zero ha) Nat.one_pos⟩⟩ := by
      intro hEq
      exact hpa (congrArg Sigma.fst hEq)
    rw [dite_eq_right hpa, ite_eq_right hpne]
    split_ifs with hpb
    · exact hpb.symm
    · rfl

private noncomputable def leftReduceEquiv (M : OrderedEdge m →₀ ℕ)
    (e₁ e₂ : OrderedEdge m) (h2 : M e₂ ≠ 0) (h : e₁.1.2 = e₂.1.1) :
    (Σ e : OrderedEdge m, Fin (M e)) ≃
      (Σ e : OrderedEdge m, Fin ((leftReduceMonomial M e₁ e₂ h) e)) :=
  sigmaReplaceEdgeEquiv e₂ (shortcutEdge e₁ e₂ h) (ne_shortcutEdge_right e₁ e₂ h) h2
    (by simp [leftReduceMonomial_def, ne_shortcutEdge_right e₁ e₂ h])
    (by simp [leftReduceMonomial_def, (ne_shortcutEdge_right e₁ e₂ h).symm])
    (fun e he1 he2 ↦ by simp [leftReduceMonomial_def, Ne.symm he1, Ne.symm he2])

private noncomputable def rightReduceEquiv (M : OrderedEdge m →₀ ℕ)
    (e₁ e₂ : OrderedEdge m) (h1 : M e₁ ≠ 0) (h : e₁.1.2 = e₂.1.1) :
    (Σ e : OrderedEdge m, Fin (M e)) ≃
      (Σ e : OrderedEdge m, Fin ((rightReduceMonomial M e₁ e₂ h) e)) :=
  sigmaReplaceEdgeEquiv e₁ (shortcutEdge e₁ e₂ h) (ne_shortcutEdge_left e₁ e₂ h) h1
    (by simp [rightReduceMonomial_def, ne_shortcutEdge_left e₁ e₂ h])
    (by simp [rightReduceMonomial_def, (ne_shortcutEdge_left e₁ e₂ h).symm])
    (fun e he1 he2 ↦ by simp [rightReduceMonomial_def, Ne.symm he1, Ne.symm he2])

private theorem leftChild_ofMonomial_endpoints (M : OrderedEdge m →₀ ℕ)
    (e₁ e₂ : OrderedEdge m) (h1 : M e₁ ≠ 0) (h2 : M e₂ ≠ 0) (h : e₁.1.2 = e₂.1.1) :
    (∀ p, (OrderedDigraph.ofMonomial (leftReduceMonomial M e₁ e₂ h)).src
        (leftReduceEquiv M e₁ e₂ h2 h p) =
      ((OrderedDigraph.ofMonomial M).leftChild
        ⟨e₁, ⟨M e₁ - 1, Nat.sub_lt (Nat.pos_of_ne_zero h1) Nat.one_pos⟩⟩
        ⟨e₂, ⟨M e₂ - 1, Nat.sub_lt (Nat.pos_of_ne_zero h2) Nat.one_pos⟩⟩ h).src p) ∧
    (∀ p, (OrderedDigraph.ofMonomial (leftReduceMonomial M e₁ e₂ h)).dst
        (leftReduceEquiv M e₁ e₂ h2 h p) =
      ((OrderedDigraph.ofMonomial M).leftChild
        ⟨e₁, ⟨M e₁ - 1, Nat.sub_lt (Nat.pos_of_ne_zero h1) Nat.one_pos⟩⟩
        ⟨e₂, ⟨M e₂ - 1, Nat.sub_lt (Nat.pos_of_ne_zero h2) Nat.one_pos⟩⟩ h).dst p) := by
  refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩ <;>
    dsimp only [OrderedDigraph.leftChild, OrderedDigraph.ofMonomial, leftReduceEquiv] <;>
    rw [sigmaReplaceEdgeEquiv_fst]
  · split_ifs <;> rfl
  · split_ifs with hp
    · rw [hp]; rfl
    · rfl

private theorem rightChild_ofMonomial_endpoints (M : OrderedEdge m →₀ ℕ)
    (e₁ e₂ : OrderedEdge m) (h1 : M e₁ ≠ 0) (h2 : M e₂ ≠ 0) (h : e₁.1.2 = e₂.1.1) :
    (∀ p, (OrderedDigraph.ofMonomial (rightReduceMonomial M e₁ e₂ h)).src
        (rightReduceEquiv M e₁ e₂ h1 h p) =
      ((OrderedDigraph.ofMonomial M).rightChild
        ⟨e₁, ⟨M e₁ - 1, Nat.sub_lt (Nat.pos_of_ne_zero h1) Nat.one_pos⟩⟩
        ⟨e₂, ⟨M e₂ - 1, Nat.sub_lt (Nat.pos_of_ne_zero h2) Nat.one_pos⟩⟩ h).src p) ∧
    (∀ p, (OrderedDigraph.ofMonomial (rightReduceMonomial M e₁ e₂ h)).dst
        (rightReduceEquiv M e₁ e₂ h1 h p) =
      ((OrderedDigraph.ofMonomial M).rightChild
        ⟨e₁, ⟨M e₁ - 1, Nat.sub_lt (Nat.pos_of_ne_zero h1) Nat.one_pos⟩⟩
        ⟨e₂, ⟨M e₂ - 1, Nat.sub_lt (Nat.pos_of_ne_zero h2) Nat.one_pos⟩⟩ h).dst p) := by
  refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩ <;>
    dsimp only [OrderedDigraph.rightChild, OrderedDigraph.ofMonomial, rightReduceEquiv] <;>
    rw [sigmaReplaceEdgeEquiv_fst]
  · split_ifs with hp
    · rw [hp]; rfl
    · rfl
  · split_ifs <;> rfl

/-- Single-step additivity of `indegExitFlowCard` under Postnikov monomial reduction. -/
theorem indegExitFlowCard_ofMonomial_eq_add (M : OrderedEdge m →₀ ℕ)
    (e₁ e₂ : OrderedEdge m) (h1 : M e₁ ≠ 0) (h2 : M e₂ ≠ 0) (h : e₁.1.2 = e₂.1.1) :
    indegExitFlowCard (OrderedDigraph.ofMonomial M) =
      indegExitFlowCard (OrderedDigraph.ofMonomial (leftReduceMonomial M e₁ e₂ h)) +
        indegExitFlowCard (OrderedDigraph.ofMonomial (rightReduceMonomial M e₁ e₂ h)) := by
  let p₁ : Σ e : OrderedEdge m, Fin (M e) :=
    ⟨e₁, ⟨M e₁ - 1, Nat.sub_lt (Nat.pos_of_ne_zero h1) Nat.one_pos⟩⟩
  let p₂ : Σ e : OrderedEdge m, Fin (M e) :=
    ⟨e₂, ⟨M e₂ - 1, Nat.sub_lt (Nat.pos_of_ne_zero h2) Nat.one_pos⟩⟩
  have hstep := indegExitFlowCard_eq_add_children (OrderedDigraph.ofMonomial M) p₁ p₂ h
  have ⟨hLs, hLd⟩ := leftChild_ofMonomial_endpoints M e₁ e₂ h1 h2 h
  have ⟨hRs, hRd⟩ := rightChild_ofMonomial_endpoints M e₁ e₂ h1 h2 h
  have hL :
      indegExitFlowCard ((OrderedDigraph.ofMonomial M).leftChild p₁ p₂ h) =
        indegExitFlowCard (OrderedDigraph.ofMonomial (leftReduceMonomial M e₁ e₂ h)) :=
    indegExitFlowCard_eq_of_edgeEquiv (leftReduceEquiv M e₁ e₂ h2 h) hLs hLd
  have hR :
      indegExitFlowCard ((OrderedDigraph.ofMonomial M).rightChild p₁ p₂ h) =
        indegExitFlowCard (OrderedDigraph.ofMonomial (rightReduceMonomial M e₁ e₂ h)) :=
    indegExitFlowCard_eq_of_edgeEquiv (rightReduceEquiv M e₁ e₂ h1 h) hRs hRd
  rw [hstep, hL, hR]

/-- A complete Postnikov reduction tree rooted at a monomial exponent vector
`M : OrderedEdge m →₀ ℕ`. -/
inductive MonomialReductionTree {m : ℕ} : (OrderedEdge m →₀ ℕ) → Type
  | leaf (M : OrderedEdge m →₀ ℕ) (hM : IsTerminalMonomial M) : MonomialReductionTree M
  | branch (M : OrderedEdge m →₀ ℕ) (e₁ e₂ : OrderedEdge m)
      (h1 : M e₁ ≠ 0) (h2 : M e₂ ≠ 0) (h : e₁.1.2 = e₂.1.1)
      (left : MonomialReductionTree (leftReduceMonomial M e₁ e₂ h))
      (right : MonomialReductionTree (rightReduceMonomial M e₁ e₂ h)) :
      MonomialReductionTree M

namespace MonomialReductionTree

/-- Number of leaves of a complete monomial reduction tree, counted with multiplicity. -/
noncomputable def leafCount : {M : OrderedEdge m →₀ ℕ} → MonomialReductionTree M → ℕ
  | _, leaf _ _ => 1
  | _, branch _ _ _ _ _ _ left right => left.leafCount + right.leafCount

@[simp, grind =]
theorem leafCount_leaf (M : OrderedEdge m →₀ ℕ) (hM : IsTerminalMonomial M) :
    (MonomialReductionTree.leaf M hM).leafCount = 1 := rfl

@[simp, grind =]
theorem leafCount_branch (M : OrderedEdge m →₀ ℕ) (e₁ e₂ : OrderedEdge m)
    (h1 : M e₁ ≠ 0) (h2 : M e₂ ≠ 0) (h : e₁.1.2 = e₂.1.1)
    (left : MonomialReductionTree (leftReduceMonomial M e₁ e₂ h))
    (right : MonomialReductionTree (rightReduceMonomial M e₁ e₂ h)) :
    (MonomialReductionTree.branch M e₁ e₂ h1 h2 h left right).leafCount =
      left.leafCount + right.leafCount := rfl

/-- Every complete monomial reduction tree rooted at `M` has
`indegExitFlowCard (OrderedDigraph.ofMonomial M)` leaves. -/
theorem leafCount_eq_indegExitFlowCard {M : OrderedEdge m →₀ ℕ}
    (T : MonomialReductionTree M) :
    T.leafCount = indegExitFlowCard (OrderedDigraph.ofMonomial M) := by
  induction T with
  | leaf M hM =>
    exact ((isTerminal_ofMonomial_iff M).2 hM).indegExitFlowCard_eq_one.symm
  | branch M e₁ e₂ h1 h2 h left right ihL ihR =>
    rw [leafCount_branch, ihL, ihR, indegExitFlowCard_ofMonomial_eq_add M e₁ e₂ h1 h2 h]

end MonomialReductionTree

/-- Every monomial exponent vector `M : OrderedEdge m →₀ ℕ` admits a complete Postnikov reduction
tree. -/
theorem nonempty_monomialReductionTree (M : OrderedEdge m →₀ ℕ) :
    Nonempty (MonomialReductionTree M) := by
  let measure (M : OrderedEdge m →₀ ℕ) : ℕ :=
    (m - 1) * Fintype.card (Σ e : OrderedEdge m, Fin (M e)) -
      (OrderedDigraph.ofMonomial M).edgeLengthSum
  have haux : ∀ n : ℕ, ∀ M : OrderedEdge m →₀ ℕ, measure M = n →
      Nonempty (MonomialReductionTree M) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro M hn
      by_cases hT : IsTerminalMonomial M
      · exact ⟨MonomialReductionTree.leaf M hT⟩
      · simp only [isTerminalMonomial_iff, not_forall, not_ne_iff] at hT
        rcases hT with ⟨e₁, e₂, h1, h2, h⟩
        let p₁ : Σ e : OrderedEdge m, Fin (M e) :=
          ⟨e₁, ⟨M e₁ - 1, Nat.sub_lt (Nat.pos_of_ne_zero h1) Nat.one_pos⟩⟩
        let p₂ : Σ e : OrderedEdge m, Fin (M e) :=
          ⟨e₂, ⟨M e₂ - 1, Nat.sub_lt (Nat.pos_of_ne_zero h2) Nat.one_pos⟩⟩
        have ⟨hLs, hLd⟩ := leftChild_ofMonomial_endpoints M e₁ e₂ h1 h2 h
        have ⟨hRs, hRd⟩ := rightChild_ofMonomial_endpoints M e₁ e₂ h1 h2 h
        have hltL : (OrderedDigraph.ofMonomial M).edgeLengthSum <
            (OrderedDigraph.ofMonomial (leftReduceMonomial M e₁ e₂ h)).edgeLengthSum := by
          have hEq : ((OrderedDigraph.ofMonomial M).leftChild p₁ p₂ h).edgeLengthSum =
              (OrderedDigraph.ofMonomial (leftReduceMonomial M e₁ e₂ h)).edgeLengthSum :=
            OrderedDigraph.edgeLengthSum_eq_of_edgeEquiv (leftReduceEquiv M e₁ e₂ h2 h) hLs hLd
          rw [← hEq]; exact (OrderedDigraph.ofMonomial M).edgeLengthSum_lt_leftChild p₁ p₂ h
        have hltR : (OrderedDigraph.ofMonomial M).edgeLengthSum <
            (OrderedDigraph.ofMonomial (rightReduceMonomial M e₁ e₂ h)).edgeLengthSum := by
          have hEq : ((OrderedDigraph.ofMonomial M).rightChild p₁ p₂ h).edgeLengthSum =
              (OrderedDigraph.ofMonomial (rightReduceMonomial M e₁ e₂ h)).edgeLengthSum :=
            OrderedDigraph.edgeLengthSum_eq_of_edgeEquiv (rightReduceEquiv M e₁ e₂ h1 h) hRs hRd
          rw [← hEq]; exact (OrderedDigraph.ofMonomial M).edgeLengthSum_lt_rightChild p₁ p₂ h
        have hbdL := (OrderedDigraph.ofMonomial (leftReduceMonomial M e₁ e₂ h)).edgeLengthSum_le
        have hbdR := (OrderedDigraph.ofMonomial (rightReduceMonomial M e₁ e₂ h)).edgeLengthSum_le
        have hcardL :
            Fintype.card (Σ e : OrderedEdge m, Fin ((leftReduceMonomial M e₁ e₂ h) e)) =
              Fintype.card (Σ e : OrderedEdge m, Fin (M e)) :=
          (Fintype.card_congr (leftReduceEquiv M e₁ e₂ h2 h)).symm
        have hcardR :
            Fintype.card (Σ e : OrderedEdge m, Fin ((rightReduceMonomial M e₁ e₂ h) e)) =
              Fintype.card (Σ e : OrderedEdge m, Fin (M e)) :=
          (Fintype.card_congr (rightReduceEquiv M e₁ e₂ h1 h)).symm
        have hmeasL : measure (leftReduceMonomial M e₁ e₂ h) < n := by
          dsimp only [measure] at hn ⊢; rw [hcardL] at hbdL ⊢; omega
        have hmeasR : measure (rightReduceMonomial M e₁ e₂ h) < n := by
          dsimp only [measure] at hn ⊢; rw [hcardR] at hbdR ⊢; omega
        have ⟨TL⟩ := ih _ hmeasL (leftReduceMonomial M e₁ e₂ h) rfl
        have ⟨TR⟩ := ih _ hmeasR (rightReduceMonomial M e₁ e₂ h) rfl
        exact ⟨MonomialReductionTree.branch M e₁ e₂ h1 h2 h TL TR⟩
  exact haux (measure M) M rfl

/-- Postnikov's reduction leaf count `N(M)` of a monomial exponent vector `M : OrderedEdge m →₀ ℕ`:
the number of leaves in any complete reduction tree rooted at `M`. -/
noncomputable def reductionLeafCount (M : OrderedEdge m →₀ ℕ) : ℕ :=
  (nonempty_monomialReductionTree M).some.leafCount

theorem reductionLeafCount_def (M : OrderedEdge m →₀ ℕ) :
    reductionLeafCount M = (nonempty_monomialReductionTree M).some.leafCount := rfl

/-- `reductionLeafCount M` equals the number of indegree exit flows on
`OrderedDigraph.ofMonomial M`. -/
theorem reductionLeafCount_eq_indegExitFlowCard (M : OrderedEdge m →₀ ℕ) :
    reductionLeafCount M = indegExitFlowCard (OrderedDigraph.ofMonomial M) :=
  (nonempty_monomialReductionTree M).some.leafCount_eq_indegExitFlowCard

/-- Every complete reduction tree rooted at `M` has `reductionLeafCount M` leaves. -/
theorem reductionLeafCount_eq_leafCount {M : OrderedEdge m →₀ ℕ} (T : MonomialReductionTree M) :
    reductionLeafCount M = T.leafCount := by
  rw [reductionLeafCount_eq_indegExitFlowCard, T.leafCount_eq_indegExitFlowCard]

/-- Exponent vector of the complete square-free monomial `∏_{i < j} x_{ij}` on `Fin m`. -/
noncomputable def completeMonomial (m : ℕ) : OrderedEdge m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ ↦ 1

@[simp, grind =]
theorem completeMonomial_apply (m : ℕ) (e : OrderedEdge m) :
    completeMonomial m e = 1 := rfl

/-- In `MvPolynomial (OrderedEdge m) ℕ`, the monomial with exponent vector `completeMonomial m` is
the product `∏ e : OrderedEdge m, MvPolynomial.X e`. -/
theorem monomial_completeMonomial_eq_prod_X (m : ℕ) :
    MvPolynomial.monomial (completeMonomial m) (1 : ℕ) =
      ∏ e : OrderedEdge m, MvPolynomial.X e := by
  rw [← MvPolynomial.prod_X_pow_eq_monomial]
  have hsupp : (completeMonomial m).support = Finset.univ := by
    ext e
    simp [Finsupp.mem_support_iff]
  rw [hsupp]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simp

/-- Postnikov's reduction leaf count of `∏_{i < j} x_{ij}` equals the number of indegree exit flows
on `completeOrderedDigraph m`. -/
theorem reductionLeafCount_completeMonomial (m : ℕ) :
    reductionLeafCount (completeMonomial m) =
      indegExitFlowCard (completeOrderedDigraph m) := by
  rw [reductionLeafCount_eq_indegExitFlowCard]
  let e : (Σ p : OrderedEdge m, Fin (completeMonomial m p)) ≃ OrderedEdge m :=
    { toFun := fun q ↦ q.1
      invFun := fun p ↦ ⟨p, ⟨0, by simp⟩⟩
      left_inv := fun q ↦ by
        rcases q with ⟨p, k⟩
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        have hk : k.val < 1 := by simpa using k.isLt
        dsimp
        omega
      right_inv := fun _ ↦ rfl }
  exact indegExitFlowCard_eq_of_edgeEquiv e (fun _ ↦ rfl) (fun _ ↦ rfl)

end MonomialReduction

end FlowPolytope
