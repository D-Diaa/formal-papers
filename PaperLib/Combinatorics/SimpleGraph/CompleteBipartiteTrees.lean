module

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import Mathlib.Algebra.Polynomial.Coeff

import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Spanning Trees of Complete Bipartite Graphs with Prescribed Neighborhoods

This module establishes the exact enumeration of spanning trees of the balanced complete
bipartite graph `K_{d,d}` (`completeBipartiteGraph (Fin d) (Fin d)`) whose neighborhood at a
fixed vertex `Sum.inl 0` equals a prescribed subset `Sum.inr '' (N : Set (Fin d))`, together with
the total spanning-tree count `d ^ (2 * d - 2)` and concrete low-order witnesses.

## Main declarations

* `SimpleGraph.coneVertEquiv`, `SimpleGraph.coneVertEquiv_apply_none`,
  `SimpleGraph.coneVertEquiv_apply_some_inl`, `SimpleGraph.coneVertEquiv_apply_some_inr`,
  `SimpleGraph.coneVertEquiv_symm_inl_zero`, `SimpleGraph.coneVertEquiv_symm_inl_succ`,
  `SimpleGraph.coneVertEquiv_symm_inr`: canonical vertex equivalence identifying
  `Option (Fin m ⊕ Fin (m + 1))` with `Fin (m + 1) ⊕ Fin (m + 1)` by sending the cone apex
  `none` to `Sum.inl 0`.
* `SimpleGraph.completeBipartiteGraph_comap_coneVertEquiv_le`,
  `SimpleGraph.completeBipartiteTreeEquivConeTree`,
  `SimpleGraph.completeBipartiteTreeEquivConeTree_apply_toSimpleGraph`,
  `SimpleGraph.completeBipartiteTreeEquivConeTree_symm_apply_toSimpleGraph`: bijection between
  spanning trees of `K_{m+1, m+1}` having `Sum.inl 0`-neighborhood `Sum.inr '' N` and spanning
  trees of `coneGraph K_{m, m+1}` whose root set equals `N.image Sum.inr`.
* `SimpleGraph.completeBipartiteConeGround`, `SimpleGraph.completeBipartiteConeGround_def`,
  `SimpleGraph.completeBipartiteConeGround_inl`, `SimpleGraph.completeBipartiteConeGround_inr`,
  `SimpleGraph.coeff_det_groundedLapMatrix_completeBipartite`,
  `SimpleGraph.mul_det_groundedLapMatrix_completeBipartite`: Kirchhoff Matrix-Tree reduction over
  `Polynomial ℤ` and block-row elimination reducing `(m + 1) * det A` to a `(m + 1) × (m + 1)`
  linear matrix pencil determinant.
* `SimpleGraph.card_spanningTree_completeBipartite_neighbor`: exact product identity
  `d * Nat.card { T : K_{d,d}.SpanningTree // T.neighborSet (Sum.inl 0) = Sum.inr '' N } =
    N.card * (d - 1) ^ (d - N.card) * d ^ (d - 1)` for `d ≥ 1` (`[NeZero d]`).
* `SimpleGraph.card_spanningTree_completeBipartite_neighbor_eq`: exact divided form
  `Nat.card { T : K_{d,d}.SpanningTree // T.neighborSet (Sum.inl 0) = Sum.inr '' N } =
    N.card * (d - 1) ^ (d - N.card) * d ^ (d - 2)` for `2 ≤ d`.
* `SimpleGraph.card_spanningTree_completeBipartite`: total count
  `Nat.card (completeBipartiteGraph (Fin d) (Fin d)).SpanningTree = d ^ (2 * d - 2)` for `1 ≤ d`,
  derived by summing over `N : Finset (Fin d)`.
* `SimpleGraph.card_spanningTree_completeBipartite_neighbor_empty`,
  `SimpleGraph.card_spanningTree_completeBipartite_zero`,
  `SimpleGraph.witness_completeBipartiteTrees_fin_one`,
  `SimpleGraph.witness_completeBipartiteTrees_fin_two`: edge cases and concrete evaluations on
  `d = 0, 1, 2`.
-/

@[expose] public section

open Matrix Polynomial
open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Cone-Graph Equivalence for Balanced Complete Bipartite Graphs -/

section ConeBijection

/-- Canonical vertex equivalence identifying `Option (Fin m ⊕ Fin (m + 1))` with
`Fin (m + 1) ⊕ Fin (m + 1)` by sending the cone apex `none` to `Sum.inl 0`, `some (Sum.inl i)`
to `Sum.inl i.succ`, and `some (Sum.inr j)` to `Sum.inr j`. -/
def coneVertEquiv (m : ℕ) : Option (Fin m ⊕ Fin (m + 1)) ≃ Fin (m + 1) ⊕ Fin (m + 1) where
  toFun
    | none => Sum.inl 0
    | some (Sum.inl i) => Sum.inl i.succ
    | some (Sum.inr j) => Sum.inr j
  invFun
    | Sum.inl k => Fin.cases none (fun i ↦ some (Sum.inl i)) k
    | Sum.inr j => some (Sum.inr j)
  left_inv
    | none => rfl
    | some (Sum.inl _) => rfl
    | some (Sum.inr _) => rfl
  right_inv
    | Sum.inl k => by refine Fin.cases rfl (fun _ ↦ rfl) k
    | Sum.inr _ => rfl

/-- `coneVertEquiv m` maps `none` to `Sum.inl 0`. -/
@[simp] theorem coneVertEquiv_apply_none (m : ℕ) :
    coneVertEquiv m none = Sum.inl 0 := rfl

/-- `coneVertEquiv m` maps `some (Sum.inl i)` to `Sum.inl i.succ`. -/
@[simp] theorem coneVertEquiv_apply_some_inl (m : ℕ) (i : Fin m) :
    coneVertEquiv m (some (Sum.inl i)) = Sum.inl i.succ := rfl

/-- `coneVertEquiv m` maps `some (Sum.inr j)` to `Sum.inr j`. -/
@[simp] theorem coneVertEquiv_apply_some_inr (m : ℕ) (j : Fin (m + 1)) :
    coneVertEquiv m (some (Sum.inr j)) = Sum.inr j := rfl

/-- `(coneVertEquiv m).symm` maps `Sum.inl 0` to `none`. -/
@[simp] theorem coneVertEquiv_symm_inl_zero (m : ℕ) :
    (coneVertEquiv m).symm (Sum.inl 0) = none := rfl

/-- `(coneVertEquiv m).symm` maps `Sum.inl i.succ` to `some (Sum.inl i)`. -/
@[simp] theorem coneVertEquiv_symm_inl_succ (m : ℕ) (i : Fin m) :
    (coneVertEquiv m).symm (Sum.inl i.succ) = some (Sum.inl i) := rfl

/-- `(coneVertEquiv m).symm` maps `Sum.inr j` to `some (Sum.inr j)`. -/
@[simp] theorem coneVertEquiv_symm_inr (m : ℕ) (j : Fin (m + 1)) :
    (coneVertEquiv m).symm (Sum.inr j) = some (Sum.inr j) := rfl

/-- Under `coneVertEquiv m`, `completeBipartiteGraph (Fin (m + 1)) (Fin (m + 1))` pulls back to a
spanning subgraph of `coneGraph (completeBipartiteGraph (Fin m) (Fin (m + 1)))` (missing exactly
the apex-to-left edges `(none, some (Sum.inl i))`). -/
theorem completeBipartiteGraph_comap_coneVertEquiv_le (m : ℕ) :
    (completeBipartiteGraph (Fin (m + 1)) (Fin (m + 1))).comap (coneVertEquiv m) ≤
      coneGraph (completeBipartiteGraph (Fin m) (Fin (m + 1))) := by
  intro u v huv
  rcases u with _ | (i | j) <;> rcases v with _ | (i' | j')
  · exact absurd huv (SimpleGraph.irrefl _)
  · exact coneGraph_adj_none_some _ _
  · exact coneGraph_adj_none_some _ _
  · exact coneGraph_adj_some_none _ _
  · simp [coneVertEquiv, completeBipartiteGraph] at huv
  · exact (coneGraph_adj_some_some _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)
  · exact coneGraph_adj_some_none _ _
  · exact (coneGraph_adj_some_some _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)
  · simp [coneVertEquiv, completeBipartiteGraph] at huv

private lemma le_comap_coneVertEquiv_of_coneRoots_subset (m : ℕ)
    {T' : (coneGraph (completeBipartiteGraph (Fin m) (Fin (m + 1)))).SpanningTree}
    (hleft : ∀ i : Fin m, Sum.inl i ∉ coneRoots T') :
    T'.toSimpleGraph ≤
      (completeBipartiteGraph (Fin (m + 1)) (Fin (m + 1))).comap (coneVertEquiv m) := by
  intro u v huv
  have hcone := T'.le huv
  rcases u with _ | (i | j) <;> rcases v with _ | (i' | j')
  · exact absurd hcone (coneGraph_adj_none_none _)
  · exact absurd ((mem_coneRoots T' _).mpr huv.symm) (hleft i')
  · simp [completeBipartiteGraph]
  · exact absurd ((mem_coneRoots T' _).mpr huv) (hleft i)
  · have := (coneGraph_adj_some_some _ _ _).mp hcone
    simp [completeBipartiteGraph] at this
  · simp [completeBipartiteGraph]
  · simp [completeBipartiteGraph]
  · simp [completeBipartiteGraph]
  · have := (coneGraph_adj_some_some _ _ _).mp hcone
    simp [completeBipartiteGraph] at this

/-- Explicit bijection between spanning trees of
`completeBipartiteGraph (Fin (m + 1)) (Fin (m + 1))` having `Sum.inl 0`-neighborhood
`Sum.inr '' (N : Set (Fin (m + 1)))` and spanning trees of
`coneGraph (completeBipartiteGraph (Fin m) (Fin (m + 1)))` having root set `N.image Sum.inr`. -/
def completeBipartiteTreeEquivConeTree (m : ℕ) (N : Finset (Fin (m + 1))) :
    { T : (completeBipartiteGraph (Fin (m + 1)) (Fin (m + 1))).SpanningTree //
      (T : SimpleGraph (Fin (m + 1) ⊕ Fin (m + 1))).neighborSet (Sum.inl 0) =
        Sum.inr '' (N : Set (Fin (m + 1))) } ≃
    { T' : (coneGraph (completeBipartiteGraph (Fin m) (Fin (m + 1)))).SpanningTree //
      coneRoots T' = N.image Sum.inr } where
  toFun T :=
    let T' : (coneGraph (completeBipartiteGraph (Fin m) (Fin (m + 1)))).SpanningTree :=
      { toSimpleGraph := T.1.toSimpleGraph.comap (coneVertEquiv m)
        le := (comap_monotone (coneVertEquiv m).toEmbedding T.1.le).trans
          (completeBipartiteGraph_comap_coneVertEquiv_le m)
        isTree := (Iso.comap (coneVertEquiv m) T.1.toSimpleGraph).isTree_iff.mpr T.1.isTree }
    ⟨T', by
      classical
      ext x
      rw [mem_coneRoots, Finset.mem_image]
      rcases x with i | j
      · constructor
        · intro hadj
          have hK := T.1.le hadj
          simp [completeBipartiteGraph] at hK
        · rintro ⟨j, _, h⟩; cases h
      · constructor
        · intro hadj
          have hmem : (Sum.inr j : Fin (m + 1) ⊕ Fin (m + 1)) ∈
              (T.1 : SimpleGraph (Fin (m + 1) ⊕ Fin (m + 1))).neighborSet (Sum.inl 0) :=
            T.1.toSimpleGraph.adj_symm hadj
          rw [T.2] at hmem
          rcases hmem with ⟨j', hj', heq⟩
          exact ⟨j', hj', congrArg Sum.inr (Sum.inr.inj heq)⟩
        · rintro ⟨j', hj', heq⟩
          cases heq
          have hmem : (Sum.inr j : Fin (m + 1) ⊕ Fin (m + 1)) ∈
              Sum.inr '' (N : Set (Fin (m + 1))) := ⟨j, hj', rfl⟩
          rw [← T.2] at hmem
          exact T.1.toSimpleGraph.adj_symm hmem⟩
  invFun T' :=
    let T : (completeBipartiteGraph (Fin (m + 1)) (Fin (m + 1))).SpanningTree :=
      { toSimpleGraph := T'.1.toSimpleGraph.comap (coneVertEquiv m).symm
        le := by
          have hleft : ∀ i : Fin m, Sum.inl i ∉ coneRoots T'.1 := fun i hi ↦ by
            rw [T'.2, Finset.mem_image] at hi
            rcases hi with ⟨j, _, hj⟩; cases hj
          intro u v huv
          have h1 := le_comap_coneVertEquiv_of_coneRoots_subset m hleft huv
          simpa [comap_adj] using h1
        isTree := (Iso.comap (coneVertEquiv m).symm T'.1.toSimpleGraph).isTree_iff.mpr T'.1.isTree }
    ⟨T, by
      ext v
      simp only [mem_neighborSet, Set.mem_image, Finset.mem_coe]
      rcases v with k | j
      · constructor
        · intro hadj
          change T'.1.toSimpleGraph.Adj ((coneVertEquiv m).symm (Sum.inl 0))
            ((coneVertEquiv m).symm (Sum.inl k)) at hadj
          rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
          · simp only [coneVertEquiv_symm_inl_zero] at hadj
            exact absurd rfl (T'.1.toSimpleGraph.ne_of_adj hadj)
          · have hmem : Sum.inl i ∈ coneRoots T'.1 := (mem_coneRoots T'.1 _).mpr hadj.symm
            rw [T'.2, Finset.mem_image] at hmem
            rcases hmem with ⟨j, _, hj⟩; cases hj
        · rintro ⟨j, _, h⟩; cases h
      · constructor
        · intro hadj
          have hmem : Sum.inr j ∈ coneRoots T'.1 :=
            (mem_coneRoots T'.1 _).mpr (T'.1.toSimpleGraph.adj_symm hadj)
          rw [T'.2, Finset.mem_image] at hmem
          rcases hmem with ⟨j', hj', heq⟩
          cases Sum.inr.inj heq
          exact ⟨j, hj', rfl⟩
        · rintro ⟨j', hj', heq⟩
          have hj : j ∈ N := Sum.inr.inj heq ▸ hj'
          have hmem : Sum.inr j ∈ coneRoots T'.1 := by
            rw [T'.2, Finset.mem_image]; exact ⟨j, hj, rfl⟩
          exact T'.1.toSimpleGraph.adj_symm ((mem_coneRoots T'.1 _).mp hmem)⟩
  left_inv T := by
    apply Subtype.ext; apply SpanningTree.ext; ext u v
    simp
  right_inv T' := by
    apply Subtype.ext; apply SpanningTree.ext; ext u v
    simp

/-- Underlying graph of the forward image under `completeBipartiteTreeEquivConeTree`. -/
@[simp] theorem completeBipartiteTreeEquivConeTree_apply_toSimpleGraph (m : ℕ)
    (N : Finset (Fin (m + 1)))
    (T : { T : (completeBipartiteGraph (Fin (m + 1)) (Fin (m + 1))).SpanningTree //
      (T : SimpleGraph (Fin (m + 1) ⊕ Fin (m + 1))).neighborSet (Sum.inl 0) =
        Sum.inr '' (N : Set (Fin (m + 1))) }) :
    ((completeBipartiteTreeEquivConeTree m N T).1 :
      SimpleGraph (Option (Fin m ⊕ Fin (m + 1)))) =
      (T.1 : SimpleGraph (Fin (m + 1) ⊕ Fin (m + 1))).comap (coneVertEquiv m) := rfl

/-- Underlying graph of the inverse image under `completeBipartiteTreeEquivConeTree`. -/
@[simp] theorem completeBipartiteTreeEquivConeTree_symm_apply_toSimpleGraph (m : ℕ)
    (N : Finset (Fin (m + 1)))
    (T' : { T' : (coneGraph (completeBipartiteGraph (Fin m) (Fin (m + 1)))).SpanningTree //
      coneRoots T' = N.image Sum.inr }) :
    (((completeBipartiteTreeEquivConeTree m N).symm T').1 :
      SimpleGraph (Fin (m + 1) ⊕ Fin (m + 1))) =
      (T'.1 : SimpleGraph (Option (Fin m ⊕ Fin (m + 1)))).comap (coneVertEquiv m).symm := rfl

end ConeBijection

/-! ### 2. Polynomial Grounded Laplacian and Kirchhoff Matrix-Tree Reduction -/

section MatrixTreePoly

/-- Grounding weight on `Fin m ⊕ Fin (m + 1)` over `Polynomial ℤ`: `0` on `Sum.inl _` and
`if j ∈ N then X else 0` on `Sum.inr j`. -/
noncomputable def completeBipartiteConeGround (m : ℕ) (N : Finset (Fin (m + 1))) :
    Fin m ⊕ Fin (m + 1) → Polynomial ℤ :=
  Sum.elim (fun _ ↦ 0) (fun j ↦ if j ∈ N then Polynomial.X else 0)

/-- Definitional unfolding of `completeBipartiteConeGround`. -/
theorem completeBipartiteConeGround_def (m : ℕ) (N : Finset (Fin (m + 1))) :
    completeBipartiteConeGround m N =
      Sum.elim (fun _ ↦ 0) (fun j ↦ if j ∈ N then Polynomial.X else 0) := rfl

/-- Grounding weight at a left-part vertex `Sum.inl i` vanishes. -/
@[simp] theorem completeBipartiteConeGround_inl (m : ℕ) (N : Finset (Fin (m + 1))) (i : Fin m) :
    completeBipartiteConeGround m N (Sum.inl i) = 0 := rfl

/-- Grounding weight at a right-part vertex `Sum.inr j` is `X` if `j ∈ N` and `0` otherwise. -/
@[simp] theorem completeBipartiteConeGround_inr (m : ℕ) (N : Finset (Fin (m + 1)))
    (j : Fin (m + 1)) :
    completeBipartiteConeGround m N (Sum.inr j) = if j ∈ N then Polynomial.X else 0 := rfl

/-- By Kirchhoff's Matrix-Tree Theorem (`SimpleGraph.det_groundedLapMatrix_eq_sum_spanningTree`)
applied over `Polynomial ℤ`, the `X ^ N.card` coefficient of the grounded Laplacian determinant
equals the number of spanning trees of `K_{m+1, m+1}` with `Sum.inl 0`-neighborhood
`Sum.inr '' N`. -/
theorem coeff_det_groundedLapMatrix_completeBipartite (m : ℕ) (N : Finset (Fin (m + 1))) :
    (groundedLapMatrix (completeBipartiteGraph (Fin m) (Fin (m + 1)))
      (fun _ _ ↦ (1 : Polynomial ℤ)) (completeBipartiteConeGround m N)).det.coeff N.card =
      (Nat.card { T : (completeBipartiteGraph (Fin (m + 1)) (Fin (m + 1))).SpanningTree //
        (T : SimpleGraph (Fin (m + 1) ⊕ Fin (m + 1))).neighborSet (Sum.inl 0) =
          Sum.inr '' (N : Set (Fin (m + 1))) } : ℤ) := by
  classical
  let K' := completeBipartiteGraph (Fin m) (Fin (m + 1))
  rw [det_groundedLapMatrix_eq_sum_spanningTree K' (fun _ _ ↦ rfl)
    (completeBipartiteConeGround m N)]
  rw [Polynomial.finsetSum_coeff]
  let Nimg : Finset (Fin m ⊕ Fin (m + 1)) := N.image Sum.inr
  have himg : Nimg.card = N.card := Finset.card_image_of_injective N Sum.inr_injective
  have hterm : ∀ T' : (coneGraph K').SpanningTree,
      ((∏ e ∈ (coneForest T').edgeFinsetClassical, sym2Weight (fun _ _ ↦ (1 : Polynomial ℤ)) e) *
        ∏ x ∈ coneRoots T', completeBipartiteConeGround m N x).coeff N.card =
        if coneRoots T' = Nimg then (1 : ℤ) else 0 := fun T' ↦ by
    have hfor : (∏ e ∈ (coneForest T').edgeFinsetClassical,
        sym2Weight (fun _ _ ↦ (1 : Polynomial ℤ)) e) = 1 :=
      Finset.prod_eq_one fun e _ ↦ by simp [sym2Weight_def]
    rw [hfor, one_mul]
    by_cases hsub : coneRoots T' ⊆ Nimg
    · have hprod : (∏ x ∈ coneRoots T', completeBipartiteConeGround m N x) =
          Polynomial.X ^ (coneRoots T').card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hsub hx)
        simp [hj]
      rw [hprod, Polynomial.coeff_X_pow]
      have heq_iff : N.card = (coneRoots T').card ↔ coneRoots T' = Nimg := by
        constructor
        · intro hc
          exact Finset.eq_of_subset_of_card_le hsub (by rw [himg, hc])
        · intro heq
          rw [heq, himg]
      by_cases h : coneRoots T' = Nimg
      · simp [heq_iff.mpr h, h]
      · simp [mt heq_iff.mp h, h]
    · obtain ⟨x, hxR, hxN⟩ := Finset.not_subset.mp hsub
      have hx0 : completeBipartiteConeGround m N x = 0 := by
        rcases x with i | j
        · simp
        · have hj : j ∉ N := fun h ↦ hxN (Finset.mem_image_of_mem _ h)
          simp [hj]
      rw [Finset.prod_eq_zero hxR hx0, Polynomial.coeff_zero]
      have hne : coneRoots T' ≠ Nimg := fun heq ↦ hsub (heq.le)
      simp [hne]
  simp_rw [hterm]
  rw [Finset.sum_boole, Nat.card_congr (completeBipartiteTreeEquivConeTree m N),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma groundedLapMatrix_completeBipartite_eq_fromBlocks (m : ℕ)
    (N : Finset (Fin (m + 1))) :
    let d : Polynomial ℤ := ((m + 1 : ℕ) : Polynomial ℤ)
    let A₁₁ : Matrix (Fin m) (Fin m) (Polynomial ℤ) := d • (1 : Matrix (Fin m) (Fin m) _)
    let A₁₂ : Matrix (Fin m) (Fin (m + 1)) (Polynomial ℤ) := Matrix.of fun _ _ ↦ -1
    let A₂₁ : Matrix (Fin (m + 1)) (Fin m) (Polynomial ℤ) := Matrix.of fun _ _ ↦ -1
    let A₂₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℤ) :=
      Matrix.diagonal fun j ↦ (m : Polynomial ℤ) + if j ∈ N then Polynomial.X else 0
    groundedLapMatrix (completeBipartiteGraph (Fin m) (Fin (m + 1)))
      (fun _ _ ↦ (1 : Polynomial ℤ)) (completeBipartiteConeGround m N) =
      Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
  classical
  intro d A₁₁ A₁₂ A₂₁ A₂₂
  let K' := completeBipartiteGraph (Fin m) (Fin (m + 1))
  ext (i | j) (i' | j')
  · by_cases hi : i = i'
    · subst hi
      rw [groundedLapMatrix_apply_same, Fintype.sum_sum_type]
      simp [A₁₁, d, completeBipartiteGraph]
    · rw [groundedLapMatrix_apply_of_ne K' _ _ (Sum.inl_injective.ne hi),
        weightedLapMatrix_apply_of_not_adj K' _ (Sum.inl_injective.ne hi)
          (by simp [K', completeBipartiteGraph])]
      simp [A₁₁, hi]
  · rw [groundedLapMatrix_apply_of_ne K' _ _ Sum.inl_ne_inr,
      weightedLapMatrix_apply_of_adj K' _ (by simp [K', completeBipartiteGraph])]
    simp [A₁₂]
  · rw [groundedLapMatrix_apply_of_ne K' _ _ Sum.inr_ne_inl,
      weightedLapMatrix_apply_of_adj K' _ (by simp [K', completeBipartiteGraph])]
    simp [A₂₁]
  · by_cases hj : j = j'
    · subst hj
      rw [groundedLapMatrix_apply_same, Fintype.sum_sum_type]
      simp [A₂₂, completeBipartiteGraph]
    · rw [groundedLapMatrix_apply_of_ne K' _ _ (Sum.inr_injective.ne hj),
        weightedLapMatrix_apply_of_not_adj K' _ (Sum.inr_injective.ne hj)
          (by simp [K', completeBipartiteGraph])]
      simp [A₂₂, hj]

/-- Block-row elimination identity over `Polynomial ℤ`: multiplying the grounded Laplacian by
`m + 1` on the determinant yields the determinant of the `(m + 1) × (m + 1)` pencil matrix `B`. -/
theorem mul_det_groundedLapMatrix_completeBipartite (m : ℕ) (N : Finset (Fin (m + 1))) :
    ((m + 1 : ℕ) : Polynomial ℤ) *
      (groundedLapMatrix (completeBipartiteGraph (Fin m) (Fin (m + 1)))
        (fun _ _ ↦ (1 : Polynomial ℤ)) (completeBipartiteConeGround m N)).det =
      (Matrix.of fun j j' : Fin (m + 1) ↦
        (if j = j' then ((m + 1 : ℕ) : Polynomial ℤ) *
          ((m : Polynomial ℤ) + if j ∈ N then Polynomial.X else 0) else 0) -
          (m : Polynomial ℤ)).det := by
  let d : Polynomial ℤ := ((m + 1 : ℕ) : Polynomial ℤ)
  let A := groundedLapMatrix (completeBipartiteGraph (Fin m) (Fin (m + 1)))
    (fun _ _ ↦ (1 : Polynomial ℤ)) (completeBipartiteConeGround m N)
  let scale : Fin m ⊕ Fin (m + 1) → Polynomial ℤ := Sum.elim (fun _ ↦ 1) (fun _ ↦ d)
  let A₁ : Matrix (Fin m ⊕ Fin (m + 1)) (Fin m ⊕ Fin (m + 1)) (Polynomial ℤ) :=
    Matrix.of fun u v ↦ scale u * A u v
  have hA₁_det : A₁.det = d ^ (m + 1) * A.det := by
    rw [Matrix.det_mul_column, Fintype.prod_sum_type]
    simp [scale]
  let A₁₁ : Matrix (Fin m) (Fin m) (Polynomial ℤ) := d • (1 : Matrix (Fin m) (Fin m) _)
  let A₁₂ : Matrix (Fin m) (Fin (m + 1)) (Polynomial ℤ) := Matrix.of fun _ _ ↦ -1
  let A₂₁ : Matrix (Fin (m + 1)) (Fin m) (Polynomial ℤ) := Matrix.of fun _ _ ↦ -1
  let A₂₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℤ) :=
    Matrix.diagonal fun j ↦ (m : Polynomial ℤ) + if j ∈ N then Polynomial.X else 0
  have hA_blk : A = Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ :=
    groundedLapMatrix_completeBipartite_eq_fromBlocks m N
  have hA₁_blk : A₁ = Matrix.fromBlocks A₁₁ A₁₂ (d • A₂₁) (d • A₂₂) := by
    ext (i | j) (i' | j') <;> simp [A₁, hA_blk, scale, A₁₁, A₁₂, A₂₁, A₂₂]
  let J : Matrix (Fin (m + 1)) (Fin m) (Polynomial ℤ) := Matrix.of fun _ _ ↦ 1
  let L : Matrix (Fin m ⊕ Fin (m + 1)) (Fin m ⊕ Fin (m + 1)) (Polynomial ℤ) :=
    Matrix.fromBlocks 1 0 J 1
  have hL_det : L.det = 1 := by simp [L]
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℤ) :=
    Matrix.of fun j j' ↦
      (if j = j' then d * ((m : Polynomial ℤ) + if j ∈ N then Polynomial.X else 0) else 0) -
        (m : Polynomial ℤ)
  have hLA₁ : L * A₁ = Matrix.fromBlocks A₁₁ A₁₂ 0 B := by
    rw [hA₁_blk, show L = Matrix.fromBlocks 1 0 J 1 from rfl, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero]
    refine congrArg₂ (Matrix.fromBlocks A₁₁ A₁₂) ?_ ?_
    · ext j i'
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        J, A₁₁, A₂₁, Matrix.of_apply, Matrix.zero_apply]
      rw [Finset.sum_eq_single i'
        (fun k _ hk ↦ by rw [Matrix.one_apply_ne hk, mul_zero, mul_zero])
        (fun hm ↦ absurd (Finset.mem_univ i') hm)]
      simp
    · ext j j'
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        J, A₁₂, A₂₂, B, Matrix.of_apply, Matrix.diagonal_apply]
      simp only [mul_neg, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      by_cases hjj : j = j' <;> by_cases hjN : j ∈ N <;> simp [hjj] <;> ring
  have hdet_eq : d ^ (m + 1) * A.det = d ^ m * B.det := by
    calc d ^ (m + 1) * A.det = A₁.det := hA₁_det.symm
      _ = L.det * A₁.det := by rw [hL_det, one_mul]
      _ = (L * A₁).det := (Matrix.det_mul L A₁).symm
      _ = (Matrix.fromBlocks A₁₁ A₁₂ 0 B).det := by rw [hLA₁]
      _ = A₁₁.det * B.det := Matrix.det_fromBlocks_zero₂₁ _ _ _
      _ = d ^ m * B.det := by simp [A₁₁]
  have hd_pow_ne : d ^ m ≠ 0 := by
    refine pow_ne_zero m ?_
    intro hd0
    have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) hd0
    simp [d] at hc
    omega
  have hfact : d ^ m * (d * A.det) = d ^ m * B.det := by
    calc d ^ m * (d * A.det) = d ^ (m + 1) * A.det := by rw [pow_succ, mul_assoc]
      _ = d ^ m * B.det := hdet_eq
  exact mul_left_cancel₀ hd_pow_ne hfact

end MatrixTreePoly

/-! ### 3. Pencil Determinant Coefficient and Main Counting Theorems -/

section PencilDeterminant

private lemma coeff_prod_linear_gt {α : Type*} (s : Finset α) (a : ℤ) (b : α → ℤ) :
    ∀ k : ℕ, s.card < k →
      (∏ j ∈ s, ((a : Polynomial ℤ) * Polynomial.X + ((b j : ℤ) : Polynomial ℤ))).coeff k = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k hk
    rw [Finset.prod_empty, Polynomial.coeff_one]
    simp [show k ≠ 0 by omega]
  | @insert x s hx ih =>
    intro k hk
    rw [Finset.card_insert_of_notMem hx] at hk
    rw [Finset.prod_insert hx]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · omega
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_intCast_mul,
      Polynomial.coeff_X_mul, Polynomial.coeff_intCast_mul,
      ih k' (by omega), ih (k' + 1) (by omega), mul_zero, mul_zero, add_zero]

private lemma coeff_prod_linear_card {α : Type*} (s : Finset α) (a : ℤ) (b : α → ℤ) :
    (∏ j ∈ s, ((a : Polynomial ℤ) * Polynomial.X + ((b j : ℤ) : Polynomial ℤ))).coeff s.card =
      a ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, add_mul, Polynomial.coeff_add,
      mul_assoc, Polynomial.coeff_intCast_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_intCast_mul, ih,
      coeff_prod_linear_gt s a b (s.card + 1) (Nat.lt_succ_self _),
      mul_zero, add_zero, pow_succ']
    simp

private lemma det_diag_sub_ones_int {U : Type*} [Fintype U] [DecidableEq U] (d : ℕ)
    (hd : 1 ≤ d) (hne : Nonempty U) :
    ((d : ℤ) • (1 : Matrix U U ℤ) - Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)).det =
      ((d : ℤ) - Fintype.card U) * (d : ℤ) ^ (Fintype.card U - 1) := by
  have hcard_pos : 1 ≤ Fintype.card U := Fintype.card_pos_iff.mpr hne
  have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Mℤ : Matrix U U ℤ :=
    (d : ℤ) • (1 : Matrix U U ℤ) - Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)
  let Mℚ : Matrix U U ℚ :=
    (d : ℚ) • ((1 : Matrix U U ℚ) - Matrix.vecMulVec (fun _ ↦ (d : ℚ)⁻¹) (fun _ ↦ 1))
  have hmap : Mℤ.map (fun x : ℤ ↦ (x : ℚ)) = Mℚ := by
    ext u v
    simp only [Mℤ, Mℚ, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_one]
    by_cases huv : u = v
    · subst huv; simp [mul_sub, mul_inv_cancel₀ hd_q]
    · simp [huv, mul_inv_cancel₀ hd_q]
  have hdetℚ : Mℚ.det = ((d : ℚ) - Fintype.card U) * (d : ℚ) ^ (Fintype.card U - 1) := by
    rw [Matrix.det_smul, TauCeti.det_one_sub_vecMulVec]
    have hdot : (fun _ : U ↦ (1 : ℚ)) ⬝ᵥ (fun _ : U ↦ (d : ℚ)⁻¹) =
        (Fintype.card U : ℚ) * (d : ℚ)⁻¹ := by
      simp [dotProduct]
    rw [hdot]
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Fintype.card U ≠ 0)
    rw [hr, Nat.succ_sub_one, pow_succ]
    calc (d : ℚ) ^ r * (d : ℚ) * (1 - (↑r.succ : ℚ) * (d : ℚ)⁻¹)
        = (d : ℚ) ^ r * ((d : ℚ) * (1 - (↑r.succ : ℚ) * (d : ℚ)⁻¹)) := by ring
      _ = (d : ℚ) ^ r * ((d : ℚ) - (↑r.succ : ℚ)) := by
          congr 1; rw [mul_sub, mul_one, mul_comm (↑r.succ : ℚ), ← mul_assoc,
            mul_inv_cancel₀ hd_q, one_mul]
      _ = ((d : ℚ) - (↑r.succ : ℚ)) * (d : ℚ) ^ r := mul_comm _ _
  have hcast : ((Mℤ.det : ℤ) : ℚ) =
      ((((d : ℤ) - Fintype.card U) * (d : ℤ) ^ (Fintype.card U - 1) : ℤ) : ℚ) := by
    rw [Int.cast_det, hmap, hdetℚ]
    push_cast
    rfl
  exact Int.cast_injective hcast

private lemma coeff_det_pencil_completeBipartite (m : ℕ) (N : Finset (Fin (m + 1))) :
    (Matrix.of fun j j' : Fin (m + 1) ↦
      (if j = j' then ((m + 1 : ℕ) : Polynomial ℤ) *
        ((m : Polynomial ℤ) + if j ∈ N then Polynomial.X else 0) else 0) -
        (m : Polynomial ℤ)).det.coeff N.card =
      (N.card : ℤ) * (m : ℤ) ^ (m + 1 - N.card) * ((m + 1 : ℕ) : ℤ) ^ m := by
  classical
  let d : ℕ := m + 1
  let B : Matrix (Fin d) (Fin d) (Polynomial ℤ) := Matrix.of fun j j' ↦
    (if j = j' then (d : Polynomial ℤ) *
      ((m : Polynomial ℤ) + if j ∈ N then Polynomial.X else 0) else 0) -
      (m : Polynomial ℤ)
  change B.det.coeff N.card = _
  let B₀ : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun j j' ↦
    (if j = j' then (d : ℤ) * (m : ℤ) else 0) - (m : ℤ)
  have hB_eq : ∀ j j' : Fin d, B j j' =
      (if j = j' ∧ j ∈ N then ((d : ℤ) : Polynomial ℤ) * Polynomial.X else 0) +
        ((B₀ j j' : ℤ) : Polynomial ℤ) := fun j j' ↦ by
    by_cases hjj : j = j' <;> by_cases hjN : j ∈ N
    · subst hjj; simp [B, B₀, hjN]; ring
    · subst hjj; simp [B, B₀, hjN]
    · simp [B, B₀, hjj]
    · simp [B, B₀, hjj]
  rw [Matrix.det_apply', Polynomial.finsetSum_coeff]
  have hσ_term : ∀ σ : Equiv.Perm (Fin d),
      (((Equiv.Perm.sign σ : ℤ) : Polynomial ℤ) * ∏ j : Fin d, B (σ j) j).coeff N.card =
        if ∀ j ∈ N, σ j = j then
          (Equiv.Perm.sign σ : ℤ) * ((d : ℤ) ^ N.card * ∏ j ∈ Finset.univ \ N, B₀ (σ j) j)
        else 0 := fun σ ↦ by
    rw [Polynomial.coeff_intCast_mul]
    let Sσ : Finset (Fin d) := N.filter fun j ↦ σ j = j
    have hsplit : (∏ j : Fin d, B (σ j) j) =
        (∏ j ∈ Sσ, (((d : ℤ) : Polynomial ℤ) * Polynomial.X +
          ((B₀ j j : ℤ) : Polynomial ℤ))) *
        ((∏ j ∈ Finset.univ \ Sσ, B₀ (σ j) j : ℤ) : Polynomial ℤ) := by
      rw [mul_comm, ← Finset.prod_sdiff (Finset.subset_univ Sσ)]
      rw [Int.cast_prod]
      congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hnot : ¬ (σ j = j ∧ σ j ∈ N) := fun ⟨hσj, hjN⟩ ↦
          (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨hσj ▸ hjN, hσj⟩)
        rw [hB_eq (σ j) j, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_add]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        obtain ⟨hjN, hσj⟩ := Finset.mem_filter.mp hj
        rw [hσj, hB_eq j j]
        simp [hjN]
    rw [hsplit, Polynomial.coeff_mul_intCast]
    by_cases hall : ∀ j ∈ N, σ j = j
    · have hSσ : Sσ = N := Finset.filter_true_of_mem hall
      rw [hSσ, coeff_prod_linear_card, ite_eq_left_iff.mpr (fun h ↦ absurd hall h)]
      simp only [Int.cast_id]
      ring
    · have hlt : Sσ.card < N.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun heq ↦ hall fun j hj ↦ ?_⟩)
        have hmem : j ∈ Sσ := heq ▸ hj
        exact (Finset.mem_filter.mp hmem).2
      rw [coeff_prod_linear_gt _ _ _ N.card hlt, zero_mul, mul_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hall)]
  simp_rw [hσ_term, ← Finset.sum_filter]
  let U := { j : Fin d // j ∉ N }
  have hbij : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ ∀ j ∈ N, σ j = j),
        (Equiv.Perm.sign σ : ℤ) * ((d : ℤ) ^ N.card * ∏ j ∈ Finset.univ \ N, B₀ (σ j) j)) =
      (d : ℤ) ^ N.card * (B₀.submatrix (Subtype.val : U → Fin d) Subtype.val).det := by
    rw [Matrix.det_apply', Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun τ _ ↦ Equiv.Perm.ofSubtype τ) ?_ ?_ ?_ ?_
    · intro τ _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j hj ↦ ?_⟩
      exact Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simpa [U] using hj)
    · intro τ₁ _ τ₂ _ h
      exact Equiv.Perm.ext fun ⟨j, hj⟩ ↦ Subtype.ext (by
        simpa [Equiv.Perm.ofSubtype_apply_of_mem, hj] using
          congrFun (congrArg DFunLike.coe h) j)
    · intro σ hσ
      have hall : ∀ j ∈ N, σ j = j := (Finset.mem_filter.mp hσ).2
      refine ⟨σ.subtypePerm fun j ↦ not_congr
        ⟨fun hσN ↦ by
          by_contra hjN
          obtain ⟨k, hkN, hk⟩ := show ∃ k ∈ N, σ k = σ j from ⟨σ j, hσN, hall _ hσN⟩
          exact hjN (σ.injective hk.symm ▸ hkN),
         fun hjN ↦ (hall j hjN).symm ▸ hjN⟩, Finset.mem_univ _, ?_⟩
      ext j
      by_cases hj : j ∈ N
      · simp [Equiv.Perm.ofSubtype_apply_of_not_mem, hj, hall j hj]
      · simp [Equiv.Perm.ofSubtype_apply_of_mem, hj]
    · intro τ _
      rw [Equiv.Perm.sign_ofSubtype]
      have hprod : (∏ u : U, B₀ ((τ u).1) u.1) =
          ∏ j ∈ Finset.univ \ N, B₀ (Equiv.Perm.ofSubtype τ j) j := by
        rw [Finset.prod_subtype (p := (· ∉ N)) (Finset.univ \ N) (by simp)]
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        simp [Equiv.Perm.ofSubtype_apply_of_mem, u.2]
      simp only [Matrix.submatrix_apply, Int.cast_id]
      rw [hprod]
      ring
  rw [hbij]
  have hsub_eq : B₀.submatrix (Subtype.val : U → Fin d) Subtype.val =
      (m : ℤ) • ((d : ℤ) • (1 : Matrix U U ℤ) - Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)) := by
    ext u v
    simp only [B₀, Matrix.submatrix_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, Subtype.ext_iff]
    split_ifs <;> ring
  have hcard_U : Fintype.card U = d - N.card := by
    rw [Fintype.card_subtype, show Finset.univ.filter (fun j : Fin d ↦ j ∉ N) = Finset.univ \ N
      from by ext j; simp, Finset.card_sdiff_of_subset (Finset.subset_univ N), Finset.card_univ,
      Fintype.card_fin]
  have hN_le : N.card ≤ d := by
    simpa [Fintype.card_fin] using Finset.card_le_univ N
  rw [hsub_eq, Matrix.det_smul, hcard_U]
  rcases eq_or_lt_of_le hN_le with hfull | hlt
  · have : IsEmpty U := Fintype.card_eq_zero_iff.mp (by omega)
    rw [Matrix.det_isEmpty, hfull, Nat.sub_self, pow_zero, mul_one, mul_one, pow_succ']
    ring
  · have hne : Nonempty U := Fintype.card_pos_iff.mp (by omega)
    rw [det_diag_sub_ones_int d (by omega) hne, hcard_U]
    have hexp : N.card + (d - N.card - 1) = m := by omega
    calc (d : ℤ) ^ N.card * ((m : ℤ) ^ (d - N.card) *
            (((d : ℤ) - (↑(d - N.card) : ℤ)) * (d : ℤ) ^ (d - N.card - 1)))
        = ((d : ℤ) - (↑(d - N.card) : ℤ)) * (m : ℤ) ^ (d - N.card) *
            ((d : ℤ) ^ N.card * (d : ℤ) ^ (d - N.card - 1)) := by ring
      _ = (N.card : ℤ) * (m : ℤ) ^ (m + 1 - N.card) * (d : ℤ) ^ m := by
          rw [← pow_add, hexp, show ((d : ℤ) - (↑(d - N.card) : ℤ)) = (N.card : ℤ) by omega]

private theorem card_spanningTree_completeBipartite_neighbor_succ (m : ℕ)
    (N : Finset (Fin (m + 1))) :
    (m + 1) * Nat.card { T : (completeBipartiteGraph (Fin (m + 1)) (Fin (m + 1))).SpanningTree //
      (T : SimpleGraph (Fin (m + 1) ⊕ Fin (m + 1))).neighborSet (Sum.inl 0) =
        Sum.inr '' (N : Set (Fin (m + 1))) } =
      N.card * m ^ (m + 1 - N.card) * (m + 1) ^ m := by
  have h1 := congrArg (fun p : Polynomial ℤ ↦ p.coeff N.card)
    (mul_det_groundedLapMatrix_completeBipartite m N)
  rw [Polynomial.coeff_natCast_mul, coeff_det_groundedLapMatrix_completeBipartite,
    coeff_det_pencil_completeBipartite] at h1
  exact Int.ofNat.inj (by simpa [Int.natCast_mul, Int.natCast_pow] using h1)

private def spanningTreeIsoEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G.SpanningTree ≃ H.SpanningTree where
  toFun T :=
    { toSimpleGraph := T.toSimpleGraph.comap φ.symm
      le := fun _ _ h ↦ φ.symm.map_adj_iff.mp (T.le h)
      isTree := (Iso.comap φ.symm.toEquiv T.toSimpleGraph).isTree_iff.mpr T.isTree }
  invFun T' :=
    { toSimpleGraph := T'.toSimpleGraph.comap φ
      le := fun _ _ h ↦ φ.map_adj_iff.mp (T'.le h)
      isTree := (Iso.comap φ.toEquiv T'.toSimpleGraph).isTree_iff.mpr T'.isTree }
  left_inv T := SpanningTree.ext (by ext u v; simp)
  right_inv T' := SpanningTree.ext (by ext u v; simp)

private lemma spanningTreeIsoEquiv_toSimpleGraph {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (T : G.SpanningTree) :
    (spanningTreeIsoEquiv φ T).toSimpleGraph = T.toSimpleGraph.comap φ.symm := rfl

private lemma spanningTreeIsoEquiv_symm_toSimpleGraph {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (T' : H.SpanningTree) :
    ((spanningTreeIsoEquiv φ).symm T').toSimpleGraph = T'.toSimpleGraph.comap φ := rfl

/-- **Neighborhood-restricted spanning-tree count of `K_{d,d}` (product form)**: for every
`d ≥ 1` (`[NeZero d]`) and every `N : Finset (Fin d)`,
`d * Nat.card { T : K_{d,d}.SpanningTree // T.neighborSet (Sum.inl 0) = Sum.inr '' N } =
  N.card * (d - 1) ^ (d - N.card) * d ^ (d - 1)`. -/
theorem card_spanningTree_completeBipartite_neighbor (d : ℕ) [NeZero d] (N : Finset (Fin d)) :
    d * Nat.card { T : (completeBipartiteGraph (Fin d) (Fin d)).SpanningTree //
      (T : SimpleGraph (Fin d ⊕ Fin d)).neighborSet (Sum.inl 0) =
        Sum.inr '' (N : Set (Fin d)) } =
      N.card * (d - 1) ^ (d - N.card) * d ^ (d - 1) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let e : Fin d ≃ Fin (m + 1) := finCongr hm
  let φ : completeBipartiteGraph (Fin d) (Fin d) ≃g
      completeBipartiteGraph (Fin (m + 1)) (Fin (m + 1)) :=
    completeBipartiteGraphCongr e e
  let N' : Finset (Fin (m + 1)) := N.image e
  have heq_card : N'.card = N.card := Finset.card_image_of_injective N e.injective
  have hzero : φ (Sum.inl 0) = Sum.inl 0 := by simp [φ, e]
  have hequiv :
      { T : (completeBipartiteGraph (Fin d) (Fin d)).SpanningTree //
        (T : SimpleGraph (Fin d ⊕ Fin d)).neighborSet (Sum.inl 0) =
          Sum.inr '' (N : Set (Fin d)) } ≃
      { T' : (completeBipartiteGraph (Fin (m + 1)) (Fin (m + 1))).SpanningTree //
        (T' : SimpleGraph (Fin (m + 1) ⊕ Fin (m + 1))).neighborSet (Sum.inl 0) =
          Sum.inr '' (N' : Set (Fin (m + 1))) } :=
    { toFun := fun T ↦ ⟨spanningTreeIsoEquiv φ T.1, by
        ext v
        simp only [mem_neighborSet, Set.mem_image, Finset.mem_coe, Finset.mem_image, N']
        rcases v with k | j
        · constructor
          · intro hadj
            have hK := (spanningTreeIsoEquiv φ T.1).le hadj
            simp [completeBipartiteGraph] at hK
          · rintro ⟨j, _, h⟩; cases h
        · constructor
          · intro hadj
            rw [spanningTreeIsoEquiv_toSimpleGraph, comap_adj] at hadj
            have h0 : φ.symm (Sum.inl 0) = Sum.inl 0 := by simp [φ, e]
            have hj : φ.symm (Sum.inr j) = Sum.inr (e.symm j) := rfl
            rw [h0, hj] at hadj
            have hmem : (Sum.inr (e.symm j) : Fin d ⊕ Fin d) ∈
                (T.1 : SimpleGraph (Fin d ⊕ Fin d)).neighborSet (Sum.inl 0) := hadj
            rw [T.2] at hmem
            rcases hmem with ⟨j₀, hj₀, heqj⟩
            refine ⟨j, ⟨j₀, hj₀, ?_⟩, rfl⟩
            have hjeq : j₀ = e.symm j := Sum.inr.inj heqj
            exact (Equiv.eq_symm_apply e).mp hjeq
          · rintro ⟨j', ⟨j₀, hj₀, rfl⟩, heqj⟩
            cases Sum.inr.inj heqj
            rw [spanningTreeIsoEquiv_toSimpleGraph, comap_adj]
            have h0 : φ.symm (Sum.inl 0) = Sum.inl 0 := by simp [φ, e]
            have hj : φ.symm (Sum.inr (e j₀)) = Sum.inr j₀ := by simp [φ]
            rw [h0, hj]
            have hmem : (Sum.inr j₀ : Fin d ⊕ Fin d) ∈ Sum.inr '' (N : Set (Fin d)) :=
              ⟨j₀, hj₀, rfl⟩
            rwa [← T.2] at hmem⟩
      invFun := fun T' ↦ ⟨(spanningTreeIsoEquiv φ).symm T'.1, by
        ext v
        simp only [mem_neighborSet, Set.mem_image, Finset.mem_coe]
        rcases v with k | j
        · constructor
          · intro hadj
            have hK := ((spanningTreeIsoEquiv φ).symm T'.1).le hadj
            simp [completeBipartiteGraph] at hK
          · rintro ⟨j, _, h⟩; cases h
        · constructor
          · intro hadj
            rw [spanningTreeIsoEquiv_symm_toSimpleGraph, comap_adj] at hadj
            have hj : φ (Sum.inr j) = Sum.inr (e j) := rfl
            rw [hzero, hj] at hadj
            have hmem : (Sum.inr (e j) : Fin (m + 1) ⊕ Fin (m + 1)) ∈
                (T'.1 : SimpleGraph (Fin (m + 1) ⊕ Fin (m + 1))).neighborSet (Sum.inl 0) := hadj
            rw [T'.2] at hmem
            rcases hmem with ⟨j', hj', heqj⟩
            rw [Finset.mem_coe, Finset.mem_image] at hj'
            rcases hj' with ⟨j₀, hj₀, rfl⟩
            have hjeq : j₀ = j := e.injective (Sum.inr.inj heqj)
            subst hjeq
            exact ⟨j₀, hj₀, rfl⟩
          · rintro ⟨j', hj', heqj⟩
            rw [Sum.inr.inj heqj] at hj'
            rw [spanningTreeIsoEquiv_symm_toSimpleGraph, comap_adj]
            have hj : φ (Sum.inr j) = Sum.inr (e j) := rfl
            rw [hzero, hj]
            have hmem : (Sum.inr (e j) : Fin (m + 1) ⊕ Fin (m + 1)) ∈
                Sum.inr '' (N' : Set (Fin (m + 1))) :=
              ⟨e j, Finset.mem_image_of_mem e hj', rfl⟩
            rwa [← T'.2] at hmem⟩
      left_inv := fun T ↦ Subtype.ext ((spanningTreeIsoEquiv φ).left_inv T.1)
      right_inv := fun T' ↦ Subtype.ext ((spanningTreeIsoEquiv φ).right_inv T'.1) }
  rw [Nat.card_congr hequiv]
  have hsucc := card_spanningTree_completeBipartite_neighbor_succ m N'
  rw [heq_card] at hsucc
  simpa [hm] using hsucc

/-- **Neighborhood-restricted spanning-tree count of `K_{d,d}` (divided form)**: for every
`d ≥ 2` (`[NeZero d]`) and every `N : Finset (Fin d)`,
`Nat.card { T : K_{d,d}.SpanningTree // T.neighborSet (Sum.inl 0) = Sum.inr '' N } =
  N.card * (d - 1) ^ (d - N.card) * d ^ (d - 2)`. -/
theorem card_spanningTree_completeBipartite_neighbor_eq (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (N : Finset (Fin d)) :
    Nat.card { T : (completeBipartiteGraph (Fin d) (Fin d)).SpanningTree //
      (T : SimpleGraph (Fin d ⊕ Fin d)).neighborSet (Sum.inl 0) =
        Sum.inr '' (N : Set (Fin d)) } =
      N.card * (d - 1) ^ (d - N.card) * d ^ (d - 2) := by
  have h := card_spanningTree_completeBipartite_neighbor d N
  have hexp : d ^ (d - 1) = d ^ (d - 2) * d := by
    rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
  rw [hexp, show N.card * (d - 1) ^ (d - N.card) * (d ^ (d - 2) * d) =
      d * (N.card * (d - 1) ^ (d - N.card) * d ^ (d - 2)) by ring] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega) h

private lemma sum_powerset_sub_card {α : Type*} (S : Finset α) (d : ℕ) (hd : 1 ≤ d) :
    ∑ A ∈ S.powerset, (d - 1) ^ (S.card - A.card) = d ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem hx]
    · have h1 : ∑ A ∈ S.powerset, (d - 1) ^ (S.card + 1 - A.card) =
          (d - 1) * ∑ A ∈ S.powerset, (d - 1) ^ (S.card - A.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA ↦ ?_
        have hle := Finset.card_le_card (Finset.mem_powerset.mp hA)
        rw [show S.card + 1 - A.card = (S.card - A.card) + 1 by omega, pow_succ']
      have h2 : ∑ A ∈ S.powerset.image (insert x), (d - 1) ^ (S.card + 1 - A.card) =
          ∑ A ∈ S.powerset, (d - 1) ^ (S.card - A.card) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun A hA ↦ ?_
          have hnx : x ∉ A := fun hm ↦ hx (Finset.mem_powerset.mp hA hm)
          rw [Finset.card_insert_of_notMem hnx, Nat.add_sub_add_right]
        · intro A₁ hA₁ A₂ hA₂ heq
          have h1n : x ∉ A₁ := fun hm ↦ hx (Finset.mem_powerset.mp hA₁ hm)
          have h2n : x ∉ A₂ := fun hm ↦ hx (Finset.mem_powerset.mp hA₂ hm)
          rw [← Finset.erase_insert h1n, ← Finset.erase_insert h2n, heq]
      rw [h1, h2, ih, ← add_one_mul (d - 1), Nat.sub_add_cancel hd, pow_succ']
    · rw [Finset.disjoint_left]
      intro A hA1 hA2
      rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
      exact hx (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self x B))

/-- **Total spanning-tree count of `K_{d,d}`**: for every `d ≥ 1`,
`Nat.card (completeBipartiteGraph (Fin d) (Fin d)).SpanningTree = d ^ (2 * d - 2)`. -/
theorem card_spanningTree_completeBipartite (d : ℕ) (hd : 1 ≤ d) :
    Nat.card (completeBipartiteGraph (Fin d) (Fin d)).SpanningTree = d ^ (2 * d - 2) := by
  classical
  have : NeZero d := ⟨by omega⟩
  let nbhd : (completeBipartiteGraph (Fin d) (Fin d)).SpanningTree → Finset (Fin d) :=
    fun T ↦ Finset.univ.filter fun j ↦ T.toSimpleGraph.Adj (Sum.inl 0) (Sum.inr j)
  have hnbhd_set : ∀ T : (completeBipartiteGraph (Fin d) (Fin d)).SpanningTree,
      (T : SimpleGraph (Fin d ⊕ Fin d)).neighborSet (Sum.inl 0) =
        Sum.inr '' ((nbhd T : Finset (Fin d)) : Set (Fin d)) := fun T ↦ by
    ext v
    rcases v with k | j
    · constructor
      · intro hadj
        have hK := T.le hadj
        simp [completeBipartiteGraph] at hK
      · rintro ⟨j, _, h⟩; cases h
    · simp [nbhd]
  have hpart :
      (Finset.univ : Finset (completeBipartiteGraph (Fin d) (Fin d)).SpanningTree).card =
        ∑ N : Finset (Fin d), Nat.card
          { T : (completeBipartiteGraph (Fin d) (Fin d)).SpanningTree //
            (T : SimpleGraph (Fin d ⊕ Fin d)).neighborSet (Sum.inl 0) =
              Sum.inr '' (N : Set (Fin d)) } := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise Finset.univ nbhd]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg Finset.card ?_
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro rfl; exact hnbhd_set T
    · intro hset
      have h1 := (hnbhd_set T).symm.trans hset
      ext j
      constructor
      · intro hj
        have hm : (Sum.inr j : Fin d ⊕ Fin d) ∈
            Sum.inr '' ((nbhd T : Finset (Fin d)) : Set (Fin d)) :=
          ⟨j, Finset.mem_coe.mpr hj, rfl⟩
        rw [h1] at hm
        rcases hm with ⟨j', hj', heq⟩
        exact Sum.inr.inj heq ▸ hj'
      · intro hj
        have hm : (Sum.inr j : Fin d ⊕ Fin d) ∈ Sum.inr '' (N : Set (Fin d)) := ⟨j, hj, rfl⟩
        rw [← h1] at hm
        rcases hm with ⟨j', hj', heq⟩
        exact Sum.inr.inj heq ▸ hj'
  have hmul : d * Nat.card (completeBipartiteGraph (Fin d) (Fin d)).SpanningTree =
      d * d ^ (2 * d - 2) := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hpart, Finset.mul_sum]
    simp_rw [card_spanningTree_completeBipartite_neighbor d]
    rw [← Finset.sum_mul]
    have hinner :
        (∑ N : Finset (Fin d), N.card * (d - 1) ^ (d - N.card)) = d * d ^ (d - 1) := by
      have hcard_sum : ∀ N : Finset (Fin d),
          N.card * (d - 1) ^ (d - N.card) =
            ∑ j : Fin d, if j ∈ N then (d - 1) ^ (d - N.card) else 0 := fun N ↦ by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
      simp_rw [hcard_sum]
      rw [Finset.sum_comm]
      have hfib : ∀ j : Fin d,
          (∑ N : Finset (Fin d), if j ∈ N then (d - 1) ^ (d - N.card) else 0) =
            d ^ (d - 1) := fun j ↦ by
        rw [← Finset.sum_filter]
        let S : Finset (Fin d) := Finset.univ.erase j
        have hS_card : S.card = d - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        rw [← hS_card, ← sum_powerset_sub_card S d hd]
        refine Finset.sum_bij (fun N _ ↦ N.erase j) ?_ ?_ ?_ ?_
        · intro N _
          rw [Finset.mem_powerset]
          intro x hx
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
        · intro N₁ hN₁ N₂ hN₂ heq
          have hj₁ : j ∈ N₁ := (Finset.mem_filter.mp hN₁).2
          have hj₂ : j ∈ N₂ := (Finset.mem_filter.mp hN₂).2
          rw [← Finset.insert_erase hj₁, ← Finset.insert_erase hj₂, heq]
        · intro A hA
          have hjA : j ∉ A := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hA h)).1 rfl
          refine ⟨insert j A,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
            Finset.erase_insert hjA⟩
        · intro N hN
          have hjN : j ∈ N := (Finset.mem_filter.mp hN).2
          have hpos : 1 ≤ N.card := Finset.card_pos.mpr ⟨j, hjN⟩
          rw [Finset.card_erase_of_mem hjN, hS_card]
          congr 1
          omega
      simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hinner, mul_assoc, ← pow_add, show (d - 1) + (d - 1) = 2 * d - 2 by omega]
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

end PencilDeterminant

/-! ### 4. Edge Cases and Concrete Witnesses -/

section Witnesses

/-- Empty-neighborhood sharpness edge case: for every `d ≥ 1` (`[NeZero d]`), no spanning tree of
`K_{d,d}` can have empty neighborhood at `Sum.inl 0`. -/
theorem card_spanningTree_completeBipartite_neighbor_empty (d : ℕ) [NeZero d] :
    Nat.card { T : (completeBipartiteGraph (Fin d) (Fin d)).SpanningTree //
      (T : SimpleGraph (Fin d ⊕ Fin d)).neighborSet (Sum.inl 0) =
        Sum.inr '' ((∅ : Finset (Fin d)) : Set (Fin d)) } = 0 := by
  have h := card_spanningTree_completeBipartite_neighbor d ∅
  simp only [Finset.card_empty, zero_mul] at h
  exact (Nat.mul_eq_zero.mp h).resolve_left (NeZero.ne d)

/-- Degenerate `d = 0` sharpness witness: `K_{0,0}` has no spanning trees (`0 ≠ 0 ^ 0 = 1`),
confirming that `1 ≤ d` in `card_spanningTree_completeBipartite` cannot be dropped. -/
theorem card_spanningTree_completeBipartite_zero :
    Nat.card (completeBipartiteGraph (Fin 0) (Fin 0)).SpanningTree = 0 := by
  have : IsEmpty (completeBipartiteGraph (Fin 0) (Fin 0)).SpanningTree :=
    ⟨fun T ↦ by
      obtain ⟨v⟩ := T.isTree.connected.nonempty
      rcases v with x | y
      · exact Fin.elim0 x
      · exact Fin.elim0 y⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]

/-- Concrete witness for `d = 1`: `K_{1,1}` has `1` spanning tree in total (`1 ^ 0 = 1`),
`1` with `Sum.inl 0`-neighborhood `{Sum.inr 0}`, and `0` with empty neighborhood; moreover
`(completeBipartiteGraph (Fin 1) (Fin 1)).SpanningTree` is nonempty. -/
theorem witness_completeBipartiteTrees_fin_one :
    Nat.card (completeBipartiteGraph (Fin 1) (Fin 1)).SpanningTree = 1 ∧
    Nat.card { T : (completeBipartiteGraph (Fin 1) (Fin 1)).SpanningTree //
      (T : SimpleGraph (Fin 1 ⊕ Fin 1)).neighborSet (Sum.inl 0) =
        Sum.inr '' (({0} : Finset (Fin 1)) : Set (Fin 1)) } = 1 ∧
    Nat.card { T : (completeBipartiteGraph (Fin 1) (Fin 1)).SpanningTree //
      (T : SimpleGraph (Fin 1 ⊕ Fin 1)).neighborSet (Sum.inl 0) =
        Sum.inr '' ((∅ : Finset (Fin 1)) : Set (Fin 1)) } = 0 ∧
    Nonempty (completeBipartiteGraph (Fin 1) (Fin 1)).SpanningTree := by
  have htot : Nat.card (completeBipartiteGraph (Fin 1) (Fin 1)).SpanningTree = 1 := by
    simpa using card_spanningTree_completeBipartite 1 (by omega)
  have h1 : Nat.card { T : (completeBipartiteGraph (Fin 1) (Fin 1)).SpanningTree //
      (T : SimpleGraph (Fin 1 ⊕ Fin 1)).neighborSet (Sum.inl 0) =
        Sum.inr '' (({0} : Finset (Fin 1)) : Set (Fin 1)) } = 1 := by
    simpa using card_spanningTree_completeBipartite_neighbor 1 ({0} : Finset (Fin 1))
  have hne : Nonempty (completeBipartiteGraph (Fin 1) (Fin 1)).SpanningTree :=
    (Nat.card_pos_iff.mp (by omega)).1
  exact ⟨htot, h1, card_spanningTree_completeBipartite_neighbor_empty 1, hne⟩

/-- Concrete witness for `d = 2`: `K_{2,2}` (`C_4`) has `4` spanning trees in total (`2 ^ 2 = 4`),
with `1` tree for each singleton neighborhood (`{0}` or `{1}`), `2` trees for `{0, 1}`
(`Finset.univ`), and `0` for `∅`. -/
theorem witness_completeBipartiteTrees_fin_two :
    Nat.card (completeBipartiteGraph (Fin 2) (Fin 2)).SpanningTree = 4 ∧
    Nat.card { T : (completeBipartiteGraph (Fin 2) (Fin 2)).SpanningTree //
      (T : SimpleGraph (Fin 2 ⊕ Fin 2)).neighborSet (Sum.inl 0) =
        Sum.inr '' (({0} : Finset (Fin 2)) : Set (Fin 2)) } = 1 ∧
    Nat.card { T : (completeBipartiteGraph (Fin 2) (Fin 2)).SpanningTree //
      (T : SimpleGraph (Fin 2 ⊕ Fin 2)).neighborSet (Sum.inl 0) =
        Sum.inr '' (({1} : Finset (Fin 2)) : Set (Fin 2)) } = 1 ∧
    Nat.card { T : (completeBipartiteGraph (Fin 2) (Fin 2)).SpanningTree //
      (T : SimpleGraph (Fin 2 ⊕ Fin 2)).neighborSet (Sum.inl 0) =
        Sum.inr '' ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) } = 2 ∧
    Nat.card { T : (completeBipartiteGraph (Fin 2) (Fin 2)).SpanningTree //
      (T : SimpleGraph (Fin 2 ⊕ Fin 2)).neighborSet (Sum.inl 0) =
        Sum.inr '' ((∅ : Finset (Fin 2)) : Set (Fin 2)) } = 0 := by
  have htot : Nat.card (completeBipartiteGraph (Fin 2) (Fin 2)).SpanningTree = 4 := by
    simpa using card_spanningTree_completeBipartite 2 (by omega)
  have h0 : Nat.card { T : (completeBipartiteGraph (Fin 2) (Fin 2)).SpanningTree //
      (T : SimpleGraph (Fin 2 ⊕ Fin 2)).neighborSet (Sum.inl 0) =
        Sum.inr '' (({0} : Finset (Fin 2)) : Set (Fin 2)) } = 1 := by
    simpa using card_spanningTree_completeBipartite_neighbor_eq 2 (by omega) ({0} : Finset (Fin 2))
  have h1 : Nat.card { T : (completeBipartiteGraph (Fin 2) (Fin 2)).SpanningTree //
      (T : SimpleGraph (Fin 2 ⊕ Fin 2)).neighborSet (Sum.inl 0) =
        Sum.inr '' (({1} : Finset (Fin 2)) : Set (Fin 2)) } = 1 := by
    simpa using card_spanningTree_completeBipartite_neighbor_eq 2 (by omega) ({1} : Finset (Fin 2))
  have h2 : Nat.card { T : (completeBipartiteGraph (Fin 2) (Fin 2)).SpanningTree //
      (T : SimpleGraph (Fin 2 ⊕ Fin 2)).neighborSet (Sum.inl 0) =
        Sum.inr '' ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) } = 2 := by
    simpa using card_spanningTree_completeBipartite_neighbor_eq 2 (by omega)
      (Finset.univ : Finset (Fin 2))
  exact ⟨htot, h0, h1, h2, card_spanningTree_completeBipartite_neighbor_empty 2⟩

end Witnesses

end SimpleGraph
