module

public import PaperLib.Combinatorics.MatrixTree.SpectralKirchhoff

/-!
# Cayley's Formula and the Spanning-Tree Upper Bound

Establishes monotonicity of the unweighted spanning-tree count `SimpleGraph.spanningTreeCount`
under subgraph inclusion on finite vertex types, proves Cayley's exact formula
`(⊤ : SimpleGraph (Fin k)).spanningTreeCount = k ^ (k - 2)` for `2 ≤ k` (together with the
degenerate cases `k = 0` and `k = 1`) via Temperley's rank-one perturbation determinant
`SimpleGraph.det_lapMatrix_add_const`, and deduces Cayley's upper bound
`G.spanningTreeCount ≤ (Fintype.card V) ^ (Fintype.card V - 2)` for every finite simple graph
on at least two vertices.

## Main declarations

- **Subgraph monotonicity and isomorphism transport**: `SimpleGraph.spanningTreeCount_mono`,
  `SimpleGraph.spanningTreeCount_le_top`.
- **Cayley's formula on complete graphs**: `SimpleGraph.spanningTreeCount_top_zero`,
  `SimpleGraph.spanningTreeCount_top_one`, `SimpleGraph.spanningTreeCount_top`,
  `SimpleGraph.spanningTreeCount_top_eq`, `SimpleGraph.spanningTreeCount_top_card`,
  `SimpleGraph.spanningTreeCount_le_card_pow`.
- **Concrete witnesses**: `SimpleGraph.spanningTreeCount_top_fin_two`,
  `SimpleGraph.spanningTreeCount_top_fin_four`, `SimpleGraph.spanningTreeCount_bot_fin_three`,
  `SimpleGraph.spanningTreeCount_bot_lt_top_fin_three`,
  `SimpleGraph.spanningTreeCount_le_fin_three`.
-/

public section

open Matrix

namespace SimpleGraph

/-! ### 1. Monotonicity of the Spanning-Tree Count -/

section Monotonicity

/-- On a finite vertex type `V`, the spanning-tree count is monotone with respect to subgraph
inclusion: if `G ≤ H`, then `G.spanningTreeCount ≤ H.spanningTreeCount`. -/
theorem spanningTreeCount_mono {V : Type*} [Finite V] {G H : SimpleGraph V} (h : G ≤ H) :
    G.spanningTreeCount ≤ H.spanningTreeCount := by
  have : Fintype V := Fintype.ofFinite V
  rw [spanningTreeCount_eq_fintype_card, spanningTreeCount_eq_fintype_card]
  refine Fintype.card_le_of_injective (fun T ↦ ⟨T.toSimpleGraph, T.le.trans h, T.isTree⟩) ?_
  intro T₁ T₂ hT
  exact SpanningTree.ext (congrArg (fun T : H.SpanningTree ↦ T.toSimpleGraph) hT)

/-- Every simple graph on a finite vertex type `V` has at most as many spanning trees as the
complete graph `⊤` on `V`. -/
theorem spanningTreeCount_le_top {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.spanningTreeCount ≤ (⊤ : SimpleGraph V).spanningTreeCount :=
  spanningTreeCount_mono le_top

end Monotonicity

/-! ### 2. Cayley's Formula and the Spanning-Tree Upper Bound -/

section Cayley

/-- The complete graph on `Fin 0` has `0` spanning trees. -/
theorem spanningTreeCount_top_zero : (⊤ : SimpleGraph (Fin 0)).spanningTreeCount = 0 :=
  spanningTreeCount_of_isEmpty (⊤ : SimpleGraph (Fin 0))

/-- The complete graph on `Fin 1` has `1` spanning tree. -/
theorem spanningTreeCount_top_one : (⊤ : SimpleGraph (Fin 1)).spanningTreeCount = 1 := by
  have htop : (⊤ : SimpleGraph (Fin 1)) = pathGraph 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [htop, spanningTreeCount_pathGraph (le_refl 1)]

/-- **Cayley's Formula**: for every integer `k ≥ 2`, the complete graph `⊤` on `Fin k` has
`k ^ (k - 2)` spanning trees. -/
theorem spanningTreeCount_top (k : ℕ) (hk : 2 ≤ k) :
    (⊤ : SimpleGraph (Fin k)).spanningTreeCount = k ^ (k - 2) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hmat :
      ((⊤ : SimpleGraph (Fin k)).lapMatrix ℤ + Matrix.of fun _ _ ↦ (1 : ℤ)) =
        (k : ℤ) • (1 : Matrix (Fin k) (Fin k) ℤ) := by
    rw [lapMatrix_top]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.natCast_apply]
    · simp [Matrix.natCast_apply, hij]
  have hdet :
      ((⊤ : SimpleGraph (Fin k)).lapMatrix ℤ + Matrix.of fun _ _ ↦ (1 : ℤ)).det =
        (k : ℤ) ^ k := by
    rw [hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have htemp :=
    det_lapMatrix_add_const (R := ℤ) (⊤ : SimpleGraph (Fin k)) (1 : ℤ)
  rw [Fintype.card_fin, mul_one, hdet] at htemp
  have hpow : (k : ℤ) ^ k = (k : ℤ) ^ 2 * (k : ℤ) ^ (k - 2) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have hk2_ne : (k : ℤ) ^ 2 ≠ 0 := by positivity
  have hcast :
      ((⊤ : SimpleGraph (Fin k)).spanningTreeCount : ℤ) = ((k ^ (k - 2) : ℕ) : ℤ) := by
    apply mul_left_cancel₀ hk2_ne
    calc
      (k : ℤ) ^ 2 * ((⊤ : SimpleGraph (Fin k)).spanningTreeCount : ℤ)
          = (k : ℤ) ^ k := htemp.symm
      _ = (k : ℤ) ^ 2 * (k : ℤ) ^ (k - 2) := hpow
      _ = (k : ℤ) ^ 2 * ((k ^ (k - 2) : ℕ) : ℤ) := by push_cast; rfl
  exact Int.ofNat.inj hcast

/-- Complete evaluation of `(⊤ : SimpleGraph (Fin k)).spanningTreeCount` for all `k : ℕ`,
covering the degenerate cases `k = 0` (`0`) and `k = 1` (`1`) as well as `k ≥ 2` (`k ^ (k - 2)`).
-/
theorem spanningTreeCount_top_eq (k : ℕ) :
    (⊤ : SimpleGraph (Fin k)).spanningTreeCount =
      if k = 0 then 0 else if k = 1 then 1 else k ^ (k - 2) := by
  rcases k with _ | _ | k
  · simp
  · simp [spanningTreeCount_top_one]
  · simp [spanningTreeCount_top (k + 2) (by omega)]

/-- Complete evaluation of `(⊤ : SimpleGraph V).spanningTreeCount` on an arbitrary finite vertex
type `V` in terms of `Fintype.card V`. -/
theorem spanningTreeCount_top_card {V : Type*} [Fintype V] :
    (⊤ : SimpleGraph V).spanningTreeCount =
      if Fintype.card V = 0 then 0
      else if Fintype.card V = 1 then 1
      else (Fintype.card V) ^ (Fintype.card V - 2) := by
  let iso : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    { toEquiv := Fintype.equivFin V
      map_rel_iff' := by simp }
  rw [iso.spanningTreeCount_eq, spanningTreeCount_top_eq]

/-- **Cayley's Spanning-Tree Upper Bound**: every simple graph `G` on a finite vertex type
`V` with `2 ≤ Fintype.card V` has at most `(Fintype.card V) ^ (Fintype.card V - 2)` spanning
trees. -/
theorem spanningTreeCount_le_card_pow {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) :
    G.spanningTreeCount ≤ (Fintype.card V) ^ (Fintype.card V - 2) := by
  refine le_trans (spanningTreeCount_le_top G) ?_
  rw [spanningTreeCount_top_card]
  have h0 : Fintype.card V ≠ 0 := by omega
  have h1 : Fintype.card V ≠ 1 := by omega
  simp [h0, h1]

end Cayley

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- The complete graph on `Fin 2` has `1` spanning tree (`2 ^ (2 - 2) = 1`). -/
theorem spanningTreeCount_top_fin_two : (⊤ : SimpleGraph (Fin 2)).spanningTreeCount = 1 := by
  simpa using spanningTreeCount_top 2 (le_refl 2)

/-- The complete graph on `Fin 4` has `16` spanning trees (`4 ^ (4 - 2) = 16`). -/
theorem spanningTreeCount_top_fin_four : (⊤ : SimpleGraph (Fin 4)).spanningTreeCount = 16 := by
  simpa using spanningTreeCount_top 4 (by decide)

/-- The edgeless graph `⊥` on `Fin 3` is disconnected and has `0` spanning trees. -/
theorem spanningTreeCount_bot_fin_three : (⊥ : SimpleGraph (Fin 3)).spanningTreeCount = 0 := by
  refine spanningTreeCount_of_not_connected fun h ↦ ?_
  have h01 : (⊥ : SimpleGraph (Fin 3)).Reachable 0 1 := h 0 1
  rw [reachable_bot] at h01
  exact absurd h01 (by decide)

/-- On `Fin 3`, the edgeless graph `⊥` has strictly fewer spanning trees than the complete graph
`⊤` (`0 < 3`). -/
theorem spanningTreeCount_bot_lt_top_fin_three :
    (⊥ : SimpleGraph (Fin 3)).spanningTreeCount <
      (⊤ : SimpleGraph (Fin 3)).spanningTreeCount := by
  rw [spanningTreeCount_bot_fin_three, spanningTreeCount_top_fin_three]
  decide

/-- Every simple graph on `Fin 3` has at most `3` spanning trees. -/
theorem spanningTreeCount_le_fin_three (G : SimpleGraph (Fin 3)) : G.spanningTreeCount ≤ 3 := by
  simpa using spanningTreeCount_le_card_pow G (by decide)

end Witnesses

end SimpleGraph
