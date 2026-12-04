/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ReverseSidorenko.GalvinTetali

import PaperLib.Combinatorics.ReverseSidorenko.ListColoring
import PaperLib.Combinatorics.ReverseSidorenko.TriangleFree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Sah–Sawhney–Stoner–Zhao Reverse Sidorenko Pillars and Consequences

This module proves the two reverse Sidorenko pillars of Sah, Sawhney, Stoner, and Zhao
(*Inventiones Mathematicae* **221** (2020), 665–711, Theorems 1.9 and 1.7) from standard Lean
axioms on monomorphic `Fin` carriers alongside base cases, hypothesis-sharpness counterexamples, and
universe-polymorphic consequences:

1. **Base cases and negated-hypothesis sharpness theorems (`\label{prop:rs_pil_sharpness}`)**:
   - Universal `d = 0` reverse Sidorenko equality `SimpleGraph.matrixHomCount_pow_zero_eq` and
     bipartite `q = 2` coloring bound `SimpleGraph.IsBipartite.card_coloring_two_pow_le`.
   - Negated universal statements witnessing that dropping `CliqueFree 3` in the weighted theorem
     (`SimpleGraph.not_forall_matrixHomCount_pow_le_without_cliqueFree_three`) or dropping
     `IsRegularOfDegree d` in the coloring theorem
     (`SimpleGraph.not_forall_card_coloring_pow_le_without_regular`) is mathematically false.
2. **Sah–Sawhney–Stoner–Zhao (2020) reverse Sidorenko pillars (`\label{thm:rs_pil_triangle_free}`,
   `\label{thm:rs_pil_coloring}`)**:
   - `SimpleGraph.sah_sawhney_stoner_zhao_triangleFree_fin`: Theorem 1.9 of Sah–Sawhney–Stoner–Zhao
     (2020) for `d`-regular triangle-free graphs on `Fin n` (`1 ≤ n`, `1 ≤ d`) and nonnegative
     symmetric matrices `W : Matrix (Fin m) (Fin m) ℝ`.
   - `SimpleGraph.sah_sawhney_stoner_zhao_coloring_fin`: Theorem 1.7 of Sah–Sawhney–Stoner–Zhao
     (2020) for proper `q`-colorings (`2 ≤ q`) of `d`-regular graphs on `Fin n` (`1 ≤ n`, `1 ≤ d`).
3. **Universe-polymorphic and normalized-exponent consequences
   (`\label{cor:rs_pil_consequences}`)**:
   - `SimpleGraph.matrixHomCount_pow_le_completeBipartiteGraph_of_cliqueFree_three`,
     `SimpleGraph.matrixHomCount_rpow_le_completeBipartiteGraph_of_cliqueFree_three`,
     `SimpleGraph.natCard_hom_pow_le_completeBipartiteGraph_of_cliqueFree_three`.
   - `SimpleGraph.card_coloring_pow_le_completeBipartiteGraph`,
     `SimpleGraph.card_coloring_rpow_le_completeBipartiteGraph`.

## Main declarations

* `SimpleGraph.matrixHomCount_pow_zero_eq`,
  `SimpleGraph.IsBipartite.card_coloring_two_pow_le`,
  `SimpleGraph.not_forall_matrixHomCount_pow_le_without_cliqueFree_three`,
  `SimpleGraph.not_forall_card_coloring_pow_le_without_regular`
* `SimpleGraph.sah_sawhney_stoner_zhao_triangleFree_fin`,
  `SimpleGraph.sah_sawhney_stoner_zhao_coloring_fin`
* `SimpleGraph.matrixHomCount_pow_le_completeBipartiteGraph_of_cliqueFree_three`,
  `SimpleGraph.matrixHomCount_rpow_le_completeBipartiteGraph_of_cliqueFree_three`,
  `SimpleGraph.natCard_hom_pow_le_completeBipartiteGraph_of_cliqueFree_three`,
  `SimpleGraph.card_coloring_pow_le_completeBipartiteGraph`,
  `SimpleGraph.card_coloring_rpow_le_completeBipartiteGraph`
-/

namespace SimpleGraph

public section PillarSection

/-! ### 1. Base Cases and Sharpness Counterexamples (under standard Lean axioms) -/

section BaseAndSharpness

/-- Degenerate `d = 0` base case under standard Lean axioms: both sides of the cleared-exponent
  reverse Sidorenko
bound equal `1` for every finite graph `H` and matrix `W`. -/
theorem matrixHomCount_pow_zero_eq {U V : Type*} [Fintype U] [Fintype V] (H : SimpleGraph U)
    (W : Matrix V V ℝ) :
    H.matrixHomCount W ^ (2 * 0) =
      (_root_.completeBipartiteGraph (Fin 0) (Fin 0)).matrixHomCount W ^ Fintype.card U := by
  simp [matrixHomCount_of_isEmpty_left]

/-- Standard Lean axioms bipartite `2`-coloring base case: for every finite `d`-regular bipartite
  graph `H`,
`Nat.card (H.Coloring (Fin 2)) ^ (2 * d) ≤ Nat.card (K_{d, d}.Coloring (Fin 2)) ^ |U|`. -/
theorem IsBipartite.card_coloring_two_pow_le {U : Type*} [Fintype U] {H : SimpleGraph U}
    [DecidableRel H.Adj] {d : ℕ} (hbip : H.IsBipartite) (hreg : H.IsRegularOfDegree d) :
    Nat.card (H.Coloring (Fin 2)) ^ (2 * d) ≤
      Nat.card ((_root_.completeBipartiteGraph (Fin d) (Fin d)).Coloring (Fin 2)) ^
        Fintype.card U :=
  hbip.card_coloring_pow_le_completeBipartiteGraph hreg 2

/-- Sharpness (under standard Lean axioms) of `CliqueFree 3`: the weighted reverse Sidorenko
  inequality fails if the
triangle-freeness hypothesis is omitted (`n = 3`, `m = 2`, `d = 2`, `H = K₃`, `W = I₂`). -/
theorem not_forall_matrixHomCount_pow_le_without_cliqueFree_three :
    ¬ (∀ (n m d : ℕ), 1 ≤ n → 1 ≤ d → ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.IsRegularOfDegree d → ∀ (W : Matrix (Fin m) (Fin m) ℝ), W.IsSymm →
          (∀ i j, 0 ≤ W i j) →
            H.matrixHomCount W ^ (2 * d) ≤
              (_root_.completeBipartiteGraph (Fin d) (Fin d)).matrixHomCount W ^ n) := by
  intro hall
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := by
    intro v
    fin_cases v <;> decide
  have hnn : ∀ i j : Fin 2, (0 : ℝ) ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := fun i j ↦ by
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  have hle := hall 3 2 2 (by decide) (by decide) (⊤ : SimpleGraph (Fin 3)) hreg 1
    Matrix.isSymm_one hnn
  have hlt := lt_matrixHomCount_pow_top_fin3_one
  rw [Fintype.card_fin] at hlt
  linarith

/-- Sharpness (under standard Lean axioms) of `IsRegularOfDegree d`: the `q`-coloring reverse
  Sidorenko inequality
fails if `d`-regularity is omitted, even for bipartite triangle-free graphs and `q = 2`. -/
theorem not_forall_card_coloring_pow_le_without_regular :
    ¬ (∀ (n d q : ℕ), 1 ≤ n → 1 ≤ d → 2 ≤ q → ∀ (H : SimpleGraph (Fin n)),
        H.IsBipartite → H.CliqueFree 3 →
          Nat.card (H.Coloring (Fin q)) ^ (2 * d) ≤
            Nat.card ((_root_.completeBipartiteGraph (Fin d) (Fin d)).Coloring (Fin q)) ^ n) := by
  intro hall
  obtain ⟨H, hbip, htri, hlt1, _⟩ := exists_isBipartite_coloring_card_pow_gt
  have hle := hall 3 1 2 (by decide) (by decide) (by decide) H hbip htri
  rw [Fintype.card_fin] at hlt1
  omega

end BaseAndSharpness

/-! ### 2. The Sah–Sawhney–Stoner–Zhao (2020) Reverse Sidorenko Pillars -/

/-- **Sah–Sawhney–Stoner–Zhao Weighted Triangle-Free Reverse Sidorenko Theorem** (Sah, Sawhney,
Stoner, and Zhao, *Invent. Math.* **221** (2020), 665–711): for every `d`-regular triangle-free
simple graph `H` on `Fin n` (`1 ≤ n`, `1 ≤ d`) and every symmetric matrix
`W : Matrix (Fin m) (Fin m) ℝ` with nonnegative entries,
`H.matrixHomCount W ^ (2 * d) ≤ (completeBipartiteGraph (Fin d) (Fin d)).matrixHomCount W ^ n`. -/
theorem sah_sawhney_stoner_zhao_triangleFree_fin
    {n m d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree d) (htri : H.CliqueFree 3)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW_symm : W.IsSymm) (hW_nn : ∀ i j, 0 ≤ W i j) :
    H.matrixHomCount W ^ (2 * d) ≤
      (_root_.completeBipartiteGraph (Fin d) (Fin d)).matrixHomCount W ^ n := by
  let _ := hn; let _ := hd
  simpa using H.isRegularOfDegree_matrixHomCount_pow_le_of_cliqueFree_three hreg htri hW_symm hW_nn

/-- **Sah–Sawhney–Stoner–Zhao Coloring Reverse Sidorenko Theorem** (Sah, Sawhney, Stoner, and
Zhao, *Invent. Math.* **221** (2020), 665–711): for every `d`-regular simple graph `H` on `Fin n`
(`1 ≤ n`, `1 ≤ d`) and every integer `q ≥ 2`,
`Nat.card (H.Coloring (Fin q)) ^ (2 * d) ≤ Nat.card (K_{d, d}.Coloring (Fin q)) ^ n`. -/
theorem sah_sawhney_stoner_zhao_coloring_fin
    {n d q : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hq : 2 ≤ q)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree d) :
    Nat.card (H.Coloring (Fin q)) ^ (2 * d) ≤
      Nat.card ((_root_.completeBipartiteGraph (Fin d) (Fin d)).Coloring (Fin q)) ^ n := by
  let _ := hn; let _ := hd; let _ := hq
  simpa using H.isRegularOfDegree_card_coloring_pow_le (Ω := Fin q) hreg

/-! ### 3. Universe-Polymorphic and Normalized-Exponent Consequences -/

section Corollaries

universe u v

/-- Universe-polymorphic Sah–Sawhney–Stoner–Zhao weighted triangle-free reverse Sidorenko
inequality on arbitrary finite types `U : Type u`, `V : Type v` and all degrees `d : ℕ`. -/
theorem matrixHomCount_pow_le_completeBipartiteGraph_of_cliqueFree_three
    {U : Type u} {V : Type v} [Fintype U] [Fintype V]
    {H : SimpleGraph U} [DecidableRel H.Adj] {d : ℕ}
    (hreg : H.IsRegularOfDegree d) (htri : H.CliqueFree 3)
    {W : Matrix V V ℝ} (hW_symm : W.IsSymm) (hW_nn : ∀ x y, 0 ≤ W x y) :
    H.matrixHomCount W ^ (2 * d) ≤
      (_root_.completeBipartiteGraph (Fin d) (Fin d)).matrixHomCount W ^ Fintype.card U := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [matrixHomCount_of_isEmpty_left]
  · rcases isEmpty_or_nonempty U with hU | hU
    · simp
    · let n := Fintype.card U
      let m := Fintype.card V
      have hn : 1 ≤ n := Fintype.card_pos
      let eU : Fin n ≃ U := (Fintype.equivFin U).symm
      let eV : Fin m ≃ V := (Fintype.equivFin V).symm
      let H' : SimpleGraph (Fin n) := H.comap eU
      let isoH : H' ≃g H :=
        { toEquiv := eU
          map_rel_iff' := .rfl }
      have hreg' : H'.IsRegularOfDegree d := by
        intro i
        rw [← card_neighborSet_eq_degree, ← hreg (eU i), ← card_neighborSet_eq_degree]
        exact Fintype.card_congr (isoH.mapNeighborSet i)
      have htri' : H'.CliqueFree 3 := by
        intro s ⟨hcl, hcard⟩
        refine htri (s.map eU.toEmbedding) ⟨?_, by rw [Finset.card_map, hcard]⟩
        intro x hx y hy hne
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
        exact hcl hi hj fun h ↦ hne (congrArg eU h)
      let W' : Matrix (Fin m) (Fin m) ℝ := W.submatrix eV eV
      have hW'_symm : W'.IsSymm := Matrix.IsSymm.submatrix hW_symm eV
      have hW'_nn : ∀ i j, 0 ≤ W' i j := fun i j ↦ hW_nn (eV i) (eV j)
      have hfin := sah_sawhney_stoner_zhao_triangleFree_fin hn hd H' hreg' htri' W' hW'_symm hW'_nn
      have hH_eq : H'.matrixHomCount W' = H.matrixHomCount W :=
        matrixHomCount_congr isoH eV W
      have hK_eq :
          (_root_.completeBipartiteGraph (Fin d) (Fin d)).matrixHomCount W' =
            (_root_.completeBipartiteGraph (Fin d) (Fin d)).matrixHomCount W :=
        matrixHomCount_congr Iso.refl eV W
      rwa [hH_eq, hK_eq] at hfin

/-- Normalized-exponent Sah–Sawhney–Stoner–Zhao weighted triangle-free reverse Sidorenko inequality:
for every nonempty finite `d`-regular triangle-free graph `H` (`1 ≤ d`) and nonnegative symmetric
matrix `W`, `(H.matrixHomCount W) ^ (1 / |U|) ≤ (hom(K_{d, d}, W)) ^ (1 / (2d))`. -/
theorem matrixHomCount_rpow_le_completeBipartiteGraph_of_cliqueFree_three
    {U : Type u} {V : Type v} [Fintype U] [Nonempty U] [Fintype V]
    {H : SimpleGraph U} [DecidableRel H.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hreg : H.IsRegularOfDegree d) (htri : H.CliqueFree 3)
    {W : Matrix V V ℝ} (hW_symm : W.IsSymm) (hW_nn : ∀ x y, 0 ≤ W x y) :
    (H.matrixHomCount W) ^ (1 / (Fintype.card U : ℝ)) ≤
      ((_root_.completeBipartiteGraph (Fin d) (Fin d)).matrixHomCount W) ^ (1 / (2 * d : ℝ)) := by
  have hpow := matrixHomCount_pow_le_completeBipartiteGraph_of_cliqueFree_three hreg htri hW_symm
    hW_nn
  have hn_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have h2d_pos : (0 : ℝ) < 2 * d := by positivity
  have hexp_nn : (0 : ℝ) ≤ 1 / ((2 * d : ℝ) * (Fintype.card U : ℝ)) := by positivity
  have hZ_nn : 0 ≤ H.matrixHomCount W := H.matrixHomCount_nonneg hW_nn
  have hK_nn : 0 ≤ (_root_.completeBipartiteGraph (Fin d) (Fin d)).matrixHomCount W :=
    matrixHomCount_nonneg _ hW_nn
  have hrpow := Real.rpow_le_rpow (pow_nonneg hZ_nn _) hpow hexp_nn
  rw [← Real.rpow_natCast, ← Real.rpow_mul hZ_nn, ← Real.rpow_natCast, ← Real.rpow_mul hK_nn]
    at hrpow
  have h1 : ((2 * d : ℕ) : ℝ) * (1 / ((2 * d : ℝ) * (Fintype.card U : ℝ))) =
      1 / (Fintype.card U : ℝ) := by
    push_cast
    field_simp [h2d_pos.ne', hn_pos.ne']
  have h2 : (Fintype.card U : ℝ) * (1 / ((2 * d : ℝ) * (Fintype.card U : ℝ))) =
      1 / (2 * d : ℝ) := by
    field_simp [h2d_pos.ne', hn_pos.ne']
  rwa [h1, h2] at hrpow

/-- Unweighted simple-graph homomorphism specialization of the Sah–Sawhney–Stoner–Zhao
triangle-free theorem: `Nat.card (H →g G) ^ (2 * d) ≤ Nat.card (K_{d, d} →g G) ^ |U|`. -/
theorem natCard_hom_pow_le_completeBipartiteGraph_of_cliqueFree_three
    {U : Type u} {V : Type v} [Fintype U] [Finite V]
    {H : SimpleGraph U} [DecidableRel H.Adj] {d : ℕ}
    (hreg : H.IsRegularOfDegree d) (htri : H.CliqueFree 3) (G : SimpleGraph V) :
    Nat.card (H →g G) ^ (2 * d) ≤
      Nat.card (_root_.completeBipartiteGraph (Fin d) (Fin d) →g G) ^ Fintype.card U := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hW_nn : ∀ x y : V, (0 : ℝ) ≤ G.adjMatrix ℝ x y := fun x y ↦ by
    rw [adjMatrix_apply]
    split_ifs <;> norm_num
  have hreal := matrixHomCount_pow_le_completeBipartiteGraph_of_cliqueFree_three hreg htri
    G.isSymm_adjMatrix hW_nn
  rw [matrixHomCount_adjMatrix_eq_natCard_hom, matrixHomCount_adjMatrix_eq_natCard_hom,
    ← Nat.cast_pow, ← Nat.cast_pow] at hreal
  exact Nat.cast_le.mp hreal

/-- Universe-polymorphic Sah–Sawhney–Stoner–Zhao proper `q`-coloring reverse Sidorenko inequality
for all finite `d`-regular simple graphs `H` (`d : ℕ`) and all `q : ℕ`. -/
theorem card_coloring_pow_le_completeBipartiteGraph
    {U : Type u} [Fintype U] {H : SimpleGraph U} [DecidableRel H.Adj]
    {d : ℕ} (hreg : H.IsRegularOfDegree d) (q : ℕ) :
    Nat.card (H.Coloring (Fin q)) ^ (2 * d) ≤
      Nat.card ((_root_.completeBipartiteGraph (Fin d) (Fin d)).Coloring (Fin q)) ^
        Fintype.card U := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rcases isEmpty_or_nonempty U with hU | hU
    · simp
    · let u₀ : U := Classical.arbitrary U
      have hdeg : (H.neighborFinset u₀).Nonempty := Finset.card_pos.mp (by
        rw [H.card_neighborFinset_eq_degree u₀, hreg u₀]; omega)
      rcases hdeg with ⟨v₀, hv₀⟩
      have hadj : H.Adj u₀ v₀ := (H.mem_neighborFinset u₀ v₀).mp hv₀
      rcases q with _ | _ | q
      · have : IsEmpty (H.Coloring (Fin 0)) := ⟨fun c ↦ (c u₀).elim0⟩
        rw [Nat.card_of_isEmpty, zero_pow (by omega)]
        exact Nat.zero_le _
      · have : IsEmpty (H.Coloring (Fin 1)) :=
          ⟨fun c ↦ c.valid hadj (Subsingleton.elim (c u₀) (c v₀))⟩
        rw [Nat.card_of_isEmpty, zero_pow (by omega)]
        exact Nat.zero_le _
      · let n := Fintype.card U
        have hn : 1 ≤ n := Fintype.card_pos
        have hq : 2 ≤ q + 2 := by omega
        let eU : Fin n ≃ U := (Fintype.equivFin U).symm
        let H' : SimpleGraph (Fin n) := H.comap eU
        let isoH : H' ≃g H :=
          { toEquiv := eU
            map_rel_iff' := .rfl }
        have hreg' : H'.IsRegularOfDegree d := by
          intro i
          rw [← card_neighborSet_eq_degree, ← hreg (eU i), ← card_neighborSet_eq_degree]
          exact Fintype.card_congr (isoH.mapNeighborSet i)
        have hfin := sah_sawhney_stoner_zhao_coloring_fin hn hd hq H' hreg'
        rwa [Nat.card_congr isoH.coloringEquiv] at hfin

/-- Normalized-exponent Sah–Sawhney–Stoner–Zhao proper `q`-coloring reverse Sidorenko inequality:
for every nonempty finite `d`-regular simple graph `H` (`1 ≤ d`) and every `q : ℕ`,
`(c_q(H) : ℝ) ^ (1 / |U|) ≤ (c_q(K_{d, d}) : ℝ) ^ (1 / (2d))`. -/
theorem card_coloring_rpow_le_completeBipartiteGraph
    {U : Type u} [Fintype U] [Nonempty U] {H : SimpleGraph U} [DecidableRel H.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hreg : H.IsRegularOfDegree d) (q : ℕ) :
    (Nat.card (H.Coloring (Fin q)) : ℝ) ^ (1 / (Fintype.card U : ℝ)) ≤
      (Nat.card ((_root_.completeBipartiteGraph (Fin d) (Fin d)).Coloring (Fin q)) : ℝ) ^
        (1 / (2 * d : ℝ)) := by
  have hpow :
      (Nat.card (H.Coloring (Fin q)) : ℝ) ^ (2 * d) ≤
        (Nat.card ((_root_.completeBipartiteGraph (Fin d) (Fin d)).Coloring (Fin q)) : ℝ) ^
          Fintype.card U := by
    exact_mod_cast card_coloring_pow_le_completeBipartiteGraph hreg q
  have hn_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have h2d_pos : (0 : ℝ) < 2 * d := by positivity
  have hexp_nn : (0 : ℝ) ≤ 1 / ((2 * d : ℝ) * (Fintype.card U : ℝ)) := by positivity
  have h1_nn : (0 : ℝ) ≤ Nat.card (H.Coloring (Fin q)) := Nat.cast_nonneg _
  have h2_nn :
      (0 : ℝ) ≤ Nat.card ((_root_.completeBipartiteGraph (Fin d) (Fin d)).Coloring (Fin q)) :=
    Nat.cast_nonneg _
  have hrpow := Real.rpow_le_rpow (pow_nonneg h1_nn _) hpow hexp_nn
  rw [← Real.rpow_natCast, ← Real.rpow_mul h1_nn, ← Real.rpow_natCast, ← Real.rpow_mul h2_nn]
    at hrpow
  have he1 : ((2 * d : ℕ) : ℝ) * (1 / ((2 * d : ℝ) * (Fintype.card U : ℝ))) =
      1 / (Fintype.card U : ℝ) := by
    push_cast
    field_simp [h2d_pos.ne', hn_pos.ne']
  have he2 : (Fintype.card U : ℝ) * (1 / ((2 * d : ℝ) * (Fintype.card U : ℝ))) =
      1 / (2 * d : ℝ) := by
    field_simp [h2d_pos.ne', hn_pos.ne']
  rwa [he1, he2] at hrpow

end Corollaries

end PillarSection

end SimpleGraph
