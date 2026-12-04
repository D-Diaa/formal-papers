module

public import PaperLib.Combinatorics.MinDegreeThreshold.Conjectures

import PaperLib.Combinatorics.MinDegreeThreshold.BipartiteRemoval
import PaperLib.Combinatorics.MinDegreeThreshold.BipartiteSupersaturation
import PaperLib.Combinatorics.MinDegreeThreshold.CliqueRemovalThreshold
import PaperLib.Combinatorics.SimpleGraph.MinDegreeThreshold.OddCycleRemoval
import PaperLib.Combinatorics.SimpleGraph.MinDegreeThreshold.CodegreeCycleHom
import PaperLib.Combinatorics.SimpleGraph.MinDegreeThreshold.LinearRemovalUpper
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Minimum-Degree Removal and Second-Order Codegree Pillars

This module proves Alon's (2002) bipartite characterization of unrestricted polynomial graph
removal, the Gishboliner–Jin–Sudakov (2024) odd-cycle polynomial removal threshold theorem, the
Gishboliner–Jin–Sudakov (2024) three-case linear removal threshold classification for
`3`-chromatic graphs, the second-order non-edge codegree `C_5`-homomorphism theorem of
Wang–Yang–Zhao, and their consequences (strict five-cycle threshold separation and Häggkvist's
`3n / 8` theorem), together with base-case and hypothesis-sharpness theorems, ALL unconditionally
under standard Lean axioms:

1. **Alon's bipartite polynomial removal theorem, base cases, and sharpness witnesses**:
   - `PaperLib.SimpleGraph.alon_isPolyRemovalAdmissible_zero_iff_colorable_two`: Alon (2002)
     bipartite characterization `H.IsPolyRemovalAdmissible 0 ↔ H.Colorable 2` for every finite
     simple graph `H` on a nonempty vertex set, with immediate threshold consequence
     `PaperLib.SimpleGraph.polyRemovalThreshold_eq_zero_of_colorable_two` and `K_2` special case
     `PaperLib.SimpleGraph.isPolyRemovalAdmissible_zero_top_fin_two`.
   - `PaperLib.SimpleGraph.polyRemovalThreshold_cycleGraph_three` and
     `PaperLib.SimpleGraph.polyRemovalThreshold_cycleGraph_one`: base case `k = 1` (`C_3`) and
     `k = 0` (`C_1`) hypothesis-sharpness witness for `gjs_polyRemovalThreshold_cycleGraph`.
   - `PaperLib.SimpleGraph.linRemovalThreshold_top_fin_three_eq_gjsValue` and
     `PaperLib.SimpleGraph.linRemovalThreshold_top_fin_two_ne_gjsValue`: base case `H = K_3` and
     chromatic-number sharpness witness `H = K_2` for
     `gjs_linRemovalThreshold_of_chromaticNumber_eq_three`.
   - `PaperLib.SimpleGraph.nonempty_hom_cycleGraph_five_of_colorable_two`,
     `PaperLib.SimpleGraph.minNonEdgeCodegree_andrasfaiGraph_three`, and
     `PaperLib.SimpleGraph.isEmpty_hom_andrasfaiGraph_three_cycleGraph_five`: bipartite homomorphism
     base case (together with an unnamed `cycleGraph 5` non-bipartite witness `example`) and
     `8`-vertex Andrásfai graph `Γ_3` sharpness counterexample showing that the strict inequality
     `> n / 8` in `wangYangZhao_nonempty_hom_cycleGraph_five` cannot be relaxed to `≥ n / 8`.
2. **Removal and codegree theorems proved unconditionally under standard Lean axioms**:
   - `PaperLib.SimpleGraph.gjs_polyRemovalThreshold_cycleGraph`: Gishboliner–Jin–Sudakov (2024)
     polynomial removal threshold `1 / (2k + 1)` of every odd cycle `C_{2k + 1}` (`k ≥ 1`), proved
     unconditionally from `PaperLib.SimpleGraph.polyRemovalThreshold_cycleGraph_eq`.
   - `PaperLib.SimpleGraph.gjs_linRemovalThreshold_of_chromaticNumber_eq_three`:
     Gishboliner–Jin–Sudakov (2024) three-case linear removal threshold of `3`-chromatic finite
     graphs, proved unconditionally from
     `PaperLib.SimpleGraph.linRemovalThreshold_eq_gjsThreeChromaticLinRemovalValue`.
   - `PaperLib.SimpleGraph.wangYangZhao_nonempty_hom_cycleGraph_five`: every `K_3`-free graph `G` on
     `Fin n` with `HasMinNonEdgeCodegreeGt G (n / 8)` admits a homomorphism to `cycleGraph 5`,
     proved unconditionally from
     `PaperLib.SimpleGraph.nonempty_hom_cycleGraph_five_of_commonNeighbors_gt`.
3. **Consequences under standard Lean axioms**:
   - `PaperLib.SimpleGraph.haggkvist_of_wangYangZhao`: unconditional deduction of Häggkvist's
     `3n / 8` `C_5`-homomorphism theorem from `wangYangZhao_nonempty_hom_cycleGraph_five`.
   - `PaperLib.SimpleGraph.polyRemovalThreshold_lt_linRemovalThreshold_cycleGraph_five`: strict
     separation `δ_{poly-rem}(C_5) = 1 / 5 < 1 / 4 = δ_{lin-rem}(C_5)`.

## Main declarations

- `PaperLib.SimpleGraph.alon_isPolyRemovalAdmissible_zero_iff_colorable_two`,
  `PaperLib.SimpleGraph.polyRemovalThreshold_eq_zero_of_colorable_two`,
  `PaperLib.SimpleGraph.isPolyRemovalAdmissible_zero_top_fin_two`.
- `PaperLib.SimpleGraph.polyRemovalThreshold_cycleGraph_three`,
  `PaperLib.SimpleGraph.polyRemovalThreshold_cycleGraph_one`,
  `PaperLib.SimpleGraph.linRemovalThreshold_top_fin_three_eq_gjsValue`,
  `PaperLib.SimpleGraph.linRemovalThreshold_top_fin_two_ne_gjsValue`,
  `PaperLib.SimpleGraph.nonempty_hom_cycleGraph_five_of_colorable_two`,
  `PaperLib.SimpleGraph.minNonEdgeCodegree_andrasfaiGraph_three`,
  `PaperLib.SimpleGraph.isEmpty_hom_andrasfaiGraph_three_cycleGraph_five`.
- `PaperLib.SimpleGraph.wangYangZhao_nonempty_hom_cycleGraph_five`,
  `PaperLib.SimpleGraph.haggkvist_of_wangYangZhao`.
- `PaperLib.SimpleGraph.gjs_polyRemovalThreshold_cycleGraph`,
  `PaperLib.SimpleGraph.gjs_linRemovalThreshold_of_chromaticNumber_eq_three`.
- `PaperLib.SimpleGraph.polyRemovalThreshold_lt_linRemovalThreshold_cycleGraph_five`.
-/

public section

open scoped Finset
open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Alon's Bipartite Characterization, Base Cases, Sharpness, and Codegree Homomorphisms -/

section StandardLeanAxioms

/-- **Alon's bipartite characterization of polynomial graph removal**
(Alon, *Random Structures Algorithms* **21** (2002), 359–370): for every finite simple graph
`H` on a nonempty vertex set, `0` is polynomial-removal admissible for `H` if and only if `H` is
`2`-colorable (bipartite). -/
theorem alon_isPolyRemovalAdmissible_zero_iff_colorable_two {W : Type*} [Fintype W]
    [Nonempty W] (H : SimpleGraph W) :
    H.IsPolyRemovalAdmissible 0 ↔ H.Colorable 2 :=
  ⟨fun h ↦ by_contra fun hnc ↦ not_isPolyRemovalAdmissible_zero_of_not_colorable_two hnc h,
    isPolyRemovalAdmissible_zero_of_colorable_two⟩

/-- Every `2`-colorable finite graph `H` on a nonempty vertex set has polynomial removal threshold
`0`. -/
theorem polyRemovalThreshold_eq_zero_of_colorable_two {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} (hc : H.Colorable 2) :
    H.polyRemovalThreshold = 0 :=
  le_antisymm
    (csInf_le H.bddBelow_isPolyRemovalAdmissible
      ((alon_isPolyRemovalAdmissible_zero_iff_colorable_two H).mpr hc))
    H.polyRemovalThreshold_nonneg

/-- Direct `K_2` (`⊤ : SimpleGraph (Fin 2)`) instance of Alon's bipartite polynomial removal
theorem: `0` is polynomial-removal admissible for `K_2`. -/
theorem isPolyRemovalAdmissible_zero_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsPolyRemovalAdmissible 0 :=
  (isPopularEdgeAdmissible_zero_top_fin_two.isLinRemovalAdmissible
    ⟨s(0, 1), by simp⟩).isPolyRemovalAdmissible

/-- Base case `k = 1` (`C_3`) of `gjs_polyRemovalThreshold_cycleGraph` under standard Lean axioms:
`(cycleGraph 3).polyRemovalThreshold = 1 / 3`. -/
theorem polyRemovalThreshold_cycleGraph_three :
    (cycleGraph 3).polyRemovalThreshold = 1 / 3 := by
  rw [cycleGraph_three_eq_top]
  exact polyRemovalThreshold_top_fin_three

/-- Hypothesis-sharpness witness at `k = 0` (`C_1`) for `gjs_polyRemovalThreshold_cycleGraph`:
`(cycleGraph 1).polyRemovalThreshold = 0` (rather than `1 / (2 * 0 + 1) = 1`), showing that `1 ≤ k`
cannot be dropped. -/
theorem polyRemovalThreshold_cycleGraph_one :
    (cycleGraph 1).polyRemovalThreshold = 0 := by
  apply polyRemovalThreshold_eq_zero_of_colorable_two
  exact ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) fun {u v} huv ↦ absurd (Subsingleton.elim u v)
    ((cycleGraph 1).ne_of_adj huv)⟩

/-- Base case `H = K_3` (`⊤ : SimpleGraph (Fin 3)`) of
`gjs_linRemovalThreshold_of_chromaticNumber_eq_three` under standard Lean axioms. -/
theorem linRemovalThreshold_top_fin_three_eq_gjsValue :
    (⊤ : SimpleGraph (Fin 3)).linRemovalThreshold =
      gjsThreeChromaticLinRemovalValue (⊤ : SimpleGraph (Fin 3)) := by
  have hlin := linRemovalThreshold_top_fin_eq (r := 3) (by decide)
  norm_num at hlin
  rw [hlin, gjsThreeChromaticLinRemovalValue_top_fin_three]

/-- Hypothesis-sharpness witness on `H = K_2` (`χ(K_2) = 2 ≠ 3`) for
`gjs_linRemovalThreshold_of_chromaticNumber_eq_three`: `(⊤ : SimpleGraph (Fin 2))` has linear
removal threshold `0` whereas `gjsThreeChromaticLinRemovalValue` is strictly positive, so the
hypothesis `H.chromaticNumber = 3` cannot be dropped. -/
theorem linRemovalThreshold_top_fin_two_ne_gjsValue :
    (⊤ : SimpleGraph (Fin 2)).linRemovalThreshold ≠
      gjsThreeChromaticLinRemovalValue (⊤ : SimpleGraph (Fin 2)) := by
  rw [linRemovalThreshold_top_fin_two, gjsThreeChromaticLinRemovalValue_def]
  split_ifs <;> norm_num

/-- Base case under standard Lean axioms for `wangYangZhao_nonempty_hom_cycleGraph_five`: every
`2`-colorable graph `G` admits a homomorphism into `cycleGraph 5`. -/
theorem nonempty_hom_cycleGraph_five_of_colorable_two {V : Type*} {G : SimpleGraph V}
    (hc : G.Colorable 2) :
    Nonempty (G →g cycleGraph 5) := by
  obtain ⟨c⟩ := hc
  let emb : (⊤ : SimpleGraph (Fin 2)) →g cycleGraph 5 :=
    { toFun := fun i ↦ if i = 0 then 0 else 1
      map_rel' := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · exact absurd rfl hab
        · decide
        · decide
        · exact absurd rfl hab }
  exact ⟨emb.comp c⟩

-- Non-degenerate non-bipartite witness on `cycleGraph 5` under standard Lean axioms:
-- `cycleGraph 5` has chromatic number `3`, is `K_3`-free, satisfies both
-- `HasMinNonEdgeCodegreeGt (cycleGraph 5) (5 / 8)` and
-- `(3 : ℝ) * (5 : ℝ) / 8 < ((cycleGraph 5).minDegree : ℝ)`, and admits a homomorphism into
-- `cycleGraph 5`.
example :
    (cycleGraph 5).chromaticNumber = 3 ∧
      (⊤ : SimpleGraph (Fin 3)).Free (cycleGraph 5) ∧
      HasMinNonEdgeCodegreeGt (cycleGraph 5) (5 / 8) ∧
      (3 : ℝ) * (5 : ℝ) / 8 < ((cycleGraph 5).minDegree : ℝ) ∧
      Nonempty (cycleGraph 5 →g cycleGraph 5) := by
  have hchi : (cycleGraph 5).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd 5 (by decide) ⟨2, rfl⟩
  have hfree : (⊤ : SimpleGraph (Fin 3)).Free (cycleGraph 5) :=
    five_le_oddEGirth_iff_cliqueFree_three.mp (le_of_eq oddEGirth_cycleGraph_five.symm)
  have hcodeg : HasMinNonEdgeCodegreeGt (cycleGraph 5) (5 / 8) := by
    have hne : cycleGraph 5 ≠ ⊤ := by simp [cycleGraph_eq_top_iff]
    rw [← lt_minNonEdgeCodegree_iff hne, minNonEdgeCodegree_cycleGraph_five]
    decide
  have hdeg : (3 : ℝ) * (5 : ℝ) / 8 < ((cycleGraph 5).minDegree : ℝ) := by
    have h2 : 2 ≤ (cycleGraph 5).minDegree :=
      (cycleGraph 5).le_minDegree_of_forall_le_degree 2 fun v ↦
        le_of_eq (cycleGraph_degree_three_le (n := 2) (v := v)).symm
    have h2R : (2 : ℝ) ≤ ((cycleGraph 5).minDegree : ℝ) := by exact_mod_cast h2
    linarith
  exact ⟨hchi, hfree, hcodeg, hdeg, ⟨Hom.id⟩⟩

/-- Exact second-order non-edge codegree of the `8`-vertex Andrásfai graph `Γ_3`:
`minNonEdgeCodegree (andrasfaiGraph 3) = 1` (`= 8 / 8`). -/
theorem minNonEdgeCodegree_andrasfaiGraph_three :
    minNonEdgeCodegree (PaperLib.SimpleGraph.andrasfaiGraph 3) = 1 := by
  have hne : PaperLib.SimpleGraph.andrasfaiGraph 3 ≠ ⊤ :=
    ne_top_iff_exists_not_adj.mpr ⟨0, 1, by decide, by decide⟩
  have hgt : 0 < minNonEdgeCodegree (PaperLib.SimpleGraph.andrasfaiGraph 3) := by
    rw [lt_minNonEdgeCodegree_iff hne, hasMinNonEdgeCodegreeGt_iff]
    intro u v huv hnadj
    have hmax := isMaximalFree_top_fin_three_andrasfaiGraph (d := 3) (by decide)
    have hpos := (isMaximalFree_iff_forall_completionCount_pos.mp hmax).2 u v huv hnadj
    obtain ⟨w, hw⟩ :=
      (completionCount_top_fin_three_pos_iff (PaperLib.SimpleGraph.andrasfaiGraph 3) huv
        hnadj).mp hpos
    exact Finset.card_pos.mpr ⟨w, hw⟩
  have hng : ¬ 1 < minNonEdgeCodegree (PaperLib.SimpleGraph.andrasfaiGraph 3) := by
    rw [lt_minNonEdgeCodegree_iff hne, hasMinNonEdgeCodegreeGt_iff]
    intro h
    have h02 := h 0 2 (by decide) (by decide)
    revert h02
    decide
  omega

private lemma cycleGraph_five_four_cycle_collapse {a b x y : Fin 5}
    (hab : (cycleGraph 5).Adj a b) (hax : (cycleGraph 5).Adj a x)
    (hby : (cycleGraph 5).Adj b y) (hxy : (cycleGraph 5).Adj x y) :
    x = b ∨ y = a := by
  revert hab hax hby hxy
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> decide

private lemma cycleGraph_five_no_common_neighbor_of_adj {u v w : Fin 5}
    (huv : (cycleGraph 5).Adj u v) (huw : (cycleGraph 5).Adj u w)
    (hvw : (cycleGraph 5).Adj v w) : False := by
  revert huv huw hvw
  fin_cases u <;> fin_cases v <;> fin_cases w <;> decide

/-- Boundary sharpness counterexample for `wangYangZhao_nonempty_hom_cycleGraph_five`:
`andrasfaiGraph 3` on `Fin 8` is `K_3`-free and satisfies
`minNonEdgeCodegree (andrasfaiGraph 3) = 1 = 8 / 8`, yet admits **no** graph homomorphism into
`cycleGraph 5`. Thus the strict codegree hypothesis `HasMinNonEdgeCodegreeGt G (n / 8)` cannot be
weakened to `n / 8 ≤ minNonEdgeCodegree G`. -/
theorem isEmpty_hom_andrasfaiGraph_three_cycleGraph_five :
    IsEmpty (PaperLib.SimpleGraph.andrasfaiGraph 3 →g cycleGraph 5) := by
  refine ⟨fun φ ↦ ?_⟩
  have h04 : (cycleGraph 5).Adj (φ 0) (φ 4) := φ.map_adj (by decide)
  have h03 : (cycleGraph 5).Adj (φ 0) (φ 3) := φ.map_adj (by decide)
  have h47 : (cycleGraph 5).Adj (φ 4) (φ 7) := φ.map_adj (by decide)
  have h37 : (cycleGraph 5).Adj (φ 3) (φ 7) := φ.map_adj (by decide)
  have h05 : (cycleGraph 5).Adj (φ 0) (φ 5) := φ.map_adj (by decide)
  have h41 : (cycleGraph 5).Adj (φ 4) (φ 1) := φ.map_adj (by decide)
  have h51 : (cycleGraph 5).Adj (φ 5) (φ 1) := φ.map_adj (by decide)
  have h36 : (cycleGraph 5).Adj (φ 3) (φ 6) := φ.map_adj (by decide)
  have h16 : (cycleGraph 5).Adj (φ 1) (φ 6) := φ.map_adj (by decide)
  have h72 : (cycleGraph 5).Adj (φ 7) (φ 2) := φ.map_adj (by decide)
  have h52 : (cycleGraph 5).Adj (φ 5) (φ 2) := φ.map_adj (by decide)
  rcases cycleGraph_five_four_cycle_collapse h04 h03 h47 h37 with h34 | h70
  · rcases cycleGraph_five_four_cycle_collapse h04 h05 h41 h51 with h54 | h10
    · exact cycleGraph_five_no_common_neighbor_of_adj h37 (h34.trans h54.symm ▸ h52) h72
    · exact cycleGraph_five_no_common_neighbor_of_adj h04 (h10 ▸ h16) (h34 ▸ h36)
  · rcases cycleGraph_five_four_cycle_collapse h04 h05 h41 h51 with h54 | h10
    · exact cycleGraph_five_no_common_neighbor_of_adj h04 (h70 ▸ h72) (h54 ▸ h52)
    · exact cycleGraph_five_no_common_neighbor_of_adj h03 (h10 ▸ h16) h36

/-- **Wang–Yang–Zhao minimum non-edge codegree `C_5`-homomorphism theorem**
(proved unconditionally under standard Lean axioms via
`PaperLib.SimpleGraph.nonempty_hom_cycleGraph_five_of_commonNeighbors_gt`): every `K_3`-free simple
graph `G` on `Fin n` satisfying `HasMinNonEdgeCodegreeGt G (n / 8)` admits a homomorphism to
`cycleGraph 5`. -/
theorem wangYangZhao_nonempty_hom_cycleGraph_five {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hfree : (⊤ : SimpleGraph (Fin 3)).Free G)
    (hcodeg : HasMinNonEdgeCodegreeGt G (n / 8)) :
    Nonempty (G →g cycleGraph 5) :=
  PaperLib.SimpleGraph.nonempty_hom_cycleGraph_five_of_commonNeighbors_gt G
    (cliqueFree_iff_free_top_fin.mpr hfree)
    (by simpa [Fintype.card_fin] using hasMinNonEdgeCodegreeGt_iff.mp hcodeg)

/-- **Wang–Yang–Zhao implies Häggkvist's `3n / 8` theorem** (proved unconditionally under standard
Lean axioms): every `K_3`-free simple graph `G` on `Fin n` with `(3 : ℝ) * n / 8 < G.minDegree`
admits a homomorphism to `cycleGraph 5`. -/
theorem haggkvist_of_wangYangZhao {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree : (⊤ : SimpleGraph (Fin 3)).Free G)
    (hdeg : (3 : ℝ) * (n : ℝ) / 8 < (G.minDegree : ℝ)) :
    Nonempty (G →g cycleGraph 5) := by
  classical
  obtain ⟨G', hle, hmax⟩ := exists_le_isMaximalFree hfree
  have hdeg' : (3 : ℝ) * (n : ℝ) / 8 < (G'.minDegree : ℝ) :=
    lt_of_lt_of_le hdeg (Nat.cast_le.mpr (minDegree_le_minDegree hle))
  have hcodeg : HasMinNonEdgeCodegreeGt G' (n / 8) := fun u v hne hnadj ↦ by
    have h3 := three_mul_minDegree_le_card_add_commonNeighbors hmax hne hnadj
    rw [Fintype.card_fin] at h3
    have h3R : (3 : ℝ) * (G'.minDegree : ℝ) ≤
        (n : ℝ) + (#(G'.neighborFinset u ∩ G'.neighborFinset v) : ℝ) := by
      exact_mod_cast h3
    have hmulR : ((n / 8 : ℕ) : ℝ) * 8 ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n 8
    have hltR : ((n / 8 : ℕ) : ℝ) < (#(G'.neighborFinset u ∩ G'.neighborFinset v) : ℝ) := by
      linarith
    exact_mod_cast hltR
  obtain ⟨φ⟩ := wangYangZhao_nonempty_hom_cycleGraph_five G' hmax.1 hcodeg
  exact ⟨φ.comp (Hom.ofLE hle)⟩

/-- **Gishboliner–Jin–Sudakov polynomial removal threshold of odd cycles** (proved unconditionally
under standard Lean axioms via `PaperLib.SimpleGraph.polyRemovalThreshold_cycleGraph_eq`;
Gishboliner–Jin–Sudakov, *J. Combin. Theory Ser. B* **166** (2024), 203–221, Theorem 1.2): for
every integer `k ≥ 1`, `δ_{poly-rem}(C_{2k + 1}) = 1 / (2k + 1)`. -/
theorem gjs_polyRemovalThreshold_cycleGraph {k : ℕ} (hk : 1 ≤ k) :
    (cycleGraph (2 * k + 1)).polyRemovalThreshold = 1 / (2 * (k : ℝ) + 1) :=
  PaperLib.SimpleGraph.polyRemovalThreshold_cycleGraph_eq hk

/-- **Gishboliner–Jin–Sudakov three-case linear removal threshold of `3`-chromatic graphs**
(proved unconditionally under standard Lean axioms via
`PaperLib.SimpleGraph.linRemovalThreshold_eq_gjsThreeChromaticLinRemovalValue`;
Gishboliner–Jin–Sudakov, *J. Combin. Theory Ser. B* **166** (2024), 203–221, Theorem 1.3): for
every finite `3`-chromatic simple graph `H`,
`δ_{lin-rem}(H) = gjsThreeChromaticLinRemovalValue H` (`1 / 2` if `H` has no critical edge,
`1 / 3` if `H` has a critical edge and contains a triangle, and `1 / 4` if `H` has a critical
edge and `5 ≤ H.oddEGirth`). -/
theorem gjs_linRemovalThreshold_of_chromaticNumber_eq_three {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hchi : H.chromaticNumber = 3) :
    H.linRemovalThreshold = gjsThreeChromaticLinRemovalValue H :=
  PaperLib.SimpleGraph.linRemovalThreshold_eq_gjsThreeChromaticLinRemovalValue H hchi

end StandardLeanAxioms

/-! ### 2. Corollaries of the Removal Pillars -/

section Corollaries

/-- Strict separation between polynomial and linear removal thresholds on the `5`-cycle:
`δ_{poly-rem}(C_5) = 1 / 5 < 1 / 4 = δ_{lin-rem}(C_5)`. -/
theorem polyRemovalThreshold_lt_linRemovalThreshold_cycleGraph_five :
    (cycleGraph 5).polyRemovalThreshold = 1 / 5 ∧
      (cycleGraph 5).linRemovalThreshold = 1 / 4 ∧
      (cycleGraph 5).polyRemovalThreshold < (cycleGraph 5).linRemovalThreshold := by
  have hpoly : (cycleGraph 5).polyRemovalThreshold = 1 / 5 := by
    have h := gjs_polyRemovalThreshold_cycleGraph (k := 2) (by decide)
    norm_num at h
    exact h
  have hchi : (cycleGraph 5).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd 5 (by decide) ⟨2, rfl⟩
  have hlin : (cycleGraph 5).linRemovalThreshold = 1 / 4 := by
    rw [gjs_linRemovalThreshold_of_chromaticNumber_eq_three (cycleGraph 5) hchi,
      gjsThreeChromaticLinRemovalValue_cycleGraph_five]
  exact ⟨hpoly, hlin, by linarith⟩

end Corollaries

end PaperLib.SimpleGraph
