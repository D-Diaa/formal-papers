module

public import PaperLib.Combinatorics.SimpleGraph.LightsOut.Defs
public import PaperLib.InformationTheory.Coding.StorageCode.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Linarith
import TauCeti.InformationTheory.Coding.Matrix

/-!
# Rank Bounds and Capacity Upper Bounds for Binary Storage Codes

This module establishes the parity-check rank-nullity characterization for binary storage codes,
the greedy pivot lower bound on the `ZMod 2`-rank of closed neighborhood matrices under bounded
degree locality, the resulting capacity upper bounds for fixed locality, and degree and
neighborhood-rank formulas for clique-partition graphs.

## Main results

- **Parity-check rank-nullity**:
  - `PaperLib.SimpleGraph.finrank_binaryStorageCode`:
    `Module.finrank (ZMod 2) (binaryStorageCode G)` in terms of `Fintype.card V` and matrix rank.
  - `PaperLib.SimpleGraph.codeRate_binaryStorageCode`,
    `PaperLib.SimpleGraph.graphCodeRate_coe_binaryStorageCode`: linear and logarithmic rate
    formulas in terms of the closed neighborhood matrix rank.
  - `PaperLib.SimpleGraph.mem_binaryStorageCode_top_iff`,
    `PaperLib.SimpleGraph.finrank_binaryStorageCode_top`,
    `PaperLib.SimpleGraph.codeRate_binaryStorageCode_top`: single-parity-check characterization,
    dimension, and rate on complete graphs.
- **Greedy pivot rank bound**:
  - `PaperLib.SimpleGraph.card_le_rank_neighborhoodMatrix_mul`:
    `Fintype.card V ≤ (neighborhoodMatrix G (ZMod 2)).rank * (r + 1)` under `G.HasMaxDegreeLE r`.
  - `PaperLib.SimpleGraph.natCeil_card_div_le_rank_neighborhoodMatrix`,
    `PaperLib.SimpleGraph.ceil_card_div_le_rank_neighborhoodMatrix`,
    `PaperLib.SimpleGraph.natFloor_card_div_le_rank_neighborhoodMatrix`,
    `PaperLib.SimpleGraph.floor_card_div_le_rank_neighborhoodMatrix`: ceiling and floor rank lower
    bounds.
- **Capacity upper bounds**:
  - `PaperLib.SimpleGraph.codeRate_binaryStorageCode_le_ceil`,
    `PaperLib.SimpleGraph.codeRate_binaryStorageCode_le_floor`,
    `PaperLib.SimpleGraph.binaryStorageCapacity_le_ceil`,
    `PaperLib.SimpleGraph.binaryStorageCapacity_le_floor`,
    `PaperLib.SimpleGraph.nonIsolatedBinaryStorageCapacity_le_ceil`,
    `PaperLib.SimpleGraph.nonIsolatedBinaryStorageCapacity_le_floor`.
- **Clique-partition graphs**:
  - `PaperLib.SimpleGraph.compl_comap_top_adj_iff`,
    `PaperLib.SimpleGraph.neighborFinset_compl_comap_top`,
    `PaperLib.SimpleGraph.degree_compl_comap_top`,
    `PaperLib.SimpleGraph.hasNoIsolatedVertices_compl_comap_top_iff`,
    `PaperLib.SimpleGraph.hasMaxDegreeLE_compl_comap_top_iff`,
    `PaperLib.SimpleGraph.rank_neighborhoodMatrix_compl_comap_top`.

## References

- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library, vol. 16, North-Holland, Amsterdam, 1977, ISBN 0-444-85193-3.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  doi:10.1017/cbo9781139020411.
- K. Shanmugam and A. G. Dimakis, *Bounding multiple unicasts through index coding and locally
  repairable codes*, IEEE International Symposium on Information Theory (ISIT), 2014,
  doi:10.1109/isit.2014.6874842.
- A. Mazumdar, A. McGregor, and S. Vorotnikova, *Storage capacity as an information-theoretic
  vertex cover and the index coding rate*, IEEE Trans. Inform. Theory 65 (2019), 5580–5591,
  doi:10.1109/tit.2019.2910026.

## Tags

storage codes, locally repairable codes, coding theory, simple graphs, matrix rank, capacity bounds
-/

public section

open Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Parity-Check Rank-Nullity Characterization -/

section RankNullity

/-- The `ZMod 2`-dimension of `binaryStorageCode G` equals `Fintype.card V` minus the
`ZMod 2`-rank of the closed neighborhood matrix `neighborhoodMatrix G (ZMod 2)`. -/
theorem finrank_binaryStorageCode {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Module.finrank (ZMod 2) (binaryStorageCode G) =
      Fintype.card V - (neighborhoodMatrix G (ZMod 2)).rank := by
  rw [binaryStorageCode_eq_checkedBy_neighborhoodMatrix G, Matrix.finrank_checkedBy]

/-- On a nonempty finite graph `G`, the linear rate of `binaryStorageCode G` equals
`1 - rank(neighborhoodMatrix G (ZMod 2)) / |V|`. -/
theorem codeRate_binaryStorageCode {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    PaperLib.LinearCode.codeRate (ZMod 2) (binaryStorageCode G) =
      1 - ((neighborhoodMatrix G (ZMod 2)).rank : ℝ) / Fintype.card V := by
  rw [PaperLib.LinearCode.codeRate_def, finrank_binaryStorageCode G]
  have hrank : (neighborhoodMatrix G (ZMod 2)).rank ≤ Fintype.card V :=
    Matrix.rank_le_card_width _
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Nat.cast_sub hrank, sub_div, div_self hcard_ne]

/-- On a nonempty finite graph `G`, the logarithmic rate of `binaryStorageCode G` equals
`1 - rank(neighborhoodMatrix G (ZMod 2)) / |V|`. -/
theorem graphCodeRate_coe_binaryStorageCode {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    PaperLib.InformationTheory.graphCodeRate (ZMod 2) (binaryStorageCode G : Set (V → ZMod 2)) =
      1 - ((neighborhoodMatrix G (ZMod 2)).rank : ℝ) / Fintype.card V := by
  rw [PaperLib.InformationTheory.graphCodeRate_coe_eq_codeRate, codeRate_binaryStorageCode G]

/-- On a complete graph, the binary storage code consists of all even-parity vectors. -/
theorem mem_binaryStorageCode_top_iff {V : Type*} [Fintype V] {c : V → ZMod 2} :
    c ∈ binaryStorageCode (⊤ : SimpleGraph V) ↔ ∑ v : V, c v = 0 := by
  classical
  rw [mem_binaryStorageCode_iff_finset]
  have hnbr : ∀ v : V, (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
    intro v
    ext u
    simp [ne_comm]
  simp_rw [hnbr]
  have hadd : ∀ x y : ZMod 2, x = y ↔ x + y = 0 := by decide
  constructor
  · intro h
    rcases isEmpty_or_nonempty V with _ | ⟨⟨v₀⟩⟩
    · simp
    · have hv₀ := (hadd (c v₀) _).mp (h v₀)
      rwa [Finset.add_sum_erase Finset.univ c (Finset.mem_univ v₀)] at hv₀
  · intro hsum v
    rw [hadd, Finset.add_sum_erase Finset.univ c (Finset.mem_univ v)]
    exact hsum

/-- On a nonempty finite complete graph, the binary storage code has dimension `|V| - 1`. -/
theorem finrank_binaryStorageCode_top {V : Type*} [Fintype V] [Nonempty V] :
    Module.finrank (ZMod 2) (binaryStorageCode (⊤ : SimpleGraph V)) = Fintype.card V - 1 := by
  classical
  let φ : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun c ↦ ∑ v : V, c v
      map_add' := fun c d ↦ Finset.sum_add_distrib
      map_smul' := fun a c ↦ by simp [Finset.mul_sum] }
  have hker : binaryStorageCode (⊤ : SimpleGraph V) = LinearMap.ker φ := by
    ext c
    exact mem_binaryStorageCode_top_iff
  have hrange : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro a _
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨Pi.single v₀ a, ?_⟩
    simp [φ]
  have hrk := φ.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at hrk
  rw [hker]
  omega

/-- On a nonempty finite complete graph, the binary storage code has rate `1 - 1 / |V|`. -/
theorem codeRate_binaryStorageCode_top {V : Type*} [Fintype V] [Nonempty V] :
    PaperLib.LinearCode.codeRate (ZMod 2) (binaryStorageCode (⊤ : SimpleGraph V)) =
      1 - 1 / (Fintype.card V : ℝ) := by
  rw [PaperLib.LinearCode.codeRate_def, finrank_binaryStorageCode_top]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Nat.cast_sub hpos, Nat.cast_one, sub_div, div_self hne]

end RankNullity

/-! ### 2. Greedy Pivot Rank Bound -/

section GreedyRankBound

private def greedyPivotFinset {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ℕ → Finset (Fin n)
  | 0 => ∅
  | m + 1 =>
    if hm : m < n then
      let k : Fin n := ⟨m, hm⟩
      if ∃ j ∈ greedyPivotFinset A m, A k j = 1 then greedyPivotFinset A m
      else insert k (greedyPivotFinset A m)
    else greedyPivotFinset A m

private theorem greedyPivotFinset_subset_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (m : ℕ) :
    greedyPivotFinset A m ⊆ greedyPivotFinset A (m + 1) := by
  dsimp [greedyPivotFinset]
  split_ifs
  · exact Finset.Subset.rfl
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

private theorem greedyPivotFinset_mono {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    greedyPivotFinset A m₁ ⊆ greedyPivotFinset A m₂ :=
  monotone_nat_of_le_succ (greedyPivotFinset_subset_succ A) hm

private theorem lt_of_mem_greedyPivotFinset {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ∀ {m : ℕ} {j : Fin n}, j ∈ greedyPivotFinset A m → j.1 < m
  | 0, _, hj => by simp [greedyPivotFinset] at hj
  | m + 1, j, hj => by
    dsimp [greedyPivotFinset] at hj
    split_ifs at hj
    · exact Nat.lt_succ_of_lt (lt_of_mem_greedyPivotFinset A hj)
    · rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Nat.lt_succ_self m
      · exact Nat.lt_succ_of_lt (lt_of_mem_greedyPivotFinset A hj')
    · exact Nat.lt_succ_of_lt (lt_of_mem_greedyPivotFinset A hj)

private theorem mem_greedyPivotFinset_iff_of_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {j : Fin n} (hj : j.1 < m₁) :
    j ∈ greedyPivotFinset A m₁ ↔ j ∈ greedyPivotFinset A m₂ := by
  induction m₂ with
  | zero =>
    obtain rfl : m₁ = 0 := Nat.eq_zero_of_le_zero hm
    exact absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · rfl
    · have hm' : m₁ ≤ m := Nat.le_of_lt_succ hlt
      rw [ih hm']
      have hjm : j.1 < m := lt_of_lt_of_le hj hm'
      dsimp [greedyPivotFinset]
      split_ifs with hm_lt _
      · rfl
      · have hne : j ≠ ⟨m, hm_lt⟩ := fun heq ↦ by
          have : j.1 = m := congrArg Fin.val heq
          omega
        simp [Finset.mem_insert, hne]
      · rfl

private theorem greedyPivotFinset_succ_of_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    {m : ℕ} (hm : m < n) :
    greedyPivotFinset A (m + 1) =
      if ∃ j ∈ greedyPivotFinset A m, A ⟨m, hm⟩ j = 1 then greedyPivotFinset A m
      else insert ⟨m, hm⟩ (greedyPivotFinset A m) := by
  simp [greedyPivotFinset, hm]

private theorem greedyPivotFinset_eq_zero_of_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    {k j : Fin n} (hk : k ∈ greedyPivotFinset A n) (hj : j ∈ greedyPivotFinset A k.1) :
    A k j = 0 := by
  have hk_succ : k ∈ greedyPivotFinset A (k.1 + 1) :=
    (mem_greedyPivotFinset_iff_of_lt A k.2 (Nat.lt_succ_self k.1)).mpr hk
  have hk_not_mem : k ∉ greedyPivotFinset A k.1 := fun hmem ↦
    Nat.lt_irrefl k.1 (lt_of_mem_greedyPivotFinset A hmem)
  rw [greedyPivotFinset_succ_of_lt A k.2] at hk_succ
  split_ifs at hk_succ with hcond
  · exact absurd hk_succ hk_not_mem
  · have hne_one : A k j ≠ 1 := fun heq ↦ hcond ⟨j, hj, heq⟩
    have hz : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
    exact hz (A k j) hne_one

private theorem linearIndependent_row_greedyPivotFinset {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (hdiag : ∀ i : Fin n, A i i = 1) (hsymm : A.IsSymm) :
    LinearIndependent (ZMod 2) (fun j : greedyPivotFinset A n ↦ A.row j.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  let T : Finset (Fin n) :=
    (Finset.univ.filter (fun j : greedyPivotFinset A n ↦ g j ≠ 0)).image Subtype.val
  have hT : T.Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j.1, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩
  obtain ⟨⟨k', hk'⟩, hk_mem, hk_eq⟩ := Finset.mem_image.mp (T.max'_mem hT)
  change k' = T.max' hT at hk_eq
  have hmax : ∀ x ∈ T, x ≤ k' := fun x hx ↦ by
    rw [hk_eq]
    exact T.le_max' x hx
  have hgk : g ⟨k', hk'⟩ ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have heval : (∑ j : greedyPivotFinset A n, g j * A j.1 k') = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] using
      congrFun hg k'
  have hsingle : (∑ j : greedyPivotFinset A n, g j * A j.1 k') = g ⟨k', hk'⟩ := by
    rw [Fintype.sum_eq_single ⟨k', hk'⟩]
    · rw [hdiag k', mul_one]
    · intro j hjne
      rcases lt_trichotomy j.1 k' with hlt | heq | hgt
      · have hj_mem : j.1 ∈ greedyPivotFinset A k'.1 :=
          (mem_greedyPivotFinset_iff_of_lt A (Nat.le_of_lt k'.2) hlt).mpr j.2
        have hAkj : A k' j.1 = 0 := greedyPivotFinset_eq_zero_of_lt A hk' hj_mem
        have hAjk : A j.1 k' = 0 := by
          calc
            A j.1 k' = A.transpose k' j.1 := rfl
            _ = A k' j.1 := by rw [hsymm]
            _ = 0 := hAkj
        rw [hAjk, mul_zero]
      · exact absurd (Subtype.ext heq) hjne
      · have hgj : g j = 0 := by
          by_contra hgj_ne
          have hjT : j.1 ∈ T :=
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgj_ne⟩)
          exact absurd (hmax j.1 hjT) (not_le_of_gt hgt)
        rw [hgj, zero_mul]
  rw [hsingle] at heval
  exact hgk heval

private theorem exists_greedyPivotFinset_covering {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hdiag : ∀ i : Fin n, A i i = 1) (k : Fin n) :
    ∃ j ∈ greedyPivotFinset A n, A k j = 1 := by
  by_cases hcond : ∃ j ∈ greedyPivotFinset A k.1, A ⟨k.1, k.2⟩ j = 1
  · obtain ⟨j, hj, hAkj⟩ := hcond
    exact ⟨j, greedyPivotFinset_mono A (Nat.le_of_lt k.2) hj, hAkj⟩
  · refine ⟨k, greedyPivotFinset_mono A k.2 ?_, hdiag k⟩
    rw [greedyPivotFinset_succ_of_lt A k.2]
    split_ifs
    exact Finset.mem_insert_self k _

private theorem card_le_rank_neighborhoodMatrix_mul_fin {n : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] {r : ℕ} (hloc : H.HasMaxDegreeLE r) :
    n ≤ (neighborhoodMatrix H (ZMod 2)).rank * (r + 1) := by
  let A := neighborhoodMatrix H (ZMod 2)
  let S := greedyPivotFinset A n
  have hdiag : ∀ i : Fin n, A i i = 1 := neighborhoodMatrix_apply_self H (ZMod 2)
  have hsymm : A.IsSymm := isSymm_neighborhoodMatrix H (ZMod 2)
  have hli := linearIndependent_row_greedyPivotFinset A hdiag hsymm
  have hcard_S : S.card ≤ A.rank := by
    have hspan_le : Submodule.span (ZMod 2) (Set.range (fun j : S ↦ A.row j.1)) ≤
        Submodule.span (ZMod 2) (Set.range A.row) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨j.1, rfl⟩
    have hle := Submodule.finrank_mono hspan_le
    rwa [finrank_span_eq_card hli, Fintype.card_coe, ← A.rank_eq_finrank_span_row] at hle
  have hcov : (Finset.univ : Finset (Fin n)) ⊆
      S.biUnion (fun j ↦ insert j (H.neighborFinset j)) := by
    intro k _
    obtain ⟨j, hjS, hAkj⟩ := exists_greedyPivotFinset_covering A hdiag k
    refine Finset.mem_biUnion.mpr ⟨j, hjS, ?_⟩
    rw [Finset.mem_insert, H.mem_neighborFinset]
    by_cases hkj : k = j
    · exact Or.inl hkj
    · refine Or.inr ?_
      by_contra hnadj
      have hadj_kj : ¬ H.Adj k j := fun h ↦ hnadj h.symm
      have hzero : A k j = 0 := neighborhoodMatrix_apply_of_ne_of_not_adj H (ZMod 2) hkj hadj_kj
      rw [hzero] at hAkj
      exact absurd hAkj (by decide)
  calc
    n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
    _ ≤ (S.biUnion (fun j ↦ insert j (H.neighborFinset j))).card := Finset.card_le_card hcov
    _ ≤ ∑ j ∈ S, (insert j (H.neighborFinset j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ S, (r + 1) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hdeg : (H.neighborFinset j).card ≤ r := by
        rw [H.card_neighborFinset_eq_degree]
        exact (H.hasMaxDegreeLE_iff_degree_le r).mp hloc j
      exact (Finset.card_insert_le j (H.neighborFinset j)).trans (Nat.add_le_add_right hdeg 1)
    _ = S.card * (r + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ A.rank * (r + 1) := Nat.mul_le_mul_right (r + 1) hcard_S

/-- For any finite simple graph `G` with maximum degree at most `r`,
`|V| ≤ rank(neighborhoodMatrix G (ZMod 2)) * (r + 1)`. -/
theorem card_le_rank_neighborhoodMatrix_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hloc : G.HasMaxDegreeLE r) :
    Fintype.card V ≤ (neighborhoodMatrix G (ZMod 2)).rank * (r + 1) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let iso : G ≃g H :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp [H, e] }
  have hloc_H : H.HasMaxDegreeLE r := (H.hasMaxDegreeLE_iff_degree_le r).mpr fun i ↦ by
    have hdeg : H.degree i = G.degree (e.symm i) := by
      have h := iso.degree_eq (e.symm i)
      change H.degree (e (e.symm i)) = G.degree (e.symm i) at h
      rwa [e.apply_symm_apply] at h
    rw [hdeg]
    exact (G.hasMaxDegreeLE_iff_degree_le r).mp hloc (e.symm i)
  have hrank : (neighborhoodMatrix H (ZMod 2)).rank = (neighborhoodMatrix G (ZMod 2)).rank := by
    rw [← Iso.reindex_neighborhoodMatrix (R := ZMod 2) iso, Matrix.rank_reindex]
  rw [← hrank]
  exact card_le_rank_neighborhoodMatrix_mul_fin H hloc_H

/-- Natural-number ceiling lower bound `⌈|V| / (r + 1)⌉ ≤ rank(neighborhoodMatrix G (ZMod 2))`
for a finite simple graph `G` with maximum degree at most `r`. -/
theorem natCeil_card_div_le_rank_neighborhoodMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hloc : G.HasMaxDegreeLE r) :
    Nat.ceil ((Fintype.card V : ℝ) / (r + 1)) ≤ (neighborhoodMatrix G (ZMod 2)).rank := by
  rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
  exact_mod_cast card_le_rank_neighborhoodMatrix_mul G hloc

/-- Integer ceiling lower bound `⌈|V| / (r + 1)⌉ ≤ rank(neighborhoodMatrix G (ZMod 2))`
for a finite simple graph `G` with maximum degree at most `r`. -/
theorem ceil_card_div_le_rank_neighborhoodMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hloc : G.HasMaxDegreeLE r) :
    ⌈(Fintype.card V : ℝ) / (r + 1)⌉ ≤ ((neighborhoodMatrix G (ZMod 2)).rank : ℤ) := by
  rw [Int.ceil_le, div_le_iff₀ (by positivity)]
  exact_mod_cast card_le_rank_neighborhoodMatrix_mul G hloc

/-- Natural-number floor lower bound `⌊|V| / (r + 1)⌋ ≤ rank(neighborhoodMatrix G (ZMod 2))`
for a finite simple graph `G` with maximum degree at most `r`. -/
theorem natFloor_card_div_le_rank_neighborhoodMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hloc : G.HasMaxDegreeLE r) :
    Nat.floor ((Fintype.card V : ℝ) / (r + 1)) ≤ (neighborhoodMatrix G (ZMod 2)).rank :=
  (Nat.floor_le_ceil _).trans (natCeil_card_div_le_rank_neighborhoodMatrix G hloc)

/-- Integer floor lower bound `⌊|V| / (r + 1)⌋ ≤ rank(neighborhoodMatrix G (ZMod 2))`
for a finite simple graph `G` with maximum degree at most `r`. -/
theorem floor_card_div_le_rank_neighborhoodMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hloc : G.HasMaxDegreeLE r) :
    ⌊(Fintype.card V : ℝ) / (r + 1)⌋ ≤ ((neighborhoodMatrix G (ZMod 2)).rank : ℤ) :=
  (Int.floor_le_ceil _).trans (ceil_card_div_le_rank_neighborhoodMatrix G hloc)

end GreedyRankBound

/-! ### 3. Capacity Upper Bounds for Fixed Locality -/

section CapacityUpperBounds

/-- Ceiling upper bound on the linear rate of `binaryStorageCode G` for a nonempty finite graph
`G` with maximum degree at most `r`. -/
theorem codeRate_binaryStorageCode_le_ceil {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Nonempty V] {r : ℕ} (hloc : G.HasMaxDegreeLE r) :
    PaperLib.LinearCode.codeRate (ZMod 2) (binaryStorageCode G) ≤
      1 - (1 / (Fintype.card V : ℝ)) * ⌈(Fintype.card V : ℝ) / (r + 1)⌉ := by
  classical
  rw [codeRate_binaryStorageCode G]
  have hceil : (⌈(Fintype.card V : ℝ) / (r + 1)⌉ : ℝ) ≤
      ((neighborhoodMatrix G (ZMod 2)).rank : ℝ) := by
    exact_mod_cast ceil_card_div_le_rank_neighborhoodMatrix G hloc
  have hnonneg : (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) := by positivity
  have hmul : (1 / (Fintype.card V : ℝ)) * ⌈(Fintype.card V : ℝ) / (r + 1)⌉ ≤
      ((neighborhoodMatrix G (ZMod 2)).rank : ℝ) / Fintype.card V := by
    simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left hceil hnonneg
  linarith

/-- Floor upper bound on the linear rate of `binaryStorageCode G` for a nonempty finite graph `G`
with maximum degree at most `r`. -/
theorem codeRate_binaryStorageCode_le_floor {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Nonempty V] {r : ℕ} (hloc : G.HasMaxDegreeLE r) :
    PaperLib.LinearCode.codeRate (ZMod 2) (binaryStorageCode G) ≤
      1 - (1 / (Fintype.card V : ℝ)) * ⌊(Fintype.card V : ℝ) / (r + 1)⌋ := by
  have hle : (⌊(Fintype.card V : ℝ) / (r + 1)⌋ : ℝ) ≤
      (⌈(Fintype.card V : ℝ) / (r + 1)⌉ : ℝ) := by
    exact_mod_cast Int.floor_le_ceil ((Fintype.card V : ℝ) / (r + 1))
  have hnonneg : (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hle hnonneg
  exact (codeRate_binaryStorageCode_le_ceil G hloc).trans (by linarith)

private theorem zero_le_one_sub_inv_mul_ceil (n r : ℕ) :
    0 ≤ 1 - (1 / (n : ℝ)) * ⌈(n : ℝ) / (r + 1)⌉ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hdiv : (n : ℝ) / (r + 1) ≤ (n : ℝ) := div_le_self (Nat.cast_nonneg n) (by linarith)
    have hceil : (⌈(n : ℝ) / (r + 1)⌉ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.ceil_le.mpr hdiv
    have hnonneg : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have hmul : (1 / (n : ℝ)) * ⌈(n : ℝ) / (r + 1)⌉ ≤ 1 := by
      calc
        (1 / (n : ℝ)) * ⌈(n : ℝ) / (r + 1)⌉ ≤ (1 / (n : ℝ)) * n :=
          mul_le_mul_of_nonneg_left hceil hnonneg
        _ = 1 := one_div_mul_cancel (Nat.cast_ne_zero.mpr hn)
    linarith

/-- Ceiling upper bound `C_{n,r} ≤ 1 - (1 / n) * ⌈n / (r + 1)⌉` on the binary storage capacity
for `n ≥ 1`. -/
theorem binaryStorageCapacity_le_ceil {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    binaryStorageCapacity n r ≤ 1 - (1 / (n : ℝ)) * ⌈(n : ℝ) / (r + 1)⌉ := by
  rw [binaryStorageCapacity_def]
  refine Real.sSup_le ?_ (zero_le_one_sub_inv_mul_ceil n r)
  rintro R ⟨G, hloc, rfl⟩
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  simpa using codeRate_binaryStorageCode_le_ceil G hloc

/-- Floor upper bound `C_{n,r} ≤ 1 - (1 / n) * ⌊n / (r + 1)⌋` on the binary storage capacity
for `n ≥ 1`. -/
theorem binaryStorageCapacity_le_floor {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    binaryStorageCapacity n r ≤ 1 - (1 / (n : ℝ)) * ⌊(n : ℝ) / (r + 1)⌋ := by
  have hle : (⌊(n : ℝ) / (r + 1)⌋ : ℝ) ≤ (⌈(n : ℝ) / (r + 1)⌉ : ℝ) := by
    exact_mod_cast Int.floor_le_ceil ((n : ℝ) / (r + 1))
  have hnonneg : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hle hnonneg
  exact (binaryStorageCapacity_le_ceil hn r).trans (by linarith)

/-- Ceiling upper bound `C_{n,r}^∘ ≤ 1 - (1 / n) * ⌈n / (r + 1)⌉` on the non-isolated binary
storage capacity for `n ≥ 1`. -/
theorem nonIsolatedBinaryStorageCapacity_le_ceil {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    nonIsolatedBinaryStorageCapacity n r ≤ 1 - (1 / (n : ℝ)) * ⌈(n : ℝ) / (r + 1)⌉ :=
  (nonIsolatedBinaryStorageCapacity_le_binaryStorageCapacity n r).trans
    (binaryStorageCapacity_le_ceil hn r)

/-- Floor upper bound `C_{n,r}^∘ ≤ 1 - (1 / n) * ⌊n / (r + 1)⌋` on the non-isolated binary
storage capacity for `n ≥ 1`. -/
theorem nonIsolatedBinaryStorageCapacity_le_floor {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    nonIsolatedBinaryStorageCapacity n r ≤ 1 - (1 / (n : ℝ)) * ⌊(n : ℝ) / (r + 1)⌋ :=
  (nonIsolatedBinaryStorageCapacity_le_binaryStorageCapacity n r).trans
    (binaryStorageCapacity_le_floor hn r)

end CapacityUpperBounds

/-! ### 4. Clique-Partition Graphs and Closed Neighborhood Rank -/

section CliquePartition

/-- In the clique-partition graph `(SimpleGraph.comap f (⊤ : SimpleGraph α))ᶜ` induced by
`f : V → α`, distinct vertices `u ≠ v` are adjacent if and only if `f u = f v`. -/
theorem compl_comap_top_adj_iff {V α : Type*} (f : V → α) (u v : V) :
    (SimpleGraph.comap f (⊤ : SimpleGraph α))ᶜ.Adj u v ↔ u ≠ v ∧ f u = f v := by
  simp [compl_adj, comap_adj, top_adj]

/-- The open neighborhood of `v` in `(SimpleGraph.comap f (⊤ : SimpleGraph α))ᶜ` is
`{u | f u = f v} \ {v}`. -/
theorem neighborFinset_compl_comap_top {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (f : V → α) (v : V) :
    (SimpleGraph.comap f (⊤ : SimpleGraph α))ᶜ.neighborFinset v =
      (Finset.univ.filter (fun u ↦ f u = f v)).erase v := by
  ext u
  simp only [mem_neighborFinset, compl_comap_top_adj_iff, Finset.mem_erase, Finset.mem_filter,
    Finset.mem_univ, true_and, ne_comm, eq_comm]

/-- The degree of `v` in `(SimpleGraph.comap f (⊤ : SimpleGraph α))ᶜ` is
`|{u | f u = f v}| - 1`. -/
theorem degree_compl_comap_top {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (f : V → α) (v : V) :
    (SimpleGraph.comap f (⊤ : SimpleGraph α))ᶜ.degree v =
      (Finset.univ.filter (fun u ↦ f u = f v)).card - 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_compl_comap_top]
  exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩)

/-- `(SimpleGraph.comap f (⊤ : SimpleGraph α))ᶜ` has no isolated vertices if and only if every
fiber `{u | f u = f v}` has size at least `2`. -/
theorem hasNoIsolatedVertices_compl_comap_top_iff {V α : Type*} [Fintype V] [DecidableEq α]
    (f : V → α) :
    (SimpleGraph.comap f (⊤ : SimpleGraph α))ᶜ.HasNoIsolatedVertices ↔
      ∀ v : V, 2 ≤ (Finset.univ.filter (fun u ↦ f u = f v)).card := by
  classical
  rw [hasNoIsolatedVertices_iff_one_le_degree]
  refine forall_congr' fun v ↦ ?_
  rw [degree_compl_comap_top]
  omega

/-- `(SimpleGraph.comap f (⊤ : SimpleGraph α))ᶜ` has maximum degree at most `r` if and only if
every fiber `{u | f u = f v}` has size at most `r + 1`. -/
theorem hasMaxDegreeLE_compl_comap_top_iff {V α : Type*} [Fintype V] [DecidableEq α]
    (f : V → α) (r : ℕ) :
    (SimpleGraph.comap f (⊤ : SimpleGraph α))ᶜ.HasMaxDegreeLE r ↔
      ∀ v : V, (Finset.univ.filter (fun u ↦ f u = f v)).card ≤ r + 1 := by
  classical
  rw [(SimpleGraph.comap f (⊤ : SimpleGraph α))ᶜ.hasMaxDegreeLE_iff_degree_le r]
  refine forall_congr' fun v ↦ ?_
  rw [degree_compl_comap_top]
  have hv : 1 ≤ (Finset.univ.filter (fun u ↦ f u = f v)).card :=
    Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
  omega

/-- Over any field `F`, the closed neighborhood matrix of
`(SimpleGraph.comap f (⊤ : SimpleGraph α))ᶜ` has rank equal to the cardinality of `f(V)`. -/
theorem rank_neighborhoodMatrix_compl_comap_top {V α F : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq α] [Field F] (f : V → α) :
    (neighborhoodMatrix (SimpleGraph.comap f (⊤ : SimpleGraph α))ᶜ F).rank =
      (Finset.image f Finset.univ).card := by
  let G := (SimpleGraph.comap f (⊤ : SimpleGraph α))ᶜ
  let M := neighborhoodMatrix G F
  let χ : α → (V → F) := fun a v ↦ if f v = a then 1 else 0
  have hrow : ∀ u : V, M.row u = χ (f u) := by
    intro u
    ext v
    change neighborhoodMatrix G F u v = if f v = f u then 1 else 0
    rw [neighborhoodMatrix_apply G F u v]
    have hiff : (u = v ∨ G.Adj u v) ↔ f v = f u := by
      rw [compl_comap_top_adj_iff]
      constructor
      · rintro (rfl | ⟨_, h⟩)
        · rfl
        · exact h.symm
      · intro h
        by_cases huv : u = v
        · exact Or.inl huv
        · exact Or.inr ⟨huv, h.symm⟩
    simp [hiff]
  let S : Finset α := Finset.image f Finset.univ
  have hspan : Submodule.span F (Set.range M.row) =
      Submodule.span F (Set.range (fun a : S ↦ χ a.1)) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      rw [hrow u]
      exact Submodule.subset_span
        ⟨⟨f u, Finset.mem_image_of_mem f (Finset.mem_univ u)⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨⟨a, ha⟩, rfl⟩
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
      change χ (f u) ∈ Submodule.span F (Set.range M.row)
      rw [← hrow u]
      exact Submodule.subset_span ⟨u, rfl⟩
  have hli : LinearIndependent F (fun a : S ↦ χ a.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp a.2
    have heval : (∑ b : S, g b * χ b.1 u) = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg u
    have hsingle : (∑ b : S, g b * χ b.1 u) = g a := by
      rw [Fintype.sum_eq_single a]
      · simp [χ, hu]
      · intro b hba
        have hne : f u ≠ b.1 := hu ▸ (Subtype.coe_ne_coe.mpr hba).symm
        simp [χ, hne]
    rw [hsingle] at heval
    exact heval
  change M.rank = S.card
  rw [M.rank_eq_finrank_span_row, hspan, finrank_span_eq_card hli, Fintype.card_coe]

end CliquePartition

end PaperLib.SimpleGraph
