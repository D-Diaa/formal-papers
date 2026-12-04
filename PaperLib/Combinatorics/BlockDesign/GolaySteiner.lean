module

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import TauCeti.InformationTheory.Coding.Binary.Golay.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The Witt–Golay Steiner System `S(5, 8, 24)`, Octad Intersections, and Sextet Decompositions

Combinatorial structure of any Steiner system `S(5, 8, 24)` (`Finset.IsTDesign 5 24 8 1`) on an
arbitrary `24`-element finite type `V`, together with the concrete realization `golayOctads` on
`Fin 24` constructed from the weight-`8` codewords of the extended binary Golay code
`TauCeti.BinaryGolay.code`.

For any `B : Finset (Finset V)` satisfying `B.IsTDesign 5 24 8 1`, we establish:
- derived replication numbers (`759, 253, 77, 21, 5, 1` blocks containing `0, 1, 2, 3, 4, 5`
  points), unique block extension of `5`-subsets, and `506` blocks avoiding a given point;
- the octad intersection spectrum `#(O₁ ∩ O₂) ∈ {0, 2, 4, 8}`, exact count `30` of octads disjoint
  from a fixed octad `O`, and exact count `15` of octads disjoint from `O` and avoiding an
  external point `p ∉ O`;
- closure under symmetric difference `(O₁ \ (O₁ ∩ O₂)) ∪ (O₂ \ (O₁ ∩ O₂)) ∈ B` whenever
  `#(O₁ ∩ O₂) = 4`, proved purely combinatorially for any `S(5, 8, 24)` design;
- the sextet decomposition of `V` into six pairwise disjoint tetrads determined by any `4`-subset
  `T₀`, such that every union of two distinct tetrads is an octad in `B`, and existence of an
  octad avoiding `p` and disjoint from two octads meeting in `4` points;
- construction of `golayOctads : Finset (Finset (Fin 24))` from the supports of weight-`8`
  codewords in `TauCeti.BinaryGolay.code`, proving `golayOctads.IsTDesign 5 24 8 1` under standard
  Lean axioms.

## Main declarations

- `BlockDesign.s5824_card_blocks`, `BlockDesign.s5824_card_filter_subset`,
  `BlockDesign.s5824_existsUnique_mem_of_card_five`, `BlockDesign.s5824_eq_of_five_le_card_inter`,
  `BlockDesign.s5824_card_filter_notMem`: block and subdesign replication counts for
  `S(5, 8, 24)`.
- `BlockDesign.s5824_card_inter_mem`, `BlockDesign.s5824_card_filter_disjoint`,
  `BlockDesign.s5824_card_filter_notMem_disjoint`: octad intersection sizes `{0, 2, 4, 8}` and
  disjoint-octad counts (`30` total, `15` avoiding `p ∉ O`).
- `BlockDesign.s5824_sdiff_union_sdiff_mem`, `BlockDesign.s5824_exists_sextet`,
  `BlockDesign.s5824_exists_disjoint_octad_of_card_inter_eq_four`: symmetric-difference closure on
  tetrad intersections, sextet decomposition, and disjoint octads avoiding an external point.
- `BlockDesign.golayOctads`, `BlockDesign.golayOctads_def`, `BlockDesign.mem_golayOctads_iff`,
  `BlockDesign.card_of_mem_golayOctads`, `BlockDesign.card_golayOctads`,
  `BlockDesign.card_inter_le_four_of_mem_golayOctads`, `BlockDesign.isTDesign_golayOctads`,
  `BlockDesign.exists_s5824`: realization of `S(5, 8, 24)` from `TauCeti.BinaryGolay.code`.
-/

public section

namespace BlockDesign

open scoped Finset

section SteinerS5824

section NoDecidableEq

variable {V : Type*} [Fintype V] {B : Finset (Finset V)}

/-- Any Steiner system `S(5, 8, 24)` (`B.IsTDesign 5 24 8 1`) has `759` blocks. -/
theorem s5824_card_blocks (hB : B.IsTDesign 5 24 8 1) : #B = 759 := by
  rw [hB.card_blocks_eq (by decide)]
  decide

/-- Every `5`-element subset of `V` is contained in a unique block of an `S(5, 8, 24)` design. -/
theorem s5824_existsUnique_mem_of_card_five (hB : B.IsTDesign 5 24 8 1) {S : Finset V}
    (hS : #S = 5) : ∃! β ∈ B, S ⊆ β := by
  classical
  obtain ⟨β, hβ⟩ := Finset.card_eq_one.mp (hB.card_filter_subset_eq hS)
  have hmem : β ∈ B.filter (S ⊆ ·) := hβ ▸ Finset.mem_singleton_self β
  refine ⟨β, Finset.mem_filter.mp hmem, fun γ hγ ↦ ?_⟩
  exact Finset.mem_singleton.mp (hβ ▸ Finset.mem_filter.mpr hγ)

end NoDecidableEq

variable {V : Type*} [Fintype V] [DecidableEq V] {B : Finset (Finset V)}

/-- In any `S(5, 8, 24)` design `B`, a subset `S ⊆ V` of cardinality `#S ≤ 5` is contained in
`(24 - #S).choose (5 - #S) / (8 - #S).choose (5 - #S)` blocks of `B`. -/
theorem s5824_card_filter_subset (hB : B.IsTDesign 5 24 8 1) {S : Finset V} (hS : #S ≤ 5) :
    #(B.filter (S ⊆ ·)) = (24 - #S).choose (5 - #S) / (8 - #S).choose (5 - #S) := by
  have hmul := hB.card_filter_subset_mul_choose_card_eq hS
  rw [one_mul] at hmul
  rw [← hmul, Nat.mul_div_cancel _ (Nat.choose_pos (by omega))]

private lemma s5824_card_filter_mem (hB : B.IsTDesign 5 24 8 1) (p : V) :
    #(B.filter (p ∈ ·)) = 253 := by
  have heq : B.filter (p ∈ ·) = B.filter ({p} ⊆ ·) := by ext β; simp
  rw [heq, s5824_card_filter_subset hB (by simp), Finset.card_singleton]
  decide

private lemma s5824_card_filter_subset_of_card_eq (hB : B.IsTDesign 5 24 8 1) {S : Finset V} :
    (#S = 1 → #(B.filter (S ⊆ ·)) = 253) ∧
    (#S = 2 → #(B.filter (S ⊆ ·)) = 77) ∧
    (#S = 3 → #(B.filter (S ⊆ ·)) = 21) ∧
    (#S = 4 → #(B.filter (S ⊆ ·)) = 5) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · rw [s5824_card_filter_subset hB (by omega), h]; decide

/-- Two blocks of an `S(5, 8, 24)` design intersecting in at least `5` points are equal. -/
theorem s5824_eq_of_five_le_card_inter (hB : B.IsTDesign 5 24 8 1) {O₁ O₂ : Finset V}
    (h₁ : O₁ ∈ B) (h₂ : O₂ ∈ B) (h5 : 5 ≤ #(O₁ ∩ O₂)) : O₁ = O₂ := by
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h5
  rcases Finset.subset_inter_iff.mp hSsub with ⟨hSO₁, hSO₂⟩
  obtain ⟨β, -, huniq⟩ := s5824_existsUnique_mem_of_card_five hB hScard
  exact (huniq O₁ ⟨h₁, hSO₁⟩).trans (huniq O₂ ⟨h₂, hSO₂⟩).symm

/-- In any `S(5, 8, 24)` design `B`, `506` blocks avoid any fixed point `p : V`. -/
theorem s5824_card_filter_notMem (hB : B.IsTDesign 5 24 8 1) (p : V) :
    #(B.filter (p ∉ ·)) = 506 := by
  have htot := Finset.card_filter_add_card_filter_not (s := B) (p ∈ ·)
  have hmem := s5824_card_filter_mem hB p
  have hcard := s5824_card_blocks hB
  omega

private lemma s5824_double_count_erase (hB : B.IsTDesign 5 24 8 1) {O : Finset V} (hO : O ∈ B)
    (k : ℕ) (hk : k ≤ 4) :
    ∑ m ∈ Finset.range 5,
        #((B.erase O).filter (fun O' ↦ #(O' ∩ O) = m)) * m.choose k =
      (8 : ℕ).choose k *
        ((24 - k).choose (5 - k) / (8 - k).choose (5 - k) - 1) := by
  set B' := B.erase O
  have hOcard : #O = 8 := hB.card_block hO
  have hmaps : ∀ O' ∈ B', #(O' ∩ O) ∈ Finset.range 5 := by
    intro O' hO'
    rw [Finset.mem_erase] at hO'
    rw [Finset.mem_range]
    by_contra! hge
    exact hO'.1 (s5824_eq_of_five_le_card_inter hB hO'.2 hO hge)
  have hfib : ∑ m ∈ Finset.range 5,
        #(B'.filter (fun O' ↦ #(O' ∩ O) = m)) * m.choose k =
      ∑ O' ∈ B', (#(O' ∩ O)).choose k := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun O' ↦ (#(O' ∩ O)).choose k)]
    refine Finset.sum_congr rfl fun m _ ↦ Eq.symm ?_
    rw [Finset.sum_congr rfl fun O' hO' ↦ by rw [(Finset.mem_filter.mp hO').2],
      Finset.sum_const, smul_eq_mul]
  rw [hfib]
  have hlhs : ∑ O' ∈ B', (#(O' ∩ O)).choose k =
      ∑ O' ∈ B', ∑ K ∈ O.powersetCard k, if K ⊆ O' then 1 else 0 := by
    refine Finset.sum_congr rfl fun O' _ ↦ ?_
    rw [← Finset.card_filter, ← Finset.card_powersetCard]
    congr 1
    ext K
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
    tauto
  rw [hlhs, Finset.sum_comm]
  have hrhs : ∑ K ∈ O.powersetCard k, (∑ O' ∈ B', if K ⊆ O' then 1 else 0) =
      ∑ _K ∈ O.powersetCard k,
        ((24 - k).choose (5 - k) / (8 - k).choose (5 - k) - 1) := by
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    rw [← Finset.card_filter]
    rcases Finset.mem_powersetCard.mp hK with ⟨hKO, hKcard⟩
    have herase : B'.filter (K ⊆ ·) = (B.filter (K ⊆ ·)).erase O := by
      ext O'
      simp only [B', Finset.mem_filter, Finset.mem_erase]
      tauto
    have hOmem : O ∈ B.filter (K ⊆ ·) := Finset.mem_filter.mpr ⟨hO, hKO⟩
    rw [herase, Finset.card_erase_of_mem hOmem,
      s5824_card_filter_subset hB (by omega), hKcard]
  rw [hrhs, Finset.sum_const, Finset.card_powersetCard, hOcard, smul_eq_mul]

private lemma s5824_inter_counts (hB : B.IsTDesign 5 24 8 1) {O : Finset V} (hO : O ∈ B) :
    let n := fun m ↦ #((B.erase O).filter (fun O' ↦ #(O' ∩ O) = m))
    n 0 = 30 ∧ n 1 = 0 ∧ n 2 = 448 ∧ n 3 = 0 ∧ n 4 = 280 := by
  intro n
  have hmaps : ∀ O' ∈ B.erase O, #(O' ∩ O) ∈ Finset.range 5 := by
    intro O' hO'
    rw [Finset.mem_erase] at hO'
    rw [Finset.mem_range]
    by_contra! hge
    exact hO'.1 (s5824_eq_of_five_le_card_inter hB hO'.2 hO hge)
  have htot : ∑ m ∈ Finset.range 5, n m = 758 := by
    have hc := Finset.card_eq_sum_card_fiberwise hmaps
    have hcard : #(B.erase O) = 758 := by
      rw [Finset.card_erase_of_mem hO, s5824_card_blocks hB]
    exact hc.symm.trans hcard
  have hk4 := s5824_double_count_erase hB hO 4 (by decide)
  have hk3 := s5824_double_count_erase hB hO 3 (by decide)
  have hk2 := s5824_double_count_erase hB hO 2 (by decide)
  have hk1 := s5824_double_count_erase hB hO 1 (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htot hk4 hk3 hk2 hk1
  have c4 : (0 : ℕ).choose 4 = 0 ∧ (1 : ℕ).choose 4 = 0 ∧ (2 : ℕ).choose 4 = 0 ∧
      (3 : ℕ).choose 4 = 0 ∧ (4 : ℕ).choose 4 = 1 ∧
      (8 : ℕ).choose 4 * ((24 - 4).choose (5 - 4) / (8 - 4).choose (5 - 4) - 1) = 280 := by
    decide
  have c3 : (0 : ℕ).choose 3 = 0 ∧ (1 : ℕ).choose 3 = 0 ∧ (2 : ℕ).choose 3 = 0 ∧
      (3 : ℕ).choose 3 = 1 ∧ (4 : ℕ).choose 3 = 4 ∧
      (8 : ℕ).choose 3 * ((24 - 3).choose (5 - 3) / (8 - 3).choose (5 - 3) - 1) = 1120 := by
    decide
  have c2 : (0 : ℕ).choose 2 = 0 ∧ (1 : ℕ).choose 2 = 0 ∧ (2 : ℕ).choose 2 = 1 ∧
      (3 : ℕ).choose 2 = 3 ∧ (4 : ℕ).choose 2 = 6 ∧
      (8 : ℕ).choose 2 * ((24 - 2).choose (5 - 2) / (8 - 2).choose (5 - 2) - 1) = 2128 := by
    decide
  have c1 : (0 : ℕ).choose 1 = 0 ∧ (1 : ℕ).choose 1 = 1 ∧ (2 : ℕ).choose 1 = 2 ∧
      (3 : ℕ).choose 1 = 3 ∧ (4 : ℕ).choose 1 = 4 ∧
      (8 : ℕ).choose 1 * ((24 - 1).choose (5 - 1) / (8 - 1).choose (5 - 1) - 1) = 2016 := by
    decide
  change n 0 + n 1 + n 2 + n 3 + n 4 = 758 at htot
  change n 0 * (0 : ℕ).choose 4 + n 1 * (1 : ℕ).choose 4 + n 2 * (2 : ℕ).choose 4 +
    n 3 * (3 : ℕ).choose 4 + n 4 * (4 : ℕ).choose 4 = _ at hk4
  change n 0 * (0 : ℕ).choose 3 + n 1 * (1 : ℕ).choose 3 + n 2 * (2 : ℕ).choose 3 +
    n 3 * (3 : ℕ).choose 3 + n 4 * (4 : ℕ).choose 3 = _ at hk3
  change n 0 * (0 : ℕ).choose 2 + n 1 * (1 : ℕ).choose 2 + n 2 * (2 : ℕ).choose 2 +
    n 3 * (3 : ℕ).choose 2 + n 4 * (4 : ℕ).choose 2 = _ at hk2
  change n 0 * (0 : ℕ).choose 1 + n 1 * (1 : ℕ).choose 1 + n 2 * (2 : ℕ).choose 1 +
    n 3 * (3 : ℕ).choose 1 + n 4 * (4 : ℕ).choose 1 = _ at hk1
  rw [c4.1, c4.2.1, c4.2.2.1, c4.2.2.2.1, c4.2.2.2.2.1, c4.2.2.2.2.2] at hk4
  rw [c3.1, c3.2.1, c3.2.2.1, c3.2.2.2.1, c3.2.2.2.2.1, c3.2.2.2.2.2] at hk3
  rw [c2.1, c2.2.1, c2.2.2.1, c2.2.2.2.1, c2.2.2.2.2.1, c2.2.2.2.2.2] at hk2
  rw [c1.1, c1.2.1, c1.2.2.1, c1.2.2.2.1, c1.2.2.2.2.1, c1.2.2.2.2.2] at hk1
  omega

/-- Any two blocks `O₁, O₂` in an `S(5, 8, 24)` design intersect in `0`, `2`, `4`, or `8`
points. -/
theorem s5824_card_inter_mem (hB : B.IsTDesign 5 24 8 1) {O₁ O₂ : Finset V}
    (h₁ : O₁ ∈ B) (h₂ : O₂ ∈ B) : #(O₁ ∩ O₂) ∈ ({0, 2, 4, 8} : Finset ℕ) := by
  by_cases heq : O₁ = O₂
  · subst heq
    rw [Finset.inter_self, hB.card_block h₁]
    decide
  · have hlt5 : #(O₁ ∩ O₂) < 5 := by
      by_contra! hge
      exact heq (s5824_eq_of_five_le_card_inter hB h₁ h₂ hge)
    rcases s5824_inter_counts hB h₂ with ⟨_, hn1, _, hn3, _⟩
    dsimp only at hn1 hn3
    have hnot1 : #(O₁ ∩ O₂) ≠ 1 := by
      intro h1
      have hmem : O₁ ∈ (B.erase O₂).filter (fun O' ↦ #(O' ∩ O₂) = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heq, h₁⟩, h1⟩
      exact absurd (Finset.card_pos.mpr ⟨O₁, hmem⟩) (by omega)
    have hnot3 : #(O₁ ∩ O₂) ≠ 3 := by
      intro h3
      have hmem : O₁ ∈ (B.erase O₂).filter (fun O' ↦ #(O' ∩ O₂) = 3) :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heq, h₁⟩, h3⟩
      exact absurd (Finset.card_pos.mpr ⟨O₁, hmem⟩) (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

/-- In any `S(5, 8, 24)` design `B`, `30` blocks are disjoint from a given block `O ∈ B`. -/
theorem s5824_card_filter_disjoint (hB : B.IsTDesign 5 24 8 1) {O : Finset V} (hO : O ∈ B) :
    #(B.filter (Disjoint O ·)) = 30 := by
  rcases s5824_inter_counts hB hO with ⟨hn0, -⟩
  have hOcard : #O = 8 := hB.card_block hO
  have heq : B.filter (Disjoint O ·) = (B.erase O).filter (fun O' ↦ #(O' ∩ O) = 0) := by
    ext O'
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.disjoint_iff_inter_eq_empty,
      Finset.card_eq_zero, Finset.inter_comm]
    refine ⟨fun ⟨hmem, hdisj⟩ ↦ ⟨⟨?_, hmem⟩, hdisj⟩, fun ⟨⟨_, hmem⟩, hdisj⟩ ↦ ⟨hmem, hdisj⟩⟩
    rintro rfl
    rw [Finset.inter_self] at hdisj
    simp [hdisj] at hOcard
  rw [heq]
  exact hn0

private lemma s5824_double_count_mem_point (hB : B.IsTDesign 5 24 8 1) {O : Finset V}
    (hO : O ∈ B) {p : V} (hp : p ∉ O) (k : ℕ) (hk : k ≤ 4) :
    ∑ r ∈ ({0, 2, 4} : Finset ℕ),
        #((B.filter (p ∈ ·)).filter (fun O' ↦ #(O' ∩ O) = r)) * r.choose k =
      (8 : ℕ).choose k *
        ((24 - (k + 1)).choose (5 - (k + 1)) / (8 - (k + 1)).choose (5 - (k + 1))) := by
  set Bp := B.filter (p ∈ ·)
  have hOcard : #O = 8 := hB.card_block hO
  have hmaps : ∀ O' ∈ Bp, #(O' ∩ O) ∈ ({0, 2, 4} : Finset ℕ) := by
    intro O' hO'
    rcases Finset.mem_filter.mp hO' with ⟨hO'B, hpO'⟩
    have hmem := s5824_card_inter_mem hB hO'B hO
    have hne8 : #(O' ∩ O) ≠ 8 := by
      intro h8
      have heq := s5824_eq_of_five_le_card_inter hB hO'B hO (by omega)
      exact hp (heq ▸ hpO')
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    omega
  have hfib : ∑ r ∈ ({0, 2, 4} : Finset ℕ),
        #(Bp.filter (fun O' ↦ #(O' ∩ O) = r)) * r.choose k =
      ∑ O' ∈ Bp, (#(O' ∩ O)).choose k := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun O' ↦ (#(O' ∩ O)).choose k)]
    refine Finset.sum_congr rfl fun r _ ↦ Eq.symm ?_
    rw [Finset.sum_congr rfl fun O' hO' ↦ by rw [(Finset.mem_filter.mp hO').2],
      Finset.sum_const, smul_eq_mul]
  rw [hfib]
  have hlhs : ∑ O' ∈ Bp, (#(O' ∩ O)).choose k =
      ∑ O' ∈ Bp, ∑ K ∈ O.powersetCard k, if K ⊆ O' then 1 else 0 := by
    refine Finset.sum_congr rfl fun O' _ ↦ ?_
    rw [← Finset.card_filter, ← Finset.card_powersetCard]
    congr 1
    ext K
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
    tauto
  rw [hlhs, Finset.sum_comm]
  have hrhs : ∑ K ∈ O.powersetCard k, (∑ O' ∈ Bp, if K ⊆ O' then 1 else 0) =
      ∑ _K ∈ O.powersetCard k,
        ((24 - (k + 1)).choose (5 - (k + 1)) / (8 - (k + 1)).choose (5 - (k + 1))) := by
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    rw [← Finset.card_filter]
    rcases Finset.mem_powersetCard.mp hK with ⟨hKO, hKcard⟩
    have hpK : p ∉ K := fun hpK ↦ hp (hKO hpK)
    have hfilt : Bp.filter (K ⊆ ·) = B.filter (insert p K ⊆ ·) := by
      ext O'
      simp only [Bp, Finset.mem_filter, Finset.insert_subset_iff]
      tauto
    have hcard_ins : #(insert p K) = k + 1 := by rw [Finset.card_insert_of_notMem hpK, hKcard]
    rw [hfilt, s5824_card_filter_subset hB (by omega), hcard_ins]
  rw [hrhs, Finset.sum_const, Finset.card_powersetCard, hOcard, smul_eq_mul]

/-- Given a block `O ∈ B` and an external point `p ∉ O` in an `S(5, 8, 24)` design `B`, `15`
blocks in `B` avoid `p` and are disjoint from `O`. -/
theorem s5824_card_filter_notMem_disjoint (hB : B.IsTDesign 5 24 8 1) {O : Finset V}
    (hO : O ∈ B) {p : V} (hp : p ∉ O) :
    #((B.filter (p ∉ ·)).filter (Disjoint O ·)) = 15 := by
  set Bp := B.filter (p ∈ ·)
  let m := fun r ↦ #(Bp.filter (fun O' ↦ #(O' ∩ O) = r))
  have hmaps : ∀ O' ∈ Bp, #(O' ∩ O) ∈ ({0, 2, 4} : Finset ℕ) := by
    intro O' hO'
    rcases Finset.mem_filter.mp hO' with ⟨hO'B, hpO'⟩
    have hmem := s5824_card_inter_mem hB hO'B hO
    have hne8 : #(O' ∩ O) ≠ 8 := by
      intro h8
      exact hp (s5824_eq_of_five_le_card_inter hB hO'B hO (by omega) ▸ hpO')
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    omega
  have htot : m 0 + m 2 + m 4 = 253 := by
    have hc := (Finset.card_eq_sum_card_fiberwise hmaps).symm.trans
      (s5824_card_filter_mem hB p)
    simpa [m, add_assoc] using hc
  have hk3 := s5824_double_count_mem_point hB hO hp 3 (by decide)
  have hk2 := s5824_double_count_mem_point hB hO hp 2 (by decide)
  have hsum3 : ∑ r ∈ ({0, 2, 4} : Finset ℕ), m r * r.choose 3 =
      m 0 * (0 : ℕ).choose 3 + (m 2 * (2 : ℕ).choose 3 + m 4 * (4 : ℕ).choose 3) := by
    simp
  have hsum2 : ∑ r ∈ ({0, 2, 4} : Finset ℕ), m r * r.choose 2 =
      m 0 * (0 : ℕ).choose 2 + (m 2 * (2 : ℕ).choose 2 + m 4 * (4 : ℕ).choose 2) := by
    simp
  change ∑ r ∈ ({0, 2, 4} : Finset ℕ), m r * r.choose 3 = _ at hk3
  change ∑ r ∈ ({0, 2, 4} : Finset ℕ), m r * r.choose 2 = _ at hk2
  rw [hsum3] at hk3
  rw [hsum2] at hk2
  have hc3 : (0 : ℕ).choose 3 = 0 ∧ (2 : ℕ).choose 3 = 0 ∧ (4 : ℕ).choose 3 = 4 ∧
      (8 : ℕ).choose 3 * ((24 - 4).choose (5 - 4) / (8 - 4).choose (5 - 4)) = 280 := by decide
  have hc2 : (0 : ℕ).choose 2 = 0 ∧ (2 : ℕ).choose 2 = 1 ∧ (4 : ℕ).choose 2 = 6 ∧
      (8 : ℕ).choose 2 * ((24 - 3).choose (5 - 3) / (8 - 3).choose (5 - 3)) = 588 := by decide
  rw [hc3.1, hc3.2.1, hc3.2.2.1, hc3.2.2.2] at hk3
  rw [hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2] at hk2
  have hm0 : m 0 = 15 := by omega
  have hD := s5824_card_filter_disjoint hB hO
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := B.filter (Disjoint O ·)) (p ∈ ·)
  have hD_in : #((B.filter (Disjoint O ·)).filter (p ∈ ·)) = m 0 := by
    congr 1
    ext O'
    simp only [Bp, Finset.mem_filter, Finset.disjoint_iff_inter_eq_empty, Finset.card_eq_zero,
      Finset.inter_comm]
    tauto
  have hD_out : (B.filter (p ∉ ·)).filter (Disjoint O ·) =
      (B.filter (Disjoint O ·)).filter (p ∉ ·) := Finset.filter_comm _ _ _
  rw [hD_out]
  omega

private lemma s5824_tetrad_extensions_partition (hB : B.IsTDesign 5 24 8 1) {T : Finset V}
    (hT : #T = 4) :
    #(B.filter (T ⊆ ·)) = 5 ∧
    (∀ S ∈ B.filter (T ⊆ ·), #(S \ T) = 4 ∧ S \ T ⊆ Finset.univ \ T) ∧
    (∀ S₁ ∈ B.filter (T ⊆ ·), ∀ S₂ ∈ B.filter (T ⊆ ·), S₁ ≠ S₂ →
      S₁ ∩ S₂ = T ∧ Disjoint (S₁ \ T) (S₂ \ T)) ∧
    (B.filter (T ⊆ ·)).biUnion (· \ T) = Finset.univ \ T := by
  have hcard5 : #(B.filter (T ⊆ ·)) = 5 := (s5824_card_filter_subset_of_card_eq hB).2.2.2 hT
  have hpiece : ∀ S ∈ B.filter (T ⊆ ·), #(S \ T) = 4 ∧ S \ T ⊆ Finset.univ \ T := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSB, hTS⟩
    refine ⟨?_, Finset.sdiff_subset_sdiff (Finset.subset_univ S) (Finset.Subset.refl T)⟩
    rw [Finset.card_sdiff_of_subset hTS, hB.card_block hSB, hT]
  have hpair : ∀ S₁ ∈ B.filter (T ⊆ ·), ∀ S₂ ∈ B.filter (T ⊆ ·), S₁ ≠ S₂ →
      S₁ ∩ S₂ = T ∧ Disjoint (S₁ \ T) (S₂ \ T) := by
    intro S₁ hS₁ S₂ hS₂ hne
    rcases Finset.mem_filter.mp hS₁ with ⟨hS₁B, hTS₁⟩
    rcases Finset.mem_filter.mp hS₂ with ⟨hS₂B, hTS₂⟩
    have hle4 : #(S₁ ∩ S₂) ≤ 4 := by
      by_contra! hgt
      exact hne (s5824_eq_of_five_le_card_inter hB hS₁B hS₂B hgt)
    have hinter : S₁ ∩ S₂ = T :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_inter hTS₁ hTS₂) (hT ▸ hle4)).symm
    refine ⟨hinter, Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
    rw [Finset.mem_sdiff] at hx₁ hx₂
    exact hx₁.2 (hinter ▸ Finset.mem_inter.mpr ⟨hx₁.1, hx₂.1⟩)
  refine ⟨hcard5, hpiece, hpair, ?_⟩
  have hsub : (B.filter (T ⊆ ·)).biUnion (· \ T) ⊆ Finset.univ \ T :=
    Finset.biUnion_subset.mpr fun S hS ↦ (hpiece S hS).2
  have hpdisj : Set.Pairwise (B.filter (T ⊆ ·) : Set (Finset V))
      (fun S₁ S₂ ↦ Disjoint (S₁ \ T) (S₂ \ T)) :=
    fun S₁ hS₁ S₂ hS₂ hne ↦ (hpair S₁ hS₁ S₂ hS₂ hne).2
  have hcard_bi : #((B.filter (T ⊆ ·)).biUnion (· \ T)) = 20 := by
    rw [Finset.card_biUnion hpdisj]
    calc
      ∑ S ∈ B.filter (T ⊆ ·), #(S \ T) = ∑ _S ∈ B.filter (T ⊆ ·), 4 :=
        Finset.sum_congr rfl fun S hS ↦ (hpiece S hS).1
      _ = #(B.filter (T ⊆ ·)) * 4 := by simp
      _ = 20 := by rw [hcard5]
  have hcard_compl : #(Finset.univ \ T) = 20 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hB.card_ground, hT]
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- **Symmetric-difference closure on tetrads**: if two blocks `O₁, O₂ ∈ B` of an `S(5, 8, 24)`
design meet in `4` points, then `(O₁ \ (O₁ ∩ O₂)) ∪ (O₂ \ (O₁ ∩ O₂))` is also a block in `B`. -/
theorem s5824_sdiff_union_sdiff_mem (hB : B.IsTDesign 5 24 8 1) {O₁ O₂ : Finset V}
    (h₁ : O₁ ∈ B) (h₂ : O₂ ∈ B) (h4 : #(O₁ ∩ O₂) = 4) :
    (O₁ \ (O₁ ∩ O₂)) ∪ (O₂ \ (O₁ ∩ O₂)) ∈ B := by
  set T₀ := O₁ ∩ O₂
  set T₁ := O₁ \ T₀
  set T₂ := O₂ \ T₀
  have hO₁card : #O₁ = 8 := hB.card_block h₁
  have hO₂card : #O₂ = 8 := hB.card_block h₂
  have hT₀O₁ : T₀ ⊆ O₁ := Finset.inter_subset_left
  have hT₀O₂ : T₀ ⊆ O₂ := Finset.inter_subset_right
  have hT₁card : #T₁ = 4 := by rw [Finset.card_sdiff_of_subset hT₀O₁, hO₁card, h4]
  have hT₂card : #T₂ = 4 := by rw [Finset.card_sdiff_of_subset hT₀O₂, hO₂card, h4]
  have hO₁_eq : T₀ ∪ T₁ = O₁ := Finset.union_sdiff_of_subset hT₀O₁
  have hO₂_eq : T₀ ∪ T₂ = O₂ := Finset.union_sdiff_of_subset hT₀O₂
  have hdisj01 : Disjoint T₀ T₁ := disjoint_sdiff_self_right
  have hdisj02 : Disjoint T₀ T₂ := disjoint_sdiff_self_right
  have hdisj1O₂ : Disjoint T₁ O₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hxO2
    rw [Finset.mem_sdiff] at hx1
    exact hx1.2 (Finset.mem_inter.mpr ⟨hx1.1, hxO2⟩)
  have hdisj12 : Disjoint T₁ T₂ := hdisj1O₂.mono_right Finset.sdiff_subset
  rcases s5824_tetrad_extensions_partition hB hT₁card with ⟨_, hpiece, hpair, hpart⟩
  set B₁ := (B.filter (T₁ ⊆ ·)).erase O₁
  have hO₁_mem : O₁ ∈ B.filter (T₁ ⊆ ·) := Finset.mem_filter.mpr ⟨h₁, Finset.sdiff_subset⟩
  have hS'_props : ∀ S' ∈ B₁, S' ∈ B ∧ T₁ ⊆ S' ∧ Disjoint S' T₀ ∧
      S' ∩ T₂ = S' ∩ O₂ ∧ #(S' ∩ T₂) ∈ ({0, 2, 4} : Finset ℕ) := by
    intro S' hS'
    rcases Finset.mem_erase.mp hS' with ⟨hneO₁, hS'filt⟩
    rcases Finset.mem_filter.mp hS'filt with ⟨hS'B, hT₁S'⟩
    have hinterO₁ : S' ∩ O₁ = T₁ := (hpair S' hS'filt O₁ hO₁_mem hneO₁).1
    have hdisjS'0 : Disjoint S' T₀ := by
      rw [Finset.disjoint_left]
      intro x hxS' hx0
      have hxT₁ : x ∈ T₁ := hinterO₁ ▸ Finset.mem_inter.mpr ⟨hxS', hT₀O₁ hx0⟩
      exact Finset.disjoint_left.mp hdisj01 hx0 hxT₁
    have hinterT₂ : S' ∩ T₂ = S' ∩ O₂ := by
      rw [← hO₂_eq, Finset.inter_union_distrib_left,
        Finset.disjoint_iff_inter_eq_empty.mp hdisjS'0, Finset.empty_union]
    have hneO₂ : S' ≠ O₂ := by
      rintro rfl
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #T₁)
      exact Finset.disjoint_left.mp hdisj1O₂ ha (hT₁S' ha)
    have hmem_inter := s5824_card_inter_mem hB hS'B h₂
    have hlt5 : #(S' ∩ O₂) < 5 := by
      by_contra! hge
      exact hneO₂ (s5824_eq_of_five_le_card_inter hB hS'B h₂ hge)
    have hmem024 : #(S' ∩ T₂) ∈ ({0, 2, 4} : Finset ℕ) := by
      rw [hinterT₂]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_inter ⊢
      omega
    exact ⟨hS'B, hT₁S', hdisjS'0, hinterT₂, hmem024⟩
  have hcoverT₂ : ∀ x ∈ T₂, ∃ S' ∈ B₁, x ∈ S' := by
    intro x hxT₂
    have hx_compl : x ∈ Finset.univ \ T₁ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hdisj12 hxT₂⟩
    rw [← hpart, Finset.mem_biUnion] at hx_compl
    rcases hx_compl with ⟨S', hS'filt, hxS'⟩
    have hneO₁ : S' ≠ O₁ := by
      intro h
      rw [h] at hxS'
      exact (Finset.mem_sdiff.mp hxT₂).2
        (Finset.mem_inter.mpr ⟨Finset.sdiff_subset hxS', Finset.sdiff_subset hxT₂⟩)
    exact ⟨S', Finset.mem_erase.mpr ⟨hneO₁, hS'filt⟩, Finset.sdiff_subset hxS'⟩
  by_cases hex4 : ∃ S' ∈ B₁, #(S' ∩ T₂) = 4
  · rcases hex4 with ⟨S', hS', hcard4⟩
    rcases hS'_props S' hS' with ⟨hS'B, hT₁S', -, -, -⟩
    have hT₂S' : T₂ ⊆ S' := by
      have heq : S' ∩ T₂ = T₂ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact heq ▸ Finset.inter_subset_left
    have hunion_sub : T₁ ∪ T₂ ⊆ S' := Finset.union_subset hT₁S' hT₂S'
    have hunion_card : #(T₁ ∪ T₂) = 8 := by
      rw [Finset.card_union_of_disjoint hdisj12, hT₁card, hT₂card]
    have heqS' : T₁ ∪ T₂ = S' :=
      Finset.eq_of_subset_of_card_le hunion_sub (by rw [hB.card_block hS'B, hunion_card])
    exact heqS' ▸ hS'B
  · push Not at hex4
    obtain ⟨d₁, hd₁T₂⟩ := Finset.card_pos.mp (by omega : 0 < #T₂)
    obtain ⟨S'₁, hS'₁, hd₁S'₁⟩ := hcoverT₂ d₁ hd₁T₂
    have hcard_S'₁T₂ : #(S'₁ ∩ T₂) = 2 := by
      have hm := (hS'_props S'₁ hS'₁).2.2.2.2
      have hne4 := hex4 S'₁ hS'₁
      have hpos : 0 < #(S'₁ ∩ T₂) :=
        Finset.card_pos.mpr ⟨d₁, Finset.mem_inter.mpr ⟨hd₁S'₁, hd₁T₂⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    have hsdiff_pos : 0 < #(T₂ \ (S'₁ ∩ T₂)) := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hT₂card, hcard_S'₁T₂]
      decide
    obtain ⟨d₃, hd₃_mem⟩ := Finset.card_pos.mp hsdiff_pos
    rw [Finset.mem_sdiff, Finset.mem_inter, not_and] at hd₃_mem
    have hd₃T₂ : d₃ ∈ T₂ := hd₃_mem.1
    have hd₃_notS'₁ : d₃ ∉ S'₁ := fun h ↦ hd₃_mem.2 h hd₃T₂
    have hd₁_ne_d₃ : d₁ ≠ d₃ := fun h ↦ hd₃_notS'₁ (h ▸ hd₁S'₁)
    obtain ⟨S'₂, hS'₂, hd₃S'₂⟩ := hcoverT₂ d₃ hd₃T₂
    have hS'₁_ne_S'₂ : S'₁ ≠ S'₂ := fun h ↦ hd₃_notS'₁ (h ▸ hd₃S'₂)
    have hcard_S'₂T₂ : #(S'₂ ∩ T₂) = 2 := by
      have hm := (hS'_props S'₂ hS'₂).2.2.2.2
      have hne4 := hex4 S'₂ hS'₂
      have hpos : 0 < #(S'₂ ∩ T₂) :=
        Finset.card_pos.mpr ⟨d₃, Finset.mem_inter.mpr ⟨hd₃S'₂, hd₃T₂⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    have hdisj_T₂_pieces : Disjoint (S'₁ ∩ T₂) (S'₂ ∩ T₂) := by
      have hp := (hpair S'₁ (Finset.mem_erase.mp hS'₁).2 S'₂
        (Finset.mem_erase.mp hS'₂).2 hS'₁_ne_S'₂).2
      refine hp.mono ?_ ?_ <;>
        · intro x hx
          rw [Finset.mem_inter] at hx
          exact Finset.mem_sdiff.mpr ⟨hx.1, Finset.disjoint_right.mp hdisj12 hx.2⟩
    have hT₂_decomp : (S'₁ ∩ T₂) ∪ (S'₂ ∩ T₂) = T₂ := by
      refine Finset.eq_of_subset_of_card_le
        (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right) ?_
      rw [Finset.card_union_of_disjoint hdisj_T₂_pieces, hcard_S'₁T₂, hcard_S'₂T₂, hT₂card]
    obtain ⟨a₀, ha₀T₁⟩ := Finset.card_pos.mp (by omega : 0 < #T₁)
    set A₃ := T₁.erase a₀
    have hA₃_sub : A₃ ⊆ T₁ := Finset.erase_subset a₀ T₁
    have hA₃_card : #A₃ = 3 := by rw [Finset.card_erase_of_mem ha₀T₁, hT₁card]
    have hdisj_A₃_pair : Disjoint A₃ {d₁, d₃} := by
      refine hdisj12.mono hA₃_sub ?_
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hd₁T₂, hd₃T₂⟩
    have hfive_card : #(A₃ ∪ {d₁, d₃}) = 5 := by
      rw [Finset.card_union_of_disjoint hdisj_A₃_pair, hA₃_card, Finset.card_pair hd₁_ne_d₃]
    obtain ⟨Osh, ⟨hOshB, hfive_sub⟩, -⟩ := s5824_existsUnique_mem_of_card_five hB hfive_card
    have hA₃_Osh : A₃ ⊆ Osh := Finset.subset_union_left.trans hfive_sub
    have hd₁_Osh : d₁ ∈ Osh := hfive_sub (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    have hd₃_Osh : d₃ ∈ Osh :=
      hfive_sub
        (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hOsh_ne_O₁ : Osh ≠ O₁ := by
      rintro rfl
      exact (Finset.mem_sdiff.mp hd₁T₂).2
        (Finset.mem_inter.mpr ⟨hd₁_Osh, Finset.sdiff_subset hd₁T₂⟩)
    have hOsh_inter_O₁ : #(Osh ∩ O₁) = 4 := by
      have hm := s5824_card_inter_mem hB hOshB h₁
      have hge3 : 3 ≤ #(Osh ∩ O₁) := by
        rw [← hA₃_card]
        exact Finset.card_le_card
          (Finset.subset_inter hA₃_Osh (hA₃_sub.trans Finset.sdiff_subset))
      have hlt5 : #(Osh ∩ O₁) < 5 := by
        by_contra! hge
        exact hOsh_ne_O₁ (s5824_eq_of_five_le_card_inter hB hOshB h₁ hge)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    have ha₀_not_Osh : a₀ ∉ Osh := by
      intro ha₀Osh
      have hT₁_Osh : T₁ ⊆ Osh := by
        rw [← Finset.insert_erase ha₀T₁, Finset.insert_subset_iff]
        exact ⟨ha₀Osh, hA₃_Osh⟩
      have hd₁_not_T₁ : d₁ ∉ T₁ := Finset.disjoint_right.mp hdisj12 hd₁T₂
      have hsub5 : insert d₁ T₁ ⊆ Osh ∩ S'₁ :=
        Finset.subset_inter (Finset.insert_subset_iff.mpr ⟨hd₁_Osh, hT₁_Osh⟩)
          (Finset.insert_subset_iff.mpr ⟨hd₁S'₁, (hS'_props S'₁ hS'₁).2.1⟩)
      have hcard5 : #(insert d₁ T₁) = 5 := by
        rw [Finset.card_insert_of_notMem hd₁_not_T₁, hT₁card]
      have heq_S'₁ : Osh = S'₁ :=
        s5824_eq_of_five_le_card_inter hB hOshB (hS'_props S'₁ hS'₁).1
          (hcard5 ▸ Finset.card_le_card hsub5)
      exact hd₃_notS'₁ (heq_S'₁ ▸ hd₃_Osh)
    have hOsh_inter_T₁ : Osh ∩ T₁ = A₃ := by
      ext x
      simp only [A₃, Finset.mem_inter, Finset.mem_erase]
      refine ⟨fun ⟨hxO, hxT₁⟩ ↦ ⟨fun h ↦ ha₀_not_Osh (h ▸ hxO), hxT₁⟩,
        fun hx ↦ ⟨hA₃_Osh (Finset.mem_erase.mpr hx), hx.2⟩⟩
    have hOsh_T₀_card : #(Osh ∩ T₀) = 1 := by
      have hsplit : Osh ∩ O₁ = (Osh ∩ T₀) ∪ (Osh ∩ T₁) := by
        rw [← hO₁_eq, Finset.inter_union_distrib_left]
      have hdisj_inter : Disjoint (Osh ∩ T₀) (Osh ∩ T₁) :=
        hdisj01.mono Finset.inter_subset_right Finset.inter_subset_right
      have hc := congrArg Finset.card hsplit
      rw [hOsh_inter_O₁, Finset.card_union_of_disjoint hdisj_inter, hOsh_inter_T₁, hA₃_card] at hc
      omega
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hOsh_T₀_card
    have hz_mem : z ∈ Osh ∩ T₀ := hz_eq ▸ Finset.mem_singleton_self z
    rcases Finset.mem_inter.mp hz_mem with ⟨hzOsh, hzT₀⟩
    have hOsh_ne_O₂ : Osh ≠ O₂ := by
      rintro rfl
      obtain ⟨a₁, ha₁A₃⟩ := Finset.card_pos.mp (by omega : 0 < #A₃)
      exact Finset.disjoint_left.mp hdisj1O₂ (hA₃_sub ha₁A₃) (hA₃_Osh ha₁A₃)
    have hOsh_inter_O₂ : #(Osh ∩ O₂) = 4 := by
      have hm := s5824_card_inter_mem hB hOshB h₂
      have hz_ne_d₁ : z ≠ d₁ := fun h ↦ Finset.disjoint_left.mp hdisj02 hzT₀ (h ▸ hd₁T₂)
      have hz_ne_d₃ : z ≠ d₃ := fun h ↦ Finset.disjoint_left.mp hdisj02 hzT₀ (h ▸ hd₃T₂)
      have hsub3 : ({z, d₁, d₃} : Finset V) ⊆ Osh ∩ O₂ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hzOsh, hT₀O₂ hzT₀⟩
        · exact Finset.mem_inter.mpr ⟨hd₁_Osh, Finset.sdiff_subset hd₁T₂⟩
        · exact Finset.mem_inter.mpr ⟨hd₃_Osh, Finset.sdiff_subset hd₃T₂⟩
      have hcard3 : #({z, d₁, d₃} : Finset V) = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hz_ne_d₁, hz_ne_d₃]),
          Finset.card_pair hd₁_ne_d₃]
      have hge3 : 3 ≤ #(Osh ∩ O₂) := hcard3 ▸ Finset.card_le_card hsub3
      have hlt5 : #(Osh ∩ O₂) < 5 := by
        by_contra! hge
        exact hOsh_ne_O₂ (s5824_eq_of_five_le_card_inter hB hOshB h₂ hge)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    have hOsh_T₂_card : #(Osh ∩ T₂) = 3 := by
      have hsplit : Osh ∩ O₂ = (Osh ∩ T₀) ∪ (Osh ∩ T₂) := by
        rw [← hO₂_eq, Finset.inter_union_distrib_left]
      have hdisj_inter : Disjoint (Osh ∩ T₀) (Osh ∩ T₂) :=
        hdisj02.mono Finset.inter_subset_right Finset.inter_subset_right
      have hc := congrArg Finset.card hsplit
      rw [hOsh_inter_O₂, Finset.card_union_of_disjoint hdisj_inter, hOsh_T₀_card] at hc
      omega
    have hOsh_ne_S'₁ : Osh ≠ S'₁ := by
      intro h
      rw [h] at hzOsh
      exact Finset.disjoint_left.mp (hS'_props S'₁ hS'₁).2.2.1 hzOsh hzT₀
    have hOsh_inter_S'₁ : Osh ∩ S'₁ = insert d₁ A₃ := by
      have hd₁_not_A₃ : d₁ ∉ A₃ := fun h ↦ Finset.disjoint_left.mp hdisj12 (hA₃_sub h) hd₁T₂
      have hsub4 : insert d₁ A₃ ⊆ Osh ∩ S'₁ :=
        Finset.subset_inter (Finset.insert_subset_iff.mpr ⟨hd₁_Osh, hA₃_Osh⟩)
          (Finset.insert_subset_iff.mpr ⟨hd₁S'₁, hA₃_sub.trans (hS'_props S'₁ hS'₁).2.1⟩)
      have hcard4 : #(insert d₁ A₃) = 4 := by
        rw [Finset.card_insert_of_notMem hd₁_not_A₃, hA₃_card]
      have hle4 : #(Osh ∩ S'₁) ≤ 4 := by
        by_contra! hgt
        exact hOsh_ne_S'₁ (s5824_eq_of_five_le_card_inter hB hOshB (hS'_props S'₁ hS'₁).1 hgt)
      exact (Finset.eq_of_subset_of_card_le hsub4 (hcard4 ▸ hle4)).symm
    have hOsh_S'₁T₂_card : #(Osh ∩ (S'₁ ∩ T₂)) = 1 := by
      have heq : Osh ∩ (S'₁ ∩ T₂) = {d₁} := by
        rw [← Finset.inter_assoc, hOsh_inter_S'₁]
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨hx, hxT₂⟩ ↦ ?_, fun hx ↦ ⟨Or.inl hx, hx ▸ hd₁T₂⟩⟩
        rcases hx with rfl | hxA₃
        · rfl
        · exact absurd hxT₂ (Finset.disjoint_left.mp hdisj12 (hA₃_sub hxA₃))
      rw [heq, Finset.card_singleton]
    have hOsh_S'₂T₂_card : #(Osh ∩ (S'₂ ∩ T₂)) = 2 := by
      have hsplit : Osh ∩ T₂ = (Osh ∩ (S'₁ ∩ T₂)) ∪ (Osh ∩ (S'₂ ∩ T₂)) := by
        nth_rw 1 [← hT₂_decomp]
        rw [Finset.inter_union_distrib_left]
      have hdisj_inter : Disjoint (Osh ∩ (S'₁ ∩ T₂)) (Osh ∩ (S'₂ ∩ T₂)) :=
        hdisj_T₂_pieces.mono Finset.inter_subset_right Finset.inter_subset_right
      have hc := congrArg Finset.card hsplit
      rw [hOsh_T₂_card, Finset.card_union_of_disjoint hdisj_inter, hOsh_S'₁T₂_card] at hc
      omega
    have hS'₂T₂_sub_Osh : S'₂ ∩ T₂ ⊆ Osh := by
      have heq : Osh ∩ (S'₂ ∩ T₂) = S'₂ ∩ T₂ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact heq ▸ Finset.inter_subset_left
    have hsub5_S'₂ : A₃ ∪ (S'₂ ∩ T₂) ⊆ Osh ∩ S'₂ :=
      Finset.subset_inter (Finset.union_subset hA₃_Osh hS'₂T₂_sub_Osh)
        (Finset.union_subset (hA₃_sub.trans (hS'_props S'₂ hS'₂).2.1) Finset.inter_subset_left)
    have hcard5_S'₂ : #(A₃ ∪ (S'₂ ∩ T₂)) = 5 := by
      have hdisj_u : Disjoint A₃ (S'₂ ∩ T₂) := hdisj12.mono hA₃_sub Finset.inter_subset_right
      rw [Finset.card_union_of_disjoint hdisj_u, hA₃_card, hcard_S'₂T₂]
    have heq_S'₂ : Osh = S'₂ :=
      s5824_eq_of_five_le_card_inter hB hOshB (hS'_props S'₂ hS'₂).1
        (hcard5_S'₂ ▸ Finset.card_le_card hsub5_S'₂)
    exact (Finset.disjoint_left.mp (hS'_props S'₂ hS'₂).2.2.1 (heq_S'₂ ▸ hzOsh) hzT₀).elim

/-- **Sextet theorem for `S(5, 8, 24)`**: every `4`-element subset `T₀ ⊆ V` extends to a partition
`T : Fin 6 → Finset V` of `V` into six pairwise disjoint tetrads with `T 0 = T₀` such that the
union `T i ∪ T j` of any two distinct tetrads is an octad in `B`. -/
theorem s5824_exists_sextet (hB : B.IsTDesign 5 24 8 1) {T₀ : Finset V} (hT₀ : #T₀ = 4) :
    ∃ T : Fin 6 → Finset V,
      T 0 = T₀ ∧
      (∀ i, #(T i) = 4) ∧
      Pairwise (fun i j ↦ Disjoint (T i) (T j)) ∧
      (Finset.univ.biUnion T = Finset.univ) ∧
      ∀ i j, i ≠ j → T i ∪ T j ∈ B := by
  rcases s5824_tetrad_extensions_partition hB hT₀ with ⟨hcard5, hpiece, hpair, -⟩
  set BT₀ := B.filter (T₀ ⊆ ·)
  have hfin_card : Fintype.card BT₀ = 5 := (Fintype.card_coe BT₀).trans hcard5
  let e : Fin 5 ≃ BT₀ := (Fintype.equivFinOfCardEq hfin_card).symm
  let T : Fin 6 → Finset V := Fin.cases T₀ (fun k : Fin 5 ↦ (e k).1 \ T₀)
  have hT_card : ∀ i, #(T i) = 4 := by
    refine Fin.cases hT₀ fun k ↦ ?_
    exact (hpiece (e k).1 (e k).2).1
  have hT_disj : Pairwise (fun i j ↦ Disjoint (T i) (T j)) := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ k₂ =>
        simpa [T] using (disjoint_sdiff_self_right : Disjoint T₀ ((e k₂).1 \ T₀))
    | succ k₁ =>
      induction j using Fin.cases with
      | zero =>
        simpa [T] using (disjoint_sdiff_self_left : Disjoint ((e k₁).1 \ T₀) T₀)
      | succ k₂ =>
        have hk : k₁ ≠ k₂ := fun h ↦ hij (congrArg Fin.succ h)
        have hne_val : (e k₁).1 ≠ (e k₂).1 := fun h ↦ hk (e.injective (Subtype.ext h))
        simpa [T] using (hpair (e k₁).1 (e k₁).2 (e k₂).1 (e k₂).2 hne_val).2
  have hT_cov : Finset.univ.biUnion T = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    have hp : Set.Pairwise ((Finset.univ : Finset (Fin 6)) : Set (Fin 6))
        (fun i j ↦ Disjoint (T i) (T j)) :=
      fun i _ j _ hij ↦ hT_disj hij
    rw [Finset.card_biUnion hp]
    calc
      #(Finset.univ : Finset V) = 24 := by rw [Finset.card_univ, hB.card_ground]
      _ ≤ ∑ i : Fin 6, #(T i) := by simp [hT_card]
  have hT_mem : ∀ i j, i ≠ j → T i ∪ T j ∈ B := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ k₂ =>
        rcases Finset.mem_filter.mp (e k₂).2 with ⟨hmemB, hsub⟩
        simpa [T, Finset.union_sdiff_of_subset hsub] using hmemB
    | succ k₁ =>
      induction j using Fin.cases with
      | zero =>
        rcases Finset.mem_filter.mp (e k₁).2 with ⟨hmemB, hsub⟩
        simpa [T, Finset.sdiff_union_of_subset hsub] using hmemB
      | succ k₂ =>
        have hk : k₁ ≠ k₂ := fun h ↦ hij (congrArg Fin.succ h)
        have hne_val : (e k₁).1 ≠ (e k₂).1 := fun h ↦ hk (e.injective (Subtype.ext h))
        have hinter_eq : (e k₁).1 ∩ (e k₂).1 = T₀ :=
          (hpair (e k₁).1 (e k₁).2 (e k₂).1 (e k₂).2 hne_val).1
        have h1B : (e k₁).1 ∈ B := (Finset.mem_filter.mp (e k₁).2).1
        have h2B : (e k₂).1 ∈ B := (Finset.mem_filter.mp (e k₂).2).1
        have h4_inter : #((e k₁).1 ∩ (e k₂).1) = 4 := hinter_eq.symm ▸ hT₀
        simpa [T, hinter_eq] using s5824_sdiff_union_sdiff_mem hB h1B h2B h4_inter
  exact ⟨T, rfl, hT_card, hT_disj, hT_cov, hT_mem⟩

/-- Given two blocks `U, W ∈ B` of an `S(5, 8, 24)` design meeting in `4` points and any point
`p : V`, there exists a block `Z ∈ B` avoiding `p` and disjoint from both `U` and `W`. -/
theorem s5824_exists_disjoint_octad_of_card_inter_eq_four (hB : B.IsTDesign 5 24 8 1)
    {U W : Finset V} (hU : U ∈ B) (hW : W ∈ B) (h4 : #(U ∩ W) = 4) (p : V) :
    ∃ Z ∈ B, p ∉ Z ∧ Disjoint Z U ∧ Disjoint Z W := by
  set T₀ := U ∩ W
  obtain ⟨T, hT0, hTcard, hTdisj, hTcov, hTmem⟩ := s5824_exists_sextet hB h4
  have hU_sdiff_pos : 0 < #(U \ T₀) := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hB.card_block hU, h4]
    decide
  obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp hU_sdiff_pos
  rw [Finset.mem_sdiff] at hu_mem
  have hu_bi : u ∈ Finset.univ.biUnion T := hTcov.symm ▸ Finset.mem_univ u
  obtain ⟨i₁, -, hui₁⟩ := Finset.mem_biUnion.mp hu_bi
  have hi₁_ne0 : i₁ ≠ 0 := by
    rintro rfl
    exact hu_mem.2 (hT0 ▸ hui₁)
  have hU_eq : T 0 ∪ T i₁ = U := by
    have hmem_u : T 0 ∪ T i₁ ∈ B := hTmem 0 i₁ hi₁_ne0.symm
    have hsub5 : insert u T₀ ⊆ (T 0 ∪ T i₁) ∩ U := by
      refine Finset.subset_inter ?_
        (Finset.insert_subset_iff.mpr ⟨hu_mem.1, Finset.inter_subset_left⟩)
      rw [hT0]
      exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ hui₁, Finset.subset_union_left⟩
    have hcard5 : #(insert u T₀) = 5 := by
      rw [Finset.card_insert_of_notMem hu_mem.2, h4]
    exact s5824_eq_of_five_le_card_inter hB hmem_u hU
      (hcard5.symm.le.trans (Finset.card_le_card hsub5))
  have hW_sdiff_pos : 0 < #(W \ T₀) := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hB.card_block hW, h4]
    decide
  obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp hW_sdiff_pos
  rw [Finset.mem_sdiff] at hw_mem
  have hw_bi : w ∈ Finset.univ.biUnion T := hTcov.symm ▸ Finset.mem_univ w
  obtain ⟨i₂, -, hwi₂⟩ := Finset.mem_biUnion.mp hw_bi
  have hi₂_ne0 : i₂ ≠ 0 := by
    rintro rfl
    exact hw_mem.2 (hT0 ▸ hwi₂)
  have hW_eq : T 0 ∪ T i₂ = W := by
    have hmem_w : T 0 ∪ T i₂ ∈ B := hTmem 0 i₂ hi₂_ne0.symm
    have hsub5 : insert w T₀ ⊆ (T 0 ∪ T i₂) ∩ W := by
      refine Finset.subset_inter ?_
        (Finset.insert_subset_iff.mpr ⟨hw_mem.1, Finset.inter_subset_right⟩)
      rw [hT0]
      exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ hwi₂, Finset.subset_union_left⟩
    have hcard5 : #(insert w T₀) = 5 := by
      rw [Finset.card_insert_of_notMem hw_mem.2, h4]
    exact s5824_eq_of_five_le_card_inter hB hmem_w hW
      (hcard5.symm.le.trans (Finset.card_le_card hsub5))
  have hp_bi : p ∈ Finset.univ.biUnion T := hTcov.symm ▸ Finset.mem_univ p
  obtain ⟨ip, -, hpip⟩ := Finset.mem_biUnion.mp hp_bi
  set bad : Finset (Fin 6) := {0, i₁, i₂, ip}
  have hbad_le : #bad ≤ 4 := by
    calc
      #({0, i₁, i₂, ip} : Finset (Fin 6)) ≤ #({i₁, i₂, ip} : Finset (Fin 6)) + 1 :=
        Finset.card_insert_le _ _
      _ ≤ #({i₂, ip} : Finset (Fin 6)) + 1 + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ #({ip} : Finset (Fin 6)) + 1 + 1 + 1 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp
  have hgood_gt1 : 1 < #(Finset.univ \ bad) := by
    have hs := Finset.card_sdiff_of_subset (Finset.subset_univ bad)
    rw [Finset.card_univ, Fintype.card_fin] at hs
    omega
  obtain ⟨i₃, hi₃, i₄, hi₄, hi₃₄⟩ := Finset.one_lt_card.mp hgood_gt1
  rw [Finset.mem_sdiff] at hi₃ hi₄
  have hi₃_not : i₃ ≠ 0 ∧ i₃ ≠ i₁ ∧ i₃ ≠ i₂ ∧ i₃ ≠ ip := by
    simpa [bad] using hi₃.2
  have hi₄_not : i₄ ≠ 0 ∧ i₄ ≠ i₁ ∧ i₄ ≠ i₂ ∧ i₄ ≠ ip := by
    simpa [bad] using hi₄.2
  refine ⟨T i₃ ∪ T i₄, hTmem i₃ i₄ hi₃₄, ?_, ?_, ?_⟩
  · intro hpZ
    rcases Finset.mem_union.mp hpZ with hp3 | hp4
    · exact Finset.disjoint_left.mp (hTdisj hi₃_not.2.2.2) hp3 hpip
    · exact Finset.disjoint_left.mp (hTdisj hi₄_not.2.2.2) hp4 hpip
  · rw [← hU_eq, Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    exact ⟨⟨hTdisj hi₃_not.1, hTdisj hi₃_not.2.1⟩, ⟨hTdisj hi₄_not.1, hTdisj hi₄_not.2.1⟩⟩
  · rw [← hW_eq, Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    exact ⟨⟨hTdisj hi₃_not.1, hTdisj hi₃_not.2.2.1⟩, ⟨hTdisj hi₄_not.1, hTdisj hi₄_not.2.2.1⟩⟩

end SteinerS5824

section GolayOctads

/-- The `759` octads on `Fin 24`, defined as the coordinate supports `{i : Fin 24 | x i ≠ 0}` of
codewords `x ∈ TauCeti.BinaryGolay.code` of Hamming weight `8`. -/
def golayOctads : Finset (Finset (Fin 24)) :=
  (((Finset.univ : Finset (Fin 12 → ZMod 2)).image
    (fun a ↦ Fin.append a (Matrix.vecMul a TauCeti.BinaryGolay.block))).filter
    (fun x ↦ hammingNorm x = 8)).image
    (fun x ↦ Finset.univ.filter (fun i ↦ x i ≠ 0))

/-- Unapplied definitional characterization of `BlockDesign.golayOctads`. -/
theorem golayOctads_def :
    golayOctads =
      (((Finset.univ : Finset (Fin 12 → ZMod 2)).image
        (fun a ↦ Fin.append a (Matrix.vecMul a TauCeti.BinaryGolay.block))).filter
        (fun x ↦ hammingNorm x = 8)).image
        (fun x ↦ Finset.univ.filter (fun i ↦ x i ≠ 0)) := by
  unfold golayOctads
  rfl

/-- Membership in `BlockDesign.golayOctads` iff `O` is the support of a weight-`8` codeword of
`TauCeti.BinaryGolay.code`. -/
@[simp, grind =]
theorem mem_golayOctads_iff {O : Finset (Fin 24)} :
    O ∈ golayOctads ↔
      ∃ x ∈ TauCeti.BinaryGolay.code,
        hammingNorm x = 8 ∧ Finset.univ.filter (fun i ↦ x i ≠ 0) = O := by
  simp [golayOctads_def, TauCeti.BinaryGolay.mem_code_iff]

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := a.val_lt
  have hcast : (a.val : ZMod 2) = a := ZMod.natCast_zmod_val a
  obtain h0 | h1 : a.val = 0 ∨ a.val = 1 := by omega
  · left; rw [← hcast, h0, Nat.cast_zero]
  · right; rw [← hcast, h1, Nat.cast_one]

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by
  rw [one_add_one_eq_two]
  exact ZMod.natCast_self 2

private lemma zmod2_support_injective :
    Function.Injective (fun x : Fin 24 → ZMod 2 ↦ Finset.univ.filter (fun i ↦ x i ≠ 0)) := by
  intro x₁ x₂ h
  funext i
  have hi := Finset.ext_iff.mp h i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rcases zmod2_eq_zero_or_one (x₁ i) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (x₂ i) with h2 | h2 <;>
    simp [h1, h2] at hi ⊢

/-- Every octad `O ∈ golayOctads` has cardinality `8`. -/
theorem card_of_mem_golayOctads {O : Finset (Fin 24)} (hO : O ∈ golayOctads) : #O = 8 := by
  rcases mem_golayOctads_iff.mp hO with ⟨x, -, hx8, rfl⟩
  exact hx8

/-- There are `759` octads in `BlockDesign.golayOctads`. -/
@[simp, grind =]
theorem card_golayOctads : #golayOctads = 759 := by
  rw [golayOctads_def, Finset.card_image_of_injective _ zmod2_support_injective]
  have hw := TauCeti.BinaryGolay.weightDistribution_code 8
  rw [Set.weightDistribution_eq_card_filter (Set.toFinite _)] at hw
  have hfilt : ((Set.toFinite (TauCeti.BinaryGolay.code : Set (Fin 24 → ZMod 2))).toFinset.filter
      (fun x ↦ hammingNorm x = 8)) =
      (((Finset.univ : Finset (Fin 12 → ZMod 2)).image
        (fun a ↦ Fin.append a (Matrix.vecMul a TauCeti.BinaryGolay.block))).filter
        (fun x ↦ hammingNorm x = 8)) := by
    ext x
    simp [TauCeti.BinaryGolay.mem_code_iff]
  rw [hfilt] at hw
  simpa using hw

private lemma zmod2_support_add (x₁ x₂ : Fin 24 → ZMod 2) :
    Finset.univ.filter (fun i ↦ (x₁ + x₂) i ≠ 0) =
      (Finset.univ.filter (fun i ↦ x₁ i ≠ 0) \ Finset.univ.filter (fun i ↦ x₂ i ≠ 0)) ∪
      (Finset.univ.filter (fun i ↦ x₂ i ≠ 0) \ Finset.univ.filter (fun i ↦ x₁ i ≠ 0)) := by
  ext i
  simp only [Pi.add_apply, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_sdiff]
  rcases zmod2_eq_zero_or_one (x₁ i) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (x₂ i) with h2 | h2 <;>
    simp [h1, h2, zmod2_one_add_one]

/-- Any two distinct octads `O₁ ≠ O₂` in `BlockDesign.golayOctads` intersect in at most `4`
coordinates. -/
theorem card_inter_le_four_of_mem_golayOctads {O₁ O₂ : Finset (Fin 24)}
    (h₁ : O₁ ∈ golayOctads) (h₂ : O₂ ∈ golayOctads) (hne : O₁ ≠ O₂) :
    #(O₁ ∩ O₂) ≤ 4 := by
  rcases mem_golayOctads_iff.mp h₁ with ⟨x₁, hx₁C, hx₁8, hO₁⟩
  rcases mem_golayOctads_iff.mp h₂ with ⟨x₂, hx₂C, hx₂8, hO₂⟩
  have hx_ne : x₁ ≠ x₂ := by
    rintro rfl
    exact hne (hO₁.symm.trans hO₂)
  have hadd_ne : x₁ + x₂ ≠ 0 := by
    intro h0
    apply hx_ne
    funext i
    have hi : x₁ i + x₂ i = 0 := congrFun h0 i
    rcases zmod2_eq_zero_or_one (x₁ i) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (x₂ i) with h2 | h2 <;>
      simp [h1, h2] at hi ⊢
  have h8_le : 8 ≤ hammingNorm (x₁ + x₂) :=
    TauCeti.BinaryGolay.eight_le_hammingNorm (TauCeti.BinaryGolay.code.add_mem hx₁C hx₂C) hadd_ne
  have hnorm_eq : hammingNorm (x₁ + x₂) = #((O₁ \ O₂) ∪ (O₂ \ O₁)) := by
    change #(Finset.univ.filter (fun i ↦ (x₁ + x₂) i ≠ 0)) = _
    rw [zmod2_support_add, hO₁, hO₂]
  have hdisj : Disjoint (O₁ \ O₂) (O₂ \ O₁) := disjoint_sdiff_sdiff
  have hc1 := Finset.card_sdiff_add_card_inter O₁ O₂
  have hc2 := Finset.card_sdiff_add_card_inter O₂ O₁
  rw [Finset.inter_comm] at hc2
  have hO₁c : #O₁ = 8 := hO₁ ▸ hx₁8
  have hO₂c : #O₂ = 8 := hO₂ ▸ hx₂8
  rw [hnorm_eq, Finset.card_union_of_disjoint hdisj] at h8_le
  omega

/-- **Witt–Golay Steiner system theorem**: the `759` octads `BlockDesign.golayOctads` of the
extended binary Golay code form a `5`-`(24, 8, 1)`-design on `Fin 24`. -/
theorem isTDesign_golayOctads : golayOctads.IsTDesign 5 24 8 1 := by
  rw [Finset.isTDesign_iff]
  refine ⟨Fintype.card_fin 24, Nat.one_pos, fun O hO ↦ card_of_mem_golayOctads hO, fun T hT ↦ ?_⟩
  have hle1 : ∀ S ∈ (Finset.univ : Finset (Fin 24)).powersetCard 5,
      #(golayOctads.filter (S ⊆ ·)) ≤ 1 := by
    intro S hS
    have hScard : #S = 5 := (Finset.mem_powersetCard.mp hS).2
    refine Finset.card_le_one.mpr fun O₁ hO₁ O₂ hO₂ ↦ ?_
    rcases Finset.mem_filter.mp hO₁ with ⟨hO₁m, hSO₁⟩
    rcases Finset.mem_filter.mp hO₂ with ⟨hO₂m, hSO₂⟩
    by_contra hne
    have hle4 := card_inter_le_four_of_mem_golayOctads hO₁m hO₂m hne
    have hge5 : 5 ≤ #(O₁ ∩ O₂) := hScard ▸ Finset.card_le_card (Finset.subset_inter hSO₁ hSO₂)
    omega
  have hsum_eq : ∑ S ∈ (Finset.univ : Finset (Fin 24)).powersetCard 5,
      #(golayOctads.filter (S ⊆ ·)) =
      ∑ _S ∈ (Finset.univ : Finset (Fin 24)).powersetCard 5, 1 := by
    calc
      ∑ S ∈ (Finset.univ : Finset (Fin 24)).powersetCard 5, #(golayOctads.filter (S ⊆ ·))
        = ∑ S ∈ (Finset.univ : Finset (Fin 24)).powersetCard 5,
            ∑ O ∈ golayOctads, if S ⊆ O then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
      _ = ∑ O ∈ golayOctads,
            ∑ S ∈ (Finset.univ : Finset (Fin 24)).powersetCard 5, if S ⊆ O then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ O ∈ golayOctads,
            #(((Finset.univ : Finset (Fin 24)).powersetCard 5).filter (· ⊆ O)) :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
      _ = ∑ O ∈ golayOctads, #(O.powersetCard 5) := by
          refine Finset.sum_congr rfl fun O _ ↦ congrArg Finset.card ?_
          ext S
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          exact and_comm
      _ = ∑ _O ∈ golayOctads, (8 : ℕ).choose 5 := by
          refine Finset.sum_congr rfl fun O hO ↦ ?_
          rw [Finset.card_powersetCard, card_of_mem_golayOctads hO]
      _ = #golayOctads * (8 : ℕ).choose 5 := by simp
      _ = (24 : ℕ).choose 5 := by
          rw [card_golayOctads]
          decide
      _ = ∑ _S ∈ (Finset.univ : Finset (Fin 24)).powersetCard 5, 1 := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
  have hall := (Finset.sum_eq_sum_iff_of_le hle1).mp hsum_eq
  exact hall T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩)

/-- Existence of a Steiner system `S(5, 8, 24)` on `Fin 24`. -/
theorem exists_s5824 : ∃ B : Finset (Finset (Fin 24)), B.IsTDesign 5 24 8 1 :=
  ⟨golayOctads, isTDesign_golayOctads⟩

end GolayOctads

end BlockDesign
