module

public import PaperLib.Combinatorics.SmallUnitDistance.PlanarObstruction

import PaperLib.Combinatorics.SmallUnitDistance.SmallOrder

/-!
# Minimum Order and Size of $k$-Chromatic Unit-Distance Graphs

This module introduces the extremal order and size functions $v_k(E)$
(`SimpleGraph.minChromaticUnitDistOrder`) and $e_k(E)$ (`SimpleGraph.minChromaticUnitDistSize`) for
$k$-chromatic finite unit-distance graphs in a metric space `E`, establishes their structural,
interpolation, monotonicity, isometric, and non-critical edge-deletion properties, proves that every
$\{K_4, W_5\}$-free graph on at most `6` vertices (and every planar unit-distance graph on at most
`6` vertices or at most `10` edges) is `3`-colorable, and determines the exact planar values
$v_k(\mathbb{R}^2) = 0, 1, 2, 3, 7$ and $e_k(\mathbb{R}^2) = 0, 0, 1, 3, 11$ for $0 \le k \le 4$.

## Main declarations

- `SimpleGraph.minChromaticUnitDistOrder`, `SimpleGraph.minChromaticUnitDistSize`
- `SimpleGraph.le_minChromaticUnitDistOrder_iff`, `SimpleGraph.le_minChromaticUnitDistSize_iff`,
  `SimpleGraph.minChromaticUnitDistOrder_le_natCard`,
  `SimpleGraph.minChromaticUnitDistSize_le_ncard_edgeSet`
- `exists_fin_isUnitDistRealizable_chromaticNumber_eq_of_minChromaticUnitDistOrder_eq_coe`,
  `exists_fin_isUnitDistRealizable_chromaticNumber_eq_of_minChromaticUnitDistSize_eq_coe`,
  `SimpleGraph.exists_minChromaticUnitDistSize_eq_coe_and_le_maxUnitDistances`
- `SimpleGraph.exists_induce_chromaticNumber_eq`,
  `SimpleGraph.minChromaticUnitDistOrder_le_natCard_of_not_colorable`,
  `SimpleGraph.minChromaticUnitDistSize_le_ncard_edgeSet_of_not_colorable`,
  `SimpleGraph.minChromaticUnitDistOrder_mono`, `SimpleGraph.minChromaticUnitDistSize_mono`
- `SimpleGraph.minChromaticUnitDistOrder_le_of_isometry`,
  `SimpleGraph.minChromaticUnitDistSize_le_of_isometry`,
  `IsometryEquiv.minChromaticUnitDistOrder_eq`, `IsometryEquiv.minChromaticUnitDistSize_eq`,
  `SimpleGraph.chromaticNumber_eq_of_le_of_not_colorable`,
  `SimpleGraph.IsUnitDistRealizable.minChromaticUnitDistSize_le_of_le_of_not_colorable`
- `SimpleGraph.colorable_three_of_card_le_six_of_k4_w5_free`,
  `SimpleGraph.colorable_three_of_ncard_edgeSet_le_ten_of_k4_w5_free`,
  `SimpleGraph.IsUnitDistRealizable.colorable_three_of_card_le_six`,
  `SimpleGraph.IsUnitDistRealizable.colorable_three_of_ncard_edgeSet_le_ten`
- `SimpleGraph.minChromaticUnitDistOrder_plane_zero`,
  `SimpleGraph.minChromaticUnitDistOrder_plane_one`,
  `SimpleGraph.minChromaticUnitDistOrder_plane_two`,
  `SimpleGraph.minChromaticUnitDistOrder_plane_three`,
  `SimpleGraph.minChromaticUnitDistOrder_plane_four`,
  `SimpleGraph.minChromaticUnitDistSize_plane_zero`,
  `SimpleGraph.minChromaticUnitDistSize_plane_one`,
  `SimpleGraph.minChromaticUnitDistSize_plane_two`,
  `SimpleGraph.minChromaticUnitDistSize_plane_three`,
  `SimpleGraph.minChromaticUnitDistSize_plane_four`,
  `SimpleGraph.minChromaticUnitDistOrder_of_rank_eq_two`,
  `SimpleGraph.minChromaticUnitDistSize_of_rank_eq_two`

## Source correspondence

- `subsec:sud-chromatic-order`: minimum vertex order and edge size of $k$-chromatic unit-distance
  graphs, structural bounds, planar $3$-colorability for $n \le 6$ and $m \le 10$, and exact planar
  values for $0 \le k \le 4$.
- `def:sud-min-chromatic-order-size`: `SimpleGraph.minChromaticUnitDistOrder`,
  `SimpleGraph.minChromaticUnitDistOrder_def`, `SimpleGraph.minChromaticUnitDistSize`,
  `SimpleGraph.minChromaticUnitDistSize_def`.
- `prop:sud-min-chromatic-properties`: `SimpleGraph.le_minChromaticUnitDistOrder_iff`,
  `SimpleGraph.le_minChromaticUnitDistSize_iff`,
  `SimpleGraph.minChromaticUnitDistOrder_le_natCard`,
  `SimpleGraph.minChromaticUnitDistSize_le_ncard_edgeSet`,
  `exists_fin_isUnitDistRealizable_chromaticNumber_eq_of_minChromaticUnitDistOrder_eq_coe`,
  `exists_fin_isUnitDistRealizable_chromaticNumber_eq_of_minChromaticUnitDistSize_eq_coe`,
  `SimpleGraph.exists_minChromaticUnitDistSize_eq_coe_and_le_maxUnitDistances`,
  `SimpleGraph.minChromaticUnitDistSize_le_maxUnitDistances_of_minChromaticUnitDistOrder_eq_coe`,
  `SimpleGraph.coe_le_minChromaticUnitDistOrder`,
  `SimpleGraph.choose_two_le_minChromaticUnitDistSize`,
  `SimpleGraph.minChromaticUnitDistOrder_zero`, `SimpleGraph.minChromaticUnitDistSize_zero`,
  `SimpleGraph.minChromaticUnitDistOrder_one`, `SimpleGraph.minChromaticUnitDistSize_one`,
  `SimpleGraph.chromaticNumber_le_induce_compl_singleton_add_one`,
  `SimpleGraph.exists_induce_chromaticNumber_eq`,
  `SimpleGraph.minChromaticUnitDistOrder_le_natCard_of_not_colorable`,
  `SimpleGraph.minChromaticUnitDistSize_le_ncard_edgeSet_of_not_colorable`,
  `SimpleGraph.minChromaticUnitDistOrder_mono`, `SimpleGraph.minChromaticUnitDistSize_mono`,
  `SimpleGraph.minChromaticUnitDistOrder_le_of_isometry`,
  `SimpleGraph.minChromaticUnitDistSize_le_of_isometry`,
  `IsometryEquiv.minChromaticUnitDistOrder_eq`, `IsometryEquiv.minChromaticUnitDistSize_eq`,
  `SimpleGraph.chromaticNumber_eq_of_le_of_not_colorable`,
  `SimpleGraph.IsUnitDistRealizable.minChromaticUnitDistSize_le_of_le_of_not_colorable`.
- `lem:sud-planar-six-three-colorable`:
  `SimpleGraph.colorable_three_of_card_le_six_of_k4_w5_free`,
  `SimpleGraph.colorable_three_of_ncard_edgeSet_le_ten_of_k4_w5_free`,
  `SimpleGraph.IsUnitDistRealizable.colorable_three_of_card_le_six`,
  `SimpleGraph.IsUnitDistRealizable.colorable_three_of_card_le_six_plane`,
  `SimpleGraph.IsUnitDistRealizable.colorable_three_of_ncard_edgeSet_le_ten`,
  `SimpleGraph.IsUnitDistRealizable.colorable_three_of_ncard_edgeSet_le_ten_plane`.
- `thm:sud-exact-planar-chromatic-order-size`:
  `SimpleGraph.minChromaticUnitDistOrder_eq_plane`,
  `SimpleGraph.minChromaticUnitDistSize_eq_plane`,
  `SimpleGraph.minChromaticUnitDistOrder_plane_zero`,
  `SimpleGraph.minChromaticUnitDistOrder_plane_one`,
  `SimpleGraph.minChromaticUnitDistOrder_plane_two`,
  `SimpleGraph.minChromaticUnitDistOrder_plane_three`,
  `SimpleGraph.minChromaticUnitDistOrder_plane_four`,
  `SimpleGraph.minChromaticUnitDistSize_plane_zero`,
  `SimpleGraph.minChromaticUnitDistSize_plane_one`,
  `SimpleGraph.minChromaticUnitDistSize_plane_two`,
  `SimpleGraph.minChromaticUnitDistSize_plane_three`,
  `SimpleGraph.minChromaticUnitDistSize_plane_four`,
  `SimpleGraph.minChromaticUnitDistOrder_zero_of_rank_eq_two`,
  `SimpleGraph.minChromaticUnitDistOrder_one_of_rank_eq_two`,
  `SimpleGraph.minChromaticUnitDistOrder_two_of_rank_eq_two`,
  `SimpleGraph.minChromaticUnitDistOrder_three_of_rank_eq_two`,
  `SimpleGraph.minChromaticUnitDistOrder_four_of_rank_eq_two`,
  `SimpleGraph.minChromaticUnitDistSize_zero_of_rank_eq_two`,
  `SimpleGraph.minChromaticUnitDistSize_one_of_rank_eq_two`,
  `SimpleGraph.minChromaticUnitDistSize_two_of_rank_eq_two`,
  `SimpleGraph.minChromaticUnitDistSize_three_of_rank_eq_two`,
  `SimpleGraph.minChromaticUnitDistSize_four_of_rank_eq_two`,
  `SimpleGraph.minChromaticUnitDistOrder_of_rank_eq_two`,
  `SimpleGraph.minChromaticUnitDistSize_of_rank_eq_two`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Minimum vertex order and edge size of $k$-chromatic unit-distance graphs -/

section Definitions

variable (E : Type*) [MetricSpace E]

/-- The minimum number of vertices `v_k(E) ∈ ℕ∞` of a `k`-chromatic finite simple graph that is
unit-distance realizable in `E` (`⊤` when no such finite graph exists). -/
noncomputable def minChromaticUnitDistOrder (k : ℕ) : ℕ∞ :=
  sInf {(n : ℕ∞) | (n : ℕ) (_ : ∃ G : SimpleGraph (Fin n),
    G.IsUnitDistRealizable E ∧ G.chromaticNumber = k)}

/-- Definitional expansion of `SimpleGraph.minChromaticUnitDistOrder`. -/
theorem minChromaticUnitDistOrder_def (k : ℕ) :
    minChromaticUnitDistOrder E k =
      sInf {(n : ℕ∞) | (n : ℕ) (_ : ∃ G : SimpleGraph (Fin n),
        G.IsUnitDistRealizable E ∧ G.chromaticNumber = k)} := rfl

/-- The minimum number of edges `e_k(E) ∈ ℕ∞` of a `k`-chromatic finite simple graph that is
unit-distance realizable in `E` (`⊤` when no such finite graph exists). -/
noncomputable def minChromaticUnitDistSize (k : ℕ) : ℕ∞ :=
  sInf {(m : ℕ∞) | (m : ℕ) (_ : ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.IsUnitDistRealizable E ∧ G.chromaticNumber = k ∧ G.edgeSet.ncard = m)}

/-- Definitional expansion of `SimpleGraph.minChromaticUnitDistSize`. -/
theorem minChromaticUnitDistSize_def (k : ℕ) :
    minChromaticUnitDistSize E k =
      sInf {(m : ℕ∞) | (m : ℕ) (_ : ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.IsUnitDistRealizable E ∧ G.chromaticNumber = k ∧ G.edgeSet.ncard = m)} := rfl

end Definitions

/-! ### Bounds, attainment, chromatic interpolation, monotonicity, and edge deletion -/

section BasicProperties

variable {E E' : Type*} [MetricSpace E] [MetricSpace E']

/-- Lower-bound characterization of `minChromaticUnitDistOrder E k`: `b ≤ v_k(E)` holds iff every
`k`-chromatic unit-distance realizable graph on `Fin n` satisfies `b ≤ n`. -/
theorem le_minChromaticUnitDistOrder_iff {k : ℕ} {b : ℕ∞} :
    b ≤ minChromaticUnitDistOrder E k ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.IsUnitDistRealizable E → G.chromaticNumber = k → b ≤ n := by
  rw [minChromaticUnitDistOrder_def, le_sInf_iff]
  exact ⟨fun h n G hG hχ ↦ h n ⟨n, ⟨G, hG, hχ⟩, rfl⟩,
    fun h _ ⟨n, ⟨G, hG, hχ⟩, heq⟩ ↦ heq ▸ h n G hG hχ⟩

/-- Lower-bound characterization of `minChromaticUnitDistSize E k`: `b ≤ e_k(E)` holds iff every
`k`-chromatic unit-distance realizable graph `G` on `Fin n` satisfies `b ≤ G.edgeSet.ncard`. -/
theorem le_minChromaticUnitDistSize_iff {k : ℕ} {b : ℕ∞} :
    b ≤ minChromaticUnitDistSize E k ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.IsUnitDistRealizable E → G.chromaticNumber = k → b ≤ G.edgeSet.ncard := by
  rw [minChromaticUnitDistSize_def, le_sInf_iff]
  exact ⟨fun h n G hG hχ ↦ h G.edgeSet.ncard ⟨G.edgeSet.ncard, ⟨n, G, hG, hχ, rfl⟩, rfl⟩,
    fun h _ ⟨_, ⟨n, G, hG, hχ, rfl⟩, heq⟩ ↦ heq ▸ h n G hG hχ⟩

/-- Universe-polymorphic vertex-count upper bound: any finite `k`-chromatic unit-distance
realizable graph `G` on `V` satisfies `minChromaticUnitDistOrder E k ≤ Nat.card V`. -/
theorem minChromaticUnitDistOrder_le_natCard {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsUnitDistRealizable E) (hχ : G.chromaticNumber = k) :
    minChromaticUnitDistOrder E k ≤ Nat.card V := by
  cases nonempty_fintype V
  let n := Nat.card V
  let σ : Fin n ≃ V := (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm
  let e : G.comap σ ≃g G := ⟨σ, Iff.rfl⟩
  rw [minChromaticUnitDistOrder_def]
  exact sInf_le ⟨n, ⟨G.comap σ, e.isUnitDistRealizable_iff.mpr hG,
    (chromaticNumber_congr e).trans hχ⟩, rfl⟩

/-- Universe-polymorphic edge-count upper bound: any finite `k`-chromatic unit-distance realizable
graph `G` on `V` satisfies `minChromaticUnitDistSize E k ≤ G.edgeSet.ncard`. -/
theorem minChromaticUnitDistSize_le_ncard_edgeSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hG : G.IsUnitDistRealizable E) (hχ : G.chromaticNumber = k) :
    minChromaticUnitDistSize E k ≤ G.edgeSet.ncard := by
  cases nonempty_fintype V
  let n := Nat.card V
  let σ : Fin n ≃ V := (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm
  let e : G.comap σ ≃g G := ⟨σ, Iff.rfl⟩
  have hedge : (G.comap σ).edgeSet.ncard = G.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr e.mapEdgeSet
  rw [minChromaticUnitDistSize_def]
  exact sInf_le ⟨G.edgeSet.ncard, ⟨n, G.comap σ, e.isUnitDistRealizable_iff.mpr hG,
    (chromaticNumber_congr e).trans hχ, hedge⟩, rfl⟩

/-- Attainment of `minChromaticUnitDistOrder`: if `minChromaticUnitDistOrder E k = n`, there exists
a `k`-chromatic simple graph `G` on `Fin n` that is unit-distance realizable in `E`. -/
theorem exists_fin_isUnitDistRealizable_chromaticNumber_eq_of_minChromaticUnitDistOrder_eq_coe
    {k n : ℕ} (h : minChromaticUnitDistOrder E k = n) :
    ∃ G : SimpleGraph (Fin n), G.IsUnitDistRealizable E ∧ G.chromaticNumber = k := by
  rw [minChromaticUnitDistOrder_def] at h
  let S : Set ℕ∞ := {(m : ℕ∞) | (m : ℕ) (_ : ∃ G : SimpleGraph (Fin m),
    G.IsUnitDistRealizable E ∧ G.chromaticNumber = k)}
  change sInf S = n at h
  have hne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hS ↦ by rw [hS] at h; simp at h
  rcases (h ▸ csInf_mem hne : (n : ℕ∞) ∈ S) with ⟨n', ⟨G, hG, hχ⟩, heq⟩
  obtain rfl : n' = n := Nat.cast_injective heq
  exact ⟨G, hG, hχ⟩

/-- Attainment of `minChromaticUnitDistSize`: if `minChromaticUnitDistSize E k = m`, there exist
`n : ℕ` and a `k`-chromatic simple graph `G` on `Fin n` unit-distance realizable in `E` with
`G.edgeSet.ncard = m`. -/
theorem exists_fin_isUnitDistRealizable_chromaticNumber_eq_of_minChromaticUnitDistSize_eq_coe
    {k m : ℕ} (h : minChromaticUnitDistSize E k = m) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsUnitDistRealizable E ∧ G.chromaticNumber = k ∧ G.edgeSet.ncard = m := by
  rw [minChromaticUnitDistSize_def] at h
  let S : Set ℕ∞ := {(r : ℕ∞) | (r : ℕ) (_ : ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.IsUnitDistRealizable E ∧ G.chromaticNumber = k ∧ G.edgeSet.ncard = r)}
  change sInf S = m at h
  have hne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hS ↦ by rw [hS] at h; simp at h
  rcases (h ▸ csInf_mem hne : (m : ℕ∞) ∈ S) with ⟨m', ⟨n, G, hG, hχ, hcard⟩, heq⟩
  obtain rfl : m' = m := Nat.cast_injective heq
  exact ⟨n, G, hG, hχ, hcard⟩

/-- Extremal relation between `e_k(E)` and `v_k(E)`: whenever `minChromaticUnitDistOrder E k = n`,
`minChromaticUnitDistSize E k` is also finite and bounded above by `maxUnitDistances E n`. -/
theorem exists_minChromaticUnitDistSize_eq_coe_and_le_maxUnitDistances {k n : ℕ}
    (h : minChromaticUnitDistOrder E k = n) :
    ∃ m : ℕ, minChromaticUnitDistSize E k = m ∧ m ≤ maxUnitDistances E n := by
  obtain ⟨G, hG, hχ⟩ :=
    exists_fin_isUnitDistRealizable_chromaticNumber_eq_of_minChromaticUnitDistOrder_eq_coe h
  have hmax : G.edgeSet.ncard ≤ maxUnitDistances E n := by
    rw [← Nat.card_coe_set_eq]; exact natCard_edgeSet_le_maxUnitDistances hG
  have hle_max : minChromaticUnitDistSize E k ≤ (maxUnitDistances E n : ℕ∞) :=
    (minChromaticUnitDistSize_le_ncard_edgeSet hG hχ).trans (Nat.cast_le.mpr hmax)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (hle_max.trans_lt (ENat.natCast_lt_top _)).ne
  exact ⟨m, hm.symm, Nat.cast_le.mp (hm ▸ hle_max)⟩

/-- Direct `ℕ∞`-inequality form of the extremal bound `e_k(E) ≤ u_E(v_k(E))` when `v_k(E) = n`. -/
theorem minChromaticUnitDistSize_le_maxUnitDistances_of_minChromaticUnitDistOrder_eq_coe {k n : ℕ}
    (h : minChromaticUnitDistOrder E k = n) :
    minChromaticUnitDistSize E k ≤ maxUnitDistances E n := by
  obtain ⟨m, hm, hle⟩ := exists_minChromaticUnitDistSize_eq_coe_and_le_maxUnitDistances h
  exact hm ▸ Nat.cast_le.mpr hle

variable (E) in
/-- Universal chromatic vertex lower bound: every `k`-chromatic graph has at least `k` vertices,
so `(k : ℕ∞) ≤ minChromaticUnitDistOrder E k`. -/
theorem coe_le_minChromaticUnitDistOrder (k : ℕ) :
    (k : ℕ∞) ≤ minChromaticUnitDistOrder E k :=
  le_minChromaticUnitDistOrder_iff.mpr fun _ G _ hχ ↦ by simpa [hχ] using G.chromaticNumber_le_card

variable (E) in
/-- Universal chromatic edge lower bound: every finite `k`-chromatic graph contains at least one
edge between each unordered pair of distinct color classes, so
`(k.choose 2 : ℕ∞) ≤ minChromaticUnitDistSize E k`. -/
theorem choose_two_le_minChromaticUnitDistSize (k : ℕ) :
    (k.choose 2 : ℕ∞) ≤ minChromaticUnitDistSize E k := by
  refine le_minChromaticUnitDistSize_iff.mpr fun n G _ hχ ↦ Nat.cast_le.mpr ?_
  classical
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hχ.le
  let K : SimpleGraph (Fin k) := completeGraph (Fin k)
  let φ : G.edgeSet → K.edgeSet := fun e ↦
    ⟨Sym2.map c e.1, by
      rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
      exact c.valid (G.mem_edgeSet.mp he)⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | _ i j =>
    have hij : i ≠ j := K.mem_edgeSet.mp he
    by_contra! hmiss
    let col : G.Coloring {x : Fin k // x ≠ j} :=
      Coloring.mk (fun u ↦ if h : c u = j then ⟨i, hij⟩ else ⟨c u, h⟩) fun {u v} hadj ↦ by
        have huv : c u ≠ c v := c.valid hadj
        have hnot : ¬ ((c u = i ∧ c v = j) ∨ (c u = j ∧ c v = i)) := fun hor ↦
          hmiss ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ (Subtype.ext (Sym2.eq_iff.mpr hor))
        by_cases hu : c u = j <;> by_cases hv : c v = j
        · exact absurd (hu.trans hv.symm) huv
        · simp only [hu, hv, ↓reduceDIte, ne_eq, Subtype.mk.injEq]
          exact fun hci ↦ hnot (Or.inr ⟨hu, hci.symm⟩)
        · simp only [hu, hv, ↓reduceDIte, ne_eq, Subtype.mk.injEq]
          exact fun hci ↦ hnot (Or.inl ⟨hci, hv⟩)
        · simp only [hu, hv, ↓reduceDIte, ne_eq, Subtype.mk.injEq]; exact huv
    have hcard : Fintype.card {x : Fin k // x ≠ j} = k - 1 := by simp
    have hle : G.chromaticNumber ≤ (k - 1 : ℕ) := (hcard ▸ col.colorable).chromaticNumber_le
    rw [hχ, Nat.cast_le] at hle; have := j.isLt; omega
  have hcard_K : K.edgeSet.ncard = k.choose 2 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, K.card_edgeSet]
    simpa [K] using card_edgeFinset_top_eq_card_choose_two (V := Fin k)
  rw [← hcard_K, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_surjective φ hsurj

variable (E) in
/-- In every metric space `E`, `minChromaticUnitDistOrder E 0 = 0` (attained by `Fin 0`). -/
@[simp, grind =]
theorem minChromaticUnitDistOrder_zero : minChromaticUnitDistOrder E 0 = 0 := by
  have hreal : (⊥ : SimpleGraph (Fin 0)).IsUnitDistRealizable E :=
    ⟨{ p := ⟨Fin.elim0, fun i ↦ i.elim0⟩, unit_dist := fun {u} ↦ u.elim0 }⟩
  exact nonpos_iff_eq_zero.mp
    ((minChromaticUnitDistOrder_le_natCard hreal chromaticNumber_eq_zero_of_isEmpty).trans_eq
      (by simp))

variable (E) in
/-- In every metric space `E`, `minChromaticUnitDistSize E 0 = 0` (attained by `Fin 0`). -/
@[simp, grind =]
theorem minChromaticUnitDistSize_zero : minChromaticUnitDistSize E 0 = 0 := by
  have hreal : (⊥ : SimpleGraph (Fin 0)).IsUnitDistRealizable E :=
    ⟨{ p := ⟨Fin.elim0, fun i ↦ i.elim0⟩, unit_dist := fun {u} ↦ u.elim0 }⟩
  exact nonpos_iff_eq_zero.mp
    ((minChromaticUnitDistSize_le_ncard_edgeSet hreal chromaticNumber_eq_zero_of_isEmpty).trans_eq
      (by simp))

variable (E) in
/-- In every nonempty metric space `E`, `minChromaticUnitDistOrder E 1 = 1`. -/
theorem minChromaticUnitDistOrder_one [Nonempty E] : minChromaticUnitDistOrder E 1 = 1 := by
  apply le_antisymm
  · obtain ⟨x₀⟩ := ‹Nonempty E›
    have hreal : (⊥ : SimpleGraph (Fin 1)).IsUnitDistRealizable E :=
      ⟨(StrictUnitDistEmbedding.subsingleton _ x₀).toUnitDistEmbedding⟩
    simpa using minChromaticUnitDistOrder_le_natCard hreal chromaticNumber_bot
  · simpa using coe_le_minChromaticUnitDistOrder E 1

variable (E) in
/-- In every nonempty metric space `E`, `minChromaticUnitDistSize E 1 = 0`. -/
theorem minChromaticUnitDistSize_one [Nonempty E] : minChromaticUnitDistSize E 1 = 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty E›
  have hreal : (⊥ : SimpleGraph (Fin 1)).IsUnitDistRealizable E :=
    ⟨(StrictUnitDistEmbedding.subsingleton _ x₀).toUnitDistEmbedding⟩
  exact nonpos_iff_eq_zero.mp
    ((minChromaticUnitDistSize_le_ncard_edgeSet hreal chromaticNumber_bot).trans_eq (by simp))

/-- Deleting a single vertex `v` decreases the chromatic number by at most `1`:
`G.chromaticNumber ≤ (G.induce ({v}ᶜ)).chromaticNumber + 1`. -/
theorem chromaticNumber_le_induce_compl_singleton_add_one {V : Type*} (G : SimpleGraph V) (v : V) :
    G.chromaticNumber ≤ (G.induce ({v}ᶜ : Set V)).chromaticNumber + 1 := by
  classical
  rcases eq_or_ne (G.induce ({v}ᶜ : Set V)).chromaticNumber ⊤ with htop | hne
  · rw [htop]; exact le_top
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hm]
    obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hm.symm.le
    have hcol : G.Colorable (m + 1) :=
      ⟨Coloring.mk (fun x ↦ if hx : x = v then Fin.last m else Fin.castSucc (c ⟨x, hx⟩))
        fun {x y} hadj ↦ by
          by_cases hx : x = v <;> by_cases hy : y = v
          · exact absurd (hx.trans hy.symm) (G.ne_of_adj hadj)
          · simp [hx, hy, (Fin.castSucc_lt_last _).ne.symm]
          · simp [hx, hy, (Fin.castSucc_lt_last _).ne]
          · simp only [hx, hy, ↓reduceDIte, ne_eq]
            exact fun heq ↦ c.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hadj
              (Fin.castSucc_injective m heq)⟩
    exact_mod_cast hcol.chromaticNumber_le

/-- **Induced-subgraph chromatic interpolation**: for every finite simple graph `G` and every
integer `1 ≤ k` with `(k : ℕ∞) ≤ G.chromaticNumber`, there exists a vertex subset `S : Set V` whose
induced subgraph satisfies `(G.induce S).chromaticNumber = k`. -/
theorem exists_induce_chromaticNumber_eq {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) (hle : (k : ℕ∞) ≤ G.chromaticNumber) :
    ∃ S : Set V, (G.induce S).chromaticNumber = k := by
  generalize hcard : Nat.card V = n
  induction n generalizing V with
  | zero =>
    cases nonempty_fintype V
    have hempty : IsEmpty V :=
      Fintype.card_eq_zero_iff.mp (Nat.card_eq_fintype_card.symm.trans hcard)
    rw [chromaticNumber_eq_zero_of_isEmpty] at hle
    have hk0 : k = 0 := nonpos_iff_eq_zero.mp (Nat.cast_le (α := ℕ∞).mp hle)
    omega
  | succ m ih =>
    by_cases heq : G.chromaticNumber = k
    · exact ⟨Set.univ, (chromaticNumber_congr ⟨Equiv.Set.univ V, Iff.rfl⟩).trans heq⟩
    · classical
      cases nonempty_fintype V
      have hV : Fintype.card V = m + 1 := Nat.card_eq_fintype_card.symm.trans hcard
      obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      let T : Set V := ({v}ᶜ : Set V)
      have hT_card : Nat.card T = m := by
        rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, hV]; simp
      have hstep : (k : ℕ∞) + 1 ≤ (G.induce T).chromaticNumber + 1 :=
        ((ENat.add_one_le_iff (ENat.natCast_ne_top k)).mpr (lt_of_le_of_ne hle (Ne.symm heq))).trans
          (chromaticNumber_le_induce_compl_singleton_add_one G v)
      have hleT : (k : ℕ∞) ≤ (G.induce T).chromaticNumber := by
        obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp
          ((G.induce T).chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
        rw [← hc] at hstep ⊢
        have hnat : k + 1 ≤ c + 1 := by exact_mod_cast hstep
        exact Nat.cast_le.mpr (by omega)
      obtain ⟨S', hS'⟩ := ih (G.induce T) hleT hT_card
      let e : (G.induce T).induce S' ≃g G.induce (Subtype.val '' S') :=
        ⟨Equiv.Set.image Subtype.val S' Subtype.val_injective, Iff.rfl⟩
      exact ⟨Subtype.val '' S', (chromaticNumber_congr e).symm.trans hS'⟩

private lemma le_chromaticNumber_of_not_colorable_pred {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (hcol : ¬ G.Colorable (k - 1)) : (k : ℕ∞) ≤ G.chromaticNumber := by
  have h1 := (ENat.add_one_le_iff (ENat.natCast_ne_top (k - 1))).mpr
    (lt_of_not_ge (mt chromaticNumber_le_iff_colorable.mp hcol))
  rwa [← Nat.cast_add_one, Nat.sub_add_cancel hk] at h1

/-- If a finite unit-distance realizable graph `G` in `E` is not `(k - 1)`-colorable (`1 ≤ k`),
then `minChromaticUnitDistOrder E k ≤ Nat.card V`. -/
theorem minChromaticUnitDistOrder_le_natCard_of_not_colorable {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hG : G.IsUnitDistRealizable E) (hk : 1 ≤ k)
    (hcol : ¬ G.Colorable (k - 1)) :
    minChromaticUnitDistOrder E k ≤ Nat.card V := by
  obtain ⟨S, hSχ⟩ :=
    exists_induce_chromaticNumber_eq G hk (le_chromaticNumber_of_not_colorable_pred hk hcol)
  exact (minChromaticUnitDistOrder_le_natCard (hG.of_copy (Embedding.induce S).toCopy) hSχ).trans
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective))

/-- If a finite unit-distance realizable graph `G` in `E` is not `(k - 1)`-colorable (`1 ≤ k`),
then `minChromaticUnitDistSize E k ≤ G.edgeSet.ncard`. -/
theorem minChromaticUnitDistSize_le_ncard_edgeSet_of_not_colorable {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hG : G.IsUnitDistRealizable E) (hk : 1 ≤ k)
    (hcol : ¬ G.Colorable (k - 1)) :
    minChromaticUnitDistSize E k ≤ G.edgeSet.ncard := by
  obtain ⟨S, hSχ⟩ :=
    exists_induce_chromaticNumber_eq G hk (le_chromaticNumber_of_not_colorable_pred hk hcol)
  let f : (G.induce S).Copy G := (Embedding.induce S).toCopy
  refine (minChromaticUnitDistSize_le_ncard_edgeSet (hG.of_copy f) hSχ).trans (Nat.cast_le.mpr ?_)
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f.mapEdgeSet f.mapEdgeSet.injective

variable (E) in
/-- Monotonicity of `minChromaticUnitDistOrder E` in the chromatic parameter `k`. -/
theorem minChromaticUnitDistOrder_mono : Monotone (minChromaticUnitDistOrder E) := by
  intro k₁ k₂ hk
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
  · simp
  · refine le_minChromaticUnitDistOrder_iff.mpr fun n G hG hχ ↦ ?_
    have hnot : ¬ G.Colorable (k₁ - 1) := fun hc ↦ by
      have hle := hc.chromaticNumber_le; rw [hχ, Nat.cast_le] at hle; omega
    exact (minChromaticUnitDistOrder_le_natCard_of_not_colorable hG hk₁ hnot).trans_eq (by simp)

variable (E) in
/-- Monotonicity of `minChromaticUnitDistSize E` in the chromatic parameter `k`. -/
theorem minChromaticUnitDistSize_mono : Monotone (minChromaticUnitDistSize E) := by
  intro k₁ k₂ hk
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
  · simp
  · refine le_minChromaticUnitDistSize_iff.mpr fun n G hG hχ ↦ ?_
    have hnot : ¬ G.Colorable (k₁ - 1) := fun hc ↦ by
      have hle := hc.chromaticNumber_le; rw [hχ, Nat.cast_le] at hle; omega
    exact minChromaticUnitDistSize_le_ncard_edgeSet_of_not_colorable hG hk₁ hnot

/-- Isometric anti-monotonicity of `minChromaticUnitDistOrder`: a metric isometry `f : E → E'`
gives `minChromaticUnitDistOrder E' k ≤ minChromaticUnitDistOrder E k`. -/
theorem minChromaticUnitDistOrder_le_of_isometry {f : E → E'} (hf : Isometry f) (k : ℕ) :
    minChromaticUnitDistOrder E' k ≤ minChromaticUnitDistOrder E k :=
  le_minChromaticUnitDistOrder_iff.mpr fun _ _ hG hχ ↦
    (minChromaticUnitDistOrder_le_natCard (hG.of_isometry hf) hχ).trans_eq (by simp)

/-- Isometric anti-monotonicity of `minChromaticUnitDistSize`: a metric isometry `f : E → E'`
gives `minChromaticUnitDistSize E' k ≤ minChromaticUnitDistSize E k`. -/
theorem minChromaticUnitDistSize_le_of_isometry {f : E → E'} (hf : Isometry f) (k : ℕ) :
    minChromaticUnitDistSize E' k ≤ minChromaticUnitDistSize E k :=
  le_minChromaticUnitDistSize_iff.mpr fun _ _ hG hχ ↦
    minChromaticUnitDistSize_le_ncard_edgeSet (hG.of_isometry hf) hχ

/-- Non-critical spanning subgraph chromatic preservation: if `G.chromaticNumber = k` (`1 ≤ k`)
and `H ≤ G` satisfies `¬ H.Colorable (k - 1)`, then `H.chromaticNumber = k`. -/
theorem chromaticNumber_eq_of_le_of_not_colorable {V : Type*} {G H : SimpleGraph V} {k : ℕ}
    (hχ : G.chromaticNumber = k) (hk : 1 ≤ k) (hle : H ≤ G) (hcol : ¬ H.Colorable (k - 1)) :
    H.chromaticNumber = k := by
  have hk_eq : (k : ℕ∞) = (k - 1 : ℕ) + 1 := by rw [← Nat.cast_add_one, Nat.sub_add_cancel hk]
  rw [hk_eq, chromaticNumber_eq_iff_colorable_not_colorable, Nat.sub_add_cancel hk]
  exact ⟨chromaticNumber_le_iff_colorable.mp ((H.chromaticNumber_mono G hle).trans_eq hχ), hcol⟩

/-- Non-critical edge-deletion principle for unit-distance graphs: if a finite unit-distance
realizable `k`-chromatic graph `G` (`1 ≤ k`) contains a spanning subgraph `H ≤ G` with
`¬ H.Colorable (k - 1)`, then `H` is unit-distance realizable in `E`, has `H.chromaticNumber = k`,
and witnesses `minChromaticUnitDistSize E k ≤ H.edgeSet.ncard`. -/
theorem IsUnitDistRealizable.minChromaticUnitDistSize_le_of_le_of_not_colorable {V : Type*}
    [Finite V] {G H : SimpleGraph V} {k : ℕ} (hG : G.IsUnitDistRealizable E)
    (hχ : G.chromaticNumber = k) (hk : 1 ≤ k) (hle : H ≤ G) (hcol : ¬ H.Colorable (k - 1)) :
    H.IsUnitDistRealizable E ∧ H.chromaticNumber = k ∧
      minChromaticUnitDistSize E k ≤ H.edgeSet.ncard := by
  have hH_real : H.IsUnitDistRealizable E := hG.mono hle
  have hH_χ : H.chromaticNumber = k := chromaticNumber_eq_of_le_of_not_colorable hχ hk hle hcol
  exact ⟨hH_real, hH_χ, minChromaticUnitDistSize_le_ncard_edgeSet hH_real hH_χ⟩

end BasicProperties

end SimpleGraph

/-- Isometric metric spaces have identical `minChromaticUnitDistOrder` functions. -/
theorem IsometryEquiv.minChromaticUnitDistOrder_eq {E E' : Type*} [MetricSpace E] [MetricSpace E']
    (e : E ≃ᵢ E') (k : ℕ) :
    SimpleGraph.minChromaticUnitDistOrder E k = SimpleGraph.minChromaticUnitDistOrder E' k :=
  le_antisymm (SimpleGraph.minChromaticUnitDistOrder_le_of_isometry e.symm.isometry k)
    (SimpleGraph.minChromaticUnitDistOrder_le_of_isometry e.isometry k)

/-- Isometric metric spaces have identical `minChromaticUnitDistSize` functions. -/
theorem IsometryEquiv.minChromaticUnitDistSize_eq {E E' : Type*} [MetricSpace E] [MetricSpace E']
    (e : E ≃ᵢ E') (k : ℕ) :
    SimpleGraph.minChromaticUnitDistSize E k = SimpleGraph.minChromaticUnitDistSize E' k :=
  le_antisymm (SimpleGraph.minChromaticUnitDistSize_le_of_isometry e.symm.isometry k)
    (SimpleGraph.minChromaticUnitDistSize_le_of_isometry e.isometry k)

namespace SimpleGraph

/-! ### Planar $3$-colorability for $\{K_4, W_5\}$-free graphs on $n \le 6$ and $m \le 10$ -/

section PlanarThreeColorability

private lemma colorable_of_induce_compl_singleton_of_degree_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ} {v : V} (hdeg : G.degree v < c)
    (hcol : (G.induce ({v}ᶜ : Set V)).Colorable c) :
    G.Colorable c := by
  classical
  obtain ⟨col⟩ := hcol
  let used : Finset (Fin c) := (G.neighborFinset v).attach.image fun u ↦
    col ⟨u.1, ((G.mem_neighborFinset v u.1).mp u.2).ne.symm⟩
  have hlt : used.card < (Finset.univ : Finset (Fin c)).card :=
    Finset.card_image_le.trans_lt (by
      rw [Finset.card_attach, G.card_neighborFinset_eq_degree, Finset.card_univ, Fintype.card_fin]
      exact hdeg)
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨Coloring.mk (fun x ↦ if hx : x = v then c₀ else col ⟨x, hx⟩) fun {x y} hadj ↦ ?_⟩
  by_cases hx : x = v <;> by_cases hy : y = v
  · exact absurd (hx.trans hy.symm) (G.ne_of_adj hadj)
  · simp only [hx, hy, ↓reduceDIte]
    exact fun heq ↦ hc₀ (heq ▸ Finset.mem_image_of_mem _
      (Finset.mem_attach _ ⟨y, (G.mem_neighborFinset v y).mpr (hx ▸ hadj)⟩))
  · simp only [hx, hy, ↓reduceDIte]
    exact fun heq ↦ hc₀ (heq.symm ▸ Finset.mem_image_of_mem _
      (Finset.mem_attach _ ⟨x, (G.mem_neighborFinset v x).mpr (hy ▸ hadj.symm)⟩))
  · simp only [hx, hy, ↓reduceDIte]
    exact col.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hadj

private lemma colorable_succ_of_isIndepSet {V : Type*} (G : SimpleGraph V) {I : Set V} {c : ℕ}
    (hI : G.IsIndepSet I) (hcompl : (G.induce (Iᶜ : Set V)).Colorable c) :
    G.Colorable (c + 1) := by
  classical
  obtain ⟨col⟩ := hcompl
  refine ⟨Coloring.mk (fun x ↦ if hx : x ∈ I then 0 else (col ⟨x, hx⟩).succ) fun {x y} hadj ↦ ?_⟩
  by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
  · exact absurd hadj (hI hx hy (G.ne_of_adj hadj))
  · simp [hx, hy, (Fin.succ_ne_zero _).symm]
  · simp [hx, hy, Fin.succ_ne_zero]
  · simp only [hx, hy, ↓reduceDIte, ne_eq]
    exact fun heq ↦ col.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hadj (Fin.succ_injective c heq)

private lemma colorable_two_of_isIndepSet_compl {V : Type*} (G : SimpleGraph V) {I : Set V}
    (hI : G.IsIndepSet I) (hIc : G.IsIndepSet (Iᶜ : Set V)) : G.Colorable 2 := by
  refine colorable_succ_of_isIndepSet G hI ?_
  rw [colorable_one_iff, eq_bot_iff_forall_not_adj]
  exact fun x y hadj ↦ hIc x.2 y.2 (Subtype.coe_ne_coe.mpr ((G.induce _).ne_of_adj hadj)) hadj

private lemma colorable_three_of_cover_isIndepSet {V : Type*} {G : SimpleGraph V}
    {I₀ I₁ I₂ : Set V} (h₀ : G.IsIndepSet I₀) (h₁ : G.IsIndepSet I₁) (h₂ : G.IsIndepSet I₂)
    (hcov : ∀ x : V, x ∈ I₀ ∨ x ∈ I₁ ∨ x ∈ I₂) : G.Colorable 3 := by
  classical
  refine ⟨Coloring.mk (fun x ↦ if x ∈ I₀ then 0 else if x ∈ I₁ then 1 else 2) fun {u w} h ↦ ?_⟩
  have hne := G.ne_of_adj h
  by_cases hu0 : u ∈ I₀ <;> by_cases hw0 : w ∈ I₀
  · exact absurd h (h₀ hu0 hw0 hne)
  · simp only [hu0, hw0, ↓reduceIte]; split_ifs <;> decide
  · simp only [hu0, hw0, ↓reduceIte]; split_ifs <;> decide
  · simp only [hu0, hw0, ↓reduceIte]
    by_cases hu1 : u ∈ I₁ <;> by_cases hw1 : w ∈ I₁
    · exact absurd h (h₁ hu1 hw1 hne)
    · simp [hu1, hw1]
    · simp [hu1, hw1]
    · exact absurd h (h₂ ((hcov u).resolve_left hu0 |>.resolve_left hu1)
        ((hcov w).resolve_left hw0 |>.resolve_left hw1) hne)

private lemma isIndepSet_singleton' {V : Type*} {G : SimpleGraph V} (v : V) :
    G.IsIndepSet ({v} : Set V) :=
  fun _ hx _ hy hne ↦ absurd (hx.trans hy.symm) hne

private lemma isIndepSet_pair {V : Type*} {G : SimpleGraph V} {u v : V} (h : ¬ G.Adj u v) :
    G.IsIndepSet ({u, v} : Set V) := by
  intro x hx y hy hxy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact h
  · exact fun hadj ↦ h hadj.symm
  · exact absurd rfl hxy

private lemma isIndepSet_compl_of_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hcard : (Finset.univ \ S).card ≤ 1) :
    G.IsIndepSet ((S : Set V)ᶜ : Set V) := by
  intro x hx y hy hxy _
  have hsub : ({x, y} : Finset V) ⊆ Finset.univ \ S := fun z hz ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact by simpa using hx
      · exact Finset.mem_singleton.mp hz' ▸ by simpa using hy⟩
  have h2 := Finset.card_pair hxy ▸ (Finset.card_le_card hsub).trans hcard; omega

private lemma cliqueFree_three_induce_neighborSet {V : Type*} {G : SimpleGraph V}
    (hk4 : G.CliqueFree 4) (v : V) : (G.induce (G.neighborSet v)).CliqueFree 3 := by
  classical
  intro s hs
  let emb : G.neighborSet v ↪ V := Function.Embedding.subtype _
  have hv_not : v ∉ s.map emb := fun hv ↦ by
    rcases Finset.mem_map.mp hv with ⟨z, _, hzv⟩
    have hz : G.Adj v z.1 := z.2
    rw [show z.1 = v from hzv] at hz; exact G.loopless.irrefl v hz
  refine hk4 (insert v (s.map emb)) ⟨?_, ?_⟩
  · rw [Finset.coe_insert, isClique_insert_of_notMem (by simpa using hv_not)]
    refine ⟨fun a ha b hb hab ↦ ?_, fun x hx ↦ ?_⟩
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨a', ha', rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨b', hb', rfl⟩
      exact hs.1 ha' hb' fun h ↦ hab (congrArg emb h)
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨z, _, rfl⟩; exact z.2
  · rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, hs.2]

private lemma isIndepSet_neighborSet_of_cliqueFree_three {W : Type*} {H : SimpleGraph W}
    (hk3 : H.CliqueFree 3) (w : W) : H.IsIndepSet (H.neighborSet w) := by
  classical
  intro x hx y hy hxy hadj
  have hxw : x ≠ w := (H.ne_of_adj hx).symm
  have hyw : y ≠ w := (H.ne_of_adj hy).symm
  refine hk3 {w, x, y} ⟨?_, ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, isClique_insert, isClique_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_and]
    exact ⟨fun z hz _ ↦ hz ▸ hadj, fun z hz _ ↦ by rcases hz with rfl | rfl; exacts [hx, hy]⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]; simp [hxw.symm, hyw.symm]

/-- Every triangle-free finite simple graph on at most `4` vertices is `2`-colorable. -/
private lemma colorable_two_of_card_le_four_of_cliqueFree_three {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hW : Fintype.card W ≤ 4) (hk3 : H.CliqueFree 3) : H.Colorable 2 := by
  generalize hn : Fintype.card W = n at hW
  induction n generalizing W with
  | zero => exact H.colorable_of_fintype.mono (by omega)
  | succ m ih =>
    classical
    by_cases hm1 : m ≤ 1
    · exact H.colorable_of_fintype.mono (by omega)
    · by_cases hm2 : m = 2
      · have h3 : Fintype.card W = 3 := by omega
        have hne_top : H ≠ ⊤ := fun htop ↦ by
          subst htop; exact hk3 Finset.univ ⟨by simp, by simpa using h3⟩
        obtain ⟨u, v, huv, hnadj⟩ := ne_top_iff_exists_not_adj.mp hne_top
        refine colorable_two_of_isIndepSet_compl H (isIndepSet_pair hnadj) ?_
        have hR1 : (Finset.univ \ ({u, v} : Finset W)).card ≤ 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h3,
            Finset.card_pair huv]
        simpa using isIndepSet_compl_of_card_le_one (G := H) hR1
      · have h4 : Fintype.card W = 4 := by omega
        by_cases hdeg1 : ∃ w : W, H.degree w ≤ 1
        · obtain ⟨w, hw⟩ := hdeg1
          let emb : H.induce ({w}ᶜ : Set W) ↪g H := Embedding.induce _
          have hcard3 : Fintype.card ({w}ᶜ : Set W) = m := by
            rw [Fintype.card_compl_set, hn]; simp
          exact colorable_of_induce_compl_singleton_of_degree_lt H (by omega)
            (ih (H.induce ({w}ᶜ : Set W)) (hk3.comap ⟨emb.toCopy⟩) hcard3 (by omega))
        · push Not at hdeg1
          by_cases hdeg3 : ∃ w : W, 3 ≤ H.degree w
          · obtain ⟨w, hw⟩ := hdeg3
            refine colorable_two_of_isIndepSet_compl H
              (isIndepSet_neighborSet_of_cliqueFree_three hk3 w) fun x hx y hy hxy hadj ↦ ?_
            have hR0 : (Finset.univ \ insert w (H.neighborFinset w)).card = 0 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h4,
                Finset.card_insert_of_notMem (H.notMem_neighborFinset_self w),
                H.card_neighborFinset_eq_degree]
              have := H.degree_lt_card_verts w; omega
            have hx_ne : x ≠ w := fun h ↦ hy (h ▸ hadj)
            have hx_sdiff : x ∈ Finset.univ \ insert w (H.neighborFinset w) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hm ↦ by
                rcases Finset.mem_insert.mp hm with rfl | hxN
                · exact hx_ne rfl
                · exact hx ((H.mem_neighborFinset w x).mp hxN)⟩
            exact Finset.notMem_empty x (Finset.card_eq_zero.mp hR0 ▸ hx_sdiff)
          · push Not at hdeg3
            obtain ⟨w₀⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
            have hw₀2 : H.degree w₀ = 2 := by have := hdeg1 w₀; have := hdeg3 w₀; omega
            obtain ⟨a, b, hab, hNw₀⟩ :=
              Finset.card_eq_two.mp ((H.card_neighborFinset_eq_degree w₀).trans hw₀2)
            have hnadj_ab : ¬ H.Adj a b := fun hadj ↦
              isIndepSet_neighborSet_of_cliqueFree_three hk3 w₀
                ((H.mem_neighborFinset w₀ a).mp (hNw₀ ▸ Finset.mem_insert_self a {b}))
                ((H.mem_neighborFinset w₀ b).mp
                  (hNw₀ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) hab hadj
            refine colorable_two_of_isIndepSet_compl H (isIndepSet_pair hnadj_ab) ?_
            obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp (by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ (insert w₀ {a, b})),
                Finset.card_univ, h4,
                Finset.card_insert_of_notMem (hNw₀ ▸ H.notMem_neighborFinset_self w₀),
                Finset.card_pair hab])
            have hdw₀_nadj : ¬ H.Adj w₀ d := fun hadj ↦
              (Finset.mem_sdiff.mp (hd_eq ▸ Finset.mem_singleton_self d)).2
                (Finset.mem_insert_of_mem (hNw₀ ▸ (H.mem_neighborFinset w₀ d).mpr hadj))
            refine (isIndepSet_pair hdw₀_nadj).mono fun x hx ↦ ?_
            by_cases hxw : x ∈ insert w₀ ({a, b} : Finset W)
            · rcases Finset.mem_insert.mp hxw with rfl | hxab
              · exact Or.inl rfl
              · exact absurd (by simpa using hxab) hx
            · exact Or.inr (Finset.mem_singleton.mp
                (hd_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxw⟩))

/-- Every `{K_3, C_5}`-free finite simple graph on `5` vertices is `2`-colorable. -/
private lemma colorable_two_of_card_eq_five_of_k3_c5_free {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hW : Fintype.card W = 5) (hk3 : H.CliqueFree 3)
    (hc5 : ∀ σ : Fin 5 ↪ W, ¬ (H.Adj (σ 0) (σ 1) ∧ H.Adj (σ 1) (σ 2) ∧
      H.Adj (σ 2) (σ 3) ∧ H.Adj (σ 3) (σ 4) ∧ H.Adj (σ 4) (σ 0))) :
    H.Colorable 2 := by
  classical
  by_cases hdeg1 : ∃ w : W, H.degree w ≤ 1
  · obtain ⟨w, hw⟩ := hdeg1
    let emb : H.induce ({w}ᶜ : Set W) ↪g H := Embedding.induce _
    have hcard4 : Fintype.card ({w}ᶜ : Set W) ≤ 4 := by rw [Fintype.card_compl_set, hW]; simp
    exact colorable_of_induce_compl_singleton_of_degree_lt H (by omega)
      (colorable_two_of_card_le_four_of_cliqueFree_three _ hcard4 (hk3.comap ⟨emb.toCopy⟩))
  · push Not at hdeg1
    by_cases hdeg3 : ∃ w : W, 3 ≤ H.degree w
    · obtain ⟨w, hw⟩ := hdeg3
      refine colorable_two_of_isIndepSet_compl H
        (isIndepSet_neighborSet_of_cliqueFree_three hk3 w) fun x hx y hy hxy hadj ↦ ?_
      have hR_le1 : (Finset.univ \ insert w (H.neighborFinset w)).card ≤ 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hW,
          Finset.card_insert_of_notMem (H.notMem_neighborFinset_self w),
          H.card_neighborFinset_eq_degree]; omega
      exact isIndepSet_compl_of_card_le_one (G := H) hR_le1
        (by
          simp only [Finset.coe_insert, H.coe_neighborFinset, Set.mem_compl_iff,
            Set.mem_insert_iff, not_or]
          exact ⟨fun h ↦ hy (h ▸ hadj), hx⟩)
        (by
          simp only [Finset.coe_insert, H.coe_neighborFinset, Set.mem_compl_iff,
            Set.mem_insert_iff, not_or]
          exact ⟨fun h ↦ hx (h ▸ hadj.symm), hy⟩) hxy hadj
    · push Not at hdeg3
      have hreg : ∀ w : W, H.degree w = 2 := fun w ↦ by
        have := hdeg1 w; have := hdeg3 w; omega
      obtain ⟨w₀⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨a, d, had, hNw₀⟩ :=
        Finset.card_eq_two.mp ((H.card_neighborFinset_eq_degree w₀).trans (hreg w₀))
      have hw₀a : H.Adj w₀ a := (H.mem_neighborFinset w₀ a).mp (hNw₀ ▸ Finset.mem_insert_self a _)
      have hw₀d : H.Adj w₀ d := (H.mem_neighborFinset w₀ d).mp
        (hNw₀ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
      have had_nadj : ¬ H.Adj a d := fun hadj ↦
        isIndepSet_neighborSet_of_cliqueFree_three hk3 w₀ hw₀a hw₀d had hadj
      obtain ⟨p, q, hpq, hR_eq⟩ := Finset.card_eq_two.mp (show
        (Finset.univ \ insert w₀ (H.neighborFinset w₀)).card = 2 by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hW,
          Finset.card_insert_of_notMem (H.notMem_neighborFinset_self w₀),
          H.card_neighborFinset_eq_degree, hreg w₀])
      have hp_mem : p ∈ Finset.univ \ insert w₀ (H.neighborFinset w₀) :=
        hR_eq ▸ Finset.mem_insert_self p {q}
      have hq_mem : q ∈ Finset.univ \ insert w₀ (H.neighborFinset w₀) :=
        hR_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
      have hpw₀_nadj : ¬ H.Adj w₀ p := fun hadj ↦
        (Finset.mem_sdiff.mp hp_mem).2
          (Finset.mem_insert_of_mem ((H.mem_neighborFinset w₀ p).mpr hadj))
      have hqw₀_nadj : ¬ H.Adj w₀ q := fun hadj ↦
        (Finset.mem_sdiff.mp hq_mem).2
          (Finset.mem_insert_of_mem ((H.mem_neighborFinset w₀ q).mpr hadj))
      by_cases hpq_adj : ¬ H.Adj p q
      · refine colorable_two_of_isIndepSet_compl H (isIndepSet_pair had_nadj)
          fun x hx y hy hxy hadj ↦ ?_
        have hmem3 : ∀ {z : W}, z ∉ ({a, d} : Set W) → z = w₀ ∨ z = p ∨ z = q := fun {z} hz ↦ by
          by_cases hzw : z ∈ insert w₀ (H.neighborFinset w₀)
          · rcases Finset.mem_insert.mp hzw with rfl | hzN
            · exact Or.inl rfl
            · rw [hNw₀] at hzN; exact absurd (by simpa using hzN) hz
          · have hzR : z ∈ ({p, q} : Finset W) :=
              hR_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzw⟩
            rcases Finset.mem_insert.mp hzR with rfl | hz'
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Finset.mem_singleton.mp hz'))
        rcases hmem3 hx with rfl | rfl | rfl <;> rcases hmem3 hy with rfl | rfl | rfl
        all_goals
          first
          | exact hxy rfl | exact hpw₀_nadj hadj | exact hqw₀_nadj hadj
          | exact hpw₀_nadj hadj.symm | exact hqw₀_nadj hadj.symm
          | exact hpq_adj hadj | exact hpq_adj hadj.symm
      · push Not at hpq_adj
        have h_other : ∀ {u v : W}, u ∈ Finset.univ \ insert w₀ (H.neighborFinset w₀) →
            v ∈ ({p, q} : Finset W) → H.Adj u v → H.Adj u a ∨ H.Adj u d :=
          fun {u v} hu hvR huv ↦ by
            obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (by
              rw [Finset.card_erase_of_mem ((H.mem_neighborFinset u v).mpr huv),
                H.card_neighborFinset_eq_degree, hreg u])
            have hz_er : z ∈ (H.neighborFinset u).erase v := hz_eq ▸ Finset.mem_singleton_self z
            have hzv : z ≠ v := (Finset.mem_erase.mp hz_er).1
            have huz : H.Adj u z := (H.mem_neighborFinset u z).mp (Finset.mem_erase.mp hz_er).2
            by_cases hzw : z ∈ insert w₀ (H.neighborFinset w₀)
            · by_cases hzw₀ : z = w₀
              · exact absurd ((H.mem_neighborFinset w₀ u).mpr (hzw₀ ▸ huz).symm)
                  (fun hm ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem hm))
              · have hzN : z ∈ H.neighborFinset w₀ := (Finset.mem_insert.mp hzw).resolve_left hzw₀
                rw [hNw₀] at hzN
                rcases Finset.mem_insert.mp hzN with rfl | hz'
                · exact Or.inl huz
                · exact Or.inr (Finset.mem_singleton.mp hz' ▸ huz)
            · have huR : u ∈ ({p, q} : Finset W) := hR_eq ▸ hu
              have hzR : z ∈ ({p, q} : Finset W) :=
                hR_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzw⟩
              have h3R : ({u, v, z} : Finset W) ⊆ {p, q} := fun t ht ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl <;> assumption
              have hc3 : ({u, v, z} : Finset W).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_pair hzv.symm]
                simp [huv.ne, huz.ne]
              have hle2 := Finset.card_le_card h3R
              rw [hc3, Finset.card_pair hpq] at hle2; omega
        have hp_ne_w₀ : p ≠ w₀ := fun h ↦
          (Finset.mem_sdiff.mp hp_mem).2 (by rw [h]; exact Finset.mem_insert_self _ _)
        have hq_ne_w₀ : q ≠ w₀ := fun h ↦
          (Finset.mem_sdiff.mp hq_mem).2 (by rw [h]; exact Finset.mem_insert_self _ _)
        have hp_ne_a : p ≠ a := fun h ↦ (Finset.mem_sdiff.mp hp_mem).2 (by rw [h, hNw₀]; simp)
        have hp_ne_d : p ≠ d := fun h ↦ (Finset.mem_sdiff.mp hp_mem).2 (by rw [h, hNw₀]; simp)
        have hq_ne_a : q ≠ a := fun h ↦ (Finset.mem_sdiff.mp hq_mem).2 (by rw [h, hNw₀]; simp)
        have hq_ne_d : q ≠ d := fun h ↦ (Finset.mem_sdiff.mp hq_mem).2 (by rw [h, hNw₀]; simp)
        have hcycle : ∀ {x y : W}, x ≠ y → p ≠ x → p ≠ y → q ≠ x → q ≠ y →
            H.Adj w₀ x → H.Adj p x → H.Adj q y → H.Adj w₀ y → False :=
          fun {x y} hxy hpx hpy hqx hqy hwx hpx' hqy' hwy ↦
            hc5 ⟨![w₀, x, p, q, y], fun i j hij ↦ by
              fin_cases i <;> fin_cases j <;> try rfl
              all_goals dsimp at hij
              all_goals first
                | exact absurd hij hwx.ne | exact absurd hij.symm hwx.ne
                | exact absurd hij hwy.ne | exact absurd hij.symm hwy.ne
                | exact absurd hij hp_ne_w₀ | exact absurd hij.symm hp_ne_w₀
                | exact absurd hij hq_ne_w₀ | exact absurd hij.symm hq_ne_w₀
                | exact absurd hij hxy | exact absurd hij.symm hxy
                | exact absurd hij hpx | exact absurd hij.symm hpx
                | exact absurd hij hpy | exact absurd hij.symm hpy
                | exact absurd hij hqx | exact absurd hij.symm hqx
                | exact absurd hij hqy | exact absurd hij.symm hqy
                | exact absurd hij hpq | exact absurd hij.symm hpq⟩
              ⟨hwx, hpx'.symm, hpq_adj, hqy', hwy.symm⟩
        rcases h_other hp_mem (by simp) hpq_adj with hpa | hpd <;>
          rcases h_other hq_mem (by simp) hpq_adj.symm with hqa | hqd
        · exact absurd hpq_adj
            (isIndepSet_neighborSet_of_cliqueFree_three hk3 a hpa.symm hqa.symm hpq)
        · exact False.elim (hcycle had hp_ne_a hp_ne_d hq_ne_a hq_ne_d hw₀a hpa hqd hw₀d)
        · exact False.elim (hcycle had.symm hp_ne_d hp_ne_a hq_ne_d hq_ne_a hw₀d hpd hqa hw₀a)
        · exact absurd hpq_adj
            (isIndepSet_neighborSet_of_cliqueFree_three hk3 d hpd.symm hqd.symm hpq)

/-- Every `3`-regular $K_4$-free simple graph on `6` vertices is `3`-colorable. -/
private lemma colorable_three_of_card_eq_six_of_isRegularOfDegree_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V = 6)
    (hk4 : G.CliqueFree 4) (hreg : ∀ u : V, G.degree u = 3) :
    G.Colorable 3 := by
  classical
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hne_top : G.induce (G.neighborSet v) ≠ ⊤ := fun htop ↦ by
    have hk3 := cliqueFree_three_induce_neighborSet hk4 v; rw [htop] at hk3
    exact hk3 Finset.univ ⟨by simp, by simpa using (G.card_neighborSet_eq_degree v).trans (hreg v)⟩
  obtain ⟨a', b', hab', hnadj_ab'⟩ := ne_top_iff_exists_not_adj.mp hne_top
  let a : V := a'.1; let b : V := b'.1
  have hnadj_ab : ¬ G.Adj a b := hnadj_ab'
  have hab : a ≠ b := Subtype.coe_ne_coe.mpr hab'
  have haN : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr a'.2
  have hbN : b ∈ G.neighborFinset v := (G.mem_neighborFinset v b).mpr b'.2
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp (by
    have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'; exacts [haN, Finset.mem_singleton.mp hx' ▸ hbN]
    rw [Finset.card_sdiff_of_subset hsub, G.card_neighborFinset_eq_degree, hreg v,
      Finset.card_pair hab])
  have hc_mem : c ∈ G.neighborFinset v \ {a, b} := hc_eq ▸ Finset.mem_singleton_self c
  have hcv : G.Adj v c := (G.mem_neighborFinset v c).mp (Finset.mem_sdiff.mp hc_mem).1
  have hca : c ≠ a := fun h ↦ (Finset.mem_sdiff.mp hc_mem).2 (by simp [h])
  have hcb : c ≠ b := fun h ↦ (Finset.mem_sdiff.mp hc_mem).2 (by simp [h])
  have hNv_eq : G.neighborFinset v = {a, b, c} := Finset.eq_of_subset_of_card_le
    (fun x hx ↦ by
      by_cases hxab : x ∈ ({a, b} : Finset V)
      · rcases Finset.mem_insert.mp hxab with rfl | hx'
        · exact Finset.mem_insert_self a _
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
      · simp [Finset.mem_singleton.mp (hc_eq ▸ Finset.mem_sdiff.mpr ⟨hx, hxab⟩)])
    (by rw [G.card_neighborFinset_eq_degree, hreg v, Finset.card_insert_of_notMem,
      Finset.card_pair hcb.symm]; simp [hab, hca.symm])
  obtain ⟨y, z, hyz, hR_eq⟩ := Finset.card_eq_two.mp (show
    (Finset.univ \ insert v (G.neighborFinset v)).card = 2 by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV,
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree, hreg v])
  have hy_mem : y ∈ Finset.univ \ insert v (G.neighborFinset v) :=
    hR_eq ▸ Finset.mem_insert_self y {z}
  have hz_mem : z ∈ Finset.univ \ insert v (G.neighborFinset v) :=
    hR_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
  have hvy_nadj : ¬ G.Adj v y := fun hadj ↦
    (Finset.mem_sdiff.mp hy_mem).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v y).mpr hadj))
  have hvz_nadj : ¬ G.Adj v z := fun hadj ↦
    (Finset.mem_sdiff.mp hz_mem).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hadj))
  have hy_ne_v : y ≠ v := fun h ↦
    (Finset.mem_sdiff.mp hy_mem).2 (by rw [h]; exact Finset.mem_insert_self v _)
  have hz_ne_v : z ≠ v := fun h ↦
    (Finset.mem_sdiff.mp hz_mem).2 (by rw [h]; exact Finset.mem_insert_self v _)
  have huniv : ∀ x : V, x = v ∨ x = a ∨ x = b ∨ x = c ∨ x = y ∨ x = z := fun x ↦ by
    by_cases hx : x ∈ insert v (G.neighborFinset v)
    · rw [hNv_eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; tauto
    · have hxR : x ∈ ({y, z} : Finset V) := hR_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rcases Finset.mem_insert.mp hxR with rfl | hx'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hx')))))
  by_cases hcy : ¬ G.Adj c y
  · exact colorable_three_of_cover_isIndepSet (isIndepSet_pair hcy) (isIndepSet_pair hnadj_ab)
      (isIndepSet_pair hvz_nadj) fun x ↦ by
        rcases huniv x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · push Not at hcy
    by_cases hcz : ¬ G.Adj c z
    · exact colorable_three_of_cover_isIndepSet (isIndepSet_pair hcz) (isIndepSet_pair hnadj_ab)
        (isIndepSet_pair hvy_nadj) fun x ↦ by
          rcases huniv x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · push Not at hcz
      have hNc_eq : G.neighborFinset c = {v, y, z} :=
        (Finset.eq_of_subset_of_card_le
          (fun x hx ↦ by
            rw [G.mem_neighborFinset]
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hcv.symm
            · rcases Finset.mem_insert.mp hx' with rfl | hx''
              · exact hcy
              · exact Finset.mem_singleton.mp hx'' ▸ hcz)
          (by rw [G.card_neighborFinset_eq_degree, hreg c, Finset.card_insert_of_notMem,
            Finset.card_pair hyz]; simp [hy_ne_v.symm, hz_ne_v.symm])).symm
      have hnot_c : ∀ {u : V}, u ∈ G.neighborFinset v → ¬ G.Adj c u := fun {u} hu hadj ↦ by
        have huNc : u ∈ G.neighborFinset c := (G.mem_neighborFinset c u).mpr hadj
        rw [hNc_eq] at huNc
        rcases Finset.mem_insert.mp huNc with rfl | hu'
        · exact G.notMem_neighborFinset_self u hu
        · rcases Finset.mem_insert.mp hu' with rfl | hu''
          · exact (Finset.mem_sdiff.mp hy_mem).2 (Finset.mem_insert_of_mem hu)
          · exact (Finset.mem_sdiff.mp hz_mem).2
              (Finset.mem_insert_of_mem (Finset.mem_singleton.mp hu'' ▸ hu))
      have habc : G.IsIndepSet ({a, b, c} : Set V) := fun u hu w hw huw ↦ by
        rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
        all_goals
          first
          | exact absurd rfl huw | exact hnadj_ab | exact fun h ↦ hnadj_ab h.symm
          | exact hnot_c haN | exact fun h ↦ hnot_c haN h.symm
          | exact hnot_c hbN | exact fun h ↦ hnot_c hbN h.symm
      exact colorable_three_of_cover_isIndepSet habc (isIndepSet_pair hvy_nadj)
        (isIndepSet_singleton' z) fun x ↦ by
          rcases huniv x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Every `{K_4, W_5}`-free finite simple graph on at most `6` vertices is `3`-colorable. -/
theorem colorable_three_of_card_le_six_of_k4_w5_free {V : Type*} [Finite V] (G : SimpleGraph V)
    (hcard : Nat.card V ≤ 6) (hk4 : G.CliqueFree 4) (hw5 : wheelFiveGraph.Free G) :
    G.Colorable 3 := by
  generalize hn : Nat.card V = n at hcard
  induction n generalizing V with
  | zero =>
    cases nonempty_fintype V
    have hV : Fintype.card V = 0 := Nat.card_eq_fintype_card.symm.trans hn
    exact G.colorable_of_fintype.mono (by omega)
  | succ m ih =>
    classical
    cases nonempty_fintype V
    have hV : Fintype.card V = m + 1 := Nat.card_eq_fintype_card.symm.trans hn
    by_cases hm2 : m ≤ 2
    · exact G.colorable_of_fintype.mono (by omega)
    · by_cases hm3 : m = 3
      · have hW4 : Fintype.card V = 4 := by omega
        have hne_top : G ≠ ⊤ := fun htop ↦ by
          subst htop; exact hk4 Finset.univ ⟨by simp, by simpa using hW4⟩
        obtain ⟨u, v, huv, hnadj⟩ := ne_top_iff_exists_not_adj.mp hne_top
        have hcard_compl : Fintype.card (({u, v} : Set V)ᶜ : Set V) ≤ 2 := by
          rw [Fintype.card_compl_set, hW4]; simp [huv]
        exact colorable_succ_of_isIndepSet G (isIndepSet_pair hnadj)
          ((G.induce _).colorable_of_fintype.mono hcard_compl)
      · by_cases hdeg2 : ∃ v : V, G.degree v ≤ 2
        · obtain ⟨v, hv⟩ := hdeg2
          let emb : G.induce ({v}ᶜ : Set V) ↪g G := Embedding.induce _
          have hcard_er : Nat.card ({v}ᶜ : Set V) = m := by
            rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, hV]; simp
          have hw5_er : wheelFiveGraph.Free (G.induce ({v}ᶜ : Set V)) :=
            fun ⟨f⟩ ↦ hw5 ⟨emb.toCopy.comp f⟩
          exact colorable_of_induce_compl_singleton_of_degree_lt G (by omega)
            (ih (G.induce ({v}ᶜ : Set V)) (hk4.comap ⟨emb.toCopy⟩) hw5_er hcard_er (by omega))
        · push Not at hdeg2
          by_cases hm4 : m = 4
          · have hsum := G.sum_degrees_eq_twice_card_edges
            have hex4 : ∃ v : V, G.degree v = 4 := by
              by_contra! hne4
              have hreg3 : ∀ v : V, G.degree v = 3 := fun v ↦ by
                have := hdeg2 v; have := G.degree_lt_card_verts v; have := hne4 v; omega
              have h15 : ∑ v : V, G.degree v = 15 := by simp [hreg3, hV, hm4]
              omega
            obtain ⟨v, hv4⟩ := hex4
            have hN_eq : (({v} : Set V)ᶜ : Set V) = G.neighborSet v := by
              have hfin :=
                (G.neighborFinset_eq_erase_univ v).mpr ((G.degree_eq_card_sub_one v).mp (by omega))
              ext x; simpa using (congrArg (x ∈ ·) hfin).symm
            refine colorable_succ_of_isIndepSet G (isIndepSet_singleton' v) ?_
            rw [hN_eq]
            exact colorable_two_of_card_le_four_of_cliqueFree_three _
              ((G.card_neighborSet_eq_degree v).trans_le (by omega))
              (cliqueFree_three_induce_neighborSet hk4 v)
          · have hV6 : Fintype.card V = 6 := by omega
            by_cases hex5 : ∃ v : V, G.degree v = 5
            · obtain ⟨v, hv5⟩ := hex5
              have hN_eq : (({v} : Set V)ᶜ : Set V) = G.neighborSet v := by
                have hfin := (G.neighborFinset_eq_erase_univ v).mpr
                  ((G.degree_eq_card_sub_one v).mp (by omega))
                ext x; simpa using (congrArg (x ∈ ·) hfin).symm
              have hc5 : ∀ σ : Fin 5 ↪ G.neighborSet v,
                  ¬ ((G.induce (G.neighborSet v)).Adj (σ 0) (σ 1) ∧
                     (G.induce (G.neighborSet v)).Adj (σ 1) (σ 2) ∧
                     (G.induce (G.neighborSet v)).Adj (σ 2) (σ 3) ∧
                     (G.induce (G.neighborSet v)).Adj (σ 3) (σ 4) ∧
                     (G.induce (G.neighborSet v)).Adj (σ 4) (σ 0)) := by
                rintro σ ⟨h01, h12, h23, h34, h40⟩
                let g : Fin 6 → V := ![v, (σ 0).1, (σ 1).1, (σ 2).1, (σ 3).1, (σ 4).1]
                have hv_ne : ∀ i : Fin 5, v ≠ (σ i).1 := fun i ↦ (σ i).2.ne
                have hσ_ne : ∀ {i j : Fin 5}, i ≠ j → (σ i).1 ≠ (σ j).1 := fun hij h ↦
                  hij (σ.injective (Subtype.ext h))
                refine hw5 ⟨{
                  toHom := {
                    toFun := g
                    map_rel' := fun {a b} hadj ↦ by
                      rw [wheelFiveGraph_adj] at hadj
                      fin_cases a <;> fin_cases b <;> first
                        | exact absurd hadj (by decide)
                        | exact (σ _).2 | exact (σ _).2.symm | exact h01 | exact h01.symm
                        | exact h12 | exact h12.symm | exact h23 | exact h23.symm
                        | exact h34 | exact h34.symm | exact h40 | exact h40.symm }
                  injective' := fun a b hab ↦ by
                    fin_cases a <;> fin_cases b <;> try rfl
                    all_goals dsimp [g] at hab
                    all_goals first
                      | exact absurd hab (hv_ne _) | exact absurd hab.symm (hv_ne _)
                      | exact absurd hab (hσ_ne (by decide)) }⟩
              refine colorable_succ_of_isIndepSet G (isIndepSet_singleton' v) ?_
              rw [hN_eq]
              exact colorable_two_of_card_eq_five_of_k3_c5_free _
                ((G.card_neighborSet_eq_degree v).trans hv5)
                (cliqueFree_three_induce_neighborSet hk4 v) hc5
            · push Not at hex5
              by_cases hex4 : ∃ v : V, G.degree v = 4
              · obtain ⟨v, hv4⟩ := hex4
                obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (by
                  rw [Finset.card_sdiff_of_subset
                    (Finset.subset_univ (insert v (G.neighborFinset v))),
                    Finset.card_univ, hV6,
                    Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
                    G.card_neighborFinset_eq_degree, hv4])
                have hw_mem : w ∈ Finset.univ \ insert v (G.neighborFinset v) :=
                  hw_eq ▸ Finset.mem_singleton_self w
                have hvw_nadj : ¬ G.Adj v w := fun hadj ↦
                  (Finset.mem_sdiff.mp hw_mem).2
                    (Finset.mem_insert_of_mem ((G.mem_neighborFinset v w).mpr hadj))
                have hcompl_eq : (({v, w} : Set V)ᶜ : Set V) = G.neighborSet v := by
                  ext x
                  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                  refine ⟨fun ⟨hxv, hxw⟩ ↦ ?_, fun hxN ↦
                    ⟨(G.ne_of_adj hxN).symm, fun hxw ↦ hvw_nadj (hxw ▸ hxN)⟩⟩
                  by_contra hxN
                  have hx_sdiff : x ∈ Finset.univ \ insert v (G.neighborFinset v) :=
                    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hins ↦ by
                      rcases Finset.mem_insert.mp hins with rfl | hm
                      · exact hxv rfl
                      · exact hxN ((G.mem_neighborFinset v x).mp hm)⟩
                  exact hxw (Finset.mem_singleton.mp (hw_eq ▸ hx_sdiff))
                refine colorable_succ_of_isIndepSet G (isIndepSet_pair hvw_nadj) ?_
                rw [hcompl_eq]
                exact colorable_two_of_card_le_four_of_cliqueFree_three _
                  ((G.card_neighborSet_eq_degree v).trans_le (by omega))
                  (cliqueFree_three_induce_neighborSet hk4 v)
              · push Not at hex4
                have hreg3 : ∀ v : V, G.degree v = 3 := fun v ↦ by
                  have := hdeg2 v; have := hV6 ▸ G.degree_lt_card_verts v
                  have := hex5 v; have := hex4 v; omega
                exact colorable_three_of_card_eq_six_of_isRegularOfDegree_three G hV6 hk4 hreg3

/-- Every `{K_4, W_5}`-free finite simple graph with at most `10` edges is `3`-colorable. -/
theorem colorable_three_of_ncard_edgeSet_le_ten_of_k4_w5_free {V : Type*} [Finite V]
    (G : SimpleGraph V) (hedge : G.edgeSet.ncard ≤ 10) (hk4 : G.CliqueFree 4)
    (hw5 : wheelFiveGraph.Free G) :
    G.Colorable 3 := by
  generalize hn : Nat.card V = n
  induction n generalizing V with
  | zero =>
    cases nonempty_fintype V
    have hV : Fintype.card V = 0 := Nat.card_eq_fintype_card.symm.trans hn
    exact G.colorable_of_fintype.mono (by omega)
  | succ m ih =>
    classical
    cases nonempty_fintype V
    have hV : Fintype.card V = m + 1 := Nat.card_eq_fintype_card.symm.trans hn
    by_cases hdeg2 : ∃ v : V, G.degree v ≤ 2
    · obtain ⟨v, hv⟩ := hdeg2
      let emb : G.induce ({v}ᶜ : Set V) ↪g G := Embedding.induce _
      have hcard_er : Nat.card ({v}ᶜ : Set V) = m := by
        rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, hV]; simp
      have hedge_er : (G.induce ({v}ᶜ : Set V)).edgeSet.ncard ≤ 10 := by
        refine le_trans ?_ hedge
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact Nat.card_le_card_of_injective emb.toCopy.mapEdgeSet emb.toCopy.mapEdgeSet.injective
      have hw5_er : wheelFiveGraph.Free (G.induce ({v}ᶜ : Set V)) :=
        fun ⟨f⟩ ↦ hw5 ⟨emb.toCopy.comp f⟩
      exact colorable_of_induce_compl_singleton_of_degree_lt G (by omega)
        (ih (G.induce ({v}ᶜ : Set V)) hedge_er (hk4.comap ⟨emb.toCopy⟩) hw5_er hcard_er)
    · push Not at hdeg2
      have hcard_edge : G.edgeFinset.card ≤ 10 := by
        have heq : G.edgeSet.ncard = G.edgeFinset.card := by
          rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, G.card_edgeSet]
        omega
      have hsum := G.sum_degrees_eq_twice_card_edges
      have h3W : Fintype.card V * 3 ≤ ∑ v : V, G.degree v := by
        simpa [Finset.sum_const, smul_eq_mul] using
          Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ Nat.succ_le_of_lt (hdeg2 v)
      have hle6 : Nat.card V ≤ 6 := by rw [Nat.card_eq_fintype_card]; omega
      exact colorable_three_of_card_le_six_of_k4_w5_free G hle6 hk4 hw5

/-- In any two-dimensional real inner product space `E` (`Module.rank ℝ E = 2`), every finite
unit-distance realizable simple graph on at most `6` vertices is `3`-colorable. -/
theorem IsUnitDistRealizable.colorable_three_of_card_le_six {V E : Type*} [Finite V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : SimpleGraph V}
    (hdim : Module.rank ℝ E = 2) (hG : G.IsUnitDistRealizable E) (hcard : Nat.card V ≤ 6) :
    G.Colorable 3 :=
  colorable_three_of_card_le_six_of_k4_w5_free G hcard (hG.cliqueFree_four hdim)
    (hG.wheelFiveGraph_free hdim)

/-- Specialization of `IsUnitDistRealizable.colorable_three_of_card_le_six` to
`EuclideanSpace ℝ (Fin 2)`. -/
theorem IsUnitDistRealizable.colorable_three_of_card_le_six_plane {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2)))
    (hcard : Nat.card V ≤ 6) :
    G.Colorable 3 :=
  colorable_three_of_card_le_six_of_k4_w5_free G hcard hG.cliqueFree_four_plane
    hG.wheelFiveGraph_free_plane

/-- In any two-dimensional real inner product space `E` (`Module.rank ℝ E = 2`), every finite
unit-distance realizable simple graph with at most `10` edges is `3`-colorable. -/
theorem IsUnitDistRealizable.colorable_three_of_ncard_edgeSet_le_ten {V E : Type*} [Finite V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : SimpleGraph V}
    (hdim : Module.rank ℝ E = 2) (hG : G.IsUnitDistRealizable E) (hedge : G.edgeSet.ncard ≤ 10) :
    G.Colorable 3 :=
  colorable_three_of_ncard_edgeSet_le_ten_of_k4_w5_free G hedge (hG.cliqueFree_four hdim)
    (hG.wheelFiveGraph_free hdim)

/-- Specialization of `IsUnitDistRealizable.colorable_three_of_ncard_edgeSet_le_ten` to
`EuclideanSpace ℝ (Fin 2)`. -/
theorem IsUnitDistRealizable.colorable_three_of_ncard_edgeSet_le_ten_plane {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2)))
    (hedge : G.edgeSet.ncard ≤ 10) :
    G.Colorable 3 :=
  colorable_three_of_ncard_edgeSet_le_ten_of_k4_w5_free G hedge hG.cliqueFree_four_plane
    hG.wheelFiveGraph_free_plane

end PlanarThreeColorability

/-! ### Exact planar chromatic order $v_k$ and size $e_k$ for $0 \le k \le 4$ -/

section ExactPlanarChromaticOrderAndSize

/-- Every two-dimensional real inner product space `E` (`Module.rank ℝ E = 2`) has the same
`minChromaticUnitDistOrder` function as `EuclideanSpace ℝ (Fin 2)`. -/
theorem minChromaticUnitDistOrder_eq_plane {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hrank : Module.rank ℝ E = 2) (k : ℕ) :
    minChromaticUnitDistOrder E k = minChromaticUnitDistOrder (EuclideanSpace ℝ (Fin 2)) k := by
  have hfin : Module.Finite ℝ E := Module.finite_of_rank_eq_nat (n := 2) hrank
  have hfr : Module.finrank ℝ E = 2 := Module.finrank_eq_of_rank_eq (n := 2) hrank
  let φ := ((stdOrthonormalBasis ℝ E).reindex (finCongr hfr)).repr
  exact φ.toIsometryEquiv.minChromaticUnitDistOrder_eq k

/-- Every two-dimensional real inner product space `E` (`Module.rank ℝ E = 2`) has the same
`minChromaticUnitDistSize` function as `EuclideanSpace ℝ (Fin 2)`. -/
theorem minChromaticUnitDistSize_eq_plane {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hrank : Module.rank ℝ E = 2) (k : ℕ) :
    minChromaticUnitDistSize E k = minChromaticUnitDistSize (EuclideanSpace ℝ (Fin 2)) k := by
  have hfin : Module.Finite ℝ E := Module.finite_of_rank_eq_nat (n := 2) hrank
  have hfr : Module.finrank ℝ E = 2 := Module.finrank_eq_of_rank_eq (n := 2) hrank
  let φ := ((stdOrthonormalBasis ℝ E).reindex (finCongr hfr)).repr
  exact φ.toIsometryEquiv.minChromaticUnitDistSize_eq k

private lemma isUnitDistRealizable_top_fin_le_three_plane {k : ℕ} (hk : k ≤ 3) :
    (⊤ : SimpleGraph (Fin k)).IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2)) := by
  refine isUnitDistRealizable_iff.mpr
    ⟨{ p := (Fin.castLEEmb (hk.trans (by decide : 3 ≤ 7))).trans
         ⟨hexUnitPoint, hexUnitPoint_injective⟩
       unit_dist := fun {u v} huv ↦ ?_ }⟩
  have h3_adj : ∀ a b : Fin 3, a ≠ b →
      wheelSixGraph.Adj (Fin.castLE (by decide : 3 ≤ 7) a)
        (Fin.castLE (by decide : 3 ≤ 7) b) := by decide
  exact (wheelSixGraph_adj_iff_dist_hexUnitPoint _ _).mp
    (h3_adj (Fin.castLE hk u) (Fin.castLE hk v) ((Fin.castLE_injective hk).ne huv))

private lemma minChromaticUnitDistOrder_plane_of_le_three {k : ℕ} (hk : k ≤ 3) :
    minChromaticUnitDistOrder (EuclideanSpace ℝ (Fin 2)) k = k := by
  apply le_antisymm
  · have hχ : (⊤ : SimpleGraph (Fin k)).chromaticNumber = k := by simp
    simpa using minChromaticUnitDistOrder_le_natCard
      (isUnitDistRealizable_top_fin_le_three_plane hk) hχ
  · exact coe_le_minChromaticUnitDistOrder _ k

private lemma minChromaticUnitDistSize_plane_of_le_three {k : ℕ} (hk : k ≤ 3) :
    minChromaticUnitDistSize (EuclideanSpace ℝ (Fin 2)) k = k.choose 2 := by
  apply le_antisymm
  · have hχ : (⊤ : SimpleGraph (Fin k)).chromaticNumber = k := by simp
    have hedge : (⊤ : SimpleGraph (Fin k)).edgeSet.ncard = k.choose 2 := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_edgeSet]
      simpa using card_edgeFinset_top_eq_card_choose_two (V := Fin k)
    exact (minChromaticUnitDistSize_le_ncard_edgeSet
      (isUnitDistRealizable_top_fin_le_three_plane hk) hχ).trans_eq (by rw [hedge])
  · exact choose_two_le_minChromaticUnitDistSize _ k

/-- Planar minimum `0`-chromatic unit-distance order: `v_0(ℝ²) = 0`. -/
theorem minChromaticUnitDistOrder_plane_zero :
    minChromaticUnitDistOrder (EuclideanSpace ℝ (Fin 2)) 0 = 0 :=
  minChromaticUnitDistOrder_zero _

/-- Planar minimum `1`-chromatic unit-distance order: `v_1(ℝ²) = 1`. -/
@[simp, grind =]
theorem minChromaticUnitDistOrder_plane_one :
    minChromaticUnitDistOrder (EuclideanSpace ℝ (Fin 2)) 1 = 1 :=
  minChromaticUnitDistOrder_plane_of_le_three (by decide)

/-- Planar minimum `2`-chromatic unit-distance order: `v_2(ℝ²) = 2` (unit segment). -/
@[simp, grind =]
theorem minChromaticUnitDistOrder_plane_two :
    minChromaticUnitDistOrder (EuclideanSpace ℝ (Fin 2)) 2 = 2 :=
  minChromaticUnitDistOrder_plane_of_le_three (by decide)

/-- Planar minimum `3`-chromatic unit-distance order: `v_3(ℝ²) = 3` (unit equilateral triangle). -/
@[simp, grind =]
theorem minChromaticUnitDistOrder_plane_three :
    minChromaticUnitDistOrder (EuclideanSpace ℝ (Fin 2)) 3 = 3 :=
  minChromaticUnitDistOrder_plane_of_le_three (by decide)

/-- Planar minimum `4`-chromatic unit-distance order: `v_4(ℝ²) = 7` (attained by Moser's spindle,
matching the `3`-colorability of all planar unit-distance graphs on `≤ 6` vertices). -/
@[simp, grind =]
theorem minChromaticUnitDistOrder_plane_four :
    minChromaticUnitDistOrder (EuclideanSpace ℝ (Fin 2)) 4 = 7 := by
  apply le_antisymm
  · simpa using minChromaticUnitDistOrder_le_natCard
      isUnitDistRealizable_moserSpindle_plane chromaticNumber_moserSpindle
  · refine le_minChromaticUnitDistOrder_iff.mpr fun n G hG hχ ↦ ?_
    by_contra! hlt
    have hn6 : Nat.card (Fin n) ≤ 6 := by
      have hn : n < 7 := Nat.cast_lt.mp (show (n : ℕ∞) < (7 : ℕ) from hlt)
      rw [Nat.card_fin]; omega
    have hle3 := (hG.colorable_three_of_card_le_six_plane hn6).chromaticNumber_le
    rw [hχ] at hle3; exact absurd hle3 (by decide)

/-- Planar minimum `0`-chromatic unit-distance size: `e_0(ℝ²) = 0`. -/
theorem minChromaticUnitDistSize_plane_zero :
    minChromaticUnitDistSize (EuclideanSpace ℝ (Fin 2)) 0 = 0 :=
  minChromaticUnitDistSize_zero _

/-- Planar minimum `1`-chromatic unit-distance size: `e_1(ℝ²) = 0`. -/
@[simp, grind =]
theorem minChromaticUnitDistSize_plane_one :
    minChromaticUnitDistSize (EuclideanSpace ℝ (Fin 2)) 1 = 0 :=
  minChromaticUnitDistSize_plane_of_le_three (by decide)

/-- Planar minimum `2`-chromatic unit-distance size: `e_2(ℝ²) = 1` (single unit edge). -/
@[simp, grind =]
theorem minChromaticUnitDistSize_plane_two :
    minChromaticUnitDistSize (EuclideanSpace ℝ (Fin 2)) 2 = 1 :=
  minChromaticUnitDistSize_plane_of_le_three (by decide)

/-- Planar minimum `3`-chromatic unit-distance size: `e_3(ℝ²) = 3` (unit equilateral triangle). -/
@[simp, grind =]
theorem minChromaticUnitDistSize_plane_three :
    minChromaticUnitDistSize (EuclideanSpace ℝ (Fin 2)) 3 = 3 :=
  minChromaticUnitDistSize_plane_of_le_three (by decide)

/-- Planar minimum `4`-chromatic unit-distance size: `e_4(ℝ²) = 11` (attained by Moser's spindle,
matching the `3`-colorability of all planar unit-distance graphs with `≤ 10` edges). -/
@[simp, grind =]
theorem minChromaticUnitDistSize_plane_four :
    minChromaticUnitDistSize (EuclideanSpace ℝ (Fin 2)) 4 = 11 := by
  apply le_antisymm
  · have hedge : moserSpindle.edgeSet.ncard = 11 := by
      rw [← Nat.card_coe_set_eq, natCard_edgeSet_moserSpindle]
    exact (minChromaticUnitDistSize_le_ncard_edgeSet
      isUnitDistRealizable_moserSpindle_plane chromaticNumber_moserSpindle).trans_eq
      (by rw [hedge]; rfl)
  · refine le_minChromaticUnitDistSize_iff.mpr fun n G hG hχ ↦ ?_
    by_contra! hlt
    have hm10 : G.edgeSet.ncard ≤ 10 := by
      have hm : G.edgeSet.ncard < 11 :=
        Nat.cast_lt.mp (show (G.edgeSet.ncard : ℕ∞) < (11 : ℕ) from hlt)
      omega
    have hle3 := (hG.colorable_three_of_ncard_edgeSet_le_ten_plane hm10).chromaticNumber_le
    rw [hχ] at hle3; exact absurd hle3 (by decide)

section RankTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `v_0(E) = 0` for any two-dimensional real inner product space `E`. -/
theorem minChromaticUnitDistOrder_zero_of_rank_eq_two (hrank : Module.rank ℝ E = 2) :
    minChromaticUnitDistOrder E 0 = 0 := by
  rw [minChromaticUnitDistOrder_eq_plane hrank, minChromaticUnitDistOrder_plane_zero]

/-- `v_1(E) = 1` for any two-dimensional real inner product space `E`. -/
theorem minChromaticUnitDistOrder_one_of_rank_eq_two (hrank : Module.rank ℝ E = 2) :
    minChromaticUnitDistOrder E 1 = 1 := by
  rw [minChromaticUnitDistOrder_eq_plane hrank, minChromaticUnitDistOrder_plane_one]

/-- `v_2(E) = 2` for any two-dimensional real inner product space `E`. -/
theorem minChromaticUnitDistOrder_two_of_rank_eq_two (hrank : Module.rank ℝ E = 2) :
    minChromaticUnitDistOrder E 2 = 2 := by
  rw [minChromaticUnitDistOrder_eq_plane hrank, minChromaticUnitDistOrder_plane_two]

/-- `v_3(E) = 3` for any two-dimensional real inner product space `E`. -/
theorem minChromaticUnitDistOrder_three_of_rank_eq_two (hrank : Module.rank ℝ E = 2) :
    minChromaticUnitDistOrder E 3 = 3 := by
  rw [minChromaticUnitDistOrder_eq_plane hrank, minChromaticUnitDistOrder_plane_three]

/-- `v_4(E) = 7` for any two-dimensional real inner product space `E`. -/
theorem minChromaticUnitDistOrder_four_of_rank_eq_two (hrank : Module.rank ℝ E = 2) :
    minChromaticUnitDistOrder E 4 = 7 := by
  rw [minChromaticUnitDistOrder_eq_plane hrank, minChromaticUnitDistOrder_plane_four]

/-- `e_0(E) = 0` for any two-dimensional real inner product space `E`. -/
theorem minChromaticUnitDistSize_zero_of_rank_eq_two (hrank : Module.rank ℝ E = 2) :
    minChromaticUnitDistSize E 0 = 0 := by
  rw [minChromaticUnitDistSize_eq_plane hrank, minChromaticUnitDistSize_plane_zero]

/-- `e_1(E) = 0` for any two-dimensional real inner product space `E`. -/
theorem minChromaticUnitDistSize_one_of_rank_eq_two (hrank : Module.rank ℝ E = 2) :
    minChromaticUnitDistSize E 1 = 0 := by
  rw [minChromaticUnitDistSize_eq_plane hrank, minChromaticUnitDistSize_plane_one]

/-- `e_2(E) = 1` for any two-dimensional real inner product space `E`. -/
theorem minChromaticUnitDistSize_two_of_rank_eq_two (hrank : Module.rank ℝ E = 2) :
    minChromaticUnitDistSize E 2 = 1 := by
  rw [minChromaticUnitDistSize_eq_plane hrank, minChromaticUnitDistSize_plane_two]

/-- `e_3(E) = 3` for any two-dimensional real inner product space `E`. -/
theorem minChromaticUnitDistSize_three_of_rank_eq_two (hrank : Module.rank ℝ E = 2) :
    minChromaticUnitDistSize E 3 = 3 := by
  rw [minChromaticUnitDistSize_eq_plane hrank, minChromaticUnitDistSize_plane_three]

/-- `e_4(E) = 11` for any two-dimensional real inner product space `E`. -/
theorem minChromaticUnitDistSize_four_of_rank_eq_two (hrank : Module.rank ℝ E = 2) :
    minChromaticUnitDistSize E 4 = 11 := by
  rw [minChromaticUnitDistSize_eq_plane hrank, minChromaticUnitDistSize_plane_four]

/-- Complete table of exact minimum `k`-chromatic unit-distance orders `v_k(E)` for `0 ≤ k ≤ 4` in
any two-dimensional real inner product space `E` (`Module.rank ℝ E = 2`): `(0, 1, 2, 3, 7)`. -/
theorem minChromaticUnitDistOrder_of_rank_eq_two (hrank : Module.rank ℝ E = 2) :
    minChromaticUnitDistOrder E 0 = 0 ∧ minChromaticUnitDistOrder E 1 = 1 ∧
      minChromaticUnitDistOrder E 2 = 2 ∧ minChromaticUnitDistOrder E 3 = 3 ∧
      minChromaticUnitDistOrder E 4 = 7 := by
  simp [minChromaticUnitDistOrder_eq_plane hrank]

/-- Complete table of exact minimum `k`-chromatic unit-distance sizes `e_k(E)` for `0 ≤ k ≤ 4` in
any two-dimensional real inner product space `E` (`Module.rank ℝ E = 2`): `(0, 0, 1, 3, 11)`. -/
theorem minChromaticUnitDistSize_of_rank_eq_two (hrank : Module.rank ℝ E = 2) :
    minChromaticUnitDistSize E 0 = 0 ∧ minChromaticUnitDistSize E 1 = 0 ∧
      minChromaticUnitDistSize E 2 = 1 ∧ minChromaticUnitDistSize E 3 = 3 ∧
      minChromaticUnitDistSize E 4 = 11 := by
  simp [minChromaticUnitDistSize_eq_plane hrank]

end RankTwo

end ExactPlanarChromaticOrderAndSize

end SimpleGraph
