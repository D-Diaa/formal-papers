module

public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Monochromatic Connected Covers and Bounded-Diameter Covers of Edge-Colored Graphs

Foundational definitions and structural properties of monochromatic connected covers and
bounded-diameter monochromatic covers of edge-labeled simple graphs. For a simple graph `G`, a
palette size `r`, and a piece budget `t`, `PaperLib.SimpleGraph.treeCoverNumber G r` records the
minimum number of monochromatic connected subgraphs needed to cover `V` under every
`r`-edge-labeling of `G`, while `PaperLib.SimpleGraph.diameterCoverNumber G r t` records the
minimum `d` such that every `r`-edge-labeling of `G` admits a vertex cover by at most `t`
monochromatic connected subgraphs each of extended diameter at most `d`.

## Main definitions

- `PaperLib.SimpleGraph.EdgeLabeling.IsMonoSubgraphOf`: color-`k` monochromatic subgraph.
- `PaperLib.SimpleGraph.EdgeLabeling.HasMonoConnectedCover`: bounded monochromatic connected cover.
- `PaperLib.SimpleGraph.treeCoverNumber`: extended monochromatic tree cover number `tc_r(G)`.
- `PaperLib.SimpleGraph.EdgeLabeling.HasMonoDiamCover`: bounded-diameter monochromatic cover.
- `PaperLib.SimpleGraph.diameterCoverNumber`: extended diameter cover number `D_r^t(G)`.
- `PaperLib.SimpleGraph.EdgeLabeling.monoStarSubgraph`,
  `PaperLib.SimpleGraph.EdgeLabeling.monoDoubleStarSubgraph`: monochromatic star and double-star.

## Main results

- **Monochromatic subgraphs and covers**:
  `PaperLib.SimpleGraph.EdgeLabeling.isMonoSubgraphOf_subgraphOfAdj`,
  `PaperLib.SimpleGraph.EdgeLabeling.hasMonoConnectedCover_iff_fin`,
  `PaperLib.SimpleGraph.EdgeLabeling.hasMonoConnectedCover_two_iff`,
  `PaperLib.SimpleGraph.treeCoverNumber_le_natCast_iff`,
  `PaperLib.SimpleGraph.treeCoverNumber_eq_natCast_iff`,
  `PaperLib.SimpleGraph.treeCoverNumber_le_natCard`,
  `PaperLib.SimpleGraph.EdgeLabeling.hasMonoDiamCover_iff_fin`,
  `PaperLib.SimpleGraph.EdgeLabeling.hasMonoDiamCover_one_iff`,
  `PaperLib.SimpleGraph.EdgeLabeling.hasMonoDiamCover_two_iff`,
  `PaperLib.SimpleGraph.diameterCoverNumber_le_natCast_iff`,
  `PaperLib.SimpleGraph.diameterCoverNumber_eq_natCast_iff`,
  `PaperLib.SimpleGraph.diameterCoverNumber_anti_right`,
  `PaperLib.SimpleGraph.treeCoverNumber_le_of_diameterCoverNumber_ne_top`,
  `PaperLib.SimpleGraph.diameterCoverNumber_lt_top_of_treeCoverNumber_le`.
- **Induced-set equivalence, short-diameter criteria, monotonicity, and invariance**:
  `PaperLib.SimpleGraph.EdgeLabeling.coe_induce_toSubgraph_labelGraph`,
  `PaperLib.SimpleGraph.EdgeLabeling.IsMonoSubgraphOf.connected_induce_toSubgraph_labelGraph`,
  `PaperLib.SimpleGraph.EdgeLabeling.IsMonoSubgraphOf.ediam_induce_toSubgraph_labelGraph_le`,
  `PaperLib.SimpleGraph.EdgeLabeling.hasMonoDiamCover_iff_exists_induce`,
  `PaperLib.SimpleGraph.EdgeLabeling.hasMonoDiamCover_two_iff_exists_set`,
  `PaperLib.SimpleGraph.edist_le_two_iff`, `PaperLib.SimpleGraph.edist_le_three_iff`,
  `PaperLib.SimpleGraph.connected_and_ediam_le_zero_iff`,
  `PaperLib.SimpleGraph.connected_and_ediam_le_one_iff`,
  `PaperLib.SimpleGraph.connected_and_ediam_le_two_iff`,
  `PaperLib.SimpleGraph.connected_and_ediam_le_three_iff`,
  `PaperLib.SimpleGraph.treeCoverNumber_anti`, `PaperLib.SimpleGraph.diameterCoverNumber_anti`,
  `PaperLib.SimpleGraph.Iso.treeCoverNumber_eq`, `PaperLib.SimpleGraph.Iso.diameterCoverNumber_eq`,
  `PaperLib.SimpleGraph.EdgeLabeling.hasMonoConnectedCover_compRight_equiv`,
  `PaperLib.SimpleGraph.EdgeLabeling.hasMonoDiamCover_compRight_equiv`.
- **Stars, double stars, vertex cloning, cliques, multipartite covers, and benchmarks**:
  `PaperLib.SimpleGraph.EdgeLabeling.ediam_monoStarSubgraph_le_two`,
  `PaperLib.SimpleGraph.EdgeLabeling.ediam_monoDoubleStarSubgraph_le_three`,
  `PaperLib.SimpleGraph.diameterCoverNumber_le_two_of_exists_forall_adj`,
  `PaperLib.SimpleGraph.diameterCoverNumber_completeMultipartiteGraphFin_le_two_of_exists_eq_one`,
  `PaperLib.SimpleGraph.diameterCoverNumber_le_of_surjective_hom`,
  `PaperLib.SimpleGraph.diameterCoverNumber_le_of_retraction`,
  `PaperLib.SimpleGraph.diameterCoverNumber_completeMultipartiteGraphFin_mono`,
  `PaperLib.SimpleGraph.diameterCoverNumber_top_fin_mono`,
  `PaperLib.SimpleGraph.not_diameterCoverNumber_top_fin_mono_zero`,
  `PaperLib.SimpleGraph.diameterCoverNumber_top_two_one_le_three`,
  `PaperLib.SimpleGraph.treeCoverNumber_completeBipartiteGraph_two_le_two`,
  `PaperLib.SimpleGraph.treeCoverNumber_completeMultipartiteGraph_two_le_two`,
  `PaperLib.SimpleGraph.treeCoverNumber_completeMultipartiteGraphFin_two_le_two`,
  `PaperLib.SimpleGraph.treeCoverNumber_bot_fin_three_two`,
  `PaperLib.SimpleGraph.diameterCoverNumber_top_fin_three_two_two`,
  `PaperLib.SimpleGraph.diameterCoverNumber_bot_fin_three_two_two`.

## References

- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2008, doi:10.1007/978-1-84628-970-5.
- P. Erdős, A. Gyárfás, and L. Pyber, *Vertex coverings by monochromatic cycles and trees*,
  J. Combin. Theory Ser. B 51 (1991), 90–95, doi:10.1016/0095-8956(91)90007-7.
- P. E. Haxell and Y. Kohayakawa, *Partitioning by monochromatic trees*,
  J. Combin. Theory Ser. B 68 (1996), 218–222, doi:10.1006/jctb.1996.0065.
- M. Kano and X. Li, *Monochromatic and heterochromatic subgraphs in edge-colored graphs — a
  survey*, Graphs Combin. 24 (2008), 237–263, doi:10.1007/s00373-008-0789-5.
- Y. Li and Q. Lin, *Elementary Methods of Graph Ramsey Theory*, Springer, 2022,
  doi:10.1007/978-3-031-12762-5.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Monochromatic subgraphs and connected covers -/

namespace EdgeLabeling

open _root_.SimpleGraph.EdgeLabeling

section MonoSubgraph

variable {V K : Type*} {G : SimpleGraph V}

/-- A subgraph `H` of `G` is monochromatic of color `k` under `C` if every edge of `H` lies in
`C.labelGraph k`. -/
@[expose]
def IsMonoSubgraphOf (C : G.EdgeLabeling K) (H : G.Subgraph) (k : K) : Prop :=
  ∀ ⦃u v : V⦄, H.Adj u v → (C.labelGraph k).Adj u v

lemma isMonoSubgraphOf_def (C : G.EdgeLabeling K) (H : G.Subgraph) (k : K) :
    IsMonoSubgraphOf C H k = ∀ ⦃u v : V⦄, H.Adj u v → (C.labelGraph k).Adj u v := rfl

@[grind =]
lemma isMonoSubgraphOf_iff {C : G.EdgeLabeling K} {H : G.Subgraph} {k : K} :
    IsMonoSubgraphOf C H k ↔ ∀ ⦃u v : V⦄, H.Adj u v → (C.labelGraph k).Adj u v := Iff.rfl

/-- Every singleton subgraph is vacuously monochromatic of any color `k`. -/
theorem isMonoSubgraphOf_singletonSubgraph (C : G.EdgeLabeling K) (v : V) (k : K) :
    IsMonoSubgraphOf C (G.singletonSubgraph v) k := by simp [isMonoSubgraphOf_iff]

/-- `G.subgraphOfAdj huv` is monochromatic of color `k` iff `C.get u v huv = k`. -/
theorem isMonoSubgraphOf_subgraphOfAdj_iff {C : G.EdgeLabeling K} {u v : V} (huv : G.Adj u v)
    (k : K) :
    IsMonoSubgraphOf C (G.subgraphOfAdj huv) k ↔ C.get u v huv = k := by
  constructor
  · intro h
    obtain ⟨_, hC⟩ := (labelGraph_adj u v).mp (h (G.subgraphOfAdj_adj_self huv))
    exact hC
  · intro hk a b hab
    have hG : G.Adj a b := (G.subgraphOfAdj huv).adj_sub hab
    rw [labelGraph_adj]
    have heq : (⟨s(a, b), hG⟩ : G.edgeSet) = ⟨s(u, v), huv⟩ :=
      Subtype.ext (by simpa using hab : s(u, v) = s(a, b)).symm
    exact ⟨hG, heq ▸ hk⟩

/-- Every one-edge subgraph `G.subgraphOfAdj huv` is monochromatic of color `C.get u v huv`. -/
theorem isMonoSubgraphOf_subgraphOfAdj (C : G.EdgeLabeling K) {u v : V} (huv : G.Adj u v) :
    IsMonoSubgraphOf C (G.subgraphOfAdj huv) (C.get u v huv) :=
  (isMonoSubgraphOf_subgraphOfAdj_iff huv _).mpr rfl

/-- Any subgraph of a color-`k` monochromatic subgraph is also monochromatic of color `k`. -/
theorem IsMonoSubgraphOf.mono {C : G.EdgeLabeling K} {H H' : G.Subgraph} {k : K}
    (h : IsMonoSubgraphOf C H k) (hle : H' ≤ H) : IsMonoSubgraphOf C H' k :=
  fun _ _ hadj ↦ h (hle.2 hadj)

end MonoSubgraph

section ConnectedCover

variable {V K : Type*} {G : SimpleGraph V}

/-- An edge labeling `C` of `G` admits a monochromatic connected cover of size at most `t` if `V` is
covered by the vertex sets of `m ≤ t` connected monochromatic subgraphs of `G`. -/
@[expose]
def HasMonoConnectedCover (C : G.EdgeLabeling K) (t : ℕ) : Prop :=
  ∃ m ≤ t, ∃ (H : Fin m → G.Subgraph) (c : Fin m → K),
    (∀ i, IsMonoSubgraphOf C (H i) (c i) ∧ (H i).Connected) ∧ (⋃ i, (H i).verts) = Set.univ

lemma hasMonoConnectedCover_def (C : G.EdgeLabeling K) (t : ℕ) :
    HasMonoConnectedCover C t =
      ∃ m ≤ t, ∃ (H : Fin m → G.Subgraph) (c : Fin m → K),
        (∀ i, IsMonoSubgraphOf C (H i) (c i) ∧ (H i).Connected) ∧
          (⋃ i, (H i).verts) = Set.univ := rfl

/-- Increasing the piece budget `t` preserves `HasMonoConnectedCover`. -/
theorem HasMonoConnectedCover.mono {C : G.EdgeLabeling K} {t₁ t₂ : ℕ}
    (h : HasMonoConnectedCover C t₁) (hle : t₁ ≤ t₂) : HasMonoConnectedCover C t₂ := by
  rcases h with ⟨m, hm, H, c, hHc, hcov⟩
  exact ⟨m, hm.trans hle, H, c, hHc, hcov⟩

/-- On an empty vertex type, every edge labeling admits a monochromatic connected cover of any size
`t` via `0` pieces. -/
theorem hasMonoConnectedCover_of_isEmpty [IsEmpty V] (C : G.EdgeLabeling K) (t : ℕ) :
    HasMonoConnectedCover C t :=
  ⟨0, Nat.zero_le t, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, Set.eq_univ_of_forall isEmptyElim⟩

/-- On a nonempty vertex type, a monochromatic connected cover of size at most `t` can be padded by
repeating an existing piece so as to be indexed by `Fin t`. -/
theorem hasMonoConnectedCover_iff_fin [Nonempty V] {C : G.EdgeLabeling K} {t : ℕ} :
    HasMonoConnectedCover C t ↔
      ∃ (H : Fin t → G.Subgraph) (c : Fin t → K),
        (∀ i, IsMonoSubgraphOf C (H i) (c i) ∧ (H i).Connected) ∧
          (⋃ i, (H i).verts) = Set.univ := by
  constructor
  · rintro ⟨m, hm, H, c, hHc, hcov⟩
    obtain ⟨i₀, _⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (Classical.arbitrary V))
    refine ⟨fun j ↦ if hj : j.1 < m then H ⟨j.1, hj⟩ else H i₀,
      fun j ↦ if hj : j.1 < m then c ⟨j.1, hj⟩ else c i₀, fun j ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hj
      · exact hHc ⟨j.1, hj⟩
      · exact hHc i₀
    · refine Set.eq_univ_of_forall fun v ↦ ?_
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ v)
      exact Set.mem_iUnion.mpr ⟨⟨i.1, i.2.trans_le hm⟩, by simpa [i.2] using hi⟩
  · rintro ⟨H, c, hHc, hcov⟩
    exact ⟨t, le_rfl, H, c, hHc, hcov⟩

/-- On a nonempty vertex type, `HasMonoConnectedCover C 2` holds iff `V` is covered by two
connected monochromatic subgraphs of `G`. -/
theorem hasMonoConnectedCover_two_iff [Nonempty V] {C : G.EdgeLabeling K} :
    HasMonoConnectedCover C 2 ↔
      ∃ (H₁ H₂ : G.Subgraph) (c₁ c₂ : K),
        IsMonoSubgraphOf C H₁ c₁ ∧ H₁.Connected ∧
        IsMonoSubgraphOf C H₂ c₂ ∧ H₂.Connected ∧
        H₁.verts ∪ H₂.verts = Set.univ := by
  rw [hasMonoConnectedCover_iff_fin]
  constructor
  · rintro ⟨H, c, hHc, hcov⟩
    refine ⟨H 0, H 1, c 0, c 1, (hHc 0).1, (hHc 0).2, (hHc 1).1, (hHc 1).2, ?_⟩
    ext v; simpa [Fin.exists_fin_two] using Set.ext_iff.mp hcov v
  · rintro ⟨H₁, H₂, c₁, c₂, hm₁, hc₁, hm₂, hc₂, hcov⟩
    refine ⟨fun i ↦ if i = 0 then H₁ else H₂, fun i ↦ if i = 0 then c₁ else c₂, ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨hm₁, hc₁⟩
      · exact ⟨hm₂, hc₂⟩
    · ext v; simpa [Fin.exists_fin_two] using Set.ext_iff.mp hcov v

end ConnectedCover

end EdgeLabeling

section TreeCoverNumber

variable {V : Type*}

/-- The `r`-color monochromatic tree cover number `tc_r(G)` of `G`: the least `t : ℕ∞` such that
every `r`-edge-labeling of `G` admits a vertex cover by at most `t` connected monochromatic
subgraphs. -/
noncomputable def treeCoverNumber (G : SimpleGraph V) (r : ℕ) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : ∀ C : G.EdgeLabeling (Fin r), EdgeLabeling.HasMonoConnectedCover C t), (t : ℕ∞)

lemma treeCoverNumber_def (G : SimpleGraph V) (r : ℕ) :
    treeCoverNumber G r =
      ⨅ (t : ℕ) (_ : ∀ C : G.EdgeLabeling (Fin r), EdgeLabeling.HasMonoConnectedCover C t),
        (t : ℕ∞) := by rfl

@[grind =]
theorem treeCoverNumber_le_natCast_iff {G : SimpleGraph V} {r t : ℕ} :
    treeCoverNumber G r ≤ (t : ℕ∞) ↔
      ∀ C : G.EdgeLabeling (Fin r), EdgeLabeling.HasMonoConnectedCover C t := by
  refine ⟨fun hle ↦ ?_, fun h ↦ iInf₂_le t h⟩
  by_contra hnot
  have hgt : ((t + 1 : ℕ) : ℕ∞) ≤ treeCoverNumber G r :=
    le_iInf₂ fun t' ht' ↦ Nat.cast_le.mpr (by
      by_contra! hle'; exact hnot fun C ↦ (ht' C).mono (Nat.le_of_lt_succ hle'))
  exact absurd (hgt.trans hle) (by norm_cast; omega)

@[grind =]
theorem treeCoverNumber_eq_zero_iff {G : SimpleGraph V} {r : ℕ} :
    treeCoverNumber G r = 0 ↔
      ∀ C : G.EdgeLabeling (Fin r), EdgeLabeling.HasMonoConnectedCover C 0 := by
  rw [← nonpos_iff_eq_zero]; exact treeCoverNumber_le_natCast_iff (t := 0)

@[grind =]
theorem treeCoverNumber_le_one_iff {G : SimpleGraph V} {r : ℕ} :
    treeCoverNumber G r ≤ 1 ↔
      ∀ C : G.EdgeLabeling (Fin r), EdgeLabeling.HasMonoConnectedCover C 1 :=
  treeCoverNumber_le_natCast_iff (t := 1)

/-- `treeCoverNumber G r = (t : ℕ∞)` iff `t` pieces always suffice and no `t' < t` always
suffices. -/
theorem treeCoverNumber_eq_natCast_iff {G : SimpleGraph V} {r t : ℕ} :
    treeCoverNumber G r = (t : ℕ∞) ↔
      (∀ C : G.EdgeLabeling (Fin r), EdgeLabeling.HasMonoConnectedCover C t) ∧
        ∀ t' < t, ∃ C : G.EdgeLabeling (Fin r), ¬ EdgeLabeling.HasMonoConnectedCover C t' := by
  constructor
  · intro heq
    refine ⟨treeCoverNumber_le_natCast_iff.mp heq.le, fun t' ht' ↦ ?_⟩
    by_contra! hall
    have hle := treeCoverNumber_le_natCast_iff.mpr hall
    rw [heq, Nat.cast_le] at hle; omega
  · rintro ⟨ht, hmin⟩
    refine le_antisymm (treeCoverNumber_le_natCast_iff.mpr ht) (le_iInf₂ fun t' ht' ↦ ?_)
    exact Nat.cast_le.mpr (by by_contra! hlt; obtain ⟨C, hC⟩ := hmin t' hlt; exact hC (ht' C))

/-- Every finite graph `G` on `V` has `treeCoverNumber G r ≤ Nat.card V` whenever `1 ≤ r`. -/
theorem treeCoverNumber_le_natCard [Finite V] (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) :
    treeCoverNumber G r ≤ Nat.card V := by
  rw [treeCoverNumber_le_natCast_iff]
  intro C
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  refine ⟨Nat.card V, le_rfl, fun i ↦ G.singletonSubgraph (e.symm i), fun _ ↦ ⟨0, hr⟩,
    fun i ↦ ⟨EdgeLabeling.isMonoSubgraphOf_singletonSubgraph C _ _,
      Subgraph.singletonSubgraph_connected⟩, ?_⟩
  exact Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.mpr ⟨e v, by simp⟩

end TreeCoverNumber

/-! ### Bounded-diameter monochromatic covers -/

namespace EdgeLabeling

open _root_.SimpleGraph.EdgeLabeling

section DiamCover

variable {V K : Type*} {G : SimpleGraph V}

/-- An edge labeling `C` of `G` admits a `(t, d)`-monochromatic diameter cover if `V` is covered by
at most `t` connected monochromatic subgraphs of `G` each having extended diameter at most `d`. -/
@[expose]
def HasMonoDiamCover (C : G.EdgeLabeling K) (t d : ℕ) : Prop :=
  ∃ m ≤ t, ∃ (H : Fin m → G.Subgraph) (c : Fin m → K),
    (∀ i, IsMonoSubgraphOf C (H i) (c i) ∧ (H i).Connected ∧ (H i).coe.ediam ≤ d) ∧
      (⋃ i, (H i).verts) = Set.univ

lemma hasMonoDiamCover_def (C : G.EdgeLabeling K) (t d : ℕ) :
    HasMonoDiamCover C t d =
      ∃ m ≤ t, ∃ (H : Fin m → G.Subgraph) (c : Fin m → K),
        (∀ i, IsMonoSubgraphOf C (H i) (c i) ∧ (H i).Connected ∧ (H i).coe.ediam ≤ d) ∧
          (⋃ i, (H i).verts) = Set.univ := rfl

/-- Increasing the piece budget `t` or the diameter bound `d` preserves `HasMonoDiamCover`. -/
theorem HasMonoDiamCover.mono {C : G.EdgeLabeling K} {t₁ t₂ d₁ d₂ : ℕ}
    (h : HasMonoDiamCover C t₁ d₁) (ht : t₁ ≤ t₂) (hd : d₁ ≤ d₂) :
    HasMonoDiamCover C t₂ d₂ := by
  rcases h with ⟨m, hm, H, c, hHc, hcov⟩
  exact ⟨m, hm.trans ht, H, c,
    fun i ↦ ⟨(hHc i).1, (hHc i).2.1, (hHc i).2.2.trans (Nat.cast_le.mpr hd)⟩, hcov⟩

/-- Any bounded-diameter monochromatic cover is in particular a monochromatic connected cover. -/
theorem HasMonoDiamCover.hasMonoConnectedCover {C : G.EdgeLabeling K} {t d : ℕ}
    (h : HasMonoDiamCover C t d) : HasMonoConnectedCover C t := by
  rcases h with ⟨m, hm, H, c, hHc, hcov⟩
  exact ⟨m, hm, H, c, fun i ↦ ⟨(hHc i).1, (hHc i).2.1⟩, hcov⟩

/-- On an empty vertex type, every edge labeling admits a `(t, d)`-monochromatic diameter cover. -/
theorem hasMonoDiamCover_of_isEmpty [IsEmpty V] (C : G.EdgeLabeling K) (t d : ℕ) :
    HasMonoDiamCover C t d :=
  ⟨0, Nat.zero_le t, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, Set.eq_univ_of_forall isEmptyElim⟩

/-- On a nonempty vertex type, a `(t, d)`-monochromatic diameter cover can be padded to `Fin t`. -/
theorem hasMonoDiamCover_iff_fin [Nonempty V] {C : G.EdgeLabeling K} {t d : ℕ} :
    HasMonoDiamCover C t d ↔
      ∃ (H : Fin t → G.Subgraph) (c : Fin t → K),
        (∀ i, IsMonoSubgraphOf C (H i) (c i) ∧ (H i).Connected ∧ (H i).coe.ediam ≤ d) ∧
          (⋃ i, (H i).verts) = Set.univ := by
  constructor
  · rintro ⟨m, hm, H, c, hHc, hcov⟩
    obtain ⟨i₀, _⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (Classical.arbitrary V))
    refine ⟨fun j ↦ if hj : j.1 < m then H ⟨j.1, hj⟩ else H i₀,
      fun j ↦ if hj : j.1 < m then c ⟨j.1, hj⟩ else c i₀, fun j ↦ ?_, ?_⟩
    · dsimp only
      by_cases hj : j.1 < m
      · have heqH : (if hj' : j.1 < m then H ⟨j.1, hj'⟩ else H i₀) = H ⟨j.1, hj⟩ := by simp [hj]
        have heqc : (if hj' : j.1 < m then c ⟨j.1, hj'⟩ else c i₀) = c ⟨j.1, hj⟩ := by simp [hj]
        rw [heqH, heqc]
        exact hHc ⟨j.1, hj⟩
      · have heqH : (if hj' : j.1 < m then H ⟨j.1, hj'⟩ else H i₀) = H i₀ := by simp [hj]
        have heqc : (if hj' : j.1 < m then c ⟨j.1, hj'⟩ else c i₀) = c i₀ := by simp [hj]
        rw [heqH, heqc]
        exact hHc i₀
    · refine Set.eq_univ_of_forall fun v ↦ ?_
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ v)
      exact Set.mem_iUnion.mpr ⟨⟨i.1, i.2.trans_le hm⟩, by simpa [i.2] using hi⟩
  · rintro ⟨H, c, hHc, hcov⟩
    exact ⟨t, le_rfl, H, c, hHc, hcov⟩

/-- On a nonempty vertex type, `HasMonoDiamCover C 1 d` holds iff `G` admits a spanning connected
monochromatic subgraph of extended diameter at most `d`. -/
theorem hasMonoDiamCover_one_iff [Nonempty V] {C : G.EdgeLabeling K} {d : ℕ} :
    HasMonoDiamCover C 1 d ↔
      ∃ (H : G.Subgraph) (c : K),
        IsMonoSubgraphOf C H c ∧ H.Connected ∧ H.coe.ediam ≤ d ∧ H.verts = Set.univ := by
  rw [hasMonoDiamCover_iff_fin]
  constructor
  · rintro ⟨H, c, hHc, hcov⟩
    refine ⟨H 0, c 0, (hHc 0).1, (hHc 0).2.1, (hHc 0).2.2, ?_⟩
    ext v; simpa [Fin.exists_fin_one] using Set.ext_iff.mp hcov v
  · rintro ⟨H, c, hm, hc, hd, hcov⟩
    refine ⟨fun _ ↦ H, fun _ ↦ c, fun _ ↦ ⟨hm, hc, hd⟩, ?_⟩
    ext v; simpa [Fin.exists_fin_one] using Set.ext_iff.mp hcov v

/-- On a nonempty vertex type, `HasMonoDiamCover C 2 d` holds iff `V` is covered by two connected
monochromatic subgraphs each of extended diameter at most `d`. -/
theorem hasMonoDiamCover_two_iff [Nonempty V] {C : G.EdgeLabeling K} {d : ℕ} :
    HasMonoDiamCover C 2 d ↔
      ∃ (H₁ H₂ : G.Subgraph) (c₁ c₂ : K),
        IsMonoSubgraphOf C H₁ c₁ ∧ H₁.Connected ∧ H₁.coe.ediam ≤ d ∧
        IsMonoSubgraphOf C H₂ c₂ ∧ H₂.Connected ∧ H₂.coe.ediam ≤ d ∧
        H₁.verts ∪ H₂.verts = Set.univ := by
  rw [hasMonoDiamCover_iff_fin]
  constructor
  · rintro ⟨H, c, hHc, hcov⟩
    refine ⟨H 0, H 1, c 0, c 1, (hHc 0).1, (hHc 0).2.1, (hHc 0).2.2,
      (hHc 1).1, (hHc 1).2.1, (hHc 1).2.2, ?_⟩
    ext v; simpa [Fin.exists_fin_two] using Set.ext_iff.mp hcov v
  · rintro ⟨H₁, H₂, c₁, c₂, hm₁, hc₁, hd₁, hm₂, hc₂, hd₂, hcov⟩
    refine ⟨fun i ↦ if i = 0 then H₁ else H₂, fun i ↦ if i = 0 then c₁ else c₂, ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨hm₁, hc₁, hd₁⟩
      · exact ⟨hm₂, hc₂, hd₂⟩
    · ext v; simpa [Fin.exists_fin_two] using Set.ext_iff.mp hcov v

end DiamCover

end EdgeLabeling

section DiameterCoverNumber

variable {V : Type*}

/-- The `(r, t)`-diameter cover number `D_r^t(G)` of `G`: the least `d : ℕ∞` such that every
`r`-edge-labeling of `G` admits a vertex cover by at most `t` connected monochromatic subgraphs
each of extended diameter at most `d`. -/
noncomputable def diameterCoverNumber (G : SimpleGraph V) (r t : ℕ) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∀ C : G.EdgeLabeling (Fin r), EdgeLabeling.HasMonoDiamCover C t d), (d : ℕ∞)

lemma diameterCoverNumber_def (G : SimpleGraph V) (r t : ℕ) :
    diameterCoverNumber G r t =
      ⨅ (d : ℕ) (_ : ∀ C : G.EdgeLabeling (Fin r), EdgeLabeling.HasMonoDiamCover C t d),
        (d : ℕ∞) := by rfl

@[grind =]
theorem diameterCoverNumber_le_natCast_iff {G : SimpleGraph V} {r t d : ℕ} :
    diameterCoverNumber G r t ≤ (d : ℕ∞) ↔
      ∀ C : G.EdgeLabeling (Fin r), EdgeLabeling.HasMonoDiamCover C t d := by
  refine ⟨fun hle ↦ ?_, fun h ↦ iInf₂_le d h⟩
  by_contra hnot
  have hgt : ((d + 1 : ℕ) : ℕ∞) ≤ diameterCoverNumber G r t :=
    le_iInf₂ fun d' hd' ↦ Nat.cast_le.mpr (by
      by_contra! hle'; exact hnot fun C ↦ (hd' C).mono le_rfl (Nat.le_of_lt_succ hle'))
  exact absurd (hgt.trans hle) (by norm_cast; omega)

@[grind =]
theorem diameterCoverNumber_eq_zero_iff {G : SimpleGraph V} {r t : ℕ} :
    diameterCoverNumber G r t = 0 ↔
      ∀ C : G.EdgeLabeling (Fin r), EdgeLabeling.HasMonoDiamCover C t 0 := by
  rw [← nonpos_iff_eq_zero]; exact diameterCoverNumber_le_natCast_iff (d := 0)

@[grind =]
theorem diameterCoverNumber_le_one_iff {G : SimpleGraph V} {r t : ℕ} :
    diameterCoverNumber G r t ≤ 1 ↔
      ∀ C : G.EdgeLabeling (Fin r), EdgeLabeling.HasMonoDiamCover C t 1 :=
  diameterCoverNumber_le_natCast_iff (d := 1)

/-- `diameterCoverNumber G r t = (d : ℕ∞)` iff diameter `d` always suffices and no `d' < d` always
suffices. -/
theorem diameterCoverNumber_eq_natCast_iff {G : SimpleGraph V} {r t d : ℕ} :
    diameterCoverNumber G r t = (d : ℕ∞) ↔
      (∀ C : G.EdgeLabeling (Fin r), EdgeLabeling.HasMonoDiamCover C t d) ∧
        ∀ d' < d, ∃ C : G.EdgeLabeling (Fin r), ¬ EdgeLabeling.HasMonoDiamCover C t d' := by
  constructor
  · intro heq
    refine ⟨diameterCoverNumber_le_natCast_iff.mp heq.le, fun d' hd' ↦ ?_⟩
    by_contra! hall
    have hle := diameterCoverNumber_le_natCast_iff.mpr hall
    rw [heq, Nat.cast_le] at hle; omega
  · rintro ⟨hd, hmin⟩
    refine le_antisymm (diameterCoverNumber_le_natCast_iff.mpr hd) (le_iInf₂ fun d' hd' ↦ ?_)
    exact Nat.cast_le.mpr (by by_contra! hlt; obtain ⟨C, hC⟩ := hmin d' hlt; exact hC (hd' C))

/-- Allowing more pieces can only decrease `diameterCoverNumber`. -/
theorem diameterCoverNumber_anti_right (G : SimpleGraph V) (r : ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    diameterCoverNumber G r t₂ ≤ diameterCoverNumber G r t₁ :=
  le_iInf₂ fun _ hd ↦ diameterCoverNumber_le_natCast_iff.mpr fun C ↦ (hd C).mono ht le_rfl

/-- If `diameterCoverNumber G r t` is finite, then `treeCoverNumber G r ≤ t`. -/
theorem treeCoverNumber_le_of_diameterCoverNumber_ne_top {G : SimpleGraph V} {r t : ℕ}
    (h : diameterCoverNumber G r t ≠ ⊤) : treeCoverNumber G r ≤ t := by
  lift diameterCoverNumber G r t to ℕ using h with d hd
  rw [treeCoverNumber_le_natCast_iff]
  have hd' := diameterCoverNumber_le_natCast_iff.mp hd.symm.le
  exact fun C ↦ (hd' C).hasMonoConnectedCover

private lemma ediam_coe_le_natCard_of_connected [Finite V] {G : SimpleGraph V} {H : G.Subgraph}
    (hc : H.Connected) : H.coe.ediam ≤ Nat.card V := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite H.verts
  refine ediam_le_of_edist_le fun u v ↦ ?_
  obtain ⟨p⟩ := hc.coe u v
  have hnodup : p.bypass.support.Nodup := p.bypass_isPath.support_nodup
  have hlen : p.bypass.length < Fintype.card H.verts := by
    have hsup := hnodup.length_le_card
    rw [Walk.length_support] at hsup; omega
  have hcard : Fintype.card H.verts ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  exact p.bypass.edist_le.trans (Nat.cast_le.mpr (hlen.le.trans hcard))

/-- On a finite graph `G`, if `treeCoverNumber G r ≤ t`, then `diameterCoverNumber G r t < ⊤`. -/
theorem diameterCoverNumber_lt_top_of_treeCoverNumber_le [Finite V] {G : SimpleGraph V} {r t : ℕ}
    (h : treeCoverNumber G r ≤ t) : diameterCoverNumber G r t < ⊤ := by
  rw [treeCoverNumber_le_natCast_iff] at h
  refine (diameterCoverNumber_le_natCast_iff.mpr fun C ↦ ?_).trans_lt
    (ENat.natCast_lt_top (Nat.card V))
  obtain ⟨m, hm, H, c, hHc, hcov⟩ := h C
  exact ⟨m, hm, H, c,
    fun i ↦ ⟨(hHc i).1, (hHc i).2, ediam_coe_le_natCard_of_connected (hHc i).2⟩, hcov⟩

end DiameterCoverNumber

/-! ### Induced-set equivalence and short-diameter characterizations -/

namespace EdgeLabeling

open _root_.SimpleGraph.EdgeLabeling

section InduceEquivalence

variable {V K : Type*} {G : SimpleGraph V}

/-- Coercing the color-`k` subgraph of `G` induced on `S` yields `(C.labelGraph k).induce S`. -/
theorem coe_induce_toSubgraph_labelGraph (C : G.EdgeLabeling K) (k : K) (S : Set V) :
    ((toSubgraph (C.labelGraph k) C.labelGraph_le).induce S).coe = (C.labelGraph k).induce S := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hu, hv, h⟩⟩

/-- The subgraph of `G` induced on `S` by `C.labelGraph k` is monochromatic of color `k`. -/
theorem isMonoSubgraphOf_induce_toSubgraph_labelGraph (C : G.EdgeLabeling K) (k : K) (S : Set V) :
    IsMonoSubgraphOf C ((toSubgraph (C.labelGraph k) C.labelGraph_le).induce S) k :=
  fun _ _ hadj ↦ hadj.2.2

/-- Every color-`k` monochromatic subgraph `H` lies in the full color-`k` subgraph induced on
`H.verts`. -/
theorem IsMonoSubgraphOf.le_induce_toSubgraph_labelGraph {C : G.EdgeLabeling K} {H : G.Subgraph}
    {k : K} (h : IsMonoSubgraphOf C H k) :
    H ≤ (toSubgraph (C.labelGraph k) C.labelGraph_le).induce H.verts :=
  ⟨subset_rfl, fun _ _ hadj ↦ ⟨H.edge_vert hadj, H.edge_vert hadj.symm, h hadj⟩⟩

/-- Replacing a connected color-`k` monochromatic subgraph `H` by the full color-`k` subgraph
induced on `H.verts` preserves connectivity. -/
theorem IsMonoSubgraphOf.connected_induce_toSubgraph_labelGraph {C : G.EdgeLabeling K}
    {H : G.Subgraph} {k : K} (h : IsMonoSubgraphOf C H k) (hc : H.Connected) :
    ((toSubgraph (C.labelGraph k) C.labelGraph_le).induce H.verts).Connected :=
  hc.mono h.le_induce_toSubgraph_labelGraph rfl

/-- Replacing a color-`k` monochromatic subgraph `H` by the full color-`k` subgraph induced on
`H.verts` can only decrease its extended diameter. -/
theorem IsMonoSubgraphOf.ediam_induce_toSubgraph_labelGraph_le {C : G.EdgeLabeling K}
    {H : G.Subgraph} {k : K} (h : IsMonoSubgraphOf C H k) :
    ((toSubgraph (C.labelGraph k) C.labelGraph_le).induce H.verts).coe.ediam ≤ H.coe.ediam :=
  ediam_anti fun _ _ hadj ↦ h.le_induce_toSubgraph_labelGraph.2 hadj

/-- On a nonempty vertex type, `HasMonoConnectedCover C 2` holds iff `V` is covered by two nonempty
subsets `S₁, S₂` whose induced monochromatic graphs are connected. -/
theorem hasMonoConnectedCover_two_iff_exists_set [Nonempty V] {C : G.EdgeLabeling K} :
    HasMonoConnectedCover C 2 ↔
      ∃ (S₁ S₂ : Set V) (c₁ c₂ : K),
        S₁.Nonempty ∧ S₂.Nonempty ∧ S₁ ∪ S₂ = Set.univ ∧
          ((C.labelGraph c₁).induce S₁).Connected ∧
          ((C.labelGraph c₂).induce S₂).Connected := by
  rw [hasMonoConnectedCover_two_iff]
  constructor
  · rintro ⟨H₁, H₂, c₁, c₂, hm₁, hc₁, hm₂, hc₂, hcov⟩
    have hc₁' := hm₁.connected_induce_toSubgraph_labelGraph hc₁
    have hc₂' := hm₂.connected_induce_toSubgraph_labelGraph hc₂
    rw [Subgraph.connected_iff', coe_induce_toSubgraph_labelGraph] at hc₁' hc₂'
    exact ⟨H₁.verts, H₂.verts, c₁, c₂, hc₁.nonempty, hc₂.nonempty, hcov, hc₁', hc₂'⟩
  · rintro ⟨S₁, S₂, c₁, c₂, _, _, hcov, hc₁, hc₂⟩
    refine ⟨(toSubgraph (C.labelGraph c₁) C.labelGraph_le).induce S₁,
      (toSubgraph (C.labelGraph c₂) C.labelGraph_le).induce S₂, c₁, c₂,
      isMonoSubgraphOf_induce_toSubgraph_labelGraph C c₁ S₁, ?_,
      isMonoSubgraphOf_induce_toSubgraph_labelGraph C c₂ S₂, ?_, hcov⟩
    · rwa [Subgraph.connected_iff', coe_induce_toSubgraph_labelGraph]
    · rwa [Subgraph.connected_iff', coe_induce_toSubgraph_labelGraph]

/-- On a nonempty vertex type, `HasMonoDiamCover C t d` holds iff `V` is covered by `t` nonempty
subsets `S i` whose induced color-`c i` graphs are connected of extended diameter at most `d`. -/
theorem hasMonoDiamCover_iff_exists_induce [Nonempty V] {C : G.EdgeLabeling K} {t d : ℕ} :
    HasMonoDiamCover C t d ↔
      ∃ (S : Fin t → Set V) (c : Fin t → K),
        (∀ i, (S i).Nonempty ∧ ((C.labelGraph (c i)).induce (S i)).Connected ∧
          ((C.labelGraph (c i)).induce (S i)).ediam ≤ d) ∧
          (⋃ i, S i) = Set.univ := by
  rw [hasMonoDiamCover_iff_fin]
  constructor
  · rintro ⟨H, c, hHc, hcov⟩
    refine ⟨fun i ↦ (H i).verts, c, fun i ↦ ⟨(hHc i).2.1.nonempty, ?_, ?_⟩, hcov⟩
    · have hc := (hHc i).1.connected_induce_toSubgraph_labelGraph (hHc i).2.1
      rwa [Subgraph.connected_iff', coe_induce_toSubgraph_labelGraph] at hc
    · rw [← coe_induce_toSubgraph_labelGraph]
      exact (hHc i).1.ediam_induce_toSubgraph_labelGraph_le.trans (hHc i).2.2
  · rintro ⟨S, c, hSc, hcov⟩
    refine ⟨fun i ↦ (toSubgraph (C.labelGraph (c i)) C.labelGraph_le).induce (S i), c,
      fun i ↦ ⟨isMonoSubgraphOf_induce_toSubgraph_labelGraph C _ _, ?_, ?_⟩, hcov⟩
    · rw [Subgraph.connected_iff', coe_induce_toSubgraph_labelGraph]; exact (hSc i).2.1
    · rw [coe_induce_toSubgraph_labelGraph]; exact (hSc i).2.2

/-- On a nonempty vertex type, `HasMonoDiamCover C 2 d` holds iff `V` is covered by two nonempty
subsets `S₁, S₂` whose induced monochromatic graphs are connected of extended diameter at most
`d`. -/
theorem hasMonoDiamCover_two_iff_exists_set [Nonempty V] {C : G.EdgeLabeling K} {d : ℕ} :
    HasMonoDiamCover C 2 d ↔
      ∃ (S₁ S₂ : Set V) (c₁ c₂ : K),
        S₁.Nonempty ∧ S₂.Nonempty ∧ S₁ ∪ S₂ = Set.univ ∧
          ((C.labelGraph c₁).induce S₁).Connected ∧
          ((C.labelGraph c₁).induce S₁).ediam ≤ d ∧
          ((C.labelGraph c₂).induce S₂).Connected ∧
          ((C.labelGraph c₂).induce S₂).ediam ≤ d := by
  rw [hasMonoDiamCover_iff_exists_induce]
  constructor
  · rintro ⟨S, c, hSc, hcov⟩
    refine ⟨S 0, S 1, c 0, c 1, (hSc 0).1, (hSc 1).1, ?_,
      (hSc 0).2.1, (hSc 0).2.2, (hSc 1).2.1, (hSc 1).2.2⟩
    ext v; simpa [Fin.exists_fin_two] using Set.ext_iff.mp hcov v
  · rintro ⟨S₁, S₂, c₁, c₂, hS₁, hS₂, hcov, hc₁, hd₁, hc₂, hd₂⟩
    refine ⟨fun i ↦ if i = 0 then S₁ else S₂, fun i ↦ if i = 0 then c₁ else c₂, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [hS₁, hS₂, hc₁, hd₁, hc₂, hd₂]
    · ext v; simpa [Fin.exists_fin_two] using Set.ext_iff.mp hcov v

end InduceEquivalence

end EdgeLabeling

section ShortDiameter

variable {W : Type*} {F : SimpleGraph W}

/-- Two vertices in `F` lie at extended distance at most `2` iff they are equal, adjacent, or share
a common neighbor. -/
theorem edist_le_two_iff {u v : W} :
    F.edist u v ≤ 2 ↔ u = v ∨ F.Adj u v ∨ ∃ w : W, F.Adj u w ∧ F.Adj w v := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (h.trans_lt (ENat.natCast_lt_top 2)).ne
    have hlen : p.length ≤ 2 := Nat.cast_le.mp (hp.trans_le h)
    match p with
    | .nil => exact Or.inl rfl
    | .cons h₁ .nil => exact Or.inr (Or.inl h₁)
    | .cons (v := w) h₁ (.cons h₂ .nil) => exact Or.inr (Or.inr ⟨w, h₁, h₂⟩)
    | .cons _ (.cons _ (.cons _ _)) => simp only [Walk.length_cons] at hlen; omega
  · rintro (rfl | hadj | ⟨w, h₁, h₂⟩)
    · simp
    · exact (Walk.cons hadj .nil).edist_le.trans (Nat.cast_le.mpr (by simp))
    · exact (Walk.cons h₁ (.cons h₂ .nil)).edist_le

/-- Two vertices in `F` lie at extended distance at most `3` iff they can be joined by `0`, `1`,
`2`, or `3` edges. -/
theorem edist_le_three_iff {u v : W} :
    F.edist u v ≤ 3 ↔
      u = v ∨ F.Adj u v ∨ (∃ w : W, F.Adj u w ∧ F.Adj w v) ∨
        ∃ w₁ w₂ : W, F.Adj u w₁ ∧ F.Adj w₁ w₂ ∧ F.Adj w₂ v := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (h.trans_lt (ENat.natCast_lt_top 3)).ne
    have hlen : p.length ≤ 3 := Nat.cast_le.mp (hp.trans_le h)
    match p with
    | .nil => exact Or.inl rfl
    | .cons h₁ .nil => exact Or.inr (Or.inl h₁)
    | .cons (v := w) h₁ (.cons h₂ .nil) => exact Or.inr (Or.inr (Or.inl ⟨w, h₁, h₂⟩))
    | .cons (v := w₁) h₁ (.cons (v := w₂) h₂ (.cons h₃ .nil)) =>
      exact Or.inr (Or.inr (Or.inr ⟨w₁, w₂, h₁, h₂, h₃⟩))
    | .cons _ (.cons _ (.cons _ (.cons _ _))) => simp only [Walk.length_cons] at hlen; omega
  · rintro (rfl | hadj | ⟨w, h₁, h₂⟩ | ⟨w₁, w₂, h₁, h₂, h₃⟩)
    · simp
    · exact (Walk.cons hadj .nil).edist_le.trans (Nat.cast_le.mpr (by simp))
    · exact (Walk.cons h₁ (.cons h₂ .nil)).edist_le.trans (Nat.cast_le.mpr (by simp))
    · exact (Walk.cons h₁ (.cons h₂ (.cons h₃ .nil))).edist_le

/-- On a nonempty vertex type `W`, `F` is connected of extended diameter `0` iff
`Subsingleton W`. -/
theorem connected_and_ediam_le_zero_iff [Nonempty W] :
    F.Connected ∧ F.ediam ≤ 0 ↔ Subsingleton W := by
  refine ⟨fun ⟨_, hd⟩ ↦ ediam_eq_zero_iff_subsingleton.mp (nonpos_iff_eq_zero.mp hd), fun hsub ↦ ?_⟩
  have hd : F.ediam = 0 := ediam_eq_zero_iff_subsingleton.mpr hsub
  exact ⟨F.connected_of_ediam_ne_top (by simp [hd]), hd.le⟩

/-- On a nonempty vertex type `W`, `F` is connected of extended diameter at most `1` iff every pair
of distinct vertices is adjacent. -/
theorem connected_and_ediam_le_one_iff [Nonempty W] :
    F.Connected ∧ F.ediam ≤ 1 ↔ ∀ u v : W, u ≠ v → F.Adj u v := by
  refine ⟨fun ⟨_, hd⟩ u v huv ↦
    (edist_le_one_iff_adj_or_eq.mp (ediam_le_iff.mp hd u v)).resolve_right huv, fun hadj ↦ ?_⟩
  have hd : F.ediam ≤ 1 := ediam_le_of_edist_le fun u v ↦
    edist_le_one_iff_adj_or_eq.mpr (or_iff_not_imp_right.mpr (hadj u v))
  exact ⟨F.connected_of_ediam_ne_top (hd.trans_lt (ENat.natCast_lt_top 1)).ne, hd⟩

/-- On a nonempty vertex type `W`, `F` is connected of extended diameter at most `2` iff every pair
of vertices is equal, adjacent, or shares a common neighbor. -/
theorem connected_and_ediam_le_two_iff [Nonempty W] :
    F.Connected ∧ F.ediam ≤ 2 ↔
      ∀ u v : W, u = v ∨ F.Adj u v ∨ ∃ w : W, F.Adj u w ∧ F.Adj w v := by
  refine ⟨fun ⟨_, hd⟩ u v ↦ edist_le_two_iff.mp (ediam_le_iff.mp hd u v), fun h ↦ ?_⟩
  have hd : F.ediam ≤ 2 := ediam_le_of_edist_le fun u v ↦ edist_le_two_iff.mpr (h u v)
  exact ⟨F.connected_of_ediam_ne_top (hd.trans_lt (ENat.natCast_lt_top 2)).ne, hd⟩

/-- On a nonempty vertex type `W`, `F` is connected of extended diameter at most `3` iff every pair
of vertices is joined by a walk of length at most `3`. -/
theorem connected_and_ediam_le_three_iff [Nonempty W] :
    F.Connected ∧ F.ediam ≤ 3 ↔
      ∀ u v : W, u = v ∨ F.Adj u v ∨ (∃ w : W, F.Adj u w ∧ F.Adj w v) ∨
        ∃ w₁ w₂ : W, F.Adj u w₁ ∧ F.Adj w₁ w₂ ∧ F.Adj w₂ v := by
  refine ⟨fun ⟨_, hd⟩ u v ↦ edist_le_three_iff.mp (ediam_le_iff.mp hd u v), fun h ↦ ?_⟩
  have hd : F.ediam ≤ 3 := ediam_le_of_edist_le fun u v ↦ edist_le_three_iff.mpr (h u v)
  exact ⟨F.connected_of_ediam_ne_top (hd.trans_lt (ENat.natCast_lt_top 3)).ne, hd⟩

end ShortDiameter

/-! ### Spanning subgraph monotonicity, isomorphism invariance, and palette invariance -/

section MonotonicityAndInvariance

variable {V W K K' : Type*}

private def liftSubgraphOfLE {F G : SimpleGraph V} (h : F ≤ G) (H : F.Subgraph) : G.Subgraph where
  verts := H.verts
  Adj := H.Adj
  adj_sub hadj := h (H.adj_sub hadj)
  edge_vert := H.edge_vert
  symm := H.symm

private lemma isMonoSubgraphOf_liftSubgraphOfLE {F G : SimpleGraph V} (h : F ≤ G)
    {C : G.EdgeLabeling K} {H : F.Subgraph} {k : K}
    (hm : EdgeLabeling.IsMonoSubgraphOf (C.pullback (Hom.ofLE h)) H k) :
    EdgeLabeling.IsMonoSubgraphOf C (liftSubgraphOfLE h H) k := by
  intro u v hadj
  obtain ⟨hF, hC⟩ := (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj u v).mp (hm hadj)
  rw [_root_.SimpleGraph.EdgeLabeling.labelGraph_adj]
  have heq : (Hom.ofLE h).mapEdgeSet ⟨s(u, v), hF⟩ = ⟨s(u, v), h hF⟩ := Subtype.ext (by simp)
  exact ⟨h hF, heq ▸ hC⟩

/-- Adding edges to a spanning subgraph preserves `HasMonoConnectedCover` upon restricting `C`. -/
theorem EdgeLabeling.HasMonoConnectedCover.of_le {F G : SimpleGraph V} (h : F ≤ G)
    {C : G.EdgeLabeling K} {t : ℕ}
    (hc : EdgeLabeling.HasMonoConnectedCover (C.pullback (Hom.ofLE h)) t) :
    EdgeLabeling.HasMonoConnectedCover C t := by
  rcases hc with ⟨m, hm, H, c, hHc, hcov⟩
  exact ⟨m, hm, fun i ↦ liftSubgraphOfLE h (H i), c,
    fun i ↦ ⟨isMonoSubgraphOf_liftSubgraphOfLE h (hHc i).1, ⟨(hHc i).2.coe⟩⟩, hcov⟩

/-- Adding edges to a spanning subgraph preserves `HasMonoDiamCover` upon restricting `C`. -/
theorem EdgeLabeling.HasMonoDiamCover.of_le {F G : SimpleGraph V} (h : F ≤ G)
    {C : G.EdgeLabeling K} {t d : ℕ}
    (hc : EdgeLabeling.HasMonoDiamCover (C.pullback (Hom.ofLE h)) t d) :
    EdgeLabeling.HasMonoDiamCover C t d := by
  rcases hc with ⟨m, hm, H, c, hHc, hcov⟩
  exact ⟨m, hm, fun i ↦ liftSubgraphOfLE h (H i), c,
    fun i ↦ ⟨isMonoSubgraphOf_liftSubgraphOfLE h (hHc i).1, ⟨(hHc i).2.1.coe⟩, (hHc i).2.2⟩, hcov⟩

/-- Spanning subgraph monotonicity: if `F ≤ G`, then `treeCoverNumber G r ≤ treeCoverNumber F r`. -/
theorem treeCoverNumber_anti {F G : SimpleGraph V} (h : F ≤ G) (r : ℕ) :
    treeCoverNumber G r ≤ treeCoverNumber F r :=
  le_iInf₂ fun _ ht ↦ treeCoverNumber_le_natCast_iff.mpr fun C ↦
    EdgeLabeling.HasMonoConnectedCover.of_le h (ht (C.pullback (Hom.ofLE h)))

/-- Spanning subgraph monotonicity: if `F ≤ G`, then
`diameterCoverNumber G r t ≤ diameterCoverNumber F r t`. -/
theorem diameterCoverNumber_anti {F G : SimpleGraph V} (h : F ≤ G) (r t : ℕ) :
    diameterCoverNumber G r t ≤ diameterCoverNumber F r t :=
  le_iInf₂ fun _ hd ↦ diameterCoverNumber_le_natCast_iff.mpr fun C ↦
    EdgeLabeling.HasMonoDiamCover.of_le h (hd (C.pullback (Hom.ofLE h)))

/-- Post-composing an edge labeling with `f : K → K'` preserves `IsMonoSubgraphOf`. -/
theorem EdgeLabeling.IsMonoSubgraphOf.compRight {G : SimpleGraph V} {C : G.EdgeLabeling K}
    {H : G.Subgraph} {k : K} (h : EdgeLabeling.IsMonoSubgraphOf C H k) (f : K → K') :
    EdgeLabeling.IsMonoSubgraphOf (C.compRight f) H (f k) := by
  intro u v hadj
  obtain ⟨hG, hC⟩ := (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj u v).mp (h hadj)
  exact (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj u v).mpr ⟨hG, by simp [hC]⟩

/-- Post-composing an edge labeling with `f : K → K'` preserves `HasMonoConnectedCover`. -/
theorem EdgeLabeling.HasMonoConnectedCover.compRight {G : SimpleGraph V} {C : G.EdgeLabeling K}
    {t : ℕ} (h : EdgeLabeling.HasMonoConnectedCover C t) (f : K → K') :
    EdgeLabeling.HasMonoConnectedCover (C.compRight f) t := by
  rcases h with ⟨m, hm, H, c, hHc, hcov⟩
  exact ⟨m, hm, H, f ∘ c, fun i ↦ ⟨(hHc i).1.compRight f, (hHc i).2⟩, hcov⟩

/-- Post-composing an edge labeling with `f : K → K'` preserves `HasMonoDiamCover`. -/
theorem EdgeLabeling.HasMonoDiamCover.compRight {G : SimpleGraph V} {C : G.EdgeLabeling K}
    {t d : ℕ} (h : EdgeLabeling.HasMonoDiamCover C t d) (f : K → K') :
    EdgeLabeling.HasMonoDiamCover (C.compRight f) t d := by
  rcases h with ⟨m, hm, H, c, hHc, hcov⟩
  exact ⟨m, hm, H, f ∘ c, fun i ↦ ⟨(hHc i).1.compRight f, (hHc i).2.1, (hHc i).2.2⟩, hcov⟩

/-- Relabeling the color palette via `e : K ≃ K'` preserves `HasMonoConnectedCover`. -/
theorem EdgeLabeling.hasMonoConnectedCover_compRight_equiv {G : SimpleGraph V}
    {C : G.EdgeLabeling K} (e : K ≃ K') {t : ℕ} :
    EdgeLabeling.HasMonoConnectedCover (C.compRight e) t ↔
      EdgeLabeling.HasMonoConnectedCover C t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.compRight e⟩
  have heq : (C.compRight e).compRight e.symm = C := by ext; simp
  exact heq ▸ h.compRight e.symm

/-- Relabeling the color palette via `e : K ≃ K'` preserves `HasMonoDiamCover`. -/
theorem EdgeLabeling.hasMonoDiamCover_compRight_equiv {G : SimpleGraph V}
    {C : G.EdgeLabeling K} (e : K ≃ K') {t d : ℕ} :
    EdgeLabeling.HasMonoDiamCover (C.compRight e) t d ↔
      EdgeLabeling.HasMonoDiamCover C t d := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.compRight e⟩
  have heq : (C.compRight e).compRight e.symm = C := by ext; simp
  exact heq ▸ h.compRight e.symm

private def comapIsoCoe {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (H : G.Subgraph) :
    (H.comap e.symm.toHom).coe ≃g H.coe where
  toFun x := ⟨e.symm x.1, x.2⟩
  invFun y := ⟨e y.1, by simp [y.2]⟩
  left_inv x := Subtype.ext (e.apply_symm_apply x.1)
  right_inv y := Subtype.ext (e.symm_apply_apply y.1)
  map_rel_iff' := by
    rintro ⟨x₁, _⟩ ⟨x₂, _⟩
    exact ⟨fun h ↦ ⟨e.symm.map_rel_iff.mp (H.adj_sub h), h⟩, fun h ↦ h.2⟩

private lemma isMonoSubgraphOf_comap_symm {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {C' : G'.EdgeLabeling K} {H : G.Subgraph} {k : K}
    (hm : EdgeLabeling.IsMonoSubgraphOf (C'.pullback e.toHom) H k) :
    EdgeLabeling.IsMonoSubgraphOf C' (H.comap e.symm.toHom) k := by
  intro w₁ w₂ hadj
  obtain ⟨hG, hC⟩ := (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mp (hm hadj.2)
  rw [_root_.SimpleGraph.EdgeLabeling.labelGraph_adj]
  have heq : e.toHom.mapEdgeSet ⟨s(e.symm.toHom w₁, e.symm.toHom w₂), hG⟩ =
      ⟨s(w₁, w₂), hadj.1⟩ := Subtype.ext (by simp)
  exact ⟨hadj.1, heq ▸ hC⟩

private lemma connected_comap_symm {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {H : G.Subgraph} (hc : H.Connected) : (H.comap e.symm.toHom).Connected :=
  ⟨hc.coe.map (comapIsoCoe e H).symm.toHom (comapIsoCoe e H).symm.surjective⟩

private lemma ediam_comap_symm {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (H : G.Subgraph) : (H.comap e.symm.toHom).coe.ediam = H.coe.ediam := by
  let iso := comapIsoCoe e H
  refine le_antisymm (ediam_le_of_edist_le fun u v ↦ iso.edist_eq u v ▸ edist_le_ediam)
    (ediam_le_of_edist_le fun u v ↦ iso.symm.edist_eq u v ▸ edist_le_ediam)

private lemma treeCoverNumber_le_of_iso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (r : ℕ) : treeCoverNumber G' r ≤ treeCoverNumber G r := by
  refine le_iInf₂ fun t ht ↦ treeCoverNumber_le_natCast_iff.mpr fun C' ↦ ?_
  obtain ⟨m, hm, H, c, hHc, hcov⟩ := ht (C'.pullback e.toHom)
  refine ⟨m, hm, fun i ↦ (H i).comap e.symm.toHom, c,
    fun i ↦ ⟨isMonoSubgraphOf_comap_symm e (hHc i).1, connected_comap_symm e (hHc i).2⟩, ?_⟩
  refine Set.eq_univ_of_forall fun w ↦ ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (e.symm w))
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

private lemma diameterCoverNumber_le_of_iso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (r t : ℕ) : diameterCoverNumber G' r t ≤ diameterCoverNumber G r t := by
  refine le_iInf₂ fun d hd ↦ diameterCoverNumber_le_natCast_iff.mpr fun C' ↦ ?_
  obtain ⟨m, hm, H, c, hHc, hcov⟩ := hd (C'.pullback e.toHom)
  refine ⟨m, hm, fun i ↦ (H i).comap e.symm.toHom, c, fun i ↦
    ⟨isMonoSubgraphOf_comap_symm e (hHc i).1, connected_comap_symm e (hHc i).2.1,
      (ediam_comap_symm e (H i)).trans_le (hHc i).2.2⟩, ?_⟩
  refine Set.eq_univ_of_forall fun w ↦ ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (e.symm w))
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

/-- Isomorphic simple graphs have equal `treeCoverNumber`. -/
theorem Iso.treeCoverNumber_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (r : ℕ) :
    treeCoverNumber G r = treeCoverNumber G' r :=
  le_antisymm (treeCoverNumber_le_of_iso e.symm r) (treeCoverNumber_le_of_iso e r)

/-- Isomorphic simple graphs have equal `diameterCoverNumber`. -/
theorem Iso.diameterCoverNumber_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (r t : ℕ) : diameterCoverNumber G r t = diameterCoverNumber G' r t :=
  le_antisymm (diameterCoverNumber_le_of_iso e.symm r t) (diameterCoverNumber_le_of_iso e r t)

end MonotonicityAndInvariance

/-! ### Monochromatic stars, double stars, and universal vertices -/

namespace EdgeLabeling

open _root_.SimpleGraph.EdgeLabeling

section Stars

variable {V K : Type*} {G : SimpleGraph V}

/-- The monochromatic star subgraph of color `k` centered at `v`, consisting of `v` together with
its color-`k` neighbors and all color-`k` edges incident to `v`. -/
@[expose]
def monoStarSubgraph (C : G.EdgeLabeling K) (k : K) (v : V) : G.Subgraph where
  verts := {v} ∪ (C.labelGraph k).neighborSet v
  Adj x y := (x = v ∨ y = v) ∧ (C.labelGraph k).Adj x y
  adj_sub h := C.labelGraph_le h.2
  edge_vert := by rintro x y ⟨rfl | rfl, hadj⟩; exacts [Or.inl rfl, Or.inr hadj.symm]
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩

lemma monoStarSubgraph_def (C : G.EdgeLabeling K) (k : K) (v : V) :
    monoStarSubgraph C k v =
      { verts := {v} ∪ (C.labelGraph k).neighborSet v
        Adj := fun x y ↦ (x = v ∨ y = v) ∧ (C.labelGraph k).Adj x y
        adj_sub := fun h ↦ C.labelGraph_le h.2
        edge_vert := by rintro x y ⟨rfl | rfl, hadj⟩; exacts [Or.inl rfl, Or.inr hadj.symm]
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩ } := rfl

@[simp, grind =]
lemma monoStarSubgraph_verts (C : G.EdgeLabeling K) (k : K) (v : V) :
    (monoStarSubgraph C k v).verts = {v} ∪ (C.labelGraph k).neighborSet v := rfl

@[simp, grind =]
lemma monoStarSubgraph_adj {C : G.EdgeLabeling K} {k : K} {v x y : V} :
    (monoStarSubgraph C k v).Adj x y ↔ (x = v ∨ y = v) ∧ (C.labelGraph k).Adj x y := Iff.rfl

/-- `monoStarSubgraph C k v` is monochromatic of color `k`. -/
theorem isMonoSubgraphOf_monoStarSubgraph (C : G.EdgeLabeling K) (k : K) (v : V) :
    IsMonoSubgraphOf C (monoStarSubgraph C k v) k := fun _ _ h ↦ h.2

private lemma connected_and_ediam_monoStarSubgraph (C : G.EdgeLabeling K) (k : K) (v : V) :
    (monoStarSubgraph C k v).coe.Connected ∧ (monoStarSubgraph C k v).coe.ediam ≤ 2 := by
  let v₀ : (monoStarSubgraph C k v).verts := ⟨v, Or.inl rfl⟩
  have : Nonempty (monoStarSubgraph C k v).verts := ⟨v₀⟩
  rw [connected_and_ediam_le_two_iff]
  rintro ⟨x, rfl | hx⟩ ⟨y, rfl | hy⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨Or.inl rfl, hy⟩)
  · exact Or.inr (Or.inl ⟨Or.inr rfl, hx.symm⟩)
  · exact Or.inr (Or.inr ⟨v₀, ⟨Or.inr rfl, hx.symm⟩, ⟨Or.inl rfl, hy⟩⟩)

/-- Every monochromatic star subgraph is connected. -/
theorem connected_monoStarSubgraph (C : G.EdgeLabeling K) (k : K) (v : V) :
    (monoStarSubgraph C k v).Connected := ⟨(connected_and_ediam_monoStarSubgraph C k v).1⟩

/-- Every monochromatic star subgraph has extended diameter at most `2`. -/
theorem ediam_monoStarSubgraph_le_two (C : G.EdgeLabeling K) (k : K) (v : V) :
    (monoStarSubgraph C k v).coe.ediam ≤ 2 := (connected_and_ediam_monoStarSubgraph C k v).2

/-- The monochromatic double-star subgraph of color `k` on a color-`k` spine edge `huv`, formed as
the union of `huv` with the color-`k` stars centered at `u` and `v`. -/
@[expose]
def monoDoubleStarSubgraph (C : G.EdgeLabeling K) (k : K) {u v : V}
    (huv : (C.labelGraph k).Adj u v) : G.Subgraph :=
  G.subgraphOfAdj (C.labelGraph_le huv) ⊔ monoStarSubgraph C k u ⊔ monoStarSubgraph C k v

lemma monoDoubleStarSubgraph_def (C : G.EdgeLabeling K) (k : K) {u v : V}
    (huv : (C.labelGraph k).Adj u v) :
    monoDoubleStarSubgraph C k huv =
      G.subgraphOfAdj (C.labelGraph_le huv) ⊔ monoStarSubgraph C k u ⊔ monoStarSubgraph C k v := rfl

@[simp, grind =]
lemma monoDoubleStarSubgraph_verts (C : G.EdgeLabeling K) (k : K) {u v : V}
    (huv : (C.labelGraph k).Adj u v) :
    (monoDoubleStarSubgraph C k huv).verts =
      {u, v} ∪ (C.labelGraph k).neighborSet u ∪ (C.labelGraph k).neighborSet v := by
  ext x
  simp only [monoDoubleStarSubgraph, Subgraph.verts_sup, subgraphOfAdj_verts,
    monoStarSubgraph_verts, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

@[simp, grind =]
lemma monoDoubleStarSubgraph_adj {C : G.EdgeLabeling K} {k : K} {u v : V}
    (huv : (C.labelGraph k).Adj u v) {x y : V} :
    (monoDoubleStarSubgraph C k huv).Adj x y ↔
      (x = u ∨ x = v ∨ y = u ∨ y = v) ∧ (C.labelGraph k).Adj x y := by
  simp only [monoDoubleStarSubgraph, Subgraph.sup_adj, subgraphOfAdj_adj, monoStarSubgraph_adj]
  constructor
  · rintro ((hxy | ⟨hx, hadj⟩) | ⟨hx, hadj⟩)
    · rw [Sym2.eq, Sym2.rel_iff'] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl rfl, huv⟩
      · exact ⟨Or.inr (Or.inl rfl), huv.symm⟩
    · rcases hx with rfl | rfl
      · exact ⟨Or.inl rfl, hadj⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hadj⟩
    · rcases hx with rfl | rfl
      · exact ⟨Or.inr (Or.inl rfl), hadj⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hadj⟩
  · rintro ⟨rfl | rfl | rfl | rfl, hadj⟩
    · exact Or.inl (Or.inr ⟨Or.inl rfl, hadj⟩)
    · exact Or.inr ⟨Or.inl rfl, hadj⟩
    · exact Or.inl (Or.inr ⟨Or.inr rfl, hadj⟩)
    · exact Or.inr ⟨Or.inr rfl, hadj⟩

/-- `monoDoubleStarSubgraph C k huv` is monochromatic of color `k`. -/
theorem isMonoSubgraphOf_monoDoubleStarSubgraph (C : G.EdgeLabeling K) (k : K) {u v : V}
    (huv : (C.labelGraph k).Adj u v) :
    IsMonoSubgraphOf C (monoDoubleStarSubgraph C k huv) k :=
  fun _ _ hadj ↦ ((monoDoubleStarSubgraph_adj huv).mp hadj).2

private lemma connected_and_ediam_monoDoubleStarSubgraph (C : G.EdgeLabeling K) (k : K) {u v : V}
    (huv : (C.labelGraph k).Adj u v) :
    (monoDoubleStarSubgraph C k huv).coe.Connected ∧
      (monoDoubleStarSubgraph C k huv).coe.ediam ≤ 3 := by
  have hu : u ∈ (monoDoubleStarSubgraph C k huv).verts := by simp
  have hv : v ∈ (monoDoubleStarSubgraph C k huv).verts := by simp
  let u₀ : (monoDoubleStarSubgraph C k huv).verts := ⟨u, hu⟩
  let v₀ : (monoDoubleStarSubgraph C k huv).verts := ⟨v, hv⟩
  have : Nonempty (monoDoubleStarSubgraph C k huv).verts := ⟨u₀⟩
  have huvD : (monoDoubleStarSubgraph C k huv).coe.Adj u₀ v₀ :=
    (monoDoubleStarSubgraph_adj huv).mpr ⟨Or.inl rfl, huv⟩
  have hadj_or : ∀ z : (monoDoubleStarSubgraph C k huv).verts,
      (monoDoubleStarSubgraph C k huv).coe.Adj u₀ z ∨
        (monoDoubleStarSubgraph C k huv).coe.Adj v₀ z := by
    rintro ⟨z, hz⟩
    simp only [monoDoubleStarSubgraph_verts, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with ((rfl | rfl) | hzu) | hzv
    · exact Or.inr huvD.symm
    · exact Or.inl huvD
    · exact Or.inl ((monoDoubleStarSubgraph_adj huv).mpr ⟨Or.inl rfl, hzu⟩)
    · exact Or.inr ((monoDoubleStarSubgraph_adj huv).mpr ⟨Or.inr (Or.inl rfl), hzv⟩)
  rw [connected_and_ediam_le_three_iff]
  intro x y
  rcases hadj_or x with hux | hvx <;> rcases hadj_or y with huy | hvy
  · exact Or.inr (Or.inr (Or.inl ⟨u₀, hux.symm, huy⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u₀, v₀, hux.symm, huvD, hvy⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨v₀, u₀, hvx.symm, huvD.symm, huy⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨v₀, hvx.symm, hvy⟩))

/-- Every monochromatic double-star subgraph is connected. -/
theorem connected_monoDoubleStarSubgraph (C : G.EdgeLabeling K) (k : K) {u v : V}
    (huv : (C.labelGraph k).Adj u v) : (monoDoubleStarSubgraph C k huv).Connected :=
  ⟨(connected_and_ediam_monoDoubleStarSubgraph C k huv).1⟩

/-- Every monochromatic double-star subgraph has extended diameter at most `3`. -/
theorem ediam_monoDoubleStarSubgraph_le_three (C : G.EdgeLabeling K) (k : K) {u v : V}
    (huv : (C.labelGraph k).Adj u v) : (monoDoubleStarSubgraph C k huv).coe.ediam ≤ 3 :=
  (connected_and_ediam_monoDoubleStarSubgraph C k huv).2

end Stars

end EdgeLabeling

section UniversalVertex

variable {V : Type*} {G : SimpleGraph V}

/-- If `G` contains a universal vertex `v` adjacent to every other vertex, then
`diameterCoverNumber G 2 2 ≤ 2`. -/
theorem diameterCoverNumber_le_two_of_exists_forall_adj
    (h : ∃ v : V, ∀ w : V, w ≠ v → G.Adj v w) :
    diameterCoverNumber G 2 2 ≤ 2 := by
  obtain ⟨v, hv⟩ := h
  have : Nonempty V := ⟨v⟩
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, diameterCoverNumber_le_natCast_iff]
  intro C
  rw [EdgeLabeling.hasMonoDiamCover_two_iff]
  refine ⟨EdgeLabeling.monoStarSubgraph C 0 v, EdgeLabeling.monoStarSubgraph C 1 v, 0, 1,
    EdgeLabeling.isMonoSubgraphOf_monoStarSubgraph C 0 v,
    EdgeLabeling.connected_monoStarSubgraph C 0 v,
    EdgeLabeling.ediam_monoStarSubgraph_le_two C 0 v,
    EdgeLabeling.isMonoSubgraphOf_monoStarSubgraph C 1 v,
    EdgeLabeling.connected_monoStarSubgraph C 1 v,
    EdgeLabeling.ediam_monoStarSubgraph_le_two C 1 v, Set.eq_univ_of_forall fun w ↦ ?_⟩
  classical
  by_cases hw : w = v
  · subst hw; simp
  · have hvw : G.Adj v w := hv w hw
    rcases Fin.exists_fin_two.mp ⟨C ⟨s(v, w), hvw⟩, rfl⟩ with h0 | h1
    · exact Or.inl (Or.inr ((_root_.SimpleGraph.EdgeLabeling.labelGraph_adj v w).mpr ⟨hvw, h0⟩))
    · exact Or.inr (Or.inr ((_root_.SimpleGraph.EdgeLabeling.labelGraph_adj v w).mpr ⟨hvw, h1⟩))

/-- Any complete multipartite graph `completeMultipartiteGraphFin p` with a singleton part satisfies
`diameterCoverNumber (completeMultipartiteGraphFin p) 2 2 ≤ 2`. -/
theorem diameterCoverNumber_completeMultipartiteGraphFin_le_two_of_exists_eq_one
    {k : ℕ} {p : Fin k → ℕ} (hp : ∃ i, p i = 1) :
    diameterCoverNumber (completeMultipartiteGraphFin p) 2 2 ≤ 2 := by
  obtain ⟨i, hi⟩ := hp
  refine diameterCoverNumber_le_two_of_exists_forall_adj ⟨⟨i, ⟨0, by omega⟩⟩, fun w hw ↦ ?_⟩
  rw [completeMultipartiteGraphFin_adj]
  intro heq
  rcases w with ⟨j, ⟨x, hx⟩⟩
  dsimp only at heq
  subst heq
  exact hw (congrArg (Sigma.mk i) (Fin.ext (by omega)))

end UniversalVertex

/-! ### Vertex-cloning / retraction monotonicity -/

section Retraction

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma edist_map_le_walk_length {K : Type*} {C : H.EdgeLabeling K} {H' : G.Subgraph} {k : K}
    (f : V → W) (hstep : ∀ ⦃u v : V⦄, H'.Adj u v → f u ≠ f v → (C.labelGraph k).Adj (f u) (f v))
    {x y : H'.verts} (p : H'.coe.Walk x y) :
    ((toSubgraph (C.labelGraph k) C.labelGraph_le).induce (f '' H'.verts)).coe.edist
      ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩ ⟨f y.1, ⟨y.1, y.2, rfl⟩⟩ ≤ p.length := by
  induction p with
  | nil => exact edist_self.le
  | @cons u z w huz q ih =>
    let L := ((toSubgraph (C.labelGraph k) C.labelGraph_le).induce (f '' H'.verts)).coe
    have h1 : L.edist ⟨f u.1, ⟨u.1, u.2, rfl⟩⟩ ⟨f z.1, ⟨z.1, z.2, rfl⟩⟩ ≤ 1 := by
      classical
      by_cases hfz : f u.1 = f z.1
      · have heq :
            (⟨f u.1, ⟨u.1, u.2, rfl⟩⟩ :
              ((toSubgraph (C.labelGraph k) C.labelGraph_le).induce (f '' H'.verts)).verts) =
              ⟨f z.1, ⟨z.1, z.2, rfl⟩⟩ := Subtype.ext hfz
        rw [heq]; simp
      · have hadj : L.Adj ⟨f u.1, ⟨u.1, u.2, rfl⟩⟩ ⟨f z.1, ⟨z.1, z.2, rfl⟩⟩ :=
          ⟨⟨u.1, u.2, rfl⟩, ⟨z.1, z.2, rfl⟩, hstep huz hfz⟩
        exact (Walk.cons hadj .nil).edist_le
    exact L.edist_triangle.trans ((add_le_add h1 ih).trans_eq (by simp [add_comm]))

private lemma hasMonoDiamCover_of_cloned_labeling {K : Type*} {C : H.EdgeLabeling K}
    {C' : G.EdgeLabeling K} (f : V → W) (hsurj : Function.Surjective f)
    (hcl : ∀ ⦃u v : V⦄ (hadj : G.Adj u v), f u ≠ f v →
      ∃ hH : H.Adj (f u) (f v), C'.get u v hadj = C.get (f u) (f v) hH)
    {t d : ℕ} (hc : EdgeLabeling.HasMonoDiamCover C' t d) :
    EdgeLabeling.HasMonoDiamCover C t d := by
  rcases hc with ⟨m, hm, H', c, hHc, hcov⟩
  let L : Fin m → H.Subgraph := fun i ↦
    (toSubgraph (C.labelGraph (c i)) C.labelGraph_le).induce (f '' (H' i).verts)
  refine ⟨m, hm, L, c, fun i ↦ ?_, Set.eq_univ_of_forall fun w ↦ ?_⟩
  · have : Nonempty (L i).verts := ((hHc i).2.1.nonempty.image f).to_subtype
    have hstep : ∀ ⦃u v : V⦄, (H' i).Adj u v → f u ≠ f v →
        (C.labelGraph (c i)).Adj (f u) (f v) := by
      intro u v huv hfuv
      obtain ⟨hH, hget⟩ := hcl ((H' i).adj_sub huv) hfuv
      obtain ⟨_, hC'⟩ := (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj u v).mp ((hHc i).1 huv)
      exact (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hH, hget.symm.trans hC'⟩
    have hdiam : (L i).coe.ediam ≤ d := by
      refine ediam_le_of_edist_le ?_
      rintro ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩
      have hd_uv : (H' i).coe.edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ d := edist_le_ediam.trans (hHc i).2.2
      obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (hd_uv.trans_lt (ENat.natCast_lt_top d)).ne
      exact (edist_map_le_walk_length f hstep p).trans (hp.trans_le hd_uv)
    exact ⟨EdgeLabeling.isMonoSubgraphOf_induce_toSubgraph_labelGraph C (c i) _,
      ⟨(L i).coe.connected_of_ediam_ne_top (hdiam.trans_lt (ENat.natCast_lt_top d)).ne⟩, hdiam⟩
  · obtain ⟨v, rfl⟩ := hsurj w
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ v)
    exact Set.mem_iUnion.mpr ⟨i, v, hi, rfl⟩

/-- If `f : G →g H` is vertex-surjective, then
`diameterCoverNumber H r t ≤ diameterCoverNumber G r t`. -/
theorem diameterCoverNumber_le_of_surjective_hom (f : G →g H) (hsurj : Function.Surjective f)
    (r t : ℕ) : diameterCoverNumber H r t ≤ diameterCoverNumber G r t := by
  refine le_iInf₂ fun d hd ↦ diameterCoverNumber_le_natCast_iff.mpr fun C ↦ ?_
  refine hasMonoDiamCover_of_cloned_labeling (C' := C.pullback f) f hsurj
    (fun u v hadj _ ↦ ⟨f.map_adj hadj, ?_⟩) (hd (C.pullback f))
  change C (f.mapEdgeSet ⟨s(u, v), hadj⟩) = C ⟨s(f u, f v), f.map_adj hadj⟩
  congr 1

/-- Vertex-cloning / retraction monotonicity: if `g : W → V` is a section of `f : V → W` and every
edge of `G` with distinct `f`-images maps to an edge of `H`, then
`diameterCoverNumber H r t ≤ diameterCoverNumber G r t` for every `1 ≤ r`. -/
theorem diameterCoverNumber_le_of_retraction (f : V → W) (g : W → V)
    (hfg : Function.LeftInverse f g)
    (hf : ∀ v₁ v₂ : V, G.Adj v₁ v₂ → f v₁ ≠ f v₂ → H.Adj (f v₁) (f v₂))
    {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    diameterCoverNumber H r t ≤ diameterCoverNumber G r t := by
  classical
  refine le_iInf₂ fun d hd ↦ diameterCoverNumber_le_natCast_iff.mpr fun C ↦ ?_
  let C' : G.EdgeLabeling (Fin r) :=
    _root_.SimpleGraph.EdgeLabeling.mk
      (fun u v hadj ↦ if hne : f u ≠ f v then C.get (f u) (f v) (hf u v hadj hne) else ⟨0, hr⟩)
      (fun u v hadj ↦ by
        split_ifs with h1 h2 h3
        · exact _root_.SimpleGraph.EdgeLabeling.get_comm (f u) (f v) _
        · exact absurd h1.symm h2
        · exact absurd h3.symm h1
        · rfl)
  refine hasMonoDiamCover_of_cloned_labeling (C' := C') f hfg.surjective
    (fun u v hadj hne ↦ ⟨hf u v hadj hne, ?_⟩) (hd C')
  change (if hne' : f u ≠ f v then C.get (f u) (f v) (hf u v hadj hne') else ⟨0, hr⟩) = _
  split_ifs
  rfl

/-- Enlarging the part sizes of a complete multipartite graph with nonempty parts can only increase
its `diameterCoverNumber`. -/
theorem diameterCoverNumber_completeMultipartiteGraphFin_mono {k : ℕ} {a b : Fin k → ℕ}
    (ha : ∀ i, 1 ≤ a i) (hab : ∀ i, a i ≤ b i) (r t : ℕ) :
    diameterCoverNumber (completeMultipartiteGraphFin a) r t ≤
      diameterCoverNumber (completeMultipartiteGraphFin b) r t := by
  let fHom : completeMultipartiteGraphFin b →g completeMultipartiteGraphFin a :=
    { toFun := fun ⟨i, j⟩ ↦ ⟨i, ⟨min j.1 (a i - 1), by have := ha i; omega⟩⟩
      map_rel' := fun huv ↦ by
        rw [completeMultipartiteGraphFin_adj] at huv
        exact completeMultipartiteGraphFin_adj.mpr huv }
  refine diameterCoverNumber_le_of_surjective_hom fHom (fun ⟨i, j⟩ ↦ ?_) r t
  refine ⟨⟨i, ⟨j.1, by have := hab i; omega⟩⟩, ?_⟩
  change Sigma.mk (β := fun i ↦ Fin (a i)) i ⟨min j.1 (a i - 1), _⟩ =
    Sigma.mk (β := fun i ↦ Fin (a i)) i j
  congr 1
  exact Fin.ext (Nat.min_eq_left (by have := j.2; omega))

/-- Enlarging a nonempty finite complete graph `K_m` to `K_n` (`1 ≤ m ≤ n`) can only increase its
`diameterCoverNumber` for any nonempty color palette (`1 ≤ r`). -/
theorem diameterCoverNumber_top_fin_mono {m n r : ℕ} (hmn : 1 ≤ m) (hle : m ≤ n) (hr : 1 ≤ r)
    (t : ℕ) :
    diameterCoverNumber (⊤ : SimpleGraph (Fin m)) r t ≤
      diameterCoverNumber (⊤ : SimpleGraph (Fin n)) r t := by
  refine diameterCoverNumber_le_of_retraction
    (fun v : Fin n ↦ ⟨min v.1 (m - 1), by omega⟩)
    (fun w : Fin m ↦ ⟨w.1, w.2.trans_le hle⟩)
    (fun w ↦ ?_) (fun _ _ _ hne ↦ hne) hr t
  ext
  dsimp only
  exact Nat.min_eq_left (by have := w.2; omega)

/-- Sharpness witness for `1 ≤ r` in `diameterCoverNumber_top_fin_mono`: at `r = 0`, `m = 1`,
`n = 2`, `t = 1`, `K_1` has `diameterCoverNumber 0 1 = ⊤` while `K_2` has `0`. -/
theorem not_diameterCoverNumber_top_fin_mono_zero :
    ¬ (diameterCoverNumber (⊤ : SimpleGraph (Fin 1)) 0 1 ≤
        diameterCoverNumber (⊤ : SimpleGraph (Fin 2)) 0 1) := by
  have h2 : diameterCoverNumber (⊤ : SimpleGraph (Fin 2)) 0 1 = 0 :=
    diameterCoverNumber_eq_zero_iff.mpr fun C ↦ (C ⟨s(0, 1), by decide⟩).elim0
  rw [h2, nonpos_iff_eq_zero, diameterCoverNumber_eq_zero_iff]
  intro hall
  let C₀ : (⊤ : SimpleGraph (Fin 1)).EdgeLabeling (Fin 0) := fun ⟨e, he⟩ ↦
    False.elim (by induction e using Sym2.ind with | _ a b => exact he (Subsingleton.elim a b))
  obtain ⟨_, _, H, c, _, hcov⟩ := hall C₀
  obtain ⟨i, _⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (0 : Fin 1))
  exact (c i).elim0

end Retraction

/-! ### Two-colored complete graphs and multipartite tree covers -/

section CliquesAndMultipartite

/-- In every `2`-edge-labeling of a nonempty complete graph, one color class contains a spanning
connected subgraph of extended diameter at most `3`. -/
theorem diameterCoverNumber_top_two_one_le_three {V : Type*} [Nonempty V] :
    diameterCoverNumber (⊤ : SimpleGraph V) 2 1 ≤ 3 := by
  classical
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, diameterCoverNumber_le_natCast_iff]
  intro C
  rw [EdgeLabeling.hasMonoDiamCover_one_iff]
  let R := C.labelGraph 0
  let B := C.labelGraph 1
  have hRB : ∀ ⦃x y : V⦄, x ≠ y → R.Adj x y ∨ B.Adj x y := fun x y hxy ↦ by
    rcases Fin.exists_fin_two.mp ⟨C ⟨s(x, y), hxy⟩, rfl⟩ with h0 | h1
    · exact Or.inl ((_root_.SimpleGraph.EdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, h0⟩)
    · exact Or.inr ((_root_.SimpleGraph.EdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, h1⟩)
  by_cases hR : R.Connected ∧ R.ediam ≤ 2
  · let H := toSubgraph R C.labelGraph_le
    let iso : R ≃g H.coe :=
      H.spanningCoeEquivCoeOfSpanning (toSubgraph.isSpanning R C.labelGraph_le)
    refine ⟨H, 0, fun _ _ h ↦ h, ⟨hR.1.map iso.toHom iso.surjective⟩, ?_, rfl⟩
    refine ediam_le_of_edist_le fun u v ↦ ?_
    rw [← iso.symm.edist_eq u v]
    exact edist_le_ediam.trans (hR.2.trans (show (2 : ℕ∞) ≤ 3 by decide))
  · rw [connected_and_ediam_le_two_iff] at hR
    push Not at hR
    obtain ⟨u, v, huv_ne, huv_nR, hno_common⟩ := hR
    have huv_B : B.Adj u v := (hRB huv_ne).resolve_left huv_nR
    refine ⟨EdgeLabeling.monoDoubleStarSubgraph C 1 huv_B, 1,
      EdgeLabeling.isMonoSubgraphOf_monoDoubleStarSubgraph C 1 huv_B,
      EdgeLabeling.connected_monoDoubleStarSubgraph C 1 huv_B,
      EdgeLabeling.ediam_monoDoubleStarSubgraph_le_three C 1 huv_B,
      Set.eq_univ_of_forall fun x ↦ ?_⟩
    rw [EdgeLabeling.monoDoubleStarSubgraph_verts]
    by_cases hxu : x = u
    · subst hxu; simp
    by_cases hxv : x = v
    · subst hxv; simp
    by_cases hux : R.Adj u x
    · exact Or.inr ((hRB hxv).resolve_left (hno_common x hux)).symm
    · exact Or.inl (Or.inr ((hRB (Ne.symm hxu)).resolve_left hux))

private lemma connected_induce_bipartite_sets {A B : Type*} {F : SimpleGraph (A ⊕ B)}
    {U : Set A} {W : Set B} (hU : U.Nonempty) (hW : W.Nonempty)
    (hadj : ∀ a ∈ U, ∀ b ∈ W, F.Adj (.inl a) (.inr b)) :
    (F.induce (Sum.inl '' U ∪ Sum.inr '' W)).Connected := by
  obtain ⟨a₀, ha₀⟩ := hU
  obtain ⟨b₀, hb₀⟩ := hW
  let S : Set (A ⊕ B) := Sum.inl '' U ∪ Sum.inr '' W
  let v₀ : S := ⟨.inl a₀, Or.inl ⟨a₀, ha₀, rfl⟩⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨v₀, ?_⟩
  rintro ⟨x, ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩⟩
  · have h1 : (F.induce S).Adj v₀ ⟨.inr b₀, Or.inr ⟨b₀, hb₀, rfl⟩⟩ := hadj a₀ ha₀ b₀ hb₀
    have h2 : (F.induce S).Adj ⟨.inr b₀, Or.inr ⟨b₀, hb₀, rfl⟩⟩ ⟨.inl a, Or.inl ⟨a, ha, rfl⟩⟩ :=
      (hadj a ha b₀ hb₀).symm
    exact h1.reachable.trans h2.reachable
  · exact Adj.reachable (hadj a₀ ha₀ b hb)

private lemma hasMonoConnectedCover_bipartite_of_forall_inr {A B : Type*} [Nonempty B]
    {C : (completeBipartiteGraph A B).EdgeLabeling (Fin 2)} (a₀ : A) (k₀ k₁ : Fin 2)
    (hadj_or : ∀ (a : A) (b : B),
      (C.labelGraph k₀).Adj (.inl a) (.inr b) ∨ (C.labelGraph k₁).Adj (.inl a) (.inr b))
    (hall_B : ∀ b : B, Sum.inr b ∈ ((C.labelGraph k₀).connectedComponentMk (.inl a₀)).supp) :
    EdgeLabeling.HasMonoConnectedCover C 2 := by
  classical
  have : Nonempty (A ⊕ B) := ⟨.inl a₀⟩
  rw [EdgeLabeling.hasMonoConnectedCover_two_iff_exists_set]
  let c₀ := (C.labelGraph k₀).connectedComponentMk (.inl a₀)
  let A₀ : Set A := {a | Sum.inl a ∈ c₀.supp}
  have ha₀ : Sum.inl a₀ ∈ c₀.supp := (c₀.mem_supp_iff (.inl a₀)).mpr rfl
  by_cases hA₀ : A₀ = Set.univ
  · refine ⟨c₀.supp, c₀.supp, k₀, k₀, ⟨.inl a₀, ha₀⟩, ⟨.inl a₀, ha₀⟩, ?_,
      c₀.connected_toSimpleGraph, c₀.connected_toSimpleGraph⟩
    refine Set.eq_univ_of_forall ?_
    rintro (a | b)
    · have ha : a ∈ A₀ := hA₀ ▸ Set.mem_univ a
      exact Or.inl ha
    · exact Or.inl (hall_B b)
  · obtain ⟨a₁, ha₁⟩ := Set.nonempty_compl.mpr hA₀
    let S₂ : Set (A ⊕ B) := Sum.inl '' A₀ᶜ ∪ Sum.inr '' Set.univ
    refine ⟨c₀.supp, S₂, k₀, k₁, ⟨.inl a₀, ha₀⟩, ⟨.inl a₁, Or.inl ⟨a₁, ha₁, rfl⟩⟩, ?_,
      c₀.connected_toSimpleGraph, ?_⟩
    · refine Set.eq_univ_of_forall ?_
      rintro (a | b)
      · by_cases ha : a ∈ A₀
        · exact Or.inl ha
        · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
      · exact Or.inr (Or.inr ⟨b, Set.mem_univ b, rfl⟩)
    · refine connected_induce_bipartite_sets ⟨a₁, ha₁⟩ Set.univ_nonempty fun a ha b _ ↦ ?_
      exact (hadj_or a b).resolve_left fun h0 ↦ ha (c₀.mem_supp_of_adj_mem_supp (hall_B b) h0.symm)

/-- Every complete bipartite graph on two nonempty vertex parts satisfies
`treeCoverNumber (completeBipartiteGraph A B) 2 ≤ 2`. -/
theorem treeCoverNumber_completeBipartiteGraph_two_le_two (A B : Type*) [Nonempty A]
    [Nonempty B] :
    treeCoverNumber (completeBipartiteGraph A B) 2 ≤ 2 := by
  classical
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, treeCoverNumber_le_natCast_iff]
  intro C
  let R := C.labelGraph 0
  let Bl := C.labelGraph 1
  have hRBl : ∀ (a : A) (b : B), R.Adj (.inl a) (.inr b) ∨ Bl.Adj (.inl a) (.inr b) := by
    intro a b
    have hG : (completeBipartiteGraph A B).Adj (.inl a) (.inr b) := by simp
    rcases Fin.exists_fin_two.mp ⟨C ⟨s(.inl a, .inr b), hG⟩, rfl⟩ with h0 | h1
    · exact Or.inl ((_root_.SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hG, h0⟩)
    · exact Or.inr ((_root_.SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hG, h1⟩)
  let a₀ : A := Classical.arbitrary A
  let cR := R.connectedComponentMk (.inl a₀)
  let cB := Bl.connectedComponentMk (.inl a₀)
  let A' : Set A := {a | Sum.inl a ∈ cR.supp}
  let B' : Set B := {b | Sum.inr b ∈ cR.supp}
  have ha₀ : a₀ ∈ A' := (cR.mem_supp_iff (.inl a₀)).mpr rfl
  have ha₀B : Sum.inl a₀ ∈ cB.supp := (cB.mem_supp_iff (.inl a₀)).mpr rfl
  have hno_R_right : ∀ a ∈ A', ∀ b, b ∉ B' → Bl.Adj (.inl a) (.inr b) := fun a ha b hb ↦
    (hRBl a b).resolve_left fun hradj ↦ hb (cR.mem_supp_of_adj_mem_supp ha hradj)
  have hno_R_left : ∀ a, a ∉ A' → ∀ b ∈ B', Bl.Adj (.inl a) (.inr b) := fun a ha b hb ↦
    (hRBl a b).resolve_left fun hradj ↦ ha (cR.mem_supp_of_adj_mem_supp hb hradj.symm)
  by_cases hA' : A' = Set.univ
  · rw [EdgeLabeling.hasMonoConnectedCover_two_iff_exists_set]
    refine ⟨cR.supp, cB.supp, 0, 1, ⟨.inl a₀, ha₀⟩, ⟨.inl a₀, ha₀B⟩, ?_,
      cR.connected_toSimpleGraph, cB.connected_toSimpleGraph⟩
    refine Set.eq_univ_of_forall ?_
    rintro (a | b)
    · have ha : a ∈ A' := hA' ▸ Set.mem_univ a
      exact Or.inl ha
    · by_cases hb : b ∈ B'
      · exact Or.inl hb
      · exact Or.inr (cB.mem_supp_of_adj_mem_supp ha₀B (hno_R_right a₀ ha₀ b hb))
  · by_cases hB'_univ : B' = Set.univ
    · exact hasMonoConnectedCover_bipartite_of_forall_inr a₀ 0 1 hRBl
        fun b ↦ show b ∈ B' from hB'_univ ▸ Set.mem_univ b
    · by_cases hB'_ne : B'.Nonempty
      · obtain ⟨a₁, ha₁⟩ := Set.nonempty_compl.mpr hA'
        obtain ⟨b₁, hb₁⟩ := Set.nonempty_compl.mpr hB'_univ
        rw [EdgeLabeling.hasMonoConnectedCover_two_iff_exists_set]
        refine ⟨Sum.inl '' A'ᶜ ∪ Sum.inr '' B', Sum.inl '' A' ∪ Sum.inr '' B'ᶜ, 1, 1,
          ⟨.inl a₁, Or.inl ⟨a₁, ha₁, rfl⟩⟩, ⟨.inl a₀, Or.inl ⟨a₀, ha₀, rfl⟩⟩, ?_, ?_, ?_⟩
        · refine Set.eq_univ_of_forall ?_
          rintro (a | b)
          · by_cases ha : a ∈ A'
            · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
            · exact Or.inl (Or.inl ⟨a, ha, rfl⟩)
          · by_cases hb : b ∈ B'
            · exact Or.inl (Or.inr ⟨b, hb, rfl⟩)
            · exact Or.inr (Or.inr ⟨b, hb, rfl⟩)
        · exact connected_induce_bipartite_sets ⟨a₁, ha₁⟩ hB'_ne fun a ha b hb ↦
            hno_R_left a ha b hb
        · exact connected_induce_bipartite_sets ⟨a₀, ha₀⟩ ⟨b₁, hb₁⟩ fun a ha b hb ↦
            hno_R_right a ha b hb
      · rw [Set.not_nonempty_iff_eq_empty] at hB'_ne
        exact hasMonoConnectedCover_bipartite_of_forall_inr a₀ 1 0
          (fun a b ↦ (hRBl a b).symm) fun b ↦
            cB.mem_supp_of_adj_mem_supp ha₀B (hno_R_right a₀ ha₀ b (by simp [hB'_ne]))

/-- Every complete multipartite graph with at least two nonempty parts satisfies
`treeCoverNumber (completeMultipartiteGraph P) 2 ≤ 2`. -/
theorem treeCoverNumber_completeMultipartiteGraph_two_le_two {ι : Type*} [Nontrivial ι]
    (P : ι → Type*) [∀ i, Nonempty (P i)] :
    treeCoverNumber (completeMultipartiteGraph P) 2 ≤ 2 := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
  let Rest := Σ j : {j : ι // j ≠ i₀}, P j.1
  have : Nonempty Rest := ⟨⟨⟨i₁, hne.symm⟩, Classical.arbitrary (P i₁)⟩⟩
  let e : P i₀ ⊕ Rest ≃ Σ i : ι, P i :=
    { toFun := fun | .inl p => ⟨i₀, p⟩ | .inr ⟨j, p⟩ => ⟨j.1, p⟩
      invFun := fun ⟨i, p⟩ ↦ if h : i = i₀ then .inl (h ▸ p) else .inr ⟨⟨i, h⟩, p⟩
      left_inv := by rintro (p | ⟨⟨j, hj⟩, p⟩); exacts [by simp, by simp [hj]]
      right_inv := by rintro ⟨i, p⟩; by_cases h : i = i₀; · subst h; simp
                      · simp [h] }
  let F : SimpleGraph (Σ i : ι, P i) := (completeBipartiteGraph (P i₀) Rest).comap e.symm
  let iso : completeBipartiteGraph (P i₀) Rest ≃g F :=
    { toEquiv := e, map_rel_iff' := fun {_ _} ↦ by simp [F] }
  have hle : F ≤ completeMultipartiteGraph P := by
    rintro ⟨i, pi⟩ ⟨j, pj⟩ hadj
    change (completeBipartiteGraph (P i₀) Rest).Adj (e.symm ⟨i, pi⟩) (e.symm ⟨j, pj⟩) at hadj
    change i ≠ j; rintro rfl
    by_cases hi : i = i₀
    · subst hi; simp [e] at hadj
    · simp [e, hi] at hadj
  exact (treeCoverNumber_anti hle 2).trans
    ((Iso.treeCoverNumber_eq iso.symm 2).trans_le
      (treeCoverNumber_completeBipartiteGraph_two_le_two (P i₀) Rest))

/-- Every finite complete multipartite graph `completeMultipartiteGraphFin p` on `2 ≤ k` nonempty
parts satisfies `treeCoverNumber (completeMultipartiteGraphFin p) 2 ≤ 2`. -/
theorem treeCoverNumber_completeMultipartiteGraphFin_two_le_two {k : ℕ} (hk : 2 ≤ k)
    {p : Fin k → ℕ} (hp : ∀ i, 1 ≤ p i) :
    treeCoverNumber (completeMultipartiteGraphFin p) 2 ≤ 2 := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  have (i : Fin k) : Nonempty (Fin (p i)) := ⟨⟨0, hp i⟩⟩
  exact treeCoverNumber_completeMultipartiteGraph_two_le_two (fun i ↦ Fin (p i))

end CliquesAndMultipartite

/-! ### Non-vacuity benchmark evaluations -/

section Benchmarks

private lemma subsingleton_verts_of_bot_connected {V : Type*} {H : (⊥ : SimpleGraph V).Subgraph}
    (hc : H.Connected) : H.verts.Subsingleton := by
  intro u hu v hv
  obtain ⟨p⟩ := hc.coe ⟨u, hu⟩ ⟨v, hv⟩
  match p with
  | .nil => rfl
  | .cons hadj _ => exact False.elim (H.adj_sub hadj)

private lemma not_fin_three_cover_of_subsingleton {S₁ S₂ : Set (Fin 3)}
    (h₁ : S₁.Subsingleton) (h₂ : S₂.Subsingleton) (hcov : S₁ ∪ S₂ = Set.univ) : False := by
  have h0 : (0 : Fin 3) ∈ S₁ ∪ S₂ := hcov.symm ▸ Set.mem_univ 0
  have h1 : (1 : Fin 3) ∈ S₁ ∪ S₂ := hcov.symm ▸ Set.mem_univ 1
  have h2 : (2 : Fin 3) ∈ S₁ ∪ S₂ := hcov.symm ▸ Set.mem_univ 2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h₁ h0 h1) (by decide)
  · exact absurd (h₁ h0 h1) (by decide)
  · exact absurd (h₁ h0 h2) (by decide)
  · exact absurd (h₂ h1 h2) (by decide)
  · exact absurd (h₁ h1 h2) (by decide)
  · exact absurd (h₂ h0 h2) (by decide)
  · exact absurd (h₂ h0 h1) (by decide)
  · exact absurd (h₂ h0 h1) (by decide)

/-- The edgeless graph on `Fin 3` has `treeCoverNumber 2 = 3`. -/
theorem treeCoverNumber_bot_fin_three_two :
    treeCoverNumber (⊥ : SimpleGraph (Fin 3)) 2 = 3 := by
  refine le_antisymm ?_ ?_
  · simpa using treeCoverNumber_le_natCard (⊥ : SimpleGraph (Fin 3)) (r := 2) (by omega)
  · by_contra! hlt
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
    rw [← ht] at hlt
    have ht3 : t < 3 := Nat.cast_lt.mp (show (t : ℕ∞) < ((3 : ℕ) : ℕ∞) from hlt)
    have hcov2 := ((treeCoverNumber_le_natCast_iff.mp ht.symm.le) default).mono (by omega : t ≤ 2)
    obtain ⟨H₁, H₂, _, _, _, hc₁, _, hc₂, hunion⟩ :=
      EdgeLabeling.hasMonoConnectedCover_two_iff.mp hcov2
    exact not_fin_three_cover_of_subsingleton
      (subsingleton_verts_of_bot_connected hc₁)
      (subsingleton_verts_of_bot_connected hc₂) hunion

/-- Benchmark evaluation: `diameterCoverNumber (⊤ : SimpleGraph (Fin 3)) 2 2 = 1`. -/
theorem diameterCoverNumber_top_fin_three_two_two :
    diameterCoverNumber (⊤ : SimpleGraph (Fin 3)) 2 2 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [diameterCoverNumber_le_one_iff]
    intro C
    rw [EdgeLabeling.hasMonoDiamCover_two_iff]
    have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
    refine ⟨(⊤ : SimpleGraph (Fin 3)).singletonSubgraph 0,
      (⊤ : SimpleGraph (Fin 3)).subgraphOfAdj h12, 0, C.get 1 2 h12,
      EdgeLabeling.isMonoSubgraphOf_singletonSubgraph C 0 0, Subgraph.singletonSubgraph_connected,
      by simp [ediam_eq_zero_of_subsingleton],
      EdgeLabeling.isMonoSubgraphOf_subgraphOfAdj C h12, Subgraph.subgraphOfAdj_connected h12,
      ?_, ?_⟩
    · have : Nonempty ((⊤ : SimpleGraph (Fin 3)).subgraphOfAdj h12).verts := inferInstance
      refine (connected_and_ediam_le_one_iff.mpr ?_).2
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hne : x ≠ y := fun h ↦ hxy (Subtype.ext h)
      simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      change s((1 : Fin 3), 2) = s(x, y)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne
    · ext x; fin_cases x <;> simp
  · by_contra! hlt
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
    rw [← hd] at hlt
    have hd0 : d = 0 := by
      have hd1 : d < 1 := Nat.cast_lt.mp (show (d : ℕ∞) < ((1 : ℕ) : ℕ∞) from hlt)
      omega
    subst hd0
    have hcov0 := (diameterCoverNumber_le_natCast_iff.mp hd.symm.le) default
    obtain ⟨S₁, S₂, _, _, hS₁, hS₂, hunion, hc₁, hd₁, hc₂, hd₂⟩ :=
      EdgeLabeling.hasMonoDiamCover_two_iff_exists_set.mp hcov0
    have := hS₁.to_subtype
    have := hS₂.to_subtype
    have hsub₁ : Subsingleton S₁ := connected_and_ediam_le_zero_iff.mp ⟨hc₁, hd₁⟩
    have hsub₂ : Subsingleton S₂ := connected_and_ediam_le_zero_iff.mp ⟨hc₂, hd₂⟩
    exact not_fin_three_cover_of_subsingleton
      (fun x hx y hy ↦ congrArg Subtype.val (hsub₁.elim ⟨x, hx⟩ ⟨y, hy⟩))
      (fun x hx y hy ↦ congrArg Subtype.val (hsub₂.elim ⟨x, hx⟩ ⟨y, hy⟩)) hunion

/-- Benchmark evaluation: `diameterCoverNumber (⊥ : SimpleGraph (Fin 3)) 2 2 = ⊤`. -/
theorem diameterCoverNumber_bot_fin_three_two_two :
    diameterCoverNumber (⊥ : SimpleGraph (Fin 3)) 2 2 = ⊤ := by
  by_contra hne
  have htc := treeCoverNumber_le_of_diameterCoverNumber_ne_top hne
  rw [treeCoverNumber_bot_fin_three_two] at htc
  norm_cast at htc

end Benchmarks

end PaperLib.SimpleGraph
