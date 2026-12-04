module

public import PaperLib.Combinatorics.SimpleGraph.MonochromaticCover.Basic

/-!
# Bounded-Diameter Monochromatic Covers of Bipartite and Complete Graphs

Exact and sharp asymptotic bounds on the monochromatic diameter cover number
`PaperLib.SimpleGraph.diameterCoverNumber` for two-colored complete bipartite graphs and three- and
four-colored complete graphs.

## Main results

- **Dominating-color vertices in two-colored complete bipartite graphs**:
  `PaperLib.SimpleGraph.exists_monoStar_and_monoDoubleStar_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.hasMonoDiamCover_two_three_completeBipartiteGraph_of_forall_get_eq`,
  `PaperLib.SimpleGraph.EdgeLabeling.hasMonoDiamCover_two_three_of_forall_get_eq_compl`.
- **Bipartite diameter-4 dichotomy and $D_2^2(K_{m,n})$ bounds**:
  `PaperLib.SimpleGraph.completeBipartiteGraph_hasMonoDiamCover_two_three_or_forall_ediam_eq_four`,
  `PaperLib.SimpleGraph.diameterCoverNumber_completeBipartiteGraph_two_two_le_four`,
  `PaperLib.SimpleGraph.diameterCoverNumber_completeBipartiteGraph_two_two_le_nine`,
  `PaperLib.SimpleGraph.three_le_diameterCoverNumber_completeBipartiteGraph_three_four`,
  `PaperLib.SimpleGraph.three_le_and_le_four_diameterCoverNumber_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.three_le_and_le_four_diameterCoverNumber_completeBipartiteGraph_symm`.
- **Three- and four-colored complete graphs**:
  `PaperLib.SimpleGraph.diameterCoverNumber_top_three_two_le_four`,
  `PaperLib.SimpleGraph.diameterCoverNumber_top_three_two_le_eight`,
  `PaperLib.SimpleGraph.three_le_diameterCoverNumber_top_fin_seven_three_two`,
  `PaperLib.SimpleGraph.three_le_and_le_four_diameterCoverNumber_top_fin_three_two`,
  `PaperLib.SimpleGraph.two_le_diameterCoverNumber_top_fin_seven_of_three_le`,
  `PaperLib.SimpleGraph.two_le_diameterCoverNumber_top_fin_three_of_three_le`,
  `PaperLib.SimpleGraph.two_le_diameterCoverNumber_top_fin_seven_four_three`,
  `PaperLib.SimpleGraph.two_le_diameterCoverNumber_top_fin_four_three`,
  `PaperLib.SimpleGraph.diameterCoverNumber_top_fin_eq_zero_of_le_three`,
  `PaperLib.SimpleGraph.diameterCoverNumber_top_fin_le_one_of_le_six`,
  `PaperLib.SimpleGraph.diameterCoverNumber_top_fin_eq_one_of_four_le_of_le_six`.

## References

- E. Carlson, R. R. Martin, B. Peng, and M. Ruszinkó, *Large monochromatic components of small
  diameter*, J. Graph Theory 99 (2021), 247–250, doi:10.1002/jgt.22739.
- L. DeBiasio, Y. Kamel, G. McCourt, and H. Sheats, *Generalizations and strengthenings of
  Ryser's conjecture* (2020).
- S. English, G. McCourt, C. Mattes, and M. Phillips, *Low diameter monochromatic covers of
  complete multipartite graphs*, J. Comb. 15 (2024), 139–157, doi:10.4310/joc.2024.v15.n2.a1.
- A. Kaneko, M. Kano, and K. Suzuki, *Partitioning complete multipartite graphs by monochromatic
  trees*, J. Graph Theory 48 (2004), 133–141, doi:10.1002/jgt.20044.
- Y. Li and Q. Lin, *Elementary Methods of Graph Ramsey Theory*, Springer, 2022,
  doi:10.1007/978-3-031-12762-5.
- C. Magnant and P. Salehi Nowbandegani, *Topics in Gallai-Ramsey Theory*, Springer, 2020,
  doi:10.1007/978-3-030-48897-0.
- L. Milićević (2019), upper bounds on bounded-diameter monochromatic covers of two-colored
  complete bipartite graphs and three-colored complete graphs.
- M. Ruszinkó, L. Song, and D. P. Szabo, *Monochromatic diameter-2 components in edge colorings of
  the complete graph*, Involve 14 (2021), 377–386, doi:10.2140/involve.2021.14.377.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Dominating-color vertices in two-colored complete bipartite graphs -/

section DominatingVertex

private lemma labelGraph_adj_or_sub_fin_two {V : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling (Fin 2)) (c : Fin 2) {u v : V} (huv : G.Adj u v) :
    (C.labelGraph c).Adj u v ∨ (C.labelGraph (1 - c)).Adj u v := by
  have hget : C.get u v huv = c ∨ C.get u v huv = 1 - c := by
    rcases Fin.exists_fin_two.mp ⟨C.get u v huv, rfl⟩ with h0 | h1
    · fin_cases c <;> simp [h0]
    · fin_cases c <;> simp [h1]
  rcases hget with h1 | h2
  · exact Or.inl ((_root_.SimpleGraph.EdgeLabeling.labelGraph_adj u v).mpr ⟨huv, h1⟩)
  · exact Or.inr ((_root_.SimpleGraph.EdgeLabeling.labelGraph_adj u v).mpr ⟨huv, h2⟩)

/-- In any `2`-edge-labeling of a complete bipartite graph on nonempty parts `A` and `B`, if some
vertex `v` has all incident edges of the same color `c`, then `A ⊕ B` is covered by a color-`c`
double star and a color-`(1 - c)` star. -/
theorem exists_monoStar_and_monoDoubleStar_completeBipartiteGraph {A B : Type*}
    [Nonempty A] [Nonempty B]
    {C : (completeBipartiteGraph A B).EdgeLabeling (Fin 2)} {v : A ⊕ B} {c : Fin 2}
    (hv : ∀ (w : A ⊕ B) (hw : (completeBipartiteGraph A B).Adj v w), C.get v w hw = c) :
    ∃ (u₁ u₂ w : A ⊕ B) (h : (C.labelGraph c).Adj u₁ u₂),
      (EdgeLabeling.monoDoubleStarSubgraph C c h).verts ∪
        (EdgeLabeling.monoStarSubgraph C (1 - c) w).verts = Set.univ := by
  rcases v with a₀ | b₀
  · obtain ⟨b₁⟩ := ‹Nonempty B›
    have hab₁ : (completeBipartiteGraph A B).Adj (.inl a₀) (.inr b₁) := by simp
    have hlbl : (C.labelGraph c).Adj (.inl a₀) (.inr b₁) :=
      (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hab₁, hv (.inr b₁) hab₁⟩
    refine ⟨.inl a₀, .inr b₁, .inr b₁, hlbl, Set.eq_univ_of_forall ?_⟩
    rintro (a | b)
    · have hadj : (completeBipartiteGraph A B).Adj (.inr b₁) (.inl a) := by simp
      rcases labelGraph_adj_or_sub_fin_two C c hadj with hc | hc'
      · exact Or.inl (by simp [EdgeLabeling.monoDoubleStarSubgraph_verts, hc])
      · exact Or.inr (by simp [EdgeLabeling.monoStarSubgraph_verts, hc'])
    · have hadj : (completeBipartiteGraph A B).Adj (.inl a₀) (.inr b) := by simp
      have hc : (C.labelGraph c).Adj (.inl a₀) (.inr b) :=
        (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj, hv (.inr b) hadj⟩
      exact Or.inl (by simp [EdgeLabeling.monoDoubleStarSubgraph_verts, hc])
  · obtain ⟨a₁⟩ := ‹Nonempty A›
    have hba₁ : (completeBipartiteGraph A B).Adj (.inr b₀) (.inl a₁) := by simp
    have hlbl : (C.labelGraph c).Adj (.inr b₀) (.inl a₁) :=
      (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hba₁, hv (.inl a₁) hba₁⟩
    refine ⟨.inr b₀, .inl a₁, .inl a₁, hlbl, Set.eq_univ_of_forall ?_⟩
    rintro (a | b)
    · have hadj : (completeBipartiteGraph A B).Adj (.inr b₀) (.inl a) := by simp
      have hc : (C.labelGraph c).Adj (.inr b₀) (.inl a) :=
        (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj, hv (.inl a) hadj⟩
      exact Or.inl (by simp [EdgeLabeling.monoDoubleStarSubgraph_verts, hc])
    · have hadj : (completeBipartiteGraph A B).Adj (.inl a₁) (.inr b) := by simp
      rcases labelGraph_adj_or_sub_fin_two C c hadj with hc | hc'
      · exact Or.inl (by simp [EdgeLabeling.monoDoubleStarSubgraph_verts, hc])
      · exact Or.inr (by simp [EdgeLabeling.monoStarSubgraph_verts, hc'])

/-- If some vertex in a `2`-edge-labeled complete bipartite graph on nonempty parts has all
incident edges of the same color, then the graph admits a `(2, 3)`-monochromatic diameter cover. -/
theorem hasMonoDiamCover_two_three_completeBipartiteGraph_of_forall_get_eq {A B : Type*}
    [Nonempty A] [Nonempty B]
    {C : (completeBipartiteGraph A B).EdgeLabeling (Fin 2)} {v : A ⊕ B} {c : Fin 2}
    (hv : ∀ (w : A ⊕ B) (hw : (completeBipartiteGraph A B).Adj v w), C.get v w hw = c) :
    EdgeLabeling.HasMonoDiamCover C 2 3 := by
  obtain ⟨u₁, u₂, w, h, hcov⟩ := exists_monoStar_and_monoDoubleStar_completeBipartiteGraph hv
  have : Nonempty (A ⊕ B) := ⟨v⟩
  rw [EdgeLabeling.hasMonoDiamCover_two_iff]
  exact ⟨EdgeLabeling.monoDoubleStarSubgraph C c h, EdgeLabeling.monoStarSubgraph C (1 - c) w,
    c, 1 - c,
    EdgeLabeling.isMonoSubgraphOf_monoDoubleStarSubgraph C c h,
    EdgeLabeling.connected_monoDoubleStarSubgraph C c h,
    EdgeLabeling.ediam_monoDoubleStarSubgraph_le_three C c h,
    EdgeLabeling.isMonoSubgraphOf_monoStarSubgraph C (1 - c) w,
    EdgeLabeling.connected_monoStarSubgraph C (1 - c) w,
    (EdgeLabeling.ediam_monoStarSubgraph_le_two C (1 - c) w).trans (by decide), hcov⟩

private noncomputable def completeBipartiteComplHom {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hcomp : G.IsCompleteBetween S Sᶜ) :
    completeBipartiteGraph S (Sᶜ : Set V) →g G where
  toFun
    | .inl x => x.1
    | .inr y => y.1
  map_rel' := by
    rintro (x | x) (y | y) hadj
    · simp at hadj
    · exact hcomp x.2 y.2
    · exact (hcomp y.2 x.2).symm
    · simp at hadj

private lemma hasMonoDiamCover_of_completeBetween_pullback {V K : Type*} {G : SimpleGraph V}
    {C : G.EdgeLabeling K} {S : Set V} (hcomp : G.IsCompleteBetween S Sᶜ) {t d : ℕ}
    (hc : EdgeLabeling.HasMonoDiamCover (C.pullback (completeBipartiteComplHom hcomp)) t d) :
    EdgeLabeling.HasMonoDiamCover C t d := by
  classical
  let e : S ⊕ (Sᶜ : Set V) ≃ V := Equiv.Set.sumCompl S
  let F : SimpleGraph V := (completeBipartiteGraph S (Sᶜ : Set V)).comap e.symm
  let iso : completeBipartiteGraph S (Sᶜ : Set V) ≃g F :=
    { toEquiv := e, map_rel_iff' := fun {_ _} ↦ by simp [F] }
  have hle : F ≤ G := by
    intro u v hadj
    change (completeBipartiteGraph S (Sᶜ : Set V)).Adj (e.symm u) (e.symm v) at hadj
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp [e, Equiv.Set.sumCompl_symm_apply_of_mem hu,
        Equiv.Set.sumCompl_symm_apply_of_mem hv] at hadj
    · exact hcomp hu hv
    · exact (hcomp hv hu).symm
    · simp [e, Equiv.Set.sumCompl_symm_apply_of_notMem hu,
        Equiv.Set.sumCompl_symm_apply_of_notMem hv] at hadj
  have hpull : (C.pullback (Hom.ofLE hle)).pullback iso.toHom =
      C.pullback (completeBipartiteComplHom hcomp) := by
    refine _root_.SimpleGraph.EdgeLabeling.ext_get fun x y hadj ↦ ?_
    rcases x with x | x <;> rcases y with y | y
    · simp at hadj
    · rfl
    · rfl
    · simp at hadj
  refine EdgeLabeling.HasMonoDiamCover.of_le hle ?_
  rcases hpull ▸ hc with ⟨m, hm, H, col, hHc, hcov⟩
  refine ⟨m, hm, fun i ↦ (H i).comap iso.symm.toHom, col, fun i ↦ ?_, ?_⟩
  · let cIso : ((H i).comap iso.symm.toHom).coe ≃g (H i).coe :=
      { toFun := fun z ↦ ⟨iso.symm z.1, z.2⟩
        invFun := fun z ↦ ⟨iso z.1, by simp [z.2]⟩
        left_inv := fun z ↦ Subtype.ext (iso.apply_symm_apply z.1)
        right_inv := fun z ↦ Subtype.ext (iso.symm_apply_apply z.1)
        map_rel_iff' := by
          rintro ⟨z₁, _⟩ ⟨z₂, _⟩
          exact ⟨fun h ↦ ⟨iso.symm.map_rel_iff.mp ((H i).adj_sub h), h⟩, fun h ↦ h.2⟩ }
    refine ⟨?_, ⟨(hHc i).2.1.coe.map cIso.symm.toHom cIso.symm.surjective⟩,
      (ediam_le_of_edist_le fun u v ↦ cIso.edist_eq u v ▸ edist_le_ediam).trans (hHc i).2.2⟩
    intro u v hadj
    obtain ⟨hB, hC⟩ := (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mp ((hHc i).1 hadj.2)
    rw [_root_.SimpleGraph.EdgeLabeling.labelGraph_adj]
    have heq : iso.toHom.mapEdgeSet ⟨s(iso.symm u, iso.symm v), hB⟩ = ⟨s(u, v), hadj.1⟩ :=
      Subtype.ext (by simp)
    exact ⟨hadj.1, heq ▸ hC⟩
  · refine Set.eq_univ_of_forall fun v ↦ ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (iso.symm v))
    exact Set.mem_iUnion.mpr ⟨i, hi⟩

/-- Spanning-bipartition corollary: if `G` is complete between a nonempty set `S` and its nonempty
complement `Sᶜ`, and under `C : G.EdgeLabeling (Fin 2)` some vertex in `S` (or in `Sᶜ`) has all
edges to the opposite side of the same color, then `EdgeLabeling.HasMonoDiamCover C 2 3`. -/
theorem EdgeLabeling.hasMonoDiamCover_two_three_of_forall_get_eq_compl {V : Type*}
    {G : SimpleGraph V} {C : G.EdgeLabeling (Fin 2)} {S : Set V}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (hcomp : G.IsCompleteBetween S Sᶜ)
    (hdom : (∃ v ∈ S, ∃ c : Fin 2, ∀ w ∈ Sᶜ, ∀ hadj : G.Adj v w, C.get v w hadj = c) ∨
      ∃ v ∈ Sᶜ, ∃ c : Fin 2, ∀ w ∈ S, ∀ hadj : G.Adj v w, C.get v w hadj = c) :
    EdgeLabeling.HasMonoDiamCover C 2 3 := by
  have := hS.to_subtype
  have := hSc.to_subtype
  refine hasMonoDiamCover_of_completeBetween_pullback hcomp ?_
  rcases hdom with ⟨v, hv, c, hall⟩ | ⟨v, hv, c, hall⟩
  · refine hasMonoDiamCover_two_three_completeBipartiteGraph_of_forall_get_eq (v := .inl ⟨v, hv⟩)
      (c := c) ?_
    rintro (w | w) hw
    · simp at hw
    · exact hall w.1 w.2 (hcomp hv w.2)
  · refine hasMonoDiamCover_two_three_completeBipartiteGraph_of_forall_get_eq (v := .inr ⟨v, hv⟩)
      (c := c) ?_
    rintro (w | w) hw
    · exact hall w.1 w.2 (hcomp w.2 hv).symm
    · simp at hw

end DominatingVertex

/-! ### Bipartite diameter-4 dichotomy and $D_2^2(K_{m,n})$ bounds -/

section BipartiteDichotomy

private lemma hasMonoDiamCover_one_of_connected_ediam_le {V K : Type*} [Nonempty V]
    {G : SimpleGraph V} {C : G.EdgeLabeling K} {c : K} {d : ℕ}
    (hconn : (C.labelGraph c).Connected) (hdiam : (C.labelGraph c).ediam ≤ d) :
    EdgeLabeling.HasMonoDiamCover C 1 d := by
  rw [EdgeLabeling.hasMonoDiamCover_one_iff]
  let H := toSubgraph (C.labelGraph c) C.labelGraph_le
  let iso : C.labelGraph c ≃g H.coe :=
    H.spanningCoeEquivCoeOfSpanning (toSubgraph.isSpanning (C.labelGraph c) C.labelGraph_le)
  refine ⟨H, c, EdgeLabeling.isMonoSubgraphOf_iff.mpr fun _ _ h ↦ h,
    ⟨hconn.map iso.toHom iso.surjective⟩, ?_, rfl⟩
  refine ediam_le_of_edist_le fun u v ↦ ?_
  rw [← iso.symm.edist_eq u v]
  exact edist_le_ediam.trans hdiam

private lemma bipartite_walk_isLeft_iff_even {A B : Type*} {F : SimpleGraph (A ⊕ B)}
    (hle : F ≤ completeBipartiteGraph A B) {u v : A ⊕ B} (p : F.Walk u v) :
    (Sum.isLeft u = Sum.isLeft v) ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons x y z hxy q ih =>
    have hbip : (completeBipartiteGraph A B).Adj x y := hle hxy
    have hdiff : Sum.isLeft x ≠ Sum.isLeft y := by
      rcases x with a | b <;> rcases y with a' | b' <;> simp at hbip ⊢
    rw [Walk.length_cons, Nat.even_add_one, ← ih]
    cases hxl : Sum.isLeft x <;> cases hyl : Sum.isLeft y <;> cases hzl : Sum.isLeft z <;>
      simp_all

private lemma bipartite_even_of_edist_inl_inl {A B : Type*} {F : SimpleGraph (A ⊕ B)}
    (hle : F ≤ completeBipartiteGraph A B) {a₁ a₂ : A} {n : ℕ}
    (hd : F.edist (.inl a₁) (.inl a₂) = n) : Even n := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hd
  exact hp ▸ (bipartite_walk_isLeft_iff_even hle p).mp rfl

private lemma bipartite_not_even_of_edist_inl_inr {A B : Type*} {F : SimpleGraph (A ⊕ B)}
    (hle : F ≤ completeBipartiteGraph A B) {a : A} {b : B} {n : ℕ}
    (hd : F.edist (.inl a) (.inr b) = n) : ¬ Even n := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hd
  rw [← hp, ← bipartite_walk_isLeft_iff_even hle p]
  simp

private lemma bipartite_even_of_edist_inr_inr {A B : Type*} {F : SimpleGraph (A ⊕ B)}
    (hle : F ≤ completeBipartiteGraph A B) {b₁ b₂ : B} {n : ℕ}
    (hd : F.edist (.inr b₁) (.inr b₂) = n) : Even n := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hd
  exact hp ▸ (bipartite_walk_isLeft_iff_even hle p).mp rfl

private lemma exists_prev_walk {V : Type*} {F : SimpleGraph V} {u w : V} (n : ℕ)
    (r : F.Walk w u) (hr : r.length = n + 1) :
    ∃ z : V, F.Adj w z ∧ ∃ q : F.Walk z u, q.length = n := by
  match r with
  | .nil => simp at hr
  | .cons hadj q => exact ⟨_, hadj, q, by simp at hr; omega⟩

private lemma exists_edist_eq_of_edist_eq {V : Type*} {F : SimpleGraph V} {u : V} :
    ∀ {n : ℕ} {w : V}, F.edist u w = n → ∀ {k : ℕ}, k ≤ n → ∃ v : V, F.edist u v = k
  | 0, _, _, k, hk => by
    obtain rfl : k = 0 := by omega
    exact ⟨u, edist_self⟩
  | n + 1, w, hnw, k, hk => by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact ⟨w, hnw⟩
    · obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hnw
      obtain ⟨z, hadj, q, hql⟩ := exists_prev_walk n p.reverse (by simp [hp])
      have hle1 : F.edist u z ≤ n :=
        q.reverse.edist_le.trans (by simp [hql])
      have htri : ((n + 1 : ℕ) : ℕ∞) ≤ F.edist u z + 1 := by
        calc ((n + 1 : ℕ) : ℕ∞)
          _ = F.edist u w := hnw.symm
          _ ≤ F.edist u z + F.edist z w := F.edist_triangle
          _ ≤ F.edist u z + 1 := add_le_add_right (edist_le hadj.symm.toWalk) _
      have huz : F.edist u z = n := by
        lift F.edist u z to ℕ using (hle1.trans_lt (ENat.natCast_lt_top n)).ne with m hm
        have hm1 : m ≤ n := Nat.cast_le.mp hle1
        have hm2 : n + 1 ≤ m + 1 := Nat.cast_le.mp htri
        exact congrArg Nat.cast (by omega : m = n)
      exact exists_edist_eq_of_edist_eq huz (Nat.le_of_lt_succ hlt)

private lemma exists_edist_eq_of_le {V : Type*} {F : SimpleGraph V} {u w : V} {k : ℕ}
    (hle : (k : ℕ∞) ≤ F.edist u w) (hlt : F.edist u w ≠ ⊤) :
    ∃ v : V, F.edist u v = k := by
  lift F.edist u w to ℕ using hlt with n hn
  exact exists_edist_eq_of_edist_eq hn.symm (Nat.cast_le.mp hle)

private lemma connected_and_ediam_le_two_induce_bipartite {A B : Type*} {F : SimpleGraph (A ⊕ B)}
    {U : Set A} {W : Set B} (hU : U.Nonempty) (hW : W.Nonempty)
    (hadj : ∀ a ∈ U, ∀ b ∈ W, F.Adj (.inl a) (.inr b)) :
    (Sum.inl '' U ∪ Sum.inr '' W).Nonempty ∧
      (F.induce (Sum.inl '' U ∪ Sum.inr '' W)).Connected ∧
      (F.induce (Sum.inl '' U ∪ Sum.inr '' W)).ediam ≤ 2 := by
  obtain ⟨a₀, ha₀⟩ := hU
  obtain ⟨b₀, hb₀⟩ := hW
  let S : Set (A ⊕ B) := Sum.inl '' U ∪ Sum.inr '' W
  have hSne : S.Nonempty := ⟨.inl a₀, Or.inl ⟨a₀, ha₀, rfl⟩⟩
  have := hSne.to_subtype
  refine ⟨hSne, connected_and_ediam_le_two_iff.mpr ?_⟩
  rintro ⟨x, ⟨a₁, ha₁, rfl⟩ | ⟨b₁, hb₁, rfl⟩⟩ ⟨y, ⟨a₂, ha₂, rfl⟩ | ⟨b₂, hb₂, rfl⟩⟩
  · exact Or.inr (Or.inr ⟨⟨.inr b₀, Or.inr ⟨b₀, hb₀, rfl⟩⟩, hadj a₁ ha₁ b₀ hb₀,
      (hadj a₂ ha₂ b₀ hb₀).symm⟩)
  · exact Or.inr (Or.inl (hadj a₁ ha₁ b₂ hb₂))
  · exact Or.inr (Or.inl (hadj a₂ ha₂ b₁ hb₁).symm)
  · exact Or.inr (Or.inr ⟨⟨.inl a₀, Or.inl ⟨a₀, ha₀, rfl⟩⟩, (hadj a₀ ha₀ b₁ hb₁).symm,
      hadj a₀ ha₀ b₂ hb₂⟩)

private lemma not_adj_of_edist_eq_nat {V : Type*} {F : SimpleGraph V} {u x y : V} {dx dy : ℕ}
    (hx : F.edist u x = dx) (hy : F.edist u y = dy) (h : dx + 2 ≤ dy) : ¬ F.Adj x y := by
  intro hadj
  have htri : F.edist u y ≤ F.edist u x + 1 :=
    F.edist_triangle.trans (add_le_add_right (edist_le hadj.toWalk) _)
  rw [hx, hy] at htri
  have hle : dy ≤ dx + 1 := Nat.cast_le.mp htri
  omega

private lemma connected_labelGraph_completeBipartiteGraph_of_not_cover {A B : Type*}
    [Nonempty A] [Nonempty B]
    {C : (completeBipartiteGraph A B).EdgeLabeling (Fin 2)}
    (hnot : ¬ EdgeLabeling.HasMonoDiamCover C 2 3) (c : Fin 2) :
    (C.labelGraph c).Connected := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have : Nonempty (A ⊕ B) := ⟨.inl a₀⟩
  by_contra hnc
  let K : Set (A ⊕ B) := {w | (C.labelGraph c).Reachable (.inl a₀) w}
  have hK_ne_univ : K ≠ Set.univ := fun huniv ↦ hnc
    ((C.labelGraph c).connected_iff_exists_forall_reachable.mpr
      ⟨.inl a₀, fun w ↦ show w ∈ K from huniv ▸ Set.mem_univ w⟩)
  let A₁ : Set A := {a | .inl a ∈ K}
  let B₁ : Set B := {b | .inr b ∈ K}
  have ha₀ : a₀ ∈ A₁ := Reachable.refl _
  have hno_right : ∀ a ∈ A₁, ∀ b ∈ B₁ᶜ, (C.labelGraph (1 - c)).Adj (.inl a) (.inr b) := by
    intro a ha b hb
    exact (labelGraph_adj_or_sub_fin_two C c (by simp)).resolve_left fun hc ↦
      hb (ha.trans hc.reachable)
  have hno_left : ∀ a ∈ A₁ᶜ, ∀ b ∈ B₁, (C.labelGraph (1 - c)).Adj (.inl a) (.inr b) := by
    intro a ha b hb
    exact (labelGraph_adj_or_sub_fin_two C c (by simp)).resolve_left fun hc ↦
      ha (hb.trans hc.symm.reachable)
  by_cases hB₁ : B₁.Nonempty
  · by_cases hA₁c : A₁ᶜ.Nonempty
    · by_cases hB₁c : B₁ᶜ.Nonempty
      · obtain ⟨hS₁, hc₁, hd₁⟩ :=
          connected_and_ediam_le_two_induce_bipartite ⟨a₀, ha₀⟩ hB₁c hno_right
        obtain ⟨hS₂, hc₂, hd₂⟩ :=
          connected_and_ediam_le_two_induce_bipartite hA₁c hB₁ hno_left
        refine hnot (EdgeLabeling.hasMonoDiamCover_two_iff_exists_set.mpr
          ⟨Sum.inl '' A₁ ∪ Sum.inr '' B₁ᶜ, Sum.inl '' A₁ᶜ ∪ Sum.inr '' B₁, 1 - c, 1 - c,
            hS₁, hS₂, Set.eq_univ_of_forall ?_, hc₁, hd₁.trans (by decide), hc₂,
            hd₂.trans (by decide)⟩)
        rintro (a | b)
        · exact if ha : a ∈ A₁ then Or.inl (Or.inl ⟨a, ha, rfl⟩) else Or.inr (Or.inl ⟨a, ha, rfl⟩)
        · exact if hb : b ∈ B₁ then Or.inr (Or.inr ⟨b, hb, rfl⟩) else Or.inl (Or.inr ⟨b, hb, rfl⟩)
      · have hB₁_univ : B₁ = Set.univ :=
          Set.eq_univ_of_forall fun b ↦ by_contra fun hb ↦ hB₁c ⟨b, hb⟩
        obtain ⟨a₂, ha₂⟩ := hA₁c
        refine hnot (hasMonoDiamCover_two_three_completeBipartiteGraph_of_forall_get_eq
          (v := .inl a₂) (c := 1 - c) ?_)
        rintro (a | b) hw; · simp at hw
        · exact ((_root_.SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mp
            (hno_left a₂ ha₂ b (hB₁_univ ▸ Set.mem_univ b))).2
    · have hA₁_univ : A₁ = Set.univ :=
        Set.eq_univ_of_forall fun a ↦ by_contra fun ha ↦ hA₁c ⟨a, ha⟩
      have hB₁c : B₁ᶜ.Nonempty := Set.nonempty_compl.mpr fun hB₁_univ ↦ hK_ne_univ
        (Set.eq_univ_of_forall fun | .inl a => show a ∈ A₁ from hA₁_univ ▸ Set.mem_univ a
                                   | .inr b => show b ∈ B₁ from hB₁_univ ▸ Set.mem_univ b)
      obtain ⟨b₂, hb₂⟩ := hB₁c
      refine hnot (hasMonoDiamCover_two_three_completeBipartiteGraph_of_forall_get_eq
        (v := .inr b₂) (c := 1 - c) ?_)
      rintro (a | b) hw
      · exact ((_root_.SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mp
          (hno_right a (hA₁_univ ▸ Set.mem_univ a) b₂ hb₂).symm).2
      · simp at hw
  · have hB₁_empty : B₁ = ∅ := Set.not_nonempty_iff_eq_empty.mp hB₁
    refine hnot (hasMonoDiamCover_two_three_completeBipartiteGraph_of_forall_get_eq
      (v := .inl a₀) (c := 1 - c) ?_)
    rintro (a | b) hw; · simp at hw
    · exact ((_root_.SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mp
        (hno_right a₀ ha₀ b (by simp [hB₁_empty]))).2

/-- Bipartite diameter-4 dichotomy: in any `2`-edge-labeling of `completeBipartiteGraph A B` on
nonempty parts, either `EdgeLabeling.HasMonoDiamCover C 2 3` holds, or both monochromatic spanning
graphs `C.labelGraph 0` and `C.labelGraph 1` are connected of extended diameter exactly `4`. -/
theorem completeBipartiteGraph_hasMonoDiamCover_two_three_or_forall_ediam_eq_four
    {A B : Type*} [Nonempty A] [Nonempty B]
    (C : (completeBipartiteGraph A B).EdgeLabeling (Fin 2)) :
    EdgeLabeling.HasMonoDiamCover C 2 3 ∨
      ∀ c : Fin 2, (C.labelGraph c).Connected ∧ (C.labelGraph c).ediam = 4 := by
  classical
  refine or_iff_not_imp_left.mpr fun hnot c ↦ ?_
  have : Nonempty (A ⊕ B) := ⟨.inl (Classical.arbitrary A)⟩
  have hconn : (C.labelGraph c).Connected :=
    connected_labelGraph_completeBipartiteGraph_of_not_cover hnot c
  have hgt3 : ¬ (C.labelGraph c).ediam ≤ 3 := fun hle3 ↦
    hnot ((hasMonoDiamCover_one_of_connected_ediam_le hconn hle3).mono (by omega) le_rfl)
  have hle4 : (C.labelGraph c).ediam ≤ 4 := by
    by_contra hgt4
    rw [ediam_le_iff] at hgt4
    push Not at hgt4
    obtain ⟨u, w, huw⟩ := hgt4
    have huw_ne_top : (C.labelGraph c).edist u w ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hconn u w)
    have h5 : ((5 : ℕ) : ℕ∞) ≤ (C.labelGraph c).edist u w := by
      lift (C.labelGraph c).edist u w to ℕ using huw_ne_top with m hm
      have h4m : 4 < m := Nat.cast_lt.mp (show ((4 : ℕ) : ℕ∞) < (m : ℕ∞) from huw)
      exact Nat.cast_le.mpr (by omega)
    obtain ⟨v₅, hv₅⟩ := exists_edist_eq_of_le h5 huw_ne_top
    have hex5 : ∃ (a₅ : A) (b₅ : B),
        (C.labelGraph c).edist (.inl a₅) (.inr b₅) = ((5 : ℕ) : ℕ∞) := by
      rcases u with a | b <;> rcases v₅ with a' | b'
      · exact False.elim ((by decide : ¬ Even 5)
          (bipartite_even_of_edist_inl_inl C.labelGraph_le hv₅))
      · exact ⟨a, b', hv₅⟩
      · exact ⟨a', b, edist_comm.trans hv₅⟩
      · exact False.elim ((by decide : ¬ Even 5)
          (bipartite_even_of_edist_inr_inr C.labelGraph_le hv₅))
    obtain ⟨a₅, b₅, hd5⟩ := hex5
    obtain ⟨y₁, hy₁⟩ := exists_edist_eq_of_edist_eq hd5 (k := 1) (by omega)
    obtain ⟨x₄, hx₄⟩ := exists_edist_eq_of_edist_eq hd5 (k := 4) (by omega)
    rcases y₁ with a₁ | b₁
    · exact False.elim ((by decide : ¬ Even 1)
        (bipartite_even_of_edist_inl_inl C.labelGraph_le hy₁))
    rcases x₄ with a₄ | b₄
    · have hd0 : (C.labelGraph c).edist (.inl a₅) (.inl a₅) = ((0 : ℕ) : ℕ∞) := edist_self
      have h05_nadj : ¬ (C.labelGraph c).Adj (.inl a₅) (.inr b₅) :=
        not_adj_of_edist_eq_nat hd0 hd5 (by omega)
      have h05 : (C.labelGraph (1 - c)).Adj (.inl a₅) (.inr b₅) :=
        (labelGraph_adj_or_sub_fin_two C c (by simp)).resolve_left h05_nadj
      have h41_nadj : ¬ (C.labelGraph c).Adj (.inr b₁) (.inl a₄) :=
        not_adj_of_edist_eq_nat hy₁ hx₄ (by omega)
      have h41 : (C.labelGraph (1 - c)).Adj (.inl a₄) (.inr b₁) :=
        ((labelGraph_adj_or_sub_fin_two C c (by simp)).resolve_left h41_nadj).symm
      refine hnot (EdgeLabeling.hasMonoDiamCover_two_iff.mpr
        ⟨EdgeLabeling.monoDoubleStarSubgraph C (1 - c) h05,
          EdgeLabeling.monoDoubleStarSubgraph C (1 - c) h41, 1 - c, 1 - c,
          EdgeLabeling.isMonoSubgraphOf_monoDoubleStarSubgraph C _ h05,
          EdgeLabeling.connected_monoDoubleStarSubgraph C _ h05,
          EdgeLabeling.ediam_monoDoubleStarSubgraph_le_three C _ h05,
          EdgeLabeling.isMonoSubgraphOf_monoDoubleStarSubgraph C _ h41,
          EdgeLabeling.connected_monoDoubleStarSubgraph C _ h41,
          EdgeLabeling.ediam_monoDoubleStarSubgraph_le_three C _ h41, Set.eq_univ_of_forall ?_⟩)
      rintro (a | b)
      · have hfin : (C.labelGraph c).edist (.inl a₅) (.inl a) ≠ ⊤ :=
          edist_ne_top_iff_reachable.mpr (hconn _ _)
        lift (C.labelGraph c).edist (.inl a₅) (.inl a) to ℕ using hfin with da hda
        have hev : Even da := bipartite_even_of_edist_inl_inl C.labelGraph_le hda.symm
        by_cases hle2 : da ≤ 2
        · have hnadj : ¬ (C.labelGraph c).Adj (.inl a) (.inr b₅) :=
            not_adj_of_edist_eq_nat hda.symm hd5 (by omega)
          have hadj : (C.labelGraph (1 - c)).Adj (.inr b₅) (.inl a) :=
            ((labelGraph_adj_or_sub_fin_two C c (by simp)).resolve_left hnadj).symm
          exact Or.inl (by simp [EdgeLabeling.monoDoubleStarSubgraph_verts, hadj])
        · have hge4 : 4 ≤ da := by obtain ⟨k, rfl⟩ := hev; omega
          have hnadj : ¬ (C.labelGraph c).Adj (.inr b₁) (.inl a) :=
            not_adj_of_edist_eq_nat hy₁ hda.symm (by omega)
          have hadj : (C.labelGraph (1 - c)).Adj (.inr b₁) (.inl a) :=
            (labelGraph_adj_or_sub_fin_two C c (by simp)).resolve_left hnadj
          exact Or.inr (by simp [EdgeLabeling.monoDoubleStarSubgraph_verts, hadj])
      · have hfin : (C.labelGraph c).edist (.inl a₅) (.inr b) ≠ ⊤ :=
          edist_ne_top_iff_reachable.mpr (hconn _ _)
        lift (C.labelGraph c).edist (.inl a₅) (.inr b) to ℕ using hfin with db hdb
        have hodd : ¬ Even db := bipartite_not_even_of_edist_inl_inr C.labelGraph_le hdb.symm
        by_cases h1 : db ≤ 1
        · have hdb1 : db = 1 := by
            rcases Nat.eq_zero_or_pos db with rfl | hpos
            · exact False.elim (hodd Even.zero)
            · omega
          have hnadj : ¬ (C.labelGraph c).Adj (.inr b) (.inl a₄) :=
            not_adj_of_edist_eq_nat hdb.symm hx₄ (by omega)
          have hadj : (C.labelGraph (1 - c)).Adj (.inl a₄) (.inr b) :=
            ((labelGraph_adj_or_sub_fin_two C c (by simp)).resolve_left hnadj).symm
          exact Or.inr (by simp [EdgeLabeling.monoDoubleStarSubgraph_verts, hadj])
        · have hge3 : 3 ≤ db := by
            have : db ≠ 2 := fun h2 ↦ hodd (h2 ▸ by decide)
            omega
          have hnadj : ¬ (C.labelGraph c).Adj (.inl a₅) (.inr b) :=
            not_adj_of_edist_eq_nat hd0 hdb.symm (by omega)
          have hadj : (C.labelGraph (1 - c)).Adj (.inl a₅) (.inr b) :=
            (labelGraph_adj_or_sub_fin_two C c (by simp)).resolve_left hnadj
          exact Or.inl (by simp [EdgeLabeling.monoDoubleStarSubgraph_verts, hadj])
    · exact False.elim (bipartite_not_even_of_edist_inl_inr C.labelGraph_le hx₄ (by decide))
  refine ⟨hconn, ?_⟩
  lift (C.labelGraph c).ediam to ℕ using (hle4.trans_lt (ENat.natCast_lt_top 4)).ne with d hd
  have hd4 : d ≤ 4 := Nat.cast_le.mp (show (d : ℕ∞) ≤ ((4 : ℕ) : ℕ∞) from hle4)
  have hd3 : ¬ d ≤ 3 := fun h ↦ hgt3 (Nat.cast_le.mpr h)
  exact congrArg Nat.cast (by omega : d = 4)

/-- Every complete bipartite graph on nonempty parts `A` and `B` satisfies
`diameterCoverNumber (completeBipartiteGraph A B) 2 2 ≤ 4`. -/
theorem diameterCoverNumber_completeBipartiteGraph_two_two_le_four {A B : Type*}
    [Nonempty A] [Nonempty B] :
    diameterCoverNumber (completeBipartiteGraph A B) 2 2 ≤ 4 := by
  rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, diameterCoverNumber_le_natCast_iff]
  intro C
  rcases completeBipartiteGraph_hasMonoDiamCover_two_three_or_forall_ediam_eq_four C with h3 | h4
  · exact h3.mono le_rfl (by omega)
  · have : Nonempty (A ⊕ B) := ⟨.inl (Classical.arbitrary A)⟩
    exact (hasMonoDiamCover_one_of_connected_ediam_le (h4 0).1 (h4 0).2.le).mono (by omega) le_rfl

/-- Milićević's upper bound for `2`-colored complete bipartite graphs on nonempty parts:
`diameterCoverNumber (completeBipartiteGraph A B) 2 2 ≤ 9`. -/
theorem diameterCoverNumber_completeBipartiteGraph_two_two_le_nine {A B : Type*}
    [Nonempty A] [Nonempty B] :
    diameterCoverNumber (completeBipartiteGraph A B) 2 2 ≤ 9 :=
  diameterCoverNumber_completeBipartiteGraph_two_two_le_four.trans (by decide)

end BipartiteDichotomy

section BipartiteLowerBound

private lemma bipartite_adj_of_ediam_induce_le_two {A B : Type*} {F : SimpleGraph (A ⊕ B)}
    (hle : F ≤ completeBipartiteGraph A B) {S : Set (A ⊕ B)} (hd : (F.induce S).ediam ≤ 2)
    {a : A} (ha : Sum.inl a ∈ S) {b : B} (hb : Sum.inr b ∈ S) :
    F.Adj (.inl a) (.inr b) := by
  have hdist : (F.induce S).edist ⟨.inl a, ha⟩ ⟨.inr b, hb⟩ ≤ 2 := edist_le_ediam.trans hd
  rcases edist_le_two_iff.mp hdist with heq | hadj | ⟨⟨w, hw⟩, h1, h2⟩
  · cases heq
  · exact hadj
  · rcases w with a' | b'
    · exact False.elim (by simpa using hle h1)
    · exact False.elim (by simpa using hle h2)

private lemma bipartite_subsingleton_of_connected_no_left {A B : Type*} {F : SimpleGraph (A ⊕ B)}
    (hle : F ≤ completeBipartiteGraph A B) {S : Set (A ⊕ B)}
    (hc : (F.induce S).Connected) (hno : ∀ a : A, Sum.inl a ∉ S) :
    S.Subsingleton := by
  intro x hx y hy
  obtain ⟨p⟩ := hc ⟨x, hx⟩ ⟨y, hy⟩
  match p with
  | .nil => rfl
  | .cons (v := z) hadj _ =>
    rcases x with a | b
    · exact False.elim (hno a hx)
    · rcases z with ⟨a' | b', hz⟩
      · exact False.elim (hno a' hz)
      · have hbip := hle hadj
        simp at hbip

private def k34ColorPair : Fin 3 ⊕ Fin 4 → Fin 3 ⊕ Fin 4 → Fin 2
  | .inl a, .inr b => if b.val < 3 ∧ a.val ≠ b.val then 1 else 0
  | .inr b, .inl a => if b.val < 3 ∧ a.val ≠ b.val then 1 else 0
  | _, _ => 0

private def k34Labeling : (completeBipartiteGraph (Fin 3) (Fin 4)).EdgeLabeling (Fin 2) :=
  _root_.SimpleGraph.EdgeLabeling.mk (fun x y _ ↦ k34ColorPair x y) fun x y _ ↦ by
    rcases x with a | b <;> rcases y with a' | b' <;> rfl

private lemma k34Labeling_adj_zero_iff {a : Fin 3} {b : Fin 4} :
    (k34Labeling.labelGraph 0).Adj (.inl a) (.inr b) ↔ b.val = 3 ∨ a.val = b.val := by
  rw [_root_.SimpleGraph.EdgeLabeling.labelGraph_adj]
  have hG : (completeBipartiteGraph (Fin 3) (Fin 4)).Adj (.inl a) (.inr b) := by simp
  refine ⟨fun ⟨h, h0⟩ ↦ ?_, fun h ↦ ⟨hG, ?_⟩⟩
  · change k34Labeling.get (.inl a) (.inr b) h = 0 at h0
    rw [k34Labeling, _root_.SimpleGraph.EdgeLabeling.get_mk, k34ColorPair] at h0
    split_ifs at h0 with hcond
    · exact absurd h0 (by decide)
    · have := b.2; omega
  · change k34Labeling.get (.inl a) (.inr b) hG = 0
    rw [k34Labeling, _root_.SimpleGraph.EdgeLabeling.get_mk, k34ColorPair, ite_eq_right_iff]
    rintro ⟨hb3, hne⟩
    rcases h with hb | hab
    · omega
    · exact False.elim (hne hab)

private lemma k34Labeling_adj_one_iff {a : Fin 3} {b : Fin 4} :
    (k34Labeling.labelGraph 1).Adj (.inl a) (.inr b) ↔ b.val < 3 ∧ a.val ≠ b.val := by
  rw [_root_.SimpleGraph.EdgeLabeling.labelGraph_adj]
  have hG : (completeBipartiteGraph (Fin 3) (Fin 4)).Adj (.inl a) (.inr b) := by simp
  refine ⟨fun ⟨h, h1⟩ ↦ ?_, fun h ↦ ⟨hG, ?_⟩⟩
  · change k34Labeling.get (.inl a) (.inr b) h = 1 at h1
    rw [k34Labeling, _root_.SimpleGraph.EdgeLabeling.get_mk, k34ColorPair] at h1
    split_ifs at h1 with hcond
    · exact hcond
    · exact absurd h1 (by decide)
  · change k34Labeling.get (.inl a) (.inr b) hG = 1
    rw [k34Labeling, _root_.SimpleGraph.EdgeLabeling.get_mk, k34ColorPair]
    exact ite_eq_left_iff.mpr fun hc ↦ False.elim (hc h)

private lemma k34_blue_structure {S : Set (Fin 3 ⊕ Fin 4)}
    (hc : ((k34Labeling.labelGraph 0).induce S).Connected)
    (hd : ((k34Labeling.labelGraph 0).induce S).ediam ≤ 2) :
    (∀ i : Fin 3, Sum.inr i.castSucc ∉ S) ∨
      ∃ i : Fin 3, S ⊆ {.inl i, .inr i.castSucc, .inr 3} := by
  by_cases hex : ∃ i : Fin 3, Sum.inr i.castSucc ∈ S
  · obtain ⟨i, hi⟩ := hex
    refine Or.inr ⟨i, fun x hx ↦ ?_⟩
    by_cases hleft : ∃ a : Fin 3, Sum.inl a ∈ S
    · obtain ⟨a₀, ha₀⟩ := hleft
      have hai : a₀ = i := by
        have hadj := bipartite_adj_of_ediam_induce_le_two k34Labeling.labelGraph_le hd ha₀ hi
        have h := k34Labeling_adj_zero_iff.mp hadj
        ext; have := i.2; simp at h; omega
      subst hai
      rcases x with a | b
      · have hadj := bipartite_adj_of_ediam_induce_le_two k34Labeling.labelGraph_le hd hx hi
        have h := k34Labeling_adj_zero_iff.mp hadj
        have haeq : a = a₀ := Fin.ext (by have := a₀.2; simp at h; omega)
        subst haeq; simp
      · have hadj := bipartite_adj_of_ediam_induce_le_two k34Labeling.labelGraph_le hd ha₀ hx
        rcases k34Labeling_adj_zero_iff.mp hadj with hb3 | hab
        · have hbeq : b = 3 := Fin.ext hb3
          subst hbeq; simp
        · have hbeq : b = a₀.castSucc := Fin.ext hab.symm
          subst hbeq; simp
    · push Not at hleft
      have hsub := bipartite_subsingleton_of_connected_no_left k34Labeling.labelGraph_le hc hleft
      have hxeq : x = .inr i.castSucc := hsub hx hi
      subst hxeq; simp
  · push Not at hex
    exact Or.inl hex

private lemma k34_red_not_all_three {S : Set (Fin 3 ⊕ Fin 4)}
    (hc : ((k34Labeling.labelGraph 1).induce S).Connected)
    (hd : ((k34Labeling.labelGraph 1).induce S).ediam ≤ 2) :
    ¬ ∀ i : Fin 3, Sum.inr i.castSucc ∈ S := by
  intro hall
  have hno_left : ∀ a : Fin 3, Sum.inl a ∉ S := fun a ha ↦ by
    have hadj := bipartite_adj_of_ediam_induce_le_two k34Labeling.labelGraph_le hd ha (hall a)
    exact (k34Labeling_adj_one_iff.mp hadj).2 rfl
  have hsub := bipartite_subsingleton_of_connected_no_left k34Labeling.labelGraph_le hc hno_left
  have h01 : (Sum.inr (0 : Fin 3).castSucc : Fin 3 ⊕ Fin 4) = Sum.inr (1 : Fin 3).castSucc :=
    hsub (hall 0) (hall 1)
  exact absurd h01 (by decide)

private lemma k34_red_card_le_three {S : Set (Fin 3 ⊕ Fin 4)}
    (hc : ((k34Labeling.labelGraph 1).induce S).Connected)
    (hd : ((k34Labeling.labelGraph 1).induce S).ediam ≤ 2) :
    S.ncard ≤ 3 := by
  by_cases h3 : Sum.inr 3 ∈ S
  · have hsub : S ⊆ {.inr 3} := by
      intro x hx
      obtain ⟨p⟩ := hc ⟨.inr 3, h3⟩ ⟨x, hx⟩
      match p with
      | .nil => exact Set.mem_singleton _
      | .cons (v := z) hadj _ =>
        rcases z with ⟨a | b, hz⟩
        · have h1 := k34Labeling_adj_one_iff.mp
            (show (k34Labeling.labelGraph 1).Adj (.inl a) (.inr 3) from hadj.symm)
          simp at h1
        · have hbip := k34Labeling.labelGraph_le hadj
          simp at hbip
    exact (Set.ncard_le_ncard hsub).trans (by simp)
  · have hpair : ∀ i : Fin 3, ¬ (Sum.inl i ∈ S ∧ Sum.inr i.castSucc ∈ S) := by
      rintro i ⟨hl, hr⟩
      have hadj := bipartite_adj_of_ediam_induce_le_two k34Labeling.labelGraph_le hd hl hr
      exact (k34Labeling_adj_one_iff.mp hadj).2 rfl
    let P : Fin 3 → Set (Fin 3 ⊕ Fin 4) := fun i ↦ {Sum.inl i, Sum.inr i.castSucc}
    have hcov : S ⊆ (P 0 ∩ S) ∪ (P 1 ∩ S) ∪ (P 2 ∩ S) := by
      intro x hx
      rcases x with a | b
      · fin_cases a
        · exact Or.inl (Or.inl ⟨Or.inl rfl, hx⟩)
        · exact Or.inl (Or.inr ⟨Or.inl rfl, hx⟩)
        · exact Or.inr ⟨Or.inl rfl, hx⟩
      · fin_cases b
        · exact Or.inl (Or.inl ⟨Or.inr rfl, hx⟩)
        · exact Or.inl (Or.inr ⟨Or.inr rfl, hx⟩)
        · exact Or.inr ⟨Or.inr rfl, hx⟩
        · exact False.elim (h3 hx)
    have hcardP : ∀ i : Fin 3, (P i ∩ S).ncard ≤ 1 := fun i ↦ by
      rw [Set.ncard_le_one_iff_subsingleton]
      rintro x ⟨hxP, hxS⟩ y ⟨hyP, hyS⟩
      rcases hxP with rfl | rfl <;> rcases hyP with rfl | rfl
      · rfl
      · exact False.elim (hpair i ⟨hxS, hyS⟩)
      · exact False.elim (hpair i ⟨hyS, hxS⟩)
      · rfl
    calc S.ncard
      _ ≤ ((P 0 ∩ S) ∪ (P 1 ∩ S) ∪ (P 2 ∩ S)).ncard := Set.ncard_le_ncard hcov
      _ ≤ ((P 0 ∩ S) ∪ (P 1 ∩ S)).ncard + (P 2 ∩ S).ncard := Set.ncard_union_le _ _
      _ ≤ (P 0 ∩ S).ncard + (P 1 ∩ S).ncard + (P 2 ∩ S).ncard :=
        Nat.add_le_add_right (Set.ncard_union_le _ _) _
      _ ≤ 1 + 1 + 1 := Nat.add_le_add (Nat.add_le_add (hcardP 0) (hcardP 1)) (hcardP 2)
      _ = 3 := rfl

private lemma k34_piece_not_all_three {S : Set (Fin 3 ⊕ Fin 4)} {c : Fin 2}
    (hc : ((k34Labeling.labelGraph c).induce S).Connected)
    (hd : ((k34Labeling.labelGraph c).induce S).ediam ≤ 2) :
    ¬ ∀ i : Fin 3, Sum.inr i.castSucc ∈ S := by
  fin_cases c
  · intro hall
    rcases k34_blue_structure hc hd with hno | ⟨i, hsub⟩
    · exact hno 0 (hall 0)
    · fin_cases i
      · have := hsub (hall 1); simp at this
      · have := hsub (hall 0); simp at this
      · have := hsub (hall 0); simp at this
  · exact k34_red_not_all_three hc hd

private lemma k34_piece_card_le_three_of_exists_inr {S : Set (Fin 3 ⊕ Fin 4)} {c : Fin 2}
    (hc : ((k34Labeling.labelGraph c).induce S).Connected)
    (hd : ((k34Labeling.labelGraph c).induce S).ediam ≤ 2)
    (hex : ∃ i : Fin 3, Sum.inr i.castSucc ∈ S) :
    S.ncard ≤ 3 := by
  fin_cases c
  · rcases k34_blue_structure hc hd with hno | ⟨i, hsub⟩
    · obtain ⟨i, hi⟩ := hex; exact False.elim (hno i hi)
    · refine (Set.ncard_le_ncard hsub).trans ?_
      have h1 := Set.ncard_insert_le (Sum.inl i)
        ({Sum.inr i.castSucc, Sum.inr 3} : Set (Fin 3 ⊕ Fin 4))
      have h2 := Set.ncard_insert_le (Sum.inr i.castSucc) ({Sum.inr 3} : Set (Fin 3 ⊕ Fin 4))
      rw [Set.ncard_singleton] at h2
      omega
  · exact k34_red_card_le_three hc hd

private lemma natCast_succ_le_diameterCoverNumber_of_exists {V : Type*} {G : SimpleGraph V}
    {r t d : ℕ} (h : ∃ C : G.EdgeLabeling (Fin r), ¬ EdgeLabeling.HasMonoDiamCover C t d) :
    ((d + 1 : ℕ) : ℕ∞) ≤ diameterCoverNumber G r t := by
  by_contra! hlt
  obtain ⟨d', hd'⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
  rw [← hd'] at hlt
  have hle : d' ≤ d := Nat.le_of_lt_succ (Nat.cast_lt.mp hlt)
  obtain ⟨C, hC⟩ := h
  exact hC (((diameterCoverNumber_le_natCast_iff.mp hd'.symm.le) C).mono le_rfl hle)

/-- Lower bound for `completeBipartiteGraph (Fin 3) (Fin 4)`: covering all `7` vertices under every
`2`-edge-labeling by `2` monochromatic connected subgraphs requires diameter at least `3`. -/
theorem three_le_diameterCoverNumber_completeBipartiteGraph_three_four :
    3 ≤ diameterCoverNumber (completeBipartiteGraph (Fin 3) (Fin 4)) 2 2 := by
  refine natCast_succ_le_diameterCoverNumber_of_exists (d := 2) ⟨k34Labeling, fun hcov ↦ ?_⟩
  obtain ⟨S₁, S₂, c₁, c₂, _, _, hunion, hc₁, hd₁, hc₂, hd₂⟩ :=
    EdgeLabeling.hasMonoDiamCover_two_iff_exists_set.mp hcov
  have hex₁ : ∃ i : Fin 3, Sum.inr i.castSucc ∈ S₁ := by
    by_contra! hno₁
    refine k34_piece_not_all_three hc₂ hd₂ fun i ↦ ?_
    rcases (hunion.symm ▸ Set.mem_univ (Sum.inr i.castSucc) : Sum.inr i.castSucc ∈ S₁ ∪ S₂) with
      h1 | h2
    · exact False.elim (hno₁ i h1)
    · exact h2
  have hex₂ : ∃ i : Fin 3, Sum.inr i.castSucc ∈ S₂ := by
    by_contra! hno₂
    refine k34_piece_not_all_three hc₁ hd₁ fun i ↦ ?_
    rcases (hunion.symm ▸ Set.mem_univ (Sum.inr i.castSucc) : Sum.inr i.castSucc ∈ S₁ ∪ S₂) with
      h1 | h2
    · exact h1
    · exact False.elim (hno₂ i h2)
  have hcard1 := k34_piece_card_le_three_of_exists_inr hc₁ hd₁ hex₁
  have hcard2 := k34_piece_card_le_three_of_exists_inr hc₂ hd₂ hex₂
  have huniv : (Set.univ : Set (Fin 3 ⊕ Fin 4)).ncard = 7 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide
  have hle6 : (Set.univ : Set (Fin 3 ⊕ Fin 4)).ncard ≤ 6 := by
    rw [← hunion]
    exact (Set.ncard_union_le S₁ S₂).trans (by omega)
  omega

/-- For all `3 ≤ m` and `4 ≤ n`, the `2`-color `2`-piece diameter cover number of
`completeBipartiteGraph (Fin m) (Fin n)` satisfies
`3 ≤ diameterCoverNumber (completeBipartiteGraph (Fin m) (Fin n)) 2 2 ≤ 4`. -/
theorem three_le_and_le_four_diameterCoverNumber_completeBipartiteGraph {m n : ℕ}
    (hm : 3 ≤ m) (hn : 4 ≤ n) :
    3 ≤ diameterCoverNumber (completeBipartiteGraph (Fin m) (Fin n)) 2 2 ∧
      diameterCoverNumber (completeBipartiteGraph (Fin m) (Fin n)) 2 2 ≤ 4 := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨three_le_diameterCoverNumber_completeBipartiteGraph_three_four.trans ?_,
    diameterCoverNumber_completeBipartiteGraph_two_two_le_four⟩
  let f : Fin m ⊕ Fin n → Fin 3 ⊕ Fin 4 :=
    Sum.map (fun a : Fin m ↦ ⟨min a.1 2, by omega⟩) (fun b : Fin n ↦ ⟨min b.1 3, by omega⟩)
  let g : Fin 3 ⊕ Fin 4 → Fin m ⊕ Fin n := Sum.map (Fin.castLE hm) (Fin.castLE hn)
  have hfg : Function.LeftInverse f g := by
    rintro (a | b)
    · refine congrArg Sum.inl (Fin.ext ?_)
      change min a.1 2 = a.1; have := a.2; omega
    · refine congrArg Sum.inr (Fin.ext ?_)
      change min b.1 3 = b.1; have := b.2; omega
  exact diameterCoverNumber_le_of_retraction f g hfg
    (by rintro (a₁ | b₁) (a₂ | b₂) hadj _ <;> simp [f] at hadj ⊢) (by omega) 2

/-- Symmetric lower and upper bounds for `4 ≤ m` and `3 ≤ n`:
`3 ≤ diameterCoverNumber (completeBipartiteGraph (Fin m) (Fin n)) 2 2 ≤ 4`. -/
theorem three_le_and_le_four_diameterCoverNumber_completeBipartiteGraph_symm {m n : ℕ}
    (hm : 4 ≤ m) (hn : 3 ≤ n) :
    3 ≤ diameterCoverNumber (completeBipartiteGraph (Fin m) (Fin n)) 2 2 ∧
      diameterCoverNumber (completeBipartiteGraph (Fin m) (Fin n)) 2 2 ≤ 4 := by
  let iso : completeBipartiteGraph (Fin m) (Fin n) ≃g completeBipartiteGraph (Fin n) (Fin m) :=
    { toEquiv := Equiv.sumComm (Fin m) (Fin n)
      map_rel_iff' := by rintro (a | b) (c | d) <;> simp }
  rw [Iso.diameterCoverNumber_eq iso 2 2]
  exact three_le_and_le_four_diameterCoverNumber_completeBipartiteGraph hn hm

end BipartiteLowerBound

/-! ### Three- and four-colored complete graphs -/

section ThreeColoredCompleteUpperBound

private lemma connected_and_ediam_le_four_of_exists_edist_le_two {X : Type*} {F : SimpleGraph X}
    (z : X) (hz : ∀ x : X, F.edist z x ≤ 2) :
    F.Connected ∧ F.ediam ≤ 4 := by
  have : Nonempty X := ⟨z⟩
  have hd : F.ediam ≤ 4 := ediam_le_of_edist_le fun x y ↦ by
    calc F.edist x y
      _ ≤ F.edist x z + F.edist z y := F.edist_triangle
      _ = F.edist z x + F.edist z y := by rw [edist_comm]
      _ ≤ 2 + 2 := add_le_add (hz x) (hz y)
      _ = 4 := by decide
  exact ⟨F.connected_of_ediam_ne_top (hd.trans_lt (ENat.natCast_lt_top 4)).ne, hd⟩

private lemma fin_three_other_colors {c₁ : Fin 3} (hc₁ : c₁ ≠ 0) :
    ∃ c₂ : Fin 3, c₂ ≠ 0 ∧ c₂ ≠ c₁ ∧ ∀ k : Fin 3, k = 0 ∨ k = c₁ ∨ k = c₂ := by
  fin_cases c₁
  · exact False.elim (hc₁ rfl)
  · refine ⟨2, by decide, by decide, fun k ↦ ?_⟩
    fin_cases k <;> simp
  · refine ⟨1, by decide, by decide, fun k ↦ ?_⟩
    fin_cases k <;> simp

private lemma connected_and_ediam_le_three_of_double_star_induce {V : Type*} {F : SimpleGraph V}
    {W W₁ W₄ : Set V} (hW : W = W₁ ∪ W₄) {a₀ b₀ : V} (ha₀ : a₀ ∈ W₁) (hb₀ : b₀ ∈ W₄)
    (hadj_a₀ : ∀ b ∈ W₄, F.Adj a₀ b) (hadj_b₀ : ∀ a ∈ W₁, F.Adj a b₀) :
    (F.induce W).Connected ∧ (F.induce W).ediam ≤ 3 := by
  have haW : a₀ ∈ W := hW ▸ Or.inl ha₀
  have hbW : b₀ ∈ W := hW ▸ Or.inr hb₀
  let u₀ : W := ⟨a₀, haW⟩
  let v₀ : W := ⟨b₀, hbW⟩
  have : Nonempty W := ⟨u₀⟩
  have huv : (F.induce W).Adj u₀ v₀ := hadj_a₀ b₀ hb₀
  have hor : ∀ z : W, (F.induce W).Adj u₀ z ∨ (F.induce W).Adj v₀ z := by
    rintro ⟨z, hz⟩
    rcases (hW ▸ hz : z ∈ W₁ ∪ W₄) with hz1 | hz4
    · exact Or.inr (hadj_b₀ z hz1).symm
    · exact Or.inl (hadj_a₀ z hz4)
  rw [connected_and_ediam_le_three_iff]
  intro x y
  rcases hor x with hux | hvx <;> rcases hor y with huy | hvy
  · exact Or.inr (Or.inr (Or.inl ⟨u₀, hux.symm, huy⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u₀, v₀, hux.symm, huv, hvy⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨v₀, u₀, hvx.symm, huv.symm, huy⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨v₀, hvx.symm, hvy⟩))

private lemma connected_and_ediam_le_four_of_two_stars_cross {V : Type*} {F : SimpleGraph V}
    {u v : V} {W W₁ W₄ : Set V} (hW₁ : W₁.Nonempty) (hW₄ : W₄.Nonempty)
    (hW : W = W₁ ∪ W₄) (hv : ∀ a ∈ W₁, F.Adj v a) (hu : ∀ b ∈ W₄, F.Adj u b)
    (hcross : ∀ a ∈ W₁, ∀ b ∈ W₄, (∃ b' ∈ W₄, F.Adj a b') ∨ ∃ a' ∈ W₁, F.Adj a' b) :
    (F.induce ({u, v} ∪ W)).Connected ∧ (F.induce ({u, v} ∪ W)).ediam ≤ 4 := by
  let S₂ : Set V := {u, v} ∪ W
  let F₂ := F.induce S₂
  have huS₂ : u ∈ S₂ := Or.inl (Or.inl rfl)
  have hvS₂ : v ∈ S₂ := Or.inl (Or.inr rfl)
  let u' : S₂ := ⟨u, huS₂⟩
  let v' : S₂ := ⟨v, hvS₂⟩
  have : Nonempty S₂ := ⟨u'⟩
  obtain ⟨a₁, ha₁⟩ := hW₁
  obtain ⟨b₁, hb₁⟩ := hW₄
  have hex : ∃ a ∈ W₁, ∃ b ∈ W₄, F.Adj a b := by
    rcases hcross a₁ ha₁ b₁ hb₁ with ⟨b', hb', h⟩ | ⟨a', ha', h⟩
    · exact ⟨a₁, ha₁, b', hb', h⟩
    · exact ⟨a', ha', b₁, hb₁, h⟩
  obtain ⟨aS, haS, bS, hbS, habS⟩ := hex
  let aS' : S₂ := ⟨aS, Or.inr (hW ▸ Or.inl haS)⟩
  let bS' : S₂ := ⟨bS, Or.inr (hW ▸ Or.inr hbS)⟩
  have hv_adj : F₂.Adj v' aS' := hv aS haS
  have hab_adj : F₂.Adj aS' bS' := habS
  have hu_adj : F₂.Adj bS' u' := (hu bS hbS).symm
  have hvu3 : F₂.edist v' u' ≤ 3 :=
    (Walk.cons hv_adj (.cons hab_adj (.cons hu_adj .nil))).edist_le
  have hside : ∀ z : S₂, (z = v' ∨ z.1 ∈ W₁) ∨ (z = u' ∨ z.1 ∈ W₄) := by
    rintro ⟨z, (rfl | rfl) | hzW⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Or.inl rfl)
    · rcases (hW ▸ hzW : z ∈ W₁ ∪ W₄) with hz1 | hz4
      · exact Or.inl (Or.inr hz1)
      · exact Or.inr (Or.inr hz4)
  have hle1_v : ∀ z : S₂, z = v' ∨ z.1 ∈ W₁ → F₂.edist v' z ≤ 1 := by
    rintro z (rfl | hz1); · simp
    · exact edist_le (show F₂.Adj v' z from hv z.1 hz1).toWalk
  have hle1_u : ∀ z : S₂, z = u' ∨ z.1 ∈ W₄ → F₂.edist u' z ≤ 1 := by
    rintro z (rfl | hz4); · simp
    · exact edist_le (show F₂.Adj u' z from hu z.1 hz4).toWalk
  have hpair : ∀ x y : S₂, x = v' ∨ x.1 ∈ W₁ → y = u' ∨ y.1 ∈ W₄ → F₂.edist x y ≤ 4 := by
    intro x y hxv hyu
    rcases hxv with rfl | hx1
    · exact F₂.edist_triangle.trans ((add_le_add hvu3 (hle1_u y hyu)).trans (by decide))
    · rcases hyu with rfl | hy4
      · have hxv1 : F₂.edist x v' ≤ 1 := edist_comm.trans_le (hle1_v x (Or.inr hx1))
        exact F₂.edist_triangle.trans ((add_le_add hxv1 hvu3).trans (by decide))
      · rcases hcross x.1 hx1 y.1 hy4 with ⟨b', hb', hxb'⟩ | ⟨a', ha', ha'y⟩
        · let b'' : S₂ := ⟨b', Or.inr (hW ▸ Or.inr hb')⟩
          have h1 : F₂.Adj x b'' := hxb'
          have h2 : F₂.Adj b'' u' := (hu b' hb').symm
          have h3 : F₂.Adj u' y := hu y.1 hy4
          exact (Walk.cons h1 (.cons h2 (.cons h3 .nil))).edist_le.trans (Nat.cast_le.mpr (by simp))
        · let a'' : S₂ := ⟨a', Or.inr (hW ▸ Or.inl ha')⟩
          have h1 : F₂.Adj x v' := (hv x.1 hx1).symm
          have h2 : F₂.Adj v' a'' := hv a' ha'
          have h3 : F₂.Adj a'' y := ha'y
          exact (Walk.cons h1 (.cons h2 (.cons h3 .nil))).edist_le.trans (Nat.cast_le.mpr (by simp))
  have hd : F₂.ediam ≤ 4 := ediam_le_of_edist_le fun x y ↦ by
    rcases hside x with hxv | hxu <;> rcases hside y with hyv | hyu
    · have hxv1 : F₂.edist x v' ≤ 1 := edist_comm.trans_le (hle1_v x hxv)
      exact F₂.edist_triangle.trans ((add_le_add hxv1 (hle1_v y hyv)).trans (by decide))
    · exact hpair x y hxv hyu
    · exact edist_comm.trans_le (hpair y x hyv hxu)
    · have hxu1 : F₂.edist x u' ≤ 1 := edist_comm.trans_le (hle1_u x hxu)
      exact F₂.edist_triangle.trans ((add_le_add hxu1 (hle1_u y hyu)).trans (by decide))
  exact ⟨F₂.connected_of_ediam_ne_top (hd.trans_lt (ENat.natCast_lt_top 4)).ne, hd⟩

private lemma hasMonoDiamCover_top_of_not_connected {V : Type*} [Nonempty V]
    {C : (⊤ : SimpleGraph V).EdgeLabeling (Fin 3)} {c : Fin 3}
    (hnc : ¬ (C.labelGraph c).Connected) :
    EdgeLabeling.HasMonoDiamCover C 2 4 := by
  let v₀ : V := Classical.arbitrary V
  let S : Set V := {w | (C.labelGraph c).Reachable v₀ w}
  have hS : S.Nonempty := ⟨v₀, Reachable.refl v₀⟩
  have hSc : Sᶜ.Nonempty := by
    rw [Set.nonempty_compl]
    intro huniv
    exact hnc ((C.labelGraph c).connected_iff_exists_forall_reachable.mpr
      ⟨v₀, fun w ↦ show w ∈ S from huniv ▸ Set.mem_univ w⟩)
  have hcomp : (⊤ : SimpleGraph V).IsCompleteBetween S Sᶜ :=
    fun x hx y hy hxy ↦ hy (hxy ▸ hx)
  have := hS.to_subtype
  have := hSc.to_subtype
  let C₀ := C.pullback (completeBipartiteComplHom hcomp)
  let f : Fin 3 → Fin 2 := fun k ↦ if k = c + 1 then 0 else 1
  let g : Fin 2 → Fin 3 := fun i ↦ if i = 0 then c + 1 else c + 2
  have hcov_bip : EdgeLabeling.HasMonoDiamCover (C₀.compRight f) 2 4 :=
    (diameterCoverNumber_le_natCast_iff.mp
      diameterCoverNumber_completeBipartiteGraph_two_two_le_four) (C₀.compRight f)
  have hgf : (C₀.compRight f).compRight g = C₀ := by
    refine _root_.SimpleGraph.EdgeLabeling.ext_get fun x y hadj ↦ ?_
    have hnec : C₀.get x y hadj ≠ c := by
      intro heq
      rcases x with ⟨s, hs⟩ | ⟨t, ht⟩ <;> rcases y with ⟨s', hs'⟩ | ⟨t', ht'⟩
      · simp at hadj
      · have hlbl : (C.labelGraph c).Adj s t' :=
          (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj s t').mpr ⟨hcomp hs ht', heq⟩
        exact ht' (hs.trans hlbl.reachable)
      · have hlbl : (C.labelGraph c).Adj t s' :=
          (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj t s').mpr ⟨(hcomp hs' ht).symm, heq⟩
        exact ht (hs'.trans hlbl.symm.reachable)
      · simp at hadj
    change g (f (C₀.get x y hadj)) = C₀.get x y hadj
    have hk : C₀.get x y hadj = c + 1 ∨ C₀.get x y hadj = c + 2 := by
      generalize C₀.get x y hadj = k at hnec ⊢
      fin_cases c <;> fin_cases k <;> simp_all
    rcases hk with hk1 | hk2
    · simp [f, g, hk1]
    · simp [f, g, hk2]
  have hcov0 : EdgeLabeling.HasMonoDiamCover C₀ 2 4 := hgf ▸ hcov_bip.compRight g
  exact hasMonoDiamCover_of_completeBetween_pullback hcomp hcov0

private lemma hasMonoDiamCover_doubleStar_and_star {V K : Type*} [Nonempty V] {G : SimpleGraph V}
    (C : G.EdgeLabeling K) {c₁ : K} (c₂ : K) {u v : V} (w : V) (huv : (C.labelGraph c₁).Adj u v)
    (hcov : (EdgeLabeling.monoDoubleStarSubgraph C c₁ huv).verts ∪
      (EdgeLabeling.monoStarSubgraph C c₂ w).verts = Set.univ) :
    EdgeLabeling.HasMonoDiamCover C 2 4 :=
  EdgeLabeling.hasMonoDiamCover_two_iff.mpr
    ⟨EdgeLabeling.monoDoubleStarSubgraph C c₁ huv, EdgeLabeling.monoStarSubgraph C c₂ w, c₁, c₂,
      EdgeLabeling.isMonoSubgraphOf_monoDoubleStarSubgraph C c₁ huv,
      EdgeLabeling.connected_monoDoubleStarSubgraph C c₁ huv,
      (EdgeLabeling.ediam_monoDoubleStarSubgraph_le_three C c₁ huv).trans (by decide),
      EdgeLabeling.isMonoSubgraphOf_monoStarSubgraph C c₂ w,
      EdgeLabeling.connected_monoStarSubgraph C c₂ w,
      (EdgeLabeling.ediam_monoStarSubgraph_le_two C c₂ w).trans (by decide), hcov⟩

private lemma hasMonoDiamCover_top_of_w_split {V : Type*} [Nonempty V]
    {C : (⊤ : SimpleGraph V).EdgeLabeling (Fin 3)} {c₁ c₂ : Fin 3} {u v : V}
    (huv_c₁ : (C.labelGraph c₁).Adj u v)
    (hH₁_ind : (EdgeLabeling.monoDoubleStarSubgraph C c₁ huv_c₁).verts.Nonempty ∧
      ((C.labelGraph c₁).induce
        (EdgeLabeling.monoDoubleStarSubgraph C c₁ huv_c₁).verts).Connected ∧
      ((C.labelGraph c₁).induce
        (EdgeLabeling.monoDoubleStarSubgraph C c₁ huv_c₁).verts).ediam ≤ 4)
    {W₁ W₄ : Set V}
    (hW_ne : (EdgeLabeling.monoDoubleStarSubgraph C c₁ huv_c₁).vertsᶜ.Nonempty)
    (hW_eq : (EdgeLabeling.monoDoubleStarSubgraph C c₁ huv_c₁).vertsᶜ = W₁ ∪ W₄)
    (hv_W₁ : ∀ w ∈ W₁, (C.labelGraph c₂).Adj v w)
    (hu_W₄ : ∀ w ∈ W₄, (C.labelGraph c₂).Adj u w)
    (h12_between : ∀ a ∈ W₁, ∀ b ∈ W₄, (C.labelGraph c₁).Adj a b ∨ (C.labelGraph c₂).Adj a b) :
    EdgeLabeling.HasMonoDiamCover C 2 4 := by
  classical
  let H₁ := EdgeLabeling.monoDoubleStarSubgraph C c₁ huv_c₁
  let W : Set V := H₁.vertsᶜ
  by_cases hW₁ : W₁.Nonempty
  · by_cases hW₄ : W₄.Nonempty
    · by_cases hdom1 : ∃ a₀ ∈ W₁, ∃ b₀ ∈ W₄,
          (∀ b ∈ W₄, (C.labelGraph c₁).Adj a₀ b) ∧ ∀ a ∈ W₁, (C.labelGraph c₁).Adj a b₀
      · obtain ⟨a₀, ha₀, b₀, hb₀, hadj_a₀, hadj_b₀⟩ := hdom1
        obtain ⟨hcW, hdW⟩ := connected_and_ediam_le_three_of_double_star_induce
          hW_eq ha₀ hb₀ hadj_a₀ hadj_b₀
        exact EdgeLabeling.hasMonoDiamCover_two_iff_exists_set.mpr
          ⟨H₁.verts, W, c₁, c₁, hH₁_ind.1, hW_ne, Set.eq_univ_of_forall fun x ↦ em (x ∈ H₁.verts),
            hH₁_ind.2.1, hH₁_ind.2.2, hcW, hdW.trans (by decide)⟩
      · have hc2_alt : ∀ a ∈ W₁, ∀ b ∈ W₄,
            (∃ b' ∈ W₄, (C.labelGraph c₂).Adj a b') ∨ ∃ a' ∈ W₁, (C.labelGraph c₂).Adj a' b := by
          intro a ha b hb
          by_contra! hnone
          exact hdom1 ⟨a, ha, b, hb,
            fun b' hb' ↦ (h12_between a ha b' hb').resolve_right (hnone.1 b' hb'),
            fun a' ha' ↦ (h12_between a' ha' b hb).resolve_right (hnone.2 a' ha')⟩
        obtain ⟨hc2, hd2⟩ := connected_and_ediam_le_four_of_two_stars_cross
          hW₁ hW₄ hW_eq hv_W₁ hu_W₄ hc2_alt
        exact EdgeLabeling.hasMonoDiamCover_two_iff_exists_set.mpr
          ⟨H₁.verts, {u, v} ∪ W, c₁, c₂, hH₁_ind.1, ⟨u, Or.inl (Or.inl rfl)⟩,
            Set.eq_univ_of_forall fun x ↦
              if hx : x ∈ H₁.verts then Or.inl hx else Or.inr (Or.inr hx),
            hH₁_ind.2.1, hH₁_ind.2.2, hc2, hd2⟩
    · refine hasMonoDiamCover_doubleStar_and_star C c₂ v huv_c₁ (Set.eq_univ_of_forall fun x ↦ ?_)
      by_cases hx : x ∈ H₁.verts; · exact Or.inl hx
      · exact (hW_eq ▸ hx : x ∈ W₁ ∪ W₄).elim (fun hx1 ↦ Or.inr (Or.inr (hv_W₁ x hx1)))
          fun hx4 ↦ False.elim (hW₄ ⟨x, hx4⟩)
  · refine hasMonoDiamCover_doubleStar_and_star C c₂ u huv_c₁ (Set.eq_univ_of_forall fun x ↦ ?_)
    by_cases hx : x ∈ H₁.verts; · exact Or.inl hx
    · exact (hW_eq ▸ hx : x ∈ W₁ ∪ W₄).elim (fun hx1 ↦ False.elim (hW₁ ⟨x, hx1⟩))
        fun hx4 ↦ Or.inr (Or.inr (hu_W₄ x hx4))

/-- Every nonempty complete graph satisfies `diameterCoverNumber (⊤ : SimpleGraph V) 3 2 ≤ 4`. -/
theorem diameterCoverNumber_top_three_two_le_four {V : Type*} [Nonempty V] :
    diameterCoverNumber (⊤ : SimpleGraph V) 3 2 ≤ 4 := by
  classical
  rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, diameterCoverNumber_le_natCast_iff]
  intro C
  by_cases hspan : ∃ c : Fin 3, (C.labelGraph c).Connected ∧ (C.labelGraph c).ediam ≤ 4
  · obtain ⟨c, hc, hd⟩ := hspan
    exact (hasMonoDiamCover_one_of_connected_ediam_le hc hd).mono (by omega) le_rfl
  by_cases hdisc : ∃ c : Fin 3, ¬ (C.labelGraph c).Connected
  · obtain ⟨c, hnc⟩ := hdisc
    exact hasMonoDiamCover_top_of_not_connected hnc
  · push Not at hspan hdisc
    have h0_conn : (C.labelGraph 0).Connected := hdisc 0
    have h0_gt4 : ¬ (C.labelGraph 0).ediam ≤ 4 := (hspan 0 h0_conn).not_ge
    rw [ediam_le_iff] at h0_gt4
    push Not at h0_gt4
    obtain ⟨u, v, huv_gt⟩ := h0_gt4
    have huv_fin : (C.labelGraph 0).edist u v ≠ ⊤ :=
      edist_ne_top_iff_reachable.mpr (h0_conn u v)
    have huv_ge5 : ((5 : ℕ) : ℕ∞) ≤ (C.labelGraph 0).edist u v := by
      lift (C.labelGraph 0).edist u v to ℕ using huv_fin with m hm
      have : 4 < m := Nat.cast_lt.mp (show ((4 : ℕ) : ℕ∞) < (m : ℕ∞) from huv_gt)
      exact Nat.cast_le.mpr (by omega)
    have huv : (⊤ : SimpleGraph V).Adj u v := fun heq ↦ by subst heq; simp at huv_ge5
    let c₁ : Fin 3 := C.get u v huv
    have hc₁_ne0 : c₁ ≠ 0 := fun hc0 ↦ absurd
      (huv_ge5.trans
        (edist_eq_one_iff_adj.mpr
          ((_root_.SimpleGraph.EdgeLabeling.labelGraph_adj u v).mpr ⟨huv, hc0⟩)).le)
      (by decide)
    obtain ⟨c₂, _, _, htri_col⟩ := fin_three_other_colors hc₁_ne0
    have hcol_or : ∀ ⦃x y : V⦄, x ≠ y →
        (C.labelGraph 0).Adj x y ∨ (C.labelGraph c₁).Adj x y ∨ (C.labelGraph c₂).Adj x y :=
      fun x y hxy ↦ (htri_col (C.get x y hxy)).elim
        (fun h0 ↦ Or.inl ((_root_.SimpleGraph.EdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, h0⟩))
        fun h12 ↦ h12.elim
          (fun h1 ↦ Or.inr (Or.inl
            ((_root_.SimpleGraph.EdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, h1⟩)))
          fun h2 ↦ Or.inr (Or.inr
            ((_root_.SimpleGraph.EdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, h2⟩))
    have huv_c₁ : (C.labelGraph c₁).Adj u v :=
      (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj u v).mpr ⟨huv, rfl⟩
    let H₁ := EdgeLabeling.monoDoubleStarSubgraph C c₁ huv_c₁
    let W : Set V := H₁.vertsᶜ
    by_cases hW_ne : W.Nonempty
    · have hw_not_H₁ : ∀ w ∈ W, w ≠ u ∧ w ≠ v ∧
          ¬ (C.labelGraph c₁).Adj u w ∧ ¬ (C.labelGraph c₁).Adj v w := fun w hw ↦ by
        change w ∉ H₁.verts at hw; rw [EdgeLabeling.monoDoubleStarSubgraph_verts] at hw
        exact ⟨fun h ↦ hw (Or.inl (Or.inl (Or.inl h))), fun h ↦ hw (Or.inl (Or.inl (Or.inr h))),
          fun h ↦ hw (Or.inl (Or.inr h)), fun h ↦ hw (Or.inr h)⟩
      let W₁ : Set V := {w ∈ W | (C.labelGraph 0).edist u w = ((1 : ℕ) : ℕ∞)}
      let W₂₃ : Set V :=
        {w ∈ W | (C.labelGraph 0).edist u w = ((2 : ℕ) : ℕ∞) ∨
          (C.labelGraph 0).edist u w = ((3 : ℕ) : ℕ∞)}
      let W₄ : Set V := {w ∈ W | ((4 : ℕ) : ℕ∞) ≤ (C.labelGraph 0).edist u w}
      have hW_part : ∀ w ∈ W, w ∈ W₁ ∨ w ∈ W₂₃ ∨ w ∈ W₄ := by
        intro w hw
        have hfin : (C.labelGraph 0).edist u w ≠ ⊤ := edist_ne_top_iff_reachable.mpr (h0_conn u w)
        lift (C.labelGraph 0).edist u w to ℕ using hfin with d hd
        have hd_ne0 : d ≠ 0 := fun h0 ↦ (hw_not_H₁ w hw).1
          (edist_eq_zero_iff.mp (hd.symm.trans (by simp [h0]))).symm
        by_cases h1 : d = 1
        · exact Or.inl ⟨hw, hd.symm.trans (congrArg Nat.cast h1)⟩
        by_cases h23 : d = 2 ∨ d = 3
        · exact h23.elim (fun h2 ↦ Or.inr (Or.inl ⟨hw, Or.inl (hd.symm.trans (by simp [h2]))⟩))
            fun h3 ↦ Or.inr (Or.inl ⟨hw, Or.inr (hd.symm.trans (by simp [h3]))⟩)
        · exact Or.inr (Or.inr ⟨hw, hd ▸ Nat.cast_le.mpr (by omega)⟩)
      have hv_W₁ : ∀ w ∈ W₁, (C.labelGraph c₂).Adj v w := fun w ⟨hw, hd1⟩ ↦ by
        obtain ⟨_, hwv, _, hnc1⟩ := hw_not_H₁ w hw
        refine ((hcol_or hwv.symm).resolve_left fun hadj0 ↦ ?_).resolve_left hnc1
        have htri : (C.labelGraph 0).edist u v ≤ ((1 : ℕ) : ℕ∞) + 1 :=
          (C.labelGraph 0).edist_triangle.trans (add_le_add hd1.le (edist_le hadj0.symm.toWalk))
        exact absurd (huv_ge5.trans htri) (by decide)
      have hu_W₄ : ∀ w ∈ W₄, (C.labelGraph c₂).Adj u w := fun w ⟨hw, hd4⟩ ↦ by
        obtain ⟨hwu, _, hnc1, _⟩ := hw_not_H₁ w hw
        refine ((hcol_or hwu.symm).resolve_left fun hadj0 ↦ ?_).resolve_left hnc1
        exact absurd (hd4.trans (edist_eq_one_iff_adj.mpr hadj0).le) (by decide)
      have huv_W₂₃ : ∀ w ∈ W₂₃, (C.labelGraph c₂).Adj u w ∧ (C.labelGraph c₂).Adj v w := by
        rintro w ⟨hw, hd23⟩
        obtain ⟨hwu, hwv, hnc1u, hnc1v⟩ := hw_not_H₁ w hw
        have hn0u : ¬ (C.labelGraph 0).Adj u w := fun hadj0 ↦ by
          have hd1 : (C.labelGraph 0).edist u w = 1 := edist_eq_one_iff_adj.mpr hadj0
          rcases hd23 with h2 | h3 <;> [rw [hd1] at h2; rw [hd1] at h3] <;>
            [exact absurd h2 (by decide); exact absurd h3 (by decide)]
        have hn0v : ¬ (C.labelGraph 0).Adj v w := fun hadj0 ↦ by
          have hle3 : (C.labelGraph 0).edist u w ≤ 3 := by
            rcases hd23 with h2 | h3 <;> [rw [h2]; rw [h3]] <;> decide
          have htri : (C.labelGraph 0).edist u v ≤ 3 + 1 :=
            (C.labelGraph 0).edist_triangle.trans (add_le_add hle3 (edist_le hadj0.symm.toWalk))
          exact absurd (huv_ge5.trans htri) (by decide)
        exact ⟨((hcol_or hwu.symm).resolve_left hn0u).resolve_left hnc1u,
          ((hcol_or hwv.symm).resolve_left hn0v).resolve_left hnc1v⟩
      have hH₁_ind : H₁.verts.Nonempty ∧ ((C.labelGraph c₁).induce H₁.verts).Connected ∧
          ((C.labelGraph c₁).induce H₁.verts).ediam ≤ 4 := by
        have hm1 := EdgeLabeling.isMonoSubgraphOf_monoDoubleStarSubgraph C c₁ huv_c₁
        have hc1' := hm1.connected_induce_toSubgraph_labelGraph
          (EdgeLabeling.connected_monoDoubleStarSubgraph C c₁ huv_c₁)
        rw [Subgraph.connected_iff', EdgeLabeling.coe_induce_toSubgraph_labelGraph] at hc1'
        have hd1' : ((C.labelGraph c₁).induce H₁.verts).ediam ≤ 3 := by
          rw [← EdgeLabeling.coe_induce_toSubgraph_labelGraph]
          exact hm1.ediam_induce_toSubgraph_labelGraph_le.trans
            (EdgeLabeling.ediam_monoDoubleStarSubgraph_le_three C c₁ huv_c₁)
        exact ⟨⟨u, by simp [H₁]⟩, hc1', hd1'.trans (by decide)⟩
      by_cases hW₂₃ : W₂₃.Nonempty
      · obtain ⟨z, hz⟩ := hW₂₃
        let S₂ : Set V := {u, v} ∪ W
        have hzS₂ : z ∈ S₂ := Or.inr hz.1
        obtain ⟨hc2, hd2⟩ := connected_and_ediam_le_four_of_exists_edist_le_two
          (F := (C.labelGraph c₂).induce S₂) ⟨z, hzS₂⟩ fun ⟨x, hx⟩ ↦ by
            rw [edist_le_two_iff]
            rcases hx with (rfl | rfl) | hxW
            · exact Or.inr (Or.inl (huv_W₂₃ z hz).1.symm)
            · exact Or.inr (Or.inl (huv_W₂₃ z hz).2.symm)
            · rcases hW_part x hxW with hx1 | hx23 | hx4
              · exact Or.inr (Or.inr ⟨⟨v, Or.inl (Or.inr rfl)⟩, (huv_W₂₃ z hz).2.symm,
                  hv_W₁ x hx1⟩)
              · exact Or.inr (Or.inr ⟨⟨u, Or.inl (Or.inl rfl)⟩, (huv_W₂₃ z hz).1.symm,
                  (huv_W₂₃ x hx23).1⟩)
              · exact Or.inr (Or.inr ⟨⟨u, Or.inl (Or.inl rfl)⟩, (huv_W₂₃ z hz).1.symm,
                  hu_W₄ x hx4⟩)
        exact EdgeLabeling.hasMonoDiamCover_two_iff_exists_set.mpr
          ⟨H₁.verts, S₂, c₁, c₂, hH₁_ind.1, ⟨z, hzS₂⟩, Set.eq_univ_of_forall fun x ↦
              if hx : x ∈ H₁.verts then Or.inl hx else Or.inr (Or.inr hx),
            hH₁_ind.2.1, hH₁_ind.2.2, hc2, hd2⟩
      · have hW_eq : W = W₁ ∪ W₄ := Set.ext fun x ↦
          ⟨fun hx ↦ (hW_part x hx).elim Or.inl fun h ↦
            h.elim (fun h23 ↦ False.elim (hW₂₃ ⟨x, h23⟩)) Or.inr,
            fun hx ↦ hx.elim (fun h ↦ h.1) (fun h ↦ h.1)⟩
        refine hasMonoDiamCover_top_of_w_split huv_c₁ hH₁_ind hW_ne hW_eq hv_W₁ hu_W₄ ?_
        rintro a ⟨_, ha1⟩ b ⟨_, hb4⟩
        have hab_ne : a ≠ b := fun heq ↦ by subst heq; rw [ha1] at hb4; exact absurd hb4 (by decide)
        have hfin : (C.labelGraph 0).edist u b ≠ ⊤ := edist_ne_top_iff_reachable.mpr (h0_conn u b)
        lift (C.labelGraph 0).edist u b to ℕ using hfin with m hm
        have hm4 : 4 ≤ m := Nat.cast_le.mp hb4
        exact (hcol_or hab_ne).resolve_left
          (not_adj_of_edist_eq_nat (u := u) ha1 hm.symm (by omega))
    · refine hasMonoDiamCover_doubleStar_and_star C c₁ u huv_c₁ (Set.eq_univ_of_forall fun x ↦ ?_)
      exact if hx : x ∈ H₁.verts then Or.inl hx else False.elim (hW_ne ⟨x, hx⟩)

/-- Milićević's upper bound for `3`-colored complete graphs on nonempty vertex sets:
`diameterCoverNumber (⊤ : SimpleGraph V) 3 2 ≤ 8`. -/
theorem diameterCoverNumber_top_three_two_le_eight {V : Type*} [Nonempty V] :
    diameterCoverNumber (⊤ : SimpleGraph V) 3 2 ≤ 8 :=
  diameterCoverNumber_top_three_two_le_four.trans (by decide)

end ThreeColoredCompleteUpperBound

section CompleteLowerBounds

private def k7CycleColorNat (x y : Fin 7) : ℕ :=
  min ((x.val + 7 - y.val) % 7) ((y.val + 7 - x.val) % 7)

private lemma k7CycleColorNat_bounds {x y : Fin 7} (hxy : x ≠ y) :
    1 ≤ k7CycleColorNat x y ∧ k7CycleColorNat x y ≤ 3 := by
  have hx := x.2
  have hy := y.2
  have hne : x.val ≠ y.val := Fin.val_ne_of_ne hxy
  dsimp only [k7CycleColorNat]
  omega

private def k7CycleLabeling : (⊤ : SimpleGraph (Fin 7)).EdgeLabeling (Fin 3) :=
  _root_.SimpleGraph.EdgeLabeling.mk
    (fun x y hxy ↦ ⟨k7CycleColorNat x y - 1, by have := k7CycleColorNat_bounds hxy; omega⟩)
    fun x y _ ↦ Fin.ext (by dsimp only [k7CycleColorNat]; rw [Nat.min_comm])

private lemma fin_seven_ncard_le_three_of_cycle_indep {S : Set (Fin 7)} (σ : Fin 7 → Fin 7)
    (hsurj : ∀ x : Fin 7,
      x = σ 0 ∨ x = σ 1 ∨ x = σ 2 ∨ x = σ 3 ∨ x = σ 4 ∨ x = σ 5 ∨ x = σ 6)
    (hind : ∀ i : Fin 7, ¬ (σ i ∈ S ∧ σ (i + 1) ∈ S)) :
    S.ncard ≤ 3 := by
  have hpair : ∀ i : Fin 7, ({σ i, σ (i + 1)} ∩ S).ncard ≤ 1 := fun i ↦ by
    rw [Set.ncard_le_one_iff_subsingleton]
    rintro x ⟨hxP, hxS⟩ y ⟨hyP, hyS⟩
    rcases hxP with rfl | rfl <;> rcases hyP with rfl | rfl
    · rfl
    · exact False.elim (hind i ⟨hxS, hyS⟩)
    · exact False.elim (hind i ⟨hyS, hxS⟩)
    · rfl
  by_cases h0 : σ 0 ∈ S
  · have hn1 : σ 1 ∉ S := fun h1 ↦ hind 0 ⟨h0, h1⟩
    have hn6 : σ 6 ∉ S := fun h6 ↦ hind 6 ⟨h6, h0⟩
    have hsub : S ⊆ {σ 0} ∪ ({σ 2, σ 3} ∩ S) ∪ ({σ 4, σ 5} ∩ S) := by
      intro x hx
      rcases hsurj x with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl (Set.mem_singleton _))
      · exact False.elim (hn1 hx)
      · exact Or.inl (Or.inr ⟨Or.inl rfl, hx⟩)
      · exact Or.inl (Or.inr ⟨Or.inr rfl, hx⟩)
      · exact Or.inr ⟨Or.inl rfl, hx⟩
      · exact Or.inr ⟨Or.inr rfl, hx⟩
      · exact False.elim (hn6 hx)
    have h23 : ({σ 2, σ 3} ∩ S).ncard ≤ 1 := hpair 2
    have h45 : ({σ 4, σ 5} ∩ S).ncard ≤ 1 := hpair 4
    have hu1 := Set.ncard_union_le ({σ 0} ∪ ({σ 2, σ 3} ∩ S)) ({σ 4, σ 5} ∩ S)
    have hu2 := Set.ncard_union_le ({σ 0} : Set (Fin 7)) ({σ 2, σ 3} ∩ S)
    rw [Set.ncard_singleton] at hu2
    have hle := Set.ncard_le_ncard hsub
    omega
  · have hsub : S ⊆ ({σ 1, σ 2} ∩ S) ∪ ({σ 3, σ 4} ∩ S) ∪ ({σ 5, σ 6} ∩ S) := by
      intro x hx
      rcases hsurj x with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (h0 hx)
      · exact Or.inl (Or.inl ⟨Or.inl rfl, hx⟩)
      · exact Or.inl (Or.inl ⟨Or.inr rfl, hx⟩)
      · exact Or.inl (Or.inr ⟨Or.inl rfl, hx⟩)
      · exact Or.inl (Or.inr ⟨Or.inr rfl, hx⟩)
      · exact Or.inr ⟨Or.inl rfl, hx⟩
      · exact Or.inr ⟨Or.inr rfl, hx⟩
    have h12 : ({σ 1, σ 2} ∩ S).ncard ≤ 1 := hpair 1
    have h34 : ({σ 3, σ 4} ∩ S).ncard ≤ 1 := hpair 3
    have h56 : ({σ 5, σ 6} ∩ S).ncard ≤ 1 := hpair 5
    have hu1 := Set.ncard_union_le (({σ 1, σ 2} ∩ S) ∪ ({σ 3, σ 4} ∩ S)) ({σ 5, σ 6} ∩ S)
    have hu2 := Set.ncard_union_le ({σ 1, σ 2} ∩ S) ({σ 3, σ 4} ∩ S)
    have hle := Set.ncard_le_ncard hsub
    omega

private def k7CompStep (c : Fin 3) : Fin 7 → Fin 7 :=
  match c with
  | 0 => fun i ↦ 3 * i
  | 1 => fun i ↦ i
  | 2 => fun i ↦ 2 * i

private lemma k7CompStep_surj (c : Fin 3) (x : Fin 7) :
    x = k7CompStep c 0 ∨ x = k7CompStep c 1 ∨ x = k7CompStep c 2 ∨ x = k7CompStep c 3 ∨
      x = k7CompStep c 4 ∨ x = k7CompStep c 5 ∨ x = k7CompStep c 6 := by
  fin_cases c <;> fin_cases x <;> decide

private lemma k7CycleLabeling_not_edist_le_two (c : Fin 3) (i : Fin 7) :
    ¬ (k7CycleLabeling.labelGraph c).edist (k7CompStep c i) (k7CompStep c (i + 1)) ≤ 2 := by
  rw [edist_le_two_iff]
  fin_cases c <;> fin_cases i <;>
    decide

private lemma k7CycleLabeling_ncard_le_three {S : Set (Fin 7)} {c : Fin 3}
    (hd : ((k7CycleLabeling.labelGraph c).induce S).ediam ≤ 2) :
    S.ncard ≤ 3 := by
  refine fin_seven_ncard_le_three_of_cycle_indep (k7CompStep c) (k7CompStep_surj c) ?_
  rintro i ⟨hi, hi1⟩
  have hle_ind : ((k7CycleLabeling.labelGraph c).induce S).edist
      ⟨k7CompStep c i, hi⟩ ⟨k7CompStep c (i + 1), hi1⟩ ≤ 2 :=
    edist_le_ediam.trans hd
  have hle_amb : (k7CycleLabeling.labelGraph c).edist
      (k7CompStep c i) (k7CompStep c (i + 1)) ≤ 2 :=
    ((Embedding.induce S).toHom.edist_le ⟨k7CompStep c i, hi⟩ ⟨k7CompStep c (i + 1), hi1⟩).trans
      hle_ind
  exact k7CycleLabeling_not_edist_le_two c i hle_amb

/-- Decomposing `K_7` into three `7`-cycles shows that
`3 ≤ diameterCoverNumber (⊤ : SimpleGraph (Fin 7)) 3 2`. -/
theorem three_le_diameterCoverNumber_top_fin_seven_three_two :
    3 ≤ diameterCoverNumber (⊤ : SimpleGraph (Fin 7)) 3 2 := by
  refine natCast_succ_le_diameterCoverNumber_of_exists (d := 2) ⟨k7CycleLabeling, fun hcov ↦ ?_⟩
  obtain ⟨S₁, S₂, _, _, _, _, hunion, _, hd₁, _, hd₂⟩ :=
    EdgeLabeling.hasMonoDiamCover_two_iff_exists_set.mp hcov
  have h1 := k7CycleLabeling_ncard_le_three hd₁
  have h2 := k7CycleLabeling_ncard_le_three hd₂
  have huniv : (Set.univ : Set (Fin 7)).ncard = 7 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide
  have hle6 : (Set.univ : Set (Fin 7)).ncard ≤ 6 := by
    rw [← hunion]; exact (Set.ncard_union_le S₁ S₂).trans (by omega)
  omega

/-- For every `7 ≤ n`, the `3`-color `2`-piece diameter cover number of `K_n` satisfies
`3 ≤ diameterCoverNumber (⊤ : SimpleGraph (Fin n)) 3 2 ≤ 4`. -/
theorem three_le_and_le_four_diameterCoverNumber_top_fin_three_two {n : ℕ} (hn : 7 ≤ n) :
    3 ≤ diameterCoverNumber (⊤ : SimpleGraph (Fin n)) 3 2 ∧
      diameterCoverNumber (⊤ : SimpleGraph (Fin n)) 3 2 ≤ 4 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact ⟨three_le_diameterCoverNumber_top_fin_seven_three_two.trans
    (diameterCoverNumber_top_fin_mono (by omega) hn (by omega) 2),
    diameterCoverNumber_top_three_two_le_four⟩

private lemma k7CycleLabeling_triangle_free (c : Fin 3) (x y z : Fin 7) :
    ¬ ((k7CycleLabeling.labelGraph c).Adj x y ∧ (k7CycleLabeling.labelGraph c).Adj x z ∧
      (k7CycleLabeling.labelGraph c).Adj y z) := by
  revert y z
  fin_cases c <;> fin_cases x <;> decide

private lemma k7CycleLabeling_compRight_ncard_le_two {r : ℕ} (hr : 3 ≤ r) {S : Set (Fin 7)}
    {c : Fin r} (hS : S.Nonempty)
    (hc : (((k7CycleLabeling.compRight (Fin.castLE hr)).labelGraph c).induce S).Connected)
    (hd : (((k7CycleLabeling.compRight (Fin.castLE hr)).labelGraph c).induce S).ediam ≤ 1) :
    S.ncard ≤ 2 := by
  obtain ⟨x₀, hx₀⟩ := hS
  have : Nonempty S := ⟨⟨x₀, hx₀⟩⟩
  have hcliq := connected_and_ediam_le_one_iff.mp ⟨hc, hd⟩
  by_cases hc3 : c.1 < 3
  · let c₀ : Fin 3 := ⟨c.1, hc3⟩
    have hadj_c₀ : ∀ {u v : Fin 7}, u ∈ S → v ∈ S → u ≠ v →
        (k7CycleLabeling.labelGraph c₀).Adj u v := by
      intro u v hu hv huv
      obtain ⟨hne, hget⟩ := (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj u v).mp
        (hcliq ⟨u, hu⟩ ⟨v, hv⟩ fun h ↦ huv (congrArg Subtype.val h))
      have hval : (k7CycleLabeling ⟨s(u, v), hne⟩).1 = c.1 := congrArg Fin.val hget
      exact (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj u v).mpr ⟨hne, Fin.ext hval⟩
    have hsub : (S \ {x₀}).Subsingleton := by
      rintro y ⟨hyS, hyx⟩ z ⟨hzS, hzx⟩
      by_contra hyz
      exact k7CycleLabeling_triangle_free c₀ x₀ y z
        ⟨hadj_c₀ hx₀ hyS (Ne.symm hyx), hadj_c₀ hx₀ hzS (Ne.symm hzx), hadj_c₀ hyS hzS hyz⟩
    have heq : insert x₀ (S \ {x₀}) = S := Set.insert_sdiff_self_of_mem hx₀
    have h1 := Set.ncard_insert_le x₀ (S \ {x₀})
    have h2 : (S \ {x₀}).ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr hsub
    rw [heq] at h1; omega
  · have hsub : S.Subsingleton := by
      intro x hx y hy
      by_contra hxy
      obtain ⟨_, hget⟩ := (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj x y).mp
        (hcliq ⟨x, hx⟩ ⟨y, hy⟩ fun h ↦ hxy (congrArg Subtype.val h))
      have hval : (k7CycleLabeling ⟨s(x, y), hxy⟩).1 = c.1 := congrArg Fin.val hget
      have _hlt := (k7CycleLabeling ⟨s(x, y), hxy⟩).2
      omega
    exact (Set.ncard_le_one_iff_subsingleton.mpr hsub).trans (by omega)

private lemma ncard_univ_le_sum_of_iUnion_fin_three {α : Type*} {S : Fin 3 → Set α}
    (hunion : (⋃ i, S i) = Set.univ) :
    (Set.univ : Set α).ncard ≤ (S 0).ncard + (S 1).ncard + (S 2).ncard := by
  have hunion3 : S 0 ∪ S 1 ∪ S 2 = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x)
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  rw [← hunion3]
  exact (Set.ncard_union_le (S 0 ∪ S 1) (S 2)).trans
    (Nat.add_le_add_right (Set.ncard_union_le (S 0) (S 1)) _)

/-- Viewing the three-`7`-cycle decomposition of `K_7` as an `r`-edge-labeling for `r ≥ 3`
(leaving colors `≥ 3` unused) shows that
`2 ≤ diameterCoverNumber (⊤ : SimpleGraph (Fin 7)) r 3`. -/
theorem two_le_diameterCoverNumber_top_fin_seven_of_three_le {r : ℕ} (hr : 3 ≤ r) :
    2 ≤ diameterCoverNumber (⊤ : SimpleGraph (Fin 7)) r 3 := by
  refine natCast_succ_le_diameterCoverNumber_of_exists (d := 1)
    ⟨k7CycleLabeling.compRight (Fin.castLE hr), fun hcov ↦ ?_⟩
  obtain ⟨S, _, hSc, hunion⟩ := EdgeLabeling.hasMonoDiamCover_iff_exists_induce.mp hcov
  have h0 := k7CycleLabeling_compRight_ncard_le_two hr (hSc 0).1 (hSc 0).2.1 (hSc 0).2.2
  have h1 := k7CycleLabeling_compRight_ncard_le_two hr (hSc 1).1 (hSc 1).2.1 (hSc 1).2.2
  have h2 := k7CycleLabeling_compRight_ncard_le_two hr (hSc 2).1 (hSc 2).2.1 (hSc 2).2.2
  have huniv : (Set.univ : Set (Fin 7)).ncard = 7 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide
  have hle := ncard_univ_le_sum_of_iUnion_fin_three hunion
  omega

/-- For every `7 ≤ n` and `3 ≤ r`, `2 ≤ diameterCoverNumber (⊤ : SimpleGraph (Fin n)) r 3`. -/
theorem two_le_diameterCoverNumber_top_fin_three_of_three_le {n r : ℕ} (hn : 7 ≤ n)
    (hr : 3 ≤ r) :
    2 ≤ diameterCoverNumber (⊤ : SimpleGraph (Fin n)) r 3 :=
  (two_le_diameterCoverNumber_top_fin_seven_of_three_le hr).trans
    (diameterCoverNumber_top_fin_mono (by omega) hn (by omega) 3)

/-- Viewing the three-`7`-cycle decomposition of `K_7` as a `4`-edge-labeling with one unused color
shows that `2 ≤ diameterCoverNumber (⊤ : SimpleGraph (Fin 7)) 4 3`. -/
theorem two_le_diameterCoverNumber_top_fin_seven_four_three :
    2 ≤ diameterCoverNumber (⊤ : SimpleGraph (Fin 7)) 4 3 :=
  two_le_diameterCoverNumber_top_fin_seven_of_three_le (by omega)

/-- For every `7 ≤ n`, `2 ≤ diameterCoverNumber (⊤ : SimpleGraph (Fin n)) 4 3`. -/
theorem two_le_diameterCoverNumber_top_fin_four_three {n : ℕ} (hn : 7 ≤ n) :
    2 ≤ diameterCoverNumber (⊤ : SimpleGraph (Fin n)) 4 3 :=
  two_le_diameterCoverNumber_top_fin_three_of_three_le hn (by omega)

private lemma ediam_subgraphOfAdj_le_one {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) : (G.subgraphOfAdj huv).coe.ediam ≤ 1 := by
  have : Nonempty (G.subgraphOfAdj huv).verts := ⟨⟨u, by simp⟩⟩
  refine (connected_and_ediam_le_one_iff.mpr ?_).2
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  have hne : x ≠ y := fun h ↦ hxy (Subtype.ext h)
  simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  change s(u, v) = s(x, y)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hne

/-- For `n ≤ 3` and any nonempty color palette (`1 ≤ r`), at most three singletons cover `K_n` with
diameter `0`, so `diameterCoverNumber (⊤ : SimpleGraph (Fin n)) r 3 = 0`. -/
theorem diameterCoverNumber_top_fin_eq_zero_of_le_three {n r : ℕ} (hn3 : n ≤ 3) (hr : 1 ≤ r) :
    diameterCoverNumber (⊤ : SimpleGraph (Fin n)) r 3 = 0 := by
  rw [diameterCoverNumber_eq_zero_iff]
  intro C
  refine ⟨n, hn3, fun i ↦ (⊤ : SimpleGraph (Fin n)).singletonSubgraph i, fun _ ↦ ⟨0, hr⟩,
    fun i ↦ ⟨EdgeLabeling.isMonoSubgraphOf_singletonSubgraph C _ _,
      Subgraph.singletonSubgraph_connected, by simp [ediam_eq_zero_of_subsingleton]⟩, ?_⟩
  exact Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.mpr ⟨v, by simp⟩

/-- Small-order contrast: for `1 ≤ n ≤ 6` and any nonempty color palette (`1 ≤ r`), three
monochromatic cliques (`ediam ≤ 1`) always suffice to cover `K_n`, so
`diameterCoverNumber (⊤ : SimpleGraph (Fin n)) r 3 ≤ 1`. -/
theorem diameterCoverNumber_top_fin_le_one_of_le_six {n r : ℕ} (hn1 : 1 ≤ n) (hn6 : n ≤ 6)
    (hr : 1 ≤ r) :
    diameterCoverNumber (⊤ : SimpleGraph (Fin n)) r 3 ≤ 1 := by
  refine (diameterCoverNumber_top_fin_mono hn1 hn6 hr 3).trans ?_
  rw [diameterCoverNumber_le_one_iff]
  intro C
  rw [EdgeLabeling.hasMonoDiamCover_iff_fin]
  have h01 : (⊤ : SimpleGraph (Fin 6)).Adj 0 1 := by decide
  have h23 : (⊤ : SimpleGraph (Fin 6)).Adj 2 3 := by decide
  have h45 : (⊤ : SimpleGraph (Fin 6)).Adj 4 5 := by decide
  let H : Fin 3 → (⊤ : SimpleGraph (Fin 6)).Subgraph
    | 0 => (⊤ : SimpleGraph (Fin 6)).subgraphOfAdj h01
    | 1 => (⊤ : SimpleGraph (Fin 6)).subgraphOfAdj h23
    | 2 => (⊤ : SimpleGraph (Fin 6)).subgraphOfAdj h45
  let col : Fin 3 → Fin r
    | 0 => C.get 0 1 h01
    | 1 => C.get 2 3 h23
    | 2 => C.get 4 5 h45
  refine ⟨H, col, fun i ↦ ?_, Set.eq_univ_of_forall fun x ↦ ?_⟩
  · fin_cases i
    · exact ⟨EdgeLabeling.isMonoSubgraphOf_subgraphOfAdj C h01,
      Subgraph.subgraphOfAdj_connected h01,
        ediam_subgraphOfAdj_le_one h01⟩
    · exact ⟨EdgeLabeling.isMonoSubgraphOf_subgraphOfAdj C h23,
      Subgraph.subgraphOfAdj_connected h23,
        ediam_subgraphOfAdj_le_one h23⟩
    · exact ⟨EdgeLabeling.isMonoSubgraphOf_subgraphOfAdj C h45,
      Subgraph.subgraphOfAdj_connected h45,
        ediam_subgraphOfAdj_le_one h45⟩
  · fin_cases x
    · exact Set.mem_iUnion.mpr ⟨0, by simp [H]⟩
    · exact Set.mem_iUnion.mpr ⟨0, by simp [H]⟩
    · exact Set.mem_iUnion.mpr ⟨1, by simp [H]⟩
    · exact Set.mem_iUnion.mpr ⟨1, by simp [H]⟩
    · exact Set.mem_iUnion.mpr ⟨2, by simp [H]⟩
    · exact Set.mem_iUnion.mpr ⟨2, by simp [H]⟩

/-- For `4 ≤ n ≤ 6` and `1 ≤ r`, `diameterCoverNumber (⊤ : SimpleGraph (Fin n)) r 3 = 1` (in
particular, for `n = 5` and `n = 6` at `r = 4`, the value is `1 < 2`). -/
theorem diameterCoverNumber_top_fin_eq_one_of_four_le_of_le_six {n r : ℕ} (hn4 : 4 ≤ n)
    (hn6 : n ≤ 6) (hr : 1 ≤ r) :
    diameterCoverNumber (⊤ : SimpleGraph (Fin n)) r 3 = 1 := by
  refine le_antisymm (diameterCoverNumber_top_fin_le_one_of_le_six (by omega) hn6 hr) ?_
  refine le_trans ?_ (diameterCoverNumber_top_fin_mono (by omega : 1 ≤ 4) hn4 hr 3)
  refine natCast_succ_le_diameterCoverNumber_of_exists (d := 0) ⟨fun _ ↦ ⟨0, hr⟩, fun hcov0 ↦ ?_⟩
  obtain ⟨S, _, hSc, hunion⟩ := EdgeLabeling.hasMonoDiamCover_iff_exists_induce.mp hcov0
  have hcard : ∀ i : Fin 3, (S i).ncard ≤ 1 := fun i ↦ by
    have := (hSc i).1.to_subtype
    have hsub : Subsingleton (S i) := connected_and_ediam_le_zero_iff.mp ⟨(hSc i).2.1, (hSc i).2.2⟩
    exact Set.ncard_le_one_iff_subsingleton.mpr fun x hx y hy ↦
      congrArg Subtype.val (hsub.elim ⟨x, hx⟩ ⟨y, hy⟩)
  have huniv : (Set.univ : Set (Fin 4)).ncard = 4 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide
  have hle := ncard_univ_le_sum_of_iUnion_fin_three hunion
  have hc0 := hcard 0
  have hc1 := hcard 1
  have hc2 := hcard 2
  omega

end CompleteLowerBounds

end PaperLib.SimpleGraph
