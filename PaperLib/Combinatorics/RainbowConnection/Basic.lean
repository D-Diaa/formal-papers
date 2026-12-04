module

public import PaperLib.Combinatorics.EdgeColoring.RainbowBounds
public import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Data.Set.Card

/-!
# Rainbow Connectivity Refinements, Bounds, and Strong Rainbow Connection

This module develops foundational structural properties of rainbow connectivity and strong rainbow
connectivity (rainbow diameter) on simple graphs, building on
`PaperLib.Combinatorics.EdgeColoring.RainbowBounds` and
`PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal`:

1. **Geodesic walk extensions**: minimum-length walk characterization
   (`PaperLib.SimpleGraph.Walk.isGeodesic_iff_forall_le`), single-edge geodesics
   (`PaperLib.SimpleGraph.Walk.isGeodesic_toWalk`), length-$2$ common-neighbor geodesics
   (`PaperLib.SimpleGraph.Walk.IsGeodesic.eq_two_of_common_adj`), isomorphism equivalence
   (`PaperLib.SimpleGraph.Walk.isGeodesic_map_iff`), and `Walk.copy` transport
   (`PaperLib.SimpleGraph.Walk.isGeodesic_copy`).
2. **Pairwise and palette-restricted rainbow connectivity**
   (`PaperLib.SimpleGraph.RainbowConnectedPair`, `PaperLib.SimpleGraph.RainbowConnectedPairIn`)
   and **coloring refinements** (`PaperLib.SimpleGraph.EdgeLabeling.IsColorRefinement`),
   establishing that refining an edge coloring preserves rainbow walks, rainbow-connected vertex
   pairs, and rainbow-connected colorings.
3. **Diameter lower bound and order upper bound**: `G.ediam ≤ G.rainbowConnectionNumber`, and
   `G.rainbowConnectionNumber ≤ Fintype.card V - 1` for every finite connected graph `G` via
   one-vertex connected-subset extension
   (`PaperLib.SimpleGraph.isKRainbowConnected_induce_insert_of_adj`).
4. **Strongly rainbow-connected colorings**
   (`PaperLib.SimpleGraph.IsStrongRainbowConnectedColoring`, with alias
   `PaperLib.SimpleGraph.IsStrongRainbowColoring`): an edge labeling `c : G.EdgeLabeling α` is
   strongly rainbow-connected if every pair of distinct vertices is joined by a walk that is both
   geodesic and rainbow, yielding connectivity, injective-coloring sufficiency on preconnected
   graphs, complete-graph evaluations, injective color relabeling, and isomorphism invariance.
5. **Strong rainbow connection number / rainbow diameter**
   (`PaperLib.SimpleGraph.IsKStrongRainbowConnected`,
   `PaperLib.SimpleGraph.strongRainbowConnectionNumber`, with alias
   `PaperLib.SimpleGraph.rainbowDiameter`): `ℕ∞`-valued infimum
   $\mathrm{src}(G) = \mathrm{rd}(G) = \inf \{k \in \mathbb{N} \mid$ $G$ is
   $k$-strongly-rainbow-connected$\}$, establishing palette monotonicity,
   $\mathrm{rc}(G) \le \mathrm{src}(G)$, threshold equivalences, `0`/`1`/`⊤` characterizations, the
   finite edge-count bound $\mathrm{src}(G) \le |E(G)|$, and isomorphism invariance.
6. **Two-color and diameter-$2$ characterizations**: characterizes `G.IsKRainbowConnected 2` via
   opposite-colored $2$-paths between distinct non-adjacent vertex pairs, proves
   `PaperLib.SimpleGraph.IsKStrongRainbowConnected G 2 ↔ G.IsKRainbowConnected 2` and
   `G.rainbowConnectionNumber = 2 ↔ PaperLib.SimpleGraph.strongRainbowConnectionNumber G = 2`,
   and gives the $3$-color diameter-$2$ criterion
   (`PaperLib.SimpleGraph.isKStrongRainbowConnected_three_of_edist_le_two`).
7. **Exact witnesses and separations**: $\mathrm{src}(P_3) = 2$, $\mathrm{src}(C_5) = 3$,
   $\mathrm{src}(\bot) = \top$ on `Fin 2`, and `[Nontrivial]` separation witnesses including a
   rainbow non-geodesic walk on `cycleGraph 5`.

## Main definitions

- `PaperLib.SimpleGraph.RainbowConnectedPair`, `PaperLib.SimpleGraph.RainbowConnectedPairIn`,
  `PaperLib.SimpleGraph.EdgeLabeling.IsColorRefinement`
- `PaperLib.SimpleGraph.IsStrongRainbowConnectedColoring`,
  `PaperLib.SimpleGraph.IsStrongRainbowColoring`
- `PaperLib.SimpleGraph.IsKStrongRainbowConnected`,
  `PaperLib.SimpleGraph.strongRainbowConnectionNumber`,
  `PaperLib.SimpleGraph.rainbowDiameter`

## Main results

- `PaperLib.SimpleGraph.Walk.isGeodesic_iff_forall_le`,
  `PaperLib.SimpleGraph.Walk.isGeodesic_toWalk`,
  `PaperLib.SimpleGraph.Walk.IsGeodesic.eq_two_of_common_adj`,
  `PaperLib.SimpleGraph.Walk.isGeodesic_map_iff`, `PaperLib.SimpleGraph.Walk.isGeodesic_copy`
- `PaperLib.SimpleGraph.Walk.IsRainbow.of_isColorRefinement`,
  `PaperLib.SimpleGraph.IsRainbowConnectedColoring.of_isColorRefinement`
- `PaperLib.SimpleGraph.ediam_le_rainbowConnectionNumber`,
  `PaperLib.SimpleGraph.Connected.diam_le_toNat_rainbowConnectionNumber`,
  `PaperLib.SimpleGraph.isKRainbowConnected_induce_insert_of_adj`,
  `PaperLib.SimpleGraph.Connected.isKRainbowConnected_add_compl_ncard`,
  `PaperLib.SimpleGraph.Connected.isKRainbowConnected_card_sub_one`,
  `PaperLib.SimpleGraph.Connected.rainbowConnectionNumber_le_card_sub_one`
- `PaperLib.SimpleGraph.IsStrongRainbowConnectedColoring.isRainbowConnectedColoring`,
  `PaperLib.SimpleGraph.Preconnected.isStrongRainbowConnectedColoring_of_injective`,
  `PaperLib.SimpleGraph.Iso.isStrongRainbowConnectedColoring_pullback_iff`
- `PaperLib.SimpleGraph.rainbowConnectionNumber_le_strongRainbowConnectionNumber`,
  `PaperLib.SimpleGraph.rainbowConnectionNumber_le_rainbowDiameter`,
  `PaperLib.SimpleGraph.strongRainbowConnectionNumber_le_iff_isKStrongRainbowConnected`,
  `PaperLib.SimpleGraph.rainbowDiameter_le_iff_isKStrongRainbowConnected`,
  `PaperLib.SimpleGraph.Preconnected.strongRainbowConnectionNumber_le_ncard_edgeSet`,
  `PaperLib.SimpleGraph.Preconnected.rainbowDiameter_le_ncard_edgeSet`,
  `PaperLib.SimpleGraph.Iso.strongRainbowConnectionNumber_eq`,
  `PaperLib.SimpleGraph.strongRainbowConnectionNumber_eq_one_iff`
- `PaperLib.SimpleGraph.isKRainbowConnected_two_iff_forall_common_adj`,
  `PaperLib.SimpleGraph.isKStrongRainbowConnected_two_iff_isKRainbowConnected_two`,
  `PaperLib.SimpleGraph.strongRainbowConnectionNumber_eq_two_iff_rainbowConnectionNumber_eq_two`,
  `PaperLib.SimpleGraph.rainbowConnectionNumber_eq_two_iff_rainbowDiameter_eq_two`,
  `PaperLib.SimpleGraph.isKStrongRainbowConnected_three_of_edist_le_two`,
  `PaperLib.SimpleGraph.strongRainbowConnectionNumber_le_three_of_edist_le_two`
- `PaperLib.SimpleGraph.strongRainbowConnectionNumber_pathGraph_three`,
  `PaperLib.SimpleGraph.strongRainbowConnectionNumber_cycleGraph_five`,
  `PaperLib.SimpleGraph.strongRainbowConnectionNumber_bot_fin_two`,
  `PaperLib.SimpleGraph.exists_nontrivial_walk_isRainbow_not_isGeodesic`

## References

- G. Chartrand, G. L. Johns, K. A. McKeon, and P. Zhang, *Rainbow connection in graphs*,
  Mathematica Bohemica **133** (2008), 85–98, DOI `10.21136/mb.2008.133947`.
- Y. Caro, A. Lev, Y. Roditty, Z. Tuza, and R. Yuster, *On Rainbow Connection*,
  Electronic Journal of Combinatorics **15** (2008), R57, DOI `10.37236/781`.
- G. Chartrand and P. Zhang, *Chromatic Graph Theory*, Chapman and Hall/CRC, 2008,
  DOI `10.1201/9780429438868`.
- X. Li and Y. Sun, *Rainbow Connections of Graphs*, Springer, 2012,
  DOI `10.1007/978-1-4614-3119-0`.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer, 1998,
  DOI `10.1007/978-1-4612-0619-4`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Geodesic Walk Extensions -/

section GeodesicExtras

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A walk `p : G.Walk u v` is geodesic if and only if its length is at most the length of
every walk from `u` to `v`. -/
theorem Walk.isGeodesic_iff_forall_le {u v : V} (p : G.Walk u v) :
    p.IsGeodesic ↔ ∀ q : G.Walk u v, p.length ≤ q.length := by
  refine ⟨fun hp q ↦ ?_, fun hle ↦ ?_⟩
  · rw [_root_.SimpleGraph.Walk.isGeodesic_iff.mp hp]
    exact G.dist_le q
  · have hr : G.Reachable u v := ⟨p⟩
    obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
    rw [_root_.SimpleGraph.Walk.isGeodesic_iff]
    exact le_antisymm ((hle q).trans_eq hq) (G.dist_le p)

/-- Every single-edge walk `h.toWalk` is a geodesic. -/
theorem Walk.isGeodesic_toWalk {u v : V} (h : G.Adj u v) : h.toWalk.IsGeodesic :=
  _root_.SimpleGraph.Walk.isGeodesic_cons_nil h

/-- A $2$-edge walk `u - w - v` between distinct non-adjacent vertices is a geodesic. -/
theorem Walk.IsGeodesic.eq_two_of_common_adj {u v w : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (h₁ : G.Adj u w) (h₂ : G.Adj w v) :
    (_root_.SimpleGraph.Walk.cons h₁ h₂.toWalk).IsGeodesic := by
  rw [_root_.SimpleGraph.Walk.isGeodesic_iff_edist]
  have hed : G.edist u v = 2 :=
    edist_eq_two_iff.mpr ⟨huv, hnadj, ⟨w, G.mem_commonNeighbors.mpr ⟨h₁, h₂.symm⟩⟩⟩
  simp [hed, Adj.toWalk]

/-- A graph isomorphism preserves and reflects geodesic walks. -/
theorem Walk.isGeodesic_map_iff {u v : V} (p : G.Walk u v) (e : G ≃g H) :
    (p.map e.toHom).IsGeodesic ↔ p.IsGeodesic := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp.map_iso e⟩
  rw [_root_.SimpleGraph.Walk.isGeodesic_iff, _root_.SimpleGraph.Walk.length_map] at hp
  exact _root_.SimpleGraph.Walk.isGeodesic_iff.mpr (hp.trans (e.dist_eq u v))

/-- Endpoint transport via `Walk.copy` preserves and reflects geodesic walks. -/
theorem Walk.isGeodesic_copy {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).IsGeodesic ↔ p.IsGeodesic := by
  subst_vars
  rfl

end GeodesicExtras

/-! ### Pairwise Rainbow Connectivity and Color Refinements -/

section PairAndRefinement

variable {V α β : Type*} {G : SimpleGraph V}

/-- Two vertices `u` and `v` are rainbow-connected under `c : G.EdgeLabeling α` if `G` contains a
rainbow walk from `u` to `v`. -/
@[expose]
def RainbowConnectedPair (G : SimpleGraph V) (c : G.EdgeLabeling α) (u v : V) : Prop :=
  ∃ p : G.Walk u v, p.IsRainbow c

/-- Definitional unfolding of `PaperLib.SimpleGraph.RainbowConnectedPair`. -/
theorem rainbowConnectedPair_def (G : SimpleGraph V) (c : G.EdgeLabeling α) (u v : V) :
    RainbowConnectedPair G c u v ↔ ∃ p : G.Walk u v, p.IsRainbow c := Iff.rfl

/-- Every vertex is rainbow-connected to itself via the empty walk. -/
@[simp]
theorem rainbowConnectedPair_refl (G : SimpleGraph V) (c : G.EdgeLabeling α) (u : V) :
    RainbowConnectedPair G c u u :=
  ⟨_root_.SimpleGraph.Walk.nil, _root_.SimpleGraph.Walk.isRainbow_nil c⟩

/-- Pairwise rainbow connectivity is symmetric. -/
theorem RainbowConnectedPair.symm {c : G.EdgeLabeling α} {u v : V}
    (h : RainbowConnectedPair G c u v) : RainbowConnectedPair G c v u :=
  let ⟨p, hp⟩ := h; ⟨p.reverse, hp.reverse⟩

/-- Pairwise rainbow connectivity is equivalent to existence of a rainbow simple path. -/
theorem rainbowConnectedPair_iff_exists_isPath {c : G.EdgeLabeling α} {u v : V} :
    RainbowConnectedPair G c u v ↔ ∃ p : G.Walk u v, p.IsPath ∧ p.IsRainbow c := by
  classical
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.bypass, p.bypass_isPath, hp.bypass⟩, fun ⟨p, _, hp⟩ ↦ ⟨p, hp⟩⟩

/-- Adjacent vertices are rainbow-connected under every edge labeling. -/
theorem Adj.rainbowConnectedPair {u v : V} (h : G.Adj u v) (c : G.EdgeLabeling α) :
    RainbowConnectedPair G c u v :=
  ⟨h.toWalk, _root_.SimpleGraph.Walk.isRainbow_toWalk h c⟩

/-- An edge labeling is rainbow-connected iff every vertex pair is rainbow-connected. -/
theorem isRainbowConnectedColoring_iff_rainbowConnectedPair {c : G.EdgeLabeling α} :
    G.IsRainbowConnectedColoring c ↔ ∀ u v : V, RainbowConnectedPair G c u v :=
  isRainbowConnectedColoring_iff_forall

/-- Two vertices `u` and `v` are rainbow-connected using palette subset `S : Set α` if there is a
rainbow walk from `u` to `v` whose edge colors all belong to `S`. -/
@[expose]
def RainbowConnectedPairIn (G : SimpleGraph V) (c : G.EdgeLabeling α) (S : Set α) (u v : V) :
    Prop :=
  ∃ p : G.Walk u v, p.IsRainbow c ∧ ∀ e ∈ p.edgeList, c e ∈ S

/-- Definitional unfolding of `PaperLib.SimpleGraph.RainbowConnectedPairIn`. -/
theorem rainbowConnectedPairIn_def (G : SimpleGraph V) (c : G.EdgeLabeling α) (S : Set α)
    (u v : V) :
    RainbowConnectedPairIn G c S u v ↔
      ∃ p : G.Walk u v, p.IsRainbow c ∧ ∀ e ∈ p.edgeList, c e ∈ S := Iff.rfl

/-- Every vertex is palette-restricted rainbow-connected to itself for any `S`. -/
@[simp]
theorem rainbowConnectedPairIn_refl (G : SimpleGraph V) (c : G.EdgeLabeling α) (S : Set α)
    (u : V) : RainbowConnectedPairIn G c S u u :=
  ⟨_root_.SimpleGraph.Walk.nil, _root_.SimpleGraph.Walk.isRainbow_nil c, by simp⟩

/-- Palette-restricted rainbow connectivity is symmetric. -/
theorem RainbowConnectedPairIn.symm {c : G.EdgeLabeling α} {S : Set α} {u v : V}
    (h : RainbowConnectedPairIn G c S u v) : RainbowConnectedPairIn G c S v u := by
  rcases h with ⟨p, hp, hS⟩
  refine ⟨p.reverse, hp.reverse, fun e he ↦ hS e ?_⟩
  rwa [_root_.SimpleGraph.Walk.edgeList_reverse, List.mem_reverse] at he

/-- Palette-restricted rainbow connectivity implies unrestricted pairwise rainbow connectivity. -/
theorem RainbowConnectedPairIn.rainbowConnectedPair {c : G.EdgeLabeling α} {S : Set α} {u v : V}
    (h : RainbowConnectedPairIn G c S u v) : RainbowConnectedPair G c u v :=
  let ⟨p, hp, _⟩ := h; ⟨p, hp⟩

/-- Palette-restricted rainbow connectivity is monotone in the allowed color set `S`. -/
theorem RainbowConnectedPairIn.mono {c : G.EdgeLabeling α} {S T : Set α} (hST : S ⊆ T) {u v : V}
    (h : RainbowConnectedPairIn G c S u v) : RainbowConnectedPairIn G c T u v :=
  let ⟨p, hp, hS⟩ := h; ⟨p, hp, fun e he ↦ hST (hS e he)⟩

/-- Palette-restricted rainbow connectivity can always be witnessed by a simple path. -/
theorem rainbowConnectedPairIn_iff_exists_isPath {c : G.EdgeLabeling α} {S : Set α} {u v : V} :
    RainbowConnectedPairIn G c S u v ↔
      ∃ p : G.Walk u v, p.IsPath ∧ p.IsRainbow c ∧ ∀ e ∈ p.edgeList, c e ∈ S := by
  classical
  refine ⟨fun ⟨p, hp, hS⟩ ↦ ⟨p.bypass, p.bypass_isPath, hp.bypass, fun e he ↦ ?_⟩,
    fun ⟨p, _, hp, hS⟩ ↦ ⟨p, hp, hS⟩⟩
  exact hS e (p.edgeList_bypass_sublist.subset he)

/-- An edge labeling `c' : G.EdgeLabeling β` is a color refinement of `c : G.EdgeLabeling α` if
any two edges assigned the same color by `c'` also receive the same color under `c`. -/
@[expose]
def EdgeLabeling.IsColorRefinement (c' : G.EdgeLabeling β) (c : G.EdgeLabeling α) : Prop :=
  ∀ ⦃e₁ e₂ : G.edgeSet⦄, c' e₁ = c' e₂ → c e₁ = c e₂

/-- Definitional unfolding of `PaperLib.SimpleGraph.EdgeLabeling.IsColorRefinement`. -/
theorem EdgeLabeling.isColorRefinement_def (c' : G.EdgeLabeling β) (c : G.EdgeLabeling α) :
    EdgeLabeling.IsColorRefinement c' c ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, c' e₁ = c' e₂ → c e₁ = c e₂ := Iff.rfl

/-- Color refinement is reflexive. -/
theorem EdgeLabeling.IsColorRefinement.refl (c : G.EdgeLabeling α) :
    EdgeLabeling.IsColorRefinement c c :=
  fun _ _ h ↦ h

/-- Color refinement is transitive. -/
theorem EdgeLabeling.IsColorRefinement.trans {γ : Type*} {c'' : G.EdgeLabeling γ}
    {c' : G.EdgeLabeling β} {c : G.EdgeLabeling α}
    (h₁ : EdgeLabeling.IsColorRefinement c'' c') (h₂ : EdgeLabeling.IsColorRefinement c' c) :
    EdgeLabeling.IsColorRefinement c'' c :=
  fun _ _ h ↦ h₂ (h₁ h)

/-- If `c'` refines `c`, every walk that is rainbow under `c` remains rainbow under `c'`. -/
theorem Walk.IsRainbow.of_isColorRefinement {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α}
    {c' : G.EdgeLabeling β} (hp : p.IsRainbow c) (href : EdgeLabeling.IsColorRefinement c' c) :
    p.IsRainbow c' := by
  induction p with
  | nil => simp
  | cons h q ih =>
    rw [_root_.SimpleGraph.Walk.isRainbow_cons] at hp ⊢
    refine ⟨fun hmem ↦ hp.1 ?_, ih hp.2⟩
    rcases List.mem_map.mp hmem with ⟨e', he', heq⟩
    exact List.mem_map.mpr ⟨e', he', href heq⟩

/-- If `c'` refines `c`, pairwise rainbow connectivity under `c` transfers to `c'`. -/
theorem RainbowConnectedPair.of_isColorRefinement {c : G.EdgeLabeling α} {c' : G.EdgeLabeling β}
    {u v : V} (h : RainbowConnectedPair G c u v) (href : EdgeLabeling.IsColorRefinement c' c) :
    RainbowConnectedPair G c' u v :=
  let ⟨p, hp⟩ := h; ⟨p, Walk.IsRainbow.of_isColorRefinement hp href⟩

/-- If `c'` refines `c` and `c` makes `G` rainbow-connected, then `c'` also makes `G`
rainbow-connected. -/
theorem IsRainbowConnectedColoring.of_isColorRefinement {c : G.EdgeLabeling α}
    {c' : G.EdgeLabeling β} (h : G.IsRainbowConnectedColoring c)
    (href : EdgeLabeling.IsColorRefinement c' c) : G.IsRainbowConnectedColoring c' := by
  rw [isRainbowConnectedColoring_iff_rainbowConnectedPair] at h ⊢
  exact fun u v ↦ (h u v).of_isColorRefinement href

end PairAndRefinement

/-! ### Diameter Lower Bound and Connected Extension Upper Bound -/

section Bounds

variable {V : Type*} {G : SimpleGraph V}

/-- The extended diameter of `G` never exceeds its rainbow connection number. -/
theorem ediam_le_rainbowConnectionNumber (G : SimpleGraph V) :
    G.ediam ≤ G.rainbowConnectionNumber := by
  rw [rainbowConnectionNumber_def, le_iInf₂_iff]
  intro k hk
  rcases isKRainbowConnected_iff.mp hk with ⟨c, hc⟩
  rw [ediam_def, iSup_le_iff]
  rintro ⟨u, v⟩
  obtain ⟨p, hp⟩ := isRainbowConnectedColoring_iff_forall.mp hc u v
  exact (edist_le p).trans (Nat.cast_le.mpr (hp.length_le_card_of_fintype.trans (by simp)))

/-- For a connected graph with finitely many edges, `G.diam ≤ G.rainbowConnectionNumber.toNat`. -/
theorem Connected.diam_le_toNat_rainbowConnectionNumber [Finite G.edgeSet] (hG : G.Connected) :
    G.diam ≤ G.rainbowConnectionNumber.toNat :=
  ENat.toNat_le_toNat (ediam_le_rainbowConnectionNumber G)
    (rainbowConnectionNumber_ne_top_iff_preconnected.mpr hG.preconnected)

/-- Adjoining a vertex `w ∉ U` adjacent to some `u₀ ∈ U` increases the rainbow connection budget
of the induced subgraph by at most `1`. -/
theorem isKRainbowConnected_induce_insert_of_adj {U : Set V} {u₀ w : V} (hu₀ : u₀ ∈ U)
    (hw : w ∉ U) (hadj : G.Adj u₀ w) {k : ℕ} (hU : (G.induce U).IsKRainbowConnected k) :
    (G.induce (insert w U)).IsKRainbowConnected (k + 1) := by
  classical
  rcases isKRainbowConnected_iff.mp hU with ⟨cU, hcU⟩
  let U' : Set V := insert w U
  let emb : G.induce U →g G.induce U' :=
    { toFun := fun x ↦ ⟨x.1, Set.mem_insert_of_mem w x.2⟩
      map_rel' := fun h ↦ h }
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hmap_inj : Function.Injective emb.mapEdgeSet := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
    have hs : e₁.map emb = e₂.map emb := Subtype.mk.inj h
    exact Subtype.ext ((Sym2.map.injective hemb_inj) hs)
  let c' : (G.induce U').EdgeLabeling (Fin (k + 1)) := fun d ↦
    if h : ∃ e : (G.induce U).edgeSet, emb.mapEdgeSet e = d then
      (cU h.choose).castSucc
    else Fin.last k
  have hpull : ∀ e : (G.induce U).edgeSet, (c'.pullback emb) e = (cU e).castSucc := by
    intro e
    change c' (emb.mapEdgeSet e) = (cU e).castSucc
    have hex : ∃ e' : (G.induce U).edgeSet, emb.mapEdgeSet e' = emb.mapEdgeSet e := ⟨e, rfl⟩
    simp only [c', hex, ↓reduceDIte]
    rw [hmap_inj hex.choose_spec]
  have hlift : ∀ x y : U,
      ∃ p : (G.induce U').Walk (emb x) (emb y),
        p.IsRainbow c' ∧ ∀ d ∈ p.edgeList, c' d ≠ Fin.last k := by
    intro x y
    obtain ⟨p, hp⟩ := isRainbowConnectedColoring_iff_forall.mp hcU x y
    refine ⟨p.map emb, ?_, fun d hd ↦ ?_⟩
    · rw [_root_.SimpleGraph.Walk.isRainbow_map_iff,
        show c'.pullback emb = cU.compRight Fin.castSucc from by
          funext e; exact hpull e]
      exact hp.compRight_of_injective (Fin.castSucc_injective k)
    · rw [_root_.SimpleGraph.Walk.edgeList_map] at hd
      rcases List.mem_map.mp hd with ⟨e, _, rfl⟩
      change (c'.pullback emb) e ≠ Fin.last k
      rw [hpull e]
      exact Fin.castSucc_ne_last _
  have hw_edge : ∀ z : U', z.1 = w → ∀ y : U, ∀ hzw : (G.induce U').Adj z (emb y),
      c' ⟨s(z, emb y), hzw⟩ = Fin.last k := by
    intro z hzw_eq y hzw
    have hnot : ¬ ∃ e : (G.induce U).edgeSet, emb.mapEdgeSet e = ⟨s(z, emb y), hzw⟩ := by
      rintro ⟨⟨e, he⟩, heq⟩
      induction e using Sym2.ind with
      | _ p q =>
        have hs : s(emb p, emb q) = s(z, emb y) := Subtype.mk.inj heq
        rcases Sym2.eq_iff.mp hs with ⟨hpz, _⟩ | ⟨_, hqz⟩
        · exact hw (hzw_eq ▸ (congrArg Subtype.val hpz) ▸ p.2)
        · exact hw (hzw_eq ▸ (congrArg Subtype.val hqz.symm) ▸ q.2)
    simp only [c', hnot, ↓reduceDIte]
  refine ⟨c', isRainbowConnectedColoring_iff_forall.mpr fun a b ↦ ?_⟩
  by_cases ha : a.1 ∈ U
  · by_cases hb : b.1 ∈ U
    · obtain ⟨p, hp, _⟩ := hlift ⟨a.1, ha⟩ ⟨b.1, hb⟩
      exact ⟨p.copy (Subtype.ext rfl) (Subtype.ext rfl), by simpa using hp⟩
    · have hbw : b.1 = w := Or.resolve_right b.2 hb
      obtain ⟨p, hp, hne_last⟩ := hlift ⟨a.1, ha⟩ ⟨u₀, hu₀⟩
      have hadj' : (G.induce U').Adj (emb ⟨u₀, hu₀⟩) b := by change G.Adj u₀ b.1; rwa [hbw]
      have hc_last : c' ⟨s(emb ⟨u₀, hu₀⟩, b), hadj'⟩ = Fin.last k := by
        rw [show (⟨s(emb ⟨u₀, hu₀⟩, b), hadj'⟩ : (G.induce U').edgeSet) =
          ⟨s(b, emb ⟨u₀, hu₀⟩), hadj'.symm⟩ from Subtype.ext Sym2.eq_swap]
        exact hw_edge b hbw ⟨u₀, hu₀⟩ hadj'.symm
      refine ⟨(p.copy (Subtype.ext rfl) rfl).append hadj'.toWalk, ?_⟩
      rw [_root_.SimpleGraph.Walk.isRainbow_append]
      refine ⟨by simpa using hp, _root_.SimpleGraph.Walk.isRainbow_toWalk hadj' c', ?_⟩
      simp only [Adj.toWalk, _root_.SimpleGraph.Walk.edgeList_cons,
        _root_.SimpleGraph.Walk.edgeList_nil, List.map_cons, List.map_nil,
        List.disjoint_singleton]
      rintro hmem
      rcases List.mem_map.mp hmem with ⟨d, hd, hd_eq⟩
      rw [_root_.SimpleGraph.Walk.edgeList_copy] at hd
      exact hne_last d hd (hd_eq.trans hc_last)
  · have haw : a.1 = w := Or.resolve_right a.2 ha
    by_cases hb : b.1 ∈ U
    · obtain ⟨p, hp, hne_last⟩ := hlift ⟨u₀, hu₀⟩ ⟨b.1, hb⟩
      have hadj' : (G.induce U').Adj a (emb ⟨u₀, hu₀⟩) := by
        change G.Adj a.1 u₀; rw [haw]; exact hadj.symm
      refine ⟨_root_.SimpleGraph.Walk.cons hadj' (p.copy rfl (Subtype.ext rfl)), ?_⟩
      rw [_root_.SimpleGraph.Walk.isRainbow_cons, hw_edge a haw ⟨u₀, hu₀⟩ hadj']
      refine ⟨fun hmem ↦ ?_, by simpa using hp⟩
      rcases List.mem_map.mp hmem with ⟨d, hd, hd_eq⟩
      rw [_root_.SimpleGraph.Walk.edgeList_copy] at hd
      exact hne_last d hd hd_eq
    · have hbw : b.1 = w := Or.resolve_right b.2 hb
      have hab : a = b := Subtype.ext (haw.trans hbw.symm)
      subst hab
      exact ⟨_root_.SimpleGraph.Walk.nil, _root_.SimpleGraph.Walk.isRainbow_nil c'⟩

/-- If `G` is connected on a finite vertex type `V` and `(G.induce U).IsKRainbowConnected k` for a
nonempty subset `U : Set V`, then `G.IsKRainbowConnected (k + Uᶜ.ncard)`. -/
theorem Connected.isKRainbowConnected_add_compl_ncard [Finite V] (hG : G.Connected)
    {U : Set V} (hUne : U.Nonempty) {k : ℕ} (hU : (G.induce U).IsKRainbowConnected k) :
    G.IsKRainbowConnected (k + Uᶜ.ncard) := by
  classical
  have haux : ∀ m : ℕ, ∀ U : Set V, U.Nonempty → Uᶜ.ncard = m →
      ∀ k : ℕ, (G.induce U).IsKRainbowConnected k → G.IsKRainbowConnected (k + m) := by
    intro m
    induction m with
    | zero =>
      intro U _ hm0 k hUk
      have hU_univ : U = Set.univ :=
        Set.compl_empty_iff.mp ((Set.ncard_eq_zero (hs := Set.toFinite Uᶜ)).mp hm0)
      subst hU_univ
      rw [Nat.add_zero]
      exact (G.induceUnivIso.isKRainbowConnected_iff).mp hUk
    | succ m ih =>
      intro U hUne hm k hUk
      have hcompl_ne : Uᶜ.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
      rcases hUne with ⟨u₁, hu₁⟩
      rcases hcompl_ne with ⟨v₁, hv₁⟩
      obtain ⟨p⟩ := hG.preconnected u₁ v₁
      have hex_step : ∃ u₀ ∈ U, ∃ w ∉ U, G.Adj u₀ w := by
        clear hm hUk
        induction p with
        | nil => exact (hv₁ hu₁).elim
        | @cons a b _ hab _ ihq =>
          by_cases hb : b ∈ U
          · exact ihq hb hv₁
          · exact ⟨a, hu₁, b, hb, hab⟩
      rcases hex_step with ⟨u₀, hu₀, w, hw, hadj⟩
      have hstep := isKRainbowConnected_induce_insert_of_adj hu₀ hw hadj hUk
      have hcompl_eq : (insert w U)ᶜ = Uᶜ \ {w} := by ext x; simp [and_comm]
      have hw_mem : w ∈ Uᶜ := hw
      have hm' : (insert w U)ᶜ.ncard = m := by
        have hadd := Set.ncard_sdiff_singleton_add_one hw_mem (Set.toFinite Uᶜ)
        rw [hcompl_eq]; omega
      have hres := ih (insert w U) ⟨w, Set.mem_insert w U⟩ hm' (k + 1) hstep
      rwa [show k + 1 + m = k + (m + 1) by omega] at hres
  exact haux Uᶜ.ncard U hUne rfl k hU

/-- Every finite connected graph on `n` vertices is `(n - 1)`-rainbow-connected. -/
theorem Connected.isKRainbowConnected_card_sub_one [Fintype V] (hG : G.Connected) :
    G.IsKRainbowConnected (Fintype.card V - 1) := by
  rcases hG.nonempty with ⟨v₀⟩
  have hsing : (G.induce ({v₀} : Set V)).IsKRainbowConnected 0 :=
    isKRainbowConnected_of_subsingleton _ 0
  have h := Connected.isKRainbowConnected_add_compl_ncard hG ⟨v₀, rfl⟩ hsing
  have hnc : ({v₀} : Set V)ᶜ.ncard = Fintype.card V - 1 := by
    have hsum := Set.ncard_add_ncard_compl ({v₀} : Set V)
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at hsum
    omega
  rwa [Nat.zero_add, hnc] at h

/-- Every finite connected graph on `n` vertices has rainbow connection number at most `n - 1`. -/
theorem Connected.rainbowConnectionNumber_le_card_sub_one [Fintype V] (hG : G.Connected) :
    G.rainbowConnectionNumber ≤ (Fintype.card V - 1 : ℕ) :=
  rainbowConnectionNumber_le_iff_isKRainbowConnected.mpr
    (Connected.isKRainbowConnected_card_sub_one hG)

end Bounds

/-! ### Strongly Rainbow-Connected Edge Colorings -/

section StrongRainbowConnectedColoring

variable {V W α β : Type*} {G : SimpleGraph V}

/-- An edge labeling `c : G.EdgeLabeling α` is *strongly rainbow-connected* if every pair of
distinct vertices `u ≠ v` is joined by a geodesic rainbow walk in `G`. -/
@[expose]
def IsStrongRainbowConnectedColoring (G : SimpleGraph V) (c : G.EdgeLabeling α) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsGeodesic ∧ p.IsRainbow c

/-- Alias for `PaperLib.SimpleGraph.IsStrongRainbowConnectedColoring`. -/
abbrev IsStrongRainbowColoring (G : SimpleGraph V) (c : G.EdgeLabeling α) : Prop :=
  IsStrongRainbowConnectedColoring G c

/-- Definitional expansion of `PaperLib.SimpleGraph.IsStrongRainbowConnectedColoring`. -/
theorem isStrongRainbowConnectedColoring_def (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    IsStrongRainbowConnectedColoring G c =
      (∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsGeodesic ∧ p.IsRainbow c) := rfl

@[grind =]
theorem isStrongRainbowConnectedColoring_iff {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    IsStrongRainbowConnectedColoring G c ↔
      ∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsGeodesic ∧ p.IsRainbow c :=
  Iff.rfl

/-- Equivalent characterization dropping the `u ≠ v` guard, since `Walk.nil` is both geodesic
and rainbow. -/
theorem isStrongRainbowConnectedColoring_iff_forall {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    IsStrongRainbowConnectedColoring G c ↔
      ∀ u v : V, ∃ p : G.Walk u v, p.IsGeodesic ∧ p.IsRainbow c := by
  refine ⟨fun hc u v ↦ ?_, fun h u v _ ↦ h u v⟩
  by_cases huv : u = v
  · subst huv
    exact ⟨_root_.SimpleGraph.Walk.nil, _root_.SimpleGraph.Walk.isGeodesic_nil,
      _root_.SimpleGraph.Walk.isRainbow_nil c⟩
  · exact hc huv

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsStrongRainbowColoring` in terms of extended
distance. -/
theorem isStrongRainbowColoring_def (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    IsStrongRainbowColoring G c ↔
      ∀ u v : V, ∃ p : G.Walk u v, p.IsRainbow c ∧ (p.length : ℕ∞) = G.edist u v := by
  rw [IsStrongRainbowColoring, isStrongRainbowConnectedColoring_iff_forall]
  simp only [_root_.SimpleGraph.Walk.isGeodesic_iff_edist, and_comm]

/-- Every strongly rainbow-connected edge labeling is rainbow-connected. -/
theorem IsStrongRainbowConnectedColoring.isRainbowConnectedColoring {c : G.EdgeLabeling α}
    (hc : IsStrongRainbowConnectedColoring G c) : G.IsRainbowConnectedColoring c :=
  fun _ _ huv ↦ let ⟨p, _, hp⟩ := hc huv; ⟨p, hp⟩

/-- Every strong rainbow coloring of `G` is a rainbow-connected coloring of `G`. -/
theorem IsStrongRainbowColoring.isRainbowConnectedColoring {c : G.EdgeLabeling α}
    (h : IsStrongRainbowColoring G c) : G.IsRainbowConnectedColoring c :=
  IsStrongRainbowConnectedColoring.isRainbowConnectedColoring h

/-- Any graph admitting a strongly rainbow-connected edge labeling is preconnected. -/
theorem IsStrongRainbowConnectedColoring.preconnected {c : G.EdgeLabeling α}
    (hc : IsStrongRainbowConnectedColoring G c) : G.Preconnected :=
  hc.isRainbowConnectedColoring.preconnected

/-- Any graph on a nonempty vertex type admitting a strongly rainbow-connected edge labeling is
connected. -/
theorem IsStrongRainbowConnectedColoring.connected [Nonempty V] {c : G.EdgeLabeling α}
    (hc : IsStrongRainbowConnectedColoring G c) : G.Connected :=
  hc.isRainbowConnectedColoring.connected

/-- Every edge labeling of a graph on a subsingleton vertex type is vacuously strongly
rainbow-connected. -/
theorem IsStrongRainbowConnectedColoring.of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    (c : G.EdgeLabeling α) : IsStrongRainbowConnectedColoring G c := fun u v huv ↦
  (huv (Subsingleton.elim u v)).elim

/-- Post-composing a strongly rainbow-connected edge labeling with an injective color map
preserves strong rainbow-connectedness. -/
theorem IsStrongRainbowConnectedColoring.compRight_of_injective {c : G.EdgeLabeling α}
    (hc : IsStrongRainbowConnectedColoring G c) {f : α → β} (hf : Function.Injective f) :
    IsStrongRainbowConnectedColoring G (c.compRight f) := fun _ _ huv ↦
  let ⟨p, hgeo, hrain⟩ := hc huv
  ⟨p, hgeo, hrain.compRight_of_injective hf⟩

/-- Post-composing with an injective color map preserves and reflects strong
rainbow-connectedness. -/
@[simp]
theorem isStrongRainbowConnectedColoring_compRight_iff_of_injective {c : G.EdgeLabeling α}
    {f : α → β} (hf : Function.Injective f) :
    IsStrongRainbowConnectedColoring G (c.compRight f) ↔ IsStrongRainbowConnectedColoring G c := by
  simp only [isStrongRainbowConnectedColoring_iff,
    _root_.SimpleGraph.Walk.isRainbow_compRight_iff_of_injective _ _ hf]

/-- On a preconnected graph, any injective edge labeling is strongly rainbow-connected. -/
theorem Preconnected.isStrongRainbowConnectedColoring_of_injective (hG : G.Preconnected)
    {c : G.EdgeLabeling α} (hc : Function.Injective (c ·)) :
    IsStrongRainbowConnectedColoring G c := by
  intro u v _
  obtain ⟨p, hp⟩ := (hG u v).exists_walk_length_eq_dist
  have hgeo : p.IsGeodesic := _root_.SimpleGraph.Walk.isGeodesic_iff.mpr hp
  exact ⟨p, hgeo, hgeo.isPath.isTrail.isRainbow_of_injective hc⟩

/-- Every edge labeling of the complete graph `⊤` is strongly rainbow-connected via single-edge
geodesics. -/
theorem isStrongRainbowConnectedColoring_top (c : (⊤ : SimpleGraph V).EdgeLabeling α) :
    IsStrongRainbowConnectedColoring (⊤ : SimpleGraph V) c := fun u v huv ↦
  let hadj : (⊤ : SimpleGraph V).Adj u v := (top_adj u v).mpr huv
  ⟨hadj.toWalk, Walk.isGeodesic_toWalk hadj, _root_.SimpleGraph.Walk.isRainbow_toWalk hadj c⟩

/-- Graph isomorphisms preserve and reflect strongly rainbow-connected edge labelings under
pullback. -/
theorem Iso.isStrongRainbowConnectedColoring_pullback_iff {G' : SimpleGraph W} (e : G ≃g G')
    (c' : G'.EdgeLabeling α) :
    IsStrongRainbowConnectedColoring G (c'.pullback e.toHom) ↔
      IsStrongRainbowConnectedColoring G' c' := by
  refine ⟨fun h u' v' huv' ↦ ?_, fun h u v huv ↦ ?_⟩
  · have hne : e.symm u' ≠ e.symm v' := fun heq ↦ huv' (e.symm.injective heq)
    obtain ⟨p, hgeo, hrain⟩ := h hne
    refine ⟨(p.map e.toHom).copy (e.apply_symm_apply u') (e.apply_symm_apply v'), ?_, ?_⟩
    · exact (Walk.isGeodesic_copy _ _ _).mpr (hgeo.map_iso e)
    · exact (_root_.SimpleGraph.Walk.isRainbow_copy _ _ _ _).mpr hrain.map
  · obtain ⟨p, hgeo, hrain⟩ := h (e.injective.ne huv)
    refine ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v), ?_, ?_⟩
    · exact (Walk.isGeodesic_copy _ _ _).mpr (hgeo.map_iso e.symm)
    · rw [_root_.SimpleGraph.Walk.isRainbow_copy, _root_.SimpleGraph.Walk.isRainbow_map_iff]
      have hpb : (c'.pullback e.toHom).pullback e.symm.toHom = c' := by
        funext ⟨x, hx⟩
        change c' (e.mapEdgeSet (e.mapEdgeSet.symm ⟨x, hx⟩)) = c' ⟨x, hx⟩
        rw [Equiv.apply_symm_apply]
      rwa [hpb]

end StrongRainbowConnectedColoring

/-! ### `k`-Strong-Rainbow-Connectedness, Strong Rainbow Connection Number, and Rainbow Diameter -/

section StrongRainbowConnectionNumber

variable {V W : Type*} {G : SimpleGraph V}

/-- A simple graph `G` is *`k`-strongly-rainbow-connected* if it admits a strongly
rainbow-connected edge labeling using `Fin k` as its color palette. -/
@[expose]
def IsKStrongRainbowConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : G.EdgeLabeling (Fin k), IsStrongRainbowConnectedColoring G c

/-- Definitional expansion of `PaperLib.SimpleGraph.IsKStrongRainbowConnected`. -/
theorem isKStrongRainbowConnected_def (G : SimpleGraph V) (k : ℕ) :
    IsKStrongRainbowConnected G k =
      (∃ c : G.EdgeLabeling (Fin k), IsStrongRainbowConnectedColoring G c) := rfl

@[grind =]
theorem isKStrongRainbowConnected_iff {G : SimpleGraph V} {k : ℕ} :
    IsKStrongRainbowConnected G k ↔
      ∃ c : G.EdgeLabeling (Fin k), IsStrongRainbowConnectedColoring G c :=
  Iff.rfl

/-- Increasing the color budget preserves `k`-strong-rainbow-connectedness. -/
theorem IsKStrongRainbowConnected.mono {k l : ℕ} (hkl : k ≤ l)
    (h : IsKStrongRainbowConnected G k) : IsKStrongRainbowConnected G l :=
  let ⟨c, hc⟩ := h
  ⟨c.compRight (Fin.castLE hkl), hc.compRight_of_injective (Fin.castLE_injective hkl)⟩

/-- Monotonicity of `PaperLib.SimpleGraph.IsKStrongRainbowConnected` in the color budget. -/
theorem isKStrongRainbowConnected_mono {k l : ℕ} (hkl : k ≤ l)
    (h : IsKStrongRainbowConnected G k) : IsKStrongRainbowConnected G l :=
  h.mono hkl

/-- Every `k`-strongly-rainbow-connected graph is `k`-rainbow-connected. -/
theorem IsKStrongRainbowConnected.isKRainbowConnected {k : ℕ}
    (h : IsKStrongRainbowConnected G k) : G.IsKRainbowConnected k :=
  let ⟨c, hc⟩ := h
  ⟨c, hc.isRainbowConnectedColoring⟩

/-- Every `k`-strongly-rainbow-connected graph is preconnected. -/
theorem IsKStrongRainbowConnected.preconnected {k : ℕ} (h : IsKStrongRainbowConnected G k) :
    G.Preconnected :=
  h.isKRainbowConnected.preconnected

/-- Every `k`-strongly-rainbow-connected graph on a nonempty vertex type is connected. -/
theorem IsKStrongRainbowConnected.connected [Nonempty V] {k : ℕ}
    (h : IsKStrongRainbowConnected G k) : G.Connected :=
  h.isKRainbowConnected.connected

/-- On a subsingleton vertex type, every graph is `k`-strongly-rainbow-connected for every `k : ℕ`
(including `k = 0`, since `G.edgeSet` is empty). -/
theorem isKStrongRainbowConnected_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (k : ℕ) :
    IsKStrongRainbowConnected G k := by
  have hempty : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with
    | _ u v => exact G.ne_of_adj he (Subsingleton.elim u v)⟩
  exact ⟨fun e ↦ isEmptyElim e, IsStrongRainbowConnectedColoring.of_subsingleton G _⟩

/-- A graph is `0`-strongly-rainbow-connected if and only if its vertex type is a subsingleton. -/
@[simp]
theorem isKStrongRainbowConnected_zero_iff : IsKStrongRainbowConnected G 0 ↔ Subsingleton V :=
  ⟨fun h ↦ isKRainbowConnected_zero_iff.mp h.isKRainbowConnected,
    fun _ ↦ isKStrongRainbowConnected_of_subsingleton G 0⟩

/-- A graph is `1`-strongly-rainbow-connected if and only if it is complete (`G = ⊤`). -/
@[simp]
theorem isKStrongRainbowConnected_one_iff : IsKStrongRainbowConnected G 1 ↔ G = ⊤ :=
  ⟨fun h ↦ isKRainbowConnected_one_iff.mp h.isKRainbowConnected, fun h ↦ by
    subst h
    exact ⟨fun _ ↦ 0, isStrongRainbowConnectedColoring_top _⟩⟩

/-- Any graph admitting a strongly rainbow-connected labeling with a finite color type `α` is
`Fintype.card α`-strongly-rainbow-connected. -/
theorem IsStrongRainbowConnectedColoring.isKStrongRainbowConnected {α : Type*} [Fintype α]
    {c : G.EdgeLabeling α} (hc : IsStrongRainbowConnectedColoring G c) :
    IsKStrongRainbowConnected G (Fintype.card α) :=
  ⟨c.compRight (Fintype.equivFin α), hc.compRight_of_injective (Fintype.equivFin α).injective⟩

/-- Graph isomorphisms preserve `k`-strong-rainbow-connectedness. -/
theorem Iso.isKStrongRainbowConnected_iff {G' : SimpleGraph W} (e : G ≃g G') {k : ℕ} :
    IsKStrongRainbowConnected G k ↔ IsKStrongRainbowConnected G' k := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c.pullback e.symm.toHom, ?_⟩, fun ⟨c', hc'⟩ ↦
      ⟨c'.pullback e.toHom, (Iso.isStrongRainbowConnectedColoring_pullback_iff e c').mpr hc'⟩⟩
  exact (Iso.isStrongRainbowConnectedColoring_pullback_iff e.symm c).mpr hc

/-- For a positive color budget `0 < k`, a graph is `k`-strongly-rainbow-connected if and only if
it admits a strongly rainbow-connected edge labeling induced by a map `Sym2 V → Fin k` on all
unordered vertex pairs. -/
theorem isKStrongRainbowConnected_iff_exists_sym2 {k : ℕ} (hk : 0 < k) :
    IsKStrongRainbowConnected G k ↔
      ∃ c₀ : Sym2 V → Fin k,
        IsStrongRainbowConnectedColoring G (_root_.SimpleGraph.EdgeLabeling.ofSym2 G c₀) := by
  rw [isKStrongRainbowConnected_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨c₀, hc₀⟩ ↦
    ⟨_root_.SimpleGraph.EdgeLabeling.ofSym2 G c₀, hc₀⟩⟩
  classical
  let c₀ : Sym2 V → Fin k := fun e ↦ if he : e ∈ G.edgeSet then c ⟨e, he⟩ else ⟨0, hk⟩
  refine ⟨c₀, ?_⟩
  have hEq : _root_.SimpleGraph.EdgeLabeling.ofSym2 G c₀ = c := by
    funext ⟨e, he⟩
    simp [c₀, he]
  rwa [hEq]

/-- The *strong rainbow connection number* $\mathrm{src}(G) \in \mathbb{N}\cup\{\infty\}$ (also
called the *rainbow diameter* $\mathrm{rd}(G)$) of a simple graph `G`, defined as the infimum of
all `k : ℕ` for which `G` is `k`-strongly-rainbow-connected (taking value `⊤` when no finite
strongly rainbow-connected edge labeling exists, in particular when `G` is not preconnected). -/
@[expose]
noncomputable def strongRainbowConnectionNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred (IsKStrongRainbowConnected G), (n : ℕ∞)

/-- Alias for `PaperLib.SimpleGraph.strongRainbowConnectionNumber`. -/
noncomputable abbrev rainbowDiameter (G : SimpleGraph V) : ℕ∞ :=
  strongRainbowConnectionNumber G

/-- Definitional expansion of `PaperLib.SimpleGraph.strongRainbowConnectionNumber`. -/
theorem strongRainbowConnectionNumber_def (G : SimpleGraph V) :
    strongRainbowConnectionNumber G =
      ⨅ n ∈ Set.ofPred (IsKStrongRainbowConnected G), (n : ℕ∞) := rfl

/-- Definitional unfolding of `PaperLib.SimpleGraph.rainbowDiameter`. -/
theorem rainbowDiameter_def (G : SimpleGraph V) :
    rainbowDiameter G = ⨅ n ∈ Set.ofPred (IsKStrongRainbowConnected G), (n : ℕ∞) := rfl

/-- Characterization of
`strongRainbowConnectionNumber G = sInf {k | IsKStrongRainbowConnected G k}` whenever `G` is
`k`-strongly-rainbow-connected for some `k`. -/
theorem IsKStrongRainbowConnected.strongRainbowConnectionNumber_eq_sInf {k : ℕ}
    (hk : IsKStrongRainbowConnected G k) :
    strongRainbowConnectionNumber G = sInf {n : ℕ | IsKStrongRainbowConnected G n} := by
  rw [ENat.natCast_sInf ⟨k, hk⟩, strongRainbowConnectionNumber]

/-- A `k`-strongly-rainbow-connected graph satisfies `strongRainbowConnectionNumber G ≤ k`. -/
theorem IsKStrongRainbowConnected.strongRainbowConnectionNumber_le {k : ℕ}
    (hk : IsKStrongRainbowConnected G k) : strongRainbowConnectionNumber G ≤ k := by
  rw [hk.strongRainbowConnectionNumber_eq_sInf]
  exact Nat.cast_le.mpr (Nat.sInf_le hk)

/-- `strongRainbowConnectionNumber G` is finite iff `G` is `k`-strongly-rainbow-connected for some
`k : ℕ`. -/
theorem strongRainbowConnectionNumber_ne_top_iff_exists :
    strongRainbowConnectionNumber G ≠ ⊤ ↔ ∃ k : ℕ, IsKStrongRainbowConnected G k := by
  simp [strongRainbowConnectionNumber]

/-- Lower-bound characterization of `PaperLib.SimpleGraph.strongRainbowConnectionNumber`. -/
theorem le_strongRainbowConnectionNumber_iff {k : ℕ} :
    (k : ℕ∞) ≤ strongRainbowConnectionNumber G ↔
      ∀ m : ℕ, IsKStrongRainbowConnected G m → k ≤ m := by
  simp [strongRainbowConnectionNumber]

/-- Upper-bound threshold characterization: `strongRainbowConnectionNumber G ≤ k` if and only if
`IsKStrongRainbowConnected G k`. -/
theorem strongRainbowConnectionNumber_le_iff_isKStrongRainbowConnected {k : ℕ} :
    strongRainbowConnectionNumber G ≤ k ↔ IsKStrongRainbowConnected G k := by
  refine ⟨fun h ↦ ?_, IsKStrongRainbowConnected.strongRainbowConnectionNumber_le⟩
  have hne : strongRainbowConnectionNumber G ≠ ⊤ := (h.trans_lt (ENat.natCast_lt_top k)).ne
  obtain ⟨m, hm⟩ := strongRainbowConnectionNumber_ne_top_iff_exists.mp hne
  rw [hm.strongRainbowConnectionNumber_eq_sInf, Nat.cast_le] at h
  have hmem : IsKStrongRainbowConnected G (sInf {n : ℕ | IsKStrongRainbowConnected G n}) :=
    Nat.sInf_mem (⟨m, hm⟩ : {n : ℕ | IsKStrongRainbowConnected G n}.Nonempty)
  exact hmem.mono h

/-- Threshold equivalence `rainbowDiameter G ≤ k ↔ IsKStrongRainbowConnected G k`. -/
theorem rainbowDiameter_le_iff_isKStrongRainbowConnected {k : ℕ} :
    rainbowDiameter G ≤ k ↔ IsKStrongRainbowConnected G k :=
  strongRainbowConnectionNumber_le_iff_isKStrongRainbowConnected

/-- The rainbow connection number is always bounded above by the strong rainbow connection
number: `G.rainbowConnectionNumber ≤ strongRainbowConnectionNumber G`. -/
theorem rainbowConnectionNumber_le_strongRainbowConnectionNumber :
    G.rainbowConnectionNumber ≤ strongRainbowConnectionNumber G := by
  rw [strongRainbowConnectionNumber]
  simp only [Set.mem_ofPred_eq, le_iInf_iff]
  intro k hk
  exact hk.isKRainbowConnected.rainbowConnectionNumber_le

/-- The rainbow connection number never exceeds the rainbow diameter (`rc(G) ≤ rd(G)`). -/
theorem rainbowConnectionNumber_le_rainbowDiameter (G : SimpleGraph V) :
    G.rainbowConnectionNumber ≤ rainbowDiameter G :=
  rainbowConnectionNumber_le_strongRainbowConnectionNumber

/-- `strongRainbowConnectionNumber G = k + 1` if and only if `G` is
`(k + 1)`-strongly-rainbow-connected and not `k`-strongly-rainbow-connected. -/
theorem strongRainbowConnectionNumber_eq_add_one_iff {k : ℕ} :
    strongRainbowConnectionNumber G = k + 1 ↔
      IsKStrongRainbowConnected G (k + 1) ∧ ¬ IsKStrongRainbowConnected G k := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top k), ← not_le,
    strongRainbowConnectionNumber_le_iff_isKStrongRainbowConnected, ← Nat.cast_add_one,
    strongRainbowConnectionNumber_le_iff_isKStrongRainbowConnected]

/-- Lower-bound threshold characterization: `(k : ℕ∞) + 1 ≤ strongRainbowConnectionNumber G` if
and only if `G` is not `k`-strongly-rainbow-connected. -/
theorem add_one_le_strongRainbowConnectionNumber_iff {k : ℕ} :
    (k : ℕ∞) + 1 ≤ strongRainbowConnectionNumber G ↔ ¬ IsKStrongRainbowConnected G k := by
  rw [ENat.add_one_le_iff (ENat.natCast_ne_top k), ← not_le,
    strongRainbowConnectionNumber_le_iff_isKStrongRainbowConnected]

/-- If `G` is not `k`-strongly-rainbow-connected, then
`(k : ℕ∞) + 1 ≤ strongRainbowConnectionNumber G`. -/
theorem add_one_le_strongRainbowConnectionNumber_of_not_isKStrongRainbowConnected {k : ℕ}
    (h : ¬ IsKStrongRainbowConnected G k) : (k : ℕ∞) + 1 ≤ strongRainbowConnectionNumber G :=
  add_one_le_strongRainbowConnectionNumber_iff.mpr h

/-- `strongRainbowConnectionNumber G = 0` if and only if `V` is a subsingleton. -/
@[simp]
theorem strongRainbowConnectionNumber_eq_zero_iff :
    strongRainbowConnectionNumber G = 0 ↔ Subsingleton V := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero,
    strongRainbowConnectionNumber_le_iff_isKStrongRainbowConnected,
    isKStrongRainbowConnected_zero_iff]

/-- Every graph on a subsingleton vertex type has strong rainbow connection number `0`. -/
@[simp]
theorem strongRainbowConnectionNumber_eq_zero_of_subsingleton [Subsingleton V]
    (G : SimpleGraph V) : strongRainbowConnectionNumber G = 0 :=
  strongRainbowConnectionNumber_eq_zero_iff.mpr ‹Subsingleton V›

/-- Any graph that is not preconnected has strong rainbow connection number `⊤`. -/
theorem strongRainbowConnectionNumber_eq_top_of_not_preconnected (h : ¬ G.Preconnected) :
    strongRainbowConnectionNumber G = ⊤ := by
  by_contra hne
  obtain ⟨k, hk⟩ := strongRainbowConnectionNumber_ne_top_iff_exists.mp hne
  exact h hk.preconnected

/-- On a preconnected graph with finitely many edges, coloring all edges distinctly shows
`IsKStrongRainbowConnected G G.edgeSet.ncard`. -/
theorem Preconnected.isKStrongRainbowConnected_ncard_edgeSet [Finite G.edgeSet]
    (hG : G.Preconnected) : IsKStrongRainbowConnected G G.edgeSet.ncard := by
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hc : IsStrongRainbowConnectedColoring G (id : G.EdgeLabeling G.edgeSet) :=
    Preconnected.isStrongRainbowConnectedColoring_of_injective hG Function.injective_id
  have hcard : Fintype.card G.edgeSet = G.edgeSet.ncard := Set.fintypeCard_eq_ncard G.edgeSet
  exact hcard ▸ hc.isKStrongRainbowConnected

/-- On a preconnected graph with finitely many edges,
`strongRainbowConnectionNumber G ≤ G.edgeSet.ncard`. -/
theorem Preconnected.strongRainbowConnectionNumber_le_ncard_edgeSet [Finite G.edgeSet]
    (hG : G.Preconnected) : strongRainbowConnectionNumber G ≤ G.edgeSet.ncard :=
  (Preconnected.isKStrongRainbowConnected_ncard_edgeSet hG).strongRainbowConnectionNumber_le

/-- Every finite preconnected graph on `n` vertices satisfies `rd(G) ≤ |E(G)|` (and hence
`rd(G) ≤ n(n - 1) / 2`). -/
theorem Preconnected.rainbowDiameter_le_ncard_edgeSet [Finite G.edgeSet] (hG : G.Preconnected) :
    rainbowDiameter G ≤ (G.edgeSet.ncard : ℕ) :=
  Preconnected.strongRainbowConnectionNumber_le_ncard_edgeSet hG

/-- On a connected graph with finitely many edges,
`strongRainbowConnectionNumber G ≤ G.edgeSet.ncard`. -/
theorem Connected.strongRainbowConnectionNumber_le_ncard_edgeSet [Finite G.edgeSet]
    (hG : G.Connected) : strongRainbowConnectionNumber G ≤ G.edgeSet.ncard :=
  Preconnected.strongRainbowConnectionNumber_le_ncard_edgeSet hG.preconnected

/-- For a graph with finitely many edges, `strongRainbowConnectionNumber G ≠ ⊤` iff
`G.Preconnected`. -/
theorem strongRainbowConnectionNumber_ne_top_iff_preconnected [Finite G.edgeSet] :
    strongRainbowConnectionNumber G ≠ ⊤ ↔ G.Preconnected :=
  ⟨fun hne ↦ by
      obtain ⟨k, hk⟩ := strongRainbowConnectionNumber_ne_top_iff_exists.mp hne
      exact hk.preconnected,
    fun hG ↦ ((Preconnected.strongRainbowConnectionNumber_le_ncard_edgeSet hG).trans_lt
      (ENat.natCast_lt_top _)).ne⟩

/-- For a graph with finitely many edges, `strongRainbowConnectionNumber G = ⊤` iff
`¬ G.Preconnected`. -/
theorem strongRainbowConnectionNumber_eq_top_iff_not_preconnected [Finite G.edgeSet] :
    strongRainbowConnectionNumber G = ⊤ ↔ ¬ G.Preconnected := by
  rw [← not_iff_not, not_not]
  exact strongRainbowConnectionNumber_ne_top_iff_preconnected

/-- Every nontrivial graph has strong rainbow connection number at least `1`. -/
theorem one_le_strongRainbowConnectionNumber [Nontrivial V] (G : SimpleGraph V) :
    1 ≤ strongRainbowConnectionNumber G := by
  rw [Order.one_le_iff_pos, pos_iff_ne_zero]
  exact strongRainbowConnectionNumber_eq_zero_iff.not.mpr (not_subsingleton V)

/-- Any `k`-strongly-rainbow-connected graph admits a strongly rainbow-connected coloring with
`(strongRainbowConnectionNumber G).toNat` colors. -/
theorem IsKStrongRainbowConnected.isKStrongRainbowConnected_toNat {k : ℕ}
    (hk : IsKStrongRainbowConnected G k) :
    IsKStrongRainbowConnected G (strongRainbowConnectionNumber G).toNat := by
  have hmem : IsKStrongRainbowConnected G (sInf {n : ℕ | IsKStrongRainbowConnected G n}) :=
    Nat.sInf_mem (⟨k, hk⟩ : {n : ℕ | IsKStrongRainbowConnected G n}.Nonempty)
  rwa [hk.strongRainbowConnectionNumber_eq_sInf, ENat.toNat_natCast]

/-- Whenever `strongRainbowConnectionNumber G ≠ ⊤`, `G` is
`(strongRainbowConnectionNumber G).toNat`-strongly-rainbow-connected. -/
theorem isKStrongRainbowConnected_toNat_of_ne_top (h : strongRainbowConnectionNumber G ≠ ⊤) :
    IsKStrongRainbowConnected G (strongRainbowConnectionNumber G).toNat :=
  let ⟨_, hk⟩ := strongRainbowConnectionNumber_ne_top_iff_exists.mp h
  hk.isKStrongRainbowConnected_toNat

/-- On a preconnected graph with finitely many edges, `G` admits a strongly rainbow-connected edge
labeling using `(strongRainbowConnectionNumber G).toNat` colors. -/
theorem Preconnected.isKStrongRainbowConnected_toNat [Finite G.edgeSet] (hG : G.Preconnected) :
    IsKStrongRainbowConnected G (strongRainbowConnectionNumber G).toNat :=
  (Preconnected.isKStrongRainbowConnected_ncard_edgeSet hG).isKStrongRainbowConnected_toNat

/-- On a connected graph with finitely many edges, `G` admits a strongly rainbow-connected edge
labeling using `(strongRainbowConnectionNumber G).toNat` colors. -/
theorem Connected.isKStrongRainbowConnected_toNat [Finite G.edgeSet] (hG : G.Connected) :
    IsKStrongRainbowConnected G (strongRainbowConnectionNumber G).toNat :=
  Preconnected.isKStrongRainbowConnected_toNat hG.preconnected

/-- On a connected graph with finitely many edges and a nontrivial vertex type, the natural-number
strong rainbow connection number `(strongRainbowConnectionNumber G).toNat` is at least `1`. -/
theorem Connected.one_le_toNat_strongRainbowConnectionNumber [Nontrivial V] [Finite G.edgeSet]
    (hG : G.Connected) : 1 ≤ (strongRainbowConnectionNumber G).toNat := by
  have hne : strongRainbowConnectionNumber G ≠ ⊤ :=
    strongRainbowConnectionNumber_ne_top_iff_preconnected.mpr hG.preconnected
  have h1 : (1 : ℕ∞) ≤ strongRainbowConnectionNumber G := one_le_strongRainbowConnectionNumber G
  rw [← ENat.natCast_toNat hne, ← Nat.cast_one, Nat.cast_le] at h1
  exact h1

/-- Graph isomorphisms preserve the strong rainbow connection number. -/
theorem Iso.strongRainbowConnectionNumber_eq {G' : SimpleGraph W} (e : G ≃g G') :
    strongRainbowConnectionNumber G = strongRainbowConnectionNumber G' := by
  refine le_antisymm ?_ ?_
  · rw [strongRainbowConnectionNumber, strongRainbowConnectionNumber]
    simp only [Set.mem_ofPred_eq, le_iInf_iff]
    intro k hk
    exact ((Iso.isKStrongRainbowConnected_iff e).mpr hk).strongRainbowConnectionNumber_le
  · rw [strongRainbowConnectionNumber, strongRainbowConnectionNumber]
    simp only [Set.mem_ofPred_eq, le_iInf_iff]
    intro k hk
    exact ((Iso.isKStrongRainbowConnected_iff e).mp hk).strongRainbowConnectionNumber_le

/-- The complete graph `⊤` on any nontrivial vertex type has strong rainbow connection number
`1`. -/
@[simp]
theorem strongRainbowConnectionNumber_top_of_nontrivial [Nontrivial V] :
    strongRainbowConnectionNumber (⊤ : SimpleGraph V) = 1 := by
  refine le_antisymm ?_ (one_le_strongRainbowConnectionNumber ⊤)
  rw [← Nat.cast_one, strongRainbowConnectionNumber_le_iff_isKStrongRainbowConnected,
    isKStrongRainbowConnected_one_iff]

/-- Unconditional characterization of `strongRainbowConnectionNumber G = 1`: it holds if and
only if `G = ⊤` and `V` is nontrivial. -/
theorem strongRainbowConnectionNumber_eq_one_iff :
    strongRainbowConnectionNumber G = 1 ↔ G = ⊤ ∧ Nontrivial V := by
  rw [show (1 : ℕ∞) = ((0 : ℕ) : ℕ∞) + 1 by rfl, strongRainbowConnectionNumber_eq_add_one_iff,
    isKStrongRainbowConnected_one_iff, isKStrongRainbowConnected_zero_iff,
    not_subsingleton_iff_nontrivial]

/-- On any nontrivial vertex type, `strongRainbowConnectionNumber G = 1` if and only if
`G = ⊤`. -/
theorem strongRainbowConnectionNumber_eq_one_iff_of_nontrivial [Nontrivial V] :
    strongRainbowConnectionNumber G = 1 ↔ G = ⊤ := by
  rw [strongRainbowConnectionNumber_eq_one_iff]
  exact ⟨And.left, fun h ↦ ⟨h, inferInstance⟩⟩

end StrongRainbowConnectionNumber

/-! ### Two-Color and Diameter-2 Characterizations -/

section TwoColorCharacterizations

variable {V : Type*} {G : SimpleGraph V}

/-- A `Fin 2`-edge labeling of `G` is rainbow-connected if and only if every pair of distinct
non-adjacent vertices has a common neighbor whose two incident edges receive distinct colors. -/
theorem isRainbowConnectedColoring_fin_two_iff_forall_common_adj (c : G.EdgeLabeling (Fin 2)) :
    G.IsRainbowConnectedColoring c ↔
      ∀ u v : V, u ≠ v → ¬ G.Adj u v →
        ∃ w : V, ∃ h₁ : G.Adj u w, ∃ h₂ : G.Adj w v, c ⟨s(u, w), h₁⟩ ≠ c ⟨s(w, v), h₂⟩ := by
  refine ⟨fun hc u v huv hnadj ↦ hc.exists_common_adj_of_fin_two huv hnadj, fun h u v huv ↦ ?_⟩
  by_cases hadj : G.Adj u v
  · exact ⟨hadj.toWalk, _root_.SimpleGraph.Walk.isRainbow_toWalk hadj c⟩
  · obtain ⟨w, h₁, h₂, hne⟩ := h u v huv hadj
    exact ⟨_root_.SimpleGraph.Walk.cons h₁ h₂.toWalk,
      (_root_.SimpleGraph.Walk.isRainbow_cons_toWalk_iff h₁ h₂ c).mpr hne⟩

/-- A simple graph `G` is `2`-rainbow-connected if and only if it admits a `Fin 2`-edge coloring
such that every pair of distinct non-adjacent vertices has a common neighbor whose two incident
edges receive distinct colors. -/
theorem isKRainbowConnected_two_iff_forall_common_adj :
    G.IsKRainbowConnected 2 ↔
      ∃ c : G.EdgeLabeling (Fin 2), ∀ u v : V, u ≠ v → ¬ G.Adj u v →
        ∃ w : V, ∃ h₁ : G.Adj u w, ∃ h₂ : G.Adj w v, c ⟨s(u, w), h₁⟩ ≠ c ⟨s(w, v), h₂⟩ := by
  simp only [isKRainbowConnected_iff, isRainbowConnectedColoring_fin_two_iff_forall_common_adj]

/-- On a `Fin 2` color palette, an edge labeling is strongly rainbow-connected if and only if it is
rainbow-connected. -/
theorem isStrongRainbowConnectedColoring_fin_two_iff_isRainbowConnectedColoring
    (c : G.EdgeLabeling (Fin 2)) :
    IsStrongRainbowConnectedColoring G c ↔ G.IsRainbowConnectedColoring c := by
  refine ⟨IsStrongRainbowConnectedColoring.isRainbowConnectedColoring, fun hc u v huv ↦ ?_⟩
  by_cases hadj : G.Adj u v
  · exact ⟨hadj.toWalk, Walk.isGeodesic_toWalk hadj,
      _root_.SimpleGraph.Walk.isRainbow_toWalk hadj c⟩
  · obtain ⟨w, h₁, h₂, hne⟩ := hc.exists_common_adj_of_fin_two huv hadj
    exact ⟨_root_.SimpleGraph.Walk.cons h₁ h₂.toWalk,
      Walk.IsGeodesic.eq_two_of_common_adj huv hadj h₁ h₂,
      (_root_.SimpleGraph.Walk.isRainbow_cons_toWalk_iff h₁ h₂ c).mpr hne⟩

/-- A simple graph `G` is `2`-strongly-rainbow-connected if and only if it is
`2`-rainbow-connected. -/
theorem isKStrongRainbowConnected_two_iff_isKRainbowConnected_two :
    IsKStrongRainbowConnected G 2 ↔ G.IsKRainbowConnected 2 := by
  simp only [isKStrongRainbowConnected_iff, isKRainbowConnected_iff,
    isStrongRainbowConnectedColoring_fin_two_iff_isRainbowConnectedColoring]

/-- A `2`-rainbow-connected coloring is automatically a `2`-strong-rainbow coloring. -/
theorem isKStrongRainbowConnected_two_iff :
    IsKStrongRainbowConnected G 2 ↔ G.IsKRainbowConnected 2 :=
  isKStrongRainbowConnected_two_iff_isKRainbowConnected_two

/-- For every simple graph `G`, `strongRainbowConnectionNumber G ≤ 2` if and only if
`G.rainbowConnectionNumber ≤ 2`. -/
theorem strongRainbowConnectionNumber_le_two_iff_rainbowConnectionNumber_le_two :
    strongRainbowConnectionNumber G ≤ 2 ↔ G.rainbowConnectionNumber ≤ 2 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) by rfl,
    strongRainbowConnectionNumber_le_iff_isKStrongRainbowConnected,
    rainbowConnectionNumber_le_iff_isKRainbowConnected,
    isKStrongRainbowConnected_two_iff_isKRainbowConnected_two]

/-- For every simple graph `G`, `strongRainbowConnectionNumber G = 2` if and only if
`G.rainbowConnectionNumber = 2`. -/
theorem strongRainbowConnectionNumber_eq_two_iff_rainbowConnectionNumber_eq_two :
    strongRainbowConnectionNumber G = 2 ↔ G.rainbowConnectionNumber = 2 := by
  rw [show (2 : ℕ∞) = ((1 : ℕ) : ℕ∞) + 1 by rfl, strongRainbowConnectionNumber_eq_add_one_iff,
    rainbowConnectionNumber_eq_add_one_iff,
    isKStrongRainbowConnected_two_iff_isKRainbowConnected_two,
    isKStrongRainbowConnected_one_iff, isKRainbowConnected_one_iff]

/-- A graph has rainbow connection number `2` if and only if its rainbow diameter is `2`
(`rc(G) = 2 ↔ rd(G) = 2`). -/
theorem rainbowConnectionNumber_eq_two_iff_rainbowDiameter_eq_two :
    G.rainbowConnectionNumber = 2 ↔ rainbowDiameter G = 2 :=
  strongRainbowConnectionNumber_eq_two_iff_rainbowConnectionNumber_eq_two.symm

/-- If `G` has extended diameter at most `2` (`∀ u v : V, G.edist u v ≤ 2`) and admits a
`Fin 3`-edge labeling such that every pair of distinct non-adjacent vertices has a common neighbor
whose two incident edges receive distinct colors, then `G` is `3`-strongly-rainbow-connected. -/
theorem isKStrongRainbowConnected_three_of_edist_le_two
    (hed : ∀ u v : V, G.edist u v ≤ 2)
    (hc : ∃ c : G.EdgeLabeling (Fin 3), ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      ∃ w : V, ∃ h₁ : G.Adj u w, ∃ h₂ : G.Adj w v, c ⟨s(u, w), h₁⟩ ≠ c ⟨s(w, v), h₂⟩) :
    IsKStrongRainbowConnected G 3 := by
  obtain ⟨c, hcomm⟩ := hc
  refine ⟨c, fun u v huv ↦ ?_⟩
  by_cases hadj : G.Adj u v
  · exact ⟨hadj.toWalk, Walk.isGeodesic_toWalk hadj,
      _root_.SimpleGraph.Walk.isRainbow_toWalk hadj c⟩
  · obtain ⟨w, h₁, h₂, hne⟩ := hcomm u v huv hadj
    have hgeo : (_root_.SimpleGraph.Walk.cons h₁ h₂.toWalk).IsGeodesic := by
      rw [_root_.SimpleGraph.Walk.isGeodesic_iff_edist]
      have htwo : G.edist u v = 2 := by
        refine le_antisymm (hed u v) ?_
        by_contra! hlt
        have hle1 : G.edist u v ≤ 1 := by
          rw [← ENat.lt_add_one_iff (by decide : (1 : ℕ∞) ≠ ⊤), one_add_one_eq_two]
          exact hlt
        rcases edist_le_one_iff_adj_or_eq.mp hle1 with h | h
        · exact hadj h
        · exact huv h
      simpa [Adj.toWalk] using htwo.symm
    exact ⟨_root_.SimpleGraph.Walk.cons h₁ h₂.toWalk, hgeo,
      (_root_.SimpleGraph.Walk.isRainbow_cons_toWalk_iff h₁ h₂ c).mpr hne⟩

/-- Under the hypotheses of `PaperLib.SimpleGraph.isKStrongRainbowConnected_three_of_edist_le_two`,
`strongRainbowConnectionNumber G ≤ 3`. -/
theorem strongRainbowConnectionNumber_le_three_of_edist_le_two
    (hed : ∀ u v : V, G.edist u v ≤ 2)
    (hc : ∃ c : G.EdgeLabeling (Fin 3), ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      ∃ w : V, ∃ h₁ : G.Adj u w, ∃ h₂ : G.Adj w v, c ⟨s(u, w), h₁⟩ ≠ c ⟨s(w, v), h₂⟩) :
    strongRainbowConnectionNumber G ≤ 3 :=
  (isKStrongRainbowConnected_three_of_edist_le_two hed hc).strongRainbowConnectionNumber_le

end TwoColorCharacterizations

/-! ### Exact Witnesses and `[Nontrivial]` Separations -/

section Witnesses

/-- The $3$-vertex path `pathGraph 3` is `2`-strongly-rainbow-connected. -/
theorem isKStrongRainbowConnected_pathGraph_three_two :
    IsKStrongRainbowConnected (pathGraph 3) 2 :=
  isKStrongRainbowConnected_two_iff_isKRainbowConnected_two.mpr
    isKRainbowConnected_pathGraph_three_two

/-- The $3$-vertex path `pathGraph 3` is not `1`-strongly-rainbow-connected. -/
theorem not_isKStrongRainbowConnected_pathGraph_three_one :
    ¬ IsKStrongRainbowConnected (pathGraph 3) 1 :=
  fun h ↦ not_isKRainbowConnected_pathGraph_three_one h.isKRainbowConnected

/-- Exact strong rainbow connection number of the $3$-vertex path:
`strongRainbowConnectionNumber (pathGraph 3) = 2`. -/
theorem strongRainbowConnectionNumber_pathGraph_three :
    strongRainbowConnectionNumber (pathGraph 3) = 2 :=
  strongRainbowConnectionNumber_eq_two_iff_rainbowConnectionNumber_eq_two.mpr
    rainbowConnectionNumber_pathGraph_three

/-- The disconnected edgeless graph `⊥` on `Fin 2` has strong rainbow connection number `⊤`. -/
theorem strongRainbowConnectionNumber_bot_fin_two :
    strongRainbowConnectionNumber (⊥ : SimpleGraph (Fin 2)) = ⊤ :=
  strongRainbowConnectionNumber_eq_top_of_not_preconnected not_preconnected_bot

private lemma cycleGraph_five_common_adj_ne (c : (cycleGraph 5).EdgeLabeling (Fin 2))
    (hc : ∀ u v : Fin 5, u ≠ v → ¬ (cycleGraph 5).Adj u v →
      ∃ w : Fin 5, ∃ h₁ : (cycleGraph 5).Adj u w, ∃ h₂ : (cycleGraph 5).Adj w v,
        c ⟨s(u, w), h₁⟩ ≠ c ⟨s(w, v), h₂⟩)
    (i : Fin 5) (h₁ : (cycleGraph 5).Adj i (i + 1))
    (h₂ : (cycleGraph 5).Adj (i + 1) (i + 2)) :
    c ⟨s(i, i + 1), h₁⟩ ≠ c ⟨s(i + 1, i + 2), h₂⟩ := by
  have hne : i ≠ i + 2 := by fin_cases i <;> decide
  have hnadj : ¬ (cycleGraph 5).Adj i (i + 2) := by fin_cases i <;> decide
  obtain ⟨w, hw₁, hw₂, hcol⟩ := hc i (i + 2) hne hnadj
  have hw : w = i + 1 := by
    have huniq : ∀ a b : Fin 5,
        (cycleGraph 5).Adj a b → (cycleGraph 5).Adj b (a + 2) → b = a + 1 := by
      decide
    exact huniq i w hw₁ hw₂
  subst hw
  exact hcol

/-- The $5$-cycle `cycleGraph 5` is not `2`-strongly-rainbow-connected (an odd cycle of distinct
consecutive-edge constraints cannot be `2`-colored). -/
theorem not_isKStrongRainbowConnected_two_cycleGraph_five :
    ¬ IsKStrongRainbowConnected (cycleGraph 5) 2 := by
  intro h2
  rw [isKStrongRainbowConnected_two_iff_isKRainbowConnected_two,
    isKRainbowConnected_two_iff_forall_common_adj] at h2
  obtain ⟨c, hc⟩ := h2
  have ha0 : (cycleGraph 5).Adj (0 : Fin 5) 1 := by decide
  have ha1 : (cycleGraph 5).Adj (1 : Fin 5) 2 := by decide
  have ha2 : (cycleGraph 5).Adj (2 : Fin 5) 3 := by decide
  have ha3 : (cycleGraph 5).Adj (3 : Fin 5) 4 := by decide
  have ha4 : (cycleGraph 5).Adj (4 : Fin 5) 0 := by decide
  have h01 := cycleGraph_five_common_adj_ne c hc 0 ha0 ha1
  have h12 := cycleGraph_five_common_adj_ne c hc 1 ha1 ha2
  have h23 := cycleGraph_five_common_adj_ne c hc 2 ha2 ha3
  have h34 := cycleGraph_five_common_adj_ne c hc 3 ha3 ha4
  have h40 := cycleGraph_five_common_adj_ne c hc 4 ha4 ha0
  have h01v : (c ⟨s(0, 1), ha0⟩).val ≠ (c ⟨s(1, 2), ha1⟩).val := fun h ↦ h01 (Fin.ext h)
  have h12v : (c ⟨s(1, 2), ha1⟩).val ≠ (c ⟨s(2, 3), ha2⟩).val := fun h ↦ h12 (Fin.ext h)
  have h23v : (c ⟨s(2, 3), ha2⟩).val ≠ (c ⟨s(3, 4), ha3⟩).val := fun h ↦ h23 (Fin.ext h)
  have h34v : (c ⟨s(3, 4), ha3⟩).val ≠ (c ⟨s(4, 0), ha4⟩).val := fun h ↦ h34 (Fin.ext h)
  have h40v : (c ⟨s(4, 0), ha4⟩).val ≠ (c ⟨s(0, 1), ha0⟩).val := fun h ↦ h40 (Fin.ext h)
  omega

private def cycleGraphFiveSym2Fun (u v : Fin 5) : Fin 3 :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 0
  else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) then 1
  else 2

private lemma cycleGraphFiveSym2Fun_symm (u v : Fin 5) :
    cycleGraphFiveSym2Fun u v = cycleGraphFiveSym2Fun v u := by
  fin_cases u <;> fin_cases v <;> rfl

private def cycleGraphFiveColoring : (cycleGraph 5).EdgeLabeling (Fin 3) :=
  _root_.SimpleGraph.EdgeLabeling.ofSym2 (cycleGraph 5)
    (Sym2.lift ⟨cycleGraphFiveSym2Fun, cycleGraphFiveSym2Fun_symm⟩)

private lemma cycleGraphFiveColoring_apply {u v : Fin 5} (h : (cycleGraph 5).Adj u v) :
    cycleGraphFiveColoring ⟨s(u, v), h⟩ = cycleGraphFiveSym2Fun u v := rfl

private lemma edist_cycleGraph_five_le_two (u v : Fin 5) : (cycleGraph 5).edist u v ≤ 2 := by
  by_cases huv : u = v
  · subst huv
    simp
  · by_cases hadj : (cycleGraph 5).Adj u v
    · exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
    · have hcomm : ∃ w : Fin 5, (cycleGraph 5).Adj u w ∧ (cycleGraph 5).Adj w v := by
        revert u v hadj huv
        decide
      obtain ⟨w, h₁, h₂⟩ := hcomm
      simpa [Adj.toWalk] using (_root_.SimpleGraph.Walk.cons h₁ h₂.toWalk).edist_le

/-- Explicit `Fin 3`-coloring witness: the $5$-cycle `cycleGraph 5` is
`3`-strongly-rainbow-connected. -/
theorem isKStrongRainbowConnected_three_cycleGraph_five :
    IsKStrongRainbowConnected (cycleGraph 5) 3 := by
  refine isKStrongRainbowConnected_three_of_edist_le_two edist_cycleGraph_five_le_two
    ⟨cycleGraphFiveColoring, fun u v huv hnadj ↦ ?_⟩
  have hcomm : ∃ w : Fin 5, (cycleGraph 5).Adj u w ∧ (cycleGraph 5).Adj w v ∧
      cycleGraphFiveSym2Fun u w ≠ cycleGraphFiveSym2Fun w v := by
    revert u v huv hnadj
    decide
  obtain ⟨w, h₁, h₂, hne⟩ := hcomm
  exact ⟨w, h₁, h₂, by simpa [cycleGraphFiveColoring_apply] using hne⟩

/-- Exact strong rainbow connection number of the $5$-cycle:
`strongRainbowConnectionNumber (cycleGraph 5) = 3`. -/
theorem strongRainbowConnectionNumber_cycleGraph_five :
    strongRainbowConnectionNumber (cycleGraph 5) = 3 := by
  rw [show (3 : ℕ∞) = ((2 : ℕ) : ℕ∞) + 1 by rfl, strongRainbowConnectionNumber_eq_add_one_iff]
  exact ⟨isKStrongRainbowConnected_three_cycleGraph_five,
    not_isKStrongRainbowConnected_two_cycleGraph_five⟩

/-- Positive `[Nontrivial]` witness for `PaperLib.SimpleGraph.IsStrongRainbowConnectedColoring`
on `cycleGraph 5`. -/
theorem exists_nontrivial_isStrongRainbowConnectedColoring :
    ∃ c : (cycleGraph 5).EdgeLabeling (Fin 3),
      Nontrivial (Fin 5) ∧ IsStrongRainbowConnectedColoring (cycleGraph 5) c :=
  ⟨cycleGraphFiveColoring, inferInstance, fun u v huv ↦ by
    by_cases hadj : (cycleGraph 5).Adj u v
    · exact ⟨hadj.toWalk, Walk.isGeodesic_toWalk hadj,
        _root_.SimpleGraph.Walk.isRainbow_toWalk hadj _⟩
    · have hcomm : ∃ w : Fin 5, (cycleGraph 5).Adj u w ∧ (cycleGraph 5).Adj w v ∧
          cycleGraphFiveSym2Fun u w ≠ cycleGraphFiveSym2Fun w v := by
        revert u v huv hadj
        decide
      obtain ⟨w, h₁, h₂, hne⟩ := hcomm
      exact ⟨_root_.SimpleGraph.Walk.cons h₁ h₂.toWalk,
        Walk.IsGeodesic.eq_two_of_common_adj huv hadj h₁ h₂,
        (_root_.SimpleGraph.Walk.isRainbow_cons_toWalk_iff h₁ h₂ _).mpr
          (by simpa [cycleGraphFiveColoring_apply] using hne)⟩⟩

/-- Negative `[Nontrivial]` witness for `PaperLib.SimpleGraph.IsStrongRainbowConnectedColoring`
on `cycleGraph 5`: no `Fin 2`-coloring of `cycleGraph 5` is strongly rainbow-connected. -/
theorem exists_nontrivial_not_isStrongRainbowConnectedColoring :
    ∀ c : (cycleGraph 5).EdgeLabeling (Fin 2),
      Nontrivial (Fin 5) ∧ ¬ IsStrongRainbowConnectedColoring (cycleGraph 5) c := fun c ↦
  ⟨inferInstance, fun hc ↦ not_isKStrongRainbowConnected_two_cycleGraph_five ⟨c, hc⟩⟩

/-- `[Nontrivial]` separation witness between `Walk.IsRainbow` and
`Walk.IsGeodesic ∧ Walk.IsRainbow` on `cycleGraph 5`: the length-$3$ walk `0 - 4 - 3 - 2` uses
distinct colors `2, 1, 0` and is therefore rainbow without being a geodesic. -/
theorem exists_nontrivial_walk_isRainbow_not_isGeodesic :
    ∃ (p : (cycleGraph 5).Walk (0 : Fin 5) 2) (c : (cycleGraph 5).EdgeLabeling (Fin 3)),
      Nontrivial (Fin 5) ∧ p.IsRainbow c ∧ ¬ p.IsGeodesic := by
  have h04 : (cycleGraph 5).Adj (0 : Fin 5) 4 := by decide
  have h43 : (cycleGraph 5).Adj (4 : Fin 5) 3 := by decide
  have h32 : (cycleGraph 5).Adj (3 : Fin 5) 2 := by decide
  let p : (cycleGraph 5).Walk (0 : Fin 5) 2 :=
    _root_.SimpleGraph.Walk.cons h04 (_root_.SimpleGraph.Walk.cons h43 h32.toWalk)
  refine ⟨p, cycleGraphFiveColoring, inferInstance, ?_, ?_⟩
  · rw [_root_.SimpleGraph.Walk.isRainbow_cons, _root_.SimpleGraph.Walk.isRainbow_cons,
      _root_.SimpleGraph.Walk.isRainbow_cons]
    simp only [_root_.SimpleGraph.Walk.edgeList_cons, _root_.SimpleGraph.Walk.edgeList_nil,
      List.map_cons, List.map_nil, List.mem_cons, not_or, Adj.toWalk, List.not_mem_nil]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, _root_.SimpleGraph.Walk.isRainbow_nil _⟩
    · simp [cycleGraphFiveColoring_apply, cycleGraphFiveSym2Fun]
    · simp [cycleGraphFiveColoring_apply, cycleGraphFiveSym2Fun]
    · simp [cycleGraphFiveColoring_apply, cycleGraphFiveSym2Fun]
    · exact fun h ↦ by cases h
  · intro hgeo
    have hed : (cycleGraph 5).edist 0 2 ≤ 2 := edist_cycleGraph_five_le_two 0 2
    rw [_root_.SimpleGraph.Walk.isGeodesic_iff_edist] at hgeo
    have hlen : p.length = 3 := rfl
    have h3le2 : ((3 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := by simpa [hlen] using hgeo.trans_le hed
    rw [Nat.cast_le] at h3le2
    omega

end Witnesses

end PaperLib.SimpleGraph
