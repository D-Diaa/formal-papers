module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ConnectedSetExtremal.TreeBounds
public import PaperLib.Combinatorics.ExtremalGraphTheory.ConnectedSetExtremal.TwoConnected
public import PaperLib.Combinatorics.ExtremalGraphTheory.ConnectedSetExtremal.VertexGluing

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unicyclic Graph Connected Set Maximization

Extremal upper bound and equality characterization for the number of connected vertex sets
`G.connectedSetCount` among finite unicyclic simple graphs (Dossou-Olory 2018):

1. **Star-plus-edge graph `gluedStarPlusEdgeGraph m` (`Q_m`, `m ≥ 3`)**: obtained by gluing
   `cycleGraph 3` at `0` with `starGraph (0 : Fin (m - 3 + 1))` at `0`. `gluedStarPlusEdgeGraph m`
   is unicyclic on `m` vertices (`3 ≤ m`), has rooted count `2 ^ (m - 1)` at its universal center,
   and has `2 ^ (m - 1) + m` connected vertex sets.
2. **4-pan graph `panFiveGraph` (`Pan_5`)**: obtained by gluing `cycleGraph 4` at `0` with
   `pathGraph 2` at `0`. `panFiveGraph` is unicyclic on `5` vertices with `21` connected vertex
   sets, maximum degree `3 < 4`, rooted count strictly below `16` at every vertex, and is
   non-isomorphic to both `gluedStarPlusEdgeGraph 5` and `cycleGraph 5`.
3. **Global unicyclic maximization theorem**:
   - Every finite unicyclic graph `G` on `|V| ≥ 5` vertices satisfies
     `G.connectedSetCount ≤ 2 ^ (|V| - 1) + |V|`.
   - For `|V| > 5`, equality holds if and only if `G ≃g gluedStarPlusEdgeGraph |V|`.
   - For `|V| = 5`, equality `G.connectedSetCount = 21` holds if and only if `G` is isomorphic to
     `gluedStarPlusEdgeGraph 5`, `cycleGraph 5`, or `panFiveGraph`.
   - For `|V| = 5`, every vertex `u : V` with `G.degree u < 4` satisfies
     `G.rootedConnectedSetCount u < 16`.

## Main declarations

- **Star-plus-edge graph (`Q_m`)**: `PaperLib.SimpleGraph.gluedStarPlusEdgeGraph`,
  `PaperLib.SimpleGraph.gluedStarPlusEdgeGraph_def`,
  `PaperLib.SimpleGraph.instDecidableRelGluedStarPlusEdgeGraph`,
  `PaperLib.SimpleGraph.card_vertex_gluedStarPlusEdgeGraph`,
  `PaperLib.SimpleGraph.isUnicyclic_gluedStarPlusEdgeGraph`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_gluedStarPlusEdgeGraph_zero`,
  `PaperLib.SimpleGraph.connectedSetCount_gluedStarPlusEdgeGraph`,
  `PaperLib.SimpleGraph.degree_gluedStarPlusEdgeGraph_zero`.
- **4-pan graph (`Pan_5`)**: `PaperLib.SimpleGraph.panFiveGraph`,
  `PaperLib.SimpleGraph.panFiveGraph_def`, `PaperLib.SimpleGraph.instDecidableRelPanFiveGraph`,
  `PaperLib.SimpleGraph.card_vertex_panFiveGraph`,
  `PaperLib.SimpleGraph.isUnicyclic_panFiveGraph`,
  `PaperLib.SimpleGraph.connectedSetCount_panFiveGraph`,
  `PaperLib.SimpleGraph.forall_degree_lt_four_panFiveGraph`,
  `PaperLib.SimpleGraph.forall_rootedConnectedSetCount_lt_sixteen_panFiveGraph`,
  `PaperLib.SimpleGraph.not_nonempty_iso_panFiveGraph_gluedStarPlusEdgeGraph_five`,
  `PaperLib.SimpleGraph.not_nonempty_iso_panFiveGraph_cycleGraph_five`.
- **Global unicyclic maximization** (`PaperLib.SimpleGraph.IsUnicyclic.*`):
  `rootedConnectedSetCount_lt_sixteen_of_card_eq_five_of_degree_lt_four`,
  `connectedSetCount_eq_gluedStarPlusEdgeGraph_five_iff`,
  `connectedSetCount_le_gluedStarPlusEdgeGraph`,
  `connectedSetCount_eq_gluedStarPlusEdgeGraph_iff`.

## References

- B. Bollobás, *Modern Graph Theory*, GTM 184, Springer, 1998, DOI `10.1007/978-1-4612-0619-4`.
- R. Diestel, *Graph Theory*, GTM 173, Springer, 2025, DOI `10.1007/978-3-662-70107-2`.
- L. A. Székely and H. Wang, *On subtrees of trees*, Adv. in Appl. Math. (2004),
  DOI `10.1016/j.aam.2004.07.002`.
- W. Yan and Y.-N. Yeh, *Enumeration of subtrees of trees*, Theoret. Comput. Sci. (2006),
  DOI `10.1016/j.tcs.2006.09.002`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Star-Plus-Edge Graph (`Q_m`) -/

section StarPlusEdge

/-- The star-plus-edge graph `Q_m` (`m ≥ 3`), obtained by gluing `cycleGraph 3` at `0` with
`starGraph (0 : Fin (m - 3 + 1))` at `0`. -/
@[expose] def gluedStarPlusEdgeGraph (m : ℕ) :
    SimpleGraph (GluingVertex (pointGluingIso (cycleGraph 3)
      (starGraph (0 : Fin (m - 3 + 1))) 0 0)) :=
  glueAt (cycleGraph 3) (starGraph (0 : Fin (m - 3 + 1))) 0 0

/-- Definitional characterization of `PaperLib.SimpleGraph.gluedStarPlusEdgeGraph`. -/
theorem gluedStarPlusEdgeGraph_def (m : ℕ) :
    gluedStarPlusEdgeGraph m = glueAt (cycleGraph 3) (starGraph (0 : Fin (m - 3 + 1))) 0 0 := rfl

/-- Decidable adjacency instance for `gluedStarPlusEdgeGraph m`. -/
instance instDecidableRelGluedStarPlusEdgeGraph (m : ℕ) :
    DecidableRel (gluedStarPlusEdgeGraph m).Adj :=
  inferInstanceAs
    (DecidableRel (glueAt (cycleGraph 3) (starGraph (0 : Fin (m - 3 + 1))) 0 0).Adj)

/-- For `3 ≤ m`, `gluedStarPlusEdgeGraph m` has `m` vertices. -/
theorem card_vertex_gluedStarPlusEdgeGraph {m : ℕ} (hm : 3 ≤ m) :
    Fintype.card (GluingVertex (pointGluingIso (cycleGraph 3)
      (starGraph (0 : Fin (m - 3 + 1))) 0 0)) = m := by
  have h := card_vertex_glueAt (cycleGraph 3) (starGraph (0 : Fin (m - 3 + 1))) 0 0
  simp only [Fintype.card_fin] at h
  omega

/-- For every `m : ℕ`, `gluedStarPlusEdgeGraph m` is unicyclic. -/
theorem isUnicyclic_gluedStarPlusEdgeGraph (m : ℕ) : (gluedStarPlusEdgeGraph m).IsUnicyclic :=
  isUnicyclic_glueAt_of_isUnicyclic_of_isTree (cycleGraph 3)
    (starGraph (0 : Fin (m - 3 + 1))) 0 0 cycleGraph_three_isUnicyclic (isTree_starGraph _)

/-- For `3 ≤ m`, the universal center of `gluedStarPlusEdgeGraph m` belongs to `2 ^ (m - 1)`
connected vertex sets. -/
theorem rootedConnectedSetCount_gluedStarPlusEdgeGraph_zero {m : ℕ} (hm : 3 ≤ m) :
    (rootedConnectedSetCount (gluedStarPlusEdgeGraph m))
        (glueAtRoot (cycleGraph 3) (starGraph (0 : Fin (m - 3 + 1))) 0 0) =
      2 ^ (m - 1) := by
  rw [gluedStarPlusEdgeGraph_def, rootedConnectedSetCount_glueAt_root,
    rootedConnectedSetCount_cycleGraph 3 (by omega), rootedConnectedSetCount_starGraph_center,
    Fintype.card_fin]
  have h1 : 1 + Nat.choose 3 2 = 4 := by decide
  have h2 : m - 3 + 1 - 1 = m - 3 := by omega
  have h3 : m - 1 = (m - 3) + 2 := by omega
  rw [h1, h2, h3, pow_add]
  ring

/-- For `3 ≤ m`, `gluedStarPlusEdgeGraph m` has `2 ^ (m - 1) + m` connected vertex sets. -/
theorem connectedSetCount_gluedStarPlusEdgeGraph {m : ℕ} (hm : 3 ≤ m) :
    (connectedSetCount (gluedStarPlusEdgeGraph m)) = 2 ^ (m - 1) + m := by
  have hg := connectedSetCount_glueAt (cycleGraph 3) (starGraph (0 : Fin (m - 3 + 1))) 0 0
  rw [← gluedStarPlusEdgeGraph_def, connectedSetCount_cycleGraph 3 (by omega),
    rootedConnectedSetCount_cycleGraph 3 (by omega), connectedSetCount_starGraph,
    rootedConnectedSetCount_starGraph_center, Fintype.card_fin] at hg
  have hc1 : 3 ^ 2 - 3 + 1 = 7 := by decide
  have hc2 : 1 + Nat.choose 3 2 = 4 := by decide
  have hsub : m - 3 + 1 - 1 = m - 3 := by omega
  have hpow1 : 1 ≤ 2 ^ (m - 3) := Nat.one_le_pow _ _ (by omega)
  have hpow : 2 ^ (m - 1) = 4 * 2 ^ (m - 3) := by
    rw [show m - 1 = (m - 3) + 2 by omega, pow_add]
    ring
  rw [hc1, hc2, hsub] at hg
  omega

private lemma degree_gluedStarPlusEdgeGraph_eq {m : ℕ}
    (v : GluingVertex (pointGluingIso (cycleGraph 3) (starGraph (0 : Fin (m - 3 + 1))) 0 0)) :
    (gluedStarPlusEdgeGraph m).degree v =
      (glueAt (cycleGraph 3) (starGraph (0 : Fin (m - 3 + 1))) 0 0).degree v := by
  unfold gluedStarPlusEdgeGraph
  congr

/-- For `3 ≤ m`, the glued center of `gluedStarPlusEdgeGraph m` has degree `m - 1`. -/
theorem degree_gluedStarPlusEdgeGraph_zero {m : ℕ} (hm : 3 ≤ m) :
    (gluedStarPlusEdgeGraph m).degree
      (glueAtRoot (cycleGraph 3) (starGraph (0 : Fin (m - 3 + 1))) 0 0) = m - 1 := by
  rw [degree_gluedStarPlusEdgeGraph_eq, degree_glueAt_root, degree_starGraph_center,
    Fintype.card_fin]
  have hc : (cycleGraph 3).degree 0 = 2 := by decide
  omega

private lemma eq_root_of_degree_eq_gluedStarPlusEdgeGraph {m : ℕ} (hm : 4 ≤ m)
    {v : GluingVertex (pointGluingIso (cycleGraph 3) (starGraph (0 : Fin (m - 3 + 1))) 0 0)}
    (hdeg : (gluedStarPlusEdgeGraph m).degree v = m - 1) :
    v = glueAtRoot (cycleGraph 3) (starGraph (0 : Fin (m - 3 + 1))) 0 0 := by
  rw [degree_gluedStarPlusEdgeGraph_eq] at hdeg
  rcases gluingVertex_eq_inl_or_inr
      (pointGluingIso (cycleGraph 3) (starGraph (0 : Fin (m - 3 + 1))) 0 0) v with
    ⟨a, rfl⟩ | ⟨b, rfl⟩
  · by_cases ha : a = 0
    · subst ha; rfl
    · rw [degree_glueAt_inl_ne (cycleGraph 3) (starGraph (0 : Fin (m - 3 + 1))) ha 0] at hdeg
      have hc : (cycleGraph 3).degree a = 2 := by fin_cases a <;> decide
      omega
  · by_cases hb : b = 0
    · subst hb; exact (glueAtRoot_eq_inr _ _ 0 0).symm
    · rw [degree_glueAt_inr_ne (cycleGraph 3) (starGraph (0 : Fin (m - 3 + 1))) 0 hb,
        degree_starGraph_of_ne_center hb] at hdeg
      omega

end StarPlusEdge

/-! ### 2. The 4-Pan Graph (`Pan_5`) -/

section PanFive

/-- The `5`-vertex `4`-pan graph `Pan_5`, formed by gluing `cycleGraph 4` at `0` with
`pathGraph 2` at `0`. -/
@[expose] def panFiveGraph :
    SimpleGraph (GluingVertex (pointGluingIso (cycleGraph 4) (pathGraph 2) 0 0)) :=
  glueAt (cycleGraph 4) (pathGraph 2) 0 0

/-- Definitional characterization of `PaperLib.SimpleGraph.panFiveGraph`. -/
theorem panFiveGraph_def :
    panFiveGraph = glueAt (cycleGraph 4) (pathGraph 2) 0 0 := rfl

/-- Decidable adjacency instance for `panFiveGraph`. -/
instance instDecidableRelPanFiveGraph : DecidableRel panFiveGraph.Adj :=
  inferInstanceAs (DecidableRel (glueAt (cycleGraph 4) (pathGraph 2) 0 0).Adj)

private lemma degree_panFiveGraph_eq
    (v : GluingVertex (pointGluingIso (cycleGraph 4) (pathGraph 2) 0 0)) :
    panFiveGraph.degree v = (glueAt (cycleGraph 4) (pathGraph 2) 0 0).degree v := by
  unfold panFiveGraph
  congr

private lemma cycleGraph_four_isUnicyclic : (cycleGraph 4).IsUnicyclic :=
  ⟨isVertexConnected_two_cycleGraph_fin_four.connected (by decide), by decide⟩

private lemma isTree_pathGraph_two : (pathGraph 2).IsTree := by
  rw [pathGraph_two_eq_top,
    show (⊤ : SimpleGraph (Fin 2)) = starGraph (0 : Fin 2) from by
      ext a b; fin_cases a <;> fin_cases b <;> decide]
  exact isTree_starGraph (0 : Fin 2)

/-- The `4`-pan graph `panFiveGraph` has `5` vertices. -/
theorem card_vertex_panFiveGraph :
    Fintype.card (GluingVertex (pointGluingIso (cycleGraph 4) (pathGraph 2) 0 0)) = 5 := by
  have h := card_vertex_glueAt (cycleGraph 4) (pathGraph 2) 0 0
  simp only [Fintype.card_fin] at h
  omega

/-- The `4`-pan graph `panFiveGraph` is unicyclic. -/
theorem isUnicyclic_panFiveGraph : panFiveGraph.IsUnicyclic :=
  isUnicyclic_glueAt_of_isUnicyclic_of_isTree (cycleGraph 4) (pathGraph 2) 0 0
    cycleGraph_four_isUnicyclic isTree_pathGraph_two

/-- The `4`-pan graph `panFiveGraph` has `21` connected vertex sets. -/
theorem connectedSetCount_panFiveGraph : connectedSetCount panFiveGraph = 21 := by
  have hg := connectedSetCount_glueAt (cycleGraph 4) (pathGraph 2) 0 0
  rw [← panFiveGraph_def, connectedSetCount_cycleGraph_four,
    rootedConnectedSetCount_cycleGraph_four 0] at hg
  have hp : connectedSetCount (pathGraph 2) = 3 := by simp
  have hpr : rootedConnectedSetCount (pathGraph 2) 0 = 2 := by simp
  rw [hp, hpr] at hg
  omega

/-- Every vertex of `panFiveGraph` has degree strictly less than `4`. -/
theorem forall_degree_lt_four_panFiveGraph
    (v : GluingVertex (pointGluingIso (cycleGraph 4) (pathGraph 2) 0 0)) :
    panFiveGraph.degree v < 4 := by
  rw [degree_panFiveGraph_eq]
  rcases gluingVertex_eq_inl_or_inr (pointGluingIso (cycleGraph 4) (pathGraph 2) 0 0) v with
    ⟨a, rfl⟩ | ⟨b, rfl⟩
  · by_cases ha : a = 0
    · subst ha
      rw [← glueAtRoot_eq_inl, degree_glueAt_root]
      have hc : (cycleGraph 4).degree 0 = 2 := by decide
      have hp : (pathGraph 2).degree 0 = 1 := by decide
      omega
    · rw [degree_glueAt_inl_ne (cycleGraph 4) (pathGraph 2) ha 0]
      have hc : (cycleGraph 4).degree a = 2 := by fin_cases a <;> decide
      omega
  · by_cases hb : b = 0
    · subst hb
      rw [← glueAtRoot_eq_inr, degree_glueAt_root]
      have hc : (cycleGraph 4).degree 0 = 2 := by decide
      have hp : (pathGraph 2).degree 0 = 1 := by decide
      omega
    · rw [degree_glueAt_inr_ne (cycleGraph 4) (pathGraph 2) 0 hb]
      have hp : (pathGraph 2).degree b = 1 := by fin_cases b <;> decide
      omega

/-- Every vertex of `panFiveGraph` belongs to strictly fewer than `16` connected vertex sets. -/
theorem forall_rootedConnectedSetCount_lt_sixteen_panFiveGraph
    (v : GluingVertex (pointGluingIso (cycleGraph 4) (pathGraph 2) 0 0)) :
    (rootedConnectedSetCount panFiveGraph) v < 16 := by
  have h := rootedConnectedSetCount_lt_two_pow_iff_degree_lt panFiveGraph v
  rw [card_vertex_panFiveGraph] at h
  exact h.mpr (forall_degree_lt_four_panFiveGraph v)

/-- `panFiveGraph` is not isomorphic to `gluedStarPlusEdgeGraph 5`. -/
theorem not_nonempty_iso_panFiveGraph_gluedStarPlusEdgeGraph_five :
    ¬Nonempty (panFiveGraph ≃g gluedStarPlusEdgeGraph 5) := by
  rintro ⟨φ⟩
  let r := glueAtRoot (cycleGraph 3) (starGraph (0 : Fin (5 - 3 + 1))) 0 0
  have hdeg_r : (gluedStarPlusEdgeGraph 5).degree r = 4 :=
    degree_gluedStarPlusEdgeGraph_zero (by omega)
  have hdeg_pre := φ.degree_eq (φ.symm r)
  rw [φ.apply_symm_apply, hdeg_r] at hdeg_pre
  have hlt := forall_degree_lt_four_panFiveGraph (φ.symm r)
  omega

/-- `panFiveGraph` is not isomorphic to `cycleGraph 5`. -/
theorem not_nonempty_iso_panFiveGraph_cycleGraph_five :
    ¬Nonempty (panFiveGraph ≃g cycleGraph 5) := by
  rintro ⟨φ⟩
  let r := glueAtRoot (cycleGraph 4) (pathGraph 2) 0 0
  have hdeg_r : panFiveGraph.degree r = 3 := by
    rw [degree_panFiveGraph_eq, degree_glueAt_root]
    have hc : (cycleGraph 4).degree 0 = 2 := by decide
    have hp : (pathGraph 2).degree 0 = 1 := by decide
    omega
  have hdeg_img : (cycleGraph 5).degree (φ r) = 2 := by
    generalize hz : φ r = z
    fin_cases z <;> decide
  have hdeg_eq := φ.degree_eq r
  omega

end PanFive

/-! ### 3. Global Unicyclic Maximization Theorem -/

section UnicyclicMaximization

private lemma degree_cycleGraph {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    (cycleGraph k).degree i = 2 := by
  have : NeZero k := ⟨by omega⟩
  have h1val : (1 : Fin k).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < k)]
  have hne : i + 1 ≠ i - 1 := by
    intro heq
    have h2 : (2 : Fin k) = 0 := by
      calc (2 : Fin k) = (1 : Fin k) + 1 := Fin.ext (by simp [Fin.val_add])
        _ = (i + 1) - (i - 1) := by abel_nf
        _ = 0 := sub_eq_zero.mpr heq
    have h2val : (2 : Fin k).val = 2 := by simp [Nat.mod_eq_of_lt (by omega : 2 < k)]
    have := congrArg Fin.val h2
    rw [h2val, Fin.val_zero] at this
    omega
  have hset : (cycleGraph k).neighborFinset i = {i + 1, i - 1} := by
    ext j
    rw [mem_neighborFinset, cycleGraph_adj', Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h | h
      · have hj : j = i - 1 := by
          have h' : i - j = 1 := Fin.ext (by rw [h, h1val])
          calc j = i - (i - j) := (sub_sub_cancel i j).symm
            _ = i - 1 := by rw [h']
        exact Or.inr hj
      · have hj : j = i + 1 := by
          have h' : j - i = 1 := Fin.ext (by rw [h, h1val])
          calc j = (j - i) + i := (sub_add_cancel j i).symm
            _ = 1 + i := by rw [h']
            _ = i + 1 := add_comm 1 i
        exact Or.inl hj
    · rcases h with rfl | rfl
      · exact Or.inr (by rw [show i + 1 - i = 1 from by abel, h1val])
      · exact Or.inl (by rw [show i - (i - 1) = 1 from by abel, h1val])
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_pair hne]

private lemma nonempty_iso_cycleGraph_of_connected_of_forall_degree_eq_two
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hdeg : ∀ v : V, G.degree v = 2) :
    Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  classical
  have hhand := G.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg] at hhand
  have hE : G.edgeFinset.card = Fintype.card V := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hhand
    omega
  have hUni : G.IsUnicyclic := ⟨hConn, hE⟩
  have hCyc := hUni.not_isAcyclic
  rw [isAcyclic_iff_forall_not_isCycle] at hCyc
  push Not at hCyc
  obtain ⟨u, c, hc⟩ := hCyc
  let H : G.Subgraph := c.toSubgraph
  let φ₀ : cycleGraph c.length ≃g H.coe := Walk.IsCycle.cycleGraphIsoToSubgraph hc
  have hdegH : ∀ x : H.verts, H.coe.degree x = 2 := fun x ↦ by
    rw [← φ₀.symm.degree_eq x, degree_cycleGraph hc.three_le_length]
  have hnbr : ∀ (x : H.verts) (w : V), G.Adj x.1 w → w ∈ H.verts ∧ H.Adj x.1 w := by
    intro x w hxw
    let S₁ : Finset V := (H.coe.neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩
    let S₂ : Finset V := G.neighborFinset x.1
    have hsub : S₁ ⊆ S₂ := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
      exact (mem_neighborFinset G x.1 y.1).mpr
        (H.adj_sub ((mem_neighborFinset H.coe x y).mp hy))
    have hcards : S₂.card ≤ S₁.card := by
      rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
        hdeg x.1, hdegH x]
    have heq : S₁ = S₂ := Finset.eq_of_subset_of_card_le hsub hcards
    have hwS₁ : w ∈ S₁ := heq ▸ (mem_neighborFinset G x.1 w).mpr hxw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hwS₁
    exact ⟨y.2, (mem_neighborFinset H.coe x y).mp hy⟩
  have hverts : ∀ v : V, v ∈ H.verts := by
    intro v
    obtain ⟨p⟩ := hConn u v
    suffices ∀ {a b : V}, G.Walk a b → a ∈ H.verts → b ∈ H.verts from
      this p (c.mem_verts_toSubgraph.mpr c.start_mem_support)
    intro a b q
    induction q with
    | nil => exact id
    | @cons a m _ ham _ ih => intro ha; exact ih (hnbr ⟨a, ha⟩ m ham).1
  have htop : H = ⊤ := by
    ext a b
    · simp [hverts a]
    · simp only [Subgraph.top_adj]
      exact ⟨fun h ↦ H.adj_sub h, fun h ↦ (hnbr ⟨a, hverts a⟩ b h).2⟩
  let ψ : H.coe ≃g G :=
    { toFun := fun x ↦ x.1
      invFun := fun v ↦ ⟨v, hverts v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {x y} ↦ by
        simp only [H.coe_adj, htop, Subgraph.top_adj]
        rfl }
  let iso : G ≃g cycleGraph c.length := ψ.symm.trans φ₀.symm
  have hlen : c.length = Fintype.card V := by
    rw [← Fintype.card_fin c.length]
    exact (Fintype.card_congr iso.toEquiv).symm
  exact ⟨hlen ▸ iso⟩

private lemma exists_isPendant_or_forall_degree_eq_two_of_isUnicyclic
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) :
    (∃ x : V, G.IsPendant x) ∨ (∀ v : V, G.degree v = 2) := by
  by_cases hp : ∃ x : V, G.IsPendant x
  · exact Or.inl hp
  · right
    push Not at hp
    have h3 : 3 ≤ Fintype.card V := three_le_card_of_not_isAcyclic hG.not_isAcyclic
    have hge2 : ∀ v : V, 2 ≤ G.degree v := by
      intro v
      have hne1 : G.degree v ≠ 1 := hp v
      have hne0 : G.degree v ≠ 0 := by
        intro h0
        obtain ⟨w, hwv⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
        obtain ⟨p⟩ := hG.1 v w
        cases p with
        | nil => exact hwv rfl
        | @cons _ z _ hvz _ =>
          have hpos : 0 < G.degree v := by
            rw [← card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨z, (mem_neighborFinset G v z).mpr hvz⟩
          omega
      omega
    have hhand := G.sum_degrees_eq_twice_card_edges
    rw [hG.2] at hhand
    have hsum : ∑ _v : V, 2 = ∑ v : V, G.degree v := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      omega
    have hiff := (Finset.sum_eq_sum_iff_of_le (fun v _ ↦ hge2 v)).mp hsum
    exact fun v ↦ (hiff v (Finset.mem_univ v)).symm

private lemma card_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    Fintype.card ({x}ᶜ : Set V) + 1 = Fintype.card V := by
  have h1 : Fintype.card ({x}ᶜ : Set V) = (Finset.univ.erase x).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      ⟨fun w ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩⟩,
        fun w ↦ ⟨w.1, (Finset.mem_erase.mp w.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [h1, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  omega

private lemma isUnicyclic_induce_compl_of_isPendant
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {x y : V} (hx : G.IsPendant x) (hxy : G.Adj x y) :
    (G.induce ({x}ᶜ : Set V)).IsUnicyclic := by
  classical
  have hConn' : (G.induce ({x}ᶜ : Set V)).Connected :=
    hG.1.induce_compl_singleton_of_degree_eq_one hx
  let iso := isoGlueAtTopFinTwoOfIsPendant hx hxy
  have hcardE : (glueAt (G.induce ({x}ᶜ : Set V)) (⊤ : SimpleGraph (Fin 2))
      ⟨y, hxy.symm.ne⟩ 0).edgeFinset.card = G.edgeFinset.card :=
    iso.card_edgeFinset_eq.symm
  rw [card_edgeFinset_glueAt] at hcardE
  have hK2E : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  have hcardV : Fintype.card ({x}ᶜ : Set V) + 1 = Fintype.card V := card_compl_singleton x
  have hEG := hG.2
  exact ⟨hConn', by omega⟩

private lemma nonempty_iso_cycleGraph_three_of_isUnicyclic_of_card_eq_three
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (hcard : Fintype.card V = 3) :
    Nonempty (G ≃g cycleGraph 3) := by
  have hle2 : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
    have hlt := G.degree_lt_card_verts v
    omega
  have hhand := G.sum_degrees_eq_twice_card_edges
  rw [hG.2, hcard] at hhand
  have hsum : ∑ v : V, G.degree v = ∑ _v : V, 2 := by
    rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
    omega
  have hdeg2 : ∀ v : V, G.degree v = 2 :=
    fun v ↦ (Finset.sum_eq_sum_iff_of_le (fun w _ ↦ hle2 w)).mp hsum v (Finset.mem_univ v)
  have h := nonempty_iso_cycleGraph_of_connected_of_forall_degree_eq_two hG.1 hdeg2
  rwa [hcard] at h

private def topFinTwoIsoStarTwo :
    (⊤ : SimpleGraph (Fin 2)) ≃g starGraph (0 : Fin 2) where
  toEquiv := Equiv.refl (Fin 2)
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;> decide

private def topFinTwoIsoPathTwo :
    (⊤ : SimpleGraph (Fin 2)) ≃g pathGraph 2 where
  toEquiv := Equiv.refl (Fin 2)
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;> decide

private lemma nonempty_iso_cycleGraph_four_or_gluedStarPlusEdgeGraph_four
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (hcard : Fintype.card V = 4) :
    Nonempty (G ≃g cycleGraph 4) ∨ Nonempty (G ≃g gluedStarPlusEdgeGraph 4) := by
  let _ := Classical.decEq V
  rcases exists_isPendant_or_forall_degree_eq_two_of_isUnicyclic hG with ⟨x, hx⟩ | hdeg2
  · right
    obtain ⟨y, hxy, _⟩ := hx.existsUnique_adj
    let G' := G.induce ({x}ᶜ : Set V)
    let y' : ({x}ᶜ : Set V) := ⟨y, hxy.symm.ne⟩
    have hG' : G'.IsUnicyclic := isUnicyclic_induce_compl_of_isPendant hG hx hxy
    have hcard' : Fintype.card ({x}ᶜ : Set V) = 3 := by
      have := card_compl_singleton x; omega
    obtain ⟨e₀⟩ := nonempty_iso_cycleGraph_three_of_isUnicyclic_of_card_eq_three hG' hcard'
    let e : G' ≃g cycleGraph 3 := e₀.trans (cycleGraphRotateIso 3 (-(e₀ y')))
    have hey : e y' = 0 := by simp [e]
    let isoGlue : glueAt G' (⊤ : SimpleGraph (Fin 2)) y' 0 ≃g gluedStarPlusEdgeGraph 4 :=
      glueAtCongr e topFinTwoIsoStarTwo hey rfl
    exact ⟨(isoGlueAtTopFinTwoOfIsPendant hx hxy).trans isoGlue⟩
  · left
    have h := nonempty_iso_cycleGraph_of_connected_of_forall_degree_eq_two hG.1 hdeg2
    rwa [hcard] at h

private def glueAt_gluedStarPlusEdgeRoot_top_fin_two_iso {m : ℕ} (hm : 3 ≤ m) :
    glueAt (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2))
        (glueAtRoot (cycleGraph 3) (starGraph (0 : Fin (m - 3 + 1))) 0 0) 0 ≃g
      gluedStarPlusEdgeGraph (m + 1) := by
  let a := m - 3 + 1
  let r₀ := glueAtRoot (cycleGraph 3) (starGraph (0 : Fin a)) 0 0
  let φ₁ := pointGluingIso (cycleGraph 3) (starGraph (0 : Fin a)) 0 0
  let φ₂ := pointGluingIso (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2)) r₀ 0
  let φ₃ := pointGluingIso (cycleGraph 3) (starGraph (0 : Fin ((m + 1) - 3 + 1))) 0 0
  let toStar : Fin a → Fin ((m + 1) - 3 + 1) := fun j ↦ ⟨j.1, by omega⟩
  let lastStar : Fin ((m + 1) - 3 + 1) := ⟨a, by omega⟩
  have htoStar0 : toStar 0 = 0 := Fin.ext rfl
  let fL : GluingVertex φ₁ → GluingVertex φ₃ :=
    Quotient.lift
      (Sum.elim (fun i : Fin 3 ↦ gluingInl φ₃ i) (fun j : Fin a ↦ gluingInr φ₃ (toStar j)))
      (glueAt_lift_sound (by
        rw [htoStar0, ← glueAtRoot_eq_inl, glueAtRoot_eq_inr]))
  let fR : Fin 2 → GluingVertex φ₃
    | 0 => gluingInl φ₃ 0
    | 1 => gluingInr φ₃ lastStar
  have hfLR : fL r₀ = fR 0 := by
    change fL (gluingInl φ₁ 0) = gluingInl φ₃ 0
    rfl
  let invL : GluingVertex φ₃ → GluingVertex φ₂ :=
    Quotient.lift
      (Sum.elim
        (fun i : Fin 3 ↦ gluingInl φ₂ (gluingInl φ₁ i))
        (fun j : Fin ((m + 1) - 3 + 1) ↦
          if hj : j.1 < a then gluingInl φ₂ (gluingInr φ₁ ⟨j.1, hj⟩)
          else gluingInr φ₂ 1))
      (glueAt_lift_sound (by
        split_ifs with h0a
        · have hzero : (⟨(0 : Fin ((m + 1) - 3 + 1)).1, h0a⟩ : Fin a) = 0 := Fin.ext rfl
          rw [hzero, ← glueAtRoot_eq_inl, glueAtRoot_eq_inr]
        · rw [Fin.val_zero] at h0a; omega))
  let toF : GluingVertex φ₂ → GluingVertex φ₃ :=
    Quotient.lift (Sum.elim fL fR) (glueAt_lift_sound hfLR)
  have toF_inl : ∀ y, toF (gluingInl φ₂ y) = fL y := fun _ ↦ rfl
  have toF_inr : ∀ k, toF (gluingInr φ₂ k) = fR k := fun _ ↦ rfl
  have fL_inl : ∀ i, fL (gluingInl φ₁ i) = gluingInl φ₃ i := fun _ ↦ rfl
  have fL_inr : ∀ j, fL (gluingInr φ₁ j) = gluingInr φ₃ (toStar j) := fun _ ↦ rfl
  have invL_inl : ∀ i, invL (gluingInl φ₃ i) = gluingInl φ₂ (gluingInl φ₁ i) := fun _ ↦ rfl
  have invL_inr : ∀ j : Fin ((m + 1) - 3 + 1),
      invL (gluingInr φ₃ j) =
        if hj : j.1 < a then gluingInl φ₂ (gluingInr φ₁ ⟨j.1, hj⟩) else gluingInr φ₂ 1 :=
    fun _ ↦ rfl
  let eEquiv : GluingVertex φ₂ ≃ GluingVertex φ₃ :=
    { toFun := toF
      invFun := invL
      left_inv := fun x ↦ by
        rcases gluingVertex_eq_inl_or_inr φ₂ x with ⟨y, rfl⟩ | ⟨k, rfl⟩
        · rcases gluingVertex_eq_inl_or_inr φ₁ y with ⟨i, rfl⟩ | ⟨j, rfl⟩
          · rfl
          · rw [toF_inl, fL_inr, invL_inr]
            split_ifs with hj
            · rfl
            · exact absurd j.2 hj
        · fin_cases k
          · rw [toF_inr]
            change invL (gluingInl φ₃ 0) = gluingInr φ₂ 0
            rw [invL_inl, ← glueAtRoot_eq_inl (cycleGraph 3) (starGraph (0 : Fin a)) 0 0]
            change gluingInl φ₂ r₀ = gluingInr φ₂ 0
            rw [← glueAtRoot_eq_inl (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2)) r₀ 0,
              glueAtRoot_eq_inr]
          · rw [toF_inr]
            change invL (gluingInr φ₃ lastStar) = gluingInr φ₂ 1
            rw [invL_inr]
            split_ifs with hj
            · simp [lastStar] at hj
            · rfl
      right_inv := fun z ↦ by
        rcases gluingVertex_eq_inl_or_inr φ₃ z with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · rfl
        · rw [invL_inr]
          split_ifs with hj
          · rw [toF_inl, fL_inr]
          · have hj_eq : j = lastStar := Fin.ext (by
              change j.1 = a
              omega)
            rw [hj_eq, toF_inr] }
  refine
    { toEquiv := eEquiv
      map_rel_iff' := fun {x y} ↦ by
        have eEquiv_apply : ∀ w, eEquiv w = toF w := fun _ ↦ rfl
        simp only [eEquiv_apply]
        rcases gluingVertex_eq_inl_or_inr φ₂ x with ⟨x', rfl⟩ | ⟨k₁, rfl⟩ <;>
          rcases gluingVertex_eq_inl_or_inr φ₂ y with ⟨y', rfl⟩ | ⟨k₂, rfl⟩
        · rcases gluingVertex_eq_inl_or_inr φ₁ x' with ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩ <;>
            rcases gluingVertex_eq_inl_or_inr φ₁ y' with ⟨i₂, rfl⟩ | ⟨j₂, rfl⟩
          · rw [toF_inl, toF_inl, fL_inl, fL_inl]
            change (glueAt (cycleGraph 3) (starGraph (0 : Fin ((m + 1) - 3 + 1))) 0 0).Adj
              (gluingInl φ₃ i₁) (gluingInl φ₃ i₂) ↔
              (glueAt (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2)) r₀ 0).Adj
                (gluingInl φ₂ (gluingInl φ₁ i₁)) (gluingInl φ₂ (gluingInl φ₁ i₂))
            rw [glueAt_adj_inl_inl, glueAt_adj_inl_inl]
            change (cycleGraph 3).Adj i₁ i₂ ↔
              (glueAt (cycleGraph 3) (starGraph (0 : Fin a)) 0 0).Adj
                (gluingInl φ₁ i₁) (gluingInl φ₁ i₂)
            rw [glueAt_adj_inl_inl]
          · rw [toF_inl, toF_inl, fL_inl, fL_inr]
            change (glueAt (cycleGraph 3) (starGraph (0 : Fin ((m + 1) - 3 + 1))) 0 0).Adj
              (gluingInl φ₃ i₁) (gluingInr φ₃ (toStar j₂)) ↔
              (glueAt (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2)) r₀ 0).Adj
                (gluingInl φ₂ (gluingInl φ₁ i₁)) (gluingInl φ₂ (gluingInr φ₁ j₂))
            rw [glueAt_adj_inl_inr, glueAt_adj_inl_inl]
            change (i₁ = 0 ∧ (starGraph (0 : Fin ((m + 1) - 3 + 1))).Adj 0 (toStar j₂)) ∨
                (toStar j₂ = 0 ∧ (cycleGraph 3).Adj i₁ 0) ↔
              (glueAt (cycleGraph 3) (starGraph (0 : Fin a)) 0 0).Adj
                (gluingInl φ₁ i₁) (gluingInr φ₁ j₂)
            rw [glueAt_adj_inl_inr]
            simp only [starGraph_adj, ne_eq, toStar, Fin.ext_iff, Fin.val_zero]
          · rw [toF_inl, toF_inl, fL_inr, fL_inl]
            change (glueAt (cycleGraph 3) (starGraph (0 : Fin ((m + 1) - 3 + 1))) 0 0).Adj
              (gluingInr φ₃ (toStar j₁)) (gluingInl φ₃ i₂) ↔
              (glueAt (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2)) r₀ 0).Adj
                (gluingInl φ₂ (gluingInr φ₁ j₁)) (gluingInl φ₂ (gluingInl φ₁ i₂))
            rw [glueAt_adj_inr_inl, glueAt_adj_inl_inl]
            change (i₂ = 0 ∧ (starGraph (0 : Fin ((m + 1) - 3 + 1))).Adj 0 (toStar j₁)) ∨
                (toStar j₁ = 0 ∧ (cycleGraph 3).Adj i₂ 0) ↔
              (glueAt (cycleGraph 3) (starGraph (0 : Fin a)) 0 0).Adj
                (gluingInr φ₁ j₁) (gluingInl φ₁ i₂)
            rw [glueAt_adj_inr_inl]
            simp only [starGraph_adj, ne_eq, toStar, Fin.ext_iff, Fin.val_zero]
          · rw [toF_inl, toF_inl, fL_inr, fL_inr]
            change (glueAt (cycleGraph 3) (starGraph (0 : Fin ((m + 1) - 3 + 1))) 0 0).Adj
              (gluingInr φ₃ (toStar j₁)) (gluingInr φ₃ (toStar j₂)) ↔
              (glueAt (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2)) r₀ 0).Adj
                (gluingInl φ₂ (gluingInr φ₁ j₁)) (gluingInl φ₂ (gluingInr φ₁ j₂))
            rw [glueAt_adj_inr_inr, glueAt_adj_inl_inl]
            change (starGraph (0 : Fin ((m + 1) - 3 + 1))).Adj (toStar j₁) (toStar j₂) ↔
              (glueAt (cycleGraph 3) (starGraph (0 : Fin a)) 0 0).Adj
                (gluingInr φ₁ j₁) (gluingInr φ₁ j₂)
            rw [glueAt_adj_inr_inr]
            simp only [starGraph_adj, ne_eq, toStar, Fin.ext_iff, Fin.val_zero]
        · have h_inl_inr : ∀ (z' : GluingVertex φ₁) (k₂ : Fin 2),
              (gluedStarPlusEdgeGraph (m + 1)).Adj (fL z') (fR k₂) ↔
                (glueAt (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2)) r₀ 0).Adj
                  (gluingInl φ₂ z') (gluingInr φ₂ k₂) := by
            intro z' k₂
            rcases gluingVertex_eq_inl_or_inr φ₁ z' with ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩
            · fin_cases k₂
              · rw [fL_inl]; dsimp only [fR]
                change (glueAt (cycleGraph 3) (starGraph (0 : Fin ((m + 1) - 3 + 1))) 0 0).Adj
                  (gluingInl φ₃ i₁) (gluingInl φ₃ 0) ↔
                  (glueAt (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2)) r₀ 0).Adj
                    (gluingInl φ₂ (gluingInl φ₁ i₁)) (gluingInr φ₂ 0)
                rw [glueAt_adj_inl_inl, glueAt_adj_inl_inr]
                have hroot : (gluingInl φ₁ i₁ = r₀) ↔ i₁ = 0 := by
                  change gluingInl φ₁ i₁ = glueAtRoot _ _ 0 0 ↔ i₁ = 0
                  rw [glueAtRoot_eq_inl, gluingInl_inj]
                have hadj0 : (gluedStarPlusEdgeGraph m).Adj (gluingInl φ₁ i₁) r₀ ↔
                    (cycleGraph 3).Adj i₁ 0 := by
                  change (glueAt (cycleGraph 3) (starGraph (0 : Fin a)) 0 0).Adj
                    (gluingInl φ₁ i₁) (glueAtRoot _ _ 0 0) ↔ _
                  rw [glueAtRoot_eq_inl, glueAt_adj_inl_inl]
                rw [hroot, hadj0, top_adj]; simp
              · rw [fL_inl]; dsimp only [fR]
                change (glueAt (cycleGraph 3) (starGraph (0 : Fin ((m + 1) - 3 + 1))) 0 0).Adj
                  (gluingInl φ₃ i₁) (gluingInr φ₃ lastStar) ↔
                  (glueAt (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2)) r₀ 0).Adj
                    (gluingInl φ₂ (gluingInl φ₁ i₁)) (gluingInr φ₂ 1)
                rw [glueAt_adj_inl_inr, glueAt_adj_inl_inr]
                have hroot : (gluingInl φ₁ i₁ = r₀) ↔ i₁ = 0 := by
                  change gluingInl φ₁ i₁ = glueAtRoot _ _ 0 0 ↔ i₁ = 0
                  rw [glueAtRoot_eq_inl, gluingInl_inj]
                rw [hroot, top_adj]
                simp only [starGraph_adj, ne_eq, lastStar, Fin.ext_iff, Fin.val_zero,
                  Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 by decide), zero_ne_one,
                  not_false_eq_true, and_true]
                dsimp only [a]; grind
            · fin_cases k₂
              · rw [fL_inr]; dsimp only [fR]
                change (glueAt (cycleGraph 3) (starGraph (0 : Fin ((m + 1) - 3 + 1))) 0 0).Adj
                  (gluingInr φ₃ (toStar j₁)) (gluingInl φ₃ 0) ↔
                  (glueAt (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2)) r₀ 0).Adj
                    (gluingInl φ₂ (gluingInr φ₁ j₁)) (gluingInr φ₂ 0)
                rw [glueAt_adj_inr_inl, glueAt_adj_inl_inr]
                have hroot : (gluingInr φ₁ j₁ = r₀) ↔ j₁ = 0 := by
                  change gluingInr φ₁ j₁ = glueAtRoot _ _ 0 0 ↔ j₁ = 0
                  rw [glueAtRoot_eq_inr, gluingInr_inj]
                have hadj0 : (gluedStarPlusEdgeGraph m).Adj (gluingInr φ₁ j₁) r₀ ↔
                    (starGraph (0 : Fin a)).Adj j₁ 0 := by
                  change (glueAt (cycleGraph 3) (starGraph (0 : Fin a)) 0 0).Adj
                    (gluingInr φ₁ j₁) (glueAtRoot _ _ 0 0) ↔ _
                  rw [glueAtRoot_eq_inr, glueAt_adj_inr_inr]
                have h00 : ¬(cycleGraph 3).Adj 0 0 := (cycleGraph 3).loopless.irrefl 0
                rw [hroot, hadj0, top_adj]
                simp only [starGraph_adj, ne_eq, toStar, Fin.ext_iff, Fin.val_zero, h00]
                grind
              · rw [fL_inr]; dsimp only [fR]
                change (glueAt (cycleGraph 3) (starGraph (0 : Fin ((m + 1) - 3 + 1))) 0 0).Adj
                  (gluingInr φ₃ (toStar j₁)) (gluingInr φ₃ lastStar) ↔
                  (glueAt (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2)) r₀ 0).Adj
                    (gluingInl φ₂ (gluingInr φ₁ j₁)) (gluingInr φ₂ 1)
                rw [glueAt_adj_inr_inr, glueAt_adj_inl_inr]
                have hroot : (gluingInr φ₁ j₁ = r₀) ↔ j₁ = 0 := by
                  change gluingInr φ₁ j₁ = glueAtRoot _ _ 0 0 ↔ j₁ = 0
                  rw [glueAtRoot_eq_inr, gluingInr_inj]
                rw [hroot, top_adj]
                simp only [starGraph_adj, ne_eq, toStar, lastStar, Fin.ext_iff, Fin.val_zero,
                  Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 by decide), zero_ne_one,
                  not_false_eq_true, and_true]
                have hjlt := j₁.2; dsimp only [a] at hjlt ⊢; omega
          rw [toF_inl, toF_inr]
          exact h_inl_inr x' k₂
        · have h_inl_inr : ∀ (z' : GluingVertex φ₁) (k₁ : Fin 2),
              (gluedStarPlusEdgeGraph (m + 1)).Adj (fL z') (fR k₁) ↔
                (glueAt (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2)) r₀ 0).Adj
                  (gluingInl φ₂ z') (gluingInr φ₂ k₁) := by
            intro z' k₁
            rcases gluingVertex_eq_inl_or_inr φ₁ z' with ⟨i₂, rfl⟩ | ⟨j₂, rfl⟩
            · fin_cases k₁
              · rw [fL_inl]; dsimp only [fR]
                change (glueAt (cycleGraph 3) (starGraph (0 : Fin ((m + 1) - 3 + 1))) 0 0).Adj
                  (gluingInl φ₃ i₂) (gluingInl φ₃ 0) ↔
                  (glueAt (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2)) r₀ 0).Adj
                    (gluingInl φ₂ (gluingInl φ₁ i₂)) (gluingInr φ₂ 0)
                rw [glueAt_adj_inl_inl, glueAt_adj_inl_inr]
                have hroot : (gluingInl φ₁ i₂ = r₀) ↔ i₂ = 0 := by
                  change gluingInl φ₁ i₂ = glueAtRoot _ _ 0 0 ↔ i₂ = 0
                  rw [glueAtRoot_eq_inl, gluingInl_inj]
                have hadj0 : (gluedStarPlusEdgeGraph m).Adj (gluingInl φ₁ i₂) r₀ ↔
                    (cycleGraph 3).Adj i₂ 0 := by
                  change (glueAt (cycleGraph 3) (starGraph (0 : Fin a)) 0 0).Adj
                    (gluingInl φ₁ i₂) (glueAtRoot _ _ 0 0) ↔ _
                  rw [glueAtRoot_eq_inl, glueAt_adj_inl_inl]
                rw [hroot, hadj0, top_adj]; simp
              · rw [fL_inl]; dsimp only [fR]
                change (glueAt (cycleGraph 3) (starGraph (0 : Fin ((m + 1) - 3 + 1))) 0 0).Adj
                  (gluingInl φ₃ i₂) (gluingInr φ₃ lastStar) ↔
                  (glueAt (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2)) r₀ 0).Adj
                    (gluingInl φ₂ (gluingInl φ₁ i₂)) (gluingInr φ₂ 1)
                rw [glueAt_adj_inl_inr, glueAt_adj_inl_inr]
                have hroot : (gluingInl φ₁ i₂ = r₀) ↔ i₂ = 0 := by
                  change gluingInl φ₁ i₂ = glueAtRoot _ _ 0 0 ↔ i₂ = 0
                  rw [glueAtRoot_eq_inl, gluingInl_inj]
                rw [hroot, top_adj]
                simp only [starGraph_adj, ne_eq, lastStar, Fin.ext_iff, Fin.val_zero,
                  Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 by decide), zero_ne_one,
                  not_false_eq_true, and_true]
                dsimp only [a]; grind
            · fin_cases k₁
              · rw [fL_inr]; dsimp only [fR]
                change (glueAt (cycleGraph 3) (starGraph (0 : Fin ((m + 1) - 3 + 1))) 0 0).Adj
                  (gluingInr φ₃ (toStar j₂)) (gluingInl φ₃ 0) ↔
                  (glueAt (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2)) r₀ 0).Adj
                    (gluingInl φ₂ (gluingInr φ₁ j₂)) (gluingInr φ₂ 0)
                rw [glueAt_adj_inr_inl, glueAt_adj_inl_inr]
                have hroot : (gluingInr φ₁ j₂ = r₀) ↔ j₂ = 0 := by
                  change gluingInr φ₁ j₂ = glueAtRoot _ _ 0 0 ↔ j₂ = 0
                  rw [glueAtRoot_eq_inr, gluingInr_inj]
                have hadj0 : (gluedStarPlusEdgeGraph m).Adj (gluingInr φ₁ j₂) r₀ ↔
                    (starGraph (0 : Fin a)).Adj j₂ 0 := by
                  change (glueAt (cycleGraph 3) (starGraph (0 : Fin a)) 0 0).Adj
                    (gluingInr φ₁ j₂) (glueAtRoot _ _ 0 0) ↔ _
                  rw [glueAtRoot_eq_inr, glueAt_adj_inr_inr]
                have h00 : ¬(cycleGraph 3).Adj 0 0 := (cycleGraph 3).loopless.irrefl 0
                rw [hroot, hadj0, top_adj]
                simp only [starGraph_adj, ne_eq, toStar, Fin.ext_iff, Fin.val_zero, h00]
                grind
              · rw [fL_inr]; dsimp only [fR]
                change (glueAt (cycleGraph 3) (starGraph (0 : Fin ((m + 1) - 3 + 1))) 0 0).Adj
                  (gluingInr φ₃ (toStar j₂)) (gluingInr φ₃ lastStar) ↔
                  (glueAt (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2)) r₀ 0).Adj
                    (gluingInl φ₂ (gluingInr φ₁ j₂)) (gluingInr φ₂ 1)
                rw [glueAt_adj_inr_inr, glueAt_adj_inl_inr]
                have hroot : (gluingInr φ₁ j₂ = r₀) ↔ j₂ = 0 := by
                  change gluingInr φ₁ j₂ = glueAtRoot _ _ 0 0 ↔ j₂ = 0
                  rw [glueAtRoot_eq_inr, gluingInr_inj]
                rw [hroot, top_adj]
                simp only [starGraph_adj, ne_eq, toStar, lastStar, Fin.ext_iff, Fin.val_zero,
                  Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 by decide), zero_ne_one,
                  not_false_eq_true, and_true]
                have hjlt := j₂.2; dsimp only [a] at hjlt ⊢; omega
          rw [toF_inr, toF_inl]
          exact (_root_.SimpleGraph.adj_comm _ _ _).trans
            ((h_inl_inr y' k₁).trans (_root_.SimpleGraph.adj_comm _ _ _))
        · rw [toF_inr, toF_inr]
          fin_cases k₁ <;> fin_cases k₂
          · dsimp only [fR]
            change (glueAt (cycleGraph 3) (starGraph (0 : Fin ((m + 1) - 3 + 1))) 0 0).Adj
              (gluingInl φ₃ 0) (gluingInl φ₃ 0) ↔
              (glueAt (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2)) r₀ 0).Adj
                (gluingInr φ₂ 0) (gluingInr φ₂ 0)
            rw [glueAt_adj_inl_inl, glueAt_adj_inr_inr]; simp
          · dsimp only [fR]
            change (glueAt (cycleGraph 3) (starGraph (0 : Fin ((m + 1) - 3 + 1))) 0 0).Adj
              (gluingInl φ₃ 0) (gluingInr φ₃ lastStar) ↔
              (glueAt (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2)) r₀ 0).Adj
                (gluingInr φ₂ 0) (gluingInr φ₂ 1)
            rw [glueAt_adj_inl_inr, glueAt_adj_inr_inr, top_adj]
            simp only [starGraph_adj, ne_eq, lastStar, Fin.ext_iff, Fin.val_zero,
              zero_ne_one]
            dsimp only [a]; grind
          · dsimp only [fR]
            change (glueAt (cycleGraph 3) (starGraph (0 : Fin ((m + 1) - 3 + 1))) 0 0).Adj
              (gluingInr φ₃ lastStar) (gluingInl φ₃ 0) ↔
              (glueAt (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2)) r₀ 0).Adj
                (gluingInr φ₂ 1) (gluingInr φ₂ 0)
            rw [glueAt_adj_inr_inl, glueAt_adj_inr_inr, top_adj]
            simp only [starGraph_adj, ne_eq, lastStar, Fin.ext_iff, Fin.val_zero,
              one_ne_zero]
            dsimp only [a]; grind
          · dsimp only [fR]
            change (glueAt (cycleGraph 3) (starGraph (0 : Fin ((m + 1) - 3 + 1))) 0 0).Adj
              (gluingInr φ₃ lastStar) (gluingInr φ₃ lastStar) ↔
              (glueAt (gluedStarPlusEdgeGraph m) (⊤ : SimpleGraph (Fin 2)) r₀ 0).Adj
                (gluingInr φ₂ 1) (gluingInr φ₂ 1)
            rw [glueAt_adj_inr_inr, glueAt_adj_inr_inr]; simp }

private lemma degree_eq_card_sub_one_of_isUniversal {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hv : G.IsUniversal v) :
    G.degree v = Fintype.card V - 1 := by
  by_contra hne
  have hlt : G.degree v < Fintype.card V - 1 :=
    Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)) hne
  exact ((degree_lt_card_sub_one G v).mp hlt) hv

/-- For a finite unicyclic graph `G` on `5` vertices, every vertex `u` with `G.degree u < 4`
belongs to strictly fewer than `16` connected vertex sets. -/
theorem IsUnicyclic.rootedConnectedSetCount_lt_sixteen_of_card_eq_five_of_degree_lt_four
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (hcard : Fintype.card V = 5) {u : V} (hdeg : G.degree u < 4) :
    (rootedConnectedSetCount G) u < 16 := by
  rcases exists_isPendant_or_forall_degree_eq_two_of_isUnicyclic hG with _ | hdeg2
  · have hlt := rootedConnectedSetCount_lt_two_pow_iff_degree_lt G u
    rw [hcard] at hlt
    exact hlt.mpr hdeg
  · obtain ⟨φ⟩ := nonempty_iso_cycleGraph_of_connected_of_forall_degree_eq_two hG.1 hdeg2
    rw [hcard] at φ
    rw [(Iso.rootedConnectedSetCount_eq φ) u, rootedConnectedSetCount_cycleGraph 5 (by omega)]
    decide

private lemma unicyclic_five_cases {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (hcard : Fintype.card V = 5) :
    (connectedSetCount G) ≤ 21 ∧
      (connectedSetCount G = 21 ↔
        Nonempty (G ≃g gluedStarPlusEdgeGraph 5) ∨
          Nonempty (G ≃g cycleGraph 5) ∨
          Nonempty (G ≃g panFiveGraph)) := by
  let _ := Classical.decEq V
  refine ⟨?_, ⟨fun heq ↦ ?_, fun hcases ↦ ?_⟩⟩
  · rcases exists_isPendant_or_forall_degree_eq_two_of_isUnicyclic hG with ⟨x, hx⟩ | hdeg2
    · obtain ⟨y, hxy, _⟩ := hx.existsUnique_adj
      let G' := G.induce ({x}ᶜ : Set V)
      let y' : ({x}ᶜ : Set V) := ⟨y, hxy.symm.ne⟩
      have hG' : G'.IsUnicyclic := isUnicyclic_induce_compl_of_isPendant hG hx hxy
      have hcard' : Fintype.card ({x}ᶜ : Set V) = 4 := by
        have := card_compl_singleton x; omega
      have hdecomp := connectedSetCount_eq_induce_compl_add_one_add_rooted_of_isPendant hx hxy
      change
        (connectedSetCount G) = connectedSetCount G' + 1 + rootedConnectedSetCount G' y' at hdecomp
      rcases nonempty_iso_cycleGraph_four_or_gluedStarPlusEdgeGraph_four hG' hcard' with hC4 | hQ4
      · obtain ⟨e⟩ := hC4
        have hG'c : connectedSetCount G' = 13 :=
          (Iso.connectedSetCount_eq e).trans connectedSetCount_cycleGraph_four
        have hG'r : rootedConnectedSetCount G' y' = 7 :=
          (Iso.rootedConnectedSetCount_eq e y').trans
            (rootedConnectedSetCount_cycleGraph_four (e y'))
        rw [hdecomp, hG'c, hG'r]
      · obtain ⟨e⟩ := hQ4
        have hG'c : connectedSetCount G' = 12 :=
          (Iso.connectedSetCount_eq e).trans (connectedSetCount_gluedStarPlusEdgeGraph (by omega))
        have hroot : rootedConnectedSetCount G' y' ≤ 8 := by
          have h := rootedConnectedSetCount_le_two_pow G' y'
          rw [hcard'] at h
          norm_num at h
          exact h
        rw [hdecomp, hG'c]
        exact (Nat.add_le_add_left (by convert hroot) (12 + 1)).trans (by decide)
    · obtain ⟨φ⟩ := nonempty_iso_cycleGraph_of_connected_of_forall_degree_eq_two hG.1 hdeg2
      rw [hcard] at φ
      rw [(Iso.connectedSetCount_eq φ), connectedSetCount_cycleGraph 5 (by omega)]
      decide
  · rcases exists_isPendant_or_forall_degree_eq_two_of_isUnicyclic hG with ⟨x, hx⟩ | hdeg2
    · obtain ⟨y, hxy, _⟩ := hx.existsUnique_adj
      let G' := G.induce ({x}ᶜ : Set V)
      let y' : ({x}ᶜ : Set V) := ⟨y, hxy.symm.ne⟩
      have hG' : G'.IsUnicyclic := isUnicyclic_induce_compl_of_isPendant hG hx hxy
      have hcard' : Fintype.card ({x}ᶜ : Set V) = 4 := by
        have := card_compl_singleton x; omega
      have hdecomp := connectedSetCount_eq_induce_compl_add_one_add_rooted_of_isPendant hx hxy
      change
        (connectedSetCount G) = connectedSetCount G' + 1 + rootedConnectedSetCount G' y' at hdecomp
      rcases nonempty_iso_cycleGraph_four_or_gluedStarPlusEdgeGraph_four hG' hcard' with hC4 | hQ4
      · right; right
        obtain ⟨e₀⟩ := hC4
        let e : G' ≃g cycleGraph 4 := e₀.trans (cycleGraphRotateIso 4 (-(e₀ y')))
        have hey : e y' = 0 := by simp [e]
        let isoGlue : glueAt G' (⊤ : SimpleGraph (Fin 2)) y' 0 ≃g panFiveGraph :=
          glueAtCongr e topFinTwoIsoPathTwo hey rfl
        exact ⟨(isoGlueAtTopFinTwoOfIsPendant hx hxy).trans isoGlue⟩
      · left
        obtain ⟨e⟩ := hQ4
        have hG'c : connectedSetCount G' = 12 :=
          (Iso.connectedSetCount_eq e).trans (connectedSetCount_gluedStarPlusEdgeGraph (by omega))
        have hroot_eq : rootedConnectedSetCount G' y' = 2 ^ (Fintype.card ({x}ᶜ : Set V) - 1) := by
          rw [hcard']; omega
        have hy'_uni : G'.IsUniversal y' :=
          (rootedConnectedSetCount_eq_two_pow_iff_isUniversal G' y').mp hroot_eq
        have hy'_deg : G'.degree y' = 3 := by
          have hd := degree_eq_card_sub_one_of_isUniversal hy'_uni
          omega
        have hey_deg : (gluedStarPlusEdgeGraph 4).degree (e y') = 3 := by
          calc (gluedStarPlusEdgeGraph 4).degree (e y') = G'.degree y' := e.degree_eq y'
            _ = 3 := by convert hy'_deg
        have hey_root : e y' =
            glueAtRoot (cycleGraph 3) (starGraph (0 : Fin (4 - 3 + 1))) 0 0 :=
          eq_root_of_degree_eq_gluedStarPlusEdgeGraph (by omega) hey_deg
        let isoGlue : glueAt G' (⊤ : SimpleGraph (Fin 2)) y' 0 ≃g gluedStarPlusEdgeGraph 5 :=
          (glueAtCongr e _root_.SimpleGraph.Iso.refl hey_root rfl).trans
            (glueAt_gluedStarPlusEdgeRoot_top_fin_two_iso (by decide))
        exact ⟨(isoGlueAtTopFinTwoOfIsPendant hx hxy).trans isoGlue⟩
    · right; left
      obtain ⟨φ⟩ := nonempty_iso_cycleGraph_of_connected_of_forall_degree_eq_two hG.1 hdeg2
      rw [hcard] at φ
      exact ⟨φ⟩
  · rcases hcases with h1 | h2 | h3
    · obtain ⟨φ⟩ := h1
      rw [(Iso.connectedSetCount_eq φ), connectedSetCount_gluedStarPlusEdgeGraph (by omega)]
      decide
    · obtain ⟨φ⟩ := h2
      rw [(Iso.connectedSetCount_eq φ), connectedSetCount_cycleGraph 5 (by omega)]
      decide
    · obtain ⟨φ⟩ := h3
      rw [(Iso.connectedSetCount_eq φ), connectedSetCount_panFiveGraph]

/-- On `5` vertices, a finite unicyclic graph `G` attains `G.connectedSetCount = 21` if and only if
`G` is isomorphic to `gluedStarPlusEdgeGraph 5`, `cycleGraph 5`, or `panFiveGraph`. -/
theorem IsUnicyclic.connectedSetCount_eq_gluedStarPlusEdgeGraph_five_iff
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (hcard : Fintype.card V = 5) :
    (connectedSetCount G) = 21 ↔
      Nonempty (G ≃g gluedStarPlusEdgeGraph 5) ∨
        Nonempty (G ≃g cycleGraph 5) ∨
        Nonempty (G ≃g panFiveGraph) :=
  (unicyclic_five_cases hG hcard).2

private lemma sq_sub_add_one_lt_two_pow_add {n : ℕ} (hn : 6 ≤ n) :
    n ^ 2 - n + 1 < 2 ^ (n - 1) + n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsub1 : k ≤ k ^ 2 := by nlinarith
    have hsub2 : k + 1 ≤ (k + 1) ^ 2 := by nlinarith
    have hpow : 2 ^ (k + 1 - 1) = 2 ^ (k - 1) + 2 ^ (k - 1) := by
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ, mul_two]
    have hlin : 2 * k ≤ 2 ^ (k - 1) := by
      have h2 : 3 * k ≤ k ^ 2 - k + 1 := by
        zify [hsub1]; nlinarith
      omega
    rw [hpow]
    zify [hsub1, hsub2] at ih hlin ⊢
    nlinarith

private lemma unicyclic_connectedSetCount_spec :
    ∀ n : ℕ, 5 ≤ n → ∀ {V : Type*} [Fintype V]
      {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = n → G.IsUnicyclic →
        (connectedSetCount G) ≤ 2 ^ (n - 1) + n ∧
        (5 < n → connectedSetCount G = 2 ^ (n - 1) + n →
          Nonempty (G ≃g gluedStarPlusEdgeGraph n)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro V _ G _ hcard hG
    exact ⟨(unicyclic_five_cases hG hcard).1, fun hlt _ ↦ (Nat.lt_irrefl 5 hlt).elim⟩
  | succ k hk ih =>
    intro V _ G _ hcard hG
    let _ := Classical.decEq V
    rcases exists_isPendant_or_forall_degree_eq_two_of_isUnicyclic hG with ⟨x, hx⟩ | hdeg2
    · obtain ⟨y, hxy, _⟩ := hx.existsUnique_adj
      let G' := G.induce ({x}ᶜ : Set V)
      let y' : ({x}ᶜ : Set V) := ⟨y, hxy.symm.ne⟩
      have hG' : G'.IsUnicyclic := isUnicyclic_induce_compl_of_isPendant hG hx hxy
      have hcard' : Fintype.card ({x}ᶜ : Set V) = k := by
        have := card_compl_singleton x; omega
      have hdecomp := connectedSetCount_eq_induce_compl_add_one_add_rooted_of_isPendant hx hxy
      change
        (connectedSetCount G) = connectedSetCount G' + 1 + rootedConnectedSetCount G' y' at hdecomp
      have hih := ih hcard' hG'
      have hroot := rootedConnectedSetCount_le_two_pow G' y'
      rw [hcard'] at hroot
      have hpow : 2 ^ (k + 1 - 1) = 2 ^ (k - 1) + 2 ^ (k - 1) := by
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ, mul_two]
      refine ⟨by omega, fun _ heq ↦ ?_⟩
      have hG'c : connectedSetCount G' = 2 ^ (k - 1) + k := by omega
      have hroot_eq : rootedConnectedSetCount G' y' = 2 ^ (Fintype.card ({x}ᶜ : Set V) - 1) := by
        rw [hcard']; omega
      have hy'_uni : G'.IsUniversal y' :=
        (rootedConnectedSetCount_eq_two_pow_iff_isUniversal G' y').mp hroot_eq
      have hy'_deg : G'.degree y' = k - 1 := by
        have hd := degree_eq_card_sub_one_of_isUniversal hy'_uni
        omega
      have hiso_k : Nonempty (G' ≃g gluedStarPlusEdgeGraph k) := by
        rcases eq_or_lt_of_le hk with rfl | hk5
        · rcases (unicyclic_five_cases hG' hcard').2.mp hG'c with hQ5 | hC5 | hPan5
          · exact hQ5
          · exfalso
            obtain ⟨e⟩ := hC5
            have hz : (cycleGraph 5).degree (e y') = 2 := by
              generalize h : e y' = z
              fin_cases z <;> decide
            have hdeg_e := e.degree_eq y'
            omega
          · exfalso
            obtain ⟨e⟩ := hPan5
            have hlt4 := forall_degree_lt_four_panFiveGraph (e y')
            have hdeg_e := e.degree_eq y'
            omega
        · exact hih.2 hk5 hG'c
      obtain ⟨e⟩ := hiso_k
      have hey_deg : (gluedStarPlusEdgeGraph k).degree (e y') = k - 1 := by
        calc (gluedStarPlusEdgeGraph k).degree (e y') = G'.degree y' := e.degree_eq y'
          _ = k - 1 := by convert hy'_deg
      have hk4 : 4 ≤ k := by omega
      have hey_root : e y' =
          glueAtRoot (cycleGraph 3) (starGraph (0 : Fin (k - 3 + 1))) 0 0 :=
        eq_root_of_degree_eq_gluedStarPlusEdgeGraph hk4 hey_deg
      have hk3 : 3 ≤ k := by omega
      let isoGlue : glueAt G' (⊤ : SimpleGraph (Fin 2)) y' 0 ≃g gluedStarPlusEdgeGraph (k + 1) :=
        (glueAtCongr e _root_.SimpleGraph.Iso.refl hey_root rfl).trans
          (glueAt_gluedStarPlusEdgeRoot_top_fin_two_iso hk3)
      exact ⟨(isoGlueAtTopFinTwoOfIsPendant hx hxy).trans isoGlue⟩
    · obtain ⟨φ⟩ := nonempty_iso_cycleGraph_of_connected_of_forall_degree_eq_two hG.1 hdeg2
      rw [hcard] at φ
      have hcnt : connectedSetCount G = (k + 1) ^ 2 - (k + 1) + 1 := by
        rw [(Iso.connectedSetCount_eq φ), connectedSetCount_cycleGraph (k + 1) (by omega)]
      have hlt := sq_sub_add_one_lt_two_pow_add (show 6 ≤ k + 1 by omega)
      exact ⟨by omega, fun _ heq ↦ by omega⟩

/-- **Unicyclic Connected Set Maximization Theorem** (Dossou-Olory 2018): every finite unicyclic
simple graph `G` on `V` (`5 ≤ |V|`) has at most `2 ^ (|V| - 1) + |V|` connected vertex sets. -/
theorem IsUnicyclic.connectedSetCount_le_gluedStarPlusEdgeGraph
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (hcard : 5 ≤ Fintype.card V) :
    (connectedSetCount G) ≤ 2 ^ (Fintype.card V - 1) + Fintype.card V :=
  (unicyclic_connectedSetCount_spec (Fintype.card V) hcard rfl hG).1

/-- For `5 < |V|`, a finite unicyclic simple graph `G` attains
`G.connectedSetCount = 2 ^ (|V| - 1) + |V|` if and only if `G` is isomorphic to
`gluedStarPlusEdgeGraph |V|`. -/
theorem IsUnicyclic.connectedSetCount_eq_gluedStarPlusEdgeGraph_iff
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (hcard : 5 < Fintype.card V) :
    (connectedSetCount G) = 2 ^ (Fintype.card V - 1) + Fintype.card V ↔
      Nonempty (G ≃g gluedStarPlusEdgeGraph (Fintype.card V)) := by
  refine ⟨(unicyclic_connectedSetCount_spec (Fintype.card V) (by omega) rfl hG).2 hcard, ?_⟩
  rintro ⟨φ⟩
  rw [(Iso.connectedSetCount_eq φ), connectedSetCount_gluedStarPlusEdgeGraph (by omega)]

end UnicyclicMaximization

end PaperLib.SimpleGraph
