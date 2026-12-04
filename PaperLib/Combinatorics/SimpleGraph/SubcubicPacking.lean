module

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic
public import PaperLib.Combinatorics.SimpleGraph.PackingColoring
public import PaperLib.Combinatorics.SimpleGraph.SubdivisionMetric.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.SimpleGraph.OddGirth

/-!
# Subcubic Graphs, Packing Coloring Bridges, and the Petersen Obstruction

Building on `PaperLib.Combinatorics.SimpleGraph.PackingColoring` and
`PaperLib.Combinatorics.SimpleGraph.SubdivisionMetric.Defs`, this module develops:

1. **Subcubic graphs (`SimpleGraph.IsSubcubic`)**: cardinal-free definition via
   `(G.neighborSet v).encard ≤ 3` on arbitrary vertex types, equivalences with degree and maximum
   degree bounds on finite graphs, antitonicity in the graph order, closure under induced
   subgraphs and disjoint graph sums, and isomorphism invariance.
2. **Induced-subgraph, disjoint-sum, and component decompositions for packing colorings**:
   pullback along injective graph homomorphisms
   (`SimpleGraph.isPackingColoring_comp_of_hom_injective`,
   `SimpleGraph.isPackingColorable_of_hom_injective`), `SimpleGraph.IsPackingColorable.induce`,
   `SimpleGraph.isPackingColorable_sum_iff`, and
   `SimpleGraph.isPackingColorable_iff_forall_connectedComponent`.
3. **Bridges to bipartiteness, distance powers, and barycentric subdivisions**:
   equivalence of `[1, 1]`-packing colorability with bipartiteness
   (`SimpleGraph.isBipartite_iff_isPackingColorable_one_one`), characterization of bipartite $k$-th
   distance powers via $k$-distance-independent bipartitions
   (`SimpleGraph.graphPower_isBipartite_iff_exists_partition_isDistIndepSet`), characterization of
   `[1, 1, 2, 2]`-packing colorability via complementary bipartite decompositions of $G[S]$ and
   $G^{(2)}[S^{\mathrm{c}}]$
   (`SimpleGraph.isPackingColorable_of_isBipartite_induce_and_graphPower_two`,
   `SimpleGraph.isPackingColorable_one_one_two_two_iff_exists_isBipartite`),
   and Gastineau--Togni's `1`-subdivision bound $\chi_\rho(S(G)) \le 5$
   (`SimpleGraph.packingChromaticNumber_barycentricSubdivision_le_five_of_isPackingColorable`).
4. **Sharpness witnesses and the Petersen obstruction**: `[1, 1, 2]`-packing colorability and
   non-`[1, 1]`-packing colorability of the $5$-cycle $C_5$, and non-`[1, 1, 2, 2]`-packing
   colorability of the Petersen graph $\mathrm{GP}(5, 2)$.

## Main declarations

* **Subcubic graphs**: `SimpleGraph.IsSubcubic`, `SimpleGraph.isSubcubic_def`,
  `SimpleGraph.isSubcubic_iff`, `SimpleGraph.isSubcubic_iff_degree_le_three`,
  `SimpleGraph.isSubcubic_iff_maxDegree_le_three`, `SimpleGraph.IsSubcubic.anti`,
  `SimpleGraph.IsSubcubic.induce`, `SimpleGraph.Iso.isSubcubic_iff`,
  `SimpleGraph.isSubcubic_bot`, `SimpleGraph.isSubcubic_sum_iff`.
* **Packing coloring functoriality**: `SimpleGraph.isPackingColoring_comp_of_hom_injective`,
  `SimpleGraph.isPackingColorable_of_hom_injective`, `SimpleGraph.IsPackingColorable.induce`,
  `SimpleGraph.isPackingColorable_sum_iff`,
  `SimpleGraph.isPackingColorable_iff_forall_connectedComponent`.
* **Bipartiteness, distance-power, and subdivision bridges**:
  `SimpleGraph.isBipartite_iff_isPackingColorable_one_one`,
  `SimpleGraph.graphPower_isBipartite_iff_exists_partition_isDistIndepSet`,
  `SimpleGraph.isPackingColorable_of_isBipartite_induce_and_graphPower_two`,
  `SimpleGraph.isPackingColorable_one_one_two_two_iff_exists_isBipartite`,
  `SimpleGraph.packingChromaticNumber_barycentricSubdivision_le_five_of_isPackingColorable`.
* **Concrete witnesses and Petersen obstruction**:
  `SimpleGraph.isPackingColorable_cycleGraph_five_one_one_two`,
  `SimpleGraph.not_isPackingColorable_cycleGraph_five_one_one`,
  `SimpleGraph.not_isPackingColorable_generalizedPetersenGraph_five_two`.
-/

public section

namespace SimpleGraph

/-! ### 1. Subcubic Graphs -/

section Subcubic

variable {V W : Type*}

/-- A simple graph $G$ is subcubic if every vertex has extended neighborhood cardinality at most
$3$. -/
def IsSubcubic (G : SimpleGraph V) : Prop :=
  ∀ v : V, (G.neighborSet v).encard ≤ 3

/-- Unapplied definitional equation for `SimpleGraph.IsSubcubic`. -/
theorem isSubcubic_def (G : SimpleGraph V) :
    G.IsSubcubic = ∀ v : V, (G.neighborSet v).encard ≤ 3 :=
  Eq.refl _

/-- Vertexwise characterization of `SimpleGraph.IsSubcubic`. -/
theorem isSubcubic_iff {G : SimpleGraph V} :
    G.IsSubcubic ↔ ∀ v : V, (G.neighborSet v).encard ≤ 3 :=
  Iff.rfl

/-- On a finite vertex type, $G$ is subcubic if and only if every vertex has degree at most
$3$. -/
theorem isSubcubic_iff_degree_le_three [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsSubcubic ↔ ∀ v : V, G.degree v ≤ 3 := by
  rw [isSubcubic_iff]
  refine forall_congr' fun v ↦ ?_
  have henc : (G.neighborSet v).encard = ((G.neighborFinset v).card : ℕ∞) :=
    (congrArg Set.encard (G.coe_neighborFinset v).symm).trans
      (Set.encard_coe_eq_coe_finsetCard (G.neighborFinset v))
  rw [henc, G.card_neighborFinset_eq_degree]
  exact Nat.cast_le

/-- On a finite vertex type, $G$ is subcubic if and only if its maximum degree is at most $3$. -/
theorem isSubcubic_iff_maxDegree_le_three [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsSubcubic ↔ G.maxDegree ≤ 3 := by
  rw [isSubcubic_iff_degree_le_three]
  exact ⟨G.maxDegree_le_of_forall_degree_le 3, fun h v ↦ (G.degree_le_maxDegree v).trans h⟩

/-- Being subcubic is antitone with respect to subgraph inclusion. -/
theorem IsSubcubic.anti {G H : SimpleGraph V} (hGH : G ≤ H) (hH : H.IsSubcubic) :
    G.IsSubcubic :=
  fun v ↦ (Set.encard_le_encard (neighborSet_mono hGH v)).trans (hH v)

/-- Every induced subgraph of a subcubic graph is subcubic. -/
theorem IsSubcubic.induce {G : SimpleGraph V} (hG : G.IsSubcubic) (s : Set V) :
    (G.induce s).IsSubcubic := by
  intro v
  have hinj : Set.InjOn (Subtype.val : s → V) ((G.induce s).neighborSet v) :=
    Subtype.val_injective.injOn
  rw [← hinj.encard_image]
  refine (Set.encard_le_encard ?_).trans (hG v.1)
  rintro _ ⟨w, hw, rfl⟩
  exact hw

private lemma isSubcubic_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (hH : H.IsSubcubic) : G.IsSubcubic := by
  intro v
  have hinj : Set.InjOn f (G.neighborSet v) := f.injective.injOn
  rw [← hinj.encard_image]
  refine (Set.encard_le_encard ?_).trans (hH (f v))
  rintro _ ⟨w, hw, rfl⟩
  exact f.map_adj_iff.mpr hw

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsSubcubic`. -/
theorem Iso.isSubcubic_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsSubcubic ↔ H.IsSubcubic :=
  ⟨isSubcubic_of_iso e.symm, isSubcubic_of_iso e⟩

/-- The empty graph on any vertex type is subcubic. -/
@[simp]
theorem isSubcubic_bot : (⊥ : SimpleGraph V).IsSubcubic := by
  intro v
  simp

/-- A disjoint sum $G \oplus_g H$ is subcubic if and only if both $G$ and $H$ are subcubic. -/
theorem isSubcubic_sum_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    (G ⊕g H).IsSubcubic ↔ G.IsSubcubic ∧ H.IsSubcubic := by
  constructor
  · intro h
    refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
    · have hsub : Sum.inl '' G.neighborSet v ⊆ (G ⊕g H).neighborSet (.inl v) := by
        rintro _ ⟨u, hu, rfl⟩
        exact (sum_adj_inl (G := G) (H := H)).mpr hu
      rw [← (Sum.inl_injective (β := W)).injOn.encard_image]
      exact (Set.encard_le_encard hsub).trans (h (.inl v))
    · have hsub : Sum.inr '' H.neighborSet w ⊆ (G ⊕g H).neighborSet (.inr w) := by
        rintro _ ⟨u, hu, rfl⟩
        exact (sum_adj_inr (G := G) (H := H)).mpr hu
      rw [← (Sum.inr_injective (α := V)).injOn.encard_image]
      exact (Set.encard_le_encard hsub).trans (h (.inr w))
  · rintro ⟨hG, hH⟩ (v | w)
    · have hsub : (G ⊕g H).neighborSet (.inl v) ⊆ Sum.inl '' G.neighborSet v := by
        rintro (u | u) hx
        · exact ⟨u, (sum_adj_inl (G := G) (H := H)).mp hx, rfl⟩
        · exact False.elim (not_adj_sum_inl_inr (G := G) (H := H) v u hx)
      exact (Set.encard_le_encard hsub).trans
        ((Sum.inl_injective (β := W)).injOn.encard_image.trans_le (hG v))
    · have hsub : (G ⊕g H).neighborSet (.inr w) ⊆ Sum.inr '' H.neighborSet w := by
        rintro (u | u) hx
        · exact False.elim (not_adj_sum_inl_inr (G := G) (H := H) u w hx.symm)
        · exact ⟨u, (sum_adj_inr (G := G) (H := H)).mp hx, rfl⟩
      exact (Set.encard_le_encard hsub).trans
        ((Sum.inr_injective (α := V)).injOn.encard_image.trans_le (hH w))

end Subcubic

/-! ### 2. Induced Subgraphs, Sums, and Component Decompositions for Packing Colorings -/

section PackingColoringDecomp

variable {V W : Type*}

private theorem isPackingColoring_comp_of_hom_injective {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {S : List ℕ} {c : W → Fin S.length}
    (hc : H.IsPackingColoring S c) :
    G.IsPackingColoring S (c ∘ f) := by
  rw [isPackingColoring_iff_edist] at hc ⊢
  intro u v huv hcf
  exact (hc (hf.ne huv) hcf).trans_le (f.edist_le u v)

private theorem isPackingColorable_of_hom_injective {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {S : List ℕ} (h : H.IsPackingColorable S) :
    G.IsPackingColorable S := by
  rcases h with ⟨c, hc⟩
  exact ⟨c ∘ f, isPackingColoring_comp_of_hom_injective f hf hc⟩

/-- Every induced subgraph of an $S$-packing colorable graph is $S$-packing colorable. -/
theorem IsPackingColorable.induce {G : SimpleGraph V} {S : List ℕ}
    (h : G.IsPackingColorable S) (U : Set V) : (G.induce U).IsPackingColorable S :=
  isPackingColorable_of_hom_injective (Embedding.induce U).toHom Subtype.val_injective h

private lemma edist_sum_inl_ge {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V ⊕ W} (p : (G ⊕g H).Walk x y) :
    ∀ {u₁ u₂ : V}, x = .inl u₁ → y = .inl u₂ → G.edist u₁ u₂ ≤ p.length := by
  induction p with
  | nil =>
    intro u₁ u₂ hx hy
    cases hx.symm.trans hy
    simp
  | @cons a b c hadj q ih =>
    intro u₁ u₂ hx hy
    subst hx
    cases b with
    | inl u' =>
      have hab : G.Adj u₁ u' := sum_adj_inl.mp hadj
      calc G.edist u₁ u₂ ≤ G.edist u₁ u' + G.edist u' u₂ := G.edist_triangle
        _ ≤ 1 + q.length :=
            add_le_add (edist_le_one_iff_adj_or_eq.mpr (Or.inl hab)) (ih rfl hy)
        _ = (Walk.cons hadj q).length := by simp [add_comm]
    | inr w' => exact False.elim (not_adj_sum_inl_inr u₁ w' hadj)

private lemma edist_sum_inr_ge {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V ⊕ W} (p : (G ⊕g H).Walk x y) :
    ∀ {w₁ w₂ : W}, x = .inr w₁ → y = .inr w₂ → H.edist w₁ w₂ ≤ p.length := by
  induction p with
  | nil =>
    intro w₁ w₂ hx hy
    cases hx.symm.trans hy
    simp
  | @cons a b c hadj q ih =>
    intro w₁ w₂ hx hy
    subst hx
    cases b with
    | inl u' => exact False.elim (not_adj_sum_inl_inr u' w₁ hadj.symm)
    | inr w' =>
      have hab : H.Adj w₁ w' := sum_adj_inr.mp hadj
      calc H.edist w₁ w₂ ≤ H.edist w₁ w' + H.edist w' w₂ := H.edist_triangle
        _ ≤ 1 + q.length :=
            add_le_add (edist_le_one_iff_adj_or_eq.mpr (Or.inl hab)) (ih rfl hy)
        _ = (Walk.cons hadj q).length := by simp [add_comm]

/-- A disjoint sum $G \oplus_g H$ is $S$-packing colorable if and only if both $G$ and $H$ are
$S$-packing colorable. -/
theorem isPackingColorable_sum_iff {G : SimpleGraph V} {H : SimpleGraph W} {S : List ℕ} :
    (G ⊕g H).IsPackingColorable S ↔ G.IsPackingColorable S ∧ H.IsPackingColorable S := by
  constructor
  · intro h
    exact ⟨isPackingColorable_of_hom_injective Embedding.sumInl.toHom Sum.inl_injective h,
      isPackingColorable_of_hom_injective Embedding.sumInr.toHom Sum.inr_injective h⟩
  · rintro ⟨⟨cG, hcG⟩, ⟨cH, hcH⟩⟩
    rw [isPackingColoring_iff_edist] at hcG hcH
    refine ⟨Sum.elim cG cH, isPackingColoring_iff_edist.mpr fun x y hxy hc ↦ ?_⟩
    cases x with
    | inl u₁ =>
      cases y with
      | inl u₂ =>
        have hu : u₁ ≠ u₂ := fun h ↦ hxy (congrArg Sum.inl h)
        refine (hcG hu hc).trans_le ?_
        rw [edist_eq_sInf]
        exact le_sInf fun d ⟨p, hp⟩ ↦ hp ▸ edist_sum_inl_ge p rfl rfl
      | inr w₂ =>
        rw [edist_eq_top_of_not_reachable (not_reachable_sum_inl_inr u₁ w₂)]
        exact ENat.natCast_lt_top _
    | inr w₁ =>
      cases y with
      | inl u₂ =>
        have hnr : ¬ (G ⊕g H).Reachable (.inr w₁) (.inl u₂) :=
          fun hr ↦ not_reachable_sum_inl_inr u₂ w₁ hr.symm
        rw [edist_eq_top_of_not_reachable hnr]
        exact ENat.natCast_lt_top _
      | inr w₂ =>
        have hw : w₁ ≠ w₂ := fun h ↦ hxy (congrArg Sum.inr h)
        refine (hcH hw hc).trans_le ?_
        rw [edist_eq_sInf]
        exact le_sInf fun d ⟨p, hp⟩ ↦ hp ▸ edist_sum_inr_ge p rfl rfl

private lemma edist_connectedComponent_le {G : SimpleGraph V} (C : G.ConnectedComponent)
    {u v : V} (p : G.Walk u v) :
    ∀ (hu : u ∈ C) (hv : v ∈ C), C.toSimpleGraph.edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ p.length := by
  induction p with
  | nil =>
    intro hu hv
    simp
  | @cons a b c hadj q ih =>
    intro hu hv
    have hb : b ∈ C := C.mem_supp_of_adj_mem_supp hu hadj
    have hadjC : C.toSimpleGraph.Adj ⟨a, hu⟩ ⟨b, hb⟩ :=
      (C.toSimpleGraph_adj hu hb).mpr hadj
    calc C.toSimpleGraph.edist ⟨a, hu⟩ ⟨c, hv⟩
        ≤ C.toSimpleGraph.edist ⟨a, hu⟩ ⟨b, hb⟩ + C.toSimpleGraph.edist ⟨b, hb⟩ ⟨c, hv⟩ :=
          C.toSimpleGraph.edist_triangle
      _ ≤ 1 + q.length :=
          add_le_add (edist_le_one_iff_adj_or_eq.mpr (Or.inl hadjC)) (ih hb hv)
      _ = (Walk.cons hadj q).length := by simp [add_comm]

private lemma mem_connectedComponentMk_self {G : SimpleGraph V} (v : V) :
    v ∈ G.connectedComponentMk v :=
  (ConnectedComponent.mem_supp_iff (G.connectedComponentMk v) v).mpr rfl

private lemma apply_connectedComponentMk_eq {G : SimpleGraph V} {α : Type*}
    (f : ∀ C : G.ConnectedComponent, C → α) {C : G.ConnectedComponent} {v : V} (hv : v ∈ C) :
    f (G.connectedComponentMk v) ⟨v, mem_connectedComponentMk_self v⟩ = f C ⟨v, hv⟩ := by
  have hC : G.connectedComponentMk v = C := (ConnectedComponent.mem_supp_iff C v).mp hv
  subst hC
  rfl

/-- A graph $G$ is $S$-packing colorable if and only if each of its connected components is
$S$-packing colorable. -/
theorem isPackingColorable_iff_forall_connectedComponent {G : SimpleGraph V} {S : List ℕ} :
    G.IsPackingColorable S ↔
      ∀ C : G.ConnectedComponent, C.toSimpleGraph.IsPackingColorable S := by
  constructor
  · intro h C
    exact isPackingColorable_of_hom_injective C.toSimpleGraph_hom Subtype.val_injective h
  · intro h
    let col : ∀ C : G.ConnectedComponent, C → Fin S.length := fun C ↦ (h C).choose
    have hcol : ∀ C : G.ConnectedComponent, C.toSimpleGraph.IsPackingColoring S (col C) :=
      fun C ↦ (h C).choose_spec
    refine ⟨fun v ↦ col (G.connectedComponentMk v) ⟨v, mem_connectedComponentMk_self v⟩,
      isPackingColoring_iff_edist.mpr fun u v huv hc ↦ ?_⟩
    by_cases hreach : G.Reachable u v
    · let C : G.ConnectedComponent := G.connectedComponentMk u
      have hu : u ∈ C := mem_connectedComponentMk_self u
      have hv : v ∈ C :=
        (ConnectedComponent.mem_supp_iff C v).mpr (ConnectedComponent.eq.mpr hreach.symm)
      have hcu : col (G.connectedComponentMk u) ⟨u, mem_connectedComponentMk_self u⟩ =
          col C ⟨u, hu⟩ := apply_connectedComponentMk_eq col hu
      have hcv : col (G.connectedComponentMk v) ⟨v, mem_connectedComponentMk_self v⟩ =
          col C ⟨v, hv⟩ := apply_connectedComponentMk_eq col hv
      have hcC : col C ⟨u, hu⟩ = col C ⟨v, hv⟩ := hcu.symm.trans (hc.trans hcv)
      have huvC : (⟨u, hu⟩ : C) ≠ ⟨v, hv⟩ := fun h' ↦ huv (congrArg Subtype.val h')
      have hlt := isPackingColoring_iff_edist.mp (hcol C) huvC hcC
      change (S[col C ⟨u, hu⟩] : ℕ∞) < G.edist u v
      refine hlt.trans_le ?_
      rw [edist_eq_sInf]
      exact le_sInf fun d ⟨p, hp⟩ ↦ hp ▸ edist_connectedComponent_le C p hu hv
    · rw [edist_eq_top_of_not_reachable hreach]
      exact ENat.natCast_lt_top _

end PackingColoringDecomp

/-! ### 3. Bridges to Bipartiteness, Distance Powers, and Subdivisions -/

section Bridges

variable {V : Type*}

private lemma one_lt_edist_iff_not_adj {G : SimpleGraph V} {u v : V} (huv : u ≠ v) :
    (1 : ℕ∞) < G.edist u v ↔ ¬ G.Adj u v := by
  rw [← not_le, edist_le_one_iff_adj_or_eq]
  simp [huv]

private lemma two_lt_edist_iff_not_graphPower_two_adj {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) :
    (2 : ℕ∞) < G.edist u v ↔ ¬ (G.graphPower 2).Adj u v := by
  rw [← not_le, graphPower_adj]
  simp [huv]

/-- A graph is bipartite if and only if it is `[1, 1]`-packing colorable. -/
theorem isBipartite_iff_isPackingColorable_one_one {G : SimpleGraph V} :
    G.IsBipartite ↔ G.IsPackingColorable [1, 1] := by
  have hrep : ([1, 1] : List ℕ) = List.replicate 2 1 := rfl
  rw [hrep, isPackingColorable_replicate_one_iff]

/-- The $k$-th distance power $G^{(k)}$ is bipartite if and only if $V$ admits a bipartition into
two $k$-distance-independent sets of $G$. -/
theorem graphPower_isBipartite_iff_exists_partition_isDistIndepSet {G : SimpleGraph V} {k : ℕ} :
    (G.graphPower k).IsBipartite ↔
      ∃ V₁ V₂ : Set V,
        Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧ G.IsDistIndepSet k V₁ ∧ G.IsDistIndepSet k V₂ := by
  constructor
  · rintro ⟨col⟩
    refine ⟨col ⁻¹' {0}, col ⁻¹' {1}, ?_, ?_, ?_, ?_⟩
    · exact Set.disjoint_left.mpr fun v hv₀ hv₁ ↦ by
        have h01 : (0 : Fin 2) = 1 := hv₀.symm.trans hv₁
        omega
    · ext v
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      rcases col v with ⟨_ | _ | n, hn⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    · rw [isDistIndepSet_def]
      intro u hu v hv _ hadj
      exact col.valid hadj (hu.trans hv.symm)
    · rw [isDistIndepSet_def]
      intro u hu v hv _ hadj
      exact col.valid hadj (hu.trans hv.symm)
  · rintro ⟨V₁, V₂, _, hcov, h₁, h₂⟩
    classical
    rw [isDistIndepSet_def] at h₁ h₂
    refine ⟨Coloring.mk (fun v ↦ if v ∈ V₁ then (0 : Fin 2) else 1) fun {u v} hadj hc ↦ ?_⟩
    have huv : u ≠ v := (G.graphPower k).ne_of_adj hadj
    by_cases hu : u ∈ V₁
    · have hv : v ∈ V₁ := by
        by_contra hv
        simp [hu, hv] at hc
      exact h₁ hu hv huv hadj
    · have hv : v ∉ V₁ := by
        intro hv
        simp [hu, hv] at hc
      have hu₂ : u ∈ V₂ := (Set.mem_union _ _ _).mp (hcov ▸ Set.mem_univ u) |>.resolve_left hu
      have hv₂ : v ∈ V₂ := (Set.mem_union _ _ _).mp (hcov ▸ Set.mem_univ v) |>.resolve_left hv
      exact h₂ hu₂ hv₂ huv hadj

/-- If $V$ admits a subset $S$ such that the induced subgraph $G[S]$ is bipartite and the induced
subgraph $G^{(2)}[S^{\mathrm{c}}]$ of the square $G^{(2)}$ is bipartite, then $G$ is
`[1, 1, 2, 2]`-packing colorable. -/
theorem isPackingColorable_of_isBipartite_induce_and_graphPower_two {G : SimpleGraph V}
    {S : Set V} (hS : (G.induce S).IsBipartite)
    (hSc : ((G.graphPower 2).induce Sᶜ).IsBipartite) :
    G.IsPackingColorable [1, 1, 2, 2] := by
  classical
  rcases hS with ⟨colS⟩
  rcases hSc with ⟨colSc⟩
  let c : V → Fin [1, 1, 2, 2].length := fun v ↦
    if hv : v ∈ S then ⟨(colS ⟨v, hv⟩).val, (colS ⟨v, hv⟩).isLt.trans (by decide)⟩
    else ⟨(colSc ⟨v, hv⟩).val + 2, by
      have h2 : (colSc ⟨v, hv⟩).val < 2 := (colSc ⟨v, hv⟩).isLt
      change (colSc ⟨v, hv⟩).val + 2 < 4
      omega⟩
  refine ⟨c, isPackingColoring_iff_edist.mpr fun u v huv hcol ↦ ?_⟩
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · have hval : (colS ⟨u, hu⟩).val = (colS ⟨v, hv⟩).val := by
      have := congrArg Fin.val hcol
      simpa [c, hu, hv] using this
    have hlt2 : (colS ⟨u, hu⟩).val < 2 := (colS ⟨u, hu⟩).isLt
    have hget : [1, 1, 2, 2][c u] = 1 := by
      rcases hcu : (colS ⟨u, hu⟩).val with _ | _ | k
      · simp [c, hu, hcu]
      · simp [c, hu, hcu]
      · omega
    rw [hget, Nat.cast_one]
    exact (one_lt_edist_iff_not_adj huv).mpr fun hadj ↦
      @Coloring.valid _ _ _ colS ⟨u, hu⟩ ⟨v, hv⟩ hadj (Fin.ext hval)
  · exfalso
    have hval := congrArg Fin.val hcol
    have hlt2 := (colS ⟨u, hu⟩).isLt
    simp only [c, hu, ↓reduceDIte, hv] at hval
    omega
  · exfalso
    have hval := congrArg Fin.val hcol
    have hlt2 := (colS ⟨v, hv⟩).isLt
    simp only [c, hu, ↓reduceDIte, hv] at hval
    omega
  · have hval : (colSc ⟨u, hu⟩).val = (colSc ⟨v, hv⟩).val := by
      have := congrArg Fin.val hcol
      simpa [c, hu, hv] using this
    have hlt2 : (colSc ⟨u, hu⟩).val < 2 := (colSc ⟨u, hu⟩).isLt
    have hget : [1, 1, 2, 2][c u] = 2 := by
      rcases hcu : (colSc ⟨u, hu⟩).val with _ | _ | k
      · simp [c, hu, hcu]
      · simp [c, hu, hcu]
      · omega
    rw [hget]
    exact (two_lt_edist_iff_not_graphPower_two_adj huv).mpr fun hadj ↦
      @Coloring.valid _ _ _ colSc ⟨u, hu⟩ ⟨v, hv⟩ hadj (Fin.ext hval)

/-- Gastineau--Togni's subdivision bound: any `[1, 1, 2, 2]`-packing colorable graph $G$ has
barycentric $1$-subdivision packing chromatic number $\chi_\rho(S(G)) \le 5$. -/
theorem packingChromaticNumber_barycentricSubdivision_le_five_of_isPackingColorable
    {G : SimpleGraph V} (h : G.IsPackingColorable [1, 1, 2, 2]) :
    G.barycentricSubdivision.packingChromaticNumber ≤ 5 := by
  rw [show (5 : ℕ∞) = ((5 : ℕ) : ℕ∞) from rfl, packingChromaticNumber_le_iff]
  rcases h with ⟨c, hc⟩
  rw [isPackingColoring_iff_edist] at hc
  have hlen5 : (List.range' 1 5).length = 5 := List.length_range'
  let col : V ⊕ G.edgeSet → Fin (List.range' 1 5).length
    | .inr _ => ⟨0, by rw [hlen5]; decide⟩
    | .inl v => ⟨(c v).val + 1, by
        have hlt4 : (c v).val < 4 := (c v).isLt
        rw [hlen5]
        omega⟩
  refine ⟨col, isPackingColoring_iff_edist.mpr fun x y hxy hcol ↦ ?_⟩
  cases x with
  | inr e₁ =>
    cases y with
    | inr e₂ =>
      have hget : (List.range' 1 5)[col (.inr e₁)] = 1 := by
        simp [col]
      rw [hget, Nat.cast_one]
      exact (one_lt_edist_iff_not_adj hxy).mpr
        (G.not_barycentricSubdivision_adj_inr_inr e₁ e₂)
    | inl v =>
      have hval := congrArg Fin.val hcol
      simp [col] at hval
  | inl u =>
    cases y with
    | inr e₂ =>
      have hval := congrArg Fin.val hcol
      simp [col] at hval
    | inl v =>
      have huv : u ≠ v := fun h' ↦ hxy (congrArg Sum.inl h')
      have hcuv : c u = c v := by
        apply Fin.ext
        have hval := congrArg Fin.val hcol
        simpa [col] using hval
      have hdist := hc huv hcuv
      have hmul : G.barycentricSubdivision.edist (.inl u) (.inl v) = 2 * G.edist u v :=
        G.barycentricSubdivision_edist_inl_inl u v
      rcases hcu : c u with ⟨_ | _ | _ | _ | i, hi⟩
      · have h1 : (1 : ℕ∞) < G.edist u v := by simpa [hcu] using hdist
        have h2 : (2 : ℕ∞) ≤ G.edist u v := by
          have h11 : (2 : ℕ∞) = (1 : ℕ∞) + 1 := rfl
          rwa [h11, ENat.add_one_le_iff (by simp)]
        have h4 : (4 : ℕ∞) ≤ G.barycentricSubdivision.edist (.inl u) (.inl v) := by
          rw [hmul]
          exact (by decide : (4 : ℕ∞) ≤ 2 * 2).trans (mul_le_mul_right h2 2)
        have hget : (List.range' 1 5)[col (.inl u)] = 2 := by
          simp [col, hcu]
        rw [hget]
        exact lt_of_lt_of_le (by decide : ((2 : ℕ) : ℕ∞) < 4) h4
      · have h1 : (1 : ℕ∞) < G.edist u v := by simpa [hcu] using hdist
        have h2 : (2 : ℕ∞) ≤ G.edist u v := by
          have h11 : (2 : ℕ∞) = (1 : ℕ∞) + 1 := rfl
          rwa [h11, ENat.add_one_le_iff (by simp)]
        have h4 : (4 : ℕ∞) ≤ G.barycentricSubdivision.edist (.inl u) (.inl v) := by
          rw [hmul]
          exact (by decide : (4 : ℕ∞) ≤ 2 * 2).trans (mul_le_mul_right h2 2)
        have hget : (List.range' 1 5)[col (.inl u)] = 3 := by
          simp [col, hcu]
        rw [hget]
        exact lt_of_lt_of_le (by decide : ((3 : ℕ) : ℕ∞) < 4) h4
      · have h2 : (2 : ℕ∞) < G.edist u v := by simpa [hcu] using hdist
        have h3 : (3 : ℕ∞) ≤ G.edist u v := by
          have h21 : (3 : ℕ∞) = (2 : ℕ∞) + 1 := rfl
          rwa [h21, ENat.add_one_le_iff (by simp)]
        have h6 : (6 : ℕ∞) ≤ G.barycentricSubdivision.edist (.inl u) (.inl v) := by
          rw [hmul]
          exact (by decide : (6 : ℕ∞) ≤ 2 * 3).trans (mul_le_mul_right h3 2)
        have hget : (List.range' 1 5)[col (.inl u)] = 4 := by
          simp [col, hcu]
        rw [hget]
        exact lt_of_lt_of_le (by decide : ((4 : ℕ) : ℕ∞) < 6) h6
      · have h2 : (2 : ℕ∞) < G.edist u v := by simpa [hcu] using hdist
        have h3 : (3 : ℕ∞) ≤ G.edist u v := by
          have h21 : (3 : ℕ∞) = (2 : ℕ∞) + 1 := rfl
          rwa [h21, ENat.add_one_le_iff (by simp)]
        have h6 : (6 : ℕ∞) ≤ G.barycentricSubdivision.edist (.inl u) (.inl v) := by
          rw [hmul]
          exact (by decide : (6 : ℕ∞) ≤ 2 * 3).trans (mul_le_mul_right h3 2)
        have hget : (List.range' 1 5)[col (.inl u)] = 5 := by
          simp [col, hcu]
        rw [hget]
        exact lt_of_lt_of_le (by decide : ((5 : ℕ) : ℕ∞) < 6) h6
      · change i + 4 < 4 at hi
        omega

end Bridges

/-! ### 4. Cycle Witnesses and the Petersen Obstruction -/

section PetersenObstruction

private def cycleFivePackingCol : Fin 5 → Fin [1, 1, 2].length
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩
  | ⟨3, _⟩ => ⟨1, by decide⟩
  | ⟨4, _⟩ => ⟨2, by decide⟩

private lemma cycleFivePackingCol_spec :
    ∀ u v : Fin 5, u ≠ v → cycleFivePackingCol u = cycleFivePackingCol v →
      [1, 1, 2][cycleFivePackingCol u] = 1 ∧ ¬ (u - v = 1 ∨ v - u = 1) := by
  decide

/-- The $5$-cycle $C_5$ is `[1, 1, 2]`-packing colorable. -/
theorem isPackingColorable_cycleGraph_five_one_one_two :
    (cycleGraph 5).IsPackingColorable [1, 1, 2] := by
  refine ⟨cycleFivePackingCol, isPackingColoring_iff_edist.mpr fun u v huv hcv ↦ ?_⟩
  rcases cycleFivePackingCol_spec u v huv hcv with ⟨hget, hdiff⟩
  rw [hget, Nat.cast_one]
  exact (one_lt_edist_iff_not_adj huv).mpr (by rwa [cycleGraph_adj])

/-- The $5$-cycle $C_5$ is not `[1, 1]`-packing colorable. -/
theorem not_isPackingColorable_cycleGraph_five_one_one :
    ¬ (cycleGraph 5).IsPackingColorable [1, 1] := by
  rw [← isBipartite_iff_isPackingColorable_one_one, ← oddGirth_eq_zero, oddGirth_cycleGraph_five]
  decide

private lemma not_isBipartite_induce_of_five_cycle {V : Type*} {G : SimpleGraph V}
    {U : Set V} {x₀ x₁ x₂ x₃ x₄ : V}
    (h₀ : x₀ ∈ U) (h₁ : x₁ ∈ U) (h₂ : x₂ ∈ U) (h₃ : x₃ ∈ U) (h₄ : x₄ ∈ U)
    (ha₀ : G.Adj x₀ x₁) (ha₁ : G.Adj x₁ x₂) (ha₂ : G.Adj x₂ x₃)
    (ha₃ : G.Adj x₃ x₄) (ha₄ : G.Adj x₄ x₀) :
    ¬ (G.induce U).IsBipartite := by
  rintro ⟨col⟩
  have hn₀ : (col ⟨x₀, h₀⟩).val ≠ (col ⟨x₁, h₁⟩).val :=
    fun h ↦ @Coloring.valid _ _ _ col ⟨x₀, h₀⟩ ⟨x₁, h₁⟩ ha₀ (Fin.ext h)
  have hn₁ : (col ⟨x₁, h₁⟩).val ≠ (col ⟨x₂, h₂⟩).val :=
    fun h ↦ @Coloring.valid _ _ _ col ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ha₁ (Fin.ext h)
  have hn₂ : (col ⟨x₂, h₂⟩).val ≠ (col ⟨x₃, h₃⟩).val :=
    fun h ↦ @Coloring.valid _ _ _ col ⟨x₂, h₂⟩ ⟨x₃, h₃⟩ ha₂ (Fin.ext h)
  have hn₃ : (col ⟨x₃, h₃⟩).val ≠ (col ⟨x₄, h₄⟩).val :=
    fun h ↦ @Coloring.valid _ _ _ col ⟨x₃, h₃⟩ ⟨x₄, h₄⟩ ha₃ (Fin.ext h)
  have hn₄ : (col ⟨x₄, h₄⟩).val ≠ (col ⟨x₀, h₀⟩).val :=
    fun h ↦ @Coloring.valid _ _ _ col ⟨x₄, h₄⟩ ⟨x₀, h₀⟩ ha₄ (Fin.ext h)
  have hb₀ := (col ⟨x₀, h₀⟩).isLt
  have hb₁ := (col ⟨x₁, h₁⟩).isLt
  have hb₂ := (col ⟨x₂, h₂⟩).isLt
  have hb₃ := (col ⟨x₃, h₃⟩).isLt
  have hb₄ := (col ⟨x₄, h₄⟩).isLt
  omega

private lemma edist_petersen_le_two (x y : ZMod 5 ⊕ ZMod 5) :
    (generalizedPetersenGraph 5 2).edist x y ≤ 2 := by
  have hconn : (generalizedPetersenGraph 5 2).Connected :=
    connected_generalizedPetersenGraph (by decide)
  have hdiam : (generalizedPetersenGraph 5 2).diam = 2 :=
    diam_generalizedPetersenGraph_five_two
  have hne : (generalizedPetersenGraph 5 2).ediam ≠ ⊤ :=
    ediam_ne_top_of_diam_ne_zero (by omega)
  have hd : (generalizedPetersenGraph 5 2).dist x y ≤ 2 :=
    (dist_le_diam hne).trans hdiam.le
  rw [← (hconn x y).coe_dist_eq_edist]
  exact_mod_cast hd

private lemma petersen_mixed_five_cycle (i : ZMod 5) {U : Set (ZMod 5 ⊕ ZMod 5)}
    (h₀ : Sum.inl (i + 1) ∈ U) (h₁ : Sum.inl (i + 2) ∈ U) (h₂ : Sum.inl (i + 3) ∈ U)
    (h₃ : Sum.inr (i + 3) ∈ U) (h₄ : Sum.inr (i + 1) ∈ U) :
    ¬ ((generalizedPetersenGraph 5 2).induce U).IsBipartite := by
  have ha₀ : (generalizedPetersenGraph 5 2).Adj (.inl (i + 1)) (.inl (i + 2)) := by
    have := generalizedPetersenGraph_adj_outer_add (k := 2) (by decide : 3 ≤ 5) (i + 1)
    rwa [add_assoc, (by decide : (1 : ZMod 5) + 1 = 2)] at this
  have ha₁ : (generalizedPetersenGraph 5 2).Adj (.inl (i + 2)) (.inl (i + 3)) := by
    have := generalizedPetersenGraph_adj_outer_add (k := 2) (by decide : 3 ≤ 5) (i + 2)
    rwa [add_assoc, (by decide : (2 : ZMod 5) + 1 = 3)] at this
  have ha₂ : (generalizedPetersenGraph 5 2).Adj (.inl (i + 3)) (.inr (i + 3)) :=
    generalizedPetersenGraph_adj_spoke (i + 3)
  have ha₃ : (generalizedPetersenGraph 5 2).Adj (.inr (i + 3)) (.inr (i + 1)) := by
    have := (generalizedPetersenGraph_adj_inner_add (n := 5) (k := 2) (by decide) (by decide)
      (i + 1)).symm
    rwa [add_assoc, (by decide : (1 : ZMod 5) + ((2 : ℕ) : ZMod 5) = 3)] at this
  have ha₄ : (generalizedPetersenGraph 5 2).Adj (.inr (i + 1)) (.inl (i + 1)) :=
    (generalizedPetersenGraph_adj_spoke (i + 1)).symm
  exact not_isBipartite_induce_of_five_cycle h₀ h₁ h₂ h₃ h₄ ha₀ ha₁ ha₂ ha₃ ha₄

private lemma not_isBipartite_petersen_compl_inl_inr (a b : ZMod 5) :
    ¬ ((generalizedPetersenGraph 5 2).induce {w | w ≠ .inl a ∧ w ≠ .inr b}).IsBipartite := by
  by_cases hb : b = a + 1 ∨ b = a + 3
  · refine petersen_mixed_five_cycle (a + 1) ⟨?_, by simp⟩ ⟨?_, by simp⟩ ⟨?_, by simp⟩
      ⟨by simp, ?_⟩ ⟨by simp, ?_⟩
    · intro h
      have h' : (2 : ZMod 5) = 0 := by
        have := Sum.inl.inj h
        rw [add_assoc, (by decide : (1 : ZMod 5) + 1 = 2), add_eq_left] at this
        exact this
      exact (by decide : (2 : ZMod 5) ≠ 0) h'
    · intro h
      have h' : (3 : ZMod 5) = 0 := by
        have := Sum.inl.inj h
        rw [add_assoc, (by decide : (1 : ZMod 5) + 2 = 3), add_eq_left] at this
        exact this
      exact (by decide : (3 : ZMod 5) ≠ 0) h'
    · intro h
      have h' : (4 : ZMod 5) = 0 := by
        have := Sum.inl.inj h
        rw [add_assoc, (by decide : (1 : ZMod 5) + 3 = 4), add_eq_left] at this
        exact this
      exact (by decide : (4 : ZMod 5) ≠ 0) h'
    · intro h
      have heq := Sum.inr.inj h
      rcases hb with rfl | rfl
      · rw [add_assoc, (by decide : (1 : ZMod 5) + 3 = 4)] at heq
        exact (by decide : (4 : ZMod 5) ≠ 1) (add_left_cancel heq)
      · rw [add_assoc, (by decide : (1 : ZMod 5) + 3 = 4)] at heq
        exact (by decide : (4 : ZMod 5) ≠ 3) (add_left_cancel heq)
    · intro h
      have heq := Sum.inr.inj h
      rcases hb with rfl | rfl
      · rw [add_assoc, (by decide : (1 : ZMod 5) + 1 = 2)] at heq
        exact (by decide : (2 : ZMod 5) ≠ 1) (add_left_cancel heq)
      · rw [add_assoc, (by decide : (1 : ZMod 5) + 1 = 2)] at heq
        exact (by decide : (2 : ZMod 5) ≠ 3) (add_left_cancel heq)
  · push Not at hb
    refine petersen_mixed_five_cycle a ⟨?_, by simp⟩ ⟨?_, by simp⟩ ⟨?_, by simp⟩
      ⟨by simp, ?_⟩ ⟨by simp, ?_⟩
    · intro h
      exact (by decide : (1 : ZMod 5) ≠ 0) (add_eq_left.mp (Sum.inl.inj h))
    · intro h
      exact (by decide : (2 : ZMod 5) ≠ 0) (add_eq_left.mp (Sum.inl.inj h))
    · intro h
      exact (by decide : (3 : ZMod 5) ≠ 0) (add_eq_left.mp (Sum.inl.inj h))
    · exact fun h ↦ hb.2 (Sum.inr.inj h).symm
    · exact fun h ↦ hb.1 (Sum.inr.inj h).symm

private lemma not_isBipartite_petersen_compl_pair (u v : ZMod 5 ⊕ ZMod 5) :
    ¬ ((generalizedPetersenGraph 5 2).induce {w | w ≠ u ∧ w ≠ v}).IsBipartite := by
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      refine not_isBipartite_induce_of_five_cycle
        (x₀ := .inr 0) (x₁ := .inr 2) (x₂ := .inr 4) (x₃ := .inr 1) (x₄ := .inr 3)
        (by simp) (by simp) (by simp) (by simp) (by simp) ?_ ?_ ?_ ?_ ?_
      all_goals
        rw [generalizedPetersenGraph_adj_inr_inr]
        decide
    | inr b =>
      exact not_isBipartite_petersen_compl_inl_inr a b
  | inr b =>
    cases v with
    | inl a =>
      have hset : ({w : ZMod 5 ⊕ ZMod 5 | w ≠ .inr b ∧ w ≠ .inl a} : Set _) =
          {w | w ≠ .inl a ∧ w ≠ .inr b} := by
        ext w
        exact and_comm
      rw [hset]
      exact not_isBipartite_petersen_compl_inl_inr a b
    | inr a =>
      refine not_isBipartite_induce_of_five_cycle
        (x₀ := .inl 0) (x₁ := .inl 1) (x₂ := .inl 2) (x₃ := .inl 3) (x₄ := .inl 4)
        (by simp) (by simp) (by simp) (by simp) (by simp) ?_ ?_ ?_ ?_ ?_
      all_goals
        rw [generalizedPetersenGraph_adj_inl_inl]
        decide

/-- The Petersen graph $\mathrm{GP}(5, 2)$ is not `[1, 1, 2, 2]`-packing colorable. -/
theorem not_isPackingColorable_generalizedPetersenGraph_five_two :
    ¬ (generalizedPetersenGraph 5 2).IsPackingColorable [1, 1, 2, 2] := by
  rintro ⟨c, hc⟩
  rw [isPackingColoring_iff_edist] at hc
  let P := generalizedPetersenGraph 5 2
  have hsub2 : ∃ u : ZMod 5 ⊕ ZMod 5, ∀ w, c w = ⟨2, by decide⟩ → w = u := by
    by_cases hex : ∃ u, c u = ⟨2, by decide⟩
    · rcases hex with ⟨u, hu⟩
      refine ⟨u, fun w hw ↦ ?_⟩
      by_contra hwu
      have hlt := hc hwu (hw.trans hu.symm)
      have hget : [1, 1, 2, 2][c w] = 2 := by simp [hw]
      rw [hget] at hlt
      exact absurd (lt_of_lt_of_le hlt (edist_petersen_le_two w u)) (by decide)
    · exact ⟨.inl 0, fun w hw ↦ False.elim (hex ⟨w, hw⟩)⟩
  have hsub3 : ∃ v : ZMod 5 ⊕ ZMod 5, ∀ w, c w = ⟨3, by decide⟩ → w = v := by
    by_cases hex : ∃ v, c v = ⟨3, by decide⟩
    · rcases hex with ⟨v, hv⟩
      refine ⟨v, fun w hw ↦ ?_⟩
      by_contra hwv
      have hlt := hc hwv (hw.trans hv.symm)
      have hget : [1, 1, 2, 2][c w] = 2 := by simp [hw]
      rw [hget] at hlt
      exact absurd (lt_of_lt_of_le hlt (edist_petersen_le_two w v)) (by decide)
    · exact ⟨.inl 0, fun w hw ↦ False.elim (hex ⟨w, hw⟩)⟩
  rcases hsub2 with ⟨u, hu⟩
  rcases hsub3 with ⟨v, hv⟩
  let U : Set (ZMod 5 ⊕ ZMod 5) := {w | w ≠ u ∧ w ≠ v}
  have hbip : (P.induce U).IsBipartite := by
    refine ⟨Coloring.mk (fun w ↦ if (c w.1).val = 0 then 0 else 1) fun {x y} hadj hcol ↦ ?_⟩
    have hx2 : (c x.1).val ≠ 2 := fun h ↦ x.2.1 (hu x.1 (Fin.ext h))
    have hx3 : (c x.1).val ≠ 3 := fun h ↦ x.2.2 (hv x.1 (Fin.ext h))
    have hy2 : (c y.1).val ≠ 2 := fun h ↦ y.2.1 (hu y.1 (Fin.ext h))
    have hy3 : (c y.1).val ≠ 3 := fun h ↦ y.2.2 (hv y.1 (Fin.ext h))
    have hcx : (c x.1).val = 0 ∨ (c x.1).val = 1 := by
      have hlt4 : (c x.1).val < 4 := (c x.1).isLt
      omega
    have hcy : (c y.1).val = 0 ∨ (c y.1).val = 1 := by
      have hlt4 : (c y.1).val < 4 := (c y.1).isLt
      omega
    have hcxy : c x.1 = c y.1 := by
      apply Fin.ext
      rcases hcx with hx0 | hx1 <;> rcases hcy with hy0 | hy1
      · exact hx0.trans hy0.symm
      · simp [hx0, hy1] at hcol
      · simp [hx1, hy0] at hcol
      · exact hx1.trans hy1.symm
    have hxy : x.1 ≠ y.1 := P.ne_of_adj hadj
    have hlt := hc hxy hcxy
    have hget : [1, 1, 2, 2][c x.1] = 1 := by
      rcases hcx with hx0 | hx1
      · have hx' : c x.1 = ⟨0, by decide⟩ := Fin.ext hx0
        simp [hx']
      · have hx' : c x.1 = ⟨1, by decide⟩ := Fin.ext hx1
        simp [hx']
    rw [hget, Nat.cast_one] at hlt
    exact (one_lt_edist_iff_not_adj hxy).mp hlt hadj
  exact not_isBipartite_petersen_compl_pair u v hbip

end PetersenObstruction

end SimpleGraph
