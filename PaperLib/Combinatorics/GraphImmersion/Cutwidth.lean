module

public import PaperLib.Combinatorics.GraphImmersion.Multigraph
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth

import Mathlib.Data.Finset.Sort
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

/-!
# Multigraph Edge-Degree, Cutwidth, Pathwidth Comparison, and Canonical Families

Develops edge-degree (`Graph.edgeDegree`), cutwidth (`Graph.HasCutwidthLe`, `Graph.cutwidth`),
simple-graph pathwidth bounds, and canonical multigraph families on `Graph α β` and
`Graph.FinLooplessGraph`:

1. **Edge-degree (`Graph.edgeDegree`)**: `Δᵉ(G) = sSup {G.incidenceCount v | v ∈ V(G)}`,
   `edgeDegree_le_iff`, isomorphism invariance (`Iso.edgeDegree_eq`), immersion monotonicity
   (`HasImmersion.edgeDegree_le`), and equality with `SimpleGraph.maxDegree` under
   `Graph.ofSimpleGraph`.
2. **Cutwidth (`Graph.HasCutwidthLe`, `Graph.cutwidth`)**: prefix cut sets `Graph.prefixCutSet`,
   cutwidth existence, isomorphism invariance (`Iso.cutwidth_eq`), immersion monotonicity
   (`HasImmersion.cutwidth_le`), and the loopless inequality `G.edgeDegree ≤ 2 * G.cutwidth`.
3. **Simple-graph pathwidth bridge**: `G.pathwidth ≤ (Graph.ofSimpleGraph G).cutwidth` and
   `(Graph.ofSimpleGraph G).cutwidth ≤ (G.pathwidth + 1) * G.maxDegree`.
4. **Canonical multigraph families and witnesses**: `Graph.bananaFinGraph` (`θ_k`),
   `Graph.starGraph` / `Graph.starFinGraph` (`K_{1,k}`), exact formulas for `edgeDegree` and
   `cutwidth`, sharpness of `edgeDegree ≤ 2 * cutwidth` on `starFinGraph (2 * m)`,
   incomparability of `starFinGraph 2` and `bananaFinGraph 2`, and concrete edge lifting.

## Main declarations

* `Graph.edgeDegree`, `Graph.edgeDegree_le_iff`, `Graph.Iso.edgeDegree_eq`,
  `Graph.HasImmersion.edgeDegree_le`, `Graph.edgeDegree_ofSimpleGraph`.
* `Graph.prefixCutSet`, `Graph.HasCutwidthLe`, `Graph.cutwidth`, `Graph.Iso.cutwidth_eq`,
  `Graph.HasImmersion.cutwidth_le`, `Graph.edgeDegree_le_two_mul_cutwidth`.
* `SimpleGraph.pathwidth_le_cutwidth_ofSimpleGraph`,
  `SimpleGraph.cutwidth_ofSimpleGraph_le_pathwidth_add_one_mul_maxDegree`.
* `Graph.bananaFinGraph`, `Graph.edgeDegree_bananaFinGraph`, `Graph.cutwidth_bananaFinGraph`,
  `Graph.bananaFinGraph_hasImmersion_iff`.
* `Graph.starGraph`, `Graph.starFinGraph`, `Graph.edgeDegree_starGraph`,
  `Graph.cutwidth_starGraph`, `Graph.edgeDegree_starFinGraph_two_mul`,
  `Graph.incomparable_starFinGraph_two_bananaFinGraph_two`,
  `Graph.exists_liftEdges_starFinGraph_two`.
-/

@[expose] public section

open Set
open scoped Graph Sym2

namespace Graph

/-! ### Section 1: Edge-Degree (`Graph.edgeDegree`) -/

section EdgeDegree

variable {α β α' β' : Type*}

/-- Maximum vertex incidence count `Δᵉ(G) = sSup {G.incidenceCount v | v ∈ V(G)}` (returning `0`
when `V(G) = ∅`). -/
noncomputable def edgeDegree (G : Graph α β) : ℕ := sSup (G.incidenceCount '' V(G))

theorem edgeDegree_def (G : Graph α β) : G.edgeDegree = sSup (G.incidenceCount '' V(G)) := rfl

private lemma nat_sSup_le_of_forall {s : Set ℕ} {k : ℕ} (h : ∀ a ∈ s, a ≤ k) : sSup s ≤ k := by
  by_cases hs : s.Nonempty
  · exact csSup_le hs h
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, csSup_empty]; exact Nat.zero_le k

/-- Every actual vertex of a finite-vertex multigraph has incidence count at most `G.edgeDegree`. -/
theorem incidenceCount_le_edgeDegree {G : Graph α β} [Finite V(G)] {v : α} (hv : v ∈ V(G)) :
    G.incidenceCount v ≤ G.edgeDegree :=
  le_csSup ((Set.finite_coe_iff.mp inferInstance).image G.incidenceCount).bddAbove ⟨v, hv, rfl⟩

/-- Characterization of `G.edgeDegree ≤ k` on a finite-vertex multigraph. -/
theorem edgeDegree_le_iff {G : Graph α β} [Finite V(G)] {k : ℕ} :
    G.edgeDegree ≤ k ↔ ∀ v ∈ V(G), G.incidenceCount v ≤ k :=
  ⟨fun h v hv ↦ (incidenceCount_le_edgeDegree hv).trans h, fun h ↦ by
    rw [edgeDegree_def]
    exact nat_sSup_le_of_forall fun _ hx ↦ by rcases hx with ⟨v, hv, rfl⟩; exact h v hv⟩

@[simp] theorem edgeDegree_noEdge (S : Set α) : (Graph.noEdge S β).edgeDegree = 0 :=
  Nat.le_zero.mp (nat_sSup_le_of_forall fun _ ⟨v, _, h⟩ ↦ by
    simpa [incidenceCount_noEdge] using h.symm)

/-- Multigraph isomorphisms preserve `Graph.edgeDegree`. -/
theorem Iso.edgeDegree_eq {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) :
    G.edgeDegree = H.edgeDegree := by
  have himg : G.incidenceCount '' V(G) = H.incidenceCount '' V(H) := by
    ext n; simp only [Set.mem_image]
    refine ⟨fun ⟨v, hv, hvn⟩ ↦ ⟨(Φ.vertexEquiv ⟨v, hv⟩).1, (Φ.vertexEquiv ⟨v, hv⟩).2, ?_⟩,
      fun ⟨w, hw, hwn⟩ ↦ ⟨(Φ.vertexEquiv.symm ⟨w, hw⟩).1, (Φ.vertexEquiv.symm ⟨w, hw⟩).2, ?_⟩⟩
    · rw [← hvn, incidenceCount_def, incidenceCount_def]
      exact (Set.ncard_congr' (Φ.incidenceSetEquiv ⟨v, hv⟩)).symm
    · rw [← hwn, incidenceCount_def, incidenceCount_def]
      simpa using (Set.ncard_congr' (Φ.symm.incidenceSetEquiv ⟨w, hw⟩)).symm
  rw [edgeDegree_def, edgeDegree_def, himg]

/-- Immersion monotonicity of `Graph.edgeDegree`. -/
theorem HasImmersion.edgeDegree_le {H : Graph α β} {G : Graph α' β'}
    [H.Loopless] [Finite V(H)] [Finite V(G)] [Finite E(G)] (h : G.HasImmersion H) :
    H.edgeDegree ≤ G.edgeDegree := by
  obtain ⟨f, hf⟩ := h; rw [edgeDegree_le_iff]
  exact fun v hv ↦ (hf.incidenceCount_le ⟨v, hv⟩).trans (incidenceCount_le_edgeDegree (f ⟨v, hv⟩).2)

/-- On `Graph.ofSimpleGraph G`, `edgeDegree` equals `G.maxDegree`. -/
@[simp] theorem edgeDegree_ofSimpleGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (Graph.ofSimpleGraph G).edgeDegree = G.maxDegree := by
  apply le_antisymm
  · rw [edgeDegree_le_iff]; intro v _; rw [incidenceCount_ofSimpleGraph]
    exact G.degree_le_maxDegree v
  · by_cases hne : Nonempty V
    · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      rw [hv, ← incidenceCount_ofSimpleGraph]; exact incidenceCount_le_edgeDegree (Set.mem_univ v)
    · have : IsEmpty V := not_nonempty_iff.mp hne; simp [SimpleGraph.maxDegree]

end EdgeDegree

/-! ### Section 2: Prefix Cuts and Cutwidth (`Graph.HasCutwidthLe`, `Graph.cutwidth`) -/

section CutwidthSec

variable {α β α' β' : Type*}

/-- Prefix vertex subset `{ (σ j).1 | j.val < i }` associated to a linear ordering `σ`. -/
def prefixCutSet {G : Graph α β} {n : ℕ} (σ : Fin n ≃ V(G)) (i : ℕ) : Set α :=
  {x : α | ∃ j : Fin n, j.val < i ∧ (σ j).1 = x}

theorem prefixCutSet_def {G : Graph α β} {n : ℕ} (σ : Fin n ≃ V(G)) (i : ℕ) :
    prefixCutSet σ i = {x : α | ∃ j : Fin n, j.val < i ∧ (σ j).1 = x} := rfl

@[simp, grind =] theorem mem_prefixCutSet_iff {G : Graph α β} {n : ℕ} (σ : Fin n ≃ V(G))
    (i : ℕ) (x : α) : x ∈ prefixCutSet σ i ↔ ∃ j : Fin n, j.val < i ∧ (σ j).1 = x := Iff.rfl

theorem mem_prefixCutSet_coe_iff {G : Graph α β} {n : ℕ} (σ : Fin n ≃ V(G)) (i : ℕ)
    (x : V(G)) : x.1 ∈ prefixCutSet σ i ↔ (σ.symm x).val < i :=
  ⟨fun ⟨j, hj, hjx⟩ ↦ by rwa [← (Equiv.eq_symm_apply σ).mpr (Subtype.ext hjx)],
   fun h ↦ ⟨σ.symm x, h, congrArg Subtype.val (σ.apply_symm_apply x)⟩⟩

@[simp] theorem prefixCutSet_zero {G : Graph α β} {n : ℕ} (σ : Fin n ≃ V(G)) :
    prefixCutSet σ 0 = ∅ := by ext x; simp

theorem prefixCutSet_subset_vertexSet {G : Graph α β} {n : ℕ} (σ : Fin n ≃ V(G)) (i : ℕ) :
    prefixCutSet σ i ⊆ V(G) := by rintro x ⟨j, _, rfl⟩; exact (σ j).2

theorem prefixCutSet_eq_vertexSet_of_le {G : Graph α β} {n : ℕ} (σ : Fin n ≃ V(G))
    {i : ℕ} (hi : n ≤ i) : prefixCutSet σ i = V(G) :=
  Subset.antisymm (prefixCutSet_subset_vertexSet σ i) fun x hx ↦
    ⟨σ.symm ⟨x, hx⟩, (σ.symm ⟨x, hx⟩).isLt.trans_le hi,
      congrArg Subtype.val (σ.apply_symm_apply ⟨x, hx⟩)⟩

theorem edgeCut_prefixCutSet_zero (G : Graph α β) {n : ℕ} (σ : Fin n ≃ V(G)) :
    G.edgeCut (prefixCutSet σ 0) = ∅ := by ext e; simp

@[simp] theorem edgeCut_prefixCutSet_of_le (G : Graph α β) {n : ℕ} (σ : Fin n ≃ V(G))
    {i : ℕ} (hi : n ≤ i) : G.edgeCut (prefixCutSet σ i) = ∅ := by
  rw [prefixCutSet_eq_vertexSet_of_le σ hi]; ext e
  simp only [mem_edgeCut_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  exact fun _ _ h _ hv ↦ hv h.right_mem

/-- A multigraph `G` *has cutwidth at most `k`* if there exists a linear ordering
`σ : Fin (Nat.card V(G)) ≃ V(G)` whose every prefix cut is finite of cardinality at most `k`. -/
def HasCutwidthLe (G : Graph α β) (k : ℕ) : Prop :=
  ∃ σ : Fin (Nat.card V(G)) ≃ V(G),
    ∀ i : ℕ, (G.edgeCut (prefixCutSet σ i)).Finite ∧ (G.edgeCut (prefixCutSet σ i)).ncard ≤ k

theorem hasCutwidthLe_def (G : Graph α β) (k : ℕ) : G.HasCutwidthLe k =
    ∃ σ : Fin (Nat.card V(G)) ≃ V(G),
      ∀ i : ℕ, (G.edgeCut (prefixCutSet σ i)).Finite ∧ (G.edgeCut (prefixCutSet σ i)).ncard ≤ k :=
  rfl

@[grind =] theorem hasCutwidthLe_iff {G : Graph α β} {k : ℕ} : G.HasCutwidthLe k ↔
    ∃ σ : Fin (Nat.card V(G)) ≃ V(G),
      ∀ i : ℕ, (G.edgeCut (prefixCutSet σ i)).Finite ∧ (G.edgeCut (prefixCutSet σ i)).ncard ≤ k :=
  Iff.rfl

/-- On multigraphs with `[Finite E(G)]`, cut finiteness is automatic in `Graph.HasCutwidthLe`. -/
theorem hasCutwidthLe_iff_of_finite {G : Graph α β} [Finite E(G)] {k : ℕ} :
    G.HasCutwidthLe k ↔ ∃ σ : Fin (Nat.card V(G)) ≃ V(G),
      ∀ i : ℕ, (G.edgeCut (prefixCutSet σ i)).ncard ≤ k :=
  ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ, fun i ↦ (hσ i).2⟩, fun ⟨σ, hσ⟩ ↦ ⟨σ, fun i ↦
    ⟨(Set.finite_coe_iff.mp inferInstance).subset G.edgeCut_subset_edgeSet, hσ i⟩⟩⟩

/-- Monotonicity of `Graph.HasCutwidthLe` in the width bound `k`. -/
theorem HasCutwidthLe.mono {G : Graph α β} {k l : ℕ} (h : G.HasCutwidthLe k) (hkl : k ≤ l) :
    G.HasCutwidthLe l := let ⟨σ, hσ⟩ := h; ⟨σ, fun i ↦ ⟨(hσ i).1, (hσ i).2.trans hkl⟩⟩

/-- Spanning-subgraph antitonicity of `Graph.HasCutwidthLe` when vertex sets agree. -/
theorem HasCutwidthLe.anti_of_vertexSet_eq {G₁ G₂ : Graph α β} (hle : G₁ ≤ G₂)
    (hV : V(G₁) = V(G₂)) {k : ℕ} (h : G₂.HasCutwidthLe k) : G₁.HasCutwidthLe k := by
  obtain ⟨σ, hσ⟩ := h
  let eV : V(G₂) ≃ V(G₁) := Equiv.subtypeEquivRight fun _ ↦ by rw [hV]
  let σ' : Fin (Nat.card V(G₁)) ≃ V(G₁) :=
    (Fin.castOrderIso (Nat.card_congr eV).symm).toEquiv.trans (σ.trans eV)
  refine ⟨σ', fun i ↦ ?_⟩
  have hcut_eq : prefixCutSet σ' i = prefixCutSet σ i := by
    ext x; by_cases hx : x ∈ V(G₁)
    · change (⟨x, hx⟩ : V(G₁)).1 ∈ prefixCutSet σ' i ↔ (eV.symm ⟨x, hx⟩).1 ∈ prefixCutSet σ i
      rw [mem_prefixCutSet_coe_iff, mem_prefixCutSet_coe_iff]; rfl
    · exact iff_of_false (fun hm ↦ hx (prefixCutSet_subset_vertexSet σ' i hm))
        (fun hm ↦ hx (hV.symm ▸ prefixCutSet_subset_vertexSet σ i hm))
  rw [hcut_eq, hle.edgeCut_eq_inter]
  exact ⟨(hσ i).1.inter_of_right _,
    (Set.ncard_le_ncard Set.inter_subset_right (hσ i).1).trans (hσ i).2⟩

private lemma Iso.hasCutwidthLe_imp {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) {k : ℕ}
    (h : G.HasCutwidthLe k) : H.HasCutwidthLe k := by
  obtain ⟨σ, hσ⟩ := h
  let σ' : Fin (Nat.card V(H)) ≃ V(H) :=
    (Fin.castOrderIso (Nat.card_congr Φ.vertexEquiv).symm).toEquiv.trans (σ.trans Φ.vertexEquiv)
  refine ⟨σ', fun i ↦ ?_⟩
  have hset : prefixCutSet σ' i = Φ.mapVertexSet (prefixCutSet σ i) := by
    ext y; by_cases hy : y ∈ V(H)
    · change (⟨y, hy⟩ : V(H)).1 ∈ prefixCutSet σ' i ↔ (⟨y, hy⟩ : V(H)).1 ∈ Φ.mapVertexSet _
      rw [Φ.mem_mapVertexSet_iff, mem_prefixCutSet_coe_iff, mem_prefixCutSet_coe_iff]; rfl
    · exact iff_of_false (fun hm ↦ hy (prefixCutSet_subset_vertexSet σ' i hm))
        (fun hm ↦ hy (Φ.mapVertexSet_subset_vertexSet _ hm))
  rw [hset, ← Φ.mapEdgeSet_edgeCut]
  let eCut : G.edgeCut (prefixCutSet σ i) ≃ Φ.mapEdgeSet (G.edgeCut (prefixCutSet σ i)) :=
    { toFun := fun e ↦ ⟨(Φ.edgeEquiv ⟨e.1, G.edgeCut_subset_edgeSet e.2⟩).1,
        by rw [Φ.mem_mapEdgeSet_iff]; simpa using e.2⟩
      invFun := fun e ↦ ⟨(Φ.edgeEquiv.symm ⟨e.1, Φ.mapEdgeSet_subset_edgeSet _ e.2⟩).1,
        (Φ.mem_mapEdgeSet_iff _ ⟨e.1, Φ.mapEdgeSet_subset_edgeSet _ e.2⟩).mp e.2⟩
      left_inv := fun e ↦ by ext; simp
      right_inv := fun e ↦ by ext; simp }
  have _ : Finite (G.edgeCut (prefixCutSet σ i)) := (hσ i).1.to_subtype
  refine ⟨Set.finite_coe_iff.mp (Finite.of_equiv _ eCut), ?_⟩
  rw [← Set.ncard_congr' eCut]; exact (hσ i).2

/-- Multigraph isomorphism invariance of `Graph.HasCutwidthLe`. -/
theorem Iso.hasCutwidthLe_iff {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) {k : ℕ} :
    G.HasCutwidthLe k ↔ H.HasCutwidthLe k := ⟨Φ.hasCutwidthLe_imp, Φ.symm.hasCutwidthLe_imp⟩

private noncomputable def sortOrderByKey {W : Type*} [Fintype W] (key : W → ℕ)
    (hkey : Function.Injective key) :
    {τ : Fin (Nat.card W) ≃ W // ∀ a b : Fin (Nat.card W), a ≤ b → key (τ a) ≤ key (τ b)} := by
  classical
  let S : Finset ℕ := Finset.univ.image key
  have hScard : S.card = Nat.card W := by
    rw [Finset.card_image_of_injective _ hkey, Finset.card_univ, Nat.card_eq_fintype_card]
  let eS : Fin (Nat.card W) ≃o S := S.orderIsoOfFin hScard
  let eWS : W ≃ S :=
    { toFun := fun u ↦ ⟨key u, Finset.mem_image_of_mem key (Finset.mem_univ u)⟩
      invFun := fun s ↦ (Finset.mem_image.mp s.2).choose
      left_inv := fun u ↦ hkey (Finset.mem_image.mp
        (Finset.mem_image_of_mem key (Finset.mem_univ u))).choose_spec.2
      right_inv := fun s ↦ Subtype.ext (Finset.mem_image.mp s.2).choose_spec.2 }
  let τ : Fin (Nat.card W) ≃ W := eS.toEquiv.trans eWS.symm
  refine ⟨τ, fun a b hab ↦ ?_⟩
  have hτ_key (j : Fin (Nat.card W)) : key (τ j) = (eS j).1 := by
    dsimp only [τ, Equiv.trans_apply, OrderIso.coe_toEquiv]
    exact (Finset.mem_image.mp (eS j).2).choose_spec.2
  rw [hτ_key a, hτ_key b]; exact Subtype.coe_le_coe.mpr (eS.monotone hab)

/-- Immersion monotonicity of `Graph.HasCutwidthLe`. -/
theorem HasImmersion.hasCutwidthLe {H : Graph α β} {G : Graph α' β'}
    (h : G.HasImmersion H) {k : ℕ} (hG : G.HasCutwidthLe k) : H.HasCutwidthLe k := by
  classical
  obtain ⟨f, hf_inj, P, _, _, hP_disj⟩ := h; obtain ⟨σ, hσ⟩ := hG
  have _ : Finite V(G) := Finite.of_equiv _ σ; have _ : Finite V(H) := Finite.of_injective f hf_inj
  have _ : Fintype V(H) := Fintype.ofFinite V(H)
  let pos : V(H) → ℕ := fun u ↦ (σ.symm (f u)).val
  have hpos_inj : Function.Injective pos := fun _ _ huv ↦ hf_inj (σ.symm.injective (Fin.ext huv))
  obtain ⟨τ, hτ_mono⟩ := sortOrderByKey pos hpos_inj
  refine ⟨τ, fun i ↦ ?_⟩
  by_cases hin : Nat.card V(H) ≤ i
  · rw [edgeCut_prefixCutSet_of_le H τ hin]; exact ⟨Set.finite_empty, by simp⟩
  let i₀ : Fin (Nat.card V(H)) := ⟨i, Nat.lt_of_not_le hin⟩; let m : ℕ := pos (τ i₀)
  have hτ_strict {a b : Fin (Nat.card V(H))} (hlt : a < b) : pos (τ a) < pos (τ b) :=
    lt_of_le_of_ne (hτ_mono a b hlt.le) fun heq ↦ hlt.ne (τ.injective (hpos_inj heq))
  have hcut_ex : ∀ e : H.edgeCut (prefixCutSet τ i), ∃ d : G.edgeCut (prefixCutSet σ m),
      ∃ (u v : V(H)) (huv : H.IsLink e.1 u.1 v.1), d.1 ∈ (P ⟨e.1, huv.edge_mem⟩ u v huv).edges :=
    fun e ↦ by
      obtain ⟨u, v, huv, hu, hv⟩ := mem_edgeCut_iff.mp e.2
      let u' : V(H) := ⟨u, huv.left_mem⟩; let v' : V(H) := ⟨v, huv.right_mem⟩
      have hu_lt : τ.symm u' < i₀ := (mem_prefixCutSet_coe_iff τ i u').mp hu
      have hv_ge : i₀ ≤ τ.symm v' := not_lt.mp (mt (mem_prefixCutSet_coe_iff τ i v').mpr hv)
      have hfu : (f u').1 ∈ prefixCutSet σ m := by
        rw [mem_prefixCutSet_coe_iff]
        have h1 := hτ_strict hu_lt; rwa [Equiv.apply_symm_apply] at h1
      have hfv : (f v').1 ∉ prefixCutSet σ m := by
        rw [mem_prefixCutSet_coe_iff]; intro hlt
        have hm := hτ_mono i₀ (τ.symm v') hv_ge; rw [Equiv.apply_symm_apply] at hm
        exact absurd (lt_of_lt_of_le hlt hm) (lt_irrefl _)
      obtain ⟨d, hdm, hdc⟩ :=
        (P ⟨e.1, huv.edge_mem⟩ u' v' huv).exists_mem_edges_mem_edgeCut hfu hfv
      exact ⟨⟨d, hdc⟩, u', v', huv, hdm⟩
  let hcut_sub := fun e ↦ (hcut_ex e).choose
  have hcut_inj : Function.Injective hcut_sub := fun e₁ e₂ heq ↦ by
    by_contra hne
    obtain ⟨u₁, v₁, h₁, hd₁⟩ := (hcut_ex e₁).choose_spec
    obtain ⟨u₂, v₂, h₂, hd₂⟩ := (hcut_ex e₂).choose_spec
    have he_ne : (⟨e₁.1, h₁.edge_mem⟩ : E(H)) ≠ ⟨e₂.1, h₂.edge_mem⟩ :=
      fun he ↦ hne (Subtype.ext (Subtype.mk.inj he))
    have hval : (hcut_ex e₁).choose.1 = (hcut_ex e₂).choose.1 := congrArg Subtype.val heq
    rw [hval] at hd₁; exact hP_disj _ _ he_ne _ _ _ _ _ _ hd₁ hd₂
  have _ : Finite (G.edgeCut (prefixCutSet σ m)) := (hσ m).1.to_subtype
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective hcut_sub hcut_inj), ?_⟩
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective hcut_sub hcut_inj).trans
    (by rw [Nat.card_coe_set_eq]; exact (hσ m).2)

/-- Every finite multigraph `G` has cutwidth at most `E(G).ncard`. -/
theorem hasCutwidthLe_ncard_edgeSet (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    G.HasCutwidthLe E(G).ncard :=
  ⟨(Finite.equivFin V(G)).symm, fun _ ↦
    ⟨(Set.finite_coe_iff.mp inferInstance).subset G.edgeCut_subset_edgeSet,
      Set.ncard_le_ncard G.edgeCut_subset_edgeSet (Set.finite_coe_iff.mp inferInstance)⟩⟩

/-- The cutwidth `G.cutwidth` of a finite multigraph `G`. -/
@[nolint unusedArguments] noncomputable def cutwidth (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    ℕ := sInf {k : ℕ | G.HasCutwidthLe k}

@[nolint unusedArguments] theorem cutwidth_def (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    G.cutwidth = sInf {k : ℕ | G.HasCutwidthLe k} := rfl

/-- Every finite multigraph achieves a linear layout of cutwidth at most `G.cutwidth`. -/
theorem hasCutwidthLe_cutwidth (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    G.HasCutwidthLe G.cutwidth :=
  Nat.sInf_mem (s := {k : ℕ | G.HasCutwidthLe k}) ⟨E(G).ncard, G.hasCutwidthLe_ncard_edgeSet⟩

@[simp, grind =] theorem cutwidth_le_iff {G : Graph α β} [Finite V(G)] [Finite E(G)] {k : ℕ} :
    G.cutwidth ≤ k ↔ G.HasCutwidthLe k := ⟨G.hasCutwidthLe_cutwidth.mono, fun hk ↦ Nat.sInf_le hk⟩

/-- Every finite multigraph satisfies `G.cutwidth ≤ E(G).ncard`. -/
theorem cutwidth_le_ncard_edgeSet (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    G.cutwidth ≤ E(G).ncard := cutwidth_le_iff.mpr G.hasCutwidthLe_ncard_edgeSet

/-- Multigraph isomorphism invariance of `Graph.cutwidth`. -/
theorem Iso.cutwidth_eq {G : Graph α β} {H : Graph α' β'}
    [Finite V(G)] [Finite V(H)] [Finite E(G)] [Finite E(H)] (Φ : G.Iso H) :
    G.cutwidth = H.cutwidth :=
  le_antisymm (cutwidth_le_iff.mpr (Φ.hasCutwidthLe_iff.mpr H.hasCutwidthLe_cutwidth))
    (cutwidth_le_iff.mpr (Φ.hasCutwidthLe_iff.mp G.hasCutwidthLe_cutwidth))

/-- Immersion monotonicity of `Graph.cutwidth`. -/
theorem HasImmersion.cutwidth_le {H : Graph α β} {G : Graph α' β'}
    [Finite V(H)] [Finite V(G)] [Finite E(H)] [Finite E(G)] (h : G.HasImmersion H) :
    H.cutwidth ≤ G.cutwidth := cutwidth_le_iff.mpr (h.hasCutwidthLe G.hasCutwidthLe_cutwidth)

/-- In any finite loopless multigraph, `G.edgeDegree ≤ 2 * G.cutwidth`. -/
theorem edgeDegree_le_two_mul_cutwidth (G : Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)] :
    G.edgeDegree ≤ 2 * G.cutwidth := by
  rw [edgeDegree_le_iff]; intro v hv; obtain ⟨σ, hσ⟩ := G.hasCutwidthLe_cutwidth
  let i₀ := (σ.symm ⟨v, hv⟩).val; let S₀ := prefixCutSet σ i₀; let S₁ := prefixCutSet σ (i₀ + 1)
  have hv_not : v ∉ S₀ := by
    rw [show v = (⟨v, hv⟩ : V(G)).1 from rfl, mem_prefixCutSet_coe_iff]; exact Nat.lt_irrefl _
  have hv_mem : v ∈ S₁ := by
    rw [show v = (⟨v, hv⟩ : V(G)).1 from rfl, mem_prefixCutSet_coe_iff]; exact Nat.lt_succ_self _
  have hsub : G.incidenceSet v ⊆ G.edgeCut S₀ ∪ G.edgeCut S₁ := by
    intro e ⟨w, hew⟩; let w' : V(G) := ⟨w, hew.right_mem⟩
    have hw_ne : (σ.symm w').val ≠ i₀ := fun hval ↦
      hew.ne.symm (congrArg Subtype.val (σ.symm.injective (Fin.ext hval)))
    rcases lt_or_gt_of_ne hw_ne with hlt | _
    · exact .inl (mem_edgeCut_iff.mpr ⟨w, v, hew.symm,
        (mem_prefixCutSet_coe_iff σ i₀ w').mpr hlt, hv_not⟩)
    · exact .inr (mem_edgeCut_iff.mpr ⟨v, w, hew, hv_mem,
        fun hw ↦ by have := (mem_prefixCutSet_coe_iff σ (i₀ + 1) w').mp hw; omega⟩)
  rw [incidenceCount_def]
  calc (G.incidenceSet v).ncard
      ≤ (G.edgeCut S₀ ∪ G.edgeCut S₁).ncard :=
        Set.ncard_le_ncard hsub ((hσ i₀).1.union (hσ (i₀ + 1)).1)
    _ ≤ (G.edgeCut S₀).ncard + (G.edgeCut S₁).ncard := Set.ncard_union_le _ _
    _ ≤ G.cutwidth + G.cutwidth := Nat.add_le_add (hσ i₀).2 (hσ (i₀ + 1)).2
    _ = 2 * G.cutwidth := (two_mul _).symm

end CutwidthSec

/-! ### Section 3: Simple-Graph Pathwidth Comparison -/

section PathwidthBridge

/-- For every finite simple graph `G`, `G.pathwidth ≤ (Graph.ofSimpleGraph G).cutwidth`. -/
theorem _root_.SimpleGraph.pathwidth_le_cutwidth_ofSimpleGraph {V : Type*} [Finite V]
    (G : SimpleGraph V) : G.pathwidth ≤ (Graph.ofSimpleGraph G).cutwidth := by
  classical
  have _ : Finite V(Graph.ofSimpleGraph G) := by rw [vertexSet_ofSimpleGraph]; infer_instance
  have _ : Finite E(Graph.ofSimpleGraph G) := by rw [edgeSet_ofSimpleGraph]; infer_instance
  obtain ⟨σ, hσ⟩ := (Graph.ofSimpleGraph G).hasCutwidthLe_cutwidth
  rw [SimpleGraph.pathwidth_le_iff]
  by_cases hV_empty : IsEmpty V
  · refine ⟨1, fun _ ↦ ∅, ⟨le_rfl, ?_, fun u ↦ isEmptyElim u, fun _ _ _ _ _ _ h ↦ h.1⟩,
      fun _ ↦ ⟨Set.finite_empty, by simp⟩⟩
    ext v; exact isEmptyElim v
  have _ : Nonempty V := not_isEmpty_iff.mp hV_empty
  let n := Nat.card V(Graph.ofSimpleGraph G)
  have hn_pos : 1 ≤ n := by
    change 1 ≤ Nat.card V(Graph.ofSimpleGraph G)
    rw [vertexSet_ofSimpleGraph, Nat.card_coe_set_eq, Set.ncard_univ]; exact Nat.card_pos
  let vEquiv : Fin n ≃ V := σ.trans (Equiv.Set.univ V)
  let X : Fin n → Set V := fun i ↦ insert (vEquiv i)
    {u : V | ∃ j : Fin n, j < i ∧ vEquiv j = u ∧ ∃ l : Fin n, i ≤ l ∧ G.Adj u (vEquiv l)}
  refine ⟨n, X, ⟨hn_pos, ?_, ?_, ?_⟩, fun i ↦ ?_⟩
  · ext u; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨vEquiv.symm u, Set.mem_insert_iff.mpr (.inl (vEquiv.apply_symm_apply u).symm)⟩
  · intro u w hadj
    rcases lt_trichotomy (vEquiv.symm u) (vEquiv.symm w) with hjl | heq | hlj
    · exact ⟨vEquiv.symm w, Set.mem_insert_of_mem _ ⟨vEquiv.symm u, hjl,
        vEquiv.apply_symm_apply u, vEquiv.symm w, le_rfl,
        (vEquiv.apply_symm_apply w).symm ▸ hadj⟩,
        Set.mem_insert_iff.mpr (.inl (vEquiv.apply_symm_apply w).symm)⟩
    · exact (hadj.ne (by simpa using congrArg vEquiv heq)).elim
    · exact ⟨vEquiv.symm u, Set.mem_insert_iff.mpr (.inl (vEquiv.apply_symm_apply u).symm),
        Set.mem_insert_of_mem _ ⟨vEquiv.symm w, hlj, vEquiv.apply_symm_apply w, vEquiv.symm u,
        le_rfl, (vEquiv.apply_symm_apply u).symm ▸ hadj.symm⟩⟩
  · intro i₁ i₂ i₃ hi₁₂ hi₂₃ u ⟨hu₁, hu₃⟩
    rcases hu₁ with rfl | ⟨j, hj₁, hju, _⟩
    · rcases eq_or_lt_of_le hi₁₂ with rfl | hlt
      · exact Set.mem_insert _ _
      · rcases hu₃ with hu3_eq | ⟨_, _, _, l, hil, hadjl⟩
        exacts [((hlt.trans_le hi₂₃).ne (vEquiv.injective hu3_eq)).elim,
          Set.mem_insert_of_mem _ ⟨i₁, hlt, rfl, l, hi₂₃.trans hil, hadjl⟩]
    · have hj₂ : j < i₂ := hj₁.trans_le hi₁₂
      rcases hu₃ with hu3_eq | ⟨_, _, _, l, hil, hadjl⟩
      exacts [((hj₂.trans_le hi₂₃).ne (vEquiv.injective (hju.trans hu3_eq))).elim,
        Set.mem_insert_of_mem _ ⟨j, hj₂, hju, l, hi₂₃.trans hil, hadjl⟩]
  · let A : Set V := {u : V | ∃ j : Fin n, j < i ∧ vEquiv j = u ∧
      ∃ l : Fin n, i ≤ l ∧ G.Adj u (vEquiv l)}
    have hA_ncard : A.ncard ≤ (Graph.ofSimpleGraph G).cutwidth := by
      have hex : ∀ u : A, ∃ l : Fin n, i ≤ l ∧ G.Adj u.1 (vEquiv l) := fun u ↦ u.2.choose_spec.2.2
      let φ : A → (Graph.ofSimpleGraph G).edgeCut (prefixCutSet σ i.val) := fun u ↦
        ⟨s(u.1, vEquiv (hex u).choose), mem_edgeCut_iff.mpr ⟨u.1, vEquiv (hex u).choose,
          ⟨rfl, G.mem_edgeSet.mpr (hex u).choose_spec.2⟩,
          ⟨u.2.choose, u.2.choose_spec.1, u.2.choose_spec.2.1⟩, fun ⟨j, hj, hjv⟩ ↦
            (not_lt_of_ge (hex u).choose_spec.1) ((vEquiv.injective hjv) ▸ hj)⟩⟩
      have hφ_inj : Function.Injective φ := fun u₁ u₂ heq ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h12, _⟩ | ⟨h1, _⟩
        · exact Subtype.ext h12
        · exfalso
          have hu₁_mem : u₁.1 ∈ prefixCutSet σ i.val :=
            ⟨u₁.2.choose, u₁.2.choose_spec.1, u₁.2.choose_spec.2.1⟩
          have hv₂_not : vEquiv (hex u₂).choose ∉ prefixCutSet σ i.val := fun ⟨j, hj, hjv⟩ ↦
            (not_lt_of_ge (hex u₂).choose_spec.1) ((vEquiv.injective hjv) ▸ hj)
          exact hv₂_not (h1 ▸ hu₁_mem)
      rw [Set.ncard_def]
      exact (Nat.card_le_card_of_injective φ hφ_inj).trans (by
        simpa [Set.ncard_def] using (hσ i.val).2)
    exact ⟨(Set.toFinite A).insert (vEquiv i),
      (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right hA_ncard 1)⟩

private lemma nat_pair_le_imp {a b c d C : ℕ} (_hb : b < C) (hd : d < C)
    (hle : a * C + b ≤ c * C + d) : a ≤ c := by
  by_contra hgt
  have h1 : (c + 1) * C ≤ a * C := Nat.mul_le_mul_right C (by omega)
  have h2 : c * C + d < (c + 1) * C := by rw [Nat.add_mul, Nat.one_mul]; omega
  omega

/-- Upper bound relating multigraph cutwidth on `Graph.ofSimpleGraph G` to `G.pathwidth` and
`G.maxDegree`: `(Graph.ofSimpleGraph G).cutwidth ≤ (G.pathwidth + 1) * G.maxDegree`. -/
theorem _root_.SimpleGraph.cutwidth_ofSimpleGraph_le_pathwidth_add_one_mul_maxDegree {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Graph.ofSimpleGraph G).cutwidth ≤ (G.pathwidth + 1) * G.maxDegree := by
  classical
  have _ : Finite V(Graph.ofSimpleGraph G) := by rw [vertexSet_ofSimpleGraph]; infer_instance
  have _ : Finite E(Graph.ofSimpleGraph G) := by rw [edgeSet_ofSimpleGraph]; infer_instance
  rw [cutwidth_le_iff, hasCutwidthLe_iff_of_finite]
  obtain ⟨m, X, hPD, hbags⟩ := G.hasPathwidthLe_pathwidth
  let fset : V → Finset (Fin m) := fun v ↦ Finset.univ.filter fun i : Fin m ↦ v ∈ X i
  have hfset_ne (v : V) : (fset v).Nonempty :=
    let ⟨i, hi⟩ := hPD.exists_mem_of_vertex v; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let firstBag : V → Fin m := fun v ↦ (fset v).min' (hfset_ne v)
  have hmem_first (v : V) : v ∈ X (firstBag v) :=
    (Finset.mem_filter.mp (Finset.min'_mem (fset v) (hfset_ne v))).2
  have hfirst_le {v : V} {i : Fin m} (hv : v ∈ X i) : firstBag v ≤ i :=
    Finset.min'_le (fset v) i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv⟩)
  let eV := Fintype.equivFin V; let C := Fintype.card V + 1
  let key : V → ℕ := fun v ↦ (firstBag v).val * C + (eV v).val
  have hkey_inj : Function.Injective key := fun u v huv ↦ by
    have hfb : (firstBag u).val = (firstBag v).val := le_antisymm
      (nat_pair_le_imp ((eV u).isLt.trans (Nat.lt_succ_self _))
        ((eV v).isLt.trans (Nat.lt_succ_self _)) huv.le)
      (nat_pair_le_imp ((eV v).isLt.trans (Nat.lt_succ_self _))
        ((eV u).isLt.trans (Nat.lt_succ_self _)) huv.symm.le)
    have hev : (eV u).val = (eV v).val := by dsimp only [key] at huv; rw [hfb] at huv; omega
    exact eV.injective (Fin.ext hev)
  obtain ⟨vEquiv, hv_key_mono⟩ := sortOrderByKey key hkey_inj
  have hcard_eq : Nat.card V = Nat.card V(Graph.ofSimpleGraph G) := by
    rw [vertexSet_ofSimpleGraph, Nat.card_coe_set_eq, Set.ncard_univ]
  let vEquiv' : Fin (Nat.card V(Graph.ofSimpleGraph G)) ≃ V :=
    (Fin.castOrderIso hcard_eq.symm).toEquiv.trans vEquiv
  have hv_mono' {a b : Fin (Nat.card V(Graph.ofSimpleGraph G))} (hab : a ≤ b) :
      firstBag (vEquiv' a) ≤ firstBag (vEquiv' b) :=
    Fin.le_def.mpr (nat_pair_le_imp ((eV (vEquiv' a)).isLt.trans (Nat.lt_succ_self _))
      ((eV (vEquiv' b)).isLt.trans (Nat.lt_succ_self _)) (hv_key_mono _ _ hab))
  let σ : Fin (Nat.card V(Graph.ofSimpleGraph G)) ≃ V(Graph.ofSimpleGraph G) :=
    vEquiv'.trans (Equiv.Set.univ V).symm
  refine ⟨σ, fun r ↦ ?_⟩
  by_cases hr0 : r = 0
  · subst hr0; rw [edgeCut_prefixCutSet_zero, Set.ncard_empty]; exact Nat.zero_le _
  by_cases hrn : Nat.card V(Graph.ofSimpleGraph G) ≤ r
  · rw [edgeCut_prefixCutSet_of_le _ σ hrn, Set.ncard_empty]; exact Nat.zero_le _
  let i₀ : Fin m := firstBag (vEquiv' ⟨r - 1, by omega⟩)
  have hsub_cut : (Graph.ofSimpleGraph G).edgeCut (prefixCutSet σ r) ⊆
      ⋃ u ∈ X i₀, (Graph.ofSimpleGraph G).incidenceSet u := by
    intro e he; obtain ⟨u, w, hlink, hu, hw⟩ := mem_edgeCut_iff.mp he
    have hadj : G.Adj u w := by
      rw [ofSimpleGraph_isLink] at hlink; exact G.mem_edgeSet.mp (hlink.1 ▸ hlink.2)
    have hu_lt : (vEquiv'.symm u).val < r := by
      have h1 := (mem_prefixCutSet_coe_iff σ r ⟨u, Set.mem_univ u⟩).mp hu; exact h1
    have hw_ge : r ≤ (vEquiv'.symm w).val := not_lt.mp fun hlt ↦
      hw ((mem_prefixCutSet_coe_iff σ r ⟨w, Set.mem_univ w⟩).mpr hlt)
    have hfu_le : firstBag u ≤ i₀ := by
      have hju : vEquiv'.symm u ≤ ⟨r - 1, by omega⟩ :=
        Fin.le_def.mpr (Nat.le_sub_one_of_lt hu_lt)
      have hm := hv_mono' hju
      rwa [Equiv.apply_symm_apply] at hm
    have hi₀_le : i₀ ≤ firstBag w := by
      have hjw : ⟨r - 1, by omega⟩ ≤ vEquiv'.symm w :=
        Fin.le_def.mpr ((Nat.sub_le r 1).trans hw_ge)
      have hm := hv_mono' hjw
      rwa [Equiv.apply_symm_apply] at hm
    obtain ⟨b, hub, hwb⟩ := hPD.exists_bag_of_adj hadj
    exact Set.mem_biUnion (hPD.inter_subset_of_le hfu_le (hi₀_le.trans (hfirst_le hwb))
      ⟨hmem_first u, hub⟩) hlink.inc_left
  let T : Finset V := (hbags i₀).1.toFinset
  have hT_card : T.card ≤ G.pathwidth + 1 := by
    have hc : T.card = (X i₀).ncard := by rw [← Set.ncard_coe_finset]; simp [T]
    rw [hc]; exact (hbags i₀).2
  have hfin_cut : ((Graph.ofSimpleGraph G).edgeCut (prefixCutSet σ r)).Finite :=
    (Set.finite_coe_iff.mp inferInstance).subset (Graph.ofSimpleGraph G).edgeCut_subset_edgeSet
  have hsub_fin : hfin_cut.toFinset ⊆
      T.biUnion fun u ↦ ((Graph.ofSimpleGraph G).finite_incidenceSet u).toFinset := fun e he ↦ by
    rw [Set.Finite.mem_toFinset] at he
    obtain ⟨u, hu, heu⟩ := Set.mem_iUnion₂.mp (hsub_cut he)
    exact Finset.mem_biUnion.mpr ⟨u, (hbags i₀).1.mem_toFinset.mpr hu,
      ((Graph.ofSimpleGraph G).finite_incidenceSet u).mem_toFinset.mpr heu⟩
  calc ((Graph.ofSimpleGraph G).edgeCut (prefixCutSet σ r)).ncard
      = hfin_cut.toFinset.card := by rw [← Set.ncard_coe_finset]; simp
    _ ≤ (T.biUnion fun u ↦ ((Graph.ofSimpleGraph G).finite_incidenceSet u).toFinset).card :=
        Finset.card_le_card hsub_fin
    _ ≤ ∑ u ∈ T, ((Graph.ofSimpleGraph G).finite_incidenceSet u).toFinset.card :=
        Finset.card_biUnion_le
    _ = ∑ u ∈ T, G.degree u := Finset.sum_congr rfl fun u _ ↦ by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ← incidenceCount_def,
          incidenceCount_ofSimpleGraph]
    _ ≤ ∑ _ ∈ T, G.maxDegree := Finset.sum_le_sum fun u _ ↦ G.degree_le_maxDegree u
    _ = T.card * G.maxDegree := by simp
    _ ≤ (G.pathwidth + 1) * G.maxDegree := Nat.mul_le_mul_right _ hT_card

end PathwidthBridge

/-! ### Section 4: Canonical Multigraph Families and Concrete Witnesses -/

section FamiliesAndWitnesses

theorem vertexSet_banana_fin2 (k : ℕ) :
    V(Graph.banana (0 : Fin 2) (1 : Fin 2) (Set.univ : Set (Fin k))) = Set.univ := by
  ext x; fin_cases x <;> simp

instance instLooplessBananaFin2 (k : ℕ) :
    (Graph.banana (0 : Fin 2) (1 : Fin 2) (Set.univ : Set (Fin k))).Loopless :=
  ⟨fun _ _ h ↦ by
    rw [IsLoopAt, banana_isLink] at h
    rcases h.2 with ⟨rfl, h01⟩ | ⟨rfl, h10⟩
    exacts [absurd h01 (by decide), absurd h10 (by decide)]⟩

/-- The banana multigraph `θ_k` on `2` vertices (`0, 1 : Fin 2`) joined by `k` parallel edges. -/
abbrev bananaFinGraph (k : ℕ) : FinLooplessGraph :=
  FinLooplessGraph.mk 2 k (Graph.banana (0 : Fin 2) (1 : Fin 2) Set.univ)
    (vertexSet_banana_fin2 k) rfl (instLooplessBananaFin2 k)

/-- Exact edge-degree of `bananaFinGraph k`: `Δᵉ(θ_k) = k`. -/
@[simp] theorem edgeDegree_bananaFinGraph (k : ℕ) : (bananaFinGraph k).graph.edgeDegree = k := by
  apply le_antisymm
  · rw [edgeDegree_le_iff]; intro v _
    fin_cases v
    · change (Graph.banana (0 : Fin 2) (1 : Fin 2) (Set.univ : Set (Fin k))).incidenceCount 0 ≤ k
      rw [incidenceCount_banana_left, Set.ncard_univ, Nat.card_fin]
    · change (Graph.banana (0 : Fin 2) (1 : Fin 2) (Set.univ : Set (Fin k))).incidenceCount 1 ≤ k
      rw [banana_comm, incidenceCount_banana_left, Set.ncard_univ, Nat.card_fin]
  · have h := incidenceCount_le_edgeDegree (G := (bananaFinGraph k).graph)
      ((bananaFinGraph k).mem_vertexSet 0)
    change (Graph.banana (0 : Fin 2) (1 : Fin 2) (Set.univ : Set (Fin k))).incidenceCount 0 ≤ _ at h
    rwa [incidenceCount_banana_left, Set.ncard_univ, Nat.card_fin] at h

/-- Exact cutwidth of `bananaFinGraph k`: `cw(θ_k) = k`. -/
@[simp] theorem cutwidth_bananaFinGraph (k : ℕ) : (bananaFinGraph k).graph.cutwidth = k := by
  apply le_antisymm
  · have h := (bananaFinGraph k).graph.cutwidth_le_ncard_edgeSet
    rwa [(bananaFinGraph k).ncard_edgeSet] at h
  · obtain ⟨σ, hσ⟩ := (bananaFinGraph k).graph.hasCutwidthLe_cutwidth
    have h1 := (hσ 1).2
    have hcard : Nat.card V((bananaFinGraph k).graph) = 2 := (bananaFinGraph k).natCard_vertexSet
    let i₀ : Fin (Nat.card V((bananaFinGraph k).graph)) := Fin.cast hcard.symm 0
    have hi₀ : i₀.val = 0 := Fin.val_cast _ _
    have hset : prefixCutSet σ 1 = {(σ i₀).1} := by
      ext x; simp only [prefixCutSet, mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨j, hj, hjx⟩ ↦ ?_, fun h ↦ ⟨i₀, by omega, h.symm⟩⟩
      have hji : j = i₀ := Fin.ext (by omega); exact hji ▸ hjx.symm
    rw [hset] at h1
    have hfin : (σ i₀).1.val < 2 := (σ i₀).1.isLt
    rcases (by omega : (σ i₀).1.val = 0 ∨ (σ i₀).1.val = 1) with hv | hv
    · have h0 : (σ i₀).1 = 0 := Fin.ext hv; rw [h0] at h1
      change ((Graph.banana (0 : Fin 2) (1 : Fin 2)
        (Set.univ : Set (Fin k))).edgeCut {0}).ncard ≤ _ at h1
      rwa [edgeCut_banana_singleton (by decide : (0 : Fin 2) ≠ 1) Set.univ,
        Set.ncard_univ, Nat.card_fin] at h1
    · have h0 : (σ i₀).1 = 1 := Fin.ext hv; rw [h0] at h1
      change ((Graph.banana (0 : Fin 2) (1 : Fin 2)
        (Set.univ : Set (Fin k))).edgeCut {1}).ncard ≤ _ at h1
      rwa [banana_comm, edgeCut_banana_singleton (by decide : (1 : Fin 2) ≠ 0) Set.univ,
        Set.ncard_univ, Nat.card_fin] at h1

@[simp] theorem bananaFinGraph_hasImmersion_iff {k₁ k₂ : ℕ} :
    (bananaFinGraph k₂).graph.HasImmersion (bananaFinGraph k₁).graph ↔ k₁ ≤ k₂ := by
  refine ⟨fun h ↦ ?_, fun hle ↦ ?_⟩
  · have := h.natCard_edgeSet_le
    rwa [(bananaFinGraph k₁).natCard_edgeSet, (bananaFinGraph k₂).natCard_edgeSet] at this
  · let φ : (bananaFinGraph k₁).graph.Hom (bananaFinGraph k₂).graph :=
      { vertexFun := fun x ↦ ⟨x.1, (bananaFinGraph k₂).mem_vertexSet _⟩
        edgeFun := fun e ↦ ⟨Fin.castLE hle e.1, (bananaFinGraph k₂).mem_edgeSet _⟩
        map_isLink := fun {e x y} h ↦ by rw [banana_isLink] at h ⊢; exact ⟨Set.mem_univ _, h.2⟩ }
    exact φ.hasImmersion (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun _ _ h ↦ Subtype.ext (Fin.castLE_injective hle (Subtype.mk.inj h)))

/-- Underlying `Graph` of the star multigraph `K_{1,k}` on `Fin (k + 1)`. -/
def starGraph (k : ℕ) : Graph (Fin (k + 1)) (Fin k) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink := fun e x y ↦ (x = 0 ∧ y = e.succ) ∨ (x = e.succ ∧ y = 0)
  isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦ by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl rfl]
  edge_mem_iff_exists_isLink := fun e ↦
    ⟨fun _ ↦ ⟨0, e.succ, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _

instance instLooplessStarGraph (k : ℕ) : (starGraph k).Loopless := ⟨fun e x h ↦ by
  rw [IsLoopAt, starGraph] at h
  rcases h with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
  exacts [Fin.succ_ne_zero e hx.symm, Fin.succ_ne_zero e hx]⟩

/-- The star multigraph `K_{1,k}` on `Fin (k + 1)` with center `0` and `k` edges `e` linking `0`
to `e.succ`. -/
abbrev starFinGraph (k : ℕ) : FinLooplessGraph :=
  FinLooplessGraph.mk (k + 1) k (starGraph k) rfl rfl (instLooplessStarGraph k)

@[simp, grind =] theorem starGraph_isLink (k : ℕ) (e : Fin k) (x y : Fin (k + 1)) :
    (starGraph k).IsLink e x y ↔ (x = 0 ∧ y = e.succ) ∨ (x = e.succ ∧ y = 0) := Iff.rfl

@[simp] theorem incidenceCount_starGraph_zero (k : ℕ) : (starGraph k).incidenceCount 0 = k := by
  have hset : (starGraph k).incidenceSet 0 = Set.univ := by
    ext e; simp only [mem_incidenceSet, Inc, Set.mem_univ, iff_true]
    exact ⟨e.succ, Or.inl ⟨rfl, rfl⟩⟩
  rw [incidenceCount_def, hset, Set.ncard_univ, Nat.card_fin]

@[simp] theorem incidenceCount_starGraph_succ (k : ℕ) (i : Fin k) :
    (starGraph k).incidenceCount i.succ = 1 := by
  have hset : (starGraph k).incidenceSet i.succ = {i} := by
    ext e; simp only [mem_incidenceSet, Inc, starGraph_isLink, Set.mem_singleton_iff]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun h ↦ h ▸ ⟨0, Or.inr ⟨rfl, rfl⟩⟩⟩
    rcases hy with ⟨h0, _⟩ | ⟨hi, _⟩
    exacts [(Fin.succ_ne_zero i h0).elim, (Fin.succ_inj.mp hi).symm]
  rw [incidenceCount_def, hset, Set.ncard_singleton]

/-- Exact edge-degree of `starGraph k`: `Δᵉ(K_{1,k}) = k`. -/
@[simp] theorem edgeDegree_starGraph (k : ℕ) : (starGraph k).edgeDegree = k := by
  apply le_antisymm
  · rw [edgeDegree_le_iff]; intro v _
    induction v using Fin.cases with
    | zero => rw [incidenceCount_starGraph_zero]
    | succ i => rw [incidenceCount_starGraph_succ]; exact Nat.succ_le_of_lt i.pos
  · have h := incidenceCount_le_edgeDegree (G := starGraph k) (Set.mem_univ 0)
    rwa [incidenceCount_starGraph_zero] at h

private def starOrder (k : ℕ) : Fin (k + 1) ≃ Fin (k + 1) where
  toFun j := if hj : j.val < k / 2 then ⟨j.val + 1, by omega⟩
    else if j.val = k / 2 then 0 else j
  invFun v := if hv : v.val = 0 then ⟨k / 2, by omega⟩
    else if hv' : v.val ≤ k / 2 then ⟨v.val - 1, by omega⟩ else v
  left_inv j := by
    apply Fin.ext; dsimp only; by_cases h1 : j.val < k / 2
    · have hne : ¬ (⟨j.val + 1, by omega⟩ : Fin (k + 1)).val = 0 := by simp
      have hle : (⟨j.val + 1, by omega⟩ : Fin (k + 1)).val ≤ k / 2 := by dsimp; omega
      simp [h1, hle]
    · by_cases h2 : j.val = k / 2
      · simp [h2]
      · have hne : j.val ≠ 0 := by omega
        have hle : ¬ j.val ≤ k / 2 := by omega
        simp [h1, h2, hne, hle]
  right_inv v := by
    apply Fin.ext; dsimp only; by_cases hv0 : v.val = 0
    · simp [hv0]
    · by_cases hvm : v.val ≤ k / 2
      · have hlt : (⟨v.val - 1, by omega⟩ : Fin (k + 1)).val < k / 2 := by dsimp; omega
        simp [hv0, hvm, hlt]; omega
      · have h1 : ¬ v.val < k / 2 := by omega
        have h2 : v.val ≠ k / 2 := by omega
        simp [hv0, hvm, h1, h2]

/-- Exact cutwidth of `starGraph k`: `cw(K_{1,k}) = ⌈k / 2⌉ = (k + 1) / 2`. -/
@[simp] theorem cutwidth_starGraph (k : ℕ) : (starGraph k).cutwidth = (k + 1) / 2 := by
  apply le_antisymm
  · rw [cutwidth_le_iff, hasCutwidthLe_iff_of_finite]; let m := k / 2
    have hcard : Nat.card V(starGraph k) = k + 1 := (starFinGraph k).natCard_vertexSet
    let σ : Fin (Nat.card V(starGraph k)) ≃ V(starGraph k) :=
      ((Fin.castOrderIso hcard).toEquiv.trans (starOrder k)).trans (Equiv.Set.univ _).symm
    have hmem_iff (r : ℕ) (v : Fin (k + 1)) :
        v ∈ prefixCutSet σ r ↔ ((starOrder k).symm v).val < r := by
      change (⟨v, Set.mem_univ v⟩ : V(starGraph k)).1 ∈ prefixCutSet σ r ↔ _
      rw [mem_prefixCutSet_coe_iff]; rfl
    refine ⟨σ, fun r ↦ ?_⟩
    by_cases hrm : r ≤ m
    · have h0_not : (0 : Fin (k + 1)) ∉ prefixCutSet σ r := by
        rw [hmem_iff]; simp only [starOrder, Equiv.coe_fn_symm_mk, Fin.val_zero, ↓reduceDIte]; omega
      have hsub : (starGraph k).edgeCut (prefixCutSet σ r) ⊆ {e : Fin k | e.val < r} := by
        intro e he; obtain ⟨u, v, huv, hu, _⟩ := mem_edgeCut_iff.mp he
        rcases (starGraph_isLink k e u v).mp huv with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact (h0_not hu).elim
        · rw [hmem_iff] at hu
          simp only [starOrder, Equiv.coe_fn_symm_mk, Fin.val_succ, Nat.succ_ne_zero,
            ↓reduceDIte] at hu
          change e.val < r; split_ifs at hu <;> simp at hu <;> omega
      rw [Set.ncard_def]
      calc Nat.card ↑((starGraph k).edgeCut (prefixCutSet σ r))
          ≤ Nat.card {e : Fin k | e.val < r} := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ Nat.card (Fin r) := Nat.card_le_card_of_injective
            (fun e ↦ ⟨e.1.val, e.2⟩) (fun a b h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h)))
        _ = r := Nat.card_fin r
        _ ≤ (k + 1) / 2 := by omega
    · have hm_lt : m < r := Nat.lt_of_not_ge hrm
      have h0_mem : (0 : Fin (k + 1)) ∈ prefixCutSet σ r := by
        rw [hmem_iff]; simp only [starOrder, Equiv.coe_fn_symm_mk, Fin.val_zero, ↓reduceDIte]
        exact hm_lt
      have hsub : (starGraph k).edgeCut (prefixCutSet σ r) ⊆ {e : Fin k | m ≤ e.val} := by
        intro e he; obtain ⟨u, v, huv, _, hv⟩ := mem_edgeCut_iff.mp he
        rcases (starGraph_isLink k e u v).mp huv with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
        · by_contra hlt; apply hv; rw [hmem_iff]
          have hem : e.val < m := Nat.lt_of_not_ge hlt
          have hle : e.val + 1 ≤ k / 2 := by omega
          simp only [starOrder, Equiv.coe_fn_symm_mk, Fin.val_succ, Nat.succ_ne_zero,
            ↓reduceDIte, hle]
          dsimp; omega
        · exact (hv h0_mem).elim
      rw [Set.ncard_def]
      calc Nat.card ↑((starGraph k).edgeCut (prefixCutSet σ r))
          ≤ Nat.card {e : Fin k | m ≤ e.val} := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ Nat.card (Fin (k - m)) := Nat.card_le_card_of_injective
            (fun e ↦ ⟨e.1.val - m, by omega⟩) (fun a b h ↦ Subtype.ext (Fin.ext (by
              have ha : m ≤ a.1.val := a.2; have hb : m ≤ b.1.val := b.2
              have hv : a.1.val - m = b.1.val - m := Fin.mk.inj h; omega)))
        _ = k - m := Nat.card_fin (k - m)
        _ = (k + 1) / 2 := by omega
  · have h := (starGraph k).edgeDegree_le_two_mul_cutwidth
    rw [edgeDegree_starGraph] at h; omega

/-- Sharpness of `edgeDegree ≤ 2 * cutwidth`: `starFinGraph (2 * m)` achieves equality. -/
theorem edgeDegree_starFinGraph_two_mul (m : ℕ) :
    (starFinGraph (2 * m)).graph.edgeDegree = 2 * (starFinGraph (2 * m)).graph.cutwidth := by
  change (starGraph (2 * m)).edgeDegree = 2 * (starGraph (2 * m)).cutwidth
  rw [edgeDegree_starGraph, cutwidth_starGraph]; omega

/-- Incomparability witness: `starFinGraph 2` and `bananaFinGraph 2` are incomparable under
multigraph immersion. -/
theorem incomparable_starFinGraph_two_bananaFinGraph_two :
    ¬ (bananaFinGraph 2).graph.HasImmersion (starFinGraph 2).graph ∧
      ¬ (starFinGraph 2).graph.HasImmersion (bananaFinGraph 2).graph := by
  refine ⟨fun h ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · have hle := h.natCard_vertexSet_le
    rw [(starFinGraph 2).natCard_vertexSet, (bananaFinGraph 2).natCard_vertexSet] at hle
    exact absurd hle (by decide)
  · have h0 := hf.incidenceCount_le ⟨0, (bananaFinGraph 2).mem_vertexSet 0⟩
    have h1 := hf.incidenceCount_le ⟨1, (bananaFinGraph 2).mem_vertexSet 1⟩
    change (Graph.banana (0 : Fin 2) (1 : Fin 2) (Set.univ : Set (Fin 2))).incidenceCount 0 ≤
      (starGraph 2).incidenceCount _ at h0
    change (Graph.banana (0 : Fin 2) (1 : Fin 2) (Set.univ : Set (Fin 2))).incidenceCount 1 ≤
      (starGraph 2).incidenceCount _ at h1
    rw [incidenceCount_banana_left, Set.ncard_univ, Nat.card_fin] at h0
    rw [banana_comm, incidenceCount_banana_left, Set.ncard_univ, Nat.card_fin] at h1
    have hne : (f ⟨0, (bananaFinGraph 2).mem_vertexSet 0⟩).1 ≠
        (f ⟨1, (bananaFinGraph 2).mem_vertexSet 1⟩).1 := fun heq ↦
      absurd (hf.injective (Subtype.ext heq)) (by decide)
    have hc : ∀ v : Fin 3, 2 ≤ (starGraph 2).incidenceCount v → v = 0 := fun v hv ↦ by
      induction v using Fin.cases with
      | zero => rfl
      | succ i => have h' := incidenceCount_starGraph_succ 2 i; omega
    exact hne ((hc _ h0).trans (hc _ h1).symm)

/-- Concrete edge-lifting witness on `starFinGraph 2`: lifting its two edges `(0 : Fin 2)` and `1`
at center `0` produces a loopless multigraph immersed in `starFinGraph 2` with one edge linking
`1` and `2`. -/
theorem exists_liftEdges_starFinGraph_two :
    let G := (starFinGraph 2).graph
    let h1 : G.IsLink (0 : Fin 2) 1 0 := Or.inr ⟨rfl, rfl⟩
    let h2 : G.IsLink (1 : Fin 2) 0 2 := Or.inl ⟨rfl, rfl⟩
    let G' := G.liftEdges (0 : Fin 2) 1 1 0 2 (by decide) h1 h2
    G'.Loopless ∧ G.HasImmersion G' ∧ G'.IsLink (0 : Fin 2) 1 2 ∧ G'.incidenceCount 0 = 0 := by
  intro G h1 h2 G'
  refine ⟨loopless_liftEdges (G := starGraph 2) (by decide) h1 h2 (by decide),
    hasImmersion_liftEdges (starGraph 2) (by decide) h1 h2 (by decide),
    Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
  have hmid := incidenceCount_liftEdges_mid (G := starGraph 2) (by decide) h1 h2
  have h0 : (starGraph 2).incidenceCount 0 = 2 := incidenceCount_starGraph_zero 2
  change G'.incidenceCount 0 + 2 = (starGraph 2).incidenceCount 0 at hmid
  omega

end FamiliesAndWitnesses

end Graph
