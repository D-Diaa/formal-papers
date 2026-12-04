module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Districting Partitions, Tree-Cut Splits, and ReCom Metagraphs

This module develops graph districting partitions (`SimpleGraph.IsDistricting`), spanning-tree cut
splits (`SimpleGraph.HasTreeCutSplit`), single-step recombination moves (`SimpleGraph.IsReComStep`),
the recombination metagraph (`SimpleGraph.reComMetagraph`), isomorphism transport
(`SimpleGraph.reComMetagraphIso`), and unconditional connectivity in the two-district regime
(`SimpleGraph.connected_reComMetagraph_two_districts`).

## Main declarations

- `SimpleGraph.mapFinpartition`, `SimpleGraph.induceMapIso`, `SimpleGraph.IsDistricting`,
  `SimpleGraph.isDistricting_def`, `SimpleGraph.isDistricting_iff`,
  `SimpleGraph.IsDistricting.connected_part`, `SimpleGraph.IsDistricting.card_part`,
  `SimpleGraph.IsDistricting.nonempty_part`, `SimpleGraph.IsDistricting.map_iso`,
  `SimpleGraph.Iso.isDistricting_iff`
- `SimpleGraph.HasTreeCutSplit`, `SimpleGraph.hasTreeCutSplit_def`,
  `SimpleGraph.hasTreeCutSplit_iff`, `SimpleGraph.exists_adj_between_of_union_connected`,
  `SimpleGraph.connected_union_of_adj_between`,
  `SimpleGraph.hasTreeCutSplit_iff_connected_partition`
- `SimpleGraph.IsReComStep`, `SimpleGraph.isReComStep_def`, `SimpleGraph.isReComStep_iff`,
  `SimpleGraph.isReComStep_comm`, `SimpleGraph.reComMetagraph`,
  `SimpleGraph.reComMetagraph_def`, `SimpleGraph.reComMetagraph_adj`,
  `SimpleGraph.reComMetagraph_adj_iff`, `SimpleGraph.reComMetagraphIso`,
  `SimpleGraph.connected_reComMetagraph_two_districts`
-/

@[expose] public section

namespace SimpleGraph

/-! ### Districtings and Isomorphism Transport -/

section Districting

variable {V W : Type*}

/-- Push a finite partition forward along an equivalence of ambient vertex types. -/
def mapFinpartition [DecidableEq V] [DecidableEq W] (e : V ≃ W) {R : Finset V}
    (P : Finpartition R) : Finpartition (R.map e.toEmbedding) where
  parts := P.parts.map (Finset.mapEmbedding e.toEmbedding).toEmbedding
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hne
    simp only [Finset.mem_coe, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply] at hA hB
    obtain ⟨A₀, hA₀, rfl⟩ := hA
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    exact (Finset.disjoint_map e.toEmbedding).mpr
      (P.disjoint hA₀ hB₀ fun h ↦ hne (congrArg (·.map e.toEmbedding) h))
  sup_parts := by
    ext w
    simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_map,
      RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, id_eq]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, hw⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
      exact ⟨v, P.le hA hv, rfl⟩
    · intro hw
      obtain ⟨v, hv, rfl⟩ := hw
      obtain ⟨A, hA, hvA⟩ := P.exists_mem hv
      exact ⟨A.map e.toEmbedding, ⟨A, hA, rfl⟩, Finset.mem_map_of_mem _ hvA⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply, Finset.map_eq_empty]
    rintro ⟨A, hA, rfl⟩
    exact P.empty_notMem_parts hA

/-- Definitional expansion of `SimpleGraph.mapFinpartition` parts. -/
theorem mapFinpartition_def [DecidableEq V] [DecidableEq W] (e : V ≃ W) {R : Finset V}
    (P : Finpartition R) :
    (mapFinpartition e P).parts =
      P.parts.map (Finset.mapEmbedding e.toEmbedding).toEmbedding := rfl

@[simp, grind =]
theorem mapFinpartition_parts [DecidableEq V] [DecidableEq W] (e : V ≃ W) {R : Finset V}
    (P : Finpartition R) :
    (mapFinpartition e P).parts =
      P.parts.map (Finset.mapEmbedding e.toEmbedding).toEmbedding := rfl

theorem mem_mapFinpartition_parts [DecidableEq V] [DecidableEq W] (e : V ≃ W) {R : Finset V}
    {P : Finpartition R} {B : Finset W} :
    B ∈ (mapFinpartition e P).parts ↔ ∃ A ∈ P.parts, A.map e.toEmbedding = B := by
  simp [mapFinpartition_parts]

theorem mapFinpartition_injective [DecidableEq V] [DecidableEq W] (e : V ≃ W) {R : Finset V} :
    Function.Injective (mapFinpartition e : Finpartition R → Finpartition (R.map e.toEmbedding)) :=
  fun P Q h ↦ by
    ext A
    have hmem : A.map e.toEmbedding ∈ (mapFinpartition e P).parts ↔
        A.map e.toEmbedding ∈ (mapFinpartition e Q).parts := by rw [h]
    simpa [mem_mapFinpartition_parts] using hmem

/-- Graph isomorphism between induced subgraphs on `D` and `D.map e.toEquiv.toEmbedding`. -/
def induceMapIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (D : Finset V) :
    G.induce (D : Set V) ≃g H.induce ((D.map e.toEquiv.toEmbedding : Finset W) : Set W) where
  toFun x := ⟨e x.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
  invFun y := ⟨e.symm y.1, by
    obtain ⟨v, hv, hve⟩ := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
    change e.symm y.1 ∈ D
    have hve' : e v = y.1 := hve
    rw [← hve', e.symm_apply_apply]
    exact hv⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_adj_iff

/-- Forward vertex action of `SimpleGraph.induceMapIso`. -/
theorem induceMapIso_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (D : Finset V)
    (x : ↥(D : Set V)) : (induceMapIso e D x).1 = e x.1 := rfl

/-- Inverse vertex action of `SimpleGraph.induceMapIso`. -/
theorem induceMapIso_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D : Finset V) (y : ↥((D.map e.toEquiv.toEmbedding : Finset W) : Set W)) :
    ((induceMapIso e D).symm y).1 = e.symm y.1 := rfl

/-- A partition `P : Finpartition R` is a *districting* of `G` with district size `s` if every
part `D ∈ P.parts` induces a connected subgraph of `G` and has cardinality `s`. -/
def IsDistricting [DecidableEq V] (G : SimpleGraph V) (R : Finset V) (s : ℕ)
    (P : Finpartition R) : Prop :=
  ∀ D ∈ P.parts, (G.induce (D : Set V)).Connected ∧ D.card = s

/-- Definitional expansion of `SimpleGraph.IsDistricting`. -/
theorem isDistricting_def [DecidableEq V] (G : SimpleGraph V) (R : Finset V) (s : ℕ)
    (P : Finpartition R) :
    G.IsDistricting R s P = ∀ D ∈ P.parts, (G.induce (D : Set V)).Connected ∧ D.card = s := rfl

@[simp, grind =]
theorem isDistricting_iff [DecidableEq V] {G : SimpleGraph V} {R : Finset V} {s : ℕ}
    {P : Finpartition R} :
    G.IsDistricting R s P ↔ ∀ D ∈ P.parts, (G.induce (D : Set V)).Connected ∧ D.card = s :=
  Iff.rfl

/-- Every part of a districting induces a connected subgraph. -/
theorem IsDistricting.connected_part [DecidableEq V] {G : SimpleGraph V} {R : Finset V} {s : ℕ}
    {P : Finpartition R} (hP : G.IsDistricting R s P) {D : Finset V} (hD : D ∈ P.parts) :
    (G.induce (D : Set V)).Connected :=
  (hP D hD).1

/-- Every part of a districting has cardinality `s`. -/
theorem IsDistricting.card_part [DecidableEq V] {G : SimpleGraph V} {R : Finset V} {s : ℕ}
    {P : Finpartition R} (hP : G.IsDistricting R s P) {D : Finset V} (hD : D ∈ P.parts) :
    D.card = s :=
  (hP D hD).2

/-- Every part of a districting is nonempty. -/
theorem IsDistricting.nonempty_part [DecidableEq V] {G : SimpleGraph V} {R : Finset V} {s : ℕ}
    {P : Finpartition R} (hP : G.IsDistricting R s P) {D : Finset V} (hD : D ∈ P.parts) :
    D.Nonempty := by
  obtain ⟨⟨v, hv⟩⟩ := (hP.connected_part hD).nonempty
  exact ⟨v, hv⟩

/-- A districting of `R` with district size `s` satisfies `P.parts.card * s = R.card`. -/
theorem IsDistricting.card_parts_mul [DecidableEq V] {G : SimpleGraph V} {R : Finset V} {s : ℕ}
    {P : Finpartition R} (hP : G.IsDistricting R s P) : P.parts.card * s = R.card := by
  rw [← P.sum_card_parts, Finset.sum_congr rfl fun D hD ↦ hP.card_part hD, Finset.sum_const,
    smul_eq_mul]

/-- Graph isomorphisms preserve districtings via `SimpleGraph.mapFinpartition`. -/
theorem IsDistricting.map_iso [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {R : Finset V} {s : ℕ} {P : Finpartition R}
    (hP : G.IsDistricting R s P) :
    H.IsDistricting (R.map e.toEquiv.toEmbedding) s (mapFinpartition e.toEquiv P) := by
  intro D' hD'
  rw [mem_mapFinpartition_parts] at hD'
  obtain ⟨D, hD, rfl⟩ := hD'
  exact ⟨(induceMapIso e D).connected_iff.mp (hP.connected_part hD),
    (Finset.card_map _).trans (hP.card_part hD)⟩

/-- Graph isomorphisms preserve and reflect districtings. -/
theorem Iso.isDistricting_iff [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (R : Finset V) (s : ℕ) (P : Finpartition R) :
    H.IsDistricting (R.map e.toEquiv.toEmbedding) s (mapFinpartition e.toEquiv P) ↔
      G.IsDistricting R s P := by
  refine ⟨fun h D hD ↦ ?_, fun h ↦ h.map_iso e⟩
  have hmem : D.map e.toEquiv.toEmbedding ∈ (mapFinpartition e.toEquiv P).parts :=
    (mem_mapFinpartition_parts e.toEquiv).mpr ⟨D, hD, rfl⟩
  exact ⟨(induceMapIso e D).connected_iff.mpr (h.connected_part hmem),
    by simpa using h.card_part hmem⟩

end Districting

/-! ### Tree-Cut Splits and Connected Bipartitions -/

section TreeCutSplit

variable {V W : Type*}

/-- `D₁, D₂` form a *tree-cut split* of `U` in `G` if there is a spanning tree `T` of
`G.induce (U : Set V)` and an edge `T.Adj a b` whose deletion separates `U` into components `D₁`
and `D₂`. -/
def HasTreeCutSplit (G : SimpleGraph V) (U D₁ D₂ : Finset V) : Prop :=
  ∃ (T : SimpleGraph ↥(U : Set V)) (_ : T ≤ G.induce (U : Set V)) (_ : T.IsTree)
    (a b : ↥(U : Set V)), T.Adj a b ∧
      (D₁ : Set V) = Subtype.val '' {x : ↥(U : Set V) | (T.deleteEdges {s(a, b)}).Reachable a x} ∧
      (D₂ : Set V) = Subtype.val '' {x : ↥(U : Set V) | (T.deleteEdges {s(a, b)}).Reachable b x}

/-- Definitional expansion of `SimpleGraph.HasTreeCutSplit`. -/
theorem hasTreeCutSplit_def (G : SimpleGraph V) (U D₁ D₂ : Finset V) :
    G.HasTreeCutSplit U D₁ D₂ =
      ∃ (T : SimpleGraph ↥(U : Set V)) (_ : T ≤ G.induce (U : Set V)) (_ : T.IsTree)
        (a b : ↥(U : Set V)), T.Adj a b ∧
          (D₁ : Set V) =
            Subtype.val '' {x : ↥(U : Set V) | (T.deleteEdges {s(a, b)}).Reachable a x} ∧
          (D₂ : Set V) =
            Subtype.val '' {x : ↥(U : Set V) | (T.deleteEdges {s(a, b)}).Reachable b x} := rfl

@[simp, grind =]
theorem hasTreeCutSplit_iff {G : SimpleGraph V} {U D₁ D₂ : Finset V} :
    G.HasTreeCutSplit U D₁ D₂ ↔
      ∃ (T : SimpleGraph ↥(U : Set V)) (_ : T ≤ G.induce (U : Set V)) (_ : T.IsTree)
        (a b : ↥(U : Set V)), T.Adj a b ∧
          (D₁ : Set V) =
            Subtype.val '' {x : ↥(U : Set V) | (T.deleteEdges {s(a, b)}).Reachable a x} ∧
          (D₂ : Set V) =
            Subtype.val '' {x : ↥(U : Set V) | (T.deleteEdges {s(a, b)}).Reachable b x} :=
  Iff.rfl

/-- Symmetry of `HasTreeCutSplit` in its two parts. -/
theorem HasTreeCutSplit.symm {G : SimpleGraph V} {U D₁ D₂ : Finset V}
    (h : G.HasTreeCutSplit U D₁ D₂) : G.HasTreeCutSplit U D₂ D₁ := by
  obtain ⟨T, hTU, hT, a, b, hab, hD₁, hD₂⟩ := h
  exact ⟨T, hTU, hT, b, a, hab.symm, by simpa [Sym2.eq_swap] using hD₂,
    by simpa [Sym2.eq_swap] using hD₁⟩

/-- If the induced subgraph on `D₁ ∪ D₂` is connected and `D₁, D₂` are disjoint and nonempty,
some edge of `G` joins a vertex of `D₁` to a vertex of `D₂`. -/
theorem exists_adj_between_of_union_connected [DecidableEq V] {G : SimpleGraph V}
    {D₁ D₂ : Finset V} (hconn : (G.induce ((D₁ ∪ D₂ : Finset V) : Set V)).Connected)
    (hdisj : Disjoint D₁ D₂) (h₁ : D₁.Nonempty) (h₂ : D₂.Nonempty) :
    ∃ u ∈ D₁, ∃ v ∈ D₂, G.Adj u v := by
  obtain ⟨u₀, hu₀⟩ := h₁
  obtain ⟨v₀, hv₀⟩ := h₂
  obtain ⟨p⟩ := hconn ⟨u₀, by simp [hu₀]⟩ ⟨v₀, by simp [hv₀]⟩
  obtain ⟨d, -, hd₁, hd₂⟩ := p.exists_boundary_dart {x | x.1 ∈ D₁} hu₀
    (Finset.disjoint_right.mp hdisj hv₀)
  exact ⟨d.fst.1, hd₁, d.snd.1, (Finset.mem_union.mp d.snd.2).resolve_left hd₂, d.adj⟩

/-- The union of two connected induced subgraphs joined by an edge is connected. -/
theorem connected_union_of_adj_between [DecidableEq V] {G : SimpleGraph V} {D₁ D₂ : Finset V}
    (h₁ : (G.induce (D₁ : Set V)).Connected) (h₂ : (G.induce (D₂ : Set V)).Connected)
    {u v : V} (hu : u ∈ D₁) (hv : v ∈ D₂) (hadj : G.Adj u v) :
    (G.induce ((D₁ ∪ D₂ : Finset V) : Set V)).Connected :=
  Finset.coe_union D₁ D₂ ▸ connected_induce_union h₁.preconnected h₂.preconnected hu hv hadj

private lemma connected_induce_bridgeReach {U : Type*} {T : SimpleGraph U} (a b : U) :
    (T.induce {z : U | (T.deleteEdges {s(a, b)}).Reachable a z}).Connected := by
  classical
  refine connected_iff_exists_forall_reachable _ |>.mpr ⟨⟨a, .rfl⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨q⟩ := hz
  exact ⟨(q.mapLe (deleteEdges_le _)).induce _ fun w hw ↦
    (q.takeUntil w (by simpa using hw)).reachable⟩

private lemma reachable_bridge_or_swap {U : Type*} {T : SimpleGraph U} {a b : U}
    (hT : T.Connected) (x : U) :
    (T.deleteEdges {s(a, b)}).Reachable a x ∨ (T.deleteEdges {s(a, b)}).Reachable b x := by
  obtain ⟨p⟩ := hT a x
  suffices key : ∀ {y z : U} (q : T.Walk y z),
      ((T.deleteEdges {s(a, b)}).Reachable a y ∨ (T.deleteEdges {s(a, b)}).Reachable b y) →
      (T.deleteEdges {s(a, b)}).Reachable a z ∨ (T.deleteEdges {s(a, b)}).Reachable b z from
    key p (.inl .rfl)
  intro y z q
  induction q with
  | nil => exact id
  | @cons y w z hyw _ ih =>
    intro hy
    refine ih ?_
    by_cases he : s(y, w) = s(a, b)
    · rcases Sym2.eq_iff.mp he with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> [exact .inr .rfl; exact .inl .rfl]
    · have hadj : (T.deleteEdges {s(a, b)}).Adj y w := deleteEdges_adj.mpr ⟨hyw, he⟩
      exact hy.imp (·.trans hadj.reachable) (·.trans hadj.reachable)

private lemma connected_induce_of_subset_val {V : Type*} {G : SimpleGraph V} {U : Finset V}
    {T : SimpleGraph ↥(U : Set V)} (hTU : T ≤ G.induce (U : Set V)) {S : Set ↥(U : Set V)}
    {D : Finset V} (hSD : (D : Set V) = Subtype.val '' S) (hTS : (T.induce S).Connected) :
    (G.induce (D : Set V)).Connected := by
  classical
  have hGS : ((G.induce (U : Set V)).induce S).Connected := hTS.mono (fun _ _ h ↦ hTU h)
  have hemem : ∀ y : ↥(D : Set V), ∃ x : ↥S, x.1.1 = y.1 := fun ⟨y, hy⟩ ↦
    let ⟨x, hx, hxy⟩ := hSD ▸ hy; ⟨⟨x, hx⟩, hxy⟩
  let inv : ↥(D : Set V) → ↥S := fun y ↦ Classical.choose (hemem y)
  have hinv : ∀ y, (inv y).1.1 = y.1 := fun y ↦ Classical.choose_spec (hemem y)
  let hiso : (G.induce (U : Set V)).induce S ≃g G.induce (D : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1, by rw [hSD]; exact ⟨x.1, x.2, rfl⟩⟩
      invFun := inv
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (hinv _))
      right_inv := fun y ↦ Subtype.ext (hinv y)
      map_rel_iff' := Iff.rfl }
  exact hiso.connected_iff.mp hGS

private lemma not_isCycle_of_subset_tree {U D : Finset V} {A : SimpleGraph ↥(U : Set V)}
    {B : SimpleGraph ↥(D : Set V)} (hB : B.IsAcyclic)
    (hback : ∀ {x y : ↥(U : Set V)} (hx : x.1 ∈ D) (hy : y.1 ∈ D), A.Adj x y →
      B.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩)
    {w : ↥(U : Set V)} (c : A.Walk w w) (hc : c.IsCycle) (hsupp : ∀ z ∈ c.support, z.1 ∈ D) :
    False := by
  have hmem : ∀ {x y : ↥(U : Set V)} (q : A.Walk x y), (∀ z ∈ q.support, z.1 ∈ D) →
      ∀ (hx : x.1 ∈ D) (hy : y.1 ∈ D), ∃ q' : B.Walk ⟨x.1, hx⟩ ⟨y.1, hy⟩,
      q'.support.map Subtype.val = q.support.map Subtype.val ∧
      q'.edges.map (Sym2.map Subtype.val) = q.edges.map (Sym2.map Subtype.val) := by
    intro x y q
    induction q with
    | nil => intro _ hx hy; exact ⟨.nil, rfl, rfl⟩
    | @cons x z y hxz q ih =>
      intro hq hx hy
      have hz : z.1 ∈ D := hq z (by simp)
      obtain ⟨q', hs, he⟩ := ih (fun u hu ↦ hq u (by simp [hu])) hz hy
      exact ⟨Walk.cons (hback hx hz hxz) q', by simp [hs], by simp [he]⟩
  have hwD : w.1 ∈ D := hsupp w (Walk.start_mem_support _)
  obtain ⟨c', hs, he⟩ := hmem c hsupp hwD hwD
  refine hB c' ?_
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨(List.nodup_map_iff (Sym2.map.injective (f := (Subtype.val : ↥(D : Set V) → V))
      Subtype.val_injective)).mp (he ▸ hc.isTrail.edges_nodup.map
      (Sym2.map.injective (f := (Subtype.val : ↥(U : Set V) → V)) Subtype.val_injective)),
      fun hnil ↦ ?_, ?_⟩
  · have hlen : c.edges.length = 0 := by
      simpa [hnil] using congrArg List.length he.symm
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons _ _ => simp at hlen
  · refine (List.nodup_map_iff Subtype.val_injective).mp ?_
    rw [List.map_tail, hs, ← List.map_tail]
    exact hc.support_nodup.map Subtype.val_injective

private lemma exists_tree_cut_of_connected_partition [DecidableEq V] {G : SimpleGraph V}
    {U D₁ D₂ : Finset V} (hU : (G.induce (U : Set V)).Connected) (hdisj : Disjoint D₁ D₂)
    (hunion : D₁ ∪ D₂ = U) (hD₁ : (G.induce (D₁ : Set V)).Connected)
    (hD₂ : (G.induce (D₂ : Set V)).Connected) : G.HasTreeCutSplit U D₁ D₂ := by
  obtain ⟨u, hu, v, hv, huv⟩ := exists_adj_between_of_union_connected (hunion ▸ hU) hdisj
    (Finset.nonempty_iff_ne_empty.mpr fun h ↦ by simpa [h] using hD₁.nonempty)
    (Finset.nonempty_iff_ne_empty.mpr fun h ↦ by simpa [h] using hD₂.nonempty)
  obtain ⟨T₁, hT₁le, hT₁⟩ := hD₁.exists_isTree_le
  obtain ⟨T₂, hT₂le, hT₂⟩ := hD₂.exists_isTree_le
  let a : ↥(U : Set V) := ⟨u, hunion ▸ Finset.mem_union_left D₂ hu⟩
  let b : ↥(U : Set V) := ⟨v, hunion ▸ Finset.mem_union_right D₁ hv⟩
  have hab_ne : a ≠ b := fun h ↦ huv.ne (congrArg Subtype.val h)
  let T : SimpleGraph ↥(U : Set V) :=
    { Adj := fun x y ↦
        (∃ (hx : x.1 ∈ D₁) (hy : y.1 ∈ D₁), T₁.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
        (∃ (hx : x.1 ∈ D₂) (hy : y.1 ∈ D₂), T₂.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
        s(x, y) = s(a, b)
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨hx, hy, hxy⟩ | ⟨hx, hy, hxy⟩ | hxy
        · exact .inl ⟨hy, hx, hxy.symm⟩
        · exact .inr (.inl ⟨hy, hx, hxy.symm⟩)
        · exact .inr (.inr (by rwa [Sym2.eq_swap]))⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨_, _, hxx⟩ | ⟨_, _, hxx⟩ | hxx
        · exact T₁.loopless.irrefl _ hxx
        · exact T₂.loopless.irrefl _ hxx
        · rcases Sym2.eq_iff.mp hxx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact hab_ne (by grind)⟩ }
  have hTU : T ≤ G.induce (U : Set V) := fun _ _ hxy ↦ by
    rcases hxy with ⟨_, _, h⟩ | ⟨_, _, h⟩ | h
    · exact hT₁le h
    · exact hT₂le h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact huv; exact huv.symm]
  have habT : T.Adj a b := .inr (.inr rfl)
  have hnot_cross : ∀ {x y : ↥(U : Set V)}, (T.deleteEdges {s(a, b)}).Adj x y →
      (x.1 ∈ D₁ ↔ y.1 ∈ D₁) := fun hxy ↦ by
    obtain ⟨hTxy, hne⟩ := deleteEdges_adj.mp hxy
    rcases hTxy with ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩ | h
    · exact iff_of_true hx hy
    · exact iff_of_false (Finset.disjoint_right.mp hdisj hx) (Finset.disjoint_right.mp hdisj hy)
    · exact (hne h).elim
  have hreach_side₁ : ∀ {x : ↥(U : Set V)}, (T.deleteEdges {s(a, b)}).Reachable a x → x.1 ∈ D₁ := by
    intro x ⟨p⟩
    suffices key : ∀ {y z : ↥(U : Set V)} (q : (T.deleteEdges {s(a, b)}).Walk y z),
        y.1 ∈ D₁ → z.1 ∈ D₁ from key p hu
    intro _ _ q; induction q with
    | nil => exact id
    | cons h _ ih => exact fun hy ↦ ih ((hnot_cross h).mp hy)
  have hreach_side₂ : ∀ {x : ↥(U : Set V)}, (T.deleteEdges {s(a, b)}).Reachable b x → x.1 ∈ D₂ := by
    intro x ⟨p⟩
    suffices key : ∀ {y z : ↥(U : Set V)} (q : (T.deleteEdges {s(a, b)}).Walk y z),
        y.1 ∈ D₂ → z.1 ∈ D₂ from key p hv
    intro _ _ q; induction q with
    | nil => exact id
    | @cons y w _ h _ ih =>
      intro hy; have hwU : w.1 ∈ D₁ ∪ D₂ := hunion ▸ w.2
      exact ih ((Finset.mem_union.mp hwU).resolve_left fun hw₁ ↦
        Finset.disjoint_right.mp hdisj hy ((hnot_cross h).mpr hw₁))
  let f₁ : T₁ →g T.deleteEdges {s(a, b)} :=
    { toFun := fun z ↦ ⟨z.1, hunion ▸ Finset.mem_union_left D₂ z.2⟩
      map_rel' := fun {z w} hzw ↦ deleteEdges_adj.mpr ⟨.inl ⟨z.2, w.2, hzw⟩, fun he ↦ by
        rcases Sym2.eq_iff.mp he with ⟨_, hwb⟩ | ⟨hzb, _⟩
        · have hwv : w.1 = v := congrArg Subtype.val hwb
          exact Finset.disjoint_right.mp hdisj hv (hwv ▸ w.2)
        · have hzv : z.1 = v := congrArg Subtype.val hzb
          exact Finset.disjoint_right.mp hdisj hv (hzv ▸ z.2)⟩ }
  let f₂ : T₂ →g T.deleteEdges {s(a, b)} :=
    { toFun := fun z ↦ ⟨z.1, hunion ▸ Finset.mem_union_right D₁ z.2⟩
      map_rel' := fun {z w} hzw ↦ deleteEdges_adj.mpr ⟨.inr (.inl ⟨z.2, w.2, hzw⟩), fun he ↦ by
        rcases Sym2.eq_iff.mp he with ⟨hza, _⟩ | ⟨_, hwa⟩
        · have hzu : z.1 = u := congrArg Subtype.val hza
          exact Finset.disjoint_left.mp hdisj hu (hzu ▸ z.2)
        · have hwu : w.1 = u := congrArg Subtype.val hwa
          exact Finset.disjoint_left.mp hdisj hu (hwu ▸ w.2)⟩ }
  have hlift₁ : ∀ {x : ↥(U : Set V)} (hx : x.1 ∈ D₁),
      (T.deleteEdges {s(a, b)}).Reachable a x := fun hx ↦
    let ⟨p⟩ := hT₁.connected ⟨u, hu⟩ ⟨_, hx⟩; ⟨p.map f₁⟩
  have hlift₂ : ∀ {x : ↥(U : Set V)} (hx : x.1 ∈ D₂),
      (T.deleteEdges {s(a, b)}).Reachable b x := fun hx ↦
    let ⟨p⟩ := hT₂.connected ⟨v, hv⟩ ⟨_, hx⟩; ⟨p.map f₂⟩
  have hconnT : T.Connected := connected_iff_exists_forall_reachable _ |>.mpr ⟨a, fun x ↦ by
    have hxU : x.1 ∈ D₁ ∪ D₂ := by rw [hunion]; exact x.2
    rcases Finset.mem_union.mp hxU with hx₁ | hx₂
    · exact (hlift₁ hx₁).mono (deleteEdges_le _)
    · exact habT.reachable.trans ((hlift₂ hx₂).mono (deleteEdges_le _))⟩
  have hbridge : T.IsBridge s(a, b) :=
    isBridge_iff.mpr fun hreach ↦ Finset.disjoint_right.mp hdisj hv (hreach_side₁ hreach)
  have hacycT : T.IsAcyclic := by
    rw [isAcyclic_iff_forall_not_isCycle]
    intro w c hc
    have hnot : s(a, b) ∉ c.edges := hbridge.notMem_edges_of_isCycle hc
    have hc_edges : ∀ e ∈ c.edges, e ∉ ({s(a, b)} : Set (Sym2 ↥(U : Set V))) := fun e he hmem ↦
      hnot (Set.mem_singleton_iff.mp hmem ▸ he)
    let c' := c.toDeleteEdges {s(a, b)} hc_edges
    have hc' : c'.IsCycle := hc.transfer _
    have hcw : ∀ z ∈ c'.support, (z.1 ∈ D₁ ↔ w.1 ∈ D₁) := fun z hz ↦ by
      obtain ⟨p⟩ := (c'.takeUntil z hz).reachable
      suffices key : ∀ {x y : ↥(U : Set V)} (q : (T.deleteEdges {s(a, b)}).Walk x y),
          (x.1 ∈ D₁ ↔ y.1 ∈ D₁) from (key p).symm
      intro _ _ q; induction q with | nil => rfl | cons h _ ih => exact (hnot_cross h).trans ih
    have hwU : w.1 ∈ D₁ ∪ D₂ := by rw [hunion]; exact w.2
    rcases Finset.mem_union.mp hwU with hw₁ | hw₂
    · exact not_isCycle_of_subset_tree hT₁.isAcyclic (fun hx hy hxy ↦ by
        obtain ⟨hTxy, hne⟩ := deleteEdges_adj.mp hxy
        rcases hTxy with ⟨_, _, h⟩ | ⟨hx', _, _⟩ | h
        · exact h
        · exact (Finset.disjoint_right.mp hdisj hx' hx).elim
        · exact (hne h).elim) c' hc' fun z hz ↦ (hcw z hz).mpr hw₁
    · exact not_isCycle_of_subset_tree hT₂.isAcyclic (fun hx hy hxy ↦ by
        obtain ⟨hTxy, hne⟩ := deleteEdges_adj.mp hxy
        rcases hTxy with ⟨hx', _, _⟩ | ⟨_, _, h⟩ | h
        · exact (Finset.disjoint_left.mp hdisj hx' hx).elim
        · exact h
        · exact (hne h).elim) c' hc' fun z hz ↦ by
        have hzU : z.1 ∈ D₁ ∪ D₂ := by rw [hunion]; exact z.2
        exact (Finset.mem_union.mp hzU).resolve_left fun hz₁ ↦
          Finset.disjoint_right.mp hdisj hw₂ ((hcw z hz).mp hz₁)
  refine ⟨T, hTU, ⟨hconnT, hacycT⟩, a, b, habT, ?_, ?_⟩
  · ext z; simp only [Finset.mem_coe, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun hz ↦ ⟨⟨z, hunion ▸ Finset.mem_union_left D₂ hz⟩, hlift₁ hz, rfl⟩,
      fun ⟨_, hx, hxz⟩ ↦ hxz ▸ hreach_side₁ hx⟩
  · ext z; simp only [Finset.mem_coe, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun hz ↦ ⟨⟨z, hunion ▸ Finset.mem_union_right D₁ hz⟩, hlift₂ hz, rfl⟩,
      fun ⟨_, hx, hxz⟩ ↦ hxz ▸ hreach_side₂ hx⟩

/-- A pair `(D₁, D₂)` is a tree-cut split of `U` in `G` iff `G[U]` is connected and `(D₁, D₂)`
is a bipartition of `U` into two connected induced subgraphs. -/
theorem hasTreeCutSplit_iff_connected_partition [DecidableEq V] {G : SimpleGraph V}
    {U D₁ D₂ : Finset V} :
    G.HasTreeCutSplit U D₁ D₂ ↔
      (G.induce (U : Set V)).Connected ∧ Disjoint D₁ D₂ ∧ D₁ ∪ D₂ = U ∧
        (G.induce (D₁ : Set V)).Connected ∧ (G.induce (D₂ : Set V)).Connected := by
  refine ⟨fun h ↦ ?_, fun ⟨hU, hdisj, hunion, hD₁, hD₂⟩ ↦
    exists_tree_cut_of_connected_partition hU hdisj hunion hD₁ hD₂⟩
  obtain ⟨T, hTU, hT, a, b, hab, hD₁, hD₂⟩ := h
  have hbr : T.IsBridge s(a, b) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab
  refine ⟨hT.connected.mono hTU, Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_, ?_,
    connected_induce_of_subset_val hTU hD₁ (connected_induce_bridgeReach a b), ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hD₁ ▸ Finset.mem_coe.mpr hz₁
    obtain ⟨y, hy, hyx⟩ := hD₂ ▸ Finset.mem_coe.mpr hz₂
    exact isBridge_iff.mp hbr (hx.trans ((Subtype.ext hyx : y = x) ▸ hy).symm)
  · ext z; simp only [Finset.mem_union]
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro (hz | hz)
      · obtain ⟨x, _, rfl⟩ := hD₁ ▸ Finset.mem_coe.mpr hz; exact x.2
      · obtain ⟨x, _, rfl⟩ := hD₂ ▸ Finset.mem_coe.mpr hz; exact x.2
    · rcases reachable_bridge_or_swap hT.connected ⟨z, hz⟩ with hzx | hzx
      · exact .inl (Finset.mem_coe.mp (hD₁.symm ▸ ⟨⟨z, hz⟩, hzx, rfl⟩))
      · exact .inr (Finset.mem_coe.mp (hD₂.symm ▸ ⟨⟨z, hz⟩, hzx, rfl⟩))
  · have hD₂' : (D₂ : Set V) =
        Subtype.val '' {x : ↥(U : Set V) | (T.deleteEdges {s(b, a)}).Reachable b x} := by
      simpa [Sym2.eq_swap] using hD₂
    exact connected_induce_of_subset_val hTU hD₂' (connected_induce_bridgeReach b a)

/-- If `G.HasTreeCutSplit U D₁ D₂`, then `G[U]` is connected. -/
theorem HasTreeCutSplit.connected_union {G : SimpleGraph V} {U D₁ D₂ : Finset V}
    (h : G.HasTreeCutSplit U D₁ D₂) : (G.induce (U : Set V)).Connected := by
  classical exact (hasTreeCutSplit_iff_connected_partition.mp h).1

/-- If `G.HasTreeCutSplit U D₁ D₂`, then `D₁` and `D₂` are disjoint. -/
theorem HasTreeCutSplit.disjoint {G : SimpleGraph V} {U D₁ D₂ : Finset V}
    (h : G.HasTreeCutSplit U D₁ D₂) : Disjoint D₁ D₂ := by
  classical exact (hasTreeCutSplit_iff_connected_partition.mp h).2.1

/-- If `G.HasTreeCutSplit U D₁ D₂`, then `D₁ ∪ D₂ = U`. -/
theorem HasTreeCutSplit.union_eq [DecidableEq V] {G : SimpleGraph V} {U D₁ D₂ : Finset V}
    (h : G.HasTreeCutSplit U D₁ D₂) : D₁ ∪ D₂ = U :=
  (hasTreeCutSplit_iff_connected_partition.mp h).2.2.1

/-- If `G.HasTreeCutSplit U D₁ D₂`, then `G[D₁]` is connected. -/
theorem HasTreeCutSplit.connected_left {G : SimpleGraph V} {U D₁ D₂ : Finset V}
    (h : G.HasTreeCutSplit U D₁ D₂) : (G.induce (D₁ : Set V)).Connected := by
  classical exact (hasTreeCutSplit_iff_connected_partition.mp h).2.2.2.1

/-- If `G.HasTreeCutSplit U D₁ D₂`, then `G[D₂]` is connected. -/
theorem HasTreeCutSplit.connected_right {G : SimpleGraph V} {U D₁ D₂ : Finset V}
    (h : G.HasTreeCutSplit U D₁ D₂) : (G.induce (D₂ : Set V)).Connected := by
  classical exact (hasTreeCutSplit_iff_connected_partition.mp h).2.2.2.2

/-- Graph isomorphisms preserve and reflect `HasTreeCutSplit`. -/
theorem Iso.hasTreeCutSplit_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (U D₁ D₂ : Finset V) :
    H.HasTreeCutSplit (U.map e.toEquiv.toEmbedding) (D₁.map e.toEquiv.toEmbedding)
        (D₂.map e.toEquiv.toEmbedding) ↔ G.HasTreeCutSplit U D₁ D₂ := by
  classical
  simp only [hasTreeCutSplit_iff_connected_partition, Finset.disjoint_map,
    ← Finset.map_union, Finset.map_inj]
  rw [(induceMapIso e U).connected_iff, (induceMapIso e D₁).connected_iff,
    (induceMapIso e D₂).connected_iff]

end TreeCutSplit

/-! ### ReCom Steps and ReCom Metagraph -/

section ReComMetagraph

variable {V W : Type*}

/-- Single-step recombination (*ReCom*) transition between two finite partitions of `R`:
`P₁ ≠ P₂` and `P₂` is obtained from `P₁` by merging two adjacent parts `D₁ ≠ D₂` of `P₁` and
splitting `D₁ ∪ D₂` along a spanning-tree edge cut into two size-`s` parts `D₁', D₂'`. -/
def IsReComStep [DecidableEq V] (G : SimpleGraph V) {R : Finset V} (s : ℕ)
    (P₁ P₂ : Finpartition R) : Prop :=
  P₁ ≠ P₂ ∧ ∃ D₁ ∈ P₁.parts, ∃ D₂ ∈ P₁.parts, D₁ ≠ D₂ ∧
    (∃ u ∈ D₁, ∃ v ∈ D₂, G.Adj u v) ∧
    ∃ D₁' D₂' : Finset V, G.HasTreeCutSplit (D₁ ∪ D₂) D₁' D₂' ∧
      D₁'.card = s ∧ D₂'.card = s ∧
      P₂.parts = insert D₁' (insert D₂' ((P₁.parts.erase D₁).erase D₂))

/-- Definitional expansion of `SimpleGraph.IsReComStep`. -/
theorem isReComStep_def [DecidableEq V] (G : SimpleGraph V) {R : Finset V} (s : ℕ)
    (P₁ P₂ : Finpartition R) :
    G.IsReComStep s P₁ P₂ =
      (P₁ ≠ P₂ ∧ ∃ D₁ ∈ P₁.parts, ∃ D₂ ∈ P₁.parts, D₁ ≠ D₂ ∧
        (∃ u ∈ D₁, ∃ v ∈ D₂, G.Adj u v) ∧
        ∃ D₁' D₂' : Finset V, G.HasTreeCutSplit (D₁ ∪ D₂) D₁' D₂' ∧
          D₁'.card = s ∧ D₂'.card = s ∧
          P₂.parts = insert D₁' (insert D₂' ((P₁.parts.erase D₁).erase D₂))) := rfl

/-- Characterization of `IsReComStep` in terms of connected balanced bipartitions. -/
theorem isReComStep_iff [DecidableEq V] {G : SimpleGraph V} {R : Finset V} {s : ℕ}
    {P₁ P₂ : Finpartition R} :
    G.IsReComStep s P₁ P₂ ↔
      P₁ ≠ P₂ ∧ ∃ D₁ ∈ P₁.parts, ∃ D₂ ∈ P₁.parts, D₁ ≠ D₂ ∧
        (∃ u ∈ D₁, ∃ v ∈ D₂, G.Adj u v) ∧
        ∃ D₁' D₂' : Finset V, (G.induce ((D₁ ∪ D₂ : Finset V) : Set V)).Connected ∧
          Disjoint D₁' D₂' ∧ D₁' ∪ D₂' = D₁ ∪ D₂ ∧
          (G.induce (D₁' : Set V)).Connected ∧ (G.induce (D₂' : Set V)).Connected ∧
          D₁'.card = s ∧ D₂'.card = s ∧
          P₂.parts = insert D₁' (insert D₂' ((P₁.parts.erase D₁).erase D₂)) := by
  simp only [IsReComStep, hasTreeCutSplit_iff_connected_partition, and_assoc]

/-- Characterization of `IsReComStep` when the starting partition is a districting. -/
theorem IsDistricting.isReComStep_iff [DecidableEq V] {G : SimpleGraph V} {R : Finset V} {s : ℕ}
    {P₁ P₂ : Finpartition R} (hP₁ : G.IsDistricting R s P₁) :
    G.IsReComStep s P₁ P₂ ↔
      P₁ ≠ P₂ ∧ ∃ D₁ ∈ P₁.parts, ∃ D₂ ∈ P₁.parts, D₁ ≠ D₂ ∧
        (∃ u ∈ D₁, ∃ v ∈ D₂, G.Adj u v) ∧
        ∃ D₁' D₂' : Finset V, Disjoint D₁' D₂' ∧ D₁' ∪ D₂' = D₁ ∪ D₂ ∧
          (G.induce (D₁' : Set V)).Connected ∧ (G.induce (D₂' : Set V)).Connected ∧
          D₁'.card = s ∧ D₂'.card = s ∧
          P₂.parts = insert D₁' (insert D₂' ((P₁.parts.erase D₁).erase D₂)) := by
  rw [SimpleGraph.isReComStep_iff]
  refine and_congr_right fun _ ↦ exists_congr fun D₁ ↦ and_congr_right fun hD₁ ↦
    exists_congr fun D₂ ↦ and_congr_right fun hD₂ ↦ and_congr_right fun _ ↦
      and_congr_right fun ⟨u, hu, v, hv, huv⟩ ↦ exists_congr fun D₁' ↦ exists_congr fun D₂' ↦ ?_
  simp [connected_union_of_adj_between (hP₁.connected_part hD₁) (hP₁.connected_part hD₂) hu hv huv]

/-- A ReCom step starting from a districting produces a districting. -/
theorem IsReComStep.isDistricting_right [DecidableEq V] {G : SimpleGraph V} {R : Finset V}
    {s : ℕ} {P₁ P₂ : Finpartition R} (hP₁ : G.IsDistricting R s P₁)
    (hstep : G.IsReComStep s P₁ P₂) : G.IsDistricting R s P₂ := by
  obtain ⟨_, D₁, _, D₂, _, _, _, D₁', D₂', hsplit, hc₁, hc₂, hparts⟩ := hstep
  intro D hD
  rw [hparts, Finset.mem_insert, Finset.mem_insert] at hD
  rcases hD with rfl | rfl | hD
  · exact ⟨hsplit.connected_left, hc₁⟩
  · exact ⟨hsplit.connected_right, hc₂⟩
  · exact hP₁ D (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hD))

/-- A ReCom step from a districting is reversible. -/
theorem IsReComStep.symm [DecidableEq V] {G : SimpleGraph V} {R : Finset V} {s : ℕ}
    {P₁ P₂ : Finpartition R} (hP₁ : G.IsDistricting R s P₁)
    (hstep : G.IsReComStep s P₁ P₂) : G.IsReComStep s P₂ P₁ := by
  obtain ⟨hne, D₁, hD₁, D₂, hD₂, hDne, -, D₁', D₂', hsplit, _, _, hparts⟩ := hstep
  obtain ⟨⟨x₁, hx₁⟩⟩ := hsplit.connected_left.nonempty
  obtain ⟨⟨x₂, hx₂⟩⟩ := hsplit.connected_right.nonempty
  have hD'ne : D₁' ≠ D₂' := fun heq ↦ Finset.disjoint_left.mp hsplit.disjoint hx₁ (heq ▸ hx₁)
  have hnot_rest : ∀ {X : Finset V}, X ⊆ D₁ ∪ D₂ → X.Nonempty →
      X ∉ (P₁.parts.erase D₁).erase D₂ := fun hsub ⟨x, hx⟩ hmem ↦ by
    have hmem' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
    rcases Finset.mem_union.mp (hsub hx) with h | h
    · exact Finset.disjoint_left.mp
        (P₁.disjoint hmem' hD₁ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmem))) hx h
    · exact Finset.disjoint_left.mp
        (P₁.disjoint hmem' hD₂ (Finset.ne_of_mem_erase hmem)) hx h
  have herase_eq : (P₂.parts.erase D₁').erase D₂' = (P₁.parts.erase D₁).erase D₂ := by
    rw [hparts, Finset.erase_insert (by simp [hD'ne,
        hnot_rest (by rw [← hsplit.union_eq]; exact Finset.subset_union_left) ⟨x₁, hx₁⟩]),
      Finset.erase_insert (hnot_rest (by rw [← hsplit.union_eq]; exact Finset.subset_union_right)
        ⟨x₂, hx₂⟩)]
  refine ⟨hne.symm, D₁', by rw [hparts]; simp, D₂', by rw [hparts]; simp, hD'ne,
    exists_adj_between_of_union_connected (hsplit.union_eq.symm ▸ hsplit.connected_union)
      hsplit.disjoint ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩, D₁, D₂, ?_, hP₁.card_part hD₁, hP₁.card_part hD₂, ?_⟩
  · rw [hasTreeCutSplit_iff_connected_partition]
    exact ⟨hsplit.union_eq.symm ▸ hsplit.connected_union, P₁.disjoint hD₁ hD₂ hDne,
      hsplit.union_eq.symm, hP₁.connected_part hD₁, hP₁.connected_part hD₂⟩
  · rw [herase_eq, Finset.insert_erase (Finset.mem_erase.mpr ⟨hDne.symm, hD₂⟩),
      Finset.insert_erase hD₁]

/-- ReCom adjacency is symmetric on districtings. -/
theorem isReComStep_comm [DecidableEq V] {G : SimpleGraph V} {R : Finset V} {s : ℕ}
    {P₁ P₂ : Finpartition R} (hP₁ : G.IsDistricting R s P₁) (hP₂ : G.IsDistricting R s P₂) :
    G.IsReComStep s P₁ P₂ ↔ G.IsReComStep s P₂ P₁ :=
  ⟨fun h ↦ h.symm hP₁, fun h ↦ h.symm hP₂⟩

private lemma isReComStep_map_iso [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {R : Finset V} {s : ℕ} {P₁ P₂ : Finpartition R}
    (hstep : G.IsReComStep s P₁ P₂) :
    H.IsReComStep s (mapFinpartition e.toEquiv P₁) (mapFinpartition e.toEquiv P₂) := by
  obtain ⟨hne, D₁, hD₁, D₂, hD₂, hDne, ⟨u, hu, v, hv, huv⟩, E₁, E₂, hsplit, hc₁, hc₂, hparts⟩ :=
    hstep
  refine ⟨fun h ↦ hne (mapFinpartition_injective e.toEquiv h),
    D₁.map e.toEquiv.toEmbedding, (mem_mapFinpartition_parts e.toEquiv).mpr ⟨D₁, hD₁, rfl⟩,
    D₂.map e.toEquiv.toEmbedding, (mem_mapFinpartition_parts e.toEquiv).mpr ⟨D₂, hD₂, rfl⟩,
    fun h ↦ hDne (Finset.map_inj.mp h),
    ⟨e u, Finset.mem_map_of_mem _ hu, e v, Finset.mem_map_of_mem _ hv, e.map_adj_iff.mpr huv⟩,
    E₁.map e.toEquiv.toEmbedding, E₂.map e.toEquiv.toEmbedding, ?_, by simp [hc₁],
    by simp [hc₂], ?_⟩
  · rw [← Finset.map_union]
    exact (e.hasTreeCutSplit_iff (D₁ ∪ D₂) E₁ E₂).mpr hsplit
  · ext X
    simp only [mapFinpartition_parts, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply, Finset.mem_insert, Finset.mem_erase, hparts]
    constructor
    · rintro ⟨A, rfl | rfl | ⟨hAD₂, hAD₁, hA⟩, rfl⟩
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨fun h ↦ hAD₂ (Finset.map_inj.mp h),
          fun h ↦ hAD₁ (Finset.map_inj.mp h), A, hA, rfl⟩)
    · rintro (rfl | rfl | ⟨hXD₂, hXD₁, A, hA, rfl⟩)
      · exact ⟨E₁, .inl rfl, rfl⟩
      · exact ⟨E₂, .inr (.inl rfl), rfl⟩
      · exact ⟨A, .inr (.inr ⟨fun h ↦ hXD₂ (congrArg _ h), fun h ↦ hXD₁ (congrArg _ h), hA⟩), rfl⟩

/-- Graph isomorphisms preserve and reflect `IsReComStep`. -/
theorem Iso.isReComStep_iff [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {R : Finset V} {s : ℕ} (P₁ P₂ : Finpartition R) :
    H.IsReComStep s (mapFinpartition e.toEquiv P₁) (mapFinpartition e.toEquiv P₂) ↔
      G.IsReComStep s P₁ P₂ := by
  refine ⟨fun h ↦ ?_, isReComStep_map_iso e⟩
  have hcopy : (R.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = R := by
    rw [Finset.map_map]; ext x; simp
  have h' := isReComStep_map_iso e.symm h
  have heq : ∀ P : Finpartition R,
      (mapFinpartition e.symm.toEquiv (mapFinpartition e.toEquiv P)).copy hcopy = P := fun P ↦ by
    ext A; simp only [Finpartition.copy_parts, mem_mapFinpartition_parts]
    refine ⟨?_, fun hA ↦ ⟨A.map e.toEquiv.toEmbedding, ⟨A, hA, rfl⟩, by
      rw [Finset.map_map]; ext x; simp⟩⟩
    rintro ⟨B, ⟨C, hC, rfl⟩, rfl⟩
    rw [Finset.map_map]; convert hC; ext x; simp
  rcases h' with ⟨hne, D₁, hD₁, D₂, hD₂, hDne, hcross, E₁, E₂, hsplit, hc₁, hc₂, hparts⟩
  have h1 := congrArg Finpartition.parts (heq P₁)
  have h2 := congrArg Finpartition.parts (heq P₂)
  rw [Finpartition.copy_parts] at h1 h2
  rw [h1] at hD₁ hD₂ hparts
  rw [h2] at hparts
  exact ⟨fun hp ↦ hne (Finpartition.ext (by rw [h1, h2, hp])),
    D₁, hD₁, D₂, hD₂, hDne, hcross, E₁, E₂, hsplit, hc₁, hc₂, hparts⟩

/-- The *ReCom metagraph* of `G` on vertex subset `R` with district size `s`: its vertices are
all `s`-districtings of `R` in `G`, and two districtings are adjacent iff they differ by a single
ReCom move. -/
def reComMetagraph [DecidableEq V] (G : SimpleGraph V) (R : Finset V) (s : ℕ) :
    SimpleGraph {P : Finpartition R // G.IsDistricting R s P} where
  Adj P₁ P₂ := G.IsReComStep s P₁.1 P₂.1
  symm := ⟨fun P₁ _ h ↦ h.symm P₁.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.reComMetagraph`. -/
theorem reComMetagraph_def [DecidableEq V] (G : SimpleGraph V) (R : Finset V) (s : ℕ) :
    G.reComMetagraph R s =
      { Adj := fun P₁ P₂ ↦ G.IsReComStep s P₁.1 P₂.1
        symm := ⟨fun P₁ _ h ↦ h.symm P₁.2⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem reComMetagraph_adj [DecidableEq V] {G : SimpleGraph V} {R : Finset V} {s : ℕ}
    {P₁ P₂ : {P : Finpartition R // G.IsDistricting R s P}} :
    (G.reComMetagraph R s).Adj P₁ P₂ ↔ G.IsReComStep s P₁.1 P₂.1 :=
  Iff.rfl

/-- Characterization of adjacency in `SimpleGraph.reComMetagraph`. -/
theorem reComMetagraph_adj_iff [DecidableEq V] {G : SimpleGraph V} {R : Finset V} {s : ℕ}
    {P₁ P₂ : {P : Finpartition R // G.IsDistricting R s P}} :
    (G.reComMetagraph R s).Adj P₁ P₂ ↔
      P₁ ≠ P₂ ∧ ∃ D₁ ∈ P₁.1.parts, ∃ D₂ ∈ P₁.1.parts, D₁ ≠ D₂ ∧
        (∃ u ∈ D₁, ∃ v ∈ D₂, G.Adj u v) ∧
        ∃ D₁' D₂' : Finset V, Disjoint D₁' D₂' ∧ D₁' ∪ D₂' = D₁ ∪ D₂ ∧
          (G.induce (D₁' : Set V)).Connected ∧ (G.induce (D₂' : Set V)).Connected ∧
          D₁'.card = s ∧ D₂'.card = s ∧
          P₂.1.parts = insert D₁' (insert D₂' ((P₁.1.parts.erase D₁).erase D₂)) := by
  rw [reComMetagraph_adj, P₁.2.isReComStep_iff, ne_eq, ne_eq, Subtype.ext_iff]

/-- Graph isomorphism between ReCom metagraphs induced by `e : G ≃g H`. -/
def reComMetagraphIso [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (R : Finset V) (s : ℕ) :
    G.reComMetagraph R s ≃g H.reComMetagraph (R.map e.toEquiv.toEmbedding) s where
  toFun P := ⟨mapFinpartition e.toEquiv P.1, P.2.map_iso e⟩
  invFun Q :=
    have hcopy : (R.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = R := by
      rw [Finset.map_map]; ext x; simp
    ⟨(mapFinpartition e.symm.toEquiv Q.1).copy hcopy, fun D hD ↦ by
      rw [Finpartition.copy_parts] at hD; exact (Q.2.map_iso e.symm) D hD⟩
  left_inv P := Subtype.ext (by
    ext A; simp only [Finpartition.copy_parts, mem_mapFinpartition_parts]
    refine ⟨?_, fun hA ↦ ⟨A.map e.toEquiv.toEmbedding, ⟨A, hA, rfl⟩, by
      rw [Finset.map_map]; ext x; simp⟩⟩
    rintro ⟨B, ⟨C, hC, rfl⟩, rfl⟩; rw [Finset.map_map]; convert hC; ext x; simp)
  right_inv Q := Subtype.ext (by
    ext D; simp only [mem_mapFinpartition_parts, Finpartition.copy_parts]
    refine ⟨?_, fun hD ↦ ⟨D.map e.symm.toEquiv.toEmbedding, ⟨D, hD, rfl⟩, by
      rw [Finset.map_map]; ext x; simp⟩⟩
    rintro ⟨B, ⟨C, hC, rfl⟩, rfl⟩; rw [Finset.map_map]; convert hC; ext x; simp)
  map_rel_iff' {P₁ P₂} := e.isReComStep_iff P₁.1 P₂.1

@[simp]
theorem reComMetagraphIso_apply [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (R : Finset V) (s : ℕ)
    (P : {P : Finpartition R // G.IsDistricting R s P}) :
    (reComMetagraphIso e R s P).1 = mapFinpartition e.toEquiv P.1 := rfl

@[simp]
theorem reComMetagraphIso_symm_apply_parts [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (R : Finset V) (s : ℕ)
    (Q : {Q : Finpartition (R.map e.toEquiv.toEmbedding) //
      H.IsDistricting (R.map e.toEquiv.toEmbedding) s Q}) :
    ((reComMetagraphIso e R s).symm Q).1.parts = (mapFinpartition e.symm.toEquiv Q.1).parts := rfl

private lemma subset_of_no_cross_edges [DecidableEq V] {G : SimpleGraph V} {D₁ D₂ D' : Finset V}
    (hD' : (G.induce (D' : Set V)).Connected) (hsub : D' ⊆ D₁ ∪ D₂)
    (hno : ∀ u ∈ D₁, ∀ v ∈ D₂, ¬ G.Adj u v) {x : V} (hxD' : x ∈ D') (hxD₁ : x ∈ D₁) :
    D' ⊆ D₁ := fun y hyD' ↦ by
  obtain ⟨p⟩ := hD' ⟨x, hxD'⟩ ⟨y, hyD'⟩
  suffices key : ∀ {a b : ↥(D' : Set V)} (q : (G.induce (D' : Set V)).Walk a b),
      a.1 ∈ D₁ → b.1 ∈ D₁ from key p hxD₁
  intro _ _ q; induction q with
  | nil => exact id
  | @cons a c _ hac _ ih =>
    exact fun ha ↦
      ih ((Finset.mem_union.mp (hsub c.2)).resolve_right fun hc₂ ↦ hno a.1 ha c.1 hc₂ hac)

/-- Any two-district ReCom metagraph (`R.card = 2 * s`) is connected whenever nonempty. -/
theorem connected_reComMetagraph_two_districts [DecidableEq V] {G : SimpleGraph V} {R : Finset V}
    {s : ℕ} (hcard : R.card = 2 * s)
    (hne : Nonempty {P : Finpartition R // G.IsDistricting R s P}) :
    (G.reComMetagraph R s).Connected := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hR : R = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
    have hsub : Subsingleton {P : Finpartition R // G.IsDistricting R 0 P} := ⟨fun P₁ P₂ ↦ by
      apply Subtype.ext; ext D
      have hnone : ∀ (P : Finpartition R), D ∉ P.parts := fun P hD ↦ by
        obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hD
        exact Finset.notMem_empty x (hR ▸ P.le hD hx)
      exact iff_of_false (hnone P₁.1) (hnone P₂.1)⟩
    exact { preconnected := Preconnected.of_subsingleton, nonempty := hne }
  · refine { nonempty := hne, preconnected := fun P₁ P₂ ↦ ?_ }
    by_cases hpeq : P₁ = P₂
    · rw [hpeq]
    · obtain ⟨D₁, D₂, hDne, hparts₁⟩ := Finset.card_eq_two.mp
        (Nat.eq_of_mul_eq_mul_right hs (hcard ▸ P₁.2.card_parts_mul))
      obtain ⟨D₁', D₂', hD'ne, hparts₂⟩ := Finset.card_eq_two.mp
        (Nat.eq_of_mul_eq_mul_right hs (hcard ▸ P₂.2.card_parts_mul))
      have hD₁ : D₁ ∈ P₁.1.parts := by rw [hparts₁]; simp
      have hD₂ : D₂ ∈ P₁.1.parts := by rw [hparts₁]; simp
      have hD₁' : D₁' ∈ P₂.1.parts := by rw [hparts₂]; simp
      have hD₂' : D₂' ∈ P₂.1.parts := by rw [hparts₂]; simp
      have hunion₁ : D₁ ∪ D₂ = R := by
        simpa [hparts₁, Finset.biUnion_insert] using P₁.1.biUnion_parts
      have hunion₂ : D₁' ∪ D₂' = R := by
        simpa [hparts₂, Finset.biUnion_insert] using P₂.1.biUnion_parts
      have hunion_eq : D₁' ∪ D₂' = D₁ ∪ D₂ := hunion₂.trans hunion₁.symm
      have hadj_cross : ∃ u ∈ D₁, ∃ v ∈ D₂, G.Adj u v := by
        by_contra hno; push Not at hno
        obtain ⟨x, hx⟩ := P₂.2.nonempty_part hD₁'
        have hdisj₁ : Disjoint D₁ D₂ := P₁.1.disjoint hD₁ hD₂ hDne
        have hdisj₂ : Disjoint D₁' D₂' := P₂.1.disjoint hD₁' hD₂' hD'ne
        rcases Finset.mem_union.mp (hunion_eq ▸ Finset.mem_union_left D₂' hx) with hx₁ | hx₂
        · have heq₁ : D₁' = D₁ := Finset.eq_of_subset_of_card_le
            (subset_of_no_cross_edges (P₂.2.connected_part hD₁')
              (by rw [← hunion_eq]; exact Finset.subset_union_left) hno hx hx₁)
            (by rw [P₁.2.card_part hD₁, P₂.2.card_part hD₁'])
          have heq₂ : D₂' = D₂ := by
            rw [← Finset.union_sdiff_cancel_left hdisj₂, hunion_eq, heq₁,
              Finset.union_sdiff_cancel_left hdisj₁]
          exact hpeq (Subtype.ext (Finpartition.ext (by rw [hparts₁, hparts₂, heq₁, heq₂])))
        · have heq₁ : D₁' = D₂ := Finset.eq_of_subset_of_card_le
            (subset_of_no_cross_edges (P₂.2.connected_part hD₁')
              (by rw [Finset.union_comm D₂ D₁, ← hunion_eq]; exact Finset.subset_union_left)
              (fun u hu v hv hadj ↦ hno v hv u hu hadj.symm) hx hx₂)
            (by rw [P₁.2.card_part hD₂, P₂.2.card_part hD₁'])
          have heq₂ : D₂' = D₁ := by
            rw [← Finset.union_sdiff_cancel_left hdisj₂, hunion_eq, heq₁,
              Finset.union_sdiff_cancel_right hdisj₁]
          exact hpeq (Subtype.ext (Finpartition.ext (by
            rw [hparts₁, hparts₂, heq₁, heq₂, Finset.pair_comm])))
      have herase_empty : (P₁.1.parts.erase D₁).erase D₂ = ∅ := by
        rw [hparts₁]; ext X; simp [Finset.mem_erase]; tauto
      exact Adj.reachable (reComMetagraph_adj_iff.mpr ⟨hpeq, D₁, hD₁, D₂, hD₂, hDne, hadj_cross,
        D₁', D₂', P₂.1.disjoint hD₁' hD₂' hD'ne, hunion_eq, P₂.2.connected_part hD₁',
        P₂.2.connected_part hD₂', P₂.2.card_part hD₁', P₂.2.card_part hD₂',
        by rw [herase_empty, hparts₂]; rfl⟩)

end ReComMetagraph

end SimpleGraph
