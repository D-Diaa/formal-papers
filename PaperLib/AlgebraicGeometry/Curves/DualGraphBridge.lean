module

public import PaperLib.AlgebraicGeometry.Curves.WeightedDualGraph
public import PaperLib.AlgebraicGeometry.NodalCurveSpecialization.DualGraphSmoothing.Clutching

import Mathlib.Tactic.Abel

/-!
# Bridges, Clutching Decomposition, and Divisor Rank on Dual Graphs

This module develops bridge theory, bridge-clutching decomposition, bridge-deleted 2-edge-connected
blocks, commutation of `virtualLoopless` with external clutching, reduced-divisor gluing across a
bridge, subadditivity of Baker–Norine and Amini–Caporaso vertex-weighted ranks across a bridge,
and hyperelliptic bridge heredity on `TauCeti.DualGraph`.

## Main declarations

* `TauCeti.DualGraph.IsBridge`, `TauCeti.DualGraph.isBridge_iff_smoothingVertex_ne`,
  `TauCeti.DualGraph.IsBridge.smoothingVertex_ne`, `TauCeti.DualGraph.IsBridge.endpoint_ne`,
  `TauCeti.DualGraph.IsBridge.of_iso`, `TauCeti.DualGraph.bridgeFinset`,
  `TauCeti.DualGraph.bridgeCount`, `TauCeti.DualGraph.IsBridgeFree`,
  `TauCeti.DualGraph.isBridgeFree_iff_bridgeCount_eq_zero`: bridges, bridge count, and
  bridge-free dual graphs.
* `TauCeti.DualGraph.isBridge_clutch_none`, `TauCeti.DualGraph.isBridge_clutch_some_inl_iff`,
  `TauCeti.DualGraph.isBridge_clutch_some_inr_iff`, `TauCeti.DualGraph.bridgeCount_clutch`:
  bridge classification and bridge-count additivity under external clutching.
* `TauCeti.DualGraph.forgetMarkings`, `TauCeti.DualGraph.bridgeLeft`,
  `TauCeti.DualGraph.bridgeRight`, `TauCeti.DualGraph.bridgeClutchIso`,
  `TauCeti.DualGraph.arithmeticGenus_bridgeLeft_add_bridgeRight`,
  `TauCeti.DualGraph.bridgeCount_bridgeLeft_add_bridgeRight`,
  `TauCeti.DualGraph.bridgeCount_bridgeLeft_lt`, `TauCeti.DualGraph.bridgeCount_bridgeRight_lt`:
  bridge-clutching decomposition and genus/bridge-count additivity.
* `TauCeti.DualGraph.bridgeBlock`, `TauCeti.DualGraph.card_vertex_smoothing_bridgeFinset_compl`,
  `TauCeti.DualGraph.sum_arithmeticGenus_bridgeBlock`, `TauCeti.DualGraph.isBridgeFree_bridgeBlock`,
  `TauCeti.DualGraph.clutchBridgeBlockIndexEquiv`, `TauCeti.DualGraph.clutchBridgeBlockIsoLeft`,
  `TauCeti.DualGraph.clutchBridgeBlockIsoRight`, `TauCeti.DualGraph.bridgeBlock_clutch_iso`:
  bridge-deleted 2-edge-connected blocks and clutching decomposition of blocks.
* `TauCeti.DualGraph.clutchVirtualLooplessIso`,
  `TauCeti.DualGraph.weightedRank_clutch_eq_bakerNorineRank_virtualClutch`: commutation of
  `virtualLoopless` with external clutching.
* `TauCeti.DualGraph.LinearlyEquiv.clutch_sumElim`,
  `TauCeti.DualGraph.clutch_linearlyEquiv_shift`,
  `TauCeti.DualGraph.isReducedDiv_clutch_shift`: linear equivalence and gluing of reduced divisors
  across a bridge.
* `TauCeti.DualGraph.bakerNorineRank_clutch_subadd`,
  `TauCeti.DualGraph.weightedRank_clutch_le`,
  `TauCeti.DualGraph.weightedRank_clutch_le_sub_single`: Baker–Norine and vertex-weighted rank
  subadditivity across a bridge.
* `TauCeti.DualGraph.IsHyperelliptic.clutch_left_or_genus_le_one`,
  `TauCeti.DualGraph.IsHyperelliptic.clutch_right_or_genus_le_one`,
  `TauCeti.DualGraph.IsHyperelliptic.bridgeLeft_or_genus_le_one`,
  `TauCeti.DualGraph.IsHyperelliptic.bridgeRight_or_genus_le_one`: hyperelliptic bridge heredity.
* `TauCeti.DualGraph.isBridgeFree_thetaGraph`, `TauCeti.DualGraph.isBridge_clutch_thetaGraph_none`,
  `TauCeti.DualGraph.not_isBridgeFree_clutch_thetaGraph`,
  `TauCeti.DualGraph.weightedRank_clutch_thetaGraph_lt`: `[Nontrivial]` witnesses and strict
  subadditivity example on clutched theta graphs.
-/

@[expose] public section

namespace TauCeti

namespace DualGraph

open Finset

universe u u₁ u₂ v w

/-! ### Bridges, bridge count, and isomorphism invariance -/

section Bridges

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- An edge `e` of `G` is a bridge if deleting `e` disconnects `G` into `2` connected components,
equivalently `G.smoothing ({e}ᶜ)` has `2` vertices. -/
def IsBridge (e : G.Edge) : Prop :=
  Fintype.card (G.smoothing ({e}ᶜ : Finset G.Edge)).Vertex = 2

/-- Definitional equation for `DualGraph.IsBridge`. -/
lemma isBridge_def (e : G.Edge) :
    G.IsBridge e = (Fintype.card (G.smoothing ({e}ᶜ : Finset G.Edge)).Vertex = 2) := rfl

/-- Characterization of `G.IsBridge e` as `G.smoothing ({e}ᶜ)` having `2` vertices. -/
@[grind =]
lemma isBridge_iff (e : G.Edge) :
    G.IsBridge e ↔ Fintype.card (G.smoothing ({e}ᶜ : Finset G.Edge)).Vertex = 2 := Iff.rfl

/-- Classical decidability of `G.IsBridge e`. -/
noncomputable instance instDecidableIsBridge (e : G.Edge) : Decidable (G.IsBridge e) :=
  inferInstanceAs (Decidable (Fintype.card (G.smoothing ({e}ᶜ : Finset G.Edge)).Vertex = 2))

/-- Classical decidability of membership in `G.baseLocus D`. -/
noncomputable instance instDecidableMemBaseLocus (D : G.Vertex → ℤ) (v : G.Vertex) :
    Decidable (v ∈ G.baseLocus D) :=
  inferInstanceAs (Decidable (G.bakerNorineRank (D - Pi.single v 1) = G.bakerNorineRank D))

/-- Classical decidability of membership in `G.weightedBaseLocus D`. -/
noncomputable instance instDecidableMemWeightedBaseLocus (D : G.Vertex → ℤ) (v : G.Vertex) :
    Decidable (v ∈ G.weightedBaseLocus D) :=
  inferInstanceAs (Decidable (G.weightedRank (D - Pi.single v 1) = G.weightedRank D))

/-- An edge `e` is a bridge iff its two endpoints lie in distinct connected components after
deleting `e`. -/
theorem isBridge_iff_smoothingVertex_ne (e : G.Edge) :
    G.IsBridge e ↔
      G.smoothingVertex ({e}ᶜ : Finset G.Edge) (G.endpoint e 0) ≠
        G.smoothingVertex ({e}ᶜ : Finset G.Edge) (G.endpoint e 1) := by
  refine ⟨fun he hEq ↦ ?_, fun hne ↦ ?_⟩
  · have hall (v w : G.Vertex) :
        G.smoothingVertex ({e}ᶜ : Finset G.Edge) v =
          G.smoothingVertex ({e}ᶜ : Finset G.Edge) w := by
      induction G.connected v w with
      | refl => rfl
      | @tail a b _ hab ih =>
        refine ih.trans ?_
        obtain ⟨e', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hab
        · by_cases he' : e' = e
          · subst he'; exact hEq
          · exact G.smoothingVertex_endpoint ({e}ᶜ : Finset G.Edge)
              (mem_compl.mpr (mt mem_singleton.mp he')) 0 1
        · by_cases he' : e' = e
          · subst he'; exact hEq.symm
          · exact G.smoothingVertex_endpoint ({e}ᶜ : Finset G.Edge)
              (mem_compl.mpr (mt mem_singleton.mp he')) 1 0
    have hle : Fintype.card (G.smoothing ({e}ᶜ : Finset G.Edge)).Vertex ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr ⟨fun x y ↦ by
        obtain ⟨v, rfl⟩ := G.smoothingVertex_surjective ({e}ᶜ : Finset G.Edge) x
        obtain ⟨w, rfl⟩ := G.smoothingVertex_surjective ({e}ᶜ : Finset G.Edge) y
        exact hall v w⟩
    rw [isBridge_iff] at he; omega
  · have hlt : 1 < Fintype.card (G.smoothing ({e}ᶜ : Finset G.Edge)).Vertex :=
      Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩
    have h1 := G.card_edge_smoothing ({e}ᶜ : Finset G.Edge)
    have h2 := card_add_card_compl ({e} : Finset G.Edge)
    rw [card_singleton] at h2
    have hle := (G.smoothing ({e}ᶜ : Finset G.Edge)).card_vertex_le_card_edge_add_one
    rw [isBridge_iff]; omega

/-- An edge `e` is a bridge iff there exists a 2-coloring of `G.Vertex` separating the endpoints
of `e` while remaining constant on the endpoints of every other edge. -/
theorem isBridge_iff_exists_sep (e : G.Edge) :
    G.IsBridge e ↔
      ∃ f : G.Vertex → Bool,
        f (G.endpoint e 0) ≠ f (G.endpoint e 1) ∧
          ∀ e' : G.Edge, e' ≠ e → f (G.endpoint e' 0) = f (G.endpoint e' 1) := by
  rw [G.isBridge_iff_smoothingVertex_ne e]
  refine ⟨fun hne ↦ ⟨fun v ↦ decide (G.smoothingVertex ({e}ᶜ : Finset G.Edge) v =
        G.smoothingVertex ({e}ᶜ : Finset G.Edge) (G.endpoint e 0)), by simp [hne.symm],
      fun e' he' ↦ by
        dsimp only
        rw [G.smoothingVertex_endpoint ({e}ᶜ : Finset G.Edge)
          (mem_compl.mpr (mt mem_singleton.mp he')) 0 1]⟩,
    fun ⟨f, hsep, hconst⟩ hEq ↦ hsep (apply_eq_apply_of_smoothingVertex_eq f
      (fun e' he' ↦ hconst e' (mt mem_singleton.mpr (mem_compl.mp he'))) hEq)⟩

variable {G} in
/-- The two endpoints of a bridge lie in distinct components of `G.smoothing ({e}ᶜ)`. -/
theorem IsBridge.smoothingVertex_ne {e : G.Edge} (he : G.IsBridge e) :
    G.smoothingVertex ({e}ᶜ : Finset G.Edge) (G.endpoint e 0) ≠
      G.smoothingVertex ({e}ᶜ : Finset G.Edge) (G.endpoint e 1) :=
  (G.isBridge_iff_smoothingVertex_ne e).mp he

variable {G} in
/-- A bridge cannot be a self-loop: its two endpoints are distinct vertices. -/
theorem IsBridge.endpoint_ne {e : G.Edge} (he : G.IsBridge e) :
    G.endpoint e 0 ≠ G.endpoint e 1 :=
  fun h ↦ he.smoothingVertex_ne (congrArg (G.smoothingVertex ({e}ᶜ : Finset G.Edge)) h)

variable {G} in
/-- For a bridge `e`, every component of `G.smoothing ({e}ᶜ)` contains `G.endpoint e 0` or
`G.endpoint e 1`. -/
theorem IsBridge.smoothingVertex_eq_or {e : G.Edge} (he : G.IsBridge e)
    (x : (G.smoothing ({e}ᶜ : Finset G.Edge)).Vertex) :
    x = G.smoothingVertex ({e}ᶜ : Finset G.Edge) (G.endpoint e 0) ∨
      x = G.smoothingVertex ({e}ᶜ : Finset G.Edge) (G.endpoint e 1) := by
  have huniv : ({G.smoothingVertex ({e}ᶜ : Finset G.Edge) (G.endpoint e 0),
      G.smoothingVertex ({e}ᶜ : Finset G.Edge) (G.endpoint e 1)} :
      Finset (G.smoothing ({e}ᶜ : Finset G.Edge)).Vertex) = univ :=
    eq_univ_of_card _ (by rw [card_pair he.smoothingVertex_ne, he])
  have hx : x ∈ ({G.smoothingVertex ({e}ᶜ : Finset G.Edge) (G.endpoint e 0),
      G.smoothingVertex ({e}ᶜ : Finset G.Edge) (G.endpoint e 1)} :
      Finset (G.smoothing ({e}ᶜ : Finset G.Edge)).Vertex) := huniv ▸ mem_univ x
  simpa only [mem_insert, mem_singleton] using hx

/-- The finite set of all bridges of `G`. -/
noncomputable def bridgeFinset : Finset G.Edge := Finset.univ.filter G.IsBridge

/-- Definitional equation for `DualGraph.bridgeFinset`. -/
lemma bridgeFinset_def : G.bridgeFinset = Finset.univ.filter G.IsBridge := rfl

/-- Membership characterization for `G.bridgeFinset`. -/
@[simp, grind =]
lemma mem_bridgeFinset_iff (e : G.Edge) : e ∈ G.bridgeFinset ↔ G.IsBridge e := by
  simp [bridgeFinset_def]

/-- The number of bridges of `G`. -/
noncomputable def bridgeCount : ℕ := G.bridgeFinset.card

/-- Definitional equation for `DualGraph.bridgeCount`. -/
lemma bridgeCount_def : G.bridgeCount = G.bridgeFinset.card := rfl

/-- A dual graph `G` is bridge-free (2-edge-connected) if none of its edges is a bridge. -/
def IsBridgeFree : Prop := ∀ e : G.Edge, ¬ G.IsBridge e

/-- Definitional equation for `DualGraph.IsBridgeFree`. -/
lemma isBridgeFree_def : G.IsBridgeFree = (∀ e : G.Edge, ¬ G.IsBridge e) := rfl

/-- Characterization of `G.IsBridgeFree` as having no bridge edges. -/
@[grind =]
lemma isBridgeFree_iff : G.IsBridgeFree ↔ ∀ e : G.Edge, ¬ G.IsBridge e := Iff.rfl

/-- A dual graph is bridge-free iff its bridge count is `0`. -/
theorem isBridgeFree_iff_bridgeCount_eq_zero : G.IsBridgeFree ↔ G.bridgeCount = 0 := by
  rw [isBridgeFree_iff, bridgeCount_def, card_eq_zero, eq_empty_iff_forall_notMem]; simp

/-- Reindexing markings preserves bridges. -/
theorem isBridge_reindex_iff {κ : Type w} (f : κ → ι) (e : G.Edge) :
    (G.reindex f).IsBridge e ↔ G.IsBridge e := by
  rw [(G.reindex f).isBridge_iff_exists_sep e, G.isBridge_iff_exists_sep e]

/-- Reindexing markings preserves the bridge finset. -/
theorem bridgeFinset_reindex {κ : Type w} (f : κ → ι) :
    (G.reindex f).bridgeFinset = G.bridgeFinset := by
  ext e; simp only [mem_bridgeFinset_iff, G.isBridge_reindex_iff f]

/-- Reindexing markings preserves the bridge count. -/
theorem bridgeCount_reindex {κ : Type w} (f : κ → ι) :
    (G.reindex f).bridgeCount = G.bridgeCount := by
  rw [bridgeCount_def, bridgeCount_def, G.bridgeFinset_reindex f]

/-- Reindexing markings preserves bridge-freeness. -/
theorem isBridgeFree_reindex_iff {κ : Type w} (f : κ → ι) :
    (G.reindex f).IsBridgeFree ↔ G.IsBridgeFree := by
  simp only [isBridgeFree_iff, G.isBridge_reindex_iff f]

/-- Reindexing markings preserves Baker–Norine rank. -/
theorem bakerNorineRank_reindex {κ : Type w} (f : κ → ι) (D : G.Vertex → ℤ) :
    (G.reindex f).bakerNorineRank D = G.bakerNorineRank D := by
  have hset : (G.reindex f).bakerNorineRankSet D = G.bakerNorineRankSet D := by
    ext r
    simp only [mem_bakerNorineRankSet_iff, hasEffectiveLinearlyEquiv_iff, linearlyEquiv_iff,
      prinDiv_def, halfEdgeLink_def]
  rw [bakerNorineRank_def, bakerNorineRank_def, hset]

private lemma bakerNorineRank_virtualLoopless_reindex {κ : Type w} (f : κ → ι)
    (D : G.virtualLoopless.Vertex → ℤ) :
    (G.reindex f).virtualLoopless.bakerNorineRank D = G.virtualLoopless.bakerNorineRank D := by
  let φ : (G.reindex f).virtualLoopless.Iso (G.virtualLoopless.reindex f) :=
    { vertexEquiv := Equiv.refl _, edgeEquiv := Equiv.refl _
      ends_edgeEquiv := fun e ↦ by
        rcases e with e₀ | ⟨m, k⟩ <;> rw [ends_def, ends_def, Sym2.map_mk] <;> rfl
      genus_vertexEquiv := fun _ ↦ rfl, vertexEquiv_marking := fun _ ↦ rfl }
  exact (φ.bakerNorineRank_comp D).trans (G.virtualLoopless.bakerNorineRank_reindex f D)

/-- Reindexing markings preserves vertex-weighted rank. -/
theorem weightedRank_reindex {κ : Type w} (f : κ → ι) (D : G.Vertex → ℤ) :
    (G.reindex f).weightedRank D = G.weightedRank D :=
  G.bakerNorineRank_virtualLoopless_reindex f (G.virtualExtend D)

/-- Reindexing markings preserves hyperellipticity. -/
theorem isHyperelliptic_reindex_iff {κ : Type w} (f : κ → ι) :
    (G.reindex f).IsHyperelliptic ↔ G.IsHyperelliptic := by
  simp only [isHyperelliptic_iff, arithmeticGenus_reindex,
    G.bakerNorineRank_virtualLoopless_reindex f]

variable {G}

/-- Dual-graph isomorphisms preserve bridges. -/
theorem IsBridge.of_iso {H : DualGraph.{u₂, v} ι} (φ : G.Iso H) {e : G.Edge} (he : G.IsBridge e) :
    H.IsBridge (φ.edgeEquiv e) := by
  rw [H.isBridge_iff_exists_sep]
  obtain ⟨f, hsep, hconst⟩ := (G.isBridge_iff_exists_sep e).mp he
  refine ⟨f ∘ φ.vertexEquiv.symm, ?_, fun e' he' ↦ ?_⟩
  · rcases Sym2.eq_iff.mp (φ.mk_endpoint_edgeEquiv e) with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp only [Function.comp_apply, h0, h1, Equiv.symm_apply_apply]
    exacts [hsep, hsep.symm]
  · obtain ⟨e₀, rfl⟩ := φ.edgeEquiv.surjective e'
    have he₀ : e₀ ≠ e := fun h ↦ he' (congrArg φ.edgeEquiv h)
    rcases Sym2.eq_iff.mp (φ.mk_endpoint_edgeEquiv e₀) with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp only [Function.comp_apply, h0, h1, Equiv.symm_apply_apply]
    exacts [hconst e₀ he₀, (hconst e₀ he₀).symm]

/-- Dual-graph isomorphisms preserve the bridge predicate in both directions. -/
@[simp, grind =]
theorem Iso.isBridge_edgeEquiv_iff {H : DualGraph.{u₂, v} ι} (φ : G.Iso H) (e : G.Edge) :
    H.IsBridge (φ.edgeEquiv e) ↔ G.IsBridge e :=
  ⟨fun h ↦ by simpa using h.of_iso φ.symm, fun h ↦ h.of_iso φ⟩

/-- Isomorphic dual graphs have the same bridge count. -/
theorem Iso.bridgeCount_eq {H : DualGraph.{u₂, v} ι} (φ : G.Iso H) :
    G.bridgeCount = H.bridgeCount := by
  rw [bridgeCount_def, bridgeCount_def]
  refine Finset.card_nbij φ.edgeEquiv
    (fun e he ↦ (H.mem_bridgeFinset_iff _).mpr ((φ.isBridge_edgeEquiv_iff e).mpr
      ((G.mem_bridgeFinset_iff e).mp he)))
    (fun _ _ _ _ h ↦ φ.edgeEquiv.injective h) fun e' he' ↦ ?_
  obtain ⟨e, rfl⟩ := φ.edgeEquiv.surjective e'
  exact ⟨e, (G.mem_bridgeFinset_iff e).mpr
    ((φ.isBridge_edgeEquiv_iff e).mp ((H.mem_bridgeFinset_iff _).mp he')), rfl⟩

/-- Dual-graph isomorphisms preserve bridge-freeness. -/
theorem IsBridgeFree.of_iso {H : DualGraph.{u₂, v} ι} (φ : G.Iso H) (hG : G.IsBridgeFree) :
    H.IsBridgeFree := by
  rw [isBridgeFree_iff_bridgeCount_eq_zero, ← φ.bridgeCount_eq]
  exact G.isBridgeFree_iff_bridgeCount_eq_zero.mp hG

end Bridges

/-! ### Bridges under external clutching and bridge-clutching decomposition -/

section BridgeClutching

variable {ι : Type v} {κ : Type w}
  (G₁ : DualGraph.{u₁, v} (Option ι)) (G₂ : DualGraph.{u₂, w} (Option κ))

/-- The newly created clutching edge `none` in `G₁.clutch G₂` is always a bridge. -/
theorem isBridge_clutch_none : (G₁.clutch G₂).IsBridge none := by
  rw [(G₁.clutch G₂).isBridge_iff_exists_sep]
  refine ⟨Sum.elim (fun _ ↦ false) (fun _ ↦ true), by simp, ?_⟩
  rintro (_ | (e₁ | e₂)) hne
  exacts [(hne rfl).elim, rfl, rfl]

/-- A left edge `some (.inl e)` is a bridge in `G₁.clutch G₂` iff `e` is a bridge in `G₁`. -/
theorem isBridge_clutch_some_inl_iff (e : G₁.Edge) :
    (G₁.clutch G₂).IsBridge (some (.inl e)) ↔ G₁.IsBridge e := by
  rw [(G₁.clutch G₂).isBridge_iff_exists_sep, G₁.isBridge_iff_exists_sep]
  refine ⟨fun ⟨f, hsep, hconst⟩ ↦ ⟨f ∘ Sum.inl, hsep, fun e' he' ↦
      hconst (some (.inl e')) fun h ↦ he' (Sum.inl.inj (Option.some.inj h))⟩,
    fun ⟨f₁, hsep, hconst⟩ ↦ ⟨Sum.elim f₁ (fun _ ↦ f₁ (G₁.marking none)), hsep, ?_⟩⟩
  rintro (_ | (e₁ | e₂)) hne
  exacts [rfl, hconst e₁ fun h ↦ hne (by rw [h]), rfl]

/-- A right edge `some (.inr e)` is a bridge in `G₁.clutch G₂` iff `e` is a bridge in `G₂`. -/
theorem isBridge_clutch_some_inr_iff (e : G₂.Edge) :
    (G₁.clutch G₂).IsBridge (some (.inr e)) ↔ G₂.IsBridge e := by
  rw [(G₁.clutch G₂).isBridge_iff_exists_sep, G₂.isBridge_iff_exists_sep]
  refine ⟨fun ⟨f, hsep, hconst⟩ ↦ ⟨f ∘ Sum.inr, hsep, fun e' he' ↦
      hconst (some (.inr e')) fun h ↦ he' (Sum.inr.inj (Option.some.inj h))⟩,
    fun ⟨f₂, hsep, hconst⟩ ↦ ⟨Sum.elim (fun _ ↦ f₂ (G₂.marking none)) f₂, hsep, ?_⟩⟩
  rintro (_ | (e₁ | e₂)) hne
  exacts [rfl, rfl, hconst e₂ fun h ↦ hne (by rw [h])]

/-- External clutching adds bridge counts plus `1` for the clutching bridge `none`. -/
@[simp, grind =]
theorem bridgeCount_clutch :
    (G₁.clutch G₂).bridgeCount = G₁.bridgeCount + G₂.bridgeCount + 1 := by
  simp only [bridgeCount_def, bridgeFinset_def, card_filter, Fintype.sum_option,
    Fintype.sum_sum_type, G₁.isBridge_clutch_none G₂, G₁.isBridge_clutch_some_inl_iff G₂,
    G₁.isBridge_clutch_some_inr_iff G₂, ↓reduceIte]
  omega

end BridgeClutching

section BridgeDecomposition

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- Forget all markings of `G`, reindexing onto `PEmpty : Type 0`. -/
abbrev forgetMarkings : DualGraph.{u, 0} PEmpty := G.reindex PEmpty.elim

/-- The left bridge component of `G` at `e`: the cut component of `G.cutComponent {e}` containing
`G.endpoint e 0`, with gluing marking `none` at `G.endpoint e 0`. -/
noncomputable abbrev bridgeLeft (e : G.Edge) : DualGraph.{u, 0} (Option PEmpty) :=
  (G.cutComponent {e} (G.smoothingVertex ({e}ᶜ : Finset G.Edge) (G.endpoint e 0))).reindex
    (Option.elim' ⟨.inr (⟨e, mem_singleton_self e⟩, 0), by simp⟩ PEmpty.elim)

/-- The right bridge component of `G` at `e`: the cut component of `G.cutComponent {e}` containing
`G.endpoint e 1`, with gluing marking `none` at `G.endpoint e 1`. -/
noncomputable abbrev bridgeRight (e : G.Edge) : DualGraph.{u, 0} (Option PEmpty) :=
  (G.cutComponent {e} (G.smoothingVertex ({e}ᶜ : Finset G.Edge) (G.endpoint e 1))).reindex
    (Option.elim' ⟨.inr (⟨e, mem_singleton_self e⟩, 1), by simp⟩ PEmpty.elim)

/-- **Bridge-clutching decomposition:** for any bridge `e` of `G`, `G.forgetMarkings` is isomorphic
to the external clutching of `G.bridgeLeft e` and `G.bridgeRight e` (forgetting markings). -/
noncomputable def bridgeClutchIso {e : G.Edge} (he : G.IsBridge e) :
    G.forgetMarkings.Iso ((G.bridgeLeft e).clutch (G.bridgeRight e)).forgetMarkings := by
  let x₀ := G.smoothingVertex ({e}ᶜ : Finset G.Edge) (G.endpoint e 0)
  have hne : x₀ ≠ G.smoothingVertex ({e}ᶜ : Finset G.Edge) (G.endpoint e 1) := he.smoothingVertex_ne
  have hor (v : G.Vertex) := he.smoothingVertex_eq_or (G.smoothingVertex ({e}ᶜ : Finset G.Edge) v)
  let vEquiv : G.Vertex ≃ (G.bridgeLeft e).Vertex ⊕ (G.bridgeRight e).Vertex :=
    { toFun := fun v ↦
        if hv : G.smoothingVertex ({e}ᶜ : Finset G.Edge) v = x₀ then .inl ⟨v, hv⟩
        else .inr ⟨v, (hor v).resolve_left hv⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by dsimp only; split_ifs <;> rfl
      right_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩)
        · exact dite_eq_left hv
        · exact dite_eq_right (fun h ↦ hne (h.symm.trans hv)) }
  let eEquiv : G.Edge ≃ Option ((G.bridgeLeft e).Edge ⊕ (G.bridgeRight e).Edge) :=
    { toFun := fun e' ↦
        if he' : e' = e then none
        else if hx : G.smoothingVertex ({e}ᶜ : Finset G.Edge) (G.endpoint e' 0) = x₀ then
          some (.inl ⟨e', mem_compl.mpr (mt mem_singleton.mp he'), hx⟩)
        else
          some (.inr ⟨e', mem_compl.mpr (mt mem_singleton.mp he'), (hor _).resolve_left hx⟩)
      invFun := fun o ↦ match o with
        | none => e | some (.inl e') => e'.1 | some (.inr e') => e'.1
      left_inv := fun e' ↦ by dsimp only; split_ifs with h <;> simp [h]
      right_inv := by
        rintro (_ | (⟨e', hm, hx⟩ | ⟨e', hm, hx⟩))
        · exact dite_eq_left rfl
        · have hne' : e' ≠ e := mt mem_singleton.mpr (mem_compl.mp hm)
          exact (dite_eq_right hne').trans (dite_eq_left hx)
        · have hne' : e' ≠ e := mt mem_singleton.mpr (mem_compl.mp hm)
          exact (dite_eq_right hne').trans (dite_eq_right fun h ↦ hne (h.symm.trans hx)) }
  refine
    { vertexEquiv := vEquiv, edgeEquiv := eEquiv, ends_edgeEquiv := fun e' ↦ ?_
      genus_vertexEquiv := fun v ↦ by
        by_cases hv : G.smoothingVertex ({e}ᶜ : Finset G.Edge) v = x₀
        · rw [show vEquiv v = .inl ⟨v, hv⟩ from dite_eq_left hv]; rfl
        · rw [show vEquiv v = .inr ⟨v, (hor v).resolve_left hv⟩ from dite_eq_right hv]; rfl
      vertexEquiv_marking := fun a ↦ PEmpty.elim a }
  rw [ends_def, ends_def, Sym2.map_mk]
  by_cases he' : e' = e
  · rw [show eEquiv e' = none from dite_eq_left he',
      show vEquiv (G.endpoint e' 0) = .inl ⟨G.endpoint e 0, rfl⟩ by
        rw [he']; exact dite_eq_left rfl,
      show vEquiv (G.endpoint e' 1) = .inr ⟨G.endpoint e 1, rfl⟩ by
        rw [he']; exact dite_eq_right hne.symm]
    simp [bridgeLeft, bridgeRight]
  · have hmem : e' ∈ ({e}ᶜ : Finset G.Edge) := mem_compl.mpr (mt mem_singleton.mp he')
    have hend := G.smoothingVertex_endpoint ({e}ᶜ : Finset G.Edge) hmem 0 1
    by_cases hx : G.smoothingVertex ({e}ᶜ : Finset G.Edge) (G.endpoint e' 0) = x₀
    · rw [show eEquiv e' = some (.inl ⟨e', hmem, hx⟩) from
          (dite_eq_right he').trans (dite_eq_left hx),
        show vEquiv (G.endpoint e' 0) = .inl ⟨G.endpoint e' 0, hx⟩ from dite_eq_left hx,
        show vEquiv (G.endpoint e' 1) = .inl ⟨G.endpoint e' 1, hend.symm.trans hx⟩ from
          dite_eq_left (hend.symm.trans hx)]
    · have hx1 : G.smoothingVertex ({e}ᶜ : Finset G.Edge) (G.endpoint e' 1) ≠ x₀ :=
        fun h ↦ hx (hend.trans h)
      rw [show eEquiv e' = some (.inr ⟨e', hmem, (hor _).resolve_left hx⟩) from
          (dite_eq_right he').trans (dite_eq_right hx),
        show vEquiv (G.endpoint e' 0) = .inr ⟨G.endpoint e' 0, (hor _).resolve_left hx⟩ from
          dite_eq_right hx,
        show vEquiv (G.endpoint e' 1) = .inr ⟨G.endpoint e' 1, (hor _).resolve_left hx1⟩ from
          dite_eq_right hx1]

/-- The bridge-clutching isomorphism sends `G.endpoint e 0` to the left gluing marking
`.inl ((G.bridgeLeft e).marking none)`. -/
@[simp, grind =]
theorem bridgeClutchIso_vertexEquiv_endpoint_zero {e : G.Edge} (he : G.IsBridge e) :
    (G.bridgeClutchIso he).vertexEquiv (G.endpoint e 0) =
      Sum.inl ((G.bridgeLeft e).marking none) :=
  (G.bridgeClutchIso he).vertexEquiv.eq_symm_apply.mp (by simp [bridgeClutchIso, bridgeLeft])

/-- The arithmetic genera of the two bridge components sum to `G.arithmeticGenus`. -/
theorem arithmeticGenus_bridgeLeft_add_bridgeRight {e : G.Edge} (he : G.IsBridge e) :
    (G.bridgeLeft e).arithmeticGenus + (G.bridgeRight e).arithmeticGenus = G.arithmeticGenus := by
  have h := (G.bridgeClutchIso he).arithmeticGenus_eq
  rw [arithmeticGenus_reindex, arithmeticGenus_reindex, arithmeticGenus_clutch] at h; exact h.symm

/-- The bridge counts of the two bridge components plus `1` equal `G.bridgeCount`. -/
theorem bridgeCount_bridgeLeft_add_bridgeRight {e : G.Edge} (he : G.IsBridge e) :
    (G.bridgeLeft e).bridgeCount + (G.bridgeRight e).bridgeCount + 1 = G.bridgeCount := by
  have h := (G.bridgeClutchIso he).bridgeCount_eq
  rw [G.bridgeCount_reindex, ((G.bridgeLeft e).clutch (G.bridgeRight e)).bridgeCount_reindex,
    bridgeCount_clutch] at h; exact h.symm

/-- The left bridge component has strictly fewer bridges than `G`. -/
theorem bridgeCount_bridgeLeft_lt {e : G.Edge} (he : G.IsBridge e) :
    (G.bridgeLeft e).bridgeCount < G.bridgeCount := by
  have := G.bridgeCount_bridgeLeft_add_bridgeRight he; omega

/-- The right bridge component has strictly fewer bridges than `G`. -/
theorem bridgeCount_bridgeRight_lt {e : G.Edge} (he : G.IsBridge e) :
    (G.bridgeRight e).bridgeCount < G.bridgeCount := by
  have := G.bridgeCount_bridgeLeft_add_bridgeRight he; omega

/-- Swapping the two factors of an external clutching gives an isomorphism after forgetting
markings. -/
def clutchSwapIso {ι : Type v} {κ : Type w}
    (G₁ : DualGraph.{u₁, v} (Option ι)) (G₂ : DualGraph.{u₂, w} (Option κ)) :
    (G₁.clutch G₂).forgetMarkings.Iso (G₂.clutch G₁).forgetMarkings where
  vertexEquiv := Equiv.sumComm G₁.Vertex G₂.Vertex
  edgeEquiv := Equiv.optionCongr (Equiv.sumComm G₁.Edge G₂.Edge)
  ends_edgeEquiv := by
    rintro (_ | (e₁ | e₂)) <;> rw [ends_def, ends_def, Sym2.map_mk]
    exacts [Sym2.eq_swap, rfl, rfl]
  genus_vertexEquiv := by rintro (v | v) <;> rfl
  vertexEquiv_marking := fun a ↦ PEmpty.elim a

end BridgeDecomposition

/-! ### Bridge-deleted 2-edge-connected blocks -/

section BridgeBlocks

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- The bridge-deleted 2-edge-connected block of `G` indexed by a component
`x : (G.smoothing G.bridgeFinsetᶜ).Vertex`. -/
noncomputable abbrev bridgeBlock (x : (G.smoothing G.bridgeFinsetᶜ).Vertex) :=
  G.cutComponent G.bridgeFinset x

/-- Bijection on bridge-block index sets induced by reindexing markings. -/
noncomputable def reindexBridgeBlockIndexEquiv {κ : Type w} (f : κ → ι) :
    (G.smoothing G.bridgeFinsetᶜ).Vertex ≃
      ((G.reindex f).smoothing (G.reindex f).bridgeFinsetᶜ).Vertex where
  toFun := G.smoothingVertexLift (S := G.bridgeFinsetᶜ)
    (fun v ↦ (G.reindex f).smoothingVertex (G.reindex f).bridgeFinsetᶜ v) fun e he ↦
      (G.reindex f).smoothingVertex_endpoint (G.reindex f).bridgeFinsetᶜ
        (by rwa [G.bridgeFinset_reindex f]) 0 1
  invFun := (G.reindex f).smoothingVertexLift (S := (G.reindex f).bridgeFinsetᶜ)
    (fun v ↦ G.smoothingVertex G.bridgeFinsetᶜ v) fun e he ↦
      G.smoothingVertex_endpoint G.bridgeFinsetᶜ (by rwa [G.bridgeFinset_reindex f] at he) 0 1
  left_inv x := by induction x using G.smoothingVertex_induction_on with | h v => simp
  right_inv y := by induction y using (G.reindex f).smoothingVertex_induction_on with | h v => simp

/-- Reindexing markings preserves each bridge block up to forgetting markings. -/
noncomputable def reindexBridgeBlockIso {κ : Type w} (f : κ → ι)
    (x : (G.smoothing G.bridgeFinsetᶜ).Vertex) :
    (G.bridgeBlock x).forgetMarkings.Iso
      ((G.reindex f).bridgeBlock (G.reindexBridgeBlockIndexEquiv f x)).forgetMarkings := by
  let ψ := G.reindexBridgeBlockIndexEquiv f
  have hψ (v : G.Vertex) : ψ (G.smoothingVertex G.bridgeFinsetᶜ v) =
      (G.reindex f).smoothingVertex (G.reindex f).bridgeFinsetᶜ v := by
    simp [ψ, reindexBridgeBlockIndexEquiv]
  refine Iso.ofInjective Subtype.val Subtype.val Subtype.val_injective
    (Equiv.subtypeEquivRight fun v ↦ by rw [← hψ v, ψ.injective.eq_iff]) (fun _ ↦ rfl)
    (Equiv.subtypeEquivRight fun e ↦ and_congr (by rw [G.bridgeFinset_reindex f])
      (by change G.smoothingVertex G.bridgeFinsetᶜ (G.endpoint e 0) = x ↔
            (G.reindex f).smoothingVertex (G.reindex f).bridgeFinsetᶜ (G.endpoint e 0) = ψ x
          rw [← hψ, ψ.injective.eq_iff]))
    (fun _ ↦ by rw [ends_def, ends_def, Sym2.map_mk, Sym2.map_mk]; rfl)
    (fun _ ↦ rfl) (fun a ↦ PEmpty.elim a)

/-- Bijection on bridge-block index sets induced by a dual-graph isomorphism. -/
noncomputable def isoBridgeBlockIndexEquiv {H : DualGraph.{u₂, v} ι} (φ : G.Iso H) :
    (G.smoothing G.bridgeFinsetᶜ).Vertex ≃ (H.smoothing H.bridgeFinsetᶜ).Vertex where
  toFun := G.smoothingVertexLift (S := G.bridgeFinsetᶜ)
    (fun v ↦ H.smoothingVertex H.bridgeFinsetᶜ (φ.vertexEquiv v)) fun e he ↦ by
      have hmem : φ.edgeEquiv e ∈ H.bridgeFinsetᶜ := by
        rw [mem_compl, H.mem_bridgeFinset_iff, φ.isBridge_edgeEquiv_iff]
        exact (G.mem_bridgeFinset_iff e).not.mp (mem_compl.mp he)
      rcases Sym2.eq_iff.mp (φ.mk_endpoint_edgeEquiv e) with ⟨k0, k1⟩ | ⟨k0, k1⟩ <;>
        rw [← k0, ← k1]
      · exact H.smoothingVertex_endpoint H.bridgeFinsetᶜ hmem 0 1
      · exact H.smoothingVertex_endpoint H.bridgeFinsetᶜ hmem 1 0
  invFun := H.smoothingVertexLift (S := H.bridgeFinsetᶜ)
    (fun w ↦ G.smoothingVertex G.bridgeFinsetᶜ (φ.symm.vertexEquiv w)) fun e' he' ↦ by
      have hmem : φ.symm.edgeEquiv e' ∈ G.bridgeFinsetᶜ := by
        rw [mem_compl, G.mem_bridgeFinset_iff, φ.symm.isBridge_edgeEquiv_iff]
        exact (H.mem_bridgeFinset_iff e').not.mp (mem_compl.mp he')
      rcases Sym2.eq_iff.mp (φ.symm.mk_endpoint_edgeEquiv e') with ⟨k0, k1⟩ | ⟨k0, k1⟩ <;>
        rw [← k0, ← k1]
      · exact G.smoothingVertex_endpoint G.bridgeFinsetᶜ hmem 0 1
      · exact G.smoothingVertex_endpoint G.bridgeFinsetᶜ hmem 1 0
  left_inv x := by induction x using G.smoothingVertex_induction_on with | h v => simp
  right_inv y := by induction y using H.smoothingVertex_induction_on with | h w => simp

/-- Dual-graph isomorphisms preserve each bridge block up to forgetting markings. -/
noncomputable def isoBridgeBlock {H : DualGraph.{u₂, v} ι} (φ : G.Iso H)
    (x : (G.smoothing G.bridgeFinsetᶜ).Vertex) :
    (G.bridgeBlock x).forgetMarkings.Iso
      (H.bridgeBlock (G.isoBridgeBlockIndexEquiv φ x)).forgetMarkings := by
  let ψ := G.isoBridgeBlockIndexEquiv φ
  have hψ (v : G.Vertex) : ψ (G.smoothingVertex G.bridgeFinsetᶜ v) =
      H.smoothingVertex H.bridgeFinsetᶜ (φ.vertexEquiv v) := by
    simp [ψ, isoBridgeBlockIndexEquiv]
  have hmem (e : G.Edge) : e ∈ G.bridgeFinsetᶜ ↔ φ.edgeEquiv e ∈ H.bridgeFinsetᶜ := by
    rw [mem_compl, mem_compl, G.mem_bridgeFinset_iff, H.mem_bridgeFinset_iff,
      φ.isBridge_edgeEquiv_iff]
  have he_iff (e : G.Edge) :
      (e ∈ G.bridgeFinsetᶜ ∧ G.smoothingVertex G.bridgeFinsetᶜ (G.endpoint e 0) = x) ↔
        (φ.edgeEquiv e ∈ H.bridgeFinsetᶜ ∧
          H.smoothingVertex H.bridgeFinsetᶜ (H.endpoint (φ.edgeEquiv e) 0) = ψ x) := by
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(hmem e).mp h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨(hmem e).mpr h1, ?_⟩⟩
    · rcases Sym2.eq_iff.mp (φ.mk_endpoint_edgeEquiv e) with ⟨k0, _⟩ | ⟨k0, _⟩
      · rw [k0, ← hψ, h2]
      · rw [k0, ← hψ, G.smoothingVertex_endpoint G.bridgeFinsetᶜ h1 1 0, h2]
    · have h1' := (hmem e).mpr h1
      rcases Sym2.eq_iff.mp (φ.mk_endpoint_edgeEquiv e) with ⟨k0, _⟩ | ⟨k0, _⟩
      · rw [k0, ← hψ] at h2; exact ψ.injective h2
      · rw [k0, ← hψ, G.smoothingVertex_endpoint G.bridgeFinsetᶜ h1' 1 0] at h2
        exact ψ.injective h2
  exact Iso.ofInjective (φ.vertexEquiv ∘ Subtype.val) Subtype.val Subtype.val_injective
    (φ.vertexEquiv.subtypeEquiv fun v ↦ by rw [← hψ v, ψ.injective.eq_iff]) (fun _ ↦ rfl)
    (φ.edgeEquiv.subtypeEquiv he_iff)
    (fun e ↦ by
      rw [ends_def, ends_def, Sym2.map_mk, Sym2.map_mk]; exact φ.mk_endpoint_edgeEquiv e.1)
    (fun v ↦ φ.genus_vertexEquiv v.1) (fun a ↦ PEmpty.elim a)

/-- Bijection between the bridge-block index set of `G₁.clutch G₂` and the disjoint union of the
bridge-block index sets of `G₁` and `G₂`. -/
noncomputable def clutchBridgeBlockIndexEquiv {κ : Type w}
    (G₁ : DualGraph.{u₁, v} (Option ι)) (G₂ : DualGraph.{u₂, w} (Option κ)) :
    ((G₁.clutch G₂).smoothing (G₁.clutch G₂).bridgeFinsetᶜ).Vertex ≃
      (G₁.smoothing G₁.bridgeFinsetᶜ).Vertex ⊕ (G₂.smoothing G₂.bridgeFinsetᶜ).Vertex where
  toFun := (G₁.clutch G₂).smoothingVertexLift (S := (G₁.clutch G₂).bridgeFinsetᶜ)
    (Sum.elim (Sum.inl ∘ G₁.smoothingVertex G₁.bridgeFinsetᶜ)
      (Sum.inr ∘ G₂.smoothingVertex G₂.bridgeFinsetᶜ)) fun e he ↦ by
    rcases e with _ | (e₁ | e₂)
    · exact False.elim ((mem_compl.mp he)
        (((G₁.clutch G₂).mem_bridgeFinset_iff none).mpr (G₁.isBridge_clutch_none G₂)))
    · have h1 : e₁ ∈ G₁.bridgeFinsetᶜ := by
        rw [mem_compl, G₁.mem_bridgeFinset_iff, ← G₁.isBridge_clutch_some_inl_iff G₂]
        exact ((G₁.clutch G₂).mem_bridgeFinset_iff _).not.mp (mem_compl.mp he)
      exact congrArg Sum.inl (G₁.smoothingVertex_endpoint G₁.bridgeFinsetᶜ h1 0 1)
    · have h2 : e₂ ∈ G₂.bridgeFinsetᶜ := by
        rw [mem_compl, G₂.mem_bridgeFinset_iff, ← G₁.isBridge_clutch_some_inr_iff G₂]
        exact ((G₁.clutch G₂).mem_bridgeFinset_iff _).not.mp (mem_compl.mp he)
      exact congrArg Sum.inr (G₂.smoothingVertex_endpoint G₂.bridgeFinsetᶜ h2 0 1)
  invFun := Sum.elim
    (G₁.smoothingVertexLift (S := G₁.bridgeFinsetᶜ)
      (fun v ↦ (G₁.clutch G₂).smoothingVertex (G₁.clutch G₂).bridgeFinsetᶜ (.inl v)) fun e₁ he₁ ↦ by
        have hmem : some (.inl e₁) ∈ (G₁.clutch G₂).bridgeFinsetᶜ := by
          rw [mem_compl, (G₁.clutch G₂).mem_bridgeFinset_iff, G₁.isBridge_clutch_some_inl_iff G₂]
          exact (G₁.mem_bridgeFinset_iff e₁).not.mp (mem_compl.mp he₁)
        exact (G₁.clutch G₂).smoothingVertex_endpoint (G₁.clutch G₂).bridgeFinsetᶜ hmem 0 1)
    (G₂.smoothingVertexLift (S := G₂.bridgeFinsetᶜ)
      (fun v ↦ (G₁.clutch G₂).smoothingVertex (G₁.clutch G₂).bridgeFinsetᶜ (.inr v)) fun e₂ he₂ ↦ by
        have hmem : some (.inr e₂) ∈ (G₁.clutch G₂).bridgeFinsetᶜ := by
          rw [mem_compl, (G₁.clutch G₂).mem_bridgeFinset_iff, G₁.isBridge_clutch_some_inr_iff G₂]
          exact (G₂.mem_bridgeFinset_iff e₂).not.mp (mem_compl.mp he₂)
        exact (G₁.clutch G₂).smoothingVertex_endpoint (G₁.clutch G₂).bridgeFinsetᶜ hmem 0 1)
  left_inv x := by
    induction x using (G₁.clutch G₂).smoothingVertex_induction_on with
    | h v => rcases v with v₁ | v₂ <;> simp
  right_inv y := by
    rcases y with x₁ | x₂
    · induction x₁ using G₁.smoothingVertex_induction_on with | h v₁ => simp
    · induction x₂ using G₂.smoothingVertex_induction_on with | h v₂ => simp

/-- Every bridge block of `G₁` is isomorphic (forgetting markings) to the corresponding bridge
block of `G₁.clutch G₂`. -/
noncomputable def clutchBridgeBlockIsoLeft {κ : Type w}
    (G₁ : DualGraph.{u₁, v} (Option ι)) (G₂ : DualGraph.{u₂, w} (Option κ))
    (x₁ : (G₁.smoothing G₁.bridgeFinsetᶜ).Vertex) :
    (G₁.bridgeBlock x₁).forgetMarkings.Iso
      ((G₁.clutch G₂).bridgeBlock
        ((clutchBridgeBlockIndexEquiv G₁ G₂).symm (.inl x₁))).forgetMarkings := by
  let ψ := clutchBridgeBlockIndexEquiv G₁ G₂
  let x := ψ.symm (.inl x₁)
  have hψ_inl (v : G₁.Vertex) :
      ψ ((G₁.clutch G₂).smoothingVertex (G₁.clutch G₂).bridgeFinsetᶜ (.inl v)) =
        .inl (G₁.smoothingVertex G₁.bridgeFinsetᶜ v) := by
    simp [ψ, clutchBridgeBlockIndexEquiv]
  have hψ_inr (v : G₂.Vertex) :
      ψ ((G₁.clutch G₂).smoothingVertex (G₁.clutch G₂).bridgeFinsetᶜ (.inr v)) =
        .inr (G₂.smoothingVertex G₂.bridgeFinsetᶜ v) := by
    simp [ψ, clutchBridgeBlockIndexEquiv]
  have hψx : ψ x = .inl x₁ := ψ.apply_symm_apply (.inl x₁)
  have hmem₁ (e₁ : G₁.Edge) :
      some (.inl e₁) ∈ (G₁.clutch G₂).bridgeFinsetᶜ ↔ e₁ ∈ G₁.bridgeFinsetᶜ := by
    rw [mem_compl, mem_compl, (G₁.clutch G₂).mem_bridgeFinset_iff, G₁.mem_bridgeFinset_iff,
      G₁.isBridge_clutch_some_inl_iff G₂]
  have hv_inv (v : G₁.Vertex)
      (hv : (G₁.clutch G₂).smoothingVertex (G₁.clutch G₂).bridgeFinsetᶜ (.inl v) = x) :
      G₁.smoothingVertex G₁.bridgeFinsetᶜ v = x₁ :=
    Sum.inl.inj ((hψ_inl v).symm.trans ((congrArg ψ hv).trans hψx))
  have hv_abs (v : G₂.Vertex)
      (hv : (G₁.clutch G₂).smoothingVertex (G₁.clutch G₂).bridgeFinsetᶜ (.inr v) = x) : False :=
    Sum.inr_ne_inl ((hψ_inr v).symm.trans ((congrArg ψ hv).trans hψx))
  have he_abs_none (hm : (none : (G₁.clutch G₂).Edge) ∈ (G₁.clutch G₂).bridgeFinsetᶜ) : False :=
    (mem_compl.mp hm) (((G₁.clutch G₂).mem_bridgeFinset_iff none).mpr (G₁.isBridge_clutch_none G₂))
  exact
    { vertexEquiv :=
        { toFun := fun v ↦ ⟨.inl v.1, ψ.injective ((hψ_inl v.1).trans (by rw [v.2, hψx]))⟩
          invFun := fun ⟨w, hw⟩ ↦ match w, hw with
            | .inl v, hv => ⟨v, hv_inv v hv⟩
            | .inr v, hv => False.elim (hv_abs v hv)
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨w, hw⟩ ↦ match w, hw with
            | .inl _, _ => rfl
            | .inr v, hv => False.elim (hv_abs v hv) }
      edgeEquiv :=
        { toFun := fun e ↦
            ⟨some (.inl e.1), (hmem₁ e.1).mpr e.2.1,
              ψ.injective ((hψ_inl (G₁.endpoint e.1 0)).trans (by rw [e.2.2, hψx]))⟩
          invFun := fun ⟨e, hm, hx⟩ ↦ match e, hm, hx with
            | none, hm, _ => False.elim (he_abs_none hm)
            | some (.inl e₁), hm, hx => ⟨e₁, (hmem₁ e₁).mp hm, hv_inv (G₁.endpoint e₁ 0) hx⟩
            | some (.inr e₂), _, hx => False.elim (hv_abs (G₂.endpoint e₂ 0) hx)
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨e, hm, hx⟩ ↦ match e, hm, hx with
            | none, hm, _ => False.elim (he_abs_none hm)
            | some (.inl _), _, _ => rfl
            | some (.inr e₂), _, hx => False.elim (hv_abs (G₂.endpoint e₂ 0) hx) }
      ends_edgeEquiv := fun _ ↦ by rw [ends_def, ends_def, Sym2.map_mk]; rfl
      genus_vertexEquiv := fun _ ↦ rfl, vertexEquiv_marking := fun a ↦ PEmpty.elim a }

/-- Every bridge block of `G₂` is isomorphic (forgetting markings) to the corresponding bridge
block of `G₁.clutch G₂`. -/
noncomputable def clutchBridgeBlockIsoRight {κ : Type w}
    (G₁ : DualGraph.{u₁, v} (Option ι)) (G₂ : DualGraph.{u₂, w} (Option κ))
    (x₂ : (G₂.smoothing G₂.bridgeFinsetᶜ).Vertex) :
    (G₂.bridgeBlock x₂).forgetMarkings.Iso
      ((G₁.clutch G₂).bridgeBlock
        ((clutchBridgeBlockIndexEquiv G₁ G₂).symm (.inr x₂))).forgetMarkings := by
  let ψ := clutchBridgeBlockIndexEquiv G₁ G₂
  let φ := clutchSwapIso G₂ G₁
  let eL := (G₂.clutch G₁).reindexBridgeBlockIndexEquiv PEmpty.elim
  let eR := (G₁.clutch G₂).reindexBridgeBlockIndexEquiv PEmpty.elim
  let eIso := (G₂.clutch G₁).forgetMarkings.isoBridgeBlockIndexEquiv φ
  let y₂ := (clutchBridgeBlockIndexEquiv G₂ G₁).symm (.inl x₂)
  let z := ψ.symm (.inr x₂)
  have heq : eIso (eL y₂) = eR z := by
    induction x₂ using G₂.smoothingVertex_induction_on with
    | h v₂ =>
      have h1 : y₂ = (G₂.clutch G₁).smoothingVertex (G₂.clutch G₁).bridgeFinsetᶜ (.inl v₂) := by
        simp [y₂, clutchBridgeBlockIndexEquiv]
      have h2 : z = (G₁.clutch G₂).smoothingVertex (G₁.clutch G₂).bridgeFinsetᶜ (.inr v₂) := by
        simp [z, ψ, clutchBridgeBlockIndexEquiv]
      rw [h1, h2]
      simp [eL, eR, eIso, φ, reindexBridgeBlockIndexEquiv, isoBridgeBlockIndexEquiv, clutchSwapIso]
  have hmid : ((G₁.clutch G₂).forgetMarkings.bridgeBlock (eIso (eL y₂))).forgetMarkings.Iso
      ((G₁.clutch G₂).bridgeBlock z).forgetMarkings :=
    heq.symm ▸ ((G₁.clutch G₂).reindexBridgeBlockIso PEmpty.elim z).symm
  exact (clutchBridgeBlockIsoLeft G₂ G₁ x₂).trans <|
    ((G₂.clutch G₁).reindexBridgeBlockIso PEmpty.elim y₂).trans <|
      ((G₂.clutch G₁).forgetMarkings.isoBridgeBlock φ (eL y₂)).trans hmid

/-- Every bridge block of `G₁.clutch G₂` is isomorphic (forgetting markings) to a bridge block of
`G₁` or a bridge block of `G₂`. -/
theorem bridgeBlock_clutch_iso {κ : Type w}
    (G₁ : DualGraph.{u₁, v} (Option ι)) (G₂ : DualGraph.{u₂, w} (Option κ))
    (x : ((G₁.clutch G₂).smoothing (G₁.clutch G₂).bridgeFinsetᶜ).Vertex) :
    (∃ x₁, Nonempty (((G₁.clutch G₂).bridgeBlock x).forgetMarkings.Iso
        (G₁.bridgeBlock x₁).forgetMarkings)) ∨
      (∃ x₂, Nonempty (((G₁.clutch G₂).bridgeBlock x).forgetMarkings.Iso
        (G₂.bridgeBlock x₂).forgetMarkings)) := by
  cases h : clutchBridgeBlockIndexEquiv G₁ G₂ x with
  | inl x₁ =>
    have hx : x = (clutchBridgeBlockIndexEquiv G₁ G₂).symm (.inl x₁) :=
      (clutchBridgeBlockIndexEquiv G₁ G₂).injective (by simp [h])
    exact .inl ⟨x₁, ⟨hx ▸ (clutchBridgeBlockIsoLeft G₁ G₂ x₁).symm⟩⟩
  | inr x₂ =>
    have hx : x = (clutchBridgeBlockIndexEquiv G₁ G₂).symm (.inr x₂) :=
      (clutchBridgeBlockIndexEquiv G₁ G₂).injective (by simp [h])
    exact .inr ⟨x₂, ⟨hx ▸ (clutchBridgeBlockIsoRight G₁ G₂ x₂).symm⟩⟩

private lemma card_bridgeBlocks_reindex {κ : Type w} (f : κ → ι) :
    Fintype.card (G.smoothing G.bridgeFinsetᶜ).Vertex =
      Fintype.card ((G.reindex f).smoothing (G.reindex f).bridgeFinsetᶜ).Vertex :=
  Fintype.card_congr (G.reindexBridgeBlockIndexEquiv f)

private lemma card_bridgeBlocks_iso {H : DualGraph.{u₂, v} ι} (φ : G.Iso H) :
    Fintype.card (G.smoothing G.bridgeFinsetᶜ).Vertex =
      Fintype.card (H.smoothing H.bridgeFinsetᶜ).Vertex :=
  Fintype.card_congr (G.isoBridgeBlockIndexEquiv φ)

private lemma card_bridgeBlocks_clutch {κ : Type w}
    (G₁ : DualGraph.{u₁, v} (Option ι)) (G₂ : DualGraph.{u₂, w} (Option κ)) :
    @Fintype.card ((G₁.clutch G₂).smoothing (G₁.clutch G₂).bridgeFinsetᶜ).Vertex
        ((G₁.clutch G₂).smoothing (G₁.clutch G₂).bridgeFinsetᶜ).vertexFintype =
      Fintype.card (G₁.smoothing G₁.bridgeFinsetᶜ).Vertex +
        Fintype.card (G₂.smoothing G₂.bridgeFinsetᶜ).Vertex :=
  (@Fintype.card_congr _ _ ((G₁.clutch G₂).smoothing (G₁.clutch G₂).bridgeFinsetᶜ).vertexFintype
    inferInstance (clutchBridgeBlockIndexEquiv G₁ G₂)).trans Fintype.card_sum

private theorem bridgeBlocks_aux :
    ∀ (n : ℕ) (H : DualGraph.{u, 0} PEmpty), H.bridgeCount = n →
      Fintype.card (H.smoothing H.bridgeFinsetᶜ).Vertex = H.bridgeCount + 1 ∧
        ∀ x : (H.smoothing H.bridgeFinsetᶜ).Vertex, (H.bridgeBlock x).IsBridgeFree := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hn
    by_cases h0 : H.bridgeCount = 0
    · have huniv : H.bridgeFinsetᶜ = univ := by
        rw [bridgeCount_def, card_eq_zero] at h0; rw [h0, compl_empty]
      have hcard : Fintype.card (H.smoothing H.bridgeFinsetᶜ).Vertex = 1 := by
        rw [huniv]; exact H.card_vertex_smoothing_univ
      refine ⟨by omega, fun x ↦ ?_⟩
      have hall_v (v : H.Vertex) : H.smoothingVertex H.bridgeFinsetᶜ v = x := by
        obtain ⟨w, rfl⟩ := H.smoothingVertex_surjective H.bridgeFinsetᶜ x
        rw [huniv]; exact H.smoothingVertex_univ_eq v w
      let φ : (H.bridgeBlock x).forgetMarkings.Iso H :=
        { vertexEquiv := ⟨Subtype.val, fun v ↦ ⟨v, hall_v v⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
          edgeEquiv :=
            ⟨Subtype.val, fun e ↦ ⟨e, huniv.symm ▸ mem_univ e, hall_v _⟩,
              fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
          ends_edgeEquiv := fun _ ↦ by rw [ends_def, ends_def, Sym2.map_mk]; rfl
          genus_vertexEquiv := fun _ ↦ rfl, vertexEquiv_marking := fun a ↦ PEmpty.elim a }
      exact ((H.bridgeBlock x).isBridgeFree_reindex_iff PEmpty.elim).mp
        ((H.isBridgeFree_iff_bridgeCount_eq_zero.mpr h0).of_iso φ.symm)
    · obtain ⟨e, he_mem⟩ : H.bridgeFinset.Nonempty := by rw [← card_pos, ← bridgeCount_def]; omega
      have he : H.IsBridge e := (H.mem_bridgeFinset_iff e).mp he_mem
      have hLlt : (H.bridgeLeft e).forgetMarkings.bridgeCount < n := by
        rw [(H.bridgeLeft e).bridgeCount_reindex, ← hn]; exact H.bridgeCount_bridgeLeft_lt he
      have hRlt : (H.bridgeRight e).forgetMarkings.bridgeCount < n := by
        rw [(H.bridgeRight e).bridgeCount_reindex, ← hn]; exact H.bridgeCount_bridgeRight_lt he
      have hL := ih _ hLlt (H.bridgeLeft e).forgetMarkings rfl
      have hR := ih _ hRlt (H.bridgeRight e).forgetMarkings rfl
      have hcard_H := (H.card_bridgeBlocks_reindex PEmpty.elim).trans <|
        (H.forgetMarkings.card_bridgeBlocks_iso (H.bridgeClutchIso he)).trans
          (((H.bridgeLeft e).clutch (H.bridgeRight e)).card_bridgeBlocks_reindex PEmpty.elim).symm
      have hcard_eq : Fintype.card (H.smoothing H.bridgeFinsetᶜ).Vertex = H.bridgeCount + 1 := by
        rw [hcard_H, card_bridgeBlocks_clutch (H.bridgeLeft e) (H.bridgeRight e),
          (H.bridgeLeft e).card_bridgeBlocks_reindex PEmpty.elim,
          (H.bridgeRight e).card_bridgeBlocks_reindex PEmpty.elim, hL.1, hR.1,
          (H.bridgeLeft e).bridgeCount_reindex PEmpty.elim,
          (H.bridgeRight e).bridgeCount_reindex PEmpty.elim]
        have := H.bridgeCount_bridgeLeft_add_bridgeRight he; omega
      refine ⟨hcard_eq, fun x ↦ ?_⟩
      let C := (H.bridgeLeft e).clutch (H.bridgeRight e)
      let x' := H.reindexBridgeBlockIndexEquiv PEmpty.elim x
      let y' := H.forgetMarkings.isoBridgeBlockIndexEquiv (H.bridgeClutchIso he) x'
      let y := (C.reindexBridgeBlockIndexEquiv PEmpty.elim).symm y'
      have hy : C.reindexBridgeBlockIndexEquiv PEmpty.elim y = y' :=
        (C.reindexBridgeBlockIndexEquiv PEmpty.elim).apply_symm_apply y'
      have hφ_mid : (C.forgetMarkings.bridgeBlock y').forgetMarkings.Iso
          (C.bridgeBlock y).forgetMarkings :=
        hy ▸ (C.reindexBridgeBlockIso PEmpty.elim y).symm
      have hφx : (H.bridgeBlock x).forgetMarkings.Iso (C.bridgeBlock y).forgetMarkings :=
        (H.reindexBridgeBlockIso PEmpty.elim x).trans <|
          (H.forgetMarkings.isoBridgeBlock (H.bridgeClutchIso he) x').trans hφ_mid
      rcases bridgeBlock_clutch_iso (H.bridgeLeft e) (H.bridgeRight e) y with
        ⟨x₁, ⟨ψ₁⟩⟩ | ⟨x₂, ⟨ψ₂⟩⟩
      · have hbf₁ : ((H.bridgeLeft e).bridgeBlock x₁).forgetMarkings.IsBridgeFree :=
          ((((H.bridgeLeft e).forgetMarkings.bridgeBlock _).isBridgeFree_reindex_iff
            PEmpty.elim).mpr (hL.2 _)).of_iso
            ((H.bridgeLeft e).reindexBridgeBlockIso PEmpty.elim x₁).symm
        exact ((H.bridgeBlock x).isBridgeFree_reindex_iff PEmpty.elim).mp
          (hbf₁.of_iso (hφx.trans ψ₁).symm)
      · have hbf₂ : ((H.bridgeRight e).bridgeBlock x₂).forgetMarkings.IsBridgeFree :=
          ((((H.bridgeRight e).forgetMarkings.bridgeBlock _).isBridgeFree_reindex_iff
            PEmpty.elim).mpr (hR.2 _)).of_iso
            ((H.bridgeRight e).reindexBridgeBlockIso PEmpty.elim x₂).symm
        exact ((H.bridgeBlock x).isBridgeFree_reindex_iff PEmpty.elim).mp
          (hbf₂.of_iso (hφx.trans ψ₂).symm)

/-- Deleting all bridges splits `G` into exactly `G.bridgeCount + 1` connected blocks. -/
theorem card_vertex_smoothing_bridgeFinset_compl :
    Fintype.card (G.smoothing G.bridgeFinsetᶜ).Vertex = G.bridgeCount + 1 := by
  have h := (bridgeBlocks_aux G.forgetMarkings.bridgeCount G.forgetMarkings rfl).1
  rw [← G.card_bridgeBlocks_reindex PEmpty.elim, G.bridgeCount_reindex PEmpty.elim] at h
  exact h

/-- Every bridge-deleted block of `G` is bridge-free (2-edge-connected). -/
theorem isBridgeFree_bridgeBlock (x : (G.smoothing G.bridgeFinsetᶜ).Vertex) :
    (G.bridgeBlock x).IsBridgeFree := by
  have h := (bridgeBlocks_aux G.forgetMarkings.bridgeCount G.forgetMarkings rfl).2
    (G.reindexBridgeBlockIndexEquiv PEmpty.elim x)
  have h' : (G.forgetMarkings.bridgeBlock
      (G.reindexBridgeBlockIndexEquiv PEmpty.elim x)).forgetMarkings.IsBridgeFree :=
    ((G.forgetMarkings.bridgeBlock _).isBridgeFree_reindex_iff PEmpty.elim).mpr h
  exact ((G.bridgeBlock x).isBridgeFree_reindex_iff PEmpty.elim).mp
    (h'.of_iso (G.reindexBridgeBlockIso PEmpty.elim x).symm)

/-- The arithmetic genera of the bridge-deleted 2-edge-connected blocks sum to
`G.arithmeticGenus`. -/
theorem sum_arithmeticGenus_bridgeBlock :
    ∑ x : (G.smoothing G.bridgeFinsetᶜ).Vertex, (G.bridgeBlock x).arithmeticGenus =
      G.arithmeticGenus := by
  have h1 := G.sum_arithmeticGenus_cutComponent_add_card G.bridgeFinset
  have h2 := G.card_vertex_smoothing_bridgeFinset_compl
  have hsum : (∑ x : (G.smoothing G.bridgeFinsetᶜ).Vertex, (G.bridgeBlock x).arithmeticGenus) =
      ∑ x : (G.smoothing G.bridgeFinsetᶜ).Vertex,
        (G.cutComponent G.bridgeFinset x).arithmeticGenus := rfl
  rw [bridgeCount_def] at h2; omega

end BridgeBlocks

/-! ### Commutation of `virtualLoopless` with external clutching -/

section VirtualClutch

variable {ι : Type v} {κ : Type w}
  (G₁ : DualGraph.{u₁, v} (Option ι)) (G₂ : DualGraph.{u₂, w} (Option κ))

/-- Commutation of `virtualLoopless` with external clutching: the virtual loopless graph of
`G₁.clutch G₂` is canonically isomorphic to `G₁.virtualLoopless.clutch G₂.virtualLoopless`. -/
def clutchVirtualLooplessIso :
    ((G₁.clutch G₂).virtualLoopless).Iso (G₁.virtualLoopless.clutch G₂.virtualLoopless) where
  vertexEquiv :=
    { toFun := fun x ↦ match x with
        | .inl (.inl v₁) => .inl (.inl v₁)
        | .inl (.inr v₂) => .inr (.inl v₂)
        | .inr (.inl ⟨none, h⟩) => False.elim (Sum.inl_ne_inr h)
        | .inr (.inl ⟨some (.inl e₁), h⟩) => .inl (.inr (.inl ⟨e₁, Sum.inl.inj h⟩))
        | .inr (.inl ⟨some (.inr e₂), h⟩) => .inr (.inr (.inl ⟨e₂, Sum.inr.inj h⟩))
        | .inr (.inr ⟨.inl v₁, i⟩) => .inl (.inr (.inr ⟨v₁, i⟩))
        | .inr (.inr ⟨.inr v₂, i⟩) => .inr (.inr (.inr ⟨v₂, i⟩))
      invFun := fun y ↦ match y with
        | .inl (.inl v₁) => .inl (.inl v₁)
        | .inl (.inr (.inl ⟨e₁, h⟩)) => .inr (.inl ⟨some (.inl e₁), congrArg Sum.inl h⟩)
        | .inl (.inr (.inr ⟨v₁, i⟩)) => .inr (.inr ⟨.inl v₁, i⟩)
        | .inr (.inl v₂) => .inl (.inr v₂)
        | .inr (.inr (.inl ⟨e₂, h⟩)) => .inr (.inl ⟨some (.inr e₂), congrArg Sum.inr h⟩)
        | .inr (.inr (.inr ⟨v₂, i⟩)) => .inr (.inr ⟨.inr v₂, i⟩)
      left_inv := by
        rintro ((v₁ | v₂) | (⟨_ | (e₁ | e₂), h⟩ | ⟨v₁ | v₂, i⟩)) <;>
          first | rfl | exact False.elim (Sum.inl_ne_inr h)
      right_inv := by
        rintro ((v₁ | (⟨e₁, h⟩ | ⟨v₁, i⟩)) | (v₂ | (⟨e₂, h⟩ | ⟨v₂, i⟩))) <;> rfl }
  edgeEquiv :=
    { toFun := fun e ↦ match e with
        | .inl ⟨none, _⟩ => none
        | .inl ⟨some (.inl e₁), h⟩ =>
          some (.inl (.inl ⟨e₁, fun he ↦ h (congrArg Sum.inl he)⟩))
        | .inl ⟨some (.inr e₂), h⟩ =>
          some (.inr (.inl ⟨e₂, fun he ↦ h (congrArg Sum.inr he)⟩))
        | .inr (.inl ⟨none, h⟩, _) => False.elim (Sum.inl_ne_inr h)
        | .inr (.inl ⟨some (.inl e₁), h⟩, k) => some (.inl (.inr (.inl ⟨e₁, Sum.inl.inj h⟩, k)))
        | .inr (.inl ⟨some (.inr e₂), h⟩, k) => some (.inr (.inr (.inl ⟨e₂, Sum.inr.inj h⟩, k)))
        | .inr (.inr ⟨.inl v₁, i⟩, k) => some (.inl (.inr (.inr ⟨v₁, i⟩, k)))
        | .inr (.inr ⟨.inr v₂, i⟩, k) => some (.inr (.inr (.inr ⟨v₂, i⟩, k)))
      invFun := fun e ↦ match e with
        | none => .inl ⟨none, Sum.inl_ne_inr⟩
        | some (.inl (.inl ⟨e₁, h⟩)) => .inl ⟨some (.inl e₁), fun he ↦ h (Sum.inl.inj he)⟩
        | some (.inl (.inr (.inl ⟨e₁, h⟩, k))) =>
          .inr (.inl ⟨some (.inl e₁), congrArg Sum.inl h⟩, k)
        | some (.inl (.inr (.inr ⟨v₁, i⟩, k))) => .inr (.inr ⟨.inl v₁, i⟩, k)
        | some (.inr (.inl ⟨e₂, h⟩)) => .inl ⟨some (.inr e₂), fun he ↦ h (Sum.inr.inj he)⟩
        | some (.inr (.inr (.inl ⟨e₂, h⟩, k))) =>
          .inr (.inl ⟨some (.inr e₂), congrArg Sum.inr h⟩, k)
        | some (.inr (.inr (.inr ⟨v₂, i⟩, k))) => .inr (.inr ⟨.inr v₂, i⟩, k)
      left_inv := by
        rintro (⟨_ | (e₁ | e₂), h⟩ | ⟨⟨_ | (e₁ | e₂), h⟩ | ⟨v₁ | v₂, i⟩, k⟩) <;>
          first | rfl | exact False.elim (Sum.inl_ne_inr h)
      right_inv := by
        rintro (_ | ((⟨e₁, h⟩ | ⟨⟨e₁, h⟩ | ⟨v₁, i⟩, k⟩) |
          (⟨e₂, h⟩ | ⟨⟨e₂, h⟩ | ⟨v₂, i⟩, k⟩))) <;> rfl }
  ends_edgeEquiv := by
    rintro (⟨_ | (e₁ | e₂), h⟩ | ⟨⟨_ | (e₁ | e₂), h⟩ | ⟨v₁ | v₂, i⟩, k⟩) <;>
      first | (rw [ends_def, ends_def, Sym2.map_mk]; rfl) | exact False.elim (Sum.inl_ne_inr h)
  genus_vertexEquiv := by
    rintro ((v₁ | v₂) | (⟨_ | (e₁ | e₂), h⟩ | ⟨v₁ | v₂, i⟩)) <;>
      first | rfl | exact False.elim (Sum.inl_ne_inr h)
  vertexEquiv_marking := by rintro (a | b) <;> rfl

/-- The vertex-weighted rank of `D` on `G₁.clutch G₂` equals the Baker–Norine rank of the glued
virtual zero-extension on `G₁.virtualLoopless.clutch G₂.virtualLoopless`. -/
theorem weightedRank_clutch_eq_bakerNorineRank_virtualClutch (D : (G₁.clutch G₂).Vertex → ℤ) :
    (G₁.clutch G₂).weightedRank D =
      (G₁.virtualLoopless.clutch G₂.virtualLoopless).bakerNorineRank
        (Sum.elim (G₁.virtualExtend (D ∘ Sum.inl)) (G₂.virtualExtend (D ∘ Sum.inr))) := by
  have hcomp :
      Sum.elim (G₁.virtualExtend (D ∘ Sum.inl)) (G₂.virtualExtend (D ∘ Sum.inr)) ∘
        (G₁.clutchVirtualLooplessIso G₂).vertexEquiv = (G₁.clutch G₂).virtualExtend D := by
    ext x
    rcases x with (v₁ | v₂) | (⟨_ | (e₁ | e₂), h⟩ | ⟨v₁ | v₂, i⟩) <;>
      first | rfl | exact False.elim (Sum.inl_ne_inr h)
  rw [weightedRank_def, ← hcomp]
  exact (G₁.clutchVirtualLooplessIso G₂).bakerNorineRank_comp _

end VirtualClutch

/-! ### Reduced divisors and linear equivalence across a bridge -/

section ReducedDivisorsAcrossBridge

variable {ι : Type v} {κ : Type w}
  {G₁ : DualGraph.{u₁, v} (Option ι)} {G₂ : DualGraph.{u₂, w} (Option κ)}

/-- Componentwise linear equivalence on `G₁` and `G₂` glues to linear equivalence on
`G₁.clutch G₂`. -/
theorem LinearlyEquiv.clutch_sumElim {D₁ D₁' : G₁.Vertex → ℤ} {D₂ D₂' : G₂.Vertex → ℤ}
    (h₁ : G₁.LinearlyEquiv D₁ D₁') (h₂ : G₂.LinearlyEquiv D₂ D₂') :
    (G₁.clutch G₂).LinearlyEquiv (Sum.elim D₁ D₂) (Sum.elim D₁' D₂') := by
  obtain ⟨f₁, hf₁⟩ := h₁
  obtain ⟨f₂, hf₂⟩ := h₂
  refine ⟨Sum.elim f₁
    (f₂ + Function.const G₂.Vertex (f₁ (G₁.marking none) - f₂ (G₂.marking none))), ?_⟩
  rw [← G₁.clutchDivisorSum_prinDiv G₂ f₁ f₂, ← hf₁, ← hf₂]
  ext (v | v) <;> rfl

variable (G₁ G₂)

/-- Shifting `c` chips across the bridge `none` from `G₂.marking none` to `G₁.marking none`
preserves linear equivalence on `G₁.clutch G₂`. -/
theorem clutch_linearlyEquiv_shift (D₁ : G₁.Vertex → ℤ) (D₂ : G₂.Vertex → ℤ) (c : ℤ) :
    (G₁.clutch G₂).LinearlyEquiv (Sum.elim D₁ D₂)
      (Sum.elim (D₁ + c • Pi.single (G₁.marking none) 1)
        (D₂ - c • Pi.single (G₂.marking none) 1)) := by
  refine ⟨Sum.elim (0 : G₁.Vertex → ℤ) (Function.const G₂.Vertex (-c)), ?_⟩
  ext (v | v)
  · rw [Pi.sub_apply, Sum.elim_inl, Sum.elim_inl, prinDiv_clutch_inl G₁ G₂]
    have h0 : G₁.prinDiv (Sum.elim (0 : G₁.Vertex → ℤ) (Function.const G₂.Vertex (-c)) ∘ Sum.inl) =
        0 := map_zero G₁.prinDiv
    rw [h0]; simp
  · rw [Pi.sub_apply, Sum.elim_inr, Sum.elim_inr, prinDiv_clutch_inr G₁ G₂]
    have h0 : G₂.prinDiv (Sum.elim (0 : G₁.Vertex → ℤ) (Function.const G₂.Vertex (-c)) ∘ Sum.inr) =
        0 := G₂.prinDiv_const (-c)
    rw [h0]; simp

variable {G₁ G₂}

/-- **Gluing of reduced divisors across a bridge:** if `D₁` is `p₁`-reduced on `G₁` and `D₂` is
`p₂`-reduced on `G₂`, then shifting `D₂ p₂` chips from `p₂` to `p₁` yields a `(.inl p₁)`-reduced
divisor on `G₁.clutch G₂`. -/
theorem isReducedDiv_clutch_shift {D₁ : G₁.Vertex → ℤ} {D₂ : G₂.Vertex → ℤ}
    (h₁ : G₁.IsReducedDiv (G₁.marking none) D₁) (h₂ : G₂.IsReducedDiv (G₂.marking none) D₂) :
    (G₁.clutch G₂).IsReducedDiv (.inl (G₁.marking none))
      (Sum.elim (D₁ + D₂ (G₂.marking none) • Pi.single (G₁.marking none) 1)
        (D₂ - D₂ (G₂.marking none) • Pi.single (G₂.marking none) 1)) := by
  let p₁ := G₁.marking none; let p₂ := G₂.marking none
  let D' : (G₁.clutch G₂).Vertex → ℤ :=
    Sum.elim (D₁ + D₂ p₂ • Pi.single p₁ 1) (D₂ - D₂ p₂ • Pi.single p₂ 1)
  change (G₁.clutch G₂).IsReducedDiv (.inl p₁) D'
  refine ⟨fun x hx ↦ ?_, fun A hA hp₁A ↦ ?_⟩
  · rcases x with v | v
    · have hv : v ≠ p₁ := fun h ↦ hx (congrArg Sum.inl h)
      simpa only [D', Sum.elim_inl, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hv, smul_zero,
        add_zero] using h₁.1 v hv
    · by_cases hv : v = p₂
      · subst hv; simp [D']
      · simpa only [D', Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hv, smul_zero,
          sub_zero] using h₂.1 v hv
  · by_cases hp₂A : (.inr p₂ : (G₁.clutch G₂).Vertex) ∈ A
    · refine ⟨.inr p₂, hp₂A, ?_⟩
      have hD'p₂ : D' (.inr p₂) = 0 := by simp [D']
      have hle := single_le_sum (f := fun w ↦ ((G₁.clutch G₂).halfEdgeLink (.inr p₂) w : ℤ))
        (fun _ _ ↦ Int.natCast_nonneg _) (mem_compl.mpr hp₁A)
      have h1 : ((G₁.clutch G₂).halfEdgeLink (.inr p₂) (.inl p₁) : ℤ) = 1 := by
        simp [G₁.halfEdgeLink_clutch_inr_inl G₂, p₁, p₂]
      omega
    · let A₁ : Finset G₁.Vertex := univ.filter fun v ↦ (.inl v : (G₁.clutch G₂).Vertex) ∈ A
      let A₂ : Finset G₂.Vertex := univ.filter fun v ↦ (.inr v : (G₁.clutch G₂).Vertex) ∈ A
      have hne : A₁.Nonempty ∨ A₂.Nonempty := by
        obtain ⟨v | v, hx⟩ := hA
        exacts [.inl ⟨v, mem_filter.mpr ⟨mem_univ v, hx⟩⟩,
          .inr ⟨v, mem_filter.mpr ⟨mem_univ v, hx⟩⟩]
      rcases hne with hA₁ | hA₂
      · have hp₁A₁ : p₁ ∉ A₁ := fun h ↦ hp₁A (mem_filter.mp h).2
        obtain ⟨v, hvA₁, hlt⟩ := h₁.2 A₁ hA₁ hp₁A₁
        have hvp₁ : v ≠ p₁ := fun h ↦ hp₁A₁ (h ▸ hvA₁)
        have hD'v : D' (.inl v) = D₁ v := by
          simp only [D', Sum.elim_inl, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hvp₁,
            smul_zero, add_zero]
        have hsum_le : (∑ w ∈ A₁ᶜ, (G₁.halfEdgeLink v w : ℤ)) ≤
            ∑ w ∈ Aᶜ, ((G₁.clutch G₂).halfEdgeLink (.inl v) w : ℤ) := by
          rw [show (∑ w ∈ A₁ᶜ, (G₁.halfEdgeLink v w : ℤ)) =
              ∑ w ∈ A₁ᶜ.image Sum.inl, ((G₁.clutch G₂).halfEdgeLink (.inl v) w : ℤ) by
            rw [sum_image fun _ _ _ _ h ↦ Sum.inl.inj h]
            exact sum_congr rfl fun w _ ↦ by rw [G₁.halfEdgeLink_clutch_inl_inl G₂]]
          refine sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_) fun _ _ _ ↦ Int.natCast_nonneg _
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
          exact mem_compl.mpr fun hmem ↦ (mem_compl.mp hu) (mem_filter.mpr ⟨mem_univ u, hmem⟩)
        exact ⟨.inl v, (mem_filter.mp hvA₁).2, by omega⟩
      · have hp₂A₂ : p₂ ∉ A₂ := fun h ↦ hp₂A (mem_filter.mp h).2
        obtain ⟨v, hvA₂, hlt⟩ := h₂.2 A₂ hA₂ hp₂A₂
        have hvp₂ : v ≠ p₂ := fun h ↦ hp₂A₂ (h ▸ hvA₂)
        have hD'v : D' (.inr v) = D₂ v := by
          simp only [D', Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hvp₂,
            smul_zero, sub_zero]
        have hsum_le : (∑ w ∈ A₂ᶜ, (G₂.halfEdgeLink v w : ℤ)) ≤
            ∑ w ∈ Aᶜ, ((G₁.clutch G₂).halfEdgeLink (.inr v) w : ℤ) := by
          rw [show (∑ w ∈ A₂ᶜ, (G₂.halfEdgeLink v w : ℤ)) =
              ∑ w ∈ A₂ᶜ.image Sum.inr, ((G₁.clutch G₂).halfEdgeLink (.inr v) w : ℤ) by
            rw [sum_image fun _ _ _ _ h ↦ Sum.inr.inj h]
            exact sum_congr rfl fun w _ ↦ by rw [G₁.halfEdgeLink_clutch_inr_inr G₂]]
          refine sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_) fun _ _ _ ↦ Int.natCast_nonneg _
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
          exact mem_compl.mpr fun hmem ↦ (mem_compl.mp hu) (mem_filter.mpr ⟨mem_univ u, hmem⟩)
        exact ⟨.inr v, (mem_filter.mp hvA₂).2, by omega⟩

end ReducedDivisorsAcrossBridge

/-! ### Rank subadditivity across a bridge -/

section RankSubadditivity

private lemma exists_nonneg_unwinnable {ι : Type v} (G : DualGraph.{u, v} ι) (D : G.Vertex → ℤ) :
    ∃ E : G.Vertex → ℤ, 0 ≤ E ∧ divDeg E = G.bakerNorineRank D + 1 ∧
      G.bakerNorineRank (D - E) = -1 := by
  have hr := G.neg_one_le_bakerNorineRank D
  have hnot : ¬ G.bakerNorineRank D + 1 ≤ G.bakerNorineRank D := by omega
  rw [G.le_bakerNorineRank_iff D (by omega)] at hnot
  push Not at hnot
  obtain ⟨E, hE, hdeg, hneff⟩ := hnot
  exact ⟨E, hE, hdeg, (G.bakerNorineRank_eq_neg_one_iff (D - E)).mpr hneff⟩

private lemma reducedDiv_neg_of_rank_eq_neg_one {ι : Type v} (G : DualGraph.{u, v} ι)
    (p : G.Vertex) {D : G.Vertex → ℤ} (h : G.bakerNorineRank D = -1) :
    G.reducedDiv p D p < 0 := by
  have hnot : ¬ 0 ≤ G.bakerNorineRank D := by omega
  rw [G.bakerNorineRank_nonneg_iff_reducedDiv_nonneg p, G.reducedDiv_nonneg_iff_base_nonneg p]
    at hnot
  omega

variable {ι : Type v} {κ : Type w}
  (G₁ : DualGraph.{u₁, v} (Option ι)) (G₂ : DualGraph.{u₂, w} (Option κ))

private lemma bakerNorineRank_clutch_le_of_reduced_sum_neg (D : (G₁.clutch G₂).Vertex → ℤ)
    {E₁ : G₁.Vertex → ℤ} {E₂ : G₂.Vertex → ℤ} (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (hneg : G₁.reducedDiv (G₁.marking none) (D ∘ Sum.inl - E₁) (G₁.marking none) +
      G₂.reducedDiv (G₂.marking none) (D ∘ Sum.inr - E₂) (G₂.marking none) < 0) :
    (G₁.clutch G₂).bakerNorineRank D ≤ divDeg E₁ + divDeg E₂ - 1 := by
  let p₁ := G₁.marking none; let p₂ := G₂.marking none
  let F₁ := G₁.reducedDiv p₁ (D ∘ Sum.inl - E₁); let F₂ := G₂.reducedDiv p₂ (D ∘ Sum.inr - E₂)
  let E : (G₁.clutch G₂).Vertex → ℤ := Sum.elim E₁ E₂
  have hE : 0 ≤ E := Sum.rec (fun v ↦ hE₁ v) (fun v ↦ hE₂ v)
  have hsub : D - E = Sum.elim (D ∘ Sum.inl - E₁) (D ∘ Sum.inr - E₂) := by ext (_ | _) <;> rfl
  let G' := Sum.elim (F₁ + F₂ p₂ • Pi.single p₁ 1) (F₂ - F₂ p₂ • Pi.single p₂ 1)
  have hlin : (G₁.clutch G₂).LinearlyEquiv (D - E) G' :=
    hsub ▸ (G₁.reducedDiv_linearlyEquiv p₁ (D ∘ Sum.inl - E₁)).clutch_sumElim
      (G₂.reducedDiv_linearlyEquiv p₂ (D ∘ Sum.inr - E₂)) |>.trans
      (G₁.clutch_linearlyEquiv_shift G₂ F₁ F₂ (F₂ p₂))
  have hred : (G₁.clutch G₂).IsReducedDiv (.inl p₁) G' :=
    isReducedDiv_clutch_shift (G₁.reducedDiv_isReducedDiv p₁ (D ∘ Sum.inl - E₁))
      (G₂.reducedDiv_isReducedDiv p₂ (D ∘ Sum.inr - E₂))
  have hunw : (G₁.clutch G₂).bakerNorineRank (D - E) = -1 := by
    rw [hlin.bakerNorineRank_eq, (G₁.clutch G₂).bakerNorineRank_eq_neg_one_iff,
      ← (G₁.clutch G₂).bakerNorineRank_nonneg_iff, hred.bakerNorineRank_nonneg_iff]
    simpa [G'] using not_le_of_gt hneg
  by_contra! hge
  have hdegE : divDeg E = divDeg E₁ + divDeg E₂ := G₁.divDeg_sumElim G₂ E₁ E₂
  have heff := ((G₁.clutch G₂).le_bakerNorineRank_iff D (divDeg_nonneg_of_nonneg hE)).mp
    (by omega) E hE rfl
  exact ((G₁.clutch G₂).bakerNorineRank_eq_neg_one_iff (D - E)).mp hunw heff

private lemma bakerNorineRank_clutch_le_add_one (D : (G₁.clutch G₂).Vertex → ℤ) :
    (G₁.clutch G₂).bakerNorineRank D ≤
      G₁.bakerNorineRank (D ∘ Sum.inl) + G₂.bakerNorineRank (D ∘ Sum.inr) + 1 := by
  obtain ⟨E₁, hE₁, hdegE₁, hunw₁⟩ := exists_nonneg_unwinnable G₁ (D ∘ Sum.inl)
  obtain ⟨E₂, hE₂, hdegE₂, hunw₂⟩ := exists_nonneg_unwinnable G₂ (D ∘ Sum.inr)
  have hF₁ := reducedDiv_neg_of_rank_eq_neg_one G₁ (G₁.marking none) hunw₁
  have hF₂ := reducedDiv_neg_of_rank_eq_neg_one G₂ (G₂.marking none) hunw₂
  have := bakerNorineRank_clutch_le_of_reduced_sum_neg G₁ G₂ D hE₁ hE₂ (by omega); omega

private lemma bakerNorineRank_clutch_le_add_of_not_mem_right (D : (G₁.clutch G₂).Vertex → ℤ)
    (hp₂ : G₂.marking none ∉ G₂.baseLocus (D ∘ Sum.inr)) :
    (G₁.clutch G₂).bakerNorineRank D ≤
      G₁.bakerNorineRank (D ∘ Sum.inl) + G₂.bakerNorineRank (D ∘ Sum.inr) := by
  have hr₂_sub := (G₂.not_mem_baseLocus_iff (D ∘ Sum.inr) (G₂.marking none)).mp hp₂
  have hr₂_nn := G₂.bakerNorineRank_nonneg_of_not_mem_baseLocus hp₂
  obtain ⟨E₁, hE₁, hdegE₁, hunw₁⟩ := exists_nonneg_unwinnable G₁ (D ∘ Sum.inl)
  obtain ⟨E₂, hE₂, hdegE₂', hunw₂⟩ :=
    exists_nonneg_unwinnable G₂ (D ∘ Sum.inr - Pi.single (G₂.marking none) 1)
  have hF₁ := reducedDiv_neg_of_rank_eq_neg_one G₁ (G₁.marking none) hunw₁
  have hH₂_nn : 0 ≤ G₂.reducedDiv (G₂.marking none) (D ∘ Sum.inr - E₂) (G₂.marking none) := by
    have heff := (G₂.le_bakerNorineRank_iff (D ∘ Sum.inr) hr₂_nn).mp le_rfl E₂ hE₂ (by omega)
    rwa [← G₂.bakerNorineRank_nonneg_iff,
      G₂.bakerNorineRank_nonneg_iff_reducedDiv_nonneg (G₂.marking none),
      G₂.reducedDiv_nonneg_iff_base_nonneg (G₂.marking none)] at heff
  have hH₂_zero : G₂.reducedDiv (G₂.marking none) (D ∘ Sum.inr - E₂) (G₂.marking none) = 0 := by
    by_contra hne
    have hsub_nn : 0 ≤ G₂.reducedDiv (G₂.marking none) (D ∘ Sum.inr - E₂) -
        Pi.single (G₂.marking none) 1 := fun v ↦ by
      by_cases hv : v = G₂.marking none
      · subst hv; simp only [Pi.zero_apply, Pi.sub_apply, Pi.single_eq_same]; omega
      · simp only [Pi.zero_apply, Pi.sub_apply, Pi.single_eq_of_ne hv, sub_zero]
        exact (G₂.reducedDiv_isReducedDiv (G₂.marking none) (D ∘ Sum.inr - E₂)).1 v hv
    have hlin₂ : G₂.LinearlyEquiv ((D ∘ Sum.inr - Pi.single (G₂.marking none) 1) - E₂)
        (G₂.reducedDiv (G₂.marking none) (D ∘ Sum.inr - E₂) - Pi.single (G₂.marking none) 1) := by
      rw [show (D ∘ Sum.inr - Pi.single (G₂.marking none) 1) - E₂ =
          (D ∘ Sum.inr - E₂) - Pi.single (G₂.marking none) 1 by abel]
      exact (G₂.reducedDiv_linearlyEquiv (G₂.marking none) (D ∘ Sum.inr - E₂)).sub
        (LinearlyEquiv.refl G₂ _)
    have hr_nn : 0 ≤ G₂.bakerNorineRank ((D ∘ Sum.inr - Pi.single (G₂.marking none) 1) - E₂) := by
      rw [hlin₂.bakerNorineRank_eq, G₂.bakerNorineRank_nonneg_iff]; exact .of_nonneg G₂ hsub_nn
    omega
  have := bakerNorineRank_clutch_le_of_reduced_sum_neg G₁ G₂ D hE₁ hE₂ (by omega); omega

/-- **Unweighted Baker–Norine rank subadditivity across a bridge:** on `G₁.clutch G₂`,
$r_{G_1 \vee G_2}(D) \le r_{G_1}(D_1) + r_{G_2}(D_2) + \varepsilon$, where $\varepsilon = 1$ if
both gluing vertices lie in the respective base loci and $\varepsilon = 0$ otherwise. -/
theorem bakerNorineRank_clutch_subadd (D : (G₁.clutch G₂).Vertex → ℤ) :
    (G₁.clutch G₂).bakerNorineRank D ≤
      G₁.bakerNorineRank (D ∘ Sum.inl) + G₂.bakerNorineRank (D ∘ Sum.inr) +
        if G₁.marking none ∈ G₁.baseLocus (D ∘ Sum.inl) ∧
            G₂.marking none ∈ G₂.baseLocus (D ∘ Sum.inr) then 1 else 0 := by
  by_cases h₁ : G₁.marking none ∈ G₁.baseLocus (D ∘ Sum.inl)
  · by_cases h₂ : G₂.marking none ∈ G₂.baseLocus (D ∘ Sum.inr)
    · simp only [h₁, h₂, and_self, ↓reduceIte]
      exact bakerNorineRank_clutch_le_add_one G₁ G₂ D
    · simp only [h₁, h₂, and_false, ↓reduceIte, add_zero]
      exact bakerNorineRank_clutch_le_add_of_not_mem_right G₁ G₂ D h₂
  · simp only [h₁, false_and, ↓reduceIte, add_zero]
    have hswap : (G₁.clutch G₂).bakerNorineRank D =
        (G₂.clutch G₁).bakerNorineRank (D ∘ Sum.swap) := by
      have hr := (clutchSwapIso G₁ G₂).bakerNorineRank_comp (D ∘ Sum.swap)
      rw [(G₁.clutch G₂).bakerNorineRank_reindex, (G₂.clutch G₁).bakerNorineRank_reindex,
        show (D ∘ Sum.swap) ∘ (clutchSwapIso G₁ G₂).vertexEquiv = D by ext (_ | _) <;> rfl] at hr
      exact hr
    rw [hswap, add_comm]
    exact bakerNorineRank_clutch_le_add_of_not_mem_right G₂ G₁ (D ∘ Sum.swap) h₁

/-- **Vertex-weighted rank subadditivity across a bridge:** on `G₁.clutch G₂`,
$r_{\bar{G}}(D) \le r_{\bar{G}_1}(D_1) + r_{\bar{G}_2}(D_2) + \varepsilon$, where $\varepsilon = 1$
if both gluing vertices lie in the respective weighted base loci and $\varepsilon = 0$ otherwise. -/
theorem weightedRank_clutch_le (D : (G₁.clutch G₂).Vertex → ℤ) :
    (G₁.clutch G₂).weightedRank D ≤
      G₁.weightedRank (D ∘ Sum.inl) + G₂.weightedRank (D ∘ Sum.inr) +
        if G₁.marking none ∈ G₁.weightedBaseLocus (D ∘ Sum.inl) ∧
            G₂.marking none ∈ G₂.weightedBaseLocus (D ∘ Sum.inr) then 1 else 0 := by
  rw [weightedRank_clutch_eq_bakerNorineRank_virtualClutch]
  have h := bakerNorineRank_clutch_subadd G₁.virtualLoopless G₂.virtualLoopless
    (Sum.elim (G₁.virtualExtend (D ∘ Sum.inl)) (G₂.virtualExtend (D ∘ Sum.inr)))
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at h
  have hiff :
      (G₁.virtualLoopless.marking none ∈ G₁.virtualLoopless.baseLocus
          (G₁.virtualExtend (D ∘ Sum.inl)) ∧
        G₂.virtualLoopless.marking none ∈ G₂.virtualLoopless.baseLocus
          (G₂.virtualExtend (D ∘ Sum.inr))) ↔
      (G₁.marking none ∈ G₁.weightedBaseLocus (D ∘ Sum.inl) ∧
        G₂.marking none ∈ G₂.weightedBaseLocus (D ∘ Sum.inr)) :=
    and_congr (G₁.mem_weightedBaseLocus_iff_mem_baseLocus_virtualLoopless _ _).symm
      (G₂.mem_weightedBaseLocus_iff_mem_baseLocus_virtualLoopless _ _).symm
  rw [weightedRank_def, weightedRank_def, ← ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  exact h

/-- **Shifted vertex-weighted rank subadditivity across a bridge:** re-expressing
`weightedRank_clutch_le` in terms of `D ∘ Sum.inl - Pi.single p₁ 1` and
`D ∘ Sum.inr - Pi.single p₂ 1` gives an additive offset of `2` when neither gluing vertex is a
weighted base point and `1` otherwise. -/
theorem weightedRank_clutch_le_sub_single (D : (G₁.clutch G₂).Vertex → ℤ) :
    (G₁.clutch G₂).weightedRank D ≤
      G₁.weightedRank (D ∘ Sum.inl - Pi.single (G₁.marking none) 1) +
        G₂.weightedRank (D ∘ Sum.inr - Pi.single (G₂.marking none) 1) +
        if G₁.marking none ∉ G₁.weightedBaseLocus (D ∘ Sum.inl) ∧
            G₂.marking none ∉ G₂.weightedBaseLocus (D ∘ Sum.inr) then 2 else 1 := by
  have h := G₁.weightedRank_clutch_le G₂ D
  by_cases h₁ : G₁.marking none ∈ G₁.weightedBaseLocus (D ∘ Sum.inl) <;>
    by_cases h₂ : G₂.marking none ∈ G₂.weightedBaseLocus (D ∘ Sum.inr)
  · have := (G₁.mem_weightedBaseLocus_iff _ _).mp h₁
    have := (G₂.mem_weightedBaseLocus_iff _ _).mp h₂
    simp only [h₁, h₂, and_self, not_true_eq_false, ↓reduceIte] at h ⊢; omega
  · have := (G₁.mem_weightedBaseLocus_iff _ _).mp h₁
    have := (G₂.not_mem_weightedBaseLocus_iff _ _).mp h₂
    simp only [h₁, h₂, and_false, false_and, not_true_eq_false, ↓reduceIte, add_zero] at h ⊢; omega
  · have := (G₁.not_mem_weightedBaseLocus_iff _ _).mp h₁
    have := (G₂.mem_weightedBaseLocus_iff _ _).mp h₂
    simp only [h₁, h₂, false_and, and_false, not_true_eq_false, ↓reduceIte, add_zero] at h ⊢; omega
  · have := (G₁.not_mem_weightedBaseLocus_iff _ _).mp h₁
    have := (G₂.not_mem_weightedBaseLocus_iff _ _).mp h₂
    simp only [h₁, h₂, not_false_eq_true, and_self, ↓reduceIte, add_zero] at h ⊢; omega

end RankSubadditivity

/-! ### Hyperelliptic bridge heredity -/

section HyperellipticBridgeHeredity

variable {ι : Type v} {κ : Type w}
  {G₁ : DualGraph.{u₁, v} (Option ι)} {G₂ : DualGraph.{u₂, w} (Option κ)}

/-- If `G₁.clutch G₂` is hyperelliptic, then `G₁` is hyperelliptic or has arithmetic genus `≤ 1`. -/
theorem IsHyperelliptic.clutch_left_or_genus_le_one (h : (G₁.clutch G₂).IsHyperelliptic) :
    G₁.IsHyperelliptic ∨ G₁.arithmeticGenus ≤ 1 := by
  by_cases hg₁ : G₁.arithmeticGenus ≤ 1
  · exact .inr hg₁
  · left
    obtain ⟨_, D, hdegD, hrankD⟩ := h
    let φ := G₁.clutchVirtualLooplessIso G₂
    let D' : (G₁.virtualLoopless.clutch G₂.virtualLoopless).Vertex → ℤ := D ∘ φ.vertexEquiv.symm
    have hdegD' : divDeg D' = 2 := by
      simp only [divDeg_def, D', Function.comp_apply]
      rw [φ.vertexEquiv.symm.sum_comp, ← divDeg_def, hdegD]
    have hrankD' : (G₁.virtualLoopless.clutch G₂.virtualLoopless).bakerNorineRank D' = 1 := by
      have hr := φ.bakerNorineRank_comp D'
      rw [show D' ∘ φ.vertexEquiv = D from funext fun _ ↦ by simp [D'], hrankD] at hr
      exact hr.symm
    let E₁ : G₁.virtualLoopless.Vertex → ℤ :=
      D' ∘ Sum.inl + divDeg (D' ∘ Sum.inr) • Pi.single (G₁.virtualLoopless.marking none) 1
    have hdegE₁ : divDeg E₁ = 2 := by
      rw [show E₁ = D' ∘ Sum.inl +
          divDeg (D' ∘ Sum.inr) • Pi.single (G₁.virtualLoopless.marking none) 1 from rfl,
        divDeg_add, divDeg_zsmul, divDeg_single, mul_one,
        ← G₁.virtualLoopless.divDeg_clutch_eq_add G₂.virtualLoopless D', hdegD']
    have hge1 : 1 ≤ G₁.virtualLoopless.bakerNorineRank E₁ := by
      have hle := (G₁.virtualLoopless.bakerNorineRank_clutch_le G₂.virtualLoopless
        (D' ∘ Sum.inl) (D' ∘ Sum.inr)).trans (min_le_left _ _)
      rw [show Sum.elim (D' ∘ Sum.inl) (D' ∘ Sum.inr) = D' by ext (_ | _) <;> rfl, hrankD'] at hle
      exact hle
    have hle2 : G₁.virtualLoopless.bakerNorineRank E₁ ≤ 2 :=
      (G₁.virtualLoopless.bakerNorineRank_le_divDeg (by omega)).trans hdegE₁.le
    have hne2 : G₁.virtualLoopless.bakerNorineRank E₁ ≠ 2 := by
      intro h2
      obtain ⟨v⟩ := G₁.virtualLoopless.vertexNonempty
      have h1 := G₁.virtualLoopless.bakerNorineRank_sub_one_le_sub_single E₁ v
      have hd1 : divDeg (E₁ - Pi.single v 1) = 1 := by rw [divDeg_sub, hdegE₁, divDeg_single]; omega
      have hle1 := G₁.virtualLoopless.bakerNorineRank_le_divDeg
        (by omega : 0 ≤ G₁.virtualLoopless.bakerNorineRank (E₁ - Pi.single v 1))
      have hb0 := G₁.virtualLoopless.firstBetti_eq_zero_of_bakerNorineRank_eq_one_of_divDeg_eq_one
        G₁.halfEdgeLink_virtualLoopless_self hd1 (by omega)
      have hga : G₁.virtualLoopless.arithmeticGenus = 0 := by
        rw [G₁.virtualLoopless.arithmeticGenus_def, hb0, add_zero]
        exact sum_eq_zero fun _ _ ↦ rfl
      rw [G₁.arithmeticGenus_virtualLoopless] at hga; omega
    exact ⟨by omega, E₁, hdegE₁, by omega⟩

/-- If `G₁.clutch G₂` is hyperelliptic, then `G₂` is hyperelliptic or has arithmetic genus `≤ 1`. -/
theorem IsHyperelliptic.clutch_right_or_genus_le_one (h : (G₁.clutch G₂).IsHyperelliptic) :
    G₂.IsHyperelliptic ∨ G₂.arithmeticGenus ≤ 1 :=
  (((G₂.clutch G₁).isHyperelliptic_reindex_iff PEmpty.elim).mp <|
    (((G₁.clutch G₂).isHyperelliptic_reindex_iff PEmpty.elim).mpr h).of_iso
      (clutchSwapIso G₁ G₂)).clutch_left_or_genus_le_one

variable {G : DualGraph.{u, v} ι}

private lemma IsHyperelliptic.bridgeClutch {e : G.Edge} (he : G.IsBridge e)
    (h : G.IsHyperelliptic) : ((G.bridgeLeft e).clutch (G.bridgeRight e)).IsHyperelliptic :=
  (((G.bridgeLeft e).clutch (G.bridgeRight e)).isHyperelliptic_reindex_iff PEmpty.elim).mp <|
    ((G.isHyperelliptic_reindex_iff PEmpty.elim).mpr h).of_iso (G.bridgeClutchIso he)

/-- If `G` is hyperelliptic and `e` is a bridge, then `G.bridgeLeft e` is hyperelliptic or has
arithmetic genus `≤ 1`. -/
theorem IsHyperelliptic.bridgeLeft_or_genus_le_one {e : G.Edge} (he : G.IsBridge e)
    (h : G.IsHyperelliptic) :
    (G.bridgeLeft e).IsHyperelliptic ∨ (G.bridgeLeft e).arithmeticGenus ≤ 1 :=
  (h.bridgeClutch he).clutch_left_or_genus_le_one

/-- If `G` is hyperelliptic and `e` is a bridge, then `G.bridgeRight e` is hyperelliptic or has
arithmetic genus `≤ 1`. -/
theorem IsHyperelliptic.bridgeRight_or_genus_le_one {e : G.Edge} (he : G.IsBridge e)
    (h : G.IsHyperelliptic) :
    (G.bridgeRight e).IsHyperelliptic ∨ (G.bridgeRight e).arithmeticGenus ≤ 1 :=
  (h.bridgeClutch he).clutch_right_or_genus_le_one

end HyperellipticBridgeHeredity

/-! ### `[Nontrivial]` witnesses and strict subadditivity on clutched theta graphs -/

section Witnesses

private lemma halfEdgeLink_self_thetaGraph (v : Fin 2) : thetaGraph.halfEdgeLink v v = 0 := by
  rw [thetaGraph.halfEdgeLink_self_eq_zero_iff]; revert v; decide

/-- Negative `[Nontrivial]` witness for `IsBridge`: no edge of `thetaGraph` is a bridge. -/
theorem not_isBridge_thetaGraph (e : thetaGraph.Edge) : ¬ thetaGraph.IsBridge e := by
  rw [thetaGraph.isBridge_iff_smoothingVertex_ne, not_not]
  obtain ⟨e', he'⟩ : ∃ e' : Fin 3, e' ≠ e := by
    fin_cases e <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
  exact thetaGraph.smoothingVertex_endpoint ({e}ᶜ : Finset (Fin 3))
    (mem_compl.mpr (mt mem_singleton.mp he')) 0 1

/-- Positive `[Nontrivial]` witness for `IsBridgeFree`: `thetaGraph` is bridge-free. -/
theorem isBridgeFree_thetaGraph : thetaGraph.IsBridgeFree := not_isBridge_thetaGraph

/-- Positive `[Nontrivial]` witness for `IsBridge`: the clutching edge `none` joining two copies of
`thetaGraph` is a bridge. -/
theorem isBridge_clutch_thetaGraph_none :
    ((thetaGraph.addMarking (0 : Fin 2)).clutch (thetaGraph.addMarking (0 : Fin 2))).IsBridge
      none :=
  isBridge_clutch_none _ _

/-- Negative `[Nontrivial]` witness for `IsBridgeFree`: clutching two copies of `thetaGraph`
produces a graph that is not bridge-free. -/
theorem not_isBridgeFree_clutch_thetaGraph :
    ¬ ((thetaGraph.addMarking (0 : Fin 2)).clutch
      (thetaGraph.addMarking (0 : Fin 2))).IsBridgeFree :=
  fun h ↦ h none isBridge_clutch_thetaGraph_none

/-- Nontriviality of the vertex type of two clutched copies of `thetaGraph`. -/
theorem nontrivial_vertex_clutch_thetaGraph :
    Nontrivial
      ((thetaGraph.addMarking (0 : Fin 2)).clutch (thetaGraph.addMarking (0 : Fin 2))).Vertex :=
  ⟨⟨.inl 0, .inr 0, by simp⟩⟩

private lemma bakerNorineRank_single_zero_thetaGraph :
    thetaGraph.bakerNorineRank (Pi.single (M := fun _ : Fin 2 ↦ ℤ) 0 1) = 0 := by
  have hnn : 0 ≤ thetaGraph.bakerNorineRank (Pi.single (M := fun _ : Fin 2 ↦ ℤ) 0 1) :=
    (thetaGraph.bakerNorineRank_nonneg_iff _).mpr <| .of_nonneg thetaGraph fun v ↦ by
      fin_cases v <;> decide
  have hle := (thetaGraph.bakerNorineRank_le_divDeg hnn).trans (by rw [divDeg_single])
  have hne1 : thetaGraph.bakerNorineRank (Pi.single (M := fun _ : Fin 2 ↦ ℤ) 0 1) ≠ 1 := by
    intro h1
    have hb0 := thetaGraph.firstBetti_eq_zero_of_bakerNorineRank_eq_one_of_divDeg_eq_one
      halfEdgeLink_self_thetaGraph (divDeg_single 0 1) h1
    have hb2 : thetaGraph.firstBetti = 2 := by rw [firstBetti_def]; decide
    omega
  omega

/-- On `thetaGraph`, the divisor `![2, 0]` has Baker–Norine rank `0`. -/
theorem bakerNorineRank_two_zero_thetaGraph :
    thetaGraph.bakerNorineRank (![2, 0] : Fin 2 → ℤ) = 0 := by
  have hred : thetaGraph.IsReducedDiv (1 : Fin 2) ![2, -1] := by
    refine ⟨fun v hv ↦ by fin_cases v <;> [decide; exact (hv rfl).elim], fun A hA h1A ↦ ?_⟩
    have h0A : (0 : Fin 2) ∈ A := by
      obtain ⟨x, hx⟩ := hA; fin_cases x <;> [exact hx; exact (h1A hx).elim]
    have hle := single_le_sum (f := fun w ↦ (thetaGraph.halfEdgeLink 0 w : ℤ))
      (fun _ _ ↦ Int.natCast_nonneg _) (mem_compl.mpr h1A)
    have h3 : (thetaGraph.halfEdgeLink 0 1 : ℤ) = 3 := by rw [halfEdgeLink_def]; decide
    exact ⟨0, h0A, by change (2 : ℤ) < _; omega⟩
  have hnn : 0 ≤ thetaGraph.bakerNorineRank (![2, 0] : Fin 2 → ℤ) :=
    (thetaGraph.bakerNorineRank_nonneg_iff _).mpr <| .of_nonneg thetaGraph fun v ↦ by
      fin_cases v <;> decide
  have hnot1 : ¬ 1 ≤ thetaGraph.bakerNorineRank (![2, 0] : Fin 2 → ℤ) := by
    rw [thetaGraph.le_bakerNorineRank_iff _ zero_le_one]
    intro hall
    have heff := hall (Pi.single (M := fun _ : Fin 2 ↦ ℤ) 1 1)
      (fun v ↦ by fin_cases v <;> decide) (divDeg_single 1 1)
    rw [show (![2, 0] : Fin 2 → ℤ) - Pi.single 1 1 = ![2, -1] by ext v; fin_cases v <;> decide]
      at heff
    have h0 := hred.bakerNorineRank_nonneg_iff.mp
      ((thetaGraph.bakerNorineRank_nonneg_iff _).mpr heff)
    revert h0; decide
  omega

/-- **Strict-inequality witness for vertex-weighted rank subadditivity across a bridge:** on the
clutching of two copies of `thetaGraph` at vertex `0` with divisor `Sum.elim [0] [0]`, both gluing
vertices belong to their respective weighted base loci and both halves have weighted rank `0`, yet
the glued divisor has weighted rank `0 < 0 + 0 + 1`. -/
theorem weightedRank_clutch_thetaGraph_lt :
    let G₁ := thetaGraph.addMarking (0 : Fin 2)
    let G₂ := thetaGraph.addMarking (0 : Fin 2)
    let D : (G₁.clutch G₂).Vertex → ℤ :=
      Sum.elim (Pi.single (0 : Fin 2) 1) (Pi.single (0 : Fin 2) 1)
    G₁.marking none ∈ G₁.weightedBaseLocus (D ∘ Sum.inl) ∧
      G₂.marking none ∈ G₂.weightedBaseLocus (D ∘ Sum.inr) ∧
      (G₁.clutch G₂).weightedRank D = 0 ∧
      G₁.weightedRank (D ∘ Sum.inl) = 0 ∧
      G₂.weightedRank (D ∘ Sum.inr) = 0 ∧
      (G₁.clutch G₂).weightedRank D <
        G₁.weightedRank (D ∘ Sum.inl) + G₂.weightedRank (D ∘ Sum.inr) + 1 := by
  intro G₁ G₂ D
  have hloop₁ (v : G₁.Vertex) : G₁.halfEdgeLink v v = 0 := halfEdgeLink_self_thetaGraph v
  have hloop_cl (x : (G₁.clutch G₂).Vertex) : (G₁.clutch G₂).halfEdgeLink x x = 0 := by
    rcases x with v | v
    · rw [G₁.halfEdgeLink_clutch_inl_inl G₂]; exact hloop₁ v
    · rw [G₁.halfEdgeLink_clutch_inr_inr G₂]; exact hloop₁ v
  have hgen_cl : (G₁.clutch G₂).genus = 0 := by ext (v | v) <;> rfl
  have hr₁ : G₁.weightedRank (D ∘ Sum.inl) = 0 := by
    rw [G₁.weightedRank_eq_bakerNorineRank_of_loopless_of_genus_zero hloop₁ rfl]
    exact (thetaGraph.bakerNorineRank_addMarking (0 : Fin 2) _).trans
      bakerNorineRank_single_zero_thetaGraph
  have hr₂ : G₂.weightedRank (D ∘ Sum.inr) = 0 := hr₁
  have hbase₁ : G₁.marking none ∈ G₁.weightedBaseLocus (D ∘ Sum.inl) := by
    rw [G₁.mem_weightedBaseLocus_iff, hr₁,
      show D ∘ Sum.inl - Pi.single (G₁.marking none) 1 = 0 from sub_self _,
      G₁.weightedRank_eq_bakerNorineRank_of_loopless_of_genus_zero hloop₁ rfl,
      G₁.bakerNorineRank_zero]
  have hr_nn : 0 ≤ (G₁.clutch G₂).weightedRank D := by
    rw [(G₁.clutch G₂).weightedRank_nonneg_iff_bakerNorineRank_nonneg,
      (G₁.clutch G₂).bakerNorineRank_nonneg_iff]
    exact .of_nonneg (G₁.clutch G₂) (Sum.rec (fun v ↦ by fin_cases v <;> decide)
      (fun v ↦ by fin_cases v <;> decide))
  have hr_le : (G₁.clutch G₂).weightedRank D ≤ 0 := by
    rw [(G₁.clutch G₂).weightedRank_eq_bakerNorineRank_of_loopless_of_genus_zero hloop_cl hgen_cl]
    have h := (G₁.bakerNorineRank_clutch_le G₂ (Pi.single (0 : Fin 2) 1)
      (Pi.single (0 : Fin 2) 1)).trans (min_le_left _ _)
    change (G₁.clutch G₂).bakerNorineRank D ≤
      G₁.bakerNorineRank (Pi.single (0 : Fin 2) 1 +
        divDeg (Pi.single (0 : Fin 2) 1) • Pi.single (0 : Fin 2) 1) at h
    rwa [show (Pi.single (M := fun _ : Fin 2 ↦ ℤ) 0 1 +
        divDeg (Pi.single (M := fun _ : Fin 2 ↦ ℤ) 0 1) • Pi.single (0 : Fin 2) 1) = ![2, 0] by
        ext v; fin_cases v <;> decide,
      thetaGraph.bakerNorineRank_addMarking (0 : Fin 2), bakerNorineRank_two_zero_thetaGraph] at h
  exact ⟨hbase₁, hbase₁, by omega, hr₁, hr₂, by omega⟩

end Witnesses

end DualGraph

end TauCeti
