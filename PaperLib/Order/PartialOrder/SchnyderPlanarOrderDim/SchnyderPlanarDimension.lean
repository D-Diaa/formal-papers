module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarMap
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
public import PaperLib.Order.Dimension.CriticalPairsIncidence
public import PaperLib.Order.Dimension.SchnyderWoodShelling

import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapChord
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSplit
import PaperLib.Combinatorics.StructuralDecomposition.PlanarTwoSum
import PaperLib.Combinatorics.StructuralDecomposition.WagnerEdgeSurgery
import PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap
import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import PaperLib.Order.Dimension.Basic
import PaperLib.Order.Dimension.SchnyderShelling.RotationLift
import PaperLib.Order.Dimension.SchnyderShelling.ShellGeometry
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Schnyder's Planar Graph Dimension Theorem (`dim(I(G)) ≤ 3`)

Completes Schnyder's theorem on the incidence poset `IncidencePoset G` under standard Lean axioms
(`K_5` and `K_{3,3}` lower bounds are established in
`PaperLib.Order.Dimension.CriticalPairsIncidence`, and the outer-vertex deletion shelling step
for near-triangulations lives in `PaperLib.Order.Dimension.SchnyderWoodShelling`):

1. **Chord splitting and near-triangulations** (`exists_schnyderWood_of_nearTriangulation`,
   `posetDim_incidencePoset_le_three_of_nearTriangulation`): proves existence of a `SchnyderWood`
   and `IsNearTriRealizer` on every finite `2`-connected planar near-triangulation by strong
   induction on vertex cardinality, combining `schnyderWood_nearTri_card_three`,
   `nearTriRealizer_card_three`, `schnyderWood_nearTri_deleteVertex_step`,
   `nearTriRealizer_deleteVertex_step`, and facial chord splitting.
2. **Wagner-planar reduction and `2`-sum gluing** (`isWagnerPlanar_addEdge_cutVertex`,
   `planarMap_twoSum`, `exists_planarMap_supergraph_of_isWagnerPlanar_twoConnected`): reduces any
   finite `IsWagnerPlanar` graph to a `2`-connected planar supergraph and near-triangulation via
   `0`-sum/cut-vertex edge additions and `2`-sum gluing of planar maps.
3. **Headline planar dimension theorems** (`posetDim_incidencePoset_le_three_of_isWagnerPlanar`,
   `posetDim_incidencePoset_le_three_of_isMapPlanar`,
   `posetDim_incidencePoset_le_three_of_planarMap`,
   `posetDim_incidencePoset_le_three_of_planarRotation`,
   `schnyderThreeTreeRealizer_planarGraph_dimLe3`): establishes `posetDim (IncidencePoset G) ≤ 3`
   for all finite planar graphs across all four planarity representations, together with the
   near-triangulation `3`-tree realizer theorem and a concrete `K_4` witness.
-/

public section

namespace PaperLib.Order

open _root_.Order PaperLib.Order.Dimension SimpleGraph Equiv
open PaperLib.Order.Dimension.IncidencePoset

private lemma irrefl_transGen_split' {V : Type*} {r : V → V → Prop} (V₁ : Set V)
    {r₁ : V₁ → V₁ → Prop} {r₂ : {x : V // x ∉ V₁} → {x : V // x ∉ V₁} → Prop}
    (hclosed : ∀ a b, a ∈ V₁ → r a b → b ∈ V₁)
    (hsub₁ : ∀ a b (ha : a ∈ V₁) (hb : b ∈ V₁), r a b → r₁ ⟨a, ha⟩ ⟨b, hb⟩)
    (hsub₂ : ∀ a b (ha : a ∉ V₁) (hb : b ∉ V₁), r a b → r₂ ⟨a, ha⟩ ⟨b, hb⟩)
    (hirr₁ : Std.Irrefl (Relation.TransGen r₁))
    (hirr₂ : Std.Irrefl (Relation.TransGen r₂)) : Std.Irrefl (Relation.TransGen r) := by
  refine ⟨fun x h ↦ ?_⟩
  by_cases hx : x ∈ V₁
  · have hstay : ∀ {a b}, Relation.TransGen r a b → ∀ (ha : a ∈ V₁),
        ∃ hb : b ∈ V₁, Relation.TransGen r₁ ⟨a, ha⟩ ⟨b, hb⟩ := fun ht ↦ by
      induction ht with
      | single hab =>
        intro ha; have hb := hclosed _ _ ha hab
        exact ⟨hb, .single (hsub₁ _ _ ha hb hab)⟩
      | tail _ hbc ih =>
        intro ha; obtain ⟨hb, htr⟩ := ih ha
        have hc := hclosed _ _ hb hbc
        exact ⟨hc, .tail htr (hsub₁ _ _ hb hc hbc)⟩
    obtain ⟨_, htr⟩ := hstay h hx
    exact hirr₁.irrefl ⟨x, hx⟩ htr
  · have hstay₂ : ∀ {a b}, Relation.TransGen r a b → ∀ (hb : b ∉ V₁),
        ∃ ha : a ∉ V₁, Relation.TransGen r₂ ⟨a, ha⟩ ⟨b, hb⟩ := fun ht ↦ by
      induction ht with
      | single hab =>
        intro hb; have ha : _ ∉ V₁ := fun ha₁ ↦ hb (hclosed _ _ ha₁ hab)
        exact ⟨ha, .single (hsub₂ _ _ ha hb hab)⟩
      | tail _ hbc ih =>
        intro hc; have hb : _ ∉ V₁ := fun hb₁ ↦ hc (hclosed _ _ hb₁ hbc)
        obtain ⟨ha, htr⟩ := ih hb
        exact ⟨ha, .tail htr (hsub₂ _ _ hb hc hbc)⟩
    obtain ⟨_, htr⟩ := hstay₂ h hx
    exact hirr₂.irrefl ⟨x, hx⟩ htr

private lemma sameFace_not_symm {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (e : G.Dart) :
    ¬ M.SameFace e e.symm := by
  intro hsf
  obtain ⟨m, hm3, _, _, hc_inj, _, hsame⟩ := M.exists_faceCycle_enum h2 e
  obtain ⟨⟨j, hj⟩, hj_eq⟩ := (hsame e.symm).mp hsf
  have hj1 : (⟨j, hj⟩ : Fin m) = ⟨1, by omega⟩ := hc_inj (by
    change ((M.facePerm ^ j) e).fst = (M.facePerm e).fst
    rw [hj_eq, M.facePerm_fst]; rfl)
  have hj_val : j = 1 := congrArg Fin.val hj1
  subst hj_val
  have hfp : M.facePerm e = e.symm := by simpa using hj_eq
  have h2_eq : (⟨2, by omega⟩ : Fin m) = ⟨0, by omega⟩ := hc_inj (by
    change ((M.facePerm ^ 2) e).fst = ((M.facePerm ^ 0) e).fst
    rw [pow_two, Perm.mul_apply, hfp, M.facePerm_fst]; simp)
  have : (2 : ℕ) = 0 := congrArg Fin.val h2_eq
  omega

/-! ### 1. Chord Splitting and Near-Triangulation Shelling -/

section NearTriChordSplit

private lemma nearTri_chordSplit_glue {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d_out : G.Dart)
    {b_u b_w e : G.Dart} (hface : M.SameFace b_u b_w) (hu : b_u.fst = e.fst) (hw : b_w.fst = e.snd)
    (hd_bu : M.SameFace d_out b_u) (hn1 : ¬ M.SameFace d_out e) (hn2 : ¬ M.SameFace d_out e.symm)
    (cs : M.ChordSplit b_u b_w e)
    {d₁ : (G.induce cs.V₁).Dart}
    (hd₁_eq : dartIncl G cs.V₁ d₁ = d_out)
    (hd₁_sf : cs.M₁.SameFace d₁ ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩)
    (ih₁ : Nonempty (SchnyderWood cs.M₁ d₁) ∧
      ∃ R₁ : Fin 3 → cs.V₁ → cs.V₁ → Prop, IsNearTriRealizer cs.M₁ d₁ R₁)
    (ih₂ : let e₂ : (G.induce cs.V₂).Dart :=
        ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩
      Nonempty (SchnyderWood cs.M₂ e₂) ∧
        ∃ R₂ : Fin 3 → cs.V₂ → cs.V₂ → Prop, IsNearTriRealizer cs.M₂ e₂ R₂) :
    Nonempty (SchnyderWood M d_out) ∧
      ∃ R : Fin 3 → V → V → Prop, IsNearTriRealizer M d_out R := by
  classical
  let _ : Finite G.Dart := M.finite_dart
  let _ : Finite (G.induce cs.V₁).Dart := cs.M₁.finite_dart
  let _ : Finite (G.induce cs.V₂).Dart := cs.M₂.finite_dart
  let e₁ : (G.induce cs.V₁).Dart :=
    ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
  let e₂ : (G.induce cs.V₂).Dart :=
    ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩
  obtain ⟨⟨W₁⟩, R₁, hR₁⟩ := ih₁
  obtain ⟨⟨W₂⟩, R₂, hR₂⟩ := ih₂
  have hv2_mem2 : ∀ {x : V}, x ∉ cs.V₁ → x ∈ cs.V₂ := fun hx ↦
    (cs.union_eq ▸ Set.mem_univ _).resolve_left hx
  have hv2_ne_ef : ∀ {x : V}, x ∉ cs.V₁ → x ≠ e.fst := fun hx heq ↦
    hx (heq ▸ cs.e_fst_mem₁)
  have hv2_ne_es : ∀ {x : V}, x ∉ cs.V₁ → x ≠ e.snd := fun hx heq ↦
    hx (heq ▸ cs.e_snd_mem₁)
  have hd_out_fst1 : d_out.fst ∈ cs.V₁ := hd₁_eq ▸ d₁.fst.2
  have hd_out_snd1 : d_out.snd ∈ cs.V₁ := hd₁_eq ▸ d₁.snd.2
  have hd₁_fst_eq : d₁.fst = ⟨d_out.fst, hd_out_fst1⟩ := by
    apply Subtype.ext; change (dartIncl G cs.V₁ d₁).fst = d_out.fst; rw [hd₁_eq]
  have hd₁_snd_eq : d₁.snd = ⟨d_out.snd, hd_out_snd1⟩ := by
    apply Subtype.ext; change (dartIncl G cs.V₁ d₁).snd = d_out.snd; rw [hd₁_eq]
  have he₁_ne_d₁ : e₁ ≠ d₁ := fun heq ↦ hn2 (by
    have hs : e.symm = d_out := by rw [← hd₁_eq, ← heq]; rfl
    rw [hs]; exact M.sameFace_refl d_out)
  have hd₁_fst_ne_es : d_out.fst ≠ e.snd := fun heq ↦ he₁_ne_d₁ (by
    refine cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁ (cs.M₁.sameFace_symm hd₁_sf) ?_
    exact Subtype.ext (by
      change e.snd = d₁.fst.1
      rw [← heq]; exact (congrArg Subtype.val hd₁_fst_eq).symm))
  have hd₁_snd_ne_ef : d_out.snd ≠ e.fst := fun heq ↦ he₁_ne_d₁ (by
    apply cs.M₁.facePerm.injective
    have h1 : cs.M₁.SameFace (cs.M₁.facePerm e₁) e₁ := cs.M₁.sameFace_symm ⟨1, rfl⟩
    have h2' : cs.M₁.SameFace d₁ (cs.M₁.facePerm d₁) := ⟨1, rfl⟩
    refine cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁
      (h1.trans ((cs.M₁.sameFace_symm hd₁_sf).trans h2')) ?_
    rw [cs.M₁.facePerm_fst, cs.M₁.facePerm_fst]
    exact Subtype.ext (by
      change e.fst = d₁.snd.1
      rw [← heq]; exact (congrArg Subtype.val hd₁_snd_eq).symm))
  have hef1 : (⟨e.fst, cs.e_fst_mem₁⟩ : cs.V₁) ≠ ⟨e.snd, cs.e_snd_mem₁⟩ :=
    fun h ↦ e.adj.ne (congrArg Subtype.val h)
  have hef2 : (⟨e.fst, cs.e_fst_mem₂⟩ : cs.V₂) ≠ ⟨e.snd, cs.e_snd_mem₂⟩ :=
    fun h ↦ e.adj.ne (congrArg Subtype.val h)
  let ef₁ : cs.V₁ := ⟨e.fst, cs.e_fst_mem₁⟩
  let es₁ : cs.V₁ := ⟨e.snd, cs.e_snd_mem₁⟩
  let ef₂ : cs.V₂ := ⟨e.fst, cs.e_fst_mem₂⟩
  let es₂ : cs.V₂ := ⟨e.snd, cs.e_snd_mem₂⟩
  -- Schnyder wood gluing
  let P : Fin 3 → V → Option V := fun k v ↦
    if hv : v ∈ cs.V₁ then (W₁.parent k ⟨v, hv⟩).map Subtype.val
    else (W₂.parent k ⟨v, hv2_mem2 hv⟩).map Subtype.val
  have hP_V₁ : ∀ k {v : V} (hv : v ∈ cs.V₁),
      P k v = (W₁.parent k ⟨v, hv⟩).map Subtype.val := fun k _ hv ↦ by
    simp only [P, hv, ↓reduceDIte]
  have hP_V₂ : ∀ k {v : V} (hv : v ∉ cs.V₁),
      P k v = (W₂.parent k ⟨v, hv2_mem2 hv⟩).map Subtype.val := fun k _ hv ↦ by
    simp only [P, hv, ↓reduceDIte]
  have hadj_P : ∀ k v p, P k v = some p → G.Adj v p := fun k v p hp ↦ by
    by_cases hv : v ∈ cs.V₁
    · rw [hP_V₁ k hv] at hp; obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
      exact W₁.adj_parent k ⟨v, hv⟩ q hq
    · rw [hP_V₂ k hv] at hp; obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
      exact W₂.adj_parent k ⟨v, hv2_mem2 hv⟩ q hq
  have hW2_none_ef : ∀ k, W₂.parent k ef₂ = none := fun k ↦ W₂.parent_zero_none k
  have hW2_none_es : ∀ k, W₂.parent k es₂ = none := fun k ↦ W₂.parent_one_none k
  have hP_target_fst : ∀ k v, P k v = some d_out.fst → k = 0 := fun k v hp ↦ by
    by_cases hv : v ∈ cs.V₁
    · rw [hP_V₁ k hv] at hp; obtain ⟨q, hq, hq_eq⟩ := Option.map_eq_some_iff.mp hp
      have hq1 : q = d₁.fst := Subtype.ext (hq_eq.trans (congrArg Subtype.val hd₁_fst_eq).symm)
      exact W₁.parent_target_fst k ⟨v, hv⟩ (hq1 ▸ hq)
    · rw [hP_V₂ k hv] at hp; obtain ⟨q, hq, hq_eq⟩ := Option.map_eq_some_iff.mp hp
      have hq_mem : q.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨hq_eq.symm ▸ hd_out_fst1, q.2⟩
      rw [cs.inter_eq] at hq_mem
      rcases hq_mem with hq_ef | hq_es
      · obtain rfl : q = ef₂ := Subtype.ext hq_ef
        exact W₂.parent_target_fst k ⟨v, hv2_mem2 hv⟩ hq
      · exact (hd₁_fst_ne_es (hq_eq.symm.trans hq_es)).elim
  have hP_target_snd : ∀ k v, P k v = some d_out.snd → k = 1 := fun k v hp ↦ by
    by_cases hv : v ∈ cs.V₁
    · rw [hP_V₁ k hv] at hp; obtain ⟨q, hq, hq_eq⟩ := Option.map_eq_some_iff.mp hp
      have hq1 : q = d₁.snd := Subtype.ext (hq_eq.trans (congrArg Subtype.val hd₁_snd_eq).symm)
      exact W₁.parent_target_snd k ⟨v, hv⟩ (hq1 ▸ hq)
    · rw [hP_V₂ k hv] at hp; obtain ⟨q, hq, hq_eq⟩ := Option.map_eq_some_iff.mp hp
      have hq_mem : q.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨hq_eq.symm ▸ hd_out_snd1, q.2⟩
      rw [cs.inter_eq] at hq_mem
      rcases hq_mem with hq_ef | hq_es
      · exact (hd₁_snd_ne_ef (hq_eq.symm.trans hq_ef)).elim
      · obtain rfl : q = es₂ := Subtype.ext hq_es
        exact W₂.parent_target_snd k ⟨v, hv2_mem2 hv⟩ hq
  have hP_disjoint : ∀ {k₁ k₂ : Fin 3} {u₁ w₁ u₂ w₂ : V},
      k₁ ≠ k₂ → P k₁ u₁ = some w₁ → P k₂ u₂ = some w₂ → s(u₁, w₁) ≠ s(u₂, w₂) := by
    intro k₁ k₂ u₁ w₁ u₂ w₂ hkne hp₁ hp₂ heq
    have hcross : ∀ {a b : Fin 3} {xa ya xb yb : V}, P a xa = some ya → P b xb = some yb →
        s(xa, ya) = s(xb, yb) → xa ∈ cs.V₁ → xb ∉ cs.V₁ → False :=
      fun {a b xa ya xb yb} hpa hpb he hxa hxb ↦ by
        rw [hP_V₁ a hxa] at hpa; obtain ⟨q₁, _, hq₁⟩ := Option.map_eq_some_iff.mp hpa
        rw [hP_V₂ b hxb] at hpb; obtain ⟨q₂, _, hq₂⟩ := Option.map_eq_some_iff.mp hpb
        rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hxb (h1 ▸ hxa)
        · exact hxb (h2 ▸ hq₁ ▸ q₁.2)
    by_cases hu1 : u₁ ∈ cs.V₁ <;> by_cases hu2 : u₂ ∈ cs.V₁
    · rw [hP_V₁ k₁ hu1] at hp₁; rw [hP_V₁ k₂ hu2] at hp₂
      obtain ⟨p₁, hp₁', h1eq⟩ := Option.map_eq_some_iff.mp hp₁
      obtain ⟨p₂, hp₂', h2eq⟩ := Option.map_eq_some_iff.mp hp₂
      have heq' : s((⟨u₁, hu1⟩ : cs.V₁), p₁) = s(⟨u₂, hu2⟩, p₂) := by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sym2.eq_iff.mpr
            (Or.inl ⟨Subtype.ext h1, Subtype.ext (h1eq.trans (h2.trans h2eq.symm))⟩)
        · exact Sym2.eq_iff.mpr
            (Or.inr ⟨Subtype.ext (h1.trans h2eq.symm), Subtype.ext (h1eq.trans h2)⟩)
      exact W₁.edge_disjoint hkne hp₁' hp₂' heq'
    · exact hcross hp₁ hp₂ heq hu1 hu2
    · exact hcross hp₂ hp₁ heq.symm hu2 hu1
    · rw [hP_V₂ k₁ hu1] at hp₁; rw [hP_V₂ k₂ hu2] at hp₂
      obtain ⟨p₁, hp₁', h1eq⟩ := Option.map_eq_some_iff.mp hp₁
      obtain ⟨p₂, hp₂', h2eq⟩ := Option.map_eq_some_iff.mp hp₂
      have heq' : s((⟨u₁, hv2_mem2 hu1⟩ : cs.V₂), p₁) = s(⟨u₂, hv2_mem2 hu2⟩, p₂) := by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sym2.eq_iff.mpr
            (Or.inl ⟨Subtype.ext h1, Subtype.ext (h1eq.trans (h2.trans h2eq.symm))⟩)
        · exact Sym2.eq_iff.mpr
            (Or.inr ⟨Subtype.ext (h1.trans h2eq.symm), Subtype.ext (h1eq.trans h2)⟩)
      exact W₂.edge_disjoint hkne hp₁' hp₂' heq'
  have hP_zero_none : ∀ k, P k d_out.fst = none := fun k ↦ by
    rw [hP_V₁ k hd_out_fst1, ← hd₁_fst_eq, W₁.parent_zero_none k]; rfl
  have hP_one_none : ∀ k, P k d_out.snd = none := fun k ↦ by
    rw [hP_V₁ k hd_out_snd1, ← hd₁_snd_eq, W₁.parent_one_none k]; rfl
  have hW : SchnyderWood M d_out :=
    { parent := P
      adj_parent := hadj_P
      parent_zero_none := hP_zero_none
      parent_one_none := hP_one_none
      parent_target_fst := hP_target_fst
      parent_target_snd := hP_target_snd
      edge_disjoint := hP_disjoint
      parent_zero_some := fun v hv0 hv1 ↦ by
        by_cases hv : v ∈ cs.V₁
        · rw [hP_V₁ 0 hv, Option.isSome_map]
          exact W₁.parent_zero_some ⟨v, hv⟩
            (fun h ↦ hv0 ((congrArg Subtype.val h).trans (congrArg Subtype.val hd₁_fst_eq)))
            (fun h ↦ hv1 ((congrArg Subtype.val h).trans (congrArg Subtype.val hd₁_snd_eq)))
        · rw [hP_V₂ 0 hv, Option.isSome_map]
          exact W₂.parent_zero_some ⟨v, hv2_mem2 hv⟩
            (fun h ↦ hv2_ne_ef hv (congrArg Subtype.val h))
            (fun h ↦ hv2_ne_es hv (congrArg Subtype.val h))
      parent_one_some := fun v hv0 hv1 ↦ by
        by_cases hv : v ∈ cs.V₁
        · rw [hP_V₁ 1 hv, Option.isSome_map]
          exact W₁.parent_one_some ⟨v, hv⟩
            (fun h ↦ hv0 ((congrArg Subtype.val h).trans (congrArg Subtype.val hd₁_fst_eq)))
            (fun h ↦ hv1 ((congrArg Subtype.val h).trans (congrArg Subtype.val hd₁_snd_eq)))
        · rw [hP_V₂ 1 hv, Option.isSome_map]
          exact W₂.parent_one_some ⟨v, hv2_mem2 hv⟩
            (fun h ↦ hv2_ne_ef hv (congrArg Subtype.val h))
            (fun h ↦ hv2_ne_es hv (congrArg Subtype.val h))
      parent_two_none_iff := fun v ↦ by
        by_cases hv : v ∈ cs.V₁
        · have hc := chordSplit_onOuter_iff₁ hface hu hw cs ⟨v, hv⟩
          dsimp only at hc
          rw [hP_V₁ 2 hv, Option.map_eq_none_iff, W₁.parent_two_none_iff,
            onOuter_congr_sameFace hd₁_sf, hc, onOuter_congr_sameFace hd_bu.symm]
        · have hc := chordSplit_onOuter_iff₂ hface hu hw cs ⟨v, hv2_mem2 hv⟩
          dsimp only at hc
          rw [hP_V₂ 2 hv, Option.map_eq_none_iff, W₂.parent_two_none_iff,
            hc, onOuter_congr_sameFace hd_bu.symm]
      edge_covered := fun u w huw hne ↦ by
        rcases cs.adj_subset huw with ⟨hu1, hw1⟩ | ⟨hu2, hw2⟩
        · have hne1 : s((⟨u, hu1⟩ : cs.V₁), ⟨w, hw1⟩) ≠ s(d₁.fst, d₁.snd) := fun heq ↦ hne (by
            have hm := congrArg (Sym2.map Subtype.val) heq
            simpa [hd₁_fst_eq, hd₁_snd_eq] using hm)
          obtain ⟨k, hk | hk⟩ := W₁.edge_covered ⟨u, hu1⟩ ⟨w, hw1⟩ huw hne1
          · exact ⟨k, Or.inl (by rw [hP_V₁ k hu1, hk]; rfl)⟩
          · exact ⟨k, Or.inr (by rw [hP_V₁ k hw1, hk]; rfl)⟩
        · by_cases hboth : u ∈ cs.V₁ ∧ w ∈ cs.V₁
          · have hne1 : s((⟨u, hboth.1⟩ : cs.V₁), ⟨w, hboth.2⟩) ≠ s(d₁.fst, d₁.snd) :=
              fun heq ↦ hne (by
                have hm := congrArg (Sym2.map Subtype.val) heq
                simpa [hd₁_fst_eq, hd₁_snd_eq] using hm)
            obtain ⟨k, hk | hk⟩ := W₁.edge_covered ⟨u, hboth.1⟩ ⟨w, hboth.2⟩ huw hne1
            · exact ⟨k, Or.inl (by rw [hP_V₁ k hboth.1, hk]; rfl)⟩
            · exact ⟨k, Or.inr (by rw [hP_V₁ k hboth.2, hk]; rfl)⟩
          · have hne2 : s((⟨u, hu2⟩ : cs.V₂), ⟨w, hw2⟩) ≠ s(e₂.fst, e₂.snd) := fun heq ↦ by
              apply hboth
              have hm : s(u, w) = s(e.fst, e.snd) := congrArg (Sym2.map Subtype.val) heq
              rcases Sym2.eq_iff.mp hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨cs.e_fst_mem₁, cs.e_snd_mem₁⟩
              · exact ⟨cs.e_snd_mem₁, cs.e_fst_mem₁⟩
            obtain ⟨k, hk | hk⟩ := W₂.edge_covered ⟨u, hu2⟩ ⟨w, hw2⟩ huw hne2
            · have hu_n1 : u ∉ cs.V₁ := fun hu1 ↦ by
                have hinter : u ∈ cs.V₁ ∩ cs.V₂ := ⟨hu1, hu2⟩
                rw [cs.inter_eq] at hinter
                rcases hinter with rfl | rfl
                · rw [hW2_none_ef k] at hk; exact absurd hk (by simp)
                · rw [hW2_none_es k] at hk; exact absurd hk (by simp)
              exact ⟨k, Or.inl (by rw [hP_V₂ k hu_n1, hk]; rfl)⟩
            · have hw_n1 : w ∉ cs.V₁ := fun hw1 ↦ by
                have hinter : w ∈ cs.V₁ ∩ cs.V₂ := ⟨hw1, hw2⟩
                rw [cs.inter_eq] at hinter
                rcases hinter with rfl | rfl
                · rw [hW2_none_ef k] at hk; exact absurd hk (by simp)
                · rw [hW2_none_es k] at hk; exact absurd hk (by simp)
              exact ⟨k, Or.inr (by rw [hP_V₂ k hw_n1, hk]; rfl)⟩
      acyclic := fun k ↦ by
        refine irrefl_transGen_split' cs.V₁
          (r₁ := schnyderStep W₁.parent k)
          (r₂ := fun a b ↦ W₂.parent k ⟨a.1, hv2_mem2 a.2⟩ = some ⟨b.1, hv2_mem2 b.2⟩)
          (fun a b ha hab ↦ by
            rw [schnyderStep_iff] at hab
            rw [hP_V₁ k ha, Option.map_eq_some_iff] at hab
            obtain ⟨q, _, rfl⟩ := hab
            exact q.2)
          (fun a b ha hb hab ↦ by
            rw [schnyderStep_iff] at hab ⊢
            rw [hP_V₁ k ha, Option.map_eq_some_iff] at hab
            obtain ⟨q, hq, hqb⟩ := hab
            rwa [show (⟨b, hb⟩ : cs.V₁) = q from Subtype.ext hqb.symm])
          (fun a b ha hb hab ↦ by
            rw [schnyderStep_iff] at hab
            rw [hP_V₂ k ha, Option.map_eq_some_iff] at hab
            obtain ⟨q, hq, hqb⟩ := hab
            rwa [show (⟨b, hv2_mem2 hb⟩ : cs.V₂) = q from Subtype.ext hqb.symm])
          (W₁.acyclic k) ?_
        refine ⟨fun x hx ↦ ?_⟩
        let f : {v : V // v ∉ cs.V₁} → cs.V₂ := fun v ↦ ⟨v.1, hv2_mem2 v.2⟩
        have hmap : ∀ {a b}, Relation.TransGen
            (fun u v : {v : V // v ∉ cs.V₁} ↦ W₂.parent k (f u) = some (f v)) a b →
            Relation.TransGen (schnyderStep W₂.parent k) (f a) (f b) := fun ht ↦ by
          induction ht with
          | single h => exact .single h
          | tail _ hbc ih => exact .tail ih hbc
        exact (W₂.acyclic k).irrefl (f x) (hmap hx)
      local_rot_inner := fun v hnout p₀ p₁ p₂ hp₀ hp₁ hp₂ ↦ by
        have hv_ne_ef : v ≠ e.fst := fun h ↦
          hnout (h ▸ ⟨b_u, hd_bu, hu⟩)
        have hv_ne_es : v ≠ e.snd := fun h ↦
          hnout (h ▸ ⟨b_w, hd_bu.trans hface, hw⟩)
        by_cases hv : v ∈ cs.V₁
        · have hnout₁ : ¬ onOuter cs.M₁ e₁ ⟨v, hv⟩ := by
            have hc := chordSplit_onOuter_iff₁ hface hu hw cs ⟨v, hv⟩
            dsimp only at hc; rw [hc]
            exact fun h ↦ hnout ((onOuter_congr_sameFace hd_bu.symm v).mp h)
          have hp₀_v := hp₀; have hp₁_v := hp₁; have hp₂_v := hp₂
          rw [hP_V₁ 0 hv] at hp₀_v; rw [hP_V₁ 1 hv] at hp₁_v; rw [hP_V₁ 2 hv] at hp₂_v
          obtain ⟨p₀', hp₀', hp₀_eq⟩ := Option.map_eq_some_iff.mp hp₀_v
          obtain ⟨p₁', hp₁', hp₁_eq⟩ := Option.map_eq_some_iff.mp hp₁_v
          obtain ⟨p₂', hp₂', hp₂_eq⟩ := Option.map_eq_some_iff.mp hp₂_v
          have hlift : ∀ {q : cs.V₁} {a : V} (hq : q.1 = a) (ha : G.Adj v a)
              (hq' : (G.induce cs.V₁).Adj ⟨v, hv⟩ q),
              (⟨(v, a), ha⟩ : G.Dart) = dartIncl G cs.V₁ ⟨(⟨v, hv⟩, q), hq'⟩ :=
            fun hq _ _ ↦ SimpleGraph.Dart.ext _ _ (Prod.ext rfl hq.symm)
          have hin₁ : ∀ {k : Fin 3} {u : V} (hu_p : P k u = some v),
              ∃ (hu1 : u ∈ cs.V₁) (hq : W₁.parent k ⟨u, hu1⟩ = some ⟨v, hv⟩),
                (⟨(v, u), (hadj_P k u v hu_p).symm⟩ : G.Dart) = dartIncl G cs.V₁
                  ⟨(⟨v, hv⟩, ⟨u, hu1⟩), (W₁.adj_parent k ⟨u, hu1⟩ ⟨v, hv⟩ hq).symm⟩ := by
            intro k u hu_p
            by_cases hu1 : u ∈ cs.V₁
            · rw [hP_V₁ k hu1] at hu_p
              obtain ⟨q, hq, hq_eq⟩ := Option.map_eq_some_iff.mp hu_p
              obtain rfl : q = ⟨v, hv⟩ := Subtype.ext hq_eq
              exact ⟨hu1, hq, rfl⟩
            · rw [hP_V₂ k hu1] at hu_p
              obtain ⟨q, hq, hq_eq⟩ := Option.map_eq_some_iff.mp hu_p
              have hinter : v ∈ cs.V₁ ∩ cs.V₂ := ⟨hv, hq_eq ▸ q.2⟩
              rw [cs.inter_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hinter
              exact (hinter.elim hv_ne_ef hv_ne_es).elim
          have hnout₁' : ¬ onOuter cs.M₁ d₁ ⟨v, hv⟩ := fun h ↦
            hnout₁ ((onOuter_congr_sameFace hd₁_sf ⟨v, hv⟩).mp h)
          obtain ⟨hc012, hc2, hc0, hc1⟩ :=
            W₁.local_rot_inner ⟨v, hv⟩ hnout₁' p₀' p₁' p₂' hp₀' hp₁' hp₂'
          have hd₀_eq := hlift hp₀_eq (hadj_P 0 v p₀ hp₀) (W₁.adj_parent 0 _ p₀' hp₀')
          have hd₁_eq := hlift hp₁_eq (hadj_P 1 v p₁ hp₁) (W₁.adj_parent 1 _ p₁' hp₁')
          have hd₂_eq := hlift hp₂_eq (hadj_P 2 v p₂ hp₂) (W₁.adj_parent 2 _ p₂' hp₂')
          refine ⟨hd₀_eq ▸ hd₁_eq ▸ hd₂_eq ▸ chordSplit_permCyclicOrder_lift₁ hu cs v hv
              hv_ne_ef hv_ne_es rfl rfl rfl hc012,
            fun u hu_p ↦ ?_, fun u hu_p ↦ ?_, fun u hu_p ↦ ?_⟩
          · obtain ⟨hu1, hq, hdu⟩ := hin₁ hu_p
            rw [hdu, hd₀_eq, hd₁_eq]
            exact chordSplit_permCyclicOrder_lift₁ hu cs v hv hv_ne_ef hv_ne_es rfl rfl rfl
              (hc2 ⟨u, hu1⟩ hq)
          · obtain ⟨hu1, hq, hdu⟩ := hin₁ hu_p
            rw [hdu, hd₁_eq, hd₂_eq]
            exact chordSplit_permCyclicOrder_lift₁ hu cs v hv hv_ne_ef hv_ne_es rfl rfl rfl
              (hc0 ⟨u, hu1⟩ hq)
          · obtain ⟨hu1, hq, hdu⟩ := hin₁ hu_p
            rw [hdu, hd₂_eq, hd₀_eq]
            exact chordSplit_permCyclicOrder_lift₁ hu cs v hv hv_ne_ef hv_ne_es rfl rfl rfl
              (hc1 ⟨u, hu1⟩ hq)
        · have hv2 : v ∈ cs.V₂ := hv2_mem2 hv
          have hnout₂ : ¬ onOuter cs.M₂ e₂ ⟨v, hv2⟩ := by
            have hc := chordSplit_onOuter_iff₂ hface hu hw cs ⟨v, hv2⟩
            dsimp only at hc; rw [hc]
            exact fun h ↦ hnout ((onOuter_congr_sameFace hd_bu.symm v).mp h)
          have hp₀_v := hp₀; have hp₁_v := hp₁; have hp₂_v := hp₂
          rw [hP_V₂ 0 hv] at hp₀_v; rw [hP_V₂ 1 hv] at hp₁_v; rw [hP_V₂ 2 hv] at hp₂_v
          obtain ⟨p₀', hp₀', hp₀_eq⟩ := Option.map_eq_some_iff.mp hp₀_v
          obtain ⟨p₁', hp₁', hp₁_eq⟩ := Option.map_eq_some_iff.mp hp₁_v
          obtain ⟨p₂', hp₂', hp₂_eq⟩ := Option.map_eq_some_iff.mp hp₂_v
          let cs' := chordSplitSwap hface cs
          have hlift : ∀ {q : cs'.V₁} {a : V} (hq : q.1 = a) (ha : G.Adj v a)
              (hq' : (G.induce cs'.V₁).Adj ⟨v, hv2⟩ q),
              (⟨(v, a), ha⟩ : G.Dart) = dartIncl G cs'.V₁ ⟨(⟨v, hv2⟩, q), hq'⟩ :=
            fun hq _ _ ↦ SimpleGraph.Dart.ext _ _ (Prod.ext rfl hq.symm)
          have hin₂ : ∀ {k : Fin 3} {u : V} (hu_p : P k u = some v),
              ∃ (hu2 : u ∈ cs'.V₁) (hq : W₂.parent k ⟨u, hu2⟩ = some ⟨v, hv2⟩),
                (⟨(v, u), (hadj_P k u v hu_p).symm⟩ : G.Dart) = dartIncl G cs'.V₁
                  ⟨(⟨v, hv2⟩, ⟨u, hu2⟩), (W₂.adj_parent k ⟨u, hu2⟩ ⟨v, hv2⟩ hq).symm⟩ := by
            intro k u hu_p
            by_cases hu1 : u ∈ cs.V₁
            · rw [hP_V₁ k hu1] at hu_p
              obtain ⟨q, _, hq_eq⟩ := Option.map_eq_some_iff.mp hu_p
              exact (hv (hq_eq ▸ q.2)).elim
            · have hu2 : u ∈ cs'.V₁ := hv2_mem2 hu1
              rw [hP_V₂ k hu1] at hu_p
              obtain ⟨q, hq, hq_eq⟩ := Option.map_eq_some_iff.mp hu_p
              obtain rfl : q = ⟨v, hv2⟩ := Subtype.ext hq_eq
              exact ⟨hu2, hq, rfl⟩
          obtain ⟨hc012, hc2, hc0, hc1⟩ :=
            W₂.local_rot_inner ⟨v, hv2⟩ hnout₂ p₀' p₁' p₂' hp₀' hp₁' hp₂'
          have hd₀_eq := hlift (q := (p₀' : cs'.V₁)) hp₀_eq
            (hadj_P 0 v p₀ hp₀) (W₂.adj_parent 0 _ p₀' hp₀')
          have hd₁_eq := hlift (q := (p₁' : cs'.V₁)) hp₁_eq
            (hadj_P 1 v p₁ hp₁) (W₂.adj_parent 1 _ p₁' hp₁')
          have hd₂_eq := hlift (q := (p₂' : cs'.V₁)) hp₂_eq
            (hadj_P 2 v p₂ hp₂) (W₂.adj_parent 2 _ p₂' hp₂')
          refine ⟨hd₀_eq ▸ hd₁_eq ▸ hd₂_eq ▸ chordSplit_permCyclicOrder_lift₁ hw cs' v hv2
              hv_ne_es hv_ne_ef rfl rfl rfl hc012,
            fun u hu_p ↦ ?_, fun u hu_p ↦ ?_, fun u hu_p ↦ ?_⟩
          · obtain ⟨hu2, hq, hdu⟩ := hin₂ hu_p
            rw [hdu, hd₀_eq, hd₁_eq]
            exact chordSplit_permCyclicOrder_lift₁ hw cs' v hv2 hv_ne_es hv_ne_ef rfl rfl rfl
              (hc2 ⟨u, hu2⟩ hq)
          · obtain ⟨hu2, hq, hdu⟩ := hin₂ hu_p
            rw [hdu, hd₁_eq, hd₂_eq]
            exact chordSplit_permCyclicOrder_lift₁ hw cs' v hv2 hv_ne_es hv_ne_ef rfl rfl rfl
              (hc0 ⟨u, hu2⟩ hq)
          · obtain ⟨hu2, hq, hdu⟩ := hin₂ hu_p
            rw [hdu, hd₂_eq, hd₀_eq]
            exact chordSplit_permCyclicOrder_lift₁ hw cs' v hv2 hv_ne_es hv_ne_ef rfl rfl rfl
              (hc1 ⟨u, hu2⟩ hq)
      local_rot_outer := fun v d_v hsf hfst hv0 hv1 p₀ p₁ hp₀ hp₁ ↦ by
        have hd_v_bu : M.SameFace d_v b_u := hsf.symm.trans hd_bu
        by_cases hvef : v = e.fst
        · subst hvef
          have hd_v_eq : d_v = b_u := M.eq_of_sameFace_of_fst_eq h2 hd_v_bu (hfst.trans hu.symm)
          have hn2_bu : ¬ M.SameFace b_u e.symm := fun h ↦ hn2 (hd_bu.trans h)
          obtain ⟨d_bu, _, _, hd_bu_eq, hd_bu_sf, _, _⟩ :=
            chordSplit_rot_join₁ hu hn2_bu cs
          have hd_bu_sf1 : cs.M₁.SameFace d₁ d_bu := hd₁_sf.trans hd_bu_sf
          have hv1_ne0 : ef₁ ≠ d₁.fst := fun h ↦
            hv0 ((congrArg Subtype.val h).trans (congrArg Subtype.val hd₁_fst_eq))
          have hv1_ne1 : ef₁ ≠ d₁.snd := fun h ↦
            hv1 ((congrArg Subtype.val h).trans (congrArg Subtype.val hd₁_snd_eq))
          have hd_bu_fst : d_bu.fst = ef₁ := Subtype.ext (by
            change (dartIncl G cs.V₁ d_bu).fst = e.fst; rw [hd_bu_eq, hu])
          have hp₀_v := hp₀; have hp₁_v := hp₁
          rw [hP_V₁ 0 cs.e_fst_mem₁] at hp₀_v; rw [hP_V₁ 1 cs.e_fst_mem₁] at hp₁_v
          obtain ⟨p₀', hp₀', hp₀_eq⟩ := Option.map_eq_some_iff.mp hp₀_v
          obtain ⟨p₁', hp₁', hp₁_eq⟩ := Option.map_eq_some_iff.mp hp₁_v
          let d₀' : (G.induce cs.V₁).Dart := ⟨(ef₁, p₀'), W₁.adj_parent 0 ef₁ p₀' hp₀'⟩
          let d₁' : (G.induce cs.V₁).Dart := ⟨(ef₁, p₁'), W₁.adj_parent 1 ef₁ p₁' hp₁'⟩
          have hd₀_eq : (⟨(e.fst, p₀), hadj_P 0 e.fst p₀ hp₀⟩ : G.Dart) = dartIncl G cs.V₁ d₀' :=
            SimpleGraph.Dart.ext _ _ (Prod.ext rfl hp₀_eq.symm)
          have hd₁_eq : (⟨(e.fst, p₁), hadj_P 1 e.fst p₁ hp₁⟩ : G.Dart) = dartIncl G cs.V₁ d₁' :=
            SimpleGraph.Dart.ext _ _ (Prod.ext rfl hp₁_eq.symm)
          obtain ⟨hlot_01, hlot_2, hlot_0, hlot_1⟩ :=
            W₁.local_rot_outer ef₁ d_bu hd_bu_sf1 hd_bu_fst hv1_ne0 hv1_ne1 p₀' p₁' hp₀' hp₁'
          have hin₁_lift : ∀ {k : Fin 3} {u : V} (hu1 : u ∈ cs.V₁) (hu_p : P k u = some e.fst),
              ∃ hq : W₁.parent k ⟨u, hu1⟩ = some ef₁,
                (⟨(e.fst, u), (hadj_P k u e.fst hu_p).symm⟩ : G.Dart) = dartIncl G cs.V₁
                  ⟨(ef₁, ⟨u, hu1⟩), (W₁.adj_parent k ⟨u, hu1⟩ ef₁ hq).symm⟩ := by
            intro k u hu1 hu_p
            rw [hP_V₁ k hu1] at hu_p
            obtain ⟨q, hq, hq_eq⟩ := Option.map_eq_some_iff.mp hu_p
            obtain rfl : q = ef₁ := Subtype.ext hq_eq
            exact ⟨hq, rfl⟩
          have hin₂_lift : ∀ {k : Fin 3} {u : V} (hu1 : u ∉ cs.V₁) (hu_p : P k u = some e.fst),
              k = 0 ∧ ∃ hq : W₂.parent k ⟨u, hv2_mem2 hu1⟩ = some ef₂,
                (⟨(e.fst, u), (hadj_P k u e.fst hu_p).symm⟩ : G.Dart) = dartIncl G cs.V₂
                  ⟨(ef₂, ⟨u, hv2_mem2 hu1⟩),
                    (W₂.adj_parent k ⟨u, hv2_mem2 hu1⟩ ef₂ hq).symm⟩ := by
            intro k u hu1 hu_p
            rw [hP_V₂ k hu1] at hu_p
            obtain ⟨q, hq, hq_eq⟩ := Option.map_eq_some_iff.mp hu_p
            obtain rfl : q = ef₂ := Subtype.ext hq_eq
            exact ⟨W₂.parent_target_fst k ⟨u, hv2_mem2 hu1⟩ hq, hq, rfl⟩
          rw [hd_v_eq]
          refine ⟨hd₀_eq ▸ hd₁_eq ▸
              chordSplit_permIntervalLt_join₁_left hu hn2_bu cs hd_bu_eq hlot_01,
            fun u hu_p ↦ ?_, fun u hu_p ↦ ?_, fun u hu_p ↦ ?_⟩
          · by_cases hu1 : u ∈ cs.V₁
            · obtain ⟨hq, hdu⟩ := hin₁_lift hu1 hu_p
              have h2u := hlot_2 ⟨u, hu1⟩ hq
              rw [hdu]
              exact ⟨hd₀_eq ▸ chordSplit_permIntervalLt_join₁_left hu hn2_bu cs hd_bu_eq h2u.1,
                hd₁_eq ▸ chordSplit_permIntervalLt_join₁_left hu hn2_bu cs hd_bu_eq h2u.2⟩
            · obtain ⟨hk0, _⟩ := hin₂_lift hu1 hu_p
              exact absurd hk0 (by decide)
          · by_cases hu1 : u ∈ cs.V₁
            · obtain ⟨hq, hdu⟩ := hin₁_lift hu1 hu_p
              rw [hdu, hd₁_eq]
              exact chordSplit_permIntervalLt_join₁_left hu hn2_bu cs hd_bu_eq
                (hlot_0 ⟨u, hu1⟩ hq)
            · obtain ⟨_, hq, hdu⟩ := hin₂_lift hu1 hu_p
              rw [hdu, hd₁_eq]
              refine chordSplit_permIntervalLt_join₁_cross
                hu hn2_bu cs rfl rfl (Or.inr fun heq ↦ ?_)
              exact hu1 (by
                rw [show u = e.snd from congrArg (fun d ↦ d.snd.1) heq]; exact cs.e_snd_mem₁)
          · by_cases hu1 : u ∈ cs.V₁
            · obtain ⟨hq, hdu⟩ := hin₁_lift hu1 hu_p
              rw [hdu, hd₀_eq]
              exact chordSplit_permIntervalLt_join₁_left hu hn2_bu cs hd_bu_eq
                (hlot_1 ⟨u, hu1⟩ hq)
            · obtain ⟨hk0, _⟩ := hin₂_lift hu1 hu_p
              exact absurd hk0 (by decide)
        · by_cases hves : v = e.snd
          · subst hves
            let cs' := chordSplitSwap hface cs
            have hd_v_bw : M.SameFace d_v b_w := hd_v_bu.trans hface
            have hd_v_eq : d_v = b_w := M.eq_of_sameFace_of_fst_eq h2 hd_v_bw (hfst.trans hw.symm)
            have hn1_bw : ¬ M.SameFace b_w e := fun h ↦ hn1 ((hd_bu.trans hface).trans h)
            have hv1_ne0 : es₁ ≠ d₁.fst := fun h ↦
              hv0 ((congrArg Subtype.val h).trans (congrArg Subtype.val hd₁_fst_eq))
            have hv1_ne1 : es₁ ≠ d₁.snd := fun h ↦
              hv1 ((congrArg Subtype.val h).trans (congrArg Subtype.val hd₁_snd_eq))
            have hp₀_v := hp₀; have hp₁_v := hp₁
            rw [hP_V₁ 1 cs.e_snd_mem₁] at hp₁_v; rw [hP_V₁ 0 cs.e_snd_mem₁] at hp₀_v
            obtain ⟨p₀', hp₀', hp₀_eq⟩ := Option.map_eq_some_iff.mp hp₀_v
            obtain ⟨p₁', hp₁', hp₁_eq⟩ := Option.map_eq_some_iff.mp hp₁_v
            let d₀' : (G.induce cs'.V₂).Dart := ⟨(es₁, p₀'), W₁.adj_parent 0 es₁ p₀' hp₀'⟩
            let d₁' : (G.induce cs'.V₂).Dart := ⟨(es₁, p₁'), W₁.adj_parent 1 es₁ p₁' hp₁'⟩
            have hd₀_eq : (⟨(e.snd, p₀), hadj_P 0 e.snd p₀ hp₀⟩ : G.Dart) = dartIncl G cs'.V₂ d₀' :=
              SimpleGraph.Dart.ext _ _ (Prod.ext rfl hp₀_eq.symm)
            have hd₁_eq : (⟨(e.snd, p₁), hadj_P 1 e.snd p₁ hp₁⟩ : G.Dart) = dartIncl G cs'.V₂ d₁' :=
              SimpleGraph.Dart.ext _ _ (Prod.ext rfl hp₁_eq.symm)
            obtain ⟨hlot_01, hlot_2, hlot_0, hlot_1⟩ :=
              W₁.local_rot_outer es₁ e₁ hd₁_sf rfl hv1_ne0 hv1_ne1 p₀' p₁' hp₀' hp₁'
            have hin₁_lift : ∀ {k : Fin 3} {u : V} (hu1 : u ∈ cs.V₁) (hu_p : P k u = some e.snd),
                ∃ hq : W₁.parent k ⟨u, hu1⟩ = some es₁,
                  (⟨(e.snd, u), (hadj_P k u e.snd hu_p).symm⟩ : G.Dart) = dartIncl G cs'.V₂
                    ⟨(es₁, ⟨u, hu1⟩), (W₁.adj_parent k ⟨u, hu1⟩ es₁ hq).symm⟩ := by
              intro k u hu1 hu_p
              rw [hP_V₁ k hu1] at hu_p
              obtain ⟨q, hq, hq_eq⟩ := Option.map_eq_some_iff.mp hu_p
              obtain rfl : q = es₁ := Subtype.ext hq_eq
              exact ⟨hq, rfl⟩
            have hin₂_lift : ∀ {k : Fin 3} {u : V} (hu1 : u ∉ cs.V₁) (hu_p : P k u = some e.snd),
                k = 1 ∧ ∃ hq : W₂.parent k ⟨u, hv2_mem2 hu1⟩ = some es₂,
                  (⟨(e.snd, u), (hadj_P k u e.snd hu_p).symm⟩ : G.Dart) = dartIncl G cs'.V₁
                    ⟨(es₂, ⟨u, hv2_mem2 hu1⟩),
                      (W₂.adj_parent k ⟨u, hv2_mem2 hu1⟩ es₂ hq).symm⟩ := by
              intro k u hu1 hu_p
              rw [hP_V₂ k hu1] at hu_p
              obtain ⟨q, hq, hq_eq⟩ := Option.map_eq_some_iff.mp hu_p
              obtain rfl : q = es₂ := Subtype.ext hq_eq
              exact ⟨W₂.parent_target_snd k ⟨u, hv2_mem2 hu1⟩ hq, hq, rfl⟩
            rw [hd_v_eq]
            refine ⟨hd₀_eq ▸ hd₁_eq ▸
                chordSplit_permIntervalLt_join₁_right hw hn1_bw cs' hlot_01,
              fun u hu_p ↦ ?_, fun u hu_p ↦ ?_, fun u hu_p ↦ ?_⟩
            · by_cases hu1 : u ∈ cs.V₁
              · obtain ⟨hq, hdu⟩ := hin₁_lift hu1 hu_p
                have h2u := hlot_2 ⟨u, hu1⟩ hq
                rw [hdu]
                exact ⟨hd₀_eq ▸ chordSplit_permIntervalLt_join₁_right hw hn1_bw cs' h2u.1,
                  hd₁_eq ▸ chordSplit_permIntervalLt_join₁_right hw hn1_bw cs' h2u.2⟩
              · obtain ⟨hk1, _⟩ := hin₂_lift hu1 hu_p
                exact absurd hk1 (by decide)
            · by_cases hu1 : u ∈ cs.V₁
              · obtain ⟨hq, hdu⟩ := hin₁_lift hu1 hu_p
                rw [hdu, hd₁_eq]
                exact chordSplit_permIntervalLt_join₁_right hw hn1_bw cs' (hlot_0 ⟨u, hu1⟩ hq)
              · obtain ⟨hk1, _⟩ := hin₂_lift hu1 hu_p
                exact absurd hk1 (by decide)
            · by_cases hu1 : u ∈ cs.V₁
              · obtain ⟨hq, hdu⟩ := hin₁_lift hu1 hu_p
                rw [hdu, hd₀_eq]
                exact chordSplit_permIntervalLt_join₁_right hw hn1_bw cs' (hlot_1 ⟨u, hu1⟩ hq)
              · obtain ⟨_, hq, hdu⟩ := hin₂_lift hu1 hu_p
                rw [hdu, hd₀_eq]
                refine chordSplit_permIntervalLt_join₁_cross
                  hw hn1_bw cs' rfl rfl (Or.inl fun heq ↦ ?_)
                exact hu1 (by
                  rw [show u = e.fst from congrArg (fun d ↦ d.snd.1) heq]; exact cs.e_fst_mem₁)
          · by_cases hv1_mem : v ∈ cs.V₁
            · have hv_ne0' : (⟨v, hv1_mem⟩ : cs.V₁) ≠ d₁.fst := fun h ↦
                hv0 ((congrArg Subtype.val h).trans (congrArg Subtype.val hd₁_fst_eq))
              have hv_ne1' : (⟨v, hv1_mem⟩ : cs.V₁) ≠ d₁.snd := fun h ↦
                hv1 ((congrArg Subtype.val h).trans (congrArg Subtype.val hd₁_snd_eq))
              obtain ⟨d_v', hd_v'_eq, hd_v'_sf⟩ :
                  ∃ d_v' : (G.induce cs.V₁).Dart, dartIncl G cs.V₁ d_v' = d_v ∧
                    cs.M₁.SameFace d₁ d_v' := by
                rcases cs.outer_mem_or d_v hd_v_bu with ⟨d', hd'_eq, hd'_sf⟩ | ⟨d', hd'_eq, hd'_sf⟩
                · exact ⟨d', hd'_eq, hd₁_sf.trans hd'_sf.symm⟩
                · exfalso
                  have hf_mem : v ∈ cs.V₁ ∩ cs.V₂ := ⟨hv1_mem, hfst ▸ hd'_eq ▸ d'.fst.2⟩
                  rw [cs.inter_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hf_mem
                  exact hf_mem.elim hvef hves
              have hdv'_fst : d_v'.fst = ⟨v, hv1_mem⟩ :=
                Subtype.ext (by change (dartIncl G cs.V₁ d_v').fst = v; rw [hd_v'_eq, hfst])
              have hp₀_v := hp₀; have hp₁_v := hp₁
              rw [hP_V₁ 0 hv1_mem] at hp₀_v; rw [hP_V₁ 1 hv1_mem] at hp₁_v
              obtain ⟨p₀', hp₀', hp₀_eq⟩ := Option.map_eq_some_iff.mp hp₀_v
              obtain ⟨p₁', hp₁', hp₁_eq⟩ := Option.map_eq_some_iff.mp hp₁_v
              let d₀' : (G.induce cs.V₁).Dart := ⟨(⟨v, hv1_mem⟩, p₀'), W₁.adj_parent 0 _ p₀' hp₀'⟩
              let d₁' : (G.induce cs.V₁).Dart := ⟨(⟨v, hv1_mem⟩, p₁'), W₁.adj_parent 1 _ p₁' hp₁'⟩
              have hd₀_eq : (⟨(v, p₀), hadj_P 0 v p₀ hp₀⟩ : G.Dart) = dartIncl G cs.V₁ d₀' :=
                SimpleGraph.Dart.ext _ _ (Prod.ext rfl hp₀_eq.symm)
              have hd₁_eq : (⟨(v, p₁), hadj_P 1 v p₁ hp₁⟩ : G.Dart) = dartIncl G cs.V₁ d₁' :=
                SimpleGraph.Dart.ext _ _ (Prod.ext rfl hp₁_eq.symm)
              obtain ⟨hlot_01, hlot_2, hlot_0, hlot_1⟩ := W₁.local_rot_outer ⟨v, hv1_mem⟩
                d_v' hd_v'_sf hdv'_fst hv_ne0' hv_ne1' p₀' p₁' hp₀' hp₁'
              have hin₁ : ∀ {k : Fin 3} {u : V} (hu_p : P k u = some v),
                  ∃ (hu1 : u ∈ cs.V₁) (hq : W₁.parent k ⟨u, hu1⟩ = some ⟨v, hv1_mem⟩),
                    (⟨(v, u), (hadj_P k u v hu_p).symm⟩ : G.Dart) = dartIncl G cs.V₁
                      ⟨(⟨v, hv1_mem⟩, ⟨u, hu1⟩),
                        (W₁.adj_parent k ⟨u, hu1⟩ ⟨v, hv1_mem⟩ hq).symm⟩ := by
                intro k u hu_p
                by_cases hu1 : u ∈ cs.V₁
                · rw [hP_V₁ k hu1] at hu_p
                  obtain ⟨q, hq, hq_eq⟩ := Option.map_eq_some_iff.mp hu_p
                  obtain rfl : q = ⟨v, hv1_mem⟩ := Subtype.ext hq_eq
                  exact ⟨hu1, hq, rfl⟩
                · rw [hP_V₂ k hu1] at hu_p
                  obtain ⟨q, _, hq_eq⟩ := Option.map_eq_some_iff.mp hu_p
                  have hinter : v ∈ cs.V₁ ∩ cs.V₂ := ⟨hv1_mem, hq_eq ▸ q.2⟩
                  rw [cs.inter_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hinter
                  exact (hinter.elim hvef hves).elim
              refine ⟨hd_v'_eq ▸ hd₀_eq ▸ hd₁_eq ▸
                  chordSplit_permIntervalLt_lift₁ hu cs v hv1_mem hvef hves d_v' hdv'_fst hlot_01,
                fun u hu_p ↦ ?_, fun u hu_p ↦ ?_, fun u hu_p ↦ ?_⟩
              · obtain ⟨hu1, hq, hdu⟩ := hin₁ hu_p
                have h2u := hlot_2 ⟨u, hu1⟩ hq
                rw [hdu, ← hd_v'_eq]
                exact ⟨hd₀_eq ▸ chordSplit_permIntervalLt_lift₁ hu cs
                    v hv1_mem hvef hves d_v' hdv'_fst h2u.1,
                  hd₁_eq ▸ chordSplit_permIntervalLt_lift₁ hu cs
                    v hv1_mem hvef hves d_v' hdv'_fst h2u.2⟩
              · obtain ⟨hu1, hq, hdu⟩ := hin₁ hu_p
                rw [hdu, ← hd_v'_eq, hd₁_eq]
                exact chordSplit_permIntervalLt_lift₁ hu cs
                  v hv1_mem hvef hves d_v' hdv'_fst (hlot_0 ⟨u, hu1⟩ hq)
              · obtain ⟨hu1, hq, hdu⟩ := hin₁ hu_p
                rw [hdu, ← hd_v'_eq, hd₀_eq]
                exact chordSplit_permIntervalLt_lift₁ hu cs
                  v hv1_mem hvef hves d_v' hdv'_fst (hlot_1 ⟨u, hu1⟩ hq)
            · have hv2 : v ∈ cs.V₂ := hv2_mem2 hv1_mem
              let cs' := chordSplitSwap hface cs
              obtain ⟨d_v', hd_v'_eq, hd_v'_sf⟩ :
                  ∃ d_v' : (G.induce cs'.V₁).Dart, dartIncl G cs'.V₁ d_v' = d_v ∧
                    cs'.M₁.SameFace e₂ d_v' := by
                rcases cs.outer_mem_or d_v hd_v_bu with ⟨d', hd'_eq, _⟩ | ⟨d', hd'_eq, hd'_sf⟩
                · exact (hv1_mem (hfst ▸ hd'_eq ▸ d'.fst.2)).elim
                · exact ⟨d', hd'_eq, hd'_sf.symm⟩
              have hdv'_fst : d_v'.fst = ⟨v, hv2⟩ :=
                Subtype.ext (by change (dartIncl G cs'.V₁ d_v').fst = v; rw [hd_v'_eq, hfst])
              have hp₀_v := hp₀; have hp₁_v := hp₁
              rw [hP_V₂ 0 hv1_mem] at hp₀_v; rw [hP_V₂ 1 hv1_mem] at hp₁_v
              obtain ⟨p₀', hp₀', hp₀_eq⟩ := Option.map_eq_some_iff.mp hp₀_v
              obtain ⟨p₁', hp₁', hp₁_eq⟩ := Option.map_eq_some_iff.mp hp₁_v
              let d₀' : (G.induce cs'.V₁).Dart := ⟨(⟨v, hv2⟩, p₀'), W₂.adj_parent 0 _ p₀' hp₀'⟩
              let d₁' : (G.induce cs'.V₁).Dart := ⟨(⟨v, hv2⟩, p₁'), W₂.adj_parent 1 _ p₁' hp₁'⟩
              have hd₀_eq : (⟨(v, p₀), hadj_P 0 v p₀ hp₀⟩ : G.Dart) = dartIncl G cs'.V₁ d₀' :=
                SimpleGraph.Dart.ext _ _ (Prod.ext rfl hp₀_eq.symm)
              have hd₁_eq : (⟨(v, p₁), hadj_P 1 v p₁ hp₁⟩ : G.Dart) = dartIncl G cs'.V₁ d₁' :=
                SimpleGraph.Dart.ext _ _ (Prod.ext rfl hp₁_eq.symm)
              obtain ⟨hlot_01, hlot_2, hlot_0, hlot_1⟩ :=
                W₂.local_rot_outer ⟨v, hv2⟩ d_v' hd_v'_sf hdv'_fst
                  (fun h ↦ hvef (congrArg Subtype.val h))
                  (fun h ↦ hves (congrArg Subtype.val h)) p₀' p₁' hp₀' hp₁'
              have hin₂ : ∀ {k : Fin 3} {u : V} (hu_p : P k u = some v),
                  ∃ (hu2 : u ∈ cs'.V₁) (hq : W₂.parent k ⟨u, hu2⟩ = some ⟨v, hv2⟩),
                    (⟨(v, u), (hadj_P k u v hu_p).symm⟩ : G.Dart) = dartIncl G cs'.V₁
                      ⟨(⟨v, hv2⟩, ⟨u, hu2⟩), (W₂.adj_parent k ⟨u, hu2⟩ ⟨v, hv2⟩ hq).symm⟩ := by
                intro k u hu_p
                by_cases hu1 : u ∈ cs.V₁
                · rw [hP_V₁ k hu1] at hu_p
                  obtain ⟨q, _, hq_eq⟩ := Option.map_eq_some_iff.mp hu_p
                  exact (hv1_mem (hq_eq ▸ q.2)).elim
                · have hu2 : u ∈ cs'.V₁ := hv2_mem2 hu1
                  rw [hP_V₂ k hu1] at hu_p
                  obtain ⟨q, hq, hq_eq⟩ := Option.map_eq_some_iff.mp hu_p
                  obtain rfl : q = ⟨v, hv2⟩ := Subtype.ext hq_eq
                  exact ⟨hu2, hq, rfl⟩
              refine ⟨hd_v'_eq ▸ hd₀_eq ▸ hd₁_eq ▸
                  chordSplit_permIntervalLt_lift₁ hw cs' v hv2 hves hvef d_v' hdv'_fst hlot_01,
                fun u hu_p ↦ ?_, fun u hu_p ↦ ?_, fun u hu_p ↦ ?_⟩
              · obtain ⟨hu2, hq, hdu⟩ := hin₂ hu_p
                have h2u := hlot_2 ⟨u, hu2⟩ hq
                rw [hdu, ← hd_v'_eq]
                exact ⟨hd₀_eq ▸ chordSplit_permIntervalLt_lift₁ hw cs'
                    v hv2 hves hvef d_v' hdv'_fst h2u.1,
                  hd₁_eq ▸ chordSplit_permIntervalLt_lift₁ hw cs'
                    v hv2 hves hvef d_v' hdv'_fst h2u.2⟩
              · obtain ⟨hu2, hq, hdu⟩ := hin₂ hu_p
                rw [hdu, ← hd_v'_eq, hd₁_eq]
                exact chordSplit_permIntervalLt_lift₁ hw cs'
                  v hv2 hves hvef d_v' hdv'_fst (hlot_0 ⟨u, hu2⟩ hq)
              · obtain ⟨hu2, hq, hdu⟩ := hin₂ hu_p
                rw [hdu, ← hd_v'_eq, hd₀_eq]
                exact chordSplit_permIntervalLt_lift₁ hw cs'
                  v hv2 hves hvef d_v' hdv'_fst (hlot_1 ⟨u, hu2⟩ hq) }
  -- Realizer gluing via linearOrderInsertCut
  let R₂_sub : Fin 3 → ({x : V // x ∉ cs.V₁}) → ({x : V // x ∉ cs.V₁}) → Prop :=
    fun k x y ↦ R₂ k ⟨x.1, hv2_mem2 x.2⟩ ⟨y.1, hv2_mem2 y.2⟩
  let C : Fin 3 → cs.V₁ → Prop := fun k z ↦
    match k with
    | 0 => R₁ 0 z ef₁ ∧ z ≠ ef₁
    | 1 => R₁ 1 z es₁ ∧ z ≠ es₁
    | 2 => True
  let R : Fin 3 → V → V → Prop := fun k ↦ linearOrderInsertCut cs.V₁ (R₁ k) (R₂_sub k) (C k)
  have hlin₂_sub : ∀ k, IsLinearOrder {x : V // x ∉ cs.V₁} (R₂_sub k) := fun k ↦
    isLinearOrder_comap (hR₂.lin k) (fun x : {x : V // x ∉ cs.V₁} ↦ ⟨x.1, hv2_mem2 x.2⟩)
      (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : cs.V₂ → V) h))
  have hC_dc : ∀ k (x y : cs.V₁), R₁ k x y → C k y → C k x := fun k x y hxy hy ↦ by
    fin_cases k
    · refine ⟨(hR₁.lin 0).trans _ _ _ hxy hy.1, fun hx ↦ ?_⟩
      rw [hx] at hxy
      exact hy.2 ((hR₁.lin 0).antisymm _ _ hy.1 hxy)
    · refine ⟨(hR₁.lin 1).trans _ _ _ hxy hy.1, fun hx ↦ ?_⟩
      rw [hx] at hxy
      exact hy.2 ((hR₁.lin 1).antisymm _ _ hy.1 hxy)
    · trivial
  have hlin : ∀ k, IsLinearOrder V (R k) := fun k ↦
    isLinearOrder_linearOrderInsertCut cs.V₁ (hR₁.lin k) (hlin₂_sub k) (hC_dc k)
  have he₁_mono := hR₁.outer_mono e₁ hd₁_sf he₁_ne_d₁
  have hes_lt_ef0 : R₁ 0 es₁ ef₁ ∧ ¬ R₁ 0 ef₁ es₁ :=
    ⟨he₁_mono.1, fun h ↦ hef1 ((hR₁.lin 0).antisymm _ _ h he₁_mono.1)⟩
  have hef_lt_es1 : R₁ 1 ef₁ es₁ ∧ ¬ R₁ 1 es₁ ef₁ :=
    ⟨he₁_mono.2, fun h ↦ hef1 ((hR₁.lin 1).antisymm _ _ he₁_mono.2 h)⟩
  -- Restriction of R 0 and R 1 to V₂ equals R₂ 0 and R₂ 1
  have hR0_V₂ : ∀ x y : cs.V₂, R 0 x.1 y.1 ↔ R₂ 0 x y := fun x y ↦ by
    by_cases hx : x.1 ∈ cs.V₁ <;> by_cases hy : y.1 ∈ cs.V₁
    · have hxu : x = ef₂ ∨ x = es₂ := by
        have hm : x.1 ∈ ({e.fst, e.snd} : Set V) := cs.inter_eq ▸ ⟨hx, x.2⟩
        rcases hm with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext h
      have hyu : y = ef₂ ∨ y = es₂ := by
        have hm : y.1 ∈ ({e.fst, e.snd} : Set V) := cs.inter_eq ▸ ⟨hy, y.2⟩
        rcases hm with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext h
      dsimp only [R]; rw [linearOrderInsertCut_mem_mem cs.V₁ hx hy]
      rcases hxu with rfl | rfl <;> rcases hyu with rfl | rfl
      · simp [(hR₁.lin 0).refl, (hR₂.lin 0).refl]
      · constructor
        · intro h; exact (hes_lt_ef0.2 h).elim
        · intro h; exact (hef2 ((hR₂.lin 0).antisymm ef₂ es₂ h (hR₂.max_R0 es₂))).elim
      · constructor
        · intro _; exact hR₂.max_R0 es₂
        · intro _; exact hes_lt_ef0.1
      · simp [(hR₁.lin 0).refl, (hR₂.lin 0).refl]
    · have hxu : x = ef₂ ∨ x = es₂ := by
        have hm : x.1 ∈ ({e.fst, e.snd} : Set V) := cs.inter_eq ▸ ⟨hx, x.2⟩
        rcases hm with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext h
      dsimp only [R]; rw [linearOrderInsertCut_mem_nmem cs.V₁ hx hy]
      rcases hxu with rfl | rfl
      · constructor
        · intro h; exact (h.2 rfl).elim
        · intro h
          have hy_ef : y = ef₂ := (hR₂.lin 0).antisymm _ _ (hR₂.max_R0 y) h
          exact (hy (hy_ef ▸ cs.e_fst_mem₁)).elim
      · constructor
        · intro _; exact hR₂.min_R0 y
        · intro _; exact ⟨hes_lt_ef0.1, hef1.symm⟩
    · have hyu : y = ef₂ ∨ y = es₂ := by
        have hm : y.1 ∈ ({e.fst, e.snd} : Set V) := cs.inter_eq ▸ ⟨hy, y.2⟩
        rcases hm with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext h
      dsimp only [R]; rw [linearOrderInsertCut_nmem_mem cs.V₁ hx hy]
      rcases hyu with rfl | rfl
      · constructor
        · intro _; exact hR₂.max_R0 x
        · intro _; exact fun h ↦ h.2 rfl
      · constructor
        · intro h; exact (h ⟨hes_lt_ef0.1, hef1.symm⟩).elim
        · intro h
          have hx_es : x = es₂ := (hR₂.lin 0).antisymm _ _ h (hR₂.min_R0 x)
          exact (hx (hx_es ▸ cs.e_snd_mem₁)).elim
    · dsimp only [R]; rw [linearOrderInsertCut_nmem_nmem cs.V₁ hx hy]
  have hR1_V₂ : ∀ x y : cs.V₂, R 1 x.1 y.1 ↔ R₂ 1 x y := fun x y ↦ by
    by_cases hx : x.1 ∈ cs.V₁ <;> by_cases hy : y.1 ∈ cs.V₁
    · have hxu : x = ef₂ ∨ x = es₂ := by
        have hm : x.1 ∈ ({e.fst, e.snd} : Set V) := cs.inter_eq ▸ ⟨hx, x.2⟩
        rcases hm with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext h
      have hyu : y = ef₂ ∨ y = es₂ := by
        have hm : y.1 ∈ ({e.fst, e.snd} : Set V) := cs.inter_eq ▸ ⟨hy, y.2⟩
        rcases hm with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext h
      dsimp only [R]; rw [linearOrderInsertCut_mem_mem cs.V₁ hx hy]
      rcases hxu with rfl | rfl <;> rcases hyu with rfl | rfl
      · simp [(hR₁.lin 1).refl, (hR₂.lin 1).refl]
      · constructor
        · intro _; exact hR₂.max_R1 ef₂
        · intro _; exact hef_lt_es1.1
      · constructor
        · intro h; exact (hef_lt_es1.2 h).elim
        · intro h; exact (hef2 ((hR₂.lin 1).antisymm es₂ ef₂ h (hR₂.max_R1 ef₂)).symm).elim
      · simp [(hR₁.lin 1).refl, (hR₂.lin 1).refl]
    · have hxu : x = ef₂ ∨ x = es₂ := by
        have hm : x.1 ∈ ({e.fst, e.snd} : Set V) := cs.inter_eq ▸ ⟨hx, x.2⟩
        rcases hm with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext h
      dsimp only [R]; rw [linearOrderInsertCut_mem_nmem cs.V₁ hx hy]
      rcases hxu with rfl | rfl
      · constructor
        · intro _; exact hR₂.min_R1 y
        · intro _; exact ⟨hef_lt_es1.1, hef1⟩
      · constructor
        · intro h; exact (h.2 rfl).elim
        · intro h
          have hy_es : y = es₂ := (hR₂.lin 1).antisymm _ _ (hR₂.max_R1 y) h
          exact (hy (hy_es ▸ cs.e_snd_mem₁)).elim
    · have hyu : y = ef₂ ∨ y = es₂ := by
        have hm : y.1 ∈ ({e.fst, e.snd} : Set V) := cs.inter_eq ▸ ⟨hy, y.2⟩
        rcases hm with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext h
      dsimp only [R]; rw [linearOrderInsertCut_nmem_mem cs.V₁ hx hy]
      rcases hyu with rfl | rfl
      · constructor
        · intro h; exact (h ⟨hef_lt_es1.1, hef1⟩).elim
        · intro h
          have hx_ef : x = ef₂ := (hR₂.lin 1).antisymm _ _ h (hR₂.min_R1 x)
          exact (hx (hx_ef ▸ cs.e_fst_mem₁)).elim
      · constructor
        · intro _; exact hR₂.max_R1 x
        · intro _; exact fun h ↦ h.2 rfl
    · dsimp only [R]; rw [linearOrderInsertCut_nmem_nmem cs.V₁ hx hy]
  refine ⟨⟨hW⟩, R,
    { lin := hlin
      vv := fun u v huv ↦ by
        by_cases hu : u ∈ cs.V₁ <;> by_cases hv : v ∈ cs.V₁
        · obtain ⟨k, hk1, hk2⟩ := hR₁.vv ⟨u, hu⟩ ⟨v, hv⟩
            (fun h ↦ huv (congrArg Subtype.val h))
          exact ⟨k, (linearOrderInsertCut_strict_mem_mem cs.V₁ hv hu).mpr ⟨hk1, hk2⟩⟩
        · by_cases huef : (⟨u, hu⟩ : cs.V₁) = ef₁
          · refine ⟨0, (linearOrderInsertCut_strict_nmem_mem cs.V₁ hv hu).mpr ?_⟩
            rw [huef]; exact fun h ↦ h.2 rfl
          · by_cases hues : (⟨u, hu⟩ : cs.V₁) = es₁
            · refine ⟨1, (linearOrderInsertCut_strict_nmem_mem cs.V₁ hv hu).mpr ?_⟩
              rw [hues]; exact fun h ↦ h.2 rfl
            · rcases hR₁.outer_cov e₁ hd₁_sf he₁_ne_d₁ ⟨u, hu⟩ hues huef with h0 | h1
              · refine ⟨0, (linearOrderInsertCut_strict_nmem_mem cs.V₁ hv hu).mpr ?_⟩
                exact fun h ↦ h0.2 h.1
              · refine ⟨1, (linearOrderInsertCut_strict_nmem_mem cs.V₁ hv hu).mpr ?_⟩
                exact fun h ↦ h1.2 h.1
        · exact ⟨2, (linearOrderInsertCut_strict_mem_nmem cs.V₁ hv hu).mpr trivial⟩
        · obtain ⟨k, hk1, hk2⟩ := hR₂.vv ⟨u, hv2_mem2 hu⟩ ⟨v, hv2_mem2 hv⟩
            (fun h ↦ huv (congrArg Subtype.val h))
          exact ⟨k, (linearOrderInsertCut_strict_nmem_nmem cs.V₁ hv hu).mpr ⟨hk1, hk2⟩⟩
      ev := fun u w v hadj hvu hvw ↦ by
        rcases cs.adj_subset hadj with ⟨hu1, hw1⟩ | ⟨hu2, hw2⟩
        · by_cases hv : v ∈ cs.V₁
          · obtain ⟨k, h1, h2, h3, h4⟩ := hR₁.ev ⟨u, hu1⟩ ⟨w, hw1⟩ ⟨v, hv⟩ hadj
              (fun h ↦ hvu (congrArg Subtype.val h)) (fun h ↦ hvw (congrArg Subtype.val h))
            exact ⟨k, (linearOrderInsertCut_strict_mem_mem cs.V₁ hu1 hv).mpr ⟨h1, h2⟩ |>.1,
              (linearOrderInsertCut_strict_mem_mem cs.V₁ hu1 hv).mpr ⟨h1, h2⟩ |>.2,
              (linearOrderInsertCut_strict_mem_mem cs.V₁ hw1 hv).mpr ⟨h3, h4⟩ |>.1,
              (linearOrderInsertCut_strict_mem_mem cs.V₁ hw1 hv).mpr ⟨h3, h4⟩ |>.2⟩
          · exact ⟨2, (linearOrderInsertCut_strict_mem_nmem cs.V₁ hu1 hv).mpr trivial |>.1,
              (linearOrderInsertCut_strict_mem_nmem cs.V₁ hu1 hv).mpr trivial |>.2,
              (linearOrderInsertCut_strict_mem_nmem cs.V₁ hw1 hv).mpr trivial |>.1,
              (linearOrderInsertCut_strict_mem_nmem cs.V₁ hw1 hv).mpr trivial |>.2⟩
        · by_cases hv : v ∈ cs.V₁
          · have hlt_v0 : ∀ (x : V) (_hx2 : x ∈ cs.V₂), x ≠ v →
                (R₁ 0 ef₁ ⟨v, hv⟩ ∧ ¬ R₁ 0 ⟨v, hv⟩ ef₁) ∨ (⟨v, hv⟩ : cs.V₁) = ef₁ →
                R 0 x v ∧ ¬ R 0 v x := fun x hx2 hxv hcond ↦ by
              by_cases hx1 : x ∈ cs.V₁
              · refine (linearOrderInsertCut_strict_mem_mem cs.V₁ hx1 hv).mpr ?_
                have hm : x ∈ ({e.fst, e.snd} : Set V) := cs.inter_eq ▸ ⟨hx1, hx2⟩
                rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
                rcases hm with rfl | rfl
                · rcases hcond with h0 | heq
                  · exact h0
                  · exact (hxv (congrArg Subtype.val heq).symm).elim
                · rcases hcond with h0 | heq
                  · exact ⟨(hR₁.lin 0).trans _ _ _ hes_lt_ef0.1 h0.1,
                      fun h' ↦ h0.2 ((hR₁.lin 0).trans _ _ _ h' hes_lt_ef0.1)⟩
                  · rw [heq]; exact hes_lt_ef0
              · refine (linearOrderInsertCut_strict_nmem_mem cs.V₁ hx1 hv).mpr ?_
                rcases hcond with h0 | heq
                · exact fun hC ↦ h0.2 hC.1
                · rw [heq]; exact fun hC ↦ hC.2 rfl
            have hlt_v1 : ∀ (x : V) (_hx2 : x ∈ cs.V₂), x ≠ v →
                (R₁ 1 es₁ ⟨v, hv⟩ ∧ ¬ R₁ 1 ⟨v, hv⟩ es₁) ∨ (⟨v, hv⟩ : cs.V₁) = es₁ →
                R 1 x v ∧ ¬ R 1 v x := fun x hx2 hxv hcond ↦ by
              by_cases hx1 : x ∈ cs.V₁
              · refine (linearOrderInsertCut_strict_mem_mem cs.V₁ hx1 hv).mpr ?_
                have hm : x ∈ ({e.fst, e.snd} : Set V) := cs.inter_eq ▸ ⟨hx1, hx2⟩
                rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
                rcases hm with rfl | rfl
                · rcases hcond with h1 | heq
                  · exact ⟨(hR₁.lin 1).trans _ _ _ hef_lt_es1.1 h1.1,
                      fun h' ↦ h1.2 ((hR₁.lin 1).trans _ _ _ h' hef_lt_es1.1)⟩
                  · rw [heq]; exact hef_lt_es1
                · rcases hcond with h1 | heq
                  · exact h1
                  · exact (hxv (congrArg Subtype.val heq).symm).elim
              · refine (linearOrderInsertCut_strict_nmem_mem cs.V₁ hx1 hv).mpr ?_
                rcases hcond with h1 | heq
                · exact fun hC ↦ h1.2 hC.1
                · rw [heq]; exact fun hC ↦ hC.2 rfl
            by_cases hvef : (⟨v, hv⟩ : cs.V₁) = ef₁
            · have h1 := hlt_v0 u hu2 hvu.symm (Or.inr hvef)
              have h2 := hlt_v0 w hw2 hvw.symm (Or.inr hvef)
              exact ⟨0, h1.1, h1.2, h2.1, h2.2⟩
            · by_cases hves : (⟨v, hv⟩ : cs.V₁) = es₁
              · have h1 := hlt_v1 u hu2 hvu.symm (Or.inr hves)
                have h2 := hlt_v1 w hw2 hvw.symm (Or.inr hves)
                exact ⟨1, h1.1, h1.2, h2.1, h2.2⟩
              · rcases hR₁.outer_cov e₁ hd₁_sf he₁_ne_d₁ ⟨v, hv⟩ hves hvef with h0 | h1
                · have hu0 := hlt_v0 u hu2 hvu.symm (Or.inl h0)
                  have hw0 := hlt_v0 w hw2 hvw.symm (Or.inl h0)
                  exact ⟨0, hu0.1, hu0.2, hw0.1, hw0.2⟩
                · have hu1 := hlt_v1 u hu2 hvu.symm (Or.inl h1)
                  have hw1 := hlt_v1 w hw2 hvw.symm (Or.inl h1)
                  exact ⟨1, hu1.1, hu1.2, hw1.1, hw1.2⟩
          · obtain ⟨k, h1, h2, h3, h4⟩ := hR₂.ev ⟨u, hu2⟩ ⟨w, hw2⟩ ⟨v, hv2_mem2 hv⟩ hadj
              (fun h ↦ hvu (congrArg Subtype.val h)) (fun h ↦ hvw (congrArg Subtype.val h))
            fin_cases k
            · exact ⟨0, (hR0_V₂ ⟨u, hu2⟩ ⟨v, hv2_mem2 hv⟩).mpr h1,
                mt (hR0_V₂ ⟨v, hv2_mem2 hv⟩ ⟨u, hu2⟩).mp h2,
                (hR0_V₂ ⟨w, hw2⟩ ⟨v, hv2_mem2 hv⟩).mpr h3,
                mt (hR0_V₂ ⟨v, hv2_mem2 hv⟩ ⟨w, hw2⟩).mp h4⟩
            · exact ⟨1, (hR1_V₂ ⟨u, hu2⟩ ⟨v, hv2_mem2 hv⟩).mpr h1,
                mt (hR1_V₂ ⟨v, hv2_mem2 hv⟩ ⟨u, hu2⟩).mp h2,
                (hR1_V₂ ⟨w, hw2⟩ ⟨v, hv2_mem2 hv⟩).mpr h3,
                mt (hR1_V₂ ⟨v, hv2_mem2 hv⟩ ⟨w, hw2⟩).mp h4⟩
            · refine ⟨2, ?_, ?_, ?_, ?_⟩
              · by_cases hu1 : u ∈ cs.V₁
                · exact (linearOrderInsertCut_mem_nmem cs.V₁ hu1 hv).mpr trivial
                · exact (linearOrderInsertCut_nmem_nmem cs.V₁ hu1 hv).mpr h1
              · by_cases hu1 : u ∈ cs.V₁
                · exact (linearOrderInsertCut_strict_mem_nmem cs.V₁ hu1 hv).mpr trivial |>.2
                · exact (linearOrderInsertCut_strict_nmem_nmem cs.V₁ hu1 hv).mpr ⟨h1, h2⟩ |>.2
              · by_cases hw1 : w ∈ cs.V₁
                · exact (linearOrderInsertCut_mem_nmem cs.V₁ hw1 hv).mpr trivial
                · exact (linearOrderInsertCut_nmem_nmem cs.V₁ hw1 hv).mpr h3
              · by_cases hw1 : w ∈ cs.V₁
                · exact (linearOrderInsertCut_strict_mem_nmem cs.V₁ hw1 hv).mpr trivial |>.2
                · exact (linearOrderInsertCut_strict_nmem_nmem cs.V₁ hw1 hv).mpr ⟨h3, h4⟩ |>.2
      min_R0 := fun z ↦ by
        by_cases hz : z ∈ cs.V₁
        · dsimp only [R]; rw [linearOrderInsertCut_mem_mem cs.V₁ hd_out_snd1 hz, ← hd₁_snd_eq]
          exact hR₁.min_R0 ⟨z, hz⟩
        · dsimp only [R]; rw [linearOrderInsertCut_mem_nmem cs.V₁ hd_out_snd1 hz, ← hd₁_snd_eq]
          refine ⟨(hR₁.lin 0).trans _ _ _ (hR₁.min_R0 es₁) hes_lt_ef0.1, fun h ↦ ?_⟩
          exact hes_lt_ef0.2 (h ▸ hR₁.min_R0 es₁)
      max_R0 := fun z ↦ by
        by_cases hz : z ∈ cs.V₁
        · dsimp only [R]; rw [linearOrderInsertCut_mem_mem cs.V₁ hz hd_out_fst1, ← hd₁_fst_eq]
          exact hR₁.max_R0 ⟨z, hz⟩
        · dsimp only [R]; rw [linearOrderInsertCut_nmem_mem cs.V₁ hz hd_out_fst1, ← hd₁_fst_eq]
          intro hC
          have : d₁.fst = ef₁ := (hR₁.lin 0).antisymm _ _ hC.1 (hR₁.max_R0 ef₁)
          exact hC.2 this
      min_R1 := fun z ↦ by
        by_cases hz : z ∈ cs.V₁
        · dsimp only [R]; rw [linearOrderInsertCut_mem_mem cs.V₁ hd_out_fst1 hz, ← hd₁_fst_eq]
          exact hR₁.min_R1 ⟨z, hz⟩
        · dsimp only [R]; rw [linearOrderInsertCut_mem_nmem cs.V₁ hd_out_fst1 hz, ← hd₁_fst_eq]
          refine ⟨(hR₁.lin 1).trans _ _ _ (hR₁.min_R1 ef₁) hef_lt_es1.1, fun h ↦ ?_⟩
          exact hef_lt_es1.2 (h ▸ hR₁.min_R1 ef₁)
      max_R1 := fun z ↦ by
        by_cases hz : z ∈ cs.V₁
        · dsimp only [R]; rw [linearOrderInsertCut_mem_mem cs.V₁ hz hd_out_snd1, ← hd₁_snd_eq]
          exact hR₁.max_R1 ⟨z, hz⟩
        · dsimp only [R]; rw [linearOrderInsertCut_nmem_mem cs.V₁ hz hd_out_snd1, ← hd₁_snd_eq]
          intro hC
          have : d₁.snd = es₁ := (hR₁.lin 1).antisymm _ _ hC.1 (hR₁.max_R1 es₁)
          exact hC.2 this
      min_R2 := ⟨by
          dsimp only [R]; rw [linearOrderInsertCut_mem_mem cs.V₁ hd_out_snd1 hd_out_fst1,
            ← hd₁_snd_eq, ← hd₁_fst_eq]
          exact hR₁.min_R2.1,
        fun z hz1 hz0 ↦ by
          by_cases hz : z ∈ cs.V₁
          · have hres := hR₁.min_R2.2 ⟨z, hz⟩
              (fun h ↦ hz1 ((congrArg Subtype.val h).trans (congrArg Subtype.val hd₁_snd_eq)))
              (fun h ↦ hz0 ((congrArg Subtype.val h).trans (congrArg Subtype.val hd₁_fst_eq)))
            dsimp only [R]; rw [linearOrderInsertCut_mem_mem cs.V₁ hd_out_fst1 hz, ← hd₁_fst_eq]
            exact hres
          · dsimp only [R]; rw [linearOrderInsertCut_mem_nmem cs.V₁ hd_out_fst1 hz]; trivial⟩
      outer_mono := fun d hd hne ↦ by
        have hdbu : M.SameFace d b_u := hd.symm.trans hd_bu
        rcases cs.outer_mem_or d hdbu with ⟨d', hd'_eq, hd'_sf⟩ | ⟨d', hd'_eq, hd'_sf⟩
        · have hd'_ne : d' ≠ d₁ := fun heq ↦ hne (hd'_eq.symm.trans (heq ▸ hd₁_eq))
          have hm := hR₁.outer_mono d' (hd₁_sf.trans hd'_sf.symm) hd'_ne
          have hfst1 : d.fst ∈ cs.V₁ := hd'_eq ▸ d'.fst.2
          have hsnd1 : d.snd ∈ cs.V₁ := hd'_eq ▸ d'.snd.2
          have hf_eq : (⟨d.fst, hfst1⟩ : cs.V₁) = d'.fst := by
            apply Subtype.ext; change d.fst = (dartIncl G cs.V₁ d').fst; rw [hd'_eq]
          have hs_eq : (⟨d.snd, hsnd1⟩ : cs.V₁) = d'.snd := by
            apply Subtype.ext; change d.snd = (dartIncl G cs.V₁ d').snd; rw [hd'_eq]
          refine ⟨?_, ?_⟩
          · dsimp only [R]; rw [linearOrderInsertCut_mem_mem cs.V₁ hfst1 hsnd1, hf_eq, hs_eq]
            exact hm.1
          · dsimp only [R]; rw [linearOrderInsertCut_mem_mem cs.V₁ hsnd1 hfst1, hf_eq, hs_eq]
            exact hm.2
        · have hd'_ne : d' ≠ e₂ := fun heq ↦ hn1 (by
            have hde : d = e := by rw [← hd'_eq, heq]; rfl
            rwa [← hde])
          have hm := hR₂.outer_mono d' hd'_sf.symm hd'_ne
          have hfst2 : d.fst ∈ cs.V₂ := hd'_eq ▸ d'.fst.2
          have hsnd2 : d.snd ∈ cs.V₂ := hd'_eq ▸ d'.snd.2
          have hf_eq : (⟨d.fst, hfst2⟩ : cs.V₂) = d'.fst := by
            apply Subtype.ext; change d.fst = (dartIncl G cs.V₂ d').fst; rw [hd'_eq]
          have hs_eq : (⟨d.snd, hsnd2⟩ : cs.V₂) = d'.snd := by
            apply Subtype.ext; change d.snd = (dartIncl G cs.V₂ d').snd; rw [hd'_eq]
          exact ⟨(hR0_V₂ ⟨d.fst, hfst2⟩ ⟨d.snd, hsnd2⟩).mpr (by rw [hf_eq, hs_eq]; exact hm.1),
            (hR1_V₂ ⟨d.snd, hsnd2⟩ ⟨d.fst, hfst2⟩).mpr (by rw [hf_eq, hs_eq]; exact hm.2)⟩
      outer_cov := fun d hd hne z hz1 hz2 ↦ by
        have hdbu : M.SameFace d b_u := hd.symm.trans hd_bu
        rcases cs.outer_mem_or d hdbu with ⟨d', hd'_eq, hd'_sf⟩ | ⟨d', hd'_eq, hd'_sf⟩
        · have hd'_ne : d' ≠ d₁ := fun heq ↦ hne (hd'_eq.symm.trans (heq ▸ hd₁_eq))
          have hd'_ne_e1 : d' ≠ e₁ := fun heq ↦ hn2 (by
            have hde : d = e.symm := by rw [← hd'_eq, heq]; rfl
            rwa [← hde])
          have hfst1 : d.fst ∈ cs.V₁ := hd'_eq ▸ d'.fst.2
          have hsnd1 : d.snd ∈ cs.V₁ := hd'_eq ▸ d'.snd.2
          have hf_eq : (⟨d.fst, hfst1⟩ : cs.V₁) = d'.fst := by
            apply Subtype.ext; change d.fst = (dartIncl G cs.V₁ d').fst; rw [hd'_eq]
          have hs_eq : (⟨d.snd, hsnd1⟩ : cs.V₁) = d'.snd := by
            apply Subtype.ext; change d.snd = (dartIncl G cs.V₁ d').snd; rw [hd'_eq]
          by_cases hz : z ∈ cs.V₁
          · rcases hR₁.outer_cov d' (hd₁_sf.trans hd'_sf.symm) hd'_ne ⟨z, hz⟩
                (fun h ↦ hz1 ((congrArg Subtype.val h).trans (congrArg Subtype.val hf_eq.symm)))
                (fun h ↦ hz2 ((congrArg Subtype.val h).trans (congrArg Subtype.val hs_eq.symm)))
                with h0 | h1
            · left; refine (linearOrderInsertCut_strict_mem_mem cs.V₁ hsnd1 hz).mpr ?_
              rwa [hs_eq]
            · right; refine (linearOrderInsertCut_strict_mem_mem cs.V₁ hfst1 hz).mpr ?_
              rwa [hf_eq]
          · by_cases hfe : d'.fst = ef₁
            · right; refine (linearOrderInsertCut_strict_mem_nmem cs.V₁ hfst1 hz).mpr ?_
              rw [hf_eq, hfe]; exact ⟨hef_lt_es1.1, hef1⟩
            · by_cases hse : d'.snd = es₁
              · left; refine (linearOrderInsertCut_strict_mem_nmem cs.V₁ hsnd1 hz).mpr ?_
                rw [hs_eq, hse]; exact ⟨hes_lt_ef0.1, hef1.symm⟩
              · by_cases hfs : d'.fst = es₁
                · have hne_se : ef₁ ≠ d'.snd := fun h ↦ hd'_ne_e1 (by
                    apply Dart.ext; rw [Prod.ext_iff]; exact ⟨hfs, h.symm⟩)
                  rcases hR₁.outer_cov d' (hd₁_sf.trans hd'_sf.symm) hd'_ne ef₁
                      (fun h ↦ hef1 (h.trans hfs)) hne_se with h0 | h1
                  · left; refine (linearOrderInsertCut_strict_mem_nmem cs.V₁ hsnd1 hz).mpr ?_
                    rw [hs_eq]; exact ⟨h0.1, fun h ↦ h0.2 (h ▸ (hR₁.lin 0).refl ef₁)⟩
                  · exfalso; exact h1.2 (hfs ▸ hef_lt_es1.1)
                · by_cases hsf : d'.snd = ef₁
                  · have hne_sf : es₁ ≠ d'.fst := fun h ↦ hd'_ne_e1 (by
                      apply Dart.ext; rw [Prod.ext_iff]; exact ⟨h.symm, hsf⟩)
                    rcases hR₁.outer_cov d' (hd₁_sf.trans hd'_sf.symm) hd'_ne es₁
                        hne_sf (fun h ↦ hef1 (h.trans hsf).symm) with h0 | h1
                    · exfalso; exact h0.2 (hsf ▸ hes_lt_ef0.1)
                    · right; refine (linearOrderInsertCut_strict_mem_nmem cs.V₁ hfst1 hz).mpr ?_
                      rw [hf_eq]; exact ⟨h1.1, fun h ↦ h1.2 (h ▸ (hR₁.lin 1).refl es₁)⟩
                  · rcases hR₁.outer_cov d' (hd₁_sf.trans hd'_sf.symm) hd'_ne ef₁
                        (fun h ↦ hfe h.symm) (fun h ↦ hsf h.symm) with h0 | h1
                    · left; refine (linearOrderInsertCut_strict_mem_nmem cs.V₁ hsnd1 hz).mpr ?_
                      rw [hs_eq]; exact ⟨h0.1, fun h ↦ h0.2 (h ▸ (hR₁.lin 0).refl ef₁)⟩
                    · right; refine (linearOrderInsertCut_strict_mem_nmem cs.V₁ hfst1 hz).mpr ?_
                      rw [hf_eq]
                      exact ⟨(hR₁.lin 1).trans _ _ _ h1.1 hef_lt_es1.1,
                        fun h ↦ hef_lt_es1.2 (h ▸ h1.1)⟩
        · have hd'_ne : d' ≠ e₂ := fun heq ↦ hn1 (by
            have hde : d = e := by rw [← hd'_eq, heq]; rfl
            rwa [← hde])
          have hfst2 : d.fst ∈ cs.V₂ := hd'_eq ▸ d'.fst.2
          have hsnd2 : d.snd ∈ cs.V₂ := hd'_eq ▸ d'.snd.2
          have hf_eq : (⟨d.fst, hfst2⟩ : cs.V₂) = d'.fst := by
            apply Subtype.ext; change d.fst = (dartIncl G cs.V₂ d').fst; rw [hd'_eq]
          have hs_eq : (⟨d.snd, hsnd2⟩ : cs.V₂) = d'.snd := by
            apply Subtype.ext; change d.snd = (dartIncl G cs.V₂ d').snd; rw [hd'_eq]
          by_cases hz : z ∈ cs.V₂
          · rcases hR₂.outer_cov d' hd'_sf.symm hd'_ne ⟨z, hz⟩
                (fun h ↦ hz1 ((congrArg Subtype.val h).trans (congrArg Subtype.val hf_eq.symm)))
                (fun h ↦ hz2 ((congrArg Subtype.val h).trans (congrArg Subtype.val hs_eq.symm)))
                with h0 | h1
            · left
              rw [hR0_V₂ ⟨d.snd, hsnd2⟩ ⟨z, hz⟩, hR0_V₂ ⟨z, hz⟩ ⟨d.snd, hsnd2⟩, hs_eq]
              exact h0
            · right
              rw [hR1_V₂ ⟨d.fst, hfst2⟩ ⟨z, hz⟩, hR1_V₂ ⟨z, hz⟩ ⟨d.fst, hfst2⟩, hf_eq]
              exact h1
          · have hz1_mem : z ∈ cs.V₁ := (cs.union_eq ▸ Set.mem_univ _).resolve_right hz
            have hz_ne_ef : (⟨z, hz1_mem⟩ : cs.V₁) ≠ ef₁ := fun h ↦
              hz (by rw [show z = ef₁.1 from congrArg Subtype.val h]; exact cs.e_fst_mem₂)
            have hz_ne_es : (⟨z, hz1_mem⟩ : cs.V₁) ≠ es₁ := fun h ↦
              hz (by rw [show z = es₁.1 from congrArg Subtype.val h]; exact cs.e_snd_mem₂)
            have hfst_ne_ef : d'.fst ≠ ef₂ := fun h ↦
              hd'_ne (cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂ hd'_sf h)
            have hsnd_ne_es : d'.snd ≠ es₂ := fun h ↦ hd'_ne (by
              apply cs.M₂.facePerm.injective
              refine cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂ ?_ ?_
              · exact (cs.M₂.sameFace_symm ⟨1, rfl⟩).trans (hd'_sf.trans ⟨1, rfl⟩)
              · rw [cs.M₂.facePerm_fst, cs.M₂.facePerm_fst]; exact h)
            rcases hR₁.outer_cov e₁ hd₁_sf he₁_ne_d₁ ⟨z, hz1_mem⟩
                hz_ne_es hz_ne_ef with h0 | h1
            · left
              by_cases hds : d.snd ∈ cs.V₁
              · have hds_ef : (⟨d.snd, hds⟩ : cs.V₁) = ef₁ := by
                  have hm : d.snd ∈ ({e.fst, e.snd} : Set V) := cs.inter_eq ▸ ⟨hds, hsnd2⟩
                  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
                  rcases hm with h | h
                  · exact Subtype.ext h
                  · exact (hsnd_ne_es (hs_eq.symm.trans (Subtype.ext h))).elim
                refine (linearOrderInsertCut_strict_mem_mem cs.V₁ hds hz1_mem).mpr ?_
                rw [hds_ef]; exact h0
              · refine (linearOrderInsertCut_strict_nmem_mem cs.V₁ hds hz1_mem).mpr ?_
                exact fun hC ↦ h0.2 hC.1
            · right
              by_cases hdf : d.fst ∈ cs.V₁
              · have hdf_es : (⟨d.fst, hdf⟩ : cs.V₁) = es₁ := by
                  have hm : d.fst ∈ ({e.fst, e.snd} : Set V) := cs.inter_eq ▸ ⟨hdf, hfst2⟩
                  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
                  rcases hm with h | h
                  · exact (hfst_ne_ef (hf_eq.symm.trans (Subtype.ext h))).elim
                  · exact Subtype.ext h
                refine (linearOrderInsertCut_strict_mem_mem cs.V₁ hdf hz1_mem).mpr ?_
                rw [hdf_es]; exact h1
              · refine (linearOrderInsertCut_strict_nmem_mem cs.V₁ hdf hz1_mem).mpr ?_
                exact fun hC ↦ h1.2 hC.1 }⟩

private lemma exists_schnyderWood_and_nearTriRealizer {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d_out : G.Dart)
    (htri : ∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d) :
    Nonempty (SchnyderWood M d_out) ∧
      ∃ R : Fin 3 → V → V → Prop, IsNearTriRealizer M d_out R := by
  suffices hmain : ∀ (n : ℕ) (W : Type _) [Finite W] (H : SimpleGraph W),
      Nat.card W = n → H.IsVertexConnected 2 → ∀ (MH : PlanarMap H) (dH : H.Dart),
      (∀ d : H.Dart, ¬ MH.SameFace d dH → (MH.facePerm ^ 3) d = d) →
      Nonempty (SchnyderWood MH dH) ∧
        ∃ R : Fin 3 → W → W → Prop, IsNearTriRealizer MH dH R from
    hmain (Nat.card V) V G rfl h2 M d_out htri
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H hcard h2H MH dH htriH
    have hge3 : 3 ≤ Nat.card W := by
      have h3 := h2H.add_one_le_natCard
      omega
    by_cases hcard3 : Nat.card W = 3
    · exact ⟨schnyderWood_nearTri_card_three h2H hcard3 MH dH,
        nearTriRealizer_card_three h2H hcard3 MH dH⟩
    · have hcard4 : 4 ≤ Nat.card W := by omega
      by_cases hnochord : ∀ a b : H.Dart, MH.SameFace dH a → MH.SameFace dH b →
          ∀ e : H.Dart, e.fst = a.fst → e.snd = b.fst →
            MH.SameFace dH e ∨ MH.SameFace dH e.symm
      · let d_prev := MH.facePerm⁻¹ dH
        let v₂ := d_prev.fst
        let M' := MH.deleteVertex h2H v₂
        let hdisj := MH.facePerm_disjoint_of_fst_eq h2H (e := d_prev) rfl
        let d_out' := dartLiftCompl v₂ (MH.facePerm d_prev) hdisj.1 hdisj.2
        have h2' := deleteVertex_outer_isVertexConnected_two h2H hcard4 MH dH htriH hnochord
        have htri' := (deleteVertex_outer_char h2H MH dH htriH).2.2.2
        have hlt : Nat.card ({v₂}ᶜ : Set W) < n := by
          let _ := Fintype.ofFinite W
          classical
          rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : ({v₂}ᶜ : Set W) → W)
            Subtype.val_injective (by rintro ⟨⟨x, hx⟩, hEq⟩; exact hx (by simpa using hEq))
        have hih := ih _ hlt ({v₂}ᶜ : Set W) (H.induce ({v₂}ᶜ : Set W)) rfl h2' M' d_out' htri'
        exact ⟨schnyderWood_nearTri_deleteVertex_step h2H hcard4 MH dH htriH hnochord hih.1,
          nearTriRealizer_deleteVertex_step h2H hcard4 MH dH htriH hnochord hih.2⟩
      · push Not at hnochord
        obtain ⟨a, b, ha, hb, e, hea, heb, hn1, hn2⟩ := hnochord
        have hface_ab : MH.SameFace a b := ha.symm.trans hb
        have hnot_e : ¬ MH.SameFace a e := fun h ↦ hn1 (ha.trans h)
        have hnot_es : ¬ MH.SameFace a e.symm := fun h ↦ hn2 (ha.trans h)
        obtain ⟨cs⟩ := MH.splitAlongChord h2H hface_ab hea.symm heb.symm hnot_e hnot_es
        let _ := Fintype.ofFinite W
        classical
        have hlt₁ : Nat.card cs.V₁ < n := by
          rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : cs.V₁ → W)
            Subtype.val_injective (by
              rintro ⟨⟨x, hx⟩, hEq⟩
              exact cs.bw_snd_mem.2 (by rw [← (hEq : x = b.snd)]; exact hx))
        have hlt₂ : Nat.card cs.V₂ < n := by
          rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : cs.V₂ → W)
            Subtype.val_injective (by
              rintro ⟨⟨x, hx⟩, hEq⟩
              exact cs.bu_snd_mem.2 (by rw [← (hEq : x = a.snd)]; exact hx))
        let e₁ : (H.induce cs.V₁).Dart :=
          ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
        let e₂ : (H.induce cs.V₂).Dart :=
          ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩
        have htri₁ : ∀ (d₁ : (H.induce cs.V₁).Dart), cs.M₁.SameFace d₁ e₁ →
            ∀ d : (H.induce cs.V₁).Dart, ¬ cs.M₁.SameFace d d₁ →
              (cs.M₁.facePerm ^ 3) d = d := fun d₁ hd₁ d hnot ↦ by
          have hnot_e₁ : ¬ cs.M₁.SameFace d e₁ := fun h ↦ hnot (h.trans hd₁.symm)
          obtain ⟨hno, hpow⟩ := cs.inner₁_pow_eq d hnot_e₁
          have htri_d := htriH (dartIncl H cs.V₁ d) (fun h ↦ hno (h.trans ha))
          exact dartIncl_injective H cs.V₁ ((hpow 3).trans htri_d)
        have htri₂ : ∀ (d₂ : (H.induce cs.V₂).Dart), cs.M₂.SameFace d₂ e₂ →
            ∀ d : (H.induce cs.V₂).Dart, ¬ cs.M₂.SameFace d d₂ →
              (cs.M₂.facePerm ^ 3) d = d := fun d₂ hd₂ d hnot ↦ by
          have hnot_e₂ : ¬ cs.M₂.SameFace d e₂ := fun h ↦ hnot (h.trans hd₂.symm)
          obtain ⟨hno, hpow⟩ := cs.inner₂_pow_eq d hnot_e₂
          have htri_d := htriH (dartIncl H cs.V₂ d) (fun h ↦ hno (h.trans ha))
          exact dartIncl_injective H cs.V₂ ((hpow 3).trans htri_d)
        rcases cs.outer_mem_or dH ha with
            ⟨d₁, hd₁_eq, hd₁_sf⟩ | ⟨d₂, hd₂_eq, hd₂_sf⟩
        · exact nearTri_chordSplit_glue h2H MH dH hface_ab hea.symm heb.symm ha hn1 hn2 cs
            hd₁_eq hd₁_sf
            (ih _ hlt₁ cs.V₁ (H.induce cs.V₁) rfl cs.conn₁ cs.M₁ d₁ (htri₁ d₁ hd₁_sf))
            (ih _ hlt₂ cs.V₂ (H.induce cs.V₂) rfl cs.conn₂ cs.M₂ e₂
              (htri₂ e₂ (cs.M₂.sameFace_refl e₂)))
        · exact nearTri_chordSplit_glue h2H MH dH hface_ab.symm heb.symm hea.symm hb hn2 hn1
            (chordSplitSwap hface_ab cs) hd₂_eq hd₂_sf
            (ih _ hlt₂ cs.V₂ (H.induce cs.V₂) rfl cs.conn₂ cs.M₂ d₂ (htri₂ d₂ hd₂_sf))
            (ih _ hlt₁ cs.V₁ (H.induce cs.V₁) rfl cs.conn₁ cs.M₁ e₁
              (htri₁ e₁ (cs.M₁.sameFace_refl e₁)))

/-- **Schnyder Wood Existence on Near-Triangulations**: every finite `2`-vertex-connected planar
near-triangulation `(M, d_out)` admits a `SchnyderWood`. -/
theorem exists_schnyderWood_of_nearTriangulation {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d_out : G.Dart)
    (htri : ∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d) :
    Nonempty (SchnyderWood M d_out) :=
  (exists_schnyderWood_and_nearTriRealizer h2 M d_out htri).1

/-- **Schnyder Near-Triangulation Dimension Theorem**: every finite `2`-vertex-connected planar
near-triangulation has incidence-poset dimension `posetDim (IncidencePoset G) ≤ 3`. -/
theorem posetDim_incidencePoset_le_three_of_nearTriangulation {V : Type*} [Finite V]
    {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d_out : G.Dart)
    (htri : ∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d) :
    posetDim (IncidencePoset G) ≤ 3 := by
  obtain ⟨_, R, hR⟩ := exists_schnyderWood_and_nearTriRealizer h2 M d_out htri
  exact (posetDim_le_iff_vertexOrders G (by decide)).mpr ⟨R, hR.lin, hR.vv, hR.ev⟩

end NearTriChordSplit

/-! ### 2. Headline Planar Dimension Theorems (`dim(I(G)) ≤ 3`) -/

section PlanarDimensionMain

private lemma posetDim_incidencePoset_le_three_of_card_le_three {V : Type*} [Finite V]
    (G : SimpleGraph V) (hcard : Nat.card V ≤ 3) : posetDim (IncidencePoset G) ≤ 3 := by
  classical
  let _ := Fintype.ofFinite V
  have hfc : Fintype.card V ≤ 3 := by rwa [← Nat.card_eq_fintype_card]
  let f : V → Fin 3 := fun v ↦ Fin.castLE hfc (Fintype.equivFin V v)
  have hf : Function.Injective f := fun u v h ↦
    (Fintype.equivFin V).injective (Fin.castLE_injective hfc h)
  let rk : Fin 3 → Fin 3 → Fin 3 := ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]]
  have hrk_inj : ∀ k a b : Fin 3, rk k a = rk k b → a = b := by decide
  have hrk_vv : ∀ a b : Fin 3, a ≠ b → ∃ k : Fin 3, rk k b < rk k a := by decide
  have hrk_ev : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ∃ k : Fin 3, rk k a < rk k c ∧ rk k b < rk k c := by decide
  let R : Fin 3 → V → V → Prop := fun k u v ↦ rk k (f u) ≤ rk k (f v)
  have hle_lin : IsLinearOrder (Fin 3) (· ≤ ·) :=
    { refl := fun _ ↦ le_rfl
      trans := fun _ _ _ ↦ le_trans
      antisymm := fun _ _ ↦ le_antisymm
      total := le_total }
  refine (posetDim_le_iff_vertexOrders G (by decide)).mpr ⟨R, ?_, ?_, ?_⟩
  · exact fun k ↦ isLinearOrder_comap hle_lin (fun v ↦ rk k (f v))
      (fun a b h ↦ hf (hrk_inj k _ _ h))
  · intro u v huv
    obtain ⟨k, hk⟩ := hrk_vv (f u) (f v) (hf.ne huv)
    exact ⟨k, hk.le, not_le_of_gt hk⟩
  · intro u w c huw hcu hcw
    obtain ⟨k, hk1, hk2⟩ := hrk_ev (f u) (f w) (f c)
      (hf.ne huw.ne) (hf.ne hcu.symm) (hf.ne hcw.symm)
    exact ⟨k, hk1.le, not_le_of_gt hk1, hk2.le, not_le_of_gt hk2⟩

/-- **Schnyder's Planar Graph Dimension Theorem (Wagner Planarity)**: every finite
Wagner-planar simple graph `G` satisfies `posetDim (IncidencePoset G) ≤ 3`. -/
theorem posetDim_incidencePoset_le_three_of_isWagnerPlanar {V : Type*} [Finite V]
    {G : SimpleGraph V} (hW : G.IsWagnerPlanar) : posetDim (IncidencePoset G) ≤ 3 := by
  by_cases hcard : Nat.card V ≤ 3
  · exact posetDim_incidencePoset_le_three_of_card_le_three G hcard
  · have h3 : 3 ≤ Nat.card V := by omega
    obtain ⟨G₂, hGG₂, hWG₂, h2G₂⟩ := exists_twoConnected_isWagnerPlanar_sup h3 hW
    obtain ⟨H, hG₂H, _, h2H, ⟨MH⟩⟩ :=
      exists_planarMap_supergraph_of_isWagnerPlanar_twoConnected h2G₂ hWG₂
    let _ := Fintype.ofFinite V
    classical
    obtain ⟨v₀⟩ := (h2H.connected (by decide)).nonempty
    have hdeg := h2H.two_le_degree_of_two v₀
    obtain ⟨w₀, hw₀⟩ := (H.degree_pos_iff_exists_adj v₀).mp (by omega)
    let d_out : H.Dart := ⟨(v₀, w₀), hw₀⟩
    obtain ⟨N, MN, d_outN, hHN, h2N, _, _, _, htriN⟩ := exists_nearTriangulation h2H MH d_out
    have hdimN := posetDim_incidencePoset_le_three_of_nearTriangulation h2N MN d_outN htriN
    exact le_trans (posetDim_le_of_le (hGG₂.trans (hG₂H.trans hHN))) hdimN

/-- **Schnyder's Planar Graph Dimension Theorem (Combinatorial Rotation Planarity)**: every finite
map-planar simple graph `G` satisfies `posetDim (IncidencePoset G) ≤ 3`. -/
theorem posetDim_incidencePoset_le_three_of_isMapPlanar {V : Type*} [Finite V]
    {G : SimpleGraph V} (hM : G.IsMapPlanar) : posetDim (IncidencePoset G) ≤ 3 :=
  posetDim_incidencePoset_le_three_of_isWagnerPlanar hM.isWagnerPlanar

/-- **Schnyder's Planar Graph Dimension Theorem (Planar Rotation System)**: every finite connected
simple graph equipped with a `PlanarRotation` satisfies `posetDim (IncidencePoset G) ≤ 3`. -/
theorem posetDim_incidencePoset_le_three_of_planarRotation {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (P : PlanarRotation G) :
    posetDim (IncidencePoset G) ≤ 3 := by
  by_cases hcard : Nat.card V ≤ 3
  · exact posetDim_incidencePoset_le_three_of_card_le_three G hcard
  · let _ := Fintype.ofFinite V
    have hfc : 3 ≤ Fintype.card V := by
      have : 3 ≤ Nat.card V := by omega
      rwa [← Nat.card_eq_fintype_card]
    let v₀ : V := hconn.nonempty.some
    obtain ⟨v₁, hv₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v₀
    obtain ⟨walk⟩ := hconn.preconnected v₀ v₁
    have hne : Nonempty G.Dart := by
      cases walk with
      | nil => exact (hv₁ rfl).elim
      | @cons _ w _ hadj _ => exact ⟨⟨(v₀, w), hadj⟩⟩
    exact posetDim_incidencePoset_le_three_of_isWagnerPlanar (P.isWagnerPlanar hconn hne)

/-- **Schnyder's Planar Graph Dimension Theorem (Combinatorial Planar Map)**: every finite
connected simple graph equipped with a `PlanarMap` satisfies
`posetDim (IncidencePoset G) ≤ 3`. -/
theorem posetDim_incidencePoset_le_three_of_planarMap {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (M : PlanarMap G) :
    posetDim (IncidencePoset G) ≤ 3 := by
  let _ := Fintype.ofFinite V
  let _ : Finite G.Dart := M.finite_dart
  let P : PlanarRotation G :=
    { rot := M.rot
      fst_rot := M.rot_fst
      sameCycle_of_fst_eq := M.sameCycle_of_fst_eq
      euler_eq_two := by
        change (TauCeti.orbitCount M.rot : ℤ) + TauCeti.orbitCount G.dartSymmPerm +
          TauCeti.orbitCount (G.dartSymmPerm * M.rot) = (Nat.card G.Dart : ℤ) + 2
        exact M.euler_eq_two }
  exact posetDim_incidencePoset_le_three_of_planarRotation hconn P

/-- **Schnyder Three-Tree Realizer Theorem**: every finite `IsWagnerPlanar` graph on at least `3`
vertices embeds in a `2`-connected near-triangulation `H` admitting a `SchnyderWood`, an
associated `IsNearTriRealizer`, and `posetDim (IncidencePoset G) ≤ 3`. -/
theorem schnyderThreeTreeRealizer_planarGraph_dimLe3 {V : Type*} [Finite V]
    {G : SimpleGraph V} (hcard : 3 ≤ Nat.card V) (hW : G.IsWagnerPlanar) :
    ∃ (H : SimpleGraph V) (MH : PlanarMap H) (d_out : H.Dart),
      G ≤ H ∧ H.IsVertexConnected 2 ∧
      (∀ d : H.Dart, ¬ MH.SameFace d d_out → (MH.facePerm ^ 3) d = d) ∧
      Nonempty (SchnyderWood MH d_out) ∧
      (∃ R : Fin 3 → V → V → Prop, IsNearTriRealizer MH d_out R) ∧
      posetDim (IncidencePoset G) ≤ 3 := by
  obtain ⟨G₂, hGG₂, hWG₂, h2G₂⟩ := exists_twoConnected_isWagnerPlanar_sup hcard hW
  obtain ⟨H, hG₂H, _, h2H, ⟨MH⟩⟩ :=
    exists_planarMap_supergraph_of_isWagnerPlanar_twoConnected h2G₂ hWG₂
  let _ := Fintype.ofFinite V
  classical
  obtain ⟨v₀⟩ := (h2H.connected (by decide)).nonempty
  have hdeg := h2H.two_le_degree_of_two v₀
  obtain ⟨w₀, hw₀⟩ := (H.degree_pos_iff_exists_adj v₀).mp (by omega)
  let d_out : H.Dart := ⟨(v₀, w₀), hw₀⟩
  obtain ⟨N, MN, d_outN, hHN, h2N, _, _, _, htriN⟩ := exists_nearTriangulation h2H MH d_out
  obtain ⟨hsw, R, hR⟩ := exists_schnyderWood_and_nearTriRealizer h2N MN d_outN htriN
  have hdimN : posetDim (IncidencePoset N) ≤ 3 :=
    (posetDim_le_iff_vertexOrders N (by decide)).mpr ⟨R, hR.lin, hR.vv, hR.ev⟩
  exact ⟨N, MN, d_outN, hGG₂.trans (hG₂H.trans hHN), h2N, htriN, hsw, ⟨R, hR⟩,
    le_trans (posetDim_le_of_le (hGG₂.trans (hG₂H.trans hHN))) hdimN⟩

/-- Explicit non-degenerate witness: `K_4` is planar and satisfies
`posetDim (IncidencePoset (completeGraph (Fin 4))) ≤ 3`. -/
theorem posetDim_incidencePoset_completeGraph_fin4_le_three :
    posetDim (IncidencePoset (completeGraph (Fin 4))) ≤ 3 := by
  obtain ⟨M4⟩ := exists_planarMap_completeGraph_fin4
  have hconn : (completeGraph (Fin 4)).Connected :=
    @SimpleGraph.Connected.mk _ _ (fun a b ↦ by
      by_cases hab : a = b
      · subst hab; rfl
      · exact SimpleGraph.Adj.reachable hab) ⟨0⟩
  exact posetDim_incidencePoset_le_three_of_planarMap hconn M4

end PlanarDimensionMain

end PaperLib.Order

