module

public import PaperLib.Geometry.HyperplaneArrangement.Pseudoline.WiringFaceStructure

import PaperLib.Geometry.HyperplaneArrangement.Pseudoline.WiringProjectiveModel
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Double-Triangle Edges and Quadrilateral Opposite-Triangle Prohibitions

This module establishes two local combinatorial obstructions on the projective surface model
`PaperLib.LineArrangement.wiringSurfaceModel W` of a projective wiring diagram
`W : LineArrangement.WiringDiagram n` whose vertices satisfy `lineMultiplicity v ≤ n - 2`:

1. **Double-triangle edge multiplicity lemma** (`three_le_lineMultiplicity_of_both_triangles`): if
   an edge separates two triangular faces and its source vertex has multiplicity `2`, then its
   target vertex has multiplicity at least `3`.
2. **Quadrilateral opposite-triangle prohibition**
   (`not_both_opposite_triangles_of_quad_all_two`, `card_quad_triangle_double_edges_le_two`): a
   quadrilateral face whose four boundary vertices all have multiplicity `2` cannot have triangles
   opposite two opposite edges; hence at most `2` edges of any quadrilateral border triangles across
   multiplicity-`2` endpoints.

## Main definitions

No new public definitions are introduced; all results are stated directly on
`PaperLib.LineArrangement.wiringSurfaceModel W` and `PaperLib.LineArrangement.oppCorner W`.

## Main results

- `PaperLib.LineArrangement.three_le_lineMultiplicity_of_both_triangles`: double-triangle edge
  multiplicity lemma.
- `PaperLib.LineArrangement.not_both_opposite_triangles_of_quad_all_two`,
  `PaperLib.LineArrangement.card_quad_triangle_double_edges_le_two`: quadrilateral
  opposite-triangle prohibition and edge bound (`≤ 2`).

## References

- I. N. Shnurnikov, *A $t_k$ inequality for arrangements of pseudolines*, Discrete Comput. Geom. 55
  (2016), 284–296, Section 2.
-/

public section

open LineArrangement TauCeti

namespace PaperLib.LineArrangement

section LocalConfigurationHelpers

private lemma two_le_lineMultiplicity_wiring {n : ℕ} (W : WiringDiagram n)
    (v : (wiringSurfaceModel W).graph.V) :
    2 ≤ (wiringSurfaceModel W).lineMultiplicity v :=
  TauCeti.SurfaceModel.two_le_lineMultiplicity
    (isProjectiveArrangementCellulation_wiringSurfaceModel W) v

private lemma lineMultiplicity_eq_natCard_wiring {n : ℕ} (W : WiringDiagram n)
    (v : W.VertexIndex) :
    (wiringSurfaceModel W).lineMultiplicity v =
      Nat.card {c : Fin (n + 1) // (W.vertexEquiv v).1 ∈ (W.lineEquiv c).1} := by
  rw [lineMultiplicity_wiringSurfaceModel_eq_multiplicity W v, multiplicity_def,
    ← Nat.card_coe_set_eq]
  let eqv : ↥{L ∈ W.arrangement | (W.vertexEquiv v).1 ∈ L} ≃
      {c : Fin (n + 1) // (W.vertexEquiv v).1 ∈ (W.lineEquiv c).1} :=
    { toFun := fun ⟨L, hL, hx⟩ ↦ ⟨W.lineEquiv.symm ⟨L, hL⟩, by simpa using hx⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨(W.lineEquiv c).1, (W.lineEquiv c).2, hc⟩
      left_inv := fun ⟨L, hL, hx⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨c, hc⟩ ↦ Subtype.ext (W.lineEquiv.symm_apply_apply c) }
  exact Nat.card_congr eqv

private lemma mem_lineEquiv_eq_or_of_mult_two {n : ℕ} (W : WiringDiagram n)
    {v : W.VertexIndex} (hmul : (wiringSurfaceModel W).lineMultiplicity v = 2)
    {a b c : Fin (n + 1)} (hab : a ≠ b)
    (ha : (W.vertexEquiv v).1 ∈ (W.lineEquiv a).1)
    (hb : (W.vertexEquiv v).1 ∈ (W.lineEquiv b).1)
    (hc : (W.vertexEquiv v).1 ∈ (W.lineEquiv c).1) :
    c = a ∨ c = b := by
  by_contra! hnot
  classical
  let F : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun x ↦ (W.vertexEquiv v).1 ∈ (W.lineEquiv x).1)
  have hsub : ({c, a, b} : Finset (Fin (n + 1))) ⊆ F := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({c, a, b} : Finset (Fin (n + 1))).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hF_card : F.card = 2 := by
    have h1 : F.card = Nat.card {x : Fin (n + 1) // (W.vertexEquiv v).1 ∈ (W.lineEquiv x).1} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact h1.trans ((lineMultiplicity_eq_natCard_wiring W v).symm.trans hmul)
  have hle := Finset.card_le_card hsub
  omega

private lemma mem_lineEquiv_insert_three_le {n : ℕ} (W : WiringDiagram n)
    {v : W.VertexIndex} {a b c : Fin (n + 1)} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : (W.vertexEquiv v).1 ∈ (W.lineEquiv a).1)
    (hb : (W.vertexEquiv v).1 ∈ (W.lineEquiv b).1)
    (hc : (W.vertexEquiv v).1 ∈ (W.lineEquiv c).1) :
    3 ≤ (wiringSurfaceModel W).lineMultiplicity v := by
  classical
  let F : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun x ↦ (W.vertexEquiv v).1 ∈ (W.lineEquiv x).1)
  have hsub : ({a, b, c} : Finset (Fin (n + 1))) ⊆ F := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, b, c} : Finset (Fin (n + 1))).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hF_card : F.card = (wiringSurfaceModel W).lineMultiplicity v := by
    have h1 : F.card = Nat.card {x : Fin (n + 1) // (W.vertexEquiv v).1 ∈ (W.lineEquiv x).1} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact h1.trans (lineMultiplicity_eq_natCard_wiring W v).symm
  have hle := Finset.card_le_card hsub
  omega

private lemma eq_of_mem_two_lines {n : ℕ} (W : WiringDiagram n)
    {a b : Fin (n + 1)} (hab : a ≠ b) {v₁ v₂ : W.VertexIndex}
    (h₁a : (W.vertexEquiv v₁).1 ∈ (W.lineEquiv a).1)
    (h₁b : (W.vertexEquiv v₁).1 ∈ (W.lineEquiv b).1)
    (h₂a : (W.vertexEquiv v₂).1 ∈ (W.lineEquiv a).1)
    (h₂b : (W.vertexEquiv v₂).1 ∈ (W.lineEquiv b).1) :
    v₁ = v₂ := by
  have harr := W.isCrossingPseudolineArrangement.isTopologicalLineArrangement
  have hne : (W.lineEquiv a).1 ≠ (W.lineEquiv b).1 := fun h ↦
    hab (W.lineEquiv.injective (Subtype.ext h))
  obtain ⟨p, -, huniq⟩ := harr.existsUnique_inter (W.lineEquiv a).2 (W.lineEquiv b).2 hne
  have hp₁ : (W.vertexEquiv v₁).1 = p := huniq (W.vertexEquiv v₁).1 ⟨h₁a, h₁b⟩
  have hp₂ : (W.vertexEquiv v₂).1 = p := huniq (W.vertexEquiv v₂).1 ⟨h₂a, h₂b⟩
  exact W.vertexEquiv.injective (Subtype.ext (hp₁.trans hp₂.symm))

private lemma dart_unique_of_geomEdge_src {n : ℕ} (W : WiringDiagram n)
    {d₁ d₂ : WiringDart W} (hg : d₁.1 = d₂.1)
    (hsrc : (wiringSurfaceModel W).graph.src d₁ = (wiringSurfaceModel W).graph.src d₂) :
    d₁ = d₂ := by
  rcases d₁ with ⟨g₁, b₁⟩
  rcases d₂ with ⟨g₂, b₂⟩
  dsimp only at hg
  subst hg
  cases b₁ <;> cases b₂
  · rfl
  · exact False.elim ((wiringSegSrc_ne_wiringSegTgt W g₁).symm hsrc)
  · exact False.elim (wiringSegSrc_ne_wiringSegTgt W g₁ hsrc)
  · rfl

private lemma linkDegree_eq_two_wiring {n : ℕ} (W : WiringDiagram n) (d : WiringDart W) :
    (wiringSurfaceModel W).linkDegree d = 2 :=
  TauCeti.SurfaceModel.linkDegree_eq_two_iff_notMem_boundaryDarts.mpr
    (by rw [boundaryDarts_wiringSurfaceModel W]; exact Set.notMem_empty _)

private lemma vertexLink_vertexDegree_eq_two {n : ℕ} (W : WiringDiagram n)
    (v : (wiringSurfaceModel W).graph.V) (x : ((wiringSurfaceModel W).vertexLink v).V) :
    ((wiringSurfaceModel W).vertexLink v).vertexDegree x = 2 := by
  have heq : Nat.card {d : ((wiringSurfaceModel W).vertexLink v).E //
      ((wiringSurfaceModel W).vertexLink v).src d = x} =
      Nat.card {d : ((wiringSurfaceModel W).vertexLink v).E //
        (((wiringSurfaceModel W).vertexLink v).src d).1 = x.1} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff)
  rw [TauCeti.SerreGraph.vertexDegree_def, heq,
    ← (wiringSurfaceModel W).linkDegree_eq_card_of_src_eq x.2]
  exact linkDegree_eq_two_wiring W x.1

private lemma vertexLink_pair_eq_filter {n : ℕ} (W : WiringDiagram n)
    {v : (wiringSurfaceModel W).graph.V} {x : ((wiringSurfaceModel W).vertexLink v).V}
    {η₁ η₂ : ((wiringSurfaceModel W).vertexLink v).E}
    [Fintype ((wiringSurfaceModel W).vertexLink v).E]
    [DecidableEq ((wiringSurfaceModel W).vertexLink v).E]
    [DecidableEq ((wiringSurfaceModel W).vertexLink v).V]
    (hne : η₁ ≠ η₂)
    (h1 : ((wiringSurfaceModel W).vertexLink v).src η₁ = x)
    (h2 : ((wiringSurfaceModel W).vertexLink v).src η₂ = x) :
    ({η₁, η₂} : Finset ((wiringSurfaceModel W).vertexLink v).E) =
      Finset.univ.filter (fun η : ((wiringSurfaceModel W).vertexLink v).E ↦
        ((wiringSurfaceModel W).vertexLink v).src η = x) := by
  have hcard2 : (Finset.univ.filter (fun η : ((wiringSurfaceModel W).vertexLink v).E ↦
      ((wiringSurfaceModel W).vertexLink v).src η = x)).card = 2 := by
    have h1c : (Finset.univ.filter (fun η : ((wiringSurfaceModel W).vertexLink v).E ↦
        ((wiringSurfaceModel W).vertexLink v).src η = x)).card =
        Nat.card {η : ((wiringSurfaceModel W).vertexLink v).E //
          ((wiringSurfaceModel W).vertexLink v).src η = x} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact h1c.trans ((((wiringSurfaceModel W).vertexLink v).vertexDegree_def x).symm.trans
      (vertexLink_vertexDegree_eq_two W v x))
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hne, hcard2])
  intro η hη
  rcases Finset.mem_insert.mp hη with rfl | hη'
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
  · obtain rfl := Finset.mem_singleton.mp hη'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩

private lemma nextCorner_nextCorner_eq_prevCorner {n : ℕ} (W : WiringDiagram n)
    {c : (wiringSurfaceModel W).Corner} (hf : (wiringSurfaceModel W).sides c.1 = 3) :
    (wiringSurfaceModel W).nextCorner ((wiringSurfaceModel W).nextCorner c) =
      (wiringSurfaceModel W).prevCorner c := by
  rcases c with ⟨f, i⟩
  change (wiringSurfaceModel W).sides f = 3 at hf
  rw [(wiringSurfaceModel W).nextCorner_def, (wiringSurfaceModel W).nextCorner_def,
    (wiringSurfaceModel W).prevCorner_def]
  dsimp only
  apply congrArg (Sigma.mk f)
  have : NeZero ((wiringSurfaceModel W).sides f) := ⟨by omega⟩
  apply (finRotate ((wiringSurfaceModel W).sides f)).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  have hi := i.isLt
  rw [Fin.coe_finRotate_eq_ite, Fin.coe_finRotate_eq_ite, Fin.coe_finRotate_eq_ite]
  split_ifs <;> omega

private lemma triangle_corner_lines_pairwise_ne {n : ℕ} (W : WiringDiagram n)
    {c : (wiringSurfaceModel W).Corner} (hf : (wiringSurfaceModel W).sides c.1 = 3) :
    geomEdgeLine W ((wiringSurfaceModel W).outgoing c).1 ≠
        geomEdgeLine W ((wiringSurfaceModel W).outgoing ((wiringSurfaceModel W).nextCorner c)).1 ∧
      geomEdgeLine W ((wiringSurfaceModel W).outgoing c).1 ≠
        geomEdgeLine W ((wiringSurfaceModel W).incoming c).1 ∧
      geomEdgeLine W ((wiringSurfaceModel W).outgoing ((wiringSurfaceModel W).nextCorner c)).1 ≠
        geomEdgeLine W ((wiringSurfaceModel W).incoming c).1 := by
  rcases c with ⟨f, i⟩
  let j₂ : Fin ((wiringSurfaceModel W).sides f) := finRotate ((wiringSurfaceModel W).sides f) i
  let j₃ : Fin ((wiringSurfaceModel W).sides f) :=
    (finRotate ((wiringSurfaceModel W).sides f)).symm i
  have hj₃_eq : finRotate ((wiringSurfaceModel W).sides f) j₂ = j₃ := by
    have h := nextCorner_nextCorner_eq_prevCorner W (c := ⟨f, i⟩) hf
    rw [(wiringSurfaceModel W).nextCorner_def, (wiringSurfaceModel W).nextCorner_def,
      (wiringSurfaceModel W).prevCorner_def] at h
    exact eq_of_heq (Sigma.mk.inj h).2
  have hinc : ∀ k : Fin ((wiringSurfaceModel W).sides f),
      (wiringSurfaceModel W).incoming ⟨f, k⟩ =
        (wiringSurfaceModel W).outgoing ⟨f, (finRotate ((wiringSurfaceModel W).sides f)).symm k⟩ :=
    fun k ↦ by rw [(wiringSurfaceModel W).incoming_def, (wiringSurfaceModel W).outgoing_def]
  have hout_next : ∀ k : Fin ((wiringSurfaceModel W).sides f),
      (wiringSurfaceModel W).outgoing ((wiringSurfaceModel W).nextCorner ⟨f, k⟩) =
        (wiringSurfaceModel W).outgoing ⟨f, finRotate ((wiringSurfaceModel W).sides f) k⟩ :=
    fun k ↦ by rw [(wiringSurfaceModel W).nextCorner_def]
  have hs_out : ∀ k : Fin ((wiringSurfaceModel W).sides f),
      geomEdgeLine W ((wiringSurfaceModel W).side f k).1 =
        geomEdgeLine W ((wiringSurfaceModel W).outgoing ⟨f, k⟩).1 :=
    fun k ↦ congrArg (fun d : WiringDart W ↦ geomEdgeLine W d.1)
      ((wiringSurfaceModel W).outgoing_def ⟨f, k⟩).symm
  have h12 : i ≠ j₂ := by
    intro h
    apply corner_geomEdgeLine_ne W ⟨f, j₂⟩
    have heq : (finRotate ((wiringSurfaceModel W).sides f)).symm j₂ = i :=
      Equiv.symm_apply_apply _ _
    rw [hinc j₂, heq, h]
  have h13 : i ≠ j₃ := by
    intro h
    apply corner_geomEdgeLine_ne W ⟨f, i⟩
    have heq : (finRotate ((wiringSurfaceModel W).sides f)).symm i = j₃ := rfl
    rw [hinc i, heq, ← h]
  have h23 : j₂ ≠ j₃ := by
    intro h
    apply corner_geomEdgeLine_ne W ⟨f, j₃⟩
    have heq : (finRotate ((wiringSurfaceModel W).sides f)).symm j₃ = j₂ := by
      rw [← hj₃_eq, Equiv.symm_apply_apply]
    rw [hinc j₃, heq, h]
  refine ⟨fun h ↦ h12 (face_geomEdgeLine_inj W f ?_),
    fun h ↦ h13 (face_geomEdgeLine_inj W f ?_),
    fun h ↦ h23 (face_geomEdgeLine_inj W f ?_)⟩
  · rw [hs_out i, hs_out j₂, ← hout_next i]; exact h
  · rw [hs_out i, hs_out j₃, ← hinc i]; exact h
  · rw [hs_out j₂, hs_out j₃, ← hout_next i, ← hinc i]; exact h

private lemma opp_triangle_data {n : ℕ} (W : WiringDiagram n)
    {c : (wiringSurfaceModel W).Corner}
    (hc' : (wiringSurfaceModel W).sides (oppCorner W c).1 = 3) :
    ∃ (η : ((wiringSurfaceModel W).vertexLink
          ((wiringSurfaceModel W).graph.src ((wiringSurfaceModel W).outgoing c))).E)
        (eᵥ fₑ : WiringDart W) (w : W.VertexIndex),
      η.1.1.1 = (oppCorner W c).1 ∧
        ((wiringSurfaceModel W).vertexLink
          ((wiringSurfaceModel W).graph.src ((wiringSurfaceModel W).outgoing c))).src η =
          ⟨(wiringSurfaceModel W).outgoing c, rfl⟩ ∧
        (((wiringSurfaceModel W).vertexLink
          ((wiringSurfaceModel W).graph.src ((wiringSurfaceModel W).outgoing c))).tgt η).1 = eᵥ ∧
        (wiringSurfaceModel W).graph.src eᵥ =
          (wiringSurfaceModel W).graph.src ((wiringSurfaceModel W).outgoing c) ∧
        (wiringSurfaceModel W).graph.tgt eᵥ = w ∧
        (wiringSurfaceModel W).graph.src fₑ =
          (wiringSurfaceModel W).graph.tgt ((wiringSurfaceModel W).outgoing c) ∧
        (wiringSurfaceModel W).graph.tgt fₑ = w ∧
        geomEdgeLine W eᵥ.1 ≠ geomEdgeLine W ((wiringSurfaceModel W).outgoing c).1 ∧
        geomEdgeLine W fₑ.1 ≠ geomEdgeLine W ((wiringSurfaceModel W).outgoing c).1 ∧
        geomEdgeLine W fₑ.1 ≠ geomEdgeLine W eᵥ.1 := by
  let S := wiringSurfaceModel W
  let c' := oppCorner W c
  let v := S.graph.src (S.outgoing c)
  let u := S.graph.tgt (S.outgoing c)
  have hend : ({S.graph.src (S.outgoing c'), S.graph.tgt (S.outgoing c')} : Set W.VertexIndex) =
      {v, u} := oppCorner_endpoints_eq W c
  have hsrc_mem : S.graph.src (S.outgoing c') ∈ ({v, u} : Set W.VertexIndex) := by
    rw [← hend]; exact Set.mem_insert _ _
  have htgt_mem : S.graph.tgt (S.outgoing c') ∈ ({v, u} : Set W.VertexIndex) := by
    rw [← hend]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hline_all := triangle_corner_lines_pairwise_ne W hc'
  have hc'_g : (S.outgoing c').1 = (S.outgoing c).1 := oppCorner_geomEdge W c
  rcases Set.mem_insert_iff.mp hsrc_mem with hv_eq | hu_eq
  · have hu_eq' : S.graph.tgt (S.outgoing c') = u := by
      rcases Set.mem_insert_iff.mp htgt_mem with h | h
      · exact False.elim (wiringSrc_ne_wiringTgt W (S.outgoing c') (hv_eq.trans h.symm))
      · exact Set.mem_singleton_iff.mp h
    have hkv : S.cornerVertex c' = v := by rw [← S.src_outgoing c', hv_eq]
    let η : (S.vertexLink v).E := (⟨c', hkv⟩, true)
    let eᵥ : WiringDart W := S.graph.rev (S.incoming c')
    let fₑ : WiringDart W := S.outgoing (S.nextCorner c')
    let w : W.VertexIndex := S.cornerVertex (S.prevCorner c')
    have hη_src : (S.vertexLink v).src η = ⟨S.outgoing c, rfl⟩ := by
      apply Subtype.ext
      dsimp only [η]
      rw [S.vertexLink_src_true]
      exact dart_unique_of_geomEdge_src W hc'_g hv_eq
    have hη_tgt : ((S.vertexLink v).tgt η).1 = eᵥ := by
      rw [S.vertexLink_tgt]
      change ((S.vertexLink v).src (⟨c', hkv⟩, false)).1 = eᵥ
      rw [S.vertexLink_src_false]
    have heᵥ_src : S.graph.src eᵥ = v := by rw [S.graph.src_rev, S.tgt_incoming, hkv]
    have heᵥ_tgt : S.graph.tgt eᵥ = w := by
      rw [S.graph.tgt_rev, S.incoming_eq_outgoing_prevCorner, S.src_outgoing]
    have hfₑ_src : S.graph.src fₑ = u := by rw [S.src_outgoing, ← S.tgt_outgoing c', hu_eq']
    have hfₑ_tgt : S.graph.tgt fₑ = w := by
      rw [S.tgt_outgoing, nextCorner_nextCorner_eq_prevCorner W hc']
    refine ⟨η, eᵥ, fₑ, w, rfl, hη_src, hη_tgt, heᵥ_src, heᵥ_tgt, hfₑ_src, hfₑ_tgt, ?_, ?_, ?_⟩
    · have hne := hline_all.2.1; rw [hc'_g] at hne; exact hne.symm
    · have hne := hline_all.1; rw [hc'_g] at hne; exact hne.symm
    · exact hline_all.2.2
  · have hu_eq' : S.graph.src (S.outgoing c') = u := Set.mem_singleton_iff.mp hu_eq
    have hv_eq' : S.graph.tgt (S.outgoing c') = v := by
      rcases Set.mem_insert_iff.mp htgt_mem with h | h
      · exact h
      · exact False.elim (wiringSrc_ne_wiringTgt W (S.outgoing c')
          (hu_eq'.trans (Set.mem_singleton_iff.mp h).symm))
    let k := S.nextCorner c'
    have hk_face : k.1 = c'.1 := S.nextCorner_fst c'
    have hkv : S.cornerVertex k = v := by dsimp only [k]; rw [← S.tgt_outgoing c', hv_eq']
    let η : (S.vertexLink v).E := (⟨k, hkv⟩, false)
    let eᵥ : WiringDart W := S.outgoing k
    let fₑ : WiringDart W := S.graph.rev (S.incoming c')
    let w : W.VertexIndex := S.cornerVertex (S.prevCorner c')
    have hη_src : (S.vertexLink v).src η = ⟨S.outgoing c, rfl⟩ := by
      apply Subtype.ext
      dsimp only [η]
      rw [S.vertexLink_src_false, S.incoming_nextCorner]
      refine dart_unique_of_geomEdge_src W hc'_g ?_
      rw [S.graph.src_rev, hv_eq']
    have hη_tgt : ((S.vertexLink v).tgt η).1 = eᵥ := by
      rw [S.vertexLink_tgt]
      change ((S.vertexLink v).src (⟨k, hkv⟩, true)).1 = eᵥ
      rw [S.vertexLink_src_true]
    have heᵥ_src : S.graph.src eᵥ = v := by rw [S.src_outgoing, hkv]
    have heᵥ_tgt : S.graph.tgt eᵥ = w := by
      rw [S.tgt_outgoing, nextCorner_nextCorner_eq_prevCorner W hc']
    have hfₑ_src : S.graph.src fₑ = u := by
      rw [S.graph.src_rev, S.tgt_incoming, ← S.src_outgoing c', hu_eq']
    have hfₑ_tgt : S.graph.tgt fₑ = w := by
      rw [S.graph.tgt_rev, S.incoming_eq_outgoing_prevCorner, S.src_outgoing]
    refine ⟨η, eᵥ, fₑ, w, hk_face, hη_src, hη_tgt, heᵥ_src, heᵥ_tgt, hfₑ_src, hfₑ_tgt, ?_, ?_, ?_⟩
    · have hne := hline_all.1; rw [hc'_g] at hne; exact hne.symm
    · have hne := hline_all.2.1; rw [hc'_g] at hne
      change geomEdgeLine W (S.incoming c').1 ≠ geomEdgeLine W (S.outgoing c).1
      exact hne.symm
    · change geomEdgeLine W (S.incoming c').1 ≠ geomEdgeLine W (S.outgoing k).1
      exact hline_all.2.2.symm

end LocalConfigurationHelpers

section DoubleTriangleEdge

/-- **Double-triangle edge multiplicity lemma**: in the surface model `S = wiringSurfaceModel W`
of a projective wiring diagram on `n ≥ 4` wires with all multiplicities at most `n - 2`, if `c₁`
and `oppCorner W c₁` both belong to triangular faces and `src (outgoing c₁)` has multiplicity `2`,
then `tgt (outgoing c₁)` has multiplicity at least `3`. -/
theorem three_le_lineMultiplicity_of_both_triangles {n : ℕ} (W : WiringDiagram n)
    (hn : 4 ≤ n)
    (hmax : ∀ v : (wiringSurfaceModel W).graph.V, (wiringSurfaceModel W).lineMultiplicity v ≤ n - 2)
    {c₁ : (wiringSurfaceModel W).Corner}
    (hc₁ : (wiringSurfaceModel W).sides c₁.1 = 3)
    (hc₂ : (wiringSurfaceModel W).sides (oppCorner W c₁).1 = 3)
    (hmul : (wiringSurfaceModel W).lineMultiplicity
      ((wiringSurfaceModel W).graph.src ((wiringSurfaceModel W).outgoing c₁)) = 2) :
    3 ≤ (wiringSurfaceModel W).lineMultiplicity
      ((wiringSurfaceModel W).graph.tgt ((wiringSurfaceModel W).outgoing c₁)) := by
  classical
  let S := wiringSurfaceModel W
  let v := S.graph.src (S.outgoing c₁)
  let u := S.graph.tgt (S.outgoing c₁)
  let a := geomEdgeLine W (S.outgoing c₁).1
  have hvc₁ : S.cornerVertex c₁ = v := (S.src_outgoing c₁).symm
  let η₁ : (S.vertexLink v).E := (⟨c₁, hvc₁⟩, true)
  let e₁ : WiringDart W := S.graph.rev (S.incoming c₁)
  let f₁ : WiringDart W := S.outgoing (S.nextCorner c₁)
  let w₁ : W.VertexIndex := S.cornerVertex (S.prevCorner c₁)
  have h1_lines := triangle_corner_lines_pairwise_ne W hc₁
  have hb₁a : geomEdgeLine W e₁.1 ≠ a := h1_lines.2.1.symm
  have hL₁a : geomEdgeLine W f₁.1 ≠ a := h1_lines.1.symm
  have hL₁b₁ : geomEdgeLine W f₁.1 ≠ geomEdgeLine W e₁.1 := h1_lines.2.2
  have he₁_src : S.graph.src e₁ = v := by rw [S.graph.src_rev, S.tgt_incoming, hvc₁]
  have he₁_tgt : S.graph.tgt e₁ = w₁ := by
    rw [S.graph.tgt_rev, S.incoming_eq_outgoing_prevCorner, S.src_outgoing]
  have hf₁_src : S.graph.src f₁ = u := by rw [S.src_outgoing, ← S.tgt_outgoing c₁]
  have hf₁_tgt : S.graph.tgt f₁ = w₁ := by
    rw [S.tgt_outgoing, nextCorner_nextCorner_eq_prevCorner W hc₁]
  obtain ⟨η₂, e₂, f₂, w₂, hη₂_face, hη₂_src, hη₂_tgt, he₂_src, he₂_tgt, hf₂_src, hf₂_tgt,
    hb₂a, hL₂a, _⟩ := opp_triangle_data W hc₂
  let d₀_V : (S.vertexLink v).V := ⟨S.outgoing c₁, rfl⟩
  let e₁_V : (S.vertexLink v).V := ⟨e₁, he₁_src⟩
  let e₂_V : (S.vertexLink v).V := ⟨e₂, he₂_src⟩
  have hη₁_src : (S.vertexLink v).src η₁ = d₀_V := by
    apply Subtype.ext; dsimp only [d₀_V, η₁]; exact S.vertexLink_src_true ⟨c₁, hvc₁⟩
  have hη₁_tgt : (S.vertexLink v).tgt η₁ = e₁_V := by
    apply Subtype.ext; dsimp only [e₁_V]
    rw [S.vertexLink_tgt]
    change ((S.vertexLink v).src (⟨c₁, hvc₁⟩, false)).1 = e₁
    rw [S.vertexLink_src_false]
  have hη₂_tgt' : (S.vertexLink v).tgt η₂ = e₂_V := Subtype.ext hη₂_tgt
  have hη_ne : η₁ ≠ η₂ := fun h ↦ by
    have hf_eq : η₁.1.1.1 = η₂.1.1.1 := congrArg (fun x ↦ x.1.1.1) h
    rw [hη₂_face] at hf_eq
    exact oppCorner_face_ne W c₁ hf_eq.symm
  have hb₁₂ : geomEdgeLine W e₁.1 = geomEdgeLine W e₂.1 := by
    have hva : (W.vertexEquiv v).1 ∈ (W.lineEquiv a).1 :=
      mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_src W rfl)
    have hvb₁ : (W.vertexEquiv v).1 ∈ (W.lineEquiv (geomEdgeLine W e₁.1)).1 :=
      mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_src W he₁_src)
    have hvb₂ : (W.vertexEquiv v).1 ∈ (W.lineEquiv (geomEdgeLine W e₂.1)).1 :=
      mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_src W he₂_src)
    rcases mem_lineEquiv_eq_or_of_mult_two W hmul hb₁a.symm hva hvb₁ hvb₂ with h | h
    · exact False.elim (hb₂a h)
    · exact h.symm
  have he_geom_ne : e₁.1 ≠ e₂.1 := by
    intro hgeom
    have he_eq : e₁ = e₂ := dart_unique_of_geomEdge_src W hgeom (he₁_src.trans he₂_src.symm)
    have he_V_eq : e₁_V = e₂_V := Subtype.ext he_eq
    have hd₀_ne_e₁ : d₀_V ≠ e₁_V := fun h ↦
      hb₁a (congrArg (fun x : (S.vertexLink v).V ↦ geomEdgeLine W x.1.1) h).symm
    let : Fintype ((S.vertexLink v).E) := Fintype.ofFinite _
    let : Fintype ((S.vertexLink v).V) := @Fintype.ofFinite _ Subtype.finite
    have hpair_d₀ := vertexLink_pair_eq_filter W hη_ne hη₁_src hη₂_src
    have hpair_e₁ := vertexLink_pair_eq_filter W
      (fun h ↦ hη_ne ((S.vertexLink v).rev_injective h))
      (((S.vertexLink v).src_rev _).trans hη₁_tgt)
      (((S.vertexLink v).src_rev _).trans (hη₂_tgt'.trans he_V_eq.symm))
    have hreach : ∀ y : (S.vertexLink v).V, Nonempty ((S.vertexLink v).Path d₀_V y) →
        y = d₀_V ∨ y = e₁_V := by
      intro y ⟨p⟩
      induction p with
      | nil => exact Or.inl rfl
      | @cons b c _ step ih =>
        rcases ih with rfl | rfl
        · right
          have hmem : step.1 ∈ ({η₁, η₂} : Finset (S.vertexLink v).E) :=
            hpair_d₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, step.2.1⟩
          rcases Finset.mem_insert.mp hmem with h | h
          · rw [← step.2.2, h]; exact hη₁_tgt
          · rw [← step.2.2, Finset.mem_singleton.mp h]; exact hη₂_tgt'.trans he_V_eq.symm
        · left
          have hmem : step.1 ∈ ({(S.vertexLink v).rev η₁,
              (S.vertexLink v).rev η₂} : Finset (S.vertexLink v).E) :=
            hpair_e₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, step.2.1⟩
          rcases Finset.mem_insert.mp hmem with h | h
          · rw [← step.2.2, h, (S.vertexLink v).tgt_rev]; exact hη₁_src
          · rw [← step.2.2, Finset.mem_singleton.mp h, (S.vertexLink v).tgt_rev]; exact hη₂_src
    have hconn := ((S.hasSurfaceLink_iff v).mp (S.hasSurfaceLink v)).2.1
    have hpre := (TauCeti.SerreGraph.connected_iff (S.vertexLink v)).mp hconn |>.2
    have hsubV : (Finset.univ : Finset (S.vertexLink v).V) ⊆ {d₀_V, e₁_V} := by
      intro y _
      rcases hreach y ((TauCeti.SerreGraph.preconnected_iff _).mp hpre d₀_V y) with rfl | rfl <;>
        simp
    have hV4 : (Finset.univ : Finset (S.vertexLink v).V).card = 4 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      change Nat.card {e : S.graph.E // S.graph.src e = v} = 4
      rw [← S.graph.vertexDegree_def v]
      change (wiringSurfaceModel W).graph.vertexDegree v = 4
      rw [← TauCeti.SurfaceModel.two_mul_lineMultiplicity
        (isProjectiveArrangementCellulation_wiringSurfaceModel W) v,
        show (wiringSurfaceModel W).lineMultiplicity v = 2 from hmul]
    have hle2 := (Finset.card_le_card hsubV).trans Finset.card_le_two
    omega
  have hw_ne : w₁ ≠ w₂ := by
    intro hw
    subst hw
    have hvw₁ : v ≠ w₁ := by rw [← he₁_src, ← he₁_tgt]; exact wiringSrc_ne_wiringTgt W e₁
    have hge_n : n ≤ S.lineMultiplicity w₁ :=
      exists_high_multiplicity_of_two_cycle_on_line W hvw₁ he_geom_ne rfl hb₁₂.symm
        (incident_geomEdge_of_dart_src W he₁_src) (incident_geomEdge_of_dart_tgt W he₁_tgt)
        (incident_geomEdge_of_dart_src W he₂_src) (incident_geomEdge_of_dart_tgt W he₂_tgt) hmul
    have hmax_w := hmax w₁
    change S.lineMultiplicity w₁ ≤ n - 2 at hmax_w
    omega
  have hL_ne : geomEdgeLine W f₁.1 ≠ geomEdgeLine W f₂.1 := by
    intro hL
    have hw₁_L := mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_tgt W hf₁_tgt)
    have hw₂_L := hL ▸ mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_tgt W hf₂_tgt)
    have hw₁_b := mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_tgt W he₁_tgt)
    have hw₂_b := hb₁₂ ▸ mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_tgt W he₂_tgt)
    exact hw_ne (eq_of_mem_two_lines W hL₁b₁ hw₁_L hw₁_b hw₂_L hw₂_b)
  exact mem_lineEquiv_insert_three_le W hL₁a.symm hL₂a.symm hL_ne
    (mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_tgt W rfl))
    (mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_src W hf₁_src))
    (mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_src W hf₂_src))

end DoubleTriangleEdge

section QuadOppositeTriangles

private lemma quad_indices_distinct {n : ℕ} (W : WiringDiagram n)
    {Q : (wiringSurfaceModel W).Face} (hQ : (wiringSurfaceModel W).sides Q = 4)
    (i₀ : Fin ((wiringSurfaceModel W).sides Q)) :
    i₀ ≠ finRotate ((wiringSurfaceModel W).sides Q) i₀ ∧
      i₀ ≠ finRotate ((wiringSurfaceModel W).sides Q)
        (finRotate ((wiringSurfaceModel W).sides Q) i₀) ∧
      i₀ ≠ finRotate ((wiringSurfaceModel W).sides Q)
        (finRotate ((wiringSurfaceModel W).sides Q)
          (finRotate ((wiringSurfaceModel W).sides Q) i₀)) ∧
      finRotate ((wiringSurfaceModel W).sides Q) i₀ ≠
        finRotate ((wiringSurfaceModel W).sides Q)
          (finRotate ((wiringSurfaceModel W).sides Q) i₀) ∧
      finRotate ((wiringSurfaceModel W).sides Q) i₀ ≠
        finRotate ((wiringSurfaceModel W).sides Q)
          (finRotate ((wiringSurfaceModel W).sides Q)
            (finRotate ((wiringSurfaceModel W).sides Q) i₀)) ∧
      finRotate ((wiringSurfaceModel W).sides Q)
          (finRotate ((wiringSurfaceModel W).sides Q) i₀) ≠
        finRotate ((wiringSurfaceModel W).sides Q)
          (finRotate ((wiringSurfaceModel W).sides Q)
            (finRotate ((wiringSurfaceModel W).sides Q) i₀)) ∧
      finRotate ((wiringSurfaceModel W).sides Q)
        (finRotate ((wiringSurfaceModel W).sides Q)
          (finRotate ((wiringSurfaceModel W).sides Q)
            (finRotate ((wiringSurfaceModel W).sides Q) i₀))) = i₀ := by
  have : NeZero ((wiringSurfaceModel W).sides Q) := ⟨by omega⟩
  have hrot : ∀ a : Fin ((wiringSurfaceModel W).sides Q),
      (finRotate ((wiringSurfaceModel W).sides Q) a).val = (a.val + 1) % 4 := by
    intro a
    rw [Fin.coe_finRotate_eq_ite]
    have ha : a.val < 4 := hQ ▸ a.isLt
    split_ifs <;> omega
  have hi₀ : i₀.val < 4 := hQ ▸ i₀.isLt
  have hi₁ := hrot i₀
  have hi₂ := hrot (finRotate ((wiringSurfaceModel W).sides Q) i₀)
  have hi₃ := hrot (finRotate ((wiringSurfaceModel W).sides Q)
    (finRotate ((wiringSurfaceModel W).sides Q) i₀))
  have hi₄ := hrot (finRotate ((wiringSurfaceModel W).sides Q)
    (finRotate ((wiringSurfaceModel W).sides Q)
      (finRotate ((wiringSurfaceModel W).sides Q) i₀)))
  refine ⟨fun h ↦ by have := congrArg Fin.val h; omega,
    fun h ↦ by have := congrArg Fin.val h; omega,
    fun h ↦ by have := congrArg Fin.val h; omega,
    fun h ↦ by have := congrArg Fin.val h; omega,
    fun h ↦ by have := congrArg Fin.val h; omega,
    fun h ↦ by have := congrArg Fin.val h; omega,
    Fin.ext (by omega)⟩

/-- **Quadrilateral opposite-triangle prohibition (Part 1)**: if a quadrilateral face `Q` of
`wiringSurfaceModel W` (`sides Q = 4`) has all four boundary vertices of multiplicity `2`, and
all vertices of `wiringSurfaceModel W` have multiplicity at most `n - 2`, then the faces opposite
two opposite edges `i₀` and `nextCorner (nextCorner ⟨Q, i₀⟩)` of `Q` cannot both be triangles. -/
theorem not_both_opposite_triangles_of_quad_all_two {n : ℕ} (W : WiringDiagram n)
    (hmax : ∀ v : (wiringSurfaceModel W).graph.V, (wiringSurfaceModel W).lineMultiplicity v ≤ n - 2)
    {Q : (wiringSurfaceModel W).Face} (hQ : (wiringSurfaceModel W).sides Q = 4)
    (hall : ∀ i : Fin ((wiringSurfaceModel W).sides Q),
      (wiringSurfaceModel W).lineMultiplicity ((wiringSurfaceModel W).cornerVertex ⟨Q, i⟩) = 2)
    {i₀ : Fin ((wiringSurfaceModel W).sides Q)} :
    ¬ ((wiringSurfaceModel W).sides (oppCorner W ⟨Q, i₀⟩).1 = 3 ∧
      (wiringSurfaceModel W).sides
        (oppCorner W ((wiringSurfaceModel W).nextCorner
          ((wiringSurfaceModel W).nextCorner ⟨Q, i₀⟩))).1 = 3) := by
  rintro ⟨hT₀, hT₂⟩
  let : DecidableEq W.VertexIndex := instDecidableEqVertexIndex
  let S := wiringSurfaceModel W
  let i₁ := finRotate (S.sides Q) i₀
  let i₂ := finRotate (S.sides Q) i₁
  let i₃ := finRotate (S.sides Q) i₂
  obtain ⟨h01, _, h03, h12, h13, h23, hi₃4⟩ := quad_indices_distinct W hQ i₀
  let c₀ : S.Corner := ⟨Q, i₀⟩
  let c₁ : S.Corner := ⟨Q, i₁⟩
  let c₂ : S.Corner := ⟨Q, i₂⟩
  let c₃ : S.Corner := ⟨Q, i₃⟩
  have hnc₀ : S.nextCorner c₀ = c₁ := S.nextCorner_def c₀
  have hnc₁ : S.nextCorner c₁ = c₂ := S.nextCorner_def c₁
  have hnc₂ : S.nextCorner c₂ = c₃ := S.nextCorner_def c₂
  have hnc₃ : S.nextCorner c₃ = c₀ := (S.nextCorner_def c₃).trans (congrArg (Sigma.mk Q) hi₃4)
  rw [show S.nextCorner (S.nextCorner c₀) = c₂ by rw [hnc₀, hnc₁]] at hT₂
  let v₀ : W.VertexIndex := S.cornerVertex c₀
  let v₁ : W.VertexIndex := S.cornerVertex c₁
  let v₂ : W.VertexIndex := S.cornerVertex c₂
  let v₃ : W.VertexIndex := S.cornerVertex c₃
  have hv₀_mul : S.lineMultiplicity v₀ = 2 := hall i₀
  have hv₁_mul : S.lineMultiplicity v₁ = 2 := hall i₁
  have hv₂_mul : S.lineMultiplicity v₂ = 2 := hall i₂
  have hv₃_mul : S.lineMultiplicity v₃ = 2 := hall i₃
  let g₀ := S.outgoing c₀
  let g₁ := S.outgoing c₁
  let g₂ := S.outgoing c₂
  let g₃ := S.outgoing c₃
  let a₀ := geomEdgeLine W g₀.1
  let a₁ := geomEdgeLine W g₁.1
  let a₂ := geomEdgeLine W g₂.1
  let a₃ := geomEdgeLine W g₃.1
  have ha₀₁ : a₀ ≠ a₁ := fun h ↦ by
    apply h01 (face_geomEdgeLine_inj W Q ?_)
    change geomEdgeLine W g₀.1 = geomEdgeLine W g₁.1 at h
    dsimp only [g₀, g₁] at h
    rw [S.outgoing_def, S.outgoing_def] at h
    exact h
  have ha₀₃ : a₀ ≠ a₃ := fun h ↦ by
    apply h03 (face_geomEdgeLine_inj W Q ?_)
    change geomEdgeLine W g₀.1 = geomEdgeLine W g₃.1 at h
    dsimp only [g₀, g₃] at h
    rw [S.outgoing_def, S.outgoing_def] at h
    exact h
  have ha₁₂ : a₁ ≠ a₂ := fun h ↦ by
    apply h12 (face_geomEdgeLine_inj W Q ?_)
    change geomEdgeLine W g₁.1 = geomEdgeLine W g₂.1 at h
    dsimp only [g₁, g₂] at h
    rw [S.outgoing_def, S.outgoing_def] at h
    exact h
  have ha₁₃ : a₁ ≠ a₃ := fun h ↦ by
    apply h13 (face_geomEdgeLine_inj W Q ?_)
    change geomEdgeLine W g₁.1 = geomEdgeLine W g₃.1 at h
    dsimp only [g₁, g₃] at h
    rw [S.outgoing_def, S.outgoing_def] at h
    exact h
  have ha₂₃ : a₂ ≠ a₃ := fun h ↦ by
    apply h23 (face_geomEdgeLine_inj W Q ?_)
    change geomEdgeLine W g₂.1 = geomEdgeLine W g₃.1 at h
    dsimp only [g₂, g₃] at h
    rw [S.outgoing_def, S.outgoing_def] at h
    exact h
  have hg₀_src : S.graph.src g₀ = v₀ := S.src_outgoing c₀
  have hg₀_tgt : S.graph.tgt g₀ = v₁ := (S.tgt_outgoing c₀).trans (congrArg S.cornerVertex hnc₀)
  have hg₁_src : S.graph.src g₁ = v₁ := S.src_outgoing c₁
  have hg₁_tgt : S.graph.tgt g₁ = v₂ := (S.tgt_outgoing c₁).trans (congrArg S.cornerVertex hnc₁)
  have hg₂_src : S.graph.src g₂ = v₂ := S.src_outgoing c₂
  have hg₂_tgt : S.graph.tgt g₂ = v₃ := (S.tgt_outgoing c₂).trans (congrArg S.cornerVertex hnc₂)
  have hg₃_src : S.graph.src g₃ = v₃ := S.src_outgoing c₃
  have hg₃_tgt : S.graph.tgt g₃ = v₀ := (S.tgt_outgoing c₃).trans (congrArg S.cornerVertex hnc₃)
  have hv₀₁ : v₀ ≠ v₁ := by rw [← hg₀_src, ← hg₀_tgt]; exact wiringSrc_ne_wiringTgt W g₀
  have hv₁₂ : v₁ ≠ v₂ := by rw [← hg₁_src, ← hg₁_tgt]; exact wiringSrc_ne_wiringTgt W g₁
  have hv₂₃ : v₂ ≠ v₃ := by rw [← hg₂_src, ← hg₂_tgt]; exact wiringSrc_ne_wiringTgt W g₂
  have hv₀_a₀ := mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_src W hg₀_src)
  have hv₀_a₃ := mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_tgt W hg₃_tgt)
  have hv₁_a₀ := mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_tgt W hg₀_tgt)
  have hv₁_a₁ := mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_src W hg₁_src)
  have hv₂_a₁ := mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_tgt W hg₁_tgt)
  have hv₂_a₂ := mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_src W hg₂_src)
  have hv₃_a₂ := mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_tgt W hg₂_tgt)
  have hv₃_a₃ := mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_src W hg₃_src)
  obtain ⟨_, e₀, f₀, X₀, _, _, _, he₀_src, he₀_tgt, hf₀_src, hf₀_tgt, he₀_line, hf₀_line, _⟩ :=
    opp_triangle_data W hT₀
  obtain ⟨_, e₂, f₂, X₂, _, _, _, he₂_src, he₂_tgt, hf₂_src, hf₂_tgt, he₂_line, hf₂_line, _⟩ :=
    opp_triangle_data W hT₂
  rw [hg₀_src] at he₀_src; rw [hg₀_tgt] at hf₀_src
  rw [hg₂_src] at he₂_src; rw [hg₂_tgt] at hf₂_src
  have he₀_a₃ : geomEdgeLine W e₀.1 = a₃ := by
    have hv₀_e := mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_src W he₀_src)
    rcases mem_lineEquiv_eq_or_of_mult_two W hv₀_mul ha₀₃ hv₀_a₀ hv₀_a₃ hv₀_e with h | h
    · exact False.elim (he₀_line h)
    · exact h
  have hf₀_a₁ : geomEdgeLine W f₀.1 = a₁ := by
    have hv₁_f := mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_src W hf₀_src)
    rcases mem_lineEquiv_eq_or_of_mult_two W hv₁_mul ha₀₁ hv₁_a₀ hv₁_a₁ hv₁_f with h | h
    · exact False.elim (hf₀_line h)
    · exact h
  have he₂_a₁ : geomEdgeLine W e₂.1 = a₁ := by
    have hv₂_e := mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_src W he₂_src)
    rcases mem_lineEquiv_eq_or_of_mult_two W hv₂_mul ha₁₂.symm hv₂_a₂ hv₂_a₁ hv₂_e with h | h
    · exact False.elim (he₂_line h)
    · exact h
  have hf₂_a₃ : geomEdgeLine W f₂.1 = a₃ := by
    have hv₃_f := mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_src W hf₂_src)
    rcases mem_lineEquiv_eq_or_of_mult_two W hv₃_mul ha₂₃ hv₃_a₂ hv₃_a₃ hv₃_f with h | h
    · exact False.elim (hf₂_line h)
    · exact h
  have hX₀_a₃ := he₀_a₃ ▸ mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_tgt W he₀_tgt)
  have hX₀_a₁ := hf₀_a₁ ▸ mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_tgt W hf₀_tgt)
  have hX₂_a₁ := he₂_a₁ ▸ mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_tgt W he₂_tgt)
  have hX₂_a₃ := hf₂_a₃ ▸ mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_tgt W hf₂_tgt)
  have hX_eq : X₀ = X₂ := eq_of_mem_two_lines W ha₁₃ hX₀_a₁ hX₀_a₃ hX₂_a₁ hX₂_a₃
  subst hX_eq
  have hXv₁ : X₀ ≠ v₁ := fun h ↦ by
    rw [h] at hX₀_a₃
    exact hv₀₁ (eq_of_mem_two_lines W ha₀₃ hv₀_a₀ hv₀_a₃ hv₁_a₀ hX₀_a₃)
  have hXv₂ : X₀ ≠ v₂ := fun h ↦ by
    rw [h] at hX₀_a₃
    exact hv₂₃ (eq_of_mem_two_lines W ha₂₃ hv₂_a₂ hX₀_a₃ hv₃_a₂ hv₃_a₃)
  have hnot_mem : ∀ (d : WiringDart W) (u w : W.VertexIndex),
      S.graph.src d = u → S.graph.tgt d = w → ∀ z, geomEdgeIncident W d.1 z → z = u ∨ z = w := by
    rintro ⟨g, b⟩ u w hsu htw z hz
    rcases (geomEdgeIncident_iff W g z).mp hz with h | h <;> cases b
    · exact Or.inr (htw ▸ h.symm)
    · exact Or.inl (hsu ▸ h.symm)
    · exact Or.inl (hsu ▸ h.symm)
    · exact Or.inr (htw ▸ h.symm)
  have hg₁_ne_f₀ : g₁.1 ≠ f₀.1 := fun h ↦ by
    rcases hnot_mem g₁ v₁ v₂ hg₁_src hg₁_tgt X₀
        (h ▸ incident_geomEdge_of_dart_tgt W hf₀_tgt) with h1 | h2
    · exact hXv₁ h1
    · exact hXv₂ h2
  have hg₁_ne_e₂ : g₁.1 ≠ e₂.1 := fun h ↦ by
    rcases hnot_mem g₁ v₁ v₂ hg₁_src hg₁_tgt X₀
        (h ▸ incident_geomEdge_of_dart_tgt W he₂_tgt) with h1 | h2
    · exact hXv₁ h1
    · exact hXv₂ h2
  have hf₀_ne_e₂ : f₀.1 ≠ e₂.1 := fun h ↦ by
    rcases hnot_mem e₂ v₂ X₀ he₂_src he₂_tgt v₁
        (h ▸ incident_geomEdge_of_dart_src W hf₀_src) with h1 | h2
    · exact hv₁₂ h1
    · exact hXv₁ h2.symm
  let E₀ : Finset (WiringGeomEdge W) := {g₁.1, f₀.1, e₂.1}
  have hE₀_line : ∀ g ∈ E₀, geomEdgeLine W g = a₁ ∧
      wiringSegSrc W g ∈ ({v₁, v₂, X₀} : Finset W.VertexIndex) ∧
      wiringSegTgt W g ∈ ({v₁, v₂, X₀} : Finset W.VertexIndex) := by
    have hpair : ∀ (d : WiringDart W) (u w : W.VertexIndex),
        S.graph.src d = u → S.graph.tgt d = w →
        u ∈ ({v₁, v₂, X₀} : Finset W.VertexIndex) →
        w ∈ ({v₁, v₂, X₀} : Finset W.VertexIndex) →
        wiringSegSrc W d.1 ∈ ({v₁, v₂, X₀} : Finset W.VertexIndex) ∧
          wiringSegTgt W d.1 ∈ ({v₁, v₂, X₀} : Finset W.VertexIndex) := by
      rintro ⟨g, b⟩ u w hsu htw hu hw
      cases b
      · change wiringSegTgt W g = u at hsu
        change wiringSegSrc W g = w at htw
        exact ⟨htw ▸ hw, hsu ▸ hu⟩
      · change wiringSegSrc W g = u at hsu
        change wiringSegTgt W g = w at htw
        exact ⟨hsu ▸ hu, htw ▸ hw⟩
    intro g hg
    simp only [E₀, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨rfl, hpair g₁ v₁ v₂ hg₁_src hg₁_tgt
        (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
    · exact ⟨hf₀_a₁, hpair f₀ v₁ X₀ hf₀_src hf₀_tgt
        (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
    · exact ⟨he₂_a₁, hpair e₂ v₂ X₀ he₂_src he₂_tgt
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
  have htwo_sub : ∀ {x : W.VertexIndex} {e₁' e₂' : WiringGeomEdge W},
      e₁' ≠ e₂' → e₁' ∈ E₀ → e₂' ∈ E₀ →
      geomEdgeIncident W e₁' x → geomEdgeIncident W e₂' x →
      2 ≤ (E₀.filter (fun g ↦ geomEdgeIncident W g x)).card := by
    intro x e₁' e₂' hne h1 h2 hi1 hi2
    have hsub : ({e₁', e₂'} : Finset (WiringGeomEdge W)) ⊆
        E₀.filter (fun g ↦ geomEdgeIncident W g x) := by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg'
      · exact Finset.mem_filter.mpr ⟨h1, hi1⟩
      · obtain rfl := Finset.mem_singleton.mp hg'
        exact Finset.mem_filter.mpr ⟨h2, hi2⟩
    exact (Finset.card_pair hne).symm.le.trans (Finset.card_le_card hsub)
  have hv₁_two := htwo_sub hg₁_ne_f₀ (by simp [E₀]) (by simp [E₀])
    (incident_geomEdge_of_dart_src W hg₁_src) (incident_geomEdge_of_dart_src W hf₀_src)
  have hv₂_two := htwo_sub hg₁_ne_e₂ (by simp [E₀]) (by simp [E₀])
    (incident_geomEdge_of_dart_tgt W hg₁_tgt) (incident_geomEdge_of_dart_src W he₂_src)
  have hX_two := htwo_sub hf₀_ne_e₂ (by simp [E₀]) (by simp [E₀])
    (incident_geomEdge_of_dart_tgt W hf₀_tgt) (incident_geomEdge_of_dart_tgt W he₂_tgt)
  have hge := exists_high_multiplicity_of_three_cycle_on_line W a₁ v₁ v₂ X₀ E₀ hE₀_line
    hv₁_two hv₂_two hX_two hv₁_mul hv₂_mul
  have hmaxX := hmax X₀
  have h2 := W.two_le
  omega

/-- **Quadrilateral opposite-triangle prohibition (Part 2)**: at most `2` of the `4` edges of
any quadrilateral face `Q` (`sides Q = 4`) of `wiringSurfaceModel W` have a triangular opposite
face while both edge endpoints have multiplicity `2`. -/
theorem card_quad_triangle_double_edges_le_two {n : ℕ} (W : WiringDiagram n)
    (hmax : ∀ v : (wiringSurfaceModel W).graph.V, (wiringSurfaceModel W).lineMultiplicity v ≤ n - 2)
    {Q : (wiringSurfaceModel W).Face} (hQ : (wiringSurfaceModel W).sides Q = 4) :
    Nat.card {i : Fin ((wiringSurfaceModel W).sides Q) //
      (wiringSurfaceModel W).sides (oppCorner W ⟨Q, i⟩).1 = 3 ∧
      (wiringSurfaceModel W).lineMultiplicity
        ((wiringSurfaceModel W).graph.src ((wiringSurfaceModel W).outgoing ⟨Q, i⟩)) = 2 ∧
      (wiringSurfaceModel W).lineMultiplicity
        ((wiringSurfaceModel W).graph.tgt ((wiringSurfaceModel W).outgoing ⟨Q, i⟩)) = 2} ≤ 2 := by
  classical
  let S := wiringSurfaceModel W
  have hQ' : S.sides Q = 4 := hQ
  let A : Finset (Fin (S.sides Q)) := Finset.univ.filter fun i ↦
    S.sides (oppCorner W ⟨Q, i⟩).1 = 3 ∧
      S.lineMultiplicity (S.graph.src (S.outgoing ⟨Q, i⟩)) = 2 ∧
      S.lineMultiplicity (S.graph.tgt (S.outgoing ⟨Q, i⟩)) = 2
  have hcardA : Nat.card {i : Fin (S.sides Q) //
      S.sides (oppCorner W ⟨Q, i⟩).1 = 3 ∧
      S.lineMultiplicity (S.graph.src (S.outgoing ⟨Q, i⟩)) = 2 ∧
      S.lineMultiplicity (S.graph.tgt (S.outgoing ⟨Q, i⟩)) = 2} = A.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcardA]
  by_contra! hgt
  have h3 : 3 ≤ A.card := hgt
  let i₀ : Fin (S.sides Q) := ⟨0, by omega⟩
  let i₁ := finRotate (S.sides Q) i₀
  let i₂ := finRotate (S.sides Q) i₁
  let i₃ := finRotate (S.sides Q) i₂
  obtain ⟨h01, _, h03, h12, _, h23, _⟩ := quad_indices_distinct W hQ i₀
  have hcard_univ : (Finset.univ : Finset (Fin (S.sides Q))).card = 4 := by
    rw [Finset.card_fin, hQ]
  have hcover_pair : ∀ {a b : Fin (S.sides Q)}, a ≠ b → a ∈ A ∨ b ∈ A := by
    intro a b hab
    by_contra! hnot
    have hsub : A ⊆ (Finset.univ : Finset (Fin (S.sides Q))) \ {a, b} := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hnot.1 hx
      · exact hnot.2 hx
    have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({a, b} : Finset _))
    rw [Finset.card_pair hab, hcard_univ] at hsdiff
    have hle := Finset.card_le_card hsub
    omega
  have hall : ∀ j : Fin (S.sides Q), S.lineMultiplicity (S.cornerVertex ⟨Q, j⟩) = 2 := by
    intro j
    let prev_j := (finRotate (S.sides Q)).symm j
    have hne_prev : j ≠ prev_j := by
      intro h
      have h' := congrArg (finRotate (S.sides Q)) h
      rw [Equiv.apply_symm_apply] at h'
      have : NeZero (S.sides Q) := ⟨by omega⟩
      have hval := congrArg Fin.val h'
      rw [Fin.coe_finRotate_eq_ite] at hval
      have hj := j.isLt
      split_ifs at hval <;> omega
    rcases hcover_pair hne_prev with hjA | hprevA
    · have hspec := (Finset.mem_filter.mp hjA).2.2.1
      rwa [S.src_outgoing ⟨Q, j⟩] at hspec
    · have hspec := (Finset.mem_filter.mp hprevA).2.2.2
      have hnext : S.nextCorner ⟨Q, prev_j⟩ = ⟨Q, j⟩ := by
        rw [S.nextCorner_def]; dsimp only [prev_j]; rw [Equiv.apply_symm_apply]
      rwa [S.tgt_outgoing ⟨Q, prev_j⟩, hnext] at hspec
  have hex_opp : (i₀ ∈ A ∧ i₂ ∈ A) ∨ (i₁ ∈ A ∧ i₃ ∈ A) := by
    by_contra! hnot
    have hmiss₀₂ : ∃ a ∈ ({i₀, i₂} : Finset (Fin (S.sides Q))), a ∉ A := by
      by_cases h0 : i₀ ∈ A <;> [exact ⟨i₂, by simp, hnot.1 h0⟩; exact ⟨i₀, by simp, h0⟩]
    have hmiss₁₃ : ∃ b ∈ ({i₁, i₃} : Finset (Fin (S.sides Q))), b ∉ A := by
      by_cases h1 : i₁ ∈ A <;> [exact ⟨i₃, by simp, hnot.2 h1⟩; exact ⟨i₁, by simp, h1⟩]
    obtain ⟨a, ha02, haA⟩ := hmiss₀₂
    obtain ⟨b, hb13, hbA⟩ := hmiss₁₃
    have hab : a ≠ b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha02 hb13
      rcases ha02 with rfl | rfl <;> rcases hb13 with rfl | rfl
      · exact h01
      · exact h03
      · exact h12.symm
      · exact h23
    rcases hcover_pair hab with h | h <;> [exact haA h; exact hbA h]
  rcases hex_opp with ⟨hi₀A, hi₂A⟩ | ⟨hi₁A, hi₃A⟩
  · have hc₂_eq : S.nextCorner (S.nextCorner ⟨Q, i₀⟩) = ⟨Q, i₂⟩ := by
      rw [S.nextCorner_def, S.nextCorner_def]
    exact not_both_opposite_triangles_of_quad_all_two W hmax hQ hall (i₀ := i₀)
      ⟨(Finset.mem_filter.mp hi₀A).2.1, hc₂_eq ▸ (Finset.mem_filter.mp hi₂A).2.1⟩
  · have hc₃_eq : S.nextCorner (S.nextCorner ⟨Q, i₁⟩) = ⟨Q, i₃⟩ := by
      rw [S.nextCorner_def, S.nextCorner_def]
    exact not_both_opposite_triangles_of_quad_all_two W hmax hQ hall (i₀ := i₁)
      ⟨(Finset.mem_filter.mp hi₁A).2.1, hc₃_eq ▸ (Finset.mem_filter.mp hi₃A).2.1⟩

end QuadOppositeTriangles

end PaperLib.LineArrangement

end
