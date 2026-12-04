module

public import PaperLib.Geometry.HyperplaneArrangement.Pseudoline.WiringTriangleBounds

import PaperLib.Geometry.HyperplaneArrangement.Pseudoline.WiringProjectiveModel
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shnurnikov's Discharging Inequality for Wiring Surface Models

This module proves I. N. Shnurnikov's $t_k$-inequality (*Discrete Comput. Geom.* 55 (2016),
Theorem 1.1) on the projective surface model `PaperLib.LineArrangement.wiringSurfaceModel W` of
any projective wiring diagram `W : LineArrangement.WiringDiagram n` on `n ≥ 4` wires whose
vertices all satisfy `lineMultiplicity v ≤ n - 2`, unconditionally under standard Lean axioms,
building on the double-triangle and quadrilateral obstructions of `WiringTriangleBounds`.

## Main definitions

No new public definitions are introduced; all results are stated directly on
`PaperLib.LineArrangement.wiringSurfaceModel W`.

## Main results

- `PaperLib.LineArrangement.four_le_triangle_other_high_of_all_triangles`,
  `PaperLib.LineArrangement.vertex_triangle_discharge_le`: high-multiplicity vertex triangle
  budget (`4 ≤ T_{A, 2}` when all corners at `A` are triangles, and
  `6 T_{A, 1} + 5 T_{A, 2} ≤ 12 r - 4`).
- `PaperLib.LineArrangement.shnurnikov_wiringSurfaceModel_identity`,
  `PaperLib.LineArrangement.shnurnikov_wiringSurfaceModel`: the Euler–discharging identity and
  Shnurnikov's $t_k$-inequality `16 + ∑ r ∈ Icc 4 (n + 1), (4r - 15) t_r ≤ 2 t_2 + 3 t_3`.

## References

- I. N. Shnurnikov, *A $t_k$ inequality for arrangements of pseudolines*, Discrete Comput. Geom. 55
  (2016), 284–296, Theorem 1.1.
-/

public section

open LineArrangement TauCeti

namespace PaperLib.LineArrangement

section DischargingHelpers

private lemma two_le_lineMultiplicity_wiring {n : ℕ} (W : WiringDiagram n)
    (v : (wiringSurfaceModel W).graph.V) :
    2 ≤ (wiringSurfaceModel W).lineMultiplicity v :=
  TauCeti.SurfaceModel.two_le_lineMultiplicity
    (isProjectiveArrangementCellulation_wiringSurfaceModel W) v

private lemma three_le_sides_wiring {n : ℕ} (W : WiringDiagram n)
    (f : (wiringSurfaceModel W).Face) :
    3 ≤ (wiringSurfaceModel W).sides f :=
  TauCeti.SurfaceModel.IsProjectiveArrangementCellulation.three_le_sides
    (isProjectiveArrangementCellulation_wiringSurfaceModel W) f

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

private lemma lineMultiplicity_le_add_one {n : ℕ} (W : WiringDiagram n)
    (v : (wiringSurfaceModel W).graph.V) :
    (wiringSurfaceModel W).lineMultiplicity v ≤ n + 1 := by
  classical
  rw [lineMultiplicity_eq_natCard_wiring W v, Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin])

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

private lemma vertexLink_src_filter_card {n : ℕ} (W : WiringDiagram n)
    (v : (wiringSurfaceModel W).graph.V) (x : ((wiringSurfaceModel W).vertexLink v).V)
    [Fintype ((wiringSurfaceModel W).vertexLink v).E]
    [DecidableEq ((wiringSurfaceModel W).vertexLink v).V] :
    (Finset.univ.filter (fun η : ((wiringSurfaceModel W).vertexLink v).E ↦
      ((wiringSurfaceModel W).vertexLink v).src η = x)).card = 2 := by
  classical
  have h1 : (Finset.univ.filter (fun η : ((wiringSurfaceModel W).vertexLink v).E ↦
      ((wiringSurfaceModel W).vertexLink v).src η = x)).card =
      Nat.card {η : ((wiringSurfaceModel W).vertexLink v).E //
        ((wiringSurfaceModel W).vertexLink v).src η = x} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact h1.trans ((((wiringSurfaceModel W).vertexLink v).vertexDegree_def x).symm.trans
    (vertexLink_vertexDegree_eq_two W v x))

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
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro η hη
    rcases Finset.mem_insert.mp hη with rfl | hη'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    · obtain rfl := Finset.mem_singleton.mp hη'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
  · rw [Finset.card_pair hne, vertexLink_src_filter_card W v x]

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
  have h_inc_next : ∀ c' : (wiringSurfaceModel W).Corner,
      (wiringSurfaceModel W).incoming ((wiringSurfaceModel W).nextCorner c') =
        (wiringSurfaceModel W).outgoing c' := fun ⟨f, k⟩ ↦ by
    rw [(wiringSurfaceModel W).nextCorner_def, (wiringSurfaceModel W).incoming_def,
      (wiringSurfaceModel W).outgoing_def]
    dsimp only; rw [Equiv.symm_apply_apply]
  have h_out_prev : (wiringSurfaceModel W).outgoing ((wiringSurfaceModel W).prevCorner c) =
      (wiringSurfaceModel W).incoming c := by
    rcases c with ⟨f, k⟩
    rw [(wiringSurfaceModel W).prevCorner_def, (wiringSurfaceModel W).incoming_def,
      (wiringSurfaceModel W).outgoing_def]
  have h12 := corner_geomEdgeLine_ne W ((wiringSurfaceModel W).nextCorner c)
  rw [h_inc_next c] at h12
  have h23 := corner_geomEdgeLine_ne W ((wiringSurfaceModel W).prevCorner c)
  rw [← nextCorner_nextCorner_eq_prevCorner W hf, h_inc_next,
    nextCorner_nextCorner_eq_prevCorner W hf, h_out_prev] at h23
  exact ⟨h12, (corner_geomEdgeLine_ne W c).symm, h23⟩

private lemma card_corner_at_eq_two_mul {n : ℕ} (W : WiringDiagram n)
    (A : (wiringSurfaceModel W).graph.V) :
    Nat.card {c : (wiringSurfaceModel W).Corner // (wiringSurfaceModel W).cornerVertex c = A} =
      2 * (wiringSurfaceModel W).lineMultiplicity A := by
  classical
  let : Fintype ((wiringSurfaceModel W).vertexLink A).V := @Fintype.ofFinite _ Subtype.finite
  let : Fintype ((wiringSurfaceModel W).vertexLink A).E := Fintype.ofFinite _
  let : Fintype {c : (wiringSurfaceModel W).Corner //
    (wiringSurfaceModel W).cornerVertex c = A} := @Fintype.ofFinite _ Subtype.finite
  have hdeg_sum : (∑ᶠ x : ((wiringSurfaceModel W).vertexLink A).V,
      ((wiringSurfaceModel W).vertexLink A).vertexDegree x) =
      Nat.card ((wiringSurfaceModel W).vertexLink A).E :=
    ((wiringSurfaceModel W).vertexLink A).finsum_vertexDegree_eq_card_dart
  rw [finsum_eq_sum_of_fintype] at hdeg_sum
  have hsum_val : (∑ x : ((wiringSurfaceModel W).vertexLink A).V,
      ((wiringSurfaceModel W).vertexLink A).vertexDegree x) =
      4 * (wiringSurfaceModel W).lineMultiplicity A := by
    calc ∑ x : ((wiringSurfaceModel W).vertexLink A).V,
          ((wiringSurfaceModel W).vertexLink A).vertexDegree x
        = ∑ _ : ((wiringSurfaceModel W).vertexLink A).V, 2 :=
            Finset.sum_congr rfl fun x _ ↦ vertexLink_vertexDegree_eq_two W A x
      _ = 2 * Fintype.card ((wiringSurfaceModel W).vertexLink A).V := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ = 2 * Nat.card ((wiringSurfaceModel W).vertexLink A).V := by
          rw [Nat.card_eq_fintype_card]
      _ = 2 * Nat.card {e : (wiringSurfaceModel W).graph.E //
          (wiringSurfaceModel W).graph.src e = A} := rfl
      _ = 2 * (wiringSurfaceModel W).graph.vertexDegree A := by
          rw [← (wiringSurfaceModel W).graph.vertexDegree_def A]
      _ = 2 * (2 * (wiringSurfaceModel W).lineMultiplicity A) := by
          rw [← TauCeti.SurfaceModel.two_mul_lineMultiplicity
            (isProjectiveArrangementCellulation_wiringSurfaceModel W) A]
      _ = 4 * (wiringSurfaceModel W).lineMultiplicity A := by ring
  have hcardE : Nat.card ((wiringSurfaceModel W).vertexLink A).E =
      2 * Nat.card {c : (wiringSurfaceModel W).Corner //
        (wiringSurfaceModel W).cornerVertex c = A} := by
    change Nat.card ({c : (wiringSurfaceModel W).Corner //
        (wiringSurfaceModel W).cornerVertex c = A} × Bool) = _
    rw [Nat.card_prod, Nat.card_eq_fintype_card]
    rw [Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]
  omega

end DischargingHelpers

section VertexTriangleBudget

/-- **High-multiplicity vertex triangle budget (Part 1)**: if `A` is a vertex of
`wiringSurfaceModel W` with multiplicity `r ≥ 3`, all vertices have multiplicity at most `n - 2`,
and every corner at `A` lies in a triangular face, then at least `4` corners at `A` have at least
one other triangle vertex of multiplicity `≥ 3`. -/
theorem four_le_triangle_other_high_of_all_triangles {n : ℕ} (W : WiringDiagram n)
    (hmax : ∀ v : (wiringSurfaceModel W).graph.V, (wiringSurfaceModel W).lineMultiplicity v ≤ n - 2)
    {A : (wiringSurfaceModel W).graph.V} (hr : 3 ≤ (wiringSurfaceModel W).lineMultiplicity A)
    (hall : ∀ c : (wiringSurfaceModel W).Corner,
      (wiringSurfaceModel W).cornerVertex c = A → (wiringSurfaceModel W).sides c.1 = 3) :
    4 ≤ Nat.card {c : (wiringSurfaceModel W).Corner //
      (wiringSurfaceModel W).cornerVertex c = A ∧
      (wiringSurfaceModel W).sides c.1 = 3 ∧
      (3 ≤ (wiringSurfaceModel W).lineMultiplicity
          ((wiringSurfaceModel W).cornerVertex ((wiringSurfaceModel W).nextCorner c)) ∨
        3 ≤ (wiringSurfaceModel W).lineMultiplicity
          ((wiringSurfaceModel W).cornerVertex ((wiringSurfaceModel W).prevCorner c)))} := by
  classical
  let C_A := {c : (wiringSurfaceModel W).Corner // (wiringSurfaceModel W).cornerVertex c = A}
  have hv_src_true : ∀ c : C_A,
      (((wiringSurfaceModel W).vertexLink A).src (c, true)).1 =
        (wiringSurfaceModel W).outgoing c.1 :=
    fun c ↦ (wiringSurfaceModel W).vertexLink_src_true c
  have hv_src_false : ∀ c : C_A,
      (((wiringSurfaceModel W).vertexLink A).src (c, false)).1 =
        (wiringSurfaceModel W).graph.rev ((wiringSurfaceModel W).incoming c.1) :=
    fun c ↦ (wiringSurfaceModel W).vertexLink_src_false c
  have hv_tgt : ∀ (c : C_A) (b : Bool),
      ((wiringSurfaceModel W).vertexLink A).tgt (c, b) =
        ((wiringSurfaceModel W).vertexLink A).src (c, !b) :=
    fun c b ↦ (wiringSurfaceModel W).vertexLink_tgt (c, b)
  let : Fintype ((wiringSurfaceModel W).vertexLink A).V := @Fintype.ofFinite _ Subtype.finite
  let : Fintype ((wiringSurfaceModel W).vertexLink A).E := Fintype.ofFinite _
  let : Fintype C_A := @Fintype.ofFinite _ Subtype.finite
  let H_A : Finset ((wiringSurfaceModel W).vertexLink A).V :=
    Finset.univ.filter fun x : ((wiringSurfaceModel W).vertexLink A).V ↦
      3 ≤ (wiringSurfaceModel W).lineMultiplicity ((wiringSurfaceModel W).graph.tgt x.1)
  let T_set : Finset C_A := Finset.univ.filter fun c : C_A ↦
    ((wiringSurfaceModel W).vertexLink A).src (c, true) ∈ H_A ∨
      ((wiringSurfaceModel W).vertexLink A).tgt (c, true) ∈ H_A
  have hc_pair_tgt : ∀ c : C_A,
      (wiringSurfaceModel W).graph.tgt
          (((wiringSurfaceModel W).vertexLink A).src (c, true)).1 =
        (wiringSurfaceModel W).cornerVertex ((wiringSurfaceModel W).nextCorner c.1) ∧
      (wiringSurfaceModel W).graph.tgt
          (((wiringSurfaceModel W).vertexLink A).tgt (c, true)).1 =
        (wiringSurfaceModel W).cornerVertex ((wiringSurfaceModel W).prevCorner c.1) := by
    intro c
    have h1 := hv_src_true c
    have h2 : (((wiringSurfaceModel W).vertexLink A).tgt (c, true)).1 =
        (wiringSurfaceModel W).graph.rev ((wiringSurfaceModel W).incoming c.1) := by
      rw [hv_tgt c true, Bool.not_true, hv_src_false c]
    refine ⟨by rw [h1, (wiringSurfaceModel W).tgt_outgoing], ?_⟩
    rw [h2, (wiringSurfaceModel W).graph.tgt_rev,
      (wiringSurfaceModel W).incoming_eq_outgoing_prevCorner, (wiringSurfaceModel W).src_outgoing]
  have hT_eq_card : Nat.card {c : (wiringSurfaceModel W).Corner //
      (wiringSurfaceModel W).cornerVertex c = A ∧
      (wiringSurfaceModel W).sides c.1 = 3 ∧
      (3 ≤ (wiringSurfaceModel W).lineMultiplicity
          ((wiringSurfaceModel W).cornerVertex ((wiringSurfaceModel W).nextCorner c)) ∨
        3 ≤ (wiringSurfaceModel W).lineMultiplicity
          ((wiringSurfaceModel W).cornerVertex ((wiringSurfaceModel W).prevCorner c)))} =
      T_set.card := by
    have h1 : T_set.card = Nat.card {c : C_A //
        ((wiringSurfaceModel W).vertexLink A).src (c, true) ∈ H_A ∨
          ((wiringSurfaceModel W).vertexLink A).tgt (c, true) ∈ H_A} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h1]
    let eqv : {c : (wiringSurfaceModel W).Corner //
        (wiringSurfaceModel W).cornerVertex c = A ∧
        (wiringSurfaceModel W).sides c.1 = 3 ∧
        (3 ≤ (wiringSurfaceModel W).lineMultiplicity
            ((wiringSurfaceModel W).cornerVertex ((wiringSurfaceModel W).nextCorner c)) ∨
          3 ≤ (wiringSurfaceModel W).lineMultiplicity
            ((wiringSurfaceModel W).cornerVertex ((wiringSurfaceModel W).prevCorner c)))} ≃
        {c : C_A // ((wiringSurfaceModel W).vertexLink A).src (c, true) ∈ H_A ∨
          ((wiringSurfaceModel W).vertexLink A).tgt (c, true) ∈ H_A} :=
      { toFun := fun ⟨c, hcA, _, h⟩ ↦ ⟨⟨c, hcA⟩, by
          simpa [H_A, (hc_pair_tgt ⟨c, hcA⟩).1, (hc_pair_tgt ⟨c, hcA⟩).2] using h⟩
        invFun := fun ⟨⟨c, hcA⟩, h⟩ ↦ ⟨c, hcA, hall c hcA, by
          simpa [H_A, (hc_pair_tgt ⟨c, hcA⟩).1, (hc_pair_tgt ⟨c, hcA⟩).2] using h⟩
        left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    exact Nat.card_congr eqv
  rw [hT_eq_card]
  let oppEdgeLine (c : C_A) : Fin (n + 1) :=
    geomEdgeLine W ((wiringSurfaceModel W).outgoing ((wiringSurfaceModel W).nextCorner c.1)).1
  have hopp_props : ∀ η : ((wiringSurfaceModel W).vertexLink A).E,
      (W.vertexEquiv ((wiringSurfaceModel W).graph.tgt
          (((wiringSurfaceModel W).vertexLink A).src η).1)).1 ∈
        (W.lineEquiv (oppEdgeLine η.1)).1 ∧
      (W.vertexEquiv ((wiringSurfaceModel W).graph.tgt
          (((wiringSurfaceModel W).vertexLink A).tgt η).1)).1 ∈
        (W.lineEquiv (oppEdgeLine η.1)).1 ∧
      oppEdgeLine η.1 ≠
        geomEdgeLine W (((wiringSurfaceModel W).vertexLink A).src η).1.1 ∧
      oppEdgeLine η.1 ≠
        geomEdgeLine W (((wiringSurfaceModel W).vertexLink A).tgt η).1.1 ∧
      (W.vertexEquiv A).1 ∉ (W.lineEquiv (oppEdgeLine η.1)).1 := by
    rintro ⟨c, b⟩
    have hc3 : (wiringSurfaceModel W).sides c.1.1 = 3 := hall c.1 c.2
    have hlines := triangle_corner_lines_pairwise_ne W hc3
    have hw₁_L : (W.vertexEquiv ((wiringSurfaceModel W).cornerVertex
        ((wiringSurfaceModel W).nextCorner c.1))).1 ∈ (W.lineEquiv (oppEdgeLine c)).1 :=
      mem_lineEquiv_of_incident W
        (incident_geomEdge_of_dart_src W ((wiringSurfaceModel W).src_outgoing _))
    have hw₂_L : (W.vertexEquiv ((wiringSurfaceModel W).cornerVertex
        ((wiringSurfaceModel W).prevCorner c.1))).1 ∈ (W.lineEquiv (oppEdgeLine c)).1 := by
      have htg : (wiringSurfaceModel W).graph.tgt
          ((wiringSurfaceModel W).outgoing ((wiringSurfaceModel W).nextCorner c.1)) =
          (wiringSurfaceModel W).cornerVertex ((wiringSurfaceModel W).prevCorner c.1) := by
        rw [(wiringSurfaceModel W).tgt_outgoing, nextCorner_nextCorner_eq_prevCorner W hc3]
      exact mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_tgt W htg)
    have hnotA : (W.vertexEquiv A).1 ∉ (W.lineEquiv (oppEdgeLine c)).1 := by
      intro hAL
      have hA_out : (W.vertexEquiv A).1 ∈
          (W.lineEquiv (geomEdgeLine W ((wiringSurfaceModel W).outgoing c.1).1)).1 :=
        mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_src W
          ((wiringSurfaceModel W).src_outgoing c.1 ▸ c.2))
      have hw₁_out : (W.vertexEquiv ((wiringSurfaceModel W).cornerVertex
          ((wiringSurfaceModel W).nextCorner c.1))).1 ∈
          (W.lineEquiv (geomEdgeLine W ((wiringSurfaceModel W).outgoing c.1).1)).1 :=
        mem_lineEquiv_of_incident W
          (incident_geomEdge_of_dart_tgt W ((wiringSurfaceModel W).tgt_outgoing c.1))
      have hAw₁ : A ≠
          (wiringSurfaceModel W).cornerVertex ((wiringSurfaceModel W).nextCorner c.1) := by
        rw [← (wiringSurfaceModel W).tgt_outgoing c.1]
        exact ne_of_eq_of_ne c.2.symm
          (ne_of_eq_of_ne ((wiringSurfaceModel W).src_outgoing c.1).symm
            (wiringSrc_ne_wiringTgt W ((wiringSurfaceModel W).outgoing c.1)))
      exact hAw₁ (eq_of_mem_two_lines W hlines.1.symm hAL hA_out hw₁_L hw₁_out)
    have hsrc_true := hv_src_true c
    have htgt_true : (((wiringSurfaceModel W).vertexLink A).tgt (c, true)).1 =
        (wiringSurfaceModel W).graph.rev ((wiringSurfaceModel W).incoming c.1) := by
      rw [hv_tgt c true, Bool.not_true, hv_src_false c]
    have hsrc_false := hv_src_false c
    have htgt_false : (((wiringSurfaceModel W).vertexLink A).tgt (c, false)).1 =
        (wiringSurfaceModel W).outgoing c.1 := by
      rw [hv_tgt c false, Bool.not_false, hv_src_true c]
    cases b
    · refine ⟨?_, ?_, ?_, ?_, hnotA⟩
      · rw [hsrc_false, (wiringSurfaceModel W).graph.tgt_rev,
          (wiringSurfaceModel W).incoming_eq_outgoing_prevCorner,
          (wiringSurfaceModel W).src_outgoing]
        exact hw₂_L
      · rw [htgt_false, (wiringSurfaceModel W).tgt_outgoing]; exact hw₁_L
      · rw [hsrc_false]; exact hlines.2.2
      · rw [htgt_false]; exact hlines.1.symm
    · refine ⟨?_, ?_, ?_, ?_, hnotA⟩
      · rw [hsrc_true, (wiringSurfaceModel W).tgt_outgoing]; exact hw₁_L
      · rw [htgt_true, (wiringSurfaceModel W).graph.tgt_rev,
          (wiringSurfaceModel W).incoming_eq_outgoing_prevCorner,
          (wiringSurfaceModel W).src_outgoing]
        exact hw₂_L
      · rw [hsrc_true]; exact hlines.1.symm
      · rw [htgt_true]; exact hlines.2.2
  have hopp_eq_of_not_H : ∀ {x : ((wiringSurfaceModel W).vertexLink A).V}
      {η₁ η₂ : ((wiringSurfaceModel W).vertexLink A).E},
      x ∉ H_A → ((wiringSurfaceModel W).vertexLink A).src η₁ = x →
      ((wiringSurfaceModel W).vertexLink A).src η₂ = x →
      oppEdgeLine η₁.1 = oppEdgeLine η₂.1 := by
    intro x η₁ η₂ hx h1 h2
    have hmul2 : (wiringSurfaceModel W).lineMultiplicity
        ((wiringSurfaceModel W).graph.tgt x.1) = 2 := by
      have hge := two_le_lineMultiplicity_wiring W ((wiringSurfaceModel W).graph.tgt x.1)
      have hlt : ¬ (3 ≤ (wiringSurfaceModel W).lineMultiplicity
          ((wiringSurfaceModel W).graph.tgt x.1)) := fun h ↦
        hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    have hp1 := hopp_props η₁; have hp2 := hopp_props η₂
    rw [h1] at hp1; rw [h2] at hp2
    have htx_a : (W.vertexEquiv ((wiringSurfaceModel W).graph.tgt x.1)).1 ∈
        (W.lineEquiv (geomEdgeLine W x.1.1)).1 :=
      mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_tgt W rfl)
    rcases mem_lineEquiv_eq_or_of_mult_two W hmul2 hp1.2.2.1.symm
        htx_a hp1.1 hp2.1 with h | h
    · exact False.elim (hp2.2.2.1 h)
    · exact h.symm
  have hno_cover : H_A.card ≤ 2 → ¬ ∃ L : Fin (n + 1),
      (W.vertexEquiv A).1 ∉ (W.lineEquiv L).1 ∧
      ∀ x : ((wiringSurfaceModel W).vertexLink A).V,
        (W.vertexEquiv ((wiringSurfaceModel W).graph.tgt x.1)).1 ∈ (W.lineEquiv L).1 := by
    rintro hHA ⟨L, hAL, hcov⟩
    let LA := Finset.univ.filter fun a : Fin (n + 1) ↦ (W.vertexEquiv A).1 ∈ (W.lineEquiv a).1
    have hLA_card : LA.card = (wiringSurfaceModel W).lineMultiplicity A := by
      rw [lineMultiplicity_eq_natCard_wiring W A, Nat.card_eq_fintype_card, Fintype.card_subtype]
    let hit := H_A.image (fun x : ((wiringSurfaceModel W).vertexLink A).V ↦ geomEdgeLine W x.1.1)
    have hex_a : ∃ a ∈ LA, a ∉ hit := by
      by_contra! hsub
      have := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hHA)
      omega
    obtain ⟨a, haLA, ha_not⟩ := hex_a
    have hAa : (W.vertexEquiv A).1 ∈ (W.lineEquiv a).1 := (Finset.mem_filter.mp haLA).2
    have hLa : L ≠ a := fun h ↦ hAL (h ▸ hAa)
    have hinc2 := card_incident_geomEdge_on_line W hAa
    let : Fintype {g : WiringGeomEdge W // geomEdgeLine W g = a ∧ geomEdgeIncident W g A} :=
      @Fintype.ofFinite _ Subtype.finite
    have h1_lt : 1 < (Finset.univ : Finset
        {g : WiringGeomEdge W // geomEdgeLine W g = a ∧ geomEdgeIncident W g A}).card := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      omega
    obtain ⟨g₁, -, g₂, -, hne12⟩ := Finset.one_lt_card.mp h1_lt
    have hg_ne : g₁.1 ≠ g₂.1 := fun h ↦ hne12 (Subtype.ext h)
    let mkDart : {g : WiringGeomEdge W // geomEdgeLine W g = a ∧ geomEdgeIncident W g A} →
        ((wiringSurfaceModel W).vertexLink A).V := fun g ↦
      if h : wiringSegSrc W g.1 = A then ⟨(g.1, true), h⟩
      else ⟨(g.1, false), by
        rcases (geomEdgeIncident_iff W g.1 A).mp g.2.2 with hs | ht
        · exact False.elim (h hs)
        · exact ht⟩
    have hmk_geom : ∀ g, (mkDart g).1.1 = g.1 := fun g ↦ by
      dsimp only [mkDart]
      by_cases h : wiringSegSrc W g.1 = A
      · exact congrArg (fun x : ((wiringSurfaceModel W).vertexLink A).V ↦ x.1.1) (dite_eq_left h)
      · exact congrArg (fun x : ((wiringSurfaceModel W).vertexLink A).V ↦ x.1.1) (dite_eq_right h)
    have hmk_notH : ∀ g, mkDart g ∉ H_A := fun g hm ↦
      ha_not (Finset.mem_image.mpr ⟨mkDart g, hm, by rw [hmk_geom, g.2.1]⟩)
    let x₁ := mkDart g₁
    let x₂ := mkDart g₂
    have hw_ne : (wiringSurfaceModel W).graph.tgt x₁.1 ≠
        (wiringSurfaceModel W).graph.tgt x₂.1 := by
      intro hw
      have hmul₁ : (wiringSurfaceModel W).lineMultiplicity
          ((wiringSurfaceModel W).graph.tgt x₁.1) = 2 := by
        have h2 := two_le_lineMultiplicity_wiring W ((wiringSurfaceModel W).graph.tgt x₁.1)
        have hnot3 : ¬ 3 ≤ (wiringSurfaceModel W).lineMultiplicity
            ((wiringSurfaceModel W).graph.tgt x₁.1) := fun h ↦
          hmk_notH g₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      have hAw : A ≠ (wiringSurfaceModel W).graph.tgt x₁.1 :=
        ne_of_eq_of_ne x₁.2.symm (wiringSrc_ne_wiringTgt W x₁.1)
      have hge_n : n ≤ (wiringSurfaceModel W).lineMultiplicity A :=
        exists_high_multiplicity_of_two_cycle_on_line W hAw.symm hg_ne
          g₁.2.1 g₂.2.1
          (hmk_geom g₁ ▸ incident_geomEdge_of_dart_tgt W rfl)
          (hmk_geom g₁ ▸ incident_geomEdge_of_dart_src W x₁.2)
          (hmk_geom g₂ ▸ incident_geomEdge_of_dart_tgt W hw.symm)
          (hmk_geom g₂ ▸ incident_geomEdge_of_dart_src W x₂.2) hmul₁
      have hmaxA := hmax A
      omega
    have hw₁_a : (W.vertexEquiv ((wiringSurfaceModel W).graph.tgt x₁.1)).1 ∈
        (W.lineEquiv a).1 := by
      have h := mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_tgt W (d := x₁.1) rfl)
      rwa [hmk_geom g₁, g₁.2.1] at h
    have hw₂_a : (W.vertexEquiv ((wiringSurfaceModel W).graph.tgt x₂.1)).1 ∈
        (W.lineEquiv a).1 := by
      have h := mem_lineEquiv_of_incident W (incident_geomEdge_of_dart_tgt W (d := x₂.1) rfl)
      rwa [hmk_geom g₂, g₂.2.1] at h
    exact hw_ne (eq_of_mem_two_lines W hLa (hcov x₁) hw₁_a (hcov x₂) hw₂_a)
  let degL (L : Fin (n + 1)) (x : ((wiringSurfaceModel W).vertexLink A).V) : ℕ :=
    (Finset.univ.filter (fun η : ((wiringSurfaceModel W).vertexLink A).E ↦
      ((wiringSurfaceModel W).vertexLink A).src η = x ∧ oppEdgeLine η.1 = L)).card
  have heven_notH : ∀ (L : Fin (n + 1)) {x : ((wiringSurfaceModel W).vertexLink A).V},
      x ∉ H_A → Even (degL L x) := by
    intro L x hx_not
    by_cases hpos : (Finset.univ.filter (fun η : ((wiringSurfaceModel W).vertexLink A).E ↦
        ((wiringSurfaceModel W).vertexLink A).src η = x ∧ oppEdgeLine η.1 = L)).Nonempty
    · obtain ⟨η₁, hη₁⟩ := hpos
      obtain ⟨_, h1src, h1L⟩ := Finset.mem_filter.mp hη₁
      have heq : Finset.univ.filter (fun η : ((wiringSurfaceModel W).vertexLink A).E ↦
            ((wiringSurfaceModel W).vertexLink A).src η = x ∧ oppEdgeLine η.1 = L) =
          Finset.univ.filter (fun η : ((wiringSurfaceModel W).vertexLink A).E ↦
            ((wiringSurfaceModel W).vertexLink A).src η = x) := by
        refine Finset.filter_congr fun η _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
        exact (hopp_eq_of_not_H hx_not h h1src).trans h1L
      dsimp only [degL]
      rw [heq, vertexLink_src_filter_card W A x]
      exact (by decide : Even 2)
    · rw [Finset.not_nonempty_iff_eq_empty] at hpos
      dsimp only [degL]
      rw [hpos, Finset.card_empty]
      exact (by decide : Even 0)
  have hdegL_even_sum : ∀ L : Fin (n + 1), Even (∑ x ∈ H_A, degL L x) := by
    intro L
    let F_L := Finset.univ.filter (fun c : C_A ↦ oppEdgeLine c = L)
    have htot : (∑ x : ((wiringSurfaceModel W).vertexLink A).V, degL L x) = 2 * F_L.card := by
      have h1 : (∑ x : ((wiringSurfaceModel W).vertexLink A).V, degL L x) =
          ∑ η : ((wiringSurfaceModel W).vertexLink A).E, if η.1 ∈ F_L then 1 else 0 := by
        calc ∑ x : ((wiringSurfaceModel W).vertexLink A).V, degL L x
            = ∑ x : ((wiringSurfaceModel W).vertexLink A).V,
                ∑ η : ((wiringSurfaceModel W).vertexLink A).E,
                  (if ((wiringSurfaceModel W).vertexLink A).src η = x ∧
                      oppEdgeLine η.1 = L then 1 else 0) :=
                Finset.sum_congr rfl fun x _ ↦ by
                  dsimp only [degL]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          _ = ∑ η : ((wiringSurfaceModel W).vertexLink A).E,
                ∑ x : ((wiringSurfaceModel W).vertexLink A).V,
                  (if ((wiringSurfaceModel W).vertexLink A).src η = x ∧
                      oppEdgeLine η.1 = L then 1 else 0) :=
                Finset.sum_comm
          _ = ∑ η : ((wiringSurfaceModel W).vertexLink A).E, (if η.1 ∈ F_L then 1 else 0) :=
                Finset.sum_congr rfl fun η _ ↦ by
                  by_cases hL : oppEdgeLine η.1 = L <;> simp [F_L, hL]
      rw [h1]
      let e : ((wiringSurfaceModel W).vertexLink A).E ≃ C_A × Bool :=
        { toFun := fun η ↦ η, invFun := fun p ↦ p, left_inv := fun _ ↦ rfl,
          right_inv := fun _ ↦ rfl }
      rw [Fintype.sum_equiv e (fun η ↦ if η.1 ∈ F_L then 1 else 0)
          (fun p : C_A × Bool ↦ if p.1 ∈ F_L then 1 else 0) (fun _ ↦ rfl),
        Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      calc ∑ c : C_A, ((if c ∈ F_L then 1 else 0) + (if c ∈ F_L then 1 else 0))
          = ∑ c : C_A, 2 * (if c ∈ F_L then 1 else 0) :=
              Finset.sum_congr rfl fun c _ ↦ (two_mul _).symm
        _ = 2 * ∑ c : C_A, (if c ∈ F_L then 1 else 0) := (Finset.mul_sum _ _ _).symm
        _ = 2 * F_L.card := by
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.card_eq_sum_ones]
    have hev_out : Even (∑ x ∈ Finset.univ \ H_A, degL L x) :=
      Finset.even_sum (s := Finset.univ \ H_A) (f := degL L) fun x hx ↦
        heven_notH L (Finset.mem_sdiff.mp hx).2
    have hsplit := Finset.sum_sdiff (Finset.subset_univ H_A) (f := degL L)
    rw [htot] at hsplit
    obtain ⟨k, hk⟩ := hev_out
    exact ⟨F_L.card - k, by omega⟩
  have hdegL_le_two : ∀ (L : Fin (n + 1)) (x : ((wiringSurfaceModel W).vertexLink A).V),
      degL L x ≤ 2 := fun L x ↦
    (Finset.card_le_card fun η hη ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hη).2.1⟩).trans
      (vertexLink_src_filter_card W A x).le
  have hparity_cover : ∀ (L : Fin (n + 1)) (h₀ : ((wiringSurfaceModel W).vertexLink A).V),
      (W.vertexEquiv A).1 ∉ (W.lineEquiv L).1 →
      1 ≤ degL L h₀ →
      (∀ η : ((wiringSurfaceModel W).vertexLink A).E,
        1 ≤ degL L (((wiringSurfaceModel W).vertexLink A).src η) →
        1 ≤ degL L (((wiringSurfaceModel W).vertexLink A).tgt η)) →
      ∀ x : ((wiringSurfaceModel W).vertexLink A).V,
        (W.vertexEquiv ((wiringSurfaceModel W).graph.tgt x.1)).1 ∈ (W.lineEquiv L).1 := by
    intro L h₀ _ hh₀ hstep x
    have hconn := (((wiringSurfaceModel W).hasSurfaceLink_iff A).mp
      ((wiringSurfaceModel W).hasSurfaceLink A)).2.1
    have hpre := (TauCeti.SerreGraph.connected_iff _).mp hconn |>.2
    obtain ⟨p⟩ := (TauCeti.SerreGraph.preconnected_iff _).mp hpre h₀ x
    have hx_deg : 1 ≤ degL L x := by
      induction p with
      | nil => exact hh₀
      | @cons _ _ _ step ih => exact by rw [← step.2.2]; exact hstep step.1 (by rwa [step.2.1])
    obtain ⟨η, hη⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hx_deg)
    obtain ⟨_, hsrc, hL_eq⟩ := Finset.mem_filter.mp hη
    have hp := (hopp_props η).1
    rwa [hsrc, hL_eq] at hp
  by_cases hHA1 : H_A.card ≤ 1
  · have hV_pos : 0 < (Finset.univ : Finset ((wiringSurfaceModel W).vertexLink A).V).card := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      change 0 < Nat.card {e : (wiringSurfaceModel W).graph.E //
          (wiringSurfaceModel W).graph.src e = A}
      rw [← (wiringSurfaceModel W).graph.vertexDegree_def A,
        ← TauCeti.SurfaceModel.two_mul_lineMultiplicity
          (isProjectiveArrangementCellulation_wiringSurfaceModel W) A]
      omega
    obtain ⟨h₀, _⟩ := Finset.card_pos.mp hV_pos
    obtain ⟨η₀, hη₀⟩ := Finset.card_pos.mp (by
      rw [vertexLink_src_filter_card W A h₀]; omega :
        0 < (Finset.univ.filter (fun η : ((wiringSurfaceModel W).vertexLink A).E ↦
          ((wiringSurfaceModel W).vertexLink A).src η = h₀)).card)
    have hη₀_src := (Finset.mem_filter.mp hη₀).2
    let L := oppEdgeLine η₀.1
    have heven_all : ∀ x : ((wiringSurfaceModel W).vertexLink A).V, Even (degL L x) := fun x ↦ by
      by_cases hx : x ∈ H_A
      · have hsingleton : H_A = {x} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hx, fun y hy ↦ Finset.card_le_one.mp hHA1 y hy x hx⟩
        have hev := hdegL_even_sum L
        rwa [hsingleton, Finset.sum_singleton] at hev
      · exact heven_notH L hx
    have hstep : ∀ η : ((wiringSurfaceModel W).vertexLink A).E,
        1 ≤ degL L (((wiringSurfaceModel W).vertexLink A).src η) →
        1 ≤ degL L (((wiringSurfaceModel W).vertexLink A).tgt η) := fun η hpos ↦ by
      have hle2 := hdegL_le_two L (((wiringSurfaceModel W).vertexLink A).src η)
      obtain ⟨k, hk⟩ := heven_all (((wiringSurfaceModel W).vertexLink A).src η)
      have heq2 : degL L (((wiringSurfaceModel W).vertexLink A).src η) = 2 := by omega
      have heq_set : Finset.univ.filter (fun e : ((wiringSurfaceModel W).vertexLink A).E ↦
            ((wiringSurfaceModel W).vertexLink A).src e =
              ((wiringSurfaceModel W).vertexLink A).src η ∧ oppEdgeLine e.1 = L) =
          Finset.univ.filter (fun e : ((wiringSurfaceModel W).vertexLink A).E ↦
            ((wiringSurfaceModel W).vertexLink A).src e =
              ((wiringSurfaceModel W).vertexLink A).src η) :=
        Finset.eq_of_subset_of_card_le
          (fun _ he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩)
          (by dsimp only [degL] at heq2; rw [vertexLink_src_filter_card W A _]; exact heq2.symm.le)
      have hη_in : η ∈ Finset.univ.filter (fun e : ((wiringSurfaceModel W).vertexLink A).E ↦
            ((wiringSurfaceModel W).vertexLink A).src e =
              ((wiringSurfaceModel W).vertexLink A).src η ∧ oppEdgeLine e.1 = L) :=
        heq_set ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      exact Finset.card_pos.mpr ⟨((wiringSurfaceModel W).vertexLink A).rev η,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((wiringSurfaceModel W).vertexLink A).src_rev η, (Finset.mem_filter.mp hη_in).2.2⟩⟩
    have hh₀ : 1 ≤ degL L h₀ :=
      Finset.card_pos.mpr ⟨η₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hη₀_src, rfl⟩⟩
    exact False.elim (hno_cover (by omega)
      ⟨L, (hopp_props η₀).2.2.2.2, hparity_cover L h₀ (hopp_props η₀).2.2.2.2 hh₀ hstep⟩)
  · by_cases hHA2 : H_A.card = 2
    · obtain ⟨h₁, h₂, hne12, hHA_eq⟩ := Finset.card_eq_two.mp hHA2
      by_cases hadj : ∃ η₀ : ((wiringSurfaceModel W).vertexLink A).E,
          ((wiringSurfaceModel W).vertexLink A).src η₀ = h₁ ∧
          ((wiringSurfaceModel W).vertexLink A).tgt η₀ = h₂
      · obtain ⟨η₀, hη₀_src, hη₀_tgt⟩ := hadj
        have hex_η₁ : ∃ η₁ : ((wiringSurfaceModel W).vertexLink A).E,
            ((wiringSurfaceModel W).vertexLink A).src η₁ = h₁ ∧ η₁ ≠ η₀ := by
          have hlt : 1 < (Finset.univ.filter (fun η : ((wiringSurfaceModel W).vertexLink A).E ↦
              ((wiringSurfaceModel W).vertexLink A).src η = h₁)).card := by
            rw [vertexLink_src_filter_card W A h₁]; omega
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
          by_cases ha0 : a = η₀
          · exact ⟨b, (Finset.mem_filter.mp hb).2, by rw [← ha0]; exact hab.symm⟩
          · exact ⟨a, (Finset.mem_filter.mp ha).2, ha0⟩
        obtain ⟨η₁, hη₁_src, hη₁_ne⟩ := hex_η₁
        let L := oppEdgeLine η₁.1
        have hh₁_pos : 1 ≤ degL L h₁ :=
          Finset.card_pos.mpr ⟨η₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hη₁_src, rfl⟩⟩
        have heven12 : Even (degL L h₁ + degL L h₂) := by
          have h := hdegL_even_sum L
          rwa [hHA_eq, Finset.sum_pair hne12] at h
        have hle1 := hdegL_le_two L h₁
        have hle2 := hdegL_le_two L h₂
        have hpair₁ := (vertexLink_pair_eq_filter W hη₁_ne.symm hη₀_src hη₁_src).symm
        have hh₂_pos : 1 ≤ degL L h₂ := by
          by_cases h0_in : oppEdgeLine η₀.1 = L
          · exact Finset.card_pos.mpr ⟨((wiringSurfaceModel W).vertexLink A).rev η₀,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (((wiringSurfaceModel W).vertexLink A).src_rev _).trans hη₀_tgt, h0_in⟩⟩
          · have hdeg1_1 : degL L h₁ = 1 := by
              have heq_set : Finset.univ.filter (fun η : ((wiringSurfaceModel W).vertexLink A).E ↦
                    ((wiringSurfaceModel W).vertexLink A).src η = h₁ ∧ oppEdgeLine η.1 = L) =
                  {η₁} := by
                ext η
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                constructor
                · rintro ⟨hsrc, hL⟩
                  have hη_in : η ∈ ({η₀, η₁} : Finset ((wiringSurfaceModel W).vertexLink A).E) :=
                    hpair₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc⟩
                  rcases Finset.mem_insert.mp hη_in with rfl | h'
                  · exact False.elim (h0_in hL)
                  · exact Finset.mem_singleton.mp h'
                · rintro rfl; exact ⟨hη₁_src, rfl⟩
              dsimp only [degL]
              rw [heq_set, Finset.card_singleton]
            obtain ⟨k, hk⟩ := heven12
            omega
        have hstep : ∀ η : ((wiringSurfaceModel W).vertexLink A).E,
            1 ≤ degL L (((wiringSurfaceModel W).vertexLink A).src η) →
            1 ≤ degL L (((wiringSurfaceModel W).vertexLink A).tgt η) := fun η hpos ↦ by
          by_cases hFL : oppEdgeLine η.1 = L
          · exact Finset.card_pos.mpr ⟨((wiringSurfaceModel W).vertexLink A).rev η,
              Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, ((wiringSurfaceModel W).vertexLink A).src_rev η, hFL⟩⟩
          · by_cases h1 : ((wiringSurfaceModel W).vertexLink A).src η = h₁
            · have hη_in : η ∈ ({η₀, η₁} : Finset ((wiringSurfaceModel W).vertexLink A).E) :=
                hpair₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
              rcases Finset.mem_insert.mp hη_in with rfl | h'
              · rwa [hη₀_tgt]
              · rw [Finset.mem_singleton.mp h'] at hFL; exact False.elim (hFL rfl)
            · by_cases h2 : ((wiringSurfaceModel W).vertexLink A).src η = h₂
              · obtain ⟨η₂, hη₂⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hh₂_pos)
                obtain ⟨_, h2src, h2L⟩ := Finset.mem_filter.mp hη₂
                by_cases h0L : oppEdgeLine η₀.1 = L
                · have hdeg1_2 : degL L h₁ = 2 := by
                    have hsub : ({η₀, η₁} : Finset ((wiringSurfaceModel W).vertexLink A).E) ⊆
                        Finset.univ.filter (fun e : ((wiringSurfaceModel W).vertexLink A).E ↦
                          ((wiringSurfaceModel W).vertexLink A).src e = h₁ ∧
                            oppEdgeLine e.1 = L) := by
                      intro e he
                      rcases Finset.mem_insert.mp he with rfl | he'
                      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hη₀_src, h0L⟩
                      · obtain rfl := Finset.mem_singleton.mp he'
                        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hη₁_src, rfl⟩
                    have hge2 : 2 ≤ degL L h₁ :=
                      (Finset.card_pair hη₁_ne.symm).symm.le.trans (Finset.card_le_card hsub)
                    omega
                  have hdeg2_2 : degL L h₂ = 2 := by
                    obtain ⟨k, hk⟩ := heven12
                    omega
                  have heq_set : Finset.univ.filter
                        (fun e : ((wiringSurfaceModel W).vertexLink A).E ↦
                          ((wiringSurfaceModel W).vertexLink A).src e = h₂ ∧
                            oppEdgeLine e.1 = L) =
                      Finset.univ.filter (fun e : ((wiringSurfaceModel W).vertexLink A).E ↦
                        ((wiringSurfaceModel W).vertexLink A).src e = h₂) :=
                    Finset.eq_of_subset_of_card_le
                      (fun _ he ↦ Finset.mem_filter.mpr
                        ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩)
                      (by
                        dsimp only [degL] at hdeg2_2
                        rw [vertexLink_src_filter_card W A h₂]
                        exact hdeg2_2.symm.le)
                  have hη_in : η ∈ Finset.univ.filter
                        (fun e : ((wiringSurfaceModel W).vertexLink A).E ↦
                          ((wiringSurfaceModel W).vertexLink A).src e = h₂ ∧
                            oppEdgeLine e.1 = L) :=
                    heq_set ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
                  exact False.elim (hFL (Finset.mem_filter.mp hη_in).2.2)
                · have hrev_ne : ((wiringSurfaceModel W).vertexLink A).rev η₀ ≠ η₂ := fun heq ↦
                    h0L (by
                      rw [show η₀.1 = (((wiringSurfaceModel W).vertexLink A).rev η₀).1 from rfl,
                        heq]
                      exact h2L)
                  have hpair₂ := (vertexLink_pair_eq_filter W hrev_ne
                    ((((wiringSurfaceModel W).vertexLink A).src_rev _).trans hη₀_tgt) h2src).symm
                  have hη_in : η ∈
                      ({((wiringSurfaceModel W).vertexLink A).rev η₀, η₂} :
                        Finset ((wiringSurfaceModel W).vertexLink A).E) :=
                    hpair₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
                  rcases Finset.mem_insert.mp hη_in with h_rev | h'
                  · rw [h_rev, ((wiringSurfaceModel W).vertexLink A).tgt_rev, hη₀_src]
                    exact hh₁_pos
                  · rw [Finset.mem_singleton.mp h'] at hFL; exact False.elim (hFL h2L)
              · have hnotH : ((wiringSurfaceModel W).vertexLink A).src η ∉ H_A := by
                  rw [hHA_eq, Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨h1, h2⟩
                obtain ⟨η', hη'⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hpos)
                obtain ⟨_, hsrc', hL'⟩ := Finset.mem_filter.mp hη'
                exact False.elim (hFL ((hopp_eq_of_not_H hnotH rfl hsrc').trans hL'))
        exact False.elim (hno_cover (by omega)
          ⟨L, (hopp_props η₁).2.2.2.2, hparity_cover L h₁ (hopp_props η₁).2.2.2.2 hh₁_pos hstep⟩)
      · have hno_loop : ∀ η : ((wiringSurfaceModel W).vertexLink A).E,
            ((wiringSurfaceModel W).vertexLink A).src η ≠
              ((wiringSurfaceModel W).vertexLink A).tgt η := by
          rintro ⟨c, b⟩ h
          have hst := congrArg (fun x : ((wiringSurfaceModel W).vertexLink A).V ↦
            geomEdgeLine W x.1.1) h
          rw [hv_tgt c b] at hst
          have hf := congrArg (fun e : WiringDart W ↦ geomEdgeLine W e.1) (hv_src_false c)
          have ht := congrArg (fun e : WiringDart W ↦ geomEdgeLine W e.1) (hv_src_true c)
          change geomEdgeLine W (((wiringSurfaceModel W).vertexLink A).src (c, false)).1.1 =
            geomEdgeLine W ((wiringSurfaceModel W).incoming c.1).1 at hf
          cases b
          · exact corner_geomEdgeLine_ne W c.1 (hf.symm.trans (hst.trans ht))
          · exact (corner_geomEdgeLine_ne W c.1).symm (ht.symm.trans (hst.trans hf))
        let E₁ := Finset.univ.filter fun η : ((wiringSurfaceModel W).vertexLink A).E ↦
          ((wiringSurfaceModel W).vertexLink A).src η = h₁ ∨
            ((wiringSurfaceModel W).vertexLink A).src η = h₂
        have hE₁_card : E₁.card = 4 := by
          have hdisj : Disjoint
              (Finset.univ.filter fun η : ((wiringSurfaceModel W).vertexLink A).E ↦
                ((wiringSurfaceModel W).vertexLink A).src η = h₁)
              (Finset.univ.filter fun η : ((wiringSurfaceModel W).vertexLink A).E ↦
                ((wiringSurfaceModel W).vertexLink A).src η = h₂) :=
            Finset.disjoint_left.mpr fun η ha hb ↦
              hne12 ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
          have hunion : E₁ =
              (Finset.univ.filter fun η : ((wiringSurfaceModel W).vertexLink A).E ↦
                ((wiringSurfaceModel W).vertexLink A).src η = h₁) ∪
              (Finset.univ.filter fun η : ((wiringSurfaceModel W).vertexLink A).E ↦
                ((wiringSurfaceModel W).vertexLink A).src η = h₂) := by
            ext η; simp [E₁]
          rw [hunion, Finset.card_union_of_disjoint hdisj,
            vertexLink_src_filter_card W A h₁, vertexLink_src_filter_card W A h₂]
        have hinj : Function.Injective (fun η : E₁ ↦ η.1.1) := by
          have hno_adj : ∀ (c₁ : C_A) (b : Bool),
              (((wiringSurfaceModel W).vertexLink A).src (c₁, b) = h₁ ∨
                ((wiringSurfaceModel W).vertexLink A).src (c₁, b) = h₂) →
              (((wiringSurfaceModel W).vertexLink A).src (c₁, !b) = h₁ ∨
                ((wiringSurfaceModel W).vertexLink A).src (c₁, !b) = h₂) → False := by
            intro c₁ b hb1 hb2
            have htgt : ((wiringSurfaceModel W).vertexLink A).tgt (c₁, b) =
                ((wiringSurfaceModel W).vertexLink A).src (c₁, !b) := hv_tgt c₁ b
            have hne_st := hno_loop (c₁, b)
            rcases hb1 with h | h <;> rcases hb2 with k | k
            · exact hne_st (h.trans (htgt.trans k).symm)
            · exact hadj ⟨(c₁, b), h, htgt.trans k⟩
            · exact hadj ⟨((wiringSurfaceModel W).vertexLink A).rev (c₁, b),
                (((wiringSurfaceModel W).vertexLink A).src_rev _).trans (htgt.trans k),
                (((wiringSurfaceModel W).vertexLink A).tgt_rev _).trans h⟩
            · exact hne_st (h.trans (htgt.trans k).symm)
          rintro ⟨⟨c₁, b₁⟩, hη₁⟩ ⟨⟨c₂, b₂⟩, hη₂⟩ hceq
          dsimp only at hceq
          subst hceq
          cases b₁ <;> cases b₂
          · rfl
          · exact False.elim (hno_adj c₁ false (Finset.mem_filter.mp hη₁).2
              (Finset.mem_filter.mp hη₂).2)
          · exact False.elim (hno_adj c₁ true (Finset.mem_filter.mp hη₁).2
              (Finset.mem_filter.mp hη₂).2)
          · rfl
        have hmem_T : ∀ η : E₁, η.1.1 ∈ T_set := by
          rintro ⟨⟨c, b⟩, hη⟩
          have hs : ((wiringSurfaceModel W).vertexLink A).src (c, b) ∈ H_A := by
            rw [hHA_eq, Finset.mem_insert, Finset.mem_singleton]
            exact (Finset.mem_filter.mp hη).2
          cases b
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hs⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hs⟩
        have hle := Finset.card_le_card_of_injOn
          (fun η : ((wiringSurfaceModel W).vertexLink A).E ↦ η.1)
          (fun η hη ↦ hmem_T ⟨η, hη⟩)
          (fun a ha b hb hab ↦ congrArg Subtype.val (@hinj ⟨a, ha⟩ ⟨b, hb⟩ hab))
        omega
    · have hHA3 : 3 ≤ H_A.card := by omega
      let E_in := Finset.univ.filter fun c : C_A ↦
        ((wiringSurfaceModel W).vertexLink A).src (c, true) ∈ H_A ∧
          ((wiringSurfaceModel W).vertexLink A).tgt (c, true) ∈ H_A
      let E_bd := Finset.univ.filter fun c : C_A ↦
        (((wiringSurfaceModel W).vertexLink A).src (c, true) ∈ H_A ∧
            ((wiringSurfaceModel W).vertexLink A).tgt (c, true) ∉ H_A) ∨
          (((wiringSurfaceModel W).vertexLink A).src (c, true) ∉ H_A ∧
            ((wiringSurfaceModel W).vertexLink A).tgt (c, true) ∈ H_A)
      have hdisj : Disjoint E_in E_bd := Finset.disjoint_left.mpr fun c ha hb ↦ by
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp ha
        rcases (Finset.mem_filter.mp hb).2 with ⟨_, hb2⟩ | ⟨hb1, _⟩ <;> tauto
      have hsub_T : E_in ∪ E_bd ⊆ T_set := fun c hc ↦ by
        rcases Finset.mem_union.mp hc with h | h
        · obtain ⟨_, h1, _⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩
        · rcases (Finset.mem_filter.mp h).2 with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2⟩
      have hcard_sum : 2 * E_in.card + E_bd.card = 2 * H_A.card := by
        have hL : 2 * H_A.card =
            ∑ x ∈ H_A, (Finset.univ.filter (fun η : ((wiringSurfaceModel W).vertexLink A).E ↦
              ((wiringSurfaceModel W).vertexLink A).src η = x)).card := by
          calc 2 * H_A.card = ∑ _ ∈ H_A, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ = _ := Finset.sum_congr rfl fun x _ ↦ (vertexLink_src_filter_card W A x).symm
        have hswap : (∑ x ∈ H_A,
              (Finset.univ.filter (fun η : ((wiringSurfaceModel W).vertexLink A).E ↦
                ((wiringSurfaceModel W).vertexLink A).src η = x)).card) =
            ∑ η : ((wiringSurfaceModel W).vertexLink A).E,
              (if ((wiringSurfaceModel W).vertexLink A).src η ∈ H_A then 1 else 0) := by
          calc ∑ x ∈ H_A,
                (Finset.univ.filter (fun η : ((wiringSurfaceModel W).vertexLink A).E ↦
                  ((wiringSurfaceModel W).vertexLink A).src η = x)).card
              = ∑ x ∈ H_A, ∑ η : ((wiringSurfaceModel W).vertexLink A).E,
                  (if ((wiringSurfaceModel W).vertexLink A).src η = x then 1 else 0) :=
                  Finset.sum_congr rfl fun x _ ↦ by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            _ = ∑ η : ((wiringSurfaceModel W).vertexLink A).E,
                  ∑ x ∈ H_A,
                    (if ((wiringSurfaceModel W).vertexLink A).src η = x then 1 else 0) :=
                  Finset.sum_comm
            _ = ∑ η : ((wiringSurfaceModel W).vertexLink A).E,
                  (if ((wiringSurfaceModel W).vertexLink A).src η ∈ H_A then 1 else 0) :=
                  Finset.sum_congr rfl fun η _ ↦ by
                    by_cases h : ((wiringSurfaceModel W).vertexLink A).src η ∈ H_A <;> simp [h]
        have hR : (∑ η : ((wiringSurfaceModel W).vertexLink A).E,
              (if ((wiringSurfaceModel W).vertexLink A).src η ∈ H_A then 1 else 0)) =
            ∑ c : C_A,
              ((if ((wiringSurfaceModel W).vertexLink A).src (c, true) ∈ H_A then 1 else 0) +
                (if ((wiringSurfaceModel W).vertexLink A).tgt (c, true) ∈ H_A then 1 else 0)) := by
          let e : ((wiringSurfaceModel W).vertexLink A).E ≃ C_A × Bool :=
            { toFun := fun η ↦ η, invFun := fun p ↦ p, left_inv := fun _ ↦ rfl,
              right_inv := fun _ ↦ rfl }
          rw [Fintype.sum_equiv e
              (fun η ↦ if ((wiringSurfaceModel W).vertexLink A).src η ∈ H_A then 1 else 0)
              (fun p : C_A × Bool ↦
                if ((wiringSurfaceModel W).vertexLink A).src p ∈ H_A then 1 else 0) (fun _ ↦ rfl),
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Fintype.sum_bool, hv_tgt c true, Bool.not_true, add_comm]
        have hR2 : (∑ c : C_A,
              ((if ((wiringSurfaceModel W).vertexLink A).src (c, true) ∈ H_A then 1 else 0) +
                (if ((wiringSurfaceModel W).vertexLink A).tgt (c, true) ∈ H_A then 1 else 0))) =
            2 * E_in.card + E_bd.card := by
          have hite : ∑ c : C_A, (if c ∈ E_in then 2 else if c ∈ E_bd then 1 else 0) =
              (∑ c : C_A, if c ∈ E_in then 2 else 0) +
              (∑ c : C_A, if c ∈ E_bd then 1 else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            by_cases hc1 : c ∈ E_in <;> by_cases hc2 : c ∈ E_bd
            · exact False.elim (Finset.disjoint_left.mp hdisj hc1 hc2)
            · simp [hc1, hc2]
            · simp [hc1, hc2]
            · simp [hc1, hc2]
          have h1 : 2 * E_in.card + E_bd.card =
              ∑ c : C_A, (if c ∈ E_in then 2 else if c ∈ E_bd then 1 else 0) := by
            rw [hite, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter, Finset.univ_inter,
              Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_comm _ 2, mul_one]
          rw [h1]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases h1c : ((wiringSurfaceModel W).vertexLink A).src (c, true) ∈ H_A <;>
            by_cases h2c : ((wiringSurfaceModel W).vertexLink A).tgt (c, true) ∈ H_A <;>
            simp [E_in, E_bd, h1c, h2c]
        omega
      by_cases hbd0 : E_bd.card = 0
      · have hbd_emp : E_bd = ∅ := Finset.card_eq_zero.mp hbd0
        have hstep : ∀ η : ((wiringSurfaceModel W).vertexLink A).E,
            ((wiringSurfaceModel W).vertexLink A).src η ∈ H_A →
            ((wiringSurfaceModel W).vertexLink A).tgt η ∈ H_A := by
          rintro ⟨c, b⟩ hs
          by_contra ht
          have hmem : c ∈ E_bd := by
            cases b
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨ht, hs⟩⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hs, ht⟩⟩
          rw [hbd_emp] at hmem
          cases hmem
        obtain ⟨h₀, hh₀⟩ := Finset.card_pos.mp (by omega : 0 < H_A.card)
        have hconn := (((wiringSurfaceModel W).hasSurfaceLink_iff A).mp
          ((wiringSurfaceModel W).hasSurfaceLink A)).2.1
        have hpre := (TauCeti.SerreGraph.connected_iff _).mp hconn |>.2
        have hall_H : ∀ x : ((wiringSurfaceModel W).vertexLink A).V, x ∈ H_A := fun x ↦ by
          obtain ⟨p⟩ := (TauCeti.SerreGraph.preconnected_iff _).mp hpre h₀ x
          induction p with
          | nil => exact hh₀
          | @cons _ _ _ step ih => exact by rw [← step.2.2]; exact hstep step.1 (by rwa [step.2.1])
        have hT_univ : T_set = Finset.univ := by
          ext c; simp [T_set, hall_H (((wiringSurfaceModel W).vertexLink A).src (c, true))]
        rw [hT_univ, Finset.card_univ, ← Nat.card_eq_fintype_card, card_corner_at_eq_two_mul W A]
        omega
      · have hle := (Finset.card_union_of_disjoint hdisj) ▸ Finset.card_le_card hsub_T
        omega

/-- **High-multiplicity vertex triangle budget (Part 2)**: for any vertex `A` of
`wiringSurfaceModel W` with multiplicity `r ≥ 3` (when all vertices have multiplicity at most
`n - 2`), the triangle-corner discharge weight satisfies
`6 * T_{A, 1} + 5 * T_{A, 2} ≤ 12 * r - 4`. -/
theorem vertex_triangle_discharge_le {n : ℕ} (W : WiringDiagram n)
    (hmax : ∀ v : (wiringSurfaceModel W).graph.V, (wiringSurfaceModel W).lineMultiplicity v ≤ n - 2)
    {A : (wiringSurfaceModel W).graph.V} (hr : 3 ≤ (wiringSurfaceModel W).lineMultiplicity A) :
    6 * Nat.card {c : (wiringSurfaceModel W).Corner //
        (wiringSurfaceModel W).cornerVertex c = A ∧
        (wiringSurfaceModel W).sides c.1 = 3 ∧
        (wiringSurfaceModel W).lineMultiplicity
          ((wiringSurfaceModel W).cornerVertex ((wiringSurfaceModel W).nextCorner c)) = 2 ∧
        (wiringSurfaceModel W).lineMultiplicity
          ((wiringSurfaceModel W).cornerVertex ((wiringSurfaceModel W).prevCorner c)) = 2} +
      5 * Nat.card {c : (wiringSurfaceModel W).Corner //
        (wiringSurfaceModel W).cornerVertex c = A ∧
        (wiringSurfaceModel W).sides c.1 = 3 ∧
        (3 ≤ (wiringSurfaceModel W).lineMultiplicity
            ((wiringSurfaceModel W).cornerVertex ((wiringSurfaceModel W).nextCorner c)) ∨
          3 ≤ (wiringSurfaceModel W).lineMultiplicity
            ((wiringSurfaceModel W).cornerVertex ((wiringSurfaceModel W).prevCorner c)))} ≤
      12 * (wiringSurfaceModel W).lineMultiplicity A - 4 := by
  classical
  let S := wiringSurfaceModel W
  have hr' : 3 ≤ S.lineMultiplicity A := hr
  change 6 * Nat.card {c : S.Corner // S.cornerVertex c = A ∧ S.sides c.1 = 3 ∧
      S.lineMultiplicity (S.cornerVertex (S.nextCorner c)) = 2 ∧
      S.lineMultiplicity (S.cornerVertex (S.prevCorner c)) = 2} +
    5 * Nat.card {c : S.Corner // S.cornerVertex c = A ∧ S.sides c.1 = 3 ∧
      (3 ≤ S.lineMultiplicity (S.cornerVertex (S.nextCorner c)) ∨
        3 ≤ S.lineMultiplicity (S.cornerVertex (S.prevCorner c)))} ≤
    12 * S.lineMultiplicity A - 4
  let C_A := {c : S.Corner // S.cornerVertex c = A}
  let : Fintype C_A := @Fintype.ofFinite _ Subtype.finite
  let F₁ : Finset C_A := Finset.univ.filter fun c : C_A ↦
    S.sides c.1.1 = 3 ∧
      S.lineMultiplicity (S.cornerVertex (S.nextCorner c.1)) = 2 ∧
      S.lineMultiplicity (S.cornerVertex (S.prevCorner c.1)) = 2
  let F₂ : Finset C_A := Finset.univ.filter fun c : C_A ↦
    S.sides c.1.1 = 3 ∧
      (3 ≤ S.lineMultiplicity (S.cornerVertex (S.nextCorner c.1)) ∨
        3 ≤ S.lineMultiplicity (S.cornerVertex (S.prevCorner c.1)))
  have hT_card_eq : ∀ (P : S.Corner → Prop) [DecidablePred (fun c : C_A ↦ P c.1)],
      Nat.card {c : S.Corner // S.cornerVertex c = A ∧ P c} =
        (Finset.univ.filter fun c : C_A ↦ P c.1).card := by
    intro P _
    let eqv : {c : S.Corner // S.cornerVertex c = A ∧ P c} ≃ {c : C_A // P c.1} :=
      { toFun := fun ⟨c, hcA, h⟩ ↦ ⟨⟨c, hcA⟩, h⟩, invFun := fun ⟨⟨c, hcA⟩, h⟩ ↦ ⟨c, hcA, h⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hT₁_eq : Nat.card {c : S.Corner // S.cornerVertex c = A ∧ S.sides c.1 = 3 ∧
      S.lineMultiplicity (S.cornerVertex (S.nextCorner c)) = 2 ∧
      S.lineMultiplicity (S.cornerVertex (S.prevCorner c)) = 2} = F₁.card := hT_card_eq _
  have hT₂_eq : Nat.card {c : S.Corner // S.cornerVertex c = A ∧ S.sides c.1 = 3 ∧
      (3 ≤ S.lineMultiplicity (S.cornerVertex (S.nextCorner c)) ∨
        3 ≤ S.lineMultiplicity (S.cornerVertex (S.prevCorner c)))} = F₂.card := hT_card_eq _
  have hdisj : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun c h1 h2 ↦ by
    obtain ⟨_, h1n, h1p⟩ := (Finset.mem_filter.mp h1).2
    rcases (Finset.mem_filter.mp h2).2.2 with h | h <;> omega
  have htot : (Finset.univ : Finset C_A).card = 2 * S.lineMultiplicity A := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_corner_at_eq_two_mul W A]
  have hunion_le : F₁.card + F₂.card ≤ 2 * S.lineMultiplicity A := by
    rw [← Finset.card_union_of_disjoint hdisj, ← htot]
    exact Finset.card_le_univ _
  rw [hT₁_eq, hT₂_eq]
  by_cases hall : ∀ c : S.Corner, S.cornerVertex c = A → S.sides c.1 = 3
  · have h4 : 4 ≤ F₂.card := hT₂_eq ▸ four_le_triangle_other_high_of_all_triangles W hmax hr hall
    have hunion_eq : F₁ ∪ F₂ = Finset.univ := by
      ext c
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      have hc3 := hall c.1 c.2
      have h2n := two_le_lineMultiplicity_wiring W (S.cornerVertex (S.nextCorner c.1))
      have h2p := two_le_lineMultiplicity_wiring W (S.cornerVertex (S.prevCorner c.1))
      change 2 ≤ S.lineMultiplicity (S.cornerVertex (S.nextCorner c.1)) at h2n
      change 2 ≤ S.lineMultiplicity (S.cornerVertex (S.prevCorner c.1)) at h2p
      by_cases hnp : S.lineMultiplicity (S.cornerVertex (S.nextCorner c.1)) = 2 ∧
          S.lineMultiplicity (S.cornerVertex (S.prevCorner c.1)) = 2
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc3, hnp.1, hnp.2⟩
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc3, by omega⟩
    have hsum_eq : F₁.card + F₂.card = 2 * S.lineMultiplicity A := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion_eq, htot]
    omega
  · push Not at hall
    obtain ⟨c₀, hc₀A, hc₀_ne⟩ := hall
    have hc₀_not : (⟨c₀, hc₀A⟩ : C_A) ∉ F₁ ∪ F₂ := fun hm ↦ by
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact hc₀_ne (Finset.mem_filter.mp h1).2.1
      · exact hc₀_ne (Finset.mem_filter.mp h2).2.1
    have hlt : F₁.card + F₂.card < (Finset.univ : Finset C_A).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun heq ↦ hc₀_not (heq ▸ Finset.mem_univ _)⟩)
    omega

end VertexTriangleBudget

section ShnurnikovDischarging

/-- **Euler–discharging identity on `wiringSurfaceModel W`**:
`4 * (2 t_2 + 3 t_3 - 16 - ∑ r ∈ Icc 4 (n + 1), (4r - 15) t_r)` equals the integer sum of initial
discharging weights `(12 r - 4)` on high-multiplicity vertices (`r ≥ 3`) and `(18 m - 64)` on
non-triangular faces (`m ≥ 4`), minus `10 p_3`. -/
theorem shnurnikov_wiringSurfaceModel_identity {n : ℕ} (W : WiringDiagram n) :
    (4 : ℤ) * (2 * (wiringSurfaceModel W).vertexCountOfMultiplicity 2 +
        3 * (wiringSurfaceModel W).vertexCountOfMultiplicity 3 - 16 -
        ∑ r ∈ Finset.Icc 4 (n + 1),
          ((4 * (r : ℤ) - 15) * (wiringSurfaceModel W).vertexCountOfMultiplicity r)) =
      (∑ᶠ v : (wiringSurfaceModel W).graph.V,
          if 3 ≤ (wiringSurfaceModel W).lineMultiplicity v
          then 12 * ((wiringSurfaceModel W).lineMultiplicity v : ℤ) - 4 else 0) +
        (∑ᶠ f : (wiringSurfaceModel W).Face,
          if 4 ≤ (wiringSurfaceModel W).sides f
          then 18 * ((wiringSurfaceModel W).sides f : ℤ) - 64 else 0) -
        10 * ((wiringSurfaceModel W).faceCountOfSides 3 : ℤ) := by
  classical
  let S := wiringSurfaceModel W
  let : Fintype S.graph.V := Fintype.ofFinite _
  let : Fintype S.Face := Fintype.ofFinite _
  have hS := isProjectiveArrangementCellulation_wiringSurfaceModel W
  have hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ n + 1 := lineMultiplicity_le_add_one W
  have hV_sum := TauCeti.SurfaceModel.card_vertex_eq_sum_vertexCountOfMultiplicity hM
  have hE_sum :=
    TauCeti.SurfaceModel.finsum_lineMultiplicity_eq_sum_mul_vertexCountOfMultiplicity hM
  have hE_card := TauCeti.SurfaceModel.card_geomEdge_eq_finsum_lineMultiplicity hS
  have h2E := TauCeti.SurfaceModel.finsum_sides_eq_two_mul_card_geomEdge hS.boundaryDarts_eq_empty
  have heuler : (1 : ℤ) = (Nat.card S.graph.V : ℤ) - (Nat.card S.graph.GeomEdge : ℤ) +
      (Nat.card S.Face : ℤ) := by
    rw [← eulerChar_wiringSurfaceModel W, S.eulerChar_def]
  have hrange : Finset.range (n + 1 + 1) =
      insert 0 (insert 1 (insert 2 (insert 3 (Finset.Icc 4 (n + 1))))) := by
    have h2n := W.two_le
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hvt0 : S.vertexCountOfMultiplicity 0 = 0 :=
    TauCeti.SurfaceModel.vertexCountOfMultiplicity_eq_zero_of_lt_two hS (by decide)
  have hvt1 : S.vertexCountOfMultiplicity 1 = 0 :=
    TauCeti.SurfaceModel.vertexCountOfMultiplicity_eq_zero_of_lt_two hS (by decide)
  have hV_expand : (Nat.card S.graph.V : ℤ) =
      (S.vertexCountOfMultiplicity 2 : ℤ) + (S.vertexCountOfMultiplicity 3 : ℤ) +
        ∑ r ∈ Finset.Icc 4 (n + 1), (S.vertexCountOfMultiplicity r : ℤ) := by
    rw [hV_sum, hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), hvt0, hvt1]
    push_cast; ring
  have hE_expand : (Nat.card S.graph.GeomEdge : ℤ) =
      2 * (S.vertexCountOfMultiplicity 2 : ℤ) + 3 * (S.vertexCountOfMultiplicity 3 : ℤ) +
        ∑ r ∈ Finset.Icc 4 (n + 1), (r : ℤ) * (S.vertexCountOfMultiplicity r : ℤ) := by
    rw [hE_card, hE_sum, hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), hvt0, hvt1]
    push_cast; ring
  have hvt2_card : (∑ v : S.graph.V, if S.lineMultiplicity v = 2 then (1 : ℤ) else 0) =
      (S.vertexCountOfMultiplicity 2 : ℤ) := by
    rw [TauCeti.SurfaceModel.vertexCountOfMultiplicity_def, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
    simp only [Set.mem_ofPred_eq, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
  have hp3_card : (∑ f : S.Face, if S.sides f = 3 then (1 : ℤ) else 0) =
      (S.faceCountOfSides 3 : ℤ) := by
    rw [S.faceCountOfSides_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
    simp only [Set.mem_ofPred_eq, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
  have hv_charge : (∑ᶠ v : S.graph.V,
      if 3 ≤ S.lineMultiplicity v then 12 * (S.lineMultiplicity v : ℤ) - 4 else 0) =
      12 * (Nat.card S.graph.GeomEdge : ℤ) - 4 * (Nat.card S.graph.V : ℤ) -
        20 * (S.vertexCountOfMultiplicity 2 : ℤ) := by
    rw [finsum_eq_sum_of_fintype]
    have hrewrite : (∑ v : S.graph.V,
        if 3 ≤ S.lineMultiplicity v then 12 * (S.lineMultiplicity v : ℤ) - 4 else 0) =
        ∑ v : S.graph.V, (12 * (S.lineMultiplicity v : ℤ) - 4 -
          if S.lineMultiplicity v = 2 then 20 else 0) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have h2 := two_le_lineMultiplicity_wiring W v
      change 2 ≤ S.lineMultiplicity v at h2
      split_ifs <;> omega
    rw [hrewrite, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_comm]
    have hE_v : (∑ v : S.graph.V, (S.lineMultiplicity v : ℤ)) =
        (Nat.card S.graph.GeomEdge : ℤ) := by
      have h := hE_card
      rw [finsum_eq_sum_of_fintype] at h
      exact_mod_cast h.symm
    have h20 : (∑ v : S.graph.V, if S.lineMultiplicity v = 2 then (20 : ℤ) else 0) =
        20 * (S.vertexCountOfMultiplicity 2 : ℤ) := by
      rw [← hvt2_card, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
    rw [hE_v, h20]
    ring
  have hf_charge : (∑ᶠ f : S.Face,
      if 4 ≤ S.sides f then 18 * (S.sides f : ℤ) - 64 else 0) =
      36 * (Nat.card S.graph.GeomEdge : ℤ) - 64 * (Nat.card S.Face : ℤ) +
        10 * (S.faceCountOfSides 3 : ℤ) := by
    rw [finsum_eq_sum_of_fintype]
    have hrewrite : (∑ f : S.Face, if 4 ≤ S.sides f then 18 * (S.sides f : ℤ) - 64 else 0) =
        ∑ f : S.Face, (18 * (S.sides f : ℤ) - 64 +
          if S.sides f = 3 then 10 else 0) := by
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      have h3 := three_le_sides_wiring W f
      change 3 ≤ S.sides f at h3
      split_ifs <;> omega
    rw [hrewrite, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_comm]
    have h2E_f : (∑ f : S.Face, (S.sides f : ℤ)) = 2 * (Nat.card S.graph.GeomEdge : ℤ) := by
      have h := h2E
      rw [finsum_eq_sum_of_fintype] at h
      exact_mod_cast h
    have h10 : (∑ f : S.Face, if S.sides f = 3 then (10 : ℤ) else 0) =
        10 * (S.faceCountOfSides 3 : ℤ) := by
      rw [← hp3_card, Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ ↦ by split_ifs <;> ring
    rw [h2E_f, h10]
    ring
  rw [hv_charge, hf_charge]
  have hsum_split : (∑ r ∈ Finset.Icc 4 (n + 1),
      ((4 * (r : ℤ) - 15) * (S.vertexCountOfMultiplicity r : ℤ))) =
      4 * (∑ r ∈ Finset.Icc 4 (n + 1), (r : ℤ) * (S.vertexCountOfMultiplicity r : ℤ)) -
        15 * (∑ r ∈ Finset.Icc 4 (n + 1), (S.vertexCountOfMultiplicity r : ℤ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsum_split]
  linarith [heuler, hV_expand, hE_expand]

/-- **Shnurnikov's $t_k$-inequality on wiring surface models**: if `W : WiringDiagram n` on
`n ≥ 4` wires satisfies `lineMultiplicity v ≤ n - 2` for every vertex `v`, then in `ℤ`:
`16 + ∑ r ∈ Icc 4 (n + 1), (4r - 15) t_r ≤ 2 t_2 + 3 t_3`. -/
theorem shnurnikov_wiringSurfaceModel {n : ℕ} (W : WiringDiagram n)
    (hn : 4 ≤ n)
    (hmax : ∀ v : (wiringSurfaceModel W).graph.V,
      (wiringSurfaceModel W).lineMultiplicity v ≤ n - 2) :
    (16 : ℤ) + ∑ r ∈ Finset.Icc 4 (n + 1),
        ((4 * (r : ℤ) - 15) * ((wiringSurfaceModel W).vertexCountOfMultiplicity r : ℤ)) ≤
      2 * ((wiringSurfaceModel W).vertexCountOfMultiplicity 2 : ℤ) +
        3 * ((wiringSurfaceModel W).vertexCountOfMultiplicity 3 : ℤ) := by
  classical
  let S := wiringSurfaceModel W
  let : Fintype S.Corner := Fintype.ofFinite _
  let : Fintype S.graph.V := Fintype.ofFinite _
  let : Fintype S.Face := Fintype.ofFinite _
  let vSend (c : S.Corner) : ℤ :=
    if S.sides c.1 = 3 ∧ 3 ≤ S.lineMultiplicity (S.cornerVertex c) then
      if S.lineMultiplicity (S.cornerVertex (S.nextCorner c)) = 2 ∧
          S.lineMultiplicity (S.cornerVertex (S.prevCorner c)) = 2 then 6 else 5
    else 0
  let fSend (c' : S.Corner) : ℤ :=
    if 4 ≤ S.sides c'.1 ∧ S.sides (oppCorner W c').1 = 3 ∧
        S.lineMultiplicity (S.graph.src (S.outgoing c')) = 2 ∧
        S.lineMultiplicity (S.graph.tgt (S.outgoing c')) = 2 then 4 else 0
  have hv_bound : (∑ c : S.Corner, vSend c) ≤
      ∑ᶠ v : S.graph.V,
        if 3 ≤ S.lineMultiplicity v then 12 * (S.lineMultiplicity v : ℤ) - 4 else 0 := by
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise Finset.univ S.cornerVertex vSend]
    refine Finset.sum_le_sum fun A _ ↦ ?_
    by_cases hA : 3 ≤ S.lineMultiplicity A
    · simp only [hA, ↓reduceIte]
      let F₁ := Finset.univ.filter fun c : S.Corner ↦
        S.cornerVertex c = A ∧ S.sides c.1 = 3 ∧
          S.lineMultiplicity (S.cornerVertex (S.nextCorner c)) = 2 ∧
          S.lineMultiplicity (S.cornerVertex (S.prevCorner c)) = 2
      let F₂ := Finset.univ.filter fun c : S.Corner ↦
        S.cornerVertex c = A ∧ S.sides c.1 = 3 ∧
          (3 ≤ S.lineMultiplicity (S.cornerVertex (S.nextCorner c)) ∨
            3 ≤ S.lineMultiplicity (S.cornerVertex (S.prevCorner c)))
      have hfib : (∑ c ∈ Finset.univ.filter (fun c ↦ S.cornerVertex c = A), vSend c) =
          6 * (F₁.card : ℤ) + 5 * (F₂.card : ℤ) := by
        have h6 : 6 * (F₁.card : ℤ) = ∑ c : S.Corner, if c ∈ F₁ then (6 : ℤ) else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have h5 : 5 * (F₂.card : ℤ) = ∑ c : S.Corner, if c ∈ F₂ then (5 : ℤ) else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [h6, h5, ← Finset.sum_add_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hcA : S.cornerVertex c = A
        · by_cases hc3 : S.sides c.1 = 3
          · have h2n := two_le_lineMultiplicity_wiring W (S.cornerVertex (S.nextCorner c))
            have h2p := two_le_lineMultiplicity_wiring W (S.cornerVertex (S.prevCorner c))
            change 2 ≤ S.lineMultiplicity (S.cornerVertex (S.nextCorner c)) at h2n
            change 2 ≤ S.lineMultiplicity (S.cornerVertex (S.prevCorner c)) at h2p
            by_cases hnp : S.lineMultiplicity (S.cornerVertex (S.nextCorner c)) = 2 ∧
                S.lineMultiplicity (S.cornerVertex (S.prevCorner c)) = 2
            · simp [vSend, F₁, F₂, hcA, hA, hc3, hnp]
            · simp only [vSend, F₁, F₂, hcA, hA, hc3, hnp, ↓reduceIte, Finset.mem_filter,
                Finset.mem_univ, true_and, and_false]
              have h3 : 3 ≤ S.lineMultiplicity (S.cornerVertex (S.nextCorner c)) ∨
                  3 ≤ S.lineMultiplicity (S.cornerVertex (S.prevCorner c)) := by omega
              simp [h3]
          · simp [vSend, F₁, F₂, hcA, hc3]
        · simp [vSend, F₁, F₂, hcA]
      rw [hfib]
      have hcard1 : F₁.card = Nat.card {c : S.Corner // S.cornerVertex c = A ∧ S.sides c.1 = 3 ∧
          S.lineMultiplicity (S.cornerVertex (S.nextCorner c)) = 2 ∧
          S.lineMultiplicity (S.cornerVertex (S.prevCorner c)) = 2} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hcard2 : F₂.card = Nat.card {c : S.Corner // S.cornerVertex c = A ∧ S.sides c.1 = 3 ∧
          (3 ≤ S.lineMultiplicity (S.cornerVertex (S.nextCorner c)) ∨
            3 ≤ S.lineMultiplicity (S.cornerVertex (S.prevCorner c)))} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hle := vertex_triangle_discharge_le W hmax hA
      change 6 * Nat.card {c : S.Corner // S.cornerVertex c = A ∧ S.sides c.1 = 3 ∧
          S.lineMultiplicity (S.cornerVertex (S.nextCorner c)) = 2 ∧
          S.lineMultiplicity (S.cornerVertex (S.prevCorner c)) = 2} +
        5 * Nat.card {c : S.Corner // S.cornerVertex c = A ∧ S.sides c.1 = 3 ∧
          (3 ≤ S.lineMultiplicity (S.cornerVertex (S.nextCorner c)) ∨
            3 ≤ S.lineMultiplicity (S.cornerVertex (S.prevCorner c)))} ≤
        12 * S.lineMultiplicity A - 4 at hle
      rw [← hcard1, ← hcard2] at hle
      omega
    · simp only [hA, ↓reduceIte]
      refine Finset.sum_nonpos fun c hc ↦ ?_
      have hcA : S.cornerVertex c = A := (Finset.mem_filter.mp hc).2
      simp [vSend, hcA, hA]
  have hf_bound : (∑ c' : S.Corner, fSend c') ≤
      ∑ᶠ f : S.Face, if 4 ≤ S.sides f then 18 * (S.sides f : ℤ) - 64 else 0 := by
    rw [finsum_eq_sum_of_fintype,
      ← Finset.sum_fiberwise Finset.univ (fun c' : S.Corner ↦ c'.1) fSend]
    have hfib_corner : ∀ f : S.Face,
        (∑ c' ∈ Finset.univ.filter (fun c' : S.Corner ↦ c'.1 = f), fSend c') =
          ∑ i : Fin (S.sides f), fSend ⟨f, i⟩ := fun f ↦ by
      symm
      refine Finset.sum_bij (fun i _ ↦ (⟨f, i⟩ : S.Corner))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun _ _ _ _ h ↦ by cases h; rfl) ?_ (fun _ _ ↦ rfl)
      rintro ⟨f', i'⟩ hc
      obtain rfl := (Finset.mem_filter.mp hc).2
      exact ⟨i', Finset.mem_univ _, rfl⟩
    refine Finset.sum_le_sum fun f _ ↦ ?_
    by_cases hf4 : 4 ≤ S.sides f
    · simp only [hf4, ↓reduceIte]
      by_cases hfeq4 : S.sides f = 4
      · let F_q := Finset.univ.filter fun i : Fin (S.sides f) ↦
          S.sides (oppCorner W ⟨f, i⟩).1 = 3 ∧
            S.lineMultiplicity (S.graph.src (S.outgoing ⟨f, i⟩)) = 2 ∧
            S.lineMultiplicity (S.graph.tgt (S.outgoing ⟨f, i⟩)) = 2
        have hfib : (∑ c' ∈ Finset.univ.filter (fun c' : S.Corner ↦ c'.1 = f), fSend c') =
            4 * (F_q.card : ℤ) := by
          have h4card : 4 * (F_q.card : ℤ) =
              ∑ i : Fin (S.sides f), if i ∈ F_q then (4 : ℤ) else 0 := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          rw [hfib_corner f, h4card]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [fSend, F_q, hf4]
        have hFq_le : F_q.card ≤ 2 := by
          have hle2 := card_quad_triangle_double_edges_le_two W hmax hfeq4
          change Nat.card {i : Fin (S.sides f) //
            S.sides (oppCorner W ⟨f, i⟩).1 = 3 ∧
            S.lineMultiplicity (S.graph.src (S.outgoing ⟨f, i⟩)) = 2 ∧
            S.lineMultiplicity (S.graph.tgt (S.outgoing ⟨f, i⟩)) = 2} ≤ 2 at hle2
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hle2
          convert hle2
        rw [hfib]
        omega
      · have hf5 : 5 ≤ S.sides f := by omega
        have hle_sum : (∑ i : Fin (S.sides f), fSend ⟨f, i⟩) ≤ 4 * (S.sides f : ℤ) := by
          calc ∑ i : Fin (S.sides f), fSend ⟨f, i⟩
              ≤ ∑ _ : Fin (S.sides f), (4 : ℤ) :=
                  Finset.sum_le_sum fun i _ ↦ by dsimp only [fSend]; split_ifs <;> omega
            _ = 4 * (S.sides f : ℤ) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        rw [hfib_corner f]
        omega
    · simp only [hf4, ↓reduceIte]
      refine Finset.sum_nonpos fun c' hc' ↦ ?_
      have hc'f : c'.1 = f := (Finset.mem_filter.mp hc').2
      simp [fSend, hc'f, hf4]
  have hopp_bij : (∑ c' : S.Corner, fSend c') = ∑ c : S.Corner, fSend (oppCorner W c) := by
    symm
    refine Finset.sum_bij (fun c _ ↦ oppCorner W c) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ by simpa only [oppCorner_oppCorner] using congrArg (oppCorner W) h)
      (fun c' _ ↦ ⟨oppCorner W c', Finset.mem_univ _, oppCorner_oppCorner W c'⟩)
      (fun _ _ ↦ rfl)
  have htri_bound : 10 * (S.faceCountOfSides 3 : ℤ) ≤
      (∑ c : S.Corner, vSend c) + ∑ c' : S.Corner, fSend c' := by
    rw [hopp_bij, ← Finset.sum_add_distrib,
      ← Finset.sum_fiberwise Finset.univ (fun c : S.Corner ↦ c.1)
        (fun c ↦ vSend c + fSend (oppCorner W c))]
    have hp3_sum : 10 * (S.faceCountOfSides 3 : ℤ) =
        ∑ f : S.Face, if S.sides f = 3 then (10 : ℤ) else 0 := by
      rw [S.faceCountOfSides_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
      simp only [Set.mem_ofPred_eq, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ ↦ by split_ifs <;> ring
    rw [hp3_sum]
    have hv_nn : ∀ c : S.Corner, 0 ≤ vSend c := fun c ↦ by dsimp only [vSend]; split_ifs <;> omega
    have hf_nn : ∀ c : S.Corner, 0 ≤ fSend c := fun c ↦ by dsimp only [fSend]; split_ifs <;> omega
    refine Finset.sum_le_sum fun f _ ↦ ?_
    by_cases hf3 : S.sides f = 3
    · simp only [hf3, ↓reduceIte]
      have hf3' : (wiringSurfaceModel W).sides f = 3 := hf3
      let c₀ : S.Corner := ⟨f, Fin.cast hf3'.symm 0⟩
      let c₁ : S.Corner := ⟨f, Fin.cast hf3'.symm 1⟩
      let c₂ : S.Corner := ⟨f, Fin.cast hf3'.symm 2⟩
      have hsum3 : (∑ c ∈ Finset.univ.filter (fun c : S.Corner ↦ c.1 = f),
            (vSend c + fSend (oppCorner W c))) =
          (vSend c₀ + fSend (oppCorner W c₀)) + (vSend c₁ + fSend (oppCorner W c₁)) +
            (vSend c₂ + fSend (oppCorner W c₂)) := by
        have hfib : (∑ c ∈ Finset.univ.filter (fun c : S.Corner ↦ c.1 = f),
              (vSend c + fSend (oppCorner W c))) =
            ∑ i : Fin 3, (vSend ⟨f, Fin.cast hf3'.symm i⟩ +
              fSend (oppCorner W ⟨f, Fin.cast hf3'.symm i⟩)) := by
          symm
          refine Finset.sum_bij (fun i _ ↦ (⟨f, Fin.cast hf3'.symm i⟩ : S.Corner))
            (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
            (fun a _ b _ h ↦ Fin.ext (congrArg (fun x : S.Corner ↦ x.2.val) h))
            (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
          rcases c with ⟨f', i'⟩
          obtain rfl := (Finset.mem_filter.mp hc).2
          exact ⟨Fin.cast hf3' i', Finset.mem_univ _, rfl⟩
        rw [hfib, Fin.sum_univ_three, add_assoc]
      rw [hsum3]
      have hnc0 : S.nextCorner c₀ = c₁ := by
        rw [S.nextCorner_def]; apply congrArg (Sigma.mk f); apply Fin.ext
        have : NeZero (S.sides f) := ⟨by omega⟩
        rw [Fin.coe_finRotate_eq_ite]; simp [c₀, hf3]
      have hnc1 : S.nextCorner c₁ = c₂ := by
        rw [S.nextCorner_def]; apply congrArg (Sigma.mk f); apply Fin.ext
        have : NeZero (S.sides f) := ⟨by omega⟩
        rw [Fin.coe_finRotate_eq_ite]; simp [c₁, hf3]
      have hnc2 : S.nextCorner c₂ = c₀ := by
        rw [S.nextCorner_def]; apply congrArg (Sigma.mk f); apply Fin.ext
        have : NeZero (S.sides f) := ⟨by omega⟩
        rw [Fin.coe_finRotate_eq_ite]; simp [c₂, hf3]
      have hpc0 : S.prevCorner c₀ = c₂ := by
        rw [← nextCorner_nextCorner_eq_prevCorner W hf3, hnc0, hnc1]
      have hpc1 : S.prevCorner c₁ = c₀ := by
        rw [← nextCorner_nextCorner_eq_prevCorner W hf3, hnc1, hnc2]
      have hpc2 : S.prevCorner c₂ = c₁ := by
        rw [← nextCorner_nextCorner_eq_prevCorner W hf3, hnc2, hnc0]
      have h_opp_four : ∀ c : S.Corner, c.1 = f →
          S.lineMultiplicity (S.cornerVertex c) = 2 →
          S.lineMultiplicity (S.cornerVertex (S.nextCorner c)) = 2 →
          fSend (oppCorner W c) = 4 := by
        intro c hcf hmc hmnc
        have hsrc2 : S.lineMultiplicity (S.graph.src (S.outgoing c)) = 2 := by
          rwa [S.src_outgoing]
        have htgt2 : S.lineMultiplicity (S.graph.tgt (S.outgoing c)) = 2 := by
          rwa [S.tgt_outgoing]
        have hnot3 : S.sides (oppCorner W c).1 ≠ 3 := fun hc_opp3 ↦ by
          have hge3 := three_le_lineMultiplicity_of_both_triangles W hn hmax (c₁ := c)
            (by rw [hcf, hf3]) hc_opp3 hsrc2
          change 3 ≤ S.lineMultiplicity (S.graph.tgt (S.outgoing c)) at hge3
          omega
        have h4opp : 4 ≤ S.sides (oppCorner W c).1 := by
          have h3 := three_le_sides_wiring W (oppCorner W c).1
          change 3 ≤ S.sides (oppCorner W c).1 at h3
          omega
        have hc_opp : S.sides (oppCorner W (oppCorner W c)).1 = 3 := by
          rw [oppCorner_oppCorner, hcf, hf3]
        have hend := oppCorner_endpoints_eq W c
        have hend_two : ∀ w ∈ ({S.graph.src (S.outgoing c), S.graph.tgt (S.outgoing c)} :
            Set W.VertexIndex), S.lineMultiplicity w = 2 := by
          intro w hw
          rcases Set.mem_insert_iff.mp hw with rfl | hw'
          · exact hsrc2
          · exact (Set.mem_singleton_iff.mp hw') ▸ htgt2
        have hsrc_opp := hend_two _ (by rw [← hend]; exact Set.mem_insert _ _)
        have htgt_opp := hend_two _
          (by rw [← hend]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
        dsimp only [fSend]
        split_ifs with h
        · rfl
        · exact absurd ⟨h4opp, hc_opp, hsrc_opp, htgt_opp⟩ h
      have h2₀ := two_le_lineMultiplicity_wiring W (S.cornerVertex c₀)
      have h2₁ := two_le_lineMultiplicity_wiring W (S.cornerVertex c₁)
      have h2₂ := two_le_lineMultiplicity_wiring W (S.cornerVertex c₂)
      change 2 ≤ S.lineMultiplicity (S.cornerVertex c₀) at h2₀
      change 2 ≤ S.lineMultiplicity (S.cornerVertex c₁) at h2₁
      change 2 ≤ S.lineMultiplicity (S.cornerVertex c₂) at h2₂
      have hv_five : ∀ c : S.Corner, c.1 = f →
          3 ≤ S.lineMultiplicity (S.cornerVertex c) → 5 ≤ vSend c := fun c hcf h3 ↦ by
        dsimp only [vSend]
        simp only [hcf, hf3, h3, and_self, ↓reduceIte]
        split_ifs <;> omega
      have hv_six : ∀ c : S.Corner, c.1 = f → 3 ≤ S.lineMultiplicity (S.cornerVertex c) →
          S.lineMultiplicity (S.cornerVertex (S.nextCorner c)) = 2 →
          S.lineMultiplicity (S.cornerVertex (S.prevCorner c)) = 2 → vSend c = 6 :=
        fun c hcf h3 hn hp ↦ by simp only [vSend, hcf, hf3, h3, hn, hp, and_self, ↓reduceIte]
      by_cases h0 : 3 ≤ S.lineMultiplicity (S.cornerVertex c₀) <;>
        by_cases h1 : 3 ≤ S.lineMultiplicity (S.cornerVertex c₁) <;>
        by_cases h2 : 3 ≤ S.lineMultiplicity (S.cornerVertex c₂)
      · linarith [hv_five c₀ rfl h0, hv_five c₁ rfl h1, hv_nn c₂,
          hf_nn (oppCorner W c₀), hf_nn (oppCorner W c₁), hf_nn (oppCorner W c₂)]
      · linarith [hv_five c₀ rfl h0, hv_five c₁ rfl h1, hv_nn c₂,
          hf_nn (oppCorner W c₀), hf_nn (oppCorner W c₁), hf_nn (oppCorner W c₂)]
      · linarith [hv_five c₀ rfl h0, hv_five c₂ rfl h2, hv_nn c₁,
          hf_nn (oppCorner W c₀), hf_nn (oppCorner W c₁), hf_nn (oppCorner W c₂)]
      · have hv0 := hv_six c₀ rfl h0 (by rw [hnc0]; omega) (by rw [hpc0]; omega)
        have hf1 := h_opp_four c₁ rfl (by omega) (by rw [hnc1]; omega)
        linarith [hv_nn c₁, hv_nn c₂, hf_nn (oppCorner W c₀), hf_nn (oppCorner W c₂)]
      · linarith [hv_five c₁ rfl h1, hv_five c₂ rfl h2, hv_nn c₀,
          hf_nn (oppCorner W c₀), hf_nn (oppCorner W c₁), hf_nn (oppCorner W c₂)]
      · have hv1 := hv_six c₁ rfl h1 (by rw [hnc1]; omega) (by rw [hpc1]; omega)
        have hf2 := h_opp_four c₂ rfl (by omega) (by rw [hnc2]; omega)
        linarith [hv_nn c₀, hv_nn c₂, hf_nn (oppCorner W c₀), hf_nn (oppCorner W c₁)]
      · have hv2 := hv_six c₂ rfl h2 (by rw [hnc2]; omega) (by rw [hpc2]; omega)
        have hf0 := h_opp_four c₀ rfl (by omega) (by rw [hnc0]; omega)
        linarith [hv_nn c₀, hv_nn c₁, hf_nn (oppCorner W c₁), hf_nn (oppCorner W c₂)]
      · have hf0 := h_opp_four c₀ rfl (by omega) (by rw [hnc0]; omega)
        have hf1 := h_opp_four c₁ rfl (by omega) (by rw [hnc1]; omega)
        have hf2 := h_opp_four c₂ rfl (by omega) (by rw [hnc2]; omega)
        linarith [hv_nn c₀, hv_nn c₁, hv_nn c₂]
    · simp only [hf3, ↓reduceIte]
      refine Finset.sum_nonneg fun c _ ↦ add_nonneg (hv_nn c) (hf_nn (oppCorner W c))
  have hcomb : 0 ≤ (∑ᶠ v : S.graph.V,
        if 3 ≤ S.lineMultiplicity v then 12 * (S.lineMultiplicity v : ℤ) - 4 else 0) +
      (∑ᶠ f : S.Face,
        if 4 ≤ S.sides f then 18 * (S.sides f : ℤ) - 64 else 0) -
      10 * (S.faceCountOfSides 3 : ℤ) := by
    linarith [hv_bound, hf_bound, htri_bound]
  rw [← shnurnikov_wiringSurfaceModel_identity W] at hcomb
  linarith

end ShnurnikovDischarging

end PaperLib.LineArrangement

end
