module

public import PaperLib.Topology.Surface.SimpleEmbedding

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Face Symmetries, Vertex-Link Suppression, and Walk-Surgery Primitives

Combinatorial primitives for single-edge deletion surgery on `TauCeti.SerreGraph`s,
`TauCeti.PolygonalComplex`es, and `TauCeti.SurfaceModel`s: degree-`2` vertex-link suppression,
geometric-edge deletion and dart-closed subgraph induction, the one-edge closed loopless sphere base
case, cyclic face rotation and face reorientation preserving surface links, walk-attached complexes
after edge deletion, and connected-component splitting of closed polygonal complexes.

## Main declarations

- `TauCeti.SerreGraph.connected_of_vertexSuppression`, `TauCeti.SerreGraph.deleteEdge`,
  `TauCeti.SerreGraph.deleteEdgeOn`, `TauCeti.SerreGraph.inducedSubgraph`,
  `TauCeti.SerreGraph.natCard_geomEdge_deleteEdge`,
  `TauCeti.SerreGraph.natCard_geomEdge_deleteEdgeOn`,
  `TauCeti.SerreGraph.natCard_geomEdge_inducedSubgraph_add`.
- `TauCeti.SurfaceModel.IsClosed.natCard_V_eq_two_of_card_geomEdge_eq_one`,
  `TauCeti.SurfaceModel.IsClosed.natCard_face_eq_one_of_card_geomEdge_eq_one`,
  `TauCeti.SurfaceModel.IsClosed.eulerChar_eq_two_of_card_geomEdge_eq_one`.
- `TauCeti.SurfaceModel.rotateFaces`, `TauCeti.SurfaceModel.rotateFaces_isClosed_iff`,
  `TauCeti.SurfaceModel.rotateFaces_eulerChar`, `TauCeti.SurfaceModel.reorientFaces`,
  `TauCeti.SurfaceModel.reorientFaces_isClosed_iff`, `TauCeti.SurfaceModel.reorientFaces_eulerChar`.
- `TauCeti.SurfaceModel.revWalk`, `TauCeti.SurfaceModel.IsWalk`,
  `TauCeti.SurfaceModel.IsClosedWalk`, `TauCeti.SurfaceModel.ofWalksOn`,
  `TauCeti.SurfaceModel.ofWalksOn_sideCount`, `TauCeti.SurfaceModel.ofWalksOn_link_consec`,
  `TauCeti.SurfaceModel.ofWalksOn_link_wrap`, `TauCeti.SurfaceModel.surfaceLink_ofWalksOn`.
- `TauCeti.SurfaceModel.restrictComponentComplex`, `TauCeti.SurfaceModel.restrictComponentLinkIso`,
  `TauCeti.SurfaceModel.restrictClosedModel`, `TauCeti.SurfaceModel.restrictClosedModel_isClosed`,
  `TauCeti.SurfaceModel.eulerChar_split_components`, `TauCeti.SurfaceModel.deleteEdge_reach_or`.
-/

@[expose] public section

universe u v w u' v' w'

namespace TauCeti.SerreGraph

section VertexSuppression

variable {Γ : SerreGraph.{u, v}}

private lemma exists_two_darts_of_vertexDegree_eq_two [Finite Γ.E] {a : Γ.V}
    (hdeg : Γ.vertexDegree a = 2) {e₁ e₂ : Γ.E} (hne : e₁ ≠ e₂)
    (hs₁ : Γ.src e₁ = a) (hs₂ : Γ.src e₂ = a) :
    ∀ d : Γ.E, Γ.src d = a → d = e₁ ∨ d = e₂ := by
  classical
  intro d hd; by_contra h; push Not at h
  let fib := {x : Γ.E // Γ.src x = a}
  have hcard : Nat.card fib = 2 := by simpa only [fib, ← Γ.vertexDegree_def a] using hdeg
  let f3 : Fin 3 → fib := fun j ↦ match j with
    | 0 => ⟨e₁, hs₁⟩ | 1 => ⟨e₂, hs₂⟩ | 2 => ⟨d, hd⟩
  have hinj : Function.Injective f3 := fun j₁ j₂ hj ↦ by
    have hv := congrArg Subtype.val hj
    fin_cases j₁ <;> fin_cases j₂ <;> simp only [f3] at hv <;>
      first | rfl | exact absurd hv hne | exact absurd hv.symm hne
            | exact absurd hv h.1 | exact absurd hv.symm h.1
            | exact absurd hv h.2 | exact absurd hv.symm h.2
  have h3 : 3 ≤ Nat.card fib := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f3 hinj
  omega

/-- Suppressing a degree-`2` vertex `a₀` in a connected Serre graph `Γ` with two distinct incident
darts `e₁, e₂` leaving `a₀` preserves connectedness: any Serre graph `Δ` whose vertices match
`{a : Γ.V // a ≠ a₀}`, keeping every edge avoiding `a₀` (as a path) and bridging `tgt e₁` to
`tgt e₂`, is connected. -/
theorem connected_of_vertexSuppression [Finite Γ.E] (hconn : Γ.Connected)
    {a₀ : Γ.V} (hdeg : Γ.vertexDegree a₀ = 2)
    {e₁ e₂ : Γ.E} (hne : e₁ ≠ e₂) (hs₁ : Γ.src e₁ = a₀) (hs₂ : Γ.src e₂ = a₀)
    (ht₁ : Γ.tgt e₁ ≠ a₀) (ht₂ : Γ.tgt e₂ ≠ a₀)
    {Δ : SerreGraph.{u', v'}} (eqV : Δ.V ≃ {a : Γ.V // a ≠ a₀})
    (hstep : ∀ (d : Γ.E) (ha : Γ.src d ≠ a₀) (hb : Γ.tgt d ≠ a₀),
      Nonempty (Δ.Path (eqV.symm ⟨Γ.src d, ha⟩) (eqV.symm ⟨Γ.tgt d, hb⟩)))
    (hbridge : Nonempty (Δ.Path (eqV.symm ⟨Γ.tgt e₁, ht₁⟩) (eqV.symm ⟨Γ.tgt e₂, ht₂⟩))) :
    Δ.Connected := by
  have hexh := exists_two_darts_of_vertexDegree_eq_two hdeg hne hs₁ hs₂
  let base : Δ.V := eqV.symm ⟨Γ.tgt e₁, ht₁⟩
  refine Δ.connected_iff.mpr ⟨⟨base⟩, Δ.preconnected_of_forall_nonempty_path base fun y ↦ ?_⟩
  obtain ⟨-, hpre⟩ := Γ.connected_iff.mp hconn
  obtain ⟨p⟩ := Γ.preconnected_iff.mp hpre (Γ.tgt e₁) (eqV y).1
  suffices h : ∀ {c : Γ.V} (q : Γ.Path (Γ.tgt e₁) c) (hc : c ≠ a₀),
      Nonempty (Δ.Path base (eqV.symm ⟨c, hc⟩)) by
    have hy := h p (eqV y).2; rwa [Subtype.eta, eqV.symm_apply_apply] at hy
  intro c q
  induction q with
  | nil => intro _; exact ⟨.nil⟩
  | @cons b c _ step ih =>
    intro hc; by_cases hb : b = a₀
    · rcases hexh step.1 (step.2.1.trans hb) with he | he
      · have hce : c = Γ.tgt e₁ := step.2.2.symm.trans (congrArg Γ.tgt he)
        subst hce; exact ⟨.nil⟩
      · have hce : c = Γ.tgt e₂ := step.2.2.symm.trans (congrArg Γ.tgt he)
        subst hce; exact hbridge
    · obtain ⟨p1⟩ := ih hb
      have hsa : Γ.src step.1 ≠ a₀ := fun h ↦ hb (step.2.1.symm.trans h)
      have hta : Γ.tgt step.1 ≠ a₀ := fun h ↦ hc (step.2.2.symm.trans h)
      obtain ⟨p2⟩ := hstep step.1 hsa hta
      have heq1 : eqV.symm ⟨Γ.src step.1, hsa⟩ = eqV.symm ⟨b, hb⟩ :=
        congrArg eqV.symm (Subtype.ext step.2.1)
      have heq2 : eqV.symm ⟨Γ.tgt step.1, hta⟩ = eqV.symm ⟨c, hc⟩ :=
        congrArg eqV.symm (Subtype.ext step.2.2)
      rw [heq1, heq2] at p2; exact ⟨p1.comp p2⟩

end VertexSuppression

section DeleteEdge

variable (Γ : SerreGraph.{u, v})

/-- The Serre graph obtained from `Γ` by deleting the geometric edge `{d₀, rev d₀}` (keeping all
vertices). -/
abbrev deleteEdge (d₀ : Γ.E) : SerreGraph.{u, v} :=
  Γ.restrict {e : Γ.E | Γ.toGeomEdge e ≠ Γ.toGeomEdge d₀}
    fun e he ↦ by rwa [Set.mem_ofPred_eq, Γ.toGeomEdge_rev]

/-- The Serre graph obtained from `Γ` by deleting `{d₀, rev d₀}` and restricting vertices to `P`. -/
abbrev deleteEdgeOn (d₀ : Γ.E) (P : Γ.V → Prop)
    (hP : ∀ e : Γ.E, Γ.toGeomEdge e ≠ Γ.toGeomEdge d₀ → P (Γ.src e)) : SerreGraph.{u, v} where
  V := {x : Γ.V // P x}
  E := {e : Γ.E // Γ.toGeomEdge e ≠ Γ.toGeomEdge d₀}
  src e := ⟨Γ.src e.1, hP e.1 e.2⟩
  rev e := ⟨Γ.rev e.1, by rw [Γ.toGeomEdge_rev]; exact e.2⟩
  rev_rev e := Subtype.ext (Γ.rev_rev e.1)
  rev_ne e h := Γ.rev_ne e.1 (congrArg Subtype.val h)

/-- Induced subgraph of `Γ` on a dart-closed vertex predicate `P`. -/
abbrev inducedSubgraph (P : Γ.V → Prop)
    (hP : ∀ e : Γ.E, P (Γ.src e) → P (Γ.tgt e)) : SerreGraph.{u, v} where
  V := {x : Γ.V // P x}
  E := {e : Γ.E // P (Γ.src e)}
  src e := ⟨Γ.src e.1, e.2⟩
  rev e := ⟨Γ.rev e.1, by rw [Γ.src_rev]; exact hP e.1 e.2⟩
  rev_rev e := Subtype.ext (Γ.rev_rev e.1)
  rev_ne e h := Γ.rev_ne e.1 (congrArg Subtype.val h)

/-- Deleting a geometric edge `{d₀, rev d₀}` from a finite Serre graph reduces `Nat.card GeomEdge`
by `1`. -/
theorem natCard_geomEdge_deleteEdge [Finite Γ.E] (d₀ : Γ.E) :
    Nat.card (Γ.deleteEdge d₀).GeomEdge + 1 = Nat.card Γ.GeomEdge := by
  classical
  have hE1 : Nat.card (Γ.deleteEdge d₀).E = 2 * Nat.card (Γ.deleteEdge d₀).GeomEdge :=
    (Γ.deleteEdge d₀).natCard_dart_eq_two_mul_geomEdge
  have hE : Nat.card Γ.E = 2 * Nat.card Γ.GeomEdge := Γ.natCard_dart_eq_two_mul_geomEdge
  cases nonempty_fintype Γ.E
  have hsub : Fintype.card {e : Γ.E // Γ.toGeomEdge e = Γ.toGeomEdge d₀} = 2 := by
    let eqv : Bool ≃ {e : Γ.E // Γ.toGeomEdge e = Γ.toGeomEdge d₀} :=
      Equiv.ofBijective (fun b ↦ cond b ⟨d₀, rfl⟩ ⟨Γ.rev d₀, Γ.toGeomEdge_rev d₀⟩)
        ⟨fun b₁ b₂ h ↦ by
          cases b₁ <;> cases b₂ <;> simp only [Bool.cond_true, Bool.cond_false] at h ⊢
          · exact absurd (congrArg Subtype.val h) (Γ.rev_ne d₀)
          · exact absurd (congrArg Subtype.val h).symm (Γ.rev_ne d₀),
         fun ⟨e, he⟩ ↦ by
          rcases Γ.toGeomEdge_eq_toGeomEdge_iff.mp he.symm with rfl | rfl
          · exact ⟨true, rfl⟩
          · exact ⟨false, rfl⟩⟩
    rw [← Fintype.card_congr eqv, Fintype.card_bool]
  have hcompl : Nat.card (Γ.deleteEdge d₀).E + 2 = Nat.card Γ.E := by
    have heqv : (Γ.deleteEdge d₀).E ≃ {e : Γ.E // ¬ (Γ.toGeomEdge e = Γ.toGeomEdge d₀)} :=
      { toFun := fun e ↦ ⟨e.1, e.2⟩, invFun := fun e ↦ ⟨e.1, e.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, hsub]
    have hpos : 2 ≤ Fintype.card Γ.E := hsub ▸ Fintype.card_subtype_le _
    omega
  omega

/-- Deleting `{d₀, rev d₀}` and restricting vertices to `P` reduces `Nat.card GeomEdge` by `1`. -/
theorem natCard_geomEdge_deleteEdgeOn [Finite Γ.E] (d₀ : Γ.E) (P : Γ.V → Prop)
    (hP : ∀ e : Γ.E, Γ.toGeomEdge e ≠ Γ.toGeomEdge d₀ → P (Γ.src e)) :
    Nat.card (Γ.deleteEdgeOn d₀ P hP).GeomEdge + 1 = Nat.card Γ.GeomEdge := by
  have h1 := (Γ.deleteEdgeOn d₀ P hP).natCard_dart_eq_two_mul_geomEdge
  have h2 := (Γ.deleteEdge d₀).natCard_dart_eq_two_mul_geomEdge
  have h3 := Γ.natCard_geomEdge_deleteEdge d₀
  have h4 : Nat.card (Γ.deleteEdgeOn d₀ P hP).E = Nat.card (Γ.deleteEdge d₀).E :=
    Nat.card_congr ⟨fun e ↦ ⟨e.1, e.2⟩, fun e ↦ ⟨e.1, e.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  omega

/-- Partitioning a finite Serre graph by complementary dart-closed predicates `P` and `¬ P`
partitions `Nat.card GeomEdge` additively. -/
theorem natCard_geomEdge_inducedSubgraph_add [Finite Γ.E] (P : Γ.V → Prop)
    (hP : ∀ e : Γ.E, P (Γ.src e) → P (Γ.tgt e))
    (hQ : ∀ e : Γ.E, ¬ P (Γ.src e) → ¬ P (Γ.tgt e)) :
    Nat.card (Γ.inducedSubgraph P hP).GeomEdge +
      Nat.card (Γ.inducedSubgraph (fun x ↦ ¬ P x) hQ).GeomEdge = Nat.card Γ.GeomEdge := by
  classical
  have hE1 := (Γ.inducedSubgraph P hP).natCard_dart_eq_two_mul_geomEdge
  have hE2 := (Γ.inducedSubgraph (fun x ↦ ¬ P x) hQ).natCard_dart_eq_two_mul_geomEdge
  have hE := Γ.natCard_dart_eq_two_mul_geomEdge
  let eqE : (Γ.inducedSubgraph P hP).E ⊕ (Γ.inducedSubgraph (fun x ↦ ¬ P x) hQ).E ≃ Γ.E :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun e ↦ if h : P (Γ.src e) then .inl ⟨e, h⟩ else .inr ⟨e, h⟩
      left_inv := fun s ↦ by rcases s with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
      right_inv := fun e ↦ by by_cases h : P (Γ.src e) <;> simp [h] }
  have _ : Finite (Γ.inducedSubgraph P hP).E :=
    inferInstanceAs (Finite {e : Γ.E // P (Γ.src e)})
  have _ : Finite (Γ.inducedSubgraph (fun x ↦ ¬ P x) hQ).E :=
    inferInstanceAs (Finite {e : Γ.E // ¬ P (Γ.src e)})
  have hsum : Nat.card (Γ.inducedSubgraph P hP).E +
      Nat.card (Γ.inducedSubgraph (fun x ↦ ¬ P x) hQ).E = Nat.card Γ.E :=
    (Nat.card_sum).symm.trans (Nat.card_congr eqE)
  omega

end DeleteEdge

end TauCeti.SerreGraph

namespace TauCeti.SurfaceModel

open PolygonalComplex

section BaseCase

variable {S : SurfaceModel.{u, v, w}}

/-- A loopless closed polygonal surface model with exactly one geometric edge has `2` vertices. -/
theorem IsClosed.natCard_V_eq_two_of_card_geomEdge_eq_one
    (hloop : ∀ e : S.graph.E, S.graph.src e ≠ S.graph.tgt e)
    (h1 : Nat.card S.graph.GeomEdge = 1) :
    Nat.card S.graph.V = 2 := by
  classical
  have ⟨d₀, _, _⟩ := S.instNontrivialE
  cases nonempty_fintype S.graph.GeomEdge
  have hall_edge : ∀ e : S.graph.E, e = d₀ ∨ e = S.graph.rev d₀ := by
    have _ : Subsingleton S.graph.GeomEdge :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    exact fun e ↦ S.graph.toGeomEdge_eq_toGeomEdge_iff.mp (Subsingleton.elim _ _)
  have hall_v : ∀ x : S.graph.V, x = S.graph.src d₀ ∨ x = S.graph.tgt d₀ := by
    intro x
    obtain ⟨-, hpre⟩ := S.graph.connected_iff.mp S.connected
    obtain ⟨p⟩ := S.graph.preconnected_iff.mp hpre (S.graph.src d₀) x
    induction p with
    | nil => exact .inl rfl
    | @cons _ _ _ step _ =>
      rcases hall_edge step.1 with h | h
      · exact .inr (step.2.2.symm.trans (congrArg S.graph.tgt h))
      · exact .inl (step.2.2.symm.trans ((congrArg S.graph.tgt h).trans (S.graph.tgt_rev d₀)))
  let eqv : Bool ≃ S.graph.V :=
    Equiv.ofBijective (fun b ↦ cond b (S.graph.src d₀) (S.graph.tgt d₀))
      ⟨fun b₁ b₂ h ↦ by
        cases b₁ <;> cases b₂ <;> simp only [Bool.cond_true, Bool.cond_false] at h ⊢
        · exact absurd h.symm (hloop d₀)
        · exact absurd h (hloop d₀),
       fun x ↦ by rcases hall_v x with rfl | rfl; exacts [⟨true, rfl⟩, ⟨false, rfl⟩]⟩
  rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- A loopless closed polygonal surface model with exactly one geometric edge has `1` face. -/
theorem IsClosed.natCard_face_eq_one_of_card_geomEdge_eq_one (hS : S.IsClosed)
    (hloop : ∀ e : S.graph.E, S.graph.src e ≠ S.graph.tgt e)
    (h1 : Nat.card S.graph.GeomEdge = 1) :
    Nat.card S.Face = 1 := by
  classical
  cases nonempty_fintype S.Face
  have hc := hS.natCard_corner_eq_two_mul_geomEdge
  rw [h1, mul_one, S.natCard_corner_eq_finsum_sides, finsum_eq_sum_of_fintype] at hc
  have hge : 2 * Fintype.card S.Face ≤ ∑ f : S.Face, S.sides f :=
    calc 2 * Fintype.card S.Face = ∑ _f : S.Face, 2 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ f : S.Face, S.sides f := Finset.sum_le_sum fun f _ ↦ two_le_sides hloop f
  have hne : Nonempty S.Face := by
    have ⟨d₀, _, _⟩ := S.instNontrivialE
    obtain ⟨c, -⟩ := S.exists_outgoing_eq d₀; exact ⟨c.1⟩
  have hpos : 0 < Fintype.card S.Face := Fintype.card_pos
  rw [Nat.card_eq_fintype_card]; omega

/-- Base case of the Euler bound: any loopless closed polygonal surface model with exactly one
geometric edge has Euler characteristic `2` ($K_2$ on $S^2$). -/
theorem IsClosed.eulerChar_eq_two_of_card_geomEdge_eq_one (hS : S.IsClosed)
    (hloop : ∀ e : S.graph.E, S.graph.src e ≠ S.graph.tgt e)
    (h1 : Nat.card S.graph.GeomEdge = 1) :
    S.eulerChar = 2 := by
  have hV := IsClosed.natCard_V_eq_two_of_card_geomEdge_eq_one hloop h1
  have hF := hS.natCard_face_eq_one_of_card_geomEdge_eq_one hloop h1
  rw [S.eulerChar_def, hV, h1, hF]; norm_num

end BaseCase

section FaceRotationAndReorientation

private lemma finRotate_val_eq {n : ℕ} (i : Fin n) : (finRotate n i).1 = (i.1 + 1) % n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    by_cases hm : i = Fin.last m
    · subst hm; rw [finRotate_last]; simp
    · have hlt : i.1 < m := Fin.val_lt_last hm
      rw [coe_finRotate_of_ne_last hm, Nat.mod_eq_of_lt (by omega)]

private lemma finRotate_symm_val_eq {n : ℕ} (i : Fin n) :
    ((finRotate n).symm i).1 = if i.1 = 0 then n - 1 else i.1 - 1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    by_cases h0 : i.1 = 0
    · have hi : i = 0 := Fin.ext h0; subst hi
      have hsym : (finRotate (m + 1)).symm 0 = Fin.last m :=
        (Equiv.symm_apply_eq _).mpr finRotate_last.symm
      rw [hsym]; simp
    · simp only [h0, ↓reduceIte]
      exact coe_finRotate_symm_of_ne_zero (fun h ↦ h0 (congrArg Fin.val h))

private lemma finRotateShift_comm (n k : ℕ) (i : Fin n) :
    finRotate n (((finRotate n) ^ k) i) = ((finRotate n) ^ k) (finRotate n i) := by
  have h : (finRotate n) * ((finRotate n) ^ k) = ((finRotate n) ^ k) * (finRotate n) := by
    rw [← pow_succ', ← pow_succ]
  simpa [Equiv.Perm.mul_apply] using congrArg (fun (p : Equiv.Perm (Fin n)) ↦ p i) h

private lemma finRotateShift_symm_comm (n k : ℕ) (i : Fin n) :
    (finRotate n).symm (((finRotate n) ^ k) i) = ((finRotate n) ^ k) ((finRotate n).symm i) :=
  (finRotate n).injective (by rw [Equiv.apply_symm_apply, finRotateShift_comm,
    Equiv.apply_symm_apply])

private lemma finRotate_pow_zero {n : ℕ} (hn : 0 < n) (k : Fin n) :
    ((finRotate n) ^ k.1) ⟨0, hn⟩ = k := by
  have hpow : ∀ (m : ℕ) (hm : m < n), (((finRotate n) ^ m) ⟨0, hn⟩).1 = m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have h1 : (((finRotate n) ^ (m + 1)) ⟨0, hn⟩) =
          finRotate n (((finRotate n) ^ m) ⟨0, hn⟩) := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [h1, finRotate_val_eq, ih (Nat.lt_of_succ_lt hm), Nat.mod_eq_of_lt hm]
  exact Fin.ext (hpow k.1 k.2)

private lemma linkDegree_eq_vertexLink_vertexDegree (C : PolygonalComplex.{u, v, w})
    {v : C.graph.V} (a : (C.vertexLink v).V) :
    C.linkDegree a.1 = (C.vertexLink v).vertexDegree a := by
  obtain ⟨e, he⟩ := a; subst he
  exact (C.linkDegree_def e).trans
    ((Nat.card_congr
      { toFun := fun q ↦ ⟨q.1, Subtype.ext q.2⟩, invFun := fun q ↦ ⟨q.1, congrArg Subtype.val q.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }).trans
      (SerreGraph.vertexDegree_def (C.vertexLink (C.graph.src e)) ⟨e, rfl⟩).symm)

private lemma linkDegree_eq_of_linkIso {C D : PolygonalComplex.{u, v, w}} {v : C.graph.V}
    (φ : C.graph.Iso D.graph) (ψ : (C.vertexLink v).Iso (D.vertexLink (φ.equivV v)))
    (hV : ∀ a : (C.vertexLink v).V, (ψ.equivV a).1 = φ.equivE a.1)
    {e : C.graph.E} (he : C.graph.src e = v) :
    C.linkDegree e = D.linkDegree (φ.equivE e) := by
  have he' : D.graph.src (φ.equivE e) = φ.equivV v := (φ.map_src e).trans (congrArg φ.equivV he)
  let a : (C.vertexLink v).V := ⟨e, he⟩; let b : (D.vertexLink (φ.equivV v)).V := ⟨φ.equivE e, he'⟩
  exact (linkDegree_eq_vertexLink_vertexDegree C a).trans
    ((ψ.vertexDegree_eq a).symm.trans
      ((congrArg (D.vertexLink (φ.equivV v)).vertexDegree (Subtype.ext (hV a))).trans
        (linkDegree_eq_vertexLink_vertexDegree D b).symm))

private lemma hasSurfaceLink_of_linkIso {C : PolygonalComplex.{u, v, w}}
    {S : SurfaceModel.{u, v, w}} {v : C.graph.V}
    (φ : C.graph.Iso S.graph) (ψ : (C.vertexLink v).Iso (S.vertexLink (φ.equivV v)))
    (hV : ∀ a : (C.vertexLink v).V, (ψ.equivV a).1 = φ.equivE a.1) :
    C.HasSurfaceLink v := by
  obtain ⟨_, hconn, hd⟩ := (S.hasSurfaceLink_iff (φ.equivV v)).mp (S.hasSurfaceLink _)
  have hdeg : ∀ e : C.graph.E, C.graph.src e = v → C.linkDegree e = S.linkDegree (φ.equivE e) :=
    fun e he ↦ linkDegree_eq_of_linkIso φ ψ hV he
  refine (C.hasSurfaceLink_iff v).mpr
    ⟨Finite.of_equiv _ ψ.equivE.symm, ψ.connected_iff.mp hconn, ?_⟩
  rcases hd with hcirc | ⟨e₁, e₂, hne, hs₁, hs₂, hd₁, hd₂, hrest⟩
  · exact .inl fun e he ↦ (hdeg e he).trans (hcirc _ ((φ.map_src e).trans (congrArg φ.equivV he)))
  · have hs₁' : C.graph.src (φ.equivE.symm e₁) = v := by
      rw [φ.map_src_symm, hs₁, φ.equivV.symm_apply_apply]
    have hs₂' : C.graph.src (φ.equivE.symm e₂) = v := by
      rw [φ.map_src_symm, hs₂, φ.equivV.symm_apply_apply]
    exact .inr ⟨φ.equivE.symm e₁, φ.equivE.symm e₂, fun h ↦ hne (φ.equivE.symm.injective h),
      hs₁', hs₂', (hdeg _ hs₁').trans (by rw [φ.equivE.apply_symm_apply]; exact hd₁),
      (hdeg _ hs₂').trans (by rw [φ.equivE.apply_symm_apply]; exact hd₂),
      fun e he h1 h2 ↦ (hdeg e he).trans (hrest (φ.equivE e)
        ((φ.map_src e).trans (congrArg φ.equivV he))
        (fun h ↦ h1 ((Equiv.eq_symm_apply φ.equivE).mpr h))
        (fun h ↦ h2 ((Equiv.eq_symm_apply φ.equivE).mpr h)))⟩

/-- Underlying polygonal complex obtained by rotating each face `f` of `S` by `k f` steps. -/
abbrev rotateFacesComplex (S : SurfaceModel.{u, v, w}) (k : S.Face → ℕ) :
    PolygonalComplex.{u, v, w} where
  graph := S.graph; Face := S.Face; sides := S.sides; sides_pos := S.sides_pos
  side f i := S.side f (((finRotate (S.sides f)) ^ (k f)) i)
  tgt_side f i := by rw [S.tgt_side, finRotateShift_comm]

private def rotateFacesLinkIso (S : SurfaceModel.{u, v, w}) (k : S.Face → ℕ) (v : S.graph.V) :
    ((rotateFacesComplex S k).vertexLink v).Iso (S.vertexLink v) :=
  let C := rotateFacesComplex S k
  let eqC : C.Corner ≃ S.Corner :=
    { toFun := fun ⟨f, i⟩ ↦ ⟨f, ((finRotate (S.sides f)) ^ (k f)) i⟩
      invFun := fun ⟨f, i⟩ ↦ ⟨f, ((finRotate (S.sides f)) ^ (k f)).symm i⟩
      left_inv := fun ⟨_, i⟩ ↦ Sigma.ext rfl (heq_of_eq (Equiv.symm_apply_apply _ i))
      right_inv := fun ⟨_, i⟩ ↦ Sigma.ext rfl (heq_of_eq (Equiv.apply_symm_apply _ i)) }
  have hout : ∀ c : C.Corner, S.outgoing (eqC c) = C.outgoing c := fun ⟨_, _⟩ ↦ by
    rw [S.outgoing_def, C.outgoing_def]; rfl
  have hin : ∀ c : C.Corner, S.incoming (eqC c) = C.incoming c := fun ⟨f, i⟩ ↦ by
    rw [S.incoming_def, C.incoming_def]
    exact congrArg (S.side f) (finRotateShift_symm_comm (S.sides f) (k f) i)
  have hcv : ∀ c : C.Corner, S.cornerVertex (eqC c) = C.cornerVertex c := fun c ↦ by
    rw [← S.src_outgoing, ← C.src_outgoing, hout c]
  { equivV := Equiv.refl _
    equivE :=
      { toFun := fun d ↦ (⟨eqC d.1.1, (hcv d.1.1).trans d.1.2⟩, d.2)
        invFun := fun d ↦ (⟨eqC.symm d.1.1,
          (hcv _).symm.trans (by rw [eqC.apply_symm_apply]; exact d.1.2)⟩, d.2)
        left_inv := fun ⟨⟨c, _⟩, _⟩ ↦ Prod.ext (Subtype.ext (eqC.symm_apply_apply c)) rfl
        right_inv := fun ⟨⟨c, _⟩, _⟩ ↦ Prod.ext (Subtype.ext (eqC.apply_symm_apply c)) rfl }
    map_src := fun d ↦ by
      rcases d with ⟨⟨c, hc⟩, _ | _⟩
      · exact Subtype.ext ((S.vertexLink_src_false ⟨eqC c, (hcv c).trans hc⟩).trans
          ((congrArg S.graph.rev (hin c)).trans (C.vertexLink_src_false ⟨c, hc⟩).symm))
      · exact Subtype.ext ((S.vertexLink_src_true ⟨eqC c, (hcv c).trans hc⟩).trans
          ((hout c).trans (C.vertexLink_src_true ⟨c, hc⟩).symm))
    map_rev := fun _ ↦ rfl }

/-- Rotate each face `f` of a polygonal surface model `S` by `k f` steps along `finRotate`. -/
def rotateFaces (S : SurfaceModel.{u, v, w}) (k : S.Face → ℕ) : SurfaceModel.{u, v, w} where
  toPolygonalComplex := rotateFacesComplex S k
  finite_face := S.finite_face; connected := S.connected
  hasSurfaceLink v := by
    exact hasSurfaceLink_of_linkIso (C := rotateFacesComplex S k)
      (SerreGraph.Iso.refl S.graph) (rotateFacesLinkIso S k v) (fun _ ↦ rfl)

@[simp, grind =] theorem rotateFaces_graph (S : SurfaceModel.{u, v, w}) (k : S.Face → ℕ) :
    (S.rotateFaces k).graph = S.graph := rfl

@[simp, grind =] theorem rotateFaces_Face (S : SurfaceModel.{u, v, w}) (k : S.Face → ℕ) :
    (S.rotateFaces k).Face = S.Face := rfl

@[simp, grind =] theorem rotateFaces_sides (S : SurfaceModel.{u, v, w}) (k : S.Face → ℕ)
    (f : S.Face) : (S.rotateFaces k).sides f = S.sides f := rfl

/-- Side `i` of face `f` after rotating face `f` by `k f` steps. -/
theorem rotateFaces_side (S : SurfaceModel.{u, v, w}) (k : S.Face → ℕ) (f : S.Face)
    (i : Fin (S.sides f)) :
    (S.rotateFaces k).side f i = S.side f (((finRotate (S.sides f)) ^ (k f)) i) := rfl

/-- Rotating face boundary cycles preserves the link degree of every dart. -/
theorem rotateFaces_linkDegree (S : SurfaceModel.{u, v, w}) (k : S.Face → ℕ) (e : S.graph.E) :
    (S.rotateFaces k).linkDegree e = S.linkDegree e :=
  linkDegree_eq_of_linkIso (C := rotateFacesComplex S k) (D := S.toPolygonalComplex)
    (SerreGraph.Iso.refl S.graph) (rotateFacesLinkIso S k (S.graph.src e)) (fun _ ↦ rfl) rfl

/-- Rotating face boundary cycles preserves closedness of a surface model. -/
theorem rotateFaces_isClosed_iff (S : SurfaceModel.{u, v, w}) (k : S.Face → ℕ) :
    (S.rotateFaces k).IsClosed ↔ S.IsClosed := by
  rw [isClosed_iff_forall_linkDegree_eq_two, isClosed_iff_forall_linkDegree_eq_two]
  exact forall_congr' fun e : S.graph.E ↦ by rw [rotateFaces_linkDegree]

@[simp, grind =] theorem rotateFaces_eulerChar (S : SurfaceModel.{u, v, w}) (k : S.Face → ℕ) :
    (S.rotateFaces k).eulerChar = S.eulerChar := by
  rw [PolygonalComplex.eulerChar_def, S.eulerChar_def]; rfl

/-- Reversal involution `i ↦ n - 1 - i` on `Fin n`. -/
abbrev finRev (n : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨n - 1 - i.1, by omega⟩
  invFun i := ⟨n - 1 - i.1, by omega⟩
  left_inv i := Fin.ext (by dsimp only; omega)
  right_inv i := Fin.ext (by dsimp only; omega)

private lemma finRotate_finRev (n : ℕ) (i : Fin n) :
    finRotate n (finRev n i) = finRev n ((finRotate n).symm i) := by
  apply Fin.ext; rw [finRotate_val_eq]
  change (n - 1 - i.1 + 1) % n = n - 1 - ((finRotate n).symm i).1
  rw [finRotate_symm_val_eq]; split_ifs with h0
  · have : n - 1 - i.1 + 1 = n := by omega
    rw [this, Nat.mod_self]; omega
  · have : n - 1 - i.1 + 1 < n := by omega
    rw [Nat.mod_eq_of_lt this]; omega

private lemma finRotate_symm_finRev (n : ℕ) (i : Fin n) :
    (finRotate n).symm (finRev n i) = finRev n (finRotate n i) := by
  have h := finRotate_finRev n (finRotate n i); rw [Equiv.symm_apply_apply] at h
  exact (Equiv.symm_apply_eq _).mpr h.symm

/-- Underlying polygonal complex obtained by reorienting faces `f` of `S` with `σ f = false`. -/
abbrev reorientFacesComplex (S : SurfaceModel.{u, v, w}) (σ : S.Face → Bool) :
    PolygonalComplex.{u, v, w} where
  graph := S.graph; Face := S.Face; sides := S.sides; sides_pos := S.sides_pos
  side f i := cond (σ f) (S.side f i) (S.graph.rev (S.side f (finRev (S.sides f) i)))
  tgt_side f i := by
    cases h : σ f
    · simp only [Bool.cond_false, SerreGraph.tgt_rev, SerreGraph.src_rev]
      rw [← finRotate_symm_finRev, S.tgt_side, Equiv.apply_symm_apply]
    · simp only [Bool.cond_true]; exact S.tgt_side f i

private def reorientFacesLinkIso (S : SurfaceModel.{u, v, w}) (σ : S.Face → Bool) (v : S.graph.V) :
    ((reorientFacesComplex S σ).vertexLink v).Iso (S.vertexLink v) :=
  let C := reorientFacesComplex S σ
  let cmap (f : S.Face) : Fin (S.sides f) ≃ Fin (S.sides f) :=
    if σ f then Equiv.refl _ else (finRev (S.sides f)).trans (finRotate (S.sides f))
  let eqC : C.Corner ≃ S.Corner :=
    { toFun := fun ⟨f, i⟩ ↦ ⟨f, cmap f i⟩, invFun := fun ⟨f, i⟩ ↦ ⟨f, (cmap f).symm i⟩
      left_inv := fun ⟨f, i⟩ ↦ Sigma.ext rfl (heq_of_eq ((cmap f).symm_apply_apply i))
      right_inv := fun ⟨f, i⟩ ↦ Sigma.ext rfl (heq_of_eq ((cmap f).apply_symm_apply i)) }
  have hgerms : ∀ c : C.Corner,
      (σ c.1 = true → S.outgoing (eqC c) = C.outgoing c ∧ S.incoming (eqC c) = C.incoming c) ∧
      (σ c.1 = false → S.outgoing (eqC c) = S.graph.rev (C.incoming c) ∧
        S.graph.rev (S.incoming (eqC c)) = C.outgoing c) := by
    rintro ⟨f, i⟩
    refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
    · have hm : cmap f i = i := by simp only [cmap, hf, ↓reduceIte, Equiv.refl_apply]
      constructor
      · rw [S.outgoing_def, C.outgoing_def]
        change S.side f (cmap f i) = cond (σ f) (S.side f i) _
        rw [hm, hf, Bool.cond_true]
      · rw [S.incoming_def, C.incoming_def]
        change S.side f ((finRotate _).symm (cmap f i)) = cond (σ f) _ _
        rw [hm, hf, Bool.cond_true]
    · have hm : cmap f i = finRotate (S.sides f) (finRev (S.sides f) i) := by
        simp only [cmap, hf, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply]
      constructor
      · rw [S.outgoing_def, C.incoming_def]
        change S.side f (cmap f i) = S.graph.rev (cond (σ f) _ _)
        rw [hm, hf, Bool.cond_false, S.graph.rev_rev, finRotate_finRev]
      · rw [S.incoming_def, C.outgoing_def]
        change S.graph.rev (S.side f ((finRotate _).symm (cmap f i))) = cond (σ f) _ _
        rw [hm, hf, Bool.cond_false, Equiv.symm_apply_apply]
  have hcv : ∀ c : C.Corner, S.cornerVertex (eqC c) = C.cornerVertex c := fun c ↦ by
    cases hf : σ c.1
    · rw [← S.src_outgoing, ((hgerms c).2 hf).1, S.graph.src_rev]; exact C.tgt_incoming c
    · rw [← S.src_outgoing, ((hgerms c).1 hf).1]; exact C.src_outgoing c
  { equivV := Equiv.refl _
    equivE :=
      { toFun := fun d ↦ (⟨eqC d.1.1, (hcv d.1.1).trans d.1.2⟩, if σ d.1.1.1 then d.2 else !d.2)
        invFun := fun d ↦ (⟨eqC.symm d.1.1, (hcv _).symm.trans (by
          rw [eqC.apply_symm_apply]; exact d.1.2)⟩, if σ d.1.1.1 then d.2 else !d.2)
        left_inv := fun ⟨⟨⟨f, i⟩, _⟩, b⟩ ↦ Prod.ext (Subtype.ext (eqC.symm_apply_apply ⟨f, i⟩))
          (by change (if σ f then (if σ f then b else !b) else !(if σ f then b else !b)) = b
              cases σ f <;> cases b <;> rfl)
        right_inv := fun ⟨⟨⟨f, i⟩, _⟩, b⟩ ↦ Prod.ext (Subtype.ext (eqC.apply_symm_apply ⟨f, i⟩))
          (by change (if σ f then (if σ f then b else !b) else !(if σ f then b else !b)) = b
              cases σ f <;> cases b <;> rfl) }
    map_src := fun ⟨⟨c, hc⟩, b⟩ ↦ by
      apply Subtype.ext; cases hf : σ c.1 <;> cases b
      · change ((S.vertexLink v).src (⟨eqC c, _⟩, if σ c.1 then false else true)).1 = _
        rw [hf]; dsimp only
        exact (S.vertexLink_src_true _).trans (((hgerms c).2 hf).1.trans
          (C.vertexLink_src_false ⟨c, hc⟩).symm)
      · change ((S.vertexLink v).src (⟨eqC c, _⟩, if σ c.1 then true else false)).1 = _
        rw [hf]; dsimp only
        exact (S.vertexLink_src_false _).trans (((hgerms c).2 hf).2.trans
          (C.vertexLink_src_true ⟨c, hc⟩).symm)
      · change ((S.vertexLink v).src (⟨eqC c, _⟩, if σ c.1 then false else true)).1 = _
        rw [hf]; dsimp only
        exact (S.vertexLink_src_false _).trans ((congrArg S.graph.rev ((hgerms c).1 hf).2).trans
          (C.vertexLink_src_false ⟨c, hc⟩).symm)
      · change ((S.vertexLink v).src (⟨eqC c, _⟩, if σ c.1 then true else false)).1 = _
        rw [hf]; dsimp only
        exact (S.vertexLink_src_true _).trans (((hgerms c).1 hf).1.trans
          (C.vertexLink_src_true ⟨c, hc⟩).symm)
    map_rev := fun ⟨⟨c, hc⟩, b⟩ ↦
      Prod.ext (rfl : (⟨eqC c, (hcv c).trans hc⟩ : {x : S.Corner // S.cornerVertex x = v}) = _)
        (by change (if σ c.1 then !b else !!b) = !(if σ c.1 then b else !b)
            cases σ c.1 <;> cases b <;> rfl) }

/-- Reorient selected faces of a polygonal surface model `S`: keep face `f` when `σ f = true`, and
reverse its cyclic boundary walk when `σ f = false`. -/
def reorientFaces (S : SurfaceModel.{u, v, w}) (σ : S.Face → Bool) : SurfaceModel.{u, v, w} where
  toPolygonalComplex := reorientFacesComplex S σ
  finite_face := S.finite_face; connected := S.connected
  hasSurfaceLink v := by
    exact hasSurfaceLink_of_linkIso (C := reorientFacesComplex S σ)
      (SerreGraph.Iso.refl S.graph) (reorientFacesLinkIso S σ v) (fun _ ↦ rfl)

@[simp, grind =] theorem reorientFaces_graph (S : SurfaceModel.{u, v, w}) (σ : S.Face → Bool) :
    (S.reorientFaces σ).graph = S.graph := rfl

@[simp, grind =] theorem reorientFaces_Face (S : SurfaceModel.{u, v, w}) (σ : S.Face → Bool) :
    (S.reorientFaces σ).Face = S.Face := rfl

@[simp, grind =] theorem reorientFaces_sides (S : SurfaceModel.{u, v, w}) (σ : S.Face → Bool)
    (f : S.Face) : (S.reorientFaces σ).sides f = S.sides f := rfl

/-- A face with `σ f = true` keeps its original boundary sides under `reorientFaces`. -/
theorem reorientFaces_side_of_true (S : SurfaceModel.{u, v, w}) (σ : S.Face → Bool)
    {f : S.Face} (hf : σ f = true) (i : Fin (S.sides f)) :
    (S.reorientFaces σ).side f i = S.side f i := by
  change cond (σ f) (S.side f i) _ = S.side f i; rw [hf, Bool.cond_true]

/-- A face with `σ f = false` reverses its boundary sides under `reorientFaces`. -/
theorem reorientFaces_side_of_false (S : SurfaceModel.{u, v, w}) (σ : S.Face → Bool)
    {f : S.Face} (hf : σ f = false) (i : Fin (S.sides f)) :
    (S.reorientFaces σ).side f i = S.graph.rev (S.side f ⟨S.sides f - 1 - i.1, by omega⟩) := by
  change cond (σ f) (S.side f i) (S.graph.rev (S.side f (finRev (S.sides f) i))) = _
  rw [hf, Bool.cond_false]; rfl

/-- Reorienting faces preserves the link degree of every dart. -/
theorem reorientFaces_linkDegree (S : SurfaceModel.{u, v, w}) (σ : S.Face → Bool) (e : S.graph.E) :
    (S.reorientFaces σ).linkDegree e = S.linkDegree e :=
  linkDegree_eq_of_linkIso (C := reorientFacesComplex S σ) (D := S.toPolygonalComplex)
    (SerreGraph.Iso.refl S.graph) (reorientFacesLinkIso S σ (S.graph.src e)) (fun _ ↦ rfl) rfl

/-- Reorienting faces preserves closedness of a surface model. -/
theorem reorientFaces_isClosed_iff (S : SurfaceModel.{u, v, w}) (σ : S.Face → Bool) :
    (S.reorientFaces σ).IsClosed ↔ S.IsClosed := by
  rw [isClosed_iff_forall_linkDegree_eq_two, isClosed_iff_forall_linkDegree_eq_two]
  exact forall_congr' fun e : S.graph.E ↦ by rw [reorientFaces_linkDegree]

@[simp, grind =] theorem reorientFaces_eulerChar (S : SurfaceModel.{u, v, w}) (σ : S.Face → Bool) :
    (S.reorientFaces σ).eulerChar = S.eulerChar := by
  rw [PolygonalComplex.eulerChar_def, S.eulerChar_def]; rfl

end FaceRotationAndReorientation

/-! ### Walk-based polygonal complexes, vertex-link suppression, and component splitting -/

section WalkHelpers

/-- Reverse of a dart walk in `Γ`: reverses the list order and flips each dart via `Γ.rev`. -/
def revWalk (Γ : SerreGraph.{u, v}) (w : List Γ.E) : List Γ.E := (w.map Γ.rev).reverse

theorem revWalk_def (Γ : SerreGraph.{u, v}) (w : List Γ.E) :
    revWalk Γ w = (w.map Γ.rev).reverse := rfl

@[simp, grind =] theorem revWalk_length (Γ : SerreGraph.{u, v}) (w : List Γ.E) :
    (revWalk Γ w).length = w.length := by simp [revWalk]

theorem revWalk_getElem (Γ : SerreGraph.{u, v}) (w : List Γ.E) {i : ℕ}
    (hi : i < (revWalk Γ w).length) :
    (revWalk Γ w)[i] = Γ.rev (w[w.length - 1 - i]'(by rw [revWalk_length] at hi; omega)) := by
  simp only [revWalk, List.getElem_reverse, List.getElem_map, List.length_map]

theorem count_revWalk (Γ : SerreGraph.{u, v}) [DecidableEq Γ.E] (w : List Γ.E) (e : Γ.E) :
    (revWalk Γ w).count e = w.count (Γ.rev e) := by
  rw [revWalk, List.count_reverse]
  induction w with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.count_cons, ih]; congr 1
    by_cases h : a = Γ.rev e
    · subst h; simp [Γ.rev_rev]
    · have h' : Γ.rev a ≠ e := fun he ↦ h (by rw [← he, Γ.rev_rev])
      simp [h, h']

/-- A dart list `w` in `Γ` is a contiguous walk if each dart ends where the next starts. -/
def IsWalk (Γ : SerreGraph.{u, v}) (w : List Γ.E) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < w.length), Γ.tgt w[i] = Γ.src w[i + 1]

@[simp, grind =] theorem isWalk_iff (Γ : SerreGraph.{u, v}) (w : List Γ.E) :
    IsWalk Γ w ↔ ∀ (i : ℕ) (hi : i + 1 < w.length), Γ.tgt w[i] = Γ.src w[i + 1] := Iff.rfl

/-- A dart list `w` in `Γ` is a nonempty closed cyclic walk. -/
def IsClosedWalk (Γ : SerreGraph.{u, v}) (w : List Γ.E) : Prop :=
  w ≠ [] ∧ ∀ i : Fin w.length, Γ.tgt w[i] = Γ.src w[finRotate w.length i]

theorem isClosedWalk_iff (Γ : SerreGraph.{u, v}) {w : List Γ.E} (hw : w ≠ []) :
    IsClosedWalk Γ w ↔ IsWalk Γ w ∧
      Γ.tgt (w[w.length - 1]'(by have := List.length_pos_iff.mpr hw; omega)) =
        Γ.src (w[0]'(List.length_pos_iff.mpr hw)) := by
  have hpos : 0 < w.length := List.length_pos_iff.mpr hw
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hrot : finRotate w.length ⟨i, by omega⟩ = ⟨i + 1, hi⟩ :=
        Fin.ext (by rw [finRotate_val_eq]; exact Nat.mod_eq_of_lt hi)
      simpa only [Fin.getElem_fin, hrot] using h ⟨i, by omega⟩
    · have hrot : finRotate w.length ⟨w.length - 1, by omega⟩ = ⟨0, hpos⟩ :=
        Fin.ext (by rw [finRotate_val_eq, show w.length - 1 + 1 = w.length by omega, Nat.mod_self])
      simpa only [Fin.getElem_fin, hrot] using h ⟨w.length - 1, by omega⟩
  · rintro ⟨hwk, hwrap⟩
    refine ⟨hw, fun i ↦ ?_⟩
    by_cases hlast : i.1 + 1 < w.length
    · have hrot : finRotate w.length i = ⟨i.1 + 1, hlast⟩ :=
        Fin.ext (by rw [finRotate_val_eq]; exact Nat.mod_eq_of_lt hlast)
      simpa only [Fin.getElem_fin, hrot] using hwk i.1 hlast
    · have hrot : finRotate w.length i = ⟨0, hpos⟩ :=
        Fin.ext (by rw [finRotate_val_eq, show i.1 + 1 = w.length by omega, Nat.mod_self])
      have hi_eq : i.1 = w.length - 1 := by omega
      simpa only [Fin.getElem_fin, hrot, hi_eq] using hwrap

theorem isWalk_revWalk {Γ : SerreGraph.{u, v}} {w : List Γ.E} (hw : IsWalk Γ w) :
    IsWalk Γ (revWalk Γ w) := by
  intro i hi; rw [revWalk_length] at hi
  rw [revWalk_getElem, revWalk_getElem, Γ.tgt_rev, Γ.src_rev]
  have hstep := hw (w.length - 1 - (i + 1)) (by omega)
  have hidx : (⟨w.length - 1 - (i + 1) + 1, by omega⟩ : Fin w.length) =
      ⟨w.length - 1 - i, by omega⟩ := Fin.ext (by dsimp only; omega)
  have heq : w[w.length - 1 - (i + 1) + 1]'(by omega) = w[w.length - 1 - i]'(by omega) :=
    congrArg (fun k : Fin w.length ↦ w[k]) hidx
  exact (hstep.trans (congrArg Γ.src heq)).symm

theorem isWalk_append {Γ : SerreGraph.{u, v}} {u₁ u₂ : List Γ.E}
    (h1 : IsWalk Γ u₁) (h2 : IsWalk Γ u₂)
    (hj : ∀ (hu₁ : u₁ ≠ []) (hu₂ : u₂ ≠ []),
      Γ.tgt (u₁[u₁.length - 1]'(by have := List.length_pos_iff.mpr hu₁; omega)) =
        Γ.src (u₂[0]'(List.length_pos_iff.mpr hu₂))) :
    IsWalk Γ (u₁ ++ u₂) := by
  intro i hi; rw [List.length_append] at hi
  by_cases hlt : i + 1 < u₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact h1 i hlt
  · by_cases heq : i < u₁.length
    · rw [List.getElem_append_left heq, List.getElem_append_right (by omega)]
      simp only [show i = u₁.length - 1 by omega, show u₁.length - 1 + 1 - u₁.length = 0 by omega]
      exact hj (List.ne_nil_of_length_pos (by omega)) (List.ne_nil_of_length_pos (by omega))
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp only [show i + 1 - u₁.length = (i - u₁.length) + 1 by omega]
      exact h2 (i - u₁.length) (by omega)

private lemma card_fin_filter_eq_count {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    Nat.card {i : Fin l.length // l[i] = a} = l.count a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.count_cons, ← ih, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
    have hsum : (∑ i : Fin (l.length + 1), if (x :: l)[i] = a then 1 else 0) =
        (if x = a then 1 else 0) + ∑ i : Fin l.length, if l[i] = a then 1 else 0 := by
      rw [Fin.sum_univ_succ]; rfl
    change (∑ i : Fin (l.length + 1), if (x :: l)[i] = a then 1 else 0) = _
    rw [hsum]; by_cases h : x = a <;> simp [h, add_comm]

/-- Polygonal complex on `Γ.deleteEdgeOn d₀ P hP` attached along closed walks avoiding `d₀`. -/
abbrev ofWalksOn (Γ : SerreGraph.{u, v}) (d₀ : Γ.E) (P : Γ.V → Prop)
    (hP : ∀ e : Γ.E, Γ.toGeomEdge e ≠ Γ.toGeomEdge d₀ → P (Γ.src e))
    (F : Type w) (walk : F → List Γ.E)
    (hw : ∀ f, IsClosedWalk Γ (walk f))
    (hav : ∀ f (i : Fin (walk f).length), Γ.toGeomEdge (walk f)[i] ≠ Γ.toGeomEdge d₀) :
    PolygonalComplex.{u, v, w} where
  graph := Γ.deleteEdgeOn d₀ P hP
  Face := F
  sides f := (walk f).length
  sides_pos f := List.length_pos_iff.mpr (hw f).1
  side f i := ⟨(walk f)[i], hav f i⟩
  tgt_side f i := Subtype.ext ((hw f).2 i)

/-- The side count of a surviving dart `e` in `ofWalksOn` equals its total multiplicity across all
face boundary walks. -/
theorem ofWalksOn_sideCount {Γ : SerreGraph.{u, v}} [DecidableEq Γ.E] {d₀ : Γ.E}
    {P : Γ.V → Prop} (hP : ∀ e : Γ.E, Γ.toGeomEdge e ≠ Γ.toGeomEdge d₀ → P (Γ.src e))
    {F : Type w} [Fintype F] (walk : F → List Γ.E) (hw : ∀ f, IsClosedWalk Γ (walk f))
    (hav : ∀ f (i : Fin (walk f).length), Γ.toGeomEdge (walk f)[i] ≠ Γ.toGeomEdge d₀)
    (e : (Γ.deleteEdgeOn d₀ P hP).E) :
    (ofWalksOn Γ d₀ P hP F walk hw hav).sideCount e = ∑ f : F, (walk f).count e.1 := by
  let C := ofWalksOn Γ d₀ P hP F walk hw hav
  change C.sideCount e = _
  rw [C.sideCount_def]
  let eqv : {c : C.Corner // C.outgoing c = e} ≃
      Σ f : F, {i : Fin (walk f).length // (walk f)[i] = e.1} :=
    { toFun := fun ⟨⟨f, i⟩, h⟩ ↦
        ⟨f, ⟨i, congrArg Subtype.val ((C.outgoing_def ⟨f, i⟩).symm.trans h)⟩⟩
      invFun := fun ⟨f, ⟨i, h⟩⟩ ↦ ⟨⟨f, i⟩, (C.outgoing_def ⟨f, i⟩).trans (Subtype.ext h)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr eqv, Nat.card_sigma]
  exact Finset.sum_congr rfl fun f _ ↦ card_fin_filter_eq_count (walk f) e.1

private lemma ofWalksOn_link_corner {Γ : SerreGraph.{u, v}} {d₀ : Γ.E} {P : Γ.V → Prop}
    (hP : ∀ e : Γ.E, Γ.toGeomEdge e ≠ Γ.toGeomEdge d₀ → P (Γ.src e))
    {F : Type w} (walk : F → List Γ.E) (hw : ∀ f, IsClosedWalk Γ (walk f))
    (hav : ∀ f (i : Fin (walk f).length), Γ.toGeomEdge (walk f)[i] ≠ Γ.toGeomEdge d₀)
    {f : F} (k : Fin (walk f).length) {v : (Γ.deleteEdgeOn d₀ P hP).V}
    {a b : ((ofWalksOn Γ d₀ P hP F walk hw hav).vertexLink v).V}
    (ha : a.1.1 = (walk f)[k])
    (hb : b.1.1 = Γ.rev (walk f)[(finRotate (walk f).length).symm k]) :
    Nonempty (((ofWalksOn Γ d₀ P hP F walk hw hav).vertexLink v).Path a b) := by
  let C := ofWalksOn Γ d₀ P hP F walk hw hav
  have hcv : C.cornerVertex ⟨f, k⟩ = v := by
    rw [← C.src_outgoing, C.outgoing_def]
    exact Subtype.ext ((congrArg Γ.src ha).symm.trans (congrArg Subtype.val a.2))
  exact C.nonempty_vertexLink_path ⟨⟨f, k⟩, hcv⟩
    (Subtype.ext (ha.trans (congrArg Subtype.val (C.outgoing_def ⟨f, k⟩).symm)))
    (Subtype.ext (hb.trans (congrArg Γ.rev (congrArg Subtype.val (C.incoming_def ⟨f, k⟩).symm))))

/-- Consecutive darts `(walk f)[j]` and `(walk f)[j + 1]` in a face walk of `ofWalksOn` are linked
by a path in the vertex link at their shared vertex. -/
theorem ofWalksOn_link_consec {Γ : SerreGraph.{u, v}} {d₀ : Γ.E} {P : Γ.V → Prop}
    (hP : ∀ e : Γ.E, Γ.toGeomEdge e ≠ Γ.toGeomEdge d₀ → P (Γ.src e))
    {F : Type w} (walk : F → List Γ.E) (hw : ∀ f, IsClosedWalk Γ (walk f))
    (hav : ∀ f (i : Fin (walk f).length), Γ.toGeomEdge (walk f)[i] ≠ Γ.toGeomEdge d₀)
    {f : F} {j : ℕ} (hj : j + 1 < (walk f).length) {v : (Γ.deleteEdgeOn d₀ P hP).V}
    {a b : ((ofWalksOn Γ d₀ P hP F walk hw hav).vertexLink v).V}
    (ha : a.1.1 = (walk f)[j + 1]) (hb : b.1.1 = Γ.rev (walk f)[j]) :
    Nonempty (((ofWalksOn Γ d₀ P hP F walk hw hav).vertexLink v).Path a b) := by
  have hprev : (finRotate (walk f).length).symm ⟨j + 1, hj⟩ = ⟨j, by omega⟩ :=
    Fin.ext (by rw [finRotate_symm_val_eq]; simp)
  exact ofWalksOn_link_corner hP walk hw hav ⟨j + 1, hj⟩ ha
    (hb.trans (congrArg Γ.rev (congrArg (fun i : Fin (walk f).length ↦ (walk f)[i]) hprev.symm)))

/-- The last and first darts of a closed face walk in `ofWalksOn` are linked by a path in the
vertex link at their shared vertex. -/
theorem ofWalksOn_link_wrap {Γ : SerreGraph.{u, v}} {d₀ : Γ.E} {P : Γ.V → Prop}
    (hP : ∀ e : Γ.E, Γ.toGeomEdge e ≠ Γ.toGeomEdge d₀ → P (Γ.src e))
    {F : Type w} (walk : F → List Γ.E) (hw : ∀ f, IsClosedWalk Γ (walk f))
    (hav : ∀ f (i : Fin (walk f).length), Γ.toGeomEdge (walk f)[i] ≠ Γ.toGeomEdge d₀)
    (f : F) {v : (Γ.deleteEdgeOn d₀ P hP).V}
    {a b : ((ofWalksOn Γ d₀ P hP F walk hw hav).vertexLink v).V}
    (ha : a.1.1 = (walk f)[0]'(List.length_pos_iff.mpr (hw f).1))
    (hb : b.1.1 = Γ.rev ((walk f)[(walk f).length - 1]'(by
      have := List.length_pos_iff.mpr (hw f).1; omega))) :
    Nonempty (((ofWalksOn Γ d₀ P hP F walk hw hav).vertexLink v).Path a b) := by
  have hpos : 0 < (walk f).length := List.length_pos_iff.mpr (hw f).1
  have hprev : (finRotate (walk f).length).symm ⟨0, hpos⟩ = ⟨(walk f).length - 1, by omega⟩ :=
    Fin.ext (by rw [finRotate_symm_val_eq]; simp)
  exact ofWalksOn_link_corner hP walk hw hav ⟨0, hpos⟩ ha
    (hb.trans (congrArg Γ.rev (congrArg (fun i : Fin (walk f).length ↦ (walk f)[i]) hprev.symm)))

/-- Surface-link preservation for `ofWalksOn` when every non-deleted corner stays connected in its
vertex link and the two germs adjacent to `{d₀, rev d₀}` are bridged at each retained endpoint. -/
theorem surfaceLink_ofWalksOn {S : SurfaceModel.{u, v, w}} (hS : S.IsClosed)
    (hloop : ∀ e : S.graph.E, S.graph.src e ≠ S.graph.tgt e) (d₀ : S.graph.E)
    (P : S.graph.V → Prop)
    (hP : ∀ e : S.graph.E, S.graph.toGeomEdge e ≠ S.graph.toGeomEdge d₀ → P (S.graph.src e))
    {F : Type w} [Finite F] (walk : F → List S.graph.E) (hw : ∀ f, IsClosedWalk S.graph (walk f))
    (hav : ∀ f (i : Fin (walk f).length), S.graph.toGeomEdge (walk f)[i] ≠ S.graph.toGeomEdge d₀)
    (hdeg : ∀ e : (S.graph.deleteEdgeOn d₀ P hP).E,
      (ofWalksOn S.graph d₀ P hP F walk hw hav).sideCount ((S.graph.deleteEdgeOn d₀ P hP).rev e) +
        (ofWalksOn S.graph d₀ P hP F walk hw hav).sideCount e = 2)
    (hkeep : ∀ (c : S.Corner)
      (h1 : S.graph.toGeomEdge (S.outgoing c) ≠ S.graph.toGeomEdge d₀)
      (h2 : S.graph.toGeomEdge (S.incoming c) ≠ S.graph.toGeomEdge d₀) (hv : P (S.cornerVertex c)),
      Nonempty (((ofWalksOn S.graph d₀ P hP F walk hw hav).vertexLink ⟨S.cornerVertex c, hv⟩).Path
        ⟨⟨S.outgoing c, h1⟩, Subtype.ext (S.src_outgoing c)⟩
        ⟨⟨S.graph.rev (S.incoming c), by rwa [S.graph.toGeomEdge_rev]⟩,
          Subtype.ext ((S.graph.src_rev _).trans (S.tgt_incoming c))⟩))
    (hbr : ∀ (d : S.graph.E), S.graph.toGeomEdge d = S.graph.toGeomEdge d₀ →
      ∀ hdP : P (S.graph.src d), ∃ (e₁ e₂ : (S.vertexLink (S.graph.src d)).E),
        e₁ ≠ e₂ ∧ ((S.vertexLink (S.graph.src d)).src e₁).1 = d ∧
        ((S.vertexLink (S.graph.src d)).src e₂).1 = d ∧
        ∃ (ht₁ : S.graph.toGeomEdge ((S.vertexLink (S.graph.src d)).tgt e₁).1 ≠
            S.graph.toGeomEdge d₀)
          (ht₂ : S.graph.toGeomEdge ((S.vertexLink (S.graph.src d)).tgt e₂).1 ≠
            S.graph.toGeomEdge d₀),
          Nonempty (((ofWalksOn S.graph d₀ P hP F walk hw hav).vertexLink ⟨S.graph.src d, hdP⟩).Path
            ⟨⟨_, ht₁⟩, Subtype.ext ((S.vertexLink (S.graph.src d)).tgt e₁).2⟩
            ⟨⟨_, ht₂⟩, Subtype.ext ((S.vertexLink (S.graph.src d)).tgt e₂).2⟩)) :
    (∀ x, (ofWalksOn S.graph d₀ P hP F walk hw hav).HasSurfaceLink x) ∧
      (∀ e, (ofWalksOn S.graph d₀ P hP F walk hw hav).linkDegree e = 2) := by
  let C := ofWalksOn S.graph d₀ P hP F walk hw hav
  have _ : Finite C.Face := inferInstanceAs (Finite F)
  have hld : ∀ e : C.graph.E, C.linkDegree e = 2 := fun e ↦
    (C.linkDegree_eq_sideCount_rev_add_sideCount e).trans (hdeg e)
  refine ⟨fun ⟨w, hw'⟩ ↦ ?_, hld⟩
  refine (C.hasSurfaceLink_iff ⟨w, hw'⟩).mpr ⟨inferInstance, ?_, .inl fun e _ ↦ hld e⟩
  have hstep : ∀ (x : (S.vertexLink w).E)
      (h1 : S.graph.toGeomEdge ((S.vertexLink w).src x).1 ≠ S.graph.toGeomEdge d₀)
      (h2 : S.graph.toGeomEdge ((S.vertexLink w).tgt x).1 ≠ S.graph.toGeomEdge d₀),
      Nonempty ((C.vertexLink ⟨w, hw'⟩).Path
        ⟨⟨((S.vertexLink w).src x).1, h1⟩, Subtype.ext ((S.vertexLink w).src x).2⟩
        ⟨⟨((S.vertexLink w).tgt x).1, h2⟩, Subtype.ext ((S.vertexLink w).tgt x).2⟩) := by
    rintro ⟨⟨c, hc⟩, _ | _⟩ h1 h2
    · have hs : ((S.vertexLink w).src (⟨c, hc⟩, false)).1 = S.graph.rev (S.incoming c) :=
        S.vertexLink_src_false ⟨c, hc⟩
      have ht : ((S.vertexLink w).tgt (⟨c, hc⟩, false)).1 = S.outgoing c :=
        (congrArg Subtype.val (S.vertexLink_tgt (⟨c, hc⟩, false))).trans (S.vertexLink_src_true _)
      have h1' : S.graph.toGeomEdge (S.incoming c) ≠ S.graph.toGeomEdge d₀ := by
        rw [← S.graph.toGeomEdge_rev]; exact hs ▸ h1
      obtain ⟨p⟩ := hkeep c (ht ▸ h2) h1' (hc.symm ▸ hw')
      subst hc
      have e1 : (⟨⟨((S.vertexLink (S.cornerVertex c)).src (⟨c, rfl⟩, false)).1, h1⟩,
          Subtype.ext ((S.vertexLink (S.cornerVertex c)).src (⟨c, rfl⟩, false)).2⟩ :
          (C.vertexLink ⟨S.cornerVertex c, hw'⟩).V) =
          ⟨⟨S.graph.rev (S.incoming c), by rwa [S.graph.toGeomEdge_rev]⟩,
            Subtype.ext ((S.graph.src_rev _).trans (S.tgt_incoming c))⟩ :=
        Subtype.ext (Subtype.ext hs)
      have e2 : (⟨⟨((S.vertexLink (S.cornerVertex c)).tgt (⟨c, rfl⟩, false)).1, h2⟩,
          Subtype.ext ((S.vertexLink (S.cornerVertex c)).tgt (⟨c, rfl⟩, false)).2⟩ :
          (C.vertexLink ⟨S.cornerVertex c, hw'⟩).V) =
          ⟨⟨S.outgoing c, ht ▸ h2⟩, Subtype.ext (S.src_outgoing c)⟩ :=
        Subtype.ext (Subtype.ext ht)
      exact ⟨(e1 ▸ e2 ▸ p.reverse : _)⟩
    · have hs : ((S.vertexLink w).src (⟨c, hc⟩, true)).1 = S.outgoing c :=
        S.vertexLink_src_true ⟨c, hc⟩
      have ht : ((S.vertexLink w).tgt (⟨c, hc⟩, true)).1 = S.graph.rev (S.incoming c) :=
        (congrArg Subtype.val (S.vertexLink_tgt (⟨c, hc⟩, true))).trans (S.vertexLink_src_false _)
      have h2' : S.graph.toGeomEdge (S.incoming c) ≠ S.graph.toGeomEdge d₀ := by
        rw [← S.graph.toGeomEdge_rev]; exact ht ▸ h2
      obtain ⟨p⟩ := hkeep c (hs ▸ h1) h2' (hc.symm ▸ hw')
      subst hc
      have e1 : (⟨⟨((S.vertexLink (S.cornerVertex c)).src (⟨c, rfl⟩, true)).1, h1⟩,
          Subtype.ext ((S.vertexLink (S.cornerVertex c)).src (⟨c, rfl⟩, true)).2⟩ :
          (C.vertexLink ⟨S.cornerVertex c, hw'⟩).V) =
          ⟨⟨S.outgoing c, hs ▸ h1⟩, Subtype.ext (S.src_outgoing c)⟩ :=
        Subtype.ext (Subtype.ext hs)
      have e2 : (⟨⟨((S.vertexLink (S.cornerVertex c)).tgt (⟨c, rfl⟩, true)).1, h2⟩,
          Subtype.ext ((S.vertexLink (S.cornerVertex c)).tgt (⟨c, rfl⟩, true)).2⟩ :
          (C.vertexLink ⟨S.cornerVertex c, hw'⟩).V) =
          ⟨⟨S.graph.rev (S.incoming c), by rwa [S.graph.toGeomEdge_rev]⟩,
            Subtype.ext ((S.graph.src_rev _).trans (S.tgt_incoming c))⟩ :=
        Subtype.ext (Subtype.ext ht)
      exact ⟨(e1 ▸ e2 ▸ p : _)⟩
  have hsup : ∀ (d : S.graph.E), S.graph.toGeomEdge d = S.graph.toGeomEdge d₀ →
      w = S.graph.src d → (C.vertexLink ⟨w, hw'⟩).Connected := by
    rintro d hd rfl
    obtain ⟨e₁, e₂, hne, hs₁, hs₂, ht₁, ht₂, hbridge⟩ := hbr d hd hw'
    let a₀ : (S.vertexLink (S.graph.src d)).V := ⟨d, rfl⟩
    have hd2 : (S.vertexLink (S.graph.src d)).vertexDegree a₀ = 2 :=
      (linkDegree_eq_vertexLink_vertexDegree S.toPolygonalComplex a₀).symm.trans
        (isClosed_iff_forall_linkDegree_eq_two.mp hS d)
    obtain ⟨-, hconn, -⟩ := (S.hasSurfaceLink_iff (S.graph.src d)).mp (S.hasSurfaceLink _)
    have hg : ∀ a : (S.vertexLink (S.graph.src d)).V, a ≠ a₀ →
        S.graph.toGeomEdge a.1 ≠ S.graph.toGeomEdge d₀ := fun a ha h ↦ by
      rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp (h.trans hd.symm).symm with h' | h'
      · exact ha (Subtype.ext h')
      · exact hloop d
          (((S.graph.src_rev d).symm.trans (congrArg S.graph.src h'.symm)).trans a.2).symm
    let eqV : (C.vertexLink ⟨S.graph.src d, hw'⟩).V ≃
        {a : (S.vertexLink (S.graph.src d)).V // a ≠ a₀} :=
      { toFun := fun x ↦ ⟨⟨x.1.1, congrArg Subtype.val x.2⟩,
          fun h ↦ x.1.2 ((congrArg S.graph.toGeomEdge (congrArg Subtype.val h)).trans hd)⟩
        invFun := fun a ↦ ⟨⟨a.1.1, hg a.1 a.2⟩, Subtype.ext a.1.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact SerreGraph.connected_of_vertexSuppression hconn hd2 hne
      (Subtype.ext hs₁) (Subtype.ext hs₂)
      (fun h ↦ ht₁ ((congrArg S.graph.toGeomEdge (congrArg Subtype.val h)).trans hd))
      (fun h ↦ ht₂ ((congrArg S.graph.toGeomEdge (congrArg Subtype.val h)).trans hd))
      eqV (fun x ha hb ↦ hstep x (hg _ ha) (hg _ hb)) hbridge
  by_cases hwu : w = S.graph.src d₀
  · exact hsup d₀ rfl hwu
  · by_cases hwv : w = S.graph.src (S.graph.rev d₀)
    · exact hsup (S.graph.rev d₀) (S.graph.toGeomEdge_rev d₀) hwv
    · obtain ⟨-, hconn_w, -⟩ := (S.hasSurfaceLink_iff w).mp (S.hasSurfaceLink w)
      have hg : ∀ a : (S.vertexLink w).V, S.graph.toGeomEdge a.1 ≠ S.graph.toGeomEdge d₀ :=
        fun a h ↦ by
          rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp h.symm with h' | h'
          · exact hwu (a.2.symm.trans (congrArg S.graph.src h'))
          · exact hwv (a.2.symm.trans (congrArg S.graph.src h'))
      let eqV : (S.vertexLink w).V ≃ (C.vertexLink ⟨w, hw'⟩).V :=
        { toFun := fun a ↦ ⟨⟨a.1, hg a⟩, Subtype.ext a.2⟩
          invFun := fun x ↦ ⟨x.1.1, congrArg Subtype.val x.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      obtain ⟨⟨a₀⟩, hpre⟩ := (S.vertexLink w).connected_iff.mp hconn_w
      refine (C.vertexLink ⟨w, hw'⟩).connected_iff.mpr ⟨⟨eqV a₀⟩,
        (C.vertexLink ⟨w, hw'⟩).preconnected_iff.mpr fun x y ↦ ?_⟩
      obtain ⟨p⟩ := (S.vertexLink w).preconnected_iff.mp hpre (eqV.symm x) (eqV.symm y)
      suffices ∀ {b c : (S.vertexLink w).V}, (S.vertexLink w).Path b c →
          Nonempty ((C.vertexLink ⟨w, hw'⟩).Path (eqV b) (eqV c)) by
        simpa only [eqV.apply_symm_apply] using this p
      intro b c q; induction q with
      | nil => exact ⟨.nil⟩
      | @cons b c _ st ih =>
        obtain ⟨p1⟩ := ih; obtain ⟨p2⟩ := hstep st.1 (hg _) (hg _)
        rw [show (⟨⟨((S.vertexLink w).src st.1).1, hg _⟩,
                Subtype.ext ((S.vertexLink w).src st.1).2⟩ :
              (C.vertexLink ⟨w, hw'⟩).V) = eqV b from congrArg eqV st.2.1,
            show (⟨⟨((S.vertexLink w).tgt st.1).1, hg _⟩,
                Subtype.ext ((S.vertexLink w).tgt st.1).2⟩ :
              (C.vertexLink ⟨w, hw'⟩).V) = eqV c from congrArg eqV st.2.2] at p2
        exact ⟨p1.comp p2⟩

/-- Restriction of a polygonal complex to a dart-closed vertex predicate `P`. -/
abbrev restrictComponentComplex (C : PolygonalComplex.{u, v, w})
    (P : C.graph.V → Prop) (hP : ∀ e : C.graph.E, P (C.graph.src e) → P (C.graph.tgt e)) :
    PolygonalComplex.{u, v, w} where
  graph := C.graph.inducedSubgraph P hP
  Face := {f : C.Face // P (C.graph.src (C.side f ⟨0, C.sides_pos f⟩))}
  sides f := C.sides f.1; sides_pos f := C.sides_pos f.1
  side f i := ⟨C.side f.1 i, by
    have hwalk : ∀ (m : ℕ) (hm : m < C.sides f.1), P (C.graph.src (C.side f.1 ⟨m, hm⟩)) := by
      intro m; induction m with
      | zero => intro _; exact f.2
      | succ m ih =>
        intro hm
        have hrot : finRotate (C.sides f.1) ⟨m, Nat.lt_of_succ_lt hm⟩ = ⟨m + 1, hm⟩ :=
          Fin.ext (by rw [finRotate_val_eq]; exact Nat.mod_eq_of_lt hm)
        have ht := C.tgt_side f.1 ⟨m, Nat.lt_of_succ_lt hm⟩; rw [hrot] at ht; rw [← ht]
        exact hP _ (ih (Nat.lt_of_succ_lt hm))
    exact hwalk i.1 i.2⟩
  tgt_side f i := Subtype.ext (C.tgt_side f.1 i)

/-- An edge-invariant vertex predicate `P` holds at side `i` of a face iff it holds at side `0`. -/
theorem side_P_iff_zero (C : PolygonalComplex.{u, v, w})
    (P : C.graph.V → Prop) (hP : ∀ e : C.graph.E, P (C.graph.src e) → P (C.graph.tgt e))
    (f : C.Face) (i : Fin (C.sides f)) :
    P (C.graph.src (C.side f i)) ↔ P (C.graph.src (C.side f ⟨0, C.sides_pos f⟩)) := by
  have hwalk : ∀ (m : ℕ) (hm : m < C.sides f),
      P (C.graph.src (C.side f ⟨m, hm⟩)) ↔ P (C.graph.src (C.side f ⟨0, C.sides_pos f⟩)) := by
    intro m; induction m with
    | zero => intro _; exact Iff.rfl
    | succ m ih =>
      intro hm
      have hrot : finRotate (C.sides f) ⟨m, Nat.lt_of_succ_lt hm⟩ = ⟨m + 1, hm⟩ :=
        Fin.ext (by rw [finRotate_val_eq]; exact Nat.mod_eq_of_lt hm)
      have hst : P (C.graph.src (C.side f ⟨m, Nat.lt_of_succ_lt hm⟩)) ↔
          P (C.graph.src (C.side f ⟨m + 1, hm⟩)) := by
        rw [← hrot, ← C.tgt_side f ⟨m, Nat.lt_of_succ_lt hm⟩]
        exact ⟨hP _, fun ht ↦ by
          have := hP (C.graph.rev (C.side f ⟨m, Nat.lt_of_succ_lt hm⟩)) (by rwa [C.graph.src_rev])
          rwa [C.graph.tgt_rev] at this⟩
      exact hst.symm.trans (ih (Nat.lt_of_succ_lt hm))
  exact hwalk i.1 i.2

/-- Vertex-link isomorphism between `restrictComponentComplex C P hP` and `C`. -/
def restrictComponentLinkIso (C : PolygonalComplex.{u, v, w})
    (P : C.graph.V → Prop) (hP : ∀ e : C.graph.E, P (C.graph.src e) → P (C.graph.tgt e))
    (v : (restrictComponentComplex C P hP).graph.V) :
    ((restrictComponentComplex C P hP).vertexLink v).Iso (C.vertexLink v.1) :=
  let D := restrictComponentComplex C P hP
  have hcv : ∀ c : D.Corner, (D.cornerVertex c).1 = C.cornerVertex ⟨c.1.1, c.2⟩ := fun ⟨f, i⟩ ↦ by
    rw [← D.src_outgoing, D.outgoing_def, ← C.src_outgoing, C.outgoing_def]
  have hc_P : ∀ c : C.Corner, C.cornerVertex c = v.1 →
      P (C.graph.src (C.side c.1 ⟨0, C.sides_pos c.1⟩)) := fun ⟨f, i⟩ hc ↦
    (side_P_iff_zero C P hP f i).mp (by
      rw [← C.src_outgoing ⟨f, i⟩, C.outgoing_def] at hc; exact hc ▸ v.2)
  let φC : {c : D.Corner // D.cornerVertex c = v} ≃ {c : C.Corner // C.cornerVertex c = v.1} :=
    { toFun := fun ⟨⟨f, i⟩, hc⟩ ↦ ⟨⟨f.1, i⟩, (hcv ⟨f, i⟩).symm.trans (congrArg Subtype.val hc)⟩
      invFun := fun ⟨⟨f, i⟩, hc⟩ ↦ ⟨⟨⟨f, hc_P ⟨f, i⟩ hc⟩, i⟩,
        Subtype.ext ((hcv ⟨⟨f, _⟩, i⟩).trans hc)⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  { equivV := ⟨fun a ↦ ⟨a.1.1, congrArg Subtype.val a.2⟩,
      fun a ↦ ⟨⟨a.1, a.2.symm ▸ v.2⟩, Subtype.ext a.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    equivE := Equiv.prodCongr φC (Equiv.refl Bool)
    map_src := fun ⟨⟨⟨f, i⟩, hc⟩, b⟩ ↦ by
      cases b
      · exact Subtype.ext ((C.vertexLink_src_false _).trans ((congrArg C.graph.rev (by
          rw [C.incoming_def]; exact (congrArg Subtype.val (D.incoming_def ⟨f, i⟩)).symm)).trans
          (congrArg Subtype.val (D.vertexLink_src_false ⟨⟨f, i⟩, hc⟩).symm)))
      · exact Subtype.ext ((C.vertexLink_src_true _).trans (by
          rw [C.outgoing_def]
          exact (congrArg Subtype.val (D.outgoing_def ⟨f, i⟩).symm).trans
            (congrArg Subtype.val (D.vertexLink_src_true ⟨⟨f, i⟩, hc⟩).symm)))
    map_rev := fun _ ↦ rfl }

/-- Closed polygonal surface model obtained by restricting a closed polygonal complex with surface
links to a connected dart-closed vertex predicate `P`. -/
def restrictClosedModel (C : PolygonalComplex.{u, v, w}) [Finite C.Face]
    (hlink : ∀ v : C.graph.V, C.HasSurfaceLink v) (hcl : ∀ e : C.graph.E, C.linkDegree e = 2)
    (P : C.graph.V → Prop) (hP : ∀ e : C.graph.E, P (C.graph.src e) → P (C.graph.tgt e))
    (hconn : (C.graph.inducedSubgraph P hP).Connected) : SurfaceModel.{u, v, w} where
  toPolygonalComplex := restrictComponentComplex C P hP
  finite_face := inferInstanceAs
    (Finite {f : C.Face // P (C.graph.src (C.side f ⟨0, C.sides_pos f⟩))})
  connected := hconn
  hasSurfaceLink v := by
    let D := restrictComponentComplex C P hP
    let ψ := restrictComponentLinkIso C P hP v
    obtain ⟨_, hlc, _⟩ := (C.hasSurfaceLink_iff v.1).mp (hlink v.1)
    exact (D.hasSurfaceLink_iff v).mpr ⟨Finite.of_equiv _ ψ.equivE.symm, ψ.connected_iff.mp hlc,
      .inl fun e he ↦ (linkDegree_eq_vertexLink_vertexDegree D ⟨e, he⟩).trans
        ((ψ.vertexDegree_eq ⟨e, he⟩).symm.trans
          ((linkDegree_eq_vertexLink_vertexDegree C ⟨e.1, congrArg Subtype.val he⟩).symm.trans
            (hcl e.1)))⟩

/-- Every `restrictClosedModel` is closed. -/
theorem restrictClosedModel_isClosed {C : PolygonalComplex.{u, v, w}} [Finite C.Face]
    (hlink : ∀ v : C.graph.V, C.HasSurfaceLink v) (hcl : ∀ e : C.graph.E, C.linkDegree e = 2)
    (P : C.graph.V → Prop) (hP : ∀ e : C.graph.E, P (C.graph.src e) → P (C.graph.tgt e))
    (hconn : (C.graph.inducedSubgraph P hP).Connected) :
    (restrictClosedModel C hlink hcl P hP hconn).IsClosed := by
  rw [isClosed_iff_forall_linkDegree_eq_two]
  intro e; let D := restrictComponentComplex C P hP
  exact (linkDegree_eq_vertexLink_vertexDegree D ⟨e, rfl⟩).trans
    (((restrictComponentLinkIso C P hP (D.graph.src e)).vertexDegree_eq ⟨e, rfl⟩).symm.trans
      ((linkDegree_eq_vertexLink_vertexDegree C ⟨e.1, rfl⟩).symm.trans (hcl e.1)))

private lemma natCard_subtype_add_compl {α : Type u'} [Finite α] (p : α → Prop) :
    Nat.card {x : α // p x} + Nat.card {x : α // ¬ p x} = Nat.card α := by
  classical
  exact (Nat.card_sum).symm.trans (Nat.card_congr
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x ↦ if h : p x then .inl ⟨x, h⟩ else .inr ⟨x, h⟩
      left_inv := fun s ↦ by rcases s with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
      right_inv := fun x ↦ by by_cases h : p x <;> simp [h] })

/-- Splitting a finite closed polygonal complex into two complementary connected dart-closed
components adds their Euler characteristics. -/
theorem eulerChar_split_components {C : PolygonalComplex.{u, v, w}} [Finite C.Face]
    [Finite C.graph.V] [Finite C.graph.E] (hlink : ∀ v : C.graph.V, C.HasSurfaceLink v)
    (hcl : ∀ e : C.graph.E, C.linkDegree e = 2)
    (P : C.graph.V → Prop) (hP : ∀ e : C.graph.E, P (C.graph.src e) → P (C.graph.tgt e))
    (hQ : ∀ e : C.graph.E, ¬ P (C.graph.src e) → ¬ P (C.graph.tgt e))
    (hconnP : (C.graph.inducedSubgraph P hP).Connected)
    (hconnQ : (C.graph.inducedSubgraph (fun x ↦ ¬ P x) hQ).Connected) :
    (restrictClosedModel C hlink hcl P hP hconnP).eulerChar +
      (restrictClosedModel C hlink hcl (fun x ↦ ¬ P x) hQ hconnQ).eulerChar = C.eulerChar := by
  have hV := natCard_subtype_add_compl P
  have hF := natCard_subtype_add_compl
    (fun f : C.Face ↦ P (C.graph.src (C.side f ⟨0, C.sides_pos f⟩)))
  have hE := C.graph.natCard_geomEdge_inducedSubgraph_add P hP hQ
  rw [eulerChar_def, eulerChar_def, eulerChar_def]
  change ((Nat.card {x : C.graph.V // P x} : ℤ) -
      Nat.card (C.graph.inducedSubgraph P hP).GeomEdge +
      Nat.card {f : C.Face // P (C.graph.src (C.side f ⟨0, C.sides_pos f⟩))}) +
    ((Nat.card {x : C.graph.V // ¬ P x} : ℤ) -
      Nat.card (C.graph.inducedSubgraph (fun x ↦ ¬ P x) hQ).GeomEdge +
      Nat.card {f : C.Face // ¬ P (C.graph.src (C.side f ⟨0, C.sides_pos f⟩))}) = _
  omega

/-- After deleting a single geometric edge `{d₀, rev d₀}` from a connected Serre graph `Γ`, every
vertex is reachable in `Γ.deleteEdge d₀` from `src d₀` or from `tgt d₀`. -/
theorem deleteEdge_reach_or {Γ : SerreGraph.{u, v}} (hconn : Γ.Connected) (d₀ : Γ.E)
    (x : Γ.V) :
    Nonempty ((Γ.deleteEdge d₀).Path (Γ.src d₀) x) ∨
      Nonempty ((Γ.deleteEdge d₀).Path (Γ.tgt d₀) x) := by
  let Γ' := Γ.deleteEdge d₀
  obtain ⟨-, hpre⟩ := Γ.connected_iff.mp hconn
  obtain ⟨p⟩ := Γ.preconnected_iff.mp hpre (Γ.src d₀) x
  induction p with
  | nil => exact .inl ⟨.nil⟩
  | @cons b c _ step ih =>
    by_cases hmem : Γ.toGeomEdge step.1 = Γ.toGeomEdge d₀
    · rcases Γ.toGeomEdge_eq_toGeomEdge_iff.mp hmem.symm with h | h
      · have hc : c = Γ.tgt d₀ := step.2.2.symm.trans (congrArg Γ.tgt h)
        subst hc; exact .inr ⟨.nil⟩
      · have hc : c = Γ.src d₀ := step.2.2.symm.trans ((congrArg Γ.tgt h).trans (Γ.tgt_rev d₀))
        subst hc; exact .inl ⟨.nil⟩
    · let st' : Quiver.Hom (V := Γ'.V) b c := ⟨⟨step.1, hmem⟩, step.2.1, step.2.2⟩
      rcases ih with h | h
      · exact .inl ⟨h.some.cons st'⟩
      · exact .inr ⟨h.some.cons st'⟩

end WalkHelpers

end TauCeti.SurfaceModel
