module

public import PaperLib.Topology.Surface.EdgeSurgery

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Single-Edge Deletion Surgery, Universal Euler Bound, and Subgraph Closure

Single-edge deletion surgery on loopless closed `TauCeti.SurfaceModel`s, the universal Euler
characteristic upper bound `S.eulerChar ≤ 2` for loopless closed polygonal surface models, and
Euler-nondecreasing component extraction after edge deletion.

## Main declarations

- `TauCeti.SurfaceModel.IsClosed.exists_deleteEdge_surgery`: single-edge deletion trichotomy on
  loopless closed `SurfaceModel`s with at least `2` geometric edges.
- `TauCeti.SurfaceModel.IsClosed.eulerChar_le_two_of_loopless`: universal bound `S.eulerChar ≤ 2`.
- `TauCeti.SurfaceModel.IsClosed.exists_component_of_deleteEdge`: Euler-nondecreasing component
  extraction after deleting a geometric edge.
-/

@[expose] public section

universe u v w u' v' w'

namespace TauCeti.SurfaceModel

open PolygonalComplex

section SurgeryHelpers

private lemma finRotate_val_eq {n : ℕ} (i : Fin n) : (finRotate n i).1 = (i.1 + 1) % n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    by_cases hm : i = Fin.last m
    · subst hm; rw [finRotate_last]; simp
    · rw [coe_finRotate_of_ne_last hm, Nat.mod_eq_of_lt (by have := Fin.val_lt_last hm; omega)]

private lemma finRotate_symm_val_eq {n : ℕ} (i : Fin n) :
    ((finRotate n).symm i).1 = if i.1 = 0 then n - 1 else i.1 - 1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    by_cases h0 : i.1 = 0
    · obtain rfl : i = 0 := Fin.ext h0; rw [(Equiv.symm_apply_eq _).mpr finRotate_last.symm]; simp
    · simp only [h0, ↓reduceIte]
      exact coe_finRotate_symm_of_ne_zero fun h ↦ h0 (congrArg Fin.val h)

private lemma finRotate_symm_zero {n : ℕ} (hn : 0 < n) :
    (finRotate n).symm ⟨0, hn⟩ = ⟨n - 1, by omega⟩ := Fin.ext (by rw [finRotate_symm_val_eq]; simp)
private lemma finRotate_symm_of_ne_zero {n : ℕ} (i : Fin n) (hi : i.1 ≠ 0) :
    (finRotate n).symm i = ⟨i.1 - 1, by omega⟩ := Fin.ext (by rw [finRotate_symm_val_eq]; simp [hi])
private lemma finRotate_pow_zero {n : ℕ} (hn : 0 < n) (k : Fin n) :
    ((finRotate n) ^ k.1) ⟨0, hn⟩ = k := by
  have hpow : ∀ (m : ℕ) (hm : m < n), (((finRotate n) ^ m) ⟨0, hn⟩).1 = m := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm; rw [pow_succ', Equiv.Perm.mul_apply, finRotate_val_eq, ih (Nat.lt_of_succ_lt hm),
        Nat.mod_eq_of_lt hm]
  exact Fin.ext (hpow k.1 k.2)
private lemma corner_ne_val {S : SurfaceModel.{u, v, w}} {f : S.Face} {i j : Fin (S.sides f)}
    (h : i.1 ≠ j.1) : (⟨f, i⟩ : S.Corner) ≠ ⟨f, j⟩ :=
  fun hc ↦ h (congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hc).2))
private lemma corner_ne_face {S : SurfaceModel.{u, v, w}} {f₁ f₂ : S.Face}
    {i : Fin (S.sides f₁)} {j : Fin (S.sides f₂)} (h : f₁ ≠ f₂) : (⟨f₁, i⟩ : S.Corner) ≠ ⟨f₂, j⟩ :=
  fun hc ↦ h (Sigma.mk.inj_iff.mp hc).1
private lemma eq_or_eq_of_natCard_le_two {α : Type*} [Finite α] (h : Nat.card α ≤ 2)
    {a b c : α} (hab : a ≠ b) : c = a ∨ c = b := by
  by_contra hne; push Not at hne
  let f3 : Fin 3 → α := fun j ↦ match j with | 0 => a | 1 => b | 2 => c
  have hinj : Function.Injective f3 := fun j₁ j₂ hj ↦ by
    fin_cases j₁ <;> fin_cases j₂ <;> simp only [f3] at hj <;>
      first | rfl | exact absurd hj hab | exact absurd hj.symm hab | exact absurd hj hne.1.symm
            | exact absurd hj hne.1 | exact absurd hj hne.2.symm | exact absurd hj hne.2
  have h3 : 3 ≤ Nat.card α := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f3 hinj
  omega

section FaceSeg
variable (S : SurfaceModel.{u, v, w}) (f : S.Face) (a len : ℕ) (hlen : a + len ≤ S.sides f)
private def faceSeg : List S.graph.E := List.ofFn fun j : Fin len ↦ S.side f ⟨a + j.1, by omega⟩
@[simp] private lemma faceSeg_length : (faceSeg S f a len hlen).length = len := List.length_ofFn
@[simp] private lemma faceSeg_getElem (j : ℕ) (hj : j < (faceSeg S f a len hlen).length) :
    (faceSeg S f a len hlen)[j] = S.side f ⟨a + j, by rw [faceSeg_length] at hj; omega⟩ := by
  simp [faceSeg]
private lemma isWalk_faceSeg : IsWalk S.graph (faceSeg S f a len hlen) := by
  rw [isWalk_iff]; intro j hj; rw [faceSeg_length] at hj; rw [faceSeg_getElem, faceSeg_getElem]
  have hr : finRotate (S.sides f) ⟨a + j, by omega⟩ = ⟨a + (j + 1), by omega⟩ :=
    Fin.ext (by rw [finRotate_val_eq]; dsimp only; exact Nat.mod_eq_of_lt (by omega))
  simpa only [hr] using S.tgt_side f ⟨a + j, by omega⟩
end FaceSeg

private lemma faceSeg_src {S : SurfaceModel.{u, v, w}} {f : S.Face} {a len : ℕ}
    (hlen : a + len ≤ S.sides f) (ha : 0 < a) (hpos : 0 < len) :
    S.graph.src ((faceSeg S f a len hlen)[0]'(by simp [hpos])) =
      S.graph.tgt (S.side f ⟨a - 1, by omega⟩) := by
  have hr : finRotate (S.sides f) ⟨a - 1, by omega⟩ = ⟨a, by omega⟩ := Fin.ext
    (by rw [finRotate_val_eq]; dsimp only; rw [Nat.sub_add_cancel ha, Nat.mod_eq_of_lt (by omega)])
  have ht := S.tgt_side f ⟨a - 1, by omega⟩; rw [hr] at ht; simpa using ht.symm
private lemma faceSeg_tgt_lt {S : SurfaceModel.{u, v, w}} {f : S.Face} {a len : ℕ}
    (hlen : a + len ≤ S.sides f) (hpos : 0 < len) (hlt : a + len < S.sides f) :
    S.graph.tgt ((faceSeg S f a len hlen)[(faceSeg S f a len hlen).length - 1]'(by simp [hpos])) =
      S.graph.src (S.side f ⟨a + len, hlt⟩) := by
  have hr : finRotate (S.sides f) ⟨a + (len - 1), by omega⟩ = ⟨a + len, hlt⟩ := Fin.ext (by
    rw [finRotate_val_eq]; dsimp only
    rw [show a + (len - 1) + 1 = a + len by omega, Nat.mod_eq_of_lt hlt])
  have ht := S.tgt_side f ⟨a + (len - 1), by omega⟩; rw [hr] at ht; simpa using ht
private lemma faceSeg_tgt_end {S : SurfaceModel.{u, v, w}} {f : S.Face} {a len : ℕ}
    (hlen : a + len ≤ S.sides f) (hpos : 0 < len) (hend : a + len = S.sides f) :
    S.graph.tgt ((faceSeg S f a len hlen)[(faceSeg S f a len hlen).length - 1]'(by simp [hpos])) =
      S.graph.src (S.side f ⟨0, S.sides_pos f⟩) := by
  have hr : finRotate (S.sides f) ⟨a + (len - 1), by omega⟩ = ⟨0, S.sides_pos f⟩ := Fin.ext (by
    rw [finRotate_val_eq]; dsimp only
    rw [show a + (len - 1) + 1 = S.sides f by omega, Nat.mod_self])
  have ht := S.tgt_side f ⟨a + (len - 1), by omega⟩; rw [hr] at ht; simpa using ht
private lemma faceSeg_av {S : SurfaceModel.{u, v, w}} {f : S.Face} {a len : ℕ}
    (hlen : a + len ≤ S.sides f) {d₀ : S.graph.E}
    (h : ∀ (j : ℕ) (hj : j < len),
      S.graph.toGeomEdge (S.outgoing ⟨f, ⟨a + j, by omega⟩⟩) ≠ S.graph.toGeomEdge d₀) :
    ∀ i : Fin (faceSeg S f a len hlen).length,
      S.graph.toGeomEdge (faceSeg S f a len hlen)[i] ≠ S.graph.toGeomEdge d₀ := fun i ↦ by
  simpa [S.outgoing_def] using h i.1 (i.2.trans_eq (faceSeg_length _ _ _ _ _))
private lemma ne_of_outgoing_av {S : SurfaceModel.{u, v, w}} {f : S.Face} {i k : Fin (S.sides f)}
    {g₀ : S.graph.GeomEdge} (h1 : S.graph.toGeomEdge (S.outgoing ⟨f, i⟩) ≠ g₀)
    (hk : S.graph.toGeomEdge (S.side f k) = g₀) : i.1 ≠ k.1 :=
  fun heq ↦ h1 (by rw [S.outgoing_def, Fin.ext heq, hk])
private lemma ne_succ_of_incoming_av {S : SurfaceModel.{u, v, w}} {f : S.Face}
    {i k : Fin (S.sides f)} {g₀ : S.graph.GeomEdge} (hi0 : i.1 ≠ 0)
    (h2 : S.graph.toGeomEdge (S.incoming ⟨f, i⟩) ≠ g₀)
    (hk : S.graph.toGeomEdge (S.side f k) = g₀) : i.1 ≠ k.1 + 1 :=
  fun heq ↦ h2 (by
    rw [S.incoming_def, finRotate_symm_of_ne_zero i hi0,
      show (⟨i.1 - 1, _⟩ : Fin (S.sides f)) = k from Fin.ext (by dsimp; omega), hk])
private def faceFull (S : SurfaceModel.{u, v, w}) (f : S.Face) : List S.graph.E :=
  List.ofFn (S.side f)
@[simp] private lemma faceFull_length (S : SurfaceModel.{u, v, w}) (f : S.Face) :
    (faceFull S f).length = S.sides f := List.length_ofFn
@[simp] private lemma faceFull_getElem (S : SurfaceModel.{u, v, w}) (f : S.Face) (j : ℕ)
    (hj : j < (faceFull S f).length) :
    (faceFull S f)[j] = S.side f ⟨j, by rwa [faceFull_length] at hj⟩ := by simp [faceFull]

private lemma isClosedWalk_faceFull (S : SurfaceModel.{u, v, w}) (f : S.Face) :
    IsClosedWalk S.graph (faceFull S f) := by
  have heq : faceFull S f = faceSeg S f 0 (S.sides f) (by omega) :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  refine (isClosedWalk_iff S.graph (List.ne_nil_of_length_pos (by simp [S.sides_pos f]))).mpr
    ⟨heq ▸ isWalk_faceSeg S f 0 (S.sides f) _, ?_⟩
  simpa [heq] using faceSeg_tgt_end (f := f) (a := 0) (by omega) (S.sides_pos f) (Nat.zero_add _)
private lemma isClosedWalk_append_of_endpoints {Γ : SerreGraph.{u, v}} {u₁ u₂ : List Γ.E}
    (h1_pos : 0 < u₁.length) (h2_pos : 0 < u₂.length) (h1 : IsWalk Γ u₁) (h2 : IsWalk Γ u₂)
    (h12 : Γ.tgt u₁[u₁.length - 1] = Γ.src u₂[0])
    (h21 : Γ.tgt u₂[u₂.length - 1] = Γ.src u₁[0]) : IsClosedWalk Γ (u₁ ++ u₂) := by
  refine (isClosedWalk_iff Γ (List.ne_nil_of_length_pos (by simp; omega))).mpr
    ⟨isWalk_append h1 h2 (fun _ _ ↦ h12), ?_⟩
  rw [List.getElem_append_right (by simp; omega), List.getElem_append_left h1_pos]
  simpa only [show (u₁ ++ u₂).length - 1 - u₁.length = u₂.length - 1 by simp; omega] using h21
private lemma card_fin_filter_eq_count {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    Nat.card {i : Fin l.length // l[i] = a} = l.count a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.count_cons, ← ih, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
    change (∑ i : Fin (l.length + 1), if (x :: l)[i] = a then 1 else 0) = _
    rw [Fin.sum_univ_succ]; by_cases h : x = a <;> simp [h, add_comm]
private lemma sideCount_eq_sum_faceFull (S : SurfaceModel.{u, v, w}) [DecidableEq S.graph.E]
    [Fintype S.Face] (e : S.graph.E) : S.sideCount e = ∑ f : S.Face, (faceFull S f).count e := by
  rw [S.sideCount_def]
  let eqv : {c : S.Corner // S.outgoing c = e} ≃
      Σ f : S.Face, {i : Fin (faceFull S f).length // (faceFull S f)[i] = e} :=
    { toFun := fun ⟨⟨f, i⟩, h⟩ ↦ ⟨f, ⟨⟨i.1, i.2.trans_eq (faceFull_length S f).symm⟩, by
        simpa [faceFull_getElem, S.outgoing_def] using h⟩⟩
      invFun := fun ⟨f, ⟨i, h⟩⟩ ↦ ⟨⟨f, ⟨i.1, i.2.trans_eq (faceFull_length S f)⟩⟩, by
        simpa [faceFull_getElem, S.outgoing_def] using h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr eqv, Nat.card_sigma]
  exact Finset.sum_congr rfl fun f _ ↦ card_fin_filter_eq_count (faceFull S f) e
private lemma faceFull_eq_cons_seg (S : SurfaceModel.{u, v, w}) (f : S.Face) :
    faceFull S f = [S.side f ⟨0, S.sides_pos f⟩] ++
      faceSeg S f 1 (S.sides f - 1) (by have := S.sides_pos f; omega) := by
  have hp := S.sides_pos f; refine List.ext_getElem (by simp; omega) fun j _ _ ↦ ?_
  rw [faceFull_getElem]; rcases j with _ | j
  · simp
  · rw [List.getElem_append_right (by simp)]; simp [Nat.add_comm 1 j]
private lemma faceFull_eq_split_two (S : SurfaceModel.{u, v, w}) (f : S.Face) {k : ℕ}
    (hk0 : 0 < k) (hkn : k < S.sides f) :
    faceFull S f = [S.side f ⟨0, S.sides_pos f⟩] ++ faceSeg S f 1 (k - 1) (by omega) ++
      [S.side f ⟨k, hkn⟩] ++ faceSeg S f (k + 1) (S.sides f - 1 - k) (by omega) := by
  refine List.ext_getElem (by simp; omega) fun j _ _ ↦ ?_
  rw [faceFull_getElem]
  by_cases hj0 : j = 0
  · subst hj0; simp
  · by_cases hjk : j < k
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega)]
      simpa using congrArg (S.side f) (Fin.ext (by dsimp only; omega))
    · by_cases hjeq : j = k
      · obtain rfl : j = k := hjeq
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simpa using congrArg (S.side f) (Fin.ext (by dsimp only; omega))
private def deleteEdgeOnTrueIso (Γ : SerreGraph.{u, v}) (d₀ : Γ.E) :
    (Γ.deleteEdge d₀).Iso (Γ.deleteEdgeOn d₀ (fun _ ↦ True) (fun _ _ ↦ trivial)) where
  equivV := ⟨fun x ↦ ⟨x, trivial⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  equivE := Equiv.refl _; map_src _ := rfl; map_rev _ := rfl
private lemma nonempty_deleteEdge_path_of_walk {Γ : SerreGraph.{u, v}} {d₀ : Γ.E} {w : List Γ.E}
    (hne : w ≠ []) (hw : IsWalk Γ w)
    (hav : ∀ i : Fin w.length, Γ.toGeomEdge w[i] ≠ Γ.toGeomEdge d₀) :
    Nonempty ((Γ.deleteEdge d₀).Path (Γ.src (w[0]'(List.length_pos_iff.mpr hne)))
      (Γ.tgt (w[w.length - 1]'(by have := List.length_pos_iff.mpr hne; omega)))) := by
  induction w with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    let st : Quiver.Hom (V := (Γ.deleteEdge d₀).V) (Γ.src a) (Γ.tgt a) :=
      ⟨⟨a, hav ⟨0, by simp⟩⟩, rfl, rfl⟩
    rcases rest with _ | ⟨b, tail⟩
    · exact ⟨Quiver.Hom.toPath st⟩
    · obtain ⟨p⟩ := ih (List.cons_ne_nil _ _)
        ((isWalk_iff Γ _).mpr fun i hi ↦ (isWalk_iff Γ _).mp hw (i + 1) (by simpa using hi))
        (fun i ↦ hav ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩)
      have hjoin : Γ.tgt a = Γ.src b := (isWalk_iff Γ _).mp hw 0 (by simp)
      change Nonempty ((Γ.deleteEdge d₀).Path (Γ.src a)
        (Γ.tgt ((b :: tail)[(b :: tail).length - 1]'(by simp))))
      rw [hjoin] at st; exact ⟨(Quiver.Hom.toPath st).comp p⟩
private lemma connected_deleteEdge_of_walk {Γ : SerreGraph.{u, v}} (hconn : Γ.Connected)
    {d₀ : Γ.E} {w : List Γ.E} (hne : w ≠ []) (hw : IsWalk Γ w)
    (hav : ∀ i : Fin w.length, Γ.toGeomEdge w[i] ≠ Γ.toGeomEdge d₀)
    (hs : Γ.src (w[0]'(List.length_pos_iff.mpr hne)) = Γ.tgt d₀)
    (ht : Γ.tgt (w[w.length - 1]'(by have := List.length_pos_iff.mpr hne; omega)) = Γ.src d₀) :
    (Γ.deleteEdge d₀).Connected := by
  obtain ⟨p_br⟩ := nonempty_deleteEdge_path_of_walk hne hw hav; rw [hs, ht] at p_br
  refine (Γ.deleteEdge d₀).connected_iff.mpr
    ⟨⟨Γ.src d₀⟩, (Γ.deleteEdge d₀).preconnected_of_forall_nonempty_path (Γ.src d₀) fun x ↦ ?_⟩
  rcases deleteEdge_reach_or hconn d₀ x with h | h
  · exact h
  · obtain ⟨q⟩ := h; exact ⟨p_br.reverse.comp q⟩
private lemma connected_inducedSubgraph_of_iff_path (Δ : SerreGraph.{u, v}) {P : Δ.V → Prop}
    (hP : ∀ e : Δ.E, P (Δ.src e) → P (Δ.tgt e)) (v₀ : Δ.V)
    (hiff : ∀ x : Δ.V, P x ↔ Nonempty (Δ.Path v₀ x)) :
    (Δ.inducedSubgraph P hP).Connected := by
  let G := Δ.inducedSubgraph P hP; let b0 : G.V := ⟨v₀, (hiff v₀).mpr ⟨.nil⟩⟩
  refine G.connected_iff.mpr ⟨⟨b0⟩, G.preconnected_of_forall_nonempty_path b0 fun x ↦ ?_⟩
  obtain ⟨q⟩ := (hiff x.1).mp x.2
  suffices ∀ {y : Δ.V} (r : Δ.Path v₀ y),
      Nonempty (@Quiver.Path _ G.toQuiver b0 ⟨y, (hiff y).mpr ⟨r⟩⟩) from this q
  intro y r; induction r with
  | nil => exact ⟨@Quiver.Path.nil _ G.toQuiver _⟩
  | @cons a b r' st ih =>
    obtain ⟨p1⟩ := ih
    exact ⟨@Quiver.Path.cons _ G.toQuiver _ _ _ p1
      ⟨⟨st.1, by rw [st.2.1]; exact (hiff a).mpr ⟨r'⟩⟩, Subtype.ext st.2.1, Subtype.ext st.2.2⟩⟩
private lemma hav_append {Γ : SerreGraph.{u, v}} {d₀ : Γ.E} {u₁ u₂ : List Γ.E}
    (h1 : ∀ i : Fin u₁.length, Γ.toGeomEdge u₁[i] ≠ Γ.toGeomEdge d₀)
    (h2 : ∀ i : Fin u₂.length, Γ.toGeomEdge u₂[i] ≠ Γ.toGeomEdge d₀) :
    ∀ i : Fin (u₁ ++ u₂).length, Γ.toGeomEdge (u₁ ++ u₂)[i] ≠ Γ.toGeomEdge d₀ := fun i ↦ by
  by_cases hlt : i.1 < u₁.length
  · simpa [List.getElem_append_left hlt] using h1 ⟨i.1, hlt⟩
  · have htot : i.1 < u₁.length + u₂.length := i.2.trans_eq List.length_append
    simpa [List.getElem_append_right (Nat.le_of_not_lt hlt)] using h2 ⟨i.1 - u₁.length, by omega⟩
private lemma hav_revWalk {Γ : SerreGraph.{u, v}} {d₀ : Γ.E} {w : List Γ.E}
    (hw : ∀ i : Fin w.length, Γ.toGeomEdge w[i] ≠ Γ.toGeomEdge d₀) :
    ∀ i : Fin (revWalk Γ w).length, Γ.toGeomEdge (revWalk Γ w)[i] ≠ Γ.toGeomEdge d₀ := fun i ↦ by
  have hi : i.1 < w.length := i.2.trans_eq (revWalk_length Γ w)
  rw [Fin.getElem_fin, revWalk_getElem, Γ.toGeomEdge_rev]; exact hw ⟨w.length - 1 - i.1, by omega⟩
private lemma natCard_corners_on_geomEdge_eq_two {S : SurfaceModel.{u, v, w}} (hS : S.IsClosed)
    (d₀ : S.graph.E) :
    Nat.card {c : S.Corner // S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d₀} = 2 := by
  classical
  let eqv : {c : S.Corner // S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d₀} ≃
      {c : S.Corner // S.outgoing c = S.graph.rev d₀} ⊕ {c : S.Corner // S.outgoing c = d₀} :=
    { toFun := fun ⟨c, hc⟩ ↦ if hd : S.outgoing c = d₀ then .inr ⟨c, hd⟩
        else .inl ⟨c, (S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hc.symm).resolve_left hd⟩
      invFun := Sum.elim
        (fun ⟨c, hc⟩ ↦ ⟨c, (congrArg S.graph.toGeomEdge hc).trans (S.graph.toGeomEdge_rev d₀)⟩)
        (fun ⟨c, hc⟩ ↦ ⟨c, congrArg S.graph.toGeomEdge hc⟩)
      left_inv := fun ⟨c, _⟩ ↦ by by_cases hd : S.outgoing c = d₀ <;> simp [hd]
      right_inv := fun s ↦ by
        rcases s with ⟨c, hc⟩ | ⟨c, hc⟩
        · simp [show S.outgoing c ≠ d₀ from fun h ↦ S.graph.rev_ne d₀ (hc.symm.trans h)]
        · simp [hc] }
  rw [Nat.card_congr eqv, Nat.card_sum, ← S.sideCount_def, ← S.sideCount_def]
  exact isClosed_iff_forall_sideCount_rev_add_sideCount_eq_two.mp hS d₀
private lemma toGeomEdge_outgoing_ne_of_ne_pair {S : SurfaceModel.{u, v, w}} (hS : S.IsClosed)
    {d₀ : S.graph.E} {c₁ c₂ : S.Corner} (hne : c₁ ≠ c₂)
    (hc₁ : S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge d₀)
    (hc₂ : S.graph.toGeomEdge (S.outgoing c₂) = S.graph.toGeomEdge d₀)
    {c : S.Corner} (h1 : c ≠ c₁) (h2 : c ≠ c₂) :
    S.graph.toGeomEdge (S.outgoing c) ≠ S.graph.toGeomEdge d₀ := fun hc ↦ by
  let T := {x : S.Corner // S.graph.toGeomEdge (S.outgoing x) = S.graph.toGeomEdge d₀}
  have _ : Finite T :=
    inferInstanceAs (Finite {x : S.Corner // S.graph.toGeomEdge (S.outgoing x) = _})
  rcases eq_or_eq_of_natCard_le_two (natCard_corners_on_geomEdge_eq_two hS d₀).le
    (a := (⟨c₁, hc₁⟩ : T)) (b := ⟨c₂, hc₂⟩) (c := ⟨c, hc⟩) (fun h ↦ hne (congrArg Subtype.val h))
    with h | h
  · exact h1 (congrArg Subtype.val h)
  · exact h2 (congrArg Subtype.val h)
private lemma exists_two_corners_on_geomEdge {S : SurfaceModel.{u, v, w}} (hS : S.IsClosed)
    (d₀ : S.graph.E) : ∃ c₁ c₂ : S.Corner, c₁ ≠ c₂ ∧
      S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge d₀ ∧
      S.graph.toGeomEdge (S.outgoing c₂) = S.graph.toGeomEdge d₀ := by
  classical
  let T := {x : S.Corner // S.graph.toGeomEdge (S.outgoing x) = S.graph.toGeomEdge d₀}
  cases nonempty_fintype S.Corner
  have hcard : Fintype.card T = 2 :=
    (Nat.card_eq_fintype_card (α := T)).symm.trans (natCard_corners_on_geomEdge_eq_two hS d₀)
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card T)
  exact ⟨a.1, b.1, fun h ↦ hab (Subtype.ext h), a.2, b.2⟩
private lemma unique_dart_of_loop_corner {S : SurfaceModel.{u, v, w}} (c : S.Corner)
    (hloopc : S.outgoing c = S.graph.rev (S.incoming c)) :
    ∀ e : S.graph.E, S.graph.src e = S.graph.src (S.outgoing c) → e = S.outgoing c := fun e he ↦ by
  let v := S.graph.src (S.outgoing c); let L := S.vertexLink v; let a : L.V := ⟨S.outgoing c, rfl⟩
  let c' : {x : S.Corner // S.cornerVertex x = v} := ⟨c, (S.src_outgoing c).symm⟩
  let pT : L.E := (c', true); let pF : L.E := (c', false)
  have hpT : L.src pT = a := Subtype.ext (S.vertexLink_src_true c')
  have hpF : L.src pF = a := Subtype.ext ((S.vertexLink_src_false c').trans hloopc.symm)
  have hdeg_le : S.linkDegree (S.outgoing c) ≤ 2 := by
    rcases S.linkDegree_eq_one_or_two (S.outgoing c) with h | h <;> omega
  have hall : ∀ d : L.E, L.src d = a → d = pT ∨ d = pF := fun d hd ↦ by
    let fib := {x : L.E // (L.src x).1 = S.outgoing c}
    have _ : Finite fib := inferInstanceAs (Finite {x : L.E // (L.src x).1 = S.outgoing c})
    have hcard : Nat.card fib ≤ 2 := by simpa only [fib, S.linkDegree_def] using hdeg_le
    rcases eq_or_eq_of_natCard_le_two hcard (a := (⟨pT, congrArg Subtype.val hpT⟩ : fib))
      (b := ⟨pF, congrArg Subtype.val hpF⟩) (c := ⟨d, congrArg Subtype.val hd⟩)
      (fun h ↦ Bool.noConfusion (congrArg Prod.snd (congrArg Subtype.val h))) with h | h
    · exact .inl (congrArg Subtype.val h)
    · exact .inr (congrArg Subtype.val h)
  obtain ⟨-, hconn, -⟩ := (S.hasSurfaceLink_iff v).mp (S.hasSurfaceLink v)
  obtain ⟨p⟩ := L.preconnected_iff.mp (L.connected_iff.mp hconn).2 a ⟨e, he⟩
  have hp_eq : ∀ {b : L.V}, L.Path a b → b = a := fun q ↦ by
    induction q with
    | nil => rfl
    | @cons _ _ _ step ih =>
      rcases hall step.1 (step.2.1.trans ih) with hs | hs <;>
        exact step.2.2.symm.trans (by rw [hs, S.vertexLink_tgt]; first | exact hpF | exact hpT)
  exact congrArg Subtype.val (hp_eq p)
private abbrev mkLinkTrue {S : SurfaceModel.{u, v, w}} {d : S.graph.E} (f : S.Face)
    (i : Fin (S.sides f)) (hd : S.side f i = d) : (S.vertexLink (S.graph.src d)).E :=
  (⟨⟨f, i⟩, by rw [← S.src_outgoing, S.outgoing_def, hd]⟩, true)
private lemma mkLinkTrue_src {S : SurfaceModel.{u, v, w}} {d : S.graph.E} (f : S.Face)
    (i : Fin (S.sides f)) (hd : S.side f i = d) :
    ((S.vertexLink (S.graph.src d)).src (mkLinkTrue f i hd)).1 = d :=
  (S.vertexLink_src_true _).trans ((S.outgoing_def ⟨f, i⟩).trans hd)
private lemma mkLinkTrue_tgt {S : SurfaceModel.{u, v, w}} {d : S.graph.E} (f : S.Face)
    (i : Fin (S.sides f)) (hd : S.side f i = d) :
    ((S.vertexLink (S.graph.src d)).tgt (mkLinkTrue f i hd)).1 =
      S.graph.rev (S.side f ((finRotate (S.sides f)).symm i)) :=
  (congrArg Subtype.val (S.vertexLink_tgt (mkLinkTrue f i hd))).trans
    ((S.vertexLink_src_false _).trans (congrArg S.graph.rev (S.incoming_def ⟨f, i⟩)))
private abbrev mkLinkFalse {S : SurfaceModel.{u, v, w}} {d : S.graph.E} (f : S.Face)
    (i : Fin (S.sides f)) (hd : S.side f ((finRotate (S.sides f)).symm i) = S.graph.rev d) :
    (S.vertexLink (S.graph.src d)).E :=
  (⟨⟨f, i⟩, by rw [← S.tgt_incoming, S.incoming_def, hd, S.graph.tgt_rev]⟩, false)
private lemma mkLinkFalse_src {S : SurfaceModel.{u, v, w}} {d : S.graph.E} (f : S.Face)
    (i : Fin (S.sides f)) (hd : S.side f ((finRotate (S.sides f)).symm i) = S.graph.rev d) :
    ((S.vertexLink (S.graph.src d)).src (mkLinkFalse f i hd)).1 = d :=
  (S.vertexLink_src_false _).trans
    ((congrArg S.graph.rev ((S.incoming_def ⟨f, i⟩).trans hd)).trans (S.graph.rev_rev d))
private lemma mkLinkFalse_tgt {S : SurfaceModel.{u, v, w}} {d : S.graph.E} (f : S.Face)
    (i : Fin (S.sides f)) (hd : S.side f ((finRotate (S.sides f)).symm i) = S.graph.rev d) :
    ((S.vertexLink (S.graph.src d)).tgt (mkLinkFalse f i hd)).1 = S.side f i :=
  (congrArg Subtype.val (S.vertexLink_tgt (mkLinkFalse f i hd))).trans
    ((S.vertexLink_src_true _).trans (S.outgoing_def ⟨f, i⟩))

section WalkLinkHelpers
variable {S : SurfaceModel.{u, v, w'}} {d₀ : S.graph.E} {P : S.graph.V → Prop}
  (hP : ∀ e : S.graph.E, S.graph.toGeomEdge e ≠ S.graph.toGeomEdge d₀ → P (S.graph.src e))
  {F : Type w} (walk : F → List S.graph.E) (hw : ∀ f, IsClosedWalk S.graph (walk f))
  (hav : ∀ f (i : Fin (walk f).length), S.graph.toGeomEdge (walk f)[i] ≠ S.graph.toGeomEdge d₀)

private lemma link_untouched_face {f : S.Face} {g : F} (hfg : walk g = faceFull S f)
    (i : Fin (S.sides f)) (h1 : S.graph.toGeomEdge (S.outgoing ⟨f, i⟩) ≠ S.graph.toGeomEdge d₀)
    (h2 : S.graph.toGeomEdge (S.incoming ⟨f, i⟩) ≠ S.graph.toGeomEdge d₀)
    (hv : P (S.cornerVertex ⟨f, i⟩)) :
    Nonempty
      (((ofWalksOn S.graph d₀ P hP F walk hw hav).vertexLink ⟨S.cornerVertex ⟨f, i⟩, hv⟩).Path
        ⟨⟨S.outgoing ⟨f, i⟩, h1⟩, Subtype.ext (S.src_outgoing ⟨f, i⟩)⟩
        ⟨⟨S.graph.rev (S.incoming ⟨f, i⟩), by rwa [S.graph.toGeomEdge_rev]⟩,
          Subtype.ext ((S.graph.src_rev _).trans (S.tgt_incoming ⟨f, i⟩))⟩) := by
  by_cases hi0 : i.1 = 0
  · exact ofWalksOn_link_wrap hP walk hw hav g
      (by simp [S.outgoing_def, hfg, show i = ⟨0, S.sides_pos f⟩ from Fin.ext hi0])
      (by simp [S.incoming_def, show (finRotate (S.sides f)).symm i =
            ⟨S.sides f - 1, by have := S.sides_pos f; omega⟩ from
            (congrArg (finRotate (S.sides f)).symm (Fin.ext hi0)).trans
              (finRotate_symm_zero (S.sides_pos f)), hfg])
  · have hj : (i.1 - 1) + 1 < (walk g).length := by rw [hfg, faceFull_length]; omega
    exact ofWalksOn_link_consec hP walk hw hav hj
      (by
        change S.outgoing ⟨f, i⟩ = (walk g)[(i.1 - 1) + 1]; rw [S.outgoing_def]
        simpa [hfg] using congrArg (S.side f) (Fin.ext (by dsimp only; omega)))
      (by
        change S.graph.rev (S.incoming ⟨f, i⟩) = S.graph.rev (walk g)[i.1 - 1]
        simp [S.incoming_def, finRotate_symm_of_ne_zero i hi0, hfg])

private lemma link_seg_interior {f : S.Face} {g : F} {a len off : ℕ} (hlen : a + len ≤ S.sides f)
    (hoff : off + len ≤ (walk g).length)
    (hsub : ∀ (j : ℕ) (hj : j < len),
      (walk g)[off + j]'(by omega) = (faceSeg S f a len hlen)[j]'(by simp [hj]))
    {i : Fin (S.sides f)} (hlo : a + 1 ≤ i.1) (hhi : i.1 < a + len)
    (h1 : S.graph.toGeomEdge (S.outgoing ⟨f, i⟩) ≠ S.graph.toGeomEdge d₀)
    (h2 : S.graph.toGeomEdge (S.incoming ⟨f, i⟩) ≠ S.graph.toGeomEdge d₀)
    (hv : P (S.cornerVertex ⟨f, i⟩)) :
    Nonempty
      (((ofWalksOn S.graph d₀ P hP F walk hw hav).vertexLink ⟨S.cornerVertex ⟨f, i⟩, hv⟩).Path
        ⟨⟨S.outgoing ⟨f, i⟩, h1⟩, Subtype.ext (S.src_outgoing ⟨f, i⟩)⟩
        ⟨⟨S.graph.rev (S.incoming ⟨f, i⟩), by rwa [S.graph.toGeomEdge_rev]⟩,
          Subtype.ext ((S.graph.src_rev _).trans (S.tgt_incoming ⟨f, i⟩))⟩) := by
  let q := i.1 - a - 1; have hq : q + 1 < len := by omega
  have hj : (off + q) + 1 < (walk g).length := by omega
  exact ofWalksOn_link_consec hP walk hw hav (f := g) hj
    (by
      change S.outgoing ⟨f, i⟩ = (walk g)[(off + q) + 1]
      have heq : (walk g)[(off + q) + 1] = (faceSeg S f a len hlen)[q + 1]'(by simp [hq]) := by
        simpa only [Nat.add_assoc] using hsub (q + 1) hq
      rw [heq, faceSeg_getElem, S.outgoing_def]
      exact congrArg (S.side f) (Fin.ext (by dsimp [q]; omega)))
    (by
      change S.graph.rev (S.incoming ⟨f, i⟩) = S.graph.rev (walk g)[off + q]
      rw [hsub q (by omega), faceSeg_getElem, S.incoming_def,
        finRotate_symm_of_ne_zero i (by omega)]
      exact congrArg (fun idx ↦ S.graph.rev (S.side f idx)) (Fin.ext (by dsimp [q]; omega)))

private abbrev BridgeAt (d : S.graph.E) (hdP : P (S.graph.src d)) : Prop :=
  ∃ (e₁ e₂ : (S.vertexLink (S.graph.src d)).E),
    e₁ ≠ e₂ ∧ ((S.vertexLink (S.graph.src d)).src e₁).1 = d ∧
    ((S.vertexLink (S.graph.src d)).src e₂).1 = d ∧
    ∃ (ht₁ : S.graph.toGeomEdge ((S.vertexLink (S.graph.src d)).tgt e₁).1 ≠ S.graph.toGeomEdge d₀)
      (ht₂ : S.graph.toGeomEdge ((S.vertexLink (S.graph.src d)).tgt e₂).1 ≠ S.graph.toGeomEdge d₀),
      Nonempty (((ofWalksOn S.graph d₀ P hP F walk hw hav).vertexLink ⟨S.graph.src d, hdP⟩).Path
        ⟨⟨_, ht₁⟩, Subtype.ext ((S.vertexLink (S.graph.src d)).tgt e₁).2⟩
        ⟨⟨_, ht₂⟩, Subtype.ext ((S.vertexLink (S.graph.src d)).tgt e₂).2⟩)

private lemma mkBridgeTF {d : S.graph.E} (hdP : P (S.graph.src d))
    {f₁ f₂ : S.Face} {i₁ i₁' : Fin (S.sides f₁)} {i₂ : Fin (S.sides f₂)}
    (hprev₁ : (finRotate (S.sides f₁)).symm i₁ = i₁') (hd₁ : S.side f₁ i₁ = d)
    (hd₂ : S.side f₂ ((finRotate (S.sides f₂)).symm i₂) = S.graph.rev d)
    (hav₁ : S.graph.toGeomEdge (S.outgoing ⟨f₁, i₁'⟩) ≠ S.graph.toGeomEdge d₀)
    (hav₂ : S.graph.toGeomEdge (S.outgoing ⟨f₂, i₂⟩) ≠ S.graph.toGeomEdge d₀)
    (hpath : ∀ (ht₁ : S.graph.toGeomEdge ((S.vertexLink (S.graph.src d)).tgt
                  (mkLinkTrue f₁ i₁ hd₁)).1 ≠ S.graph.toGeomEdge d₀)
      (ht₂ : S.graph.toGeomEdge ((S.vertexLink (S.graph.src d)).tgt
                  (mkLinkFalse f₂ i₂ hd₂)).1 ≠ S.graph.toGeomEdge d₀),
      Nonempty (((ofWalksOn S.graph d₀ P hP F walk hw hav).vertexLink ⟨S.graph.src d, hdP⟩).Path
        ⟨⟨_, ht₂⟩, Subtype.ext ((S.vertexLink (S.graph.src d)).tgt (mkLinkFalse f₂ i₂ hd₂)).2⟩
        ⟨⟨_, ht₁⟩, Subtype.ext ((S.vertexLink (S.graph.src d)).tgt (mkLinkTrue f₁ i₁ hd₁)).2⟩)) :
    BridgeAt hP walk hw hav d hdP := by
  let e₁ := mkLinkTrue f₁ i₁ hd₁; let e₂ := mkLinkFalse f₂ i₂ hd₂
  have ht₁ : S.graph.toGeomEdge ((S.vertexLink (S.graph.src d)).tgt e₁).1 ≠
      S.graph.toGeomEdge d₀ := by
    rw [mkLinkTrue_tgt, hprev₁, S.graph.toGeomEdge_rev, ← S.outgoing_def ⟨f₁, i₁'⟩]; exact hav₁
  have ht₂ : S.graph.toGeomEdge ((S.vertexLink (S.graph.src d)).tgt e₂).1 ≠
      S.graph.toGeomEdge d₀ := by rw [mkLinkFalse_tgt, ← S.outgoing_def ⟨f₂, i₂⟩]; exact hav₂
  obtain ⟨p⟩ := hpath ht₁ ht₂
  exact ⟨e₁, e₂, fun h ↦ Bool.noConfusion (congrArg Prod.snd h),
    mkLinkTrue_src _ _ _, mkLinkFalse_src _ _ _, ht₁, ht₂, ⟨p.reverse⟩⟩

private lemma sideCount_deg_of_sum_eq [DecidableEq S.graph.E] [Fintype F] (hS : S.IsClosed)
    (hcount : ∀ d : S.graph.E, S.graph.toGeomEdge d ≠ S.graph.toGeomEdge d₀ →
      (∑ g : F, (walk g).count d) = S.sideCount d) :
    ∀ e : (S.graph.deleteEdgeOn d₀ P hP).E,
      (ofWalksOn S.graph d₀ P hP F walk hw hav).sideCount ((S.graph.deleteEdgeOn d₀ P hP).rev e) +
        (ofWalksOn S.graph d₀ P hP F walk hw hav).sideCount e = 2 := fun e ↦ by
  rw [ofWalksOn_sideCount, ofWalksOn_sideCount,
    hcount _ ((S.graph.deleteEdgeOn d₀ P hP).rev e).2, hcount _ e.2]
  exact isClosed_iff_forall_sideCount_rev_add_sideCount_eq_two.mp hS e.1

end WalkLinkHelpers

private lemma sum_subtype_ne_add {α : Type*} [Fintype α] [DecidableEq α] (a : α) (φ : α → ℕ) :
    (∑ x : {x : α // x ≠ a}, φ x.1) + φ a = ∑ x : α, φ x := by
  let eqv : {x : α // x ≠ a} ⊕ Unit ≃ α :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ a)
      invFun := fun x ↦ if h : x = a then .inr () else .inl ⟨x, h⟩
      left_inv := fun s ↦ by rcases s with ⟨_, hx⟩ | ⟨⟩; exacts [by simp [hx], by simp]
      right_inv := fun x ↦ by by_cases h : x = a <;> simp [h] }
  rw [← Equiv.sum_comp eqv φ, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]; rfl

private lemma natCard_subtype_ne_add_one {α : Type w} [Finite α] (a : α) :
    Nat.card {x : α // x ≠ a} + 1 = Nat.card α := by
  classical
  let eqv : {x : α // x ≠ a} ⊕ PUnit.{1} ≃ α :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ a)
      invFun := fun x ↦ if h : x = a then .inr PUnit.unit else .inl ⟨x, h⟩
      left_inv := fun s ↦ by rcases s with ⟨_, hx⟩ | ⟨⟩; exacts [by simp [hx], by simp]
      right_inv := fun x ↦ by by_cases h : x = a <;> simp [h] }
  rw [← Nat.card_congr eqv, Nat.card_sum, Nat.card_unique (α := PUnit.{1})]

private lemma mkClosedDeleteEdgeModel {S : SurfaceModel.{u, v, w'}} {d₀ : S.graph.E}
    {F : Type w} [Finite F]
    {hP : ∀ e : S.graph.E, S.graph.toGeomEdge e ≠ S.graph.toGeomEdge d₀ → True}
    {walk : F → List S.graph.E} {hw : ∀ f, IsClosedWalk S.graph (walk f)}
    {hav : ∀ f (i : Fin (walk f).length), S.graph.toGeomEdge (walk f)[i] ≠ S.graph.toGeomEdge d₀}
    (hlink : ∀ x, (ofWalksOn S.graph d₀ (fun _ ↦ True) hP F walk hw hav).HasSurfaceLink x)
    (hcl : ∀ e, (ofWalksOn S.graph d₀ (fun _ ↦ True) hP F walk hw hav).linkDegree e = 2)
    (hconn : (S.graph.deleteEdge d₀).Connected) :
    ∃ S' : SurfaceModel.{u, v, w}, S'.graph = S.graph.deleteEdge d₀ ∧ S'.IsClosed ∧
      S'.eulerChar = S.eulerChar + 1 + (Nat.card F : ℤ) - (Nat.card S.Face : ℤ) := by
  let φ := deleteEdgeOnTrueIso S.graph d₀
  let M₀ : SurfaceModel.{u, v, w} :=
    { toPolygonalComplex := ofWalksOn S.graph d₀ (fun _ ↦ True) hP F walk hw hav
      finite_face := inferInstanceAs (Finite F)
      connected := φ.connected_iff.mpr hconn, hasSurfaceLink := hlink }
  refine ⟨M₀.transportGraph (S.graph.deleteEdge d₀) φ, rfl,
    (transportGraph_isClosed_iff M₀ _ φ).mpr (isClosed_iff_forall_linkDegree_eq_two.mpr hcl), ?_⟩
  rw [transportGraph_eulerChar, PolygonalComplex.eulerChar_def, S.eulerChar_def]
  change (Nat.card {x : S.graph.V // True} : ℤ) -
      Nat.card (S.graph.deleteEdgeOn d₀ (fun _ ↦ True) hP).GeomEdge + Nat.card F = _
  have hV : Nat.card {x : S.graph.V // True} = Nat.card S.graph.V := Nat.card_congr φ.equivV.symm
  have hE := S.graph.natCard_geomEdge_deleteEdgeOn d₀ (fun _ ↦ True) hP
  omega

private def deleteEdgeInducedTrueIso (Γ : SerreGraph.{u, v}) (d₀ : Γ.E)
    (R : (Γ.deleteEdge d₀).V → Prop)
    (hR : ∀ e : (Γ.deleteEdge d₀).E, R ((Γ.deleteEdge d₀).src e) → R ((Γ.deleteEdge d₀).tgt e)) :
    ((Γ.deleteEdge d₀).inducedSubgraph R hR).Iso
      ((Γ.deleteEdgeOn d₀ (fun _ ↦ True) (fun _ _ ↦ trivial)).inducedSubgraph
        (fun z ↦ R z.1) (fun e ↦ hR e)) where
  equivV := ⟨fun x ↦ ⟨⟨x.1, trivial⟩, x.2⟩, fun x ↦ ⟨x.1.1, x.2⟩,
    fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩
  equivE := Equiv.refl _; map_src _ := rfl; map_rev _ := rfl

end SurgeryHelpers

/-! ### Four surgical cases and single-edge deletion trichotomy -/

section FourSurgicalCases

private lemma surgery_distinct_faces {S : SurfaceModel.{u, v, w}} (hS : S.IsClosed)
    (hloop : ∀ e : S.graph.E, S.graph.src e ≠ S.graph.tgt e) {d₀ : S.graph.E}
    {f₁ f₂ : S.Face} (hff : f₁ ≠ f₂) (hs1 : S.side f₁ ⟨0, S.sides_pos f₁⟩ = d₀)
    (hs2 : S.side f₂ ⟨0, S.sides_pos f₂⟩ = S.graph.rev d₀) :
    ∃ S' : SurfaceModel.{u, v, w},
      S'.graph = S.graph.deleteEdge d₀ ∧ S'.IsClosed ∧ S'.eulerChar = S.eulerChar := by
  classical
  cases nonempty_fintype S.Face
  have hn1 := two_le_sides hloop f₁; have hn2 := two_le_sides hloop f₂
  have hc_av : ∀ c : S.Corner, c ≠ ⟨f₁, ⟨0, S.sides_pos f₁⟩⟩ → c ≠ ⟨f₂, ⟨0, S.sides_pos f₂⟩⟩ →
      S.graph.toGeomEdge (S.outgoing c) ≠ S.graph.toGeomEdge d₀ :=
    fun c h1 h2 ↦ toGeomEdge_outgoing_ne_of_ne_pair hS (corner_ne_face hff)
      (by rw [S.outgoing_def, hs1]) (by rw [S.outgoing_def, hs2, S.graph.toGeomEdge_rev]) h1 h2
  let w₁ := faceSeg S f₁ 1 (S.sides f₁ - 1) (by omega)
  let w₂ := faceSeg S f₂ 1 (S.sides f₂ - 1) (by omega)
  have hw1_av := faceSeg_av (f := f₁) (a := 1) (len := S.sides f₁ - 1) (by omega) fun _ _ ↦
    hc_av _ (corner_ne_val (by dsimp; omega)) (corner_ne_face hff)
  have hw2_av := faceSeg_av (f := f₂) (a := 1) (len := S.sides f₂ - 1) (by omega) fun _ _ ↦
    hc_av _ (corner_ne_face hff.symm) (corner_ne_val (by dsimp; omega))
  have hw1_src : S.graph.src (w₁[0]'(by simp [w₁]; omega)) = S.graph.tgt d₀ :=
    (faceSeg_src _ Nat.one_pos (by omega)).trans (congrArg S.graph.tgt hs1)
  have hw1_tgt : S.graph.tgt (w₁[w₁.length - 1]'(by simp [w₁]; omega)) = S.graph.src d₀ :=
    (faceSeg_tgt_end _ (by omega) (by omega)).trans (congrArg S.graph.src hs1)
  have hw2_src : S.graph.src (w₂[0]'(by simp [w₂]; omega)) = S.graph.src d₀ :=
    (faceSeg_src _ Nat.one_pos (by omega)).trans ((congrArg _ hs2).trans (S.graph.tgt_rev d₀))
  have hw2_tgt : S.graph.tgt (w₂[w₂.length - 1]'(by simp [w₂]; omega)) = S.graph.tgt d₀ :=
    (faceSeg_tgt_end _ (by omega) (by omega)).trans ((congrArg _ hs2).trans (S.graph.src_rev d₀))
  let F' := {f : S.Face // f ≠ f₂}; let g₁ : F' := ⟨f₁, hff⟩
  let walk : F' → List S.graph.E := fun g ↦ if g.1 = f₁ then w₁ ++ w₂ else faceFull S g.1
  have hw : ∀ g : F', IsClosedWalk S.graph (walk g) := fun g ↦ by
    by_cases hg : g.1 = f₁
    · simp only [walk, hg, ↓reduceIte]
      exact isClosedWalk_append_of_endpoints (by simp [w₁]; omega) (by simp [w₂]; omega)
        (isWalk_faceSeg _ _ _ _ _) (isWalk_faceSeg _ _ _ _ _)
        (hw1_tgt.trans hw2_src.symm) (hw2_tgt.trans hw1_src.symm)
    · simp only [walk, hg, ↓reduceIte]; exact isClosedWalk_faceFull S g.1
  have hav : ∀ g (i : Fin (walk g).length),
      S.graph.toGeomEdge (walk g)[i] ≠ S.graph.toGeomEdge d₀ := fun g i ↦ by
    by_cases hg : g.1 = f₁
    · have heq : walk g = w₁ ++ w₂ := by simp [walk, hg]
      simpa only [Fin.getElem_fin, heq] using
        hav_append hw1_av hw2_av ⟨i.1, i.2.trans_eq (congrArg List.length heq)⟩
    · have heq : walk g = faceFull S g.1 := by simp [walk, hg]
      have hi : i.1 < S.sides g.1 :=
        i.2.trans_eq ((congrArg List.length heq).trans (faceFull_length _ _))
      simpa [heq, S.outgoing_def] using
        hc_av ⟨g.1, ⟨i.1, hi⟩⟩ (corner_ne_face hg) (corner_ne_face g.2)
  let hP : ∀ e : S.graph.E, S.graph.toGeomEdge e ≠ S.graph.toGeomEdge d₀ → True := fun _ _ ↦ trivial
  have hdeg := sideCount_deg_of_sum_eq (P := fun _ ↦ True) hP walk hw hav hS fun d hd ↦ by
    have hd1 : d ≠ S.side f₁ ⟨0, S.sides_pos f₁⟩ := fun h ↦ hd (h ▸ hs1 ▸ rfl)
    have hd2 : d ≠ S.side f₂ ⟨0, S.sides_pos f₂⟩ := fun h ↦ hd (h ▸ hs2 ▸ S.graph.toGeomEdge_rev d₀)
    have hf1 : (faceFull S f₁).count d = w₁.count d := by
      rw [faceFull_eq_cons_seg S f₁, List.count_append]; simp [hd1.symm, w₁]
    have hf2 : (faceFull S f₂).count d = w₂.count d := by
      rw [faceFull_eq_cons_seg S f₂, List.count_append]; simp [hd2.symm, w₂]
    have hrest : (∑ x : {x : F' // x ≠ g₁}, (walk x.1).count d) =
        ∑ x : {x : F' // x ≠ g₁}, (faceFull S x.1.1).count d :=
      Finset.sum_congr rfl fun x _ ↦ by
        simp [walk, show x.1.1 ≠ f₁ from fun h ↦ x.2 (Subtype.ext h)]
    rw [sideCount_eq_sum_faceFull, ← sum_subtype_ne_add f₂ (fun f ↦ (faceFull S f).count d),
      ← sum_subtype_ne_add g₁ (fun g : F' ↦ (faceFull S g.1).count d),
      ← sum_subtype_ne_add g₁ (fun g : F' ↦ (walk g).count d), hrest]
    simp [walk, g₁, List.count_append, hf1, hf2, add_assoc]
  obtain ⟨hlink, hcl⟩ := surfaceLink_ofWalksOn hS hloop d₀ (fun _ ↦ True) hP walk hw hav hdeg
    (by
      rintro ⟨f, i⟩ h1 h2 hv
      by_cases hf1 : f = f₁
      · subst hf1
        have hi0 := ne_of_outgoing_av h1 (congrArg S.graph.toGeomEdge hs1)
        have hi1 := ne_succ_of_incoming_av hi0 h2 (congrArg S.graph.toGeomEdge hs1)
        simp only at hi0 hi1
        exact link_seg_interior hP walk hw hav (g := g₁) (a := 1) (len := S.sides f - 1) (off := 0)
          (by omega) (by simp [walk, g₁, w₁])
          (fun j hj ↦ by
            simp only [walk, g₁, ↓reduceIte, Nat.zero_add]
            exact List.getElem_append_left (by simp [w₁]; omega))
          (by omega) (by omega) h1 h2 hv
      · by_cases hf2 : f = f₂
        · subst hf2
          have hrev : S.graph.toGeomEdge (S.side f ⟨0, S.sides_pos f⟩) = S.graph.toGeomEdge d₀ := by
            rw [hs2, S.graph.toGeomEdge_rev]
          have hi0 := ne_of_outgoing_av h1 hrev; have hi1 := ne_succ_of_incoming_av hi0 h2 hrev
          simp only at hi0 hi1
          exact link_seg_interior hP walk hw hav (g := g₁) (a := 1) (len := S.sides f - 1)
            (off := w₁.length) (by omega) (by simp [walk, g₁, w₂])
            (fun j hj ↦ by
              simp only [walk, g₁, ↓reduceIte]
              rw [List.getElem_append_right (by omega)]; simp [w₂])
            (by omega) (by omega) h1 h2 hv
        · exact link_untouched_face hP walk hw hav (g := ⟨f, hf2⟩) (by simp [walk, hf1]) i h1 h2 hv)
    (by
      intro d hd hdP
      rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hd.symm with hd_eq | hd_eq <;> cases hd_eq
      · have hp1 : (finRotate (S.sides f₂)).symm ⟨1, by omega⟩ = ⟨0, S.sides_pos f₂⟩ :=
          finRotate_symm_of_ne_zero _ Nat.one_ne_zero
        refine mkBridgeTF hP walk hw hav hdP (finRotate_symm_zero (S.sides_pos f₁)) hs1
          (i₂ := ⟨1, by omega⟩) (by rw [hp1]; exact hs2)
          (hc_av _ (corner_ne_val (by dsimp; omega)) (corner_ne_face hff))
          (hc_av _ (corner_ne_face hff.symm) (corner_ne_val (by dsimp; omega)))
          fun ht₁ ht₂ ↦ ofWalksOn_link_consec hP walk hw hav (f := g₁)
            (j := w₁.length - 1) (by simp [walk, g₁, w₁, w₂]; omega)
            (by
              rw [mkLinkFalse_tgt]; simp only [walk, g₁, ↓reduceIte]
              rw [List.getElem_append_right (by simp [w₁]; omega)]
              simpa [w₂] using congrArg (S.side f₂) (Fin.ext (by simp [w₁]; omega)))
            (by
              rw [mkLinkTrue_tgt, finRotate_symm_zero (S.sides_pos f₁)]
              simp only [walk, g₁, ↓reduceIte]; rw [List.getElem_append_left (by simp [w₁]; omega)]
              simpa [w₁] using
                congrArg (fun k ↦ S.graph.rev (S.side f₁ k)) (Fin.ext (by simp; omega)))
      · have hp1 : (finRotate (S.sides f₁)).symm ⟨1, by omega⟩ = ⟨0, S.sides_pos f₁⟩ :=
          finRotate_symm_of_ne_zero _ Nat.one_ne_zero
        refine mkBridgeTF hP walk hw hav hdP (finRotate_symm_zero (S.sides_pos f₂)) hs2
          (i₂ := ⟨1, by omega⟩) (by rw [hp1, hs1]; exact (S.graph.rev_rev d₀).symm)
          (hc_av _ (corner_ne_face hff.symm) (corner_ne_val (by dsimp; omega)))
          (hc_av _ (corner_ne_val (by dsimp; omega)) (corner_ne_face hff))
          fun ht₁ ht₂ ↦ ofWalksOn_link_wrap hP walk hw hav g₁
            (by
              rw [mkLinkFalse_tgt]; simp only [walk, g₁, ↓reduceIte]
              rw [List.getElem_append_left (by simp [w₁]; omega)]; simp [w₁])
            (by
              rw [mkLinkTrue_tgt, finRotate_symm_zero (S.sides_pos f₂)]
              simp only [walk, g₁, ↓reduceIte]
              rw [List.getElem_append_right (by simp [w₁, w₂]; omega)]
              simpa [w₂] using
                congrArg (fun k ↦ S.graph.rev (S.side f₂ k)) (Fin.ext (by simp [w₁]; omega))))
  obtain ⟨S', hg, hcl', hχ⟩ := mkClosedDeleteEdgeModel hlink hcl
    (connected_deleteEdge_of_walk S.connected (List.ne_nil_of_length_pos (by simp; omega))
      (isWalk_faceSeg _ _ _ _ _) hw1_av hw1_src hw1_tgt)
  have hF : Nat.card F' + 1 = Nat.card S.Face := natCard_subtype_ne_add_one f₂
  exact ⟨S', hg, hcl', by omega⟩

private lemma surgery_leaf_at_one {S : SurfaceModel.{u, v, w}} (hS : S.IsClosed)
    (hloop : ∀ e : S.graph.E, S.graph.src e ≠ S.graph.tgt e)
    (hm : 2 ≤ Nat.card S.graph.GeomEdge) {d₀ : S.graph.E} {f₀ : S.Face}
    (hs0 : S.side f₀ ⟨0, S.sides_pos f₀⟩ = d₀)
    (hs1 : S.side f₀ ⟨1, by have := two_le_sides hloop f₀; omega⟩ = S.graph.rev d₀) :
    ∃ (hP : ∀ e : S.graph.E,
        S.graph.toGeomEdge e ≠ S.graph.toGeomEdge d₀ → S.graph.src e ≠ S.graph.tgt d₀)
      (S' : SurfaceModel.{u, v, w}),
      S'.graph = S.graph.deleteEdgeOn d₀ (fun x ↦ x ≠ S.graph.tgt d₀) hP ∧
        S'.IsClosed ∧ S'.eulerChar = S.eulerChar := by
  classical
  cases nonempty_fintype S.Face
  have hn2 : 2 ≤ S.sides f₀ := two_le_sides hloop f₀
  let idx0 : Fin (S.sides f₀) := ⟨0, S.sides_pos f₀⟩; let idx1 : Fin (S.sides f₀) := ⟨1, by omega⟩
  have hp1 : (finRotate (S.sides f₀)).symm idx1 = idx0 :=
    finRotate_symm_of_ne_zero _ Nat.one_ne_zero
  have huniq_v : ∀ e : S.graph.E, S.graph.src e = S.graph.tgt d₀ → e = S.graph.rev d₀ := fun e he ↦
    by
      have h := unique_dart_of_loop_corner (S := S) ⟨f₀, idx1⟩
        (by rw [S.outgoing_def, S.incoming_def, hp1, hs1, hs0]) e
        (by rwa [S.outgoing_def, hs1, S.graph.src_rev])
      rwa [S.outgoing_def, hs1] at h
  have hn3 : 3 ≤ S.sides f₀ := by
    by_contra hlt
    have hp0 : (finRotate (S.sides f₀)).symm idx0 = idx1 :=
      (finRotate_symm_zero (S.sides_pos f₀)).trans (Fin.ext (by dsimp [idx1]; omega))
    have huniq_u : ∀ e : S.graph.E, S.graph.src e = S.graph.src d₀ → e = d₀ := fun e he ↦ by
      have h := unique_dart_of_loop_corner (S := S) ⟨f₀, idx0⟩
        (by rw [S.outgoing_def, S.incoming_def, hp0, hs0, hs1, S.graph.rev_rev]) e
        (by rwa [S.outgoing_def, hs0])
      rwa [S.outgoing_def, hs0] at h
    have hv_two : ∀ x : S.graph.V, x = S.graph.src d₀ ∨ x = S.graph.tgt d₀ := fun x ↦ by
      obtain ⟨p⟩ := S.graph.preconnected_iff.mp (S.graph.connected_iff.mp S.connected).2
        (S.graph.src d₀) x
      induction p with
      | nil => exact .inl rfl
      | @cons _ _ _ st ih =>
        rcases ih with rfl | rfl
        · exact .inr (st.2.2.symm.trans (congrArg S.graph.tgt (huniq_u st.1 st.2.1)))
        · exact .inl (st.2.2.symm.trans
            ((congrArg S.graph.tgt (huniq_v st.1 st.2.1)).trans (S.graph.tgt_rev d₀)))
    have hal : ∀ e : S.graph.E, S.graph.toGeomEdge e = S.graph.toGeomEdge d₀ := fun e ↦ by
      rcases hv_two (S.graph.src e) with h | h
      · rw [huniq_u e h]
      · rw [huniq_v e h, S.graph.toGeomEdge_rev]
    have hsub : Subsingleton S.graph.GeomEdge := ⟨fun g₁ g₂ ↦ by
      obtain ⟨e₁, rfl⟩ := S.graph.toGeomEdge_surjective g₁
      obtain ⟨e₂, rfl⟩ := S.graph.toGeomEdge_surjective g₂
      exact (hal e₁).trans (hal e₂).symm⟩
    cases nonempty_fintype S.graph.GeomEdge
    have : Nat.card S.graph.GeomEdge ≤ 1 := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  have hP : ∀ e : S.graph.E,
      S.graph.toGeomEdge e ≠ S.graph.toGeomEdge d₀ → S.graph.src e ≠ S.graph.tgt d₀ :=
    fun e he hs ↦ he (by rw [huniq_v e hs, S.graph.toGeomEdge_rev])
  refine ⟨hP, ?_⟩
  have hc_av : ∀ c : S.Corner, c ≠ ⟨f₀, idx0⟩ → c ≠ ⟨f₀, idx1⟩ →
      S.graph.toGeomEdge (S.outgoing c) ≠ S.graph.toGeomEdge d₀ := fun c h1 h2 ↦
    toGeomEdge_outgoing_ne_of_ne_pair hS (corner_ne_val (by dsimp [idx0, idx1]; omega))
      (by rw [S.outgoing_def, hs0]) (by rw [S.outgoing_def, hs1, S.graph.toGeomEdge_rev]) h1 h2
  let w₂ := faceSeg S f₀ 2 (S.sides f₀ - 2) (by omega)
  have hw2_av := faceSeg_av (f := f₀) (a := 2) (len := S.sides f₀ - 2) (by omega) fun _ _ ↦
    hc_av _ (corner_ne_val (by dsimp [idx0]; omega)) (corner_ne_val (by dsimp [idx1]; omega))
  have hw2_src : S.graph.src (w₂[0]'(by simp [w₂]; omega)) = S.graph.src d₀ :=
    (faceSeg_src _ (by decide) (by omega)).trans ((congrArg _ hs1).trans (S.graph.tgt_rev d₀))
  have hw2_tgt : S.graph.tgt (w₂[w₂.length - 1]'(by simp [w₂]; omega)) = S.graph.src d₀ :=
    (faceSeg_tgt_end _ (by omega) (by omega)).trans (congrArg S.graph.src hs0)
  let walk : S.Face → List S.graph.E := fun f ↦ if f = f₀ then w₂ else faceFull S f
  have hw : ∀ f : S.Face, IsClosedWalk S.graph (walk f) := fun f ↦ by
    by_cases hf : f = f₀
    · simp only [walk, hf, ↓reduceIte]
      exact (isClosedWalk_iff S.graph (List.ne_nil_of_length_pos (by simp [w₂]; omega))).mpr
        ⟨isWalk_faceSeg _ _ _ _ _, hw2_tgt.trans hw2_src.symm⟩
    · simp only [walk, hf, ↓reduceIte]; exact isClosedWalk_faceFull S f
  have hav : ∀ f (i : Fin (walk f).length),
      S.graph.toGeomEdge (walk f)[i] ≠ S.graph.toGeomEdge d₀ := fun f i ↦ by
    by_cases hf : f = f₀
    · have heq : walk f = w₂ := by simp [walk, hf]
      simpa only [Fin.getElem_fin, heq] using
        hw2_av ⟨i.1, i.2.trans_eq (congrArg List.length heq)⟩
    · have heq : walk f = faceFull S f := by simp [walk, hf]
      have hi : i.1 < S.sides f :=
        i.2.trans_eq ((congrArg List.length heq).trans (faceFull_length _ _))
      simpa [heq, S.outgoing_def] using
        hc_av ⟨f, ⟨i.1, hi⟩⟩ (corner_ne_face hf) (corner_ne_face hf)
  let C := ofWalksOn S.graph d₀ (fun x ↦ x ≠ S.graph.tgt d₀) hP S.Face walk hw hav
  have hdeg := sideCount_deg_of_sum_eq (P := fun x ↦ x ≠ S.graph.tgt d₀) hP walk hw hav hS
    fun d hd ↦ by
    rw [sideCount_eq_sum_faceFull]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : f = f₀
    · subst hf; simp only [walk, ↓reduceIte]
      have hd0 : d ≠ S.side f idx0 := fun h ↦ hd (h ▸ hs0 ▸ rfl)
      have hd1 : d ≠ S.side f idx1 := fun h ↦ hd (h ▸ hs1 ▸ S.graph.toGeomEdge_rev d₀)
      have hemp : faceSeg S f 1 0 (by omega) = [] := by simp [faceSeg]
      have htail : faceSeg S f 2 (S.sides f - 1 - 1) (by omega) = w₂ :=
        List.ext_getElem (by simp [w₂]; omega) fun _ _ _ ↦ by simp [w₂]
      rw [faceFull_eq_split_two S f (k := 1) (by omega) (by omega), hemp, htail]
      simp [idx0, idx1, hd0.symm, hd1.symm]
    · simp [walk, hf]
  obtain ⟨hlink, hcl⟩ := surfaceLink_ofWalksOn hS hloop d₀ _ hP walk hw hav hdeg
    (by
      rintro ⟨f, i⟩ h1 h2 hv
      by_cases hf : f = f₀
      · subst hf
        have hrev : S.graph.toGeomEdge (S.side f idx1) = S.graph.toGeomEdge d₀ := by
          rw [hs1, S.graph.toGeomEdge_rev]
        have hi0 := ne_of_outgoing_av h1 (congrArg S.graph.toGeomEdge hs0)
        have hi1 := ne_of_outgoing_av h1 hrev; have hi2 := ne_succ_of_incoming_av hi0 h2 hrev
        simp only [idx1] at hi0 hi1 hi2
        exact link_seg_interior hP walk hw hav (g := f) (a := 2) (len := S.sides f - 2) (off := 0)
          (by omega) (by simp [walk, w₂]) (fun j hj ↦ by simp [walk, w₂])
          (by omega) (by omega) h1 h2 hv
      · exact link_untouched_face hP walk hw hav (g := f) (by simp [walk, hf]) i h1 h2 hv)
    (by
      intro d hd hdP
      rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hd.symm with hd_eq | hd_eq <;> cases hd_eq
      · have hp2 : (finRotate (S.sides f₀)).symm ⟨2, by omega⟩ = idx1 :=
          finRotate_symm_of_ne_zero _ (by dsimp; omega)
        refine mkBridgeTF (P := fun x ↦ x ≠ S.graph.tgt d₀) hP walk hw hav hdP
          (finRotate_symm_zero (S.sides_pos f₀)) hs0
          (i₂ := ⟨2, by omega⟩) (by rw [hp2]; exact hs1)
          (hc_av _ (corner_ne_val (by dsimp [idx0]; omega))
            (corner_ne_val (by dsimp [idx1]; omega)))
          (hc_av _ (corner_ne_val (by dsimp [idx0]; omega))
            (corner_ne_val (by dsimp [idx1]; omega)))
          fun ht₁ ht₂ ↦ ofWalksOn_link_wrap (P := fun x ↦ x ≠ S.graph.tgt d₀) hP walk hw hav f₀
            (by rw [mkLinkFalse_tgt]; simp [walk, w₂])
            (by
              rw [mkLinkTrue_tgt, finRotate_symm_zero (S.sides_pos f₀)]
              simp only [walk, ↓reduceIte]
              simpa [w₂] using
                congrArg (fun k ↦ S.graph.rev (S.side f₀ k)) (Fin.ext (by simp; omega)))
      · exact absurd (S.graph.src_rev d₀) hdP)
  have hconn_del : C.graph.Connected := by
    let base : C.graph.V := ⟨S.graph.src d₀, hloop d₀⟩
    refine C.graph.connected_iff.mpr
      ⟨⟨base⟩, C.graph.preconnected_of_forall_nonempty_path base fun y ↦ ?_⟩
    obtain ⟨p⟩ := S.graph.preconnected_iff.mp (S.graph.connected_iff.mp S.connected).2
      (S.graph.src d₀) y.1
    suffices ∀ {z : S.graph.V} (q : S.graph.Path (S.graph.src d₀) z) (hz : z ≠ S.graph.tgt d₀),
        Nonempty (@Quiver.Path _ C.graph.toQuiver base ⟨z, hz⟩) from this p y.2
    intro z q; induction q with
    | nil => intro _; exact ⟨@Quiver.Path.nil _ C.graph.toQuiver _⟩
    | @cons a b _ step ih =>
      intro hb; by_cases ha : a = S.graph.tgt d₀
      · have hb_eq : b = S.graph.src d₀ := step.2.2.symm.trans
          ((congrArg S.graph.tgt (huniq_v step.1 (step.2.1.trans ha))).trans (S.graph.tgt_rev d₀))
        rw [show (⟨b, hb⟩ : C.graph.V) = base from Subtype.ext hb_eq]
        exact ⟨@Quiver.Path.nil _ C.graph.toQuiver _⟩
      · obtain ⟨p1⟩ := ih ha
        have hnot_d0 : S.graph.toGeomEdge step.1 ≠ S.graph.toGeomEdge d₀ := fun h ↦ by
          rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp h.symm with heq | heq
          · exact hb (step.2.2.symm.trans (congrArg S.graph.tgt heq))
          · exact ha (step.2.1.symm.trans ((congrArg S.graph.src heq).trans (S.graph.src_rev d₀)))
        exact ⟨@Quiver.Path.cons _ C.graph.toQuiver _ _ _ p1
          ⟨⟨step.1, hnot_d0⟩, Subtype.ext step.2.1, Subtype.ext step.2.2⟩⟩
  let S' : SurfaceModel.{u, v, w} :=
    { toPolygonalComplex := C, finite_face := S.finite_face
      connected := hconn_del, hasSurfaceLink := hlink }
  refine ⟨S', rfl, isClosed_iff_forall_linkDegree_eq_two.mpr hcl, ?_⟩
  rw [S'.eulerChar_def, S.eulerChar_def]
  have hV := natCard_subtype_ne_add_one (S.graph.tgt d₀)
  have hE := S.graph.natCard_geomEdge_deleteEdgeOn d₀ (fun x ↦ x ≠ S.graph.tgt d₀) hP
  change (Nat.card {x : S.graph.V // x ≠ S.graph.tgt d₀} : ℤ) -
      Nat.card (S.graph.deleteEdgeOn d₀ (fun x ↦ x ≠ S.graph.tgt d₀) hP).GeomEdge +
      Nat.card S.Face = _
  omega

private lemma surgery_antiparallel_interior {S : SurfaceModel.{u, v, w}} (hS : S.IsClosed)
    (hloop : ∀ e : S.graph.E, S.graph.src e ≠ S.graph.tgt e) {d₀ : S.graph.E} {f₀ : S.Face}
    {k : Fin (S.sides f₀)} (hk2 : 2 ≤ k.1) (hkn : k.1 + 1 < S.sides f₀)
    (hs0 : S.side f₀ ⟨0, S.sides_pos f₀⟩ = d₀) (hsk : S.side f₀ k = S.graph.rev d₀) :
    (∃ S' : SurfaceModel.{u, v, w},
        S'.graph = S.graph.deleteEdge d₀ ∧ S'.IsClosed ∧ S'.eulerChar = S.eulerChar + 2) ∨
      ∃ (P : (S.graph.deleteEdge d₀).V → Prop)
        (hP : ∀ e : (S.graph.deleteEdge d₀).E,
          P ((S.graph.deleteEdge d₀).src e) → P ((S.graph.deleteEdge d₀).tgt e))
        (hQ : ∀ e : (S.graph.deleteEdge d₀).E,
          ¬ P ((S.graph.deleteEdge d₀).src e) → ¬ P ((S.graph.deleteEdge d₀).tgt e))
        (S₁ S₂ : SurfaceModel.{u, v, w}),
        S₁.graph = (S.graph.deleteEdge d₀).inducedSubgraph P hP ∧
          S₂.graph = (S.graph.deleteEdge d₀).inducedSubgraph (fun x ↦ ¬ P x) hQ ∧
          S₁.IsClosed ∧ S₂.IsClosed ∧ S₁.eulerChar + S₂.eulerChar = S.eulerChar + 2 := by
  classical
  cases nonempty_fintype S.Face
  let idx0 : Fin (S.sides f₀) := ⟨0, S.sides_pos f₀⟩
  have hc_av : ∀ c : S.Corner, c ≠ ⟨f₀, idx0⟩ → c ≠ ⟨f₀, k⟩ →
      S.graph.toGeomEdge (S.outgoing c) ≠ S.graph.toGeomEdge d₀ :=
    fun c h1 h2 ↦ toGeomEdge_outgoing_ne_of_ne_pair hS (corner_ne_val (by dsimp [idx0]; omega))
      (by rw [S.outgoing_def, hs0]) (by rw [S.outgoing_def, hsk, S.graph.toGeomEdge_rev]) h1 h2
  let w₁ := faceSeg S f₀ 1 (k.1 - 1) (by omega)
  let w₂ := faceSeg S f₀ (k.1 + 1) (S.sides f₀ - 1 - k.1) (by omega)
  have hw1_av := faceSeg_av (f := f₀) (a := 1) (len := k.1 - 1) (by omega) fun _ _ ↦
    hc_av _ (corner_ne_val (by dsimp [idx0]; omega)) (corner_ne_val (by dsimp; omega))
  have hw2_av := faceSeg_av (f := f₀) (a := k.1 + 1) (len := S.sides f₀ - 1 - k.1) (by omega)
    fun _ _ ↦ hc_av _ (corner_ne_val (by dsimp [idx0]; omega)) (corner_ne_val (by dsimp; omega))
  have hw1_src : S.graph.src (w₁[0]'(by simp [w₁]; omega)) = S.graph.tgt d₀ :=
    (faceSeg_src _ Nat.one_pos (by omega)).trans (congrArg S.graph.tgt hs0)
  have hw1_tgt : S.graph.tgt (w₁[w₁.length - 1]'(by simp [w₁]; omega)) = S.graph.tgt d₀ :=
    (faceSeg_tgt_lt _ (by omega) (by omega)).trans
      ((congrArg (fun j ↦ S.graph.src (S.side f₀ j)) (Fin.ext (by dsimp; omega))).trans
        ((congrArg _ hsk).trans (S.graph.src_rev d₀)))
  have hw2_src : S.graph.src (w₂[0]'(by simp [w₂]; omega)) = S.graph.src d₀ :=
    (faceSeg_src _ (by omega) (by omega)).trans
      ((congrArg (fun j ↦ S.graph.tgt (S.side f₀ j)) (Fin.ext (Nat.add_sub_cancel k.1 1))).trans
        ((congrArg _ hsk).trans (S.graph.tgt_rev d₀)))
  have hw2_tgt : S.graph.tgt (w₂[w₂.length - 1]'(by simp [w₂]; omega)) = S.graph.src d₀ :=
    (faceSeg_tgt_end _ (by omega) (by omega)).trans (congrArg S.graph.src hs0)
  let walk : Option S.Face → List S.graph.E := fun g ↦
    match g with | none => w₁ | some f => if f = f₀ then w₂ else faceFull S f
  have hw : ∀ g : Option S.Face, IsClosedWalk S.graph (walk g) := fun g ↦ by
    cases g with
    | none =>
      simp only [walk]
      exact (isClosedWalk_iff S.graph (List.ne_nil_of_length_pos (by simp [w₁]; omega))).mpr
        ⟨isWalk_faceSeg _ _ _ _ _, hw1_tgt.trans hw1_src.symm⟩
    | some f =>
      by_cases hf : f = f₀
      · simp only [walk, hf, ↓reduceIte]
        exact (isClosedWalk_iff S.graph (List.ne_nil_of_length_pos (by simp [w₂]; omega))).mpr
          ⟨isWalk_faceSeg _ _ _ _ _, hw2_tgt.trans hw2_src.symm⟩
      · simp only [walk, hf, ↓reduceIte]; exact isClosedWalk_faceFull S f
  have hav : ∀ g (i : Fin (walk g).length),
      S.graph.toGeomEdge (walk g)[i] ≠ S.graph.toGeomEdge d₀ := fun g i ↦ by
    cases g with
    | none => exact hw1_av i
    | some f =>
      by_cases hf : f = f₀
      · have heq : walk (some f) = w₂ := by simp [walk, hf]
        simpa only [Fin.getElem_fin, heq] using
          hw2_av ⟨i.1, i.2.trans_eq (congrArg List.length heq)⟩
      · have heq : walk (some f) = faceFull S f := by simp [walk, hf]
        have hi : i.1 < S.sides f :=
          i.2.trans_eq ((congrArg List.length heq).trans (faceFull_length _ _))
        simpa [heq, S.outgoing_def] using
          hc_av ⟨f, ⟨i.1, hi⟩⟩ (corner_ne_face hf) (corner_ne_face hf)
  let hP0 : ∀ e : S.graph.E, S.graph.toGeomEdge e ≠ S.graph.toGeomEdge d₀ → True :=
    fun _ _ ↦ trivial
  let C := ofWalksOn S.graph d₀ (fun _ ↦ True) hP0 (Option S.Face) walk hw hav
  have hdeg := sideCount_deg_of_sum_eq (P := fun _ ↦ True) hP0 walk hw hav hS fun d hd ↦ by
    have hd0 : d ≠ S.side f₀ idx0 := fun h ↦ hd (h ▸ hs0 ▸ rfl)
    have hdk : d ≠ S.side f₀ k := fun h ↦ hd (h ▸ hsk ▸ S.graph.toGeomEdge_rev d₀)
    have hf0 : (faceFull S f₀).count d = w₁.count d + w₂.count d := by
      rw [faceFull_eq_split_two S f₀ (k := k.1) (by omega) k.2]
      simp [idx0, hd0.symm, hdk.symm, w₁, w₂]
    have hsum_some : (∑ f : S.Face, (walk (some f)).count d) =
        (∑ x : {x : S.Face // x ≠ f₀}, (faceFull S x.1).count d) + w₂.count d := by
      rw [← sum_subtype_ne_add f₀ (fun f : S.Face ↦ (walk (some f)).count d)]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ ↦ by simp [walk, x.2]) (by simp [walk])
    rw [Fintype.sum_option, hsum_some, sideCount_eq_sum_faceFull,
      ← sum_subtype_ne_add f₀ (fun f : S.Face ↦ (faceFull S f).count d), hf0]
    change w₁.count d + _ = _; omega
  obtain ⟨hlink, hcl⟩ := surfaceLink_ofWalksOn hS hloop d₀ _ hP0 walk hw hav hdeg
    (by
      rintro ⟨f, i⟩ h1 h2 hv
      by_cases hf : f = f₀
      · subst hf
        have hrev : S.graph.toGeomEdge (S.side f k) = S.graph.toGeomEdge d₀ := by
          rw [hsk, S.graph.toGeomEdge_rev]
        have hi0 := ne_of_outgoing_av h1 (congrArg S.graph.toGeomEdge hs0)
        have hi1 := ne_succ_of_incoming_av hi0 h2 (congrArg S.graph.toGeomEdge hs0)
        have hik := ne_of_outgoing_av h1 hrev; have hik1 := ne_succ_of_incoming_av hi0 h2 hrev
        simp only at hi0 hi1
        by_cases hlt : i.1 < k.1
        · exact link_seg_interior hP0 walk hw hav (g := none) (a := 1) (len := k.1 - 1) (off := 0)
            (by omega) (by simp [walk, w₁]) (fun j hj ↦ by simp [walk, w₁]) (by omega) (by omega)
            h1 h2 hv
        · exact link_seg_interior hP0 walk hw hav (g := some f) (a := k.1 + 1)
            (len := S.sides f - 1 - k.1) (off := 0) (by omega) (by simp [walk, w₂])
            (fun j hj ↦ by simp [walk, w₂]) (by omega) (by omega) h1 h2 hv
      · exact link_untouched_face hP0 walk hw hav (g := some f) (by simp [walk, hf]) i h1 h2 hv)
    (by
      intro d hd hdP
      rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hd.symm with hd_eq | hd_eq <;> cases hd_eq
      · have hpk1 : (finRotate (S.sides f₀)).symm ⟨k.1 + 1, hkn⟩ = k :=
          (finRotate_symm_of_ne_zero _ (Nat.succ_ne_zero k.1)).trans
            (Fin.ext (Nat.add_sub_cancel k.1 1))
        refine mkBridgeTF hP0 walk hw hav hdP (finRotate_symm_zero (S.sides_pos f₀)) hs0
          (i₂ := ⟨k.1 + 1, hkn⟩) (by rw [hpk1]; exact hsk)
          (hc_av _ (corner_ne_val (by dsimp [idx0]; omega)) (corner_ne_val (by dsimp; omega)))
          (hc_av _ (corner_ne_val (by dsimp [idx0]; omega)) (corner_ne_val (by dsimp; omega)))
          fun ht₁ ht₂ ↦ ofWalksOn_link_wrap hP0 walk hw hav (some f₀)
            (by rw [mkLinkFalse_tgt]; simp [walk, w₂])
            (by
              rw [mkLinkTrue_tgt, finRotate_symm_zero (S.sides_pos f₀)]
              simp only [walk, ↓reduceIte]
              simpa [w₂] using
                congrArg (fun j ↦ S.graph.rev (S.side f₀ j)) (Fin.ext (by simp; omega)))
      · have hpk := finRotate_symm_of_ne_zero k (by omega)
        have hp1 : (finRotate (S.sides f₀)).symm ⟨1, by omega⟩ = idx0 :=
          finRotate_symm_of_ne_zero _ Nat.one_ne_zero
        refine mkBridgeTF hP0 walk hw hav hdP hpk hsk
          (i₂ := ⟨1, by omega⟩) (by rw [hp1, hs0]; exact (S.graph.rev_rev d₀).symm)
          (hc_av _ (corner_ne_val (by dsimp [idx0]; omega)) (corner_ne_val (by dsimp; omega)))
          (hc_av _ (corner_ne_val (by dsimp [idx0]; omega)) (corner_ne_val (by dsimp; omega)))
          fun ht₁ ht₂ ↦ ofWalksOn_link_wrap hP0 walk hw hav none
            (by rw [mkLinkFalse_tgt]; simp [walk, w₁])
            (by
              rw [mkLinkTrue_tgt, hpk]
              simpa [walk, w₁] using
                congrArg (fun j ↦ S.graph.rev (S.side f₀ j)) (Fin.ext (by simp; omega))))
  have hF : Nat.card (Option S.Face) = Nat.card S.Face + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  by_cases hconn_del : (S.graph.deleteEdge d₀).Connected
  · obtain ⟨S', hg, hcl', hχ⟩ := mkClosedDeleteEdgeModel hlink hcl hconn_del
    exact .inl ⟨S', hg, hcl', by omega⟩
  · right
    let φ := deleteEdgeOnTrueIso S.graph d₀
    have hC_euler : C.eulerChar = S.eulerChar + 2 := by
      rw [PolygonalComplex.eulerChar_def, S.eulerChar_def]
      have hV : Nat.card {x : S.graph.V // True} = Nat.card S.graph.V :=
        Nat.card_congr φ.equivV.symm
      have hE := S.graph.natCard_geomEdge_deleteEdgeOn d₀ (fun _ ↦ True) hP0
      change (Nat.card {x : S.graph.V // True} : ℤ) -
          Nat.card (S.graph.deleteEdgeOn d₀ (fun _ ↦ True) hP0).GeomEdge +
          Nat.card (Option S.Face) = _
      omega
    let Δ := S.graph.deleteEdge d₀
    let P : Δ.V → Prop := fun x ↦ Nonempty (Δ.Path (S.graph.src d₀) x)
    have hP : ∀ e : Δ.E, P (Δ.src e) → P (Δ.tgt e) := fun e ⟨p⟩ ↦ ⟨p.cons ⟨e, rfl, rfl⟩⟩
    have hQ : ∀ e : Δ.E, ¬ P (Δ.src e) → ¬ P (Δ.tgt e) := fun e hn ⟨q⟩ ↦
      hn ⟨q.cons ⟨Δ.rev e, Δ.src_rev e, Δ.tgt_rev e⟩⟩
    have hnot_tgt : ¬ P (S.graph.tgt d₀) := fun ⟨p_br⟩ ↦ hconn_del <|
      Δ.connected_iff.mpr ⟨⟨S.graph.src d₀⟩,
        Δ.preconnected_of_forall_nonempty_path (S.graph.src d₀) fun x ↦ by
          rcases deleteEdge_reach_or S.connected d₀ x with h | h
          · exact h
          · obtain ⟨q⟩ := h; exact ⟨p_br.comp q⟩⟩
    have hQ_iff : ∀ x : Δ.V, ¬ P x ↔ Nonempty (Δ.Path (S.graph.tgt d₀) x) := fun x ↦
      ⟨fun hn ↦ (deleteEdge_reach_or S.connected d₀ x).resolve_left hn,
        fun ⟨q⟩ ⟨p⟩ ↦ hnot_tgt ⟨p.comp q.reverse⟩⟩
    let φP := deleteEdgeInducedTrueIso S.graph d₀ P hP
    let φQ := deleteEdgeInducedTrueIso S.graph d₀ (fun x ↦ ¬ P x) hQ
    have hconnP' := φP.connected_iff.mpr
      (connected_inducedSubgraph_of_iff_path Δ hP (S.graph.src d₀) fun _ ↦ Iff.rfl)
    have hconnQ' := φQ.connected_iff.mpr
      (connected_inducedSubgraph_of_iff_path Δ hQ (S.graph.tgt d₀) hQ_iff)
    have _ : Finite C.Face := inferInstanceAs (Finite (Option S.Face))
    have _ : Finite C.graph.V := Finite.of_equiv Δ.V φ.equivV
    have _ : Finite C.graph.E := Finite.of_equiv Δ.E φ.equivE
    have hsplit := eulerChar_split_components hlink hcl (fun z ↦ P z.1) (fun e ↦ hP e)
      (fun e ↦ hQ e) hconnP' hconnQ'
    have hχ₁ := transportGraph_eulerChar (restrictClosedModel C hlink hcl _ _ hconnP') _ φP
    have hχ₂ := transportGraph_eulerChar (restrictClosedModel C hlink hcl _ _ hconnQ') _ φQ
    exact ⟨P, hP, hQ,
      (restrictClosedModel C hlink hcl _ _ hconnP').transportGraph _ φP,
      (restrictClosedModel C hlink hcl _ _ hconnQ').transportGraph _ φQ,
      rfl, rfl,
      (transportGraph_isClosed_iff _ _ φP).mpr (restrictClosedModel_isClosed hlink hcl _ _ hconnP'),
      (transportGraph_isClosed_iff _ _ φQ).mpr (restrictClosedModel_isClosed hlink hcl _ _ hconnQ'),
      by linarith⟩

private lemma surgery_parallel {S : SurfaceModel.{u, v, w}} (hS : S.IsClosed)
    (hloop : ∀ e : S.graph.E, S.graph.src e ≠ S.graph.tgt e) {d₀ : S.graph.E} {f₀ : S.Face}
    {k : Fin (S.sides f₀)} (hk0 : 0 < k.1)
    (hs0 : S.side f₀ ⟨0, S.sides_pos f₀⟩ = d₀) (hsk : S.side f₀ k = d₀) :
    ∃ S' : SurfaceModel.{u, v, w},
      S'.graph = S.graph.deleteEdge d₀ ∧ S'.IsClosed ∧ S'.eulerChar = S.eulerChar + 1 := by
  classical
  cases nonempty_fintype S.Face
  have hn2 : 2 ≤ S.sides f₀ := two_le_sides hloop f₀
  let idx0 : Fin (S.sides f₀) := ⟨0, S.sides_pos f₀⟩
  have hk2 : 2 ≤ k.1 := by
    by_contra hlt; have hk1 : k = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hr : finRotate (S.sides f₀) idx0 = k :=
      Fin.ext (by rw [finRotate_val_eq, hk1]; dsimp [idx0]; exact Nat.mod_eq_of_lt (by omega))
    have ht := S.tgt_side f₀ idx0; rw [hr, hs0, hsk] at ht; exact hloop d₀ ht.symm
  have hkn : k.1 + 1 < S.sides f₀ := by
    by_contra hge
    have hr : finRotate (S.sides f₀) k = idx0 := Fin.ext <| by
      rw [finRotate_val_eq]; dsimp [idx0]; rw [show k.1 + 1 = S.sides f₀ by omega, Nat.mod_self]
    have ht := S.tgt_side f₀ k; rw [hr, hsk, hs0] at ht; exact hloop d₀ ht.symm
  have hc_av : ∀ c : S.Corner, c ≠ ⟨f₀, idx0⟩ → c ≠ ⟨f₀, k⟩ →
      S.graph.toGeomEdge (S.outgoing c) ≠ S.graph.toGeomEdge d₀ :=
    fun c h1 h2 ↦ toGeomEdge_outgoing_ne_of_ne_pair hS (corner_ne_val (by dsimp [idx0]; omega))
      (by rw [S.outgoing_def, hs0]) (by rw [S.outgoing_def, hsk]) h1 h2
  let w₁ := faceSeg S f₀ 1 (k.1 - 1) (by omega)
  let w₂ := faceSeg S f₀ (k.1 + 1) (S.sides f₀ - 1 - k.1) (by omega)
  let rw₂ := revWalk S.graph w₂
  have hw1_av := faceSeg_av (f := f₀) (a := 1) (len := k.1 - 1) (by omega) fun _ _ ↦
    hc_av _ (corner_ne_val (by dsimp [idx0]; omega)) (corner_ne_val (by dsimp; omega))
  have hw2_av := faceSeg_av (f := f₀) (a := k.1 + 1) (len := S.sides f₀ - 1 - k.1) (by omega)
    fun _ _ ↦ hc_av _ (corner_ne_val (by dsimp [idx0]; omega)) (corner_ne_val (by dsimp; omega))
  have hw1_src : S.graph.src (w₁[0]'(by simp [w₁]; omega)) = S.graph.tgt d₀ :=
    (faceSeg_src _ Nat.one_pos (by omega)).trans (congrArg S.graph.tgt hs0)
  have hw1_tgt : S.graph.tgt (w₁[w₁.length - 1]'(by simp [w₁]; omega)) = S.graph.src d₀ :=
    (faceSeg_tgt_lt _ (by omega) (by omega)).trans
      ((congrArg (fun j ↦ S.graph.src (S.side f₀ j)) (Fin.ext (by dsimp; omega))).trans
        (congrArg _ hsk))
  have hw2_src : S.graph.src (w₂[0]'(by simp [w₂]; omega)) = S.graph.tgt d₀ :=
    (faceSeg_src _ (by omega) (by omega)).trans
      ((congrArg (fun j ↦ S.graph.tgt (S.side f₀ j)) (Fin.ext (Nat.add_sub_cancel k.1 1))).trans
        (congrArg _ hsk))
  have hw2_tgt : S.graph.tgt (w₂[w₂.length - 1]'(by simp [w₂]; omega)) = S.graph.src d₀ :=
    (faceSeg_tgt_end _ (by omega) (by omega)).trans (congrArg S.graph.src hs0)
  have hrw2_src : S.graph.src (rw₂[0]'(by simp [rw₂, w₂]; omega)) = S.graph.src d₀ := by
    rw [revWalk_getElem, S.graph.src_rev]; simpa only [Nat.sub_zero] using hw2_tgt
  have hrw2_tgt :
      S.graph.tgt (rw₂[rw₂.length - 1]'(by simp [rw₂, w₂]; omega)) = S.graph.tgt d₀ := by
    rw [revWalk_getElem, S.graph.tgt_rev]
    simpa only [show w₂.length - 1 - (rw₂.length - 1) = 0 by simp [rw₂, w₂]] using hw2_src
  let walk : S.Face → List S.graph.E := fun f ↦ if f = f₀ then w₁ ++ rw₂ else faceFull S f
  have hw : ∀ f : S.Face, IsClosedWalk S.graph (walk f) := fun f ↦ by
    by_cases hf : f = f₀
    · simp only [walk, hf, ↓reduceIte]
      exact isClosedWalk_append_of_endpoints (by simp [w₁]; omega) (by simp [rw₂, w₂]; omega)
        (isWalk_faceSeg _ _ _ _ _) (isWalk_revWalk (isWalk_faceSeg _ _ _ _ _))
        (hw1_tgt.trans hrw2_src.symm) (hrw2_tgt.trans hw1_src.symm)
    · simp only [walk, hf, ↓reduceIte]; exact isClosedWalk_faceFull S f
  have hav : ∀ f (i : Fin (walk f).length),
      S.graph.toGeomEdge (walk f)[i] ≠ S.graph.toGeomEdge d₀ := fun f i ↦ by
    by_cases hf : f = f₀
    · have heq : walk f = w₁ ++ rw₂ := by simp [walk, hf]
      simpa only [Fin.getElem_fin, heq] using
        hav_append hw1_av (hav_revWalk hw2_av) ⟨i.1, i.2.trans_eq (congrArg List.length heq)⟩
    · have heq : walk f = faceFull S f := by simp [walk, hf]
      have hi : i.1 < S.sides f :=
        i.2.trans_eq ((congrArg List.length heq).trans (faceFull_length _ _))
      simpa [heq, S.outgoing_def] using
        hc_av ⟨f, ⟨i.1, hi⟩⟩ (corner_ne_face hf) (corner_ne_face hf)
  let hP : ∀ e : S.graph.E, S.graph.toGeomEdge e ≠ S.graph.toGeomEdge d₀ → True := fun _ _ ↦ trivial
  let C := ofWalksOn S.graph d₀ (fun _ ↦ True) hP S.Face walk hw hav
  have hdeg : ∀ e : C.graph.E, C.sideCount (C.graph.rev e) + C.sideCount e = 2 := fun e ↦ by
    rw [ofWalksOn_sideCount, ofWalksOn_sideCount, ← Finset.sum_add_distrib]
    have hsum : (∑ f : S.Face, ((walk f).count (C.graph.rev e).1 + (walk f).count e.1)) =
        ∑ f : S.Face, ((faceFull S f).count (S.graph.rev e.1) + (faceFull S f).count e.1) := by
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      by_cases hf : f = f₀
      · subst hf; simp only [walk, ↓reduceIte, List.count_append]
        have hf_eq : ∀ u : S.graph.E, S.graph.toGeomEdge u ≠ S.graph.toGeomEdge d₀ →
            (faceFull S f).count u = w₁.count u + w₂.count u := fun u hu ↦ by
          have h0u : u ≠ S.side f idx0 := fun h ↦ hu (h ▸ hs0 ▸ rfl)
          have hku : u ≠ S.side f k := fun h ↦ hu (h ▸ hsk ▸ rfl)
          rw [faceFull_eq_split_two S f (k := k.1) hk0 k.2]; simp [idx0, h0u.symm, hku.symm, w₁, w₂]
        change (w₁.count (S.graph.rev e.1) + rw₂.count (S.graph.rev e.1)) +
            (w₁.count e.1 + rw₂.count e.1) = _
        rw [count_revWalk, count_revWalk, S.graph.rev_rev, hf_eq e.1 e.2,
          hf_eq _ (by rw [S.graph.toGeomEdge_rev]; exact e.2)]; omega
      · simp [walk, hf]; rfl
    rw [hsum, Finset.sum_add_distrib, ← sideCount_eq_sum_faceFull, ← sideCount_eq_sum_faceFull]
    exact isClosed_iff_forall_sideCount_rev_add_sideCount_eq_two.mp hS e.1
  obtain ⟨hlink, hcl⟩ := surfaceLink_ofWalksOn hS hloop d₀ _ hP walk hw hav hdeg
    (by
      rintro ⟨f, i⟩ h1 h2 hv
      by_cases hf : f = f₀
      · subst hf
        have hi0 := ne_of_outgoing_av h1 (congrArg S.graph.toGeomEdge hs0)
        have hi1 := ne_succ_of_incoming_av hi0 h2 (congrArg S.graph.toGeomEdge hs0)
        have hik := ne_of_outgoing_av h1 (congrArg S.graph.toGeomEdge hsk)
        have hik1 := ne_succ_of_incoming_av hi0 h2 (congrArg S.graph.toGeomEdge hsk)
        simp only at hi0 hi1
        by_cases hlt : i.1 < k.1
        · exact link_seg_interior hP walk hw hav (g := f) (a := 1) (len := k.1 - 1) (off := 0)
            (by omega) (by simp [walk, w₁])
            (fun j hj ↦ by
              simp only [walk, ↓reduceIte, Nat.zero_add]
              exact List.getElem_append_left (by simp [w₁]; omega))
            (by omega) (by omega) h1 h2 hv
        · let r := (S.sides f - 1 - k.1) - 1 - (i.1 - k.1 - 1)
          have hr_lt : r + 1 < rw₂.length := by simp [rw₂, w₂, r]; omega
          have hj : (w₁.length + r) + 1 < (walk f).length := by simp [walk, w₁]; omega
          obtain ⟨p⟩ := ofWalksOn_link_consec (P := fun _ ↦ True) hP walk hw hav (f := f)
            (v := ⟨S.cornerVertex ⟨f, i⟩, hv⟩)
            (a := ⟨⟨S.graph.rev (S.incoming ⟨f, i⟩), by rwa [S.graph.toGeomEdge_rev]⟩,
              Subtype.ext ((S.graph.src_rev _).trans (S.tgt_incoming ⟨f, i⟩))⟩)
            (b := ⟨⟨S.outgoing ⟨f, i⟩, h1⟩, Subtype.ext (S.src_outgoing ⟨f, i⟩)⟩) hj
            (by
              simp only [walk, ↓reduceIte]; rw [List.getElem_append_right (by omega)]
              change S.graph.rev (S.incoming ⟨f, i⟩) =
                rw₂[(w₁.length + r) + 1 - w₁.length]'(by omega)
              rw [revWalk_getElem, S.incoming_def, finRotate_symm_of_ne_zero i hi0]
              simpa [w₂, show (w₁.length + r) + 1 - w₁.length = r + 1 by omega] using
                congrArg (fun j ↦ S.graph.rev (S.side f j)) (Fin.ext (by simp [r]; omega)))
            (by
              simp only [walk, ↓reduceIte]; rw [List.getElem_append_right (by omega)]
              change S.outgoing ⟨f, i⟩ = S.graph.rev (rw₂[(w₁.length + r) - w₁.length]'(by omega))
              rw [revWalk_getElem, S.graph.rev_rev, S.outgoing_def]
              simpa [w₂, show (w₁.length + r) - w₁.length = r by omega] using
                congrArg (S.side f) (Fin.ext (by simp [r]; omega)))
          exact ⟨p.reverse⟩
      · exact link_untouched_face hP walk hw hav (g := f) (by simp [walk, hf]) i h1 h2 hv)
    (by
      intro d hd hdP
      rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hd.symm with hd_eq | hd_eq <;> cases hd_eq
      · have hp0 := finRotate_symm_zero (S.sides_pos f₀)
        have hpk := finRotate_symm_of_ne_zero k (by omega)
        let e₁ := mkLinkTrue f₀ idx0 hs0; let e₂ := mkLinkTrue f₀ k hsk
        have ht₁ : S.graph.toGeomEdge ((S.vertexLink (S.graph.src d₀)).tgt e₁).1 ≠
            S.graph.toGeomEdge d₀ := by
          rw [mkLinkTrue_tgt, hp0, S.graph.toGeomEdge_rev, ← S.outgoing_def ⟨f₀, _⟩]
          exact hc_av _ (corner_ne_val (by dsimp [idx0]; omega)) (corner_ne_val (by dsimp; omega))
        have ht₂ : S.graph.toGeomEdge ((S.vertexLink (S.graph.src d₀)).tgt e₂).1 ≠
            S.graph.toGeomEdge d₀ := by
          rw [mkLinkTrue_tgt, hpk, S.graph.toGeomEdge_rev, ← S.outgoing_def ⟨f₀, _⟩]
          exact hc_av _ (corner_ne_val (by dsimp [idx0]; omega)) (corner_ne_val (by dsimp; omega))
        have hne : e₁ ≠ e₂ := fun h ↦ corner_ne_val (by dsimp [idx0]; omega)
          (congrArg Subtype.val (congrArg Prod.fst h) : (⟨f₀, idx0⟩ : S.Corner) = ⟨f₀, k⟩)
        have hj_lt : (w₁.length - 1) + 1 < (walk f₀).length := by simp [walk, w₁, rw₂, w₂]; omega
        refine ⟨e₁, e₂, hne, mkLinkTrue_src _ _ _, mkLinkTrue_src _ _ _, ht₁, ht₂,
          ofWalksOn_link_consec (P := fun _ ↦ True) hP walk hw hav (f := f₀) hj_lt ?_ ?_⟩
        · rw [mkLinkTrue_tgt, hp0]; simp only [walk, ↓reduceIte]
          rw [List.getElem_append_right (by simp [w₁]; omega)]
          change S.graph.rev (S.side f₀ ⟨S.sides f₀ - 1, _⟩) =
            rw₂[(w₁.length - 1) + 1 - w₁.length]'(by simp [w₁, rw₂, w₂]; omega)
          rw [revWalk_getElem]
          simpa [w₂] using
            congrArg (fun j ↦ S.graph.rev (S.side f₀ j)) (Fin.ext (by simp [w₁]; omega))
        · rw [mkLinkTrue_tgt, hpk]; simp only [walk, ↓reduceIte]
          rw [List.getElem_append_left (by simp [w₁]; omega)]
          simpa [w₁] using
            congrArg (fun j ↦ S.graph.rev (S.side f₀ j)) (Fin.ext (by simp; omega))
      · set dr := S.graph.rev d₀
        have hp1 : (finRotate (S.sides f₀)).symm ⟨1, by omega⟩ = idx0 :=
          finRotate_symm_of_ne_zero _ Nat.one_ne_zero
        have hpk1 : (finRotate (S.sides f₀)).symm ⟨k.1 + 1, hkn⟩ = k :=
          (finRotate_symm_of_ne_zero _ (Nat.succ_ne_zero k.1)).trans
            (Fin.ext (Nat.add_sub_cancel k.1 1))
        let e₁ := mkLinkFalse f₀ ⟨1, by omega⟩ (by rw [hp1, hs0]; exact (S.graph.rev_rev d₀).symm)
        let e₂ := mkLinkFalse f₀ ⟨k.1 + 1, hkn⟩ (by rw [hpk1, hsk]; exact (S.graph.rev_rev d₀).symm)
        have ht₁ : S.graph.toGeomEdge ((S.vertexLink (S.graph.src dr)).tgt e₁).1 ≠
            S.graph.toGeomEdge d₀ := by
          rw [mkLinkFalse_tgt, ← S.outgoing_def ⟨f₀, _⟩]
          exact hc_av _ (corner_ne_val (by dsimp [idx0]; omega)) (corner_ne_val (by dsimp; omega))
        have ht₂ : S.graph.toGeomEdge ((S.vertexLink (S.graph.src dr)).tgt e₂).1 ≠
            S.graph.toGeomEdge d₀ := by
          rw [mkLinkFalse_tgt, ← S.outgoing_def ⟨f₀, _⟩]
          exact hc_av _ (corner_ne_val (by dsimp [idx0]; omega)) (corner_ne_val (by dsimp; omega))
        have hne : e₁ ≠ e₂ := fun h ↦ corner_ne_val (by dsimp; omega)
          (congrArg Subtype.val (congrArg Prod.fst h) :
            (⟨f₀, ⟨1, by omega⟩⟩ : S.Corner) = ⟨f₀, ⟨k.1 + 1, hkn⟩⟩)
        refine ⟨e₁, e₂, hne, mkLinkFalse_src _ _ _, mkLinkFalse_src _ _ _, ht₁, ht₂,
          ofWalksOn_link_wrap (P := fun _ ↦ True) hP walk hw hav f₀ ?_ ?_⟩
        · rw [mkLinkFalse_tgt]; simp only [walk, ↓reduceIte]
          rw [List.getElem_append_left (by simp [w₁]; omega)]; simp [w₁]
        · rw [mkLinkFalse_tgt]; simp only [walk, ↓reduceIte]
          rw [List.getElem_append_right (by simp [w₁, rw₂, w₂]; omega)]
          change S.side f₀ ⟨k.1 + 1, hkn⟩ =
            S.graph.rev (rw₂[(w₁ ++ rw₂).length - 1 - w₁.length]'(by simp [w₁, rw₂, w₂]; omega))
          rw [revWalk_getElem, S.graph.rev_rev]
          simpa [w₂] using congrArg (S.side f₀) (Fin.ext (by simp [w₁, rw₂, w₂]; omega)))
  obtain ⟨S', hg, hcl', hχ⟩ := mkClosedDeleteEdgeModel hlink hcl
    (connected_deleteEdge_of_walk S.connected (List.ne_nil_of_length_pos (by simp; omega))
      (isWalk_faceSeg _ _ _ _ _) hw1_av hw1_src hw1_tgt)
  exact ⟨S', hg, hcl', by omega⟩

private lemma exists_normalize_corner {S : SurfaceModel.{u, v, w}} (hS : S.IsClosed)
    (f₀ : S.Face) (i₀ : Fin (S.sides f₀)) {d : S.graph.E}
    (hd : S.graph.toGeomEdge (S.side f₀ i₀) = S.graph.toGeomEdge d) :
    ∃ (σ : S.Face → Bool) (rot : (S.reorientFaces σ).Face → ℕ),
      ((S.reorientFaces σ).rotateFaces rot).IsClosed ∧
      ((S.reorientFaces σ).rotateFaces rot).eulerChar = S.eulerChar ∧
      ((S.reorientFaces σ).rotateFaces rot).side f₀ ⟨0, S.sides_pos f₀⟩ = d ∧
      ∀ (g : S.Face), g ≠ f₀ → ∀ j : Fin (S.sides g),
        ((S.reorientFaces σ).rotateFaces rot).side g j = S.side g j := by
  classical
  let b := decide (S.side f₀ i₀ = d); let σ : S.Face → Bool := fun f ↦ if f = f₀ then b else true
  let M := S.reorientFaces σ; let f₀M : M.Face := f₀
  have _ : DecidableEq M.Face := Classical.decEq M.Face
  let j₀ : Fin (S.sides f₀) := if b then i₀ else finRev (S.sides f₀) i₀
  let j₀M : Fin (M.sides f₀M) := j₀; let rot : M.Face → ℕ := fun f ↦ if f = f₀M then j₀.1 else 0
  have hcl : (M.rotateFaces rot).IsClosed :=
    (M.rotateFaces_isClosed_iff rot).mpr ((S.reorientFaces_isClosed_iff σ).mpr hS)
  have hχ : (M.rotateFaces rot).eulerChar = S.eulerChar :=
    (M.rotateFaces_eulerChar rot).trans (S.reorientFaces_eulerChar σ)
  have hs_re : M.side f₀M j₀M = d := by
    rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hd.symm with h1 | h1
    · have hb : b = true := decide_eq_true h1; have hj : j₀ = i₀ := by simp [j₀, hb]
      change (S.reorientFaces σ).side f₀ j₀ = d
      rw [hj, S.reorientFaces_side_of_true σ (by simp [σ, hb])]; exact h1
    · have hb : b = false := decide_eq_false fun h ↦ S.graph.rev_ne d (h1.symm.trans h)
      change (S.reorientFaces σ).side f₀ j₀ = d
      rw [S.reorientFaces_side_of_false σ (by simp [σ, hb]),
        show (⟨S.sides f₀ - 1 - j₀.1, by omega⟩ : Fin (S.sides f₀)) = i₀ from
          Fin.ext (by simp [j₀, hb]; omega), h1, S.graph.rev_rev]
  have hs0 : (M.rotateFaces rot).side f₀M ⟨0, M.sides_pos f₀M⟩ = d :=
    (M.rotateFaces_side rot f₀M ⟨0, M.sides_pos f₀M⟩).trans <| by
      have hrot : rot f₀M = j₀M.1 := ite_eq_left rfl
      rw [hrot, finRotate_pow_zero (M.sides_pos f₀M) j₀M]; exact hs_re
  refine ⟨σ, rot, hcl, hχ, hs0, fun g hg j ↦ ?_⟩
  let gM : M.Face := g; let jM : Fin (M.sides gM) := j
  exact (M.rotateFaces_side rot gM jM).trans <| by
    have hrot : rot gM = 0 := by simp [rot, show gM ≠ f₀M from hg]
    rw [hrot, pow_zero, Equiv.Perm.coe_one]
    exact S.reorientFaces_side_of_true σ (by simp [σ, hg]) j

/-- Single-edge deletion trichotomy on loopless closed `SurfaceModel`s with `≥ 2` geometric edges:
deleting any dart `d₀` either merges/splits/opens faces on `deleteEdge d₀`, contracts a degree-`1`
leaf endpoint on `deleteEdgeOn`, or splits `deleteEdge d₀` into two closed components `S₁, S₂` with
`S₁.eulerChar + S₂.eulerChar = S.eulerChar + 2`. -/
theorem IsClosed.exists_deleteEdge_surgery {S : SurfaceModel.{u, v, w}} (hS : S.IsClosed)
    (hloop : ∀ e : S.graph.E, S.graph.src e ≠ S.graph.tgt e)
    (hm : 2 ≤ Nat.card S.graph.GeomEdge) (d₀ : S.graph.E) :
    (∃ S' : SurfaceModel.{u, v, w},
        S'.graph = S.graph.deleteEdge d₀ ∧ S'.IsClosed ∧
          (S'.eulerChar = S.eulerChar ∨ S'.eulerChar = S.eulerChar + 1 ∨
            S'.eulerChar = S.eulerChar + 2)) ∨
      (∃ (v₀ : S.graph.V)
          (hP : ∀ e : S.graph.E, S.graph.toGeomEdge e ≠ S.graph.toGeomEdge d₀ → S.graph.src e ≠ v₀)
          (S' : SurfaceModel.{u, v, w}),
          (v₀ = S.graph.src d₀ ∨ v₀ = S.graph.tgt d₀) ∧
            S'.graph = S.graph.deleteEdgeOn d₀ (fun x ↦ x ≠ v₀) hP ∧
            S'.IsClosed ∧ S'.eulerChar = S.eulerChar) ∨
      ∃ (P : (S.graph.deleteEdge d₀).V → Prop)
        (hP : ∀ e : (S.graph.deleteEdge d₀).E,
          P ((S.graph.deleteEdge d₀).src e) → P ((S.graph.deleteEdge d₀).tgt e))
        (hQ : ∀ e : (S.graph.deleteEdge d₀).E,
          ¬ P ((S.graph.deleteEdge d₀).src e) → ¬ P ((S.graph.deleteEdge d₀).tgt e))
        (S₁ S₂ : SurfaceModel.{u, v, w}),
        S₁.graph = (S.graph.deleteEdge d₀).inducedSubgraph P hP ∧
          S₂.graph = (S.graph.deleteEdge d₀).inducedSubgraph (fun x ↦ ¬ P x) hQ ∧
          S₁.IsClosed ∧ S₂.IsClosed ∧ S₁.eulerChar + S₂.eulerChar = S.eulerChar + 2 := by
  classical
  obtain ⟨⟨f₁, i₁⟩, _, -, hc₁, -⟩ := exists_two_corners_on_geomEdge hS d₀
  rw [S.outgoing_def] at hc₁
  obtain ⟨σ₁, rot₁, hS₁, hχ₁, hs1_0, _⟩ := exists_normalize_corner hS f₁ i₁ hc₁
  let S₁ := (S.reorientFaces σ₁).rotateFaces rot₁
  let f₁' : S₁.Face := f₁; let d₀' : S₁.graph.E := d₀
  have hs1_0' : S₁.side f₁' ⟨0, S₁.sides_pos f₁'⟩ = d₀' := hs1_0
  obtain ⟨ca, cb, hne_ab, hca, hcb⟩ := exists_two_corners_on_geomEdge hS₁ d₀'
  obtain ⟨⟨f₂, k⟩, hc_ne, hck⟩ : ∃ c : S₁.Corner, c ≠ ⟨f₁', ⟨0, S₁.sides_pos f₁'⟩⟩ ∧
      S₁.graph.toGeomEdge (S₁.side c.1 c.2) = S₁.graph.toGeomEdge d₀' := by
    by_cases ha : ca = ⟨f₁', ⟨0, S₁.sides_pos f₁'⟩⟩
    · exact ⟨cb, ha ▸ hne_ab.symm, by rwa [← S₁.outgoing_def]⟩
    · exact ⟨ca, ha, by rwa [← S₁.outgoing_def]⟩
  by_cases hff : f₁' = f₂
  · subst hff
    have hk0 : 0 < k.1 := Nat.pos_of_ne_zero fun h0 ↦ hc_ne (Sigma.ext rfl (heq_of_eq (Fin.ext h0)))
    rcases S₁.graph.toGeomEdge_eq_toGeomEdge_iff.mp hck.symm with hk_d | hk_r
    · obtain ⟨S', hg, hcl', hχ'⟩ := surgery_parallel hS₁ hloop hk0 hs1_0' hk_d
      exact .inl ⟨S', hg, hcl', .inr (.inl (hχ'.trans (by rw [hχ₁])))⟩
    · by_cases hk1 : k.1 = 1
      · have hs1_1 : S₁.side f₁' ⟨1, by have := two_le_sides hloop f₁'; omega⟩ =
            S₁.graph.rev d₀' := (congrArg (S₁.side f₁') (Fin.ext hk1.symm)).trans hk_r
        obtain ⟨hP, S', hg, hcl', hχ'⟩ := surgery_leaf_at_one hS₁ hloop hm hs1_0' hs1_1
        exact .inr (.inl ⟨S.graph.tgt d₀, hP, S', .inr rfl, hg, hcl', hχ'.trans hχ₁⟩)
      · have hk_bound : k.1 < S₁.sides f₁' := k.2
        by_cases hkend : k.1 + 1 = S₁.sides f₁'
        · have _ : DecidableEq S₁.Face := Classical.decEq S₁.Face
          let rot' : S₁.Face → ℕ := fun f ↦ if f = f₁' then k.1 else 0
          let S₃ := S₁.rotateFaces rot'; let f₃ : S₃.Face := f₁'
          have hsides3 : S₃.sides f₃ = S₁.sides f₁' := rfl
          have hS₃ : S₃.IsClosed := (S₁.rotateFaces_isClosed_iff rot').mpr hS₁
          have hχ₃ : S₃.eulerChar = S.eulerChar := (S₁.rotateFaces_eulerChar rot').trans hχ₁
          have hrot' : rot' f₁' = k.1 := by simp [rot']
          have hs3_0 : S₃.side f₃ ⟨0, S₃.sides_pos f₃⟩ = S₃.graph.rev d₀' :=
            (S₁.rotateFaces_side rot' f₁' ⟨0, S₁.sides_pos f₁'⟩).trans <| by
              rw [hrot', finRotate_pow_zero (S₁.sides_pos f₁') k]; exact hk_r
          have hs3_1 : S₃.side f₃ ⟨1, by rw [hsides3]; omega⟩ = S₃.graph.rev (S₃.graph.rev d₀') :=
            (S₁.rotateFaces_side rot' f₁' ⟨1, by omega⟩).trans <| by
              rw [hrot']
              have hstep : (⟨1, by omega⟩ : Fin (S₁.sides f₁')) =
                  finRotate (S₁.sides f₁') ⟨0, S₁.sides_pos f₁'⟩ :=
                Fin.ext (by rw [finRotate_val_eq]; dsimp; exact (Nat.mod_eq_of_lt (by omega)).symm)
              rw [hstep, ← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply,
                finRotate_pow_zero (S₁.sides_pos f₁') k,
                show finRotate (S₁.sides f₁') k = ⟨0, S₁.sides_pos f₁'⟩ from
                  Fin.ext (by rw [finRotate_val_eq]; dsimp; rw [hkend, Nat.mod_self]),
                hs1_0']
              exact (S₃.graph.rev_rev d₀').symm
          obtain ⟨hPr, M, hMg, hMcl, hMχ⟩ := surgery_leaf_at_one hS₃ hloop hm hs3_0 hs3_1
          have hPr' : ∀ e : S.graph.E,
              S.graph.toGeomEdge e ≠ S.graph.toGeomEdge (S.graph.rev d₀) →
                S.graph.src e ≠ S.graph.tgt (S.graph.rev d₀) := hPr
          have hP : ∀ e : S.graph.E,
              S.graph.toGeomEdge e ≠ S.graph.toGeomEdge d₀ → S.graph.src e ≠ S.graph.src d₀ :=
            fun e he ↦ by simpa [S.graph.tgt_rev] using hPr' e (by rwa [S.graph.toGeomEdge_rev])
          let ψ₀ : (S.graph.deleteEdgeOn d₀ (fun x ↦ x ≠ S.graph.src d₀) hP).Iso
              (S.graph.deleteEdgeOn (S.graph.rev d₀)
                (fun x ↦ x ≠ S.graph.tgt (S.graph.rev d₀)) hPr') :=
            { equivV := ⟨fun x ↦ ⟨x.1, by simpa [S.graph.tgt_rev] using x.2⟩,
                fun x ↦ ⟨x.1, by simpa [S.graph.tgt_rev] using x.2⟩,
                fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
              equivE := ⟨fun d ↦ ⟨d.1, fun h ↦ d.2 (h.trans (S.graph.toGeomEdge_rev d₀))⟩,
                fun d ↦ ⟨d.1, fun h ↦ d.2 (h.trans (S.graph.toGeomEdge_rev d₀).symm)⟩,
                fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
              map_src := fun _ ↦ rfl, map_rev := fun _ ↦ rfl }
          let ψ : (S.graph.deleteEdgeOn d₀ (fun x ↦ x ≠ S.graph.src d₀) hP).Iso M.graph :=
            hMg.symm ▸ ψ₀
          exact .inr (.inl ⟨S.graph.src d₀, hP, M.transportGraph _ ψ, .inl rfl, rfl,
            (transportGraph_isClosed_iff M _ ψ).mpr hMcl,
            (transportGraph_eulerChar M _ ψ).trans (hMχ.trans hχ₃)⟩)
        · rcases surgery_antiparallel_interior hS₁ hloop (k := k) (by omega)
            (Nat.lt_of_le_of_ne hk_bound hkend) hs1_0' hk_r with ⟨S', hg, hcl', hχ'⟩ |
              ⟨P, hP, hQ, T₁, T₂, hg₁, hg₂, hcl₁, hcl₂, hχ12⟩
          · exact .inl ⟨S', hg, hcl', .inr (.inr (hχ'.trans (by rw [hχ₁])))⟩
          · exact .inr (.inr ⟨P, hP, hQ, T₁, T₂, hg₁, hg₂, hcl₁, hcl₂, hχ12.trans (by rw [hχ₁])⟩)
  · have hck' : S₁.graph.toGeomEdge (S₁.side f₂ k) = S₁.graph.toGeomEdge (S₁.graph.rev d₀') :=
      hck.trans (S₁.graph.toGeomEdge_rev d₀').symm
    obtain ⟨σ₂, rot₂, hS₂, hχ₂, hs2_0, hother₂⟩ := exists_normalize_corner hS₁ f₂ k hck'
    let S₂ := (S₁.reorientFaces σ₂).rotateFaces rot₂
    let f₁'' : S₂.Face := f₁'; let f₂'' : S₂.Face := f₂
    have hs2_f1 : S₂.side f₁'' ⟨0, S₂.sides_pos f₁''⟩ = d₀ :=
      (hother₂ f₁' hff ⟨0, S₁.sides_pos f₁'⟩).trans hs1_0'
    obtain ⟨S', hg, hcl', hχ'⟩ := surgery_distinct_faces hS₂ hloop hff hs2_f1 hs2_0
    exact .inl ⟨S', hg, hcl', .inl (hχ'.trans (hχ₂.trans hχ₁))⟩

end FourSurgicalCases

/-! ### Universal Euler bound `χ ≤ 2` and Euler-nondecreasing component extraction -/

section EulerBound

private lemma loopless_of_deleteEdge {Γ : SerreGraph.{u, v}}
    (hloop : ∀ e : Γ.E, Γ.src e ≠ Γ.tgt e) (d₀ : Γ.E) :
    ∀ e : (Γ.deleteEdge d₀).E, (Γ.deleteEdge d₀).src e ≠ (Γ.deleteEdge d₀).tgt e :=
  fun e ↦ hloop e.1

private lemma loopless_of_deleteEdgeOn {Γ : SerreGraph.{u, v}}
    (hloop : ∀ e : Γ.E, Γ.src e ≠ Γ.tgt e) {d₀ : Γ.E} {P : Γ.V → Prop}
    (hP : ∀ e : Γ.E, Γ.toGeomEdge e ≠ Γ.toGeomEdge d₀ → P (Γ.src e)) :
    ∀ e : (Γ.deleteEdgeOn d₀ P hP).E,
      (Γ.deleteEdgeOn d₀ P hP).src e ≠ (Γ.deleteEdgeOn d₀ P hP).tgt e :=
  fun e h ↦ hloop e.1 (congrArg Subtype.val h)

private lemma loopless_of_inducedSubgraph {Γ : SerreGraph.{u, v}}
    (hloop : ∀ e : Γ.E, Γ.src e ≠ Γ.tgt e) {P : Γ.V → Prop}
    (hP : ∀ e : Γ.E, P (Γ.src e) → P (Γ.tgt e)) :
    ∀ e : (Γ.inducedSubgraph P hP).E,
      (Γ.inducedSubgraph P hP).src e ≠ (Γ.inducedSubgraph P hP).tgt e :=
  fun e h ↦ hloop e.1 (congrArg Subtype.val h)

/-- Universal Euler bound: every loopless closed polygonal surface model satisfies
`S.eulerChar ≤ 2`. -/
theorem IsClosed.eulerChar_le_two_of_loopless {S : SurfaceModel.{u, v, w}} (hS : S.IsClosed)
    (hloop : ∀ e : S.graph.E, S.graph.src e ≠ S.graph.tgt e) : S.eulerChar ≤ 2 := by
  suffices ∀ (m : ℕ) (M : SurfaceModel.{u, v, w}),
      Nat.card M.graph.GeomEdge = m → M.IsClosed →
      (∀ e : M.graph.E, M.graph.src e ≠ M.graph.tgt e) → M.eulerChar ≤ 2 from
    this _ S rfl hS hloop
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro M hm hM hMloop
    obtain ⟨d₀, _, _⟩ := M.instNontrivialE
    have hpos : 0 < m := by
      rw [← hm]; have _ : Nonempty M.graph.GeomEdge := ⟨M.graph.toGeomEdge d₀⟩; exact Nat.card_pos
    by_cases hm1 : m = 1
    · rw [hM.eulerChar_eq_two_of_card_geomEdge_eq_one hMloop (hm.trans hm1)]
    · rcases hM.exists_deleteEdge_surgery hMloop (by omega) d₀ with
        ⟨S', hg, hcl', hχ'⟩ | ⟨v₀, hP, S', -, hg, hcl', hχ'⟩ |
          ⟨P, hP, hQ, S₁, S₂, hg₁, hg₂, hcl₁, hcl₂, hχ12⟩
      · have hcard : Nat.card S'.graph.GeomEdge + 1 = m := by
          rw [hg, ← hm]; exact M.graph.natCard_geomEdge_deleteEdge d₀
        have hle := ih _ (by omega) S' rfl hcl' (hg ▸ loopless_of_deleteEdge hMloop d₀)
        rcases hχ' with h | h | h <;> omega
      · have hcard : Nat.card S'.graph.GeomEdge + 1 = m := by
          rw [hg, ← hm]; exact M.graph.natCard_geomEdge_deleteEdgeOn d₀ _ hP
        have hle := ih _ (by omega) S' rfl hcl' (hg ▸ loopless_of_deleteEdgeOn hMloop hP)
        omega
      · have hdel := M.graph.natCard_geomEdge_deleteEdge d₀
        have hadd := (M.graph.deleteEdge d₀).natCard_geomEdge_inducedSubgraph_add P hP hQ
        rw [← hg₁, ← hg₂] at hadd; rw [hm] at hdel
        have hle₁ := ih _ (by omega) S₁ rfl hcl₁
          (hg₁ ▸ loopless_of_inducedSubgraph (loopless_of_deleteEdge hMloop d₀) hP)
        have hle₂ := ih _ (by omega) S₂ rfl hcl₂
          (hg₂ ▸ loopless_of_inducedSubgraph (loopless_of_deleteEdge hMloop d₀) hQ)
        omega

/-- Deleting a geometric edge `{d₀, rev d₀}` from a loopless closed `SurfaceModel` `S` and choosing
any remaining dart `e_wit` of `S.graph.deleteEdge d₀` extracts a connected dart-closed component `P`
containing `src e_wit` supporting a closed `SurfaceModel` `S'` with `S.eulerChar ≤ S'.eulerChar`. -/
theorem IsClosed.exists_component_of_deleteEdge {S : SurfaceModel.{u, v, w}} (hS : S.IsClosed)
    (hloop : ∀ e : S.graph.E, S.graph.src e ≠ S.graph.tgt e) (d₀ : S.graph.E)
    (e_wit : (S.graph.deleteEdge d₀).E) :
    ∃ (P : (S.graph.deleteEdge d₀).V → Prop) (hP : ∀ e : (S.graph.deleteEdge d₀).E,
        P ((S.graph.deleteEdge d₀).src e) → P ((S.graph.deleteEdge d₀).tgt e))
      (S' : SurfaceModel.{u, v, w}), P ((S.graph.deleteEdge d₀).src e_wit) ∧
        S'.graph = (S.graph.deleteEdge d₀).inducedSubgraph P hP ∧
        S'.IsClosed ∧ S.eulerChar ≤ S'.eulerChar := by
  have hm : 2 ≤ Nat.card S.graph.GeomEdge := by
    have hdel := S.graph.natCard_geomEdge_deleteEdge d₀
    have _ : Finite (S.graph.deleteEdge d₀).GeomEdge :=
      Finite.of_surjective _ (S.graph.deleteEdge d₀).toGeomEdge_surjective
    have _ : Nonempty (S.graph.deleteEdge d₀).GeomEdge := ⟨(S.graph.deleteEdge d₀).toGeomEdge e_wit⟩
    have hpos : 0 < Nat.card (S.graph.deleteEdge d₀).GeomEdge := Nat.card_pos; omega
  rcases hS.exists_deleteEdge_surgery hloop hm d₀ with
    ⟨M, hg, hcl, hχ⟩ | ⟨v₀, hPv, M, -, hg, hcl, hχ⟩ |
      ⟨P, hP, hQ, S₁, S₂, hg₁, hg₂, hcl₁, hcl₂, hχ12⟩
  · let hPt : ∀ e : (S.graph.deleteEdge d₀).E, True → True := fun _ _ ↦ trivial
    let ψ₀ : ((S.graph.deleteEdge d₀).inducedSubgraph (fun _ ↦ True) hPt).Iso
        (S.graph.deleteEdge d₀) :=
      { equivV := ⟨Subtype.val, fun x ↦ ⟨x, trivial⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
        equivE := ⟨Subtype.val, fun e ↦ ⟨e, trivial⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
        map_src := fun _ ↦ rfl, map_rev := fun _ ↦ rfl }
    let ψ : ((S.graph.deleteEdge d₀).inducedSubgraph (fun _ ↦ True) hPt).Iso M.graph := hg.symm ▸ ψ₀
    refine ⟨fun _ ↦ True, hPt, M.transportGraph _ ψ, trivial, rfl,
      (transportGraph_isClosed_iff M _ ψ).mpr hcl, ?_⟩
    have htr := transportGraph_eulerChar M _ ψ; rcases hχ with h | h | h <;> omega
  · have hPt : ∀ e : (S.graph.deleteEdge d₀).E,
        (S.graph.deleteEdge d₀).src e ≠ v₀ → (S.graph.deleteEdge d₀).tgt e ≠ v₀ := fun e _ ↦ by
      have hne : S.graph.toGeomEdge (S.graph.rev e.1) ≠ S.graph.toGeomEdge d₀ := by
        rw [S.graph.toGeomEdge_rev]; exact e.2
      simpa [S.graph.src_rev] using hPv (S.graph.rev e.1) hne
    let ψ₀ : ((S.graph.deleteEdge d₀).inducedSubgraph (fun x ↦ x ≠ v₀) hPt).Iso
        (S.graph.deleteEdgeOn d₀ (fun x ↦ x ≠ v₀) hPv) :=
      { equivV := Equiv.refl _
        equivE := ⟨Subtype.val, fun e ↦ ⟨e, hPv e.1 e.2⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
        map_src := fun _ ↦ rfl, map_rev := fun _ ↦ rfl }
    let ψ : ((S.graph.deleteEdge d₀).inducedSubgraph (fun x ↦ x ≠ v₀) hPt).Iso M.graph :=
      hg.symm ▸ ψ₀
    refine ⟨fun x ↦ x ≠ v₀, hPt, M.transportGraph _ ψ, hPv e_wit.1 e_wit.2, rfl,
      (transportGraph_isClosed_iff M _ ψ).mpr hcl, ?_⟩
    have htr := transportGraph_eulerChar M _ ψ; omega
  · have hle₁ : S₁.eulerChar ≤ 2 := hcl₁.eulerChar_le_two_of_loopless
      (hg₁ ▸ loopless_of_inducedSubgraph (loopless_of_deleteEdge hloop d₀) hP)
    have hle₂ : S₂.eulerChar ≤ 2 := hcl₂.eulerChar_le_two_of_loopless
      (hg₂ ▸ loopless_of_inducedSubgraph (loopless_of_deleteEdge hloop d₀) hQ)
    by_cases hw : P ((S.graph.deleteEdge d₀).src e_wit)
    · exact ⟨P, hP, S₁, hw, hg₁, hcl₁, by omega⟩
    · exact ⟨fun x ↦ ¬ P x, hQ, S₂, hw, hg₂, hcl₂, by omega⟩

end EulerBound
end TauCeti.SurfaceModel
