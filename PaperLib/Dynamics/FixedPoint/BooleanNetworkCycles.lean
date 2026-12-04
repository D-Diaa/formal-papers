module

public import Mathlib.Algebra.GCDMonoid.Finset
public import PaperLib.Dynamics.FixedPoint.BooleanNetwork

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Digraph.Ear

/-!
# Cycle Structure, Subdivisions, and Product Dynamics of Boolean Networks

This module extends `PaperLib.Dynamics.FixedPoint.BooleanNetwork` with structural and periodic-orbit
theorems for Boolean networks and finite transformations:

* The ear-decomposition characterization of UFP-dynamic strongly connected digraphs.
* Invariance of UFP-dynamics under arc subdivision.
* The exact product formula for limit-cycle multiplicities of finite transformations, together with
  lower-bound and preservation lemmas for products of transformations.

## Main definitions

* `PaperLib.BooleanNetwork.subdivideArc`: subdivide a single directed arc `(a, b)` in a digraph.
* `PaperLib.BooleanNetwork.limitCycleCount`: the number `n_ℓ(f)` of limit cycles of length `ℓ`.
* `PaperLib.BooleanNetwork.prodTransform`: the coordinatewise product of a finite family of
  transformations.

## Main results

* `PaperLib.BooleanNetwork.isUFPDynamic_iff_not_isCycleDigraph`: a finite strongly connected
  digraph is UFP-dynamic if and only if it is not a cycle digraph.
* `PaperLib.BooleanNetwork.isUFPDynamic_subdivideArc_iff`: subdividing an arc preserves
  UFP-dynamics.
* `PaperLib.BooleanNetwork.product_periodic_count_eq`,
  `PaperLib.BooleanNetwork.two_copies_limit_cycles`,
  `PaperLib.BooleanNetwork.unique_copy_limit_cycles`: limit-cycle multiplicity identities and
  bounds for products of finite transformations.

## References

* J. Bang-Jensen, G. Gutin, *Digraphs: Theory, Algorithms and Applications*, 2nd ed., Springer,
  2009, Section 5.3. doi:10.1007/978-1-84800-998-1
* J. Demongeot, M. Noual, S. Sené, *Combinatorics of Boolean automata circuits dynamics*,
  Discrete Appl. Math. 160 (2012), 398–415. doi:10.1016/j.dam.2011.11.005
* K. Perrot, M. Noual, *Dynamics of Boolean networks*, in *Automata and Complexity*, Springer,
  2023.
-/

public section

namespace PaperLib.BooleanNetwork

open Function Relation

universe u v

/-! ### Strongly connected digraphs and UFP-dynamics -/

private theorem arrowWalk_vertices_len_and_endpoints {V : Type u} {Q : V → V → Type*} :
    ∀ {s t : V} (p : TauCeti.ArrowWalk Q s t),
      p.vertices.length = p.length + 1 ∧
      p.vertices[0]'(by simp [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]) = s ∧
      p.vertices[p.length]'(by
        have := p.vertices_eq_cons_map_target_arrows
        simp [this, p.length_arrows]) = t := by
  intro s t p
  have hcons := p.vertices_eq_cons_map_target_arrows
  have hlen : p.vertices.length = p.length + 1 := by
    rw [hcons, List.length_cons, List.length_map, p.length_arrows]
  have h0 : p.vertices[0]'(by omega) = s := by simp [hcons]
  have hlast : p.vertices[p.length]'(by omega) = t := by
    have hgl := p.vertices_getLast?
    rw [List.getLast?_eq_getElem?] at hgl
    have hidx : p.vertices.length - 1 = p.length := by omega
    simp only [hidx, List.getElem?_eq_getElem (by omega : p.length < p.vertices.length)] at hgl
    exact Option.some.inj hgl
  exact ⟨hlen, h0, hlast⟩

private def castArrow {V : Type u} {Q : V → V → Type*} {x₁ x₂ y₁ y₂ : V}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (e : Q x₂ y₂) : Q x₁ y₁ := by
  subst hx; subst hy; exact e

private theorem sigma_arrow_eq {V : Type u} {Q : V → V → Type*} {x₁ x₂ y₁ y₂ : V}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (e : Q x₂ y₂) :
    (⟨x₁, y₁, castArrow hx hy e⟩ : Σ x y, Q x y) = ⟨x₂, y₂, e⟩ := by
  subst hx; subst hy; rfl

private theorem arrowWalk_arrow_iff_consecutive {V : Type u} {Q : V → V → Type*} :
    ∀ {s t : V} (p : TauCeti.ArrowWalk Q s t),
      (∀ (a : Σ x y, Q x y), a ∈ p.arrows →
        ∃ (k : ℕ) (hk : k < p.length),
          a.1 = p.vertices[k]'(by
            have := (arrowWalk_vertices_len_and_endpoints p).1; omega) ∧
          a.2.1 = p.vertices[k + 1]'(by
            have := (arrowWalk_vertices_len_and_endpoints p).1; omega)) ∧
      (∀ (k : ℕ) (hk : k < p.length),
        ∃ e : Q (p.vertices[k]'(by
          have := (arrowWalk_vertices_len_and_endpoints p).1; omega))
          (p.vertices[k + 1]'(by
            have := (arrowWalk_vertices_len_and_endpoints p).1; omega)),
          (⟨_, _, e⟩ : Σ x y, Q x y) ∈ p.arrows) := by
  intro s t p
  let _ : Quiver V := ⟨Q⟩
  induction p with
  | nil =>
    refine ⟨fun _ h ↦ by simp at h, fun k hk ↦ by simp at hk⟩
  | @cons y z q e ih =>
    have hq_len := (arrowWalk_vertices_len_and_endpoints q).1
    have hq_last := (arrowWalk_vertices_len_and_endpoints q).2.2
    have hcons_v : TauCeti.ArrowWalk.vertices (Q := Q) (TauCeti.ArrowWalk.cons q e) =
        TauCeti.ArrowWalk.vertices (Q := Q) q ++ [z] := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
    constructor
    · intro a ha
      rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · obtain ⟨k, hk, h1, h2⟩ := ih.1 a ha
        have hk1 : k < (TauCeti.ArrowWalk.vertices (Q := Q) q).length := by rw [hq_len]; omega
        have hk2 : k + 1 < (TauCeti.ArrowWalk.vertices (Q := Q) q).length := by rw [hq_len]; omega
        refine ⟨k, Nat.lt_succ_of_lt hk, ?_, ?_⟩
        · simpa [hcons_v, List.getElem_append_left hk1] using h1
        · simpa [hcons_v, List.getElem_append_left hk2] using h2
      · refine ⟨TauCeti.ArrowWalk.length (Q := Q) q, Nat.lt_succ_self _, ?_, ?_⟩
        · simpa [hcons_v, List.getElem_append_left
            (by rw [hq_len]; omega : TauCeti.ArrowWalk.length (Q := Q) q <
              (TauCeti.ArrowWalk.vertices (Q := Q) q).length), hq_len] using hq_last.symm
        · simp [hcons_v, hq_len]
    · intro k hk
      have hlist_get : ∀ {L₁ L₂ : List V} (h : L₁ = L₂) (i : ℕ) (hi : i < L₁.length),
          L₁[i]'hi = L₂[i]'(h ▸ hi) := by
        intro L₁ L₂ h i hi; subst h; rfl
      by_cases hlt : k < TauCeti.ArrowWalk.length (Q := Q) q
      · obtain ⟨e', he'⟩ := ih.2 k hlt
        have h1 : (TauCeti.ArrowWalk.vertices (Q := Q) (TauCeti.ArrowWalk.cons q e))[k]'(by
            rw [hcons_v, List.length_append, List.length_singleton, hq_len]; omega) =
            (TauCeti.ArrowWalk.vertices (Q := Q) q)[k]'(by rw [hq_len]; omega) := by
          rw [hlist_get hcons_v, List.getElem_append_left (by rw [hq_len]; omega)]
        have h2 : (TauCeti.ArrowWalk.vertices (Q := Q) (TauCeti.ArrowWalk.cons q e))[k + 1]'(by
            rw [hcons_v, List.length_append, List.length_singleton, hq_len]; omega) =
            (TauCeti.ArrowWalk.vertices (Q := Q) q)[k + 1]'(by rw [hq_len]; omega) := by
          rw [hlist_get hcons_v, List.getElem_append_left (by rw [hq_len]; omega)]
        refine ⟨castArrow h1 h2 e', ?_⟩
        let a : Σ x y, Q x y := ⟨_, _, castArrow h1 h2 e'⟩
        have hmem_q : a ∈ TauCeti.ArrowWalk.arrows (Q := Q) q := by
          change (⟨_, _, castArrow h1 h2 e'⟩ : Σ x y, Q x y) ∈ _
          rw [sigma_arrow_eq h1 h2 e']; exact he'
        have hcons_arr : ∀ a' : Σ x y, Q x y,
            a' ∈ TauCeti.ArrowWalk.arrows (Q := Q) (TauCeti.ArrowWalk.cons q e) ↔
              a' ∈ TauCeti.ArrowWalk.arrows (Q := Q) q ++ [⟨y, z, e⟩] := fun a' ↦ by
          rw [TauCeti.ArrowWalk.arrows_cons]
        exact (hcons_arr a).2 (List.mem_append_left _ hmem_q)
      · have hk_eq : k = TauCeti.ArrowWalk.length (Q := Q) q := by
          have hk_lt : k < TauCeti.ArrowWalk.length (Q := Q) q + 1 := hk
          omega
        subst hk_eq
        have h1 : (TauCeti.ArrowWalk.vertices (Q := Q) (TauCeti.ArrowWalk.cons q e))[
            TauCeti.ArrowWalk.length (Q := Q) q]'(by
              rw [hcons_v, List.length_append, List.length_singleton, hq_len]; omega) = y := by
          rw [hlist_get hcons_v, List.getElem_append_left (by rw [hq_len]; omega)]
          exact hq_last
        have h2 : (TauCeti.ArrowWalk.vertices (Q := Q) (TauCeti.ArrowWalk.cons q e))[
            TauCeti.ArrowWalk.length (Q := Q) q + 1]'(by
              rw [hcons_v, List.length_append, List.length_singleton, hq_len]; omega) = z := by
          simp [hcons_v, hq_len]
        refine ⟨castArrow h1 h2 e, ?_⟩
        let a : Σ x y, Q x y := ⟨_, _, castArrow h1 h2 e⟩
        have hmem_e : a ∈ [⟨y, z, e⟩] := by
          change (⟨_, _, castArrow h1 h2 e⟩ : Σ x y, Q x y) ∈ _
          rw [sigma_arrow_eq h1 h2 e]; exact List.mem_singleton_self _
        have hcons_arr : ∀ a' : Σ x y, Q x y,
            a' ∈ TauCeti.ArrowWalk.arrows (Q := Q) (TauCeti.ArrowWalk.cons q e) ↔
              a' ∈ TauCeti.ArrowWalk.arrows (Q := Q) q ++ [⟨y, z, e⟩] := fun a' ↦ by
          rw [TauCeti.ArrowWalk.arrows_cons]
        exact (hcons_arr a).2 (List.mem_append_right _ hmem_e)

private theorem isCycleDigraph_of_cycle_walk_eq_top {V : Type u} {G : Digraph V} {v₀ : V}
    (c : TauCeti.ArrowWalk G.AdjHom v₀ v₀) (hc : c.IsCycle)
    (htop : c.toSubnetwork = (⊤ : G.toNetwork.Subnetwork)) : IsCycleDigraph G := by
  have hlen := (arrowWalk_vertices_len_and_endpoints c).1
  have h0 := (arrowWalk_vertices_len_and_endpoints c).2.1
  have hlast := (arrowWalk_vertices_len_and_endpoints c).2.2
  let ℓ := c.length
  have hℓ : 0 < ℓ := ((TauCeti.ArrowWalk.isCycle_def c).1 hc).1
  let a : Fin ℓ → V := fun i ↦ c.vertices[i.val]'(by omega)
  have ha_inj : Function.Injective a := by
    intro i j hij
    have htail_len : c.vertices.tail.length = ℓ := by rw [List.length_tail, hlen]; simp [ℓ]
    have htail_get : ∀ (k : ℕ) (hk : k < ℓ),
        c.vertices.tail[k]'(by omega) = c.vertices[k + 1]'(by omega) := fun k hk ↦
      List.getElem_tail (by omega)
    have hnodup : c.vertices.tail.Nodup := ((TauCeti.ArrowWalk.isCycle_def c).1 hc).2
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (hi.trans hj.symm)
    · exfalso
      have h1 : c.vertices.tail[ℓ - 1]'(by omega) = c.vertices.tail[j.val - 1]'(by omega) := by
        rw [htail_get (ℓ - 1) (by omega), htail_get (j.val - 1) (by omega)]
        have hl1 : ℓ - 1 + 1 = ℓ := by omega
        have hj1 : j.val - 1 + 1 = j.val := by omega
        have hL : c.vertices[ℓ - 1 + 1]'(by omega) = v₀ := by
          simpa only [hl1] using hlast
        have hR : c.vertices[j.val - 1 + 1]'(by omega) = a j := by
          dsimp only [a]; congr 1
        have h0' : a i = v₀ := by simp [a, hi, h0]
        rw [hL, hR, ← h0', hij]
      have := (List.Nodup.getElem_inj_iff hnodup).1 h1
      have := j.isLt; omega
    · exfalso
      have h1 : c.vertices.tail[i.val - 1]'(by omega) = c.vertices.tail[ℓ - 1]'(by omega) := by
        rw [htail_get (i.val - 1) (by omega), htail_get (ℓ - 1) (by omega)]
        have hl1 : ℓ - 1 + 1 = ℓ := by omega
        have hi1 : i.val - 1 + 1 = i.val := by omega
        have hL : c.vertices[i.val - 1 + 1]'(by omega) = a i := by
          dsimp only [a]; congr 1
        have hR : c.vertices[ℓ - 1 + 1]'(by omega) = v₀ := by
          simpa only [hl1] using hlast
        have h0' : a j = v₀ := by simp [a, hj, h0]
        rw [hL, hR, ← h0', ← hij]
      have := (List.Nodup.getElem_inj_iff hnodup).1 h1
      have := i.isLt; omega
    · have h1 : c.vertices.tail[i.val - 1]'(by omega) = c.vertices.tail[j.val - 1]'(by omega) := by
        rw [htail_get (i.val - 1) (by omega), htail_get (j.val - 1) (by omega)]
        simp only [Nat.sub_add_cancel (by omega : 1 ≤ i.val), Nat.sub_add_cancel (by omega : 1 ≤
          j.val)]
        exact hij
      have := (List.Nodup.getElem_inj_iff hnodup).1 h1
      exact Fin.ext (by omega)
  have ha_surj : Function.Surjective a := by
    intro v
    have hv : v ∈ (TauCeti.ArrowWalk.toSubnetwork (N := G.toNetwork) c).vertexSet := by
      have : (TauCeti.ArrowWalk.toSubnetwork (N := G.toNetwork) c) = G.toNetwork.fullSubnetwork :=
        htop
      rw [this, TauCeti.Network.Subnetwork.vertexSet_full]; exact Set.mem_univ _
    have hv' : v ∈ c.vertices := by
      simpa [TauCeti.ArrowWalk.toSubnetwork_vertexSet] using hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv'
    by_cases hkl : k = ℓ
    · refine ⟨⟨0, hℓ⟩, ?_⟩
      have h0' : a ⟨0, hℓ⟩ = v₀ := h0
      have hk' : c.vertices[k]'hk = v₀ := by simpa only [hkl] using hlast
      exact h0'.trans hk'.symm
    · exact ⟨⟨k, by omega⟩, rfl⟩
  refine ⟨ℓ, a, hℓ, ⟨ha_inj, ha_surj⟩, fun i j ↦ ?_⟩
  have hcons := arrowWalk_arrow_iff_consecutive c
  constructor
  · intro hadj
    have hmem : (⟨a i, a j, ⟨hadj⟩⟩ : Σ x y, G.AdjHom x y) ∈
        (TauCeti.ArrowWalk.toSubnetwork (N := G.toNetwork) c).arrowSet := by
      have : (TauCeti.ArrowWalk.toSubnetwork (N := G.toNetwork) c) = G.toNetwork.fullSubnetwork :=
        htop
      rw [this, TauCeti.Network.Subnetwork.arrowSet_full]; exact Set.mem_univ _
    have hmem' : (⟨a i, a j, ⟨hadj⟩⟩ : Σ x y, G.AdjHom x y) ∈ c.arrows := by
      simpa [TauCeti.ArrowWalk.toSubnetwork_arrowSet] using hmem
    obtain ⟨k, hk, h1, h2⟩ := hcons.1 _ hmem'
    have hik : i = ⟨k, hk⟩ := ha_inj h1
    have hi_val : i.val = k := congrArg Fin.val hik
    have hnext : c.vertices[k + 1]'(by omega) = a ⟨(k + 1) % ℓ, Nat.mod_lt _ hℓ⟩ := by
      by_cases hkl : k + 1 = ℓ
      · have hL : c.vertices[k + 1]'(by omega) = v₀ := by simpa only [hkl] using hlast
        have hR : a ⟨(k + 1) % ℓ, Nat.mod_lt _ hℓ⟩ = v₀ := by
          have : (⟨(k + 1) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = ⟨0, hℓ⟩ := Fin.ext (by simp [hkl])
          rw [this]; exact h0
        exact hL.trans hR.symm
      · have hR : (⟨(k + 1) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = ⟨k + 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hR]
    rw [hnext] at h2
    have hj_eq := ha_inj h2
    simpa [hi_val] using congrArg Fin.val hj_eq
  · intro hj
    obtain ⟨e, _⟩ := hcons.2 i.val i.isLt
    have hadj : G.Adj (a i) (c.vertices[i.val + 1]'(by omega)) := e.down
    have hnext : c.vertices[i.val + 1]'(by omega) = a j := by
      have hj' : j = ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ := Fin.ext hj
      rw [hj']
      by_cases hkl : i.val + 1 = ℓ
      · have hL : c.vertices[i.val + 1]'(by omega) = v₀ := by simpa only [hkl] using hlast
        have hR : a ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ = v₀ := by
          have : (⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = ⟨0, hℓ⟩ := Fin.ext (by simp [hkl])
          rw [this]; exact h0
        exact hL.trans hR.symm
      · have hR : (⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = ⟨i.val + 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hR]
    rwa [hnext] at hadj

private theorem list_map_nodup_eq {α β : Type*} {L : List α} {f : α → β} (hnd : (L.map f).Nodup)
    {x y : α} (hx : x ∈ L) (hy : y ∈ L) (hxy : f x = f y) : x = y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
  have hmap : (L.map f)[i]'(by simp [hi]) = (L.map f)[j]'(by simp [hj]) := by simpa using hxy
  have hij : i = j := (List.Nodup.getElem_inj_iff hnd).1 hmap
  subst hij; rfl

/-- A finite strongly connected digraph is UFP-dynamic if and only if it is not a cycle digraph. -/
theorem isUFPDynamic_iff_not_isCycleDigraph {V : Type u} [Finite V] {G : Digraph V}
    (hSC : IsStronglyConnected G) : IsUFPDynamic G ↔ ¬ IsCycleDigraph G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · rintro hUFP ⟨ℓ, a, hℓ, hbij, hadj⟩
    obtain ⟨f, hf, x₀, hx₀, huniq⟩ := hUFP
    have hC : IsChordlessCycle G ℓ a := ⟨hℓ, hbij.1, hadj⟩
    have hrange : Set.range a = Set.univ := Set.range_eq_univ.2 hbij.2
    have hctx : IsContextSet G ∅ (Set.range a) := ⟨Set.empty_disjoint _, fun _ _ _ hnot _ ↦
      False.elim (hnot (hrange ▸ trivial))⟩
    let z0 : (∅ : Set V) → Bool := fun w ↦ False.elim w.2
    have hz0 : IsFixedBy f z0 := fun _ _ w ↦ False.elim w.2
    have hnot_ac : ¬ IsAcyclicContext f a z0 := by
      rintro ⟨i, β, hβ⟩
      have hadj_i : G.Adj (a (finPred hℓ i)) (a i) := (hadj _ _).2 (finPred_succ_mod hℓ i).symm
      rw [← hf] at hadj_i
      obtain ⟨x, y, -, hne⟩ := hadj_i
      exact hne ((hβ x (fun w ↦ False.elim w.2)).trans (hβ y (fun w ↦ False.elim w.2)).symm)
    rcases (context_trichotomy hf hC hctx z0).1 with hac | hpos | hneg
    · exact hnot_ac hac
    · obtain ⟨z₁, z₂, hne, -, -, hfix1, hfix2, -⟩ := positiveContext_two_fixed hC hctx hz0 hpos
      let x₁ : V → Bool := fun w ↦ z₁ ⟨w, Or.inr (hrange ▸ trivial)⟩
      let x₂ : V → Bool := fun w ↦ z₂ ⟨w, Or.inr (hrange ▸ trivial)⟩
      have hx₁ : f x₁ = x₁ := funext fun w ↦
        hfix1 x₁ (fun u ↦ by simp [x₁]) ⟨w, Or.inr (hrange ▸ trivial)⟩
      have hx₂ : f x₂ = x₂ := funext fun w ↦
        hfix2 x₂ (fun u ↦ by simp [x₂]) ⟨w, Or.inr (hrange ▸ trivial)⟩
      have h12 : x₁ = x₂ := (huniq x₁ hx₁).trans (huniq x₂ hx₂).symm
      apply hne
      funext w
      rcases w.2 with hw | hw
      · exact False.elim hw
      · exact congrFun h12 w.1
    · obtain ⟨hno, -⟩ := negativeContext_period hC hctx hz0 hneg
      apply hno
      refine ⟨fun w ↦ x₀ w.1, fun w ↦ False.elim w.2, fun x hx w ↦ ?_⟩
      have hxx : x = x₀ := funext fun u ↦ hx ⟨u, Or.inr (hrange ▸ trivial)⟩
      subst hxx; exact congrFun hx₀ w.1
  · intro hnotCyc
    by_cases hneV : Nonempty V
    · obtain ⟨E⟩ := (Digraph.forall_reflTransGen_iff_nonempty_earDecomposition (D := G)).1 hSC
      by_cases hlen0 : E.length = 0
      · obtain ⟨hsub, hbot⟩ := (Digraph.earDecomposition_length_eq_zero_iff E).1 hlen0
        refine ⟨fun _ _ ↦ false, (mem_networksOver_iff G _).2 fun u w ↦ ?_,
          zeroConfig V, rfl, fun x hx ↦ hx.symm⟩
        rw [hbot]; exact ⟨fun ⟨_, _, _, h⟩ ↦ h rfl, False.elim⟩
      · by_cases hlen1 : E.length = 1
        · exfalso; apply hnotCyc
          obtain ⟨C, -, -, hst⟩ := E.exists_closedEar_zero (by omega)
          have htop : C.walk.toSubnetwork = (⊤ : G.toNetwork.Subnetwork) := by
            rw [← hst]; exact (congrArg E.stage (Fin.ext hlen1.symm)).trans E.stage_last
          exact isCycleDigraph_of_cycle_walk_eq_top C.walk C.isCycle htop
        · have hlen2 : 2 ≤ E.length := by omega
          let k : Fin E.length := ⟨E.length - 1, by omega⟩
          let H := E.stage k.castSucc
          let P := E.ear k
          have hH_sc := E.isStronglyConnected_stage k.castSucc
          have hP_top : P.adjoin = (⊤ : G.toNetwork.Subnetwork) := by
            have hksucc : k.succ = Fin.last E.length := Fin.ext (by simp [k]; omega)
            rw [← E.stage_succ, hksucc, E.stage_last]
          have hH_arrow_ne : H.arrowSet.Nonempty := by
            obtain ⟨arr, harr⟩ := (E.ear ⟨0, by omega⟩).nonempty_toSubnetwork_arrowSet
            have hle : (E.ear ⟨0, by omega⟩).toSubnetwork ≤ H :=
              (E.ear_toSubnetwork_le_stage_succ ⟨0, by omega⟩).trans
                (E.monotone_stage (Fin.mk_le_mk.2 (by simp [k]; omega)))
            exact ⟨arr, hle.2 harr⟩
          have hH_in_ne : ∀ v ∈ H.vertexSet, ∃ (u : V) (h : G.Adj u v),
              (⟨u, v, ⟨h⟩⟩ : Σ x y, G.AdjHom x y) ∈ H.arrowSet := by
            intro v hv
            obtain ⟨⟨a₀, b₀, e₀⟩, he₀⟩ := hH_arrow_ne
            have hb₀ : b₀ ∈ H.vertexSet := H.target_mem ⟨a₀, b₀, e₀⟩ he₀
            by_cases hvb : v = b₀
            · subst hvb; exact ⟨a₀, e₀.down, he₀⟩
            · obtain ⟨q⟩ := hH_sc ⟨b₀, hb₀⟩ ⟨v, hv⟩
              cases q with
              | nil => exact (hvb rfl).elim
              | @cons z _ _ e' => exact ⟨z.1, e'.1.down, e'.2⟩
          have hear_data : ∃ (a b c : V) (p : TauCeti.ArrowWalk G.AdjHom a c) (e : G.AdjHom c b),
              a ∈ H.vertexSet ∧ b ∈ H.vertexSet ∧
              (⟨c, b, e⟩ : Σ x y, G.AdjHom x y) ∉ H.arrowSet ∧
              (∀ arr ∈ p.arrows, arr.2.1 ∉ H.vertexSet ∧
                ∀ u', G.Adj u' arr.2.1 → u' = arr.1) := by
            have from_walk : ∀ {s t : V} (w : TauCeti.ArrowWalk G.AdjHom s t),
                0 < w.length → w.vertices.tail.Nodup →
                s ∈ H.vertexSet → t ∈ H.vertexSet →
                w.toSubnetwork = P.toSubnetwork →
                (∀ arr ∈ w.arrows, arr ∉ H.arrowSet) →
                (∀ x ∈ w.vertices, x ∈ H.vertexSet → x = s ∨ x = t) →
                (s ≠ t → w.vertices.Nodup) →
                ∃ (a b c : V) (p : TauCeti.ArrowWalk G.AdjHom a c) (e : G.AdjHom c b),
                  a ∈ H.vertexSet ∧ b ∈ H.vertexSet ∧
                  (⟨c, b, e⟩ : Σ x y, G.AdjHom x y) ∉ H.arrowSet ∧
                  (∀ arr ∈ p.arrows, arr.2.1 ∉ H.vertexSet ∧
                    ∀ u', G.Adj u' arr.2.1 → u' = arr.1) := by
              intro s t w hlen hw_nodup hs ht hw_sub hnot_H hmem_H hst_nodup
              cases w with
              | nil => simp at hlen
              | @cons c _ p e =>
                let _ : Quiver V := ⟨G.AdjHom⟩
                let w' : TauCeti.ArrowWalk G.AdjHom s t := TauCeti.ArrowWalk.cons p e
                refine ⟨s, t, c, p, e, hs, ht, hnot_H _ (by simp [TauCeti.ArrowWalk.arrows_cons]),
                  fun arr harr ↦ ?_⟩
                have harr_w : arr ∈ w'.arrows := by
                  simp [w', TauCeti.ArrowWalk.arrows_cons, harr]
                have htail_eq : w'.vertices.tail = p.vertices.tail ++ [t] := by
                  have hne_p : p.vertices ≠ [] := by
                    intro h; have := (arrowWalk_vertices_len_and_endpoints p).1; simp [h] at this
                  rw [show w'.vertices = p.vertices ++ [t] from by
                    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append],
                    List.tail_append_of_ne_nil hne_p]
                have hv_tail_p : arr.2.1 ∈ p.vertices.tail := by
                  rw [← TauCeti.ArrowWalk.map_target_arrows]
                  exact List.mem_map_of_mem harr
                have hv_notH : arr.2.1 ∉ H.vertexSet := by
                  intro hvH
                  have hv_w : arr.2.1 ∈ w'.vertices := by
                    have := List.mem_of_mem_tail hv_tail_p
                    rw [show w'.vertices = p.vertices ++ [t] from by
                      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append], List.mem_append]
                    exact Or.inl this
                  rcases hmem_H _ hv_w hvH with hvs | hvt
                  · by_cases hst : s = t
                    · rw [hst] at hvs; subst hvs
                      rw [htail_eq, List.nodup_append] at hw_nodup
                      exact hw_nodup.2.2 _ hv_tail_p _ (List.mem_singleton_self _) rfl
                    · have hnd := hst_nodup hst
                      have hhead : w'.vertices = s :: w'.vertices.tail := by
                        rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows,
                          TauCeti.ArrowWalk.map_target_arrows, List.tail_cons]
                      rw [hhead, List.nodup_cons] at hnd
                      have hmem_t : arr.2.1 ∈ w'.vertices.tail := by
                        rw [htail_eq, List.mem_append]; exact Or.inl hv_tail_p
                      rw [hvs] at hmem_t
                      exact hnd.1 hmem_t
                  · subst hvt
                    rw [htail_eq, List.nodup_append] at hw_nodup
                    exact hw_nodup.2.2 _ hv_tail_p _ (List.mem_singleton_self _) rfl
                refine ⟨hv_notH, fun u' hu' ↦ ?_⟩
                have hmem_top : (⟨u', arr.2.1, ⟨hu'⟩⟩ : Σ x y, G.AdjHom x y) ∈
                    (⊤ : G.toNetwork.Subnetwork).arrowSet := by
                  change _ ∈ G.toNetwork.fullSubnetwork.arrowSet
                  rw [TauCeti.Network.Subnetwork.arrowSet_full]; exact Set.mem_univ _
                rw [← hP_top, TauCeti.Network.Ear.adjoin_arrowSet, ← hw_sub,
                  Set.mem_union] at hmem_top
                rcases hmem_top with hH' | hw'
                · exact (hv_notH (H.target_mem ⟨u', arr.2.1, ⟨hu'⟩⟩ hH')).elim
                · have hmap_nd : (w'.arrows.map (fun x ↦ x.2.1)).Nodup := by
                    rwa [TauCeti.ArrowWalk.map_target_arrows]
                  have hw'' : (⟨u', arr.2.1, ⟨hu'⟩⟩ : Σ x y, G.AdjHom x y) ∈ w'.arrows := by
                    simpa [w', TauCeti.ArrowWalk.toSubnetwork_arrowSet] using hw'
                  have heq := list_map_nodup_eq hmap_nd hw'' harr_w rfl
                  exact congrArg (fun x ↦ x.1) heq
            cases hP : P with
            | «open» O =>
              exact from_walk O.walk O.length_pos ((TauCeti.ArrowWalk.isPath_def _).1 O.isPath).tail
                O.source_mem O.target_mem (by simp [hP]) O.arrows_notMem
                (fun x hx hxH ↦ (O.mem_toSubnetwork_vertexSet_and_mem_iff x).1
                  ⟨by simpa [TauCeti.ArrowWalk.toSubnetwork_vertexSet] using hx, hxH⟩)
                (fun _ ↦ (TauCeti.ArrowWalk.isPath_def _).1 O.isPath)
            | closed C =>
              exact from_walk C.walk C.length_pos ((TauCeti.ArrowWalk.isCycle_def _).1 C.isCycle).2
                C.base_mem C.base_mem (by simp [hP]) C.arrows_notMem
                (fun x hx hxH ↦ Or.inl (C.eq_base_of_mem x hx hxH))
                (fun h ↦ (h rfl).elim)
          obtain ⟨a, b, c, p, e, haH, hbH, hcb_notH, hp_arrows⟩ := hear_data
          obtain ⟨u₀, hu₀_adj, hu₀_H⟩ := hH_in_ne b hbH
          have hu₀_ne_c : u₀ ≠ c := fun h ↦ hcb_notH (by subst h; exact hu₀_H)
          have hSC_in : ∀ v : V, ∃ u : V, G.Adj u v := by
            intro v
            by_cases hvb : v = b
            · subst hvb; exact ⟨u₀, hu₀_adj⟩
            · have hreach := hSC b v
              cases hreach with
              | refl => exact (hvb rfl).elim
              | tail _ huv => exact ⟨_, huv⟩
          let f : (V → Bool) → (V → Bool) := fun x v ↦
            if v = b then !x c && decide (∀ u, G.Adj u b → u ≠ c → x u = true)
            else decide (∀ u, G.Adj u v → x u = true)
          refine ⟨f, (mem_networksOver_iff G f).2 fun u v ↦ ?_, zeroConfig V, ?_, ?_⟩
          · rw [dependsEssentially_iff_flipAt]
            constructor
            · rintro ⟨x, hne⟩
              by_contra hnot
              apply hne
              dsimp only [f]
              by_cases hvb : v = b
              · subst v
                have huc : u ≠ c := fun h ↦ hnot (h ▸ e.down)
                simp only [↓reduceIte, flipAt_ne _ huc.symm]
                congr 1; apply decide_eq_decide.2
                exact ⟨fun h w hw hwc ↦ by
                  have hwu : w ≠ u := fun heq ↦ hnot (heq ▸ hw)
                  simpa [flipAt_ne _ hwu] using h w hw hwc,
                  fun h w hw hwc ↦ by
                  have hwu : w ≠ u := fun heq ↦ hnot (heq ▸ hw)
                  simpa [flipAt_ne _ hwu] using h w hw hwc⟩
              · simp only [hvb, ↓reduceIte]
                apply decide_eq_decide.2
                exact ⟨fun h w hw ↦ by
                  have hwu : w ≠ u := fun heq ↦ hnot (heq ▸ hw)
                  simpa [flipAt_ne _ hwu] using h w hw,
                  fun h w hw ↦ by
                  have hwu : w ≠ u := fun heq ↦ hnot (heq ▸ hw)
                  simpa [flipAt_ne _ hwu] using h w hw⟩
            · intro hadj
              by_cases hvb : v = b
              · subst v
                refine ⟨flipAt (fun _ ↦ true) c, ?_⟩
                by_cases huc : u = c
                · subst u
                  have h1 : f (flipAt (fun _ ↦ true) c) b = true := by
                    simp only [f, ↓reduceIte, flipAt_self, Bool.not_not, Bool.true_and,
                      decide_eq_true_eq]
                    intro w _ hwc; exact flipAt_ne _ hwc
                  have h2 : f (flipAt (flipAt (fun _ ↦ true) c) c) b = false := by
                    simp only [f, ↓reduceIte, flipAt_flipAt, Bool.not_true, Bool.false_and]
                  rw [h1, h2]; decide
                · have h1 : f (flipAt (fun _ ↦ true) c) b = true := by
                    simp only [f, ↓reduceIte, flipAt_self, Bool.not_not, Bool.true_and,
                      decide_eq_true_eq]
                    intro w _ hwc; exact flipAt_ne _ hwc
                  have h2 : f (flipAt (flipAt (fun _ ↦ true) c) u) b = false := by
                    simp only [f, ↓reduceIte, flipAt_ne _ (Ne.symm huc), flipAt_self,
                      Bool.not_not, Bool.true_and]
                    rw [decide_eq_false_iff_not]; push Not
                    exact ⟨u, hadj, huc, by simp [flipAt_self, flipAt_ne _ huc]⟩
                  rw [h1, h2]; decide
              · refine ⟨fun _ ↦ true, ?_⟩
                have h1 : f (fun _ ↦ true) v = true := by simp [f, hvb]
                have h2 : f (flipAt (fun _ ↦ true) u) v = false := by
                  simp only [f, hvb, ↓reduceIte]
                  rw [decide_eq_false_iff_not]; push Not
                  exact ⟨u, hadj, by simp [flipAt_self]⟩
                rw [h1, h2]; decide
          · funext v
            dsimp only [f]
            by_cases hvb : v = b
            · subst v
              have hnot : ¬ (∀ u, G.Adj u b → u ≠ c → zeroConfig V u = true) := by
                push Not; exact ⟨u₀, hu₀_adj, hu₀_ne_c, by simp [zeroConfig_apply]⟩
              simp only [↓reduceIte]
              change (!false && decide (∀ u, G.Adj u b → u ≠ c → zeroConfig V u = true)) = false
              rw [Bool.not_false, Bool.true_and, decide_eq_false_iff_not]
              exact hnot
            · have hnot : ¬ (∀ u, G.Adj u v → zeroConfig V u = true) := by
                push Not; obtain ⟨u, hu⟩ := hSC_in v; exact ⟨u, hu, by simp [zeroConfig_apply]⟩
              simp only [hvb, ↓reduceIte]
              change decide (∀ u, G.Adj u v → zeroConfig V u = true) = false
              rw [decide_eq_false_iff_not]
              exact hnot
          · intro x hx
            have hxb : x b = false := by
              by_cases hxa : x a = false
              · obtain ⟨q⟩ := hH_sc ⟨a, haH⟩ ⟨b, hbH⟩
                have hwalk : ∀ {s t : ↥H.vertexSet} (q : TauCeti.ArrowWalk H.Hom s t),
                    x s.1 = false → x t.1 = false := by
                  intro s t q
                  induction q with
                  | nil => exact id
                  | @cons y z _ e' ih =>
                    intro hxs
                    have hy : x y.1 = false := ih hxs
                    have hfz : x z.1 = f x z.1 := (congrFun hx z.1).symm
                    rw [hfz]; dsimp only [f]
                    by_cases hzb : z.1 = b
                    · have hyc : y.1 ≠ c := fun h ↦ hcb_notH (by
                        have heq : (⟨y.1, z.1, e'.1⟩ : Σ p q, G.AdjHom p q) = ⟨c, b, e⟩ := by
                          rcases e with ⟨_⟩; rcases e' with ⟨⟨_⟩, _⟩; subst h; subst hzb; rfl
                        exact heq ▸ e'.2)
                      simp only [hzb, ↓reduceIte, Bool.and_eq_false_iff, decide_eq_false_iff_not,
                        not_forall]
                      right; exact ⟨y.1, hzb ▸ e'.1.down, hyc, by simp [hy]⟩
                    · simp only [hzb, ↓reduceIte, decide_eq_false_iff_not, not_forall]
                      exact ⟨y.1, e'.1.down, by simp [hy]⟩
                exact hwalk q hxa
              · have hxa_t : x a = true := by cases h : x a <;> simp_all
                have hxc : x c = true := by
                  have hpath : ∀ {s t : V} (q : TauCeti.ArrowWalk G.AdjHom s t),
                      (∀ arr ∈ q.arrows, arr ∈ p.arrows) → x s = true → x t = true := by
                    intro s t q
                    induction q with
                    | nil => intro _ h; exact h
                    | @cons y z q' e' ih =>
                      intro hsub hxs
                      have hy : x y = true :=
                        ih (fun arr ha ↦ hsub arr (by simp [TauCeti.ArrowWalk.arrows_cons, ha])) hxs
                      have hm := hp_arrows ⟨y, z, e'⟩
                        (hsub _ (by simp [TauCeti.ArrowWalk.arrows_cons]))
                      have hzb : z ≠ b := fun h ↦ hm.1 (h ▸ hbH)
                      have hfz : x z = f x z := (congrFun hx z).symm
                      rw [hfz]; simp only [f, hzb, ↓reduceIte, decide_eq_true_eq]
                      intro u' hu'
                      rw [hm.2 u' hu']; exact hy
                  exact hpath p (fun _ h ↦ h) hxa_t
                have hfb : x b = f x b := (congrFun hx b).symm
                rw [hfb]; simp [f, hxc]
            funext v
            have hprop : ∀ u w, G.Adj u w → x u = false → x w = false := by
              intro u w huw hxu
              by_cases hwb : w = b
              · exact hwb ▸ hxb
              · have hfw : x w = f x w := (congrFun hx w).symm
                rw [hfw]; simp only [f, hwb, ↓reduceIte, decide_eq_false_iff_not, not_forall]
                exact ⟨u, huw, by simp [hxu]⟩
            have hwalk_v : ∀ w, ReflTransGen G.Adj b w → x w = false := by
              intro w hw
              induction hw with
              | refl => exact hxb
              | tail _ h ih => exact hprop _ _ h ih
            exact hwalk_v v (hSC b v)
    · have : IsEmpty V := not_nonempty_iff.1 hneV
      refine ⟨fun x ↦ x, (mem_networksOver_iff G _).2 fun u ↦ isEmptyElim u,
        zeroConfig V, rfl, fun x _ ↦ funext fun u ↦ isEmptyElim u⟩

/-! ### Arc subdivision and UFP-dynamics -/

/-- Subdivide the directed arc `(a, b)` in `G` by removing `(a, b)` and inserting a fresh vertex
`none` with arcs `some a → none` and `none → some b`. -/
def subdivideArc {V : Type u} (G : Digraph V) (a b : V) : Digraph (Option V) where
  Adj u w := match u, w with
    | some u', some w' => G.Adj u' w' ∧ ¬ (u' = a ∧ w' = b)
    | some u', none => u' = a
    | none, some w' => w' = b
    | none, none => False

@[simp] theorem subdivideArc_adj_some_none {V : Type u} (G : Digraph V) (a b u : V) :
    (subdivideArc G a b).Adj (some u) none ↔ u = a := Iff.rfl

@[simp] theorem subdivideArc_adj_none_some {V : Type u} (G : Digraph V) (a b w : V) :
    (subdivideArc G a b).Adj none (some w) ↔ w = b := Iff.rfl

@[simp] theorem subdivideArc_adj_none_none {V : Type u} (G : Digraph V) (a b : V) :
    ¬ (subdivideArc G a b).Adj none none := not_false

/-- Subdividing an existing arc of a finite digraph preserves UFP-dynamics. -/
theorem isUFPDynamic_subdivideArc_iff {V : Type u} [Finite V] {G : Digraph V} {a b : V}
    (hab : G.Adj a b) :
    IsUFPDynamic (subdivideArc G a b) ↔ IsUFPDynamic G := by
  classical
  rw [isUFPDynamic_iff_uniqueFixedPointZero_nonempty,
    isUFPDynamic_iff_uniqueFixedPointZero_nonempty]
  constructor
  · rintro ⟨f, hf, h0⟩
    have hf0 : f (zeroConfig (Option V)) = zeroConfig (Option V) := (h0 _).2 rfl
    have hfc : ∀ x : Option V → Bool, f x none = x (some a) := by
      have hdep_a : DependsEssentially f (some a) none := by
        rw [← interactionGraph_adj, hf]; exact rfl
      have hdep_only : ∀ x y : Option V → Bool, x (some a) = y (some a) →
          f x none = f y none := fun x y hxy ↦
        depends_only_on_inNeighbors f none fun u hu ↦ by
          rw [hf] at hu
          cases u with
          | none => exact False.elim hu
          | some u' => have : u' = a := hu; subst this; exact hxy
      obtain ⟨x, y, -, hne⟩ := hdep_a
      intro z
      have h0n : f (zeroConfig (Option V)) none = false := congrFun hf0 none
      have h1n : f (fun _ ↦ true) none = true := by
        by_contra hnot
        have hft : f (fun _ ↦ true) none = false := by
          cases h : f (fun _ ↦ true) none <;> simp_all
        have hconst : ∀ w, f w none = false := fun w ↦ by
          cases hw : w (some a)
          · exact (hdep_only w (zeroConfig (Option V)) hw).trans h0n
          · exact (hdep_only w (fun _ ↦ true) hw).trans hft
        exact hne ((hconst x).trans (hconst y).symm)
      cases hz : z (some a)
      · exact (hdep_only z (zeroConfig (Option V)) hz).trans h0n
      · exact (hdep_only z (fun _ ↦ true) hz).trans h1n
    let ext (y : V → Bool) : Option V → Bool
      | some v => y v
      | none => y a
    let h : (V → Bool) → (V → Bool) := fun y v ↦ f (ext y) (some v)
    refine ⟨h, (mem_networksOver_iff G h).2 fun u v ↦ ?_, fun y ↦ ?_⟩
    · rw [dependsEssentially_iff_flipAt]
      constructor
      · rintro ⟨y, hne⟩
        by_contra hnot
        apply hne
        apply depends_only_on_inNeighbors f (some v)
        intro w hw
        rw [hf] at hw
        cases w with
        | none =>
          have hvb : v = b := hw
          subst hvb
          have hua : u ≠ a := fun heq ↦ hnot (heq ▸ hab)
          simp [ext, flipAt_ne _ hua.symm]
        | some w' =>
          have hwu : w' ≠ u := fun heq ↦ hnot (heq ▸ hw.1)
          simp [ext, flipAt_ne _ hwu]
      · intro hadj
        by_cases hvb : v = b
        · subst v
          by_cases hua : u = a
          · subst u
            have hdep : DependsEssentially f none (some b) := by
              rw [← interactionGraph_adj, hf]; rfl
            rw [dependsEssentially_iff_flipAt] at hdep
            obtain ⟨x, hne⟩ := hdep
            let y : V → Bool := fun w ↦ if w = a then x none else x (some w)
            refine ⟨y, ?_⟩
            have h1 : f (ext y) (some b) = f x (some b) := by
              apply depends_only_on_inNeighbors f (some b)
              intro w hw; rw [hf] at hw
              cases w with
              | none => simp [ext, y]
              | some w' =>
                have hwa : w' ≠ a := fun heq ↦ hw.2 ⟨heq, rfl⟩
                simp [ext, y, hwa]
            have h2 : f (ext (flipAt y a)) (some b) = f (flipAt x none) (some b) := by
              apply depends_only_on_inNeighbors f (some b)
              intro w hw; rw [hf] at hw
              cases w with
              | none => simp [ext, y]
              | some w' =>
                have hwa : w' ≠ a := fun heq ↦ hw.2 ⟨heq, rfl⟩
                simp [ext, y, hwa]
            dsimp only [h]; rw [h1, h2]; exact hne
          · have hdep : DependsEssentially f (some u) (some b) := by
              rw [← interactionGraph_adj, hf]; exact ⟨hadj, fun h ↦ hua h.1⟩
            rw [dependsEssentially_iff_flipAt] at hdep
            obtain ⟨x, hne⟩ := hdep
            let y : V → Bool := fun w ↦ if w = a then x none else x (some w)
            refine ⟨y, ?_⟩
            have h1 : f (ext y) (some b) = f x (some b) := by
              apply depends_only_on_inNeighbors f (some b)
              intro w hw; rw [hf] at hw
              cases w with
              | none => simp [ext, y]
              | some w' =>
                have hwa : w' ≠ a := fun heq ↦ hw.2 ⟨heq, rfl⟩
                simp [ext, y, hwa]
            have h2 : f (ext (flipAt y u)) (some b) = f (flipAt x (some u)) (some b) := by
              apply depends_only_on_inNeighbors f (some b)
              intro w hw; rw [hf] at hw
              cases w with
              | none => simp [ext, y, flipAt_ne _ (Ne.symm hua)]
              | some w' =>
                have hwa : w' ≠ a := fun heq ↦ hw.2 ⟨heq, rfl⟩
                by_cases hwu : w' = u
                · subst hwu; simp [ext, y, hwa]
                · simp [ext, y, hwa, hwu]
            dsimp only [h]; rw [h1, h2]; exact hne
        · have hdep : DependsEssentially f (some u) (some v) := by
            rw [← interactionGraph_adj, hf]; exact ⟨hadj, fun h ↦ hvb h.2⟩
          rw [dependsEssentially_iff_flipAt] at hdep
          obtain ⟨x, hne⟩ := hdep
          let y : V → Bool := fun w ↦ x (some w)
          refine ⟨y, ?_⟩
          have h1 : f (ext y) (some v) = f x (some v) := by
            apply depends_only_on_inNeighbors f (some v)
            intro w hw; rw [hf] at hw
            cases w with
            | none => exact (hvb hw).elim
            | some w' => rfl
          have h2 : f (ext (flipAt y u)) (some v) = f (flipAt x (some u)) (some v) := by
            apply depends_only_on_inNeighbors f (some v)
            intro w hw; rw [hf] at hw
            cases w with
            | none => exact (hvb hw).elim
            | some w' =>
              by_cases hwu : w' = u
              · subst hwu; simp [ext, y]
              · simp [ext, y, hwu]
          dsimp only [h]; rw [h1, h2]; exact hne
    · constructor
      · intro hy
        have hfx : f (ext y) = ext y := by
          funext w
          cases w with
          | none => exact hfc (ext y)
          | some v => exact congrFun hy v
        have h0' := (h0 (ext y)).1 hfx
        funext v
        exact congrFun h0' (some v)
      · rintro rfl
        have hext0 : ext (zeroConfig V) = zeroConfig (Option V) := by
          funext w; cases w <;> rfl
        funext v
        dsimp only [h]
        rw [hext0]
        exact congrFun hf0 (some v)
  · rintro ⟨h, hh, h0⟩
    have hh0 : h (zeroConfig V) = zeroConfig V := (h0 _).2 rfl
    let proj (x : Option V → Bool) : V → Bool := fun v ↦ x (some v)
    let tilde (x : Option V → Bool) : V → Bool := Function.update (proj x) a (x none)
    let f : (Option V → Bool) → (Option V → Bool) := fun x w ↦
      match w with
      | none => x (some a)
      | some v => if v = b then h (tilde x) b else h (proj x) v
    refine ⟨f, (mem_networksOver_iff (subdivideArc G a b) f).2 fun u w ↦ ?_, fun x ↦ ?_⟩
    · rw [dependsEssentially_iff_flipAt]
      cases w with
      | none =>
        cases u with
        | none =>
          simp [f, subdivideArc]
        | some u' =>
          simp only [f, subdivideArc]
          constructor
          · rintro ⟨x, hne⟩
            by_contra hnot
            exact hne (flipAt_ne x (fun heq ↦ hnot (Option.some.inj heq.symm)))
          · rintro rfl
            refine ⟨zeroConfig (Option V), ?_⟩
            simp [flipAt_self]
      | some v =>
        by_cases hvb : v = b
        · subst v
          cases u with
          | none =>
            simp only [f, ↓reduceIte, subdivideArc, iff_true]
            have hdep : DependsEssentially h a b := by rw [← interactionGraph_adj, hh]; exact hab
            rw [dependsEssentially_iff_flipAt] at hdep
            obtain ⟨y, hne⟩ := hdep
            let x : Option V → Bool := fun | none => y a | some v' => y v'
            refine ⟨x, ?_⟩
            have ht1 : tilde x = y := funext fun v' ↦ by
              by_cases hva : v' = a <;> simp [tilde, proj, x, hva]
            have ht2 : tilde (flipAt x none) = flipAt y a := funext fun v' ↦ by
              by_cases hva : v' = a
              · subst hva; simp [tilde, proj, x, flipAt_self]
              · simp [tilde, proj, x, hva]
            rw [ht1, ht2]; exact hne
          | some u' =>
            simp only [f, ↓reduceIte, subdivideArc]
            constructor
            · rintro ⟨x, hne⟩
              by_cases hua : u' = a
              · subst u'
                have ht : tilde (flipAt x (some a)) = tilde x := funext fun v' ↦ by
                  by_cases hva : v' = a
                  · subst v'; simp [tilde]
                  · simp [tilde, proj, hva]
                exact (hne (congrArg (fun z ↦ h z b) ht)).elim
              · refine ⟨?_, fun heq ↦ hua heq.1⟩
                have ht : tilde (flipAt x (some u')) = flipAt (tilde x) u' := funext fun v' ↦ by
                  by_cases hva : v' = a
                  · subst v'
                    simp [tilde, flipAt_ne _ (Ne.symm hua)]
                  · by_cases hvu : v' = u'
                    · subst hvu; simp [tilde, proj, hva, flipAt_self]
                    · simp [tilde, proj, hva, flipAt_ne _ hvu,
                        flipAt_ne _ (fun heq ↦ hvu (Option.some.inj heq))]
                rw [ht] at hne
                have hGadj : G.Adj u' b ↔ (interactionGraph h).Adj u' b := by rw [hh]
                rw [hGadj, interactionGraph_adj]
                exact (dependsEssentially_iff_flipAt h u' b).2 ⟨tilde x, hne⟩
            · rintro ⟨hadj, hnot⟩
              have hua : u' ≠ a := fun h ↦ hnot ⟨h, trivial⟩
              have hdep : DependsEssentially h u' b := by
                rw [← interactionGraph_adj, hh]; exact hadj
              rw [dependsEssentially_iff_flipAt] at hdep
              obtain ⟨y, hne⟩ := hdep
              let x : Option V → Bool := fun | none => y a | some v' => y v'
              refine ⟨x, ?_⟩
              have ht1 : tilde x = y := funext fun v' ↦ by
                by_cases hva : v' = a <;> simp [tilde, proj, x, hva]
              have ht2 : tilde (flipAt x (some u')) = flipAt y u' := funext fun v' ↦ by
                by_cases hva : v' = a
                · subst v'
                  simp [tilde, x, flipAt_ne _ (Ne.symm hua)]
                · by_cases hvu : v' = u'
                  · subst hvu; simp [tilde, proj, x, hva, flipAt_self]
                  · simp [tilde, proj, x, hva, flipAt_ne _ hvu,
                      flipAt_ne _ (fun heq ↦ hvu (Option.some.inj heq))]
              rw [ht1, ht2]; exact hne
        · cases u with
          | none =>
            simp only [f, hvb, ↓reduceIte, subdivideArc, iff_false, not_exists]
            intro x
            have hp : proj (flipAt x none) = proj x := funext fun v' ↦
              flipAt_ne x (Option.some_ne_none v')
            simp [hp]
          | some u' =>
            simp only [f, hvb, ↓reduceIte, subdivideArc]
            have hflip (x : Option V → Bool) : proj (flipAt x (some u')) = flipAt (proj x) u' := by
              funext v'
              by_cases hvu : v' = u'
              · subst hvu; simp [proj, flipAt_self]
              · simp [proj, flipAt_ne _ hvu, flipAt_ne _ (fun heq ↦ hvu (Option.some.inj heq))]
            constructor
            · rintro ⟨x, hne⟩
              rw [hflip] at hne
              refine ⟨?_, fun heq ↦ heq.2⟩
              have hGadj : G.Adj u' v ↔ (interactionGraph h).Adj u' v := by rw [hh]
              rw [hGadj, interactionGraph_adj]
              exact (dependsEssentially_iff_flipAt h u' v).2 ⟨proj x, hne⟩
            · rintro ⟨hadj, -⟩
              have hdep : DependsEssentially h u' v := by
                rw [← interactionGraph_adj, hh]; exact hadj
              rw [dependsEssentially_iff_flipAt] at hdep
              obtain ⟨y, hne⟩ := hdep
              let x : Option V → Bool := fun | none => false | some v' => y v'
              refine ⟨x, ?_⟩
              rw [hflip]
              exact hne
    · constructor
      · intro hfx
        have hxa : x none = x (some a) := (congrFun hfx none).symm
        have htx : tilde x = proj x := funext fun v' ↦ by
          by_cases hva : v' = a
          · subst hva; simp [tilde, proj, hxa]
          · simp [tilde, proj, hva]
        have hproj : h (proj x) = proj x := by
          funext v
          have hv := congrFun hfx (some v)
          by_cases hvb : v = b
          · subst hvb; simpa [f, htx, proj] using hv
          · simpa [f, hvb, proj] using hv
        have hp0 : proj x = zeroConfig V := (h0 (proj x)).1 hproj
        funext w
        cases w with
        | none => rw [hxa]; exact congrFun hp0 a
        | some v => exact congrFun hp0 v
      · rintro rfl
        funext w
        cases w with
        | none => rfl
        | some v =>
          have ht0 : tilde (zeroConfig (Option V)) = zeroConfig V := funext fun v' ↦ by
            by_cases hva : v' = a <;> simp [tilde, proj, zeroConfig_apply, hva]
          have hp0 : proj (zeroConfig (Option V)) = zeroConfig V := rfl
          by_cases hvb : v = b
          · subst v; simpa [f, ht0] using congrFun hh0 b
          · simpa [f, hvb, hp0] using congrFun hh0 v

/-! ### Limit-cycle multiplicities and products of transformations -/

/-- The number `n_ℓ(f)` of limit cycles of length `ℓ` of a finite transformation `f`. -/
noncomputable def limitCycleCount {α : Type u} [Fintype α] (f : α → α) (ℓ : ℕ) : ℕ :=
  (Finset.univ.filter fun x : α ↦ Function.minimalPeriod f x = ℓ).card / ℓ

/-- The coordinatewise product of a finite family of transformations. -/
@[expose] def prodTransform {ι : Type*} {α : ι → Type u} (F : ∀ i : ι, α i → α i) :
    (∀ i : ι, α i) → (∀ i : ι, α i) :=
  fun x i ↦ F i (x i)

@[simp] theorem prodTransform_apply {ι : Type*} {α : ι → Type u} (F : ∀ i : ι, α i → α i)
    (x : ∀ i : ι, α i) (i : ι) : prodTransform F x i = F i (x i) := rfl

private theorem minimalPeriod_dvd_card_filter {α : Type u} [Fintype α]
    (f : α → α) (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ℓ ∣ (Finset.univ.filter fun x : α ↦ Function.minimalPeriod f x = ℓ).card := by
  classical
  -- Partition the set of points with minimal period `ℓ` into their `f`-orbits of exact size `ℓ`.
  let S : Finset α := Finset.univ.filter fun x : α ↦ Function.minimalPeriod f x = ℓ
  let orb (x : α) : Finset α := (Finset.range ℓ).image fun t ↦ f^[t] x
  have horb_card : ∀ x ∈ S, (orb x).card = ℓ := by
    intro x hx
    have hper : Function.minimalPeriod f x = ℓ := (Finset.mem_filter.1 hx).2
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range ℓ
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
      have := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := x)
      rw [hper] at this
      exact this ht₁ ht₂ heq
  have horb_sub : ∀ x ∈ S, orb x ⊆ S := by
    intro x hx y hy
    have hper : Function.minimalPeriod f x = ℓ := (Finset.mem_filter.1 hx).2
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hy
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hx_mem : x ∈ Function.periodicPts f :=
      Function.minimalPeriod_pos_iff_mem_periodicPts.1 (hper ▸ hℓ)
    have hpt : Function.IsPeriodicPt f ℓ x := hper ▸ Function.isPeriodicPt_minimalPeriod f x
    -- `minimalPeriod f (f^[t] x) = minimalPeriod f x` for periodic `x`!
    have hsym : ∀ k, Function.IsPeriodicPt f k (f^[t] x) ↔ Function.IsPeriodicPt f k x := by
      intro k
      constructor
      · intro hk
        have h1 : f^[k] (f^[t] x) = f^[t] x := hk
        -- Apply `f^[ℓ * (t + 1) - t]` using `f^[ℓ] x = x`!
        have hmul : f^[ℓ * (t + 1) - t] (f^[t] x) = x := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by nlinarith)]
          rw [Function.iterate_mul]
          exact Function.IsFixedPt.iterate hpt (t + 1)
        have := congrArg (f^[ℓ * (t + 1) - t]) h1
        rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hmul] at this
        exact this
      · intro hk
        change f^[k] (f^[t] x) = f^[t] x
        rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hk]
    apply Nat.dvd_antisymm
    · exact (hsym _).2 (hper ▸ Function.isPeriodicPt_minimalPeriod f x) |>
        Function.IsPeriodicPt.minimalPeriod_dvd
    · exact hper ▸ ((hsym _).1 (Function.isPeriodicPt_minimalPeriod f (f^[t] x)) |>
        Function.IsPeriodicPt.minimalPeriod_dvd)
  have horb_eq_or_disj : ∀ x ∈ S, ∀ y ∈ S, orb x = orb y ∨ Disjoint (orb x) (orb y) := by
    intro x hx y hy
    by_cases h : (orb x ∩ orb y).Nonempty
    · left
      obtain ⟨z, hz⟩ := h
      obtain ⟨hzx, hzy⟩ := Finset.mem_inter.1 hz
      obtain ⟨tx, -, rfl⟩ := Finset.mem_image.1 hzx
      obtain ⟨ty, hty, heq⟩ := Finset.mem_image.1 hzy
      have hper_x : Function.minimalPeriod f x = ℓ := (Finset.mem_filter.1 hx).2
      have hper_y : Function.minimalPeriod f y = ℓ := (Finset.mem_filter.1 hy).2
      have hpt_x : Function.IsPeriodicPt f ℓ x := hper_x ▸ Function.isPeriodicPt_minimalPeriod f x
      have hpt_y : Function.IsPeriodicPt f ℓ y := hper_y ▸ Function.isPeriodicPt_minimalPeriod f y
      have hsub_xy : orb x ⊆ orb y := by
        intro w hw
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hw
        have hstep : f^[t] x = f^[t + (ℓ * (tx + 1) - tx) + ty] y := by
          have h1 : f^[ℓ * (tx + 1) - tx] (f^[tx] x) = x := by
            rw [← Function.iterate_add_apply,
              Nat.sub_add_cancel (by have := Nat.le_mul_of_pos_left (tx + 1) hℓ; omega),
              Function.iterate_mul]
            exact Function.IsFixedPt.iterate hpt_x (tx + 1)
          rw [Function.iterate_add_apply, heq, Function.iterate_add_apply, h1]
        rw [hstep]
        let M := t + (ℓ * (tx + 1) - tx) + ty
        refine Finset.mem_image.2 ⟨M % ℓ, Finset.mem_range.2 (Nat.mod_lt _ hℓ), ?_⟩
        have hdiv : M = M % ℓ + ℓ * (M / ℓ) := by
          rw [Nat.add_comm]; exact (Nat.div_add_mod M ℓ).symm
        conv_rhs => rw [show t + (ℓ * (tx + 1) - tx) + ty = M from rfl, hdiv]
        rw [Function.iterate_add_apply, Function.iterate_mul, Function.IsFixedPt.iterate hpt_y]
      exact Finset.eq_of_subset_of_card_le hsub_xy (by rw [horb_card x hx, horb_card y hy])
    · right
      exact Finset.disjoint_iff_inter_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 h)
  -- Partition `S` into distinct orbits via `S.image orb`.
  have hpart : S = (S.image orb).biUnion id := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · intro hx; exact ⟨orb x, ⟨x, hx, rfl⟩, Finset.mem_image.2 ⟨0, Finset.mem_range.2 hℓ, rfl⟩⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩; exact horb_sub y hy hxy
  have hcard : S.card = ∑ o ∈ S.image orb, o.card := by
    conv_lhs => rw [hpart]
    rw [Finset.card_biUnion]
    · rfl
    · intro o₁ ho₁ o₂ ho₂ hne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ho₁
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ho₂
      exact (horb_eq_or_disj x hx y hy).resolve_left hne
  rw [hcard]
  have hsum : ∑ o ∈ S.image orb, o.card = ∑ _o ∈ S.image orb, ℓ :=
    Finset.sum_congr rfl fun o ho ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ho
      exact horb_card x hx
  rw [hsum, Finset.sum_const, smul_eq_mul]
  exact dvd_mul_left ℓ _

theorem mul_limitCycleCount_eq_card {α : Type u} [Fintype α] (f : α → α) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ℓ * limitCycleCount f ℓ =
      (Finset.univ.filter fun x : α ↦ Function.minimalPeriod f x = ℓ).card := by
  classical
  have hdvd := minimalPeriod_dvd_card_filter f ℓ hℓ
  have hcongr : (Finset.univ.filter fun x : α ↦ Function.minimalPeriod f x = ℓ).card =
      (Finset.univ.filter fun x : α ↦ Function.minimalPeriod f x = ℓ).card := rfl
  simpa [limitCycleCount] using Nat.mul_div_cancel' hdvd

theorem minimalPeriod_prodMap {α : Type u} {β : Type v} (f : α → α) (g : β → β) (x : α) (y : β) :
    Function.minimalPeriod (Prod.map f g) (x, y) =
      Nat.lcm (Function.minimalPeriod f x) (Function.minimalPeriod g y) := by
  have hiter (k : ℕ) : (Prod.map f g)^[k] (x, y) = (f^[k] x, g^[k] y) := by
    induction k with
    | zero => rfl
    | succ k ih => simp [Function.iterate_succ_apply', ih]
  have hper_iff (k : ℕ) : Function.IsPeriodicPt (Prod.map f g) k (x, y) ↔
      Function.IsPeriodicPt f k x ∧ Function.IsPeriodicPt g k y := by
    simp [Function.IsPeriodicPt, Function.IsFixedPt, hiter]
  by_cases hx : x ∈ Function.periodicPts f
  · by_cases hy : y ∈ Function.periodicPts g
    · apply Nat.dvd_antisymm
      · apply Function.IsPeriodicPt.minimalPeriod_dvd
        rw [hper_iff]
        exact ⟨(Function.isPeriodicPt_minimalPeriod f x).trans_dvd (Nat.dvd_lcm_left _ _),
          (Function.isPeriodicPt_minimalPeriod g y).trans_dvd (Nat.dvd_lcm_right _ _)⟩
      · apply Nat.lcm_dvd
        · exact Function.IsPeriodicPt.minimalPeriod_dvd
            ((hper_iff _).1 (Function.isPeriodicPt_minimalPeriod _ _)).1
        · exact Function.IsPeriodicPt.minimalPeriod_dvd
            ((hper_iff _).1 (Function.isPeriodicPt_minimalPeriod _ _)).2
    · have hnot : (x, y) ∉ Function.periodicPts (Prod.map f g) := fun ⟨p, hp, hpt⟩ ↦
        hy ⟨p, hp, ((hper_iff p).1 hpt).2⟩
      rw [Function.minimalPeriod_eq_zero_of_notMem_periodicPts hnot,
        Function.minimalPeriod_eq_zero_of_notMem_periodicPts hy, Nat.lcm_zero_right]
  · have hnot : (x, y) ∉ Function.periodicPts (Prod.map f g) := fun ⟨p, hp, hpt⟩ ↦
      hx ⟨p, hp, ((hper_iff p).1 hpt).1⟩
    rw [Function.minimalPeriod_eq_zero_of_notMem_periodicPts hnot,
      Function.minimalPeriod_eq_zero_of_notMem_periodicPts hx, Nat.lcm_zero_left]

theorem minimalPeriod_prodTransform {n : ℕ} {α : Fin n → Type u}
    (F : ∀ i : Fin n, α i → α i) (x : ∀ i : Fin n, α i) :
    Function.minimalPeriod (prodTransform F) x =
      (Finset.univ : Finset (Fin n)).lcm (fun i ↦ Function.minimalPeriod (F i) (x i)) := by
  induction n with
  | zero =>
    have h1 : Function.IsPeriodicPt (prodTransform F) 1 x := funext fun i ↦ Fin.elim0 i
    have hdvd : Function.minimalPeriod (prodTransform F) x ∣ 1 :=
      Function.IsPeriodicPt.minimalPeriod_dvd h1
    have hpos : 0 < Function.minimalPeriod (prodTransform F) x :=
      Function.minimalPeriod_pos_of_mem_periodicPts ⟨1, Nat.one_pos, h1⟩
    have hmin1 : Function.minimalPeriod (prodTransform F) x = 1 := by
      have := Nat.le_of_dvd Nat.one_pos hdvd; omega
    simp [hmin1]
  | succ n ih =>
    let e : (∀ i : Fin (n + 1), α i) ≃ α 0 × (∀ i : Fin n, α i.succ) :=
      { toFun := fun y ↦ (y 0, fun i ↦ y i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun y ↦ by funext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hconj : ∀ y, e (prodTransform F y) =
        Prod.map (F 0) (prodTransform fun i ↦ F i.succ) (e y) := fun _ ↦ rfl
    have hiter (k : ℕ) (y : ∀ i : Fin (n + 1), α i) :
        e ((prodTransform F)^[k] y) =
          (Prod.map (F 0) (prodTransform fun i ↦ F i.succ))^[k] (e y) := by
      induction k with
      | zero => rfl
      | succ k ihk => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hconj, ihk]
    have hper_eq : Function.minimalPeriod (prodTransform F) x =
        Function.minimalPeriod (Prod.map (F 0) (prodTransform fun i ↦ F i.succ)) (e x) := by
      have hiff (k : ℕ) : Function.IsPeriodicPt (prodTransform F) k x ↔
          Function.IsPeriodicPt (Prod.map (F 0) (prodTransform fun i ↦ F i.succ)) k (e x) := by
        constructor
        · intro hk; change _ = _; rw [← hiter, hk]
        · intro hk; apply e.injective; rw [hiter]; exact hk
      apply Nat.dvd_antisymm
      · exact Function.IsPeriodicPt.minimalPeriod_dvd
          ((hiff _).2 (Function.isPeriodicPt_minimalPeriod _ _))
      · exact Function.IsPeriodicPt.minimalPeriod_dvd
          ((hiff _).1 (Function.isPeriodicPt_minimalPeriod _ _))
    rw [hper_eq, minimalPeriod_prodMap, ih]
    apply Nat.dvd_antisymm
    · apply Nat.lcm_dvd
      · exact Finset.dvd_lcm (Finset.mem_univ (0 : Fin (n + 1)))
      · refine Finset.lcm_dvd fun i _ ↦ ?_
        exact Finset.dvd_lcm (Finset.mem_univ i.succ)
    · refine Finset.lcm_dvd fun i _ ↦ ?_
      cases i using Fin.cases with
      | zero => exact Nat.dvd_lcm_left _ _
      | succ j =>
        exact dvd_trans
          (Finset.dvd_lcm (f := fun i : Fin n ↦ Function.minimalPeriod (F i.succ) (x i.succ))
            (Finset.mem_univ j))
          (Nat.dvd_lcm_right _ _)

/-- **Equation `eq:product`**: exact limit-cycle multiplicity identity for a product of finite
transformations. -/
theorem product_periodic_count_eq {n : ℕ} {α : Fin n → Type u} [∀ i, Fintype (α i)]
    (F : ∀ i : Fin n, α i → α i) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ℓ * limitCycleCount (prodTransform F) ℓ =
      ∑ L ∈ (Finset.univ : Finset (Fin n → Fin (ℓ + 1))).filter
          (fun L ↦ (Finset.univ : Finset (Fin n)).lcm (fun i ↦ (L i).val) = ℓ),
        ∏ i : Fin n, (L i).val * limitCycleCount (F i) (L i).val := by
  classical
  rw [mul_limitCycleCount_eq_card _ hℓ]
  let S : Finset (∀ i : Fin n, α i) :=
    Finset.univ.filter fun x ↦ Function.minimalPeriod (prodTransform F) x = ℓ
  let Λset : Finset (Fin n → Fin (ℓ + 1)) :=
    Finset.univ.filter fun L ↦ (Finset.univ : Finset (Fin n)).lcm (fun i ↦ (L i).val) = ℓ
  have hmem_le : ∀ x ∈ S, ∀ i : Fin n, Function.minimalPeriod (F i) (x i) < ℓ + 1 := by
    intro x hx i
    have hEq := (Finset.mem_filter.1 hx).2
    rw [minimalPeriod_prodTransform] at hEq
    have hdvd : Function.minimalPeriod (F i) (x i) ∣ ℓ :=
      hEq ▸ Finset.dvd_lcm (Finset.mem_univ i)
    have hle := Nat.le_of_dvd hℓ hdvd
    omega
  let fiber (L : Fin n → Fin (ℓ + 1)) : Finset (∀ i : Fin n, α i) :=
    Fintype.piFinset fun i ↦ Finset.univ.filter fun y : α i ↦ Function.minimalPeriod (F i) y =
      (L i).val
  have hpart : S = Λset.biUnion fiber := by
    ext x
    simp only [S, Λset, fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Fintype.mem_piFinset]
    constructor
    · intro hx
      have hlt : ∀ i, Function.minimalPeriod (F i) (x i) < ℓ + 1 := by
        intro i
        rw [minimalPeriod_prodTransform] at hx
        have hdvd : Function.minimalPeriod (F i) (x i) ∣ ℓ :=
          hx ▸ Finset.dvd_lcm (Finset.mem_univ i)
        have := Nat.le_of_dvd hℓ hdvd; omega
      refine ⟨fun i ↦ ⟨Function.minimalPeriod (F i) (x i), hlt i⟩, ?_, fun _ ↦ rfl⟩
      simpa [minimalPeriod_prodTransform] using hx
    · rintro ⟨L, hL, hfiber⟩
      rw [minimalPeriod_prodTransform]
      simpa [hfiber] using hL
  change S.card = _
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun L hL ↦ ?_
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hLi_pos : 0 < (L i).val := by
      have hlcm : (Finset.univ : Finset (Fin n)).lcm (fun j ↦ (L j).val) = ℓ :=
        (Finset.mem_filter.1 hL).2
      have hdvd : (L i).val ∣ ℓ := by
        conv_rhs => rw [← hlcm]
        exact Finset.dvd_lcm (Finset.mem_univ i)
      exact Nat.pos_of_dvd_of_pos hdvd hℓ
    exact (mul_limitCycleCount_eq_card (F i) hLi_pos).symm
  · intro L₁ _ L₂ _ hne
    change Disjoint (fiber L₁) (fiber L₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    apply hne
    funext i
    apply Fin.ext
    have h1 := (Finset.mem_filter.1 ((Fintype.mem_piFinset.1 hx1) i)).2
    have h2 := (Finset.mem_filter.1 ((Fintype.mem_piFinset.1 hx2) i)).2
    exact h1.symm.trans h2

/-- If `f_1, ..., f_n` each have no unique fixed point and only power-of-two limit cycles, and
`f = (f_1, ..., f_n, f_{n+1})` has at least one limit cycle of length `ℓ ≥ 1`, then `f` has at
least `2^(n - 1)` limit cycles of length `ℓ`. -/
theorem two_copies_limit_cycles {n : ℕ} {α : Fin (n + 1) → Type u} [∀ i, Fintype (α i)]
    (F : ∀ i : Fin (n + 1), α i → α i)
    (hnoUFP : ∀ i : Fin n, ¬ ∃! x : α i.castSucc, F i.castSucc x = x)
    (hpow2 : ∀ i : Fin n, ∀ x ∈ Function.periodicPts (F i.castSucc),
      IsPowTwo (Function.minimalPeriod (F i.castSucc) x))
    {ℓ : ℕ} (hℓ : 0 < ℓ) (hpos : 1 ≤ limitCycleCount (prodTransform F) ℓ) :
    2 ^ (n - 1) ≤ limitCycleCount (prodTransform F) ℓ := by
  classical
  cases n with
  | zero => simpa using hpos
  | succ m =>
    have hcard_pos : 0 < ℓ * limitCycleCount (prodTransform F) ℓ := Nat.mul_pos hℓ (by omega)
    rw [product_periodic_count_eq F hℓ] at hcard_pos
    obtain ⟨L, hLmem, hLpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hcard_pos)
    have hL_lcm : (Finset.univ : Finset (Fin (m + 2))).lcm (fun i ↦ (L i).val) = ℓ :=
      (Finset.mem_filter.1 hLmem).2
    have hLi_pos : ∀ i, 0 < (L i).val ∧ 0 < limitCycleCount (F i) (L i).val := fun i ↦ by
      have hprod_pos : 0 < (L i).val * limitCycleCount (F i) (L i).val :=
        Nat.pos_of_ne_zero fun hz ↦ hLpos (Finset.prod_eq_zero (Finset.mem_univ i) hz)
      exact ⟨Nat.pos_of_mul_pos_right hprod_pos, Nat.pos_of_mul_pos_left hprod_pos⟩
    have hLi_pow2 : ∀ i : Fin (m + 1), IsPowTwo (L i.castSucc).val := fun i ↦ by
      have hcnt : 0 < (L i.castSucc).val * limitCycleCount (F i.castSucc) (L i.castSucc).val :=
        Nat.mul_pos (hLi_pos _).1 (hLi_pos _).2
      rw [mul_limitCycleCount_eq_card _ (hLi_pos _).1] at hcnt
      obtain ⟨x, hx⟩ := Finset.card_pos.1 hcnt
      have hper : Function.minimalPeriod (F i.castSucc) x = (L i.castSucc).val :=
        (Finset.mem_filter.1 hx).2
      rw [← hper]
      exact hpow2 i x (Function.minimalPeriod_pos_iff_mem_periodicPts.1 (hper ▸ (hLi_pos _).1))
    -- Factor `ℓ = 2^k * p` with `p` odd.
    let k := ℓ.factorization 2
    let p := ℓ / 2 ^ k
    have h2k_dvd : 2 ^ k ∣ ℓ := Nat.ordProj_dvd ℓ 2
    have hℓ_eq : ℓ = 2 ^ k * p := (Nat.mul_div_cancel' h2k_dvd).symm
    have hp_odd : Odd p := by
      have hndvd : ¬ 2 ∣ p := by
        intro h2p
        have hsucc : 2 ^ (k + 1) ∣ ℓ := by
          obtain ⟨r, hr⟩ := h2p
          exact ⟨r, by rw [hℓ_eq, hr, pow_succ]; ring⟩
        have hle := Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega) |>.1 hsucc
        omega
      exact Nat.odd_iff.2 (by omega)
    have hlast_dvd : p ∣ (L (Fin.last (m + 1))).val := by
      -- Since `p` is odd and every `L i.castSucc` is a power of 2, `p` is coprime to every `L
      -- i.castSucc`,
      -- hence `p ∣ L (Fin.last _)`.
      have hcop : ∀ i : Fin (m + 1), Nat.Coprime p (L i.castSucc).val := fun i ↦ by
        obtain ⟨ki, hki⟩ := hLi_pow2 i
        rw [hki]
        exact (Nat.coprime_two_right.2 hp_odd).pow_right ki
      have hp_dvd_ℓ : p ∣ ℓ := ⟨2 ^ k, by rw [hℓ_eq, Nat.mul_comm]⟩
      rw [← hL_lcm] at hp_dvd_ℓ
      have hsplit : (Finset.univ : Finset (Fin (m + 2))).lcm (fun i ↦ (L i).val) =
          Nat.lcm (L (Fin.last (m + 1))).val
            ((Finset.univ : Finset (Fin (m + 1))).lcm (fun i ↦ (L i.castSucc).val)) := by
        apply Nat.dvd_antisymm
        · refine Finset.lcm_dvd fun i _ ↦ ?_
          cases i using Fin.lastCases with
          | last => exact Nat.dvd_lcm_left _ _
          | cast j =>
            exact dvd_trans
              (Finset.dvd_lcm (f := fun i : Fin (m + 1) ↦ (L i.castSucc).val) (Finset.mem_univ j))
              (Nat.dvd_lcm_right _ _)
        · apply Nat.lcm_dvd
          · exact Finset.dvd_lcm (Finset.mem_univ _)
          · exact Finset.lcm_dvd fun j _ ↦ Finset.dvd_lcm (Finset.mem_univ j.castSucc)
      rw [hsplit] at hp_dvd_ℓ
      have hcop_all : Nat.Coprime p
          ((Finset.univ : Finset (Fin (m + 1))).lcm (fun i ↦ (L i.castSucc).val)) := by
        have hsub : ∀ s : Finset (Fin (m +
          1)), Nat.Coprime p (s.lcm fun i ↦ (L i.castSucc).val) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s _ ih =>
            rw [Finset.lcm_insert]
            exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _) ((hcop a).mul_right ih)
        exact hsub Finset.univ
      exact hcop_all.dvd_of_dvd_mul_right (hp_dvd_ℓ.trans (Nat.lcm_dvd_mul _ _))
    -- Either `2^k ∣ L (Fin.last _)` or `∃ i₀ : Fin (m + 1), L i₀.castSucc = 2^k`.
    have hex_i0 : ∃ i₀ : Fin (m + 1),
        ℓ ≤ (L i₀.castSucc).val * (L (Fin.last (m + 1))).val := by
      by_cases h2k_last : 2 ^ k ∣ (L (Fin.last (m + 1))).val
      · have hℓ_dvd : ℓ ∣ (L (Fin.last (m + 1))).val := by
          conv_lhs => rw [hℓ_eq]
          exact (Nat.Coprime.pow_left k (Nat.coprime_two_left.2 hp_odd)).mul_dvd_of_dvd_of_dvd
            h2k_last hlast_dvd
        have hle := Nat.le_of_dvd (hLi_pos _).1 hℓ_dvd
        refine ⟨⟨0, Nat.succ_pos m⟩, ?_⟩
        have h1 : 1 ≤ (L (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)).castSucc).val := (hLi_pos _).1
        nlinarith
      · have hex : ∃ i₀ : Fin (m + 1), 2 ^ k ∣ (L i₀.castSucc).val := by
          by_contra hnone
          push Not at hnone
          let kLast := (L (Fin.last (m + 1))).val.factorization 2
          let pLast := (L (Fin.last (m + 1))).val / 2 ^ kLast
          have hkLast_lt : kLast < k := by
            have hfac_le : kLast ≤ k := by
              have hdvd : (L (Fin.last (m + 1))).val ∣ ℓ := by
                conv_rhs => rw [← hL_lcm]
                exact Finset.dvd_lcm (Finset.mem_univ _)
              exact (Nat.factorization_le_iff_dvd (Nat.ne_of_gt (hLi_pos _).1) (by omega)).2 hdvd 2
            have hne : kLast ≠ k := fun heq ↦ h2k_last (heq ▸ Nat.ordProj_dvd _ 2)
            omega
          have hk_pos : 0 < k := by omega
          have hlast_eq : (L (Fin.last (m + 1))).val = 2 ^ kLast * pLast :=
            (Nat.mul_div_cancel' (Nat.ordProj_dvd _ 2)).symm
          have hpLast_odd : ¬ 2 ∣ pLast := by
            intro h2p
            have hsucc : 2 ^ (kLast + 1) ∣ (L (Fin.last (m + 1))).val := by
              obtain ⟨r, hr⟩ := h2p
              exact ⟨r, by rw [hlast_eq, hr, pow_succ]; ring⟩
            have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
              (Nat.ne_of_gt (hLi_pos _).1)).1 hsucc
            omega
          have hdvd_all : ∀ i : Fin (m + 2), (L i).val ∣ 2 ^ (k - 1) * pLast := by
            intro i
            cases i using Fin.lastCases with
            | last =>
              rw [hlast_eq]
              exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) pLast
            | cast j =>
              obtain ⟨kj, hkj⟩ := hLi_pow2 j
              have hkj_lt : kj < k := by
                by_contra hge
                exact hnone j (hkj ▸ Nat.pow_dvd_pow 2 (by omega))
              exact dvd_trans (hkj ▸ Nat.pow_dvd_pow 2 (by omega)) (dvd_mul_right _ _)
          have hlcm_dvd : ℓ ∣ 2 ^ (k - 1) * pLast := by
            rw [← hL_lcm]; exact Finset.lcm_dvd fun i _ ↦ hdvd_all i
          have h2k_dvd' : 2 ^ k ∣ 2 ^ (k - 1) * pLast := dvd_trans h2k_dvd hlcm_dvd
          have h2_dvd : 2 ∣ pLast := by
            have : 2 ^ (k - 1) * 2 ∣ 2 ^ (k - 1) * pLast := by
              rwa [← pow_succ, Nat.sub_add_cancel hk_pos]
            exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ (k - 1))).1 this
          exact hpLast_odd h2_dvd
        obtain ⟨i₀, hi₀⟩ := hex
        refine ⟨i₀, ?_⟩
        conv_lhs => rw [hℓ_eq]
        exact Nat.mul_le_mul (Nat.le_of_dvd (hLi_pos _).1 hi₀)
          (Nat.le_of_dvd (hLi_pos _).1 hlast_dvd)
    -- Wait: fix the `hex` subproof cleanly using odd part `p' := (L (Fin.last _)).val / 2 ^ k'`!
    -- Actually, we can prove `∀ i : Fin (m + 1), 2 ≤ (L i.castSucc).val * limitCycleCount (F
    -- i.castSucc) (L i.castSucc).val`!
    have hge2 : ∀ i : Fin (m + 1),
        2 ≤ (L i.castSucc).val * limitCycleCount (F i.castSucc) (L i.castSucc).val := by
      intro i
      by_cases h1 : (L i.castSucc).val = 1
      · have hne1 : limitCycleCount (F i.castSucc) 1 ≠ 1 := by
          intro heq1
          apply hnoUFP i
          have hcard1 := mul_limitCycleCount_eq_card (F i.castSucc) Nat.one_pos
          rw [heq1, Nat.one_mul] at hcard1
          obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard1.symm
          have hfx : F i.castSucc x = x := by
            have hmem : x ∈ Finset.univ.filter fun y ↦ Function.minimalPeriod (F i.castSucc) y =
              1 := by
              rw [hx]; exact Finset.mem_singleton_self x
            exact Function.minimalPeriod_eq_one_iff_isFixedPt.1 (Finset.mem_filter.1 hmem).2
          refine ⟨x, hfx, fun y hy ↦ ?_⟩
          have hmem : y ∈ Finset.univ.filter fun z ↦ Function.minimalPeriod (F i.castSucc) z = 1 :=
            Finset.mem_filter.2 ⟨Finset.mem_univ y,
              Function.minimalPeriod_eq_one_iff_isFixedPt.2 hy⟩
          rw [hx] at hmem; exact Finset.mem_singleton.1 hmem
        have hpos_i := (hLi_pos i.castSucc).2
        rw [h1] at hpos_i ⊢
        omega
      · have hpos1 : 2 ≤ (L i.castSucc).val := by have := (hLi_pos i.castSucc).1; omega
        have hpos2 := (hLi_pos i.castSucc).2
        nlinarith
    obtain ⟨i₀, hi₀⟩ := hex_i0
    have hterm_le : ∏ i : Fin (m + 2), (L i).val * limitCycleCount (F i) (L i).val ≤
        ℓ * limitCycleCount (prodTransform F) ℓ := by
      rw [product_periodic_count_eq F hℓ]
      exact Finset.single_le_sum (f := fun L ↦ ∏ i, (L i).val * limitCycleCount (F i) (L i).val)
        (fun _ _ ↦ Nat.zero_le _) hLmem
    have hprod_ge : ℓ * 2 ^ m ≤
        ∏ i : Fin (m + 2), (L i).val * limitCycleCount (F i) (L i).val := by
      have huniv : (Finset.univ : Finset (Fin (m + 2))) =
          insert (Fin.last (m + 1)) (Finset.univ.map Fin.castSuccEmb) := by
        ext i; cases i using Fin.lastCases <;> simp
      have hnotmem : Fin.last (m + 1) ∉ (Finset.univ.map Fin.castSuccEmb : Finset (Fin (m +
        2))) := by
        simp
      rw [huniv, Finset.prod_insert hnotmem, Finset.prod_map, Nat.mul_comm]
      have hmap_eq :
          (∏ x : Fin (m + 1),
            (L (Fin.castSuccEmb x)).val * limitCycleCount (F (Fin.castSuccEmb x))
              (L (Fin.castSuccEmb x)).val) =
          ∏ i : Fin (m + 1),
            (L i.castSucc).val * limitCycleCount (F i.castSucc) (L i.castSucc).val := by
        refine Finset.prod_congr rfl fun i _ ↦ rfl
      rw [hmap_eq]
      have hsplit_i0 :
          ∏ i : Fin (m +
            1), (L i.castSucc).val * limitCycleCount (F i.castSucc) (L i.castSucc).val =
            ((L i₀.castSucc).val * limitCycleCount (F i₀.castSucc) (L i₀.castSucc).val) *
              ∏ i ∈ Finset.univ.erase i₀,
                (L i.castSucc).val * limitCycleCount (F i.castSucc) (L i.castSucc).val := by
        exact (Finset.mul_prod_erase Finset.univ
          (fun i : Fin (m + 1) ↦ (L i.castSucc).val *
            limitCycleCount (F i.castSucc) (L i.castSucc).val) (Finset.mem_univ i₀)).symm
      rw [hsplit_i0]
      have hrest_ge : 2 ^ m ≤ ∏ i ∈ Finset.univ.erase i₀,
          (L i.castSucc).val * limitCycleCount (F i.castSucc) (L i.castSucc).val := by
        have hcard_er : (Finset.univ.erase i₀).card = m := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]; omega
        calc 2 ^ m = ∏ _i ∈ Finset.univ.erase i₀, 2 := by rw [Finset.prod_const, hcard_er]
          _ ≤ _ := Finset.prod_le_prod fun i _ ↦ hge2 i
      have hpair_ge : ℓ ≤
          ((L i₀.castSucc).val * limitCycleCount (F i₀.castSucc) (L i₀.castSucc).val) *
            ((L (Fin.last (m + 1))).val * limitCycleCount (F (Fin.last (m + 1)))
              (L (Fin.last (m + 1))).val) := by
        have hc1 : 1 ≤ limitCycleCount (F i₀.castSucc) (L i₀.castSucc).val := (hLi_pos _).2
        have hc2 : 1 ≤ limitCycleCount (F (Fin.last (m + 1))) (L (Fin.last (m + 1))).val :=
          (hLi_pos _).2
        calc ℓ ≤ (L i₀.castSucc).val * (L (Fin.last (m + 1))).val := hi₀
          _ ≤ _ := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hc1) (Nat.le_mul_of_pos_right _ hc2)
      calc 2 ^ m * ℓ = ℓ * 2 ^ m := Nat.mul_comm _ _
        _ ≤ (((L i₀.castSucc).val * limitCycleCount (F i₀.castSucc) (L i₀.castSucc).val) *
              ((L (Fin.last (m + 1))).val * limitCycleCount (F (Fin.last (m + 1)))
                (L (Fin.last (m + 1))).val)) *
              ∏ i ∈ Finset.univ.erase i₀,
                (L i.castSucc).val * limitCycleCount (F i.castSucc) (L i.castSucc).val :=
            Nat.mul_le_mul hpair_ge hrest_ge
        _ = _ := by ring
    have hmul_le : ℓ * 2 ^ m ≤ ℓ * limitCycleCount (prodTransform F) ℓ :=
      hprod_ge.trans hterm_le
    simpa using Nat.le_of_mul_le_mul_left hmul_le hℓ

/-- If `f` has a unique fixed point and no limit cycles of length `2 ≤ p ≤ ℓ`, then
`n_ℓ(f, h) = n_ℓ(h)` for every finite transformation `h` and `ℓ ≥ 1`. -/
theorem unique_copy_limit_cycles {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (f : α → α) (h : β → β) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hufp : ∃! x : α, f x = x)
    (hgap : ∀ p : ℕ, 2 ≤ p → p ≤ ℓ → limitCycleCount f p = 0) :
    limitCycleCount (Prod.map f h) ℓ = limitCycleCount h ℓ := by
  classical
  have hf1 : limitCycleCount f 1 = 1 := by
    have hcard := mul_limitCycleCount_eq_card f Nat.one_pos
    rw [Nat.one_mul] at hcard
    obtain ⟨x₀, hx₀, huniq⟩ := hufp
    have hfilt : (Finset.univ.filter fun x : α ↦ Function.minimalPeriod f x = 1) = {x₀} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Function.minimalPeriod_eq_one_iff_isFixedPt]
      exact ⟨fun hx ↦ huniq x hx, fun hx ↦ hx ▸ hx₀⟩
    rw [hfilt, Finset.card_singleton] at hcard
    exact hcard
  have hf_zero : ∀ p : ℕ, 0 < p → p ≤ ℓ → p ≠ 1 → limitCycleCount f p = 0 := fun p hp hple hp1 ↦
    hgap p (by omega) hple
  have hmul : ℓ * limitCycleCount (Prod.map f h) ℓ = ℓ * limitCycleCount h ℓ := by
    rw [mul_limitCycleCount_eq_card _ hℓ, mul_limitCycleCount_eq_card _ hℓ]
    obtain ⟨x₀, hx₀, huniq⟩ := hufp
    have hcard_eq :
        (Finset.univ.filter fun z : α × β ↦ Function.minimalPeriod (Prod.map f h) z = ℓ) =
          (Finset.univ.filter fun y : β ↦ Function.minimalPeriod h y = ℓ).image
            (fun y ↦ (x₀, y)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
        minimalPeriod_prodMap]
      constructor
      · intro hlcm
        have hpx_dvd : Function.minimalPeriod f x ∣ ℓ := hlcm ▸ Nat.dvd_lcm_left _ _
        have hpx_pos : 0 < Function.minimalPeriod f x := Nat.pos_of_dvd_of_pos hpx_dvd hℓ
        have hpx_le : Function.minimalPeriod f x ≤ ℓ := Nat.le_of_dvd hℓ hpx_dvd
        have hpx1 : Function.minimalPeriod f x = 1 := by
          by_contra hne1
          have hz := hf_zero _ hpx_pos hpx_le hne1
          have hc := mul_limitCycleCount_eq_card f hpx_pos
          rw [hz, Nat.mul_zero] at hc
          have hmem : x ∈ Finset.univ.filter fun z ↦
              Function.minimalPeriod f z = Function.minimalPeriod f x :=
            Finset.mem_filter.2 ⟨Finset.mem_univ x, rfl⟩
          have := Finset.card_pos.2 ⟨x, hmem⟩
          omega
        have hfx : f x = x := Function.minimalPeriod_eq_one_iff_isFixedPt.1 hpx1
        have hxx : x = x₀ := huniq x hfx
        rw [hpx1, Nat.lcm_one_left] at hlcm
        exact ⟨y, hlcm, hxx.symm, rfl⟩
      · rintro ⟨y', hy', rfl, rfl⟩
        rw [Function.minimalPeriod_eq_one_iff_isFixedPt.2 hx₀, Nat.lcm_one_left]
        exact hy'
    rw [hcard_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  exact Nat.eq_of_mul_eq_mul_left hℓ hmul

end PaperLib.BooleanNetwork
