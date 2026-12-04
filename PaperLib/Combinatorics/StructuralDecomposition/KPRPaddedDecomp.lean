module

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric

import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import Mathlib.Tactic.FinCases

/-!
# Three-Round Fattened Klein--Plotkin--Rao Padded Decompositions for Planar Graphs

This module develops deterministic and uniform-offset padded decompositions for finite connected
$K_{3,3}$-minor-free and topologically planar simple graphs on `Fin n` and general `Fintype` vertex
types, adapting the breadth-first annulus chopping method of Klein, Plotkin, and Rao (STOC 1993)
with an intermediate fattened round-two slab so that all three short witness legs remain pairwise
disjoint from the three inner breadth-first core branch sets.

## Main declarations

- `SimpleGraph.exists_kpr_padded_partition_fin`: for every `n ≥ 2`, every connected
  $K_{3,3}$-minor-free `G : SimpleGraph (Fin n)`, and every integer radius `ρ ≥ 1`, there exist a
  positive index count `M : ℕ` and a family of partitions `P : Fin M → Fin n → Finset (Fin n)`
  whose clusters have `G`-geodesic diameter strictly less than `240 * ρ` and pad every closed
  `ρ`-ball in at least half of the indices `i : Fin M`.
- `SimpleGraph.IsTopologicallyPlanar.exists_kpr_padded_partition`: universe-polymorphic transfer of
  the three-round fattened KPR padded decomposition to arbitrary finite connected topologically
  planar simple graphs.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Induced-Subgraph Components, Geodesic Distances, Balls, and Short Legs -/

section InducedInfrastructure

private lemma length_induce_walk {V : Type*} {G : SimpleGraph V} {s : Set V} {u v : V}
    (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ s) :
    (p.induce s hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ q ih => simp [Walk.induce, ih]

private def liftWalkSub {V : Type*} {G : SimpleGraph V} {A B : Set V} {u v : A}
    (p : (G.induce A).Walk u v) (hB : ∀ w ∈ p.support, w.1 ∈ B) :
    (G.induce B).Walk ⟨u.1, hB u p.start_mem_support⟩ ⟨v.1, hB v p.end_mem_support⟩ :=
  (p.map (Embedding.induce A).toHom).induce B fun z hz ↦ by
    rw [Walk.support_map] at hz
    rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
    exact hB w hw

private lemma length_liftWalkSub {V : Type*} {G : SimpleGraph V} {A B : Set V} {u v : A}
    (p : (G.induce A).Walk u v) (hB : ∀ w ∈ p.support, w.1 ∈ B) :
    (liftWalkSub p hB).length = p.length :=
  (length_induce_walk (p.map (Embedding.induce A).toHom) _).trans (Walk.length_map _ _)

private lemma connected_induce_union_of_mem {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hA : (G.induce A).Connected) (hB : (G.induce B).Connected)
    {v₀ : V} (hvA : v₀ ∈ A) (hvB : v₀ ∈ B) : (G.induce (A ∪ B)).Connected := by
  let fA : G.induce A →g G.induce (A ∪ B) := ⟨fun t ↦ ⟨t.1, Or.inl t.2⟩, fun h ↦ h⟩
  let fB : G.induce B →g G.induce (A ∪ B) := ⟨fun t ↦ ⟨t.1, Or.inr t.2⟩, fun h ↦ h⟩
  refine { preconnected := fun x y ↦ ?_, nonempty := ⟨⟨v₀, Or.inl hvA⟩⟩ }
  have hreach : ∀ z : (A ∪ B : Set V), (G.induce (A ∪ B)).Reachable ⟨v₀, Or.inl hvA⟩ z := by
    rintro ⟨z, hzA | hzB⟩
    · obtain ⟨p⟩ := hA.preconnected ⟨v₀, hvA⟩ ⟨z, hzA⟩; exact ⟨p.map fA⟩
    · obtain ⟨p⟩ := hB.preconnected ⟨v₀, hvB⟩ ⟨z, hzB⟩; exact ⟨p.map fB⟩
  exact (hreach x).symm.trans (hreach y)

private noncomputable def compIn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (x : Fin n) : Finset (Fin n) :=
  if hx : x ∈ S then
    @Finset.filter (Fin n)
      (fun y ↦ ∃ hy : y ∈ S, (G.induce (S : Set (Fin n))).Reachable ⟨x, hx⟩ ⟨y, hy⟩)
      (Classical.decPred _) S
  else ∅

private lemma mem_compIn_iff {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x y : Fin n} (hx : x ∈ S) :
    y ∈ compIn G S x ↔
      ∃ hy : y ∈ S, (G.induce (S : Set (Fin n))).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  unfold compIn
  rw [dite_eq_left hx, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun ⟨hy, hr⟩ ↦ ⟨hy, hy, hr⟩⟩

private lemma self_mem_compIn {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x : Fin n} (hx : x ∈ S) : x ∈ compIn G S x :=
  (mem_compIn_iff hx).mpr ⟨hx, .refl _⟩

private lemma compIn_subset {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    compIn G S x ⊆ S := by
  intro y hy
  by_cases hx : x ∈ S
  · exact ((mem_compIn_iff hx).mp hy).1
  · simp [compIn, hx] at hy

private lemma compIn_eq_of_mem {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x y : Fin n} (hy : y ∈ compIn G S x) : compIn G S y = compIn G S x := by
  have hx : x ∈ S := by
    by_contra hnx
    simp [compIn, hnx] at hy
  obtain ⟨hyS, hxy⟩ := (mem_compIn_iff hx).mp hy
  ext z
  rw [mem_compIn_iff hyS, mem_compIn_iff hx]
  exact ⟨fun ⟨hzS, hyz⟩ ↦ ⟨hzS, hxy.trans hyz⟩, fun ⟨hzS, hxz⟩ ↦ ⟨hzS, hxy.symm.trans hxz⟩⟩

private lemma connected_induce_compIn {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x : Fin n} (hx : x ∈ S) : (G.induce (compIn G S x : Set (Fin n))).Connected := by
  set C := compIn G S x
  have hxC : x ∈ C := self_mem_compIn hx
  have hreach : ∀ z : (C : Set (Fin n)), (G.induce (C : Set (Fin n))).Reachable ⟨x, hxC⟩ z := by
    rintro ⟨z, hzC⟩
    obtain ⟨_, ⟨p⟩⟩ := (mem_compIn_iff hx).mp hzC
    have hsupp : ∀ w ∈ p.support, w.1 ∈ (C : Set (Fin n)) := fun w hw ↦
      (mem_compIn_iff hx).mpr ⟨w.2, ⟨p.takeUntil w hw⟩⟩
    exact ⟨liftWalkSub p hsupp⟩
  exact { preconnected := fun a b ↦ (hreach a).symm.trans (hreach b), nonempty := ⟨⟨x, hxC⟩⟩ }

private lemma subset_compIn_of_connected {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {T : Set (Fin n)} (hTS : ∀ z ∈ T, z ∈ S) (hT : (G.induce T).Connected)
    {x : Fin n} (hxT : x ∈ T) : ∀ z ∈ T, z ∈ compIn G S x := by
  intro z hzT
  obtain ⟨p⟩ := hT.preconnected ⟨x, hxT⟩ ⟨z, hzT⟩
  exact (mem_compIn_iff (hTS x hxT)).mpr ⟨hTS z hzT, ⟨liftWalkSub p fun w _ ↦ hTS w.1 w.2⟩⟩

private noncomputable def distIn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (u v : Fin n) : ℕ :=
  if hu : u ∈ S then
    if hv : v ∈ S then (G.induce (S : Set (Fin n))).dist ⟨u, hu⟩ ⟨v, hv⟩
    else 0
  else 0

private lemma distIn_eq {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {u v : Fin n}
    (hu : u ∈ S) (hv : v ∈ S) :
    distIn G S u v = (G.induce (S : Set (Fin n))).dist ⟨u, hu⟩ ⟨v, hv⟩ := by
  simp [distIn, hu, hv]

private lemma distIn_self {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (u : Fin n) :
    distIn G S u u = 0 := by
  by_cases hu : u ∈ S <;> simp [distIn, hu]

private lemma distIn_comm {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (u v : Fin n) :
    distIn G S u v = distIn G S v u := by
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [distIn, hu, hv, SimpleGraph.dist_comm]

private lemma dist_le_distIn {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hConn : (G.induce (S : Set (Fin n))).Connected) {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) :
    G.dist u v ≤ distIn G S u v := by
  rw [distIn_eq hu hv]
  obtain ⟨p, hp⟩ := hConn.exists_walk_length_eq_dist ⟨u, hu⟩ ⟨v, hv⟩
  rw [← hp]
  exact (dist_le (p.map (Embedding.induce (S : Set (Fin n))).toHom)).trans_eq
    (Walk.length_map _ _)

private lemma distIn_triangle {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hConn : (G.induce (S : Set (Fin n))).Connected) {u v w : Fin n}
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) :
    distIn G S u w ≤ distIn G S u v + distIn G S v w := by
  rw [distIn_eq hu hw, distIn_eq hu hv, distIn_eq hv hw]
  exact hConn.dist_triangle

private lemma connected_induce_ballIn {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hConn : (G.induce (S : Set (Fin n))).Connected) {r : Fin n} (hr : r ∈ S) (R : ℕ) :
    (G.induce {v : Fin n | v ∈ S ∧ distIn G S r v ≤ R}).Connected := by
  set B : Set (Fin n) := {v : Fin n | v ∈ S ∧ distIn G S r v ≤ R}
  have hrB : r ∈ B := ⟨hr, by simp [distIn_self]⟩
  have hreach : ∀ z : B, (G.induce B).Reachable ⟨r, hrB⟩ z := by
    rintro ⟨z, hzS, hzR⟩
    rw [distIn_eq hr hzS] at hzR
    obtain ⟨p, hp⟩ := hConn.exists_walk_length_eq_dist ⟨r, hr⟩ ⟨z, hzS⟩
    have hsupp : ∀ w ∈ p.support, w.1 ∈ B := fun w hw ↦ by
      refine ⟨w.2, ?_⟩
      rw [distIn_eq hr w.2]
      exact (dist_le (p.takeUntil w hw)).trans
        ((p.length_takeUntil_le_length hw).trans (hp.le.trans hzR))
    exact ⟨liftWalkSub p hsupp⟩
  exact { preconnected := fun a b ↦ (hreach a).symm.trans (hreach b), nonempty := ⟨⟨r, hrB⟩⟩ }

private lemma exists_short_leg_aux {V : Type*} {H : SimpleGraph V} (hConn : H.Connected)
    (r : V) {t : ℕ} (ht : 1 ≤ t) :
    ∀ (k : ℕ) {x : V}, H.dist r x = t + k →
      ∃ (y u : V) (w : H.Walk x y),
        w.length = k ∧
        (∀ z ∈ w.support, t ≤ H.dist r z ∧ H.dist r z ≤ t + k) ∧
        H.dist r u ≤ t - 1 ∧ H.Adj u y
  | 0, x, hx => by
    rw [Nat.add_zero] at hx
    obtain ⟨p, hp⟩ := hConn.exists_walk_length_eq_dist r x
    have hrev_len : p.reverse.length = t := by rw [Walk.length_reverse, hp, hx]
    cases hrev : p.reverse with
    | nil => simp [hrev] at hrev_len; omega
    | @cons _ u _ hadj q =>
      have hq_len : q.length = t - 1 := by rw [hrev, Walk.length_cons] at hrev_len; omega
      have hru : H.dist r u ≤ t - 1 := by
        simpa [Walk.length_reverse, hq_len] using dist_le q.reverse
      refine ⟨x, u, .nil, rfl, ?_, hru, hadj.symm⟩
      intro z hz
      simp only [Walk.support_nil, List.mem_singleton] at hz
      subst hz
      omega
  | k + 1, x, hx => by
    obtain ⟨p, hp⟩ := hConn.exists_walk_length_eq_dist r x
    have hrev_len : p.reverse.length = t + (k + 1) := by rw [Walk.length_reverse, hp, hx]
    cases hrev : p.reverse with
    | nil => simp [hrev] at hrev_len
    | @cons _ x' _ hadj q =>
      have hq_len : q.length = t + k := by rw [hrev, Walk.length_cons] at hrev_len; omega
      have hrx'_le : H.dist r x' ≤ t + k := by
        simpa [Walk.length_reverse, hq_len] using dist_le q.reverse
      have hx_le : H.dist r x ≤ H.dist r x' + 1 :=
        (hConn.dist_triangle (v := x')).trans
          (Nat.add_le_add_left (dist_le (.cons hadj.symm .nil)) _)
      have hrx'_eq : H.dist r x' = t + k := by omega
      obtain ⟨y, u, w', hw'_len, hw'_supp, hru, hadj_uy⟩ :=
        exists_short_leg_aux hConn r ht k hrx'_eq
      refine ⟨y, u, .cons hadj w', by simp [hw'_len], ?_, hru, hadj_uy⟩
      intro z hz
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · omega
      · have := hw'_supp z hz'; omega

private lemma exists_short_leg_in {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hConn : (G.induce (S : Set (Fin n))).Connected) {r x : Fin n} (hr : r ∈ S) (hx : x ∈ S)
    {t M : ℕ} (ht : 1 ≤ t) (hlo : t ≤ distIn G S r x) (hhi : distIn G S r x < M) :
    ∃ Q : Set (Fin n),
      x ∈ Q ∧
      (∀ z ∈ Q, z ∈ S) ∧
      (G.induce Q).Connected ∧
      (∀ z ∈ Q, t ≤ distIn G S r z ∧ distIn G S r z ≤ distIn G S r x) ∧
      (∀ z ∈ Q, G.dist x z < M - t) ∧
      (∀ (T : Finset (Fin n)), (∀ z ∈ Q, z ∈ T) → ∀ z ∈ Q, distIn G T x z < M - t) ∧
      (∃ u ∈ ({v : Fin n | v ∈ S ∧ distIn G S r v ≤ t - 1} : Set (Fin n)),
        ∃ y ∈ Q, G.Adj u y) := by
  let k := distIn G S r x - t
  have hk_lt : k < M - t := by omega
  have hdist_eq : (G.induce (S : Set (Fin n))).dist ⟨r, hr⟩ ⟨x, hx⟩ = t + k := by
    rw [← distIn_eq hr hx]; omega
  obtain ⟨y, u, w, hw_len, hw_supp, hru, hadj_uy⟩ :=
    exists_short_leg_aux hConn ⟨r, hr⟩ ht k hdist_eq
  let Q : Set (Fin n) := {z : Fin n | ∃ hz : z ∈ S, ⟨z, hz⟩ ∈ w.support}
  have hxQ : x ∈ Q := ⟨hx, w.start_mem_support⟩
  have hQS : ∀ z ∈ Q, z ∈ S := fun _ ⟨hz, _⟩ ↦ hz
  have hQ_conn : (G.induce Q).Connected := by
    have hreach : ∀ z : Q, (G.induce Q).Reachable ⟨x, hxQ⟩ z := by
      rintro ⟨z, hzS, hzw⟩
      have hsub : ∀ a ∈ (w.takeUntil ⟨z, hzS⟩ hzw).support, a.1 ∈ Q := fun a ha ↦
        ⟨a.2, w.support_takeUntil_subset_support hzw ha⟩
      exact ⟨liftWalkSub (w.takeUntil ⟨z, hzS⟩ hzw) hsub⟩
    exact { preconnected := fun a b ↦ (hreach a).symm.trans (hreach b), nonempty := ⟨⟨x, hxQ⟩⟩ }
  refine ⟨Q, hxQ, hQS, hQ_conn, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨hzS, hzw⟩
    rw [distIn_eq hr hzS, distIn_eq hr hx]
    have hb := hw_supp ⟨z, hzS⟩ hzw
    omega
  · rintro z ⟨hzS, hzw⟩
    have hlen : (w.takeUntil ⟨z, hzS⟩ hzw).length ≤ k :=
      (w.length_takeUntil_le_length hzw).trans_eq hw_len
    have hle : G.dist x z ≤ (w.takeUntil ⟨z, hzS⟩ hzw).length :=
      (dist_le ((w.takeUntil ⟨z, hzS⟩ hzw).map
        (Embedding.induce (S : Set (Fin n))).toHom)).trans_eq (Walk.length_map _ _)
    omega
  · rintro T hQT z ⟨hzS, hzw⟩
    have hT_supp : ∀ a ∈ (w.takeUntil ⟨z, hzS⟩ hzw).support, a.1 ∈ (T : Set (Fin n)) :=
      fun a ha ↦ hQT a.1 ⟨a.2, w.support_takeUntil_subset_support hzw ha⟩
    have hxT : x ∈ T := hQT x hxQ
    have hzT : z ∈ T := hQT z ⟨hzS, hzw⟩
    rw [distIn_eq hxT hzT]
    have hlen : (liftWalkSub (w.takeUntil ⟨z, hzS⟩ hzw) hT_supp).length ≤ k := by
      rw [length_liftWalkSub]
      exact (w.length_takeUntil_le_length hzw).trans_eq hw_len
    have hle : (G.induce (T : Set (Fin n))).dist ⟨x, hxT⟩ ⟨z, hzT⟩ ≤
        (liftWalkSub (w.takeUntil ⟨z, hzS⟩ hzw) hT_supp).length :=
      dist_le (liftWalkSub (w.takeUntil ⟨z, hzS⟩ hzw) hT_supp)
    omega
  · refine ⟨u.1, ⟨u.2, ?_⟩, y.1, ⟨y.2, w.end_mem_support⟩, hadj_uy⟩
    rwa [distIn_eq hr u.2]

private noncomputable def closedBallFin {n : ℕ} (G : SimpleGraph (Fin n)) (x₀ : Fin n)
    (ρ : ℕ) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun y ↦ G.dist x₀ y ≤ ρ) (Classical.decPred _) Finset.univ

private lemma mem_closedBallFin_iff {n : ℕ} {G : SimpleGraph (Fin n)} {x₀ y : Fin n} {ρ : ℕ} :
    y ∈ closedBallFin G x₀ ρ ↔ G.dist x₀ y ≤ ρ := by
  simp [closedBallFin, @Finset.mem_filter _ _ (Classical.decPred _)]

private lemma self_mem_closedBallFin {n : ℕ} (G : SimpleGraph (Fin n)) (x₀ : Fin n) (ρ : ℕ) :
    x₀ ∈ closedBallFin G x₀ ρ :=
  mem_closedBallFin_iff.mpr (by simp)

private lemma connected_induce_closedBallFin {n : ℕ} {G : SimpleGraph (Fin n)}
    (hConnG : G.Connected) (x₀ : Fin n) (ρ : ℕ) :
    (G.induce (closedBallFin G x₀ ρ : Set (Fin n))).Connected := by
  set B := (closedBallFin G x₀ ρ : Set (Fin n))
  have hxB : x₀ ∈ B := self_mem_closedBallFin G x₀ ρ
  have hreach : ∀ z : B, (G.induce B).Reachable ⟨x₀, hxB⟩ z := by
    rintro ⟨z, hzB⟩
    have hz_le : G.dist x₀ z ≤ ρ := mem_closedBallFin_iff.mp hzB
    obtain ⟨p, hp⟩ := hConnG.exists_walk_length_eq_dist x₀ z
    have hsupp : ∀ w ∈ p.support, w ∈ B := fun w hw ↦
      mem_closedBallFin_iff.mpr
        ((dist_le (p.takeUntil w hw)).trans
          ((p.length_takeUntil_le_length hw).trans (hp.le.trans hz_le)))
    exact ⟨p.induce B hsupp⟩
  exact { preconnected := fun a b ↦ (hreach a).symm.trans (hreach b), nonempty := ⟨⟨x₀, hxB⟩⟩ }

private lemma distIn_closedBallFin_le {n : ℕ} {G : SimpleGraph (Fin n)} (hConnG : G.Connected)
    {S : Finset (Fin n)} {x₀ : Fin n} {ρ : ℕ} (hsub : closedBallFin G x₀ ρ ⊆ S)
    {y : Fin n} (hy : y ∈ closedBallFin G x₀ ρ) :
    distIn G S x₀ y ≤ ρ := by
  have hxS : x₀ ∈ S := hsub (self_mem_closedBallFin G x₀ ρ)
  have hyS : y ∈ S := hsub hy
  rw [distIn_eq hxS hyS]
  have hy_le : G.dist x₀ y ≤ ρ := mem_closedBallFin_iff.mp hy
  obtain ⟨p, hp⟩ := hConnG.exists_walk_length_eq_dist x₀ y
  have hsupp : ∀ w ∈ p.support, w ∈ (S : Set (Fin n)) := fun w hw ↦
    hsub (mem_closedBallFin_iff.mpr
      ((dist_le (p.takeUntil w hw)).trans
        ((p.length_takeUntil_le_length hw).trans (hp.le.trans hy_le))))
  exact (dist_le (p.induce (S : Set (Fin n)) hsupp)).trans
    ((length_induce_walk p hsupp).le.trans (hp.le.trans hy_le))

private lemma exists_dist_eq_along_walk {n : ℕ} {G : SimpleGraph (Fin n)} (hConnG : G.Connected)
    {C : Finset (Fin n)} (p : Fin n) (target : ℕ) {u v : (C : Set (Fin n))}
    (w : (G.induce (C : Set (Fin n))).Walk u v)
    (hlo : G.dist p u.1 ≤ target) (hhi : target ≤ G.dist p v.1) :
    ∃ m ∈ C, G.dist p m = target := by
  induction w with
  | @nil a => exact ⟨a.1, a.2, by omega⟩
  | @cons a b _ hadj w' ih =>
    by_cases heq : G.dist p a.1 = target
    · exact ⟨a.1, a.2, heq⟩
    · have hadjG : G.Adj a.1 b.1 := hadj
      have hstep : G.dist p b.1 ≤ G.dist p a.1 + 1 :=
        (hConnG.dist_triangle (v := a.1)).trans
          (Nat.add_le_add_left (dist_le (Walk.cons hadjG Walk.nil)) _)
      exact ih (by omega) hhi

end InducedInfrastructure

/-! ### 2. Integer Division Bounds and Uniform Offset Padding Count -/

section OffsetCombinatorics

private lemma mul_le_and_lt_of_div_eq {m W k : ℕ} (hW : 0 < W) (h : m / W = k) :
    k * W ≤ m ∧ m < (k + 1) * W := by
  have hdiv := Nat.div_add_mod m W
  have hmod := Nat.mod_lt m hW
  rw [h, mul_comm W k] at hdiv
  refine ⟨by omega, ?_⟩
  calc m = k * W + m % W := by omega
    _ < k * W + W := by omega
    _ = (k + 1) * W := by ring

private lemma div_eq_of_mul_le_of_lt {m W k : ℕ} (hlo : k * W ≤ m) (hhi : m < (k + 1) * W) :
    m / W = k := by
  have hW : 0 < W := by
    by_contra h0
    have hWz : W = 0 := by omega
    subst hWz
    simp at hlo hhi
  apply le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hW).mpr hhi)
  · exact (Nat.le_div_iff_mul_le hW).mpr hlo

private lemma card_good_offsets_ge {W : ℕ} (a ρ : ℕ) (hW : 2 * ρ < W) :
    W - 2 * ρ ≤
      #(Finset.univ.filter fun o : Fin W ↦ ((a - ρ) + o.val) / W = ((a + ρ) + o.val) / W) := by
  have hW_pos : 0 < W := by omega
  let L := a - ρ
  let d := (a + ρ) - L
  have hd_le : d ≤ 2 * ρ := by omega
  have hR_eq : a + ρ = L + d := by omega
  let ψ : Fin (W - d) → Fin W := fun k ↦ ⟨(k.val + (W - L % W)) % W, Nat.mod_lt _ hW_pos⟩
  have hψ_mod : ∀ k : Fin (W - d), (L + (ψ k).val) % W = k.val := fun k ↦ by
    have hlt : L % W < W := Nat.mod_lt L hW_pos
    have hk_lt : k.val < W := by omega
    calc (L + ((k.val + (W - L % W)) % W)) % W
        = (L + (k.val + (W - L % W))) % W := Nat.add_mod_mod _ _ _
      _ = (L % W + (k.val + (W - L % W)) % W) % W := Nat.add_mod _ _ _
      _ = (L % W + (k.val + (W - L % W))) % W := Nat.add_mod_mod _ _ _
      _ = (k.val + W) % W := by congr 1; omega
      _ = k.val % W := Nat.add_mod_right _ _
      _ = k.val := Nat.mod_eq_of_lt hk_lt
  have hψ_inj : Function.Injective ψ := fun k₁ k₂ heq ↦
    Fin.ext (by rw [← hψ_mod k₁, ← hψ_mod k₂, heq])
  have hψ_mem : ∀ k : Fin (W - d),
      ψ k ∈ Finset.univ.filter
        (fun o : Fin W ↦ ((a - ρ) + o.val) / W = ((a + ρ) + o.val) / W) := by
    intro k
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change (L + (ψ k).val) / W = ((a + ρ) + (ψ k).val) / W
    rw [hR_eq]
    let q₁ := (L + (ψ k).val) / W
    have hdiv₁ : q₁ * W + k.val = L + (ψ k).val := by
      have hd₁ := Nat.div_add_mod (L + (ψ k).val) W
      rw [hψ_mod k, mul_comm W q₁] at hd₁
      exact hd₁
    have hkd_lt : k.val + d < W := by omega
    have hlo : q₁ * W ≤ (L + d) + (ψ k).val := by omega
    have hhi : (L + d) + (ψ k).val < (q₁ + 1) * W := by
      calc (L + d) + (ψ k).val = q₁ * W + (k.val + d) := by omega
        _ < q₁ * W + W := by omega
        _ = (q₁ + 1) * W := by ring
    exact (div_eq_of_mul_le_of_lt hlo hhi).symm
  have hcard : W - d ≤
      #(Finset.univ.filter fun o : Fin W ↦ ((a - ρ) + o.val) / W = ((a + ρ) + o.val) / W) := by
    have hinj := Finset.card_le_card_of_injOn ψ
      (s := (Finset.univ : Finset (Fin (W - d))))
      (fun k _ ↦ hψ_mem k) (fun _ _ _ _ h ↦ hψ_inj h)
    simpa only [Finset.card_univ, Fintype.card_fin] using hinj
  omega

private lemma div_eq_of_spread_le {W a ρ ℓ o : ℕ}
    (heq : ((a - ρ) + o) / W = ((a + ρ) + o) / W)
    (hlo : a ≤ ℓ + ρ) (hhi : ℓ ≤ a + ρ) :
    (ℓ + o) / W = (a + o) / W := by
  have h1 : ((a - ρ) + o) / W ≤ (ℓ + o) / W := Nat.div_le_div_right (by omega)
  have h2 : (ℓ + o) / W ≤ ((a + ρ) + o) / W := Nat.div_le_div_right (by omega)
  have h3 : ((a - ρ) + o) / W ≤ (a + o) / W := Nat.div_le_div_right (by omega)
  have h4 : (a + o) / W ≤ ((a + ρ) + o) / W := Nat.div_le_div_right (by omega)
  omega

end OffsetCombinatorics

/-! ### 3. Three-Round Fattened KPR Clusters and $K_{3,3}$-Minor Exclusion -/

section KPRClusters

private noncomputable def kprSlab₁ {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) (Δ : ℕ)
    (o₁ : Fin Δ) (k₁ : ℕ) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun u ↦ (G.dist ⟨0, by omega⟩ u + o₁.val) / Δ = k₁)
    (Classical.decPred _) Finset.univ

private noncomputable def kprCluster₁ {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) (Δ : ℕ)
    (o₁ : Fin Δ) (x : Fin n) : Finset (Fin n) :=
  compIn G (kprSlab₁ G hn Δ o₁ ((G.dist ⟨0, by omega⟩ x + o₁.val) / Δ)) x

private lemma self_mem_kprCluster₁ {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) (Δ : ℕ)
    (o₁ : Fin Δ) (x : Fin n) : x ∈ kprCluster₁ G hn Δ o₁ x :=
  self_mem_compIn (by rw [kprSlab₁, @Finset.mem_filter _ _ (Classical.decPred _)]; exact
    ⟨Finset.mem_univ _, rfl⟩)

private lemma kprCluster₁_eq_of_mem {n : ℕ} {G : SimpleGraph (Fin n)} {hn : 2 ≤ n} {Δ : ℕ}
    {o₁ : Fin Δ} {x y : Fin n} (hy : y ∈ kprCluster₁ G hn Δ o₁ x) :
    kprCluster₁ G hn Δ o₁ y = kprCluster₁ G hn Δ o₁ x := by
  have hy_slab : y ∈ kprSlab₁ G hn Δ o₁ ((G.dist ⟨0, by omega⟩ x + o₁.val) / Δ) :=
    compIn_subset _ _ _ hy
  have hk_eq : (G.dist ⟨0, by omega⟩ y + o₁.val) / Δ = (G.dist ⟨0, by omega⟩ x + o₁.val) / Δ :=
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hy_slab).2
  unfold kprCluster₁
  rw [hk_eq]
  exact compIn_eq_of_mem hy

private noncomputable def kprSlab₂ {n : ℕ} (G : SimpleGraph (Fin n)) (C₁ : Finset (Fin n))
    (hC₁ : C₁.Nonempty) (Δ : ℕ) (o₂ : Fin (2 * Δ)) (k₂ : ℕ) : Finset (Fin n) :=
  @Finset.filter (Fin n)
    (fun u ↦ (distIn G C₁ (C₁.min' hC₁) u + o₂.val) / (2 * Δ) = k₂)
    (Classical.decPred _) C₁

private noncomputable def kprCluster₂ {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) (Δ : ℕ)
    (o₁ : Fin Δ) (o₂ : Fin (2 * Δ)) (x : Fin n) : Finset (Fin n) :=
  let C₁ := kprCluster₁ G hn Δ o₁ x
  let hC₁ : C₁.Nonempty := ⟨x, self_mem_kprCluster₁ G hn Δ o₁ x⟩
  let k₂ := (distIn G C₁ (C₁.min' hC₁) x + o₂.val) / (2 * Δ)
  compIn G (kprSlab₂ G C₁ hC₁ Δ o₂ k₂) x

private lemma self_mem_kprCluster₂ {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) (Δ : ℕ)
    (o₁ : Fin Δ) (o₂ : Fin (2 * Δ)) (x : Fin n) : x ∈ kprCluster₂ G hn Δ o₁ o₂ x := by
  dsimp only [kprCluster₂, kprSlab₂]
  apply self_mem_compIn
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨self_mem_kprCluster₁ G hn Δ o₁ x, rfl⟩

private lemma kprCluster₂_subset_kprCluster₁ {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (Δ : ℕ) (o₁ : Fin Δ) (o₂ : Fin (2 * Δ)) (x : Fin n) :
    kprCluster₂ G hn Δ o₁ o₂ x ⊆ kprCluster₁ G hn Δ o₁ x := by
  intro y hy
  exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (compIn_subset _ _ _ hy)).1

private lemma kprCluster₂_eq_of_mem {n : ℕ} {G : SimpleGraph (Fin n)} {hn : 2 ≤ n} {Δ : ℕ}
    {o₁ : Fin Δ} {o₂ : Fin (2 * Δ)} {x y : Fin n} (hy : y ∈ kprCluster₂ G hn Δ o₁ o₂ x) :
    kprCluster₂ G hn Δ o₁ o₂ y = kprCluster₂ G hn Δ o₁ o₂ x := by
  have hy₁ : y ∈ kprCluster₁ G hn Δ o₁ x := kprCluster₂_subset_kprCluster₁ G hn Δ o₁ o₂ x hy
  have hC₁_eq : kprCluster₁ G hn Δ o₁ y = kprCluster₁ G hn Δ o₁ x := kprCluster₁_eq_of_mem hy₁
  set C₁ := kprCluster₁ G hn Δ o₁ x
  have hC₁ : C₁.Nonempty := ⟨x, self_mem_kprCluster₁ G hn Δ o₁ x⟩
  have hy_slab : y ∈ kprSlab₂ G C₁ hC₁ Δ o₂
      ((distIn G C₁ (C₁.min' hC₁) x + o₂.val) / (2 * Δ)) := compIn_subset _ _ _ hy
  have hk_eq : (distIn G C₁ (C₁.min' hC₁) y + o₂.val) / (2 * Δ) =
      (distIn G C₁ (C₁.min' hC₁) x + o₂.val) / (2 * Δ) :=
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hy_slab).2
  unfold kprCluster₂
  simp only [hC₁_eq]
  change compIn G (kprSlab₂ G C₁ hC₁ Δ o₂ ((distIn G C₁ (C₁.min' hC₁) y + o₂.val) / (2 * Δ))) y =
    compIn G (kprSlab₂ G C₁ hC₁ Δ o₂ ((distIn G C₁ (C₁.min' hC₁) x + o₂.val) / (2 * Δ))) x
  rw [hk_eq]
  exact compIn_eq_of_mem hy

private noncomputable def fatSlab₂ {n : ℕ} (G : SimpleGraph (Fin n)) (C₁ : Finset (Fin n))
    (hC₁ : C₁.Nonempty) (Δ : ℕ) (o₂ : Fin (2 * Δ)) (k₂ : ℕ) : Finset (Fin n) :=
  @Finset.filter (Fin n)
    (fun u ↦ 2 * (k₂ - 1) * Δ ≤ distIn G C₁ (C₁.min' hC₁) u + o₂.val ∧
      distIn G C₁ (C₁.min' hC₁) u + o₂.val < (2 * k₂ + 3) * Δ)
    (Classical.decPred _) C₁

private noncomputable def fatCluster₂ {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) (Δ : ℕ)
    (o₁ : Fin Δ) (o₂ : Fin (2 * Δ)) (x : Fin n) : Finset (Fin n) :=
  let C₁ := kprCluster₁ G hn Δ o₁ x
  let hC₁ : C₁.Nonempty := ⟨x, self_mem_kprCluster₁ G hn Δ o₁ x⟩
  let C₂ := kprCluster₂ G hn Δ o₁ o₂ x
  let hC₂ : C₂.Nonempty := ⟨x, self_mem_kprCluster₂ G hn Δ o₁ o₂ x⟩
  let r₃ := C₂.min' hC₂
  let k₂ := (distIn G C₁ (C₁.min' hC₁) r₃ + o₂.val) / (2 * Δ)
  compIn G (fatSlab₂ G C₁ hC₁ Δ o₂ k₂) r₃

private lemma kprCluster₂_subset_fatCluster₂ {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (o₁ : Fin Δ) (o₂ : Fin (2 * Δ)) (x : Fin n) :
    kprCluster₂ G hn Δ o₁ o₂ x ⊆ fatCluster₂ G hn Δ o₁ o₂ x := by
  set C₁ := kprCluster₁ G hn Δ o₁ x
  have hC₁ : C₁.Nonempty := ⟨x, self_mem_kprCluster₁ G hn Δ o₁ x⟩
  set C₂ := kprCluster₂ G hn Δ o₁ o₂ x
  have hC₂ : C₂.Nonempty := ⟨x, self_mem_kprCluster₂ G hn Δ o₁ o₂ x⟩
  set r₃ := C₂.min' hC₂
  have hr₃_C₂ : r₃ ∈ C₂ := Finset.min'_mem C₂ hC₂
  have hslab_x : x ∈ kprSlab₂ G C₁ hC₁ Δ o₂
      ((distIn G C₁ (C₁.min' hC₁) x + o₂.val) / (2 * Δ)) := by
    rw [kprSlab₂, @Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨self_mem_kprCluster₁ G hn Δ o₁ x, rfl⟩
  have hC₂_conn : (G.induce (C₂ : Set (Fin n))).Connected := connected_induce_compIn hslab_x
  have hr₃_slab : r₃ ∈ kprSlab₂ G C₁ hC₁ Δ o₂
      ((distIn G C₁ (C₁.min' hC₁) x + o₂.val) / (2 * Δ)) := compIn_subset _ _ _ hr₃_C₂
  have hk_r₃ : (distIn G C₁ (C₁.min' hC₁) r₃ + o₂.val) / (2 * Δ) =
      (distIn G C₁ (C₁.min' hC₁) x + o₂.val) / (2 * Δ) :=
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hr₃_slab).2
  set k₂ := (distIn G C₁ (C₁.min' hC₁) r₃ + o₂.val) / (2 * Δ)
  have hsub_fat : ∀ u ∈ (C₂ : Set (Fin n)), u ∈ fatSlab₂ G C₁ hC₁ Δ o₂ k₂ := by
    intro u hu
    have hu_slab : u ∈ kprSlab₂ G C₁ hC₁ Δ o₂
        ((distIn G C₁ (C₁.min' hC₁) x + o₂.val) / (2 * Δ)) := compIn_subset _ _ _ hu
    obtain ⟨huC₁, hu_div⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu_slab
    rw [← hk_r₃] at hu_div
    obtain ⟨hlo, hhi⟩ := mul_le_and_lt_of_div_eq (by omega) hu_div
    rw [fatSlab₂, @Finset.mem_filter _ _ (Classical.decPred _)]
    refine ⟨huC₁, ?_, ?_⟩
    · have : 2 * (k₂ - 1) * Δ ≤ k₂ * (2 * Δ) := by
        calc 2 * (k₂ - 1) * Δ = (k₂ - 1) * (2 * Δ) := by ring
          _ ≤ k₂ * (2 * Δ) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
    · calc distIn G C₁ (C₁.min' hC₁) u + o₂.val
          < (k₂ + 1) * (2 * Δ) := hhi
        _ = (2 * k₂ + 2) * Δ := by ring
        _ < (2 * k₂ + 3) * Δ := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  intro y hy
  exact subset_compIn_of_connected hsub_fat hC₂_conn hr₃_C₂ y hy

private lemma fatCluster₂_eq_of_mem_kprCluster₂ {n : ℕ} {G : SimpleGraph (Fin n)} {hn : 2 ≤ n}
    {Δ : ℕ} {o₁ : Fin Δ} {o₂ : Fin (2 * Δ)} {x y : Fin n} (hy : y ∈ kprCluster₂ G hn Δ o₁ o₂ x) :
    fatCluster₂ G hn Δ o₁ o₂ y = fatCluster₂ G hn Δ o₁ o₂ x := by
  have hy₁ : y ∈ kprCluster₁ G hn Δ o₁ x := kprCluster₂_subset_kprCluster₁ G hn Δ o₁ o₂ x hy
  have hC₁_eq : kprCluster₁ G hn Δ o₁ y = kprCluster₁ G hn Δ o₁ x := kprCluster₁_eq_of_mem hy₁
  have hC₂_eq : kprCluster₂ G hn Δ o₁ o₂ y = kprCluster₂ G hn Δ o₁ o₂ x :=
    kprCluster₂_eq_of_mem hy
  unfold fatCluster₂
  simp only [hC₁_eq, hC₂_eq]

private noncomputable def kprSlab₃ {n : ℕ} (G : SimpleGraph (Fin n)) (C₂ C₂_fat : Finset (Fin n))
    (hC₂ : C₂.Nonempty) (Δ : ℕ) (o₃ : Fin (6 * Δ)) (k₃ : ℕ) : Finset (Fin n) :=
  @Finset.filter (Fin n)
    (fun u ↦ (distIn G C₂_fat (C₂.min' hC₂) u + o₃.val) / (6 * Δ) = k₃)
    (Classical.decPred _) C₂

private noncomputable def kprCluster₃ {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) (Δ : ℕ)
    (o₁ : Fin Δ) (o₂ : Fin (2 * Δ)) (o₃ : Fin (6 * Δ)) (x : Fin n) : Finset (Fin n) :=
  let C₂ := kprCluster₂ G hn Δ o₁ o₂ x
  let hC₂ : C₂.Nonempty := ⟨x, self_mem_kprCluster₂ G hn Δ o₁ o₂ x⟩
  let C₂_fat := fatCluster₂ G hn Δ o₁ o₂ x
  let k₃ := (distIn G C₂_fat (C₂.min' hC₂) x + o₃.val) / (6 * Δ)
  compIn G (kprSlab₃ G C₂ C₂_fat hC₂ Δ o₃ k₃) x

private lemma self_mem_kprCluster₃ {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) (Δ : ℕ)
    (o₁ : Fin Δ) (o₂ : Fin (2 * Δ)) (o₃ : Fin (6 * Δ)) (x : Fin n) :
    x ∈ kprCluster₃ G hn Δ o₁ o₂ o₃ x := by
  dsimp only [kprCluster₃, kprSlab₃]
  apply self_mem_compIn
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨self_mem_kprCluster₂ G hn Δ o₁ o₂ x, rfl⟩

private lemma kprCluster₃_subset_kprCluster₂ {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (Δ : ℕ) (o₁ : Fin Δ) (o₂ : Fin (2 * Δ)) (o₃ : Fin (6 * Δ)) (x : Fin n) :
    kprCluster₃ G hn Δ o₁ o₂ o₃ x ⊆ kprCluster₂ G hn Δ o₁ o₂ x := by
  intro y hy
  exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (compIn_subset _ _ _ hy)).1

private lemma kprCluster₃_eq_of_mem {n : ℕ} {G : SimpleGraph (Fin n)} {hn : 2 ≤ n} {Δ : ℕ}
    {o₁ : Fin Δ} {o₂ : Fin (2 * Δ)} {o₃ : Fin (6 * Δ)} {x y : Fin n}
    (hy : y ∈ kprCluster₃ G hn Δ o₁ o₂ o₃ x) :
    kprCluster₃ G hn Δ o₁ o₂ o₃ y = kprCluster₃ G hn Δ o₁ o₂ o₃ x := by
  have hy₂ : y ∈ kprCluster₂ G hn Δ o₁ o₂ x :=
    kprCluster₃_subset_kprCluster₂ G hn Δ o₁ o₂ o₃ x hy
  have hC₂_eq : kprCluster₂ G hn Δ o₁ o₂ y = kprCluster₂ G hn Δ o₁ o₂ x :=
    kprCluster₂_eq_of_mem hy₂
  have hfat_eq : fatCluster₂ G hn Δ o₁ o₂ y = fatCluster₂ G hn Δ o₁ o₂ x :=
    fatCluster₂_eq_of_mem_kprCluster₂ hy₂
  set C₂ := kprCluster₂ G hn Δ o₁ o₂ x
  have hC₂ : C₂.Nonempty := ⟨x, self_mem_kprCluster₂ G hn Δ o₁ o₂ x⟩
  set C₂_fat := fatCluster₂ G hn Δ o₁ o₂ x
  have hy_slab : y ∈ kprSlab₃ G C₂ C₂_fat hC₂ Δ o₃
      ((distIn G C₂_fat (C₂.min' hC₂) x + o₃.val) / (6 * Δ)) := compIn_subset _ _ _ hy
  have hk_eq : (distIn G C₂_fat (C₂.min' hC₂) y + o₃.val) / (6 * Δ) =
      (distIn G C₂_fat (C₂.min' hC₂) x + o₃.val) / (6 * Δ) :=
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hy_slab).2
  unfold kprCluster₃
  simp only [hC₂_eq, hfat_eq]
  change compIn G (kprSlab₃ G C₂ C₂_fat hC₂ Δ o₃
      ((distIn G C₂_fat (C₂.min' hC₂) y + o₃.val) / (6 * Δ))) y =
    compIn G (kprSlab₃ G C₂ C₂_fat hC₂ Δ o₃
      ((distIn G C₂_fat (C₂.min' hC₂) x + o₃.val) / (6 * Δ))) x
  rw [hk_eq]
  exact compIn_eq_of_mem hy

private lemma isMinor_k33_of_six_parts {n : ℕ} {G : SimpleGraph (Fin n)} (hConnG : G.Connected)
    {Δ : ℕ} {A₁ A₂ A₃ : Set (Fin n)}
    (hA₁_ne : A₁.Nonempty) (hA₂_ne : A₂.Nonempty) (hA₃_ne : A₃.Nonempty)
    (hA₁_conn : (G.induce A₁).Connected) (hA₂_conn : (G.induce A₂).Connected)
    (hA₃_conn : (G.induce A₃).Connected)
    (hA₁₂ : Disjoint A₁ A₂) (hA₁₃ : Disjoint A₁ A₃) (hA₂₃ : Disjoint A₂ A₃)
    (pt : Fin 3 → Fin n)
    (hpt_sep : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → 20 * Δ ≤ G.dist (pt j₁) (pt j₂))
    (B_leg : Fin 3 → Set (Fin n))
    (hB_mem : ∀ j, pt j ∈ B_leg j)
    (hB_conn : ∀ j, (G.induce (B_leg j)).Connected)
    (hB_d₁ : ∀ j, Disjoint A₁ (B_leg j))
    (hB_d₂ : ∀ j, Disjoint A₂ (B_leg j))
    (hB_d₃ : ∀ j, Disjoint A₃ (B_leg j))
    (hB_rad : ∀ j, ∀ w ∈ B_leg j, G.dist (pt j) w < 10 * Δ)
    (hB_adj₁ : ∀ j, ∃ u ∈ A₁, ∃ w ∈ B_leg j, G.Adj u w)
    (hB_adj₂ : ∀ j, ∃ u ∈ A₂, ∃ w ∈ B_leg j, G.Adj u w)
    (hB_adj₃ : ∀ j, ∃ u ∈ A₃, ∃ w ∈ B_leg j, G.Adj u w) :
    IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  let leftSet : Fin 3 → Set (Fin n) := fun
    | 0 => A₁
    | 1 => A₂
    | 2 => A₃
  let model : Fin 3 ⊕ Fin 3 → Set (Fin n) := Sum.elim leftSet B_leg
  rw [isMinor_iff]
  refine ⟨model, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (i | j)
    · fin_cases i
      · exact hA₁_ne
      · exact hA₂_ne
      · exact hA₃_ne
    · exact ⟨pt j, hB_mem j⟩
  · rintro (i | j)
    · fin_cases i
      · exact hA₁_conn
      · exact hA₂_conn
      · exact hA₃_conn
    · exact hB_conn j
  · intro u v hne
    rcases u with i | j <;> rcases v with i' | j'
    · fin_cases i <;> fin_cases i' <;>
        first
          | exact (hne rfl).elim
          | exact hA₁₂ | exact hA₁₂.symm
          | exact hA₁₃ | exact hA₁₃.symm
          | exact hA₂₃ | exact hA₂₃.symm
    · fin_cases i
      · exact hB_d₁ j'
      · exact hB_d₂ j'
      · exact hB_d₃ j'
    · fin_cases i'
      · exact (hB_d₁ j).symm
      · exact (hB_d₂ j).symm
      · exact (hB_d₃ j).symm
    · have hjne : j ≠ j' := fun h ↦ hne (congrArg Sum.inr h)
      refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
      have hd₁ := hB_rad j w hw₁
      have hd₂ := hB_rad j' w hw₂
      have hsep := hpt_sep j j' hjne
      have htri : G.dist (pt j) (pt j') ≤ G.dist (pt j) w + G.dist w (pt j') :=
        hConnG.dist_triangle
      rw [SimpleGraph.dist_comm (u := w) (v := pt j')] at htri
      omega
  · intro u v hadj
    have hpair : ∀ (i j : Fin 3), ∃ x ∈ leftSet i, ∃ y ∈ B_leg j, G.Adj x y := fun i j ↦ by
      fin_cases i
      · exact hB_adj₁ j
      · exact hB_adj₂ j
      · exact hB_adj₃ j
    rcases u with i | j <;> rcases v with i' | j'
    · simp [completeBipartiteGraph] at hadj
    · exact hpair i j'
    · obtain ⟨x, hx, y, hy, hxy⟩ := hpair i' j
      exact ⟨y, hy, x, hx, hxy.symm⟩
    · simp [completeBipartiteGraph] at hadj

private lemma fatSlab₂_mem_iff_of_two_le {n : ℕ} (G : SimpleGraph (Fin n)) (C₁ : Finset (Fin n))
    (hC₁ : C₁.Nonempty) (Δ : ℕ) (o₂ : Fin (2 * Δ)) {k₂ : ℕ} (hk₂ : 2 ≤ k₂) (u : Fin n) :
    u ∈ fatSlab₂ G C₁ hC₁ Δ o₂ k₂ ↔
      u ∈ C₁ ∧
        (k₂ * (2 * Δ) - o₂.val) - 2 * Δ ≤ distIn G C₁ (C₁.min' hC₁) u ∧
        distIn G C₁ (C₁.min' hC₁) u < (k₂ * (2 * Δ) - o₂.val) + 3 * Δ := by
  rw [fatSlab₂, @Finset.mem_filter _ _ (Classical.decPred _)]
  have ho₂_lt : o₂.val < 2 * Δ := o₂.2
  have hk₂_mul : 4 * Δ ≤ k₂ * (2 * Δ) := by
    calc 4 * Δ = 2 * (2 * Δ) := by ring
      _ ≤ k₂ * (2 * Δ) := Nat.mul_le_mul_right _ hk₂
  have hmul_lo : 2 * (k₂ - 1) * Δ + 2 * Δ = k₂ * (2 * Δ) := by
    calc 2 * (k₂ - 1) * Δ + 2 * Δ = ((k₂ - 1) + 1) * (2 * Δ) := by ring
      _ = k₂ * (2 * Δ) := by rw [Nat.sub_add_cancel (by omega)]
  have hmul_hi : (2 * k₂ + 3) * Δ = k₂ * (2 * Δ) + 3 * Δ := by ring
  set L := distIn G C₁ (C₁.min' hC₁) u
  set P := k₂ * (2 * Δ)
  refine ⟨fun ⟨hu, h1, h2⟩ ↦ ⟨hu, by omega, by omega⟩,
    fun ⟨hu, h1, h2⟩ ↦ ⟨hu, by omega, by omega⟩⟩

private def ballSet {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (r : Fin n)
    (R : ℕ) : Set (Fin n) :=
  {v : Fin n | v ∈ S ∧ distIn G S r v ≤ R}

private lemma connected_induce_univFin {n : ℕ} {G : SimpleGraph (Fin n)}
    (hConnG : G.Connected) : (G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))).Connected :=
  let eqv : G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n)) ≃g G :=
    { toEquiv := ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      map_rel_iff' := Iff.rfl }
  eqv.symm.connected_iff.mp hConnG

private lemma distIn_univFin {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    distIn G Finset.univ u v = G.dist u v := by
  let eqv : G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n)) ≃g G :=
    { toEquiv := ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      map_rel_iff' := Iff.rfl }
  rw [distIn_eq (Finset.mem_univ u) (Finset.mem_univ v)]
  exact (eqv.dist_eq ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩).symm

private lemma three_points_sep_of_dist_ge {n : ℕ} {G : SimpleGraph (Fin n)} (hConnG : G.Connected)
    {C : Finset (Fin n)} (hC_conn : (G.induce (C : Set (Fin n))).Connected) {Δ : ℕ}
    {p q : Fin n} (hp : p ∈ C) (hq : q ∈ C) (hge : 40 * Δ ≤ G.dist p q) :
    ∃ pt : Fin 3 → Fin n,
      (∀ j, pt j ∈ C) ∧ ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → 20 * Δ ≤ G.dist (pt j₁) (pt j₂) := by
  obtain ⟨w_pq⟩ := hC_conn.preconnected ⟨p, hp⟩ ⟨q, hq⟩
  obtain ⟨m, hmC, hpm⟩ := exists_dist_eq_along_walk hConnG p (20 * Δ) w_pq
    (by simp) (show 20 * Δ ≤ G.dist p (⟨q, hq⟩ : (C : Set (Fin n))).1 by dsimp; omega)
  have hmq : 20 * Δ ≤ G.dist m q := by
    have htri : G.dist p q ≤ G.dist p m + G.dist m q := hConnG.dist_triangle
    omega
  refine ⟨![p, m, q], fun j ↦ by fin_cases j <;> assumption, fun j₁ j₂ hne ↦ ?_⟩
  fin_cases j₁ <;> fin_cases j₂ <;> dsimp
  · exact (hne rfl).elim
  · exact hpm.ge
  · omega
  · rw [SimpleGraph.dist_comm]; exact hpm.ge
  · exact (hne rfl).elim
  · exact hmq
  · rw [SimpleGraph.dist_comm]; omega
  · rw [SimpleGraph.dist_comm]; exact hmq
  · exact (hne rfl).elim

private lemma exists_kpr_witness_leg {n : ℕ} {G : SimpleGraph (Fin n)} (hConnG : G.Connected)
    {C₁ C₂_fat : Finset (Fin n)} {r₁ r₂ r₃ : Fin n} {Δ a₁ a₂ a₃ : ℕ}
    (hr₂ : r₂ ∈ C₁) (hr₃ : r₃ ∈ C₂_fat)
    (hC₁_conn : (G.induce (C₁ : Set (Fin n))).Connected)
    (hC₂_fat_conn : (G.induce (C₂_fat : Set (Fin n))).Connected)
    (hC₂_fat_sub_C₁ : C₂_fat ⊆ C₁)
    (ha₁ : Δ < a₁) (ha₂ : 2 * Δ < a₂) (ha₃ : 6 * Δ < a₃)
    (hC₁_lo : ∀ u ∈ C₁, a₁ ≤ G.dist r₁ u)
    (hfat_lo : ∀ u ∈ C₂_fat, a₂ - 2 * Δ ≤ distIn G C₁ r₂ u)
    (hQ₁_trap : ∀ {y : Fin n} (Q : Set (Fin n)), y ∈ C₁ → y ∈ Q → (G.induce Q).Connected →
      (∀ w ∈ Q, a₁ ≤ G.dist r₁ w ∧ G.dist r₁ w ≤ G.dist r₁ y) → ∀ w ∈ Q, w ∈ C₁)
    (hfat_trap : ∀ {y : Fin n} (Q : Set (Fin n)), y ∈ C₂_fat → y ∈ Q → (G.induce Q).Connected →
      (∀ w ∈ Q, w ∈ C₁ ∧ a₂ - 2 * Δ ≤ distIn G C₁ r₂ w ∧ distIn G C₁ r₂ w < a₂ + 3 * Δ) →
      ∀ w ∈ Q, w ∈ C₂_fat)
    {x : Fin n} (hx_fat : x ∈ C₂_fat)
    (hx_r₁ : a₁ ≤ G.dist r₁ x ∧ G.dist r₁ x < a₁ + Δ)
    (hx_r₂ : a₂ ≤ distIn G C₁ r₂ x ∧ distIn G C₁ r₂ x < a₂ + 2 * Δ)
    (hx_r₃ : a₃ ≤ distIn G C₂_fat r₃ x ∧ distIn G C₂_fat r₃ x < a₃ + 6 * Δ) :
    ∃ B : Set (Fin n),
      x ∈ B ∧ (G.induce B).Connected ∧
      Disjoint (ballSet G Finset.univ r₁ (a₁ - 1)) B ∧
      Disjoint (ballSet G C₁ r₂ (a₂ - 2 * Δ - 1)) B ∧
      Disjoint (ballSet G C₂_fat r₃ (a₃ - 4 * Δ - 1)) B ∧
      (∀ w ∈ B, G.dist x w < 10 * Δ) ∧
      (∃ u ∈ ballSet G Finset.univ r₁ (a₁ - 1), ∃ w ∈ B, G.Adj u w) ∧
      (∃ u ∈ ballSet G C₁ r₂ (a₂ - 2 * Δ - 1), ∃ w ∈ B, G.Adj u w) ∧
      (∃ u ∈ ballSet G C₂_fat r₃ (a₃ - 4 * Δ - 1), ∃ w ∈ B, G.Adj u w) := by
  have hxC₁ : x ∈ C₁ := hC₂_fat_sub_C₁ hx_fat
  have huniv_conn := connected_induce_univFin hConnG
  obtain ⟨Q₁, hxQ₁, _, hQ₁_conn, hQ₁_r₁, hQ₁_dist, hQ₁_in, hQ₁_adj⟩ :=
    exists_short_leg_in huniv_conn (Finset.mem_univ r₁) (Finset.mem_univ x)
      (t := a₁) (M := a₁ + Δ) (by omega)
      (by rw [distIn_univFin]; exact hx_r₁.1) (by rw [distIn_univFin]; exact hx_r₁.2)
  have hQ₁_sub_C₁ : ∀ w ∈ Q₁, w ∈ C₁ := by
    refine hQ₁_trap Q₁ hxC₁ hxQ₁ hQ₁_conn fun w hw ↦ ?_
    have hb := hQ₁_r₁ w hw
    rwa [distIn_univFin, distIn_univFin] at hb
  have hQ₁_sub_fat : ∀ w ∈ Q₁, w ∈ C₂_fat := by
    refine hfat_trap Q₁ hx_fat hxQ₁ hQ₁_conn fun w hw ↦ ?_
    have hwC₁ : w ∈ C₁ := hQ₁_sub_C₁ w hw
    have hdw : distIn G C₁ x w < Δ := by
      simpa [Nat.add_sub_cancel_left] using hQ₁_in C₁ hQ₁_sub_C₁ w hw
    have htri₁ := distIn_triangle hC₁_conn hr₂ hwC₁ hxC₁
    rw [distIn_comm G C₁ w x] at htri₁
    have htri₂ := distIn_triangle hC₁_conn hr₂ hxC₁ hwC₁
    exact ⟨hwC₁, by omega, by omega⟩
  obtain ⟨Q₂, hxQ₂, hQ₂_C₁, hQ₂_conn, hQ₂_r₂, hQ₂_dist, hQ₂_in, hQ₂_adj⟩ :=
    exists_short_leg_in hC₁_conn hr₂ hxC₁
      (t := a₂ - 2 * Δ) (M := a₂ + 2 * Δ) (by omega) (by omega) hx_r₂.2
  have hQ₂_sub_fat : ∀ w ∈ Q₂, w ∈ C₂_fat := by
    refine hfat_trap Q₂ hx_fat hxQ₂ hQ₂_conn fun w hw ↦ ?_
    have hb := hQ₂_r₂ w hw
    exact ⟨hQ₂_C₁ w hw, hb.1, by omega⟩
  obtain ⟨Q₃, hxQ₃, hQ₃_fat, hQ₃_conn, hQ₃_r₃, hQ₃_dist, _, hQ₃_adj⟩ :=
    exists_short_leg_in hC₂_fat_conn hr₃ hx_fat
      (t := a₃ - 4 * Δ) (M := a₃ + 6 * Δ) (by omega) (by omega) hx_r₃.2
  let B : Set (Fin n) := (Q₁ ∪ Q₂) ∪ Q₃
  have hB_sub_fat : ∀ w ∈ B, w ∈ C₂_fat := by
    rintro w ((hw | hw) | hw)
    · exact hQ₁_sub_fat w hw
    · exact hQ₂_sub_fat w hw
    · exact hQ₃_fat w hw
  refine ⟨B, Or.inl (Or.inl hxQ₁),
    connected_induce_union_of_mem
      (connected_induce_union_of_mem hQ₁_conn hQ₂_conn hxQ₁ hxQ₂) hQ₃_conn
      (Or.inl hxQ₁) hxQ₃,
    Set.disjoint_left.mpr fun w ⟨_, hwA₁⟩ hwB ↦ by
      rw [distIn_univFin] at hwA₁
      have := hC₁_lo w (hC₂_fat_sub_C₁ (hB_sub_fat w hwB)); omega,
    Set.disjoint_left.mpr fun w ⟨_, hwA₂⟩ hwB ↦ by
      have := hfat_lo w (hB_sub_fat w hwB); omega,
    Set.disjoint_left.mpr fun w ⟨_, hwA₃⟩ hwB ↦ ?_,
    ?_, ?_, ?_, ?_⟩
  · rcases hwB with (hw₁ | hw₂) | hw₃
    · have hdw : distIn G C₂_fat x w < Δ := by
        simpa [Nat.add_sub_cancel_left] using hQ₁_in C₂_fat hQ₁_sub_fat w hw₁
      have htri := distIn_triangle hC₂_fat_conn hr₃ (hQ₁_sub_fat w hw₁) hx_fat
      rw [distIn_comm G C₂_fat w x] at htri
      omega
    · have hdw : distIn G C₂_fat x w < 4 * Δ := by
        have hsub_eq : (a₂ + 2 * Δ) - (a₂ - 2 * Δ) = 4 * Δ := by omega
        simpa [hsub_eq] using hQ₂_in C₂_fat hQ₂_sub_fat w hw₂
      have htri := distIn_triangle hC₂_fat_conn hr₃ (hQ₂_sub_fat w hw₂) hx_fat
      rw [distIn_comm G C₂_fat w x] at htri
      omega
    · have := (hQ₃_r₃ w hw₃).1; omega
  · rintro w ((hw₁ | hw₂) | hw₃)
    · have hlt := hQ₁_dist w hw₁; omega
    · have hlt := hQ₂_dist w hw₂; omega
    · have hlt := hQ₃_dist w hw₃; omega
  · obtain ⟨u, hu, w, hw, hadj⟩ := hQ₁_adj
    exact ⟨u, hu, w, Or.inl (Or.inl hw), hadj⟩
  · obtain ⟨u, hu, w, hw, hadj⟩ := hQ₂_adj
    exact ⟨u, hu, w, Or.inl (Or.inr hw), hadj⟩
  · obtain ⟨u, hu, w, hw, hadj⟩ := hQ₃_adj
    exact ⟨u, hu, w, Or.inr hw, hadj⟩

private lemma diam_lt_of_three_shell_system {n : ℕ} {G : SimpleGraph (Fin n)} (hConnG : G.Connected)
    (hNoK33 : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G)
    {C₁ C₂_fat C₃ : Finset (Fin n)} {r₁ r₂ r₃ : Fin n} {Δ a₁ a₂ a₃ : ℕ}
    (hr₂ : r₂ ∈ C₁) (hr₃ : r₃ ∈ C₂_fat)
    (hC₁_conn : (G.induce (C₁ : Set (Fin n))).Connected)
    (hC₂_fat_conn : (G.induce (C₂_fat : Set (Fin n))).Connected)
    (hC₃_conn : (G.induce (C₃ : Set (Fin n))).Connected)
    (hC₃_sub_fat : C₃ ⊆ C₂_fat) (hC₂_fat_sub_C₁ : C₂_fat ⊆ C₁)
    (ha₁ : Δ < a₁) (ha₂ : 2 * Δ < a₂) (ha₃ : 6 * Δ < a₃)
    (hC₁_lo : ∀ u ∈ C₁, a₁ ≤ G.dist r₁ u)
    (hfat_lo : ∀ u ∈ C₂_fat, a₂ - 2 * Δ ≤ distIn G C₁ r₂ u)
    (hC₃_r₁ : ∀ x ∈ C₃, a₁ ≤ G.dist r₁ x ∧ G.dist r₁ x < a₁ + Δ)
    (hC₃_r₂ : ∀ x ∈ C₃, a₂ ≤ distIn G C₁ r₂ x ∧ distIn G C₁ r₂ x < a₂ + 2 * Δ)
    (hC₃_r₃ : ∀ x ∈ C₃, a₃ ≤ distIn G C₂_fat r₃ x ∧ distIn G C₂_fat r₃ x < a₃ + 6 * Δ)
    (hQ₁_trap : ∀ {y : Fin n} (Q : Set (Fin n)), y ∈ C₁ → y ∈ Q → (G.induce Q).Connected →
      (∀ w ∈ Q, a₁ ≤ G.dist r₁ w ∧ G.dist r₁ w ≤ G.dist r₁ y) → ∀ w ∈ Q, w ∈ C₁)
    (hfat_trap : ∀ {y : Fin n} (Q : Set (Fin n)), y ∈ C₂_fat → y ∈ Q → (G.induce Q).Connected →
      (∀ w ∈ Q, w ∈ C₁ ∧ a₂ - 2 * Δ ≤ distIn G C₁ r₂ w ∧ distIn G C₁ r₂ w < a₂ + 3 * Δ) →
      ∀ w ∈ Q, w ∈ C₂_fat)
    {p q : Fin n} (hp : p ∈ C₃) (hq : q ∈ C₃) :
    G.dist p q < 40 * Δ := by
  by_contra hge
  push Not at hge
  obtain ⟨pt, hpt_C₃, hpt_sep⟩ := three_points_sep_of_dist_ge hConnG hC₃_conn hp hq hge
  have huniv_conn := connected_induce_univFin hConnG
  have hA₁_ne : (ballSet G Finset.univ r₁ (a₁ - 1)).Nonempty :=
    ⟨r₁, Finset.mem_univ _, by simp [distIn_self]⟩
  have hA₂_ne : (ballSet G C₁ r₂ (a₂ - 2 * Δ - 1)).Nonempty := ⟨r₂, hr₂, by simp [distIn_self]⟩
  have hA₃_ne : (ballSet G C₂_fat r₃ (a₃ - 4 * Δ - 1)).Nonempty :=
    ⟨r₃, hr₃, by simp [distIn_self]⟩
  have hA₁_conn : (G.induce (ballSet G Finset.univ r₁ (a₁ - 1))).Connected :=
    connected_induce_ballIn huniv_conn (Finset.mem_univ r₁) (a₁ - 1)
  have hA₂_conn : (G.induce (ballSet G C₁ r₂ (a₂ - 2 * Δ - 1))).Connected :=
    connected_induce_ballIn hC₁_conn hr₂ (a₂ - 2 * Δ - 1)
  have hA₃_conn : (G.induce (ballSet G C₂_fat r₃ (a₃ - 4 * Δ - 1))).Connected :=
    connected_induce_ballIn hC₂_fat_conn hr₃ (a₃ - 4 * Δ - 1)
  choose B_leg hB_leg using fun j : Fin 3 ↦
    exists_kpr_witness_leg hConnG hr₂ hr₃ hC₁_conn hC₂_fat_conn hC₂_fat_sub_C₁ ha₁ ha₂ ha₃
      hC₁_lo hfat_lo hQ₁_trap hfat_trap (hC₃_sub_fat (hpt_C₃ j))
      (hC₃_r₁ _ (hpt_C₃ j)) (hC₃_r₂ _ (hpt_C₃ j)) (hC₃_r₃ _ (hpt_C₃ j))
  exact hNoK33 (isMinor_k33_of_six_parts hConnG hA₁_ne hA₂_ne hA₃_ne hA₁_conn hA₂_conn hA₃_conn
    (Set.disjoint_left.mpr fun u ⟨_, hu₁⟩ ⟨huC₁, _⟩ ↦ by
      rw [distIn_univFin] at hu₁; have := hC₁_lo u huC₁; omega)
    (Set.disjoint_left.mpr fun u ⟨_, hu₁⟩ ⟨hu_fat, _⟩ ↦ by
      rw [distIn_univFin] at hu₁; have := hC₁_lo u (hC₂_fat_sub_C₁ hu_fat); omega)
    (Set.disjoint_left.mpr fun u ⟨_, hu₂⟩ ⟨hu_fat, _⟩ ↦ by
      have := hfat_lo u hu_fat; omega)
    pt hpt_sep B_leg
    (fun j ↦ (hB_leg j).1) (fun j ↦ (hB_leg j).2.1)
    (fun j ↦ (hB_leg j).2.2.1) (fun j ↦ (hB_leg j).2.2.2.1) (fun j ↦ (hB_leg j).2.2.2.2.1)
    (fun j ↦ (hB_leg j).2.2.2.2.2.1)
    (fun j ↦ (hB_leg j).2.2.2.2.2.2.1) (fun j ↦ (hB_leg j).2.2.2.2.2.2.2.1)
    (fun j ↦ (hB_leg j).2.2.2.2.2.2.2.2))

private lemma kprCluster₃_diam_lt {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 2 ≤ n)
    (hConnG : G.Connected)
    (hNoK33 : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G)
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (o₁ : Fin Δ) (o₂ : Fin (2 * Δ)) (o₃ : Fin (6 * Δ))
    {z p q : Fin n} (hp : p ∈ kprCluster₃ G hn Δ o₁ o₂ o₃ z)
    (hq : q ∈ kprCluster₃ G hn Δ o₁ o₂ o₃ z) :
    G.dist p q < 40 * Δ := by
  have hC₃_eq : kprCluster₃ G hn Δ o₁ o₂ o₃ p = kprCluster₃ G hn Δ o₁ o₂ o₃ z :=
    kprCluster₃_eq_of_mem hp
  rw [← hC₃_eq] at hp hq
  let r₁ : Fin n := ⟨0, by omega⟩
  have hC₁ : (kprCluster₁ G hn Δ o₁ p).Nonempty := ⟨p, self_mem_kprCluster₁ G hn Δ o₁ p⟩
  have hC₂ : (kprCluster₂ G hn Δ o₁ o₂ p).Nonempty := ⟨p, self_mem_kprCluster₂ G hn Δ o₁ o₂ p⟩
  have hp_slab₁ : p ∈ kprSlab₁ G hn Δ o₁ ((G.dist r₁ p + o₁.val) / Δ) := by
    rw [kprSlab₁, @Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨Finset.mem_univ _, rfl⟩
  have hC₁_conn : (G.induce (kprCluster₁ G hn Δ o₁ p : Set (Fin n))).Connected :=
    connected_induce_compIn hp_slab₁
  have hC₂_sub_fat : kprCluster₂ G hn Δ o₁ o₂ p ⊆ fatCluster₂ G hn Δ o₁ o₂ p :=
    kprCluster₂_subset_fatCluster₂ G hn hΔ o₁ o₂ p
  have hr₃_C₂ : (kprCluster₂ G hn Δ o₁ o₂ p).min' hC₂ ∈ kprCluster₂ G hn Δ o₁ o₂ p :=
    Finset.min'_mem _ hC₂
  have hr₃_fat_slab : (kprCluster₂ G hn Δ o₁ o₂ p).min' hC₂ ∈
      fatSlab₂ G (kprCluster₁ G hn Δ o₁ p) hC₁ Δ o₂
        ((distIn G (kprCluster₁ G hn Δ o₁ p) ((kprCluster₁ G hn Δ o₁ p).min' hC₁)
          ((kprCluster₂ G hn Δ o₁ o₂ p).min' hC₂) + o₂.val) / (2 * Δ)) :=
    compIn_subset _ _ _ (hC₂_sub_fat hr₃_C₂)
  have hC₂_fat_conn : (G.induce (fatCluster₂ G hn Δ o₁ o₂ p : Set (Fin n))).Connected :=
    connected_induce_compIn hr₃_fat_slab
  have hp_slab₃ : p ∈ kprSlab₃ G (kprCluster₂ G hn Δ o₁ o₂ p) (fatCluster₂ G hn Δ o₁ o₂ p)
      hC₂ Δ o₃ ((distIn G (fatCluster₂ G hn Δ o₁ o₂ p)
        ((kprCluster₂ G hn Δ o₁ o₂ p).min' hC₂) p + o₃.val) / (6 * Δ)) := by
    rw [kprSlab₃, @Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨self_mem_kprCluster₂ G hn Δ o₁ o₂ p, rfl⟩
  have hC₃_conn : (G.induce (kprCluster₃ G hn Δ o₁ o₂ o₃ p : Set (Fin n))).Connected :=
    connected_induce_compIn hp_slab₃
  have hC₃_sub_C₂ : kprCluster₃ G hn Δ o₁ o₂ o₃ p ⊆ kprCluster₂ G hn Δ o₁ o₂ p :=
    kprCluster₃_subset_kprCluster₂ G hn Δ o₁ o₂ o₃ p
  have hC₂_sub_C₁ : kprCluster₂ G hn Δ o₁ o₂ p ⊆ kprCluster₁ G hn Δ o₁ p :=
    kprCluster₂_subset_kprCluster₁ G hn Δ o₁ o₂ p
  have hC₂_fat_sub_C₁ : fatCluster₂ G hn Δ o₁ o₂ p ⊆ kprCluster₁ G hn Δ o₁ p := fun u hu ↦
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (compIn_subset _ _ _ hu)).1
  have hC₁_div : ∀ u ∈ kprCluster₁ G hn Δ o₁ p,
      (G.dist r₁ u + o₁.val) / Δ = (G.dist r₁ p + o₁.val) / Δ := fun u hu ↦
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (compIn_subset _ _ _ hu)).2
  by_cases hk₁ : (G.dist r₁ p + o₁.val) / Δ ≤ 1
  · have hp₁ : G.dist r₁ p < 2 * Δ := by
      have hb := (mul_le_and_lt_of_div_eq hΔ (hC₁_div p (hC₂_sub_C₁ (hC₃_sub_C₂ hp)))).2
      have hmul := Nat.mul_le_mul_right Δ (Nat.add_le_add_right hk₁ 1)
      omega
    have hq₁ : G.dist r₁ q < 2 * Δ := by
      have hb := (mul_le_and_lt_of_div_eq hΔ (hC₁_div q (hC₂_sub_C₁ (hC₃_sub_C₂ hq)))).2
      have hmul := Nat.mul_le_mul_right Δ (Nat.add_le_add_right hk₁ 1)
      omega
    have htri : G.dist p q ≤ G.dist p r₁ + G.dist r₁ q := hConnG.dist_triangle
    rw [SimpleGraph.dist_comm (u := p) (v := r₁)] at htri
    omega
  have hr₂_C₁ : (kprCluster₁ G hn Δ o₁ p).min' hC₁ ∈ kprCluster₁ G hn Δ o₁ p :=
    Finset.min'_mem _ hC₁
  have hC₂_div : ∀ u ∈ kprCluster₂ G hn Δ o₁ o₂ p,
      (distIn G (kprCluster₁ G hn Δ o₁ p) ((kprCluster₁ G hn Δ o₁ p).min' hC₁) u + o₂.val) /
        (2 * Δ) =
      (distIn G (kprCluster₁ G hn Δ o₁ p) ((kprCluster₁ G hn Δ o₁ p).min' hC₁) p + o₂.val) /
        (2 * Δ) := fun u hu ↦
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (compIn_subset _ _ _ hu)).2
  by_cases hk₂ :
      (distIn G (kprCluster₁ G hn Δ o₁ p) ((kprCluster₁ G hn Δ o₁ p).min' hC₁) p + o₂.val) /
        (2 * Δ) ≤ 1
  · have hp₂ : G.dist ((kprCluster₁ G hn Δ o₁ p).min' hC₁) p < 4 * Δ := by
      have hb := (mul_le_and_lt_of_div_eq (by omega) (hC₂_div p (hC₃_sub_C₂ hp))).2
      have hmul := Nat.mul_le_mul_right (2 * Δ) (Nat.add_le_add_right hk₂ 1)
      have hle := dist_le_distIn hC₁_conn hr₂_C₁ (hC₂_sub_C₁ (hC₃_sub_C₂ hp))
      omega
    have hq₂ : G.dist ((kprCluster₁ G hn Δ o₁ p).min' hC₁) q < 4 * Δ := by
      have hb := (mul_le_and_lt_of_div_eq (by omega) (hC₂_div q (hC₃_sub_C₂ hq))).2
      have hmul := Nat.mul_le_mul_right (2 * Δ) (Nat.add_le_add_right hk₂ 1)
      have hle := dist_le_distIn hC₁_conn hr₂_C₁ (hC₂_sub_C₁ (hC₃_sub_C₂ hq))
      omega
    have htri : G.dist p q ≤ G.dist p ((kprCluster₁ G hn Δ o₁ p).min' hC₁) +
        G.dist ((kprCluster₁ G hn Δ o₁ p).min' hC₁) q := hConnG.dist_triangle
    rw [SimpleGraph.dist_comm (u := p) (v := (kprCluster₁ G hn Δ o₁ p).min' hC₁)] at htri
    omega
  have hr₃_fat : (kprCluster₂ G hn Δ o₁ o₂ p).min' hC₂ ∈ fatCluster₂ G hn Δ o₁ o₂ p :=
    hC₂_sub_fat hr₃_C₂
  have hC₃_div : ∀ u ∈ kprCluster₃ G hn Δ o₁ o₂ o₃ p,
      (distIn G (fatCluster₂ G hn Δ o₁ o₂ p) ((kprCluster₂ G hn Δ o₁ o₂ p).min' hC₂) u + o₃.val) /
        (6 * Δ) =
      (distIn G (fatCluster₂ G hn Δ o₁ o₂ p) ((kprCluster₂ G hn Δ o₁ o₂ p).min' hC₂) p + o₃.val) /
        (6 * Δ) := fun u hu ↦
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (compIn_subset _ _ _ hu)).2
  by_cases hk₃ :
      (distIn G (fatCluster₂ G hn Δ o₁ o₂ p) ((kprCluster₂ G hn Δ o₁ o₂ p).min' hC₂) p + o₃.val) /
        (6 * Δ) ≤ 1
  · have hp₃ : G.dist ((kprCluster₂ G hn Δ o₁ o₂ p).min' hC₂) p < 12 * Δ := by
      have hb := (mul_le_and_lt_of_div_eq (by omega) (hC₃_div p hp)).2
      have hmul := Nat.mul_le_mul_right (6 * Δ) (Nat.add_le_add_right hk₃ 1)
      have hle := dist_le_distIn hC₂_fat_conn hr₃_fat (hC₂_sub_fat (hC₃_sub_C₂ hp))
      omega
    have hq₃ : G.dist ((kprCluster₂ G hn Δ o₁ o₂ p).min' hC₂) q < 12 * Δ := by
      have hb := (mul_le_and_lt_of_div_eq (by omega) (hC₃_div q hq)).2
      have hmul := Nat.mul_le_mul_right (6 * Δ) (Nat.add_le_add_right hk₃ 1)
      have hle := dist_le_distIn hC₂_fat_conn hr₃_fat (hC₂_sub_fat (hC₃_sub_C₂ hq))
      omega
    have htri : G.dist p q ≤ G.dist p ((kprCluster₂ G hn Δ o₁ o₂ p).min' hC₂) +
        G.dist ((kprCluster₂ G hn Δ o₁ o₂ p).min' hC₂) q := hConnG.dist_triangle
    rw [SimpleGraph.dist_comm (u := p) (v := (kprCluster₂ G hn Δ o₁ o₂ p).min' hC₂)] at htri
    omega
  push Not at hk₁ hk₂ hk₃
  let k₁ := (G.dist r₁ p + o₁.val) / Δ
  let k₂ := (distIn G (kprCluster₁ G hn Δ o₁ p) ((kprCluster₁ G hn Δ o₁ p).min' hC₁) p + o₂.val) /
    (2 * Δ)
  let k₃ := (distIn G (fatCluster₂ G hn Δ o₁ o₂ p) ((kprCluster₂ G hn Δ o₁ o₂ p).min' hC₂) p +
    o₃.val) / (6 * Δ)
  have ho₁_lt : o₁.val < Δ := o₁.2
  have ho₂_lt : o₂.val < 2 * Δ := o₂.2
  have ho₃_lt : o₃.val < 6 * Δ := o₃.2
  have hk₁_mul : 2 * Δ ≤ k₁ * Δ := Nat.mul_le_mul_right Δ hk₁
  have hk₂_mul : 2 * (2 * Δ) ≤ k₂ * (2 * Δ) := Nat.mul_le_mul_right (2 * Δ) hk₂
  have hk₃_mul : 2 * (6 * Δ) ≤ k₃ * (6 * Δ) := Nat.mul_le_mul_right (6 * Δ) hk₃
  have hC₁_b : ∀ u ∈ kprCluster₁ G hn Δ o₁ p,
      k₁ * Δ - o₁.val ≤ G.dist r₁ u ∧ G.dist r₁ u < (k₁ * Δ - o₁.val) + Δ := fun u hu ↦ by
    have hdiv : (G.dist r₁ u + o₁.val) / Δ = k₁ := hC₁_div u hu
    obtain ⟨hlo, hhi⟩ := mul_le_and_lt_of_div_eq hΔ hdiv
    have : (k₁ + 1) * Δ = k₁ * Δ + Δ := by ring
    omega
  have hC₂_b : ∀ u ∈ kprCluster₂ G hn Δ o₁ o₂ p,
      k₂ * (2 * Δ) - o₂.val ≤
        distIn G (kprCluster₁ G hn Δ o₁ p) ((kprCluster₁ G hn Δ o₁ p).min' hC₁) u ∧
      distIn G (kprCluster₁ G hn Δ o₁ p) ((kprCluster₁ G hn Δ o₁ p).min' hC₁) u <
        (k₂ * (2 * Δ) - o₂.val) + 2 * Δ := fun u hu ↦ by
    have hdiv :
        (distIn G (kprCluster₁ G hn Δ o₁ p) ((kprCluster₁ G hn Δ o₁ p).min' hC₁) u + o₂.val) /
          (2 * Δ) = k₂ := hC₂_div u hu
    obtain ⟨hlo, hhi⟩ := mul_le_and_lt_of_div_eq (by omega) hdiv
    have : (k₂ + 1) * (2 * Δ) = k₂ * (2 * Δ) + 2 * Δ := by ring
    omega
  have hfat_iff : ∀ u : Fin n,
      u ∈ fatSlab₂ G (kprCluster₁ G hn Δ o₁ p) hC₁ Δ o₂
        ((distIn G (kprCluster₁ G hn Δ o₁ p) ((kprCluster₁ G hn Δ o₁ p).min' hC₁)
          ((kprCluster₂ G hn Δ o₁ o₂ p).min' hC₂) + o₂.val) / (2 * Δ)) ↔
      u ∈ kprCluster₁ G hn Δ o₁ p ∧
        (k₂ * (2 * Δ) - o₂.val) - 2 * Δ ≤
          distIn G (kprCluster₁ G hn Δ o₁ p) ((kprCluster₁ G hn Δ o₁ p).min' hC₁) u ∧
        distIn G (kprCluster₁ G hn Δ o₁ p) ((kprCluster₁ G hn Δ o₁ p).min' hC₁) u <
          (k₂ * (2 * Δ) - o₂.val) + 3 * Δ := by
    intro u
    rw [hC₂_div _ hr₃_C₂]
    exact fatSlab₂_mem_iff_of_two_le G _ hC₁ Δ o₂ hk₂ u
  have hC₃_b : ∀ u ∈ kprCluster₃ G hn Δ o₁ o₂ o₃ p,
      k₃ * (6 * Δ) - o₃.val ≤
        distIn G (fatCluster₂ G hn Δ o₁ o₂ p) ((kprCluster₂ G hn Δ o₁ o₂ p).min' hC₂) u ∧
      distIn G (fatCluster₂ G hn Δ o₁ o₂ p) ((kprCluster₂ G hn Δ o₁ o₂ p).min' hC₂) u <
        (k₃ * (6 * Δ) - o₃.val) + 6 * Δ := fun u hu ↦ by
    have hdiv :
        (distIn G (fatCluster₂ G hn Δ o₁ o₂ p) ((kprCluster₂ G hn Δ o₁ o₂ p).min' hC₂) u +
          o₃.val) / (6 * Δ) = k₃ := hC₃_div u hu
    obtain ⟨hlo, hhi⟩ := mul_le_and_lt_of_div_eq (by omega) hdiv
    have : (k₃ + 1) * (6 * Δ) = k₃ * (6 * Δ) + 6 * Δ := by ring
    omega
  exact diam_lt_of_three_shell_system hConnG hNoK33 (r₁ := r₁) hr₂_C₁ hr₃_fat
    hC₁_conn hC₂_fat_conn hC₃_conn (hC₃_sub_C₂.trans hC₂_sub_fat) hC₂_fat_sub_C₁
    (a₁ := k₁ * Δ - o₁.val) (a₂ := k₂ * (2 * Δ) - o₂.val) (a₃ := k₃ * (6 * Δ) - o₃.val)
    (by omega) (by omega) (by omega)
    (fun u hu ↦ (hC₁_b u hu).1)
    (fun u hu ↦ ((hfat_iff u).mp (compIn_subset _ _ _ hu)).2.1)
    (fun x hx ↦ hC₁_b x (hC₂_sub_C₁ (hC₃_sub_C₂ hx)))
    (fun x hx ↦ hC₂_b x (hC₃_sub_C₂ hx))
    hC₃_b
    (fun {y} Q hyC₁ hyQ hQ_conn hQ_r₁ ↦ by
      have hQ_slab : ∀ w ∈ Q, w ∈ kprSlab₁ G hn Δ o₁ k₁ := fun w hw ↦ by
        rw [kprSlab₁, @Finset.mem_filter _ _ (Classical.decPred _)]
        have hb : k₁ * Δ - o₁.val ≤ G.dist ⟨0, by omega⟩ w ∧
            G.dist ⟨0, by omega⟩ w ≤ G.dist ⟨0, by omega⟩ y := hQ_r₁ w hw
        have hy_hi : G.dist ⟨0, by omega⟩ y < (k₁ * Δ - o₁.val) + Δ := (hC₁_b y hyC₁).2
        have : (k₁ + 1) * Δ = k₁ * Δ + Δ := by ring
        exact ⟨Finset.mem_univ w, div_eq_of_mul_le_of_lt (by omega) (by omega)⟩
      have hC₁_y : compIn G (kprSlab₁ G hn Δ o₁ k₁) y = kprCluster₁ G hn Δ o₁ p :=
        compIn_eq_of_mem hyC₁
      rw [← hC₁_y]
      exact subset_compIn_of_connected hQ_slab hQ_conn hyQ)
    (fun {y} Q hy_fat hyQ hQ_conn hQ_b ↦ by
      have hQ_slab : ∀ w ∈ Q, w ∈ fatSlab₂ G (kprCluster₁ G hn Δ o₁ p) hC₁ Δ o₂
          ((distIn G (kprCluster₁ G hn Δ o₁ p) ((kprCluster₁ G hn Δ o₁ p).min' hC₁)
            ((kprCluster₂ G hn Δ o₁ o₂ p).min' hC₂) + o₂.val) / (2 * Δ)) :=
        fun w hw ↦ (hfat_iff w).mpr (hQ_b w hw)
      have hfat_y : compIn G _ y = fatCluster₂ G hn Δ o₁ o₂ p := compIn_eq_of_mem hy_fat
      rw [← hfat_y]
      exact subset_compIn_of_connected hQ_slab hQ_conn hyQ)
    hp hq

end KPRClusters

/-! ### 4. Public Three-Round Fattened KPR Padded Decomposition Theorems -/

section PaddedPartitionTheorems

private abbrev kprOmega (ρ : ℕ) : Type :=
  Fin (6 * ρ) × Fin (2 * (6 * ρ)) × Fin (6 * (6 * ρ))

private def prodMk₃Emb {A B C : Type*} (a : A) (b : B) : C ↪ A × B × C :=
  ⟨fun c ↦ (a, b, c), fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2⟩

private lemma kprCluster₃_padded_count {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 2 ≤ n)
    (hConnG : G.Connected) {ρ : ℕ} (hρ : 1 ≤ ρ) (x₀ : Fin n) :
    Fintype.card (kprOmega ρ) ≤
      2 * #(@Finset.filter (kprOmega ρ)
        (fun ω ↦ closedBallFin G x₀ ρ ⊆ kprCluster₃ G hn (6 * ρ) ω.1 ω.2.1 ω.2.2 x₀)
        (Classical.decPred _) Finset.univ) := by
  have hΔ : 1 ≤ 6 * ρ := by omega
  let r₁ : Fin n := ⟨0, by omega⟩
  have hball_conn := connected_induce_closedBallFin hConnG x₀ ρ
  have hx₀_ball : x₀ ∈ closedBallFin G x₀ ρ := self_mem_closedBallFin G x₀ ρ
  let S₁ : Finset (Fin (6 * ρ)) := Finset.univ.filter fun o₁ ↦
    ((G.dist r₁ x₀ - ρ) + o₁.val) / (6 * ρ) = ((G.dist r₁ x₀ + ρ) + o₁.val) / (6 * ρ)
  have hS₁_card : 4 * ρ ≤ #S₁ := by
    have hc := card_good_offsets_ge (G.dist r₁ x₀) ρ (W := 6 * ρ) (by omega)
    dsimp only [S₁]
    omega
  have hS₁_pad : ∀ o₁ ∈ S₁, closedBallFin G x₀ ρ ⊆ kprCluster₁ G hn (6 * ρ) o₁ x₀ := by
    intro o₁ ho₁ y hy
    have ho₁_eq := (Finset.mem_filter.mp ho₁).2
    have hsub_slab : ∀ z ∈ (closedBallFin G x₀ ρ : Set (Fin n)),
        z ∈ kprSlab₁ G hn (6 * ρ) o₁ ((G.dist r₁ x₀ + o₁.val) / (6 * ρ)) := by
      intro z hz
      have hxz : G.dist x₀ z ≤ ρ := mem_closedBallFin_iff.mp hz
      have hlo : G.dist r₁ x₀ ≤ G.dist r₁ z + ρ := by
        have ht : G.dist r₁ x₀ ≤ G.dist r₁ z + G.dist z x₀ := hConnG.dist_triangle
        rw [SimpleGraph.dist_comm (u := z) (v := x₀)] at ht; omega
      have hhi : G.dist r₁ z ≤ G.dist r₁ x₀ + ρ := by
        have ht : G.dist r₁ z ≤ G.dist r₁ x₀ + G.dist x₀ z := hConnG.dist_triangle
        omega
      rw [kprSlab₁, @Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨Finset.mem_univ z, div_eq_of_spread_le ho₁_eq hlo hhi⟩
    exact subset_compIn_of_connected hsub_slab hball_conn hx₀_ball y hy
  let a₂_fn : Fin (6 * ρ) → ℕ := fun o₁ ↦
    distIn G (kprCluster₁ G hn (6 * ρ) o₁ x₀)
      ((kprCluster₁ G hn (6 * ρ) o₁ x₀).min' ⟨x₀, self_mem_kprCluster₁ G hn (6 * ρ) o₁ x₀⟩) x₀
  let S₂ : Fin (6 * ρ) → Finset (Fin (2 * (6 * ρ))) := fun o₁ ↦
    Finset.univ.filter fun o₂ ↦
      ((a₂_fn o₁ - ρ) + o₂.val) / (2 * (6 * ρ)) = ((a₂_fn o₁ + ρ) + o₂.val) / (2 * (6 * ρ))
  have hS₂_card : ∀ o₁ : Fin (6 * ρ), 10 * ρ ≤ #(S₂ o₁) := fun o₁ ↦ by
    have hc := card_good_offsets_ge (a₂_fn o₁) ρ (W := 2 * (6 * ρ)) (by omega)
    dsimp only [S₂]
    omega
  have hS₂_pad : ∀ o₁ ∈ S₁, ∀ o₂ ∈ S₂ o₁,
      closedBallFin G x₀ ρ ⊆ kprCluster₂ G hn (6 * ρ) o₁ o₂ x₀ := by
    intro o₁ ho₁ o₂ ho₂ y hy
    have hpad₁ := hS₁_pad o₁ ho₁
    have ho₂_eq := (Finset.mem_filter.mp ho₂).2
    set C₁ := kprCluster₁ G hn (6 * ρ) o₁ x₀
    have hC₁ : C₁.Nonempty := ⟨x₀, self_mem_kprCluster₁ G hn (6 * ρ) o₁ x₀⟩
    have hx₀_slab₁ : x₀ ∈ kprSlab₁ G hn (6 * ρ) o₁ ((G.dist r₁ x₀ + o₁.val) / (6 * ρ)) := by
      rw [kprSlab₁, @Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨Finset.mem_univ _, rfl⟩
    have hC₁_conn : (G.induce (C₁ : Set (Fin n))).Connected := connected_induce_compIn hx₀_slab₁
    have hr₂_C₁ : C₁.min' hC₁ ∈ C₁ := Finset.min'_mem C₁ hC₁
    have hx₀_C₁ : x₀ ∈ C₁ := self_mem_kprCluster₁ G hn (6 * ρ) o₁ x₀
    have hsub_slab₂ : ∀ z ∈ (closedBallFin G x₀ ρ : Set (Fin n)),
        z ∈ kprSlab₂ G C₁ hC₁ (6 * ρ) o₂
          ((distIn G C₁ (C₁.min' hC₁) x₀ + o₂.val) / (2 * (6 * ρ))) := by
      intro z hz
      have hzC₁ : z ∈ C₁ := hpad₁ hz
      have hxz : distIn G C₁ x₀ z ≤ ρ := distIn_closedBallFin_le hConnG hpad₁ hz
      have hlo : distIn G C₁ (C₁.min' hC₁) x₀ ≤ distIn G C₁ (C₁.min' hC₁) z + ρ := by
        have ht := distIn_triangle hC₁_conn hr₂_C₁ hzC₁ hx₀_C₁
        rw [distIn_comm G C₁ z x₀] at ht; omega
      have hhi : distIn G C₁ (C₁.min' hC₁) z ≤ distIn G C₁ (C₁.min' hC₁) x₀ + ρ := by
        have ht := distIn_triangle hC₁_conn hr₂_C₁ hx₀_C₁ hzC₁
        omega
      rw [kprSlab₂, @Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨hzC₁, div_eq_of_spread_le ho₂_eq hlo hhi⟩
    exact subset_compIn_of_connected hsub_slab₂ hball_conn hx₀_ball y hy
  let a₃_fn : Fin (6 * ρ) → Fin (2 * (6 * ρ)) → ℕ := fun o₁ o₂ ↦
    distIn G (fatCluster₂ G hn (6 * ρ) o₁ o₂ x₀)
      ((kprCluster₂ G hn (6 * ρ) o₁ o₂ x₀).min'
        ⟨x₀, self_mem_kprCluster₂ G hn (6 * ρ) o₁ o₂ x₀⟩) x₀
  let S₃ : Fin (6 * ρ) → Fin (2 * (6 * ρ)) → Finset (Fin (6 * (6 * ρ))) := fun o₁ o₂ ↦
    Finset.univ.filter fun o₃ ↦
      ((a₃_fn o₁ o₂ - ρ) + o₃.val) / (6 * (6 * ρ)) =
        ((a₃_fn o₁ o₂ + ρ) + o₃.val) / (6 * (6 * ρ))
  have hS₃_card : ∀ o₁ o₂, 34 * ρ ≤ #(S₃ o₁ o₂) := fun o₁ o₂ ↦ by
    have hc := card_good_offsets_ge (a₃_fn o₁ o₂) ρ (W := 6 * (6 * ρ)) (by omega)
    dsimp only [S₃]
    omega
  have hS₃_pad : ∀ o₁ ∈ S₁, ∀ o₂ ∈ S₂ o₁, ∀ o₃ ∈ S₃ o₁ o₂,
      closedBallFin G x₀ ρ ⊆ kprCluster₃ G hn (6 * ρ) o₁ o₂ o₃ x₀ := by
    intro o₁ ho₁ o₂ ho₂ o₃ ho₃ y hy
    have hpad₂ := hS₂_pad o₁ ho₁ o₂ ho₂
    have ho₃_eq := (Finset.mem_filter.mp ho₃).2
    set C₂ := kprCluster₂ G hn (6 * ρ) o₁ o₂ x₀
    have hC₂ : C₂.Nonempty := ⟨x₀, self_mem_kprCluster₂ G hn (6 * ρ) o₁ o₂ x₀⟩
    set C₂_fat := fatCluster₂ G hn (6 * ρ) o₁ o₂ x₀
    have hC₂_sub_fat : C₂ ⊆ C₂_fat := kprCluster₂_subset_fatCluster₂ G hn hΔ o₁ o₂ x₀
    have hpad_fat : closedBallFin G x₀ ρ ⊆ C₂_fat := hpad₂.trans hC₂_sub_fat
    have hr₃_fat : C₂.min' hC₂ ∈ C₂_fat := hC₂_sub_fat (Finset.min'_mem C₂ hC₂)
    have hfat_conn : (G.induce (C₂_fat : Set (Fin n))).Connected :=
      connected_induce_compIn (compIn_subset _ _ _ hr₃_fat)
    have hx₀_fat : x₀ ∈ C₂_fat := hpad_fat hx₀_ball
    have hsub_slab₃ : ∀ z ∈ (closedBallFin G x₀ ρ : Set (Fin n)),
        z ∈ kprSlab₃ G C₂ C₂_fat hC₂ (6 * ρ) o₃
          ((distIn G C₂_fat (C₂.min' hC₂) x₀ + o₃.val) / (6 * (6 * ρ))) := by
      intro z hz
      have hzC₂ : z ∈ C₂ := hpad₂ hz
      have hz_fat : z ∈ C₂_fat := hpad_fat hz
      have hxz : distIn G C₂_fat x₀ z ≤ ρ := distIn_closedBallFin_le hConnG hpad_fat hz
      have hlo : distIn G C₂_fat (C₂.min' hC₂) x₀ ≤ distIn G C₂_fat (C₂.min' hC₂) z + ρ := by
        have ht := distIn_triangle hfat_conn hr₃_fat hz_fat hx₀_fat
        rw [distIn_comm G C₂_fat z x₀] at ht; omega
      have hhi : distIn G C₂_fat (C₂.min' hC₂) z ≤ distIn G C₂_fat (C₂.min' hC₂) x₀ + ρ := by
        have ht := distIn_triangle hfat_conn hr₃_fat hx₀_fat hz_fat
        omega
      rw [kprSlab₃, @Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨hzC₂, div_eq_of_spread_le ho₃_eq hlo hhi⟩
    exact subset_compIn_of_connected hsub_slab₃ hball_conn hx₀_ball y hy
  let fiber₂ : Fin (6 * ρ) → Fin (2 * (6 * ρ)) → Finset (kprOmega ρ) :=
    fun o₁ o₂ ↦ (S₃ o₁ o₂).map (prodMk₃Emb o₁ o₂)
  let fiber₁ : Fin (6 * ρ) → Finset (kprOmega ρ) :=
    fun o₁ ↦ (S₂ o₁).biUnion (fiber₂ o₁)
  let G₃ : Finset (kprOmega ρ) := S₁.biUnion fiber₁
  have hG₃_sub : G₃ ⊆ @Finset.filter (kprOmega ρ)
      (fun ω ↦ closedBallFin G x₀ ρ ⊆ kprCluster₃ G hn (6 * ρ) ω.1 ω.2.1 ω.2.2 x₀)
      (Classical.decPred _) Finset.univ := by
    intro ω hω
    rcases Finset.mem_biUnion.mp hω with ⟨o₁, ho₁, hω₂⟩
    rcases Finset.mem_biUnion.mp hω₂ with ⟨o₂, ho₂, hω₃⟩
    rcases Finset.mem_map.mp hω₃ with ⟨o₃, ho₃, rfl⟩
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨Finset.mem_univ _, hS₃_pad o₁ ho₁ o₂ ho₂ o₃ ho₃⟩
  have hG₃_card : 1360 * ρ ^ 3 ≤ #G₃ := by
    have hdisj₁ : (S₁ : Set (Fin (6 * ρ))).PairwiseDisjoint fiber₁ := by
      intro a _ b _ hab
      change Disjoint (fiber₁ a) (fiber₁ b)
      rw [Finset.disjoint_left]
      intro ω hωa hωb
      rcases Finset.mem_biUnion.mp hωa with ⟨_, _, ha'⟩
      rcases Finset.mem_biUnion.mp hωb with ⟨_, _, hb'⟩
      rcases Finset.mem_map.mp ha' with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hb' with ⟨_, _, heq⟩
      exact hab (Prod.mk.inj heq).1.symm
    have hinner : ∀ o₁ ∈ S₁, 340 * ρ ^ 2 ≤ #(fiber₁ o₁) := by
      intro o₁ _
      have hdisj₂ : (S₂ o₁ : Set (Fin (2 * (6 * ρ)))).PairwiseDisjoint (fiber₂ o₁) := by
        intro a _ b _ hab
        change Disjoint (fiber₂ o₁ a) (fiber₂ o₁ b)
        rw [Finset.disjoint_left]
        intro ω ha' hb'
        rcases Finset.mem_map.mp ha' with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hb' with ⟨_, _, heq⟩
        exact hab (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
      dsimp only [fiber₁]
      rw [Finset.card_biUnion hdisj₂]
      calc 340 * ρ ^ 2
          = (10 * ρ) * (34 * ρ) := by ring
        _ ≤ #(S₂ o₁) * (34 * ρ) := Nat.mul_le_mul_right _ (hS₂_card o₁)
        _ = ∑ _o₂ ∈ S₂ o₁, 34 * ρ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ o₂ ∈ S₂ o₁, #(fiber₂ o₁ o₂) := Finset.sum_le_sum fun o₂ _ ↦ by
            rw [Finset.card_map]; exact hS₃_card o₁ o₂
    dsimp only [G₃]
    rw [Finset.card_biUnion hdisj₁]
    calc 1360 * ρ ^ 3
        = (4 * ρ) * (340 * ρ ^ 2) := by ring
      _ ≤ #S₁ * (340 * ρ ^ 2) := Nat.mul_le_mul_right _ hS₁_card
      _ = ∑ _o₁ ∈ S₁, 340 * ρ ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ o₁ ∈ S₁, #(fiber₁ o₁) := Finset.sum_le_sum hinner
  have hcard_omega : Fintype.card (kprOmega ρ) = 2592 * ρ ^ 3 := by
    simp only [kprOmega, Fintype.card_prod, Fintype.card_fin]
    ring
  have hle_good := Finset.card_le_card hG₃_sub
  rw [hcard_omega]
  omega

/-- **Three-round fattened Klein--Plotkin--Rao padded decomposition on `Fin n`**: for every
`n ≥ 2`, every connected simple graph `G` on `Fin n` excluding $K_{3,3}$ as a graph minor, and
every integer radius `ρ ≥ 1`, there exist a positive index count `M ≥ 1` and a family of partitions
`P : Fin M → Fin n → Finset (Fin n)` such that every cluster has geodesic diameter `< 240 * ρ` in
`G` and every closed `ρ`-ball is contained in its center's cluster in at least half of `Fin M`. -/
theorem exists_kpr_padded_partition_fin {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (hConn : G.Connected)
    (hNoK33 : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G)
    {ρ : ℕ} (hρ : 1 ≤ ρ) :
    ∃ (M : ℕ) (P : Fin M → Fin n → Finset (Fin n)),
      1 ≤ M ∧
      (∀ i x, x ∈ P i x) ∧
      (∀ i x y, y ∈ P i x → P i y = P i x) ∧
      (∀ i x p q, p ∈ P i x → q ∈ P i x → G.dist p q < 240 * ρ) ∧
      (∀ x, M ≤ 2 * #(@Finset.filter (Fin M)
        (fun i ↦ ∀ y : Fin n, G.dist x y ≤ ρ → y ∈ P i x)
        (Classical.decPred _) Finset.univ)) := by
  let M := Fintype.card (kprOmega ρ)
  let eqv : Fin M ≃ kprOmega ρ := (Fintype.equivFin (kprOmega ρ)).symm
  let P : Fin M → Fin n → Finset (Fin n) := fun i x ↦
    kprCluster₃ G hn (6 * ρ) (eqv i).1 (eqv i).2.1 (eqv i).2.2 x
  have hM_eq : M = 2592 * ρ ^ 3 := by
    simp only [M, Fintype.card_prod, Fintype.card_fin]
    ring
  have hM_pos : 1 ≤ M := by
    have : 1 ≤ ρ ^ 3 := Nat.one_le_pow 3 ρ hρ
    omega
  refine ⟨M, P, hM_pos, fun i x ↦ self_mem_kprCluster₃ G hn (6 * ρ) _ _ _ x,
    fun i _ _ hy ↦ kprCluster₃_eq_of_mem hy,
    fun i x p q hp hq ↦ ?_, fun x ↦ ?_⟩
  · have hlt := kprCluster₃_diam_lt hn hConn hNoK33 (Δ := 6 * ρ) (by omega)
      (eqv i).1 (eqv i).2.1 (eqv i).2.2 hp hq
    omega
  · have hcnt := kprCluster₃_padded_count hn hConn hρ x
    let GoodOmega := @Finset.filter (kprOmega ρ)
      (fun ω ↦ closedBallFin G x ρ ⊆ kprCluster₃ G hn (6 * ρ) ω.1 ω.2.1 ω.2.2 x)
      (Classical.decPred _) Finset.univ
    let GoodFin := @Finset.filter (Fin M)
      (fun i ↦ ∀ y : Fin n, G.dist x y ≤ ρ → y ∈ P i x)
      (Classical.decPred _) Finset.univ
    have hcard_eq : #GoodOmega = #GoodFin := by
      symm
      refine Finset.card_bij (fun i _ ↦ eqv i) (fun i hi ↦ ?_)
        (fun _ _ _ _ h ↦ eqv.injective h) (fun ω hω ↦ ⟨eqv.symm ω, ?_, eqv.apply_symm_apply ω⟩)
      · have hi' := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hi).2
        rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        exact ⟨Finset.mem_univ _, fun y hy ↦ hi' y (mem_closedBallFin_iff.mp hy)⟩
      · have hω' := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hω).2
        rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        refine ⟨Finset.mem_univ _, fun y hy ↦ ?_⟩
        simpa [P] using hω' (mem_closedBallFin_iff.mpr hy)
    change Fintype.card (kprOmega ρ) ≤ 2 * #GoodFin
    rwa [← hcard_eq]

/-- **Three-round fattened Klein--Plotkin--Rao padded decomposition for finite connected
topologically planar graphs**: for every finite connected topologically planar simple graph `G` on
`V` with `2 ≤ Fintype.card V` and every integer radius `ρ ≥ 1`, there exist `M ≥ 1` and a family of
partitions `P : Fin M → V → Finset V` of weak geodesic diameter `< 240 * ρ` padding every closed
`ρ`-ball in at least half of `Fin M`. -/
theorem IsTopologicallyPlanar.exists_kpr_padded_partition.{u} {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hPlan : G.IsTopologicallyPlanar) (hConn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {ρ : ℕ} (hρ : 1 ≤ ρ) :
    ∃ (M : ℕ) (P : Fin M → V → Finset V),
      1 ≤ M ∧
      (∀ i x, x ∈ P i x) ∧
      (∀ i x y, y ∈ P i x → P i y = P i x) ∧
      (∀ i x p q, p ∈ P i x → q ∈ P i x → G.dist p q < 240 * ρ) ∧
      (∀ x, M ≤ 2 * #(@Finset.filter (Fin M)
        (fun i ↦ ∀ y : V, G.dist x y ≤ ρ → y ∈ P i x)
        (Classical.decPred _) Finset.univ)) := by
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let iso : G ≃g G' := { toEquiv := e, map_rel_iff' := by simp [G'] }
  have hPlan' : G'.IsTopologicallyPlanar := (Iso.isTopologicallyPlanar_iff iso).mp hPlan
  have hConn' : G'.Connected := iso.connected_iff.mp hConn
  have hNoK33 : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G' :=
    hPlan'.not_isMinor_completeBipartiteGraph_fin3
  obtain ⟨M, P', hM, hmem', heq', hdiam', hpad'⟩ :=
    exists_kpr_padded_partition_fin G' hcard hConn' hNoK33 hρ
  let P : Fin M → V → Finset V := fun i x ↦ (P' i (e x)).map e.symm.toEmbedding
  refine ⟨M, P, hM, ?_, ?_, ?_, ?_⟩
  · intro i x
    simp [P, hmem']
  · intro i x y hy
    rcases Finset.mem_map.mp hy with ⟨z, hz, rfl⟩
    simp only [P, Equiv.coe_toEmbedding, e.apply_symm_apply, heq' i (e x) z hz]
  · intro i x p q hp hq
    rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩
    rcases Finset.mem_map.mp hq with ⟨q', hq', rfl⟩
    exact (iso.symm.dist_eq p' q').trans_lt (hdiam' i (e x) p' q' hp' hq')
  · intro x
    have hc := hpad' (e x)
    refine hc.trans_eq ?_
    congr 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
    constructor
    · intro h y hy
      rw [Finset.mem_map]
      refine ⟨e y, h (e y) ((iso.dist_eq x y).trans_le hy), e.symm_apply_apply y⟩
    · intro h y' hy'
      have hd : G.dist (e.symm (e x)) (e.symm y') = G'.dist (e x) y' :=
        iso.symm.dist_eq (e x) y'
      rw [e.symm_apply_apply] at hd
      have hmem := h (e.symm y') (hd.trans_le hy')
      rw [Finset.mem_map] at hmem
      rcases hmem with ⟨z, hz, hez⟩
      have hzy : z = y' := e.symm.injective hez
      rwa [← hzy]

end PaddedPartitionTheorems

end SimpleGraph
