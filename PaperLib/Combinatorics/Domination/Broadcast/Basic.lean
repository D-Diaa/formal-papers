module

public import PaperLib.Combinatorics.SimpleGraph.DistanceDomination
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Rat.Floor

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# `(t, r)` Broadcast Domination on Simple Graphs

Reusable foundations for `(t, r)` broadcast domination on arbitrary (possibly infinite, possibly
disconnected) `SimpleGraph` carriers, following the additive reception model of Blessing,
Insko, Johnson, and Mauretour (2015) and Drews, Harris, and Randolph (2019).

A broadcasting vertex (tower) `v` of strength `t : ℕ` delivers signal `t - G.dist u v` to every
vertex `u` at extended graph distance `G.edist u v < t` (and signal `0` otherwise). Given a
tower set `T : Set V`, the total reception at `u` is the finitary sum
`G.broadcastReception t T u = ∑ᶠ v ∈ T, G.broadcastSignal t u v`, and `T` is `(t, r)`-broadcast
dominating (`SimpleGraph.IsBroadcastDominating G t r T`) if every vertex receives signal at least
`r`. On finite graphs, `SimpleGraph.broadcastDomNumber G t r` is the minimum cardinality of a
`(t, r)`-broadcast dominating finset.

## Main declarations

- **Broadcast signal**: `SimpleGraph.broadcastSignal`, `SimpleGraph.broadcastSignal_def`,
  `SimpleGraph.broadcastSignal_zero`, `SimpleGraph.broadcastSignal_self`,
  `SimpleGraph.broadcastSignal_comm`, `SimpleGraph.broadcastSignal_pos_iff`,
  `SimpleGraph.broadcastSignal_eq_zero_iff`, `SimpleGraph.broadcastSignal_of_edist_eq`,
  `SimpleGraph.broadcastSignal_le`, `SimpleGraph.broadcastSignal_mono_strength`,
  `SimpleGraph.broadcastSignal_mono_graph`, `SimpleGraph.Iso.broadcastSignal_eq`,
  `SimpleGraph.induce_broadcastSignal_le`, `SimpleGraph.induce_broadcastSignal_eq_of_edist_eq`.
- **Broadcast reception**: `SimpleGraph.broadcastReception`, `SimpleGraph.broadcastReception_def`,
  `SimpleGraph.broadcastReception_zero`, `SimpleGraph.broadcastReception_empty`,
  `SimpleGraph.finite_broadcastSignal_support`,
  `SimpleGraph.broadcastReception_eq_sum_of_subset`,
  `SimpleGraph.broadcastReception_eq_sum_metricBall`,
  `SimpleGraph.broadcastReception_eq_sum_of_eq`,
  `SimpleGraph.sum_broadcastSignal_le_broadcastReception`,
  `SimpleGraph.broadcastSignal_le_broadcastReception`,
  `SimpleGraph.broadcastSignal_add_le_broadcastReception`,
  `SimpleGraph.le_broadcastReception_of_mem`,
  `SimpleGraph.broadcastReception_coe_finset_eq_sum`,
  `SimpleGraph.broadcastReception_coe_finset_eq_sum_filter`,
  `SimpleGraph.broadcastReception_mono_set`, `SimpleGraph.broadcastReception_mono_strength`,
  `SimpleGraph.broadcastReception_mono_graph`, `SimpleGraph.Iso.broadcastReception_eq`,
  `SimpleGraph.induce_broadcastReception_le`.
- **`(t, r)` broadcast domination and domination number**: `SimpleGraph.IsBroadcastDominating`,
  `SimpleGraph.isBroadcastDominating_def`, `SimpleGraph.isBroadcastDominating_iff`,
  `SimpleGraph.isBroadcastDominating_zero_right`, `SimpleGraph.isBroadcastDominating_univ`,
  `SimpleGraph.isBroadcastDominating_empty_iff`, `SimpleGraph.IsBroadcastDominating.mono`,
  `SimpleGraph.IsBroadcastDominating.mono_params`, `SimpleGraph.IsBroadcastDominating.of_le`,
  `SimpleGraph.Iso.isBroadcastDominating_image_iff`,
  `SimpleGraph.IsBroadcastDominating.induce_of_isometric`,
  `SimpleGraph.isBroadcastDominating_of_induce_cover`,
  `SimpleGraph.broadcastDomNumber`, `SimpleGraph.broadcastDomNumber_def`,
  `SimpleGraph.exists_isBroadcastDominating_card_eq_broadcastDomNumber`,
  `SimpleGraph.broadcastDomNumber_le_of_isBroadcastDominating`,
  `SimpleGraph.broadcastDomNumber_le_card`,
  `SimpleGraph.one_le_broadcastDomNumber_of_nonempty`,
  `SimpleGraph.broadcastDomNumber_zero_right`,
  `SimpleGraph.broadcastDomNumber_of_isEmpty`,
  `SimpleGraph.broadcastDomNumber_anti_params`, `SimpleGraph.broadcastDomNumber_anti_graph`,
  `SimpleGraph.Iso.broadcastDomNumber_eq`.
- **Exact specializations**: `SimpleGraph.isBroadcastDominating_one_one_iff`,
  `SimpleGraph.broadcastDomNumber_one_one`, `SimpleGraph.isBroadcastDominating_one_right_iff`,
  `SimpleGraph.broadcastDomNumber_one_right`, `SimpleGraph.isBroadcastDominating_two_one_iff`,
  `SimpleGraph.broadcastDomNumber_two_one`.
- **General lower bounds and dual certificates**:
  `SimpleGraph.card_le_mul_broadcastDomNumber_one_right`,
  `SimpleGraph.ceil_div_le_broadcastDomNumber_one_right`,
  `SimpleGraph.ceil_div_le_dominationNumber_of_degree_le`,
  `SimpleGraph.sum_weight_le_mul_card_of_isDistDominatingSet`,
  `SimpleGraph.sum_weight_le_mul_distDomNum`,
  `SimpleGraph.sum_weight_le_mul_dominationNumber`,
  `SimpleGraph.ceil_sum_weight_div_le_dominationNumber`.
- **Concrete benchmarks**: exact evaluations of `(2, 1)` and `(2, 2)` broadcast domination on
  `cycleGraph 4` and `pathGraph 3`.
-/

public section

namespace SimpleGraph

/-! ### 1. Broadcast Signal -/

section BroadcastSignal

variable {V W : Type*}

/-- The signal received at vertex `u` from a strength-`t` broadcasting tower placed at vertex `v`
in a simple graph `G`: equals `t - G.dist u v` when `G.edist u v < t` (in particular, `u` and `v`
are reachable), and `0` otherwise. -/
noncomputable def broadcastSignal (G : SimpleGraph V) (t : ℕ) (u v : V) : ℕ :=
  if G.edist u v < t then t - G.dist u v else 0

/-- Definitional expansion of `SimpleGraph.broadcastSignal`. -/
lemma broadcastSignal_def (G : SimpleGraph V) (t : ℕ) (u v : V) :
    G.broadcastSignal t u v = if G.edist u v < t then t - G.dist u v else 0 := by rfl

/-- A strength-`0` tower transmits signal `0` to every vertex. -/
@[simp]
lemma broadcastSignal_zero (G : SimpleGraph V) (u v : V) : G.broadcastSignal 0 u v = 0 := by
  simp [broadcastSignal]

/-- A strength-`t` tower at `u` transmits full signal `t` to `u` itself. -/
@[simp]
lemma broadcastSignal_self (G : SimpleGraph V) {t : ℕ} (u : V) : G.broadcastSignal t u u = t := by
  rw [broadcastSignal_def, edist_self, dist_self]
  cases t with
  | zero => simp
  | succ n => simp

/-- Broadcast signal is symmetric in its two vertices. -/
lemma broadcastSignal_comm (G : SimpleGraph V) (t : ℕ) (u v : V) :
    G.broadcastSignal t u v = G.broadcastSignal t v u := by
  rw [broadcastSignal_def, broadcastSignal_def, edist_comm, dist_comm]

/-- A strength-`t` tower at `v` delivers strictly positive signal to `u` if and only if
`G.edist u v < t`. -/
lemma broadcastSignal_pos_iff (G : SimpleGraph V) (t : ℕ) (u v : V) :
    0 < G.broadcastSignal t u v ↔ G.edist u v < t := by
  rw [broadcastSignal_def]
  split_ifs with hlt
  · have hne : G.edist u v ≠ ⊤ := ne_top_of_lt (hlt.trans_le le_top)
    have hreach : G.Reachable u v := edist_ne_top_iff_reachable.mp hne
    have hdist : G.dist u v < t := by
      rw [← hreach.coe_dist_eq_edist] at hlt
      exact Nat.cast_lt.mp hlt
    exact ⟨fun _ ↦ hlt, fun _ ↦ Nat.sub_pos_of_lt hdist⟩
  · simp [hlt]

/-- A strength-`t` tower at `v` delivers signal `0` to `u` if and only if `t ≤ G.edist u v`. -/
lemma broadcastSignal_eq_zero_iff (G : SimpleGraph V) (t : ℕ) (u v : V) :
    G.broadcastSignal t u v = 0 ↔ (t : ℕ∞) ≤ G.edist u v := by
  rw [← not_lt, ← broadcastSignal_pos_iff, Nat.pos_iff_ne_zero, not_not]

/-- If `G.edist u v = d`, then `G.broadcastSignal t u v = t - d`. -/
lemma broadcastSignal_of_edist_eq {G : SimpleGraph V} {t d : ℕ} {u v : V}
    (hd : G.edist u v = d) : G.broadcastSignal t u v = t - d := by
  have hreach : G.Reachable u v :=
    edist_ne_top_iff_reachable.mp (hd ▸ ENat.natCast_ne_top d)
  have hdist : G.dist u v = d := by
    have hcast : (G.dist u v : ℕ∞) = (d : ℕ∞) := hreach.coe_dist_eq_edist.trans hd
    exact Nat.cast_injective hcast
  rw [broadcastSignal_def, hd, hdist]
  split_ifs with hlt
  · rfl
  · have hle : t ≤ d := by
      rw [not_lt] at hlt
      exact Nat.cast_le.mp hlt
    exact (Nat.sub_eq_zero_of_le hle).symm

/-- Broadcast signal never exceeds the broadcasting strength `t`. -/
lemma broadcastSignal_le (G : SimpleGraph V) (t : ℕ) (u v : V) :
    G.broadcastSignal t u v ≤ t := by
  rw [broadcastSignal_def]
  split_ifs
  · exact Nat.sub_le t _
  · exact Nat.zero_le t

/-- Broadcast signal is monotone in the broadcasting strength `t`. -/
lemma broadcastSignal_mono_strength (G : SimpleGraph V) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (u v : V) :
    G.broadcastSignal t₁ u v ≤ G.broadcastSignal t₂ u v := by
  rw [broadcastSignal_def, broadcastSignal_def]
  split_ifs with h1 h2
  · exact Nat.sub_le_sub_right ht _
  · exact absurd (h1.trans_le (Nat.cast_le.mpr ht)) h2
  · exact Nat.zero_le _
  · exact le_rfl

/-- Adding edges to `G` can only increase the broadcast signal between any two vertices. -/
lemma broadcastSignal_mono_graph {G H : SimpleGraph V} (hGH : G ≤ H) (t : ℕ) (u v : V) :
    G.broadcastSignal t u v ≤ H.broadcastSignal t u v := by
  rw [broadcastSignal_def, broadcastSignal_def]
  split_ifs with hG hH
  · have hle : H.edist u v ≤ G.edist u v := edist_anti hGH
    have hGreach : G.Reachable u v :=
      edist_ne_top_iff_reachable.mp (ne_top_of_lt (hG.trans_le le_top))
    have hHreach : H.Reachable u v :=
      edist_ne_top_iff_reachable.mp (ne_top_of_lt (hH.trans_le le_top))
    rw [← hGreach.coe_dist_eq_edist, ← hHreach.coe_dist_eq_edist] at hle
    exact Nat.sub_le_sub_left (Nat.cast_le.mp hle) t
  · exact absurd ((edist_anti hGH).trans_lt hG) hH
  · exact Nat.zero_le _
  · exact le_rfl

/-- Graph isomorphisms preserve broadcast signal. -/
lemma Iso.broadcastSignal_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (t : ℕ) (u v : V) : H.broadcastSignal t (e u) (e v) = G.broadcastSignal t u v := by
  by_cases hr : G.Reachable u v
  · have hd : G.edist u v = G.dist u v := hr.coe_dist_eq_edist.symm
    have hdH : H.edist (e u) (e v) = G.dist u v := (e.edist_eq u v).trans hd
    rw [broadcastSignal_of_edist_eq hdH, broadcastSignal_of_edist_eq hd]
  · have htopG : G.edist u v = ⊤ := edist_eq_top_of_not_reachable hr
    have htopH : H.edist (e u) (e v) = ⊤ := (e.edist_eq u v).trans htopG
    have hG0 : G.broadcastSignal t u v = 0 :=
      (broadcastSignal_eq_zero_iff G t u v).mpr (htopG ▸ le_top)
    have hH0 : H.broadcastSignal t (e u) (e v) = 0 :=
      (broadcastSignal_eq_zero_iff H t (e u) (e v)).mpr (htopH ▸ le_top)
    rw [hH0, hG0]

/-- Signal in an induced subgraph `G.induce S` is at most the ambient signal in `G`. -/
lemma induce_broadcastSignal_le (G : SimpleGraph V) (S : Set V) (t : ℕ) (u v : S) :
    (G.induce S).broadcastSignal t u v ≤ G.broadcastSignal t u.1 v.1 := by
  have hed : G.edist u.1 v.1 ≤ (G.induce S).edist u v :=
    (Embedding.induce S).toHom.edist_le u v
  rw [broadcastSignal_def, broadcastSignal_def]
  split_ifs with hS hG
  · have hSreach : (G.induce S).Reachable u v :=
      edist_ne_top_iff_reachable.mp (ne_top_of_lt (hS.trans_le le_top))
    have hGreach : G.Reachable u.1 v.1 :=
      edist_ne_top_iff_reachable.mp (ne_top_of_lt (hG.trans_le le_top))
    rw [← hSreach.coe_dist_eq_edist, ← hGreach.coe_dist_eq_edist] at hed
    exact Nat.sub_le_sub_left (Nat.cast_le.mp hed) t
  · exact absurd (hed.trans_lt hS) hG
  · exact Nat.zero_le _
  · exact le_rfl

/-- Signal in an induced subgraph `G.induce S` agrees with the ambient signal in `G` whenever the
induced and ambient extended distances between `u` and `v` coincide. -/
lemma induce_broadcastSignal_eq_of_edist_eq (G : SimpleGraph V) (S : Set V) (t : ℕ) {u v : S}
    (hed : (G.induce S).edist u v = G.edist u.1 v.1) :
    (G.induce S).broadcastSignal t u v = G.broadcastSignal t u.1 v.1 := by
  by_cases hr : G.Reachable u.1 v.1
  · have hdG : G.edist u.1 v.1 = G.dist u.1 v.1 := hr.coe_dist_eq_edist.symm
    have hdS : (G.induce S).edist u v = G.dist u.1 v.1 := hed.trans hdG
    rw [broadcastSignal_of_edist_eq hdS, broadcastSignal_of_edist_eq hdG]
  · have htopG : G.edist u.1 v.1 = ⊤ := edist_eq_top_of_not_reachable hr
    have htopS : (G.induce S).edist u v = ⊤ := hed.trans htopG
    have hG0 : G.broadcastSignal t u.1 v.1 = 0 :=
      (broadcastSignal_eq_zero_iff G t u.1 v.1).mpr (htopG ▸ le_top)
    have hS0 : (G.induce S).broadcastSignal t u v = 0 :=
      (broadcastSignal_eq_zero_iff (G.induce S) t u v).mpr (htopS ▸ le_top)
    rw [hS0, hG0]

end BroadcastSignal

/-! ### 2. Broadcast Reception -/

section BroadcastReception

variable {V W : Type*}

/-- The total broadcast reception at vertex `u` from a set `T` of strength-`t` towers in `G`,
defined via the finitary sum `∑ᶠ v ∈ T, G.broadcastSignal t u v`. -/
noncomputable def broadcastReception (G : SimpleGraph V) (t : ℕ) (T : Set V) (u : V) : ℕ :=
  ∑ᶠ v ∈ T, G.broadcastSignal t u v

/-- Definitional expansion of `SimpleGraph.broadcastReception`. -/
lemma broadcastReception_def (G : SimpleGraph V) (t : ℕ) (T : Set V) (u : V) :
    G.broadcastReception t T u = ∑ᶠ v ∈ T, G.broadcastSignal t u v := by rfl

/-- Strength-`0` towers yield zero reception everywhere. -/
@[simp]
lemma broadcastReception_zero (G : SimpleGraph V) (T : Set V) (u : V) :
    G.broadcastReception 0 T u = 0 := by
  simp [broadcastReception]

/-- An empty tower set yields zero reception everywhere. -/
@[simp]
lemma broadcastReception_empty (G : SimpleGraph V) (t : ℕ) (u : V) :
    G.broadcastReception t ∅ u = 0 := by
  simp [broadcastReception]

private lemma edist_lt_iff_mem_metricBall_pred {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t)
    {u v : V} : G.edist u v < t ↔ v ∈ G.metricBall u (t - 1) := by
  rw [mem_metricBall_iff]
  cases h : G.edist u v with
  | top => simp
  | coe d =>
    simp only [Nat.cast_lt, Nat.cast_le]
    omega

/-- In a locally finite graph, the set of towers in `T` delivering positive strength-`t` signal
to `u` is finite. -/
theorem finite_broadcastSignal_support (G : SimpleGraph V) [G.LocallyFinite] (t : ℕ) (T : Set V)
    (u : V) : (T ∩ Function.support (fun v ↦ G.broadcastSignal t u v)).Finite := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [Function.support]
  · refine (G.finite_metricBall u (t - 1)).subset fun v hv ↦ ?_
    have hpos : 0 < G.broadcastSignal t u v := Nat.pos_of_ne_zero hv.2
    exact (edist_lt_iff_mem_metricBall_pred ht).mp ((G.broadcastSignal_pos_iff t u v).mp hpos)

/-- `G.broadcastReception t T u` equals the finite sum over any finset `B` containing all towers in
`T` at distance `< t` from `u`. -/
theorem broadcastReception_eq_sum_of_subset (G : SimpleGraph V) (t : ℕ)
    (T : Set V) (u : V) {B : Finset V}
    (hB : {v ∈ T | G.edist u v < t} ⊆ (B : Set V)) :
    G.broadcastReception t T u = ∑ v ∈ B, T.indicator (fun w ↦ G.broadcastSignal t u w) v := by
  classical
  rw [broadcastReception_def, finsum_mem_def]
  have hsub :
      Function.support (Set.indicator T (fun v ↦ G.broadcastSignal t u v)) ⊆ (B : Set V) := by
    intro v hv
    rw [Function.mem_support, Set.indicator_apply] at hv
    split_ifs at hv with hvT
    · exact hB ⟨hvT, (G.broadcastSignal_pos_iff t u v).mp (Nat.pos_of_ne_zero hv)⟩
    · exact absurd rfl hv
  exact finsum_eq_sum_of_support_subset _ hsub

/-- Under `[G.LocallyFinite]` and `1 ≤ t`, `G.broadcastReception t T u` equals the finite sum of
`t - G.dist u v` over towers `v ∈ T` in the closed metric ball `G.metricBall u (t - 1)`. -/
theorem broadcastReception_eq_sum_metricBall (G : SimpleGraph V) [G.LocallyFinite] {t : ℕ}
    (ht : 1 ≤ t) (T : Set V) (u : V) :
    G.broadcastReception t T u =
      by
        classical
        exact ∑ v ∈ (G.finite_metricBall u (t - 1)).toFinset with v ∈ T, (t - G.dist u v) := by
  classical
  have hB : {v ∈ T | G.edist u v < t} ⊆ ((G.finite_metricBall u (t - 1)).toFinset : Set V) := by
    intro v ⟨_, hlt⟩
    rw [Set.Finite.coe_toFinset]
    exact (edist_lt_iff_mem_metricBall_pred ht).mp hlt
  rw [G.broadcastReception_eq_sum_of_subset t T u hB, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Set.indicator_apply]
  split_ifs with hvT
  · have hlt : G.edist u v < t :=
      (edist_lt_iff_mem_metricBall_pred ht).mpr ((G.finite_metricBall u (t - 1)).mem_toFinset.mp hv)
    rw [broadcastSignal_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  · rfl

/-- Exact finite-set evaluation: if `{v ∈ T | G.edist u v < t} = (F : Set V)` for a finset `F`,
then `G.broadcastReception t T u = ∑ v ∈ F, G.broadcastSignal t u v`. -/
theorem broadcastReception_eq_sum_of_eq (G : SimpleGraph V) (t : ℕ)
    (T : Set V) (u : V) {F : Finset V} (hF : {v ∈ T | G.edist u v < t} = (F : Set V)) :
    G.broadcastReception t T u = ∑ v ∈ F, G.broadcastSignal t u v := by
  rw [G.broadcastReception_eq_sum_of_subset t T u hF.subset]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hv' : v ∈ {w ∈ T | G.edist u w < t} := hF.symm ▸ Finset.mem_coe.mpr hv
  exact Set.indicator_of_mem hv'.1 _

/-- Any finite subset `F ⊆ T` provides a lower bound on `G.broadcastReception t T u`. -/
theorem sum_broadcastSignal_le_broadcastReception (G : SimpleGraph V) [G.LocallyFinite] (t : ℕ)
    (T : Set V) (u : V) {F : Finset V} (hFT : (F : Set V) ⊆ T) :
    ∑ v ∈ F, G.broadcastSignal t u v ≤ G.broadcastReception t T u := by
  classical
  have hfin := G.finite_broadcastSignal_support t T u
  let B : Finset V := F ∪ hfin.toFinset
  have hB : {v ∈ T | G.edist u v < t} ⊆ (B : Set V) := by
    intro v ⟨hvT, hlt⟩
    refine Finset.mem_coe.mpr (Finset.mem_union_right F ?_)
    exact hfin.mem_toFinset.mpr ⟨hvT, Nat.ne_of_gt ((G.broadcastSignal_pos_iff t u v).mpr hlt)⟩
  rw [G.broadcastReception_eq_sum_of_subset t T u hB]
  calc ∑ v ∈ F, G.broadcastSignal t u v
      = ∑ v ∈ F, T.indicator (fun w ↦ G.broadcastSignal t u w) v :=
        Finset.sum_congr rfl fun v hv ↦ (Set.indicator_of_mem (hFT (Finset.mem_coe.mpr hv)) _).symm
    _ ≤ ∑ v ∈ B, T.indicator (fun w ↦ G.broadcastSignal t u w) v :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left

/-- Every tower `v ∈ T` contributes at least `G.broadcastSignal t u v` to reception at `u`. -/
lemma broadcastSignal_le_broadcastReception (G : SimpleGraph V) [G.LocallyFinite] (t : ℕ)
    {T : Set V} {u v : V} (hv : v ∈ T) :
    G.broadcastSignal t u v ≤ G.broadcastReception t T u := by
  simpa using G.sum_broadcastSignal_le_broadcastReception t T u (F := {v})
    (by simpa [Set.singleton_subset_iff] using hv)

/-- Any two distinct towers `v₁, v₂ ∈ T` contribute at least the sum of their signals. -/
lemma broadcastSignal_add_le_broadcastReception (G : SimpleGraph V) [G.LocallyFinite] (t : ℕ)
    {T : Set V} {u v₁ v₂ : V} (hv₁ : v₁ ∈ T) (hv₂ : v₂ ∈ T) (hne : v₁ ≠ v₂) :
    G.broadcastSignal t u v₁ + G.broadcastSignal t u v₂ ≤ G.broadcastReception t T u := by
  classical
  have hsub : (({v₁, v₂} : Finset V) : Set V) ⊆ T := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  simpa [Finset.sum_pair hne] using
    G.sum_broadcastSignal_le_broadcastReception t T u (F := {v₁, v₂}) hsub

/-- Every tower vertex `u ∈ T` receives at least its own strength `t`. -/
lemma le_broadcastReception_of_mem (G : SimpleGraph V) [G.LocallyFinite] (t : ℕ)
    {T : Set V} {u : V} (hu : u ∈ T) : t ≤ G.broadcastReception t T u := by
  simpa using G.broadcastSignal_le_broadcastReception t (u := u) hu

/-- For a finset of towers `S : Finset V`, reception equals the finite sum of `broadcastSignal`
over `S` (no `Fintype V` or `LocallyFinite` required). -/
@[simp]
theorem broadcastReception_coe_finset_eq_sum (G : SimpleGraph V) (t : ℕ) (S : Finset V) (u : V) :
    G.broadcastReception t (S : Set V) u = ∑ v ∈ S, G.broadcastSignal t u v := by
  rw [broadcastReception_def, finsum_mem_coe_finset]

/-- For a finset of towers `S : Finset V`, reception equals the filtered sum of `t - G.dist u v`
over towers `v ∈ S` with `G.edist u v < t`. -/
theorem broadcastReception_coe_finset_eq_sum_filter (G : SimpleGraph V) (t : ℕ) (S : Finset V)
    (u : V) :
    G.broadcastReception t (S : Set V) u =
      by classical exact ∑ v ∈ S with G.edist u v < t, (t - G.dist u v) := by
  classical
  rw [broadcastReception_coe_finset_eq_sum, Finset.sum_filter]
  rfl

/-- Reception is monotone in the tower set `T`. -/
theorem broadcastReception_mono_set (G : SimpleGraph V) [G.LocallyFinite] (t : ℕ)
    {T₁ T₂ : Set V} (hT : T₁ ⊆ T₂) (u : V) :
    G.broadcastReception t T₁ u ≤ G.broadcastReception t T₂ u := by
  classical
  have hfin₁ := G.finite_broadcastSignal_support t T₁ u
  have hfin₂ := G.finite_broadcastSignal_support t T₂ u
  let B : Finset V := hfin₁.toFinset ∪ hfin₂.toFinset
  have hB₁ : {v ∈ T₁ | G.edist u v < t} ⊆ (B : Set V) := fun v ⟨hvT, hlt⟩ ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin₁.mem_toFinset.mpr
      ⟨hvT, Nat.ne_of_gt ((G.broadcastSignal_pos_iff t u v).mpr hlt)⟩))
  have hB₂ : {v ∈ T₂ | G.edist u v < t} ⊆ (B : Set V) := fun v ⟨hvT, hlt⟩ ↦
    Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin₂.mem_toFinset.mpr
      ⟨hvT, Nat.ne_of_gt ((G.broadcastSignal_pos_iff t u v).mpr hlt)⟩))
  rw [G.broadcastReception_eq_sum_of_subset t T₁ u hB₁,
    G.broadcastReception_eq_sum_of_subset t T₂ u hB₂]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases h1 : v ∈ T₁
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hT h1)]
  · rw [Set.indicator_of_notMem h1]
    exact Nat.zero_le _

/-- Reception is monotone in the broadcasting strength `t`. -/
theorem broadcastReception_mono_strength (G : SimpleGraph V) [G.LocallyFinite] {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) (T : Set V) (u : V) :
    G.broadcastReception t₁ T u ≤ G.broadcastReception t₂ T u := by
  classical
  have hfin₁ := G.finite_broadcastSignal_support t₁ T u
  have hfin₂ := G.finite_broadcastSignal_support t₂ T u
  let B : Finset V := hfin₁.toFinset ∪ hfin₂.toFinset
  have hB₁ : {v ∈ T | G.edist u v < t₁} ⊆ (B : Set V) := fun v ⟨hvT, hlt⟩ ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin₁.mem_toFinset.mpr
      ⟨hvT, Nat.ne_of_gt ((G.broadcastSignal_pos_iff t₁ u v).mpr hlt)⟩))
  have hB₂ : {v ∈ T | G.edist u v < t₂} ⊆ (B : Set V) := fun v ⟨hvT, hlt⟩ ↦
    Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin₂.mem_toFinset.mpr
      ⟨hvT, Nat.ne_of_gt ((G.broadcastSignal_pos_iff t₂ u v).mpr hlt)⟩))
  rw [G.broadcastReception_eq_sum_of_subset t₁ T u hB₁,
    G.broadcastReception_eq_sum_of_subset t₂ T u hB₂]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases hv : v ∈ T
  · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
    exact G.broadcastSignal_mono_strength ht u v
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv]

/-- Adding edges to `G` (within a locally finite supergraph `H`) can only increase reception. -/
theorem broadcastReception_mono_graph {G H : SimpleGraph V} [H.LocallyFinite] (hGH : G ≤ H)
    (t : ℕ) (T : Set V) (u : V) :
    G.broadcastReception t T u ≤ H.broadcastReception t T u := by
  classical
  have hfinH := H.finite_broadcastSignal_support t T u
  let B : Finset V := hfinH.toFinset
  have hBH : {v ∈ T | H.edist u v < t} ⊆ (B : Set V) := fun v ⟨hvT, hlt⟩ ↦
    Finset.mem_coe.mpr (hfinH.mem_toFinset.mpr
      ⟨hvT, Nat.ne_of_gt ((H.broadcastSignal_pos_iff t u v).mpr hlt)⟩)
  have hsubG : Function.support (Set.indicator T (fun v ↦ G.broadcastSignal t u v)) ⊆
      (B : Set V) := by
    intro v hv
    rw [Function.mem_support, Set.indicator_apply] at hv
    split_ifs at hv with hvT
    · have hposG : 0 < G.broadcastSignal t u v := Nat.pos_of_ne_zero hv
      have hposH : 0 < H.broadcastSignal t u v :=
        hposG.trans_le (broadcastSignal_mono_graph hGH t u v)
      exact hBH ⟨hvT, (H.broadcastSignal_pos_iff t u v).mp hposH⟩
    · exact absurd rfl hv
  rw [broadcastReception_def, finsum_mem_def, finsum_eq_sum_of_support_subset _ hsubG,
    H.broadcastReception_eq_sum_of_subset t T u hBH]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases hv : v ∈ T
  · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
    exact broadcastSignal_mono_graph hGH t u v
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv]

/-- Graph isomorphisms preserve broadcast reception. -/
theorem Iso.broadcastReception_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (t : ℕ) (T : Set V) (u : V) :
    H.broadcastReception t (e '' T) (e u) = G.broadcastReception t T u := by
  rw [broadcastReception_def, broadcastReception_def, finsum_mem_def, finsum_mem_def]
  have hcomp :
      Set.indicator (e '' T) (fun w ↦ H.broadcastSignal t (e u) w) ∘ e =
        Set.indicator T (fun v ↦ G.broadcastSignal t u v) := by
    funext v
    dsimp only [Function.comp_apply]
    by_cases hv : v ∈ T
    · rw [Set.indicator_of_mem (Set.mem_image_of_mem e hv), Set.indicator_of_mem hv,
        e.broadcastSignal_eq]
    · rw [Set.indicator_of_notMem (by rwa [e.injective.mem_set_image]),
        Set.indicator_of_notMem hv]
  rw [← hcomp]
  exact (finsum_comp_equiv e.toEquiv).symm

/-- Reception in an induced subgraph `G.induce S` from `Subtype.val ⁻¹' T` is at most the ambient
reception in `G` from `T`. -/
theorem induce_broadcastReception_le (G : SimpleGraph V) [G.LocallyFinite] (S : Set V) (t : ℕ)
    (T : Set V) (u : S) :
    (G.induce S).broadcastReception t (Subtype.val ⁻¹' T) u ≤ G.broadcastReception t T u.1 := by
  classical
  have hfinG := G.finite_broadcastSignal_support t T u.1
  let F : Finset S := hfinG.toFinset.preimage Subtype.val Subtype.val_injective.injOn
  have hsubS : Function.support
      (Set.indicator (Subtype.val ⁻¹' T) (fun v : S ↦ (G.induce S).broadcastSignal t u v)) ⊆
      (F : Set S) := by
    intro v hv
    rw [Function.mem_support, Set.indicator_apply] at hv
    split_ifs at hv with hvT
    · have hposS : 0 < (G.induce S).broadcastSignal t u v := Nat.pos_of_ne_zero hv
      have hposG : 0 < G.broadcastSignal t u.1 v.1 :=
        hposS.trans_le (G.induce_broadcastSignal_le S t u v)
      exact Finset.mem_coe.mpr (Finset.mem_preimage.mpr
        (hfinG.mem_toFinset.mpr ⟨hvT, Nat.ne_of_gt hposG⟩))
    · exact absurd rfl hv
  rw [broadcastReception_def, finsum_mem_def, finsum_eq_sum_of_support_subset _ hsubS]
  have hmap : ∑ v ∈ F, Set.indicator (Subtype.val ⁻¹' T)
      (fun w : S ↦ (G.induce S).broadcastSignal t u w) v ≤
      ∑ v ∈ F.filter (fun w : S ↦ w.1 ∈ T), G.broadcastSignal t u.1 v.1 := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_preimage]
    split_ifs
    · exact G.induce_broadcastSignal_le S t u v
    · exact le_rfl
  refine hmap.trans ?_
  let Fimg : Finset V := (F.filter fun w : S ↦ w.1 ∈ T).map ⟨Subtype.val, Subtype.val_injective⟩
  have hsum_eq : ∑ v ∈ F.filter (fun w : S ↦ w.1 ∈ T), G.broadcastSignal t u.1 v.1 =
      ∑ w ∈ Fimg, G.broadcastSignal t u.1 w := by
    simp [Fimg]
  rw [hsum_eq]
  refine G.sum_broadcastSignal_le_broadcastReception t T u.1 fun w hw ↦ ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw)
  exact (Finset.mem_filter.mp hv).2

end BroadcastReception

/-! ### 3. `(t, r)` Broadcast Domination and Broadcast Domination Number -/

section BroadcastDomination

variable {V W : Type*}

/-- A tower set `T : Set V` is **`(t, r)`-broadcast dominating** in `G` if every vertex `u : V`
receives total strength-`t` broadcast signal at least `r` from `T`. -/
def IsBroadcastDominating (G : SimpleGraph V) (t r : ℕ) (T : Set V) : Prop :=
  ∀ u : V, r ≤ G.broadcastReception t T u

/-- Definitional expansion of `SimpleGraph.IsBroadcastDominating`. -/
lemma isBroadcastDominating_def (G : SimpleGraph V) (t r : ℕ) (T : Set V) :
    G.IsBroadcastDominating t r T = ∀ u : V, r ≤ G.broadcastReception t T u := by rfl

/-- Logical characterization of `SimpleGraph.IsBroadcastDominating`. -/
@[grind =]
lemma isBroadcastDominating_iff {G : SimpleGraph V} {t r : ℕ} {T : Set V} :
    G.IsBroadcastDominating t r T ↔ ∀ u : V, r ≤ G.broadcastReception t T u := by rfl

/-- Every set of towers is `(t, 0)`-broadcast dominating. -/
@[simp]
lemma isBroadcastDominating_zero_right (G : SimpleGraph V) (t : ℕ) (T : Set V) :
    G.IsBroadcastDominating t 0 T := fun _ ↦ Nat.zero_le _

/-- In a locally finite graph, `Set.univ` is `(t, r)`-broadcast dominating whenever `r ≤ t`. -/
lemma isBroadcastDominating_univ (G : SimpleGraph V) [G.LocallyFinite] {t r : ℕ} (hrt : r ≤ t) :
    G.IsBroadcastDominating t r Set.univ :=
  fun u ↦ hrt.trans (G.le_broadcastReception_of_mem t (Set.mem_univ u))

/-- For `1 ≤ r`, the empty tower set is `(t, r)`-broadcast dominating iff `V` is empty. -/
lemma isBroadcastDominating_empty_iff (G : SimpleGraph V) (t : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    G.IsBroadcastDominating t r ∅ ↔ IsEmpty V := by
  refine ⟨fun h ↦ ⟨fun u ↦ ?_⟩, fun _ u ↦ isEmptyElim u⟩
  have := h u
  simp at this
  omega

/-- Upward monotonicity of `IsBroadcastDominating` in the tower set `T`. -/
theorem IsBroadcastDominating.mono {G : SimpleGraph V} [G.LocallyFinite] {t r : ℕ}
    {T₁ T₂ : Set V} (hT₁ : G.IsBroadcastDominating t r T₁) (h : T₁ ⊆ T₂) :
    G.IsBroadcastDominating t r T₂ :=
  fun u ↦ (hT₁ u).trans (G.broadcastReception_mono_set t h u)

/-- Monotonicity of `IsBroadcastDominating` in `(t, r)`: increasing strength `t` or decreasing
reception threshold `r` preserves broadcast domination. -/
theorem IsBroadcastDominating.mono_params {G : SimpleGraph V} [G.LocallyFinite]
    {t₁ t₂ r₁ r₂ : ℕ} {T : Set V} (hT : G.IsBroadcastDominating t₁ r₁ T)
    (ht : t₁ ≤ t₂) (hr : r₂ ≤ r₁) : G.IsBroadcastDominating t₂ r₂ T :=
  fun u ↦ hr.trans ((hT u).trans (G.broadcastReception_mono_strength ht T u))

/-- Adding edges to `G` (within a locally finite supergraph `H`) preserves `(t, r)`-broadcast
domination. -/
theorem IsBroadcastDominating.of_le {G H : SimpleGraph V} [H.LocallyFinite] {t r : ℕ} {T : Set V}
    (hT : G.IsBroadcastDominating t r T) (hGH : G ≤ H) : H.IsBroadcastDominating t r T :=
  fun u ↦ (hT u).trans (broadcastReception_mono_graph hGH t T u)

/-- Graph isomorphisms preserve and reflect `(t, r)`-broadcast dominating sets. -/
theorem Iso.isBroadcastDominating_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (t r : ℕ) (T : Set V) :
    H.IsBroadcastDominating t r (e '' T) ↔ G.IsBroadcastDominating t r T := by
  refine ⟨fun h u ↦ ?_, fun h w ↦ ?_⟩
  · simpa [e.broadcastReception_eq t T u] using h (e u)
  · have hw := h (e.symm w)
    rw [← e.broadcastReception_eq t T (e.symm w), e.apply_symm_apply] at hw
    exact hw

/-- Restriction to an isometric induced subgraph: if `G.induce S` preserves distances on `S`, and
every `u ∈ S` already receives reception at least `r` in `G` from `T ∩ S`, then `Subtype.val ⁻¹' T`
is `(t, r)`-broadcast dominating in `G.induce S`. -/
theorem IsBroadcastDominating.induce_of_isometric {G : SimpleGraph V} [G.LocallyFinite]
    {S T : Set V} {t r : ℕ}
    (hiso : ∀ u v : S, (G.induce S).edist u v = G.edist u.1 v.1)
    (hrec : ∀ u ∈ S, r ≤ G.broadcastReception t (T ∩ S) u) :
    (G.induce S).IsBroadcastDominating t r (Subtype.val ⁻¹' T) := by
  classical
  intro u
  have hfin := G.finite_broadcastSignal_support t (T ∩ S) u.1
  let F : Finset S := hfin.toFinset.preimage Subtype.val Subtype.val_injective.injOn
  have hB : {v ∈ T ∩ S | G.edist u.1 v < t} ⊆
      ((F.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) := by
    intro v ⟨⟨hvT, hvS⟩, hlt⟩
    have hvmem : v ∈ hfin.toFinset := hfin.mem_toFinset.mpr
      ⟨⟨hvT, hvS⟩, Nat.ne_of_gt ((G.broadcastSignal_pos_iff t u.1 v).mpr hlt)⟩
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr
      ⟨⟨v, hvS⟩, Finset.mem_preimage.mpr hvmem, rfl⟩)
  have hGeq : G.broadcastReception t (T ∩ S) u.1 =
      ∑ v ∈ F, if v.1 ∈ T then G.broadcastSignal t u.1 v.1 else 0 := by
    rw [G.broadcastReception_eq_sum_of_subset t (T ∩ S) u.1 hB, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, Set.indicator_apply, Set.mem_inter_iff, v.2, and_true]
  have hBS : {v ∈ Subtype.val ⁻¹' T | (G.induce S).edist u v < t} ⊆ (F : Set S) := by
    intro v ⟨hvT, hlt⟩
    rw [hiso u v] at hlt
    exact Finset.mem_coe.mpr (Finset.mem_preimage.mpr (hfin.mem_toFinset.mpr
      ⟨⟨hvT, v.2⟩, Nat.ne_of_gt ((G.broadcastSignal_pos_iff t u.1 v.1).mpr hlt)⟩))
  have hSeq : (G.induce S).broadcastReception t (Subtype.val ⁻¹' T) u =
      ∑ v ∈ F, if v.1 ∈ T then G.broadcastSignal t u.1 v.1 else 0 := by
    rw [(G.induce S).broadcastReception_eq_sum_of_subset t (Subtype.val ⁻¹' T) u hBS]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_preimage]
    split_ifs
    · exact G.induce_broadcastSignal_eq_of_edist_eq S t (hiso u v)
    · rfl
  rw [hSeq, ← hGeq]
  exact hrec u.1 u.2

/-- Gluing / induced-subgraph cover criterion: if every vertex `u : V` belongs to some piece `P i`
on which `Subtype.val ⁻¹' T` is `(t, r)`-broadcast dominating in `G.induce (P i)`, then `T` is
`(t, r)`-broadcast dominating in `G`. -/
theorem isBroadcastDominating_of_induce_cover {ι : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {t r : ℕ} {T : Set V} (P : ι → Set V) (hcov : ∀ u : V, ∃ i : ι, u ∈ P i)
    (hdom : ∀ i : ι, (G.induce (P i)).IsBroadcastDominating t r (Subtype.val ⁻¹' T)) :
    G.IsBroadcastDominating t r T := by
  intro u
  obtain ⟨i, hui⟩ := hcov u
  exact (hdom i ⟨u, hui⟩).trans (G.induce_broadcastReception_le (P i) t T ⟨u, hui⟩)

/-- The **`(t, r)` broadcast domination number** $\gamma_{t, r}(G)$ of a finite simple graph `G`:
the minimum cardinality of a `(t, r)`-broadcast dominating finset in `G`. Note that when `r > t`
and `G` has isolated vertices (or no subset achieves threshold `r`), the set of feasible
cardinalities may be empty, in which case `sInf ∅ = 0`; existence and attainment lemmas therefore
guard with `r ≤ t`. -/
noncomputable def broadcastDomNumber [Fintype V] (G : SimpleGraph V) (t r : ℕ) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧ ∃ S : Finset V, G.IsBroadcastDominating t r (S : Set V) ∧
    S.card = k}

/-- Definitional simplification of `SimpleGraph.broadcastDomNumber` removing the redundant
`k ≤ Fintype.card V` bound. -/
theorem broadcastDomNumber_def [Fintype V] (G : SimpleGraph V) (t r : ℕ) :
    G.broadcastDomNumber t r =
      sInf {k | ∃ S : Finset V, G.IsBroadcastDominating t r (S : Set V) ∧ S.card = k} := by
  rw [broadcastDomNumber]
  congr 1
  ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- When `r ≤ t`, every finite graph admits a `(t, r)`-broadcast dominating finset achieving
`G.broadcastDomNumber t r`. -/
theorem exists_isBroadcastDominating_card_eq_broadcastDomNumber [Fintype V] (G : SimpleGraph V)
    {t r : ℕ} (hrt : r ≤ t) :
    ∃ S : Finset V, G.IsBroadcastDominating t r (S : Set V) ∧
      S.card = G.broadcastDomNumber t r := by
  classical
  rw [broadcastDomNumber_def]
  exact Nat.sInf_mem
    (s := {k | ∃ S : Finset V, G.IsBroadcastDominating t r (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, by simpa using G.isBroadcastDominating_univ hrt, Finset.card_univ⟩

/-- Every `(t, r)`-broadcast dominating finset has cardinality at least
`G.broadcastDomNumber t r`. -/
theorem broadcastDomNumber_le_of_isBroadcastDominating [Fintype V] {G : SimpleGraph V} {t r : ℕ}
    {S : Finset V} (hS : G.IsBroadcastDominating t r (S : Set V)) :
    G.broadcastDomNumber t r ≤ S.card := by
  rw [broadcastDomNumber_def]
  exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- When `r ≤ t`, `G.broadcastDomNumber t r ≤ Fintype.card V`. -/
theorem broadcastDomNumber_le_card [Fintype V] (G : SimpleGraph V) {t r : ℕ} (hrt : r ≤ t) :
    G.broadcastDomNumber t r ≤ Fintype.card V := by
  classical
  exact (G.broadcastDomNumber_le_of_isBroadcastDominating (S := Finset.univ)
    (by simpa using G.isBroadcastDominating_univ hrt)).trans_eq Finset.card_univ

/-- On a nonempty finite graph, `1 ≤ G.broadcastDomNumber t r` whenever `1 ≤ r ≤ t`. -/
theorem one_le_broadcastDomNumber_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {t r : ℕ} (hr : 1 ≤ r) (hrt : r ≤ t) : 1 ≤ G.broadcastDomNumber t r := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isBroadcastDominating_card_eq_broadcastDomNumber hrt
  rw [← hcard]
  exact Nat.pos_of_ne_zero fun hc ↦ by
    have h0 := Finset.card_eq_zero.mp hc
    subst h0
    rw [Finset.coe_empty, G.isBroadcastDominating_empty_iff t hr] at hS
    exact not_isEmpty_of_nonempty V hS

/-- For `r = 0`, `G.broadcastDomNumber t 0 = 0`. -/
@[simp]
theorem broadcastDomNumber_zero_right [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    G.broadcastDomNumber t 0 = 0 :=
  Nat.eq_zero_of_le_zero
    ((G.broadcastDomNumber_le_of_isBroadcastDominating (S := ∅)
      (G.isBroadcastDominating_zero_right t _)).trans_eq Finset.card_empty)

/-- On an empty vertex type, `G.broadcastDomNumber t r = 0`. -/
@[simp]
theorem broadcastDomNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) (t r : ℕ) :
    G.broadcastDomNumber t r = 0 :=
  Nat.eq_zero_of_le_zero
    ((G.broadcastDomNumber_le_of_isBroadcastDominating (S := ∅)
      (fun u ↦ isEmptyElim u)).trans_eq Finset.card_empty)

/-- Monotonicity of `broadcastDomNumber` in `(t, r)` when `r₁ ≤ t₁`. -/
theorem broadcastDomNumber_anti_params [Fintype V] (G : SimpleGraph V)
    {t₁ t₂ r₁ r₂ : ℕ} (hrt : r₁ ≤ t₁) (ht : t₁ ≤ t₂) (hr : r₂ ≤ r₁) :
    G.broadcastDomNumber t₂ r₂ ≤ G.broadcastDomNumber t₁ r₁ := by
  classical
  obtain ⟨S, hS, hcard⟩ := G.exists_isBroadcastDominating_card_eq_broadcastDomNumber hrt
  exact (G.broadcastDomNumber_le_of_isBroadcastDominating (hS.mono_params ht hr)).trans_eq hcard

/-- Adding edges cannot increase `broadcastDomNumber` (when `r ≤ t`). -/
theorem broadcastDomNumber_anti_graph [Fintype V] {G H : SimpleGraph V} {t r : ℕ} (hrt : r ≤ t)
    (hGH : G ≤ H) : H.broadcastDomNumber t r ≤ G.broadcastDomNumber t r := by
  classical
  obtain ⟨S, hS, hcard⟩ := G.exists_isBroadcastDominating_card_eq_broadcastDomNumber hrt
  exact (H.broadcastDomNumber_le_of_isBroadcastDominating (hS.of_le hGH)).trans_eq hcard

/-- Graph isomorphisms preserve `broadcastDomNumber`. -/
theorem Iso.broadcastDomNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (t r : ℕ) : G.broadcastDomNumber t r = H.broadcastDomNumber t r := by
  rw [broadcastDomNumber_def, broadcastDomNumber_def]
  congr 1
  ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (e.isBroadcastDominating_image_iff t r (S : Set V)).mpr hS
  · simpa [Finset.coe_map] using (e.symm.isBroadcastDominating_image_iff t r (T : Set W)).mpr hT

end BroadcastDomination

/-! ### 4. Exact Specializations to Distance Domination and Ordinary Domination -/

section Specializations

variable {V : Type*}

/-- For `1 ≤ t`, `(t, 1)`-broadcast domination coincides with distance-`(t - 1)` domination. -/
theorem isBroadcastDominating_one_right_iff (G : SimpleGraph V) [G.LocallyFinite] {t : ℕ}
    (ht : 1 ≤ t) (S : Set V) :
    G.IsBroadcastDominating t 1 S ↔ G.IsDistDominatingSet (t - 1) S := by
  classical
  rw [isBroadcastDominating_iff, isDistDominatingSet_iff]
  refine forall_congr' fun u ↦ ?_
  constructor
  · intro hrec
    rw [G.broadcastReception_eq_sum_metricBall ht S u] at hrec
    have hpos : 0 < ∑ v ∈ (G.finite_metricBall u (t - 1)).toFinset with v ∈ S,
        (t - G.dist u v) := Nat.lt_of_lt_of_le Nat.zero_lt_one hrec
    obtain ⟨v, hv, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    obtain ⟨hvB, hvS⟩ := Finset.mem_filter.mp hv
    exact ⟨v, hvS, (G.finite_metricBall u (t - 1)).mem_toFinset.mp hvB⟩
  · rintro ⟨v, hvS, hed⟩
    have hlt : G.edist u v < t := (edist_lt_iff_mem_metricBall_pred ht).mpr hed
    have hsig : 1 ≤ G.broadcastSignal t u v := (G.broadcastSignal_pos_iff t u v).mpr hlt
    exact hsig.trans (G.broadcastSignal_le_broadcastReception t hvS)

/-- For `1 ≤ t` on a finite graph, `G.broadcastDomNumber t 1 = G.distDomNum (t - 1)`. -/
theorem broadcastDomNumber_one_right [Fintype V] (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    G.broadcastDomNumber t 1 = G.distDomNum (t - 1) := by
  classical
  rw [broadcastDomNumber_def, distDomNum_def]
  simp only [G.isBroadcastDominating_one_right_iff ht]

/-- `(1, 1)`-broadcast domination holds if and only if `S = Set.univ`. -/
@[simp]
theorem isBroadcastDominating_one_one_iff (G : SimpleGraph V) [G.LocallyFinite] (S : Set V) :
    G.IsBroadcastDominating 1 1 S ↔ S = Set.univ := by
  rw [G.isBroadcastDominating_one_right_iff le_rfl S, Nat.sub_self, isDistDominatingSet_zero_iff]

/-- On any finite graph, `G.broadcastDomNumber 1 1 = Fintype.card V`. -/
@[simp]
theorem broadcastDomNumber_one_one [Fintype V] (G : SimpleGraph V) :
    G.broadcastDomNumber 1 1 = Fintype.card V := by
  rw [G.broadcastDomNumber_one_right le_rfl, Nat.sub_self, distDomNum_zero]

/-- `(2, 1)`-broadcast domination coincides with ordinary domination
`SimpleGraph.IsDominatingSet`. -/
@[simp]
theorem isBroadcastDominating_two_one_iff (G : SimpleGraph V) [G.LocallyFinite] (S : Set V) :
    G.IsBroadcastDominating 2 1 S ↔ G.IsDominatingSet S := by
  rw [G.isBroadcastDominating_one_right_iff (by decide : 1 ≤ 2) S]
  exact G.isDistDominatingSet_one_iff S

/-- On any finite graph, `G.broadcastDomNumber 2 1 = G.dominationNumber`. -/
@[simp]
theorem broadcastDomNumber_two_one [Fintype V] (G : SimpleGraph V) :
    G.broadcastDomNumber 2 1 = G.dominationNumber := by
  rw [G.broadcastDomNumber_one_right (by decide : 1 ≤ 2)]
  exact G.distDomNum_one

end Specializations

/-! ### 5. General Lower Bounds and Weighted Dual Certificates -/

section LowerBounds

variable {V : Type*}

/-- **Weighted dual lower bound for distance-`k` domination**: if a vertex weight `w : V → ℕ`
satisfies $\sum_{v : \mathrm{edist}(u, v) \le k} w(v) \le K$ for every $u \in V$, then every
distance-`k` dominating finset `S` satisfies $\sum_{v \in V} w(v) \le K \cdot |S|$. -/
theorem sum_weight_le_mul_card_of_isDistDominatingSet [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (w : V → ℕ) (K : ℕ)
    (hK : ∀ u : V, ∑ v ∈ by classical exact Finset.univ.filter (fun v ↦ G.edist u v ≤ k),
      w v ≤ K)
    {S : Finset V} (hS : G.IsDistDominatingSet k (S : Set V)) :
    ∑ v : V, w v ≤ K * S.card := by
  classical
  have hcov : (Finset.univ : Finset V) ⊆
      S.biUnion (fun u ↦ Finset.univ.filter fun v ↦ G.edist u v ≤ k) := by
    intro v _
    obtain ⟨u, huS, hed⟩ := hS v
    rw [edist_comm] at hed
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_coe.mp huS,
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hed⟩⟩
  have hbi : ∑ v ∈ S.biUnion (fun u ↦ Finset.univ.filter fun v ↦ G.edist u v ≤ k), w v ≤
      ∑ u ∈ S, ∑ v ∈ Finset.univ.filter (fun v ↦ G.edist u v ≤ k), w v := by
    clear hS hcov
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion :
          ∑ v ∈ (Finset.univ.filter fun v ↦ G.edist a v ≤ k) ∪
            s.biUnion (fun u ↦ Finset.univ.filter fun v ↦ G.edist u v ≤ k), w v ≤
          (∑ v ∈ Finset.univ.filter (fun v ↦ G.edist a v ≤ k), w v) +
            ∑ v ∈ s.biUnion (fun u ↦ Finset.univ.filter fun v ↦ G.edist u v ≤ k), w v := by
        rw [← Finset.sum_union_inter]
        exact Nat.le_add_right _ _
      exact hunion.trans (Nat.add_le_add_left ih _)
  calc ∑ v : V, w v
      ≤ ∑ v ∈ S.biUnion (fun u ↦ Finset.univ.filter fun v ↦ G.edist u v ≤ k), w v :=
        Finset.sum_le_sum_of_subset hcov
    _ ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ.filter (fun v ↦ G.edist u v ≤ k), w v := hbi
    _ ≤ ∑ _u ∈ S, K := Finset.sum_le_sum fun u _ ↦ hK u
    _ = K * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Weighted dual lower bound for `G.distDomNum k`. -/
theorem sum_weight_le_mul_distDomNum [Fintype V] (G : SimpleGraph V) (k : ℕ) (w : V → ℕ) (K : ℕ)
    (hK : ∀ u : V, ∑ v ∈ by classical exact Finset.univ.filter (fun v ↦ G.edist u v ≤ k),
      w v ≤ K) :
    ∑ v : V, w v ≤ K * G.distDomNum k := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isDistDominatingSet_card_eq_distDomNum k
  rw [← hcard]
  exact G.sum_weight_le_mul_card_of_isDistDominatingSet k w K hK hS

/-- Weighted dual lower bound for ordinary domination `G.dominationNumber` using closed
neighborhoods `v = u ∨ G.Adj u v`. -/
theorem sum_weight_le_mul_dominationNumber [Fintype V] (G : SimpleGraph V) (w : V → ℕ) (K : ℕ)
    (hK : ∀ u : V, ∑ v ∈ by classical exact Finset.univ.filter (fun v ↦ v = u ∨ G.Adj u v),
      w v ≤ K) :
    ∑ v : V, w v ≤ K * G.dominationNumber := by
  classical
  rw [← G.distDomNum_one]
  refine G.sum_weight_le_mul_distDomNum 1 w K fun u ↦ ?_
  have hfilt : Finset.univ.filter (fun v : V ↦ G.edist u v ≤ (1 : ℕ)) =
      Finset.univ.filter (fun v : V ↦ v = u ∨ G.Adj u v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_one,
      edist_le_one_iff_adj_or_eq]
    tauto
  rw [hfilt]
  exact hK u

/-- Rational ceiling form of the weighted dual lower bound for ordinary domination. -/
theorem ceil_sum_weight_div_le_dominationNumber [Fintype V] (G : SimpleGraph V) (w : V → ℕ)
    {K : ℕ} (hKpos : 1 ≤ K)
    (hK : ∀ u : V, ∑ v ∈ by classical exact Finset.univ.filter (fun v ↦ v = u ∨ G.Adj u v),
      w v ≤ K) :
    ⌈((∑ v : V, w v : ℕ) : ℚ) / (K : ℚ)⌉₊ ≤ G.dominationNumber := by
  have hK0 : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr hKpos
  refine Nat.ceil_le.mpr ?_
  rw [div_le_iff₀ hK0]
  have hle := G.sum_weight_le_mul_dominationNumber w K hK
  have hcast : ((∑ v : V, w v : ℕ) : ℚ) ≤ (G.dominationNumber : ℚ) * (K : ℚ) := by
    rw [mul_comm]
    exact_mod_cast hle
  exact hcast

/-- **Reach / ball-volume lower bound** for `(t, 1)`-broadcast domination: if `1 ≤ t` and every
closed `(t - 1)`-ball has cardinality at most `B`, then
`Fintype.card V ≤ B * G.broadcastDomNumber t 1`. -/
theorem card_le_mul_broadcastDomNumber_one_right [Fintype V] (G : SimpleGraph V) {t B : ℕ}
    (ht : 1 ≤ t) (hB : ∀ v : V, (G.metricBall v (t - 1)).ncard ≤ B) :
    Fintype.card V ≤ B * G.broadcastDomNumber t 1 := by
  classical
  rw [G.broadcastDomNumber_one_right ht]
  have hsum : ∑ _v : V, (1 : ℕ) = Fintype.card V := by simp
  rw [← hsum]
  refine G.sum_weight_le_mul_distDomNum (t - 1) (fun _ ↦ 1) B fun u ↦ ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hcoe : ((Finset.univ.filter fun v : V ↦ G.edist u v ≤ ((t - 1 : ℕ) : ℕ∞)) : Set V) =
      G.metricBall u (t - 1) := by
    ext v
    simp [mem_metricBall_iff]
  rw [← Set.ncard_coe_finset, hcoe]
  exact hB u

/-- Rational ceiling form of the ball-volume lower bound for `(t, 1)`-broadcast domination. -/
theorem ceil_div_le_broadcastDomNumber_one_right [Fintype V] (G : SimpleGraph V) {t B : ℕ}
    (ht : 1 ≤ t) (hBpos : 1 ≤ B) (hB : ∀ v : V, (G.metricBall v (t - 1)).ncard ≤ B) :
    ⌈(Fintype.card V : ℚ) / (B : ℚ)⌉₊ ≤ G.broadcastDomNumber t 1 := by
  have hB0 : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hBpos
  refine Nat.ceil_le.mpr ?_
  rw [div_le_iff₀ hB0]
  have hle := G.card_le_mul_broadcastDomNumber_one_right ht hB
  rw [mul_comm]
  exact_mod_cast hle

/-- Classical maximum-degree lower bound $\lceil |V| / (d + 1) \rceil \le \gamma(G)$ whenever
every vertex has degree at most `d`. -/
theorem ceil_div_le_dominationNumber_of_degree_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : ∀ v : V, G.degree v ≤ d) :
    ⌈(Fintype.card V : ℚ) / ((d + 1 : ℕ) : ℚ)⌉₊ ≤ G.dominationNumber := by
  classical
  rw [← G.broadcastDomNumber_two_one]
  refine G.ceil_div_le_broadcastDomNumber_one_right (by decide : 1 ≤ 2) (Nat.succ_pos d) fun v ↦ ?_
  have hball : G.metricBall v 1 = insert v (G.neighborSet v) := by
    ext w
    simp only [mem_metricBall_iff, Nat.cast_one, edist_le_one_iff_adj_or_eq, Set.mem_insert_iff,
      mem_neighborSet]
    tauto
  rw [hball, ← G.coe_neighborFinset v, ← Finset.coe_insert, Set.ncard_coe_finset]
  calc (insert v (G.neighborFinset v)).card
      ≤ (G.neighborFinset v).card + 1 := Finset.card_insert_le v _
    _ = G.degree v + 1 := by rw [G.card_neighborFinset_eq_degree]
    _ ≤ d + 1 := Nat.add_le_add_right (hd v) 1

end LowerBounds

/-! ### 6. Concrete Benchmark Witnesses -/

section Witnesses

private lemma edist_cycleGraph_four_zero_two : (cycleGraph 4).edist 0 2 = 2 := by
  refine le_antisymm ?_ ?_
  · exact (Walk.cons (by decide : (cycleGraph 4).Adj 0 1)
      (Walk.cons (by decide : (cycleGraph 4).Adj 1 2) Walk.nil)).edist_le
  · by_contra hlt
    rw [not_le] at hlt
    have hle1 : (cycleGraph 4).edist 0 2 ≤ 1 := by
      cases h : (cycleGraph 4).edist 0 2 with
      | top => rw [h] at hlt; exact absurd hlt (not_lt_of_ge le_top)
      | coe d =>
        rw [h] at hlt
        have hd : d < 2 := by exact_mod_cast hlt
        exact_mod_cast Nat.le_of_lt_succ hd
    rcases edist_le_one_iff_adj_or_eq.mp hle1 with hadj | heq
    · exact absurd hadj (by decide)
    · exact absurd heq (by decide)

private lemma edist_pathGraph_three_zero_two : (pathGraph 3).edist 0 2 = 2 := by
  refine le_antisymm ?_ ?_
  · exact (Walk.cons (by decide : (pathGraph 3).Adj 0 1)
      (Walk.cons (by decide : (pathGraph 3).Adj 1 2) Walk.nil)).edist_le
  · by_contra hlt
    rw [not_le] at hlt
    have hle1 : (pathGraph 3).edist 0 2 ≤ 1 := by
      cases h : (pathGraph 3).edist 0 2 with
      | top => rw [h] at hlt; exact absurd hlt (not_lt_of_ge le_top)
      | coe d =>
        rw [h] at hlt
        have hd : d < 2 := by exact_mod_cast hlt
        exact_mod_cast Nat.le_of_lt_succ hd
    rcases edist_le_one_iff_adj_or_eq.mp hle1 with hadj | heq
    · exact absurd hadj (by decide)
    · exact absurd heq (by decide)

/-- Benchmark on `C₄`: `{0, 2}` is `(2, 1)`-broadcast dominating in `cycleGraph 4`, and
`γ_{2, 1}(C₄) = 2`. -/
theorem broadcastDomNumber_cycleGraph_four_two_one :
    (cycleGraph 4).broadcastDomNumber 2 1 = 2 := by
  refine le_antisymm ?_ ?_
  · refine (cycleGraph 4).broadcastDomNumber_le_of_isBroadcastDominating
      (S := ({0, 2} : Finset (Fin 4))) ?_
    rw [isBroadcastDominating_two_one_iff]
    intro u hu
    fin_cases u
    · exact absurd (by simp) hu
    · exact ⟨0, by simp, by decide⟩
    · exact absurd (by simp) hu
    · exact ⟨0, by simp, by decide⟩
  · have hceil := (cycleGraph 4).ceil_div_le_dominationNumber_of_degree_le (d := 2) fun v ↦ by
      fin_cases v <;> decide
    rw [broadcastDomNumber_two_one]
    have h2 : (2 : ℕ) ≤ ⌈(Fintype.card (Fin 4) : ℚ) / ((2 + 1 : ℕ) : ℚ)⌉₊ := by
      rw [Fintype.card_fin]
      exact Nat.lt_ceil.mpr (by norm_num : (1 : ℚ) < (4 : ℚ) / ((2 + 1 : ℕ) : ℚ))
    exact h2.trans hceil

/-- Benchmark on `C₄`: `{0, 2}` is `(2, 2)`-broadcast dominating in `cycleGraph 4`, and
`γ_{2, 2}(C₄) = 2` (whereas no singleton is `(2, 2)`-broadcast dominating). -/
theorem broadcastDomNumber_cycleGraph_four_two_two :
    (cycleGraph 4).broadcastDomNumber 2 2 = 2 := by
  refine le_antisymm ?_ ?_
  · refine (cycleGraph 4).broadcastDomNumber_le_of_isBroadcastDominating
      (S := ({0, 2} : Finset (Fin 4))) ?_
    intro u
    rw [broadcastReception_coe_finset_eq_sum, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2)]
    fin_cases u
    · change 2 ≤ (cycleGraph 4).broadcastSignal 2 0 0 + (cycleGraph 4).broadcastSignal 2 0 2
      rw [broadcastSignal_self]
      omega
    · change 2 ≤ (cycleGraph 4).broadcastSignal 2 1 0 + (cycleGraph 4).broadcastSignal 2 1 2
      have h10 : (cycleGraph 4).edist 1 0 = 1 := edist_eq_one_iff_adj.mpr (by decide)
      have h12 : (cycleGraph 4).edist 1 2 = 1 := edist_eq_one_iff_adj.mpr (by decide)
      rw [broadcastSignal_of_edist_eq h10, broadcastSignal_of_edist_eq h12]
      decide
    · change 2 ≤ (cycleGraph 4).broadcastSignal 2 2 0 + (cycleGraph 4).broadcastSignal 2 2 2
      rw [broadcastSignal_self]
      omega
    · change 2 ≤ (cycleGraph 4).broadcastSignal 2 3 0 + (cycleGraph 4).broadcastSignal 2 3 2
      have h30 : (cycleGraph 4).edist 3 0 = 1 := edist_eq_one_iff_adj.mpr (by decide)
      have h32 : (cycleGraph 4).edist 3 2 = 1 := edist_eq_one_iff_adj.mpr (by decide)
      rw [broadcastSignal_of_edist_eq h30, broadcastSignal_of_edist_eq h32]
      decide
  · calc (2 : ℕ) = (cycleGraph 4).broadcastDomNumber 2 1 :=
        broadcastDomNumber_cycleGraph_four_two_one.symm
      _ ≤ (cycleGraph 4).broadcastDomNumber 2 2 :=
        (cycleGraph 4).broadcastDomNumber_anti_params le_rfl le_rfl (by decide)

/-- Negative witness on `C₄`: `{0}` is not `(2, 1)`-broadcast dominating in `cycleGraph 4`
because vertex `2` lies at distance `2` and receives signal `0`. -/
theorem not_isBroadcastDominating_cycleGraph_four_zero :
    ¬ (cycleGraph 4).IsBroadcastDominating 2 1 ({0} : Set (Fin 4)) := by
  intro hdom
  have h2 := hdom 2
  have heq : (cycleGraph 4).broadcastReception 2 (({0} : Finset (Fin 4)) : Set (Fin 4)) 2 = 0 := by
    rw [broadcastReception_coe_finset_eq_sum, Finset.sum_singleton, broadcastSignal_comm,
      broadcastSignal_of_edist_eq edist_cycleGraph_four_zero_two]
  simp only [Finset.coe_singleton] at heq
  omega

/-- Benchmark on `P₃`: `{1}` is `(2, 1)`-broadcast dominating in `pathGraph 3`, so
`γ_{2, 1}(P₃) = 1`. -/
theorem broadcastDomNumber_pathGraph_three_two_one :
    (pathGraph 3).broadcastDomNumber 2 1 = 1 := by
  refine le_antisymm ?_
    ((pathGraph 3).one_le_broadcastDomNumber_of_nonempty le_rfl (by decide))
  refine (pathGraph 3).broadcastDomNumber_le_of_isBroadcastDominating
    (S := ({1} : Finset (Fin 3))) ?_
  rw [isBroadcastDominating_two_one_iff]
  intro u hu
  fin_cases u
  · exact ⟨1, by simp, by decide⟩
  · exact absurd (by simp) hu
  · exact ⟨1, by simp, by decide⟩

/-- Benchmark on `P₃`: `{0, 2}` is `(2, 2)`-broadcast dominating in `pathGraph 3`, and every
`(2, 2)`-broadcast dominating set must contain both leaves `0` and `2`, so `γ_{2, 2}(P₃) = 2`. -/
theorem broadcastDomNumber_pathGraph_three_two_two :
    (pathGraph 3).broadcastDomNumber 2 2 = 2 := by
  refine le_antisymm ?_ ?_
  · refine (pathGraph 3).broadcastDomNumber_le_of_isBroadcastDominating
      (S := ({0, 2} : Finset (Fin 3))) ?_
    intro u
    rw [broadcastReception_coe_finset_eq_sum, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    fin_cases u
    · change 2 ≤ (pathGraph 3).broadcastSignal 2 0 0 + (pathGraph 3).broadcastSignal 2 0 2
      rw [broadcastSignal_self]
      omega
    · change 2 ≤ (pathGraph 3).broadcastSignal 2 1 0 + (pathGraph 3).broadcastSignal 2 1 2
      have h10 : (pathGraph 3).edist 1 0 = 1 := edist_eq_one_iff_adj.mpr (by decide)
      have h12 : (pathGraph 3).edist 1 2 = 1 := edist_eq_one_iff_adj.mpr (by decide)
      rw [broadcastSignal_of_edist_eq h10, broadcastSignal_of_edist_eq h12]
      decide
    · change 2 ≤ (pathGraph 3).broadcastSignal 2 2 0 + (pathGraph 3).broadcastSignal 2 2 2
      rw [broadcastSignal_self]
      omega
  · obtain ⟨S, hS, hcard⟩ :=
      (pathGraph 3).exists_isBroadcastDominating_card_eq_broadcastDomNumber (t := 2) (r := 2) le_rfl
    have h0S : (0 : Fin 3) ∈ S := by
      by_contra h0
      have hrec := hS 0
      rw [broadcastReception_coe_finset_eq_sum] at hrec
      have hle : ∑ v ∈ S, (pathGraph 3).broadcastSignal 2 0 v ≤ 1 := by
        have hsub : S ⊆ ({1, 2} : Finset (Fin 3)) := fun x hx ↦ by
          fin_cases x
          · exact absurd hx h0
          · simp
          · simp
        calc ∑ v ∈ S, (pathGraph 3).broadcastSignal 2 0 v
            ≤ ∑ v ∈ ({1, 2} : Finset (Fin 3)), (pathGraph 3).broadcastSignal 2 0 v :=
              Finset.sum_le_sum_of_subset hsub
          _ = (pathGraph 3).broadcastSignal 2 0 1 + (pathGraph 3).broadcastSignal 2 0 2 :=
              Finset.sum_pair (by decide)
          _ = 1 := by
              have h01 : (pathGraph 3).edist 0 1 = 1 := edist_eq_one_iff_adj.mpr (by decide)
              rw [broadcastSignal_of_edist_eq h01,
                broadcastSignal_of_edist_eq edist_pathGraph_three_zero_two]
              decide
      omega
    have h2S : (2 : Fin 3) ∈ S := by
      by_contra h2
      have hrec := hS 2
      rw [broadcastReception_coe_finset_eq_sum] at hrec
      have hle : ∑ v ∈ S, (pathGraph 3).broadcastSignal 2 2 v ≤ 1 := by
        have hsub : S ⊆ ({0, 1} : Finset (Fin 3)) := fun x hx ↦ by
          fin_cases x
          · simp
          · simp
          · exact absurd hx h2
        calc ∑ v ∈ S, (pathGraph 3).broadcastSignal 2 2 v
            ≤ ∑ v ∈ ({0, 1} : Finset (Fin 3)), (pathGraph 3).broadcastSignal 2 2 v :=
              Finset.sum_le_sum_of_subset hsub
          _ = (pathGraph 3).broadcastSignal 2 2 0 + (pathGraph 3).broadcastSignal 2 2 1 :=
              Finset.sum_pair (by decide)
          _ = 1 := by
              have h21 : (pathGraph 3).edist 2 1 = 1 := edist_eq_one_iff_adj.mpr (by decide)
              rw [broadcastSignal_comm, broadcastSignal_of_edist_eq edist_pathGraph_three_zero_two,
                broadcastSignal_of_edist_eq h21]
              decide
      omega
    rw [← hcard]
    have hsub : ({0, 2} : Finset (Fin 3)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc (2 : ℕ) = ({0, 2} : Finset (Fin 3)).card := by decide
      _ ≤ S.card := Finset.card_le_card hsub

end Witnesses

end SimpleGraph
