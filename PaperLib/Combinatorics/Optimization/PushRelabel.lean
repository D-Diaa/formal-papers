/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Network.BipartiteCoupling
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Network.ShortestAugmentation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Goldberg--Tarjan Push--Relabel Maximum Flows in $O(|V|^3)$ Time

Constructive implementation, correctness, and complexity analysis of the Goldberg--Tarjan
**Relabel-to-Front** push--relabel maximum flow algorithm on `Fin N` (`2 ≤ N`), its optimality
bridge to `TauCeti.Flow`, and an $O((\max(n, m) + 1)^3)$-operation bipartite supply--demand
coupling solver (`checkCoup`).

## Main declarations

* `prResCap`, `prExcess`, `prPushFlow`, `PRState`, `IsPRInvariant`, `prResReachable`:
  residual capacity, excess, push update, state record, invariants, and reachability.
* `prInit`, `prRelabelHeight`, `prStep`, `prInit_isPRInvariant`, `prStep_isPRInvariant`:
  initialization, step transition, and invariant preservation.
* `PRStepKind`, `prRun`, `prCountKind`, `prSolve`, `prSolve_terminated`, `prSolve_ops_le`:
  transition counts, `< 2 * N` height bound, `10 * N ^ 3` termination, and `ops ≤ 10 * N ^ 3 + N`.
* `prToTauCetiFlow`, `prSolveFlow`, `prToTauCetiFlow_isMaximum`, `prSolveFlow_isMaximum`,
  `coupCap`, `checkCoupState`, `checkCoupMatrix`, `checkCoup`, `checkCoupState_ops_le`,
  `exists_isEdgeSupportedCoupling_iff_checkCoup`, `fin4Witness_solve_eq`,
  `exists_fin2_feasible_checkCoup`, `exists_fin2_infeasible_checkCoup`:
  `TauCeti.Flow` optimality, bipartite coupling solver, and concrete witnesses.
-/

@[expose] public section

namespace Combinatorics.Network

open Finset

/-! ### 1. Residual capacities, excesses, push updates, and Relabel-to-Front state -/

section CoreDefs

variable {N : ℕ}

/-- Aggregate residual capacity `(cap u v - f u v) + f v u` from `u` to `v`. -/
def prResCap (cap f : Fin N → Fin N → ℝ) (u v : Fin N) : ℝ := (cap u v - f u v) + f v u

/-- Definitional unfolding of `prResCap`. -/
theorem prResCap_def (cap f : Fin N → Fin N → ℝ) (u v : Fin N) :
    prResCap cap f u v = (cap u v - f u v) + f v u := rfl

/-- Self-loop aggregate residual capacity equals `cap u u`. -/
@[simp, grind =] theorem prResCap_self (cap f : Fin N → Fin N → ℝ) (u : Fin N) :
    prResCap cap f u u = cap u u := by simp [prResCap_def]

/-- Aggregate residual capacity is nonnegative whenever `0 ≤ f ≤ cap`. -/
theorem prResCap_nonneg {cap f : Fin N → Fin N → ℝ} (h0 : ∀ x y, 0 ≤ f x y)
    (h1 : ∀ x y, f x y ≤ cap x y) (u v : Fin N) : 0 ≤ prResCap cap f u v := by
  rw [prResCap_def]; linarith [h0 v u, h1 u v]

/-- Net flow excess `∑ u, f u v - ∑ u, f v u` at vertex `v`. -/
def prExcess (f : Fin N → Fin N → ℝ) (v : Fin N) : ℝ := ∑ u : Fin N, f u v - ∑ u : Fin N, f v u

/-- Definitional unfolding of `prExcess`. -/
theorem prExcess_def (f : Fin N → Fin N → ℝ) (v : Fin N) :
    prExcess f v = ∑ u : Fin N, f u v - ∑ u : Fin N, f v u := rfl

/-- Total excess of any flow matrix over all vertices vanishes. -/
theorem sum_prExcess (f : Fin N → Fin N → ℝ) : ∑ v : Fin N, prExcess f v = 0 := by
  simp only [prExcess_def, sum_sub_distrib]; rw [sum_comm]; exact sub_self _

/-- Sum of excesses over `A` equals incoming flow from `Aᶜ` minus outgoing flow to `Aᶜ`. -/
theorem sum_prExcess_subset (f : Fin N → Fin N → ℝ) (A : Finset (Fin N)) :
    ∑ x ∈ A, prExcess f x = (∑ x ∈ A, ∑ y ∈ Aᶜ, f y x) - ∑ x ∈ A, ∑ y ∈ Aᶜ, f x y := by
  have hin : ∀ x : Fin N, ∑ y : Fin N, f y x = ∑ y ∈ A, f y x + ∑ y ∈ Aᶜ, f y x :=
    fun x ↦ (Finset.sum_add_sum_compl A fun y ↦ f y x).symm
  have hout : ∀ x : Fin N, ∑ y : Fin N, f x y = ∑ y ∈ A, f x y + ∑ y ∈ Aᶜ, f x y :=
    fun x ↦ (Finset.sum_add_sum_compl A fun y ↦ f x y).symm
  simp only [prExcess_def, hin, hout, sum_sub_distrib, sum_add_distrib]
  rw [Finset.sum_comm (s := A) (t := A)]; ring

/-- Total push mass `min (prExcess f u) (prResCap cap f u v)` for pushing from `u` to `v`. -/
noncomputable def prPushAmt (cap f : Fin N → Fin N → ℝ) (u v : Fin N) : ℝ :=
  min (prExcess f u) (prResCap cap f u v)
/-- Forward-arc increment `min δ (cap u v - f u v)` of a push from `u` to `v`. -/
noncomputable def prPushFwd (cap f : Fin N → Fin N → ℝ) (u v : Fin N) : ℝ :=
  min (prPushAmt cap f u v) (cap u v - f u v)
/-- Reverse-arc decrement `δ - δ₁` of a push from `u` to `v`. -/
noncomputable def prPushRev (cap f : Fin N → Fin N → ℝ) (u v : Fin N) : ℝ :=
  prPushAmt cap f u v - prPushFwd cap f u v

/-- Updated flow matrix after pushing `prPushAmt cap f u v` along `(u, v)`. -/
noncomputable def prPushFlow (cap f : Fin N → Fin N → ℝ) (u v : Fin N) : Fin N → Fin N → ℝ :=
  let δ₁ := prPushFwd cap f u v; let δ₂ := prPushRev cap f u v
  fun x y ↦ if x = u ∧ y = v then f u v + δ₁ else if x = v ∧ y = u then f v u - δ₂ else f x y

private lemma prPushAmt_pos {cap f : Fin N → Fin N → ℝ} {u v : Fin N}
    (he : 0 < prExcess f u) (hr : 0 < prResCap cap f u v) : 0 < prPushAmt cap f u v := lt_min he hr
private lemma prPushRev_le_flow {cap f : Fin N → Fin N → ℝ} {u v : Fin N}
    (hfvu : 0 ≤ f v u) : prPushRev cap f u v ≤ f v u := by
  rw [prPushRev, prPushFwd]
  have hle : prPushAmt cap f u v ≤ (cap u v - f u v) + f v u :=
    (min_le_right _ _).trans_eq (prResCap_def cap f u v)
  rcases le_total (prPushAmt cap f u v) (cap u v - f u v) with h | h <;>
    [rw [min_eq_left h, sub_self]; rw [min_eq_right h]] <;> linarith
private lemma prPushFlow_nonneg {cap f : Fin N → Fin N → ℝ} {u v : Fin N}
    (h0 : ∀ x y, 0 ≤ f x y) (h1 : ∀ x y, f x y ≤ cap x y)
    (he : 0 < prExcess f u) (hr : 0 < prResCap cap f u v) (x y : Fin N) :
    0 ≤ prPushFlow cap f u v x y := by
  have hd1 : 0 ≤ prPushFwd cap f u v := le_min (lt_min he hr).le (sub_nonneg.mpr (h1 u v))
  have hd2 : prPushRev cap f u v ≤ f v u := prPushRev_le_flow (h0 v u)
  dsimp only [prPushFlow]; split_ifs <;> linarith [h0 u v, h0 x y]
private lemma prPushFlow_le_cap {cap f : Fin N → Fin N → ℝ} {u v : Fin N}
    (h1 : ∀ x y, f x y ≤ cap x y) (x y : Fin N) : prPushFlow cap f u v x y ≤ cap x y := by
  have hd1 : prPushFwd cap f u v ≤ cap u v - f u v := min_le_right _ _
  have hd2 : 0 ≤ prPushRev cap f u v := sub_nonneg.mpr (min_le_left _ _)
  have := h1 v u; have := h1 x y; dsimp only [prPushFlow]
  split_ifs with hxy hyx <;>
    first | (rcases hxy with ⟨rfl, rfl⟩; linarith) | (rcases hyx with ⟨rfl, rfl⟩; linarith) |
      assumption
private lemma prPushFlow_eq_add_sub (cap f : Fin N → Fin N → ℝ) {u v : Fin N} (huv : u ≠ v)
    (x y : Fin N) : prPushFlow cap f u v x y = f x y +
      (if x = u ∧ y = v then prPushFwd cap f u v else 0) -
      (if x = v ∧ y = u then prPushRev cap f u v else 0) := by
  dsimp only [prPushFlow]; split_ifs <;> simp_all
private lemma prExcess_prPushFlow (cap f : Fin N → Fin N → ℝ) {u v : Fin N} (huv : u ≠ v)
    (w : Fin N) : prExcess (prPushFlow cap f u v) w =
      if w = u then prExcess f u - prPushAmt cap f u v
      else if w = v then prExcess f v + prPushAmt cap f u v else prExcess f w := by
  have hsum : prPushFwd cap f u v + prPushRev cap f u v = prPushAmt cap f u v := by simp [prPushRev]
  simp only [prExcess_def, prPushFlow_eq_add_sub cap f huv, sum_sub_distrib, sum_add_distrib]
  by_cases hwu : w = u
  · subst hwu; simp [huv, ← hsum]; ring
  · by_cases hwv : w = v
    · subst hwv; simp [huv.symm, ← hsum]; ring
    · simp [hwu, hwv]
private lemma prResCap_prPushFlow_self (cap f : Fin N → Fin N → ℝ) {u v : Fin N} (huv : u ≠ v) :
    prResCap cap (prPushFlow cap f u v) u v = prResCap cap f u v - prPushAmt cap f u v := by
  have hsum : prPushFwd cap f u v + prPushRev cap f u v = prPushAmt cap f u v := by simp [prPushRev]
  simp only [prResCap_def, prPushFlow, huv, huv.symm, and_self, ↓reduceIte]; linarith
private lemma prResCap_prPushFlow_of_ne (cap f : Fin N → Fin N → ℝ) {u v x y : Fin N}
    (h1 : ¬ (x = u ∧ y = v)) (h2 : ¬ (x = v ∧ y = u)) :
    prResCap cap (prPushFlow cap f u v) x y = prResCap cap f x y := by
  have h1' : ¬ (y = u ∧ x = v) := fun h ↦ h2 ⟨h.2, h.1⟩
  have h2' : ¬ (y = v ∧ x = u) := fun h ↦ h1 ⟨h.2, h.1⟩
  simp only [prResCap_def, prPushFlow]
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1', ite_eq_right h2']

/-- Instantaneous state of the Relabel-to-Front push--relabel algorithm on `Fin N`. -/
@[ext] structure PRState (N : ℕ) : Type where
  /-- Current edge flow matrix. -/
  flow : Fin N → Fin N → ℝ
  /-- Distance-label (height) function on vertices. -/
  height : Fin N → ℕ
  /-- Current-arc scan cursor on each vertex. -/
  cur : Fin N → ℕ
  /-- Ordered discharge list of vertices in `V \ {s, t}`. -/
  activeList : List (Fin N)
  /-- Current cursor index in `activeList`. -/
  idx : ℕ
  /-- Relabel-to-Front transition-step counter (`N` init steps + `1` per active `prStep`). -/
  ops : ℕ

/-- Invariant predicate for a Relabel-to-Front state `st : PRState N`. -/
structure IsPRInvariant (cap : Fin N → Fin N → ℝ) (s t : Fin N) (st : PRState N) : Prop where
  /-- All edge flows are nonnegative. -/
  flow_nonneg : ∀ u v, 0 ≤ st.flow u v
  /-- All edge flows respect edge capacities. -/
  flow_le_cap : ∀ u v, st.flow u v ≤ cap u v
  /-- Every non-source vertex has nonnegative net excess. -/
  excess_nonneg : ∀ v, v ≠ s → 0 ≤ prExcess st.flow v
  /-- Source height stays fixed at `N`. -/
  height_source : st.height s = N
  /-- Sink height stays fixed at `0`. -/
  height_sink : st.height t = 0
  /-- Valid distance-label condition along positive residual arcs. -/
  height_resCap : ∀ u v, 0 < prResCap cap st.flow u v → st.height u ≤ st.height v + 1
  /-- Current-arc cursor is at most `N`. -/
  cur_le : ∀ u, st.cur u ≤ N
  /-- No arc strictly before `cur u` is admissible. -/
  cur_spec : ∀ u (v : Fin N), v.val < st.cur u → 0 < prResCap cap st.flow u v →
    st.height u ≤ st.height v
  /-- The active list has no duplicate vertices. -/
  activeList_nodup : st.activeList.Nodup
  /-- The active list consists precisely of `V \ {s, t}`. -/
  activeList_mem : ∀ v, v ∈ st.activeList ↔ v ≠ s ∧ v ≠ t
  /-- Active list is topologically ordered: no admissible arc points backward in `activeList`. -/
  activeList_topo : ∀ ⦃i j : ℕ⦄ (hi : i < st.activeList.length)
    (hj : j < st.activeList.length), i < j →
    0 < prResCap cap st.flow st.activeList[j] st.activeList[i] →
    st.height st.activeList[j] ≤ st.height st.activeList[i]
  /-- Cursor index is within `activeList.length`. -/
  idx_le : st.idx ≤ st.activeList.length
  /-- Every vertex strictly before `idx` in `activeList` has zero excess. -/
  excess_prefix_eq_zero : ∀ ⦃i : ℕ⦄ (hi : i < st.idx),
    prExcess st.flow (st.activeList[i]'(Nat.lt_of_lt_of_le hi idx_le)) = 0

/-- Definitional characterization of `IsPRInvariant`. -/
theorem isPRInvariant_def (cap : Fin N → Fin N → ℝ) (s t : Fin N) (st : PRState N) :
    IsPRInvariant cap s t st ↔
      (∀ u v, 0 ≤ st.flow u v) ∧ (∀ u v, st.flow u v ≤ cap u v) ∧
      (∀ v, v ≠ s → 0 ≤ prExcess st.flow v) ∧ st.height s = N ∧ st.height t = 0 ∧
      (∀ u v, 0 < prResCap cap st.flow u v → st.height u ≤ st.height v + 1) ∧
      (∀ u, st.cur u ≤ N) ∧ (∀ u (v : Fin N), v.val < st.cur u → 0 < prResCap cap st.flow u v →
        st.height u ≤ st.height v) ∧ st.activeList.Nodup ∧
      (∀ v, v ∈ st.activeList ↔ v ≠ s ∧ v ≠ t) ∧
      (∀ ⦃i j : ℕ⦄ (hi : i < st.activeList.length) (hj : j < st.activeList.length),
        i < j → 0 < prResCap cap st.flow st.activeList[j] st.activeList[i] →
        st.height st.activeList[j] ≤ st.height st.activeList[i]) ∧ st.idx ≤ st.activeList.length ∧
      (∀ ⦃i : ℕ⦄, i < st.idx → ∀ (hi' : i < st.activeList.length),
        prExcess st.flow (st.activeList[i]'hi') = 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, fun {_} hi _ ↦ h.13 hi⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ ↦
     ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, fun {_} hi ↦ h13 hi (by omega)⟩⟩

/-- Every valid state has `activeList.length ≤ N`. -/
theorem IsPRInvariant.activeList_length_le {cap : Fin N → Fin N → ℝ} {s t : Fin N}
    {st : PRState N} (h : IsPRInvariant cap s t st) : st.activeList.length ≤ N := by
  simpa using h.activeList_nodup.length_le_card
end CoreDefs

/-! ### 2. Residual reachability to the source and height upper bound -/

section Reachability
variable {N : ℕ}

/-- Reachability from `u` to `w` along arcs of strictly positive aggregate residual capacity. -/
def prResReachable (cap f : Fin N → Fin N → ℝ) (u w : Fin N) : Prop :=
  Relation.ReflTransGen (fun x y ↦ 0 < prResCap cap f x y) u w

/-- Definitional unfolding of `prResReachable`. -/
theorem prResReachable_def (cap f : Fin N → Fin N → ℝ) (u w : Fin N) :
    prResReachable cap f u w ↔ Relation.ReflTransGen (fun x y ↦ 0 < prResCap cap f x y) u w :=
  Iff.rfl
private lemma exists_arrowWalk_step_of_ne {V : Type*} {Q : V → V → Type*}
    {x y : V} (p : TauCeti.ArrowWalk Q x y) (hxy : x ≠ y) :
    ∃ (w : V) (e : Q x w) (q : TauCeti.ArrowWalk Q w y),
      q.length + 1 ≤ p.length ∧ (∀ a ∈ q.arrows, a ∈ p.arrows) ∧ ⟨x, w, e⟩ ∈ p.arrows := by
  induction p with
  | nil => exact absurd rfl hxy
  | @cons z y' q e ih =>
    by_cases hxz : x = z
    · subst hxz; exact ⟨y', e, TauCeti.ArrowWalk.nil y',
        by simp [TauCeti.ArrowWalk.length], fun _ h ↦ by simp at h, by simp⟩
    · obtain ⟨w, e₀, q₀, hlen, hsub, hmem⟩ := ih hxz
      refine ⟨w, e₀, q₀.cons e, ?_, fun a ha ↦ ?_, ?_⟩
      · simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_cons] at hlen ⊢; omega
      · rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha ⊢
        exact ha.elim (fun h ↦ Or.inl (hsub a h)) Or.inr
      · rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append]; exact Or.inl hmem
private lemma height_le_of_arrowWalk {cap f : Fin N → Fin N → ℝ} {h : Fin N → ℕ}
    (hh : ∀ u v, 0 < prResCap cap f u v → h u ≤ h v + 1) {x y : Fin N}
    (p : TauCeti.ArrowWalk (fun _ _ : Fin N ↦ Unit) x y)
    (hp : ∀ a ∈ p.arrows, 0 < prResCap cap f a.1 a.2.1) : h x ≤ h y + p.length := by
  induction p with
  | nil => simp [TauCeti.ArrowWalk.length]
  | @cons z w q e ih =>
    simp only [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hp
    have hq := ih fun a ha ↦ hp a (Or.inl ha); have hzw := hh z w (hp ⟨z, w, e⟩ (Or.inr rfl))
    simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_cons] at hq ⊢; omega

/-- In any capacity-feasible preflow, every vertex with strictly positive excess can reach `s`
via positive-capacity residual arcs; if `u ≠ s`, there is a positive residual neighbor `w` of `u`
connected to `s` by a residual walk of length at most `N - 2`. -/
theorem exists_residual_path_to_source {cap f : Fin N → Fin N → ℝ} {s u : Fin N}
    (h0 : ∀ x y, 0 ≤ f x y) (h1 : ∀ x y, f x y ≤ cap x y)
    (hex : ∀ v, v ≠ s → 0 ≤ prExcess f v) (hu : 0 < prExcess f u) : prResReachable cap f u s ∧
      (u ≠ s → ∃ (w : Fin N) (q : TauCeti.ArrowWalk (fun _ _ : Fin N ↦ Unit) w s),
        0 < prResCap cap f u w ∧ q.length ≤ N - 2 ∧
          ∀ a ∈ q.arrows, 0 < prResCap cap f a.1 a.2.1) := by
  classical
  let A : Finset (Fin N) := Finset.univ.filter fun w ↦ prResReachable cap f u w
  have huA : u ∈ A := mem_filter.2 ⟨mem_univ _, by rw [prResReachable_def]⟩
  have hcut : ∀ x ∈ A, ∀ y ∈ Aᶜ, f y x = 0 := fun x hx y hy ↦ by
    simp only [A, mem_filter, mem_univ, true_and, mem_compl] at hx hy
    have hle : prResCap cap f x y ≤ 0 := not_lt.mp fun hp ↦ hy (Relation.ReflTransGen.tail hx hp)
    rw [prResCap_def] at hle; linarith [h0 y x, h1 x y]
  have hsum_le : ∑ x ∈ A, prExcess f x ≤ 0 := by
    rw [sum_prExcess_subset]
    have hz := Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ hcut x hx y hy
    have hn : 0 ≤ ∑ x ∈ A, ∑ y ∈ Aᶜ, f x y :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ h0 _ _
    linarith
  have hsA : s ∈ A := by
    by_contra hsnot
    have := Finset.single_le_sum (fun x hx ↦ hex x fun hxs ↦ hsnot (hxs ▸ hx)) huA; linarith
  have hreach : prResReachable cap f u s := by simpa [A] using hsA
  refine ⟨hreach, fun hus ↦ ?_⟩
  let Q : Fin N → Fin N → Type := fun _ _ ↦ Unit
  let c : TauCeti.Assignment Q ℝ := fun x y _ ↦ prResCap cap f x y
  have hpr : TauCeti.PositiveReachable c u s := (TauCeti.positiveReachable_iff_reflTransGen).2
    (@Relation.ReflTransGen.mono (Fin N) _ _ (fun x y h ↦ ⟨(), h⟩) _ _ hreach)
  obtain ⟨p, hp_path, hp_pos⟩ := TauCeti.positiveReachable_iff_exists_isPath.1 hpr
  obtain ⟨w, e, q, _, hq_sub, he_mem⟩ := exists_arrowWalk_step_of_ne p hus
  have hc : p.vertices.length ≤ N := by
    simpa using ((TauCeti.ArrowWalk.isPath_def p).1 hp_path).length_le_card
  have hv : p.vertices.length = p.length + 1 := @Quiver.Path.vertices_length (Fin N) ⟨Q⟩ _ _ p
  exact ⟨w, q, by simpa [c] using hp_pos ⟨u, w, e⟩ he_mem, by omega,
    fun a ha ↦ by simpa [c] using hp_pos a (hq_sub a ha)⟩
end Reachability

/-! ### 3. Initialization, relabeling, step transition, and invariant preservation -/

section InitAndStep
variable {N : ℕ}

/-- Initial Relabel-to-Front state: saturates arcs leaving `s`, `height s = N`, `ops = N`. -/
def prInit (cap : Fin N → Fin N → ℝ) (s t : Fin N) : PRState N where
  flow := fun u v ↦ if u = s ∧ v ≠ s then cap s v else 0
  height := fun v ↦ if v = s then N else 0
  cur := fun _ ↦ 0; activeList := (List.finRange N).filter fun v ↦ v ≠ s ∧ v ≠ t
  idx := 0; ops := N
@[simp, grind =] theorem prInit_flow (cap : Fin N → Fin N → ℝ) (s t u v : Fin N) :
    (prInit cap s t).flow u v = if u = s ∧ v ≠ s then cap s v else 0 := rfl
@[simp, grind =] theorem prInit_height (cap : Fin N → Fin N → ℝ) (s t v : Fin N) :
    (prInit cap s t).height v = if v = s then N else 0 := rfl
@[simp, grind =] theorem prInit_cur (cap : Fin N → Fin N → ℝ) (s t u : Fin N) :
    (prInit cap s t).cur u = 0 := rfl
@[simp, grind =] theorem prInit_activeList (cap : Fin N → Fin N → ℝ) (s t : Fin N) :
    (prInit cap s t).activeList = (List.finRange N).filter fun v ↦ v ≠ s ∧ v ≠ t := rfl
@[simp, grind =] theorem prInit_idx (cap : Fin N → Fin N → ℝ) (s t : Fin N) :
    (prInit cap s t).idx = 0 := rfl
@[simp, grind =] theorem prInit_ops (cap : Fin N → Fin N → ℝ) (s t : Fin N) :
    (prInit cap s t).ops = N := rfl

/-- The initial state `prInit cap s t` satisfies `IsPRInvariant` whenever `s ≠ t` and `cap ≥ 0`. -/
theorem prInit_isPRInvariant {cap : Fin N → Fin N → ℝ} {s t : Fin N}
    (hst : s ≠ t) (hcap : ∀ u v, 0 ≤ cap u v) : IsPRInvariant cap s t (prInit cap s t) := by
  refine ⟨fun u v ↦ by dsimp [prInit_flow]; split_ifs <;> [exact hcap s v; exact le_rfl],
    fun u v ↦ by dsimp [prInit_flow]; split_ifs with h <;> [rw [h.1]; exact hcap u v],
    fun v hvs ↦ by rw [prExcess_def]; simpa [prInit_flow, hvs] using hcap s v,
    by simp, by simp [hst.symm], ?_, fun _ ↦ by simp, fun _ _ h ↦ by simp at h,
    (List.nodup_finRange N).filter _, fun v ↦ by simp [List.mem_filter, List.mem_finRange], ?_,
    by simp, fun _ h ↦ by simp at h⟩
  · intro u v hpos; by_cases hus : u = s
    · by_cases hvs : v = s
      · rw [hus, hvs]; simp
      · exfalso; simp [prResCap_def, prInit_flow, hus, hvs] at hpos
    · simp [hus]
  · intro i j _ hj _ _
    have hjs : (prInit cap s t).activeList[j] ≠ s := by
      have hm := List.getElem_mem hj
      simp only [prInit_activeList, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hm; exact hm.1
    dsimp only [prInit_height]; rw [ite_eq_right hjs]; exact Nat.zero_le _

/-- On `2 ≤ N`, every vertex in `prInit cap s t` has height strictly below `2 * N`. -/
theorem prInit_height_lt (hN : 2 ≤ N) (cap : Fin N → Fin N → ℝ) (s t v : Fin N) :
    (prInit cap s t).height v < 2 * N := by dsimp only [prInit_height]; split_ifs <;> omega

/-- Relabeled height for `u`: minimum of `height v + 1` over positive residual neighbors. -/
noncomputable def prRelabelHeight (cap f : Fin N → Fin N → ℝ) (h : Fin N → ℕ) (u : Fin N) : ℕ :=
  let _ : DecidableRel (fun x y : ℝ ↦ x < y) := fun _ _ ↦ Classical.propDecidable _
  let S := Finset.univ.filter fun v : Fin N ↦ 0 < prResCap cap f u v
  if hS : S.Nonempty then S.inf' hS fun v ↦ h v + 1 else h u + 1
private lemma prRelabelHeight_le {cap f : Fin N → Fin N → ℝ} {h : Fin N → ℕ} {u v : Fin N}
    (hv : 0 < prResCap cap f u v) : prRelabelHeight cap f h u ≤ h v + 1 := by
  classical
  have hmem : v ∈ Finset.univ.filter fun w : Fin N ↦ 0 < prResCap cap f u w := by simpa
  dsimp only [prRelabelHeight]; split_ifs with hS'
  · exact Finset.inf'_le (fun w ↦ h w + 1) hmem
  · exact (hS' ⟨v, hmem⟩).elim
private lemma le_prRelabelHeight {cap f : Fin N → Fin N → ℝ} {h : Fin N → ℕ} {u : Fin N}
    (hall : ∀ v : Fin N, 0 < prResCap cap f u v → h u ≤ h v) :
    h u + 1 ≤ prRelabelHeight cap f h u := by
  classical
  dsimp only [prRelabelHeight]; split_ifs with hS
  · exact Finset.le_inf' hS _ fun w hw ↦
      Nat.succ_le_succ (hall w (by simp only [mem_filter, mem_univ, true_and] at hw; exact hw))
  · exact le_rfl

/-- Single transition step of the Relabel-to-Front algorithm. -/
noncomputable def prStep (cap : Fin N → Fin N → ℝ) (s t : Fin N) (st : PRState N) : PRState N :=
  let _ : DecidablePred (fun x : ℝ ↦ x = 0) := fun _ ↦ Classical.propDecidable _
  let _ : DecidableRel (fun x y : ℝ ↦ x < y) := fun _ _ ↦ Classical.propDecidable _
  if hidx : st.idx < st.activeList.length then
    let u := st.activeList[st.idx]
    if prExcess st.flow u = 0 ∨ u = s ∨ u = t then { st with idx := st.idx + 1, ops := st.ops + 1 }
    else if hcur : st.cur u < N then
      let v : Fin N := ⟨st.cur u, hcur⟩
      if 0 < prResCap cap st.flow u v ∧ st.height u = st.height v + 1 then
        { st with flow := prPushFlow cap st.flow u v, ops := st.ops + 1 }
      else { st with cur := fun x ↦ if x = u then st.cur u + 1 else st.cur x, ops := st.ops + 1 }
    else { st with
      height := fun x ↦ if x = u then prRelabelHeight cap st.flow st.height u else st.height x
      cur := fun x ↦ if x = u then 0 else st.cur x
      activeList := u :: st.activeList.erase u, idx := 0, ops := st.ops + 1 }
  else st

/-- `prStep` is a no-op once `st.activeList.length ≤ st.idx`. -/
@[simp, grind =] theorem prStep_of_le (cap : Fin N → Fin N → ℝ) (s t : Fin N) {st : PRState N}
    (h : st.activeList.length ≤ st.idx) : prStep cap s t st = st := by
  dsimp only [prStep]; rw [dite_eq_right_iff]; intro hlt; omega

/-- `prStep` is a no-op at termination `st.idx = st.activeList.length`. -/
theorem prStep_of_eq (cap : Fin N → Fin N → ℝ) (s t : Fin N) {st : PRState N}
    (h : st.idx = st.activeList.length) : prStep cap s t st = st := prStep_of_le cap s t h.ge
private lemma activeList_erase_mem_iff {α : Type*} [DecidableEq α] {L : List α}
    (u v : α) (hu : u ∈ L) : v ∈ u :: L.erase u ↔ v ∈ L := by
  rw [List.mem_cons]; exact ⟨fun hv ↦ hv.elim (fun h ↦ h ▸ hu) List.mem_of_mem_erase,
    fun hv ↦ if hvu : v = u then Or.inl hvu else Or.inr ((List.mem_erase_of_ne hvu).mpr hv)⟩
private lemma nodup_notMem_erase {α : Type*} [DecidableEq α] {L : List α}
    (hnodup : L.Nodup) (u : α) : u ∉ L.erase u := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    by_cases hau : a = u
    · subst hau; simp [hnodup.notMem]
    · simp only [List.erase_cons_tail (by simpa using hau : ¬ (a == u) = true), List.mem_cons]
      rintro (rfl | hu) <;> [exact hau rfl; exact ih hnodup.of_cons hu]
private lemma list_erase_lt_indices {α : Type*} [DecidableEq α] {L : List α}
    (hnodup : L.Nodup) {u : α} {i j : ℕ} (hi : i < (L.erase u).length)
    (hj : j < (L.erase u).length) (hij : i < j) : ∃ (i' j' : ℕ) (hi' : i' < L.length)
      (hj' : j' < L.length), i' < j' ∧ L[i'] = (L.erase u)[i] ∧ L[j'] = (L.erase u)[j] := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons a rest ih =>
    by_cases hau : a = u
    · subst hau; simp only [List.erase_cons_head] at hi hj ⊢
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, Nat.succ_lt_succ hij, rfl, rfl⟩
    · simp only [List.erase_cons_tail (by simpa using hau : ¬ (a == u) = true)] at hi hj ⊢
      rcases i with _ | i <;> rcases j with _ | j
      · omega
      · have hj' : j < (rest.erase u).length := by simpa using hj
        obtain ⟨k, hk, hkeq⟩ :=
          List.mem_iff_getElem.1 (List.mem_of_mem_erase (List.getElem_mem hj'))
        exact ⟨0, k + 1, by simp, Nat.succ_lt_succ hk, Nat.zero_lt_succ _, rfl, hkeq⟩
      · omega
      · obtain ⟨i', j', hi', hj', hij', h1, h2⟩ := ih hnodup.of_cons
          (by simpa using hi) (by simpa using hj) (Nat.succ_lt_succ_iff.mp hij)
        exact ⟨i' + 1, j' + 1, Nat.succ_lt_succ hi', Nat.succ_lt_succ hj',
          Nat.succ_lt_succ hij', h1, h2⟩

private lemma prResCap_push_cases {cap f : Fin N → Fin N → ℝ} {u v x y : Fin N}
    (h : 0 < prResCap cap (prPushFlow cap f u v) x y) :
    (x = v ∧ y = u) ∨ (x = u ∧ y = v) ∨ 0 < prResCap cap f x y := by
  by_cases h1 : x = v ∧ y = u
  · exact Or.inl h1
  · by_cases h2 : x = u ∧ y = v
    · exact Or.inr (Or.inl h2)
    · rw [prResCap_prPushFlow_of_ne cap f h2 h1] at h; exact Or.inr (Or.inr h)
private lemma prStep_push_isPRInvariant {cap : Fin N → Fin N → ℝ} {s t : Fin N}
    {st : PRState N} (h : IsPRInvariant cap s t st) (hidx : st.idx < st.activeList.length)
    (hcur : st.cur (st.activeList[st.idx]) < N)
    (hex_pos : 0 < prExcess st.flow (st.activeList[st.idx]))
    (hadm : 0 < prResCap cap st.flow (st.activeList[st.idx])
        ⟨st.cur (st.activeList[st.idx]), hcur⟩ ∧
      st.height (st.activeList[st.idx]) = st.height ⟨st.cur (st.activeList[st.idx]), hcur⟩ + 1) :
    IsPRInvariant cap s t { st with
      flow := prPushFlow cap st.flow (st.activeList[st.idx])
        ⟨st.cur (st.activeList[st.idx]), hcur⟩
      ops := st.ops + 1 } := by
  let u := st.activeList[st.idx]; let v : Fin N := ⟨st.cur u, hcur⟩
  have hadm1 := hadm.1; have hadm2 : st.height u = st.height v + 1 := hadm.2
  have huv : u ≠ v := fun he ↦ by rw [he] at hadm2; omega
  refine ⟨prPushFlow_nonneg h.flow_nonneg h.flow_le_cap hex_pos hadm1,
    prPushFlow_le_cap h.flow_le_cap, ?_, h.height_source, h.height_sink, ?_,
    h.cur_le, ?_, h.activeList_nodup, h.activeList_mem, ?_, h.idx_le, ?_⟩
  · intro w hws; dsimp only; rw [prExcess_prPushFlow cap st.flow huv]; split_ifs with hwu hwv
    · subst hwu; have hle : prPushAmt cap st.flow u v ≤ prExcess st.flow u := min_le_left _ _
      linarith
    · subst hwv; linarith [prPushAmt_pos hex_pos hadm1, h.excess_nonneg v hws]
    · exact h.excess_nonneg w hws
  · intro x y hres; dsimp only at hres ⊢
    rcases prResCap_push_cases hres with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h' <;>
      first | omega | exact h.height_resCap x y h'
  · intro x y hycur hres; dsimp only at hycur hres ⊢
    rcases prResCap_push_cases hres with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h'
    · omega
    · exact h.cur_spec u v hycur hadm1
    · exact h.cur_spec x y hycur h'
  · intro i j hi hj hij hres; dsimp only at hi hj hres ⊢
    rcases prResCap_push_cases hres with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h'
    · rw [h1, h2]; omega
    · exact h.activeList_topo hi hj hij (by rw [h1, h2]; exact hadm1)
    · exact h.activeList_topo hi hj hij h'
  · intro i hi; dsimp only at hi ⊢; have hi_len := Nat.lt_of_lt_of_le hi h.idx_le
    rw [prExcess_prPushFlow cap st.flow huv]
    have hiu : st.activeList[i] ≠ u := fun heq ↦ Nat.ne_of_lt hi (congrArg Fin.val
      (h.activeList_nodup.get_inj_iff.mp heq : (⟨i, hi_len⟩ : Fin st.activeList.length) =
        ⟨st.idx, hidx⟩))
    have hiv : st.activeList[i] ≠ v := fun heq ↦ by
      have := h.activeList_topo hi_len hidx hi (heq ▸ hadm1)
      have : st.height st.activeList[st.idx] = st.height st.activeList[i] + 1 := heq ▸ hadm2; omega
    rw [ite_eq_right hiu, ite_eq_right hiv]; exact h.excess_prefix_eq_zero hi
private lemma prStep_relabel_isPRInvariant {cap : Fin N → Fin N → ℝ} {s t : Fin N}
    {st : PRState N} (h : IsPRInvariant cap s t st) (hidx : st.idx < st.activeList.length)
    (hcur : ¬ st.cur (st.activeList[st.idx]) < N) : IsPRInvariant cap s t { st with
      height := fun x ↦ if x = st.activeList[st.idx] then
        prRelabelHeight cap st.flow st.height (st.activeList[st.idx]) else st.height x
      cur := fun x ↦ if x = st.activeList[st.idx] then 0 else st.cur x
      activeList := st.activeList[st.idx] :: st.activeList.erase (st.activeList[st.idx])
      idx := 0, ops := st.ops + 1 } := by
  let u := st.activeList[st.idx]; have hu_mem := List.getElem_mem hidx
  have hus := ((h.activeList_mem u).1 hu_mem).1; have hut := ((h.activeList_mem u).1 hu_mem).2
  have hcur_eq : st.cur u = N := Nat.le_antisymm (h.cur_le u) (not_lt.mp hcur)
  let newH := prRelabelHeight cap st.flow st.height u
  have h_inc := le_prRelabelHeight fun v hv ↦ h.cur_spec u v (by rw [hcur_eq]; exact v.isLt) hv
  have h_le : ∀ x : Fin N, st.height x ≤ if x = u then newH else st.height x := fun x ↦
    by split_ifs with hxu <;> [exact (by rw [hxu]; omega); exact le_rfl]
  refine ⟨h.flow_nonneg, h.flow_le_cap, h.excess_nonneg,
    by dsimp only; rw [ite_eq_right hus.symm]; exact h.height_source,
    by dsimp only; rw [ite_eq_right hut.symm]; exact h.height_sink, ?_,
    fun x ↦ by dsimp only; split_ifs <;> [exact Nat.zero_le N; exact h.cur_le x], ?_,
    by dsimp only; rw [List.nodup_cons]
       exact ⟨nodup_notMem_erase h.activeList_nodup u, h.activeList_nodup.erase u⟩,
    fun w ↦ by dsimp only; rw [activeList_erase_mem_iff u w hu_mem]; exact h.activeList_mem w,
    ?_, Nat.zero_le _, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
  · intro x y hres; dsimp only at hres ⊢; have hy := Nat.add_le_add_right (h_le y) 1
    change (if x = u then newH else st.height x) ≤ (if y = u then newH else st.height y) + 1
    by_cases hxu : x = u
    · simp only [hxu, ↓reduceIte]; exact le_trans (prRelabelHeight_le (hxu ▸ hres)) hy
    · rw [ite_eq_right hxu]; exact le_trans (h.height_resCap x y hres) hy
  · intro x y hy hres; dsimp only at hy hres ⊢; split_ifs at hy with hxu
    · exact (Nat.not_lt_zero _ hy).elim
    · change (if x = u then newH else st.height x) ≤ (if y = u then newH else st.height y)
      rw [ite_eq_right hxu]; exact le_trans (h.cur_spec x y hy hres) (h_le y)
  · intro i j hi hj hij hres; dsimp only at hi hj hres ⊢; rcases j with _ | j
    · exact (Nat.not_lt_zero i hij).elim
    · have hj_er : j < (st.activeList.erase u).length := Nat.succ_lt_succ_iff.mp hj
      have hj_ne : (st.activeList.erase u)[j] ≠ u := fun he ↦ by
        have hm := List.getElem_mem hj_er; rw [he] at hm
        exact nodup_notMem_erase h.activeList_nodup u hm
      have hxj : (u :: st.activeList.erase u)[j + 1] = (st.activeList.erase u)[j] := rfl
      rcases i with _ | i
      · have hy0 : (u :: st.activeList.erase u)[0] = u := rfl
        rw [hxj, hy0] at hres ⊢
        split_ifs with h1 _ h3 <;>
          first | exact (hj_ne h1).elim | exact (h3 rfl).elim |
            exact le_trans (h.height_resCap _ u hres) h_inc
      · have hi_er : i < (st.activeList.erase u).length := Nat.succ_lt_succ_iff.mp hi
        have hi_ne : (st.activeList.erase u)[i] ≠ u := fun he ↦ by
          have hm := List.getElem_mem hi_er; rw [he] at hm
          exact nodup_notMem_erase h.activeList_nodup u hm
        have hyi : (u :: st.activeList.erase u)[i + 1] = (st.activeList.erase u)[i] := rfl
        rw [hxj, hyi] at hres ⊢; rw [ite_eq_right hj_ne, ite_eq_right hi_ne]
        obtain ⟨i', j', hi', hj', hij', h1, h2⟩ :=
          list_erase_lt_indices h.activeList_nodup hi_er hj_er (Nat.succ_lt_succ_iff.mp hij)
        rw [← h1, ← h2] at hres ⊢; exact h.activeList_topo hi' hj' hij' hres

/-- Every transition step `prStep cap s t` preserves `IsPRInvariant`. -/
theorem prStep_isPRInvariant {cap : Fin N → Fin N → ℝ} {s t : Fin N} {st : PRState N}
    (h : IsPRInvariant cap s t st) : IsPRInvariant cap s t (prStep cap s t st) := by
  classical
  dsimp only [prStep]; split_ifs with hidx hex0 hcur hadm
  · let u := st.activeList[st.idx]
    have hex_eq := hex0.resolve_right (not_or.mpr ⟨((h.activeList_mem u).1
      (List.getElem_mem hidx)).1, ((h.activeList_mem u).1 (List.getElem_mem hidx)).2⟩)
    refine ⟨h.flow_nonneg, h.flow_le_cap, h.excess_nonneg, h.height_source, h.height_sink,
      h.height_resCap, h.cur_le, h.cur_spec, h.activeList_nodup, h.activeList_mem,
      h.activeList_topo, hidx, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl <;>
      [exact h.excess_prefix_eq_zero hi'; exact hex_eq]
  · exact prStep_push_isPRInvariant h hidx hcur (lt_of_le_of_ne (h.excess_nonneg _
      ((h.activeList_mem _).1 (List.getElem_mem hidx)).1) (Ne.symm fun he ↦ hex0 (Or.inl he))) hadm
  · let u := st.activeList[st.idx]; let v : Fin N := ⟨st.cur u, hcur⟩
    refine ⟨h.flow_nonneg, h.flow_le_cap, h.excess_nonneg, h.height_source, h.height_sink,
      h.height_resCap, fun w ↦ by dsimp only; split_ifs <;> [exact hcur; exact h.cur_le w], ?_,
      h.activeList_nodup, h.activeList_mem, h.activeList_topo, h.idx_le, h.excess_prefix_eq_zero⟩
    intro x y hycur hres; dsimp only at hycur hres ⊢; split_ifs at hycur with hxu
    · change ↑y < st.cur u + 1 at hycur
      rcases Nat.lt_succ_iff_lt_or_eq.mp hycur with hyold | hyeq
      · exact h.cur_spec x y (hxu ▸ hyold) hres
      · have hy_eq : y = v := Fin.ext hyeq; have hxu' : x = u := hxu
        have hres' : 0 < prResCap cap st.flow u v := by rw [← hxu', ← hy_eq]; exact hres
        have hle := h.height_resCap u v hres'
        have hne : st.height u ≠ st.height v + 1 := fun he ↦ hadm ⟨hres', he⟩
        dsimp only [u, v] at hle hne ⊢; rw [hxu, hy_eq]; dsimp only [u, v]; omega
    · exact h.cur_spec x y hycur hres
  · exact prStep_relabel_isPRInvariant h hidx hcur
  · exact h

/-- `prStep` never decreases any vertex height. -/
theorem prStep_height_mono {cap : Fin N → Fin N → ℝ} {s t : Fin N} {st : PRState N}
    (h : IsPRInvariant cap s t st) (v : Fin N) : st.height v ≤ (prStep cap s t st).height v := by
  classical
  dsimp only [prStep]; split_ifs with hidx hex0 hcur hadm; all_goals try exact le_rfl
  let u := st.activeList[st.idx]
  have hcur_eq : st.cur u = N := Nat.le_antisymm (h.cur_le u) (not_lt.mp hcur)
  dsimp only; split_ifs with hvu
  · rw [hvu]; exact le_trans (Nat.le_succ _)
      (le_prRelabelHeight fun w hw ↦ h.cur_spec u w (by rw [hcur_eq]; exact w.isLt) hw)
  · exact le_rfl

/-- `prStep` preserves the `< 2 * N` height upper bound on every valid state. -/
theorem prStep_height_lt {cap : Fin N → Fin N → ℝ} {s t : Fin N} {st : PRState N}
    (h : IsPRInvariant cap s t st) (hlt : ∀ v, st.height v < 2 * N) (v : Fin N) :
    (prStep cap s t st).height v < 2 * N := by
  classical
  dsimp only [prStep]; split_ifs with hidx hex0 hcur hadm; all_goals try exact hlt v
  let u := st.activeList[st.idx]; have hus := ((h.activeList_mem u).1 (List.getElem_mem hidx)).1
  have hex_pos := lt_of_le_of_ne (h.excess_nonneg u hus) (Ne.symm fun he ↦ hex0 (Or.inl he))
  dsimp only; split_ifs with hvu
  · obtain ⟨_, hpath⟩ :=
      exists_residual_path_to_source h.flow_nonneg h.flow_le_cap h.excess_nonneg hex_pos
    obtain ⟨w, q, hw_pos, _, hq_pos⟩ := hpath hus
    have hw_le := height_le_of_arrowWalk h.height_resCap q hq_pos
    have hrel_le : prRelabelHeight cap st.flow st.height u ≤ st.height w + 1 :=
      prRelabelHeight_le hw_pos
    have hN2 : 2 ≤ N := by have := Fin.val_ne_of_ne hus; have := u.isLt; have := s.isLt; omega
    rw [h.height_source] at hw_le; change prRelabelHeight cap st.flow st.height u < 2 * N; omega
  · exact hlt v

end InitAndStep

/-! ### 4. Execution trace, transition classification, and O(N^3) termination -/

section Complexity
variable {N : ℕ}

/-- Classification of a single `prStep` transition. -/
inductive PRStepKind : Type
  /-- Terminal no-op (`idx ≥ activeList.length`). -/
  | stutter
  /-- Zero-excess advance of `idx`. -/
  | idxAdvance
  /-- Saturating push (`prResCap ≤ prExcess`). -/
  | satPush
  /-- Nonsaturating push (`prExcess < prResCap`). -/
  | nonSatPush
  /-- Arc scan cursor increment (`cur u := cur u + 1`). -/
  | curAdvance
  /-- Vertex relabel and move-to-front reset. -/
  | relabel
  deriving DecidableEq, Repr

/-- Exact transition kind executed by `prStep cap s t` at state `st`. -/
noncomputable def prStepKind (cap : Fin N → Fin N → ℝ) (s t : Fin N) (st : PRState N) :
    PRStepKind :=
  let _ : DecidablePred (fun x : ℝ ↦ x = 0) := fun _ ↦ Classical.propDecidable _
  let _ : DecidableRel (fun x y : ℝ ↦ x < y) := fun _ _ ↦ Classical.propDecidable _
  if hidx : st.idx < st.activeList.length then
    let u := st.activeList[st.idx]
    if prExcess st.flow u = 0 ∨ u = s ∨ u = t then .idxAdvance
    else if hcur : st.cur u < N then
      let v : Fin N := ⟨st.cur u, hcur⟩
      if 0 < prResCap cap st.flow u v ∧ st.height u = st.height v + 1 then
        if prResCap cap st.flow u v ≤ prExcess st.flow u then .satPush else .nonSatPush
      else .curAdvance
    else .relabel
  else .stutter
private noncomputable abbrev prPushSt (cap : Fin N → Fin N → ℝ) (st : PRState N) (u v : Fin N) :
    PRState N := { st with flow := prPushFlow cap st.flow u v, ops := st.ops + 1 }
private abbrev prCurSt (st : PRState N) (u : Fin N) : PRState N :=
  { st with cur := fun x ↦ if x = u then st.cur u + 1 else st.cur x, ops := st.ops + 1 }
private noncomputable abbrev prRelSt (cap : Fin N → Fin N → ℝ) (st : PRState N) (u : Fin N) :
    PRState N :=
  { st with
    height := fun x ↦ if x = u then prRelabelHeight cap st.flow st.height u else st.height x
    cur := fun x ↦ if x = u then 0 else st.cur x
    activeList := u :: st.activeList.erase u, idx := 0, ops := st.ops + 1 }
private lemma prStep_cases {cap : Fin N → Fin N → ℝ} {s t : Fin N} {st : PRState N}
    (P : PRState N → PRStepKind → Prop) (hSt : ¬ st.idx < st.activeList.length → P st .stutter)
    (hIdx : ∀ hidx : st.idx < st.activeList.length, (prExcess st.flow st.activeList[st.idx] = 0 ∨
      st.activeList[st.idx] = s ∨ st.activeList[st.idx] = t) →
      P { st with idx := st.idx + 1, ops := st.ops + 1 } .idxAdvance)
    (hSat : ∀ (hidx : st.idx < st.activeList.length) (hcur : st.cur st.activeList[st.idx] < N),
      (0 < prResCap cap st.flow st.activeList[st.idx] ⟨st.cur st.activeList[st.idx], hcur⟩ ∧
        st.height st.activeList[st.idx] = st.height ⟨st.cur st.activeList[st.idx], hcur⟩ + 1) →
      prResCap cap st.flow st.activeList[st.idx] ⟨st.cur st.activeList[st.idx], hcur⟩ ≤
        prExcess st.flow st.activeList[st.idx] →
      P (prPushSt cap st st.activeList[st.idx] ⟨st.cur st.activeList[st.idx], hcur⟩) .satPush)
    (hNonSat : ∀ (hidx : st.idx < st.activeList.length) (hcur : st.cur st.activeList[st.idx] < N),
      (0 < prResCap cap st.flow st.activeList[st.idx] ⟨st.cur st.activeList[st.idx], hcur⟩ ∧
        st.height st.activeList[st.idx] = st.height ⟨st.cur st.activeList[st.idx], hcur⟩ + 1) →
      ¬ prResCap cap st.flow st.activeList[st.idx] ⟨st.cur st.activeList[st.idx], hcur⟩ ≤
        prExcess st.flow st.activeList[st.idx] →
      P (prPushSt cap st st.activeList[st.idx] ⟨st.cur st.activeList[st.idx], hcur⟩) .nonSatPush)
    (hCur : ∀ (hidx : st.idx < st.activeList.length) (hcur : st.cur st.activeList[st.idx] < N),
      ¬ (0 < prResCap cap st.flow st.activeList[st.idx] ⟨st.cur st.activeList[st.idx], hcur⟩ ∧
        st.height st.activeList[st.idx] = st.height ⟨st.cur st.activeList[st.idx], hcur⟩ + 1) →
      P (prCurSt st st.activeList[st.idx]) .curAdvance)
    (hRel : ∀ hidx : st.idx < st.activeList.length, ¬ st.cur st.activeList[st.idx] < N →
      P (prRelSt cap st st.activeList[st.idx]) .relabel) :
    P (prStep cap s t st) (prStepKind cap s t st) := by
  by_cases hidx : st.idx < st.activeList.length
  · by_cases hex0 : prExcess st.flow st.activeList[st.idx] = 0 ∨
        st.activeList[st.idx] = s ∨ st.activeList[st.idx] = t
    · simp only [prStep, prStepKind, hidx, ↓reduceDIte, hex0, ↓reduceIte]; exact hIdx hidx hex0
    · by_cases hcur : st.cur st.activeList[st.idx] < N
      · by_cases hadm : 0 < prResCap cap st.flow st.activeList[st.idx]
              ⟨st.cur st.activeList[st.idx], hcur⟩ ∧
            st.height st.activeList[st.idx] = st.height ⟨st.cur st.activeList[st.idx], hcur⟩ + 1
        · by_cases hsat : prResCap cap st.flow st.activeList[st.idx]
              ⟨st.cur st.activeList[st.idx], hcur⟩ ≤ prExcess st.flow st.activeList[st.idx] <;>
            simp only [prStep, prStepKind, hidx, ↓reduceDIte, hex0, ↓reduceIte, hcur, hadm, hsat]
          · exact hSat hidx hcur hadm hsat
          · exact hNonSat hidx hcur hadm hsat
        · simp only [prStep, prStepKind, hidx, ↓reduceDIte, hex0, ↓reduceIte, hcur, hadm]
          exact hCur hidx hcur hadm
      · simp only [prStep, prStepKind, hidx, ↓reduceDIte, hex0, ↓reduceIte, hcur]
        exact hRel hidx hcur
  · simp only [prStep, prStepKind, hidx, ↓reduceDIte]; exact hSt hidx

/-- State reached after `k` steps of `prStep cap s t` starting from `prInit cap s t`. -/
noncomputable def prRun (cap : Fin N → Fin N → ℝ) (s t : Fin N) (k : ℕ) : PRState N :=
  (prStep cap s t)^[k] (prInit cap s t)
@[simp, grind =] theorem prRun_zero (cap : Fin N → Fin N → ℝ) (s t : Fin N) :
    prRun cap s t 0 = prInit cap s t := rfl
@[simp, grind =] theorem prRun_succ (cap : Fin N → Fin N → ℝ) (s t : Fin N) (k : ℕ) :
    prRun cap s t (k + 1) = prStep cap s t (prRun cap s t k) :=
  Function.iterate_succ_apply' (prStep cap s t) k (prInit cap s t)

/-- Every state along `prRun` satisfies `IsPRInvariant`. -/
theorem prRun_isPRInvariant {cap : Fin N → Fin N → ℝ} {s t : Fin N} (hst : s ≠ t)
    (hcap : ∀ u v, 0 ≤ cap u v) (k : ℕ) : IsPRInvariant cap s t (prRun cap s t k) := by
  induction k with
  | zero => exact prInit_isPRInvariant hst hcap
  | succ k ih => rw [prRun_succ]; exact prStep_isPRInvariant ih

/-- On `2 ≤ N`, every vertex along `prRun` has height `< 2 * N`. -/
theorem prRun_height_lt (hN : 2 ≤ N) {cap : Fin N → Fin N → ℝ} {s t : Fin N} (hst : s ≠ t)
    (hcap : ∀ u v, 0 ≤ cap u v) (k : ℕ) (v : Fin N) : (prRun cap s t k).height v < 2 * N := by
  induction k generalizing v with
  | zero => exact prInit_height_lt hN cap s t v
  | succ k ih => rw [prRun_succ]; exact prStep_height_lt (prRun_isPRInvariant hst hcap k) ih v

/-- Heights along `prRun` are monotone nondecreasing in the step index. -/
theorem prRun_height_mono {cap : Fin N → Fin N → ℝ} {s t : Fin N} (hst : s ≠ t)
    (hcap : ∀ u v, 0 ≤ cap u v) {i j : ℕ} (hij : i ≤ j) (v : Fin N) :
    (prRun cap s t i).height v ≤ (prRun cap s t j).height v := by
  induction j with
  | zero => obtain rfl : i = 0 := Nat.le_zero.mp hij; exact le_rfl
  | succ j ih =>
    rcases Nat.le_succ_iff.mp hij with hij' | rfl
    · exact (ih hij').trans (by
        rw [prRun_succ]; exact prStep_height_mono (prRun_isPRInvariant hst hcap j) v)
    · exact le_rfl

/-- Number of steps among `0, ..., k - 1` of transition kind `kind`. -/
noncomputable def prCountKind (cap : Fin N → Fin N → ℝ) (s t : Fin N)
    (kind : PRStepKind) (k : ℕ) : ℕ :=
  let _ : DecidableEq PRStepKind := inferInstance
  ((Finset.range k).filter fun i ↦ prStepKind cap s t (prRun cap s t i) = kind).card
private lemma prCountKind_succ (cap : Fin N → Fin N → ℝ) (s t : Fin N)
    (kind : PRStepKind) (k : ℕ) : prCountKind cap s t kind (k + 1) =
    prCountKind cap s t kind k + if prStepKind cap s t (prRun cap s t k) = kind then 1 else 0 := by
  classical
  simp only [prCountKind, Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> [rw [Finset.card_insert_of_notMem]; rfl]; simp
private lemma prStep_ops (cap : Fin N → Fin N → ℝ) (s t : Fin N) (st : PRState N) :
    (prStep cap s t st).ops = st.ops + if prStepKind cap s t st = .stutter then 0 else 1 :=
  prStep_cases (fun st' k ↦ st'.ops = st.ops + if k = .stutter then 0 else 1) (fun _ ↦ by simp)
    (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Exact operation counter along `prRun`: `N` plus the five active transition counts. -/
theorem prRun_ops_eq (cap : Fin N → Fin N → ℝ) (s t : Fin N) (k : ℕ) :
    (prRun cap s t k).ops = N + (prCountKind cap s t .idxAdvance k +
      prCountKind cap s t .satPush k + prCountKind cap s t .nonSatPush k +
      prCountKind cap s t .curAdvance k + prCountKind cap s t .relabel k) := by
  induction k with
  | zero => simp [prCountKind]
  | succ k ih =>
    rw [prRun_succ, prStep_ops, ih, prCountKind_succ, prCountKind_succ, prCountKind_succ,
      prCountKind_succ, prCountKind_succ]
    cases prStepKind cap s t (prRun cap s t k) <;> simp <;> omega
private lemma sum_update_ite {N : ℕ} (g : Fin N → ℕ) (u : Fin N) (c : ℕ) :
    ∑ v : Fin N, (if v = u then c else g v) + g u = ∑ v : Fin N, g v + c := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ g (Finset.mem_univ u)]
  have h : ∑ v ∈ Finset.univ.erase u, (if v = u then c else g v) =
      ∑ v ∈ Finset.univ.erase u, g v :=
    Finset.sum_congr rfl fun v hv ↦ ite_eq_right (Finset.ne_of_mem_erase hv)
  simp only [↓reduceIte, h]; omega
private lemma prStep_sum_height {cap : Fin N → Fin N → ℝ} {s t : Fin N} {st : PRState N}
    (h : IsPRInvariant cap s t st) : ∑ v : Fin N, st.height v +
      (if prStepKind cap s t st = .relabel then 1 else 0) ≤
    ∑ v : Fin N, (prStep cap s t st).height v := by
  refine prStep_cases (fun st' k ↦ ∑ v : Fin N, st.height v + (if k = .relabel then 1 else 0) ≤
      ∑ v : Fin N, st'.height v) (fun _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) ?_
  intro _ hcur; simp only [↓reduceIte]
  have hcur_eq : st.cur st.activeList[st.idx] = N := Nat.le_antisymm (h.cur_le _) (not_lt.mp hcur)
  have hu_lt := le_prRelabelHeight fun w hw ↦
    h.cur_spec st.activeList[st.idx] w (by rw [hcur_eq]; exact w.isLt) hw
  have := sum_update_ite st.height st.activeList[st.idx]
    (prRelabelHeight cap st.flow st.height st.activeList[st.idx]); omega

/-- At most `2 * N ^ 2` relabels occur along any prefix of `prRun`. -/
theorem prCountKind_relabel_le (hN : 2 ≤ N) {cap : Fin N → Fin N → ℝ} {s t : Fin N} (hst : s ≠ t)
    (hcap : ∀ u v, 0 ≤ cap u v) (k : ℕ) : prCountKind cap s t .relabel k ≤ 2 * N ^ 2 := by
  have hsum : ∀ m, prCountKind cap s t .relabel m ≤ ∑ v : Fin N, (prRun cap s t m).height v := by
    intro m; induction m with
    | zero => simp [prCountKind]
    | succ m ih =>
      rw [prCountKind_succ, prRun_succ]
      have := prStep_sum_height (prRun_isPRInvariant hst hcap m); omega
  have hle := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦
    Nat.le_of_lt (prRun_height_lt hN hst hcap k v)
  have hcard : ∑ _v : Fin N, 2 * N = 2 * N ^ 2 := by simp [Finset.sum_const, smul_eq_mul]; ring
  exact le_trans (hsum k) (hle.trans_eq hcard)
private lemma prStep_sum_cur {cap : Fin N → Fin N → ℝ} {s t : Fin N} {st : PRState N}
    (h : IsPRInvariant cap s t st) : (∑ v : Fin N, (prStep cap s t st).cur v) +
      N * (if prStepKind cap s t st = .relabel then 1 else 0) =
    (∑ v : Fin N, st.cur v) + (if prStepKind cap s t st = .curAdvance then 1 else 0) := by
  refine prStep_cases (fun st' k ↦ (∑ v : Fin N, st'.cur v) +
      N * (if k = .relabel then 1 else 0) = (∑ v : Fin N, st.cur v) +
      (if k = .curAdvance then 1 else 0)) (fun _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) ?_ ?_
  · intro _ _ _; simp only [reduceCtorEq, ↓reduceIte, mul_zero, add_zero]
    have := sum_update_ite st.cur st.activeList[st.idx] (st.cur st.activeList[st.idx] + 1); omega
  · intro _ hcur; simp only [↓reduceIte, mul_one, reduceCtorEq, add_zero]
    have hcur_eq : st.cur st.activeList[st.idx] = N := Nat.le_antisymm (h.cur_le _) (not_lt.mp hcur)
    have := sum_update_ite st.cur st.activeList[st.idx] 0; omega

/-- At most `2 * N ^ 3 + N ^ 2` arc cursor advances occur along any prefix of `prRun`. -/
theorem prCountKind_curAdvance_le (hN : 2 ≤ N) {cap : Fin N → Fin N → ℝ} {s t : Fin N}
    (hst : s ≠ t) (hcap : ∀ u v, 0 ≤ cap u v) (k : ℕ) :
    prCountKind cap s t .curAdvance k ≤ 2 * N ^ 3 + N ^ 2 := by
  have heq : ∀ m, prCountKind cap s t .curAdvance m =
      (∑ v : Fin N, (prRun cap s t m).cur v) + N * prCountKind cap s t .relabel m := by
    intro m; induction m with
    | zero => simp [prCountKind]
    | succ m ih =>
      rw [prCountKind_succ, prCountKind_succ, prRun_succ, ih]
      have := prStep_sum_cur (prRun_isPRInvariant hst hcap m)
      have := Nat.mul_add N (prCountKind cap s t .relabel m)
        (if prStepKind cap s t (prRun cap s t m) = .relabel then 1 else 0); omega
  have hcur_le := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦
    (prRun_isPRInvariant hst hcap k).cur_le v
  have hcard : ∑ _v : Fin N, N = N ^ 2 := by simp [Finset.sum_const, smul_eq_mul, sq]
  have hrel := prCountKind_relabel_le hN hst hcap k; rw [heq k]; nlinarith
private lemma prStep_idx {cap : Fin N → Fin N → ℝ} {s t : Fin N} {st : PRState N}
    (h : IsPRInvariant cap s t st) : (if prStepKind cap s t st = .idxAdvance then 1 else 0) +
      st.idx ≤ (prStep cap s t st).idx + N * (if prStepKind cap s t st = .relabel then 1 else 0) :=
  prStep_cases (fun st' k ↦ (if k = .idxAdvance then 1 else 0) + st.idx ≤ st'.idx +
      N * (if k = .relabel then 1 else 0)) (fun _ ↦ by simp) (fun _ _ ↦ by simp; omega)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ ↦ by have hle := le_trans h.idx_le h.activeList_length_le; simp [hle])

/-- At most `2 * N ^ 3 + N` index advances occur along any prefix of `prRun`. -/
theorem prCountKind_idxAdvance_le (hN : 2 ≤ N) {cap : Fin N → Fin N → ℝ} {s t : Fin N}
    (hst : s ≠ t) (hcap : ∀ u v, 0 ≤ cap u v) (k : ℕ) :
    prCountKind cap s t .idxAdvance k ≤ 2 * N ^ 3 + N := by
  have hle_m : ∀ m, prCountKind cap s t .idxAdvance m ≤
      (prRun cap s t m).idx + N * prCountKind cap s t .relabel m := by
    intro m; induction m with
    | zero => simp [prCountKind]
    | succ m ih =>
      rw [prCountKind_succ, prCountKind_succ, prRun_succ]
      have := prStep_idx (prRun_isPRInvariant hst hcap m)
      have := Nat.mul_add N (prCountKind cap s t .relabel m)
        (if prStepKind cap s t (prRun cap s t m) = .relabel then 1 else 0); omega
  have hinv := prRun_isPRInvariant hst hcap k
  have := le_trans hinv.idx_le hinv.activeList_length_le
  have := prCountKind_relabel_le hN hst hcap k; nlinarith [hle_m k]
private lemma prStepKind_succ_of_nonSatPush {cap : Fin N → Fin N → ℝ} {s t : Fin N}
    {st : PRState N} (hk : prStepKind cap s t st = .nonSatPush) :
    prStepKind cap s t (prStep cap s t st) = .idxAdvance := by
  refine prStep_cases (fun st' k ↦ k = .nonSatPush → prStepKind cap s t st' = .idxAdvance)
    (fun _ h ↦ absurd h (by decide)) (fun _ _ h ↦ absurd h (by decide))
    (fun _ _ _ _ h ↦ absurd h (by decide)) ?_
    (fun _ _ _ h ↦ absurd h (by decide)) (fun _ _ h ↦ absurd h (by decide)) hk
  intro hidx hcur hadm hsat _
  let u := st.activeList[st.idx]; let v : Fin N := ⟨st.cur u, hcur⟩
  have hadm2 : st.height u = st.height v + 1 := hadm.2
  have huv : u ≠ v := fun he ↦ by rw [he] at hadm2; omega
  have h_amt : prPushAmt cap st.flow u v = prExcess st.flow u := min_eq_left (lt_of_not_ge hsat).le
  have hex_or : prExcess (prPushFlow cap st.flow st.activeList[st.idx]
      ⟨st.cur st.activeList[st.idx], hcur⟩) st.activeList[st.idx] = 0 ∨
      st.activeList[st.idx] = s ∨ st.activeList[st.idx] = t :=
    Or.inl (by change prExcess (prPushFlow cap st.flow u v) u = 0
               rw [prExcess_prPushFlow cap st.flow huv]; simp only [↓reduceIte, h_amt, sub_self])
  dsimp only [prStepKind]; simp only [hidx, ↓reduceDIte, hex_or, ↓reduceIte]

/-- Nonsaturating pushes are bounded by index advances plus one along any prefix of `prRun`. -/
theorem prCountKind_nonSatPush_le (cap : Fin N → Fin N → ℝ) (s t : Fin N) (k : ℕ) :
    prCountKind cap s t .nonSatPush k ≤ prCountKind cap s t .idxAdvance k + 1 := by
  classical
  let A := (Finset.range k).filter fun i ↦ prStepKind cap s t (prRun cap s t i) = .nonSatPush
  let B := insert k ((Finset.range k).filter fun i ↦
    prStepKind cap s t (prRun cap s t i) = .idxAdvance)
  have hcard : A.card ≤ B.card := Finset.card_le_card_of_injOn (fun i ↦ i + 1) (fun i hi ↦ by
    change i ∈ A at hi; simp only [A, Finset.mem_filter, Finset.mem_range] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.succ_lt_succ hi.1) with hlt | heq
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
        by rw [prRun_succ]; exact prStepKind_succ_of_nonSatPush hi.2⟩)
    · exact Finset.mem_insert.2 (Or.inl (by omega)))
    fun _ _ _ _ heq ↦ by dsimp only at heq; omega
  exact hcard.trans (Finset.card_insert_le _ _)
private def isSatPushAt (cap : Fin N → Fin N → ℝ) (s t : Fin N) (st : PRState N)
    (u v : Fin N) : Prop := ∃ (hidx : st.idx < st.activeList.length) (hcur : st.cur u < N),
  st.activeList[st.idx] = u ∧ (⟨st.cur u, hcur⟩ : Fin N) = v ∧ prStepKind cap s t st = .satPush
private lemma satPush_iff_exists_isSatPushAt (cap : Fin N → Fin N → ℝ) (s t : Fin N)
    (st : PRState N) : prStepKind cap s t st = .satPush ↔ ∃ u v, isSatPushAt cap s t st u v := by
  refine ⟨fun hk ↦ ?_, fun ⟨_, _, _, _, _, _, hk⟩ ↦ hk⟩
  have h := hk; dsimp only [prStepKind] at h; split_ifs at h with hidx _ hcur
  exact ⟨_, _, hidx, hcur, rfl, rfl, hk⟩
private lemma isSatPushAt_spec {cap : Fin N → Fin N → ℝ} {s t : Fin N} {st : PRState N}
    {u v : Fin N} (hsat : isSatPushAt cap s t st u v) : st.height u = st.height v + 1 ∧
      0 < prResCap cap st.flow u v ∧ prResCap cap (prStep cap s t st).flow u v = 0 := by
  rcases hsat with ⟨hidx, hcur, rfl, rfl, hk⟩
  refine prStep_cases (fun st' k ↦ k = .satPush → st.height st.activeList[st.idx] =
      st.height ⟨st.cur st.activeList[st.idx], hcur⟩ + 1 ∧ 0 < prResCap cap st.flow
      st.activeList[st.idx] ⟨st.cur st.activeList[st.idx], hcur⟩ ∧ prResCap cap st'.flow
      st.activeList[st.idx] ⟨st.cur st.activeList[st.idx], hcur⟩ = 0)
    (fun _ h ↦ absurd h (by decide)) (fun _ _ h ↦ absurd h (by decide)) ?_
    (fun _ _ _ _ h ↦ absurd h (by decide)) (fun _ _ _ h ↦ absurd h (by decide))
    (fun _ _ h ↦ absurd h (by decide)) hk
  intro _ hcur' hadm hsat' _; let x := st.activeList[st.idx]; let y : Fin N := ⟨st.cur x, hcur'⟩
  have hadm2 : st.height x = st.height y + 1 := hadm.2
  have hxy : x ≠ y := fun heq ↦ by rw [heq] at hadm2; omega
  exact ⟨hadm2, hadm.1, by dsimp only; rw [prResCap_prPushFlow_self cap st.flow hxy, prPushAmt,
    min_eq_right hsat', sub_self]⟩
private lemma exists_step_pos_increase (P : ℕ → Prop) {a b : ℕ} (hab : a ≤ b) (ha : P a)
    (hb : ¬ P b) : ∃ j, a ≤ j ∧ j < b ∧ P j ∧ ¬ P (j + 1) := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; exact (hb ha).elim
  | succ b ih =>
    rcases Nat.le_succ_iff.mp hab with hab' | rfl
    · by_cases hPb : P b
      · exact ⟨b, hab', Nat.lt_succ_self b, hPb, hb⟩
      · obtain ⟨j, haj, hjb, hPj, hPj1⟩ := ih hab' hPb
        exact ⟨j, haj, Nat.lt_succ_of_lt hjb, hPj, hPj1⟩
    · exact (hb ha).elim
private lemma prStep_resCap_increase {cap : Fin N → Fin N → ℝ} {s t : Fin N} {st : PRState N}
    {u v : Fin N} (hle : prResCap cap st.flow u v ≤ 0)
    (hlt : 0 < prResCap cap (prStep cap s t st).flow u v) : st.height v = st.height u + 1 := by
  have push_h : ∀ {x y : Fin N}, 0 < prResCap cap st.flow x y → st.height x = st.height y + 1 →
      0 < prResCap cap (prPushFlow cap st.flow x y) u v → st.height v = st.height u + 1 := by
    intro x y _ hadm2 hlt'; by_cases hxy : u = x ∧ v = y
    · rcases hxy with ⟨rfl, rfl⟩; linarith
    · by_cases hyx : u = y ∧ v = x
      · rw [hyx.1, hyx.2]; exact hadm2
      · rw [prResCap_prPushFlow_of_ne cap st.flow hxy hyx] at hlt'
        exact absurd (lt_of_lt_of_le hlt' hle) (lt_irrefl _)
  exact prStep_cases (fun st' _ ↦ 0 < prResCap cap st'.flow u v → st.height v = st.height u + 1)
    (fun _ h ↦ absurd (lt_of_lt_of_le h hle) (lt_irrefl _))
    (fun _ _ h ↦ absurd (lt_of_lt_of_le h hle) (lt_irrefl _))
    (fun _ _ hadm _ h ↦ push_h hadm.1 hadm.2 h) (fun _ _ hadm _ h ↦ push_h hadm.1 hadm.2 h)
    (fun _ _ _ h ↦ absurd (lt_of_lt_of_le h hle) (lt_irrefl _))
    (fun _ _ h ↦ absurd (lt_of_lt_of_le h hle) (lt_irrefl _)) hlt

/-- At most `N ^ 3` saturating pushes occur along any prefix of `prRun`. -/
theorem prCountKind_satPush_le (hN : 2 ≤ N) {cap : Fin N → Fin N → ℝ} {s t : Fin N}
    (hst : s ≠ t) (hcap : ∀ u v, 0 ≤ cap u v) (k : ℕ) : prCountKind cap s t .satPush k ≤ N ^ 3 := by
  classical
  let S := (Finset.range k).filter fun i ↦ prStepKind cap s t (prRun cap s t i) = .satPush
  let T : Fin N × Fin N → Finset ℕ := fun p ↦
    (Finset.range k).filter fun i ↦ isSatPushAt cap s t (prRun cap s t i) p.1 p.2
  have hsub : S ⊆ Finset.univ.biUnion T := fun i hi ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨u, v, huv⟩ := (satPush_iff_exists_isSatPushAt cap s t (prRun cap s t i)).1 hi.2
    exact Finset.mem_biUnion.2 ⟨(u, v), mem_univ _, Finset.mem_filter.2 ⟨mem_range.2 hi.1, huv⟩⟩
  have hpair_le : ∀ p : Fin N × Fin N, (T p).card ≤ N := by
    rintro ⟨u, v⟩
    have hlt_inj : ∀ a b, a ∈ T (u, v) → b ∈ T (u, v) → a < b →
        (prRun cap s t a).height u / 2 < (prRun cap s t b).height u / 2 := by
      intro a b ha hb hab; dsimp only [T] at ha hb
      rw [Finset.mem_filter, Finset.mem_range] at ha hb
      obtain ⟨hh₁, _, hrz⟩ := isSatPushAt_spec ha.2; obtain ⟨hh₂, hrp, _⟩ := isSatPushAt_spec hb.2
      obtain ⟨j, _, hj2, hPj, hPj1⟩ := exists_step_pos_increase
        (fun m ↦ prResCap cap (prRun cap s t m).flow u v ≤ 0) hab
        (by rw [prRun_succ]; exact hrz.le) (not_le.mpr hrp)
      have hj_h := prStep_resCap_increase hPj (by rw [← prRun_succ]; exact lt_of_not_ge hPj1)
      have hm1 := prRun_height_mono hst hcap (by omega : a ≤ j) u
      have hm2 := prRun_height_mono hst hcap hj2.le v; omega
    have hinj : (T (u, v)).card ≤ (Finset.univ : Finset (Fin N)).card := by
      refine Finset.card_le_card_of_injOn (fun i ↦ ⟨(prRun cap s t i).height u / 2,
        by have := prRun_height_lt hN hst hcap i u; omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_
      intro i₁ hi₁ i₂ hi₂ heq; have hval := congrArg Fin.val heq; dsimp only at hval
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · have := hlt_inj i₁ i₂ hi₁ hi₂ hlt; omega
      · rfl
      · have := hlt_inj i₂ i₁ hi₂ hi₁ hgt; omega
    simpa using hinj
  calc prCountKind cap s t .satPush k = S.card := rfl
    _ ≤ (Finset.univ.biUnion T).card := Finset.card_le_card hsub
    _ ≤ ∑ p : Fin N × Fin N, (T p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p : Fin N × Fin N, N := Finset.sum_le_sum fun p _ ↦ hpair_le p
    _ = N ^ 3 := by simp [Finset.sum_const, Fintype.card_prod, smul_eq_mul]; ring

private lemma prRun_terminated_mono {cap : Fin N → Fin N → ℝ} {s t : Fin N} {i j : ℕ}
    (hij : i ≤ j) (hterm : (prRun cap s t i).activeList.length ≤ (prRun cap s t i).idx) :
    (prRun cap s t j).activeList.length ≤ (prRun cap s t j).idx := by
  induction j with
  | zero => obtain rfl : i = 0 := Nat.le_zero.mp hij; exact hterm
  | succ j ih =>
    rcases Nat.le_succ_iff.mp hij with hij' | rfl
    · have hj := ih hij'; rw [prRun_succ, prStep_of_le cap s t hj]; exact hj
    · exact hterm
private lemma prCountKind_active_sum (cap : Fin N → Fin N → ℝ) (s t : Fin N) (k : ℕ)
    (hact : ∀ i < k, prStepKind cap s t (prRun cap s t i) ≠ .stutter) :
    prCountKind cap s t .idxAdvance k + prCountKind cap s t .satPush k +
      prCountKind cap s t .nonSatPush k + prCountKind cap s t .curAdvance k +
      prCountKind cap s t .relabel k = k := by
  induction k with
  | zero => simp [prCountKind]
  | succ k ih =>
    have hk := ih fun i hi ↦ hact i (Nat.lt_succ_of_lt hi)
    have hk_ne := hact k (Nat.lt_succ_self k)
    rw [prCountKind_succ, prCountKind_succ, prCountKind_succ, prCountKind_succ, prCountKind_succ]
    cases h : prStepKind cap s t (prRun cap s t k) <;>
      [exact (hk_ne h).elim; simp; simp; simp; simp; simp] <;> omega
private lemma prCountKind_sum_le (hN : 2 ≤ N) {cap : Fin N → Fin N → ℝ} {s t : Fin N}
    (hst : s ≠ t) (hcap : ∀ u v, 0 ≤ cap u v) (k : ℕ) :
    prCountKind cap s t .idxAdvance k + prCountKind cap s t .satPush k +
      prCountKind cap s t .nonSatPush k + prCountKind cap s t .curAdvance k +
      prCountKind cap s t .relabel k < 10 * N ^ 3 := by
  have := prCountKind_idxAdvance_le hN hst hcap k
  have := prCountKind_satPush_le hN hst hcap k
  have := prCountKind_nonSatPush_le cap s t k
  have := prCountKind_curAdvance_le hN hst hcap k
  have := prCountKind_relabel_le hN hst hcap k; nlinarith

/-- Push--relabel terminal state after `10 * N ^ 3` transition steps. -/
noncomputable def prSolve (cap : Fin N → Fin N → ℝ) (s t : Fin N) : PRState N :=
  prRun cap s t (10 * N ^ 3)

/-- `prSolve` terminates (`idx = activeList.length`) within `10 * N ^ 3` calls to `prStep`. -/
theorem prSolve_terminated (hN : 2 ≤ N) {cap : Fin N → Fin N → ℝ} {s t : Fin N}
    (hst : s ≠ t) (hcap : ∀ u v, 0 ≤ cap u v) :
    (prSolve cap s t).idx = (prSolve cap s t).activeList.length := by
  have hinv := prRun_isPRInvariant hst hcap (10 * N ^ 3)
  refine Nat.le_antisymm hinv.idx_le ?_; by_contra hnot
  have hlt_all : ∀ i < 10 * N ^ 3, (prRun cap s t i).idx < (prRun cap s t i).activeList.length :=
    fun i hi ↦ by_contra fun hle ↦ hnot (prRun_terminated_mono hi.le (not_lt.mp hle))
  have hact : ∀ i < 10 * N ^ 3, prStepKind cap s t (prRun cap s t i) ≠ .stutter := fun i hi ↦
    prStep_cases (cap := cap) (s := s) (t := t) (st := prRun cap s t i) (fun _ k ↦ k ≠ .stutter)
      (fun hle ↦ (hle (hlt_all i hi)).elim) (fun _ _ ↦ by decide) (fun _ _ _ _ ↦ by decide)
      (fun _ _ _ _ ↦ by decide) (fun _ _ _ ↦ by decide) (fun _ _ ↦ by decide)
  have hsum := prCountKind_active_sum cap s t (10 * N ^ 3) hact
  have hlt := prCountKind_sum_le hN hst hcap (10 * N ^ 3); omega

/-- Total Relabel-to-Front transition steps executed by `prSolve` (`≤ 10 * N ^ 3 + N`; each of the
`≤ 2 * N ^ 2` relabels scans `N` arcs, so elementary work remains `O(N ^ 3)`). -/
theorem prSolve_ops_le (hN : 2 ≤ N) {cap : Fin N → Fin N → ℝ} {s t : Fin N}
    (hst : s ≠ t) (hcap : ∀ u v, 0 ≤ cap u v) : (prSolve cap s t).ops ≤ 10 * N ^ 3 + N := by
  rw [prSolve, prRun_ops_eq]; have := prCountKind_sum_le hN hst hcap (10 * N ^ 3); omega

end Complexity

/-! ### 5. Bridge to `TauCeti.Flow` and maximum-flow optimality -/

section TauCetiFlow
variable {N : ℕ}

/-- Capacity assignment on the complete `Unit`-labeled arrow family `fun _ _ : Fin N ↦ Unit`. -/
def prUnitCap (cap : Fin N → Fin N → ℝ) : TauCeti.Assignment (fun _ _ : Fin N ↦ Unit) ℝ :=
  fun u v _ ↦ cap u v
private lemma excessAt_prUnitFlow (f : Fin N → Fin N → ℝ) (v : Fin N) :
    TauCeti.excessAt (fun x y (_ : Unit) ↦ f x y) v = prExcess f v := by
  simp [TauCeti.excessAt_def, prExcess_def]

/-- Converts a terminated invariant `PRState N` (`st.idx = st.activeList.length`) into an
ordinary `TauCeti.Flow` on `Unit`-labeled arcs. -/
def prToTauCetiFlow (cap : Fin N → Fin N → ℝ) (s t : Fin N) (st : PRState N)
    (hinv : IsPRInvariant cap s t st) (hterm : st.idx = st.activeList.length) (hst : s ≠ t) :
    TauCeti.Flow (prUnitCap cap) s t where
  toFun u v _ := st.flow u v
  mem_Icc := ⟨fun u v _ ↦ hinv.flow_nonneg u v, fun u v _ ↦ hinv.flow_le_cap u v⟩
  conserve v hvs hvt := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((hinv.activeList_mem v).2 ⟨hvs, hvt⟩)
    rw [excessAt_prUnitFlow]; exact hinv.excess_prefix_eq_zero (hterm ▸ hi)
  excessAt_sink_nonneg := by rw [excessAt_prUnitFlow]; exact hinv.excess_nonneg t hst.symm
@[simp, grind =] theorem prToTauCetiFlow_val (cap : Fin N → Fin N → ℝ) (s t : Fin N)
    (st : PRState N) (hinv : IsPRInvariant cap s t st) (hterm : st.idx = st.activeList.length)
    (hst : s ≠ t) : (prToTauCetiFlow cap s t st hinv hterm hst).val = prExcess st.flow t := by
  rw [TauCeti.BoundedFlow.val_def]; exact excessAt_prUnitFlow st.flow t

/-- Every terminated invariant `PRState N` induces a maximum `TauCeti.Flow`. -/
theorem prToTauCetiFlow_isMaximum (cap : Fin N → Fin N → ℝ) (s t : Fin N) (st : PRState N)
    (hinv : IsPRInvariant cap s t st) (hterm : st.idx = st.activeList.length) (hst : s ≠ t) :
    (prToTauCetiFlow cap s t st hinv hterm hst).IsMaximum := by
  rw [TauCeti.Flow.isMaximum_iff_not_positiveReachable hst]
  intro hpr; obtain ⟨p, hp_path, hp_pos⟩ := TauCeti.positiveReachable_iff_exists_isPath.1 hpr
  have hwalk : ∀ {v : Fin N}
      (q : TauCeti.ArrowWalk (TauCeti.ResidualHom (fun _ _ : Fin N ↦ Unit)) s v),
      (∀ a ∈ q.arrows, 0 < TauCeti.residualCapacity 0 (prUnitCap cap)
        (prToTauCetiFlow cap s t st hinv hterm hst).toFun a.2.2) →
      st.height s ≤ st.height v + q.length := by
    intro v q hq; induction q with
    | nil => simp [TauCeti.ArrowWalk.length]
    | @cons x y q' e ih =>
      simp only [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hq
      have hq' := ih fun a ha ↦ hq a (Or.inl ha); have he_pos := hq ⟨x, y, e⟩ (Or.inr rfl)
      have hres_pos : 0 < prResCap cap st.flow x y := by
        rcases e with ⟨⟩ | ⟨⟩
        · simp only [TauCeti.residualCapacity_inl, prUnitCap, prToTauCetiFlow] at he_pos
          rw [prResCap_def]; linarith [hinv.flow_nonneg y x]
        · simp [TauCeti.residualCapacity_inr, prToTauCetiFlow] at he_pos
          rw [prResCap_def]; linarith [hinv.flow_le_cap x y]
      have hxy := hinv.height_resCap x y hres_pos
      simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_cons] at hq' ⊢; omega
  have hv : p.vertices.length = p.length + 1 := by simp [TauCeti.ArrowWalk.length]
  have hc : p.vertices.length ≤ N := by
    simpa using ((TauCeti.ArrowWalk.isPath_def p).1 hp_path).length_le_card
  have hst_h := hwalk p hp_pos; rw [hinv.height_source, hinv.height_sink] at hst_h; omega

/-- Maximum `TauCeti.Flow` produced constructively by `prSolve`. -/
noncomputable def prSolveFlow (hN : 2 ≤ N) (cap : Fin N → Fin N → ℝ) {s t : Fin N}
    (hst : s ≠ t) (hcap : ∀ u v, 0 ≤ cap u v) : TauCeti.Flow (prUnitCap cap) s t :=
  prToTauCetiFlow cap s t (prSolve cap s t) (prRun_isPRInvariant hst hcap _)
    (prSolve_terminated hN hst hcap) hst

/-- The `TauCeti.Flow` returned by `prSolveFlow` is a maximum `s`–`t` flow. -/
theorem prSolveFlow_isMaximum (hN : 2 ≤ N) (cap : Fin N → Fin N → ℝ) {s t : Fin N}
    (hst : s ≠ t) (hcap : ∀ u v, 0 ≤ cap u v) : (prSolveFlow hN cap hst hcap).IsMaximum :=
  prToTauCetiFlow_isMaximum cap s t (prSolve cap s t) (prRun_isPRInvariant hst hcap _)
    (prSolve_terminated hN hst hcap) hst
end TauCetiFlow

/-! ### 6. Bipartite supply--demand coupling solver via push--relabel -/

section BipartiteCouplingSolver

/-- Left-side vertex `2 + i` in the `(n + m + 2)`-vertex coupling network. -/
def coupLeft (n m : ℕ) (i : Fin n) : Fin (n + m + 2) := ⟨2 + i.val, by omega⟩
/-- Right-side vertex `2 + n + j` in the `(n + m + 2)`-vertex coupling network. -/
def coupRight (n m : ℕ) (j : Fin m) : Fin (n + m + 2) := ⟨2 + n + j.val, by omega⟩

/-- Auxiliary flow/capacity matrix on the `(n + m + 2)`-vertex bipartite coupling network. -/
def coupFlowMat {n m : ℕ} (w₁ : Fin n → ℝ) (w₂ : Fin m → ℝ)
    (mat : Fin n → Fin m → ℝ) (u v : Fin (n + m + 2)) : ℝ :=
  if u.val = 0 then if hv : 2 ≤ v.val ∧ v.val < 2 + n then w₁ ⟨v.val - 2, by omega⟩ else 0
  else if hu : 2 ≤ u.val ∧ u.val < 2 + n then
    if hv : 2 + n ≤ v.val then mat ⟨u.val - 2, by omega⟩ ⟨v.val - (2 + n), by omega⟩ else 0
  else if hu' : 2 + n ≤ u.val then if v.val = 1 then w₂ ⟨u.val - (2 + n), by omega⟩ else 0 else 0

/-- Edge capacity matrix on `Fin (n + m + 2)` encoding bipartite edge-supported coupling of
marginals `w₁ : Fin n → ℝ` and `w₂ : Fin m → ℝ` along `R : Fin n → Fin m → Prop`. -/
noncomputable def coupCap {n m : ℕ} (R : Fin n → Fin m → Prop) (w₁ : Fin n → ℝ)
    (w₂ : Fin m → ℝ) (u v : Fin (n + m + 2)) : ℝ :=
  let _ : DecidableRel R := fun _ _ ↦ Classical.propDecidable _
  coupFlowMat w₁ w₂ (fun i j ↦ if R i j then (∑ x : Fin n, w₁ x) + (∑ y : Fin m, w₂ y) else 0) u v
private lemma fin_one_val (n m : ℕ) : (1 : Fin (n + m + 2)).val = 1 := by simp
private lemma fin_zero_ne_one (n m : ℕ) : (0 : Fin (n + m + 2)) ≠ 1 := by simp
private lemma coupLeft_ne_zero {n m : ℕ} (i : Fin n) : coupLeft n m i ≠ 0 :=
  Fin.ne_of_val_ne (by simp only [coupLeft, Fin.val_zero]; omega)
private lemma coupLeft_ne_one {n m : ℕ} (i : Fin n) : coupLeft n m i ≠ 1 :=
  Fin.ne_of_val_ne (by simp only [coupLeft, fin_one_val]; omega)
private lemma coupRight_ne_zero {n m : ℕ} (j : Fin m) : coupRight n m j ≠ 0 :=
  Fin.ne_of_val_ne (by simp only [coupRight, Fin.val_zero]; omega)
private lemma coupRight_ne_one {n m : ℕ} (j : Fin m) : coupRight n m j ≠ 1 :=
  Fin.ne_of_val_ne (by simp only [coupRight, fin_one_val]; omega)
private lemma coupLeft_ne_coupRight {n m : ℕ} (i : Fin n) (j : Fin m) :
    coupLeft n m i ≠ coupRight n m j := Fin.ne_of_val_ne (by simp only [coupLeft, coupRight]; omega)
private lemma coupLeft_inj {n m : ℕ} {i₁ i₂ : Fin n} (h : coupLeft n m i₁ = coupLeft n m i₂) :
    i₁ = i₂ := Fin.ext (by have := congrArg Fin.val h; simp only [coupLeft] at this; omega)
private lemma coupRight_inj {n m : ℕ} {j₁ j₂ : Fin m}
    (h : coupRight n m j₁ = coupRight n m j₂) : j₁ = j₂ :=
  Fin.ext (by have := congrArg Fin.val h; simp only [coupRight] at this; omega)
private lemma coupFlowMat_source_left {n m : ℕ} (w₁ : Fin n → ℝ) (w₂ : Fin m → ℝ)
    (mat : Fin n → Fin m → ℝ) (i : Fin n) : coupFlowMat w₁ w₂ mat 0 (coupLeft n m i) = w₁ i := by
  have hv : 2 ≤ 2 + i.val ∧ 2 + i.val < 2 + n := ⟨by omega, by omega⟩
  dsimp only [coupFlowMat, coupLeft]
  simp only [Fin.val_zero, ↓reduceIte, hv, and_self, ↓reduceDIte]; congr 1; exact Fin.ext (by simp)
private lemma coupFlowMat_left_right {n m : ℕ} (w₁ : Fin n → ℝ) (w₂ : Fin m → ℝ)
    (mat : Fin n → Fin m → ℝ) (i : Fin n) (j : Fin m) :
    coupFlowMat w₁ w₂ mat (coupLeft n m i) (coupRight n m j) = mat i j := by
  have hu : 2 ≤ 2 + i.val ∧ 2 + i.val < 2 + n := ⟨by omega, by omega⟩
  dsimp only [coupFlowMat, coupLeft, coupRight]
  simp only [show ¬ (2 + i.val = 0) by omega, ↓reduceIte, hu, and_self, ↓reduceDIte,
    show 2 + n ≤ 2 + n + j.val by omega]; congr 1 <;> exact Fin.ext (by simp)
private lemma coupFlowMat_right_sink {n m : ℕ} (w₁ : Fin n → ℝ) (w₂ : Fin m → ℝ)
    (mat : Fin n → Fin m → ℝ) (j : Fin m) :
    coupFlowMat w₁ w₂ mat (coupRight n m j) 1 = w₂ j := by
  dsimp only [coupFlowMat, coupRight]
  simp only [show ¬ (2 + n + j.val = 0) by omega, ↓reduceIte,
    show ¬ (2 ≤ 2 + n + j.val ∧ 2 + n + j.val < 2 + n) by omega, ↓reduceDIte,
    show 2 + n ≤ 2 + n + j.val by omega, fin_one_val]; congr 1; exact Fin.ext (by simp)
private lemma coupFlowMat_eq_zero_of_not {n m : ℕ} (w₁ : Fin n → ℝ) (w₂ : Fin m → ℝ)
    (mat : Fin n → Fin m → ℝ) {u v : Fin (n + m + 2)} (h1 : ¬ (u = 0 ∧ ∃ i, v = coupLeft n m i))
    (h2 : ¬ ∃ i j, u = coupLeft n m i ∧ v = coupRight n m j)
    (h3 : ¬ (v = 1 ∧ ∃ j, u = coupRight n m j)) : coupFlowMat w₁ w₂ mat u v = 0 := by
  dsimp only [coupFlowMat]; split_ifs with hu0 hv hu hvr hu' hv1 <;> try rfl
  · exact absurd ⟨Fin.ext hu0, ⟨v.val - 2, by omega⟩, Fin.ext (by simp [coupLeft]; omega)⟩ h1
  · exact absurd ⟨⟨u.val - 2, by omega⟩, ⟨v.val - (2 + n), by omega⟩,
      Fin.ext (by simp [coupLeft]; omega), Fin.ext (by simp [coupRight]; omega)⟩ h2
  · exact absurd ⟨Fin.ext (by rw [hv1, fin_one_val]), ⟨u.val - (2 + n), by omega⟩,
      Fin.ext (by simp [coupRight]; omega)⟩ h3
private lemma coupFlowMat_nonneg {n m : ℕ} {w₁ : Fin n → ℝ} {w₂ : Fin m → ℝ}
    {mat : Fin n → Fin m → ℝ} (hw₁ : ∀ i, 0 ≤ w₁ i) (hw₂ : ∀ j, 0 ≤ w₂ j)
    (hmat : ∀ i j, 0 ≤ mat i j) (u v : Fin (n + m + 2)) : 0 ≤ coupFlowMat w₁ w₂ mat u v := by
  dsimp only [coupFlowMat]; split_ifs <;>
    first | exact hw₁ _ | exact hmat _ _ | exact hw₂ _ | exact le_rfl
private lemma coupCap_nonneg {n m : ℕ} (R : Fin n → Fin m → Prop) {w₁ : Fin n → ℝ}
    {w₂ : Fin m → ℝ} (hw₁ : ∀ i, 0 ≤ w₁ i) (hw₂ : ∀ j, 0 ≤ w₂ j)
    (u v : Fin (n + m + 2)) : 0 ≤ coupCap R w₁ w₂ u v := by
  classical
  dsimp only [coupCap]; refine coupFlowMat_nonneg hw₁ hw₂ (fun i j ↦ ?_) u v
  split_ifs <;> [exact add_nonneg (Finset.sum_nonneg fun x _ ↦ hw₁ x)
    (Finset.sum_nonneg fun y _ ↦ hw₂ y); exact le_rfl]
private lemma sum_fin_coupLeft {n m : ℕ} (g : Fin (n + m + 2) → ℝ)
    (hg : ∀ u, (∀ i, u ≠ coupLeft n m i) → g u = 0) :
    ∑ u : Fin (n + m + 2), g u = ∑ i : Fin n, g (coupLeft n m i) := by
  rw [← Finset.sum_image (f := g) (g := coupLeft n m) (s := Finset.univ) fun _ _ _ _ h ↦
    coupLeft_inj h]
  exact (Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦
    hg u fun i hi ↦ hu (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi.symm⟩)).symm
private lemma sum_fin_coupRight {n m : ℕ} (g : Fin (n + m + 2) → ℝ)
    (hg : ∀ u, (∀ j, u ≠ coupRight n m j) → g u = 0) :
    ∑ u : Fin (n + m + 2), g u = ∑ j : Fin m, g (coupRight n m j) := by
  rw [← Finset.sum_image (f := g) (g := coupRight n m) (s := Finset.univ) fun _ _ _ _ h ↦
    coupRight_inj h]
  exact (Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦
    hg u fun j hj ↦ hu (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj.symm⟩)).symm
private lemma flow_eq_zero_of_cap_zero {N : ℕ} {cap : Fin N → Fin N → ℝ} {s t : Fin N}
    {st : PRState N} (h : IsPRInvariant cap s t st) {u v : Fin N} (hc : cap u v = 0) :
    st.flow u v = 0 := le_antisymm (hc ▸ h.flow_le_cap u v) (h.flow_nonneg u v)

/-- Push--relabel terminal state for the bipartite coupling network `(R, w₁, w₂)`. -/
noncomputable def checkCoupState {n m : ℕ} (R : Fin n → Fin m → Prop) (w₁ : Fin n → ℝ)
    (w₂ : Fin m → ℝ) : PRState (n + m + 2) := prSolve (coupCap R w₁ w₂) 0 1
/-- Extracted `Fin n → Fin m → ℝ` coupling matrix from `checkCoupState`. -/
noncomputable def checkCoupMatrix {n m : ℕ} (R : Fin n → Fin m → Prop) (w₁ : Fin n → ℝ)
    (w₂ : Fin m → ℝ) : Fin n → Fin m → ℝ :=
  fun i j ↦ (checkCoupState R w₁ w₂).flow (coupLeft n m i) (coupRight n m j)
/-- Constructive push--relabel decision procedure for bipartite edge-supported couplings. -/
noncomputable def checkCoup {n m : ℕ} (R : Fin n → Fin m → Prop) (w₁ : Fin n → ℝ)
    (w₂ : Fin m → ℝ) : Option (Fin n → Fin m → ℝ) :=
  let _ : DecidablePred (fun x : ℝ ↦ x = 0) := fun _ ↦ Classical.propDecidable _
  if (∀ i, 0 ≤ w₁ i) ∧ (∀ j, 0 ≤ w₂ j) ∧ (∑ i : Fin n, w₁ i = ∑ j : Fin m, w₂ j) ∧
      prExcess (checkCoupState R w₁ w₂).flow 1 = ∑ i : Fin n, w₁ i then
    some (checkCoupMatrix R w₁ w₂)
  else none
private lemma coupFlow_excess_summary {n m : ℕ} (f : Fin (n + m + 2) → Fin (n + m + 2) → ℝ)
    (hz : ∀ {u v}, (¬ (u = 0 ∧ ∃ i, v = coupLeft n m i)) →
      (¬ ∃ i j, u = coupLeft n m i ∧ v = coupRight n m j) →
      (¬ (v = 1 ∧ ∃ j, u = coupRight n m j)) → f u v = 0) :
    (∑ u, f u 0 = 0) ∧ (∑ v, f 0 v = ∑ i, f 0 (coupLeft n m i)) ∧ (∑ v, f 1 v = 0) ∧
    (∑ u, f u 1 = ∑ j, f (coupRight n m j) 1) ∧ (∀ i, prExcess f (coupLeft n m i) =
      f 0 (coupLeft n m i) - ∑ j, f (coupLeft n m i) (coupRight n m j)) ∧
    (∀ j, prExcess f (coupRight n m j) =
      ∑ i, f (coupLeft n m i) (coupRight n m j) - f (coupRight n m j) 1) ∧
    (∀ v, v ≠ 0 → v ≠ 1 → (∀ i, v ≠ coupLeft n m i) → (∀ j, v ≠ coupRight n m j) →
      prExcess f v = 0) := by
  have hst := fin_zero_ne_one n m
  refine ⟨Finset.sum_eq_zero fun u _ ↦ hz (fun ⟨_, i, h⟩ ↦ coupLeft_ne_zero i h.symm)
      (fun ⟨_, j, _, h⟩ ↦ coupRight_ne_zero j h.symm) (fun ⟨h, _⟩ ↦ hst h),
    sum_fin_coupLeft _ (fun v hv ↦ hz (fun ⟨_, i, hi⟩ ↦ hv i hi) (fun ⟨i, _, hi, _⟩ ↦
      coupLeft_ne_zero i hi.symm) (fun ⟨_, j, hj⟩ ↦ coupRight_ne_zero j hj.symm)),
    Finset.sum_eq_zero (fun v _ ↦ hz (fun ⟨h0, _⟩ ↦ hst h0.symm) (fun ⟨i, _, hi, _⟩ ↦
      coupLeft_ne_one i hi.symm) (fun ⟨_, j, hj⟩ ↦ coupRight_ne_one j hj.symm)),
    sum_fin_coupRight _ (fun u hu ↦ hz (fun ⟨_, i, hi⟩ ↦ coupLeft_ne_one i hi.symm)
      (fun ⟨_, j, _, hj⟩ ↦ coupRight_ne_one j hj.symm) (fun ⟨_, j, hj⟩ ↦ hu j hj)),
    fun i ↦ by rw [prExcess_def, Finset.sum_eq_single 0 (fun u _ hu ↦ hz (fun ⟨h0, _⟩ ↦ hu h0)
      (fun ⟨_, j, _, hj⟩ ↦ coupLeft_ne_coupRight i j hj) (fun ⟨h1, _⟩ ↦ coupLeft_ne_one i h1))
      (by simp), sum_fin_coupRight _ (fun w hw ↦ hz (fun ⟨h0, _⟩ ↦ coupLeft_ne_zero i h0)
        (fun ⟨_, j, _, hj⟩ ↦ hw j hj) (fun ⟨_, j, hj⟩ ↦ coupLeft_ne_coupRight i j hj))],
    fun j ↦ by rw [prExcess_def, sum_fin_coupLeft _ (fun u hu ↦ hz (fun ⟨_, i, hi⟩ ↦
      coupLeft_ne_coupRight i j hi.symm) (fun ⟨i, _, hi, _⟩ ↦ hu i hi) (fun ⟨h1, _⟩ ↦
      coupRight_ne_one j h1)), Finset.sum_eq_single 1 (fun w _ hw ↦ hz (fun ⟨h0, _⟩ ↦
      coupRight_ne_zero j h0) (fun ⟨i, _, hi, _⟩ ↦ coupLeft_ne_coupRight i j hi.symm)
      (fun ⟨h1, _⟩ ↦ hw h1)) (by simp)],
    fun v hv0 hv1 hvL hvR ↦ by rw [prExcess_def, Finset.sum_eq_zero (fun u _ ↦ hz (fun ⟨_, i, hi⟩ ↦
      hvL i hi) (fun ⟨_, j, _, hj⟩ ↦ hvR j hj) (fun ⟨h1, _⟩ ↦ hv1 h1)), Finset.sum_eq_zero
      (fun w _ ↦ hz (fun ⟨h0, _⟩ ↦ hv0 h0) (fun ⟨i, _, hi, _⟩ ↦ hvL i hi) (fun ⟨_, j, hj⟩ ↦
      hvR j hj)), sub_zero]⟩
private lemma checkCoupState_summary {n m : ℕ} (R : Fin n → Fin m → Prop)
    {w₁ : Fin n → ℝ} {w₂ : Fin m → ℝ} (hw₁ : ∀ i, 0 ≤ w₁ i) (hw₂ : ∀ j, 0 ≤ w₂ j) :
    let st := checkCoupState R w₁ w₂; (∀ i j, 0 ≤ st.flow (coupLeft n m i) (coupRight n m j)) ∧
    (∀ i j, ¬ R i j → st.flow (coupLeft n m i) (coupRight n m j) = 0) ∧
    (∀ i, st.flow 0 (coupLeft n m i) ≤ w₁ i) ∧ (∀ j, st.flow (coupRight n m j) 1 ≤ w₂ j) ∧
    prExcess st.flow 1 = ∑ i : Fin n, st.flow 0 (coupLeft n m i) ∧
    prExcess st.flow 1 = ∑ j : Fin m, st.flow (coupRight n m j) 1 ∧
    (∀ i, st.flow 0 (coupLeft n m i) = ∑ j : Fin m, st.flow (coupLeft n m i) (coupRight n m j)) ∧
    (∀ j, ∑ i : Fin n, st.flow (coupLeft n m i) (coupRight n m j) =
      st.flow (coupRight n m j) 1) := by
  classical
  have hst := fin_zero_ne_one n m; have hcap := coupCap_nonneg R hw₁ hw₂
  have hinv := prRun_isPRInvariant hst hcap (10 * (n + m + 2) ^ 3)
  have hterm := prSolve_terminated (by omega : 2 ≤ n + m + 2) hst hcap
  change (checkCoupState R w₁ w₂).idx = (checkCoupState R w₁ w₂).activeList.length at hterm
  let st := checkCoupState R w₁ w₂
  obtain ⟨hin0, hout0, hout1, hin1, hexL, hexR, _⟩ := coupFlow_excess_summary st.flow fun h1 h2 h3 ↦
    flow_eq_zero_of_cap_zero hinv (by
      dsimp only [coupCap]; exact coupFlowMat_eq_zero_of_not _ _ _ h1 h2 h3)
  have hcons : ∀ v, v ≠ 0 → v ≠ 1 → prExcess st.flow v = 0 := fun v hv0 hv1 ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ((hinv.activeList_mem v).2 ⟨hv0, hv1⟩)
    exact hinv.excess_prefix_eq_zero (hterm ▸ hk)
  have htot := sum_prExcess st.flow
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + m + 2))),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hst.symm, Finset.mem_univ _⟩),
    Finset.sum_eq_zero (fun v hv ↦ hcons v (Finset.ne_of_mem_erase (Finset.mem_erase.1 hv).2)
      (Finset.ne_of_mem_erase hv)), add_zero] at htot
  refine ⟨fun _ _ ↦ hinv.flow_nonneg _ _, fun i j hR ↦ flow_eq_zero_of_cap_zero hinv (by
      dsimp only [coupCap]; rw [coupFlowMat_left_right]; simp only [hR, ↓reduceIte]),
    fun i ↦ (hinv.flow_le_cap _ _).trans_eq (by
      dsimp only [coupCap]; exact coupFlowMat_source_left _ _ _ i),
    fun j ↦ (hinv.flow_le_cap _ _).trans_eq (by
      dsimp only [coupCap]; exact coupFlowMat_right_sink _ _ _ j),
    by rw [prExcess_def, hin0, hout0, zero_sub] at htot; linarith,
    by rw [prExcess_def, hin1, hout1, sub_zero],
    fun i ↦ by have := hcons _ (coupLeft_ne_zero i) (coupLeft_ne_one i); rw [hexL] at this
               linarith,
    fun j ↦ by have := hcons _ (coupRight_ne_zero j) (coupRight_ne_one j); rw [hexR] at this
               linarith⟩
private lemma eq_of_le_sum_eq {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hle : ∀ x, a x ≤ b x) (hsum : ∑ x, b x = ∑ x, a x) (i : ι) : a i = b i := by
  have hs : ∑ x, (b x - a x) = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]
  linarith [(Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ sub_nonneg.mpr (hle x)).1 hs i
    (mem_univ i)]

/-- Soundness: whenever `checkCoup R w₁ w₂ = some mat`, `mat` is an `IsEdgeSupportedCoupling`. -/
theorem isEdgeSupportedCoupling_checkCoupMatrix {n m : ℕ} (R : Fin n → Fin m → Prop)
    (w₁ : Fin n → ℝ) (w₂ : Fin m → ℝ) {mat : Fin n → Fin m → ℝ}
    (h : checkCoup R w₁ w₂ = some mat) : TauCeti.IsEdgeSupportedCoupling R w₁ w₂ mat := by
  classical
  dsimp only [checkCoup] at h; split_ifs at h with hc; rcases hc with ⟨hw₁, hw₂, hsum, hex1⟩
  obtain rfl : checkCoupMatrix R w₁ w₂ = mat := Option.some.inj h
  obtain ⟨hnn, hsupp, hleL, hleR, hexL, hexR, hrow, hcol⟩ := checkCoupState_summary R hw₁ hw₂
  have hsatL := eq_of_le_sum_eq hleL (hexL.symm.trans hex1).symm
  have hsatR := eq_of_le_sum_eq hleR (hexR.symm.trans (hex1.trans hsum)).symm
  exact ⟨hnn, hsupp, fun i ↦ (hrow i).symm.trans (hsatL i), fun j ↦ (hcol j).trans (hsatR j)⟩

/-- Completeness and soundness: an edge-supported coupling of `w₁` and `w₂` along `R` exists if
and only if `checkCoup R w₁ w₂` returns `some _`. -/
theorem exists_isEdgeSupportedCoupling_iff_checkCoup {n m : ℕ} (R : Fin n → Fin m → Prop)
    (w₁ : Fin n → ℝ) (w₂ : Fin m → ℝ) :
    (∃ mat, TauCeti.IsEdgeSupportedCoupling R w₁ w₂ mat) ↔ (checkCoup R w₁ w₂).isSome := by
  classical
  refine ⟨?_, fun h ↦ let ⟨mat, hm⟩ := Option.isSome_iff_exists.1 h
    ⟨mat, isEdgeSupportedCoupling_checkCoupMatrix R w₁ w₂ hm⟩⟩
  rintro ⟨mat, hmat⟩
  have hw₁ : ∀ i, 0 ≤ w₁ i := fun i ↦ (hmat.2.2.1 i) ▸ Finset.sum_nonneg fun j _ ↦ hmat.1 i j
  have hw₂ : ∀ j, 0 ≤ w₂ j := fun j ↦ (hmat.2.2.2 j) ▸ Finset.sum_nonneg fun i _ ↦ hmat.1 i j
  have hsum_w : ∑ i : Fin n, w₁ i = ∑ j : Fin m, w₂ j := hmat.sum_left_eq_sum_right
  have hst := fin_zero_ne_one n m; have hcap := coupCap_nonneg R hw₁ hw₂
  let f₀ := coupFlowMat w₁ w₂ mat
  obtain ⟨_, _, hout1, hin1, hexL, hexR, hex0⟩ := coupFlow_excess_summary f₀
    (fun h1 h2 h3 ↦ coupFlowMat_eq_zero_of_not _ _ _ h1 h2 h3)
  have hex_sink : prExcess f₀ 1 = ∑ j : Fin m, w₂ j := by
    rw [prExcess_def, hin1, hout1, sub_zero]; simp [f₀, coupFlowMat_right_sink]
  let g : TauCeti.Flow (prUnitCap (coupCap R w₁ w₂)) 0 1 :=
    { toFun := fun u v _ ↦ f₀ u v
      mem_Icc := ⟨fun u v _ ↦ coupFlowMat_nonneg hw₁ hw₂ hmat.1 u v, fun u v _ ↦ by
        by_cases hu0 : u.val = 0
        · simp only [prUnitCap, f₀, coupCap, coupFlowMat, hu0, ↓reduceIte]
          split_ifs <;> exact le_rfl
        · by_cases hu : 2 ≤ u.val ∧ u.val < 2 + n
          · simp only [prUnitCap, f₀, coupCap, coupFlowMat, hu0, hu, ↓reduceIte, and_self,
              ↓reduceDIte]
            split_ifs with hvr hR
            · calc mat _ _ ≤ ∑ y : Fin m, mat _ y :=
                      Finset.single_le_sum (fun y _ ↦ hmat.1 _ y) (Finset.mem_univ _)
                  _ = w₁ _ := hmat.2.2.1 _
                  _ ≤ ∑ x : Fin n, w₁ x := Finset.single_le_sum (fun x _ ↦ hw₁ x) (mem_univ _)
                  _ ≤ _ := le_add_of_nonneg_right (Finset.sum_nonneg fun y _ ↦ hw₂ y)
            · rw [hmat.2.1 _ _ hR]
            · exact le_rfl
          · simp only [prUnitCap, f₀, coupCap, coupFlowMat, hu0, hu, ↓reduceIte, ↓reduceDIte]
            split_ifs <;> exact le_rfl⟩
      conserve := fun v hv0 hv1 ↦ by
        rw [excessAt_prUnitFlow]; by_cases hvL : ∃ i, v = coupLeft n m i
        · obtain ⟨i, rfl⟩ := hvL; rw [hexL]
          simp [f₀, coupFlowMat_source_left, coupFlowMat_left_right, hmat.2.2.1 i]
        · by_cases hvR : ∃ j, v = coupRight n m j
          · obtain ⟨j, rfl⟩ := hvR; rw [hexR]
            simp [f₀, coupFlowMat_right_sink, coupFlowMat_left_right, hmat.2.2.2 j]
          · exact hex0 v hv0 hv1 (fun i h ↦ hvL ⟨i, h⟩) (fun j h ↦ hvR ⟨j, h⟩)
      excessAt_sink_nonneg := by
        rw [excessAt_prUnitFlow, hex_sink]; exact Finset.sum_nonneg fun j _ ↦ hw₂ j }
  have hg_val : g.val = ∑ i : Fin n, w₁ i := by
    rw [TauCeti.BoundedFlow.val_def, excessAt_prUnitFlow]; exact hex_sink.trans hsum_w.symm
  have hmax := TauCeti.Flow.isMaximum_iff.1 (prSolveFlow_isMaximum (by omega : 2 ≤ n + m + 2)
    (coupCap R w₁ w₂) hst hcap) g
  have hval_eq : (prSolveFlow (by omega : 2 ≤ n + m + 2) (coupCap R w₁ w₂) hst hcap).val =
      prExcess (checkCoupState R w₁ w₂).flow 1 := prToTauCetiFlow_val _ _ _ _ _ _ _
  have hle := (checkCoupState_summary R hw₁ hw₂).2.2.2.2.1
  have hsumL : ∑ i : Fin n, (checkCoupState R w₁ w₂).flow 0 (coupLeft n m i) ≤ ∑ i : Fin n, w₁ i :=
    Finset.sum_le_sum fun i _ ↦ (checkCoupState_summary R hw₁ hw₂).2.2.1 i
  have hex1 : prExcess (checkCoupState R w₁ w₂).flow 1 = ∑ i : Fin n, w₁ i := by linarith
  simp [checkCoup, hw₁, hw₂, hsum_w, hex1]

/-- Transition-step bound for the bipartite coupling push--relabel solver `checkCoupState`. -/
theorem checkCoupState_ops_le {n m : ℕ} (R : Fin n → Fin m → Prop) {w₁ : Fin n → ℝ}
    {w₂ : Fin m → ℝ} (hw₁ : ∀ i, 0 ≤ w₁ i) (hw₂ : ∀ j, 0 ≤ w₂ j) :
    (checkCoupState R w₁ w₂).ops ≤ 82 * (max n m + 1) ^ 3 := by
  have hops :=
    prSolve_ops_le (by omega : 2 ≤ n + m + 2) (fin_zero_ne_one n m) (coupCap_nonneg R hw₁ hw₂)
  change (checkCoupState R w₁ w₂).ops ≤ 10 * (n + m + 2) ^ 3 + (n + m + 2) at hops
  let M := max n m
  have hle : n + m + 2 ≤ 2 * (M + 1) := by have := le_max_left n m; have := le_max_right n m; omega
  calc (checkCoupState R w₁ w₂).ops ≤ 10 * (n + m + 2) ^ 3 + (n + m + 2) := hops
    _ ≤ 10 * (2 * (M + 1)) ^ 3 + 2 * (M + 1) := by gcongr
    _ = 80 * (M + 1) ^ 3 + 2 * (M + 1) := by ring
    _ ≤ 80 * (M + 1) ^ 3 + 2 * (M + 1) ^ 3 := by
        gcongr; exact Nat.le_self_pow (by decide : 3 ≠ 0) (M + 1)
    _ = 82 * (M + 1) ^ 3 := by ring
end BipartiteCouplingSolver

/-! ### 7. Concrete `Fin 4` and `Fin 2 × Fin 2` witnesses -/

section Witnesses
private lemma sum_fin4 (g : Fin 4 → ℝ) : ∑ x : Fin 4, g x = g 0 + g 1 + g 2 + g 3 := by
  have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; ring
private lemma sum_fin2 (g : Fin 2 → ℝ) : ∑ x : Fin 2, g x = g 0 + g 1 := by
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_singleton]

/-- Concrete `4`-vertex capacity matrix with `s = 0`, `t = 3`, and maximum flow value `3`. -/
def fin4WitnessCap (u v : Fin 4) : ℝ :=
  if u = 0 ∧ v = 1 then 2 else if u = 0 ∧ v = 2 then 1 else if u = 1 ∧ v = 2 then 1
  else if u = 1 ∧ v = 3 then 1 else if u = 2 ∧ v = 3 then 2 else 0

/-- Concrete `4`-vertex capacity matrix nonnegativity. -/
theorem fin4WitnessCap_nonneg (u v : Fin 4) : 0 ≤ fin4WitnessCap u v := by
  dsimp only [fin4WitnessCap]; split_ifs <;> norm_num

/-- On `fin4WitnessCap`, `prSolveFlow` returns a max `0`–`3` flow of value `3` in `≤ 644` ops. -/
theorem fin4Witness_solve_eq :
    let f := prSolveFlow (by omega : 2 ≤ 4) fin4WitnessCap (by decide : (0 : Fin 4) ≠ 3)
      fin4WitnessCap_nonneg
    f.IsMaximum ∧ f.val = 3 ∧ (prSolve fin4WitnessCap 0 3).ops ≤ 644 := by
  intro f; have hmax : f.IsMaximum :=
    prSolveFlow_isMaximum (by omega) fin4WitnessCap (by decide) fin4WitnessCap_nonneg
  have hops : (prSolve fin4WitnessCap 0 3).ops ≤ 644 := (prSolve_ops_le (by omega : 2 ≤ 4)
    (by decide : (0 : Fin 4) ≠ 3) fin4WitnessCap_nonneg).trans (by norm_num)
  let g : TauCeti.Flow (prUnitCap fin4WitnessCap) 0 3 :=
    { toFun := fun u v _ ↦ fin4WitnessCap u v
      mem_Icc := ⟨fun u v _ ↦ fin4WitnessCap_nonneg u v, fun _ _ _ ↦ le_rfl⟩
      conserve := fun v _ _ ↦ by
        rcases (by fin_cases v <;> simp_all : v = 1 ∨ v = 2) with rfl | rfl <;>
          (rw [TauCeti.excessAt_def, sum_fin4, sum_fin4]; simp [fin4WitnessCap]; norm_num)
      excessAt_sink_nonneg := by
        rw [TauCeti.excessAt_def, sum_fin4, sum_fin4]; simp [fin4WitnessCap]; norm_num }
  have hg3 : g.val = 3 := by
    rw [TauCeti.BoundedFlow.val_def, TauCeti.excessAt_def, sum_fin4, sum_fin4]
    simp [g, fin4WitnessCap]; norm_num
  refine ⟨hmax, le_antisymm ?_ (hg3 ▸ TauCeti.Flow.isMaximum_iff.1 hmax g), hops⟩
  have hinv := prRun_isPRInvariant (by decide : (0 : Fin 4) ≠ 3) fin4WitnessCap_nonneg (10 * 4 ^ 3)
  have hterm :=
    prSolve_terminated (by omega : 2 ≤ 4) (by decide : (0 : Fin 4) ≠ 3) fin4WitnessCap_nonneg
  have hfval : f.val = prExcess (prRun fin4WitnessCap 0 3 (10 * 4 ^ 3)).flow 3 :=
    prToTauCetiFlow_val _ _ _ _ hinv hterm (by decide)
  have hx : ∀ v : Fin 4, v ≠ 0 → v ≠ 3 →
      prExcess (prRun fin4WitnessCap 0 3 (10 * 4 ^ 3)).flow v = 0 := fun v h0 h3 ↦ by
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 ((hinv.activeList_mem v).2 ⟨h0, h3⟩)
    rw [← heq]; exact hinv.excess_prefix_eq_zero (hterm ▸ hi)
  have htot := sum_prExcess (prRun fin4WitnessCap 0 3 (10 * 4 ^ 3)).flow
  rw [sum_fin4, hx 1 (by decide) (by decide), hx 2 (by decide) (by decide), prExcess_def,
    sum_fin4, sum_fin4] at htot
  have hc01 := (hinv.flow_le_cap 0 1).trans_eq (by simp [fin4WitnessCap] : fin4WitnessCap 0 1 = 2)
  have hc02 := (hinv.flow_le_cap 0 2).trans_eq (by simp [fin4WitnessCap] : fin4WitnessCap 0 2 = 1)
  have hc00 := (hinv.flow_le_cap 0 0).trans_eq (by simp [fin4WitnessCap] : fin4WitnessCap 0 0 = 0)
  have hc03 := (hinv.flow_le_cap 0 3).trans_eq (by simp [fin4WitnessCap] : fin4WitnessCap 0 3 = 0)
  have hn0 := hinv.flow_nonneg 0 0; have hn1 := hinv.flow_nonneg 1 0
  have hn2 := hinv.flow_nonneg 2 0; have hn3 := hinv.flow_nonneg 3 0
  rw [hfval]; linarith

/-- Concrete `2`-element left marginal `(2, 1)`. -/
def fin2W1 : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 2 else 1
/-- Concrete `2`-element right marginal `(1, 2)`. -/
def fin2W2 : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 1 else 2

/-- Concrete `2 × 2` feasible bipartite coupling witness (`w₁ = (2, 1)`, `w₂ = (1, 2)`). -/
theorem exists_fin2_feasible_checkCoup :
    (checkCoup (fun _ _ : Fin 2 ↦ True) fin2W1 fin2W2).isSome ∧
      ∃ mat, checkCoup (fun _ _ : Fin 2 ↦ True) fin2W1 fin2W2 = some mat ∧
        TauCeti.IsEdgeSupportedCoupling (fun _ _ : Fin 2 ↦ True) fin2W1 fin2W2 mat := by
  let mat₀ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i.val = 0 then 1 else if j.val = 0 then 0 else 1
  have hmat₀ : TauCeti.IsEdgeSupportedCoupling (fun _ _ : Fin 2 ↦ True) fin2W1 fin2W2 mat₀ :=
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [mat₀], fun i j h ↦ (h trivial).elim,
      fun i ↦ by fin_cases i <;> (rw [sum_fin2]; norm_num [fin2W1, mat₀]),
      fun j ↦ by fin_cases j <;> (rw [sum_fin2]; norm_num [fin2W2, mat₀])⟩
  have hsome := (exists_isEdgeSupportedCoupling_iff_checkCoup _ _ _).1 ⟨mat₀, hmat₀⟩
  obtain ⟨mat, hm⟩ := Option.isSome_iff_exists.1 hsome
  exact ⟨hsome, mat, hm, isEdgeSupportedCoupling_checkCoupMatrix _ _ _ hm⟩

/-- Concrete `2 × 2` infeasible bipartite coupling witness (`(0, 1)` forbidden). -/
theorem exists_fin2_infeasible_checkCoup :
    checkCoup (fun i j : Fin 2 ↦ ¬ (i = 0 ∧ j = 1)) fin2W1 fin2W2 = none := by
  rw [← Option.not_isSome_iff_eq_none, ← exists_isEdgeSupportedCoupling_iff_checkCoup]
  rintro ⟨mat, hnn, hsupp, hrow, hcol⟩
  have hz01 : mat 0 1 = 0 := hsupp 0 1 (fun h ↦ h ⟨rfl, rfl⟩)
  have hr0 := hrow 0; have hc0 := hcol 0; have hn10 := hnn 1 0
  rw [sum_fin2] at hr0 hc0; norm_num [fin2W1, fin2W2] at hr0 hc0; linarith
end Witnesses
end Combinatorics.Network
