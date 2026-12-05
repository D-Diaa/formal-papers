module

public import PaperLib.Optimization.Combinatorial.VehicleRouting.Basic

import Mathlib.Data.Fin.VecNotation

/-!
# Requester-Group Coupling, Route Shortcutting, and Post-Processing Surgery

Group-penalized pickup-and-delivery routing, local-search cardinality obstructions for all-or-none
requester coupling, transitive chain and arc-sum shortcutting, arrival-load recomputation, and
objective-preserving post-processing surgery for partially served requester groups over general
request sets `R`, vehicle fleets `K`, requester sets `U`, and ordered time domains `τ`.

## Main definitions

- **Requester groups and service indicators**: `PaperLib.VehicleRouting.requesterSet`,
  `PaperLib.VehicleRouting.IsGroupCoupled`, `PaperLib.VehicleRouting.unservedGroupPenalty`, and
  `PaperLib.VehicleRouting.servedPred`.
- **Shortcut closure, request removal, and load recomputation**:
  `PaperLib.VehicleRouting.HasShortcutClosure`, `PaperLib.VehicleRouting.keepNode`,
  `PaperLib.VehicleRouting.removeRequestsRoute`, `PaperLib.VehicleRouting.recomputeRouteLoad`,
  `PaperLib.VehicleRouting.recomputePlanLoad`, `PaperLib.VehicleRouting.removeRequestsPlan`,
  `PaperLib.VehicleRouting.hasUnservedGroupMember`, and
  `PaperLib.VehicleRouting.postProcessPartialPlan`.

## Main results

- **Requester coupling and pair-insertion obstruction**:
  `PaperLib.VehicleRouting.pairwiseDisjoint_requesterSet`,
  `PaperLib.VehicleRouting.sum_card_requesterSet`,
  `PaperLib.VehicleRouting.isGroupCoupled_iff_eq_of_groupOf_eq`,
  `PaperLib.VehicleRouting.isGroupCoupled_iff_lt`,
  `PaperLib.VehicleRouting.unservedGroupPenalty_le_card`,
  `PaperLib.VehicleRouting.card_unserved_le_unservedGroupPenalty`,
  `PaperLib.VehicleRouting.unservedGroupPenalty_eq_card_unserved_of_isGroupCoupled`,
  `PaperLib.VehicleRouting.eq_false_on_requesterSet_of_card_toggle_le_two`, and
  `PaperLib.VehicleRouting.not_exists_pair_toggle_of_three_le_card`.
- **Shortcut-closed digraphs, chain filtering, and route request removal**:
  `PaperLib.VehicleRouting.hasShortcutClosure_standardArcDigraph`,
  `PaperLib.VehicleRouting.HasShortcutClosure.hasBypassArcs`,
  `PaperLib.VehicleRouting.isChain_filter_of_trans`,
  `PaperLib.VehicleRouting.isChain_filter_of_trans_on`,
  `PaperLib.VehicleRouting.pathArcSum_sublist_le`,
  `PaperLib.VehicleRouting.pathArcSum_filter_le`,
  `PaperLib.VehicleRouting.head?_removeRequestsRoute_of_startDepot`,
  `PaperLib.VehicleRouting.getLast?_removeRequestsRoute_of_endDepot`, and
  `PaperLib.VehicleRouting.idxOf_removeRequestsRoute_lt_of_idxOf_lt`.
- **Arrival-load recomputation and request-removal feasibility**:
  `PaperLib.VehicleRouting.eq_recomputeRouteLoad_of_isLoadFeasibleRoute`,
  `PaperLib.VehicleRouting.isChain_recomputeRouteLoad_of_nodup`,
  `PaperLib.VehicleRouting.recomputeRouteLoad_removeRequestsRoute_bounds`,
  `PaperLib.VehicleRouting.isTimeFeasibleRoute_removeRequestsRoute`,
  `PaperLib.VehicleRouting.isLoadFeasibleRoute_removeRequestsPlan`,
  `PaperLib.VehicleRouting.isPathFeasible_removeRequestsPlan`,
  `PaperLib.VehicleRouting.routeDuration_sublist_le`,
  `PaperLib.VehicleRouting.routeDuration_removeRequestsRoute_le`, and
  `PaperLib.VehicleRouting.totalRouteDuration_removeRequestsPlan_le`.
- **Partial-group post-processing surgery and triangle-inequality sharpness**:
  `PaperLib.VehicleRouting.isPathFeasible_postProcessPartialPlan`,
  `PaperLib.VehicleRouting.isGroupCoupled_postProcessPartialPlan`,
  `PaperLib.VehicleRouting.unservedGroupPenalty_postProcessPartialPlan_eq`,
  `PaperLib.VehicleRouting.card_unserved_postProcessPartialPlan_eq`,
  `PaperLib.VehicleRouting.totalRouteDuration_postProcessPartialPlan_le`, and
  `PaperLib.VehicleRouting.exists_removeRequests_infeasible_without_triangle`.

## References

- Gerardo Berbeglia, Jean-François Cordeau, Irina Gribkovskaia, and Gilbert Laporte, *Static
  pickup and delivery problems: a classification scheme and survey*, TOP 15 (2007), 1–31,
  DOI `10.1007/s11750-007-0009-0`.
- Paolo Toth and Daniele Vigo, *Models, relaxations and exact approaches for the capacitated
  vehicle routing problem*, Discrete Applied Mathematics 123 (2002), 487–512,
  DOI `10.1016/s0166-218x(01)00351-1`.
-/

public section

namespace PaperLib.VehicleRouting

/-! ### Requester fibers, all-or-none coupling, group penalty, and pair-toggle obstruction -/

section RequesterCoupling
variable {R U : Type*} [Fintype R] [DecidableEq U]

/-- Fiber `{r : R | groupOf r = u}` of requests submitted by requester `u : U`. -/
@[expose] def requesterSet (groupOf : R → U) (u : U) : Finset R :=
  Finset.univ.filter fun r ↦ groupOf r = u

lemma requesterSet_def (groupOf : R → U) (u : U) :
    requesterSet groupOf u = Finset.univ.filter fun r ↦ groupOf r = u := rfl

@[simp, grind =] lemma mem_requesterSet_iff {groupOf : R → U} {u : U} {r : R} :
    r ∈ requesterSet groupOf u ↔ groupOf r = u := by simp [requesterSet]

/-- Distinct requesters have disjoint request fibers `requesterSet groupOf u`. -/
theorem pairwiseDisjoint_requesterSet (groupOf : R → U) :
    (Set.univ : Set U).PairwiseDisjoint (requesterSet groupOf) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun _ hr₁ hr₂ ↦
    hne ((mem_requesterSet_iff.mp hr₁).symm.trans (mem_requesterSet_iff.mp hr₂))

private lemma card_filter_eq_sum_requesterSet [Fintype U] (groupOf : R → U)
    (p : R → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ∑ u : U, ((requesterSet groupOf u).filter p).card := by
  classical
  have hpart : Finset.univ.filter p =
      Finset.univ.biUnion fun u ↦ (requesterSet groupOf u).filter p := by ext r; simp
  have hdisj : ((Finset.univ : Finset U) : Set U).PairwiseDisjoint
      (fun u ↦ (requesterSet groupOf u).filter p) := fun u₁ _ u₂ _ hne ↦
    (pairwiseDisjoint_requesterSet groupOf (Set.mem_univ u₁) (Set.mem_univ u₂) hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hpart, Finset.card_biUnion hdisj]

/-- The requester fibers `requesterSet groupOf u` partition `R`, so their cardinalities sum to
`Fintype.card R`. -/
theorem sum_card_requesterSet [Fintype U] (groupOf : R → U) :
    ∑ u : U, (requesterSet groupOf u).card = Fintype.card R := by
  simpa using (card_filter_eq_sum_requesterSet groupOf (fun _ ↦ True)).symm

/-- All-or-none requester coupling: within each requester fiber `requesterSet groupOf u`, every
pair of requests shares the same Boolean service status `served`. -/
@[expose] def IsGroupCoupled (groupOf : R → U) (served : R → Bool) : Prop :=
  ∀ u : U, ∀ r₁ ∈ requesterSet groupOf u, ∀ r₂ ∈ requesterSet groupOf u, served r₁ = served r₂

lemma isGroupCoupled_def (groupOf : R → U) (served : R → Bool) : IsGroupCoupled groupOf served =
    (∀ u : U, ∀ r₁ ∈ requesterSet groupOf u, ∀ r₂ ∈ requesterSet groupOf u,
      served r₁ = served r₂) := rfl

@[grind =] lemma isGroupCoupled_iff (groupOf : R → U) (served : R → Bool) :
    IsGroupCoupled groupOf served ↔ ∀ u : U, ∀ r₁ ∈ requesterSet groupOf u,
      ∀ r₂ ∈ requesterSet groupOf u, served r₁ = served r₂ := Iff.rfl

/-- Fiberwise characterization of `IsGroupCoupled`: requests in the same group have equal `served`
values. -/
theorem isGroupCoupled_iff_eq_of_groupOf_eq (groupOf : R → U) (served : R → Bool) :
    IsGroupCoupled groupOf served ↔ ∀ r₁ r₂ : R, groupOf r₁ = groupOf r₂ → served r₁ = served r₂ :=
  ⟨fun h r₁ r₂ hEq ↦ h (groupOf r₂) r₁ (mem_requesterSet_iff.mpr hEq) r₂
    (mem_requesterSet_iff.mpr rfl),
   fun h _ r₁ hr₁ r₂ hr₂ ↦ h r₁ r₂
    ((mem_requesterSet_iff.mp hr₁).trans (mem_requesterSet_iff.mp hr₂).symm)⟩

/-- Over `Fin n`, `IsGroupCoupled` is equivalent to the strictly ordered pairwise equations
`served i = served j` for `i, j ∈ requesterSet groupOf u` with `i < j`. -/
theorem isGroupCoupled_iff_lt {n : ℕ} (groupOf : Fin n → U) (served : Fin n → Bool) :
    IsGroupCoupled groupOf served ↔ ∀ u : U, ∀ i ∈ requesterSet groupOf u,
      ∀ j ∈ requesterSet groupOf u, i < j → served i = served j := by
  refine ⟨fun h u i hi j hj _ ↦ h u i hi j hj, fun h u i hi j hj ↦ ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact h u i hi j hj hij
  · rfl
  · exact (h u j hj i hi hji).symm

/-- Group-penalized unserved-request objective: each requester `u : U` incurs penalty
`(requesterSet groupOf u).card` if any request in `requesterSet groupOf u` is unserved, and `0`
otherwise. -/
@[expose] def unservedGroupPenalty [Fintype U] (groupOf : R → U) (served : R → Bool) : ℕ :=
  ∑ u : U, (requesterSet groupOf u).card *
    if ∃ r ∈ requesterSet groupOf u, served r = false then 1 else 0

lemma unservedGroupPenalty_def [Fintype U] (groupOf : R → U) (served : R → Bool) :
    unservedGroupPenalty groupOf served = ∑ u : U, (requesterSet groupOf u).card *
      if ∃ r ∈ requesterSet groupOf u, served r = false then 1 else 0 := rfl

/-- `unservedGroupPenalty` never exceeds the total number of requests `Fintype.card R`. -/
theorem unservedGroupPenalty_le_card [Fintype U] (groupOf : R → U) (served : R → Bool) :
    unservedGroupPenalty groupOf served ≤ Fintype.card R :=
  (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega).trans_eq (sum_card_requesterSet groupOf)

/-- The number of individually unserved requests is always bounded above by
`unservedGroupPenalty groupOf served`. -/
theorem card_unserved_le_unservedGroupPenalty [Fintype U] (groupOf : R → U) (served : R → Bool) :
    (Finset.univ.filter fun r ↦ served r = false).card ≤ unservedGroupPenalty groupOf served := by
  rw [card_filter_eq_sum_requesterSet groupOf, unservedGroupPenalty_def]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  split_ifs with hex
  · simpa using Finset.card_filter_le (requesterSet groupOf u) (fun r ↦ served r = false)
  · push Not at hex; simp [Finset.filter_eq_empty_iff.mpr hex]

/-- Under `IsGroupCoupled groupOf served`, the group penalty `unservedGroupPenalty groupOf served`
coincides with the count of individually unserved requests. -/
theorem unservedGroupPenalty_eq_card_unserved_of_isGroupCoupled [Fintype U]
    {groupOf : R → U} {served : R → Bool} (hc : IsGroupCoupled groupOf served) :
    unservedGroupPenalty groupOf served =
      (Finset.univ.filter fun r ↦ served r = false).card := by
  rw [card_filter_eq_sum_requesterSet groupOf, unservedGroupPenalty_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs with hex
  · rcases hex with ⟨r₀, hr₀, hfalse⟩
    simp [Finset.filter_eq_self.mpr fun r hr ↦ (hc u r hr r₀ hr₀).trans hfalse]
  · push Not at hex; simp [Finset.filter_eq_empty_iff.mpr hex]

/-- If a requester fiber `requesterSet groupOf u` has size at least `3` and is completely unserved
under `old`, then any `IsGroupCoupled` status vector `new` differing from `old` on at most `2`
requests must leave every request in `requesterSet groupOf u` unserved. -/
theorem eq_false_on_requesterSet_of_card_toggle_le_two {groupOf : R → U} {u : U}
    {old new : R → Bool} (hcard : 3 ≤ (requesterSet groupOf u).card)
    (hold : ∀ r ∈ requesterSet groupOf u, old r = false)
    (htoggle : (Finset.univ.filter fun r ↦ new r ≠ old r).card ≤ 2)
    (hc : IsGroupCoupled groupOf new) : ∀ r ∈ requesterSet groupOf u, new r = false := by
  intro r₀ hr₀
  cases hnew : new r₀ with
  | false => rfl
  | true =>
    have hsub : requesterSet groupOf u ⊆ Finset.univ.filter fun r ↦ new r ≠ old r := fun r hr ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hc u r hr r₀ hr₀, hnew, hold r hr]; decide
    have hle := Finset.card_le_card hsub; omega

/-- **Pair-insertion neighborhood obstruction**: for any requester `u` with
`3 ≤ (requesterSet groupOf u).card` whose requests are all initially unserved (`false`), no
neighborhood move modifying at most `2` request statuses can simultaneously activate a request in
`requesterSet groupOf u` and satisfy `IsGroupCoupled groupOf new`. -/
theorem not_exists_pair_toggle_of_three_le_card {groupOf : R → U} {u : U} {old : R → Bool}
    (hcard : 3 ≤ (requesterSet groupOf u).card)
    (hold : ∀ r ∈ requesterSet groupOf u, old r = false) :
    ¬ ∃ new : R → Bool, IsGroupCoupled groupOf new ∧
      (Finset.univ.filter fun r ↦ new r ≠ old r).card ≤ 2 ∧
      ∃ r ∈ requesterSet groupOf u, new r = true := fun ⟨_, hc, htoggle, r, hr, htrue⟩ ↦
  Bool.noConfusion
    (htrue.symm.trans (eq_false_on_requesterSet_of_card_toggle_le_two hcard hold htoggle hc r hr))

end RequesterCoupling

section ServedPred
variable {R K τ : Type*} [Fintype K] [DecidableEq R] [DecidableEq K]

/-- Boolean service indicator of request `r` in a `RoutePlan`, testing whether `Node.pickup r`
appears on at least one vehicle route. -/
@[expose] def servedPred (plan : RoutePlan R K τ) (r : R) : Bool :=
  decide (∃ k : K, .pickup r ∈ plan.routes k)

lemma servedPred_def (plan : RoutePlan R K τ) (r : R) :
    servedPred plan r = decide (∃ k : K, .pickup r ∈ plan.routes k) := rfl

@[grind =] lemma servedPred_eq_true_iff (plan : RoutePlan R K τ) (r : R) :
    servedPred plan r = true ↔ ∃ k : K, .pickup r ∈ plan.routes k := by simp [servedPred]

@[grind =] lemma servedPred_eq_false_iff (plan : RoutePlan R K τ) (r : R) :
    servedPred plan r = false ↔ ∀ k : K, .pickup r ∉ plan.routes k := by simp [servedPred]

end ServedPred

/-! ### Shortcut-closed digraphs, transitive chain filtering, and route request removal -/

section ShortcutDigraph
variable {R K : Type*}

/-- A routing digraph `G` is shortcut-closed when every pair of distinct nodes `u ≠ v` respecting
depot orientation (`¬ u.isEndDepot`, `¬ v.isStartDepot`) and same-vehicle depot matching forms a
directed arc `G.Adj u v`. -/
@[expose] def HasShortcutClosure (G : Digraph (Node R K)) : Prop :=
  ∀ ⦃u v : Node R K⦄, u ≠ v → ¬ u.isEndDepot → ¬ v.isStartDepot →
    (∀ k k', u = .startDepot k → v = .endDepot k' → k = k') → G.Adj u v

lemma hasShortcutClosure_def (G : Digraph (Node R K)) : HasShortcutClosure G =
    (∀ ⦃u v : Node R K⦄, u ≠ v → ¬ u.isEndDepot → ¬ v.isStartDepot →
      (∀ k k', u = .startDepot k → v = .endDepot k' → k = k') → G.Adj u v) := rfl

@[grind =] lemma hasShortcutClosure_iff (G : Digraph (Node R K)) :
    HasShortcutClosure G ↔ ∀ ⦃u v : Node R K⦄, u ≠ v → ¬ u.isEndDepot → ¬ v.isStartDepot →
      (∀ k k', u = .startDepot k → v = .endDepot k' → k = k') → G.Adj u v := Iff.rfl

/-- `standardArcDigraph true` satisfies `HasShortcutClosure`. -/
theorem hasShortcutClosure_standardArcDigraph :
    HasShortcutClosure (standardArcDigraph (R := R) (K := K) true) :=
  fun _ _ hne hu hv hdep ↦
    (standardArcDigraph_adj true _ _).mpr ⟨hne, hu, hv, fun k k' h₁ h₂ ↦ ⟨rfl, hdep k k' h₁ h₂⟩⟩

/-- Any shortcut-closed routing digraph contains all empty-route bypass arcs
`startDepot k → endDepot k`. -/
theorem HasShortcutClosure.hasBypassArcs {G : Digraph (Node R K)} (h : HasShortcutClosure G) :
    HasBypassArcs G :=
  (hasBypassArcs_iff G).mpr fun _ ↦ h (by simp) (by simp) (by simp) fun _ _ h₁ h₂ ↦ by
    cases h₁; cases h₂; rfl

end ShortcutDigraph

section ChainAndArcSumShortcutting
variable {V : Type*}

/-- Filtering a list `P` by any predicate `p : V → Bool` preserves `List.IsChain rel` whenever
`rel` is transitive on elements of `P`. -/
theorem isChain_filter_of_trans_on {rel : V → V → Prop} {P : List V} (p : V → Bool)
    (htrans : ∀ ⦃a b c⦄, a ∈ P → b ∈ P → c ∈ P → rel a b → rel b c → rel a c)
    (hchain : P.IsChain rel) : (P.filter p).IsChain rel := by
  let relP : V → V → Prop := fun a b ↦ a ∈ P ∧ b ∈ P ∧ rel a b
  let inst : IsTrans V relP :=
    ⟨fun a b c ⟨ha, hb, hab⟩ ⟨_, hc, hbc⟩ ↦ ⟨ha, hc, htrans ha hb hc hab hbc⟩⟩
  exact ((List.IsChain.iff_mem.mp hchain).sublist List.filter_sublist).imp fun _ _ h ↦ h.2.2

/-- Filtering a list `P` by any predicate `p : V → Bool` preserves `List.IsChain rel` for any
globally transitive binary relation `rel`. -/
theorem isChain_filter_of_trans {rel : V → V → Prop}
    (htrans : ∀ ⦃a b c⦄, rel a b → rel b c → rel a c) (p : V → Bool) {P : List V}
    (hchain : P.IsChain rel) : (P.filter p).IsChain rel :=
  isChain_filter_of_trans_on p (fun _ _ _ _ _ _ hab hbc ↦ htrans hab hbc) hchain

section OrderedArcSum
variable {τ : Type*} [AddCommMonoid τ] [Preorder τ] [IsOrderedAddMonoid τ]

private lemma pathArcSum_cons_le_cons_cons {w : V → V → τ} (hw : ∀ u v, 0 ≤ w u v)
    (htri : ∀ u v x, w u x ≤ w u v + w v x) (u v : V) (P : List V) :
    pathArcSum w (u :: P) ≤ pathArcSum w (u :: v :: P) := by
  cases P with
  | nil => simpa using hw u v
  | cons x rest => exact (add_le_add (htri u v x) le_rfl).trans_eq (add_assoc _ _ _)

private lemma pathArcSum_cons_sublist_le {w : V → V → τ} (hw : ∀ u v, 0 ≤ w u v)
    (htri : ∀ u v x, w u x ≤ w u v + w v x) {P₁ P₂ : List V} (hsub : List.Sublist P₁ P₂) (u : V) :
    pathArcSum w (u :: P₁) ≤ pathArcSum w (u :: P₂) := by
  induction hsub generalizing u with
  | slnil => exact le_rfl
  | cons v _ ih =>
    exact (pathArcSum_cons_le_cons_cons hw htri u v _).trans (add_le_add le_rfl (ih v))
  | cons_cons v _ ih => exact add_le_add le_rfl (ih v)

/-- **Sublist arc-sum monotonicity**: for any nonnegative transition weight `w` satisfying the
triangle inequality `w u x ≤ w u v + w v x`, taking any sublist `List.Sublist P₁ P₂` does not
increase `pathArcSum w`. -/
theorem pathArcSum_sublist_le {w : V → V → τ} (hw : ∀ u v, 0 ≤ w u v)
    (htri : ∀ u v x, w u x ≤ w u v + w v x) {P₁ P₂ : List V} (hsub : List.Sublist P₁ P₂) :
    pathArcSum w P₁ ≤ pathArcSum w P₂ := by
  induction hsub with
  | slnil => exact le_rfl
  | @cons l₁ l₂ v _ ih =>
    refine ih.trans ?_
    cases l₂ with | nil => simp | cons x _ => simpa using add_le_add (hw v x) le_rfl
  | cons_cons v h _ => exact pathArcSum_cons_sublist_le hw htri h v

/-- Filtering vertices from `P` does not increase `pathArcSum w` whenever `w` is nonnegative and
satisfies the triangle inequality. -/
theorem pathArcSum_filter_le {w : V → V → τ} (hw : ∀ u v, 0 ≤ w u v)
    (htri : ∀ u v x, w u x ≤ w u v + w v x) (p : V → Bool) (P : List V) :
    pathArcSum w (P.filter p) ≤ pathArcSum w P :=
  pathArcSum_sublist_le hw htri List.filter_sublist

end OrderedArcSum

private lemma head?_filter_of_head? {p : V → Bool} {P : List V} {s : V}
    (hs : P.head? = some s) (hp : p s = true) : (P.filter p).head? = some s := by
  cases P with
  | nil => simp at hs
  | cons x xs => simp only [List.head?_cons, Option.some.injEq] at hs; subst hs; simp [hp]

private lemma getLast?_filter_of_getLast? {p : V → Bool} {P : List V} {t : V}
    (ht : P.getLast? = some t) (hp : p t = true) : (P.filter p).getLast? = some t := by
  induction P with
  | nil => simp at ht
  | cons x xs ih =>
    cases xs with
    | nil => simp only [List.getLast?_singleton, Option.some.injEq] at ht; subst ht; simp [hp]
    | cons y ys =>
      have iht := ih (by simpa using ht)
      have hne : (y :: ys).filter p ≠ [] := fun hnil ↦ by simp [hnil] at iht
      rw [List.filter_cons]; split_ifs
      · rwa [List.getLast?_cons_of_ne_nil hne]
      · exact iht

private lemma idxOf_filter_lt_of_idxOf_lt [DecidableEq V] {p : V → Bool} {P : List V} {a b : V}
    (ha : a ∈ P.filter p) (hb : b ∈ P.filter p) (hlt : P.idxOf a < P.idxOf b) :
    (P.filter p).idxOf a < (P.filter p).idxOf b := by
  induction P with
  | nil => simp at ha
  | cons x xs ih =>
    have hbx : b ≠ x := by rintro rfl; simp at hlt
    by_cases hax : a = x
    · subst hax
      rw [List.filter_cons_of_pos (List.mem_filter.mp ha).2, List.idxOf_cons_self,
        List.idxOf_cons_ne _ hbx.symm]; omega
    · rw [List.idxOf_cons_ne _ (Ne.symm hax), List.idxOf_cons_ne _ (Ne.symm hbx)] at hlt
      have ha' := List.mem_filter.mpr
        ⟨List.mem_of_ne_of_mem hax (List.mem_filter.mp ha).1, (List.mem_filter.mp ha).2⟩
      have hb' := List.mem_filter.mpr
        ⟨List.mem_of_ne_of_mem hbx (List.mem_filter.mp hb).1, (List.mem_filter.mp hb).2⟩
      have ihlt := ih ha' hb' (by omega)
      rw [List.filter_cons]; split_ifs
      · rw [List.idxOf_cons_ne _ (Ne.symm hax), List.idxOf_cons_ne _ (Ne.symm hbx)]; omega
      · exact ihlt

private lemma filter_take_idxOf [DecidableEq V] (p : V → Bool) (P : List V) {x : V}
    (hpx : p x = true) :
    (P.filter p).take ((P.filter p).idxOf x) = (P.take (P.idxOf x)).filter p := by
  induction P with
  | nil => simp
  | cons y ys ih =>
    by_cases hyx : y = x
    · subst hyx; simp [hpx]
    · rw [List.idxOf_cons_ne _ hyx, List.take_succ_cons, List.filter_cons, List.filter_cons]
      split_ifs
      · rw [List.idxOf_cons_ne _ hyx, List.take_succ_cons, ih]
      · exact ih

private lemma mem_take_iff_idxOf_lt [DecidableEq V] {P : List V} {n : ℕ} {a : V} :
    a ∈ P.take n ↔ a ∈ P ∧ P.idxOf a < n := by
  induction P generalizing n with
  | nil => simp
  | cons y ys ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [List.take_succ_cons, List.mem_cons, List.mem_cons]
      by_cases hay : a = y
      · subst hay; simp
      · simp [hay, List.idxOf_cons_ne _ (Ne.symm hay), ih]

end ChainAndArcSumShortcutting

section RemoveRequestsRoute
variable {R K : Type*}

/-- Boolean node filter retaining all depot nodes and retaining request nodes `pickup r` /
`dropoff r` iff `¬ drop r`. -/
@[expose] def keepNode (drop : R → Prop) [DecidablePred drop] : Node R K → Bool
  | .pickup r | .dropoff r => decide (¬ drop r)
  | .startDepot _ | .endDepot _ => true

@[simp, grind =] lemma keepNode_pickup (drop : R → Prop) [DecidablePred drop] (r : R) :
    keepNode (K := K) drop (.pickup r) = decide (¬ drop r) := rfl

@[simp, grind =] lemma keepNode_dropoff (drop : R → Prop) [DecidablePred drop] (r : R) :
    keepNode (K := K) drop (.dropoff r) = decide (¬ drop r) := rfl

@[simp, grind =] lemma keepNode_startDepot (drop : R → Prop) [DecidablePred drop] (k : K) :
    keepNode drop (.startDepot k) = true := rfl

@[simp, grind =] lemma keepNode_endDepot (drop : R → Prop) [DecidablePred drop] (k : K) :
    keepNode drop (.endDepot k) = true := rfl

/-- Remove both `Node.pickup r` and `Node.dropoff r` from route `P` for every request `r`
satisfying `drop r`, preserving the relative order of surviving requests and all depots. -/
@[expose] def removeRequestsRoute (drop : R → Prop) [DecidablePred drop] (P : List (Node R K)) :
    List (Node R K) := P.filter (keepNode drop)

lemma removeRequestsRoute_def (drop : R → Prop) [DecidablePred drop] (P : List (Node R K)) :
    removeRequestsRoute drop P = P.filter (keepNode drop) := rfl

@[simp, grind =] lemma removeRequestsRoute_nil (drop : R → Prop) [DecidablePred drop] :
    removeRequestsRoute (K := K) drop [] = [] := rfl

@[simp, grind =] lemma removeRequestsRoute_cons (drop : R → Prop) [DecidablePred drop]
    (v : Node R K) (P : List (Node R K)) : removeRequestsRoute drop (v :: P) =
      if keepNode drop v then v :: removeRequestsRoute drop P else removeRequestsRoute drop P :=
  List.filter_cons

@[simp, grind =] lemma mem_removeRequestsRoute_iff {drop : R → Prop} [DecidablePred drop]
    {P : List (Node R K)} {v : Node R K} :
    v ∈ removeRequestsRoute drop P ↔ v ∈ P ∧ keepNode drop v = true := List.mem_filter

lemma pickup_mem_removeRequestsRoute_iff {drop : R → Prop} [DecidablePred drop]
    {P : List (Node R K)} {r : R} :
    .pickup r ∈ removeRequestsRoute drop P ↔ .pickup r ∈ P ∧ ¬ drop r := by simp

lemma dropoff_mem_removeRequestsRoute_iff {drop : R → Prop} [DecidablePred drop]
    {P : List (Node R K)} {r : R} :
    .dropoff r ∈ removeRequestsRoute drop P ↔ .dropoff r ∈ P ∧ ¬ drop r := by simp

/-- `removeRequestsRoute drop P` is a sublist of `P`. -/
theorem removeRequestsRoute_sublist (drop : R → Prop) [DecidablePred drop] (P : List (Node R K)) :
    List.Sublist (removeRequestsRoute drop P) P := List.filter_sublist

/-- Request removal preserves `List.Nodup`. -/
theorem nodup_removeRequestsRoute {drop : R → Prop} [DecidablePred drop] {P : List (Node R K)}
    (hnodup : P.Nodup) : (removeRequestsRoute drop P).Nodup := hnodup.filter _

/-- Request removal preserves a `startDepot k` head node. -/
theorem head?_removeRequestsRoute_of_startDepot (drop : R → Prop) [DecidablePred drop]
    {P : List (Node R K)} {k : K} (h : P.head? = some (.startDepot k)) :
    (removeRequestsRoute drop P).head? = some (.startDepot k) := head?_filter_of_head? h rfl

/-- Request removal preserves an `endDepot k` last node. -/
theorem getLast?_removeRequestsRoute_of_endDepot (drop : R → Prop) [DecidablePred drop]
    {P : List (Node R K)} {k : K} (h : P.getLast? = some (.endDepot k)) :
    (removeRequestsRoute drop P).getLast? = some (.endDepot k) := getLast?_filter_of_getLast? h rfl

/-- Request removal preserves strict `idxOf` precedence between any two surviving nodes. -/
theorem idxOf_removeRequestsRoute_lt_of_idxOf_lt [DecidableEq R] [DecidableEq K]
    {drop : R → Prop} [DecidablePred drop] {P : List (Node R K)} {u v : Node R K}
    (hu : u ∈ removeRequestsRoute drop P) (hv : v ∈ removeRequestsRoute drop P)
    (hlt : P.idxOf u < P.idxOf v) :
    (removeRequestsRoute drop P).idxOf u < (removeRequestsRoute drop P).idxOf v :=
  idxOf_filter_lt_of_idxOf_lt hu hv hlt

end RemoveRequestsRoute

/-! ### Arrival-load recomputation and demand-balance monotonicity -/

section DemandBalanceHelpers
variable {R K τ : Type*}

private lemma sum_map_erase {α : Type*} [DecidableEq α] (f : α → ℤ) :
    ∀ {l : List α} {x : α}, x ∈ l → (l.map f).sum = f x + ((l.erase x).map f).sum
  | [], _, hx => by simp at hx
  | y :: ys, x, hx => by
    by_cases hxy : y = x
    · subst hxy; simp
    · rw [List.erase_cons_tail (by simpa [beq_iff_eq] using hxy), List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons, sum_map_erase f (List.mem_of_ne_of_mem (Ne.symm hxy) hx)]
      omega

private lemma sum_map_eq_filter_add_filter_not {α : Type*} (f : α → ℤ) (q : α → Bool) :
    ∀ l : List α,
      (l.map f).sum = ((l.filter q).map f).sum + ((l.filter fun x ↦ !q x).map f).sum
  | [] => by simp
  | x :: xs => by
    have ih := sum_map_eq_filter_add_filter_not f q xs; cases hq : q x <;> simp [hq, ih] <;> omega

private lemma sum_demand_nonneg_of_dropoff_imp_pickup [Zero τ] [LE τ] {N : VRPNetwork R K τ}
    (hN : IsWellPosedNetwork N) (hBal : IsBalancedDemand N) :
    ∀ n : ℕ, ∀ {M : List (Node R K)}, M.length ≤ n → M.Nodup →
      (∀ r : R, .dropoff r ∈ M → .pickup r ∈ M) → 0 ≤ (M.map N.demand).sum
  | 0, M, hlen, _, _ => by cases M with | nil => simp | cons _ _ => simp at hlen
  | n + 1, M, hlen, hnodup, hpd => by
    classical
    have hN' := (isWellPosedNetwork_iff N).mp hN
    have hBal' := (isBalancedDemand_iff N).mp hBal
    cases M with
    | nil => simp
    | cons v xs =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      rw [List.nodup_cons] at hnodup
      cases v with
      | startDepot k =>
        simpa [hBal'.2.1 k] using sum_demand_nonneg_of_dropoff_imp_pickup hN hBal n hlen hnodup.2
          fun r hr ↦ List.mem_of_ne_of_mem (by simp) (hpd r (List.mem_cons_of_mem _ hr))
      | endDepot k =>
        simpa [hBal'.2.2 k] using sum_demand_nonneg_of_dropoff_imp_pickup hN hBal n hlen hnodup.2
          fun r hr ↦ List.mem_of_ne_of_mem (by simp) (hpd r (List.mem_cons_of_mem _ hr))
      | pickup r =>
        by_cases hdr : .dropoff r ∈ xs
        · let xs' := xs.erase (.dropoff r)
          have hsum : ((Node.pickup r :: xs).map N.demand).sum = (xs'.map N.demand).sum := by
            rw [List.map_cons, List.sum_cons, sum_map_erase N.demand hdr, ← add_assoc,
              hBal.demand_pickup_add_dropoff r, zero_add]
          rw [hsum]
          refine sum_demand_nonneg_of_dropoff_imp_pickup hN hBal n
            (List.length_erase_le.trans hlen) (hnodup.2.erase _) fun r' hr' ↦ ?_
          have hr_ne : r' ≠ r := fun h ↦ hnodup.2.not_mem_erase (h ▸ hr')
          exact (List.mem_erase_of_ne (by simp)).mpr (List.mem_of_ne_of_mem
            (fun h ↦ hr_ne (Node.pickup.inj h))
            (hpd r' (List.mem_cons_of_mem _ (List.mem_of_mem_erase hr'))))
        · have hxs := sum_demand_nonneg_of_dropoff_imp_pickup hN hBal n hlen hnodup.2 fun r' hr' ↦
            List.mem_of_ne_of_mem (fun h ↦ hdr (by cases h; exact hr'))
              (hpd r' (List.mem_cons_of_mem _ hr'))
          have hpos := hN'.2.2.2.2.1 r; simp only [List.map_cons, List.sum_cons]; omega
      | dropoff r =>
        have hp_xs : .pickup r ∈ xs := List.mem_of_ne_of_mem (by simp) (hpd r List.mem_cons_self)
        let xs' := xs.erase (.pickup r)
        have hsum : ((Node.dropoff r :: xs).map N.demand).sum = (xs'.map N.demand).sum := by
          rw [List.map_cons, List.sum_cons, sum_map_erase N.demand hp_xs, ← add_assoc,
            add_comm (N.demand (.dropoff r)), hBal.demand_pickup_add_dropoff r, zero_add]
        rw [hsum]
        refine sum_demand_nonneg_of_dropoff_imp_pickup hN hBal n
          (List.length_erase_le.trans hlen) (hnodup.2.erase _) fun r' hr' ↦ ?_
        have hmem_xs := List.mem_of_mem_erase hr'
        have hr_ne : r' ≠ r := fun h ↦ hnodup.1 (h ▸ hmem_xs)
        exact (List.mem_erase_of_ne (fun h ↦ hr_ne (Node.pickup.inj h))).mpr
          (List.mem_of_ne_of_mem (by simp) (hpd r' (List.mem_cons_of_mem _ hmem_xs)))

end DemandBalanceHelpers

section RecomputeLoad
variable {R K τ : Type*} [DecidableEq R] [DecidableEq K]

/-- Recomputed arrival load at node `v` along a single route `P`, equal to the sum of `N.demand`
over the prefix `P.take (P.idxOf v)` strictly preceding the first occurrence of `v` when `v ∈ P`,
and `0` when `v ∉ P`. -/
@[expose] def recomputeRouteLoad (N : VRPNetwork R K τ) (P : List (Node R K)) (v : Node R K) : ℤ :=
  if v ∈ P then ((P.take (P.idxOf v)).map N.demand).sum else 0

lemma recomputeRouteLoad_def (N : VRPNetwork R K τ) (P : List (Node R K)) (v : Node R K) :
    recomputeRouteLoad N P v = if v ∈ P then ((P.take (P.idxOf v)).map N.demand).sum else 0 := rfl

@[simp] lemma recomputeRouteLoad_of_not_mem (N : VRPNetwork R K τ) {P : List (Node R K)}
    {v : Node R K} (hv : v ∉ P) : recomputeRouteLoad N P v = 0 := by simp [recomputeRouteLoad, hv]

lemma recomputeRouteLoad_of_mem (N : VRPNetwork R K τ) {P : List (Node R K)} {v : Node R K}
    (hv : v ∈ P) : recomputeRouteLoad N P v = ((P.take (P.idxOf v)).map N.demand).sum := by
  simp [recomputeRouteLoad, hv]

/-- The recomputed arrival load at the head of any route `P` is `0`. -/
theorem recomputeRouteLoad_head_eq_zero (N : VRPNetwork R K τ) {P : List (Node R K)}
    {s : Node R K} (hs : P.head? = some s) : recomputeRouteLoad N P s = 0 := by
  cases P with
  | nil => simp at hs
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at hs; subst hs; simp [recomputeRouteLoad]

private lemma load_eq_head_add_prefix_sum {N : VRPNetwork R K τ} {load : Node R K → ℤ} :
    ∀ {u : Node R K} {xs : List (Node R K)} {v : Node R K},
      (u :: xs).IsChain (fun a b ↦ load a + N.demand a = load b) → v ∈ u :: xs →
      load v = load u + (((u :: xs).take ((u :: xs).idxOf v)).map N.demand).sum
  | u, xs, v, hchain, hv => by
    by_cases hvu : v = u
    · subst hvu; simp
    · cases xs with
      | nil => simp [hvu] at hv
      | cons w rest =>
        rw [List.isChain_cons_cons] at hchain
        have ih := load_eq_head_add_prefix_sum hchain.2 (List.mem_of_ne_of_mem hvu hv)
        rw [List.idxOf_cons_ne _ (Ne.symm hvu), List.take_succ_cons, List.map_cons, List.sum_cons,
          ih, ← hchain.1]; omega

/-- On any route `P` satisfying `IsLoadFeasibleRoute N P load`, `load` agrees on all visited nodes
with `recomputeRouteLoad N P`. -/
theorem eq_recomputeRouteLoad_of_isLoadFeasibleRoute {N : VRPNetwork R K τ}
    {P : List (Node R K)} {load : Node R K → ℤ} (hl : IsLoadFeasibleRoute N P load)
    {v : Node R K} (hv : v ∈ P) : load v = recomputeRouteLoad N P v := by
  rw [isLoadFeasibleRoute_iff] at hl
  cases P with
  | nil => simp at hv
  | cons s xs =>
    rw [recomputeRouteLoad_of_mem N hv, load_eq_head_add_prefix_sum hl.2.2 hv, hl.2.1 s rfl,
      zero_add]

private lemma isChain_offset_prefix_demand (N : VRPNetwork R K τ) :
    ∀ {P : List (Node R K)}, P.Nodup → ∀ c : ℤ,
      P.IsChain (fun u v ↦ (c + ((P.take (P.idxOf u)).map N.demand).sum) + N.demand u =
        c + ((P.take (P.idxOf v)).map N.demand).sum)
  | [], _, _ => .nil
  | [_], _, _ => .singleton _
  | u :: v :: rest, hnodup, c => by
    rw [List.nodup_cons] at hnodup
    have huv : v ≠ u := fun h ↦ hnodup.1 (h ▸ List.mem_cons_self)
    rw [List.isChain_cons_cons]
    refine ⟨by simp [List.idxOf_cons_ne _ (Ne.symm huv)],
      (isChain_offset_prefix_demand N hnodup.2 (c + N.demand u)).imp_of_mem_imp ?_⟩
    intro a b ha hb h
    have hau : a ≠ u := fun hEq ↦ hnodup.1 (hEq ▸ ha)
    have hbu : b ≠ u := fun hEq ↦ hnodup.1 (hEq ▸ hb)
    simpa [List.idxOf_cons_ne _ (Ne.symm hau), List.idxOf_cons_ne _ (Ne.symm hbu), add_assoc]
      using h

/-- On any duplicate-free route `P`, `recomputeRouteLoad N P` satisfies the consecutive demand
balance `recomputeRouteLoad N P u + N.demand u = recomputeRouteLoad N P v`. -/
theorem isChain_recomputeRouteLoad_of_nodup (N : VRPNetwork R K τ) {P : List (Node R K)}
    (hnodup : P.Nodup) :
    P.IsChain (fun u v ↦ recomputeRouteLoad N P u + N.demand u = recomputeRouteLoad N P v) :=
  (isChain_offset_prefix_demand N hnodup 0).imp_of_mem_imp fun _ _ ha hb hab ↦ by
    rw [recomputeRouteLoad_of_mem N ha, recomputeRouteLoad_of_mem N hb]; simpa using hab

/-- **Arrival-load bounds under request removal**: on a duplicate-free paired pickup-before-dropoff
route `P` satisfying `IsLoadFeasibleRoute N P load`, `IsWellPosedNetwork N`, and
`IsBalancedDemand N`, removing any subset of requests keeps the recomputed arrival load at every
surviving node `x` within `0 ≤ recomputeRouteLoad N P' x ≤ load x ≤ N.capacity`. -/
theorem recomputeRouteLoad_removeRequestsRoute_bounds [Zero τ] [LE τ] {N : VRPNetwork R K τ}
    {P : List (Node R K)} {load : Node R K → ℤ} (drop : R → Prop) [DecidablePred drop]
    (hN : IsWellPosedNetwork N) (hBal : IsBalancedDemand N) (hnodup : P.Nodup)
    (hpair : ∀ r : R, (Node.pickup r ∈ P ↔ Node.dropoff r ∈ P) ∧
      (Node.pickup r ∈ P → P.idxOf (.pickup r) < P.idxOf (.dropoff r)))
    (hload : IsLoadFeasibleRoute N P load) {x : Node R K}
    (hx : x ∈ removeRequestsRoute drop P) :
    0 ≤ recomputeRouteLoad N (removeRequestsRoute drop P) x ∧
      recomputeRouteLoad N (removeRequestsRoute drop P) x ≤ load x ∧ load x ≤ N.capacity := by
  have hxP : x ∈ P := (mem_removeRequestsRoute_iff.mp hx).1
  have hkeep : keepNode drop x = true := (mem_removeRequestsRoute_iff.mp hx).2
  have hload_eq : load x = recomputeRouteLoad N P x :=
    eq_recomputeRouteLoad_of_isLoadFeasibleRoute hload hxP
  have hcap : load x ≤ N.capacity := (((isLoadFeasibleRoute_iff N P load).mp hload).1 x hxP).2
  let L := P.take (P.idxOf x)
  have hL_nodup : L.Nodup := hnodup.sublist (List.take_sublist _ _)
  have hL_pd : ∀ r : R, .dropoff r ∈ L → .pickup r ∈ L := fun r hd ↦ by
    rw [mem_take_iff_idxOf_lt] at hd ⊢
    exact ⟨(hpair r).1.mpr hd.1, ((hpair r).2 ((hpair r).1.mpr hd.1)).trans hd.2⟩
  let M₁ := L.filter (keepNode drop); let M₂ := L.filter fun v ↦ !keepNode drop v
  have hM₁ : 0 ≤ (M₁.map N.demand).sum :=
    sum_demand_nonneg_of_dropoff_imp_pickup hN hBal M₁.length le_rfl (hL_nodup.filter _)
      fun r hd ↦ List.mem_filter.mpr ⟨hL_pd r (List.mem_filter.mp hd).1, (List.mem_filter.mp hd).2⟩
  have hM₂ : 0 ≤ (M₂.map N.demand).sum :=
    sum_demand_nonneg_of_dropoff_imp_pickup hN hBal M₂.length le_rfl (hL_nodup.filter _)
      fun r hd ↦ List.mem_filter.mpr ⟨hL_pd r (List.mem_filter.mp hd).1, (List.mem_filter.mp hd).2⟩
  have hsplit : (L.map N.demand).sum = (M₁.map N.demand).sum + (M₂.map N.demand).sum :=
    sum_map_eq_filter_add_filter_not N.demand (keepNode drop) L
  have hrecP' : recomputeRouteLoad N (removeRequestsRoute drop P) x = (M₁.map N.demand).sum := by
    rw [recomputeRouteLoad_of_mem N hx, removeRequestsRoute_def, filter_take_idxOf _ _ hkeep]
  have hrecP : recomputeRouteLoad N P x = (L.map N.demand).sum := recomputeRouteLoad_of_mem N hxP
  exact ⟨by omega, by omega, hcap⟩

/-- Fleet-wide arrival-load schedule obtained by summing `recomputeRouteLoad N (routes k) v` across
all vehicles `k : K`. -/
@[expose] def recomputePlanLoad [Fintype K] (N : VRPNetwork R K τ)
    (routes : K → List (Node R K)) (v : Node R K) : ℤ :=
  ∑ k : K, recomputeRouteLoad N (routes k) v

lemma recomputePlanLoad_def [Fintype K] (N : VRPNetwork R K τ)
    (routes : K → List (Node R K)) (v : Node R K) :
    recomputePlanLoad N routes v = ∑ k : K, recomputeRouteLoad N (routes k) v := rfl

/-- When no vehicle other than `k` visits `v`, `recomputePlanLoad N routes v` equals the
single-route load `recomputeRouteLoad N (routes k) v`. -/
theorem recomputePlanLoad_eq_recomputeRouteLoad_of_unique [Fintype K] (N : VRPNetwork R K τ)
    {routes : K → List (Node R K)} {k : K} {v : Node R K}
    (huniq : ∀ k', v ∈ routes k' → k' = k) :
    recomputePlanLoad N routes v = recomputeRouteLoad N (routes k) v :=
  Finset.sum_eq_single k
    (fun k' _ hk' ↦ recomputeRouteLoad_of_not_mem N fun hmem ↦ hk' (huniq k' hmem))
    (fun hk ↦ absurd (Finset.mem_univ k) hk)

end RecomputeLoad

/-! ### Request-removal plan surgery and preservation of PDPTW feasibility -/

section RemoveRequestsPlan
variable {R K τ : Type*}

/-- Remove all requests satisfying `drop` across every vehicle route of `plan`, preserving node
service times `plan.time` and recomputing vehicle arrival loads via `recomputePlanLoad`. -/
@[expose] def removeRequestsPlan [Fintype K] [DecidableEq R] [DecidableEq K]
    (N : VRPNetwork R K τ) (drop : R → Prop) [DecidablePred drop]
    (plan : RoutePlan R K τ) : RoutePlan R K τ where
  routes k := removeRequestsRoute drop (plan.routes k)
  time := plan.time
  load := recomputePlanLoad N fun k ↦ removeRequestsRoute drop (plan.routes k)

@[simp, grind =] lemma removeRequestsPlan_routes [Fintype K] [DecidableEq R] [DecidableEq K]
    (N : VRPNetwork R K τ) (drop : R → Prop) [DecidablePred drop]
    (plan : RoutePlan R K τ) (k : K) :
    (removeRequestsPlan N drop plan).routes k = removeRequestsRoute drop (plan.routes k) := rfl

@[simp, grind =] lemma removeRequestsPlan_time [Fintype K] [DecidableEq R] [DecidableEq K]
    (N : VRPNetwork R K τ) (drop : R → Prop) [DecidablePred drop] (plan : RoutePlan R K τ) :
    (removeRequestsPlan N drop plan).time = plan.time := rfl

@[simp, grind =] lemma removeRequestsPlan_load [Fintype K] [DecidableEq R] [DecidableEq K]
    (N : VRPNetwork R K τ) (drop : R → Prop) [DecidablePred drop] (plan : RoutePlan R K τ) :
    (removeRequestsPlan N drop plan).load =
      recomputePlanLoad N fun k ↦ removeRequestsRoute drop (plan.routes k) := rfl

@[simp, grind =] theorem servedPred_removeRequestsPlan [Fintype K] [DecidableEq R] [DecidableEq K]
    (N : VRPNetwork R K τ) (drop : R → Prop) [DecidablePred drop]
    (plan : RoutePlan R K τ) (r : R) :
    servedPred (removeRequestsPlan N drop plan) r = (servedPred plan r && decide (¬ drop r)) := by
  apply Bool.eq_iff_iff.mpr; simp [servedPred_eq_true_iff, exists_and_right]

/-- Under `IsWellPosedNetwork N` and `IsTriangleTravelTime N`, removing requests from a route `P`
starting at `startDepot k` and ending at `endDepot k` preserves `IsTimeFeasibleRoute` with the
unchanged node schedule `time`. -/
theorem isTimeFeasibleRoute_removeRequestsRoute
    [AddCommMonoid τ] [Sub τ] [Preorder τ] [IsOrderedAddMonoid τ]
    {N : VRPNetwork R K τ} {P : List (Node R K)} {time : Node R K → τ} {k : K}
    (drop : R → Prop) [DecidablePred drop]
    (hN : IsWellPosedNetwork N) (hTri : IsTriangleTravelTime N)
    (hs : P.head? = some (.startDepot k)) (ht : P.getLast? = some (.endDepot k))
    (hfeas : IsTimeFeasibleRoute N P time) :
    IsTimeFeasibleRoute N (removeRequestsRoute drop P) time := by
  rw [isWellPosedNetwork_iff] at hN; rw [isTriangleTravelTime_iff] at hTri
  rw [isTimeFeasibleRoute_iff] at hfeas ⊢
  have hs' := head?_removeRequestsRoute_of_startDepot drop hs
  have ht' := getLast?_removeRequestsRoute_of_endDepot drop ht
  refine ⟨fun v hv ↦ hfeas.1 v (mem_removeRequestsRoute_iff.mp hv).1, ?_, ?_, ?_⟩
  · refine isChain_filter_of_trans (fun a b c hab hbc ↦ ?_) (keepNode drop) hfeas.2.1
    calc time a + N.serviceTime a + N.travelTime a c
        ≤ time a + N.serviceTime a + (N.travelTime a b + N.travelTime b c) :=
          add_le_add le_rfl (hTri a b c)
      _ = (time a + N.serviceTime a + N.travelTime a b) + N.travelTime b c := by rw [← add_assoc]
      _ ≤ time b + N.travelTime b c := add_le_add hab le_rfl
      _ = (time b + 0) + N.travelTime b c := by rw [add_zero]
      _ ≤ (time b + N.serviceTime b) + N.travelTime b c :=
          add_le_add (add_le_add le_rfl (hN.1 b)) le_rfl
      _ ≤ time c := hbc
  · intro s hs₀; rw [hs', Option.some.injEq] at hs₀; subst hs₀; exact hfeas.2.2.1 _ hs
  · intro s t hs₀ ht₀
    rw [hs', Option.some.injEq] at hs₀; rw [ht', Option.some.injEq] at ht₀
    subst hs₀; subst ht₀; exact hfeas.2.2.2 _ _ hs ht

/-- Under `IsWellPosedNetwork N`, `IsBalancedDemand N`, and `IsPathFeasible N plan`, every vehicle
route in `removeRequestsPlan N drop plan` satisfies `IsLoadFeasibleRoute`. -/
theorem isLoadFeasibleRoute_removeRequestsPlan [Fintype K] [DecidableEq R] [DecidableEq K]
    [Zero τ] [Add τ] [Sub τ] [LE τ]
    {N : VRPNetwork R K τ} {plan : RoutePlan R K τ} (drop : R → Prop) [DecidablePred drop]
    (hN : IsWellPosedNetwork N) (hBal : IsBalancedDemand N) (hfeas : IsPathFeasible N plan)
    (k : K) : IsLoadFeasibleRoute N ((removeRequestsPlan N drop plan).routes k)
      (removeRequestsPlan N drop plan).load := by
  let routes' : K → List (Node R K) := fun j ↦ removeRequestsRoute drop (plan.routes j)
  have huniq : ∀ x ∈ routes' k, recomputePlanLoad N routes' x =
      recomputeRouteLoad N (routes' k) x := fun x hx ↦
    recomputePlanLoad_eq_recomputeRouteLoad_of_unique N fun k' hx' ↦
      hfeas.eq_of_mem_routes (mem_removeRequestsRoute_iff.mp hx').1
        (mem_removeRequestsRoute_iff.mp hx).1
  have hnodup := (hfeas.simplePath k).nodup
  have hpair : ∀ r : R, (Node.pickup r ∈ plan.routes k ↔ Node.dropoff r ∈ plan.routes k) ∧
      (Node.pickup r ∈ plan.routes k →
        (plan.routes k).idxOf (.pickup r) < (plan.routes k).idxOf (.dropoff r)) :=
    fun r ↦ ⟨hfeas.pickup_mem_iff_dropoff_mem r k, hfeas.idxOf_pickup_lt_idxOf_dropoff⟩
  rw [isLoadFeasibleRoute_iff]
  refine ⟨fun x hx ↦ ?_, fun s hs ↦ ?_, ?_⟩
  · rw [removeRequestsPlan_load, huniq x hx]
    have hb := recomputeRouteLoad_removeRequestsRoute_bounds drop hN hBal hnodup hpair
      (hfeas.loadFeasible k) hx
    exact ⟨hb.1, hb.2.1.trans hb.2.2⟩
  · rw [removeRequestsPlan_load, huniq s (List.mem_of_head? hs)]
    exact recomputeRouteLoad_head_eq_zero N hs
  · refine (isChain_recomputeRouteLoad_of_nodup N
      (nodup_removeRequestsRoute hnodup)).imp_of_mem_imp fun u v hu hv huv ↦ ?_
    rwa [removeRequestsPlan_load, huniq u hu, huniq v hv]

private lemma isSimplePath_removeRequestsRoute_of_isPathFeasible [DecidableEq R] [DecidableEq K]
    [Add τ] [Sub τ] [LE τ] {N : VRPNetwork R K τ} {plan : RoutePlan R K τ}
    (drop : R → Prop) [DecidablePred drop] (hShort : HasShortcutClosure N.graph)
    (hfeas : IsPathFeasible N plan) (k : K) :
    IsSimplePath N.graph (.startDepot k) (.endDepot k)
      (removeRequestsRoute drop (plan.routes k)) := by
  have hp := hfeas.simplePath k
  have hs' := head?_removeRequestsRoute_of_startDepot drop hp.head?
  have ht' := getLast?_removeRequestsRoute_of_endDepot drop hp.getLast?
  have hnodup' := nodup_removeRequestsRoute (drop := drop) hp.nodup
  rw [isSimplePath_iff]
  refine ⟨fun hnil ↦ by simp [hnil] at hs', hnodup', ?_, hs', ht'⟩
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  intro u v l₁ l₂ hEq
  have hnd_eq : (l₁ ++ u :: v :: l₂).Nodup := hEq ▸ hnodup'
  have hnd_uv := List.nodup_cons.mp (hnd_eq.sublist (List.sublist_append_right l₁ _))
  have huv : u ≠ v := fun h ↦ hnd_uv.1 (h ▸ List.mem_cons_self)
  have huP : u ∈ plan.routes k := (mem_removeRequestsRoute_iff.mp
    (by simp [hEq] : u ∈ removeRequestsRoute drop (plan.routes k))).1
  have hvP : v ∈ plan.routes k := (mem_removeRequestsRoute_iff.mp
    (by simp [hEq] : v ∈ removeRequestsRoute drop (plan.routes k))).1
  have hf := (isPathFeasible_iff N plan).mp hfeas
  have hu_end : ¬ u.isEndDepot := fun hu_e ↦ by
    rcases (Node.isEndDepot_eq_true_iff u).mp hu_e with ⟨k', rfl⟩
    have hk' : k' = k := hf.2.2.2.2.2.1 k k' huP; subst k'
    have hlast_eq : (l₁ ++ Node.endDepot k :: v :: l₂).getLast? = some (.endDepot k) := hEq ▸ ht'
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons]
      at hlast_eq
    exact hnd_uv.1 (List.mem_of_getLast? hlast_eq)
  have hv_start : ¬ v.isStartDepot := fun hv_s ↦ by
    rcases (Node.isStartDepot_eq_true_iff v).mp hv_s with ⟨k', rfl⟩
    have hk' : k' = k := hf.2.2.2.2.1 k k' hvP; subst k'
    have hhead_eq : (l₁ ++ u :: Node.startDepot k :: l₂).head? = some (.startDepot k) := hEq ▸ hs'
    cases l₁ with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhead_eq
      exact huv hhead_eq
    | cons w ws =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead_eq; subst w
      exact (List.nodup_cons.mp hnd_eq).1
        (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact hShort huv hu_end hv_start fun k₁ k₂ hk₁ hk₂ ↦
    (hf.2.2.2.2.1 k k₁ (hk₁ ▸ huP)).trans (hf.2.2.2.2.2.1 k k₂ (hk₂ ▸ hvP)).symm

/-- **Request-removal feasibility theorem**: on a well-posed, demand-balanced, shortcut-closed
network satisfying the directed travel-time triangle inequality, removing any subset of requests
from a path-feasible plan preserves full PDPTW path feasibility `IsPathFeasible`. -/
theorem isPathFeasible_removeRequestsPlan [Fintype K] [DecidableEq R] [DecidableEq K]
    [AddCommMonoid τ] [Sub τ] [Preorder τ] [IsOrderedAddMonoid τ]
    {N : VRPNetwork R K τ} {plan : RoutePlan R K τ} (drop : R → Prop) [DecidablePred drop]
    (hN : IsWellPosedNetwork N) (hBal : IsBalancedDemand N) (hTri : IsTriangleTravelTime N)
    (hShort : HasShortcutClosure N.graph) (hfeas : IsPathFeasible N plan) :
    IsPathFeasible N (removeRequestsPlan N drop plan) := by
  have hf := (isPathFeasible_iff N plan).mp hfeas
  rw [isPathFeasible_iff]
  refine ⟨fun k ↦ isSimplePath_removeRequestsRoute_of_isPathFeasible drop hShort hfeas k,
    fun k ↦ isTimeFeasibleRoute_removeRequestsRoute drop hN hTri
      (hfeas.simplePath k).head? (hfeas.simplePath k).getLast? (hfeas.timeFeasible k),
    fun k ↦ isLoadFeasibleRoute_removeRequestsPlan drop hN hBal hfeas k,
    fun v _ k₁ k₂ h₁ h₂ ↦ hfeas.eq_of_mem_routes (mem_removeRequestsRoute_iff.mp h₁).1
      (mem_removeRequestsRoute_iff.mp h₂).1,
    fun k k' hmem ↦ hf.2.2.2.2.1 k k' (mem_removeRequestsRoute_iff.mp hmem).1,
    fun k k' hmem ↦ hf.2.2.2.2.2.1 k k' (mem_removeRequestsRoute_iff.mp hmem).1, fun r k ↦ ?_⟩
  have hpair : Node.pickup r ∈ removeRequestsRoute drop (plan.routes k) ↔
      Node.dropoff r ∈ removeRequestsRoute drop (plan.routes k) := by
    rw [pickup_mem_removeRequestsRoute_iff, dropoff_mem_removeRequestsRoute_iff,
      hfeas.pickup_mem_iff_dropoff_mem r k]
  refine ⟨hpair, fun hp' ↦ ?_⟩
  have hp := (pickup_mem_removeRequestsRoute_iff.mp hp').1
  exact ⟨idxOf_removeRequestsRoute_lt_of_idxOf_lt hp' (hpair.mp hp')
    (hfeas.idxOf_pickup_lt_idxOf_dropoff hp), hfeas.time_pickup_le_time_dropoff hp⟩

/-- Under `IsWellPosedNetwork N` and `IsTriangleTravelTime N`, taking any sublist
`List.Sublist P₁ P₂` does not increase `routeDuration N`. -/
theorem routeDuration_sublist_le [AddCommMonoid τ] [Preorder τ] [IsOrderedAddMonoid τ]
    {N : VRPNetwork R K τ} (hN : IsWellPosedNetwork N) (hTri : IsTriangleTravelTime N)
    {P₁ P₂ : List (Node R K)} (hsub : List.Sublist P₁ P₂) :
    routeDuration N P₁ ≤ routeDuration N P₂ := by
  rw [isWellPosedNetwork_iff] at hN; rw [isTriangleTravelTime_iff] at hTri
  rw [routeDuration_def, routeDuration_def]
  refine pathArcSum_sublist_le (fun u v ↦ add_nonneg (hN.1 u) (hN.2.1 u v)) (fun u v x ↦ ?_) hsub
  calc N.serviceTime u + N.travelTime u x
      ≤ N.serviceTime u + (N.travelTime u v + N.travelTime v x) := add_le_add le_rfl (hTri u v x)
    _ = (N.serviceTime u + N.travelTime u v) + (0 + N.travelTime v x) := by rw [zero_add, add_assoc]
    _ ≤ (N.serviceTime u + N.travelTime u v) + (N.serviceTime v + N.travelTime v x) :=
        add_le_add le_rfl (add_le_add (hN.1 v) le_rfl)

/-- Under `IsWellPosedNetwork N` and `IsTriangleTravelTime N`, removing requests from a route does
not increase `routeDuration`. -/
theorem routeDuration_removeRequestsRoute_le [AddCommMonoid τ] [Preorder τ] [IsOrderedAddMonoid τ]
    {N : VRPNetwork R K τ} (drop : R → Prop) [DecidablePred drop]
    (hN : IsWellPosedNetwork N) (hTri : IsTriangleTravelTime N) (P : List (Node R K)) :
    routeDuration N (removeRequestsRoute drop P) ≤ routeDuration N P :=
  routeDuration_sublist_le hN hTri (removeRequestsRoute_sublist drop P)

/-- Under `IsWellPosedNetwork N` and `IsTriangleTravelTime N`, removing requests from a plan does
not increase `totalRouteDuration`. -/
theorem totalRouteDuration_removeRequestsPlan_le [Fintype K] [DecidableEq R] [DecidableEq K]
    [AddCommMonoid τ] [Preorder τ] [IsOrderedAddMonoid τ]
    {N : VRPNetwork R K τ} (drop : R → Prop) [DecidablePred drop]
    (hN : IsWellPosedNetwork N) (hTri : IsTriangleTravelTime N) (plan : RoutePlan R K τ) :
    totalRouteDuration N (removeRequestsPlan N drop plan) ≤ totalRouteDuration N plan :=
  Finset.sum_le_sum fun _ _ ↦ routeDuration_removeRequestsRoute_le drop hN hTri _

end RemoveRequestsPlan

/-! ### Post-processing surgery on partially served requester groups -/

section HasUnservedGroupMember
variable {R K U τ : Type*} [Fintype K] [DecidableEq R] [DecidableEq K]

/-- Predicate identifying requests whose requester group in `plan` has at least one unserved
member. -/
@[expose] def hasUnservedGroupMember (groupOf : R → U) (plan : RoutePlan R K τ) (r : R) : Prop :=
  ∃ r' : R, groupOf r' = groupOf r ∧ servedPred plan r' = false

lemma hasUnservedGroupMember_def (groupOf : R → U) (plan : RoutePlan R K τ) (r : R) :
    hasUnservedGroupMember groupOf plan r =
      (∃ r' : R, groupOf r' = groupOf r ∧ servedPred plan r' = false) := rfl

@[grind =] lemma hasUnservedGroupMember_iff (groupOf : R → U)
    (plan : RoutePlan R K τ) (r : R) : hasUnservedGroupMember groupOf plan r ↔
      ∃ r' : R, groupOf r' = groupOf r ∧ servedPred plan r' = false := Iff.rfl

/-- Computable decidability of `hasUnservedGroupMember` for finite `R` and decidable `U`. -/
instance instDecidablePredHasUnservedGroupMember [Fintype R] [DecidableEq U]
    (groupOf : R → U) (plan : RoutePlan R K τ) :
    DecidablePred (hasUnservedGroupMember groupOf plan) :=
  fun r ↦ by rw [hasUnservedGroupMember_def]; infer_instance

end HasUnservedGroupMember

section PostProcessPartialPlan
variable {R K U τ : Type*} [Fintype R] [Fintype K] [DecidableEq R] [DecidableEq K] [DecidableEq U]

/-- Post-processing surgery for partially served requester groups: drops all requests belonging to
any requester fiber with at least one unserved member, keeping node service times and recomputing
vehicle arrival loads. -/
@[expose] def postProcessPartialPlan (N : VRPNetwork R K τ) (groupOf : R → U)
    (plan : RoutePlan R K τ) : RoutePlan R K τ :=
  removeRequestsPlan N (hasUnservedGroupMember groupOf plan) plan

lemma postProcessPartialPlan_def (N : VRPNetwork R K τ) (groupOf : R → U)
    (plan : RoutePlan R K τ) : postProcessPartialPlan N groupOf plan =
      removeRequestsPlan N (hasUnservedGroupMember groupOf plan) plan := rfl

@[simp, grind =] lemma postProcessPartialPlan_routes (N : VRPNetwork R K τ) (groupOf : R → U)
    (plan : RoutePlan R K τ) (k : K) : (postProcessPartialPlan N groupOf plan).routes k =
      removeRequestsRoute (hasUnservedGroupMember groupOf plan) (plan.routes k) := rfl

@[simp, grind =] lemma postProcessPartialPlan_time (N : VRPNetwork R K τ) (groupOf : R → U)
    (plan : RoutePlan R K τ) : (postProcessPartialPlan N groupOf plan).time = plan.time := rfl

/-- Request `r` remains served after `postProcessPartialPlan` iff every request in `r`'s requester
group was served in `plan`. -/
theorem servedPred_postProcessPartialPlan_eq_true_iff (N : VRPNetwork R K τ)
    (groupOf : R → U) (plan : RoutePlan R K τ) (r : R) :
    servedPred (postProcessPartialPlan N groupOf plan) r = true ↔
      ∀ r' : R, groupOf r' = groupOf r → servedPred plan r' = true := by
  rw [postProcessPartialPlan_def, servedPred_removeRequestsPlan, Bool.and_eq_true,
    decide_eq_true_eq, hasUnservedGroupMember_iff]
  push Not; simp only [Bool.not_eq_false]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h r rfl, h⟩⟩

/-- Request `r` is unserved after `postProcessPartialPlan` iff some request in `r`'s requester
group was unserved in `plan`. -/
theorem servedPred_postProcessPartialPlan_eq_false_iff (N : VRPNetwork R K τ)
    (groupOf : R → U) (plan : RoutePlan R K τ) (r : R) :
    servedPred (postProcessPartialPlan N groupOf plan) r = false ↔
      ∃ r' : R, groupOf r' = groupOf r ∧ servedPred plan r' = false := by
  rw [← Bool.not_eq_true, servedPred_postProcessPartialPlan_eq_true_iff]; push Not; simp

/-- **Post-processing PDPTW feasibility**: `postProcessPartialPlan` preserves `IsPathFeasible`
under well-posedness, balanced demands, travel-time triangle inequality, and shortcut closure. -/
theorem isPathFeasible_postProcessPartialPlan
    [AddCommMonoid τ] [Sub τ] [Preorder τ] [IsOrderedAddMonoid τ]
    {N : VRPNetwork R K τ} {plan : RoutePlan R K τ} (groupOf : R → U)
    (hN : IsWellPosedNetwork N) (hBal : IsBalancedDemand N) (hTri : IsTriangleTravelTime N)
    (hShort : HasShortcutClosure N.graph) (hfeas : IsPathFeasible N plan) :
    IsPathFeasible N (postProcessPartialPlan N groupOf plan) :=
  isPathFeasible_removeRequestsPlan (hasUnservedGroupMember groupOf plan)
    hN hBal hTri hShort hfeas

/-- **Post-processing group coupling**: `postProcessPartialPlan` always produces an all-or-none
coupled service indicator `IsGroupCoupled`. -/
theorem isGroupCoupled_postProcessPartialPlan (N : VRPNetwork R K τ) (groupOf : R → U)
    (plan : RoutePlan R K τ) :
    IsGroupCoupled groupOf (servedPred (postProcessPartialPlan N groupOf plan)) := by
  rw [isGroupCoupled_iff_eq_of_groupOf_eq]
  intro r₁ r₂ hEq; apply Bool.eq_iff_iff.mpr
  rw [servedPred_postProcessPartialPlan_eq_true_iff, servedPred_postProcessPartialPlan_eq_true_iff]
  simp_rw [hEq]

/-- **Post-processing penalty invariance**: `postProcessPartialPlan` leaves the group penalty
`unservedGroupPenalty` unchanged. -/
theorem unservedGroupPenalty_postProcessPartialPlan_eq [Fintype U] (N : VRPNetwork R K τ)
    (groupOf : R → U) (plan : RoutePlan R K τ) :
    unservedGroupPenalty groupOf (servedPred (postProcessPartialPlan N groupOf plan)) =
      unservedGroupPenalty groupOf (servedPred plan) := by
  rw [unservedGroupPenalty_def, unservedGroupPenalty_def]
  refine Finset.sum_congr rfl fun u _ ↦ congrArg ((requesterSet groupOf u).card * ·) ?_
  have hiff : (∃ r ∈ requesterSet groupOf u,
      servedPred (postProcessPartialPlan N groupOf plan) r = false) ↔
      ∃ r ∈ requesterSet groupOf u, servedPred plan r = false :=
    ⟨fun ⟨r, hr, hf⟩ ↦ by
      rcases (servedPred_postProcessPartialPlan_eq_false_iff N groupOf plan r).mp hf with
        ⟨r', hr', hf'⟩
      exact ⟨r', mem_requesterSet_iff.mpr (hr'.trans (mem_requesterSet_iff.mp hr)), hf'⟩,
     fun ⟨r, hr, hf⟩ ↦ ⟨r, hr,
      (servedPred_postProcessPartialPlan_eq_false_iff N groupOf plan r).mpr ⟨r, rfl, hf⟩⟩⟩
  simp only [hiff]

/-- After `postProcessPartialPlan`, the count of individually unserved requests equals the original
group penalty `unservedGroupPenalty groupOf (servedPred plan)`. -/
theorem card_unserved_postProcessPartialPlan_eq [Fintype U] (N : VRPNetwork R K τ)
    (groupOf : R → U) (plan : RoutePlan R K τ) :
    (Finset.univ.filter fun r ↦
        servedPred (postProcessPartialPlan N groupOf plan) r = false).card =
      unservedGroupPenalty groupOf (servedPred plan) := by
  rw [← unservedGroupPenalty_eq_card_unserved_of_isGroupCoupled
    (isGroupCoupled_postProcessPartialPlan N groupOf plan),
    unservedGroupPenalty_postProcessPartialPlan_eq]

/-- **Post-processing duration monotonicity**: `postProcessPartialPlan` never increases
`totalRouteDuration` under `IsWellPosedNetwork N` and `IsTriangleTravelTime N`. -/
theorem totalRouteDuration_postProcessPartialPlan_le
    [AddCommMonoid τ] [Preorder τ] [IsOrderedAddMonoid τ]
    {N : VRPNetwork R K τ} (groupOf : R → U) (hN : IsWellPosedNetwork N)
    (hTri : IsTriangleTravelTime N) (plan : RoutePlan R K τ) :
    totalRouteDuration N (postProcessPartialPlan N groupOf plan) ≤ totalRouteDuration N plan :=
  totalRouteDuration_removeRequestsPlan_le (hasUnservedGroupMember groupOf plan) hN hTri plan

end PostProcessPartialPlan

/-! ### Concrete post-processing and triangle-sharpness witnesses over `ℤ` -/

section Witnesses

private def partialGroupOf : Fin 3 → Fin 2 := ![0, 0, 1]

private def partialGroupNetwork : VRPNetwork (Fin 3) (Fin 2) ℤ where
  graph := standardArcDigraph true
  serviceTime | .pickup _ | .dropoff _ => 1 | _ => 0
  travelTime u v := if u = v then 0 else 2
  winStart := fun _ ↦ 0
  winEnd := fun _ ↦ 20
  maxShift := 20
  demand | .pickup _ => 1 | .dropoff _ => -1 | _ => 0
  capacity := 2
  startTimes := {0}

private def partialGroupPlan : RoutePlan (Fin 3) (Fin 2) ℤ where
  routes | 0 => [.startDepot 0, .pickup 0, .pickup 2, .dropoff 0, .dropoff 2, .endDepot 0]
         | 1 => [.startDepot 1, .endDepot 1]
  time | .pickup 0 | .endDepot 1 => 2 | .pickup 2 => 5 | .dropoff 0 => 8 | .dropoff 2 => 11
       | .endDepot 0 => 14 | _ => 0
  load | .pickup 2 | .dropoff 2 => 1 | .dropoff 0 => 2 | _ => 0

private theorem partialGroupNetwork_properties :
    IsWellPosedNetwork partialGroupNetwork ∧ IsConsistentWindows partialGroupNetwork ∧
      IsBalancedDemand partialGroupNetwork ∧ IsTriangleTravelTime partialGroupNetwork ∧
      IsStandardArcDomain partialGroupNetwork.graph ∧
      HasShortcutClosure partialGroupNetwork.graph := by
  refine ⟨?_, by rw [isConsistentWindows_iff]; decide, by rw [isBalancedDemand_iff]; decide, ?_,
    isStandardArcDomain_standardArcDigraph true, hasShortcutClosure_standardArcDigraph⟩
  · rw [isWellPosedNetwork_iff]
    refine ⟨fun v ↦ by cases v <;> simp [partialGroupNetwork],
      fun u v ↦ by dsimp [partialGroupNetwork]; split_ifs <;> omega,
      by simp [partialGroupNetwork], by simp [partialGroupNetwork],
      fun _ ↦ by simp [partialGroupNetwork], fun _ ↦ by simp [partialGroupNetwork],
      fun _ ↦ by simp [partialGroupNetwork], fun _ ↦ by simp [partialGroupNetwork]⟩
  · rw [isTriangleTravelTime_iff]; intro u v w; dsimp [partialGroupNetwork]
    split_ifs with h₁ h₂ h₃ <;> subst_vars <;> first | omega | contradiction

/- Positive post-processing witness: `partialGroupPlan` is path-feasible with
`unservedGroupPenalty = 2` and `totalRouteDuration = 16`, violates `IsGroupCoupled`, and
`postProcessPartialPlan` removes the stranded sibling request `0` to achieve `IsPathFeasible`,
`IsGroupCoupled`, unchanged penalty `2`, and strictly reduced `totalRouteDuration = 10 < 16`. -/
example :
    let post := postProcessPartialPlan partialGroupNetwork partialGroupOf partialGroupPlan
    IsPathFeasible partialGroupNetwork partialGroupPlan ∧
      ¬ IsGroupCoupled partialGroupOf (servedPred partialGroupPlan) ∧
      unservedGroupPenalty partialGroupOf (servedPred partialGroupPlan) = 2 ∧
      totalRouteDuration partialGroupNetwork partialGroupPlan = 16 ∧
      IsPathFeasible partialGroupNetwork post ∧
      IsGroupCoupled partialGroupOf (servedPred post) ∧
      unservedGroupPenalty partialGroupOf (servedPred post) = 2 ∧
      post.routes 0 = [.startDepot 0, .pickup 2, .dropoff 2, .endDepot 0] ∧
      totalRouteDuration partialGroupNetwork post = 10 := by
  intro post
  have hprops := partialGroupNetwork_properties
  have hfeas : IsPathFeasible partialGroupNetwork partialGroupPlan := by
    rw [isPathFeasible_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rw [isSimplePath_iff]; fin_cases k <;> simp [partialGroupNetwork, partialGroupPlan]
    · rw [isTimeFeasibleRoute_iff]; fin_cases k <;> simp [partialGroupNetwork, partialGroupPlan]
    · rw [isLoadFeasibleRoute_iff]; fin_cases k <;> simp [partialGroupNetwork, partialGroupPlan]
    · intro v hv k₁ k₂ h₁ h₂
      fin_cases k₁ <;> fin_cases k₂ <;> try rfl
      · simp only [partialGroupPlan, List.mem_cons, List.not_mem_nil, or_false] at h₂
        rcases h₂ with rfl | rfl <;> simp at hv
      · simp only [partialGroupPlan, List.mem_cons, List.not_mem_nil, or_false] at h₁
        rcases h₁ with rfl | rfl <;> simp at hv
    · intro k k' h; fin_cases k <;> fin_cases k' <;> simp [partialGroupPlan] at h ⊢
    · intro k k' h; fin_cases k <;> fin_cases k' <;> simp [partialGroupPlan] at h ⊢
    · intro r k; fin_cases r <;> fin_cases k <;> simp [partialGroupPlan]
  have hserv0 : servedPred partialGroupPlan 0 = true :=
    (servedPred_eq_true_iff _ _).mpr ⟨0, by simp [partialGroupPlan]⟩
  have hserv1 : servedPred partialGroupPlan 1 = false :=
    (servedPred_eq_false_iff _ _).mpr fun k ↦ by fin_cases k <;> simp [partialGroupPlan]
  have hserv2 : servedPred partialGroupPlan 2 = true :=
    (servedPred_eq_true_iff _ _).mpr ⟨0, by simp [partialGroupPlan]⟩
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hpen : unservedGroupPenalty partialGroupOf (servedPred partialGroupPlan) = 2 := by
    have h0 : requesterSet partialGroupOf 0 = {0, 1} := by decide
    have h1 : requesterSet partialGroupOf 1 = {2} := by decide
    rw [unservedGroupPenalty_def, huniv, Finset.sum_pair (by decide)]
    simp [h0, h1, hserv0, hserv1, hserv2]
  have hdur_pre : totalRouteDuration partialGroupNetwork partialGroupPlan = 16 := by
    rw [totalRouteDuration_def, huniv, Finset.sum_pair (by decide)]
    simp [routeDuration_def, partialGroupNetwork, partialGroupPlan]
  have hdrop0 : hasUnservedGroupMember partialGroupOf partialGroupPlan 0 :=
    ⟨1, by decide, hserv1⟩
  have hdrop2 : ¬ hasUnservedGroupMember partialGroupOf partialGroupPlan 2 := by
    rintro ⟨r', hr', hf⟩
    fin_cases r' <;> simp [partialGroupOf, hserv2] at hr' hf
  have hroute0 : post.routes 0 = [.startDepot 0, .pickup 2, .dropoff 2, .endDepot 0] := by
    have hpr0 : partialGroupPlan.routes 0 =
        [.startDepot 0, .pickup 0, .pickup 2, .dropoff 0, .dropoff 2, .endDepot 0] := rfl
    rw [show post.routes 0 = removeRequestsRoute (hasUnservedGroupMember partialGroupOf
      partialGroupPlan) (partialGroupPlan.routes 0) from rfl, hpr0]
    simp [hdrop0, hdrop2]
  have hroute1 : post.routes 1 = [.startDepot 1, .endDepot 1] := by
    simp [post, partialGroupPlan]
  have hdur_post : totalRouteDuration partialGroupNetwork post = 10 := by
    rw [totalRouteDuration_def, huniv, Finset.sum_pair (by decide), hroute0, hroute1]
    simp [routeDuration_def, partialGroupNetwork]
  refine ⟨hfeas, fun hc ↦ ?_, hpen, hdur_pre,
    isPathFeasible_postProcessPartialPlan partialGroupOf hprops.1 hprops.2.2.1 hprops.2.2.2.1
      hprops.2.2.2.2.2 hfeas,
    isGroupCoupled_postProcessPartialPlan partialGroupNetwork partialGroupOf partialGroupPlan,
    (unservedGroupPenalty_postProcessPartialPlan_eq partialGroupNetwork partialGroupOf
      partialGroupPlan).trans hpen, hroute0, hdur_post⟩
  have h01 := hc 0 0 (by decide) 1 (by decide)
  simp [hserv0, hserv1] at h01

private def nonTriangleNetwork : VRPNetwork (Fin 2) (Fin 1) ℤ where
  graph := standardArcDigraph true
  serviceTime := fun _ ↦ 0
  travelTime u v := if u = v then 0 else if u = .startDepot 0 ∧ v = .pickup 1 then 10 else 1
  winStart := fun _ ↦ 0
  winEnd | .pickup 1 => 5 | _ => 20
  maxShift := 20
  demand | .pickup _ => 1 | .dropoff _ => -1 | _ => 0
  capacity := 2
  startTimes := {0}

private def nonTrianglePlan : RoutePlan (Fin 2) (Fin 1) ℤ where
  routes _ := [.startDepot 0, .pickup 0, .pickup 1, .dropoff 0, .dropoff 1, .endDepot 0]
  time | .pickup 0 => 1 | .pickup 1 => 2 | .dropoff 0 => 3 | .dropoff 1 => 4 | .endDepot 0 => 5
       | _ => 0
  load | .pickup 1 | .dropoff 1 => 1 | .dropoff 0 => 2 | _ => 0

private theorem nonTriangleNetwork_properties :
    IsWellPosedNetwork nonTriangleNetwork ∧ IsConsistentWindows nonTriangleNetwork ∧
      IsBalancedDemand nonTriangleNetwork ∧ IsStandardArcDomain nonTriangleNetwork.graph ∧
      HasShortcutClosure nonTriangleNetwork.graph ∧ ¬ IsTriangleTravelTime nonTriangleNetwork := by
  refine ⟨?_, by rw [isConsistentWindows_iff]; decide, by rw [isBalancedDemand_iff]; decide,
    isStandardArcDomain_standardArcDigraph true, hasShortcutClosure_standardArcDigraph,
    fun htri ↦ ?_⟩
  · rw [isWellPosedNetwork_iff]
    refine ⟨fun _ ↦ by simp [nonTriangleNetwork],
      fun u v ↦ by dsimp [nonTriangleNetwork]; split_ifs <;> omega,
      by simp [nonTriangleNetwork], by simp [nonTriangleNetwork],
      fun _ ↦ by simp [nonTriangleNetwork], fun _ ↦ by simp [nonTriangleNetwork],
      fun _ ↦ by simp [nonTriangleNetwork], fun _ ↦ by simp [nonTriangleNetwork]⟩
  · have h := (isTriangleTravelTime_iff nonTriangleNetwork).mp htri (.startDepot 0) (.pickup 0)
      (.pickup 1)
    simp [nonTriangleNetwork] at h

private theorem isPathFeasible_nonTrianglePlan :
    IsPathFeasible nonTriangleNetwork nonTrianglePlan := by
  rw [isPathFeasible_iff]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
    fun _ _ k₁ k₂ _ _ ↦ Subsingleton.elim k₁ k₂,
    fun k k' _ ↦ Subsingleton.elim k' k,
    fun k k' _ ↦ Subsingleton.elim k' k,
    fun r k ↦ by fin_cases r <;> fin_cases k <;> simp [nonTrianglePlan]⟩
  · rw [isSimplePath_iff]; fin_cases k; simp [nonTriangleNetwork, nonTrianglePlan]
  · rw [isTimeFeasibleRoute_iff]; fin_cases k; simp [nonTriangleNetwork, nonTrianglePlan]
  · rw [isLoadFeasibleRoute_iff]; fin_cases k; simp [nonTriangleNetwork, nonTrianglePlan]

/-- **Sharpness of `IsTriangleTravelTime` for shortcutting**: there exist a well-posed,
window-consistent, demand-balanced, shortcut-closed network `N` and a path-feasible plan `plan`
such that removing request `0` strictly increases `routeDuration` (`5 < 12`), makes
`removeRequestsPlan` path-infeasible, and admits no feasible retiming `time'` on the shortcut
route. -/
theorem exists_removeRequests_infeasible_without_triangle :
    ∃ (N : VRPNetwork (Fin 2) (Fin 1) ℤ) (plan : RoutePlan (Fin 2) (Fin 1) ℤ),
      IsWellPosedNetwork N ∧ IsConsistentWindows N ∧ IsBalancedDemand N ∧
        HasShortcutClosure N.graph ∧ ¬ IsTriangleTravelTime N ∧ IsPathFeasible N plan ∧
        routeDuration N (plan.routes 0) <
          routeDuration N (removeRequestsRoute (· = (0 : Fin 2)) (plan.routes 0)) ∧
        ¬ IsPathFeasible N (removeRequestsPlan N (· = (0 : Fin 2)) plan) ∧
        ¬ ∃ time' : Node (Fin 2) (Fin 1) → ℤ,
          IsTimeFeasibleRoute N (removeRequestsRoute (· = (0 : Fin 2)) (plan.routes 0)) time' := by
  have hprops := nonTriangleNetwork_properties
  have hroute : removeRequestsRoute (· = (0 : Fin 2)) (nonTrianglePlan.routes 0) =
      [.startDepot 0, .pickup 1, .dropoff 1, .endDepot 0] := by
    simp [nonTrianglePlan]
  refine ⟨nonTriangleNetwork, nonTrianglePlan, hprops.1, hprops.2.1, hprops.2.2.1,
    hprops.2.2.2.2.1, hprops.2.2.2.2.2, isPathFeasible_nonTrianglePlan, ?_, ?_, ?_⟩
  · rw [hroute]; simp [routeDuration_def, nonTriangleNetwork, nonTrianglePlan]
  · intro hfeas
    have hchain := ((isTimeFeasibleRoute_iff _ _ _).mp (hfeas.timeFeasible 0)).2.1
    simp [nonTriangleNetwork, nonTrianglePlan] at hchain
  · rintro ⟨time', ht⟩
    rw [isTimeFeasibleRoute_iff, hroute] at ht
    have hs : time' (.startDepot 0) = 0 := by
      simpa [nonTriangleNetwork] using ht.2.2.1 (.startDepot 0) rfl
    have hw : time' (.pickup 1) ≤ 5 := (ht.1 (.pickup 1) (by simp)).2
    have hstep : time' (.startDepot 0) + 0 + 10 ≤ time' (.pickup 1) := by
      simpa [nonTriangleNetwork] using ht.2.1.rel
    omega

end Witnesses

end PaperLib.VehicleRouting
