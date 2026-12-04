/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatrixTree.DirectedForest
public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
public import PaperLib.Combinatorics.MatrixTree.EulerianTrails
public import Mathlib.Data.ZMod.Basic

import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# The BEST Theorem and Determinantal Eulerian Circuit Enumeration

Bridges walk-based Eulerian trails and unrooted circuits (`DirectedMultigraph.EulerianTrail`,
`DirectedMultigraph.EdgeRootedEulerianCircuit`, `DirectedMultigraph.EulerianCircuit`) to the
permutation-based BEST bijection and counting formulas in
`PaperLib.Combinatorics.MatrixTree.Eulerian` (`DirectedMultigraph.IsEulerianCycle`,
`DirectedMultigraph.RootedEulerianTour`, `DirectedMultigraph.bestTourEquivLastExitArborescence`,
`DirectedMultigraph.card_eulerianCycle`), combines them with Tutte's directed matrix-tree theorem
(`PaperLib.Combinatorics.MatrixTree.DirectedLaplacian`) and Cayley's in-forest formula
(`PaperLib.Combinatorics.MatrixTree.DirectedForest`), and evaluates the resulting formulas on
canonical benchmark families alongside hypothesis-sharpness witnesses.

## Main declarations

- `DirectedMultigraph.instDecidableReachesIn`, `DirectedMultigraph.instDecidableIsInArborescence`,
  `DirectedMultigraph.IsInArborescence.outEdge`,
  `DirectedMultigraph.IsInArborescence.eq_of_outEdge_eq`
- `DirectedMultigraph.freeOutEdges`, `DirectedMultigraph.card_freeOutEdges`,
  `DirectedMultigraph.LocalExitSystem`, `DirectedMultigraph.card_localExitSystem`
- `DirectedMultigraph.edgeRootedEulerianCircuitEquivEulerianCycle`,
  `DirectedMultigraph.edgeRootedEulerianCircuitEquivRootedEulerianTour`,
  `DirectedMultigraph.eulerianCircuitEquivEulerianCycle`,
  `DirectedMultigraph.closedEulerianTrailEquivRootedEulerianTour`,
  `DirectedMultigraph.bestEquivEdgeRooted`
- `DirectedMultigraph.card_edgeRootedEulerianCircuit_eq`,
  `DirectedMultigraph.card_eulerianCircuit_eq_best`,
  `DirectedMultigraph.card_eulerianTrail_self_eq_best`,
  `DirectedMultigraph.card_isInArborescence_eq_of_isBalanced`
- `DirectedMultigraph.natCast_card_isInArborescence_eq_det_outLaplacianMatrix`,
  `DirectedMultigraph.det_submatrix_outLaplacianMatrix_one_eq_of_isBalanced`,
  `DirectedMultigraph.natCast_card_eulerianCircuit_eq_det_mul`,
  `DirectedMultigraph.natCast_card_eulerianTrail_self_eq_det_mul`
- `DirectedMultigraph.witness_best_unbalanced_sharpness`, `DirectedMultigraph.bidirectedCycle`,
  `DirectedMultigraph.card_isInArborescence_bidirectedCycle`,
  `DirectedMultigraph.card_eulerianCircuit_bidirectedCycle`,
  `DirectedMultigraph.card_eulerianTrail_self_bidirectedCycle`, `DirectedMultigraph.bidirectedStar`,
  `DirectedMultigraph.card_isInArborescence_bidirectedStar`,
  `DirectedMultigraph.card_eulerianCircuit_bidirectedStar`,
  `DirectedMultigraph.card_eulerianTrail_self_bidirectedStar_center`,
  `DirectedMultigraph.card_eulerianTrail_self_bidirectedStar_leaf`,
  `DirectedMultigraph.card_isInArborescence_completeLooplessDigraph`,
  `DirectedMultigraph.det_submatrix_outLaplacianMatrix_completeLooplessDigraph`,
  `DirectedMultigraph.card_eulerianCircuit_completeLooplessDigraph`,
  `DirectedMultigraph.card_eulerianTrail_self_completeLooplessDigraph`
-/

public section

open scoped BigOperators Matrix

namespace DirectedMultigraph

/-! ### Computable Decidability of Directed Reachability and In-Arborescences -/

section DecidableInArborescence

variable {V E : Type*}

/-- Backward one-step vertex expansion along edges of `T`. -/
def reachBackStep [DecidableEq V] (G : DirectedMultigraph V E) (T : Finset E) (S : Finset V) :
    Finset V :=
  S ∪ (T.filter fun e ↦ G.tgt e ∈ S).image G.src

private theorem iterate_reachBackStep_mono [DecidableEq V] (G : DirectedMultigraph V E)
    (T : Finset E) (S : Finset V) : Monotone (fun k : ℕ ↦ (G.reachBackStep T)^[k] S) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [Function.iterate_succ_apply']; exact Finset.subset_union_left

private theorem reachesIn_of_mem_iterate_reachBackStep [DecidableEq V]
    (G : DirectedMultigraph V E) (T : Finset E) (r : V) :
    ∀ {k : ℕ} {v : V}, v ∈ (G.reachBackStep T)^[k] {r} → G.ReachesIn T v r
  | 0, _, hv => Finset.mem_singleton.mp hv ▸ ReachesIn.refl G T r
  | k + 1, _, hv => by
    rw [Function.iterate_succ_apply', reachBackStep, Finset.mem_union] at hv
    rcases hv with hv | hv
    · exact reachesIn_of_mem_iterate_reachBackStep G T r hv
    · rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
      rcases Finset.mem_filter.mp he with ⟨heT, htgt⟩
      exact (ReachesIn.single heT).trans (reachesIn_of_mem_iterate_reachBackStep G T r htgt)

private theorem iterate_card_reachBackStep_fixed [Fintype V] [DecidableEq V]
    (G : DirectedMultigraph V E) (T : Finset E) (r : V) :
    G.reachBackStep T ((G.reachBackStep T)^[Fintype.card V] {r}) =
      (G.reachBackStep T)^[Fintype.card V] {r} := by
  by_contra hne
  have hstrict : ∀ i < Fintype.card V,
      ((G.reachBackStep T)^[i] {r}).card < ((G.reachBackStep T)^[i + 1] {r}).card := fun i hi ↦ by
    refine Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ hne ?_⟩)
    · rw [Function.iterate_succ_apply']; exact Finset.subset_union_left
    · have hfix : ∀ d : ℕ, (G.reachBackStep T)^[i + d] {r} = (G.reachBackStep T)^[i] {r} := by
        intro d; induction d with
        | zero => rfl
        | succ d ih =>
          calc (G.reachBackStep T)^[i + (d + 1)] {r}
              = G.reachBackStep T ((G.reachBackStep T)^[i + d] {r}) :=
                Function.iterate_succ_apply' _ _ _
            _ = G.reachBackStep T ((G.reachBackStep T)^[i] {r}) := by rw [ih]
            _ = (G.reachBackStep T)^[i + 1] {r} := (Function.iterate_succ_apply' _ _ _).symm
            _ = (G.reachBackStep T)^[i] {r} := heq.symm
      have h1 := hfix (Fintype.card V - i); have h2 := hfix (Fintype.card V - i + 1)
      rw [Nat.add_sub_of_le hi.le] at h1
      rw [show i + (Fintype.card V - i + 1) = Fintype.card V + 1 by omega,
        Function.iterate_succ_apply'] at h2
      exact h2.trans h1.symm
  have hlb : ∀ j ≤ Fintype.card V, j + 1 ≤ ((G.reachBackStep T)^[j] {r}).card := by
    intro j hj; induction j with
    | zero => simp
    | succ j ih =>
      have := ih (Nat.le_of_succ_le hj); have := hstrict j (Nat.lt_of_succ_le hj); omega
  have := Finset.card_le_univ ((G.reachBackStep T)^[Fintype.card V] {r})
  have := hlb (Fintype.card V) le_rfl; omega

/-- Finite-step characterization of `G.ReachesIn T u r` via `G.reachBackStep T`. -/
theorem reachesIn_iff_mem_iterate_reachBackStep [Fintype V] [DecidableEq V]
    (G : DirectedMultigraph V E) (T : Finset E) (u r : V) :
    G.ReachesIn T u r ↔ u ∈ (G.reachBackStep T)^[Fintype.card V] {r} := by
  refine ⟨fun h ↦ ?_, reachesIn_of_mem_iterate_reachBackStep G T r⟩
  have hfix := iterate_card_reachBackStep_fixed G T r
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact iterate_reachBackStep_mono G T {r} (Nat.zero_le _) (Finset.mem_singleton_self r)
  | @head _ _ hstep _ ih =>
    rcases hstep with ⟨e, heT, rfl, rfl⟩; rw [← hfix]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heT, ih⟩, rfl⟩)

/-- Computable decidability of directed reachability `G.ReachesIn T u v` on finite vertex types.
-/
instance instDecidableReachesIn [Fintype V] [DecidableEq V]
    (G : DirectedMultigraph V E) (T : Finset E) (u v : V) : Decidable (G.ReachesIn T u v) :=
  decidable_of_iff (u ∈ (G.reachBackStep T)^[Fintype.card V] {v})
    (by exact (G.reachesIn_iff_mem_iterate_reachBackStep T u v).symm)

/-- Computable decidability of the in-arborescence predicate `G.IsInArborescence r T` on finite
vertex types. -/
instance instDecidableIsInArborescence [Fintype V] [DecidableEq V]
    (G : DirectedMultigraph V E) (r : V) (T : Finset E) : Decidable (G.IsInArborescence r T) :=
  decidable_of_iff
    ((T.filter fun e ↦ G.src e = r).card = 0 ∧
      (∀ v : V, v ≠ r → (T.filter fun e ↦ G.src e = v).card = 1) ∧ ∀ v : V, G.ReachesIn T v r)
    (by exact (G.isInArborescence_iff_card r T).symm)

end DecidableInArborescence

/-! ### Arborescence Outgoing Edges and Local Exit Systems -/

section LocalExitSystems

variable {V E : Type*}

/-- Unique outgoing edge in an `r`-rooted in-arborescence `T` leaving a non-root vertex `v ≠ r`,
extracted via `DirectedMultigraph.inArborescenceEquivAcyclicChoice`. -/
@[expose] noncomputable def IsInArborescence.outEdge [Fintype V] {G : DirectedMultigraph V E}
    {r : V} {T : Finset E} (hT : G.IsInArborescence r T) {v : V} (hv : v ≠ r) : E :=
  (G.inArborescenceEquivAcyclicChoice r ⟨T, hT⟩).1 ⟨v, hv⟩

/-- Definitional expansion of `DirectedMultigraph.IsInArborescence.outEdge`. -/
theorem IsInArborescence.outEdge_def [Fintype V] {G : DirectedMultigraph V E} {r : V}
    {T : Finset E} (hT : G.IsInArborescence r T) {v : V} (hv : v ≠ r) :
    hT.outEdge hv = (G.inArborescenceEquivAcyclicChoice r ⟨T, hT⟩).1 ⟨v, hv⟩ := rfl

/-- The outgoing arborescence edge `hT.outEdge hv` belongs to `T`. -/
@[simp] theorem IsInArborescence.outEdge_mem [Fintype V] {G : DirectedMultigraph V E} {r : V}
    {T : Finset E} (hT : G.IsInArborescence r T) {v : V} (hv : v ≠ r) : hT.outEdge hv ∈ T :=
  G.inArborescenceEquivAcyclicChoice_apply_mem r ⟨T, hT⟩ ⟨v, hv⟩

/-- The source of `hT.outEdge hv` is `v`. -/
@[simp, grind =] theorem IsInArborescence.src_outEdge [Fintype V] {G : DirectedMultigraph V E}
    {r : V} {T : Finset E} (hT : G.IsInArborescence r T) {v : V} (hv : v ≠ r) :
    G.src (hT.outEdge hv) = v :=
  G.inArborescenceEquivAcyclicChoice_apply_src r ⟨T, hT⟩ ⟨v, hv⟩

/-- Uniqueness of `hT.outEdge hv` as the sole edge of `T` with source `v`. -/
theorem IsInArborescence.eq_outEdge_of_mem [Fintype V] {G : DirectedMultigraph V E} {r : V}
    {T : Finset E} (hT : G.IsInArborescence r T) {v : V} (hv : v ≠ r) {e : E} (he : e ∈ T)
    (hsrc : G.src e = v) : e = hT.outEdge hv :=
  (hT.2.1 v hv).unique ⟨he, hsrc⟩ ⟨hT.outEdge_mem hv, hT.src_outEdge hv⟩

/-- For `v ≠ r`, `hT.outEdge hv` belongs to `G.outEdges v`. -/
theorem IsInArborescence.outEdge_mem_outEdges [Fintype V] [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} {r : V} {T : Finset E} (hT : G.IsInArborescence r T)
    {v : V} (hv : v ≠ r) : hT.outEdge hv ∈ G.outEdges v :=
  (G.mem_outEdges v _).mpr (hT.src_outEdge hv)

/-- Characterization of membership in an `r`-rooted in-arborescence via `outEdge`. -/
theorem IsInArborescence.mem_iff_exists_outEdge [Fintype V] {G : DirectedMultigraph V E} {r : V}
    {T : Finset E} (hT : G.IsInArborescence r T) (e : E) :
    e ∈ T ↔ ∃ hv : G.src e ≠ r, hT.outEdge hv = e :=
  ⟨fun he ↦ ⟨hT.1 e he, (hT.eq_outEdge_of_mem (hT.1 e he) he rfl).symm⟩,
    fun ⟨hv, heq⟩ ↦ heq ▸ hT.outEdge_mem hv⟩

/-- Two `r`-rooted in-arborescences with identical outgoing edges away from `r` are equal. -/
theorem IsInArborescence.eq_of_outEdge_eq [Fintype V] {G : DirectedMultigraph V E} {r : V}
    {T₁ T₂ : Finset E} (hT₁ : G.IsInArborescence r T₁) (hT₂ : G.IsInArborescence r T₂)
    (h : ∀ (v : V) (hv : v ≠ r), hT₁.outEdge hv = hT₂.outEdge hv) : T₁ = T₂ := by
  ext e; rw [hT₁.mem_iff_exists_outEdge, hT₂.mem_iff_exists_outEdge]
  exact exists_congr fun hv ↦ by rw [h (G.src e) hv]

/-- Finset of non-reserved outgoing edges at `v` relative to an initial edge `e₀` and an
`(G.src e₀)`-rooted in-arborescence `T`: deletes `e₀` at `G.src e₀` and deletes `hT.outEdge hv`
at every `v ≠ G.src e₀`. -/
@[expose] noncomputable def freeOutEdges [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (e₀ : E) {T : Finset E}
    (hT : G.IsInArborescence (G.src e₀) T) (v : V) : Finset E :=
  if hv : v = G.src e₀ then (G.outEdges v).erase e₀ else (G.outEdges v).erase (hT.outEdge hv)

/-- Definitional expansion of `DirectedMultigraph.freeOutEdges`. -/
theorem freeOutEdges_def [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (e₀ : E) {T : Finset E}
    (hT : G.IsInArborescence (G.src e₀) T) (v : V) :
    G.freeOutEdges e₀ hT v =
      if hv : v = G.src e₀ then (G.outEdges v).erase e₀
      else (G.outEdges v).erase (hT.outEdge hv) := rfl

@[simp, grind =] theorem freeOutEdges_src [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (e₀ : E) {T : Finset E} (hT : G.IsInArborescence (G.src e₀) T) :
    G.freeOutEdges e₀ hT (G.src e₀) = (G.outEdges (G.src e₀)).erase e₀ := by
  simp [freeOutEdges]

@[simp, grind =] theorem freeOutEdges_of_ne [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : DirectedMultigraph V E) (e₀ : E) {T : Finset E}
    (hT : G.IsInArborescence (G.src e₀) T) {v : V} (hv : v ≠ G.src e₀) :
    G.freeOutEdges e₀ hT v = (G.outEdges v).erase (hT.outEdge hv) := by
  simp [freeOutEdges, hv]

/-- Every non-reserved outgoing edge at `v` belongs to `G.outEdges v`. -/
theorem freeOutEdges_subset_outEdges [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (e₀ : E) {T : Finset E}
    (hT : G.IsInArborescence (G.src e₀) T) (v : V) : G.freeOutEdges e₀ hT v ⊆ G.outEdges v := by
  rw [freeOutEdges_def]; split_ifs <;> exact Finset.erase_subset _ _

/-- Existence of an edge `e₀` and an `(G.src e₀)`-rooted in-arborescence forces positive
out-degree at every vertex of `G`. -/
theorem outdeg_pos_of_isInArborescence [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (e₀ : E) {T : Finset E}
    (hT : G.IsInArborescence (G.src e₀) T) (v : V) : 0 < G.outdeg v := by
  rw [outdeg_def, Finset.card_pos]; by_cases hv : v = G.src e₀
  · exact ⟨e₀, (G.mem_outEdges v e₀).mpr hv.symm⟩
  · obtain ⟨e, ⟨-, hsrc⟩, -⟩ := hT.2.1 v hv
    exact ⟨e, (G.mem_outEdges v e).mpr hsrc⟩

@[simp, grind =] theorem card_freeOutEdges [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (e₀ : E) {T : Finset E}
    (hT : G.IsInArborescence (G.src e₀) T) (v : V) :
    (G.freeOutEdges e₀ hT v).card = G.outdeg v - 1 := by
  rw [freeOutEdges_def, outdeg_def]; split_ifs with hv
  · exact Finset.card_erase_of_mem ((G.mem_outEdges v e₀).mpr hv.symm)
  · exact Finset.card_erase_of_mem (hT.outEdge_mem_outEdges hv)

/-- An `(e₀, T)`-compatible local exit system on `G`, assigning to each vertex `v : V` a bijective
linear enumeration `Fin (G.outdeg v - 1) ≃ G.freeOutEdges e₀ hT v` of its non-reserved outgoing
edges. -/
@[expose] noncomputable def LocalExitSystem [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : DirectedMultigraph V E) (e₀ : E) {T : Finset E}
    (hT : G.IsInArborescence (G.src e₀) T) : Type _ :=
  ∀ v : V, Fin (G.outdeg v - 1) ≃ G.freeOutEdges e₀ hT v

/-- Definitional expansion of `DirectedMultigraph.LocalExitSystem`. -/
theorem localExitSystem_def [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (e₀ : E) {T : Finset E} (hT : G.IsInArborescence (G.src e₀) T) :
    G.LocalExitSystem e₀ hT = ∀ v : V, Fin (G.outdeg v - 1) ≃ G.freeOutEdges e₀ hT v := rfl

/-- Finite type instance for `(e₀, T)`-compatible local exit systems `G.LocalExitSystem e₀ hT`.
-/
noncomputable instance instFintypeLocalExitSystem [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : DirectedMultigraph V E) (e₀ : E) {T : Finset E}
    (hT : G.IsInArborescence (G.src e₀) T) : Fintype (G.LocalExitSystem e₀ hT) :=
  inferInstanceAs (Fintype (∀ v : V, Fin (G.outdeg v - 1) ≃ G.freeOutEdges e₀ hT v))

/-- For any `(G.src e₀)`-rooted in-arborescence `T`, the number of `(e₀, T)`-compatible local exit
systems equals `∏ v : V, (G.outdeg v - 1).factorial`. -/
theorem card_localExitSystem [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (e₀ : E) {T : Finset E} (hT : G.IsInArborescence (G.src e₀) T) :
    Fintype.card (G.LocalExitSystem e₀ hT) = ∏ v : V, (G.outdeg v - 1).factorial := by
  change Fintype.card (∀ v : V, Fin (G.outdeg v - 1) ≃ G.freeOutEdges e₀ hT v) = _
  rw [Fintype.card_pi]; refine Finset.prod_congr rfl fun v _ ↦ ?_
  let ev : G.freeOutEdges e₀ hT v ≃ Fin (G.outdeg v - 1) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, G.card_freeOutEdges e₀ hT v])
  let eqv : (Fin (G.outdeg v - 1) ≃ G.freeOutEdges e₀ hT v) ≃
      Equiv.Perm (Fin (G.outdeg v - 1)) :=
    { toFun := fun f ↦ f.trans ev, invFun := fun p ↦ p.trans ev.symm
      left_inv := fun f ↦ by ext i; simp
      right_inv := fun p ↦ by ext i; simp }
  rw [Fintype.card_congr eqv, Fintype.card_perm, Fintype.card_fin]

end LocalExitSystems

/-! ### Bridging Trail-Based and Permutation-Based Eulerian Circuits and the BEST Theorem -/

section EulerianBridge

variable {V E : Type*}

private lemma finRotate_last {m : ℕ} (hm : 0 < m) (k : Fin m) (hk : k.1 = m - 1) :
    finRotate m k = ⟨0, hm⟩ := by
  have _ : NeZero m := ⟨hm.ne'⟩
  apply Fin.ext
  rw [finRotate_apply]
  simp [Fin.val_add, hk, Nat.sub_add_cancel hm]

private lemma finRotate_lt {m : ℕ} (k : Fin m) (hk : k.1 + 1 < m) :
    finRotate m k = ⟨k.1 + 1, hk⟩ := by
  have _ : NeZero m := ⟨(Nat.zero_lt_of_lt hk).ne'⟩
  apply Fin.ext
  rw [finRotate_apply]
  simp [Fin.val_add, Nat.mod_eq_of_lt hk]

private noncomputable def eulerianCycleToEdgeRooted [Fintype E]
    (G : DirectedMultigraph V E) (e₀ : E) (σ : {σ : Equiv.Perm E // G.IsEulerianCycle σ}) :
    G.EdgeRootedEulerianCircuit e₀ :=
  let φ := tourEdgeEquiv σ.2 e₀
  have hm_pos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
  have hl_ne : List.ofFn φ ≠ [] := by simp [hm_pos.ne']
  have hhd0 : φ ⟨0, hm_pos⟩ = e₀ := tourEdgeEquiv_zero σ.2 e₀ hm_pos
  have hhd : (List.ofFn φ).head? = some e₀ := by
    rw [List.head?_eq_getElem?, List.getElem?_ofFn]
    simp [hm_pos, hhd0]
  have hhw : G.IsWalkEdgeList (G.src e₀) (G.src e₀) (List.ofFn φ) := by
    obtain ⟨a, as, hl⟩ := List.exists_cons_of_ne_nil hl_ne
    rw [hl, isWalkEdgeList_cons]
    have ha0 : a = e₀ := by
      have := congrArg List.head? hl
      rw [hhd] at this; simp at this; exact this.symm
    have hchain : (List.ofFn φ).IsChain (fun e₁ e₂ ↦ G.tgt e₁ = G.src e₂) := by
      rw [List.isChain_iff_getElem]; intro i hi
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn]
      dsimp only [φ]
      rw [tourEdgeEquiv_apply, tourEdgeEquiv_apply, pow_succ', Equiv.Perm.mul_apply, ← σ.2.2]
    have hlast : G.tgt ((List.ofFn φ).getLast hl_ne) = G.src e₀ := by
      have hgl : (List.ofFn φ).getLast hl_ne =
          φ ⟨Fintype.card E - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ := by
        rw [List.getLast_eq_getElem]; simp
      rw [hgl, σ.2.2, ← tourEdgeEquiv_permCongr_finRotate σ.2 e₀, Equiv.permCongr_apply,
        Equiv.symm_apply_apply, finRotate_last hm_pos _ rfl, hhd0]
    refine ⟨ha0 ▸ rfl, hl ▸ hchain, ?_⟩
    simpa [hl] using hlast
  EdgeRootedEulerianCircuit.ofEdgeList (List.ofFn φ) hhw (List.nodup_ofFn.mpr φ.injective)
    (fun e ↦ List.mem_ofFn.mpr ⟨φ.symm e, φ.apply_symm_apply e⟩) hhd

/-- Canonical bijection between `e₀`-rooted Eulerian circuits `G.EdgeRootedEulerianCircuit e₀`
(walk-based) and Eulerian cycle permutations `{σ : Equiv.Perm E // G.IsEulerianCycle σ}`
(`PaperLib.Combinatorics.MatrixTree.Eulerian`). -/
noncomputable def edgeRootedEulerianCircuitEquivEulerianCycle [Fintype E]
    (G : DirectedMultigraph V E) (e₀ : E) :
    G.EdgeRootedEulerianCircuit e₀ ≃ {σ : Equiv.Perm E // G.IsEulerianCycle σ} where
  toFun C :=
    let _ := Classical.decEq E
    let φ := (G.eulerianTrailEquivFinEquiv (G.src e₀) (G.src e₀) C.toEulerianTrail).1
    ⟨φ.permCongr (finRotate (Fintype.card E)), by
      have hm_pos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
      have hofFn : List.ofFn φ = Walk.edgeList C.toEulerianTrail.walk :=
        list_ofFn_eulerianTrailEquivFinEquiv C.toEulerianTrail
      have hφ0 : φ ⟨0, hm_pos⟩ = e₀ := by
        have hhd := C.head?_edgeList
        rw [← hofFn, List.head?_eq_getElem?, List.getElem?_ofFn] at hhd
        simpa [hm_pos] using hhd
      have hw := Walk.isWalkEdgeList C.toEulerianTrail.walk
      rw [← hofFn] at hw
      obtain ⟨a, as, hl⟩ := List.exists_cons_of_ne_nil (by simp [hm_pos.ne'] : List.ofFn φ ≠ [])
      rw [hl, isWalkEdgeList_cons] at hw
      have hchain : (List.ofFn φ).IsChain (fun e₁ e₂ ↦ G.tgt e₁ = G.src e₂) := by
        rw [hl]; exact hw.2.1
      have hlast : G.tgt ((List.ofFn φ).getLast (by simp [hm_pos.ne'])) = G.src e₀ := by
        simpa [hl] using hw.2.2
      refine ⟨?_, fun e ↦ ?_⟩
      · rw [Equiv.orbitCount_permCongr, TauCeti.orbitCount_finRotate]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hm_pos.ne'
      · obtain ⟨k, rfl⟩ := φ.surjective e
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt k.2) with hk_last | hk_lt
        · have hk_eq : k = ⟨Fintype.card E - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ := Fin.ext hk_last
          rw [finRotate_last hm_pos k hk_last, hφ0]
          have hget : (List.ofFn φ).getLast (by simp [hm_pos.ne']) = φ k := by
            rw [List.getLast_eq_getElem]; simp [hk_eq]
          exact hget ▸ hlast
        · have hk1 : k.1 + 1 < Fintype.card E := by omega
          rw [finRotate_lt k hk1]
          have hc := (List.isChain_iff_getElem.mp hchain) k.1 (by simp [hk1])
          simpa using hc⟩
  invFun := eulerianCycleToEdgeRooted G e₀
  left_inv C := by
    let _ := Classical.decEq E
    apply EdgeRootedEulerianCircuit.edgeList_injective
    dsimp only [eulerianCycleToEdgeRooted]
    rw [EdgeRootedEulerianCircuit.edgeList_ofEdgeList]
    have hm_pos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
    let φ := (G.eulerianTrailEquivFinEquiv (G.src e₀) (G.src e₀) C.toEulerianTrail).1
    have hofFn : List.ofFn φ = Walk.edgeList C.toEulerianTrail.walk :=
      list_ofFn_eulerianTrailEquivFinEquiv C.toEulerianTrail
    have hφ0 : φ ⟨0, hm_pos⟩ = e₀ := by
      have hhd := C.head?_edgeList
      rw [← hofFn, List.head?_eq_getElem?, List.getElem?_ofFn] at hhd
      simpa [hm_pos] using hhd
    have hpow : ∀ (j : ℕ) (hj : j < Fintype.card E),
        ((φ.permCongr (finRotate (Fintype.card E))) ^ j) e₀ = φ ⟨j, hj⟩ := by
      intro j; induction j with
      | zero => intro _; exact hφ0.symm
      | succ j ih =>
        intro hj
        have ih' := ih (Nat.lt_of_succ_lt hj)
        rw [pow_succ', Equiv.Perm.mul_apply, ih', Equiv.permCongr_apply, Equiv.symm_apply_apply,
          finRotate_lt ⟨j, Nat.lt_of_succ_lt hj⟩ hj]
    rw [← hofFn]
    congr 1; ext k; exact hpow k.1 k.2
  right_inv σ := by
    let _ := Classical.decEq E
    apply Subtype.ext
    dsimp only
    let C' := eulerianCycleToEdgeRooted G e₀ σ
    have hofFn : List.ofFn
        (G.eulerianTrailEquivFinEquiv (G.src e₀) (G.src e₀) C'.toEulerianTrail).1 =
        List.ofFn (tourEdgeEquiv σ.2 e₀) := by
      rw [list_ofFn_eulerianTrailEquivFinEquiv]
      dsimp only [C', eulerianCycleToEdgeRooted]
      rw [EdgeRootedEulerianCircuit.edgeList_ofEdgeList]
    have hφ : (G.eulerianTrailEquivFinEquiv (G.src e₀) (G.src e₀) C'.toEulerianTrail).1 =
        tourEdgeEquiv σ.2 e₀ := by
      ext k
      have hk := congrArg (fun l : List E ↦ l[k.1]?) hofFn
      simp only [List.getElem?_ofFn, k.2, ↓reduceDIte, Option.some.injEq] at hk
      exact hk
    rw [hφ]
    exact tourEdgeEquiv_permCongr_finRotate σ.2 e₀

/-- Canonical bijection between `G.EdgeRootedEulerianCircuit e₀` and rooted Eulerian tours in
`G.RootedEulerianTour` whose starting edge equals `e₀`. -/
noncomputable def edgeRootedEulerianCircuitEquivRootedEulerianTour [Fintype E]
    (G : DirectedMultigraph V E) (e₀ : E) :
    G.EdgeRootedEulerianCircuit e₀ ≃ {t : G.RootedEulerianTour // t.start = e₀} :=
  (G.edgeRootedEulerianCircuitEquivEulerianCycle e₀).trans
    { toFun := fun σ ↦ ⟨⟨e₀, σ.1, σ.2⟩, rfl⟩
      invFun := fun t ↦ ⟨t.1.perm, t.1.isEulerianCycle⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun t ↦ Subtype.ext (RootedEulerianTour.ext t.2.symm rfl) }

/-- Canonical bijection between unrooted Eulerian circuits `G.EulerianCircuit` (`EulerianTrails`)
and Eulerian cycle permutations `{σ : Equiv.Perm E // G.IsEulerianCycle σ}` (`Eulerian`) when `E`
is nonempty. -/
noncomputable def eulerianCircuitEquivEulerianCycle [Fintype E] [Nonempty E]
    (G : DirectedMultigraph V E) :
    G.EulerianCircuit ≃ {σ : Equiv.Perm E // G.IsEulerianCycle σ} :=
  (G.eulerianCircuitEquivEdgeRooted (Classical.arbitrary E)).trans
    (G.edgeRootedEulerianCircuitEquivEulerianCycle (Classical.arbitrary E))

/-- Canonical bijection between bundled closed Eulerian trails `G.ClosedEulerianTrail` and rooted
Eulerian tours `G.RootedEulerianTour` (`Eulerian`) when `E` is nonempty. -/
noncomputable def closedEulerianTrailEquivRootedEulerianTour [Fintype E] [Nonempty E]
    (G : DirectedMultigraph V E) : G.ClosedEulerianTrail ≃ G.RootedEulerianTour where
  toFun c :=
    have hne : Walk.edgeList c.2.walk ≠ [] :=
      List.ne_nil_of_mem (c.2.isEulerian.2 (Classical.arbitrary E))
    let e₀ := (Walk.edgeList c.2.walk).head hne
    have hsrc : G.src e₀ = c.1 := Walk.src_head_edgeList c.2.walk hne
    let C : G.EdgeRootedEulerianCircuit e₀ :=
      { toEulerianTrail := c.2.castEndpoints hsrc.symm hsrc.symm
        head?_edgeList := by
          rw [EulerianTrail.edgeList_castEndpoints]; exact List.head?_eq_some_head hne }
    let σ := G.edgeRootedEulerianCircuitEquivEulerianCycle e₀ C
    ⟨e₀, σ.1, σ.2⟩
  invFun t :=
    let C := (G.edgeRootedEulerianCircuitEquivEulerianCycle t.start).symm
      ⟨t.perm, t.isEulerianCycle⟩
    ⟨G.src t.start, C.toEulerianTrail⟩
  left_inv := by
    rintro ⟨v, c⟩
    have hne : Walk.edgeList c.walk ≠ [] :=
      List.ne_nil_of_mem (c.isEulerian.2 (Classical.arbitrary E))
    refine (ClosedEulerianTrail.eq_of_edgeList_eq hne ?_).symm
    dsimp only
    let e₀ := (Walk.edgeList c.walk).head hne
    have hsrc : G.src e₀ = v := Walk.src_head_edgeList c.walk hne
    let C : G.EdgeRootedEulerianCircuit e₀ :=
      { toEulerianTrail := c.castEndpoints hsrc.symm hsrc.symm
        head?_edgeList := by
          rw [EulerianTrail.edgeList_castEndpoints]; exact List.head?_eq_some_head hne }
    have hleft := Equiv.symm_apply_apply (G.edgeRootedEulerianCircuitEquivEulerianCycle e₀) C
    change Walk.edgeList c.walk =
      Walk.edgeList ((G.edgeRootedEulerianCircuitEquivEulerianCycle e₀).symm
        (G.edgeRootedEulerianCircuitEquivEulerianCycle e₀ C)).toEulerianTrail.walk
    rw [hleft]
    exact (EulerianTrail.edgeList_castEndpoints hsrc.symm hsrc.symm c).symm
  right_inv t := by
    let C := (G.edgeRootedEulerianCircuitEquivEulerianCycle t.start).symm
      ⟨t.perm, t.isEulerianCycle⟩
    have hne : Walk.edgeList C.toEulerianTrail.walk ≠ [] :=
      List.ne_nil_of_mem (C.toEulerianTrail.isEulerian.2 t.start)
    have hhead : (Walk.edgeList C.toEulerianTrail.walk).head hne = t.start := by
      apply Option.some_inj.mp
      rw [← List.head?_eq_some_head, C.head?_edgeList]
    apply RootedEulerianTour.ext hhead
    dsimp only
    have hC_eq : ∀ {e₁ e₂ : E} (he : e₁ = e₂) (X : G.EdgeRootedEulerianCircuit e₂)
        (hsrc₁ hsrc₂ : G.src e₂ = G.src e₁)
        (hhd : (Walk.edgeList (X.toEulerianTrail.castEndpoints hsrc₁ hsrc₂).walk).head? =
          some e₁),
        (G.edgeRootedEulerianCircuitEquivEulerianCycle e₁
          { toEulerianTrail := X.toEulerianTrail.castEndpoints hsrc₁ hsrc₂
            head?_edgeList := hhd }).1 =
          (G.edgeRootedEulerianCircuitEquivEulerianCycle e₂ X).1 := by
      rintro e₁ _ rfl X hsrc₁ hsrc₂ hhd
      have hX : ({ toEulerianTrail := X.toEulerianTrail.castEndpoints hsrc₁ hsrc₂
                   head?_edgeList := hhd } : G.EdgeRootedEulerianCircuit e₁) = X := by
        apply EdgeRootedEulerianCircuit.edgeList_injective
        exact EulerianTrail.edgeList_castEndpoints hsrc₁ hsrc₂ X.toEulerianTrail
      rw [hX]
    rw [hC_eq hhead C]
    exact congrArg Subtype.val
      ((G.edgeRootedEulerianCircuitEquivEulerianCycle t.start).apply_symm_apply
        ⟨t.perm, t.isEulerianCycle⟩)

private theorem exitOrderingOfTour_zero_eq [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hpos : ∀ u : V, 0 < G.outdeg u) (t : G.RootedEulerianTour) :
    (exitOrderingOfTour t (G.src t.start) ⟨0, hpos (G.src t.start)⟩).1 = t.start := by
  let r := G.src t.start
  let φ := tourEdgeEquiv t.isEulerianCycle t.start
  let s : Finset (Fin (Fintype.card E)) := (G.outEdges r).image φ.symm
  have hm_pos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr t.isEulerianCycle.nonempty_edge
  have hs : s.card = G.outdeg r := by
    rw [Finset.card_image_of_injective _ φ.symm.injective, G.outdeg_def]
  have hmem0 : ⟨0, hm_pos⟩ ∈ s := by
    refine Finset.mem_image.mpr ⟨t.start, (G.mem_outEdges r t.start).mpr rfl, ?_⟩
    rw [← tourEdgeEquiv_zero t.isEulerianCycle t.start hm_pos, φ.symm_apply_apply]
  have hle : (s.orderIsoOfFin hs ⟨0, hpos r⟩).1 ≤ ⟨0, hm_pos⟩ := by
    let j := (s.orderIsoOfFin hs).symm ⟨⟨0, hm_pos⟩, hmem0⟩
    have hj : (⟨0, hpos r⟩ : Fin (G.outdeg r)) ≤ j := Nat.zero_le _
    have hmap : (s.orderIsoOfFin hs ⟨0, hpos r⟩ : Fin (Fintype.card E)) ≤
        (s.orderIsoOfFin hs j : Fin (Fintype.card E)) :=
      Subtype.coe_le_coe.mpr ((s.orderIsoOfFin hs).monotone hj)
    simpa [j] using hmap
  have h0 : (s.orderIsoOfFin hs ⟨0, hpos r⟩).1 = ⟨0, hm_pos⟩ :=
    Fin.ext (Nat.eq_zero_of_le_zero hle)
  have heq : (s.orderIsoOfFin hs ⟨0, hpos r⟩).1 = ⟨0, hm_pos⟩ := h0
  change φ (s.orderIsoOfFin hs ⟨0, hpos r⟩).1 = t.start
  rw [heq, tourEdgeEquiv_zero t.isEulerianCycle t.start hm_pos]

private theorem lastExits_eq_iff [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : DirectedMultigraph V E} (hpos : ∀ u : V, 0 < G.outdeg u) (π : G.ExitOrdering)
    (r : V) {T : Finset E} (hT : G.IsInArborescence r T) :
    G.lastExits hpos π r = T ↔
      ∀ (v : V) (hv : v ≠ r), (π v ⟨G.outdeg v - 1, Nat.sub_lt (hpos v) Nat.one_pos⟩).1 =
        hT.outEdge hv := by
  constructor
  · intro h v hv
    have hmem : G.lastExit π v (hpos v) ∈ T :=
      h ▸ (G.mem_lastExits hpos π r _).mpr ⟨v, hv, rfl⟩
    exact hT.eq_outEdge_of_mem hv hmem (G.src_lastExit π v (hpos v))
  · intro h
    ext e; rw [G.mem_lastExits, hT.mem_iff_exists_outEdge]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hsrc : G.src (G.lastExit π v (hpos v)) = v := G.src_lastExit π v (hpos v)
      have hs : G.src (G.lastExit π v (hpos v)) ≠ r := fun h ↦ hv (hsrc.symm.trans h)
      refine ⟨hs, ?_⟩
      have hcongr : ∀ {u₁ u₂ : V} (hu : u₁ = u₂) (h₁ : u₁ ≠ r) (h₂ : u₂ ≠ r),
          hT.outEdge h₁ = hT.outEdge h₂ := by
        rintro u _ rfl _ _; rfl
      exact (hcongr hsrc hs hv).trans (h v hv).symm
    · rintro ⟨hs, he⟩
      exact ⟨G.src e, hs, (h (G.src e) hs).trans he⟩

private def srcOutEquiv [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (e₀ : E) {T : Finset E}
    (hT : G.IsInArborescence (G.src e₀) T) (hpos : 0 < G.outdeg (G.src e₀)) :
    {f : Fin (G.outdeg (G.src e₀)) ≃ G.outEdges (G.src e₀) // (f ⟨0, hpos⟩).1 = e₀} ≃
      (Fin (G.outdeg (G.src e₀) - 1) ≃ G.freeOutEdges e₀ hT (G.src e₀)) :=
  have hmem_ne : ∀ x ∈ G.freeOutEdges e₀ hT (G.src e₀), x ≠ e₀ := fun x hx ↦ by
    rw [freeOutEdges_src, Finset.mem_erase] at hx; exact hx.1
  have hmem_erase : ∀ x ∈ G.outEdges (G.src e₀), x ≠ e₀ → x ∈ G.freeOutEdges e₀ hT (G.src e₀) :=
    fun x hx hne ↦ by rw [freeOutEdges_src]; exact Finset.mem_erase.mpr ⟨hne, hx⟩
  { toFun := fun f ↦
      { toFun := fun i ↦ ⟨(f.1 ⟨i.1 + 1, by omega⟩).1, by
          rw [freeOutEdges_src, Finset.mem_erase]
          refine ⟨fun heq ↦ ?_, (f.1 ⟨i.1 + 1, by omega⟩).2⟩
          have hinj := congrArg Fin.val (f.1.injective (Subtype.ext (heq.trans f.2.symm)))
          dsimp only at hinj; omega⟩
        invFun := fun y ↦
          have hy : y.1 ∈ G.outEdges (G.src e₀) :=
            (G.freeOutEdges_subset_outEdges e₀ hT (G.src e₀)) y.2
          have hj0 : (f.1.symm ⟨y.1, hy⟩).1 ≠ 0 := fun h0 ↦
            hmem_ne y.1 y.2 <| by
              have := congrArg (fun k ↦ (f.1 k).1) (Fin.ext h0 : f.1.symm ⟨y.1, hy⟩ = ⟨0, hpos⟩)
              simpa [f.2] using this
          ⟨(f.1.symm ⟨y.1, hy⟩).1 - 1, by
            have := (f.1.symm ⟨y.1, hy⟩).2; omega⟩
        left_inv := fun i ↦ Fin.ext <| by
          have hsym : f.1.symm ⟨(f.1 ⟨i.1 + 1, by omega⟩).1, (f.1 _).2⟩ = ⟨i.1 + 1, by omega⟩ :=
            f.1.symm_apply_apply _
          simp [hsym]
        right_inv := fun y ↦ Subtype.ext <| by
          have hy : y.1 ∈ G.outEdges (G.src e₀) :=
            (G.freeOutEdges_subset_outEdges e₀ hT (G.src e₀)) y.2
          have hj0 : (f.1.symm ⟨y.1, hy⟩).1 ≠ 0 := fun h0 ↦
            hmem_ne y.1 y.2 <| by
              have := congrArg (fun k ↦ (f.1 k).1) (Fin.ext h0 : f.1.symm ⟨y.1, hy⟩ = ⟨0, hpos⟩)
              simpa [f.2] using this
          have hlt := (f.1.symm ⟨y.1, hy⟩).2
          have hsub : (f.1.symm ⟨y.1, hy⟩).1 - 1 + 1 = (f.1.symm ⟨y.1, hy⟩).1 := by omega
          have hmk : (⟨(f.1.symm ⟨y.1, hy⟩).1 - 1 + 1, by omega⟩ :
              Fin (G.outdeg (G.src e₀))) = f.1.symm ⟨y.1, hy⟩ := Fin.ext hsub
          simp [hmk] }
    invFun := fun g ↦
      ⟨{ toFun := fun k ↦ if hk : k.1 = 0 then ⟨e₀, (G.mem_outEdges (G.src e₀) e₀).mpr rfl⟩
          else ⟨(g ⟨k.1 - 1, by have := k.2; omega⟩).1,
            G.freeOutEdges_subset_outEdges e₀ hT _ (g _).2⟩
         invFun := fun y ↦ if hy : y.1 = e₀ then ⟨0, hpos⟩
          else
            let z := g.symm ⟨y.1, hmem_erase y.1 y.2 hy⟩
            ⟨z.1 + 1, by have := z.2; have := hpos; omega⟩
         left_inv := fun k ↦ Fin.ext <| by
          by_cases hk : k.1 = 0
          · simp [hk]
          · have hne : (g ⟨k.1 - 1, by have := k.2; omega⟩).1 ≠ e₀ := hmem_ne _ (g _).2
            have hk_lt := k.2
            simp [hk, hne]; omega
         right_inv := fun y ↦ Subtype.ext <| by
          by_cases hy : y.1 = e₀
          · simp [hy]
          · simp [hy] }, by simp⟩
    left_inv := fun f ↦ Subtype.ext <| Equiv.ext fun k ↦ Subtype.ext <| by
      by_cases hk : k.1 = 0
      · have hk0 : k = ⟨0, hpos⟩ := Fin.ext hk
        simp [hk0, f.2]
      · have hk_lt := k.2
        have hmk : (⟨k.1 - 1 + 1, by omega⟩ : Fin (G.outdeg (G.src e₀))) = k :=
          Fin.ext (by dsimp only; omega)
        simp [hk, hmk]
    right_inv := fun g ↦ Equiv.ext fun i ↦ Subtype.ext <| by simp }

private noncomputable def neOutEquiv [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (e₀ : E) {T : Finset E}
    (hT : G.IsInArborescence (G.src e₀) T) {v : V} (hv : v ≠ G.src e₀) (hpos : 0 < G.outdeg v) :
    {f : Fin (G.outdeg v) ≃ G.outEdges v //
        (f ⟨G.outdeg v - 1, Nat.sub_lt hpos Nat.one_pos⟩).1 = hT.outEdge hv} ≃
      (Fin (G.outdeg v - 1) ≃ G.freeOutEdges e₀ hT v) :=
  have hmem_ne : ∀ x ∈ G.freeOutEdges e₀ hT v, x ≠ hT.outEdge hv := fun x hx ↦ by
    rw [freeOutEdges_of_ne G e₀ hT hv, Finset.mem_erase] at hx; exact hx.1
  have hmem_erase : ∀ x ∈ G.outEdges v, x ≠ hT.outEdge hv → x ∈ G.freeOutEdges e₀ hT v :=
    fun x hx hne ↦ by rw [freeOutEdges_of_ne G e₀ hT hv]; exact Finset.mem_erase.mpr ⟨hne, hx⟩
  { toFun := fun f ↦
      { toFun := fun i ↦ ⟨(f.1 ⟨i.1, by omega⟩).1, by
          rw [freeOutEdges_of_ne G e₀ hT hv, Finset.mem_erase]
          refine ⟨fun heq ↦ ?_, (f.1 ⟨i.1, by omega⟩).2⟩
          have hinj := congrArg Fin.val (f.1.injective (Subtype.ext (heq.trans f.2.symm)))
          dsimp only at hinj; omega⟩
        invFun := fun y ↦
          have hy : y.1 ∈ G.outEdges v := (G.freeOutEdges_subset_outEdges e₀ hT v) y.2
          have hj : (f.1.symm ⟨y.1, hy⟩).1 < G.outdeg v - 1 := by
            have hj_lt := (f.1.symm ⟨y.1, hy⟩).2
            by_contra hge
            have hlast_eq : (f.1.symm ⟨y.1, hy⟩).1 = G.outdeg v - 1 := by omega
            have hlast : f.1.symm ⟨y.1, hy⟩ = ⟨G.outdeg v - 1, Nat.sub_lt hpos Nat.one_pos⟩ :=
              Fin.ext hlast_eq
            exact hmem_ne y.1 y.2 <| by
              have := congrArg (fun k ↦ (f.1 k).1) hlast; simpa [f.2] using this
          ⟨(f.1.symm ⟨y.1, hy⟩).1, hj⟩
        left_inv := fun i ↦ Fin.ext <| by
          have hsym : f.1.symm ⟨(f.1 ⟨i.1, by omega⟩).1, (f.1 _).2⟩ = ⟨i.1, by omega⟩ :=
            f.1.symm_apply_apply _
          simp [hsym]
        right_inv := fun y ↦ Subtype.ext <| by
          have hy : y.1 ∈ G.outEdges v := (G.freeOutEdges_subset_outEdges e₀ hT v) y.2
          have hmk : (⟨(f.1.symm ⟨y.1, hy⟩).1, (f.1.symm ⟨y.1, hy⟩).2⟩ : Fin (G.outdeg v)) =
              f.1.symm ⟨y.1, hy⟩ := Fin.ext rfl
          simp [hmk] }
    invFun := fun g ↦
      ⟨{ toFun := fun k ↦ if hk : k.1 < G.outdeg v - 1 then
            ⟨(g ⟨k.1, hk⟩).1, G.freeOutEdges_subset_outEdges e₀ hT v (g _).2⟩
          else ⟨hT.outEdge hv, hT.outEdge_mem_outEdges hv⟩
         invFun := fun y ↦ if hy : y.1 = hT.outEdge hv then
            ⟨G.outdeg v - 1, Nat.sub_lt hpos Nat.one_pos⟩
          else
            let z := g.symm ⟨y.1, hmem_erase y.1 y.2 hy⟩
            ⟨z.1, by have := z.2; omega⟩
         left_inv := fun k ↦ Fin.ext <| by
          by_cases hk : k.1 < G.outdeg v - 1
          · have hne : (g ⟨k.1, hk⟩).1 ≠ hT.outEdge hv := hmem_ne _ (g _).2
            simp [hk, hne]
          · have hk_eq : k.1 = G.outdeg v - 1 := by have := k.2; omega
            simp [hk_eq]
         right_inv := fun y ↦ Subtype.ext <| by
          by_cases hy : y.1 = hT.outEdge hv
          · simp [hy]
          · have hy_lt : (g.symm ⟨y.1, hmem_erase y.1 y.2 hy⟩).1 < G.outdeg v - 1 :=
              (g.symm _).2
            simp [hy, hy_lt] }, by simp⟩
    left_inv := fun f ↦ Subtype.ext <| Equiv.ext fun k ↦ Subtype.ext <| by
      by_cases hk : k.1 < G.outdeg v - 1
      · have hmk : (⟨k.1, k.2⟩ : Fin (G.outdeg v)) = k := Fin.ext rfl
        simp [hk]
      · have hk_lt := k.2
        have hk_eq : k = ⟨G.outdeg v - 1, Nat.sub_lt hpos Nat.one_pos⟩ :=
          Fin.ext (by dsimp only; omega)
        simp [hk_eq, f.2]
    right_inv := fun g ↦ Equiv.ext fun i ↦ Subtype.ext <| by simp }

private noncomputable def exitOrderingEquivLocalExitSystem [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : DirectedMultigraph V E) (e₀ : E)
    (hpos : ∀ u : V, 0 < G.outdeg u) {T : Finset E} (hT : G.IsInArborescence (G.src e₀) T) :
    {π : G.ExitOrdering // (π (G.src e₀) ⟨0, hpos (G.src e₀)⟩).1 = e₀ ∧
      G.lastExits hpos π (G.src e₀) = T} ≃ G.LocalExitSystem e₀ hT where
  toFun := fun ⟨π, he0, hlast⟩ v ↦
    if hv : v = G.src e₀ then
      hv ▸ srcOutEquiv G e₀ hT (hpos (G.src e₀)) ⟨hv ▸ π v, by subst hv; exact he0⟩
    else
      neOutEquiv G e₀ hT hv (hpos v) ⟨π v, (lastExits_eq_iff hpos π (G.src e₀) hT).mp hlast v hv⟩
  invFun := fun g ↦
    ⟨fun v ↦ if hv : v = G.src e₀ then
        hv ▸ ((srcOutEquiv G e₀ hT (hpos (G.src e₀))).symm (hv ▸ g v)).1
      else
        ((neOutEquiv G e₀ hT hv (hpos v)).symm (g v)).1,
     by simp only [↓reduceDIte]
        exact ((srcOutEquiv G e₀ hT (hpos (G.src e₀))).symm (g (G.src e₀))).2,
     (lastExits_eq_iff hpos _ (G.src e₀) hT).mpr fun v hv ↦ by
        simp only [hv, ↓reduceDIte]
        exact ((neOutEquiv G e₀ hT hv (hpos v)).symm (g v)).2⟩
  left_inv := fun ⟨π, he0, hlast⟩ ↦ Subtype.ext <| funext fun v ↦ by
    by_cases hv : v = G.src e₀
    · subst hv; simp
    · simp [hv]
  right_inv := fun g ↦ funext fun v ↦ by
    by_cases hv : v = G.src e₀
    · subst hv; simp
    · simp [hv]

/-- **Edge-Rooted BEST Bijection**: on any finite balanced directed multigraph `G` in which every
vertex is active, sending an `e₀`-rooted Eulerian circuit to its last-exit in-arborescence
together with its local exit system is a bijection onto
`Σ T : {T : Finset E // G.IsInArborescence (G.src e₀) T}, G.LocalExitSystem e₀ T.2`, derived from
`DirectedMultigraph.bestTourEquivLastExitArborescence`. -/
noncomputable def bestEquivEdgeRooted [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (e₀ : E) (hbal : G.IsBalanced) (hact : ∀ v : V, G.IsActive v) :
    G.EdgeRootedEulerianCircuit e₀ ≃
      Σ T : {T : Finset E // G.IsInArborescence (G.src e₀) T}, G.LocalExitSystem e₀ T.2 := by
  have hpos : ∀ u : V, 0 < G.outdeg u := fun u ↦ (hbal.isActive_iff_outdeg_pos u).mp (hact u)
  have hV : Nonempty V := ⟨G.src e₀⟩
  let eqTour : {t : G.RootedEulerianTour // t.start = e₀} ≃
      {q : {p : V × G.ExitOrdering // G.IsInArborescence p.1 (G.lastExits hpos p.2 p.1)} //
        q.1.1 = G.src e₀ ∧ (q.1.2 (G.src e₀) ⟨0, hpos (G.src e₀)⟩).1 = e₀} :=
    { toFun := fun ⟨t, ht⟩ ↦
        ⟨⟨(G.src t.start, exitOrderingOfTour t),
          isInArborescence_lastExits_exitOrderingOfTour hpos t⟩,
          ht ▸ rfl, by
            have heq := exitOrderingOfTour_zero_eq hpos t
            rw [ht] at heq; exact heq⟩
      invFun := fun ⟨q, hv, he0⟩ ↦
        ⟨tourOfLastExitArborescence hbal hpos q, by
          have hm_pos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
          change walkEdgeEquiv hbal hpos q.2 ⟨0, hm_pos⟩ = e₀
          have hwalk0 : walkEdgeEquiv hbal hpos q.2 ⟨0, hm_pos⟩ =
              (q.1.2 q.1.1 ⟨0, hpos q.1.1⟩).1 := rfl
          have hcongr : ∀ {u₁ u₂ : V} (h : u₁ = u₂) (h₁ : 0 < G.outdeg u₁)
              (h₂ : 0 < G.outdeg u₂), (q.1.2 u₁ ⟨0, h₁⟩).1 = (q.1.2 u₂ ⟨0, h₂⟩).1 := by
            rintro u₁ _ rfl _ _; rfl
          exact hwalk0.trans ((hcongr hv (hpos q.1.1) (hpos (G.src e₀))).trans he0)⟩
      left_inv := fun ⟨t, _⟩ ↦
        Subtype.ext (bestTourEquivLastExitArborescence_left_inv hbal hpos t)
      right_inv := fun ⟨q, _, _⟩ ↦
        Subtype.ext (bestTourEquivLastExitArborescence_right_inv hbal hpos q) }
  let eqSplit : {q : {p : V × G.ExitOrdering //
        G.IsInArborescence p.1 (G.lastExits hpos p.2 p.1)} //
        q.1.1 = G.src e₀ ∧ (q.1.2 (G.src e₀) ⟨0, hpos (G.src e₀)⟩).1 = e₀} ≃
      Σ T : {T : Finset E // G.IsInArborescence (G.src e₀) T},
        {π : G.ExitOrdering // (π (G.src e₀) ⟨0, hpos (G.src e₀)⟩).1 = e₀ ∧
          G.lastExits hpos π (G.src e₀) = T.1} :=
    { toFun := fun ⟨⟨⟨v, π⟩, harb⟩, hv, he0⟩ ↦
        ⟨⟨G.lastExits hpos π (G.src e₀), hv ▸ harb⟩, ⟨π, he0, rfl⟩⟩
      invFun := fun ⟨⟨T, hT⟩, ⟨π, he0, hlast⟩⟩ ↦
        ⟨⟨⟨G.src e₀, π⟩, hlast.symm ▸ hT⟩, rfl, he0⟩
      left_inv := fun ⟨⟨⟨v, π⟩, harb⟩, hv, he0⟩ ↦ by dsimp only at hv; subst hv; rfl
      right_inv := fun ⟨⟨T, hT⟩, ⟨π, he0, hlast⟩⟩ ↦ by dsimp only at hlast; subst hlast; rfl }
  exact (G.edgeRootedEulerianCircuitEquivRootedEulerianTour e₀).trans
    (eqTour.trans (eqSplit.trans (Equiv.sigmaCongrRight fun T ↦
      exitOrderingEquivLocalExitSystem G e₀ hpos T.2)))

end EulerianBridge

/-! ### BEST Counting Formulas, Root-Independence, and Determinantal Corollaries -/

section BestCounting

variable {V E : Type*}

/-- **Unrooted BEST Theorem**: on a finite balanced directed multigraph `G` in which every vertex
is active, for any vertex `r : V`, the number of unrooted directed Eulerian circuits equals
`Fintype.card {T : Finset E // G.IsInArborescence r T} * ∏ v : V, (G.outdeg v - 1).factorial`,
derived directly from `DirectedMultigraph.card_eulerianCycle`. -/
theorem card_eulerianCircuit_eq_best [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (hbal : G.IsBalanced) (hact : ∀ v : V, G.IsActive v) (r : V) :
    Fintype.card G.EulerianCircuit =
      Fintype.card {T : Finset E // G.IsInArborescence r T} *
        ∏ v : V, (G.outdeg v - 1).factorial := by
  have hpos : ∀ u : V, 0 < G.outdeg u := fun u ↦ (hbal.isActive_iff_outdeg_pos u).mp (hact u)
  obtain ⟨e₀, _⟩ := Finset.card_pos.mp (hpos r)
  have : Nonempty E := ⟨e₀⟩
  rw [Fintype.card_congr G.eulerianCircuitEquivEulerianCycle, G.card_eulerianCycle hbal hpos r]
  congr 1
  exact (Fintype.card_of_subtype
    (@Finset.filter _ (G.IsInArborescence r) (Classical.decPred _) Finset.univ)
    fun T ↦ by simp [@Finset.mem_filter _ _ (Classical.decPred _)]).symm

/-- **Edge-Rooted BEST Counting Formula**: on a finite balanced directed multigraph `G` in which
every vertex is active, the number of `e₀`-rooted Eulerian circuits equals the number of
`(G.src e₀)`-rooted in-arborescences multiplied by `∏ v : V, (G.outdeg v - 1).factorial`. -/
theorem card_edgeRootedEulerianCircuit_eq [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (e₀ : E) (hbal : G.IsBalanced) (hact : ∀ v : V, G.IsActive v) :
    Fintype.card (G.EdgeRootedEulerianCircuit e₀) =
      Fintype.card {T : Finset E // G.IsInArborescence (G.src e₀) T} *
        ∏ v : V, (G.outdeg v - 1).factorial := by
  rw [← G.card_eulerianCircuit_eq_card_edgeRooted e₀,
    G.card_eulerianCircuit_eq_best hbal hact (G.src e₀)]

/-- **Vertex-Rooted Closed Trail BEST Formula**: on a finite balanced directed multigraph `G` in
which every vertex is active, for any vertex `r : V`, the number of closed directed Eulerian trails
based at `r` equals `G.outdeg r * Fintype.card {T // G.IsInArborescence r T} *
∏ v : V, (G.outdeg v - 1).factorial`. -/
theorem card_eulerianTrail_self_eq_best [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (hbal : G.IsBalanced) (hact : ∀ v : V, G.IsActive v) (r : V) :
    Fintype.card (G.EulerianTrail r r) =
      G.outdeg r * Fintype.card {T : Finset E // G.IsInArborescence r T} *
        ∏ v : V, (G.outdeg v - 1).factorial := by
  obtain ⟨e₀, _⟩ := Finset.card_pos.mp ((hbal.isActive_iff_outdeg_pos r).mp (hact r))
  have : Nonempty E := ⟨e₀⟩
  rw [G.card_eulerianTrail_eq_outdeg_mul r, G.card_eulerianCircuit_eq_best hbal hact r,
    Nat.mul_assoc]

/-- On any finite balanced directed multigraph `G` (connected or disconnected, with or without
isolated vertices), the number of `r`-rooted in-arborescences is independent of the root `r`. -/
theorem card_isInArborescence_eq_of_isBalanced [Fintype V] [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hbal : G.IsBalanced) (r₁ r₂ : V) :
    Fintype.card {T : Finset E // G.IsInArborescence r₁ T} =
      Fintype.card {T : Finset E // G.IsInArborescence r₂ T} := by
  classical
  rcases eq_or_ne r₁ r₂ with rfl | hne
  · rfl
  · by_cases hact : ∀ v : V, G.IsActive v
    · have hpos : 0 < ∏ v : V, (G.outdeg v - 1).factorial :=
        Finset.prod_pos fun v _ ↦ Nat.factorial_pos _
      refine Nat.mul_right_cancel hpos ?_
      rw [← G.card_eulerianCircuit_eq_best hbal hact r₁,
        ← G.card_eulerianCircuit_eq_best hbal hact r₂]
    · push Not at hact; obtain ⟨v₀, hv₀⟩ := hact
      have hempty : ∀ r : V, IsEmpty {T : Finset E // G.IsInArborescence r T} :=
          fun r ↦ ⟨fun ⟨T, hT⟩ ↦ by
        by_cases hvr : v₀ = r
        · subst hvr
          obtain ⟨u, hu⟩ : ∃ u : V, u ≠ v₀ :=
            if h1 : r₁ = v₀ then ⟨r₂, h1 ▸ hne.symm⟩ else ⟨r₁, h1⟩
          rcases Relation.ReflTransGen.cases_tail (hT.2.2 u) with rfl | ⟨_, -, e, _, -, htgt⟩
          · exact hu rfl
          · exact hv₀ ⟨e, Or.inr htgt⟩
        · obtain ⟨e, ⟨-, hsrc⟩, -⟩ := hT.2.1 v₀ hvr; exact hv₀ ⟨e, Or.inl hsrc⟩⟩
      have _ := hempty r₁; have _ := hempty r₂; simp

/-- Over `ℤ`, the number of `r`-rooted in-arborescences of any finite directed multigraph `G`
equals the principal `(r, r)`-minor determinant of the unweighted outgoing Laplacian
`G.outLaplacianMatrix (fun _ ↦ (1 : ℤ))`. -/
theorem natCast_card_isInArborescence_eq_det_outLaplacianMatrix [Fintype V] [Fintype E]
    [DecidableEq V] (G : DirectedMultigraph V E) (r : V) :
    (Fintype.card {T : Finset E // G.IsInArborescence r T} : ℤ) =
      ((G.outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (fun x : {v : V // v ≠ r} ↦ x.1) (fun x : {v : V // v ≠ r} ↦ x.1)).det := by
  rw [G.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum (fun _ ↦ (1 : ℤ)) r,
    G.arborescenceWeightSum_one r]
  congr 1; exact Fintype.card_of_subtype
    (@Finset.filter _ (G.IsInArborescence r) (Classical.decPred _) Finset.univ)
    fun T ↦ by simp [@Finset.mem_filter _ _ (Classical.decPred _)]

/-- On any finite balanced directed multigraph `G`, all principal single-vertex-deleted minors of
`G.outLaplacianMatrix (fun _ ↦ (1 : ℤ))` are equal. -/
theorem det_submatrix_outLaplacianMatrix_one_eq_of_isBalanced [Fintype V] [Fintype E]
    [DecidableEq V] {G : DirectedMultigraph V E} (hbal : G.IsBalanced) (r₁ r₂ : V) :
    ((G.outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (fun x : {v : V // v ≠ r₁} ↦ x.1) (fun x : {v : V // v ≠ r₁} ↦ x.1)).det =
      ((G.outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (fun x : {v : V // v ≠ r₂} ↦ x.1) (fun x : {v : V // v ≠ r₂} ↦ x.1)).det := by
  rw [← G.natCast_card_isInArborescence_eq_det_outLaplacianMatrix r₁,
    ← G.natCast_card_isInArborescence_eq_det_outLaplacianMatrix r₂,
    card_isInArborescence_eq_of_isBalanced hbal r₁ r₂]

/-- **Determinantal BEST Formula for Unrooted Eulerian Circuits**: over `ℤ`, on a finite balanced
directed multigraph `G` in which every vertex is active, for any vertex `r : V`,
`(Fintype.card G.EulerianCircuit : ℤ)` equals the `(r, r)` principal minor of
`G.outLaplacianMatrix (fun _ ↦ (1 : ℤ))` multiplied by
`∏ v : V, ((G.outdeg v - 1).factorial : ℤ)`. -/
theorem natCast_card_eulerianCircuit_eq_det_mul [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : DirectedMultigraph V E) (hbal : G.IsBalanced)
    (hact : ∀ v : V, G.IsActive v) (r : V) :
    (Fintype.card G.EulerianCircuit : ℤ) =
      ((G.outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (fun x : {v : V // v ≠ r} ↦ x.1) (fun x : {v : V // v ≠ r} ↦ x.1)).det *
        ∏ v : V, ((G.outdeg v - 1).factorial : ℤ) := by
  rw [G.card_eulerianCircuit_eq_best hbal hact r, Nat.cast_mul, Nat.cast_prod,
    G.natCast_card_isInArborescence_eq_det_outLaplacianMatrix r]

/-- **Determinantal BEST Formula for Vertex-Rooted Closed Eulerian Trails**: over `ℤ`, on a finite
balanced directed multigraph `G` in which every vertex is active, for any vertex `r : V`,
`(Fintype.card (G.EulerianTrail r r) : ℤ)` equals `(G.outdeg r : ℤ)` times the `(r, r)` principal
minor of `G.outLaplacianMatrix (fun _ ↦ (1 : ℤ))` times
`∏ v : V, ((G.outdeg v - 1).factorial : ℤ)`. -/
theorem natCast_card_eulerianTrail_self_eq_det_mul [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : DirectedMultigraph V E) (hbal : G.IsBalanced)
    (hact : ∀ v : V, G.IsActive v) (r : V) :
    (Fintype.card (G.EulerianTrail r r) : ℤ) =
      (G.outdeg r : ℤ) *
        ((G.outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
          (fun x : {v : V // v ≠ r} ↦ x.1) (fun x : {v : V // v ≠ r} ↦ x.1)).det *
        ∏ v : V, ((G.outdeg v - 1).factorial : ℤ) := by
  rw [G.card_eulerianTrail_self_eq_best hbal hact r, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod,
    G.natCast_card_isInArborescence_eq_det_outLaplacianMatrix r]

end BestCounting

/-! ### Sharpness Witnesses and Canonical Benchmark Evaluations -/

section Benchmarks

private def unbalancedActiveGraph : DirectedMultigraph (Fin 2) (Fin 2) := ⟨![0, 1], ![1, 1]⟩

/-- Sharpness witness for the degree-balance hypothesis `G.IsBalanced` in
`card_eulerianCircuit_eq_best`: on `Fin 2` with edges `0 → 1` and `1 → 1`, every vertex is active
and `Fintype.card {T // G.IsInArborescence 1 T} * ∏ v, (G.outdeg v - 1).factorial = 1`, whereas `G`
is unbalanced and has zero Eulerian circuits (complementing
`DirectedMultigraph.witness_isolated_no_arborescence`). -/
theorem witness_best_unbalanced_sharpness :
    ∃ G : DirectedMultigraph (Fin 2) (Fin 2),
      ¬ G.IsBalanced ∧ (∀ v : Fin 2, G.IsActive v) ∧ Fintype.card G.EulerianCircuit = 0 ∧
        Fintype.card {T : Finset (Fin 2) // G.IsInArborescence 1 T} *
          ∏ v : Fin 2, (G.outdeg v - 1).factorial = 1 := by
  have h0 : Fintype.card (unbalancedActiveGraph.EulerianTrail 0 0) = 0 := by decide
  have hd : unbalancedActiveGraph.outdeg 0 = 1 := by decide
  have hmul := unbalancedActiveGraph.card_eulerianTrail_eq_outdeg_mul 0
  rw [h0, hd, one_mul] at hmul
  refine ⟨unbalancedActiveGraph, by decide, fun v ↦ ?_, hmul.symm, by decide⟩
  fin_cases v; exacts [⟨0, Or.inl rfl⟩, ⟨1, Or.inl rfl⟩]

/-! #### 1. Bidirected Cycle on `ZMod n` -/

/-- Bidirected cycle on `ZMod n` with forward arcs `(false, i) : i → i + 1` and backward arcs
`(true, i) : i + 1 → i` for each `i : ZMod n`. -/
@[expose] def bidirectedCycle (n : ℕ) : DirectedMultigraph (ZMod n) (Bool × ZMod n) where
  src e := if e.1 then e.2 + 1 else e.2
  tgt e := if e.1 then e.2 else e.2 + 1

/-- Definitional expansion of `DirectedMultigraph.bidirectedCycle`. -/
theorem bidirectedCycle_def (n : ℕ) :
    bidirectedCycle n = ⟨fun e : Bool × ZMod n ↦ if e.1 then e.2 + 1 else e.2,
      fun e : Bool × ZMod n ↦ if e.1 then e.2 else e.2 + 1⟩ := rfl

@[simp, grind =] theorem outEdges_bidirectedCycle (n : ℕ) [NeZero n] (v : ZMod n) :
    (bidirectedCycle n).outEdges v = {(false, v), (true, v - 1)} := by
  ext ⟨b, i⟩; cases b <;> simp [bidirectedCycle, eq_sub_iff_add_eq]

@[simp, grind =] theorem inEdges_bidirectedCycle (n : ℕ) [NeZero n] (v : ZMod n) :
    (bidirectedCycle n).inEdges v = {(false, v - 1), (true, v)} := by
  ext ⟨b, i⟩; cases b <;> simp [bidirectedCycle, eq_sub_iff_add_eq]

@[simp, grind =] theorem outdeg_bidirectedCycle (n : ℕ) [NeZero n] (v : ZMod n) :
    (bidirectedCycle n).outdeg v = 2 := by
  rw [outdeg_def, outEdges_bidirectedCycle, Finset.card_pair (by simp)]

@[simp, grind =] theorem indeg_bidirectedCycle (n : ℕ) [NeZero n] (v : ZMod n) :
    (bidirectedCycle n).indeg v = 2 := by
  rw [indeg_def, inEdges_bidirectedCycle, Finset.card_pair (by simp)]

/-- For every `n ≥ 1`, `bidirectedCycle n` is degree-balanced. -/
theorem isBalanced_bidirectedCycle (n : ℕ) [NeZero n] : (bidirectedCycle n).IsBalanced :=
  fun _ ↦ by simp

/-- For every `n`, every vertex of `bidirectedCycle n` is active. -/
theorem isActive_bidirectedCycle (n : ℕ) (v : ZMod n) :
    (bidirectedCycle n).IsActive v := ⟨(false, v), Or.inl rfl⟩

private def cycleArbEdge (n : ℕ) (k : Fin n) (m : ℕ) : Bool × ZMod n :=
  if m ≤ k.1 then (true, ((m - 1 : ℕ) : ZMod n)) else (false, (m : ZMod n))

private def cycleArbFinset (n : ℕ) (k : Fin n) : Finset (Bool × ZMod n) :=
  (Finset.Ico 1 n).image (cycleArbEdge n k)

private theorem src_cycleArbEdge (n : ℕ) (k : Fin n) {m : ℕ} (hm1 : 1 ≤ m) :
    (bidirectedCycle n).src (cycleArbEdge n k m) = (m : ZMod n) := by
  unfold cycleArbEdge; split_ifs
  · change ((m - 1 : ℕ) : ZMod n) + 1 = (m : ZMod n)
    have : ((m - 1 : ℕ) : ZMod n) + 1 = ((m - 1 + 1 : ℕ) : ZMod n) := by push_cast; rfl
    rw [this, Nat.sub_add_cancel hm1]
  · rfl

private theorem isInArborescence_cycleArbFinset (n : ℕ) [NeZero n] (k : Fin n) :
    (bidirectedCycle n).IsInArborescence 0 (cycleArbFinset n k) := by
  let G := bidirectedCycle n; let T := cycleArbFinset n k
  have h1 : ∀ e ∈ T, G.src e ≠ 0 := fun e he h0 ↦ by
    rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩; rw [Finset.mem_Ico] at hm
    have hv := congrArg ZMod.val ((src_cycleArbEdge n k hm.1).symm.trans h0)
    rw [ZMod.val_natCast_of_lt hm.2, ZMod.val_zero] at hv; omega
  have h2 : ∀ v : ZMod n, v ≠ 0 → ∃! e ∈ T, G.src e = v := fun v hv ↦ by
    have hv1 : 1 ≤ v.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero v).mpr hv)
    refine ⟨cycleArbEdge n k v.val,
      ⟨Finset.mem_image.mpr ⟨v.val, Finset.mem_Ico.mpr ⟨hv1, v.val_lt⟩, rfl⟩,
        (src_cycleArbEdge n k hv1).trans (ZMod.natCast_zmod_val v)⟩, fun e ⟨heT, hsrc⟩ ↦ ?_⟩
    rcases Finset.mem_image.mp heT with ⟨m, hm, rfl⟩
    rw [Finset.mem_Ico] at hm; rw [src_cycleArbEdge n k hm.1] at hsrc
    rw [show m = v.val from ZMod.val_natCast_of_lt hm.2 ▸ congrArg ZMod.val hsrc]
  have hreach_back : ∀ m ≤ k.1, G.ReachesIn T (m : ZMod n) 0 := fun m hm ↦ by
    induction m with
    | zero => simpa using ReachesIn.refl G T 0
    | succ m ih =>
      have hedge : cycleArbEdge n k (m + 1) = (true, (m : ZMod n)) := by simp [cycleArbEdge, hm]
      have hmem : (true, (m : ZMod n)) ∈ T := hedge ▸ Finset.mem_image.mpr
        ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, lt_of_le_of_lt hm k.2⟩, rfl⟩
      exact (show G.ReachesIn T ((m + 1 : ℕ) : ZMod n) (m : ZMod n) by
        simpa [G, bidirectedCycle] using ReachesIn.single (G := G) hmem).trans
          (ih (Nat.le_of_succ_le hm))
  have hreach_fwd : ∀ d < n - k.1, G.ReachesIn T ((n - d : ℕ) : ZMod n) 0 := fun d hd ↦ by
    induction d with
    | zero => simpa [ZMod.natCast_self] using ReachesIn.refl G T 0
    | succ d ih =>
      let m := n - (d + 1)
      have hedge : cycleArbEdge n k m = (false, (m : ZMod n)) := by
        simp [cycleArbEdge, not_le.mpr (show k.1 < m by omega)]
      have hmem : (false, (m : ZMod n)) ∈ T := hedge ▸ Finset.mem_image.mpr
        ⟨m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
      have hsucc : (m : ZMod n) + 1 = ((n - d : ℕ) : ZMod n) := by
        rw [← show m + 1 = n - d by omega]; push_cast; rfl
      exact (show G.ReachesIn T (m : ZMod n) ((n - d : ℕ) : ZMod n) by
        simpa [G, bidirectedCycle, hsucc] using ReachesIn.single (G := G) hmem).trans
          (ih (by omega))
  refine ⟨h1, h2, fun v ↦ ?_⟩; rw [← ZMod.natCast_zmod_val v]
  by_cases hle : v.val ≤ k.1
  · exact hreach_back v.val hle
  · have hsub : n - (n - v.val) = v.val := by have := v.val_lt; omega
    simpa [hsub] using hreach_fwd (n - v.val) (by have := v.val_lt; omega)

/-- For every `n ≥ 1` and root `r : ZMod n`, `bidirectedCycle n` has exactly `n` rooted
in-arborescences. -/
theorem card_isInArborescence_bidirectedCycle (n : ℕ) [NeZero n] (r : ZMod n) :
    Fintype.card {T : Finset (Bool × ZMod n) // (bidirectedCycle n).IsInArborescence r T} = n := by
  rw [card_isInArborescence_eq_of_isBalanced (isBalanced_bidirectedCycle n) r 0]
  let G := bidirectedCycle n
  refine (Fintype.card_of_bijective (f := fun k : Fin n ↦
    (⟨cycleArbFinset n k, isInArborescence_cycleArbFinset n k⟩ :
      {T : Finset (Bool × ZMod n) // G.IsInArborescence 0 T})) ⟨?_, ?_⟩).symm.trans
    (Fintype.card_fin n)
  · intro k₁ k₂ heq
    have hset : cycleArbFinset n k₁ = cycleArbFinset n k₂ := congrArg Subtype.val heq
    by_contra hne
    have hbad : ∀ {a b : Fin n}, a.1 < b.1 → cycleArbFinset n a = cycleArbFinset n b → False := by
      intro a b hab hEq; have hb1 : 1 ≤ b.1 := by omega
      have hmem : cycleArbEdge n b b.1 ∈ cycleArbFinset n a :=
        hEq ▸ Finset.mem_image.mpr ⟨b.1, Finset.mem_Ico.mpr ⟨hb1, b.2⟩, rfl⟩
      rcases Finset.mem_image.mp hmem with ⟨m, hm, hm_eq⟩; rw [Finset.mem_Ico] at hm
      have hsrc_eq := congrArg G.src hm_eq
      rw [src_cycleArbEdge n a hm.1, src_cycleArbEdge n b hb1] at hsrc_eq
      have hval := congrArg ZMod.val hsrc_eq
      rw [ZMod.val_natCast_of_lt hm.2, ZMod.val_natCast_of_lt b.2] at hval; subst hval
      simp [cycleArbEdge, not_le.mpr hab] at hm_eq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hbad hlt hset
    · exact hbad hlt hset.symm
  · rintro ⟨T, hT⟩
    have hnocyc := ((G.isInArborescence_iff_no_cycle 0 T).mp hT).2.2
    have hchoice : ∀ {m : ℕ}, 1 ≤ m → m < n →
        (false, (m : ZMod n)) ∈ T ∨ (true, ((m - 1 : ℕ) : ZMod n)) ∈ T := by
      intro m hm1 hmn
      have hm_ne : (m : ZMod n) ≠ 0 := fun h0 ↦ by
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt hmn, ZMod.val_zero] at hv; omega
      have he_out := hT.outEdge_mem_outEdges hm_ne
      rw [outEdges_bidirectedCycle, Finset.mem_insert, Finset.mem_singleton] at he_out
      have hsub : (m : ZMod n) - 1 = ((m - 1 : ℕ) : ZMod n) := by
        rw [sub_eq_iff_eq_add]
        have : ((m - 1 : ℕ) : ZMod n) + 1 = ((m - 1 + 1 : ℕ) : ZMod n) := by push_cast; rfl
        rw [this, Nat.sub_add_cancel hm1]
      rcases he_out with he | he
      · exact Or.inl (he ▸ hT.outEdge_mem hm_ne)
      · exact Or.inr (hsub ▸ he ▸ hT.outEdge_mem hm_ne)
    have hno_two : ∀ {m : ℕ}, 1 ≤ m → m + 1 < n →
        ¬ ((false, (m : ZMod n)) ∈ T ∧ (true, (m : ZMod n)) ∈ T) := fun _ _ ⟨hf, hb⟩ ↦
      hnocyc _ (Relation.TransGen.head ⟨(false, _), hf, rfl, rfl⟩
        (Relation.TransGen.single ⟨(true, _), hb, rfl, rfl⟩))
    let S := (Finset.Ico 1 n).filter fun m ↦ (true, ((m - 1 : ℕ) : ZMod n)) ∈ T
    have hdown : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → b < n → b ∈ S → a ∈ S := by
      intro a b ha1 hab hbn hbS; induction b with
      | zero => omega
      | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact hbS
        · apply ih (Nat.le_of_lt_succ hlt) (Nat.lt_of_succ_lt hbn)
          have hb1 : 1 ≤ b := by omega
          have hts : (true, (b : ZMod n)) ∈ T := by simpa [S] using (Finset.mem_filter.mp hbS).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hb1, Nat.lt_of_succ_lt hbn⟩,
            (hchoice hb1 (Nat.lt_of_succ_lt hbn)).resolve_left
              (fun hf ↦ hno_two hb1 hbn ⟨hf, hts⟩)⟩
    let kval : ℕ := if hS : S.Nonempty then S.max' hS else 0
    have hk_lt : kval < n := by
      dsimp only [kval]; split_ifs with hS
      · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem S hS)).1).2
      · exact NeZero.pos n
    let k : Fin n := ⟨kval, hk_lt⟩
    have hmem_S_iff : ∀ {m : ℕ}, m ∈ Finset.Ico 1 n → (m ∈ S ↔ m ≤ k.1) := by
      intro m hm; rw [Finset.mem_Ico] at hm; dsimp only [k, kval]; split_ifs with hS
      · exact ⟨fun hmS ↦ Finset.le_max' S _ hmS, fun hle ↦
          hdown hm.1 hle (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem S hS)).1).2
            (Finset.max'_mem S hS)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hS; simp [hS, show ¬ m ≤ 0 by omega]
    refine ⟨k, Subtype.ext (IsInArborescence.eq_of_outEdge_eq
      (isInArborescence_cycleArbFinset n k) hT fun v hv ↦ ?_)⟩
    have hv1 : 1 ≤ v.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero v).mpr hv)
    have hm_Ico : v.val ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hv1, v.val_lt⟩
    rw [← (isInArborescence_cycleArbFinset n k).eq_outEdge_of_mem hv
      (Finset.mem_image.mpr ⟨v.val, hm_Ico, rfl⟩)
      ((src_cycleArbEdge n k hv1).trans (ZMod.natCast_zmod_val v))]
    dsimp [cycleArbEdge]; split_ifs with hle
    · have hmemT : (true, ((v.val - 1 : ℕ) : ZMod n)) ∈ T :=
        (Finset.mem_filter.mp ((hmem_S_iff hm_Ico).mpr hle)).2
      have hsrc : G.src (true, ((v.val - 1 : ℕ) : ZMod n)) = v := by
        change ((v.val - 1 : ℕ) : ZMod n) + 1 = v
        have : ((v.val - 1 : ℕ) : ZMod n) + 1 = ((v.val - 1 + 1 : ℕ) : ZMod n) := by
          push_cast; rfl
        rw [this, Nat.sub_add_cancel hv1, ZMod.natCast_zmod_val]
      exact hT.eq_outEdge_of_mem hv hmemT hsrc
    · have hnot_true : (true, ((v.val - 1 : ℕ) : ZMod n)) ∉ T :=
        fun ht ↦ hle ((hmem_S_iff hm_Ico).mp (Finset.mem_filter.mpr ⟨hm_Ico, ht⟩))
      exact hT.eq_outEdge_of_mem hv ((hchoice hv1 v.val_lt).resolve_right hnot_true)
        (ZMod.natCast_zmod_val v)

/-- For every `n ≥ 1`, `bidirectedCycle n` has exactly `n` unrooted Eulerian circuits. -/
theorem card_eulerianCircuit_bidirectedCycle (n : ℕ) [NeZero n] :
    Fintype.card (bidirectedCycle n).EulerianCircuit = n := by
  rw [(bidirectedCycle n).card_eulerianCircuit_eq_best (isBalanced_bidirectedCycle n)
    (isActive_bidirectedCycle n) 0, card_isInArborescence_bidirectedCycle n 0]; simp

/-- For every `n ≥ 1` and vertex `r : ZMod n`, `bidirectedCycle n` has `2 * n` closed Eulerian
trails based at `r`. -/
theorem card_eulerianTrail_self_bidirectedCycle (n : ℕ) [NeZero n] (r : ZMod n) :
    Fintype.card ((bidirectedCycle n).EulerianTrail r r) = 2 * n := by
  rw [(bidirectedCycle n).card_eulerianTrail_self_eq_best (isBalanced_bidirectedCycle n)
    (isActive_bidirectedCycle n) r, outdeg_bidirectedCycle,
    card_isInArborescence_bidirectedCycle n r]; simp

/-! #### 2. Bidirected Star on `Option (Fin k)` -/

/-- Bidirected star on `Option (Fin k)` with center `none`, leaves `some i`, outward arcs
`(false, i) : none → some i`, and inward arcs `(true, i) : some i → none`. -/
@[expose] def bidirectedStar (k : ℕ) : DirectedMultigraph (Option (Fin k)) (Bool × Fin k) where
  src e := if e.1 then some e.2 else none
  tgt e := if e.1 then none else some e.2

/-- Definitional expansion of `DirectedMultigraph.bidirectedStar`. -/
theorem bidirectedStar_def (k : ℕ) :
    bidirectedStar k = ⟨fun e : Bool × Fin k ↦ if e.1 then some e.2 else none,
      fun e : Bool × Fin k ↦ if e.1 then none else some e.2⟩ := rfl

@[simp, grind =] theorem outEdges_bidirectedStar_none (k : ℕ) :
    (bidirectedStar k).outEdges none = Finset.univ.image fun i : Fin k ↦ (false, i) := by
  ext ⟨b, i⟩; cases b <;> simp [bidirectedStar]

@[simp, grind =] theorem outEdges_bidirectedStar_some (k : ℕ) (i : Fin k) :
    (bidirectedStar k).outEdges (some i) = {(true, i)} := by
  ext ⟨b, j⟩; cases b
  · simp [bidirectedStar]
  · simp only [mem_outEdges, bidirectedStar, ↓reduceIte, Option.some.injEq,
      Finset.mem_singleton, Prod.mk.injEq, true_and]

@[simp, grind =] theorem inEdges_bidirectedStar_none (k : ℕ) :
    (bidirectedStar k).inEdges none = Finset.univ.image fun i : Fin k ↦ (true, i) := by
  ext ⟨b, i⟩; cases b <;> simp [bidirectedStar]

@[simp, grind =] theorem inEdges_bidirectedStar_some (k : ℕ) (i : Fin k) :
    (bidirectedStar k).inEdges (some i) = {(false, i)} := by
  ext ⟨b, j⟩; cases b
  · simp only [mem_inEdges, bidirectedStar, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Finset.mem_singleton, Prod.mk.injEq, true_and]
  · simp [bidirectedStar]

@[simp, grind =] theorem outdeg_bidirectedStar_none (k : ℕ) :
    (bidirectedStar k).outdeg none = k := by
  rw [outdeg_def, outEdges_bidirectedStar_none,
    Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, Finset.card_fin]

@[simp, grind =] theorem outdeg_bidirectedStar_some (k : ℕ) (i : Fin k) :
    (bidirectedStar k).outdeg (some i) = 1 := by
  rw [outdeg_def, outEdges_bidirectedStar_some, Finset.card_singleton]

@[simp, grind =] theorem indeg_bidirectedStar_none (k : ℕ) :
    (bidirectedStar k).indeg none = k := by
  rw [indeg_def, inEdges_bidirectedStar_none,
    Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, Finset.card_fin]

@[simp, grind =] theorem indeg_bidirectedStar_some (k : ℕ) (i : Fin k) :
    (bidirectedStar k).indeg (some i) = 1 := by
  rw [indeg_def, inEdges_bidirectedStar_some, Finset.card_singleton]

/-- Every `bidirectedStar k` is degree-balanced. -/
theorem isBalanced_bidirectedStar (k : ℕ) : (bidirectedStar k).IsBalanced := by
  rintro (_ | _) <;> simp

/-- When `0 < k`, every vertex of `bidirectedStar k` is active. -/
theorem isActive_bidirectedStar {k : ℕ} (hk : 0 < k) (v : Option (Fin k)) :
    (bidirectedStar k).IsActive v := by
  rcases v with _ | i; exacts [⟨(false, ⟨0, hk⟩), Or.inl rfl⟩, ⟨(true, i), Or.inl rfl⟩]

/-- Every `bidirectedStar k` has a unique `r`-rooted in-arborescence (`card = 1`) for any root `r`.
-/
theorem card_isInArborescence_bidirectedStar (k : ℕ) (r : Option (Fin k)) :
    Fintype.card {T : Finset (Bool × Fin k) // (bidirectedStar k).IsInArborescence r T} = 1 := by
  rw [card_isInArborescence_eq_of_isBalanced (isBalanced_bidirectedStar k) r none]
  let G := bidirectedStar k
  let T₀ : Finset (Bool × Fin k) := Finset.univ.image fun i : Fin k ↦ (true, i)
  have hT₀ : G.IsInArborescence none T₀ := by
    refine ⟨fun e he ↦ ?_, fun v hv ↦ ?_, fun v ↦ ?_⟩
    · rcases Finset.mem_image.mp he with ⟨_, -, rfl⟩; simp [G, bidirectedStar]
    · rcases v with _ | i
      · exact absurd rfl hv
      · refine ⟨(true, i), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩,
          fun ⟨b, j⟩ ⟨_, hsrc⟩ ↦ ?_⟩
        cases b <;> simp_all [G, bidirectedStar]
    · rcases v with _ | i
      · exact ReachesIn.refl G T₀ none
      · exact ReachesIn.single (G := G) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine Fintype.card_eq_one_iff.mpr ⟨⟨T₀, hT₀⟩, fun ⟨T, hT⟩ ↦ Subtype.ext ?_⟩
  refine IsInArborescence.eq_of_outEdge_eq hT hT₀ fun v hv ↦ ?_
  rcases v with _ | i
  · exact absurd rfl hv
  · have h1 := hT.outEdge_mem_outEdges hv; have h2 := hT₀.outEdge_mem_outEdges hv
    rw [outEdges_bidirectedStar_some, Finset.mem_singleton] at h1 h2; exact h1.trans h2.symm

/-- For `0 < k`, `bidirectedStar k` has `(k - 1).factorial` unrooted Eulerian circuits. -/
theorem card_eulerianCircuit_bidirectedStar {k : ℕ} (hk : 0 < k) :
    Fintype.card (bidirectedStar k).EulerianCircuit = (k - 1).factorial := by
  rw [(bidirectedStar k).card_eulerianCircuit_eq_best (isBalanced_bidirectedStar k)
    (isActive_bidirectedStar hk) none, card_isInArborescence_bidirectedStar k none, one_mul,
    Fintype.prod_option]; simp

/-- For `0 < k`, `bidirectedStar k` has `k.factorial` closed Eulerian trails based at its center
`none`. -/
theorem card_eulerianTrail_self_bidirectedStar_center {k : ℕ} (hk : 0 < k) :
    Fintype.card ((bidirectedStar k).EulerianTrail none none) = k.factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have : Nonempty (Bool × Fin (m + 1)) := ⟨(false, 0)⟩
  rw [(bidirectedStar (m + 1)).card_eulerianTrail_eq_outdeg_mul none,
    outdeg_bidirectedStar_none, card_eulerianCircuit_bidirectedStar hk]; simp [Nat.factorial_succ]

/-- For `0 < k`, `bidirectedStar k` has `(k - 1).factorial` closed Eulerian trails based at any
leaf `some i`. -/
theorem card_eulerianTrail_self_bidirectedStar_leaf {k : ℕ} (hk : 0 < k) (i : Fin k) :
    Fintype.card ((bidirectedStar k).EulerianTrail (some i) (some i)) = (k - 1).factorial := by
  have : Nonempty (Bool × Fin k) := ⟨(false, i)⟩
  rw [(bidirectedStar k).card_eulerianTrail_eq_outdeg_mul (some i), outdeg_bidirectedStar_some,
    one_mul, card_eulerianCircuit_bidirectedStar hk]

/-! #### 3. Complete Loopless Digraph `completeLooplessDigraph V` -/

@[simp, grind =] theorem outdeg_completeLooplessDigraph {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) : (completeLooplessDigraph V).outdeg v = Fintype.card V - 1 := by
  rw [outdeg_def]
  have hbij : ((completeLooplessDigraph V).outEdges v).card = (Finset.univ.erase v).card := by
    refine Finset.card_bij (fun e _ ↦ e.1.2) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
      (fun w hw ↦ ⟨⟨(v, w), (Finset.mem_erase.mp hw).1.symm⟩,
        ((completeLooplessDigraph V).mem_outEdges v _).mpr (by simp), rfl⟩)
    · have hsrc : e.1.1 = v := by simpa using ((completeLooplessDigraph V).mem_outEdges v e).mp he
      exact Finset.mem_erase.mpr ⟨hsrc ▸ e.2.symm, Finset.mem_univ _⟩
    · have hs₁ : e₁.1.1 = v := by
        simpa using ((completeLooplessDigraph V).mem_outEdges v e₁).mp he₁
      have hs₂ : e₂.1.1 = v := by
        simpa using ((completeLooplessDigraph V).mem_outEdges v e₂).mp he₂
      exact Subtype.ext (Prod.ext (hs₁.trans hs₂.symm) heq)
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

@[simp, grind =] theorem indeg_completeLooplessDigraph {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) : (completeLooplessDigraph V).indeg v = Fintype.card V - 1 := by
  rw [indeg_def]
  have hbij : ((completeLooplessDigraph V).inEdges v).card = (Finset.univ.erase v).card := by
    refine Finset.card_bij (fun e _ ↦ e.1.1) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
      (fun u hu ↦ ⟨⟨(u, v), (Finset.mem_erase.mp hu).1⟩,
        ((completeLooplessDigraph V).mem_inEdges v _).mpr (by simp), rfl⟩)
    · have htgt : e.1.2 = v := by simpa using ((completeLooplessDigraph V).mem_inEdges v e).mp he
      exact Finset.mem_erase.mpr ⟨htgt ▸ e.2, Finset.mem_univ _⟩
    · have ht₁ : e₁.1.2 = v := by
        simpa using ((completeLooplessDigraph V).mem_inEdges v e₁).mp he₁
      have ht₂ : e₂.1.2 = v := by
        simpa using ((completeLooplessDigraph V).mem_inEdges v e₂).mp he₂
      exact Subtype.ext (Prod.ext heq (ht₁.trans ht₂.symm))
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- On any finite vertex type `V`, `completeLooplessDigraph V` is degree-balanced. -/
theorem isBalanced_completeLooplessDigraph {V : Type*} [Fintype V] [DecidableEq V] :
    (completeLooplessDigraph V).IsBalanced := fun _ ↦ by simp

/-- When `2 ≤ Fintype.card V`, every vertex of `completeLooplessDigraph V` is active. -/
theorem isActive_completeLooplessDigraph {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (v : V) : (completeLooplessDigraph V).IsActive v := by
  classical
  rw [isBalanced_completeLooplessDigraph.isActive_iff_outdeg_pos v, outdeg_completeLooplessDigraph]
  omega

/-- **Cayley In-Arborescence Count on `completeLooplessDigraph V`**: for `2 ≤ Fintype.card V` and
any root `r : V`, `completeLooplessDigraph V` has `Fintype.card V ^ (Fintype.card V - 2)`
`r`-rooted in-arborescences, derived from
`DirectedMultigraph.inForestWeightSum_completeLooplessDigraph_one`. -/
theorem card_isInArborescence_completeLooplessDigraph {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) (r : V) :
    Fintype.card {T : Finset {p : V × V // p.1 ≠ p.2} //
        (completeLooplessDigraph V).IsInArborescence r T} =
      Fintype.card V ^ (Fintype.card V - 2) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hsum_arb : ∑ u : V, ((completeLooplessDigraph V).arborescenceWeightSum (fun _ ↦ (1 : ℤ)) u) =
      (Fintype.card V : ℤ) * Fintype.card {T : Finset {p : V × V // p.1 ≠ p.2} //
        (completeLooplessDigraph V).IsInArborescence r T} := by
    have hconst : ∀ u : V, (completeLooplessDigraph V).arborescenceWeightSum (fun _ ↦ (1 : ℤ)) u =
        (Fintype.card {T : Finset {p : V × V // p.1 ≠ p.2} //
          (completeLooplessDigraph V).IsInArborescence r T} : ℤ) := fun u ↦ by
      rw [arborescenceWeightSum_one]
      have hcard := (completeLooplessDigraph V).card_isInArborescence_eq_of_isBalanced
        isBalanced_completeLooplessDigraph u r
      have hsub : (@Finset.filter _ ((completeLooplessDigraph V).IsInArborescence u)
          (Classical.decPred _) Finset.univ).card =
          Fintype.card {T : Finset {p : V × V // p.1 ≠ p.2} //
            (completeLooplessDigraph V).IsInArborescence u T} := by
        exact (Fintype.card_of_subtype
          (@Finset.filter _ ((completeLooplessDigraph V).IsInArborescence u)
            (Classical.decPred _) Finset.univ)
          fun T ↦ by simp).symm
      rw [hsub, hcard]
    simp [hconst]
  have hfor := (completeLooplessDigraph V).inForestWeightSum_sub_one_eq_sum_arborescenceWeightSum
    (fun _ ↦ (1 : ℤ))
  have hc := inForestWeightSum_completeLooplessDigraph_one V (m := Fintype.card V - 1) le_rfl
  rw [Nat.choose_self, Nat.cast_one, one_mul, hfor, hsum_arb] at hc
  have hpow : (Fintype.card V : ℤ) ^ (Fintype.card V - 1) =
      (Fintype.card V : ℤ) * (Fintype.card V ^ (Fintype.card V - 2) : ℤ) := by
    rw [show Fintype.card V - 1 = (Fintype.card V - 2) + 1 by omega, pow_succ']
  rw [hpow] at hc
  have hn0 : (Fintype.card V : ℤ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card V ≠ 0)
  exact Int.ofNat.inj (mul_left_cancel₀ hn0 hc)

/-- For `2 ≤ Fintype.card V` and any root `r : V`, the `(r, r)` principal minor of the unweighted
outgoing Laplacian of `completeLooplessDigraph V` equals
`(Fintype.card V : ℤ) ^ (Fintype.card V - 2)`. -/
theorem det_submatrix_outLaplacianMatrix_completeLooplessDigraph {V : Type*} [Fintype V]
    [DecidableEq V] (hV : 2 ≤ Fintype.card V) (r : V) :
    (((completeLooplessDigraph V).outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
      (fun x : {v : V // v ≠ r} ↦ x.1) (fun x : {v : V // v ≠ r} ↦ x.1)).det =
      (Fintype.card V : ℤ) ^ (Fintype.card V - 2) := by
  rw [← (completeLooplessDigraph V).natCast_card_isInArborescence_eq_det_outLaplacianMatrix r,
    card_isInArborescence_completeLooplessDigraph hV r, Nat.cast_pow]

/-- **Eulerian Circuit Count on `completeLooplessDigraph V`**: for any finite vertex type `V` with
`2 ≤ Fintype.card V`, the number of unrooted directed Eulerian circuits of
`completeLooplessDigraph V` equals
`Fintype.card V ^ (Fintype.card V - 2) * (Fintype.card V - 2).factorial ^ Fintype.card V`. -/
theorem card_eulerianCircuit_completeLooplessDigraph {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) :
    Fintype.card (completeLooplessDigraph V).EulerianCircuit =
      Fintype.card V ^ (Fintype.card V - 2) *
        (Fintype.card V - 2).factorial ^ Fintype.card V := by
  obtain ⟨r⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [(completeLooplessDigraph V).card_eulerianCircuit_eq_best isBalanced_completeLooplessDigraph
    (isActive_completeLooplessDigraph hV) r, card_isInArborescence_completeLooplessDigraph hV r]
  congr 1; have hsub : Fintype.card V - 1 - 1 = Fintype.card V - 2 := rfl
  simp [outdeg_completeLooplessDigraph, hsub]

/-- **Vertex-Rooted Closed Eulerian Trail Count on `completeLooplessDigraph V`**: for
`2 ≤ Fintype.card V` and any base vertex `r : V`, `completeLooplessDigraph V` has
`(Fintype.card V - 1) * Fintype.card V ^ (Fintype.card V - 2) *
(Fintype.card V - 2).factorial ^ Fintype.card V` closed Eulerian trails based at `r`. -/
theorem card_eulerianTrail_self_completeLooplessDigraph {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) (r : V) :
    Fintype.card ((completeLooplessDigraph V).EulerianTrail r r) =
      (Fintype.card V - 1) * Fintype.card V ^ (Fintype.card V - 2) *
        (Fintype.card V - 2).factorial ^ Fintype.card V := by
  obtain ⟨u, hu⟩ := Fintype.exists_ne_of_one_lt_card (by omega) r
  have : Nonempty {p : V × V // p.1 ≠ p.2} := ⟨⟨(u, r), hu⟩⟩
  rw [(completeLooplessDigraph V).card_eulerianTrail_eq_outdeg_mul r,
    outdeg_completeLooplessDigraph, card_eulerianCircuit_completeLooplessDigraph hV, Nat.mul_assoc]

end Benchmarks

end DirectedMultigraph
