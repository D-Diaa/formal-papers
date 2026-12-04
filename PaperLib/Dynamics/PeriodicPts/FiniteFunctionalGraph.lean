module

public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import PaperLib.Dynamics.PeriodicPts.InjectiveFunctionalGraph
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import PaperLib.Dynamics.PeriodicPts.PreperiodicSet
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Finite Functional Graphs, Rooted-Tree Basins, and Component Cycle-Tree Decompositions

This module develops the combinatorial orbit structure of an arbitrary self-map $T : V \to V$ on a
finite vertex type $V$. Every forward orbit enters `Function.periodicPts` at a canonical least
iterate `Dynamics.cycleEntryTime` and entry point `Dynamics.cycleEntry`, decomposing $V$ globally
into a permutation `Dynamics.periodicPerm` of pairwise disjoint Bergeron--Labelle--Leroux
rooted-tree basins `Dynamics.cycleBasinFinset`, and componentwise across `Dynamics.funcGraphSetoid`
into a transitive central cycle `Dynamics.compCycleFinset` together with pairwise disjoint attached
transient trees `Dynamics.attachedTreeFinset` indexed by `Dynamics.attachedRoots`.

## Main declarations

- `Dynamics.periodicFinset`, `Dynamics.periodicPerm`, `Dynamics.exists_iterate_mem_periodicPts`:
  periodic locus finset, periodic permutation, and finite-type eventual periodicity.
- `Dynamics.cycleEntryTime`, `Dynamics.cycleEntry`, `Dynamics.cycleEntryTime_eq_zero_iff`,
  `Dynamics.cycleEntryTime_apply_add_one`, `Dynamics.cycleEntry_apply_of_notMem_periodicPts`:
  canonical least cycle-entry time and cycle-entry map with one-step recurrences.
- `Dynamics.cycleBasinFinset`, `Dynamics.biUnion_cycleBasinFinset_eq_univ`,
  `Dynamics.pairwiseDisjoint_cycleBasinFinset`, `Dynamics.cycleBasinParent`,
  `Dynamics.isTree_graphOfParentMap_cycleBasinParent`: cycle-basin partition and basin trees.
- `Dynamics.compFinset`, `Dynamics.compRestrict`, `Dynamics.compCycleFinset`,
  `Dynamics.isCycleComponent_compCycleFinset`, `Dynamics.attachedRoots`,
  `Dynamics.attachedTreeFinset`, `Dynamics.biUnion_attachedTreeFinset`,
  `Dynamics.card_compFinset_eq`, `Dynamics.attachedTreeMap`,
  `Dynamics.isTree_graphOfParentMap_attachedTreeMap`: component central cycles and attached trees.
- `Dynamics.finSixFuncGraphMap`: concrete six-vertex witness on `Fin 6`.
-/

public section

namespace Dynamics

/-! ### 1. Periodic Locus Bijection and Canonical Periodic Permutation -/

section PeriodicBijection

variable {V : Type*}

/-- Every self-map $T : V \to V$ maps its periodic locus `Function.periodicPts` into itself. -/
theorem mapsTo_periodicPts (T : V → V) :
    Set.MapsTo T (Function.periodicPts T) (Function.periodicPts T) :=
  (Function.Commute.refl T).mapsTo_periodicPts

/-- Every self-map $T : V \to V$ restricts to a bijection on `Function.periodicPts`. -/
theorem bijOn_periodicPts (T : V → V) :
    Set.BijOn T (Function.periodicPts T) (Function.periodicPts T) :=
  Function.bijOn_periodicPts T

/-- The canonical permutation of `Function.periodicPts` induced by restricting $T : V \to V$. -/
noncomputable def periodicPerm (T : V → V) : Equiv.Perm {v : V // v ∈ Function.periodicPts T} :=
  (bijOn_periodicPts T).equiv

/-- Definitional unfolding of `Dynamics.periodicPerm`. -/
lemma periodicPerm_def (T : V → V) : periodicPerm T = (bijOn_periodicPts T).equiv := by rfl

@[simp, grind =] lemma periodicPerm_apply (T : V → V) (z : {v : V // v ∈ Function.periodicPts T}) :
    periodicPerm T z = ⟨T z.1, mapsTo_periodicPts T z.2⟩ := by rfl

@[grind =] lemma periodicPerm_val (T : V → V) (z : {v : V // v ∈ Function.periodicPts T}) :
    (periodicPerm T z).1 = T z.1 := by rfl

@[simp] lemma periodicPerm_symm_apply (T : V → V) (z : {v : V // v ∈ Function.periodicPts T}) :
    (periodicPerm T).symm ⟨T z.1, mapsTo_periodicPts T z.2⟩ = z := by
  simpa only [periodicPerm_apply] using (periodicPerm T).symm_apply_apply z

/-- Applying $T$ preserves the functional graph quotient class in `Dynamics.funcGraphSetoid`. -/
@[simp] lemma quotient_mk_apply_funcGraphSetoid (T : V → V) (v : V) :
    Quotient.mk (funcGraphSetoid T) (T v) = Quotient.mk (funcGraphSetoid T) v :=
  Quotient.sound ⟨0, 1, rfl⟩

end PeriodicBijection

/-! ### 2. Canonical Cycle-Entry Time and Entry Map -/

section CycleEntry

variable {V : Type*} [Finite V]

/-- On a finite type $V$, every vertex $v \in V$ enters `Function.periodicPts` after finitely many
iterates of $T : V \to V$. -/
theorem exists_iterate_mem_periodicPts (T : V → V) (v : V) :
    ∃ m : ℕ, (T^[m]) v ∈ Function.periodicPts T :=
  (mem_singlePreperiodicSet_iff_exists_iterate_mem_periodicPts T v).mp <| by
    rw [singlePreperiodicSet_eq_univ_of_finite]; exact Set.mem_univ v

/-- Canonical least iterate count $\tau_T(v) \in \mathbb{N}$ at which the forward orbit of $v$
under $T : V \to V$ enters `Function.periodicPts`. -/
noncomputable def cycleEntryTime (T : V → V) (v : V) : ℕ :=
  @Nat.find (fun m : ℕ ↦ (T^[m]) v ∈ Function.periodicPts T) (Classical.decPred _)
    (exists_iterate_mem_periodicPts T v)

/-- Definitional unfolding of `Dynamics.cycleEntryTime`. -/
lemma cycleEntryTime_def (T : V → V) (v : V) :
    cycleEntryTime T v = @Nat.find (fun m : ℕ ↦ (T^[m]) v ∈ Function.periodicPts T)
      (Classical.decPred _) (exists_iterate_mem_periodicPts T v) := by rfl

/-- Canonical cycle-entry point $\rho_T(v) = T^{[\tau_T(v)]}(v)$ in `Function.periodicPts`. -/
noncomputable def cycleEntry (T : V → V) (v : V) : V := (T^[cycleEntryTime T v]) v

/-- Definitional unfolding of `Dynamics.cycleEntry`. -/
lemma cycleEntry_def (T : V → V) (v : V) : cycleEntry T v = (T^[cycleEntryTime T v]) v := by rfl

/-- For every $v \in V$, `Dynamics.cycleEntry` belongs to `Function.periodicPts`. -/
theorem cycleEntry_mem_periodicPts (T : V → V) (v : V) :
    cycleEntry T v ∈ Function.periodicPts T :=
  @Nat.find_spec (fun m : ℕ ↦ (T^[m]) v ∈ Function.periodicPts T) (Classical.decPred _)
    (exists_iterate_mem_periodicPts T v)

/-- Minimality of `Dynamics.cycleEntryTime`: if $T^{[m]}(v)$ is periodic, $\tau_T(v) \le m$. -/
lemma cycleEntryTime_le_of_mem_periodicPts {T : V → V} {v : V} {m : ℕ}
    (hm : (T^[m]) v ∈ Function.periodicPts T) : cycleEntryTime T v ≤ m :=
  @Nat.find_min' (fun k : ℕ ↦ (T^[k]) v ∈ Function.periodicPts T) (Classical.decPred _)
    (exists_iterate_mem_periodicPts T v) m hm

/-- For $m < \tau_T(v)$, the iterate $T^{[m]}(v)$ is not in `Function.periodicPts`. -/
lemma iterate_notMem_periodicPts_of_lt_cycleEntryTime {T : V → V} {v : V} {m : ℕ}
    (hm : m < cycleEntryTime T v) : (T^[m]) v ∉ Function.periodicPts T :=
  @Nat.find_min (fun k : ℕ ↦ (T^[k]) v ∈ Function.periodicPts T) (Classical.decPred _)
    (exists_iterate_mem_periodicPts T v) m hm

/-- The cycle-entry time $\tau_T(v)$ vanishes if and only if $v \in \mathrm{Per}(T)$. -/
@[simp, grind =] theorem cycleEntryTime_eq_zero_iff (T : V → V) (v : V) :
    cycleEntryTime T v = 0 ↔ v ∈ Function.periodicPts T :=
  @Nat.find_eq_zero (fun m : ℕ ↦ (T^[m]) v ∈ Function.periodicPts T) (Classical.decPred _)
    (exists_iterate_mem_periodicPts T v)

/-- On `Function.periodicPts`, `Dynamics.cycleEntry` is the identity. -/
@[simp] theorem cycleEntry_of_mem_periodicPts {T : V → V} {v : V}
    (hv : v ∈ Function.periodicPts T) : cycleEntry T v = v := by
  rw [cycleEntry_def, (cycleEntryTime_eq_zero_iff T v).mpr hv, Function.iterate_zero_apply]

/-- Off `Function.periodicPts`, advancing by $T$ decreases `Dynamics.cycleEntryTime` by $1$. -/
theorem cycleEntryTime_apply_add_one {T : V → V} {v : V} (hv : v ∉ Function.periodicPts T) :
    cycleEntryTime T (T v) + 1 = cycleEntryTime T v := by
  have hpos : 0 < cycleEntryTime T v :=
    Nat.pos_of_ne_zero fun h0 ↦ hv ((cycleEntryTime_eq_zero_iff T v).mp h0)
  have hle1 : cycleEntryTime T (T v) ≤ cycleEntryTime T v - 1 :=
    cycleEntryTime_le_of_mem_periodicPts <| by
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
      exact cycleEntry_mem_periodicPts T v
  have hle2 : cycleEntryTime T v ≤ cycleEntryTime T (T v) + 1 :=
    cycleEntryTime_le_of_mem_periodicPts <| by
      rw [Function.iterate_succ_apply]; exact cycleEntry_mem_periodicPts T (T v)
  omega

/-- Off `Function.periodicPts`, `Dynamics.cycleEntry` is invariant under $T$. -/
@[simp] theorem cycleEntry_apply_of_notMem_periodicPts {T : V → V} {v : V}
    (hv : v ∉ Function.periodicPts T) : cycleEntry T (T v) = cycleEntry T v := by
  rw [cycleEntry_def, ← Function.iterate_succ_apply T (cycleEntryTime T (T v)) v,
    Nat.succ_eq_add_one, cycleEntryTime_apply_add_one hv, ← cycleEntry_def]

end CycleEntry

/-! ### 3. Periodic Finset and Bergeron--Labelle--Leroux Rooted-Tree Basins -/

section CycleBasins

variable {V : Type*} [Fintype V]

/-- Finite set of periodic points $\mathrm{Per}(T)$ of a self-map $T : V \to V$ on a `Fintype`. -/
noncomputable def periodicFinset (T : V → V) : Finset V :=
  @Finset.filter V (· ∈ Function.periodicPts T) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Dynamics.periodicFinset`. -/
lemma periodicFinset_def (T : V → V) :
    periodicFinset T =
      @Finset.filter V (· ∈ Function.periodicPts T) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] lemma mem_periodicFinset_iff {T : V → V} {v : V} :
    v ∈ periodicFinset T ↔ v ∈ Function.periodicPts T := by simp [periodicFinset]

@[simp] lemma coe_periodicFinset (T : V → V) :
    (periodicFinset T : Set V) = Function.periodicPts T := by ext v; exact mem_periodicFinset_iff

/-- For every $v \in V$, `Dynamics.cycleEntry` belongs to `Dynamics.periodicFinset`. -/
theorem cycleEntry_mem_periodicFinset (T : V → V) (v : V) :
    cycleEntry T v ∈ periodicFinset T := mem_periodicFinset_iff.mpr (cycleEntry_mem_periodicPts T v)

/-- The Bergeron--Labelle--Leroux cycle basin $B_T(z) = \{v \in V \mid \rho_T(v) = z\}$. -/
noncomputable def cycleBasinFinset (T : V → V) (z : V) : Finset V :=
  @Finset.filter V (fun v ↦ cycleEntry T v = z) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Dynamics.cycleBasinFinset`. -/
lemma cycleBasinFinset_def (T : V → V) (z : V) :
    cycleBasinFinset T z =
      @Finset.filter V (fun v ↦ cycleEntry T v = z) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] lemma mem_cycleBasinFinset_iff {T : V → V} {z v : V} :
    v ∈ cycleBasinFinset T z ↔ cycleEntry T v = z := by simp [cycleBasinFinset]

/-- Every periodic point $z \in \mathrm{Per}(T)$ lies in its basin `Dynamics.cycleBasinFinset`. -/
lemma self_mem_cycleBasinFinset {T : V → V} {z : V} (hz : z ∈ Function.periodicPts T) :
    z ∈ cycleBasinFinset T z := mem_cycleBasinFinset_iff.mpr (cycleEntry_of_mem_periodicPts hz)

/-- Taking the union of `Dynamics.cycleBasinFinset` over $z \in \mathrm{Per}(T)$ covers
`Finset.univ`. -/
theorem biUnion_cycleBasinFinset_eq_univ [DecidableEq V] (T : V → V) :
    (periodicFinset T).biUnion (cycleBasinFinset T) = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, mem_periodicFinset_iff, mem_cycleBasinFinset_iff, Finset.mem_univ,
    iff_true]
  exact ⟨cycleEntry T v, cycleEntry_mem_periodicPts T v, rfl⟩

/-- The cycle basins `Dynamics.cycleBasinFinset` over `Dynamics.periodicFinset` are pairwise
disjoint. -/
theorem pairwiseDisjoint_cycleBasinFinset (T : V → V) :
    Set.PairwiseDisjoint (↑(periodicFinset T) : Set V) (cycleBasinFinset T) :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
    hne ((mem_cycleBasinFinset_iff.mp hv₁).symm.trans (mem_cycleBasinFinset_iff.mp hv₂))

/-- Summing cardinalities of `Dynamics.cycleBasinFinset` over `Dynamics.periodicFinset` gives
`|V|`. -/
theorem card_univ_eq_sum_card_cycleBasinFinset (T : V → V) :
    (Finset.univ : Finset V).card = ∑ z ∈ periodicFinset T, (cycleBasinFinset T z).card := by
  classical
  rw [← biUnion_cycleBasinFinset_eq_univ T,
    Finset.card_biUnion (pairwiseDisjoint_cycleBasinFinset T)]

/-- Every non-root element $v \neq z$ in $B_T(z)$ maps under $T$ into $B_T(z)$. -/
lemma apply_mem_cycleBasinFinset_of_ne {T : V → V} {z v : V}
    (hv : v ∈ cycleBasinFinset T z) (hne : v ≠ z) : T v ∈ cycleBasinFinset T z := by
  have hentry : cycleEntry T v = z := mem_cycleBasinFinset_iff.mp hv
  have hv_nper : v ∉ Function.periodicPts T := fun hper ↦
    hne ((cycleEntry_of_mem_periodicPts hper).symm.trans hentry)
  exact mem_cycleBasinFinset_iff.mpr ((cycleEntry_apply_of_notMem_periodicPts hv_nper).trans hentry)

/-- Root-stabilized parent map on `Dynamics.cycleBasinFinset` for $z \in \mathrm{Per}(T)$, fixing
$z$ and sending $v \mapsto T(v)$ for $v \neq z$. -/
noncomputable def cycleBasinParent (T : V → V) {z : V} (hz : z ∈ Function.periodicPts T)
    (v : {v : V // v ∈ cycleBasinFinset T z}) : {v : V // v ∈ cycleBasinFinset T z} :=
  let _ := Classical.decEq V
  if hv : v.1 = z then ⟨z, self_mem_cycleBasinFinset hz⟩
  else ⟨T v.1, apply_mem_cycleBasinFinset_of_ne v.2 hv⟩

/-- Definitional unfolding of `Dynamics.cycleBasinParent`. -/
lemma cycleBasinParent_def (T : V → V) {z : V} (hz : z ∈ Function.periodicPts T)
    (v : {v : V // v ∈ cycleBasinFinset T z}) :
    cycleBasinParent T hz v = (let _ := Classical.decEq V
      if hv : v.1 = z then ⟨z, self_mem_cycleBasinFinset hz⟩
      else ⟨T v.1, apply_mem_cycleBasinFinset_of_ne v.2 hv⟩) := by rfl

@[simp, grind =] theorem cycleBasinParent_self (T : V → V) {z : V}
    (hz : z ∈ Function.periodicPts T) :
    cycleBasinParent T hz ⟨z, self_mem_cycleBasinFinset hz⟩ =
      ⟨z, self_mem_cycleBasinFinset hz⟩ := by simp [cycleBasinParent]

@[simp, grind =] theorem cycleBasinParent_of_ne (T : V → V) {z : V}
    (hz : z ∈ Function.periodicPts T) {v : {v : V // v ∈ cycleBasinFinset T z}} (hv : v.1 ≠ z) :
    cycleBasinParent T hz v = ⟨T v.1, apply_mem_cycleBasinFinset_of_ne v.2 hv⟩ := by
  simp [cycleBasinParent, hv]

/-- Iterating `Dynamics.cycleBasinParent` for `Dynamics.cycleEntryTime` steps reaches $z$. -/
theorem iterate_cycleBasinParent_cycleEntryTime (T : V → V) {z : V}
    (hz : z ∈ Function.periodicPts T) (v : {v : V // v ∈ cycleBasinFinset T z}) :
    ((cycleBasinParent T hz)^[cycleEntryTime T v.1]) v = ⟨z, self_mem_cycleBasinFinset hz⟩ := by
  suffices ∀ (k : ℕ) (w : {v : V // v ∈ cycleBasinFinset T z}), cycleEntryTime T w.1 = k →
      ((cycleBasinParent T hz)^[k]) w = ⟨z, self_mem_cycleBasinFinset hz⟩ from
    this (cycleEntryTime T v.1) v rfl
  intro k; induction k with
  | zero =>
    intro w hw
    have hw_per : w.1 ∈ Function.periodicPts T := (cycleEntryTime_eq_zero_iff T w.1).mp hw
    exact Subtype.ext
      ((cycleEntry_of_mem_periodicPts hw_per).symm.trans (mem_cycleBasinFinset_iff.mp w.2))
  | succ k ih =>
    intro w hw
    have hw_nper : w.1 ∉ Function.periodicPts T := fun hper ↦
      Nat.succ_ne_zero k (((cycleEntryTime_eq_zero_iff T w.1).mpr hper).symm.trans hw).symm
    have hne : w.1 ≠ z := fun heq ↦ hw_nper (by rwa [heq])
    have hstep := cycleEntryTime_apply_add_one hw_nper
    rw [Function.iterate_succ_apply, cycleBasinParent_of_ne T hz hne]
    exact ih ⟨T w.1, apply_mem_cycleBasinFinset_of_ne w.2 hne⟩ (by dsimp only; omega)

/-- Every vertex in `Dynamics.cycleBasinFinset` reaches $z$ under `Dynamics.cycleBasinParent`. -/
theorem exists_iterate_cycleBasinParent_eq_root (T : V → V) {z : V}
    (hz : z ∈ Function.periodicPts T) (v : {v : V // v ∈ cycleBasinFinset T z}) :
    ∃ k : ℕ, ((cycleBasinParent T hz)^[k]) v = ⟨z, self_mem_cycleBasinFinset hz⟩ :=
  ⟨cycleEntryTime T v.1, iterate_cycleBasinParent_cycleEntryTime T hz v⟩

/-- The parent graph `SimpleGraph.graphOfParentMap` of `Dynamics.cycleBasinParent` is a tree. -/
theorem isTree_graphOfParentMap_cycleBasinParent (T : V → V) {z : V}
    (hz : z ∈ Function.periodicPts T) :
    (SimpleGraph.graphOfParentMap (cycleBasinParent T hz)).IsTree :=
  SimpleGraph.isTree_graphOfParentMap (cycleBasinParent_self T hz)
    (exists_iterate_cycleBasinParent_eq_root T hz)

@[simp] theorem rootedTreeEquivParentMap_symm_cycleBasinParent (T : V → V) {z : V}
    (hz : z ∈ Function.periodicPts T) :
    ((SimpleGraph.rootedTreeEquivParentMap ⟨z, self_mem_cycleBasinFinset hz⟩).symm
      ⟨cycleBasinParent T hz, cycleBasinParent_self T hz,
        exists_iterate_cycleBasinParent_eq_root T hz⟩).1 =
      SimpleGraph.graphOfParentMap (cycleBasinParent T hz) := by rfl

end CycleBasins

/-! ### 4. Connected-Component Central Cycles and Attached Transient Trees -/

section ComponentDecomposition

variable {V : Type*} [Fintype V]

/-- Vertex finset $V_C = \{v \in V \mid [v]_{\sim_T} = C\}$ of component $C \in V / {\sim_T}$. -/
noncomputable def compFinset (T : V → V) (C : Quotient (funcGraphSetoid T)) : Finset V :=
  @Finset.filter V (fun v ↦ Quotient.mk (funcGraphSetoid T) v = C) (Classical.decPred _)
    Finset.univ

/-- Definitional unfolding of `Dynamics.compFinset`. -/
lemma compFinset_def (T : V → V) (C : Quotient (funcGraphSetoid T)) :
    compFinset T C = @Finset.filter V (fun v ↦ Quotient.mk (funcGraphSetoid T) v = C)
      (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] lemma mem_compFinset_iff {T : V → V} {C : Quotient (funcGraphSetoid T)} {v : V} :
    v ∈ compFinset T C ↔ Quotient.mk (funcGraphSetoid T) v = C := by simp [compFinset]

/-- Coercing `Dynamics.compFinset` at the class of $x$ recovers `Dynamics.funcGraphComp`. -/
lemma coe_compFinset_mk (T : V → V) (x : V) :
    (compFinset T (Quotient.mk (funcGraphSetoid T) x) : Set V) = funcGraphComp T x := by
  ext v
  simp only [Finset.mem_coe, mem_compFinset_iff, Quotient.eq (r := funcGraphSetoid T),
    mem_funcGraphComp_iff]
  exact ⟨funcGraphRel_symm, funcGraphRel_symm⟩

/-- Every functional graph component `Dynamics.compFinset` is nonempty. -/
theorem compFinset_nonempty (T : V → V) (C : Quotient (funcGraphSetoid T)) :
    (compFinset T C).Nonempty :=
  let ⟨v, hv⟩ := Quotient.exists_rep C; ⟨v, mem_compFinset_iff.mpr hv⟩

/-- Complete invariance of `Dynamics.compFinset`: $T(v) \in V_C \iff v \in V_C$. -/
theorem apply_mem_compFinset_iff {T : V → V} {C : Quotient (funcGraphSetoid T)} {v : V} :
    T v ∈ compFinset T C ↔ v ∈ compFinset T C := by
  simp only [mem_compFinset_iff, quotient_mk_apply_funcGraphSetoid]

/-- Complete iterate invariance of `Dynamics.compFinset`: $T^{[m]}(v) \in V_C \iff v \in V_C$. -/
lemma iterate_mem_compFinset_iff {T : V → V} {C : Quotient (funcGraphSetoid T)} {v : V} (m : ℕ) :
    (T^[m]) v ∈ compFinset T C ↔ v ∈ compFinset T C := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', apply_mem_compFinset_iff, ih]

/-- Restriction $T|_C : V_C \to V_C$ of $T : V \to V$ to `Dynamics.compFinset`. -/
noncomputable def compRestrict (T : V → V) (C : Quotient (funcGraphSetoid T))
    (v : {v : V // v ∈ compFinset T C}) : {v : V // v ∈ compFinset T C} :=
  ⟨T v.1, apply_mem_compFinset_iff.mpr v.2⟩

/-- Definitional unfolding of `Dynamics.compRestrict`. -/
lemma compRestrict_def (T : V → V) (C : Quotient (funcGraphSetoid T))
    (v : {v : V // v ∈ compFinset T C}) :
    compRestrict T C v = ⟨T v.1, apply_mem_compFinset_iff.mpr v.2⟩ := by rfl

@[simp, grind =] lemma compRestrict_apply (T : V → V) (C : Quotient (funcGraphSetoid T))
    (v : {v : V // v ∈ compFinset T C}) :
    compRestrict T C v = ⟨T v.1, apply_mem_compFinset_iff.mpr v.2⟩ := by rfl

/-- The component vertex sets `Dynamics.compFinset` cover `Finset.univ`. -/
theorem biUnion_compFinset_eq_univ [DecidableEq V] (T : V → V)
    [Fintype (Quotient (funcGraphSetoid T))] :
    (Finset.univ : Finset (Quotient (funcGraphSetoid T))).biUnion (compFinset T) = Finset.univ := by
  ext v; simp

/-- Component vertex sets `Dynamics.compFinset` for distinct quotient classes are disjoint. -/
theorem pairwiseDisjoint_compFinset (T : V → V) :
    Set.PairwiseDisjoint (Set.univ : Set (Quotient (funcGraphSetoid T))) (compFinset T) :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
    hne ((mem_compFinset_iff.mp hv₁).symm.trans (mem_compFinset_iff.mp hv₂))

/-- Summing cardinalities of `Dynamics.compFinset` across components gives `Finset.univ.card`. -/
theorem card_univ_eq_sum_card_compFinset (T : V → V) [Fintype (Quotient (funcGraphSetoid T))] :
    (Finset.univ : Finset V).card =
      ∑ C : Quotient (funcGraphSetoid T), (compFinset T C).card := by
  classical
  rw [← biUnion_compFinset_eq_univ T,
    Finset.card_biUnion (fun C₁ _ C₂ _ hne ↦ pairwiseDisjoint_compFinset T trivial trivial hne)]

/-- Summing cardinalities of `Dynamics.compFinset` across all components equals `Fintype.card V`. -/
theorem card_eq_sum_card_compFinset (T : V → V) [Fintype (Quotient (funcGraphSetoid T))] :
    Fintype.card V = ∑ C : Quotient (funcGraphSetoid T), (compFinset T C).card := by
  rw [← Finset.card_univ, card_univ_eq_sum_card_compFinset T]

/-- Central cycle $Z_C = V_C \cap \mathrm{Per}(T)$ of a functional graph component $C$. -/
noncomputable def compCycleFinset (T : V → V) (C : Quotient (funcGraphSetoid T)) : Finset V :=
  let _ := Classical.decEq V
  compFinset T C ∩ periodicFinset T

/-- Definitional unfolding of `Dynamics.compCycleFinset`. -/
lemma compCycleFinset_def (T : V → V) (C : Quotient (funcGraphSetoid T)) :
    compCycleFinset T C =
      (let _ := Classical.decEq V; compFinset T C ∩ periodicFinset T) := by rfl

/-- Intersection formula for `Dynamics.compCycleFinset`. -/
lemma compCycleFinset_eq_inter [DecidableEq V] (T : V → V) (C : Quotient (funcGraphSetoid T)) :
    compCycleFinset T C = compFinset T C ∩ periodicFinset T := by ext v; simp [compCycleFinset]

@[simp, grind =] lemma mem_compCycleFinset_iff {T : V → V} {C : Quotient (funcGraphSetoid T)}
    {v : V} : v ∈ compCycleFinset T C ↔ v ∈ compFinset T C ∧ v ∈ periodicFinset T := by
  simp [compCycleFinset]

/-- Every central cycle `Dynamics.compCycleFinset` is contained in `Dynamics.compFinset`. -/
lemma compCycleFinset_subset_compFinset (T : V → V) (C : Quotient (funcGraphSetoid T)) :
    compCycleFinset T C ⊆ compFinset T C := fun _ hv ↦ (mem_compCycleFinset_iff.mp hv).1

/-- Every functional graph component $C$ has a nonempty central cycle `Dynamics.compCycleFinset`. -/
theorem compCycleFinset_nonempty (T : V → V) (C : Quotient (funcGraphSetoid T)) :
    (compCycleFinset T C).Nonempty := by
  obtain ⟨v₀, hv₀⟩ := compFinset_nonempty T C
  refine ⟨cycleEntry T v₀, mem_compCycleFinset_iff.mpr ⟨?_, cycleEntry_mem_periodicFinset T v₀⟩⟩
  rw [cycleEntry_def]; exact (iterate_mem_compFinset_iff (cycleEntryTime T v₀)).mpr hv₀

/-- Each central cycle `Dynamics.compCycleFinset` is forward-invariant under $T$. -/
theorem mapsTo_compCycleFinset (T : V → V) (C : Quotient (funcGraphSetoid T)) :
    Set.MapsTo T (compCycleFinset T C) (compCycleFinset T C) := fun _ hv ↦ by
  rcases mem_compCycleFinset_iff.mp (Finset.mem_coe.mp hv) with ⟨hcomp, hper⟩
  exact Finset.mem_coe.mpr (mem_compCycleFinset_iff.mpr ⟨apply_mem_compFinset_iff.mpr hcomp,
    mem_periodicFinset_iff.mpr (mapsTo_periodicPts T (mem_periodicFinset_iff.mp hper))⟩)

/-- The self-map $T$ restricts to a bijection on `Dynamics.compCycleFinset`. -/
theorem bijOn_compCycleFinset (T : V → V) (C : Quotient (funcGraphSetoid T)) :
    Set.BijOn T (compCycleFinset T C) (compCycleFinset T C) := by
  refine ⟨mapsTo_compCycleFinset T C, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
  · exact (bijOn_periodicPts T).injOn
      (mem_periodicFinset_iff.mp (mem_compCycleFinset_iff.mp (Finset.mem_coe.mp hx)).2)
      (mem_periodicFinset_iff.mp (mem_compCycleFinset_iff.mp (Finset.mem_coe.mp hy)).2) hxy
  · rcases mem_compCycleFinset_iff.mp (Finset.mem_coe.mp hy) with ⟨hy_comp, hy_per⟩
    obtain ⟨x, hx_per, hTx⟩ := (bijOn_periodicPts T).surjOn (mem_periodicFinset_iff.mp hy_per)
    exact ⟨x, Finset.mem_coe.mpr (mem_compCycleFinset_iff.mpr
      ⟨apply_mem_compFinset_iff.mp (hTx.symm ▸ hy_comp), mem_periodicFinset_iff.mpr hx_per⟩), hTx⟩

/-- Single-orbit transitivity on `Dynamics.compCycleFinset`: for any $x, y \in Z_C$, some forward
iterate $T^{[k]}(x)$ equals $y$. -/
theorem exists_iterate_eq_of_mem_compCycleFinset {T : V → V} {C : Quotient (funcGraphSetoid T)}
    {x : V} (hx : x ∈ compCycleFinset T C) {y : V} (hy : y ∈ compCycleFinset T C) :
    ∃ k : ℕ, (T^[k]) x = y := by
  rcases mem_compCycleFinset_iff.mp hx with ⟨hx_comp, _⟩
  rcases mem_compCycleFinset_iff.mp hy with ⟨hy_comp, hy_per⟩
  obtain ⟨m, n, hmn⟩ : FuncGraphRel T x y :=
    Quotient.exact ((mem_compFinset_iff.mp hx_comp).trans (mem_compFinset_iff.mp hy_comp).symm)
  rcases mem_periodicFinset_iff.mp hy_per with ⟨p, hp_pos, hpy⟩
  have hn_le : n ≤ n * p := Nat.le_mul_of_pos_right n hp_pos
  refine ⟨(n * p - n) + m, ?_⟩
  calc (T^[(n * p - n) + m]) x = (T^[n * p - n]) ((T^[m]) x) :=
        Function.iterate_add_apply T (n * p - n) m x
    _ = (T^[n * p - n]) ((T^[n]) y) := by rw [hmn]
    _ = (T^[(n * p - n) + n]) y := (Function.iterate_add_apply T (n * p - n) n y).symm
    _ = (T^[n * p]) y := by rw [Nat.sub_add_cancel hn_le]
    _ = y := (hpy.const_mul n).eq

/-- The central cycle `Dynamics.compCycleFinset` of every component $C$ is a finite cycle component
(`Dynamics.IsCycleComponent`) of $T$. -/
theorem isCycleComponent_compCycleFinset (T : V → V) (C : Quotient (funcGraphSetoid T)) :
    IsCycleComponent T (compCycleFinset T C : Set V) := by
  obtain ⟨i₀, hi₀⟩ := compCycleFinset_nonempty T C
  rcases mem_compCycleFinset_iff.mp hi₀ with ⟨hi₀_comp, hi₀_per⟩
  have hi₀_per' : i₀ ∈ Function.periodicPts T := mem_periodicFinset_iff.mp hi₀_per
  let k := Function.minimalPeriod T i₀
  have hk_pos : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts hi₀_per'
  refine ⟨i₀, Finset.mem_coe.mpr hi₀, k, hk_pos, Function.iterate_minimalPeriod, ?_⟩
  ext y; simp only [Finset.mem_coe, Set.mem_image, Set.mem_univ, true_and]
  refine ⟨fun hy ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := exists_iterate_eq_of_mem_compCycleFinset hi₀ hy
    exact ⟨⟨m % k, Nat.mod_lt m hk_pos⟩, Function.iterate_mod_minimalPeriod_eq⟩
  · subst hr
    exact mem_compCycleFinset_iff.mpr ⟨(iterate_mem_compFinset_iff r.val).mpr hi₀_comp,
      mem_periodicFinset_iff.mpr ((Function.Commute.iterate_self T r.val).mapsTo_periodicPts
        hi₀_per')⟩

/-- Attached tree roots $R_C = \{u \in V_C \mid u \notin \mathrm{Per}(T) \land T(u) \in Z_C\}$. -/
noncomputable def attachedRoots (T : V → V) (C : Quotient (funcGraphSetoid T)) : Finset V :=
  @Finset.filter V (fun u ↦ u ∉ periodicFinset T ∧ T u ∈ compCycleFinset T C)
    (Classical.decPred _) (compFinset T C)

/-- Definitional unfolding of `Dynamics.attachedRoots`. -/
lemma attachedRoots_def (T : V → V) (C : Quotient (funcGraphSetoid T)) :
    attachedRoots T C = @Finset.filter V (fun u ↦ u ∉ periodicFinset T ∧ T u ∈ compCycleFinset T C)
      (Classical.decPred _) (compFinset T C) := by rfl

@[simp, grind =] lemma mem_attachedRoots_iff {T : V → V} {C : Quotient (funcGraphSetoid T)}
    {u : V} : u ∈ attachedRoots T C ↔
      u ∈ compFinset T C ∧ u ∉ periodicFinset T ∧ T u ∈ compCycleFinset T C := by
  simp [attachedRoots]

/-- Transient attached-tree vertex set
$A_T(u) = \{v \in V \mid v \notin \mathrm{Per}(T) \land \exists m \in \mathbb{N},\, T^{[m]}(v) =
u\}$. -/
noncomputable def attachedTreeFinset (T : V → V) (u : V) : Finset V :=
  @Finset.filter V (fun v ↦ v ∉ periodicFinset T ∧ ∃ m : ℕ, (T^[m]) v = u)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Dynamics.attachedTreeFinset`. -/
lemma attachedTreeFinset_def (T : V → V) (u : V) :
    attachedTreeFinset T u =
      @Finset.filter V (fun v ↦ v ∉ periodicFinset T ∧ ∃ m : ℕ, (T^[m]) v = u)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] lemma mem_attachedTreeFinset_iff {T : V → V} {u v : V} :
    v ∈ attachedTreeFinset T u ↔ v ∉ periodicFinset T ∧ ∃ m : ℕ, (T^[m]) v = u := by
  simp [attachedTreeFinset]

private lemma iterate_succ_mem_periodicPts_of_mem_attachedRoots {T : V → V}
    {C : Quotient (funcGraphSetoid T)} {u : V} (hu : u ∈ attachedRoots T C) (k : ℕ) :
    (T^[k + 1]) u ∈ Function.periodicPts T := by
  have hTu : T u ∈ Function.periodicPts T :=
    mem_periodicFinset_iff.mp (mem_compCycleFinset_iff.mp (mem_attachedRoots_iff.mp hu).2.2).2
  rw [Function.iterate_succ_apply]
  exact (Function.Commute.iterate_self T k).mapsTo_periodicPts hTu

/-- Every attached root $u \in R_C$ lies in `Dynamics.attachedTreeFinset` at $u$. -/
theorem self_mem_attachedTreeFinset {T : V → V} {C : Quotient (funcGraphSetoid T)} {u : V}
    (hu : u ∈ attachedRoots T C) : u ∈ attachedTreeFinset T u :=
  mem_attachedTreeFinset_iff.mpr ⟨(mem_attachedRoots_iff.mp hu).2.1, 0, rfl⟩

/-- For $u \in R_C$, `Dynamics.attachedTreeFinset` at $u$ lies in $V_C \setminus Z_C$. -/
theorem attachedTreeFinset_subset_sdiff [DecidableEq V] {T : V → V}
    {C : Quotient (funcGraphSetoid T)} {u : V} (hu : u ∈ attachedRoots T C) :
    attachedTreeFinset T u ⊆ compFinset T C \ compCycleFinset T C := fun _ hv ↦ by
  rcases mem_attachedRoots_iff.mp hu with ⟨hu_comp, _, _⟩
  rcases mem_attachedTreeFinset_iff.mp hv with ⟨hv_nper, m, hmv⟩
  exact Finset.mem_sdiff.mpr ⟨(iterate_mem_compFinset_iff m).mp (hmv ▸ hu_comp),
    fun hcyc ↦ hv_nper (mem_compCycleFinset_iff.mp hcyc).2⟩

/-- For $u \in R_C$, every $v \in A_T(u) \setminus \{u\}$ maps under $T$ into $A_T(u)$. -/
theorem apply_mem_attachedTreeFinset_of_ne {T : V → V} {C : Quotient (funcGraphSetoid T)} {u : V}
    (hu : u ∈ attachedRoots T C) {v : V} (hv : v ∈ attachedTreeFinset T u) (hne : v ≠ u) :
    T v ∈ attachedTreeFinset T u := by
  rcases mem_attachedRoots_iff.mp hu with ⟨_, hu_nper, _⟩
  rcases mem_attachedTreeFinset_iff.mp hv with ⟨_, _ | k, hmv⟩
  · exact absurd hmv hne
  · rw [Function.iterate_succ_apply] at hmv
    refine mem_attachedTreeFinset_iff.mpr ⟨fun hTv_per ↦ hu_nper ?_, k, hmv⟩
    have hper_u : u ∈ Function.periodicPts T :=
      hmv ▸ (Function.Commute.iterate_self T k).mapsTo_periodicPts
        (mem_periodicFinset_iff.mp hTv_per)
    exact mem_periodicFinset_iff.mpr hper_u

/-- Backward closure of `Dynamics.attachedTreeFinset`: $T(x) \in A_T(u) \implies x \in A_T(u)$. -/
theorem mem_attachedTreeFinset_of_apply_mem {T : V → V} {u x : V}
    (hx : T x ∈ attachedTreeFinset T u) : x ∈ attachedTreeFinset T u := by
  rcases mem_attachedTreeFinset_iff.mp hx with ⟨hTx_nper, m, hm⟩
  refine mem_attachedTreeFinset_iff.mpr ⟨fun hx_per ↦ hTx_nper ?_, m + 1, ?_⟩
  · exact mem_periodicFinset_iff.mpr (mapsTo_periodicPts T (mem_periodicFinset_iff.mp hx_per))
  · rwa [Function.iterate_succ_apply]

/-- Complete invariance characterization of non-root vertices in `Dynamics.attachedTreeFinset` for
$u \in R_C$: $(v \neq u \land T(v) \in A_T(u)) \iff (v \in A_T(u) \land v \neq u)$. -/
theorem ne_and_apply_mem_attachedTreeFinset_iff {T : V → V} {C : Quotient (funcGraphSetoid T)}
    {u : V} (hu : u ∈ attachedRoots T C) (v : V) :
    (v ≠ u ∧ T v ∈ attachedTreeFinset T u) ↔ (v ∈ attachedTreeFinset T u ∧ v ≠ u) :=
  ⟨fun ⟨hne, hTv⟩ ↦ ⟨mem_attachedTreeFinset_of_apply_mem hTv, hne⟩,
    fun ⟨hv, hne⟩ ↦ ⟨hne, apply_mem_attachedTreeFinset_of_ne hu hv hne⟩⟩

private lemma not_mem_attachedRoots_of_lt_iterate_eq {T : V → V}
    {C : Quotient (funcGraphSetoid T)} {u₁ u₂ v : V} (hu₁ : u₁ ∈ attachedRoots T C)
    (hu₂ : u₂ ∈ attachedRoots T C) {m₁ m₂ : ℕ} (hlt : m₁ < m₂) (hm₁ : (T^[m₁]) v = u₁)
    (hm₂ : (T^[m₂]) v = u₂) : False := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hlt).ne'
  have hu₂_eq : u₂ = (T^[k + 1]) u₁ := by
    calc u₂ = (T^[m₂]) v := hm₂.symm
      _ = (T^[(m₂ - m₁) + m₁]) v := by rw [Nat.sub_add_cancel hlt.le]
      _ = (T^[m₂ - m₁]) ((T^[m₁]) v) := Function.iterate_add_apply T (m₂ - m₁) m₁ v
      _ = (T^[k + 1]) u₁ := by rw [hm₁, hk]
  exact (mem_attachedRoots_iff.mp hu₂).2.1 (mem_periodicFinset_iff.mpr
    (hu₂_eq ▸ iterate_succ_mem_periodicPts_of_mem_attachedRoots hu₁ k))

/-- Attached transient trees `Dynamics.attachedTreeFinset` over $R_C$ are pairwise disjoint. -/
theorem pairwiseDisjoint_attachedTreeFinset (T : V → V) (C : Quotient (funcGraphSetoid T)) :
    Set.PairwiseDisjoint (↑(attachedRoots T C) : Set V) (attachedTreeFinset T) :=
  fun u₁ hu₁ u₂ hu₂ hne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
    rcases mem_attachedTreeFinset_iff.mp hv₁ with ⟨_, m₁, hm₁⟩
    rcases mem_attachedTreeFinset_iff.mp hv₂ with ⟨_, m₂, hm₂⟩
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact not_mem_attachedRoots_of_lt_iterate_eq hu₁ hu₂ hlt hm₁ hm₂
    · exact hne (hm₁.symm.trans hm₂)
    · exact not_mem_attachedRoots_of_lt_iterate_eq hu₂ hu₁ hgt hm₂ hm₁

/-- The attached transient trees `Dynamics.attachedTreeFinset` over `Dynamics.attachedRoots`
partition $V_C \setminus Z_C$. -/
theorem biUnion_attachedTreeFinset [DecidableEq V] (T : V → V)
    (C : Quotient (funcGraphSetoid T)) :
    (attachedRoots T C).biUnion (attachedTreeFinset T) =
      compFinset T C \ compCycleFinset T C := by
  refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun u hu ↦
    attachedTreeFinset_subset_sdiff hu) fun v hv ↦ ?_
  rcases Finset.mem_sdiff.mp hv with ⟨hv_comp, hv_ncyc⟩
  have hv_nper : v ∉ Function.periodicPts T := fun hper ↦
    hv_ncyc (mem_compCycleFinset_iff.mpr ⟨hv_comp, mem_periodicFinset_iff.mpr hper⟩)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (fun h0 ↦ hv_nper ((cycleEntryTime_eq_zero_iff T v).mp h0))
  let u := (T^[m]) v
  have hu_comp : u ∈ compFinset T C := (iterate_mem_compFinset_iff m).mpr hv_comp
  have hu_nper : u ∉ periodicFinset T := mem_periodicFinset_iff.not.mpr
    (iterate_notMem_periodicPts_of_lt_cycleEntryTime (by omega : m < cycleEntryTime T v))
  have hTu_eq : T u = cycleEntry T v := by
    rw [cycleEntry_def, hm, Function.iterate_succ_apply' T m v]
  have hTu_cyc : T u ∈ compCycleFinset T C := mem_compCycleFinset_iff.mpr
    ⟨apply_mem_compFinset_iff.mpr hu_comp, hTu_eq ▸ cycleEntry_mem_periodicFinset T v⟩
  exact Finset.mem_biUnion.mpr ⟨u, mem_attachedRoots_iff.mpr ⟨hu_comp, hu_nper, hTu_cyc⟩,
    mem_attachedTreeFinset_iff.mpr ⟨mem_periodicFinset_iff.not.mpr hv_nper, m, rfl⟩⟩

/-- Component cardinality formula: $|V_C| = |Z_C| + \sum_{u \in R_C} |A_T(u)|$. -/
theorem card_compFinset_eq (T : V → V) (C : Quotient (funcGraphSetoid T)) :
    (compFinset T C).card =
      (compCycleFinset T C).card + ∑ u ∈ attachedRoots T C, (attachedTreeFinset T u).card := by
  classical
  rw [← Finset.card_sdiff_add_card_eq_card (compCycleFinset_subset_compFinset T C), add_comm,
    ← biUnion_attachedTreeFinset T C,
    Finset.card_biUnion (pairwiseDisjoint_attachedTreeFinset T C)]

/-- Root-stabilized map on `Dynamics.attachedTreeFinset` for $u \in R_C$, fixing $u$ and sending
$v \mapsto T(v)$ for $v \neq u$. -/
noncomputable def attachedTreeMap (T : V → V) {C : Quotient (funcGraphSetoid T)} {u : V}
    (hu : u ∈ attachedRoots T C) (v : {v : V // v ∈ attachedTreeFinset T u}) :
    {v : V // v ∈ attachedTreeFinset T u} :=
  let _ := Classical.decEq V
  if hv : v.1 = u then ⟨u, self_mem_attachedTreeFinset hu⟩
  else ⟨T v.1, apply_mem_attachedTreeFinset_of_ne hu v.2 hv⟩

/-- Definitional unfolding of `Dynamics.attachedTreeMap`. -/
lemma attachedTreeMap_def (T : V → V) {C : Quotient (funcGraphSetoid T)} {u : V}
    (hu : u ∈ attachedRoots T C) (v : {v : V // v ∈ attachedTreeFinset T u}) :
    attachedTreeMap T hu v = (let _ := Classical.decEq V
      if hv : v.1 = u then ⟨u, self_mem_attachedTreeFinset hu⟩
      else ⟨T v.1, apply_mem_attachedTreeFinset_of_ne hu v.2 hv⟩) := by rfl

@[simp, grind =] theorem attachedTreeMap_self (T : V → V) {C : Quotient (funcGraphSetoid T)}
    {u : V} (hu : u ∈ attachedRoots T C) :
    attachedTreeMap T hu ⟨u, self_mem_attachedTreeFinset hu⟩ =
      ⟨u, self_mem_attachedTreeFinset hu⟩ := by simp [attachedTreeMap]

@[simp, grind =] theorem attachedTreeMap_of_ne (T : V → V) {C : Quotient (funcGraphSetoid T)}
    {u : V} (hu : u ∈ attachedRoots T C) {v : {v : V // v ∈ attachedTreeFinset T u}}
    (hv : v.1 ≠ u) :
    attachedTreeMap T hu v = ⟨T v.1, apply_mem_attachedTreeFinset_of_ne hu v.2 hv⟩ := by
  simp [attachedTreeMap, hv]

/-- Every vertex in `Dynamics.attachedTreeFinset` reaches $u$ under `Dynamics.attachedTreeMap`. -/
theorem exists_iterate_attachedTreeMap_eq_root (T : V → V) {C : Quotient (funcGraphSetoid T)}
    {u : V} (hu : u ∈ attachedRoots T C) (v : {v : V // v ∈ attachedTreeFinset T u}) :
    ∃ k : ℕ, ((attachedTreeMap T hu)^[k]) v = ⟨u, self_mem_attachedTreeFinset hu⟩ := by
  rcases (mem_attachedTreeFinset_iff.mp v.2).2 with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  induction m generalizing v with
  | zero => exact Subtype.ext hm
  | succ m ih =>
    have hne : v.1 ≠ u := fun heq ↦ by
      rw [heq] at hm
      exact (mem_attachedRoots_iff.mp hu).2.1 (mem_periodicFinset_iff.mpr
        (hm ▸ iterate_succ_mem_periodicPts_of_mem_attachedRoots hu m))
    rw [Function.iterate_succ_apply, attachedTreeMap_of_ne T hu hne]
    rw [Function.iterate_succ_apply] at hm
    exact ih ⟨T v.1, apply_mem_attachedTreeFinset_of_ne hu v.2 hne⟩ hm

/-- The parent graph `SimpleGraph.graphOfParentMap` of `Dynamics.attachedTreeMap` is a tree. -/
theorem isTree_graphOfParentMap_attachedTreeMap (T : V → V) {C : Quotient (funcGraphSetoid T)}
    {u : V} (hu : u ∈ attachedRoots T C) :
    (SimpleGraph.graphOfParentMap (attachedTreeMap T hu)).IsTree :=
  SimpleGraph.isTree_graphOfParentMap (attachedTreeMap_self T hu)
    (exists_iterate_attachedTreeMap_eq_root T hu)

@[simp] theorem rootedTreeEquivParentMap_symm_attachedTreeMap (T : V → V)
    {C : Quotient (funcGraphSetoid T)} {u : V} (hu : u ∈ attachedRoots T C) :
    ((SimpleGraph.rootedTreeEquivParentMap ⟨u, self_mem_attachedTreeFinset hu⟩).symm
      ⟨attachedTreeMap T hu, attachedTreeMap_self T hu,
        exists_iterate_attachedTreeMap_eq_root T hu⟩).1 =
      SimpleGraph.graphOfParentMap (attachedTreeMap T hu) := by rfl

end ComponentDecomposition

/-! ### 5. Six-Vertex Functional Graph Witness on `Fin 6` -/

section FinSixWitness

/-- Six-vertex functional graph model $T_6 : \mathrm{Fin}\,6 \to \mathrm{Fin}\,6$ defined by
$0 \mapsto 1, 1 \mapsto 2, 2 \mapsto 3, 3 \mapsto 1, 4 \mapsto 0, 5 \mapsto 3$, forming a central
$3$-cycle $\{1, 2, 3\}$ with attached chain $\{0, 4\}$ and singleton leaf $\{5\}$. -/
def finSixFuncGraphMap : Fin 6 → Fin 6
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 0 | 5 => 3

private lemma iterate_add_two_mem_cycle_finSixFuncGraphMap (m : ℕ) (v : Fin 6) :
    (finSixFuncGraphMap^[m + 2]) v ∈ ({1, 2, 3} : Finset (Fin 6)) := by
  induction m generalizing v with
  | zero => revert v; decide
  | succ m ih =>
    have hstep : ∀ y ∈ ({1, 2, 3} : Finset (Fin 6)),
        finSixFuncGraphMap y ∈ ({1, 2, 3} : Finset (Fin 6)) := by decide
    rw [Nat.succ_add, Function.iterate_succ_apply']; exact hstep _ (ih v)

private lemma mem_periodicPts_finSixFuncGraphMap_iff (v : Fin 6) :
    v ∈ Function.periodicPts finSixFuncGraphMap ↔ v ∈ ({1, 2, 3} : Finset (Fin 6)) := by
  constructor
  · rintro ⟨_ | _ | m, hk_pos, hk⟩
    · exact absurd rfl hk_pos.ne'
    · have hfix : finSixFuncGraphMap v = v := hk
      revert v hfix; decide
    · have hmem := iterate_add_two_mem_cycle_finSixFuncGraphMap m v
      rwa [show m + 2 = m.succ.succ from rfl, hk] at hmem
  · intro hv
    have hper : ∀ x ∈ ({1, 2, 3} : Finset (Fin 6)),
        (finSixFuncGraphMap^[3]) x = x := by decide
    exact ⟨3, by decide, hper v hv⟩

/-- The periodic locus of `Dynamics.finSixFuncGraphMap` is $\{1, 2, 3\}$. -/
theorem periodicFinset_finSixFuncGraphMap :
    periodicFinset finSixFuncGraphMap = {1, 2, 3} := by
  ext v; rw [mem_periodicFinset_iff, mem_periodicPts_finSixFuncGraphMap_iff]

/-- Explicit values of `Dynamics.cycleEntryTime` on `Dynamics.finSixFuncGraphMap`. -/
theorem cycleEntryTime_finSixFuncGraphMap :
    (cycleEntryTime finSixFuncGraphMap 0, cycleEntryTime finSixFuncGraphMap 1,
      cycleEntryTime finSixFuncGraphMap 2, cycleEntryTime finSixFuncGraphMap 3,
      cycleEntryTime finSixFuncGraphMap 4, cycleEntryTime finSixFuncGraphMap 5) =
      (1, 0, 0, 0, 2, 1) := by
  have hper := mem_periodicPts_finSixFuncGraphMap_iff
  have h1 := (cycleEntryTime_eq_zero_iff _ _).mpr ((hper 1).mpr (by decide))
  have h2 := (cycleEntryTime_eq_zero_iff _ _).mpr ((hper 2).mpr (by decide))
  have h3 := (cycleEntryTime_eq_zero_iff _ _).mpr ((hper 3).mpr (by decide))
  have h0 := cycleEntryTime_apply_add_one (T := finSixFuncGraphMap) (v := 0)
    (fun h ↦ absurd ((hper 0).mp h) (by decide))
  have h5 := cycleEntryTime_apply_add_one (T := finSixFuncGraphMap) (v := 5)
    (fun h ↦ absurd ((hper 5).mp h) (by decide))
  have h4 := cycleEntryTime_apply_add_one (T := finSixFuncGraphMap) (v := 4)
    (fun h ↦ absurd ((hper 4).mp h) (by decide))
  change cycleEntryTime finSixFuncGraphMap 1 + 1 = _ at h0
  change cycleEntryTime finSixFuncGraphMap 3 + 1 = _ at h5
  change cycleEntryTime finSixFuncGraphMap 0 + 1 = _ at h4
  rw [h1] at h0; rw [h3] at h5; rw [← h0] at h4
  simp only [← h0, h1, h2, h3, ← h4, ← h5]

/-- Explicit values of `Dynamics.cycleEntry` on `Dynamics.finSixFuncGraphMap`. -/
theorem cycleEntry_finSixFuncGraphMap :
    (cycleEntry finSixFuncGraphMap 0, cycleEntry finSixFuncGraphMap 1,
      cycleEntry finSixFuncGraphMap 2, cycleEntry finSixFuncGraphMap 3,
      cycleEntry finSixFuncGraphMap 4, cycleEntry finSixFuncGraphMap 5) =
      (1, 1, 2, 3, 1, 3) := by
  have hper := mem_periodicPts_finSixFuncGraphMap_iff
  have h1 := cycleEntry_of_mem_periodicPts ((hper 1).mpr (by decide))
  have h2 := cycleEntry_of_mem_periodicPts ((hper 2).mpr (by decide))
  have h3 := cycleEntry_of_mem_periodicPts ((hper 3).mpr (by decide))
  have h0 := (cycleEntry_apply_of_notMem_periodicPts (v := 0)
    (fun h ↦ absurd ((hper 0).mp h) (by decide))).symm.trans h1
  have h5 := (cycleEntry_apply_of_notMem_periodicPts (v := 5)
    (fun h ↦ absurd ((hper 5).mp h) (by decide))).symm.trans h3
  have h4 := (cycleEntry_apply_of_notMem_periodicPts (v := 4)
    (fun h ↦ absurd ((hper 4).mp h) (by decide))).symm.trans h0
  simp only [h0, h1, h2, h3, h4, h5]

/-- Explicit cycle basins `Dynamics.cycleBasinFinset` at $1, 2, 3$ for
`Dynamics.finSixFuncGraphMap`. -/
theorem cycleBasinFinset_finSixFuncGraphMap :
    cycleBasinFinset finSixFuncGraphMap 1 = {0, 1, 4} ∧
      cycleBasinFinset finSixFuncGraphMap 2 = {2} ∧
      cycleBasinFinset finSixFuncGraphMap 3 = {3, 5} := by
  have h := cycleEntry_finSixFuncGraphMap
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  let f : Fin 6 → Fin 6 := fun | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 1 | 5 => 3
  have hfun : ∀ v : Fin 6, cycleEntry finSixFuncGraphMap v = f v := fun v ↦ by
    fin_cases v <;> dsimp only [f] <;> assumption
  refine ⟨?_, ?_, ?_⟩ <;> · ext v; rw [mem_cycleBasinFinset_iff, hfun v]; revert v; decide

/-- Under `Dynamics.finSixFuncGraphMap`, the component of $0$ is `Finset.univ`. -/
theorem compFinset_finSixFuncGraphMap :
    compFinset finSixFuncGraphMap (Quotient.mk (funcGraphSetoid finSixFuncGraphMap) 0) =
      Finset.univ := by
  ext v
  simp only [mem_compFinset_iff, Quotient.eq (r := funcGraphSetoid finSixFuncGraphMap),
    Finset.mem_univ, iff_true]
  change FuncGraphRel finSixFuncGraphMap v 0
  fin_cases v
  · exact ⟨0, 0, rfl⟩
  · exact ⟨0, 1, by decide⟩
  · exact ⟨0, 2, by decide⟩
  · exact ⟨0, 3, by decide⟩
  · exact ⟨1, 0, by decide⟩
  · exact ⟨1, 3, by decide⟩

/-- The central cycle of the component of $0$ under `Dynamics.finSixFuncGraphMap` is
$\{1, 2, 3\}$. -/
theorem compCycleFinset_finSixFuncGraphMap :
    compCycleFinset finSixFuncGraphMap (Quotient.mk (funcGraphSetoid finSixFuncGraphMap) 0) =
      {1, 2, 3} := by
  rw [compCycleFinset_eq_inter, compFinset_finSixFuncGraphMap, periodicFinset_finSixFuncGraphMap,
    Finset.univ_inter]

/-- The attached tree roots of `Dynamics.finSixFuncGraphMap` in the component of $0$ are
$\{0, 5\}$. -/
theorem attachedRoots_finSixFuncGraphMap :
    attachedRoots finSixFuncGraphMap (Quotient.mk (funcGraphSetoid finSixFuncGraphMap) 0) =
      {0, 5} := by
  ext u
  rw [mem_attachedRoots_iff, compFinset_finSixFuncGraphMap, periodicFinset_finSixFuncGraphMap,
    compCycleFinset_finSixFuncGraphMap]
  revert u; decide

private lemma attachedTreeFinset_finSixFuncGraphMap_pair :
    attachedTreeFinset finSixFuncGraphMap 0 = {0, 4} ∧
      attachedTreeFinset finSixFuncGraphMap 5 = {5} := by
  let C₀ := Quotient.mk (funcGraphSetoid finSixFuncGraphMap) 0
  have hsub04 : ({0, 4} : Finset (Fin 6)) ⊆ attachedTreeFinset finSixFuncGraphMap 0 := by
    intro x hx
    rw [mem_attachedTreeFinset_iff, periodicFinset_finSixFuncGraphMap]
    rcases Finset.mem_insert.mp hx with rfl | hx4
    · exact ⟨by decide, 0, rfl⟩
    · rw [Finset.mem_singleton.mp hx4]; exact ⟨by decide, 1, by decide⟩
  have h5_mem : (5 : Fin 6) ∈ attachedTreeFinset finSixFuncGraphMap 5 :=
    mem_attachedTreeFinset_iff.mpr
      ⟨by rw [periodicFinset_finSixFuncGraphMap]; decide, 0, rfl⟩
  have hdisj : Disjoint (attachedTreeFinset finSixFuncGraphMap 0)
      (attachedTreeFinset finSixFuncGraphMap 5) :=
    pairwiseDisjoint_attachedTreeFinset finSixFuncGraphMap C₀
      (by rw [attachedRoots_finSixFuncGraphMap]; decide)
      (by rw [attachedRoots_finSixFuncGraphMap]; decide) (by decide)
  have hun : attachedTreeFinset finSixFuncGraphMap 0 ∪ attachedTreeFinset finSixFuncGraphMap 5 =
      {0, 4, 5} := by
    have hb := biUnion_attachedTreeFinset finSixFuncGraphMap C₀
    rw [attachedRoots_finSixFuncGraphMap, Finset.biUnion_insert, Finset.singleton_biUnion,
      compFinset_finSixFuncGraphMap, compCycleFinset_finSixFuncGraphMap] at hb
    exact hb.trans (by decide)
  refine ⟨Finset.Subset.antisymm (fun x hx ↦ ?_) hsub04,
    Finset.Subset.antisymm (fun x hx ↦ ?_) (Finset.singleton_subset_iff.mpr h5_mem)⟩
  · have hmem : x ∈ ({0, 4, 5} : Finset (Fin 6)) := hun ▸ Finset.mem_union_left _ hx
    have hne5 : x ≠ 5 := fun h5 ↦ Finset.disjoint_left.mp hdisj hx (h5 ▸ h5_mem)
    clear hx; revert x hmem hne5; decide
  · have hmem : x ∈ ({0, 4, 5} : Finset (Fin 6)) := hun ▸ Finset.mem_union_right _ hx
    have hnot04 : x ∉ ({0, 4} : Finset (Fin 6)) := fun h04 ↦
      Finset.disjoint_right.mp hdisj hx (hsub04 h04)
    clear hx; revert x hmem hnot04; decide

/-- For `Dynamics.finSixFuncGraphMap`, the attached transient tree rooted at $0$ is $\{0, 4\}$. -/
theorem attachedTreeFinset_finSixFuncGraphMap_zero :
    attachedTreeFinset finSixFuncGraphMap 0 = {0, 4} :=
  attachedTreeFinset_finSixFuncGraphMap_pair.1

/-- For `Dynamics.finSixFuncGraphMap`, the attached transient tree rooted at $5$ is $\{5\}$. -/
theorem attachedTreeFinset_finSixFuncGraphMap_five :
    attachedTreeFinset finSixFuncGraphMap 5 = {5} :=
  attachedTreeFinset_finSixFuncGraphMap_pair.2

/-- Explicit verification of `Dynamics.card_compFinset_eq` on `Dynamics.finSixFuncGraphMap`:
$6 = 3 + (2 + 1)$. -/
theorem card_compFinset_finSixFuncGraphMap :
    let C₀ := Quotient.mk (funcGraphSetoid finSixFuncGraphMap) 0
    (compFinset finSixFuncGraphMap C₀).card = 6 ∧
      (compCycleFinset finSixFuncGraphMap C₀).card = 3 ∧
      (∑ u ∈ attachedRoots finSixFuncGraphMap C₀,
        (attachedTreeFinset finSixFuncGraphMap u).card) = 3 ∧
      (compFinset finSixFuncGraphMap C₀).card =
        (compCycleFinset finSixFuncGraphMap C₀).card +
          ∑ u ∈ attachedRoots finSixFuncGraphMap C₀,
            (attachedTreeFinset finSixFuncGraphMap u).card := by
  intro C₀
  refine ⟨?_, ?_, ?_, card_compFinset_eq finSixFuncGraphMap C₀⟩
  · rw [compFinset_finSixFuncGraphMap]; decide
  · rw [compCycleFinset_finSixFuncGraphMap]; decide
  · rw [attachedRoots_finSixFuncGraphMap, Finset.sum_pair (by decide),
      attachedTreeFinset_finSixFuncGraphMap_zero, attachedTreeFinset_finSixFuncGraphMap_five]
    decide

end FinSixWitness

end Dynamics
