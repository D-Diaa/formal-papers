/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.NetworkCutInterop.BoundedFlowBridge
public import TauCeti.Combinatorics.Network.MinimumCut.CutTree
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Network.CutSubmodular

/-!
# Symmetric Cut Submodularity, Uncrossing, and Gomory–Hu Cut-Tree Duality

This module bridges `DirectedMultigraph.cutWeightSum` and capacitated network flows (from
`PaperLib.Combinatorics.Digraph.NetworkCutInterop.BoundedFlowBridge`) with the
terminal minimum-cut and Gomory–Hu cut-tree theory of `TauCeti.Combinatorics.Network.MinimumCut`
(`TauCeti.TerminalCut.IsAdmissible`, `TauCeti.TerminalCut.IsMinimum`,
`TauCeti.TerminalCut.minimumValue`, `TauCeti.TerminalCut.pairMinimumValue`,
`TauCeti.TerminalCut.IsFlowEquivalentTree`, and `TauCeti.TerminalCut.IsCutTree`), verified under
standard Lean axioms.

## Main definitions

- `PaperLib.Combinatorics.NetworkCutInterop.symmCutCapacity`: the symmetric cut capacity
  `D.cutWeightSum w S Sᶜ + D.cutWeightSum w Sᶜ S` of a weighted directed multigraph `D`.

## Main results

- `PaperLib.Combinatorics.NetworkCutInterop.cutWeightSum_union_add_inter_eq`,
  `PaperLib.Combinatorics.NetworkCutInterop.submodular_cutWeightSum_crossing`,
  `PaperLib.Combinatorics.NetworkCutInterop.isSubmodular_cutWeightSum`,
  `PaperLib.Combinatorics.NetworkCutInterop.isSymmSubmodular_symmCutCapacity`,
  `PaperLib.Combinatorics.NetworkCutInterop.posimodular_symmCutCapacity`: exact crossing-arc
  identity, directed and symmetric cut-capacity submodularity, and posimodularity.
- `PaperLib.Combinatorics.NetworkCutInterop.uncross_minimum_cutWeightSum`,
  `PaperLib.Combinatorics.NetworkCutInterop.uncross_minimum_symmCutCapacity`,
  `PaperLib.Combinatorics.NetworkCutInterop.exists_isMinimum_subset_symmCutCapacity`,
  `PaperLib.Combinatorics.NetworkCutInterop.exists_smallest_largest_minimum_cutWeightSum`:
  uncrossing and extremal-cut lattice structure for minimum terminal cuts.
- `PaperLib.Combinatorics.NetworkCutInterop.ultrametric_pairMinimumValue_cutWeightSum`,
  `PaperLib.Combinatorics.NetworkCutInterop.ultrametric_maxFlow_triangle`,
  `PaperLib.Combinatorics.NetworkCutInterop.ultrametric_pairMinimumValue_list`: ultrametric
  triangle and chain inequalities for all-pairs minimum-cut and maximum-flow values.
- `PaperLib.Combinatorics.NetworkCutInterop.cutTree_pairwiseMinCut_bottleneck`,
  `PaperLib.Combinatorics.NetworkCutInterop.exists_gomoryHuCutTree_symmCutCapacity`,
  `PaperLib.Combinatorics.NetworkCutInterop.exists_gomoryHuCutTree_directedSymm`,
  `PaperLib.Combinatorics.NetworkCutInterop.cutTree_threshold_connectivity_iff`,
  `PaperLib.Combinatorics.NetworkCutInterop.cutTree_global_minCut`: Gomory–Hu cut-tree existence,
  path-bottleneck characterization, the `|V| - 1` bound on distinct pairwise minimum-cut values,
  and global minimum cut extraction.

## References

- R. E. Gomory and T. C. Hu, *Multi-Terminal Network Flows*, J. Soc. Indust. Appl. Math. **9**
  (1961), 551–570, `doi:10.1137/0109047`.
- S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Annals of Discrete Mathematics
  **58**, Elsevier, 2005, `doi:10.1016/s0167-5060(05)x8001-3`.
- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, 5th ed., Springer,
  2012, `doi:10.1007/978-3-642-24488-9`.
-/

public section

open Finset SimpleGraph Combinatorics.NetworkCutInterop

namespace PaperLib.Combinatorics.NetworkCutInterop

/-! ### Symmetric Cut Capacities and Submodularity -/

section Submodularity

variable {V E K : Type*}

/-- The symmetric cut capacity of a vertex subset `S` in a weighted directed multigraph `D`:
the total weight of all arcs crossing between `S` and `Sᶜ` in either direction. -/
def symmCutCapacity [Fintype V] [Fintype E] [DecidableEq V] [AddCommMonoid K]
    (D : DirectedMultigraph V E) (w : E → K) (S : Finset V) : K :=
  D.cutWeightSum w S Sᶜ + D.cutWeightSum w Sᶜ S

/-- Defining formula for `symmCutCapacity` as the sum of forward and backward cut weight sums. -/
theorem symmCutCapacity_def [Fintype V] [Fintype E] [DecidableEq V] [AddCommMonoid K]
    (D : DirectedMultigraph V E) (w : E → K) (S : Finset V) :
    symmCutCapacity D w S = D.cutWeightSum w S Sᶜ + D.cutWeightSum w Sᶜ S := by
  rfl

/-- Symmetric cut capacity is invariant under taking complements. -/
@[simp]
theorem symmCutCapacity_compl [Fintype V] [Fintype E] [DecidableEq V] [AddCommMonoid K]
    (D : DirectedMultigraph V E) (w : E → K) (S : Finset V) :
    symmCutCapacity D w Sᶜ = symmCutCapacity D w S := by
  simp only [symmCutCapacity_def, compl_compl, add_comm]

/-- The empty cut has zero symmetric cut capacity. -/
@[simp]
theorem symmCutCapacity_empty [Fintype V] [Fintype E] [DecidableEq V] [AddCommMonoid K]
    (D : DirectedMultigraph V E) (w : E → K) :
    symmCutCapacity D w ∅ = 0 := by
  simp [symmCutCapacity_def]

/-- The full vertex set has zero symmetric cut capacity. -/
@[simp]
theorem symmCutCapacity_univ [Fintype V] [Fintype E] [DecidableEq V] [AddCommMonoid K]
    (D : DirectedMultigraph V E) (w : E → K) :
    symmCutCapacity D w Finset.univ = 0 := by
  simp [symmCutCapacity_def]

/-- Zero arc weights yield zero symmetric cut capacity. -/
@[simp]
theorem symmCutCapacity_zero [Fintype V] [Fintype E] [DecidableEq V] [AddCommMonoid K]
    (D : DirectedMultigraph V E) (S : Finset V) :
    symmCutCapacity D (0 : E → K) S = 0 := by
  simp [symmCutCapacity_def]

/-- Symmetric cut capacity is additive in the arc weight function. -/
theorem symmCutCapacity_add [Fintype V] [Fintype E] [DecidableEq V] [AddCommMonoid K]
    (D : DirectedMultigraph V E) (w₁ w₂ : E → K) (S : Finset V) :
    symmCutCapacity D (w₁ + w₂) S = symmCutCapacity D w₁ S + symmCutCapacity D w₂ S := by
  simp only [symmCutCapacity_def, cutWeightSum_add]
  ac_rfl

/-- Symmetric cut capacity is monotone in the arc weight function. -/
@[gcongr]
theorem symmCutCapacity_mono [Fintype V] [Fintype E] [DecidableEq V] [AddCommMonoid K]
    [Preorder K] [IsOrderedAddMonoid K] (D : DirectedMultigraph V E) {w₁ w₂ : E → K}
    (hle : ∀ e, w₁ e ≤ w₂ e) (S : Finset V) :
    symmCutCapacity D w₁ S ≤ symmCutCapacity D w₂ S :=
  add_le_add (cutWeightSum_mono D hle S Sᶜ) (cutWeightSum_mono D hle Sᶜ S)

/-- **Exact crossing-arc identity.** For any directed multigraph and any group-valued arc weights,
the submodular deficit of `S ↦ D.cutWeightSum w S Sᶜ` on `(S, T)` equals the total weight of arcs
crossing directly between `S \ T` and `T \ S`. -/
theorem cutWeightSum_union_add_inter_eq [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] (D : DirectedMultigraph V E) (w : E → K) (S T : Finset V) :
    D.cutWeightSum w (S ∪ T) (S ∪ T)ᶜ + D.cutWeightSum w (S ∩ T) (S ∩ T)ᶜ +
        (D.cutWeightSum w (S \ T) (T \ S) + D.cutWeightSum w (T \ S) (S \ T)) =
      D.cutWeightSum w S Sᶜ + D.cutWeightSum w T Tᶜ := by
  simp only [DirectedMultigraph.cutWeightSum_def, DirectedMultigraph.cutArcs_def,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hsS : D.src e ∈ S <;> by_cases hsT : D.src e ∈ T <;>
    by_cases htS : D.tgt e ∈ S <;> by_cases htT : D.tgt e ∈ T <;>
    simp [hsS, hsT, htS, htT]

/-- **Submodularity of directed multigraph cut capacities.** For nonnegative arc weights
`w : E → K` on a finite directed multigraph `D`, the cut-capacity function
`S ↦ D.cutWeightSum w S Sᶜ` satisfies the crossing submodular inequality. -/
theorem submodular_cutWeightSum_crossing [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]
    (D : DirectedMultigraph V E) {w : E → K} (hw : ∀ e, 0 ≤ w e) (S T : Finset V) :
    D.cutWeightSum w (S ∪ T) (S ∪ T)ᶜ + D.cutWeightSum w (S ∩ T) (S ∩ T)ᶜ ≤
      D.cutWeightSum w S Sᶜ + D.cutWeightSum w T Tᶜ := by
  have hw' : (0 : TauCeti.Assignment D.Arrow K) ≤ D.toAssignment w := fun _ _ a ↦ hw a.1
  have hsub := TauCeti.isSubmodular_outgoingArrowSum (Q := D.Arrow) (D.toAssignment w) hw'
  simpa only [D.arrowSum_toAssignment_eq_cutWeightSum] using hsub.apply S T

/-- The directed cut-capacity function `S ↦ D.cutWeightSum w S Sᶜ` is `TauCeti.IsSubmodular` for
every nonnegative arc weight function `w`. -/
theorem isSubmodular_cutWeightSum [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]
    (D : DirectedMultigraph V E) {w : E → K} (hw : ∀ e, 0 ≤ w e) :
    TauCeti.IsSubmodular (fun S : Finset V ↦ D.cutWeightSum w S Sᶜ) :=
  (TauCeti.isSubmodular_def _).mpr fun S T ↦ submodular_cutWeightSum_crossing D hw S T

/-- The backward cut-capacity function `S ↦ D.cutWeightSum w Sᶜ S` is `TauCeti.IsSubmodular` for
every nonnegative arc weight function `w`. -/
theorem isSubmodular_cutWeightSum_rev [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]
    (D : DirectedMultigraph V E) {w : E → K} (hw : ∀ e, 0 ≤ w e) :
    TauCeti.IsSubmodular (fun S : Finset V ↦ D.cutWeightSum w Sᶜ S) := by
  rw [TauCeti.isSubmodular_def]
  intro S T
  have h := submodular_cutWeightSum_crossing D hw Sᶜ Tᶜ
  simpa only [← compl_inter, ← compl_union, compl_compl, add_comm] using h

/-- The symmetric cut capacity `symmCutCapacity D w` is `TauCeti.IsSymmSubmodular` for every
nonnegative arc weight function `w`. -/
theorem isSymmSubmodular_symmCutCapacity [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]
    (D : DirectedMultigraph V E) {w : E → K} (hw : ∀ e, 0 ≤ w e) :
    TauCeti.IsSymmSubmodular (symmCutCapacity D w) where
  symm := symmCutCapacity_compl D w
  submodular := (isSubmodular_cutWeightSum D hw).add (isSubmodular_cutWeightSum_rev D hw)

/-- If directed cut capacities are already symmetric (`D.cutWeightSum w Sᶜ S = D.cutWeightSum w S
Sᶜ` for all `S`), then `S ↦ D.cutWeightSum w S Sᶜ` is `TauCeti.IsSymmSubmodular`. -/
theorem isSymmSubmodular_cutWeightSum_of_symm [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]
    (D : DirectedMultigraph V E) {w : E → K} (hw : ∀ e, 0 ≤ w e)
    (hsymm : ∀ S : Finset V, D.cutWeightSum w Sᶜ S = D.cutWeightSum w S Sᶜ) :
    TauCeti.IsSymmSubmodular (fun S : Finset V ↦ D.cutWeightSum w S Sᶜ) where
  symm S := by simpa only [compl_compl] using hsymm S
  submodular := isSubmodular_cutWeightSum D hw

/-- **Posimodularity of symmetric cut capacity.** For nonnegative arc weights,
`symmCutCapacity D w (S \ T) + symmCutCapacity D w (T \ S) ≤ symmCutCapacity D w S +
symmCutCapacity D w T`. -/
theorem posimodular_symmCutCapacity [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]
    (D : DirectedMultigraph V E) {w : E → K} (hw : ∀ e, 0 ≤ w e) (S T : Finset V) :
    symmCutCapacity D w (S \ T) + symmCutCapacity D w (T \ S) ≤
      symmCutCapacity D w S + symmCutCapacity D w T :=
  (isSymmSubmodular_symmCutCapacity D hw).sdiff_add_sdiff_le S T

end Submodularity

/-! ### Uncrossing and Extremal Lattice of Minimum Terminal Cuts -/

section Uncrossing

variable {V E K : Type*}

/-- **Uncrossing of minimum directed cuts.** If `S` minimizes `D.cutWeightSum w · ·ᶜ` among
`A`–`B` cuts and `T` minimizes it among `C`–`D'` cuts, and `S ∪ T` is `C`–`D'`-admissible while
`S ∩ T` is `A`–`B`-admissible, then `S ∪ T` and `S ∩ T` remain minimum cuts. -/
theorem uncross_minimum_cutWeightSum [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommMonoid K] [Preorder K] [IsOrderedCancelAddMonoid K]
    (D : DirectedMultigraph V E) {w : E → K} (hw : ∀ e, 0 ≤ w e)
    {A B C D' S T : Finset V}
    (hS : TauCeti.TerminalCut.IsMinimum (fun U ↦ D.cutWeightSum w U Uᶜ) A B S)
    (hT : TauCeti.TerminalCut.IsMinimum (fun U ↦ D.cutWeightSum w U Uᶜ) C D' T)
    (hunion : TauCeti.TerminalCut.IsAdmissible C D' (S ∪ T))
    (hinter : TauCeti.TerminalCut.IsAdmissible A B (S ∩ T)) :
    TauCeti.TerminalCut.IsMinimum (fun U ↦ D.cutWeightSum w U Uᶜ) C D' (S ∪ T) ∧
      TauCeti.TerminalCut.IsMinimum (fun U ↦ D.cutWeightSum w U Uᶜ) A B (S ∩ T) :=
  hS.uncross_union_inter (isSubmodular_cutWeightSum D hw) hT hunion hinter

/-- **Set-difference uncrossing of symmetric minimum cuts.** Two minimum terminal cuts for
`symmCutCapacity D w` uncross by `S \ T` and `T \ S` whenever those differences remain admissible.
-/
theorem uncross_minimum_symmCutCapacity [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommMonoid K] [Preorder K] [IsOrderedCancelAddMonoid K]
    (D : DirectedMultigraph V E) {w : E → K} (hw : ∀ e, 0 ≤ w e)
    {A B C D' S T : Finset V}
    (hS : TauCeti.TerminalCut.IsMinimum (symmCutCapacity D w) A B S)
    (hT : TauCeti.TerminalCut.IsMinimum (symmCutCapacity D w) C D' T)
    (hST : TauCeti.TerminalCut.IsAdmissible A B (S \ T))
    (hTS : TauCeti.TerminalCut.IsAdmissible C D' (T \ S)) :
    TauCeti.TerminalCut.IsMinimum (symmCutCapacity D w) A B (S \ T) ∧
      TauCeti.TerminalCut.IsMinimum (symmCutCapacity D w) C D' (T \ S) :=
  hS.uncross_sdiff (isSymmSubmodular_symmCutCapacity D hw) hT hST hTS

/-- **Same-side non-crossing lemma for symmetric multigraph cuts.** If distinct vertices `u ≠ v`
lie on the same side `S` of a minimum `s`–`t` cut for `symmCutCapacity D w`, then some minimum cut
separating `u` and `v` has a side contained in `S`. -/
theorem exists_isMinimum_subset_symmCutCapacity [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommMonoid K] [LinearOrder K] [IsOrderedCancelAddMonoid K]
    (D : DirectedMultigraph V E) {w : E → K} (hw : ∀ e, 0 ≤ w e)
    {s t u v : V} {S : Finset V}
    (hS : TauCeti.TerminalCut.IsMinimum (symmCutCapacity D w) {s} {t} S)
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    ∃ T ⊆ S,
      TauCeti.TerminalCut.IsMinimum (symmCutCapacity D w) {u} {v} T ∨
        TauCeti.TerminalCut.IsMinimum (symmCutCapacity D w) {v} {u} T :=
  hS.exists_isMinimum_subset (isSymmSubmodular_symmCutCapacity D hw) hu hv huv

/-- Every pair of disjoint terminal sets in a finite nonnegative-weighted directed multigraph
admits a unique inclusion-smallest and inclusion-largest minimum directed cut. -/
theorem exists_smallest_largest_minimum_cutWeightSum [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommMonoid K] [LinearOrder K] [IsOrderedCancelAddMonoid K]
    (D : DirectedMultigraph V E) {w : E → K} (hw : ∀ e, 0 ≤ w e)
    {A B : Finset V} (hAB : Disjoint A B) :
    (∃ Smin, IsLeast {T | TauCeti.TerminalCut.IsMinimum (fun U ↦ D.cutWeightSum w U Uᶜ) A B T}
      Smin) ∧
    (∃ Smax, IsGreatest {T | TauCeti.TerminalCut.IsMinimum (fun U ↦ D.cutWeightSum w U Uᶜ) A B T}
      Smax) :=
  ⟨TauCeti.TerminalCut.exists_isLeast (isSubmodular_cutWeightSum D hw) hAB,
    TauCeti.TerminalCut.exists_isGreatest (isSubmodular_cutWeightSum D hw) hAB⟩

end Uncrossing

/-! ### Ultrametric Triangle Inequality for All-Pairs Minimum Cuts and Maximum Flows -/

section Ultrametric

variable {V E K : Type*}

/-- **Ultrametric triangle inequality for multigraph minimum cuts.** For distinct terminals `s ≠ t`
and any intermediate vertex `v`, the minimum cut value from `s` to `t` is at least the minimum of
the `s`–`v` and `v`–`t` minimum cut values. -/
theorem ultrametric_pairMinimumValue_cutWeightSum [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommMonoid K] [LinearOrder K]
    (D : DirectedMultigraph V E) (cap : E → K) {s t : V} (hst : s ≠ t) (v : V) :
    min (TauCeti.TerminalCut.pairMinimumValue (fun S ↦ D.cutWeightSum cap S Sᶜ) s v)
        (TauCeti.TerminalCut.pairMinimumValue (fun S ↦ D.cutWeightSum cap S Sᶜ) v t) ≤
      TauCeti.TerminalCut.pairMinimumValue (fun S ↦ D.cutWeightSum cap S Sᶜ) s t :=
  TauCeti.TerminalCut.min_pairMinimumValue_le (fun S ↦ D.cutWeightSum cap S Sᶜ) hst v

private lemma flow_val_eq_pairMinimumValue [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {D : DirectedMultigraph V E} {cap : E → K} {s t : V}
    {f : TauCeti.Flow (D.toAssignment cap) s t} (hf : f.IsMaximum) :
    f.val = TauCeti.TerminalCut.pairMinimumValue (fun S ↦ D.cutWeightSum cap S Sᶜ) s t := by
  by_cases hst : s = t
  · rw [f.toBoundedFlow.val_eq_zero_of_eq hst, hst, TauCeti.TerminalCut.pairMinimumValue_self]
  · rw [TauCeti.TerminalCut.pairMinimumValue_of_ne _ hst]
    exact (flow_isMaximum_iff_val_eq_minimumValue hst f).mp hf

/-- **Ultrametric triangle inequality for all-pairs maximum flows.** On a finite directed multigraph
with nonnegative capacities `cap`, for any distinct vertices `s ≠ t`, intermediate vertex `v`, and
maximum ordinary flows `f_sv`, `f_vt`, `f_st`, we have `min f_sv.val f_vt.val ≤ f_st.val`. -/
theorem ultrametric_maxFlow_triangle [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {D : DirectedMultigraph V E} {cap : E → K} {s v t : V} (hst : s ≠ t)
    {f_sv : TauCeti.Flow (D.toAssignment cap) s v} (h_sv : f_sv.IsMaximum)
    {f_vt : TauCeti.Flow (D.toAssignment cap) v t} (h_vt : f_vt.IsMaximum)
    {f_st : TauCeti.Flow (D.toAssignment cap) s t} (h_st : f_st.IsMaximum) :
    min f_sv.val f_vt.val ≤ f_st.val := by
  rw [flow_val_eq_pairMinimumValue h_sv, flow_val_eq_pairMinimumValue h_vt,
    flow_val_eq_pairMinimumValue h_st]
  exact ultrametric_pairMinimumValue_cutWeightSum D cap hst v

/-- **Chain ultrametric inequality.** Along any finite sequence of intermediate vertices
`s :: l ++ [t]` between distinct endpoints `s ≠ t`, if every consecutive pair has minimum-cut value
at least `k`, then `pairMinimumValue f s t ≥ k`. -/
theorem ultrametric_pairMinimumValue_list [Finite V] [Zero K] [LinearOrder K]
    (f : Finset V → K) (k : K) :
    ∀ {s t : V} (l : List V), s ≠ t →
      (List.IsChain (fun a b ↦ k ≤ TauCeti.TerminalCut.pairMinimumValue f a b) (s :: (l ++ [t]))) →
      k ≤ TauCeti.TerminalCut.pairMinimumValue f s t := by
  intro s t l
  induction l generalizing s with
  | nil =>
    intro _ hchain
    simpa only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true] using
      hchain
  | cons v rest ih =>
    intro hst hchain
    rw [List.cons_append, List.isChain_cons_cons] at hchain
    obtain ⟨hsv, hrest⟩ := hchain
    by_cases hvt : v = t
    · subst hvt
      exact hsv
    · have hvtk : k ≤ TauCeti.TerminalCut.pairMinimumValue f v t := ih hvt hrest
      exact (le_min hsv hvtk).trans (TauCeti.TerminalCut.min_pairMinimumValue_le f hst v)

/-- Symmetry of pairwise minimum-cut values for `symmCutCapacity D w`. -/
theorem pairMinimumValue_symmCutCapacity_comm [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommMonoid K] [LinearOrder K]
    (D : DirectedMultigraph V E) (w : E → K) (s t : V) :
    TauCeti.TerminalCut.pairMinimumValue (symmCutCapacity D w) s t =
      TauCeti.TerminalCut.pairMinimumValue (symmCutCapacity D w) t s :=
  TauCeti.TerminalCut.pairMinimumValue_comm (symmCutCapacity_compl D w) s t

end Ultrametric

/-! ### Gomory–Hu Cut Trees, Bottleneck Characterization, and Cardinality Bound -/

section CutTreeDuality

variable {V E K : Type*}

/-- **Path-bottleneck characterization of Gomory–Hu cut trees.** For any cut tree `(T, w)` of `f`,
distinct vertices `s ≠ t`, and the tree path `p : T.Walk s t`:
1. `TauCeti.TerminalCut.pairMinimumValue f s t` is the least edge weight occurring along `p`;
2. there exists an oriented edge `(u, v)` on `p` with `s ∈ T.edgeSide u v` such that deleting
   `s(u, v)` yields a minimum `s`–`t` cut attaining `f (T.edgeSide u v) = pairMinimumValue f s t`.
-/
theorem cutTree_pairwiseMinCut_bottleneck [Fintype V] [Zero K] [LinearOrder K]
    {f : Finset V → K} {T : SimpleGraph V} {w : Sym2 V → K}
    (hT : TauCeti.TerminalCut.IsCutTree f T w)
    {s t : V} (hst : s ≠ t) {p : T.Walk s t} (hp : p.IsPath) :
    IsLeast (w '' {e : Sym2 V | e ∈ p.edges}) (TauCeti.TerminalCut.pairMinimumValue f s t) ∧
      ∃ u v : V, s(u, v) ∈ p.edges ∧ s ∈ T.edgeSide u v ∧
        TauCeti.TerminalCut.IsMinimum f {s} {t} (T.edgeSide u v) ∧
        f (T.edgeSide u v) = TauCeti.TerminalCut.pairMinimumValue f s t := by
  obtain ⟨e, he, hwe⟩ := hT.exists_weight_eq hst hp
  have hleast : IsLeast (w '' {e' : Sym2 V | e' ∈ p.edges})
      (TauCeti.TerminalCut.pairMinimumValue f s t) := by
    refine ⟨⟨e, he, hwe⟩, ?_⟩
    rintro _ ⟨e', he', rfl⟩
    exact hT.le_weight hp he'
  refine ⟨hleast, ?_⟩
  induction e using Sym2.ind with | _ a b =>
  have hmin_ab : ∀ e' ∈ p.edges, w s(a, b) ≤ w e' := fun e' he' ↦ hwe ▸ hT.le_weight hp he'
  rcases (hT.isTree.connected.preconnected a s).mem_edgeSide_or_mem_edgeSide (v := b) with hs | hs
  · have hcut := hT.isMinimum_edgeSide_of_mem_edges hp he hmin_ab hs
    exact ⟨a, b, he, hs, hcut, hcut.pairMinimumValue_eq.symm⟩
  · have he' : s(b, a) ∈ p.edges := by rwa [Sym2.eq_swap]
    have hmin_ba : ∀ e' ∈ p.edges, w s(b, a) ≤ w e' := fun e' he' ↦ by
      rw [Sym2.eq_swap]
      exact hmin_ab e' he'
    have hcut := hT.isMinimum_edgeSide_of_mem_edges hp he' hmin_ba hs
    exact ⟨b, a, he', hs, hcut, hcut.pairMinimumValue_eq.symm⟩

/-- **Gomory–Hu cut-tree existence for symmetric multigraph cuts.** Every finite directed
multigraph on a nonempty vertex set with nonnegative arc weights `w : E → K` admits a Gomory–Hu
cut tree `(T, wt)` for `symmCutCapacity D w`, and consequently at most `Fintype.card V - 1`
distinct pairwise symmetric minimum-cut values. -/
theorem exists_gomoryHuCutTree_symmCutCapacity [Fintype V] [Nonempty V] [Fintype E]
    [DecidableEq V] [AddCommMonoid K] [LinearOrder K] [IsOrderedCancelAddMonoid K]
    (D : DirectedMultigraph V E) {w : E → K} (hw : ∀ e, 0 ≤ w e) :
    ∃ (T : SimpleGraph V) (wt : Sym2 V → K),
      TauCeti.TerminalCut.IsCutTree (symmCutCapacity D w) T wt ∧
      #((Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2).image
          fun p ↦ TauCeti.TerminalCut.pairMinimumValue (symmCutCapacity D w) p.1 p.2) ≤
        Fintype.card V - 1 := by
  obtain ⟨T, wt, hT⟩ :=
    TauCeti.TerminalCut.exists_isCutTree (isSymmSubmodular_symmCutCapacity D hw)
  exact ⟨T, wt, hT, hT.toIsFlowEquivalentTree.card_image_pairMinimumValue_le⟩

/-- **Gomory–Hu cut-tree duality for symmetric directed flow networks.** If a finite directed
multigraph on a nonempty vertex set has nonnegative capacities `cap : E → K` whose directed cut
function is symmetric (`D.cutWeightSum cap Sᶜ S = D.cutWeightSum cap S Sᶜ`), then there exists a
cut tree `(T, wt)` such that for every distinct `s ≠ t`, the unique tree path `p : T.Walk s t`,
and every maximum ordinary `s`–`t` flow `f`, `f.val` equals the path bottleneck weight along `p`. -/
theorem exists_gomoryHuCutTree_directedSymm [Fintype V] [Nonempty V] [Fintype E]
    [DecidableEq V] [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (D : DirectedMultigraph V E) {cap : E → K} (hcap : ∀ e, 0 ≤ cap e)
    (hsymm : ∀ S : Finset V, D.cutWeightSum cap Sᶜ S = D.cutWeightSum cap S Sᶜ) :
    ∃ (T : SimpleGraph V) (wt : Sym2 V → K),
      TauCeti.TerminalCut.IsCutTree (fun S ↦ D.cutWeightSum cap S Sᶜ) T wt ∧
      ∀ ⦃s t : V⦄ (_ : s ≠ t) ⦃p : T.Walk s t⦄ (_ : p.IsPath)
        (f : TauCeti.Flow (D.toAssignment cap) s t),
        f.IsMaximum → IsLeast (wt '' {e : Sym2 V | e ∈ p.edges}) f.val := by
  obtain ⟨T, wt, hT⟩ :=
    TauCeti.TerminalCut.exists_isCutTree (isSymmSubmodular_cutWeightSum_of_symm D hcap hsymm)
  refine ⟨T, wt, hT, fun s t hst p hp f hfmax ↦ ?_⟩
  rw [flow_val_eq_pairMinimumValue hfmax]
  exact (cutTree_pairwiseMinCut_bottleneck hT hst hp).1

/-- Threshold connectivity characterization for a symmetric multigraph cut tree: deleting all tree
edges of weight `< k` leaves `s` and `t` in the same component iff `s = t` or their symmetric
minimum cut value is at least `k`. -/
theorem cutTree_threshold_connectivity_iff [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommMonoid K] [LinearOrder K] {D : DirectedMultigraph V E} {w : E → K}
    {T : SimpleGraph V} {wt : Sym2 V → K}
    (hT : TauCeti.TerminalCut.IsCutTree (symmCutCapacity D w) T wt) (k : K) {s t : V} :
    (T.deleteEdges {e | wt e < k}).Reachable s t ↔
      s = t ∨ k ≤ TauCeti.TerminalCut.pairMinimumValue (symmCutCapacity D w) s t :=
  hT.toIsFlowEquivalentTree.reachable_deleteEdges_iff k

/-- **Global minimum cut from a cut tree.** On a nontrivial vertex set, every cut tree for
`symmCutCapacity D w` has a tree edge whose `edgeSide` achieves the global minimum symmetric cut
capacity among all nonempty proper vertex subsets. -/
theorem cutTree_global_minCut [Fintype V] [Nontrivial V] [Fintype E] [DecidableEq V]
    [AddCommMonoid K] [LinearOrder K] {D : DirectedMultigraph V E} {w : E → K}
    {T : SimpleGraph V} {wt : Sym2 V → K}
    (hT : TauCeti.TerminalCut.IsCutTree (symmCutCapacity D w) T wt) :
    ∃ u v : V, T.Adj u v ∧
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
        symmCutCapacity D w (T.edgeSide u v) ≤ symmCutCapacity D w S :=
  hT.exists_edgeSide_apply_le

end CutTreeDuality

/-! ### Concrete Finite Network and Cut-Tree Witnesses -/

section Witnesses

private def ghWitnessDigraph : DirectedMultigraph (Fin 3) (Fin 3) where
  src := ![0, 1, 0]
  tgt := ![1, 2, 2]

private def ghWitnessWeight : Fin 3 → ℕ := ![2, 1, 1]

private abbrev ghWitnessTree : SimpleGraph (Fin 3) :=
  SimpleGraph.starGraph (1 : Fin 3)

private abbrev ghWitnessBadTree : SimpleGraph (Fin 3) :=
  SimpleGraph.starGraph (2 : Fin 3)

private def ghWitnessTreeWeight : Sym2 (Fin 3) → ℕ :=
  Sym2.lift ⟨fun u v ↦ if u = v then 0 else if (u = 2 ∨ v = 2) then 2 else 3, by
    intro u v
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, Ne.symm huv, ↓reduceIte, or_comm]⟩

private lemma ghWitness_symmCut_singleton_zero :
    symmCutCapacity ghWitnessDigraph ghWitnessWeight ({0} : Finset (Fin 3)) = 3 := by
  simp only [symmCutCapacity_def, DirectedMultigraph.cutWeightSum_def,
    DirectedMultigraph.cutArcs_def]
  decide

private lemma ghWitness_symmCut_singleton_one :
    symmCutCapacity ghWitnessDigraph ghWitnessWeight ({1} : Finset (Fin 3)) = 3 := by
  simp only [symmCutCapacity_def, DirectedMultigraph.cutWeightSum_def,
    DirectedMultigraph.cutArcs_def]
  decide

private lemma ghWitness_symmCut_singleton_two :
    symmCutCapacity ghWitnessDigraph ghWitnessWeight ({2} : Finset (Fin 3)) = 2 := by
  simp only [symmCutCapacity_def, DirectedMultigraph.cutWeightSum_def,
    DirectedMultigraph.cutArcs_def]
  decide

private lemma ghWitness_symmCut_pair_zero_one :
    symmCutCapacity ghWitnessDigraph ghWitnessWeight ({0, 1} : Finset (Fin 3)) = 2 := by
  simp only [symmCutCapacity_def, DirectedMultigraph.cutWeightSum_def,
    DirectedMultigraph.cutArcs_def]
  decide

private lemma ghWitness_symmCut_ge_three_of_zero_not_one {T : Finset (Fin 3)}
    (h0 : (0 : Fin 3) ∈ T) (h1 : (1 : Fin 3) ∉ T) :
    3 ≤ symmCutCapacity ghWitnessDigraph ghWitnessWeight T := by
  by_cases h2 : (2 : Fin 3) ∈ T
  · have hT : T = ({1} : Finset (Fin 3))ᶜ := by
      ext v
      fin_cases v <;> simp [h0, h1, h2]
    rw [hT, symmCutCapacity_compl, ghWitness_symmCut_singleton_one]
  · have hT : T = ({0} : Finset (Fin 3)) := by
      ext v
      fin_cases v <;> simp [h0, h1, h2]
    rw [hT, ghWitness_symmCut_singleton_zero]

private lemma ghWitness_symmCut_ge_two_of_ne {T : Finset (Fin 3)} {s t : Fin 3}
    (hs : s ∈ T) (ht : t ∉ T) :
    2 ≤ symmCutCapacity ghWitnessDigraph ghWitnessWeight T := by
  have hdec : ∀ S : Finset (Fin 3), S.Nonempty → S ≠ Finset.univ →
      2 ≤ symmCutCapacity ghWitnessDigraph ghWitnessWeight S := by
    decide
  refine hdec T ⟨s, hs⟩ ?_
  intro huniv
  exact ht (huniv ▸ Finset.mem_univ t)

private lemma ghWitness_isMin_0_1 :
    TauCeti.TerminalCut.IsMinimum (symmCutCapacity ghWitnessDigraph ghWitnessWeight)
      {0} {1} ({0} : Finset (Fin 3)) := by
  refine TauCeti.TerminalCut.isMinimum_singleton_iff.mpr ⟨by decide, by decide, fun T h0 h1 ↦ ?_⟩
  rw [ghWitness_symmCut_singleton_zero]
  exact ghWitness_symmCut_ge_three_of_zero_not_one h0 h1

private lemma ghWitness_isMin_2_1 :
    TauCeti.TerminalCut.IsMinimum (symmCutCapacity ghWitnessDigraph ghWitnessWeight)
      {2} {1} ({2} : Finset (Fin 3)) := by
  refine TauCeti.TerminalCut.isMinimum_singleton_iff.mpr ⟨by decide, by decide, fun T h2 h1 ↦ ?_⟩
  rw [ghWitness_symmCut_singleton_two]
  exact ghWitness_symmCut_ge_two_of_ne h2 h1

private lemma ghWitness_isMin_0_2 :
    TauCeti.TerminalCut.IsMinimum (symmCutCapacity ghWitnessDigraph ghWitnessWeight)
      {0} {2} ({0, 1} : Finset (Fin 3)) := by
  refine TauCeti.TerminalCut.isMinimum_singleton_iff.mpr ⟨by decide, by decide, fun T h0 h2 ↦ ?_⟩
  rw [ghWitness_symmCut_pair_zero_one]
  exact ghWitness_symmCut_ge_two_of_ne h0 h2

private lemma ghWitness_pairMin_0_1 :
    TauCeti.TerminalCut.pairMinimumValue (symmCutCapacity ghWitnessDigraph ghWitnessWeight) 0 1 =
      3 := by
  rw [ghWitness_isMin_0_1.pairMinimumValue_eq, ghWitness_symmCut_singleton_zero]

private lemma ghWitness_pairMin_2_1 :
    TauCeti.TerminalCut.pairMinimumValue (symmCutCapacity ghWitnessDigraph ghWitnessWeight) 2 1 =
      2 := by
  rw [ghWitness_isMin_2_1.pairMinimumValue_eq, ghWitness_symmCut_singleton_two]

private lemma ghWitness_pairMin_0_2 :
    TauCeti.TerminalCut.pairMinimumValue (symmCutCapacity ghWitnessDigraph ghWitnessWeight) 0 2 =
      2 := by
  rw [ghWitness_isMin_0_2.pairMinimumValue_eq, ghWitness_symmCut_pair_zero_one]

private lemma ghWitnessTree_edgeSide_0_1 : ghWitnessTree.edgeSide 0 1 = {0} := by
  apply SimpleGraph.edgeSide_eq_singleton
  intro y hy
  simp only [ghWitnessTree, SimpleGraph.starGraph_adj] at hy
  fin_cases y <;> simp_all

private lemma ghWitnessTree_edgeSide_2_1 : ghWitnessTree.edgeSide 2 1 = {2} := by
  apply SimpleGraph.edgeSide_eq_singleton
  intro y hy
  simp only [ghWitnessTree, SimpleGraph.starGraph_adj] at hy
  fin_cases y <;> simp_all

private lemma ghWitnessTree_edgeSide_1_0 :
    ghWitnessTree.edgeSide 1 0 = ({0} : Finset (Fin 3))ᶜ := by
  have htree := SimpleGraph.isTree_starGraph (1 : Fin 3)
  have hadj : ghWitnessTree.Adj 0 1 := by simp [ghWitnessTree, SimpleGraph.starGraph_adj]
  have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp htree.isAcyclic hadj
  rw [← ghWitnessTree_edgeSide_0_1]
  exact (hbr.compl_edgeSide htree.connected.preconnected).symm

private lemma ghWitnessTree_edgeSide_1_2 :
    ghWitnessTree.edgeSide 1 2 = ({2} : Finset (Fin 3))ᶜ := by
  have htree := SimpleGraph.isTree_starGraph (1 : Fin 3)
  have hadj : ghWitnessTree.Adj 2 1 := by simp [ghWitnessTree, SimpleGraph.starGraph_adj]
  have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp htree.isAcyclic hadj
  rw [← ghWitnessTree_edgeSide_2_1]
  exact (hbr.compl_edgeSide htree.connected.preconnected).symm

private theorem witness_gomoryHuCutTree :
    let D : DirectedMultigraph (Fin 3) (Fin 3) :=
      { src := ![0, 1, 0]
        tgt := ![1, 2, 2] }
    let w : Fin 3 → ℕ := ![2, 1, 1]
    let T : SimpleGraph (Fin 3) :=
      SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s(1, 2)}
    ∃ wt : Sym2 (Fin 3) → ℕ,
      TauCeti.TerminalCut.IsCutTree (symmCutCapacity D w) T wt ∧
      TauCeti.TerminalCut.IsFlowEquivalentTree (symmCutCapacity D w) T wt ∧
      wt s(0, 1) = 3 ∧
      wt s(1, 2) = 2 ∧
      TauCeti.TerminalCut.pairMinimumValue (symmCutCapacity D w) 0 1 = 3 ∧
      TauCeti.TerminalCut.pairMinimumValue (symmCutCapacity D w) 1 2 = 2 ∧
      TauCeti.TerminalCut.pairMinimumValue (symmCutCapacity D w) 0 2 = 2 ∧
      T.edgeSide 1 2 = ({0, 1} : Finset (Fin 3)) ∧
      #((Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 ≠ p.2).image
          fun p ↦ TauCeti.TerminalCut.pairMinimumValue (symmCutCapacity D w) p.1 p.2) = 2 := by
  intro D w T
  have hTeq : T = ghWitnessTree := by
    ext u v
    simp only [T, ghWitnessTree, SimpleGraph.fromEdgeSet_adj, SimpleGraph.starGraph_adj,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases u <;> fin_cases v <;> decide
  rw [hTeq]
  have htree : ghWitnessTree.IsTree := SimpleGraph.isTree_starGraph (1 : Fin 3)
  have hsymm := symmCutCapacity_compl ghWitnessDigraph ghWitnessWeight
  have hpair_1_0 :
      TauCeti.TerminalCut.pairMinimumValue (symmCutCapacity ghWitnessDigraph ghWitnessWeight) 1 0 =
        3 := by
    rw [TauCeti.TerminalCut.pairMinimumValue_comm hsymm, ghWitness_pairMin_0_1]
  have hpair_1_2 :
      TauCeti.TerminalCut.pairMinimumValue (symmCutCapacity ghWitnessDigraph ghWitnessWeight) 1 2 =
        2 := by
    rw [TauCeti.TerminalCut.pairMinimumValue_comm hsymm, ghWitness_pairMin_2_1]
  have hpair_2_0 :
      TauCeti.TerminalCut.pairMinimumValue (symmCutCapacity ghWitnessDigraph ghWitnessWeight) 2 0 =
        2 := by
    rw [TauCeti.TerminalCut.pairMinimumValue_comm hsymm, ghWitness_pairMin_0_2]
  have hcutTree : TauCeti.TerminalCut.IsCutTree (symmCutCapacity ghWitnessDigraph ghWitnessWeight)
      ghWitnessTree ghWitnessTreeWeight := by
    refine TauCeti.TerminalCut.IsCutTree.of_isMinimum_edgeSide htree ?_ ?_
    · intro u v huv
      simp only [ghWitnessTree, SimpleGraph.starGraph_adj] at huv
      fin_cases u <;> fin_cases v
      · exact absurd huv (by decide)
      · change TauCeti.TerminalCut.IsMinimum _ {0} {1} (ghWitnessTree.edgeSide 0 1)
        rw [ghWitnessTree_edgeSide_0_1]; exact ghWitness_isMin_0_1
      · exact absurd huv (by decide)
      · change TauCeti.TerminalCut.IsMinimum _ {1} {0} (ghWitnessTree.edgeSide 1 0)
        rw [ghWitnessTree_edgeSide_1_0]
        exact ghWitness_isMin_0_1.compl (symmCutCapacity_compl ghWitnessDigraph ghWitnessWeight)
      · exact absurd huv (by decide)
      · change TauCeti.TerminalCut.IsMinimum _ {1} {2} (ghWitnessTree.edgeSide 1 2)
        rw [ghWitnessTree_edgeSide_1_2]
        exact ghWitness_isMin_2_1.compl (symmCutCapacity_compl ghWitnessDigraph ghWitnessWeight)
      · exact absurd huv (by decide)
      · change TauCeti.TerminalCut.IsMinimum _ {2} {1} (ghWitnessTree.edgeSide 2 1)
        rw [ghWitnessTree_edgeSide_2_1]; exact ghWitness_isMin_2_1
      · exact absurd huv (by decide)
    · intro u v huv
      simp only [ghWitnessTree, SimpleGraph.starGraph_adj] at huv
      fin_cases u <;> fin_cases v <;> simp_all [ghWitnessTreeWeight, ghWitness_pairMin_0_1,
        ghWitness_pairMin_2_1]
  have hedge12 : ghWitnessTree.edgeSide 1 2 = ({0, 1} : Finset (Fin 3)) := by
    rw [ghWitnessTree_edgeSide_1_2]
    decide
  have hcard :
      #((Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 ≠ p.2).image
          fun p ↦ TauCeti.TerminalCut.pairMinimumValue
            (symmCutCapacity ghWitnessDigraph ghWitnessWeight) p.1 p.2) = 2 := by
    have himg :
        ((Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 ≠ p.2).image
            fun p ↦ TauCeti.TerminalCut.pairMinimumValue
              (symmCutCapacity ghWitnessDigraph ghWitnessWeight) p.1 p.2) = {2, 3} := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.exists]
      constructor
      · rintro ⟨a, b, hab, rfl⟩
        fin_cases a <;> fin_cases b <;> simp_all [ghWitness_pairMin_0_1, ghWitness_pairMin_2_1,
          ghWitness_pairMin_0_2]
      · rintro (rfl | rfl)
        · exact ⟨0, 2, by decide, ghWitness_pairMin_0_2⟩
        · exact ⟨0, 1, by decide, ghWitness_pairMin_0_1⟩
    rw [himg]
    decide
  exact ⟨ghWitnessTreeWeight, hcutTree, hcutTree.toIsFlowEquivalentTree,
    by decide, by decide, ghWitness_pairMin_0_1, hpair_1_2, ghWitness_pairMin_0_2, hedge12, hcard⟩

private theorem witness_not_isFlowEquivalentTree_wrongTopology (wt : Sym2 (Fin 3) → ℕ) :
    let D : DirectedMultigraph (Fin 3) (Fin 3) :=
      { src := ![0, 1, 0]
        tgt := ![1, 2, 2] }
    let w : Fin 3 → ℕ := ![2, 1, 1]
    let Tbad : SimpleGraph (Fin 3) :=
      SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2), s(2, 1)}
    ¬ TauCeti.TerminalCut.IsFlowEquivalentTree (symmCutCapacity D w) Tbad wt ∧
      ¬ TauCeti.TerminalCut.IsCutTree (symmCutCapacity D w) Tbad wt := by
  intro D w Tbad
  have hTeq : Tbad = ghWitnessBadTree := by
    ext u v
    simp only [Tbad, ghWitnessBadTree, SimpleGraph.fromEdgeSet_adj, SimpleGraph.starGraph_adj,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases u <;> fin_cases v <;> decide
  rw [hTeq]
  have hnotFE : ¬ TauCeti.TerminalCut.IsFlowEquivalentTree
      (symmCutCapacity ghWitnessDigraph ghWitnessWeight) ghWitnessBadTree wt := by
    intro hFE
    have h02 : ghWitnessBadTree.Adj 0 2 := by simp [ghWitnessBadTree, SimpleGraph.starGraph_adj]
    have h21 : ghWitnessBadTree.Adj 2 1 := by simp [ghWitnessBadTree, SimpleGraph.starGraph_adj]
    let p : ghWitnessBadTree.Walk 0 1 :=
      SimpleGraph.Walk.cons h02 (SimpleGraph.Walk.cons h21 SimpleGraph.Walk.nil)
    have hp : p.IsPath := by
      simp [p, SimpleGraph.Walk.isPath_def]
    have hle : TauCeti.TerminalCut.pairMinimumValue
        (symmCutCapacity ghWitnessDigraph ghWitnessWeight) 0 1 ≤ wt s(0, 2) :=
      hFE.le_weight hp (by simp [p])
    have hw02 : wt s(0, 2) =
        TauCeti.TerminalCut.pairMinimumValue
          (symmCutCapacity ghWitnessDigraph ghWitnessWeight) 0 2 :=
      hFE.weight_eq h02
    rw [hw02, ghWitness_pairMin_0_1, ghWitness_pairMin_0_2] at hle
    omega
  exact ⟨hnotFE, fun hCT ↦ hnotFE hCT.toIsFlowEquivalentTree⟩

end Witnesses

end PaperLib.Combinatorics.NetworkCutInterop
