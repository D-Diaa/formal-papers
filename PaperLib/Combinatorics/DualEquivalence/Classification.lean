/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DualEquivalence.SmallDegree
public import PaperLib.Combinatorics.DualEquivalence.CornerGluing
public import PaperLib.Combinatorics.DualEquivalence.InvolutionGraph
public import PaperLib.Combinatorics.DualEquivalence.SchurCorollaries

/-!
# Classification of Dual Equivalence Graphs and Unconditional Corollaries

Assembles Assaf's full classification theorem for dual equivalence graphs (`thm:de-classification`)
by combining the small-degree classification (`1 ≤ n ≤ 5` from
`PaperLib.Combinatorics.DualEquivalence.SmallDegree`) with the inductive corner-gluing step
(`n ≥ 6` from `PaperLib.Combinatorics.DualEquivalence.CornerGluing`), and discharges the
classification hypothesis in the involution–graph equivalence (`thm:de-involution-graph-equiv`,
`rmk:de-minimal-two-cases`) and the Schur-positivity, dominant-vertex, and subordinate-vertex
expansion theorems (`cor:de-deg-schur`, `cor:de-subordinate-schur`).

## Main declarations

- **Classification theorem (`thm:de-classification`)**:
  `DualEquivalence.existsUnique_iso_stdDualEquivGraph`,
  `DualEquivalence.exists_unique_iso_stdDualEquivGraph_component`.
- **Unconditional involution–graph equivalence (`thm:de-involution-graph-equiv`,
  `rmk:de-minimal-two-cases`)**:
  `DualEquivalence.IsDualEquivalenceGraph.isDualEquivalence_degInvolution`,
  `DualEquivalence.IsWeakDualEquivalence.isDualEquivalence`.
- **Unconditional Schur positivity and dominant/subordinate expansions (`cor:de-deg-schur`,
  `cor:de-subordinate-schur`)**:
  `DualEquivalence.IsDualEquivalenceGraph.sum_fundamentalQSym_eq_schurPoly_of_connected`,
  `DualEquivalence.IsDualEquivalenceGraph.isSchurPositive`,
  `DualEquivalence.IsDualEquivalenceGraph.isSchurPositivePoly`,
  `DualEquivalence.IsDualEquivalenceGraph.existsUnique_isDominant_in_component`,
  `DualEquivalence.IsDualEquivalenceGraph.existsUnique_isSubordinate_in_component`,
  `DualEquivalence.IsDualEquivalenceGraph.sum_fundamentalQSym_eq_sum_dominant`,
  `DualEquivalence.IsDualEquivalenceGraph.sum_fundamentalQSym_eq_sum_subordinate`,
  `DualEquivalence.IsDualEquivalence.sum_fundamentalQSym_class_eq_schurPoly`,
  `DualEquivalence.IsDualEquivalence.isSchurPositive`,
  `DualEquivalence.IsDualEquivalence.isSchurPositivePoly`,
  `DualEquivalence.IsDualEquivalence.existsUnique_isDominant_in_class`,
  `DualEquivalence.IsDualEquivalence.existsUnique_isSubordinate_in_class`,
  `DualEquivalence.IsDualEquivalence.sum_fundamentalQSym_eq_sum_dominant`,
  `DualEquivalence.IsDualEquivalence.sum_fundamentalQSym_eq_sum_subordinate`.
- **Witness**: `DualEquivalence.classification_nontrivial_witness`.
-/

public section

namespace DualEquivalence

open Finset SimpleGraph TauCeti

/-! ### Assaf's Classification Theorem for Dual Equivalence Graphs -/

section Classification

/-- Existence part of Assaf's classification theorem by induction on `n ≥ 1`. -/
private theorem exists_iso_stdDualEquivGraph.{u} :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ {V : Type u} [Fintype V] (G : SignedColoredGraph n V),
        IsDualEquivalenceGraph G → G.allEdges.Connected →
        ∃ lam : Nat.Partition n, Nonempty (SignedColoredGraphIso G (stdDualEquivGraph lam))
  | 0, hn, _, _, _, _, _ => by omega
  | n + 1, _, V, hfin, G, hG, hconn => by
    by_cases hle : n + 1 ≤ 5
    · obtain ⟨lam, hlam, _⟩ :=
        existsUnique_iso_stdDualEquivGraph_of_le_five (by omega) hle hG hconn
      exact ⟨lam, hlam⟩
    · exact deg_inductive_corner_gluing (by omega) hG hconn (fun H hH hHc ↦
        exists_iso_stdDualEquivGraph n (by omega) H hH hHc)

/-- **Assaf's Classification Theorem (`thm:de-classification`)**: every nonempty connected dual
equivalence graph `G` of degree `n ≥ 1` is uniquely isomorphic to the standard dual equivalence
graph `stdDualEquivGraph lam` for a unique partition `lam : Nat.Partition n`. -/
theorem existsUnique_iso_stdDualEquivGraph.{u} {n : ℕ} {V : Type u} [Fintype V]
    {G : SignedColoredGraph n V} (hn : 1 ≤ n) (hG : IsDualEquivalenceGraph G)
    (hconn : G.allEdges.Connected) :
    ∃! lam : Nat.Partition n, Nonempty (SignedColoredGraphIso G (stdDualEquivGraph lam)) := by
  obtain ⟨lam, ⟨φ⟩⟩ := exists_iso_stdDualEquivGraph n hn G hG hconn
  refine ⟨lam, ⟨φ⟩, fun μ ⟨ψ⟩ ↦ ?_⟩
  exact (stdDualEquivGraph_iso_eq_shape (φ.symm.trans ψ)).symm

/-- Every connected component `C` of a dual equivalence graph `G` of degree `n ≥ 1` is uniquely
isomorphic to `stdDualEquivGraph lam` for a unique partition `lam : Nat.Partition n`. -/
theorem exists_unique_iso_stdDualEquivGraph_component.{u} {n : ℕ} {V : Type u} [Fintype V]
    {G : SignedColoredGraph n V} (hn : 1 ≤ n) (hG : IsDualEquivalenceGraph G)
    (C : G.allEdges.ConnectedComponent) :
    ∃! lam : Nat.Partition n,
      Nonempty (SignedColoredGraphIso
        (G.restrictSubgraph (· ∈ C.supp)) (stdDualEquivGraph lam)) := by
  classical
  exact existsUnique_iso_stdDualEquivGraph hn (hG.restrictComponent C)
    (restrictComponent_connected G C)

end Classification

/-! ### Unconditional Involution–Graph Equivalence -/

section UnconditionalEquivalence

/-- **Unconditional reverse direction of `thm:de-involution-graph-equiv`**: for every dual
equivalence graph `G` of degree `n` on a finite vertex set `V`, the induced involutions
`hG.degInvolution` form a full `IsDualEquivalence` on `(V, G.sigDes)`. -/
theorem IsDualEquivalenceGraph.isDualEquivalence_degInvolution {n : ℕ} {V : Type*} [Fintype V]
    {G : SignedColoredGraph n V} (hG : IsDualEquivalenceGraph G) :
    IsDualEquivalence G.sigDes hG.degInvolution := by
  by_cases hn : 1 ≤ n
  · exact hG.isDualEquivalence_degInvolution_of_classified fun C ↦
      let ⟨lam, hlam, _⟩ := exists_unique_iso_stdDualEquivGraph_component hn hG C
      ⟨lam, hlam⟩
  · have hn0 : n = 0 := by omega
    subst hn0
    refine
      { involutive := hG.degInvolution_involutive
        fix_iff := fun i hi1 hi2 ↦ by omega
        des_flip := fun i hi1 hi2 ↦ by omega
        des_far := fun i hi1 hi2 ↦ by omega
        des_pred_ne_iff := fun i hi1 hi2 ↦ by omega
        des_succ_ne_iff := fun i hi1 hi2 ↦ by omega
        comm_far := fun i j hi1 hi2 ↦ by omega
        interval_minimal := fun h i hh hhi hi ↦ by omega }

/-- **Unconditional Remark `rmk:de-minimal-two-cases`**: on a finite set `V`, a weak dual
equivalence satisfying far commutativity and `h = 1` prefix minimality is automatically a full
`IsDualEquivalence` (with arbitrary-interval minimality `(v)`). -/
theorem IsWeakDualEquivalence.isDualEquivalence {n : ℕ} {V : Type*} [Fintype V]
    {des : V → Finset (Fin (n - 1))} {φ : ∀ i : ℕ, 1 ≤ i → i + 1 < n → V → V}
    (W : IsWeakDualEquivalence des φ)
    (hcomm : ∀ i j (hi1 : 1 ≤ i) (hi2 : i + 1 < n) (hj1 : 1 ≤ j) (hj2 : j + 1 < n),
      (i + 3 ≤ j ∨ j + 3 ≤ i) → ∀ v, φ i hi1 hi2 (φ j hj1 hj2 v) = φ j hj1 hj2 (φ i hi1 hi2 v))
    (hpref : ∀ i (_ : 1 ≤ i) (_ : i + 1 < n) {u v : V},
      (∃ ls : List ℕ, (∀ k ∈ ls, 1 ≤ k ∧ k ≤ i) ∧ dualWord φ ls u = v) →
      ∃ ls' : List ℕ, (∀ k ∈ ls', 1 ≤ k ∧ k ≤ i) ∧ ls'.count i ≤ 1 ∧ dualWord φ ls' u = v) :
    IsDualEquivalence des φ := by
  by_cases hn : 1 ≤ n
  · exact W.isDualEquivalence_of_classified hcomm hpref fun C ↦
      let hG := isDualEquivalenceGraph_dualEquivToGraph_of_weak W hcomm hpref
      let ⟨lam, hlam, _⟩ := exists_unique_iso_stdDualEquivGraph_component hn hG C
      ⟨lam, hlam⟩
  · have hn0 : n = 0 := by omega
    subst hn0
    refine
      { involutive := W.involutive
        fix_iff := fun i hi1 hi2 ↦ by omega
        des_flip := fun i hi1 hi2 ↦ by omega
        des_far := fun i hi1 hi2 ↦ by omega
        des_pred_ne_iff := fun i hi1 hi2 ↦ by omega
        des_succ_ne_iff := fun i hi1 hi2 ↦ by omega
        comm_far := fun i j hi1 hi2 ↦ by omega
        interval_minimal := fun h i hh hhi hi ↦ by omega }

end UnconditionalEquivalence

/-! ### Unconditional Schur Positivity, Dominant, and Subordinate Expansions -/

section UnconditionalSchur

namespace IsDualEquivalenceGraph

variable {n : ℕ} {V : Type*} [Fintype V] {G : SignedColoredGraph n V}

/-- Every nonempty connected dual equivalence graph `G` of degree `n ≥ 1` has fundamental
quasisymmetric generating function equal to `schurPoly (Fin d) R lam` for a unique partition
`lam : Nat.Partition n` (`cor:de-deg-schur`(1)). -/
theorem sum_fundamentalQSym_eq_schurPoly_of_connected (R : Type*) [CommSemiring R] (d : ℕ)
    (hn : 1 ≤ n) (hG : IsDualEquivalenceGraph G) (hconn : G.allEdges.Connected) :
    ∃ lam : Nat.Partition n,
      Nonempty (SignedColoredGraphIso G (stdDualEquivGraph lam)) ∧
        ∑ v : V, fundamentalQSym R d n (G.sigDes v) = TauCeti.schurPoly (Fin d) R lam := by
  obtain ⟨lam, ⟨φ⟩, _⟩ := existsUnique_iso_stdDualEquivGraph hn hG hconn
  exact ⟨lam, ⟨φ⟩, sum_fundamentalQSym_eq_schurPoly_of_iso R d φ⟩

private noncomputable def componentShape (hn : 1 ≤ n) (hG : IsDualEquivalenceGraph G)
    (C : G.allEdges.ConnectedComponent) : Nat.Partition n :=
  Classical.choose (exists_unique_iso_stdDualEquivGraph_component hn hG C)

private theorem componentShape_iso (hn : 1 ≤ n) (hG : IsDualEquivalenceGraph G)
    (C : G.allEdges.ConnectedComponent) :
    Nonempty (SignedColoredGraphIso (G.restrictSubgraph (· ∈ C.supp))
      (stdDualEquivGraph (componentShape hn hG C))) :=
  (Classical.choose_spec (exists_unique_iso_stdDualEquivGraph_component hn hG C)).1

/-- Every dual equivalence graph `G` of degree `n` has a Schur-positive fundamental quasisymmetric
generating function in `d` variables (`cor:de-deg-schur`(2)). -/
theorem isSchurPositive (d : ℕ) (hG : IsDualEquivalenceGraph G) :
    IsSchurPositive n d (∑ v : V, fundamentalQSym ℤ d n (G.sigDes v)) := by
  by_cases hn : 1 ≤ n
  · exact isSchurPositive_of_classified d (componentShape hn hG) (componentShape_iso hn hG)
  · have hn0 : n = 0 := by omega
    subst hn0
    refine isSchurPositive_iff.mpr ⟨fun _ ↦ (Fintype.card V : ℕ), ?_⟩
    simp [fundamentalQSym_zero]

/-- Every dual equivalence graph `G` of degree `n` has a uniformly Schur-positive fundamental
quasisymmetric generating function across all variable counts `d` (`cor:de-deg-schur`(2)). -/
theorem isSchurPositivePoly (hG : IsDualEquivalenceGraph G) :
    IsSchurPositivePoly n (fun d ↦ ∑ v : V, fundamentalQSym ℤ d n (G.sigDes v)) := by
  by_cases hn : 1 ≤ n
  · exact isSchurPositivePoly_of_classified (componentShape hn hG) (componentShape_iso hn hG)
  · have hn0 : n = 0 := by omega
    subst hn0
    refine isSchurPositivePoly_iff.mpr ⟨fun _ ↦ (Fintype.card V : ℕ), fun d ↦ ?_⟩
    simp [fundamentalQSym_zero]

/-- Each connected component `C` of a dual equivalence graph `G` of degree `n ≥ 1` contains a unique
dominant vertex, whose descent composition is the row-length partition of `C`
(`cor:de-deg-schur`(3)). -/
theorem existsUnique_isDominant_in_component (hn : 1 ≤ n) (hG : IsDualEquivalenceGraph G)
    (C : G.allEdges.ConnectedComponent) :
    ∃ lam : Nat.Partition n,
      ∃! v : V, v ∈ C.supp ∧ G.IsDominant v ∧
        descentSetToComp n (G.sigDes v) = rowLengthsComp (YoungDiagram.ofPartition lam) := by
  obtain ⟨lam, ⟨φ⟩, _⟩ := exists_unique_iso_stdDualEquivGraph_component hn hG C
  exact ⟨lam, existsUnique_isDominant_in_component_of_classified φ⟩

/-- Each connected component `C` of a dual equivalence graph `G` of degree `n ≥ 1` contains a unique
subordinate vertex, whose complemented descent composition is the transpose shape of `C`
(`cor:de-subordinate-schur`(1)–(2)). -/
theorem existsUnique_isSubordinate_in_component (hn : 1 ≤ n) (hG : IsDualEquivalenceGraph G)
    (C : G.allEdges.ConnectedComponent) :
    ∃ lam : Nat.Partition n,
      ∃! v : V, v ∈ C.supp ∧ G.IsSubordinate v ∧
        descentSetToComp n (univ \ G.sigDes v) =
          rowLengthsComp (YoungDiagram.ofPartition lam).transpose := by
  obtain ⟨lam, ⟨φ⟩, _⟩ := exists_unique_iso_stdDualEquivGraph_component hn hG C
  exact ⟨lam, existsUnique_isSubordinate_in_component_of_classified φ⟩

/-- **Unconditional dominant-vertex Schur expansion (`cor:de-deg-schur`(3))**: for any dual
equivalence graph `G` of degree `n ≥ 1`, the multiplicity of `s_μ` equals the number of dominant
vertices with descent composition `μ`. -/
theorem sum_fundamentalQSym_eq_sum_dominant (R : Type*) [CommSemiring R] (d : ℕ)
    (hn : 1 ≤ n) (hG : IsDualEquivalenceGraph G)
    [∀ μ : Nat.Partition n, DecidablePred fun v : V ↦ G.IsDominant v ∧
      descentSetToComp n (G.sigDes v) = rowLengthsComp (YoungDiagram.ofPartition μ)] :
    ∑ v : V, fundamentalQSym R d n (G.sigDes v) =
      ∑ μ : Nat.Partition n,
        (Finset.univ.filter fun v : V ↦ G.IsDominant v ∧
          descentSetToComp n (G.sigDes v) = rowLengthsComp (YoungDiagram.ofPartition μ)).card •
          TauCeti.schurPoly (Fin d) R μ :=
  sum_fundamentalQSym_eq_sum_dominant_of_classified R d (componentShape hn hG)
    (componentShape_iso hn hG)

/-- **Unconditional subordinate-vertex Schur expansion (`cor:de-subordinate-schur`(3))**: for any
dual equivalence graph `G` of degree `n ≥ 1`, the multiplicity of `s_μ` equals the number of
subordinate vertices whose complemented descent composition equals the transpose of `μ`. -/
theorem sum_fundamentalQSym_eq_sum_subordinate (R : Type*) [CommSemiring R] (d : ℕ)
    (hn : 1 ≤ n) (hG : IsDualEquivalenceGraph G)
    [∀ μ : Nat.Partition n, DecidablePred fun v : V ↦ G.IsSubordinate v ∧
      descentSetToComp n (univ \ G.sigDes v) =
        rowLengthsComp (YoungDiagram.ofPartition μ).transpose] :
    ∑ v : V, fundamentalQSym R d n (G.sigDes v) =
      ∑ μ : Nat.Partition n,
        (Finset.univ.filter fun v : V ↦ G.IsSubordinate v ∧
          descentSetToComp n (univ \ G.sigDes v) =
            rowLengthsComp (YoungDiagram.ofPartition μ).transpose).card •
          TauCeti.schurPoly (Fin d) R μ :=
  sum_fundamentalQSym_eq_sum_subordinate_of_classified R d (componentShape hn hG)
    (componentShape_iso hn hG)

end IsDualEquivalenceGraph

namespace IsDualEquivalence

variable {n : ℕ} {V : Type*} [Fintype V] {des : V → Finset (Fin (n - 1))}
variable {φ : ∀ i : ℕ, 1 ≤ i → i + 1 < n → V → V}

/-- Every dual equivalence class `[v₀]` of an abstract dual equivalence `(des, φ)` of degree `n ≥ 1`
has fundamental quasisymmetric sum equal to a single Schur polynomial `s_λ` (`cor:de-deg-schur`). -/
theorem sum_fundamentalQSym_class_eq_schurPoly (R : Type*) [CommSemiring R] (d : ℕ)
    (hn : 1 ≤ n) (hDE : IsDualEquivalence des φ) (v₀ : V)
    [DecidablePred (dualEquivRel φ v₀)] :
    ∃ lam : Nat.Partition n,
      ∑ v ∈ Finset.univ.filter (dualEquivRel φ v₀), fundamentalQSym R d n (des v) =
        TauCeti.schurPoly (Fin d) R lam := by
  classical
  let G := dualEquivToGraph des φ hDE.involutive
  have hG := hDE.isDualEquivalenceGraph_toGraph
  let C := G.allEdges.connectedComponentMk v₀
  obtain ⟨lam, ⟨ψ⟩, _⟩ := exists_unique_iso_stdDualEquivGraph_component hn hG C
  refine ⟨lam, ?_⟩
  have hsum := sum_fundamentalQSym_eq_schurPoly_of_iso R d ψ
  have hmem : ∀ v : V, v ∈ C.supp ↔ dualEquivRel φ v₀ v := fun v ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
      dualEquivToGraph_allEdges_reachable_iff]
    exact ⟨fun h ↦ (dualEquivRel_equivalence hDE.involutive).symm h,
      fun h ↦ (dualEquivRel_equivalence hDE.involutive).symm h⟩
  have hsig : ∀ v : C.supp, (G.restrictSubgraph (· ∈ C.supp)).sigDes v = des v.1 := fun v ↦ by
    ext j; simp [SignedColoredGraph.mem_sigDes_iff, G]
  rw [← hsum]
  calc
    ∑ v ∈ Finset.univ.filter (dualEquivRel φ v₀), fundamentalQSym R d n (des v)
        = ∑ v ∈ Finset.univ.filter (· ∈ C.supp), fundamentalQSym R d n (des v) := by
            refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
            ext v; simp [hmem]
    _ = ∑ v : C.supp, fundamentalQSym R d n (des v.1) :=
            Finset.sum_subtype (Finset.univ.filter (· ∈ C.supp))
              (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x)))
              (fun v ↦ fundamentalQSym R d n (des v))
    _ = ∑ v : C.supp, fundamentalQSym R d n ((G.restrictSubgraph (· ∈ C.supp)).sigDes v) :=
            Finset.sum_congr rfl fun v _ ↦ by rw [hsig]

/-- Every abstract dual equivalence on a finite set has a Schur-positive generating function in `d`
variables. -/
theorem isSchurPositive (d : ℕ) (hDE : IsDualEquivalence des φ) :
    IsSchurPositive n d (∑ v : V, fundamentalQSym ℤ d n (des v)) := by
  simpa only [dualEquivToGraph_sigDes] using hDE.isDualEquivalenceGraph_toGraph.isSchurPositive d

/-- Every abstract dual equivalence on a finite set has a uniformly Schur-positive generating
function across all variable counts `d`. -/
theorem isSchurPositivePoly (hDE : IsDualEquivalence des φ) :
    IsSchurPositivePoly n (fun d ↦ ∑ v : V, fundamentalQSym ℤ d n (des v)) := by
  simpa only [dualEquivToGraph_sigDes] using hDE.isDualEquivalenceGraph_toGraph.isSchurPositivePoly

/-- Every dual equivalence class `[v₀]` of degree `n ≥ 1` contains a unique dominant element, whose
descent composition is the partition shape of the class. -/
theorem existsUnique_isDominant_in_class (hn : 1 ≤ n) (hDE : IsDualEquivalence des φ) (v₀ : V) :
    ∃ lam : Nat.Partition n,
      ∃! v : V, dualEquivRel φ v₀ v ∧
        IsDualEquivalence.IsDominant (des := des) (φ := φ) v ∧
        descentSetToComp n (des v) = rowLengthsComp (YoungDiagram.ofPartition lam) := by
  let G := dualEquivToGraph des φ hDE.involutive
  have hG := hDE.isDualEquivalenceGraph_toGraph
  let C := G.allEdges.connectedComponentMk v₀
  obtain ⟨lam, v, hv, huniq⟩ := hG.existsUnique_isDominant_in_component hn C
  have hmem : ∀ u : V, u ∈ C.supp ↔ dualEquivRel φ v₀ u := fun u ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
      dualEquivToGraph_allEdges_reachable_iff]
    exact ⟨fun h ↦ (dualEquivRel_equivalence hDE.involutive).symm h,
      fun h ↦ (dualEquivRel_equivalence hDE.involutive).symm h⟩
  have hdom : ∀ u : V, G.IsDominant u ↔ IsDualEquivalence.IsDominant (des := des) (φ := φ) u :=
    fun u ↦ by
      simp only [SignedColoredGraph.isDominant_iff, IsDualEquivalence.isDominant_iff, G,
        dualEquivToGraph_allEdges_reachable_iff, dualEquivToGraph_sigDes]
  refine ⟨lam, v, ⟨(hmem v).mp hv.1, (hdom v).mp hv.2.1, ?_⟩, fun u hu ↦ huniq u ?_⟩
  · simpa [G] using hv.2.2
  · exact ⟨(hmem u).mpr hu.1, (hdom u).mpr hu.2.1, by simpa [G] using hu.2.2⟩

/-- Every dual equivalence class `[v₀]` of degree `n ≥ 1` contains a unique subordinate element,
whose complemented descent composition is the transpose partition shape of the class. -/
theorem existsUnique_isSubordinate_in_class (hn : 1 ≤ n) (hDE : IsDualEquivalence des φ) (v₀ : V) :
    ∃ lam : Nat.Partition n,
      ∃! v : V, dualEquivRel φ v₀ v ∧
        IsDualEquivalence.IsSubordinate (des := des) (φ := φ) v ∧
        descentSetToComp n (univ \ des v) =
          rowLengthsComp (YoungDiagram.ofPartition lam).transpose := by
  let G := dualEquivToGraph des φ hDE.involutive
  have hG := hDE.isDualEquivalenceGraph_toGraph
  let C := G.allEdges.connectedComponentMk v₀
  obtain ⟨lam, v, hv, huniq⟩ := hG.existsUnique_isSubordinate_in_component hn C
  have hmem : ∀ u : V, u ∈ C.supp ↔ dualEquivRel φ v₀ u := fun u ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
      dualEquivToGraph_allEdges_reachable_iff]
    exact ⟨fun h ↦ (dualEquivRel_equivalence hDE.involutive).symm h,
      fun h ↦ (dualEquivRel_equivalence hDE.involutive).symm h⟩
  have hsub : ∀ u : V,
      G.IsSubordinate u ↔ IsDualEquivalence.IsSubordinate (des := des) (φ := φ) u := fun u ↦ by
    simp only [SignedColoredGraph.isSubordinate_iff, IsDualEquivalence.isSubordinate_iff, G,
      dualEquivToGraph_allEdges_reachable_iff, dualEquivToGraph_sigDes]
  refine ⟨lam, v, ⟨(hmem v).mp hv.1, (hsub v).mp hv.2.1, ?_⟩, fun u hu ↦ huniq u ?_⟩
  · simpa [G] using hv.2.2
  · exact ⟨(hmem u).mpr hu.1, (hsub u).mpr hu.2.1, by simpa [G] using hu.2.2⟩

/-- Dominant-vertex Schur expansion for an abstract dual equivalence of degree `n ≥ 1`. -/
theorem sum_fundamentalQSym_eq_sum_dominant (R : Type*) [CommSemiring R] (d : ℕ)
    (hn : 1 ≤ n) (hDE : IsDualEquivalence des φ)
    [∀ μ : Nat.Partition n, DecidablePred fun v : V ↦
      IsDualEquivalence.IsDominant (des := des) (φ := φ) v ∧
        descentSetToComp n (des v) = rowLengthsComp (YoungDiagram.ofPartition μ)] :
    ∑ v : V, fundamentalQSym R d n (des v) =
      ∑ μ : Nat.Partition n,
        (Finset.univ.filter fun v : V ↦
          IsDualEquivalence.IsDominant (des := des) (φ := φ) v ∧
            descentSetToComp n (des v) = rowLengthsComp (YoungDiagram.ofPartition μ)).card •
          TauCeti.schurPoly (Fin d) R μ := by
  classical
  let G := dualEquivToGraph des φ hDE.involutive
  have hG := hDE.isDualEquivalenceGraph_toGraph
  have hdom : ∀ u : V, G.IsDominant u ↔ IsDualEquivalence.IsDominant (des := des) (φ := φ) u :=
    fun u ↦ by
      simp only [SignedColoredGraph.isDominant_iff, IsDualEquivalence.isDominant_iff, G,
        dualEquivToGraph_allEdges_reachable_iff, dualEquivToGraph_sigDes]
  have h := hG.sum_fundamentalQSym_eq_sum_dominant R d hn
  simp only [dualEquivToGraph_sigDes] at h
  rw [h]
  refine Finset.sum_congr rfl fun μ _ ↦ congrArg (· • TauCeti.schurPoly (Fin d) R μ) ?_
  congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_left fun _ ↦ hdom v

/-- Subordinate-vertex Schur expansion for an abstract dual equivalence of degree `n ≥ 1`. -/
theorem sum_fundamentalQSym_eq_sum_subordinate (R : Type*) [CommSemiring R] (d : ℕ)
    (hn : 1 ≤ n) (hDE : IsDualEquivalence des φ)
    [∀ μ : Nat.Partition n, DecidablePred fun v : V ↦
      IsDualEquivalence.IsSubordinate (des := des) (φ := φ) v ∧
        descentSetToComp n (univ \ des v) =
          rowLengthsComp (YoungDiagram.ofPartition μ).transpose] :
    ∑ v : V, fundamentalQSym R d n (des v) =
      ∑ μ : Nat.Partition n,
        (Finset.univ.filter fun v : V ↦
          IsDualEquivalence.IsSubordinate (des := des) (φ := φ) v ∧
            descentSetToComp n (univ \ des v) =
              rowLengthsComp (YoungDiagram.ofPartition μ).transpose).card •
          TauCeti.schurPoly (Fin d) R μ := by
  classical
  let G := dualEquivToGraph des φ hDE.involutive
  have hG := hDE.isDualEquivalenceGraph_toGraph
  have hsub : ∀ u : V,
      G.IsSubordinate u ↔ IsDualEquivalence.IsSubordinate (des := des) (φ := φ) u := fun u ↦ by
    simp only [SignedColoredGraph.isSubordinate_iff, IsDualEquivalence.isSubordinate_iff, G,
      dualEquivToGraph_allEdges_reachable_iff, dualEquivToGraph_sigDes]
  have h := hG.sum_fundamentalQSym_eq_sum_subordinate R d hn
  simp only [dualEquivToGraph_sigDes] at h
  rw [h]
  refine Finset.sum_congr rfl fun μ _ ↦ congrArg (· • TauCeti.schurPoly (Fin d) R μ) ?_
  congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_left fun _ ↦ hsub v

end IsDualEquivalence

end UnconditionalSchur

/-! ### Non-vacuity witness -/

section Witnesses

/-- Non-vacuity witness on a nontrivial degree-6 standard dual equivalence graph `(5, 1)`
(exercising the `n ≥ 6` inductive corner-gluing regime): `existsUnique_iso_stdDualEquivGraph`
uniquely classifies `stdDualEquivGraph μ` and produces a full `IsDualEquivalence` via
`isDualEquivalence_degInvolution`. -/
theorem classification_nontrivial_witness :
    let μ : Nat.Partition 6 := TauCeti.Nat.Partition.singletonSecondRow 4
    Nontrivial (StandardYoungTableau (YoungDiagram.ofPartition μ)) ∧
      (∃! lam : Nat.Partition 6,
        Nonempty (SignedColoredGraphIso (stdDualEquivGraph μ) (stdDualEquivGraph lam))) ∧
      IsDualEquivalence (stdDualEquivGraph μ).sigDes
        (isDualEquivalenceGraph_stdDualEquivGraph μ).degInvolution := by
  let μ : Nat.Partition 6 := TauCeti.Nat.Partition.singletonSecondRow 4
  have hnt : Nontrivial (StandardYoungTableau (YoungDiagram.ofPartition μ)) :=
    ⟨⟨StandardYoungTableau.rowSuperstandard _, StandardYoungTableau.colSuperstandard _,
      StandardYoungTableau.rowSuperstandard_ne_colSuperstandard
        (by
          rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
          decide)
        (by rw [YoungDiagram.colLen_zero_ofPartition,
              TauCeti.Nat.Partition.singletonSecondRow_parts]; decide)⟩⟩
  exact ⟨hnt,
    existsUnique_iso_stdDualEquivGraph (by decide)
      (isDualEquivalenceGraph_stdDualEquivGraph μ) (stdDualEquivGraph_connected μ),
    (isDualEquivalenceGraph_stdDualEquivGraph μ).isDualEquivalence_degInvolution⟩

end Witnesses

end DualEquivalence
