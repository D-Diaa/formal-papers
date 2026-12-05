/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Matroid.HigherConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity

/-!
# Numerical Girth, Hyperplane Extremals, and Graphic Cycle--Cut Invariants

This module develops natural-number circuit girth, `k`-circuit counts, maximum hyperplane
cardinality, and `k`-hyperplane counts on matroids (`Matroid`), proves Whitney duality relating
extremal hyperplanes of `M` to minimum circuits of `M✶`, and develops multigraph (`Graph`) extended
and natural-number girth, cycle subgraphs, cycle counts, simplicity, edge connectivity, and minimum
edge-cut counts via `G.cycleMatroid` and `G.bondMatroid`, all under standard Lean axioms.

## Main definitions

* `PaperLib.Matroid.natGirth`: natural-number circuit girth of a matroid.
* `PaperLib.Matroid.circuitCount`: number of `k`-element circuits of a matroid.
* `PaperLib.Matroid.maxHyperplaneCard`: maximum cardinality of a hyperplane of a matroid.
* `PaperLib.Matroid.hyperplaneCount`: number of `k`-element hyperplanes of a matroid.
* `PaperLib.Graph.egirth`, `PaperLib.Graph.girth`: extended and natural-number girth of a
  multigraph.
* `PaperLib.Graph.IsCycleSubgraph`: cycle subgraphs of a multigraph traced by cycle walks.
* `PaperLib.Graph.cycleCount`, `PaperLib.Graph.edgeCutCount`: `k`-edge cycle subgraph and
  `k`-element edge-cut counts of a multigraph.

## Main results

* `PaperLib.Matroid.loopless_iff_two_le_girth` and `PaperLib.Matroid.simple_iff_three_le_girth`:
  unconditional extended-girth characterizations of loopless and simple matroids.
* `PaperLib.Matroid.hyperplaneCount_eq_dual_circuitCount`,
  `PaperLib.Matroid.maxHyperplaneCard_add_dual_natGirth`,
  `PaperLib.Matroid.hyperplaneCount_maxHyperplaneCard_eq_dual_circuitCount`, and
  `PaperLib.Matroid.dual_simple_iff_maxHyperplaneCard_le`: hyperplane--cocircuit duality identities.
* `PaperLib.Graph.bijOn_edgeSet_isCycleSubgraph_isCircuit`,
  `PaperLib.Graph.cycleCount_eq_cycleMatroid_circuitCount`,
  `PaperLib.Graph.egirth_eq_cycleMatroid_girth`, `PaperLib.Graph.girth_eq_cycleMatroid_natGirth`,
  `PaperLib.Graph.simple_iff_three_le_egirth`, `PaperLib.Graph.cycleMatroid_loopless_iff`, and
  `PaperLib.Graph.cycleMatroid_simple_iff`: graphic cycle--circuit and simplicity bridges.
* `PaperLib.Graph.edgeConnectivity_eq_bondMatroid_girth`,
  `PaperLib.Graph.isEdgeCut_iff_isBond_of_ncard_eq_edgeConnectivity`,
  `PaperLib.Graph.cycleMatroid_maxHyperplaneCard_eq`, and
  `PaperLib.Graph.edgeCutCount_edgeConnectivity_eq_cycleMatroid_hyperplaneCount`: cographic
  edge-cut duality.
* `PaperLib.Graph.ofSimpleGraph_egirth` and `PaperLib.Graph.ofSimpleGraph_girth`: agreement with
  Mathlib's simple-graph girth.

## References

* J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011.
  doi:10.1093/acprof:oso/9780198566946.001.0001
* R. Diestel, *Graph Theory*, 5th ed., Springer, 2017.
  doi:10.1007/978-3-662-53622-3
* H. Whitney, "On the abstract properties of linear dependence", *Amer. J. Math.* 57 (1935),
  509--533. doi:10.2307/2371182
* W. T. Tutte, "A contribution to the theory of chromatic polynomials", *Canad. J. Math.* 6 (1954),
  80--91. doi:10.4153/cjm-1954-010-9
* T. H. Brylawski, "A decomposition for combinatorial geometries", *Trans. Amer. Math. Soc.* 171
  (1972), 235--282. doi:10.1090/s0002-9947-1972-0309764-6
-/

public section

open Set
open scoped Graph Matroid Sym2

universe u v

private lemma bijOn_ncard_eq {α β : Type*} {f : α → β} {s : Set α} {t : Set β}
    (h : BijOn f s t) : s.ncard = t.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr h.equiv

private lemma ncard_add_ncard_sdiff_eq {α : Type*} {s t : Set α} (hst : s ⊆ t) (ht : t.Finite) :
    s.ncard + (t \ s).ncard = t.ncard := by
  rw [← ncard_union_eq disjoint_sdiff_right (ht.subset hst) ht.sdiff, union_sdiff_cancel hst]

/-! ## Part 1. Matroid Natural Girth, Circuit Counts, and Extremal Hyperplanes -/

namespace PaperLib.Matroid

open _root_.Matroid

/-! ### Natural-Number Girth and Simplicity Characterizations -/

section NatGirth

variable {α β : Type*} {M : Matroid α} {P : Matroid β} {C : Set α}

/-- The natural-number girth `natGirth M : ℕ` of `M`, equal to `M.girth.toNat`. -/
noncomputable def natGirth (M : Matroid α) : ℕ := M.girth.toNat

/-- Unfolded definition of `PaperLib.Matroid.natGirth`. -/
lemma natGirth_def (M : Matroid α) : natGirth M = M.girth.toNat := by rfl

/-- Bundled matroid isomorphisms preserve natural-number girth. -/
theorem Iso.natGirth_eq (e : M.Iso P) : natGirth M = natGirth P := by
  rw [natGirth_def, natGirth_def, e.girth_eq]

/-- Propositional matroid isomorphism (`IsIso`) preserves natural-number girth. -/
theorem IsIso.natGirth_eq (h : M.IsIso P) : natGirth M = natGirth P :=
  let ⟨e⟩ := h; Iso.natGirth_eq e

/-- Casting `natGirth M` to `ℕ∞` never exceeds `M.girth`. -/
lemma natCast_natGirth_le_girth (M : Matroid α) : (natGirth M : ℕ∞) ≤ M.girth :=
  ENat.natCast_toNat_le_self M.girth

/-- The natural-number girth of `M` vanishes if and only if `M.girth = ⊤`. -/
@[simp, grind =]
theorem natGirth_eq_zero_iff : natGirth M = 0 ↔ M.girth = ⊤ := by
  rw [natGirth_def, ENat.toNat_eq_zero]
  refine ⟨fun h ↦ h.resolve_left fun h0 ↦ ?_, Or.inr⟩
  have h1 := M.one_le_girth
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- In a finitary matroid, `natGirth M = 0` if and only if `M.E` is independent. -/
theorem natGirth_eq_zero_iff_indep_ground [M.Finitary] : natGirth M = 0 ↔ M.Indep M.E :=
  natGirth_eq_zero_iff.trans girth_eq_top_iff_indep_ground

/-- Exact natural-number girth of `unif r n`: `r + 1` when `r < n`, and `0` when `n ≤ r`. -/
@[simp]
theorem unif_natGirth_eq (r n : ℕ) :
    natGirth (unif r n) = if r < n then r + 1 else 0 := by
  rw [natGirth_def, unif_girth_eq]
  split_ifs
  · exact ENat.toNat_natCast (r + 1)
  · rfl

/-- Unconditional extended-girth characterization of loopless matroids: `M` is loopless if and only
if `2 ≤ M.girth`. -/
theorem loopless_iff_two_le_girth : M.Loopless ↔ 2 ≤ M.girth := by
  refine ⟨fun _ ↦ two_le_girth_of_loopless, fun h ↦ loopless_iff_forall_not_isLoop.mpr ?_⟩
  intro e _ he
  have hle : M.girth ≤ 1 := by
    simpa only [encard_singleton] using girth_le_of_isCircuit he.isCircuit
  exact absurd (h.trans hle) (by decide)

/-- Unconditional extended-girth characterization of simple matroids: `M` is simple if and only if
`3 ≤ M.girth`. -/
theorem simple_iff_three_le_girth : M.Simple ↔ 3 ≤ M.girth := by
  refine ⟨fun _ ↦ three_le_girth_of_simple, fun h ↦ ?_⟩
  have hL : M.Loopless := loopless_iff_two_le_girth.mpr ((by decide : (2 : ℕ∞) ≤ 3).trans h)
  refine simple_iff_loopless_and_forall_pair_indep.mpr ⟨hL, fun e f he hf ↦ ?_⟩
  obtain rfl | hne := eq_or_ne e f
  · rw [pair_eq_singleton]
    exact (M.isNonloop_of_loopless he).indep
  · by_contra hnot
    have hdep : M.Dep {e, f} := dep_iff.mpr ⟨hnot, pair_subset he hf⟩
    have hC : M.IsCircuit {e, f} := by
      rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
      refine ⟨hdep, fun x hx ↦ ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · have hs : ({x, f} : Set α) \ {x} = {f} := by
          ext z; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; grind
        rw [hs]; exact (M.isNonloop_of_loopless hf).indep
      · have hs : ({e, x} : Set α) \ {x} = {e} := by
          ext z; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; grind
        rw [hs]; exact (M.isNonloop_of_loopless he).indep
    have hle : M.girth ≤ 2 := by simpa only [encard_pair hne] using girth_le_of_isCircuit hC
    exact absurd (h.trans hle) (by decide)

/-- Whenever `M.girth < ⊤`, casting `natGirth M` to `ℕ∞` recovers `M.girth`. -/
theorem cast_natGirth_eq_girth_of_lt_top (h : M.girth < ⊤) : (natGirth M : ℕ∞) = M.girth := by
  rw [natGirth_def, ENat.natCast_toNat h.ne]

/-- Whenever `M.girth < ⊤`, there exists a finite circuit `C` of `M` achieving
`C.ncard = natGirth M`. -/
theorem exists_isCircuit_ncard_eq_natGirth_of_lt_top (h : M.girth < ⊤) :
    ∃ C, M.IsCircuit C ∧ C.Finite ∧ C.ncard = natGirth M := by
  obtain ⟨C, hC, hCfin, hCenc⟩ := exists_isCircuit_encard_eq_girth h
  exact ⟨C, hC, hCfin, by rw [ncard_def, hCenc, natGirth_def]⟩

/-- In a finitary matroid `M`, every circuit `C` has cardinality at least `natGirth M`. -/
theorem natGirth_le_ncard_of_isCircuit [M.Finitary] (hC : M.IsCircuit C) :
    natGirth M ≤ C.ncard := by
  rw [natGirth_def, ncard_def]
  exact ENat.toNat_le_toNat (girth_le_of_isCircuit hC) hC.finite.encard_lt_top.ne

/-- If a finite matroid `M` satisfies `M.rank < M.E.ncard`, then `M.girth < ⊤`. -/
theorem girth_lt_top_of_rank_lt_ncard [M.Finite] (hr : M.rank < M.E.ncard) : M.girth < ⊤ := by
  rw [lt_top_iff_ne_top, Ne, girth_eq_top_iff_indep_ground]
  intro hI
  exact hr.ne (by rw [← rk_ground, hI.rk_eq_ncard])

/-- If a finite matroid `M` satisfies `M.rank < M.E.ncard`, then `(natGirth M : ℕ∞) = M.girth`. -/
theorem cast_natGirth_eq_girth [M.Finite] (hr : M.rank < M.E.ncard) :
    (natGirth M : ℕ∞) = M.girth :=
  cast_natGirth_eq_girth_of_lt_top (girth_lt_top_of_rank_lt_ncard hr)

/-- If a finite matroid `M` satisfies `M.rank < M.E.ncard`, there exists a circuit `C` of `M`
achieving `C.ncard = natGirth M`. -/
theorem exists_isCircuit_ncard_eq_natGirth [M.Finite] (hr : M.rank < M.E.ncard) :
    ∃ C, M.IsCircuit C ∧ C.ncard = natGirth M := by
  obtain ⟨C, hC, -, hcard⟩ :=
    exists_isCircuit_ncard_eq_natGirth_of_lt_top (girth_lt_top_of_rank_lt_ncard hr)
  exact ⟨C, hC, hcard⟩

/-- If a finite matroid `M` satisfies `M.rank < M.E.ncard`, then `1 ≤ natGirth M`. -/
theorem one_le_natGirth_of_rank_lt_ncard [M.Finite] (hr : M.rank < M.E.ncard) :
    1 ≤ natGirth M :=
  Nat.one_le_cast.mp ((cast_natGirth_eq_girth hr).symm ▸ M.one_le_girth)

/-- If a finite matroid `M` satisfies `M.rank < M.E.ncard`, then `natGirth M ≤ M.rank + 1`. -/
theorem natGirth_le_rank_add_one_of_rank_lt_ncard [M.Finite] (hr : M.rank < M.E.ncard) :
    natGirth M ≤ M.rank + 1 := by
  obtain ⟨C, hC, hCcard⟩ := exists_isCircuit_ncard_eq_natGirth hr
  obtain ⟨e, heC⟩ := hC.nonempty
  have hB : M.IsBasis (C \ {e}) C := hC.sdiff_singleton_isBasis heC
  have hfin : C.Finite := M.set_finite C hC.subset_ground
  have hins := ncard_insert_of_notMem (by simp : e ∉ C \ {e}) hfin.sdiff
  rw [insert_sdiff_singleton, insert_eq_of_mem heC] at hins
  have hrk : M.rk C ≤ M.rank := M.rk_le_rank C
  rw [hB.rk_eq_ncard] at hrk
  omega

/-- If a simple finite matroid `M` satisfies `M.rank < M.E.ncard`, then `3 ≤ natGirth M`. -/
theorem three_le_natGirth_of_simple_of_rank_lt_ncard [M.Finite] [M.Simple]
    (hr : M.rank < M.E.ncard) : 3 ≤ natGirth M := by
  have h3 : ((3 : ℕ) : ℕ∞) ≤ (natGirth M : ℕ∞) :=
    (cast_natGirth_eq_girth hr).symm ▸ three_le_girth_of_simple
  exact Nat.cast_le.mp h3

end NatGirth

/-! ### Fixed-Cardinality Circuit Counts -/

section CircuitCount

variable {α β : Type*} {M : Matroid α} {P : Matroid β} {k : ℕ}

/-- The number `circuitCount M k` of `k`-element circuits of a matroid `M`. -/
noncomputable def circuitCount (M : Matroid α) (k : ℕ) : ℕ :=
  {C : Set α | M.IsCircuit C ∧ C.ncard = k}.ncard

/-- Unfolded definition of `PaperLib.Matroid.circuitCount`. -/
lemma circuitCount_def (M : Matroid α) (k : ℕ) :
    circuitCount M k = {C : Set α | M.IsCircuit C ∧ C.ncard = k}.ncard := by rfl

/-- Bundled matroid isomorphisms preserve `k`-circuit counts for every `k : ℕ`. -/
theorem Iso.circuitCount_eq (e : M.Iso P) (k : ℕ) : circuitCount M k = circuitCount P k := by
  refine bijOn_ncard_eq ⟨fun C ⟨hC, hcard⟩ ↦ ⟨(e.isCircuit_image_iff hC.subset_ground).mpr hC,
      by rw [e.ncard_image hC.subset_ground, hcard]⟩,
    fun C₁ ⟨hC₁, _⟩ C₂ ⟨hC₂, _⟩ hEq ↦ by
      rw [← e.symm_image_image hC₁.subset_ground, hEq, e.symm_image_image hC₂.subset_ground],
    fun D ⟨hD, hcard⟩ ↦ ⟨e.symm.image D,
      ⟨(e.symm.isCircuit_image_iff hD.subset_ground).mpr hD,
        by rw [e.symm.ncard_image hD.subset_ground, hcard]⟩,
      e.image_symm_image hD.subset_ground⟩⟩

/-- Propositional matroid isomorphism (`IsIso`) preserves `k`-circuit counts for every `k : ℕ`. -/
theorem IsIso.circuitCount_eq (h : M.IsIso P) (k : ℕ) : circuitCount M k = circuitCount P k :=
  let ⟨e⟩ := h; Iso.circuitCount_eq e k

/-- A finitary matroid has no circuits of `ncard` zero. -/
@[simp]
theorem circuitCount_zero [M.Finitary] : circuitCount M 0 = 0 := by
  have hemp : {C : Set α | M.IsCircuit C ∧ C.ncard = 0} = ∅ :=
    eq_empty_of_forall_notMem fun C ⟨hC, h0⟩ ↦ ((ncard_pos hC.finite).mpr hC.nonempty).ne' h0
  rw [circuitCount_def, hemp, ncard_empty]

/-- In a finitary matroid `M`, there are no circuits of cardinality strictly below `natGirth M`. -/
theorem circuitCount_eq_zero_of_lt_natGirth [M.Finitary] (hk : k < natGirth M) :
    circuitCount M k = 0 := by
  have hemp : {C : Set α | M.IsCircuit C ∧ C.ncard = k} = ∅ :=
    eq_empty_of_forall_notMem fun C ⟨hC, hcard⟩ ↦ by
      have hle := natGirth_le_ncard_of_isCircuit hC; omega
  rw [circuitCount_def, hemp, ncard_empty]

/-- If a finite matroid `M` satisfies `M.rank < M.E.ncard`, then
`1 ≤ circuitCount M (natGirth M)`. -/
theorem one_le_circuitCount_natGirth [M.Finite] (hr : M.rank < M.E.ncard) :
    1 ≤ circuitCount M (natGirth M) := by
  rw [circuitCount_def]
  have hfin : {C : Set α | M.IsCircuit C ∧ C.ncard = natGirth M}.Finite :=
    M.ground_finite.powerset.subset fun _ hC ↦ hC.1.subset_ground
  exact (ncard_pos hfin).mpr (exists_isCircuit_ncard_eq_natGirth hr)

end CircuitCount

/-! ### Extremal Hyperplane Cardinality, Hyperplane Counts, and Whitney Duality -/

section Hyperplanes

variable {α β : Type*} {M : Matroid α} {P : Matroid β} {H : Set α}

/-- The maximum cardinality `maxHyperplaneCard M : ℕ` of a hyperplane of `M`, defined as
`sSup (Set.ncard '' {H : Set α | M.IsHyperplane H})` (`0` when `M` has no hyperplanes). -/
noncomputable def maxHyperplaneCard (M : Matroid α) : ℕ :=
  sSup (Set.ncard '' {H : Set α | M.IsHyperplane H})

/-- The number `hyperplaneCount M k` of `k`-element hyperplanes of a matroid `M`. -/
noncomputable def hyperplaneCount (M : Matroid α) (k : ℕ) : ℕ :=
  {H : Set α | M.IsHyperplane H ∧ H.ncard = k}.ncard

/-- Unfolded definition of `PaperLib.Matroid.maxHyperplaneCard`. -/
lemma maxHyperplaneCard_def (M : Matroid α) :
    maxHyperplaneCard M = sSup (Set.ncard '' {H : Set α | M.IsHyperplane H}) := by rfl

/-- Unfolded definition of `PaperLib.Matroid.hyperplaneCount`. -/
lemma hyperplaneCount_def (M : Matroid α) (k : ℕ) :
    hyperplaneCount M k = {H : Set α | M.IsHyperplane H ∧ H.ncard = k}.ncard := by rfl

/-- Bundled matroid isomorphisms preserve and reflect hyperplanes contained in the ground set. -/
theorem Iso.isHyperplane_image_iff (e : M.Iso P) (hH : H ⊆ M.E) :
    P.IsHyperplane (e.image H) ↔ M.IsHyperplane H := by
  rw [isHyperplane_iff_compl_isCocircuit, isHyperplane_iff_compl_isCocircuit,
    and_iff_left (e.image_subset_ground H), and_iff_left hH, ← e.image_ground, ← e.image_sdiff]
  exact e.dual.isCircuit_image_iff (sdiff_subset : M.E \ H ⊆ M✶.E)

/-- Bundled matroid isomorphisms preserve `maxHyperplaneCard`. -/
theorem Iso.maxHyperplaneCard_eq (e : M.Iso P) :
    maxHyperplaneCard M = maxHyperplaneCard P := by
  rw [maxHyperplaneCard_def, maxHyperplaneCard_def]
  congr 1; ext k; simp only [mem_image, mem_ofPred_eq]
  refine ⟨fun ⟨H, hH, hcard⟩ ↦ ⟨e.image H, (Iso.isHyperplane_image_iff e hH.subset_ground).mpr hH,
      by rw [e.ncard_image hH.subset_ground, hcard]⟩,
    fun ⟨K, hK, hcard⟩ ↦ ⟨e.symm.image K,
      (Iso.isHyperplane_image_iff e.symm hK.subset_ground).mpr hK,
      by rw [e.symm.ncard_image hK.subset_ground, hcard]⟩⟩

/-- Propositional matroid isomorphism (`IsIso`) preserves `maxHyperplaneCard`. -/
theorem IsIso.maxHyperplaneCard_eq (h : M.IsIso P) :
    maxHyperplaneCard M = maxHyperplaneCard P := let ⟨e⟩ := h; Iso.maxHyperplaneCard_eq e

/-- Bundled matroid isomorphisms preserve `k`-hyperplane counts for every `k : ℕ`. -/
theorem Iso.hyperplaneCount_eq (e : M.Iso P) (k : ℕ) :
    hyperplaneCount M k = hyperplaneCount P k := by
  refine bijOn_ncard_eq ⟨fun H ⟨hH, hcard⟩ ↦
      ⟨(Iso.isHyperplane_image_iff e hH.subset_ground).mpr hH,
        by rw [e.ncard_image hH.subset_ground, hcard]⟩,
    fun H₁ ⟨hH₁, _⟩ H₂ ⟨hH₂, _⟩ hEq ↦ by
      rw [← e.symm_image_image hH₁.subset_ground, hEq, e.symm_image_image hH₂.subset_ground],
    fun K ⟨hK, hcard⟩ ↦ ⟨e.symm.image K,
      ⟨(Iso.isHyperplane_image_iff e.symm hK.subset_ground).mpr hK,
        by rw [e.symm.ncard_image hK.subset_ground, hcard]⟩,
      e.image_symm_image hK.subset_ground⟩⟩

/-- Propositional matroid isomorphism (`IsIso`) preserves `k`-hyperplane counts. -/
theorem IsIso.hyperplaneCount_eq (h : M.IsIso P) (k : ℕ) :
    hyperplaneCount M k = hyperplaneCount P k := let ⟨e⟩ := h; Iso.hyperplaneCount_eq e k

/-- Every finite-rank matroid of rank at least `1` possesses at least one hyperplane. -/
theorem exists_isHyperplane_of_one_le_rank [RankFinite M] (hr₁ : 1 ≤ M.rank) :
    ∃ H, M.IsHyperplane H := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBcard : B.ncard = M.rank := hB.ncard_eq_rank
  have hBfin : B.Finite := finite_of_ncard_pos (by omega)
  obtain ⟨e, heB⟩ := nonempty_of_ncard_ne_zero (s := B) (by omega)
  refine ⟨M.closure (B \ {e}), isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨M.isFlat_closure _, ?_⟩⟩
  rw [rk_closure_eq, (hB.indep.subset sdiff_subset).rk_eq_ncard]
  have hins := ncard_insert_of_notMem (by simp : e ∉ B \ {e}) hBfin.sdiff
  rw [insert_sdiff_singleton, insert_eq_of_mem heB, hBcard] at hins
  omega

private lemma bddAbove_ncard_isHyperplane [M.Finite] :
    BddAbove (Set.ncard '' {H : Set α | M.IsHyperplane H}) := by
  refine ⟨M.E.ncard, ?_⟩
  rintro _ ⟨H, hH, rfl⟩
  exact ncard_le_ncard hH.subset_ground M.ground_finite

/-- In a finite matroid `M`, every hyperplane `H` has cardinality at most
`maxHyperplaneCard M`. -/
theorem ncard_le_maxHyperplaneCard_of_isHyperplane [M.Finite] (hH : M.IsHyperplane H) :
    H.ncard ≤ maxHyperplaneCard M :=
  le_csSup bddAbove_ncard_isHyperplane (mem_image_of_mem Set.ncard hH)

/-- In a finite matroid `M` of rank at least `1`, `maxHyperplaneCard M` is the greatest element of
the set of hyperplane cardinalities of `M`. -/
theorem isGreatest_maxHyperplaneCard [M.Finite] (hr₁ : 1 ≤ M.rank) :
    IsGreatest (Set.ncard '' {H : Set α | M.IsHyperplane H}) (maxHyperplaneCard M) := by
  have hne : {H : Set α | M.IsHyperplane H}.Nonempty := exists_isHyperplane_of_one_le_rank hr₁
  exact ⟨Nat.sSup_mem (hne.image Set.ncard) bddAbove_ncard_isHyperplane,
    fun _ hx ↦ le_csSup bddAbove_ncard_isHyperplane hx⟩

/-- In a finite matroid `M` of rank at least `1`, there exists a hyperplane `H` achieving
`H.ncard = maxHyperplaneCard M`. -/
theorem exists_isHyperplane_ncard_eq_maxHyperplaneCard [M.Finite] (hr₁ : 1 ≤ M.rank) :
    ∃ H, M.IsHyperplane H ∧ H.ncard = maxHyperplaneCard M := by
  simpa only [mem_image, mem_ofPred_eq] using (isGreatest_maxHyperplaneCard hr₁).1

/-- In a finite matroid `M` of rank at least `1`, `M.rank - 1 ≤ maxHyperplaneCard M`. -/
theorem rank_sub_one_le_maxHyperplaneCard [M.Finite] (hr₁ : 1 ≤ M.rank) :
    M.rank - 1 ≤ maxHyperplaneCard M := by
  obtain ⟨H, hH, hHcard⟩ := exists_isHyperplane_ncard_eq_maxHyperplaneCard hr₁
  have hrk : M.rk H + 1 = M.rank := (isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
  have hle : M.rk H ≤ H.ncard := rk_le_ncard (M.set_finite H hH.subset_ground)
  omega

/-- In a finite matroid `M` of rank at least `1`, `maxHyperplaneCard M ≤ M.E.ncard - 1`. -/
theorem maxHyperplaneCard_le_ncard_sub_one [M.Finite] (hr₁ : 1 ≤ M.rank) :
    maxHyperplaneCard M ≤ M.E.ncard - 1 := by
  obtain ⟨H, hH, hHcard⟩ := exists_isHyperplane_ncard_eq_maxHyperplaneCard hr₁
  have hlt : H.ncard < M.E.ncard := ncard_lt_ncard hH.ssubset_ground M.ground_finite
  omega

/-- In a finite matroid `M` of rank at least `1`, `1 ≤ hyperplaneCount M (maxHyperplaneCard M)`. -/
theorem one_le_hyperplaneCount_maxHyperplaneCard [M.Finite] (hr₁ : 1 ≤ M.rank) :
    1 ≤ hyperplaneCount M (maxHyperplaneCard M) := by
  rw [hyperplaneCount_def]
  have hfin : {H : Set α | M.IsHyperplane H ∧ H.ncard = maxHyperplaneCard M}.Finite :=
    M.ground_finite.powerset.subset fun _ hH ↦ hH.1.subset_ground
  exact (ncard_pos hfin).mpr (exists_isHyperplane_ncard_eq_maxHyperplaneCard hr₁)

/-- Unconditional complementation bijection `H ↦ M.E \ H` between the hyperplanes of `M` and the
circuits of the dual matroid `M✶`. -/
theorem bijOn_sdiff_isHyperplane_dual_isCircuit (M : Matroid α) :
    BijOn (fun H : Set α ↦ M.E \ H) {H : Set α | M.IsHyperplane H}
      {C : Set α | M✶.IsCircuit C} := by
  refine ⟨fun H hH ↦ (isHyperplane_iff_compl_isCocircuit.mp hH).1,
    fun H₁ hH₁ H₂ hH₂ hEq ↦ ?_, fun C hC ↦ ?_⟩
  · dsimp only at hEq
    rw [← sdiff_sdiff_cancel_left hH₁.subset_ground, hEq, sdiff_sdiff_cancel_left hH₂.subset_ground]
  · exact ⟨M.E \ C, (isCocircuit_iff_compl_isHyperplane.mp hC).1,
      sdiff_sdiff_cancel_left hC.subset_ground⟩

/-- On a finite matroid `M` and `k ≤ M.E.ncard`, complementation `H ↦ M.E \ H` restricts to a
bijection between `k`-element hyperplanes of `M` and `(M.E.ncard - k)`-element circuits of `M✶`. -/
theorem bijOn_sdiff_isHyperplane_dual_isCircuit_ncard [M.Finite] (k : ℕ) (hk : k ≤ M.E.ncard) :
    BijOn (fun H : Set α ↦ M.E \ H) {H : Set α | M.IsHyperplane H ∧ H.ncard = k}
      {C : Set α | M✶.IsCircuit C ∧ C.ncard = M.E.ncard - k} := by
  refine ⟨fun H ⟨hH, hcard⟩ ↦ ⟨(isHyperplane_iff_compl_isCocircuit.mp hH).1, ?_⟩,
    fun H₁ ⟨hH₁, _⟩ H₂ ⟨hH₂, _⟩ hEq ↦
      (bijOn_sdiff_isHyperplane_dual_isCircuit M).injOn hH₁ hH₂ hEq,
    fun C ⟨hC, hcard⟩ ↦ ?_⟩
  · have hsum := ncard_add_ncard_sdiff_eq hH.subset_ground M.ground_finite
    dsimp only; omega
  · have hCE : C ⊆ M.E := hC.subset_ground
    have hsum := ncard_add_ncard_sdiff_eq hCE M.ground_finite
    exact ⟨M.E \ C, ⟨(isCocircuit_iff_compl_isHyperplane.mp hC).1, by omega⟩,
      sdiff_sdiff_cancel_left hCE⟩

/-- On a finite matroid `M` and `k ≤ M.E.ncard`, the number of `k`-element hyperplanes of `M`
equals the number of `(M.E.ncard - k)`-element circuits of `M✶`. -/
theorem hyperplaneCount_eq_dual_circuitCount [M.Finite] (k : ℕ) (hk : k ≤ M.E.ncard) :
    hyperplaneCount M k = circuitCount M✶ (M.E.ncard - k) :=
  bijOn_ncard_eq (bijOn_sdiff_isHyperplane_dual_isCircuit_ncard k hk)

/-- On a finite matroid `M`, if `1 ≤ M.rank` and `M.rank ≤ M.E.ncard - 1`, then the dual rank also
satisfies `1 ≤ M✶.rank ∧ M✶.rank ≤ M.E.ncard - 1`. -/
theorem one_le_dual_rank_and_le_ncard_sub_one [M.Finite] (hr₁ : 1 ≤ M.rank)
    (hr₂ : M.rank ≤ M.E.ncard - 1) :
    1 ≤ M✶.rank ∧ M✶.rank ≤ M.E.ncard - 1 := by
  have hsum := M.rank_add_dual_rank
  omega

/-- **Hyperplane--Girth Duality**: for every finite matroid `M` of rank at least `1`,
`maxHyperplaneCard M + natGirth M✶ = M.E.ncard`. -/
theorem maxHyperplaneCard_add_dual_natGirth [M.Finite] (hr₁ : 1 ≤ M.rank) :
    maxHyperplaneCard M + natGirth M✶ = M.E.ncard := by
  have hsum_rk := M.rank_add_dual_rank
  have hr_dual : M✶.rank < M✶.E.ncard := by rw [dual_ground]; omega
  obtain ⟨H, hH, hHcard⟩ := exists_isHyperplane_ncard_eq_maxHyperplaneCard hr₁
  have hle₁ : natGirth M✶ ≤ (M.E \ H).ncard :=
    natGirth_le_ncard_of_isCircuit (isHyperplane_iff_compl_isCocircuit.mp hH).1
  have hsum₁ := ncard_add_ncard_sdiff_eq hH.subset_ground M.ground_finite
  obtain ⟨C, hC, hCcard⟩ := exists_isCircuit_ncard_eq_natGirth hr_dual
  have hCE : C ⊆ M.E := hC.subset_ground
  have hle₂ : (M.E \ C).ncard ≤ maxHyperplaneCard M :=
    ncard_le_maxHyperplaneCard_of_isHyperplane (isCocircuit_iff_compl_isHyperplane.mp hC).1
  have hsum₂ := ncard_add_ncard_sdiff_eq hCE M.ground_finite
  omega

/-- For every finite matroid `M` of rank at least `1`, the number of maximum-cardinality
hyperplanes of `M` equals the number of minimum-cardinality circuits of `M✶`. -/
theorem hyperplaneCount_maxHyperplaneCard_eq_dual_circuitCount [M.Finite] (hr₁ : 1 ≤ M.rank) :
    hyperplaneCount M (maxHyperplaneCard M) = circuitCount M✶ (natGirth M✶) := by
  have hsum := maxHyperplaneCard_add_dual_natGirth hr₁
  rw [hyperplaneCount_eq_dual_circuitCount (maxHyperplaneCard M) (by omega),
    show M.E.ncard - maxHyperplaneCard M = natGirth M✶ by omega]

/-- For every finite matroid `M` of rank at least `1`, `M✶` is simple if and only if
`(maxHyperplaneCard M : ℤ) ≤ (M.E.ncard : ℤ) - 3`. -/
theorem dual_simple_iff_maxHyperplaneCard_le [M.Finite] (hr₁ : 1 ≤ M.rank) :
    M✶.Simple ↔ (maxHyperplaneCard M : ℤ) ≤ (M.E.ncard : ℤ) - 3 := by
  have hsum_rk := M.rank_add_dual_rank
  have hr_dual : M✶.rank < M✶.E.ncard := by rw [dual_ground]; omega
  have hsum := maxHyperplaneCard_add_dual_natGirth hr₁
  rw [simple_iff_three_le_girth, ← cast_natGirth_eq_girth hr_dual,
    show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, Nat.cast_le]
  omega

/-- Sharpness witness for `hr₁ : 1 ≤ M.rank` in `maxHyperplaneCard_add_dual_natGirth`: the rank-`0`
matroid `unif 0 1` has no hyperplanes while its dual `unif 1 1` has no circuits, so
`maxHyperplaneCard + dual.natGirth = 0 ≠ 1`. -/
theorem unif_zero_one_maxHyperplaneCard_add_dual_natGirth_ne :
    maxHyperplaneCard (unif 0 1) + natGirth (unif 0 1)✶ ≠ (unif 0 1).E.ncard := by
  have hnoH : {H : Set (Fin 1) | (unif 0 1).IsHyperplane H} = ∅ :=
    eq_empty_of_forall_notMem fun H hH ↦ by
      have hrk := (isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
      rw [unif_rank_eq] at hrk
      omega
  have hmax : maxHyperplaneCard (unif 0 1) = 0 := by simp [maxHyperplaneCard_def, hnoH]
  have hd : natGirth (unif 0 1)✶ = 0 := by
    rw [unif_dual_eq (Nat.zero_le 1), unif_natGirth_eq]; simp
  have hE : (unif 0 1).E.ncard = 1 := by simp [unif_ground]
  omega

end Hyperplanes

end PaperLib.Matroid

/-! ## Part 2. Multigraph Girth, Cycle Subgraphs, Simplicity, and Minimum Edge-Cut Duality -/

namespace PaperLib.Graph

open _root_.Graph

/-! ### Multigraph Extended Girth, Natural Girth, Cycle Subgraphs, and Cut Counts -/

section GirthAndCycles

variable {α : Type u} {β : Type v} {G H H₁ H₂ : Graph α β} {n : ℕ∞}

/-- The extended girth `egirth G : ℕ∞` of a multigraph `G`: the infimum of `(w.length : ℕ∞)` over
all cycle walks `w` in `G` (`⊤` when `G` is a forest). -/
noncomputable def egirth (G : Graph α β) : ℕ∞ :=
  ⨅ (u : α) (w : G.Walk u u) (_ : w.IsCycle), (w.length : ℕ∞)

/-- The natural-number girth `girth G : ℕ` of a multigraph `G`, defined as `(egirth G).toNat`. -/
noncomputable def girth (G : Graph α β) : ℕ := (egirth G).toNat

/-- A multigraph `H` is a *cycle subgraph* of `G` if `H = G.walkGraph w` for some cycle walk
`w : G.Walk u u` based at an actual vertex `u ∈ V(G)`. -/
def IsCycleSubgraph (G H : Graph α β) : Prop :=
  ∃ u ∈ V(G), ∃ w : G.Walk u u, w.IsCycle ∧ G.walkGraph w = H

/-- The number `cycleCount G k` of cycle subgraphs of `G` having `k` edges. -/
noncomputable def cycleCount (G : Graph α β) (k : ℕ) : ℕ :=
  {H : Graph α β | IsCycleSubgraph G H ∧ E(H).ncard = k}.ncard

/-- The number `edgeCutCount G k` of `k`-element edge cuts of `G`. -/
noncomputable def edgeCutCount (G : Graph α β) (k : ℕ) : ℕ :=
  {F : Set β | G.IsEdgeCut F ∧ F.ncard = k}.ncard

/-- Unfolded definition of `PaperLib.Graph.egirth`. -/
theorem egirth_def (G : Graph α β) :
    egirth G = ⨅ (u : α) (w : G.Walk u u) (_ : w.IsCycle), (w.length : ℕ∞) := by rfl

/-- Unfolded definition of `PaperLib.Graph.girth`. -/
theorem girth_def (G : Graph α β) : girth G = (egirth G).toNat := by rfl

/-- Unfolded definition of `PaperLib.Graph.IsCycleSubgraph`. -/
theorem isCycleSubgraph_def (G H : Graph α β) :
    IsCycleSubgraph G H = (∃ u ∈ V(G), ∃ w : G.Walk u u, w.IsCycle ∧ G.walkGraph w = H) := by rfl

/-- Unfolded definition of `PaperLib.Graph.cycleCount`. -/
theorem cycleCount_def (G : Graph α β) (k : ℕ) :
    cycleCount G k = {H : Graph α β | IsCycleSubgraph G H ∧ E(H).ncard = k}.ncard := by rfl

/-- Unfolded definition of `PaperLib.Graph.edgeCutCount`. -/
theorem edgeCutCount_def (G : Graph α β) (k : ℕ) :
    edgeCutCount G k = {F : Set β | G.IsEdgeCut F ∧ F.ncard = k}.ncard := by rfl

/-- Lower-bound characterization of `PaperLib.Graph.egirth`. -/
theorem le_egirth_iff :
    n ≤ egirth G ↔ ∀ (u : α) (w : G.Walk u u), w.IsCycle → n ≤ (w.length : ℕ∞) := by
  simp [egirth_def]

/-- Every cycle walk `w` in `G` has length at least `egirth G`. -/
theorem Walk.IsCycle.egirth_le_length {u : α} {w : G.Walk u u} (hw : w.IsCycle) :
    egirth G ≤ (w.length : ℕ∞) :=
  le_egirth_iff.mp le_rfl u w hw

/-- Every cycle walk `w` in `G` has natural-number length at least `girth G`. -/
theorem Walk.IsCycle.girth_le_length {u : α} {w : G.Walk u u} (hw : w.IsCycle) :
    girth G ≤ w.length := by
  rw [girth_def, ← ENat.toNat_natCast w.length]
  exact ENat.toNat_le_toNat (Walk.IsCycle.egirth_le_length hw) (ENat.natCast_ne_top w.length)

/-- Every multigraph has extended girth at least `1`. -/
theorem one_le_egirth (G : Graph α β) : 1 ≤ egirth G :=
  le_egirth_iff.mpr fun _ _ hw ↦ Nat.one_le_cast.mpr <|
    Nat.one_le_iff_ne_zero.mpr fun hz ↦ hw.not_nil (Walk.length_eq_zero_iff.mp hz)

/-- A multigraph `G` has extended girth `⊤` if and only if `G` is a forest. -/
@[simp, grind =]
theorem egirth_eq_top_iff_isForest : egirth G = ⊤ ↔ G.IsForest := by
  simp [egirth_def, isForest_def]

/-- A multigraph `G` has natural-number girth `0` if and only if `G` is a forest. -/
@[simp, grind =]
theorem girth_eq_zero_iff_isForest : girth G = 0 ↔ G.IsForest := by
  rw [girth_def, ENat.toNat_eq_zero, ← egirth_eq_top_iff_isForest]
  refine ⟨fun h ↦ h.resolve_left fun h0 ↦ ?_, Or.inr⟩
  have h1 := one_le_egirth G
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- Characterization of `PaperLib.Graph.IsCycleSubgraph`. -/
theorem isCycleSubgraph_iff :
    IsCycleSubgraph G H ↔ ∃ u ∈ V(G), ∃ w : G.Walk u u, w.IsCycle ∧ G.walkGraph w = H := Iff.rfl

/-- Every cycle walk `w` in `G` traces a cycle subgraph `G.walkGraph w`. -/
theorem Walk.IsCycle.isCycleSubgraph_walkGraph {u : α} {w : G.Walk u u} (hw : w.IsCycle) :
    IsCycleSubgraph G (G.walkGraph w) := by
  have hpos : 0 < w.length := Nat.pos_of_ne_zero fun hz ↦ hw.not_nil (Walk.length_eq_zero_iff.mp hz)
  exact ⟨u, w.support_subset_vertexSet_of_pos hpos u w.start_mem_support, w, hw, rfl⟩

/-- Every cycle subgraph of `G` is a subgraph of `G`. -/
theorem IsCycleSubgraph.le (hH : IsCycleSubgraph G H) : H ≤ G := by
  obtain ⟨u, hu, w, -, rfl⟩ := hH
  exact w.walkGraph_le hu

private theorem mem_support_iff_exists_isLink_of_pos {x z a : α} {p : G.Walk x z}
    (hp : 0 < p.length) :
    a ∈ p.support ↔ ∃ e b, G.IsLink e a b ∧ e ∈ p.edges := by
  refine ⟨?_, fun ⟨e, b, hab, he⟩ ↦ p.mem_support_of_isLink_of_mem_edges hab he⟩
  induction p with
  | nil => simp at hp
  | @cons x y z e h r ih =>
    rw [Walk.support_cons, List.mem_cons]
    rintro (rfl | ha)
    · exact ⟨e, y, h, by simp⟩
    · cases r with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at ha
        subst ha
        exact ⟨e, x, h.symm, by simp⟩
      | cons e' h' q =>
        obtain ⟨f, b, hfb, hfr⟩ := ih (by simp) ha
        exact ⟨f, b, hfb, by rw [Walk.edges_cons]; exact List.mem_cons_of_mem e hfr⟩

/-- Two cycle subgraphs of `G` are equal if and only if they have the same edge set. -/
theorem IsCycleSubgraph.eq_iff_edgeSet_eq (h₁ : IsCycleSubgraph G H₁)
    (h₂ : IsCycleSubgraph G H₂) :
    H₁ = H₂ ↔ E(H₁) = E(H₂) := by
  refine ⟨fun h ↦ h ▸ rfl, fun hE ↦ ?_⟩
  obtain ⟨u₁, -, w₁, hw₁, rfl⟩ := h₁
  obtain ⟨u₂, -, w₂, hw₂, rfl⟩ := h₂
  have hpos₁ : 0 < w₁.length :=
    Nat.pos_of_ne_zero fun hz ↦ hw₁.not_nil (Walk.length_eq_zero_iff.mp hz)
  have hpos₂ : 0 < w₂.length :=
    Nat.pos_of_ne_zero fun hz ↦ hw₂.not_nil (Walk.length_eq_zero_iff.mp hz)
  have hedges : ∀ e, e ∈ w₁.edges ↔ e ∈ w₂.edges := fun e ↦ by
    simpa only [Walk.mem_edgeSet_walkGraph] using Set.ext_iff.mp hE e
  refine Graph.ext ?_ fun e a b ↦ ?_
  · ext a
    simp only [Walk.vertexSet_walkGraph, mem_ofPred_eq,
      mem_support_iff_exists_isLink_of_pos hpos₁, mem_support_iff_exists_isLink_of_pos hpos₂]
    exact exists_congr fun e ↦ exists_congr fun b ↦ and_congr_right fun _ ↦ hedges e
  · simp only [Walk.walkGraph_isLink, hedges]

/-- Taking the edge set `H ↦ E(H)` defines a bijection between the cycle subgraphs of `G` and the
circuits of `G.cycleMatroid`. -/
theorem bijOn_edgeSet_isCycleSubgraph_isCircuit (G : Graph α β) :
    BijOn Graph.edgeSet {H : Graph α β | IsCycleSubgraph G H}
      {C : Set β | G.cycleMatroid.IsCircuit C} := by
  refine ⟨fun H hH ↦ ?_, fun H₁ h₁ H₂ h₂ hE ↦ (h₁.eq_iff_edgeSet_eq h₂).mpr hE, fun C hC ↦ ?_⟩
  · obtain ⟨u, hu, w, hw, rfl⟩ := hH
    exact G.cycleMatroid_isCircuit_iff.mpr ⟨u, hu, w, hw, w.edgeSet_walkGraph.symm⟩
  · obtain ⟨u, hu, w, hw, rfl⟩ := G.cycleMatroid_isCircuit_iff.mp hC
    exact ⟨G.walkGraph w, ⟨u, hu, w, hw, rfl⟩, w.edgeSet_walkGraph⟩

/-- For every `k : ℕ`, taking `H ↦ E(H)` defines a bijection between the `k`-edge cycle subgraphs
of `G` and the `k`-element circuits of `G.cycleMatroid`. -/
theorem bijOn_edgeSet_isCycleSubgraph_isCircuit_ncard (G : Graph α β) (k : ℕ) :
    BijOn Graph.edgeSet {H : Graph α β | IsCycleSubgraph G H ∧ E(H).ncard = k}
      {C : Set β | G.cycleMatroid.IsCircuit C ∧ C.ncard = k} := by
  refine ⟨fun H ⟨hH, hk⟩ ↦ ⟨(bijOn_edgeSet_isCycleSubgraph_isCircuit G).mapsTo hH, hk⟩,
    fun H₁ ⟨h₁, _⟩ H₂ ⟨h₂, _⟩ hE ↦
      (bijOn_edgeSet_isCycleSubgraph_isCircuit G).injOn h₁ h₂ hE,
    fun C ⟨hC, hk⟩ ↦ ?_⟩
  obtain ⟨H, hH, hEq⟩ := (bijOn_edgeSet_isCycleSubgraph_isCircuit G).surjOn hC
  exact ⟨H, ⟨hH, hEq.symm ▸ hk⟩, hEq⟩

/-- For every multigraph `G` and `k : ℕ`, the number of `k`-edge cycle subgraphs of `G` equals
`PaperLib.Matroid.circuitCount G.cycleMatroid k`. -/
theorem cycleCount_eq_cycleMatroid_circuitCount (G : Graph α β) (k : ℕ) :
    cycleCount G k = PaperLib.Matroid.circuitCount G.cycleMatroid k :=
  bijOn_ncard_eq (bijOn_edgeSet_isCycleSubgraph_isCircuit_ncard G k)

private theorem Walk.IsTrail.encard_edges_eq_length {x y : α} {p : G.Walk x y} (hp : p.IsTrail) :
    {e : β | e ∈ p.edges}.encard = (p.length : ℕ∞) := by
  classical
  have hEq : {e : β | e ∈ p.edges} = (p.edges.toFinset : Set β) := by ext e; simp
  have hcard : p.edges.toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup ((Walk.isTrail_def p).mp hp), Walk.length_edges]
  rw [hEq, encard_coe_eq_coe_finsetCard, hcard]

/-- The extended girth of any multigraph `G` equals `G.cycleMatroid.girth`. -/
theorem egirth_eq_cycleMatroid_girth (G : Graph α β) :
    egirth G = G.cycleMatroid.girth := by
  refine le_antisymm (_root_.Matroid.le_girth_iff.mpr fun C hC ↦ ?_)
    (le_egirth_iff.mpr fun u w hw ↦ ?_)
  · obtain ⟨_, -, w, hw, rfl⟩ := G.cycleMatroid_isCircuit_iff.mp hC
    exact (Walk.IsCycle.egirth_le_length hw).trans_eq
      (Walk.IsTrail.encard_edges_eq_length hw.isTrail).symm
  · have hpos : 0 < w.length :=
      Nat.pos_of_ne_zero fun hz ↦ hw.not_nil (Walk.length_eq_zero_iff.mp hz)
    have hu : u ∈ V(G) := w.support_subset_vertexSet_of_pos hpos u w.start_mem_support
    have hC : G.cycleMatroid.IsCircuit {e | e ∈ w.edges} :=
      G.cycleMatroid_isCircuit_iff.mpr ⟨u, hu, w, hw, rfl⟩
    exact (_root_.Matroid.girth_le_of_isCircuit hC).trans_eq
      (Walk.IsTrail.encard_edges_eq_length hw.isTrail)

/-- The natural-number girth of any multigraph `G` equals
`PaperLib.Matroid.natGirth G.cycleMatroid`. -/
theorem girth_eq_cycleMatroid_natGirth (G : Graph α β) :
    girth G = PaperLib.Matroid.natGirth G.cycleMatroid := by
  rw [girth_def, PaperLib.Matroid.natGirth_def, egirth_eq_cycleMatroid_girth G]

end GirthAndCycles

/-! ### Multigraph Simplicity and Graphic Matroid Simplicity -/

section Simplicity

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- A multigraph `G` is simple if and only if `3 ≤ egirth G`. -/
theorem simple_iff_three_le_egirth : G.Simple ↔ 3 ≤ egirth G := by
  refine ⟨fun hS ↦ le_egirth_iff.mpr fun u w hw ↦ ?_, fun h3 ↦ ?_⟩
  · rcases w with _ | ⟨e₁, h₁, w₁⟩
    · exact (hw.ne_nil rfl).elim
    rcases w₁ with _ | ⟨e₂, h₂, w₂⟩
    · exact (G.not_isLoopAt e₁ u h₁).elim
    rcases w₂ with _ | ⟨e₃, h₃, w₃⟩
    · have heq : e₁ = e₂ := h₁.eq h₂.symm
      have htr := (Walk.isTrail_def _).mp hw.isTrail
      simp only [Walk.edges_cons, Walk.edges_nil, heq, List.nodup_cons, List.mem_singleton,
        not_true_eq_false, false_and] at htr
    · simp only [Walk.length_cons]
      exact Nat.ofNat_le_cast.mpr (by omega)
  · have hloop : G.Loopless := ⟨fun e x hx ↦ by
      have hx' : G.IsLink e x x := hx
      have hle : egirth G ≤ 1 := by
        simpa only [IsLink.length_toWalk, Nat.cast_one] using
          Walk.IsCycle.egirth_le_length hx'.isCycle_toWalk
      exact absurd (h3.trans hle) (by decide)⟩
    refine { toLoopless := hloop, eq_of_isLink := fun e f x y he hf ↦ ?_ }
    by_contra hef
    have hxy : x ≠ y := @IsLink.ne _ _ _ _ _ _ hloop he
    let w : G.Walk x x := Walk.cons e he hf.symm.toWalk
    have hw : w.IsCycle :=
      (Walk.cons_isCycle_iff ..).mpr ⟨hf.symm.isPath_toWalk_iff.mpr hxy.symm, by simp [hef]⟩
    have hle : egirth G ≤ 2 := by simpa [w] using Walk.IsCycle.egirth_le_length hw
    exact absurd (h3.trans hle) (by decide)

/-- The graphic matroid `G.cycleMatroid` is loopless if and only if `G` is loopless. -/
theorem cycleMatroid_loopless_iff : G.cycleMatroid.Loopless ↔ G.Loopless := by
  rw [_root_.Matroid.loopless_iff_forall_not_isLoop, Graph.loopless_iff]
  refine ⟨fun h e x hex ↦ ?_, fun h e _ he ↦ ?_⟩
  · exact h e (cycleMatroid_ground G ▸ hex.edge_mem)
      (G.cycleMatroid_isLoop_iff_exists_isLoopAt.mpr ⟨x, hex⟩)
  · obtain ⟨x, hex⟩ := G.cycleMatroid_isLoop_iff_exists_isLoopAt.mp he
    exact h e x hex

/-- When `G` is loopless, `G.cycleMatroid` is loopless. -/
instance instLooplessCycleMatroid (G : Graph α β) [G.Loopless] : G.cycleMatroid.Loopless :=
  cycleMatroid_loopless_iff.mpr ‹_›

/-- The graphic matroid `G.cycleMatroid` is simple if and only if `G` is simple. -/
theorem cycleMatroid_simple_iff : G.cycleMatroid.Simple ↔ G.Simple := by
  rw [PaperLib.Matroid.simple_iff_three_le_girth, ← egirth_eq_cycleMatroid_girth G,
    simple_iff_three_le_egirth]

/-- When `G` is a simple multigraph, `G.cycleMatroid` is simple. -/
instance instSimpleCycleMatroid (G : Graph α β) [G.Simple] : G.cycleMatroid.Simple :=
  cycleMatroid_simple_iff.mpr ‹_›

end Simplicity

/-! ### Edge Connectivity, Bond Girth, and Minimum Edge-Cut Duality -/

section EdgeConnectivityDuality

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Every connected multigraph has edge connectivity at least `1`. -/
theorem one_le_edgeConnectivity_of_connected (hconn : G.Connected) :
    1 ≤ G.edgeConnectivity := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, ← isEdgeConnected_iff_le_edgeConnectivity,
    isEdgeConnected_one]
  exact fun _ hx _ hy ↦ hconn.reachable hx hy

/-- On a multigraph with finitely many edges and `2 ≤ V(G).ncard`, `G.edgeConnectivity < ⊤`. -/
theorem edgeConnectivity_lt_top_of_two_le_ncard [Finite E(G)] (hV2 : 2 ≤ V(G).ncard) :
    G.edgeConnectivity < ⊤ := by
  rw [lt_top_iff_ne_top, Ne, edgeConnectivity_eq_top_iff]
  intro hsub
  have henc : V(G).encard ≤ 1 := encard_le_one_iff_subsingleton.mpr hsub
  have hnc : V(G).ncard ≤ 1 := by
    rw [ncard_def, ← ENat.toNat_one]
    exact ENat.toNat_le_toNat henc (by decide)
  omega

private theorem deleteEdges_inter_edgeSet (G : Graph α β) (F : Set β) :
    G.deleteEdges (F ∩ E(G)) = G.deleteEdges F := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [deleteEdges_isLink, mem_inter_iff]
  exact ⟨fun ⟨hxy, hnot⟩ ↦ ⟨hxy, fun heF ↦ hnot ⟨heF, hxy.edge_mem⟩⟩,
    fun ⟨hxy, heF⟩ ↦ ⟨hxy, fun ⟨h, _⟩ ↦ heF h⟩⟩

private theorem Connected.deleteEdges_connected_iff_bondMatroid_indep (hconn : G.Connected)
    {F : Set β} (hFE : F ⊆ E(G)) :
    (G.deleteEdges F).Connected ↔ G.bondMatroid.Indep F := by
  rw [connected_iff_forall_reachable, vertexSet_deleteEdges, and_iff_right hconn.nonempty,
    bondMatroid_indep_iff, and_iff_right hFE]
  refine ⟨fun h x y ↦ ⟨Reachable.mono deleteEdges_le, fun hxy ↦ h hxy.left_mem hxy.right_mem⟩,
    fun h x y hx hy ↦ h.mpr (hconn.reachable hx hy)⟩

/-- **Cographic Girth Identity for Edge Connectivity**: for every connected multigraph `G` (without
finiteness assumptions), `G.edgeConnectivity = G.bondMatroid.girth`. -/
theorem edgeConnectivity_eq_bondMatroid_girth (hconn : G.Connected) :
    G.edgeConnectivity = G.bondMatroid.girth := by
  refine ENat.eq_of_forall_natCast_le_iff fun k ↦ ?_
  rw [← isEdgeConnected_iff_le_edgeConnectivity,
    isEdgeConnected_iff_forall_connected hconn.nonempty, _root_.Matroid.le_girth_iff]
  refine ⟨fun hk B hB ↦ ?_, fun hg F hF ↦ ?_⟩
  · by_contra! hlt
    have hBE : B ⊆ E(G) := G.bondMatroid_ground ▸ hB.subset_ground
    exact hB.not_indep
      ((Connected.deleteEdges_connected_iff_bondMatroid_indep hconn hBE).mp (hk hlt))
  · rw [← deleteEdges_inter_edgeSet G F]
    have hFE : F ∩ E(G) ⊆ E(G) := inter_subset_right
    have hF' : (F ∩ E(G)).encard < (k : ℕ∞) := (encard_le_encard inter_subset_left).trans_lt hF
    rw [Connected.deleteEdges_connected_iff_bondMatroid_indep hconn hFE]
    by_contra hnotI
    have hdep : G.bondMatroid.Dep (F ∩ E(G)) :=
      _root_.Matroid.dep_iff.mpr ⟨hnotI, G.bondMatroid_ground.symm ▸ hFE⟩
    obtain ⟨B, hBF, hB⟩ := hdep.exists_isCircuit_subset
    exact hF'.not_ge ((hg hB).trans (encard_le_encard hBF))

/-- On a connected multigraph `G`,
`G.edgeConnectivity.toNat = PaperLib.Matroid.natGirth G.cycleMatroid✶`. -/
theorem edgeConnectivity_toNat_eq_dual_natGirth (hconn : G.Connected) :
    G.edgeConnectivity.toNat = PaperLib.Matroid.natGirth G.cycleMatroid✶ := by
  rw [PaperLib.Matroid.natGirth_def, ← bondMatroid_def,
    edgeConnectivity_eq_bondMatroid_girth hconn]

/-- On a connected multigraph `G` with finitely many edges and `2 ≤ V(G).ncard`,
`1 ≤ G.edgeConnectivity.toNat`. -/
theorem one_le_edgeConnectivity_toNat [Finite E(G)] (hconn : G.Connected)
    (hV2 : 2 ≤ V(G).ncard) :
    1 ≤ G.edgeConnectivity.toNat := by
  rw [← ENat.toNat_one]
  exact ENat.toNat_le_toNat (one_le_edgeConnectivity_of_connected hconn)
    (edgeConnectivity_lt_top_of_two_le_ncard hV2).ne

/-- On a connected multigraph `G` with finitely many edges and `2 ≤ V(G).ncard`, a subset `F` of
cardinality `G.edgeConnectivity.toNat` is an edge cut of `G` if and only if it is a bond of `G`. -/
theorem isEdgeCut_iff_isBond_of_ncard_eq_edgeConnectivity [Finite E(G)] (hconn : G.Connected)
    (hV2 : 2 ≤ V(G).ncard) {F : Set β} (hF : F.ncard = G.edgeConnectivity.toNat) :
    G.IsEdgeCut F ↔ G.IsBond F := by
  refine ⟨fun hcut ↦ ?_, IsBond.isEdgeCut⟩
  have h1 : 1 ≤ G.edgeConnectivity.toNat := one_le_edgeConnectivity_toNat hconn hV2
  have hFne : F.Nonempty := nonempty_of_ncard_ne_zero (by omega)
  have hFfin : F.Finite := (Set.toFinite E(G)).subset hcut.subset_edgeSet
  have hdep : G.bondMatroid.Dep F :=
    G.bondMatroid_dep_iff.mpr ⟨hcut.subset_edgeSet, F, hcut, hFne, Subset.rfl⟩
  obtain ⟨B, hBF, hB⟩ := hdep.exists_isCircuit_subset
  have hgle : PaperLib.Matroid.natGirth G.bondMatroid ≤ B.ncard :=
    PaperLib.Matroid.natGirth_le_ncard_of_isCircuit hB
  rw [bondMatroid_def, ← edgeConnectivity_toNat_eq_dual_natGirth hconn] at hgle
  have hB_eq : B = F := eq_of_subset_of_ncard_le hBF (by omega) hFfin
  exact G.bondMatroid_isCircuit_iff.mp (hB_eq ▸ hB)

/-- On a connected multigraph `G` with finitely many edges and `2 ≤ V(G).ncard`, the number of
minimum-cardinality edge cuts of `G` equals
`PaperLib.Matroid.circuitCount G.cycleMatroid✶ (PaperLib.Matroid.natGirth G.cycleMatroid✶)`. -/
theorem edgeCutCount_edgeConnectivity_eq_bondMatroid_circuitCount [Finite E(G)]
    (hconn : G.Connected) (hV2 : 2 ≤ V(G).ncard) :
    edgeCutCount G G.edgeConnectivity.toNat =
      PaperLib.Matroid.circuitCount G.cycleMatroid✶
        (PaperLib.Matroid.natGirth G.cycleMatroid✶) := by
  have heq := edgeConnectivity_toNat_eq_dual_natGirth hconn
  rw [edgeCutCount_def, PaperLib.Matroid.circuitCount_def, ← heq]
  congr 1
  ext F
  simp only [mem_ofPred_eq]
  refine and_congr_left fun hF ↦ ?_
  rw [isEdgeCut_iff_isBond_of_ncard_eq_edgeConnectivity hconn hV2 hF,
    ← G.cycleMatroid_isCocircuit_iff]

/-- On a connected multigraph `G` with finitely many actual vertices,
`G.cycleMatroid.rank = V(G).ncard - 1`. -/
theorem cycleMatroid_rank_eq_ncard_sub_one [Finite V(G)] (hconn : G.Connected) :
    G.cycleMatroid.rank = V(G).ncard - 1 := by
  rw [G.cycleMatroid_rank_eq, componentCount_eq_one_iff.mpr hconn]

/-- On a connected multigraph `G` with finitely many actual vertices and `2 ≤ V(G).ncard`,
`1 ≤ G.cycleMatroid.rank`. -/
theorem one_le_cycleMatroid_rank [Finite V(G)] (hconn : G.Connected) (hV2 : 2 ≤ V(G).ncard) :
    1 ≤ G.cycleMatroid.rank := by
  have hr := cycleMatroid_rank_eq_ncard_sub_one hconn
  omega

/-- On a connected multigraph `G` with finitely many actual vertices satisfying
`(V(G).ncard : ℤ) ≤ (E(G).ncard : ℤ) - 1`, `(G.cycleMatroid.rank : ℤ) ≤ (E(G).ncard : ℤ) - 2`. -/
theorem cycleMatroid_rank_le_ncard_sub_two [Finite V(G)] (hconn : G.Connected)
    (hVE : (V(G).ncard : ℤ) ≤ (E(G).ncard : ℤ) - 1) :
    (G.cycleMatroid.rank : ℤ) ≤ (E(G).ncard : ℤ) - 2 := by
  have hr := cycleMatroid_rank_eq_ncard_sub_one hconn
  have hVpos : 1 ≤ V(G).ncard := (ncard_pos (Set.toFinite V(G))).mpr hconn.nonempty
  omega

/-- On a connected finite multigraph `G` with `2 ≤ V(G).ncard`, the maximum hyperplane cardinality
of `G.cycleMatroid` equals `E(G).ncard - G.edgeConnectivity.toNat`. -/
theorem cycleMatroid_maxHyperplaneCard_eq [Finite V(G)] [Finite E(G)] (hconn : G.Connected)
    (hV2 : 2 ≤ V(G).ncard) :
    PaperLib.Matroid.maxHyperplaneCard G.cycleMatroid =
      E(G).ncard - G.edgeConnectivity.toNat := by
  have hr₁ : 1 ≤ G.cycleMatroid.rank := one_le_cycleMatroid_rank hconn hV2
  have hsum := PaperLib.Matroid.maxHyperplaneCard_add_dual_natGirth hr₁
  rw [cycleMatroid_ground, ← edgeConnectivity_toNat_eq_dual_natGirth hconn] at hsum
  omega

/-- On a connected finite multigraph `G` with `2 ≤ V(G).ncard`, the number of minimum-cardinality
edge cuts of `G` equals the number of maximum-cardinality hyperplanes of `G.cycleMatroid`. -/
theorem edgeCutCount_edgeConnectivity_eq_cycleMatroid_hyperplaneCount [Finite V(G)] [Finite E(G)]
    (hconn : G.Connected) (hV2 : 2 ≤ V(G).ncard) :
    edgeCutCount G G.edgeConnectivity.toNat =
      PaperLib.Matroid.hyperplaneCount G.cycleMatroid
        (PaperLib.Matroid.maxHyperplaneCard G.cycleMatroid) := by
  have hr₁ : 1 ≤ G.cycleMatroid.rank := one_le_cycleMatroid_rank hconn hV2
  rw [edgeCutCount_edgeConnectivity_eq_bondMatroid_circuitCount hconn hV2,
    PaperLib.Matroid.hyperplaneCount_maxHyperplaneCard_eq_dual_circuitCount hr₁]

end EdgeConnectivityDuality

/-! ### Simple-Graph Bridges and Non-Vacuity Benchmarks -/

section OfSimpleGraph

variable {V : Type u}

/-- The extended girth of `Graph.ofSimpleGraph H` agrees with Mathlib's `H.egirth`. -/
@[simp, grind =]
theorem ofSimpleGraph_egirth (H : SimpleGraph V) :
    egirth (Graph.ofSimpleGraph H) = H.egirth := by
  refine le_antisymm (SimpleGraph.le_egirth.mpr fun _ w hw ↦ ?_)
    (le_egirth_iff.mpr fun _ w hw ↦ ?_)
  · exact (Walk.IsCycle.egirth_le_length ((SimpleGraph.Walk.isCycle_toGraph_iff w).mpr hw)).trans_eq
      (by simp)
  · exact ((Walk.isCycle_toSimpleGraph_iff w).mpr hw).egirth_le_length.trans_eq (by simp)

/-- The natural-number girth of `Graph.ofSimpleGraph H` agrees with Mathlib's `H.girth`. -/
@[simp, grind =]
theorem ofSimpleGraph_girth (H : SimpleGraph V) : girth (Graph.ofSimpleGraph H) = H.girth := by
  rw [girth_def, SimpleGraph.girth, ofSimpleGraph_egirth]

/-- Non-vacuity benchmark on `Fin 3`: `Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))` is simple
with graphic natural-number girth `3`. -/
theorem ofSimpleGraph_top_fin_three_girth :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).Simple ∧
      PaperLib.Matroid.natGirth
        (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).cycleMatroid = 3 :=
  ⟨inferInstance, by
    rw [← girth_eq_cycleMatroid_natGirth, ofSimpleGraph_girth]
    exact SimpleGraph.girth_top (by simp)⟩

/-- Non-simple parallel-edge benchmark on `Bool`: the two-edge banana multigraph is connected and
loopless (`G.cycleMatroid.Loopless`) with `girth G = 2` and `G.edgeConnectivity.toNat = 2`, while
`¬ G.cycleMatroid.Simple`. -/
theorem banana_bool_girth_and_edgeConnectivity :
    let G : Graph Bool Bool := Graph.banana false true Set.univ
    G.Connected ∧ G.cycleMatroid.Loopless ∧ ¬ G.cycleMatroid.Simple ∧
      girth G = 2 ∧ G.edgeConnectivity.toNat = 2 := by
  intro G
  have hconn : G.Connected := componentCount_eq_one_iff.mp (componentCount_banana Set.univ_nonempty)
  have hloop : G.Loopless := (isBipartiteWith_banana Bool.false_ne_true Set.univ).loopless
  have hnotS : ¬ G.Simple := fun hS ↦ Bool.false_ne_true <|
    hS.eq_of_isLink (x := false) (y := true) (by simp [G]) (by simp [G])
  have heg_ge : 2 ≤ egirth G := by
    rw [egirth_eq_cycleMatroid_girth]
    have : G.cycleMatroid.Loopless := cycleMatroid_loopless_iff.mpr hloop
    exact _root_.Matroid.two_le_girth_of_loopless
  have heg_lt : ¬ 3 ≤ egirth G := by rwa [← simple_iff_three_le_egirth]
  have heg_eq : egirth G = 2 := by
    rcases eq_top_or_lt_top (egirth G) with htop | hlt
    · exact absurd (htop ▸ le_top) heg_lt
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne
      rw [← hn] at heg_ge heg_lt ⊢; norm_cast at heg_ge heg_lt ⊢; omega
  have hec : G.edgeConnectivity = 2 := by
    rw [edgeConnectivity_banana Bool.false_ne_true,
      show (Set.univ : Set Bool) = {false, true} by ext x; cases x <;> simp,
      encard_pair Bool.false_ne_true]
  exact ⟨hconn, cycleMatroid_loopless_iff.mpr hloop, cycleMatroid_simple_iff.not.mpr hnotS,
    by rw [girth_def, heg_eq]; rfl, by rw [hec]; rfl⟩

end OfSimpleGraph

end PaperLib.Graph
