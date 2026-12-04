/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.GroupTheory.AsymptoticRigidity.GraphGrowth.CayleyBridge

import PaperLib.GroupTheory.AsymptoticRigidity.Nilprogression
import PaperLib.Topology.GeodesicQuasiIsometry

/-!
# Trofimov Base Cases and Hypothesis-Sharpness Counterexamples

Base-case witnesses (under standard Lean axioms) and hypothesis-sharpness counterexamples for
Trofimov's vertex-transitive polynomial volume growth theorem:

1. **Positive witnesses**: $\mathbb{Z}$-line (`PaperLib.SimpleGraph.trofimov_baseCase_int`), finite
   complete graph $K_2$ (`PaperLib.SimpleGraph.trofimov_baseCase_complete_fin_two`), and
   $\mathbb{Z}^2$-grid (`PaperLib.SimpleGraph.trofimov_baseCase_prod_int`), together with the direct
   Cayley-graph growth witnesses for `Multiplicative ℤ`.
2. **Hypothesis-sharpness counterexamples**: dropping polynomial growth (`FreeGroup (Fin 2)`),
   dropping connectedness (edgeless `FreeGroup (Fin 2)`), dropping vertex-transitivity
   (`PaperLib.SimpleGraph.natHalfLine`), and dropping local finiteness (`⊤ : SimpleGraph ℕ`).

## Main definitions

* `PaperLib.SimpleGraph.natHalfLine`: the infinite half-line simple graph on `ℕ`.

## Main results

* `PaperLib.Group.hasPolynomialVolumeGrowth_mulCayley_intSymmGenSet`,
  `PaperLib.Group.hasWeaklyPolynomialVolumeGrowth_mulCayley_intSymmGenSet`,
  `PaperLib.Group.hasVirtuallyNilpotentQuotient_mulCayley_intSymmGenSet`: positive Cayley-graph
  growth and virtually nilpotent quotient witnesses for `Multiplicative ℤ`.
* `PaperLib.Group.not_hasWeaklyPolynomialVolumeGrowth_mulCayley_freeGroupFin2`,
  `PaperLib.Group.not_hasPolynomialVolumeGrowth_mulCayley_freeGroupFin2`,
  `PaperLib.Group.not_hasVirtuallyNilpotentQuotient_mulCayley_freeGroupFin2`: negative growth and
  quotient obstructions for `FreeGroup (Fin 2)`.
* `PaperLib.SimpleGraph.trofimov_baseCase_int`,
  `PaperLib.SimpleGraph.trofimov_baseCase_complete_fin_two`,
  `PaperLib.SimpleGraph.trofimov_baseCase_prod_int`: Trofimov base cases ($\mathbb{Z}$, $K_2$,
  $\mathbb{Z}^2$).
* `PaperLib.SimpleGraph.trofimov_sharpness_freeGroup_fin_two`,
  `PaperLib.SimpleGraph.trofimov_sharpness_not_connected_bot_freeGroup_fin_two`,
  `PaperLib.SimpleGraph.trofimov_sharpness_not_vertexTransitive_natHalfLine`,
  `PaperLib.SimpleGraph.trofimov_sharpness_not_locallyFinite_top_nat`: hypothesis-sharpness
  counterexamples for polynomial growth, connectedness, vertex-transitivity, and local finiteness.

## References

* V. I. Trofimov, *Graphs with polynomial growth*, Math. USSR-Sb. **51** (1985), no. 2, 405–417.
* M. Gromov, *Groups of polynomial growth and expanding maps*, Inst. Hautes Études Sci. Publ.
  Math. **53** (1981), 53–73.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), 6th ed., Springer, Ch. 1 (The Basics),
  doi:10.1007/978-3-662-70107-2.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer New York, NY, Ch. I,
  Sections 2–5, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

Cayley graph, polynomial volume growth, Trofimov theorem, vertex-transitive graph, sharpness
-/

public section

namespace PaperLib

/-! ### Cayley-Graph Volume Growth Witnesses -/

namespace Group

section CayleyWitnesses

open _root_.Group

/-- Positive nontrivial witness: the standard Cayley graph of `Multiplicative ℤ` has polynomial
volume growth. -/
theorem hasPolynomialVolumeGrowth_mulCayley_intSymmGenSet :
    (SimpleGraph.mulCayley intSymmGenSet).HasPolynomialVolumeGrowth :=
  isFiniteSymmGenSet_intSymmGenSet.hasPolynomialVolumeGrowth_mulCayley_iff.mpr
    hasPolynomialGrowthSet_intSymmGenSet

/-- Positive nontrivial witness: the standard Cayley graph of `Multiplicative ℤ` has weakly
polynomial volume growth. -/
theorem hasWeaklyPolynomialVolumeGrowth_mulCayley_intSymmGenSet :
    (SimpleGraph.mulCayley intSymmGenSet).HasWeaklyPolynomialVolumeGrowth :=
  hasPolynomialVolumeGrowth_mulCayley_intSymmGenSet.hasWeaklyPolynomialVolumeGrowth

/-- Positive nontrivial witness: the standard Cayley graph of `Multiplicative ℤ` admits a virtually
nilpotent quotient relative to left translations. -/
theorem hasVirtuallyNilpotentQuotient_mulCayley_intSymmGenSet :
    (SimpleGraph.mulCayley intSymmGenSet).HasVirtuallyNilpotentQuotient
      (SimpleGraph.mulCayleyLeftIsoHom intSymmGenSet).range :=
  hasVirtuallyNilpotentQuotient_leftMul_of_isVirtuallyNilpotent
    isFiniteSymmGenSet_intSymmGenSet ⟨⊤, inferInstance, inferInstance⟩

/-- Negative nontrivial witness: the standard Cayley graph of `FreeGroup (Fin 2)` fails weakly
polynomial volume growth. -/
theorem not_hasWeaklyPolynomialVolumeGrowth_mulCayley_freeGroupFin2 :
    ¬ (SimpleGraph.mulCayley freeGroupFin2SymmGenSet).HasWeaklyPolynomialVolumeGrowth := by
  rw [isFiniteSymmGenSet_freeGroupFin2SymmGenSet.hasWeaklyPolynomialVolumeGrowth_mulCayley_iff]
  exact not_hasWeaklyPolynomialGrowthSet_freeGroupFin2SymmGenSet

/-- Negative nontrivial witness: the standard Cayley graph of `FreeGroup (Fin 2)` fails polynomial
volume growth. -/
theorem not_hasPolynomialVolumeGrowth_mulCayley_freeGroupFin2 :
    ¬ (SimpleGraph.mulCayley freeGroupFin2SymmGenSet).HasPolynomialVolumeGrowth :=
  fun h ↦ not_hasWeaklyPolynomialVolumeGrowth_mulCayley_freeGroupFin2
    h.hasWeaklyPolynomialVolumeGrowth

/-- Negative nontrivial witness: the standard Cayley graph of `FreeGroup (Fin 2)` fails
`SimpleGraph.HasVirtuallyNilpotentQuotient` relative to left translations. -/
theorem not_hasVirtuallyNilpotentQuotient_mulCayley_freeGroupFin2 :
    ¬ (SimpleGraph.mulCayley freeGroupFin2SymmGenSet).HasVirtuallyNilpotentQuotient
      (SimpleGraph.mulCayleyLeftIsoHom freeGroupFin2SymmGenSet).range :=
  fun hq ↦ not_isVirtuallyNilpotent_freeGroup_fin_two
    (isVirtuallyNilpotent_of_hasVirtuallyNilpotentQuotient_leftMul hq)

end CayleyWitnesses

end Group

/-! ### Base-Case Witnesses and Hypothesis-Sharpness Counterexamples -/

namespace SimpleGraph

section BaseCasesAndSharpness

open _root_.SimpleGraph Set

private lemma isVertexTransitive_top {V : Type*} :
    (⊤ : _root_.SimpleGraph V).IsVertexTransitive := fun u v ↦ by
  classical
  exact ⟨_root_.SimpleGraph.Iso.completeGraph (Equiv.swap u v), Equiv.swap_apply_left u v⟩

/-- **Trofimov base case 1 ($\mathbb{Z}$-line, under standard Lean axioms)**:
`SimpleGraph.mulCayley Group.intSymmGenSet` is connected, bounded-degree (locally finite),
vertex-transitive, has polynomial volume growth, and admits a virtually nilpotent quotient
relative to left translations. -/
theorem trofimov_baseCase_int :
    (mulCayley _root_.Group.intSymmGenSet).Connected ∧
      (mulCayley _root_.Group.intSymmGenSet).HasBoundedDegree _root_.Group.intSymmGenSet.ncard ∧
      (mulCayley _root_.Group.intSymmGenSet).IsVertexTransitive ∧
      (mulCayley _root_.Group.intSymmGenSet).HasPolynomialVolumeGrowth ∧
      (mulCayley _root_.Group.intSymmGenSet).HasVirtuallyNilpotentQuotient
        (mulCayleyLeftIsoHom _root_.Group.intSymmGenSet).range :=
  ⟨_root_.Group.isFiniteSymmGenSet_intSymmGenSet.connected_mulCayley,
    hasBoundedDegree_mulCayley _root_.Group.isFiniteSymmGenSet_intSymmGenSet.inv_eq_self
      _root_.Group.isFiniteSymmGenSet_intSymmGenSet.finite,
    mulCayley_isVertexTransitive _root_.Group.intSymmGenSet,
    Group.hasPolynomialVolumeGrowth_mulCayley_intSymmGenSet,
    Group.hasVirtuallyNilpotentQuotient_mulCayley_intSymmGenSet⟩

/-- **Trofimov base case 2 (finite complete graph $K_2$, under standard Lean axioms)**:
`⊤ : SimpleGraph (Fin 2)` is connected, bounded-degree (locally finite), vertex-transitive, has
polynomial volume growth, and admits a virtually nilpotent quotient relative to `⊤`. -/
theorem trofimov_baseCase_complete_fin_two :
    (⊤ : _root_.SimpleGraph (Fin 2)).Connected ∧
      (⊤ : _root_.SimpleGraph (Fin 2)).HasBoundedDegree 2 ∧
      (⊤ : _root_.SimpleGraph (Fin 2)).IsVertexTransitive ∧
      (⊤ : _root_.SimpleGraph (Fin 2)).HasPolynomialVolumeGrowth ∧
      (⊤ : _root_.SimpleGraph (Fin 2)).HasVirtuallyNilpotentQuotient ⊤ := by
  -- Step 1: Bounded degree on `K₂`.
  have hbd : (⊤ : _root_.SimpleGraph (Fin 2)).HasBoundedDegree 2 :=
    hasBoundedDegree_iff_finite_ncard_le.mpr fun _ ↦
      ⟨Set.toFinite _, (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans (by simp)⟩
  -- Step 2: Uniform polynomial volume bound (`|B(n, x)| ≤ 2`).
  have hpoly : (⊤ : _root_.SimpleGraph (Fin 2)).HasPolynomialVolumeGrowth := by
    refine ⟨2, by positivity, 0, fun x n _ ↦ ⟨Set.toFinite _, ?_⟩⟩
    have hle : ((⊤ : _root_.SimpleGraph (Fin 2)).vertexMetricBall n x).ncard ≤ 2 :=
      (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans (by simp)
    simpa using (Nat.cast_le (α := ℝ)).mpr hle
  -- Step 3: Virtually nilpotent quotient via the trivial group `H ⧸ ⊤`.
  have hvnq : (⊤ : _root_.SimpleGraph (Fin 2)).HasVirtuallyNilpotentQuotient ⊤ := by
    let H : Subgroup ((⊤ : _root_.SimpleGraph (Fin 2)) ≃g (⊤ : _root_.SimpleGraph (Fin 2))) := ⊤
    let K : Subgroup H := ⊤
    have hsub : Subsingleton (H ⧸ K) := QuotientGroup.subsingleton_quotient_top
    have hS : _root_.Group.IsFiniteSymmGenSet ({(1 : H ⧸ K)} : Set (H ⧸ K)) :=
      ⟨Set.finite_singleton 1, Set.mem_singleton 1, by simp,
        top_unique fun q _ ↦ (Subsingleton.elim q 1).symm ▸ one_mem _⟩
    have hQI : (⊤ : _root_.SimpleGraph (Fin 2)).IsQuasiIsometry
        (mulCayley ({(1 : H ⧸ K)} : Set (H ⧸ K))) (fun _ : Fin 2 ↦ (1 : H ⧸ K)) := by
      rw [isQuasiIsometry_iff_exists_isNatQuasiIsometryWith]
      refine ⟨1, 1, 0, le_rfl, fun x₁ x₂ ↦ ?_, fun _ _ ↦ by simp, fun q ↦ ⟨0, ?_⟩⟩
      · have hle1 : (⊤ : _root_.SimpleGraph (Fin 2)).edist x₁ x₂ ≤ 1 := by
          by_cases h : x₁ = x₂
          · subst h; simp
          · exact (Walk.cons ((top_adj x₁ x₂).mpr h) .nil).edist_le
        simpa using hle1
      · rw [Subsingleton.elim q 1]; simp
    exact ⟨K, inferInstance, fun _ ↦ Set.toFinite _, ⟨⊥, inferInstance, inferInstance⟩,
      {(1 : H ⧸ K)}, hS, fun _ ↦ 1, hQI⟩
  exact ⟨_root_.SimpleGraph.connected_top, hbd, isVertexTransitive_top, hpoly, hvnq⟩

/-- **Trofimov base case 3 ($\mathbb{Z}^2$-grid, under standard Lean axioms)**:
`SimpleGraph.mulCayley Group.prodIntSymmGenSet` is connected, bounded-degree (locally finite),
vertex-transitive, has polynomial volume growth, and admits a virtually nilpotent quotient
relative to left translations. -/
theorem trofimov_baseCase_prod_int :
    (mulCayley _root_.Group.prodIntSymmGenSet).Connected ∧
      (mulCayley _root_.Group.prodIntSymmGenSet).HasBoundedDegree
        _root_.Group.prodIntSymmGenSet.ncard ∧
      (mulCayley _root_.Group.prodIntSymmGenSet).IsVertexTransitive ∧
      (mulCayley _root_.Group.prodIntSymmGenSet).HasPolynomialVolumeGrowth ∧
      (mulCayley _root_.Group.prodIntSymmGenSet).HasVirtuallyNilpotentQuotient
        (mulCayleyLeftIsoHom _root_.Group.prodIntSymmGenSet).range := by
  have hS := _root_.Group.isFiniteSymmGenSet_prodIntSymmGenSet
  have hbd := hasBoundedDegree_mulCayley hS.inv_eq_self hS.finite
  have hvnq : (mulCayley _root_.Group.prodIntSymmGenSet).HasVirtuallyNilpotentQuotient
      (mulCayleyLeftIsoHom _root_.Group.prodIntSymmGenSet).range :=
    _root_.Group.hasVirtuallyNilpotentQuotient_leftMul_of_isVirtuallyNilpotent hS
      ⟨⊤, inferInstance, inferInstance⟩
  exact ⟨hS.connected_mulCayley, hbd, mulCayley_isVertexTransitive _root_.Group.prodIntSymmGenSet,
    hvnq.hasPolynomialVolumeGrowth hbd, hvnq⟩

/-- **Trofimov sharpness 1 (dropping polynomial growth, under standard Lean axioms)**: the Cayley
graph of `FreeGroup (Fin 2)` is connected, bounded-degree (locally finite), and vertex-transitive,
yet fails weakly polynomial volume growth, polynomial volume growth, and
`HasVirtuallyNilpotentQuotient` for left translations. -/
theorem trofimov_sharpness_freeGroup_fin_two :
    (mulCayley _root_.Group.freeGroupFin2SymmGenSet).Connected ∧
      (mulCayley _root_.Group.freeGroupFin2SymmGenSet).HasBoundedDegree
        _root_.Group.freeGroupFin2SymmGenSet.ncard ∧
      (mulCayley _root_.Group.freeGroupFin2SymmGenSet).IsVertexTransitive ∧
      ¬ (mulCayley _root_.Group.freeGroupFin2SymmGenSet).HasWeaklyPolynomialVolumeGrowth ∧
      ¬ (mulCayley _root_.Group.freeGroupFin2SymmGenSet).HasPolynomialVolumeGrowth ∧
      ¬ (mulCayley _root_.Group.freeGroupFin2SymmGenSet).HasVirtuallyNilpotentQuotient
        (mulCayleyLeftIsoHom _root_.Group.freeGroupFin2SymmGenSet).range :=
  ⟨_root_.Group.isFiniteSymmGenSet_freeGroupFin2SymmGenSet.connected_mulCayley,
    hasBoundedDegree_mulCayley
      _root_.Group.isFiniteSymmGenSet_freeGroupFin2SymmGenSet.inv_eq_self
      _root_.Group.isFiniteSymmGenSet_freeGroupFin2SymmGenSet.finite,
    mulCayley_isVertexTransitive _root_.Group.freeGroupFin2SymmGenSet,
    Group.not_hasWeaklyPolynomialVolumeGrowth_mulCayley_freeGroupFin2,
    Group.not_hasPolynomialVolumeGrowth_mulCayley_freeGroupFin2,
    Group.not_hasVirtuallyNilpotentQuotient_mulCayley_freeGroupFin2⟩

/-- **Trofimov sharpness 2 (dropping connectedness, under standard Lean axioms)**: the edgeless
graph `⊥ : SimpleGraph (FreeGroup (Fin 2))` with the transitive left-multiplication subgroup of
`FreeGroup (Fin 2)` has bounded degree `0` (hence locally finite) and polynomial volume growth
(`|B(n, x)| = 1`), yet is disconnected and fails `HasVirtuallyNilpotentQuotient`. -/
theorem trofimov_sharpness_not_connected_bot_freeGroup_fin_two :
    ∃ H : Subgroup ((⊥ : _root_.SimpleGraph (FreeGroup (Fin 2))) ≃g
        (⊥ : _root_.SimpleGraph (FreeGroup (Fin 2)))),
      (⊥ : _root_.SimpleGraph (FreeGroup (Fin 2))).HasBoundedDegree 0 ∧
        MulAction.IsPretransitive H (FreeGroup (Fin 2)) ∧
        (⊥ : _root_.SimpleGraph (FreeGroup (Fin 2))).HasPolynomialVolumeGrowth ∧
        ¬ (⊥ : _root_.SimpleGraph (FreeGroup (Fin 2))).Connected ∧
        ¬ (⊥ : _root_.SimpleGraph (FreeGroup (Fin 2))).HasVirtuallyNilpotentQuotient H := by
  let hom : FreeGroup (Fin 2) →* ((⊥ : _root_.SimpleGraph (FreeGroup (Fin 2))) ≃g
      (⊥ : _root_.SimpleGraph (FreeGroup (Fin 2)))) :=
    { toFun := fun g ↦ { toEquiv := Equiv.mulLeft g, map_rel_iff' := Iff.rfl }
      map_one' := by ext x; exact one_mul x
      map_mul' := fun g₁ g₂ ↦ by ext x; exact mul_assoc g₁ g₂ x }
  refine ⟨hom.range, fun x ↦ by simp,
    ⟨fun u v ↦ ⟨⟨hom (v * u⁻¹), v * u⁻¹, rfl⟩, inv_mul_cancel_right v u⟩⟩, ?_, ?_, ?_⟩
  · refine ⟨1, zero_lt_one, 0, fun x n _ ↦ ?_⟩
    have hball : (⊥ : _root_.SimpleGraph (FreeGroup (Fin 2))).vertexMetricBall n x = {x} := by
      ext y; simp only [mem_vertexMetricBall, Set.mem_singleton_iff]
      exact ⟨fun hy ↦ reachable_bot.mp (edist_ne_top_iff_reachable.mp
          (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hy)), fun h ↦ by subst h; simp⟩
    rw [hball]; exact ⟨Set.finite_singleton x, by simp⟩
  · intro hconn
    exact (FreeGroup.of_ne_one (0 : Fin 2)) (reachable_bot.mp (hconn (FreeGroup.of 0) 1))
  · exact fun hq ↦ _root_.Group.not_isVirtuallyNilpotent_freeGroup_fin_two
      (_root_.Group.isVirtuallyNilpotent_of_free_leftMul_quotient hom (fun g ↦ mul_one g) hq)

/-- The infinite half-line simple graph on `ℕ`, with `m` adjacent to `n` iff
`m + 1 = n ∨ n + 1 = m`. -/
@[expose]
def natHalfLine : _root_.SimpleGraph ℕ where
  Adj m n := m + 1 = n ∨ n + 1 = m
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Unfolding identity for the adjacency relation of `PaperLib.SimpleGraph.natHalfLine`. -/
theorem natHalfLine_def : natHalfLine.Adj = fun m n : ℕ ↦ m + 1 = n ∨ n + 1 = m := rfl

/-- Two natural numbers are adjacent in `PaperLib.SimpleGraph.natHalfLine` iff they differ by
`1`. -/
@[simp, grind =] theorem natHalfLine_adj {m n : ℕ} :
    natHalfLine.Adj m n ↔ m + 1 = n ∨ n + 1 = m := Iff.rfl

private lemma natHalfLine_neighborSet_zero : natHalfLine.neighborSet 0 = {1} := by
  ext k
  simp only [mem_neighborSet, natHalfLine_adj, Set.mem_singleton_iff]
  omega

private lemma natHalfLine_neighborSet_succ (k : ℕ) :
    natHalfLine.neighborSet (k + 1) = {k, k + 2} := by
  ext j
  simp only [mem_neighborSet, natHalfLine_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

private lemma natHalfLine_walk_dist_le {m n : ℕ} (w : natHalfLine.Walk m n) :
    Int.natAbs ((m : ℤ) - (n : ℤ)) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab _ ih =>
    rw [Walk.length_cons]
    rcases natHalfLine_adj.mp hab with h | h <;> omega

private lemma natHalfLine_aut_eq_id (φ : natHalfLine ≃g natHalfLine) : ∀ n : ℕ, φ n = n := by
  -- Step 1: Compute vertex degrees (`deg(0) = 1`, `deg(k + 1) = 2`).
  have hdeg : ∀ m : ℕ, (natHalfLine.neighborSet m).ncard = if m = 0 then 1 else 2 := fun m ↦ by
    cases m with
    | zero => simp [natHalfLine_neighborSet_zero]
    | succ k =>
      rw [natHalfLine_neighborSet_succ, ite_eq_right (Nat.succ_ne_zero k),
        Set.ncard_pair (by omega)]
  -- Step 2: Automorphisms preserve neighbor-set cardinality, forcing `φ 0 = 0` and `φ 1 = 1`.
  have hncard_map : ∀ m : ℕ,
      (natHalfLine.neighborSet (φ m)).ncard = (natHalfLine.neighborSet m).ncard := fun m ↦ by
    have himg : φ '' natHalfLine.neighborSet m = natHalfLine.neighborSet (φ m) := by
      ext y
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ φ.map_rel_iff.mpr hz,
        fun hy ↦ ⟨φ.symm y, φ.map_rel_iff.mp (by rw [φ.apply_symm_apply]; exact hy),
          φ.apply_symm_apply y⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ φ.injective]
  have h0 : φ 0 = 0 := by
    by_contra hne
    have hcard := hncard_map 0
    rw [hdeg (φ 0), hdeg 0, ite_eq_right hne, ite_eq_left rfl] at hcard; omega
  have h1 : φ 1 = 1 := by
    have hadj : natHalfLine.Adj (φ 0) (φ 1) := φ.map_rel_iff.mpr (Or.inl rfl)
    rw [h0, natHalfLine_adj] at hadj; omega
  -- Step 3: Strong induction forces `φ n = n` for all `n : ℕ`.
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | k + 2 =>
      have hk1 : φ (k + 1) = k + 1 := ih (k + 1) (by omega)
      have hk : φ k = k := ih k (by omega)
      have hadj : natHalfLine.Adj (φ (k + 1)) (φ (k + 2)) := φ.map_rel_iff.mpr (Or.inl rfl)
      rw [hk1, natHalfLine_adj] at hadj
      have hne : φ (k + 2) ≠ k := fun h ↦ by have := φ.injective (h.trans hk.symm); omega
      omega

/-- **Trofimov sharpness 3 (dropping vertex-transitivity, under standard Lean axioms)**: the
half-line graph `PaperLib.SimpleGraph.natHalfLine` on `ℕ` is connected, bounded-degree `≤ 2`
(hence locally finite), and has polynomial volume growth, yet is not vertex-transitive and fails
`HasVirtuallyNilpotentQuotient ⊤` (since `Aut(natHalfLine)` is trivial). -/
theorem trofimov_sharpness_not_vertexTransitive_natHalfLine :
    natHalfLine.Connected ∧
      natHalfLine.HasBoundedDegree 2 ∧
      natHalfLine.HasPolynomialVolumeGrowth ∧
      ¬ natHalfLine.IsVertexTransitive ∧
      ¬ natHalfLine.HasVirtuallyNilpotentQuotient ⊤ := by
  -- Step 1: Connectedness via `SimpleGraph.hasse ℕ` and bounded degree `≤ 2`.
  have hconn : natHalfLine.Connected := by
    have heq : natHalfLine = _root_.SimpleGraph.hasse ℕ := by
      ext m n
      simp [hasse_adj, Nat.covBy_iff_add_one_eq]
    exact heq ▸ ⟨_root_.SimpleGraph.preconnected_hasse_of_succOrder ℕ⟩
  have hbd : natHalfLine.HasBoundedDegree 2 := by
    rw [hasBoundedDegree_iff_finite_ncard_le]
    intro m
    cases m with
    | zero => rw [natHalfLine_neighborSet_zero]; exact ⟨Set.finite_singleton 1, by simp⟩
    | succ k =>
      rw [natHalfLine_neighborSet_succ]
      exact ⟨(Set.finite_singleton _).insert _, (Set.ncard_pair (by omega)).le⟩
  -- Step 2: Linear ball bound `|B(n, x)| ≤ 2n + 1 ≤ 3n`.
  have hpoly : natHalfLine.HasPolynomialVolumeGrowth := by
    refine ⟨3, by positivity, 1, fun x n hn ↦ ⟨hbd.finite_vertexMetricBall n x, ?_⟩⟩
    have hsub : natHalfLine.vertexMetricBall n x ⊆ (Finset.Icc (x - n) (x + n) : Set ℕ) := by
      intro y hy; rw [mem_vertexMetricBall] at hy
      obtain ⟨w, hw⟩ := (hconn y x).exists_walk_length_eq_edist
      have hdist := (natHalfLine_walk_dist_le w).trans (Nat.cast_le.mp (hw ▸ hy))
      rw [Finset.mem_coe, Finset.mem_Icc]; omega
    have hle : (natHalfLine.vertexMetricBall n x).ncard ≤ 2 * n + 1 := by
      calc (natHalfLine.vertexMetricBall n x).ncard
          ≤ ((Finset.Icc (x - n) (x + n) : Set ℕ)).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = (Finset.Icc (x - n) (x + n)).card := Set.ncard_coe_finset _
        _ ≤ 2 * n + 1 := by rw [Nat.card_Icc]; omega
    have hreal : ((natHalfLine.vertexMetricBall n x).ncard : ℝ) ≤ 2 * (n : ℝ) + 1 := by
      exact_mod_cast hle
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [pow_one]; linarith
  -- Step 3: Trivial automorphism group rules out transitivity and quotients.
  have hnot_vt : ¬ natHalfLine.IsVertexTransitive := fun hvt ↦ by
    obtain ⟨φ, hφ⟩ := hvt 0 1; have := natHalfLine_aut_eq_id φ 0; omega
  have hnot_vnq : ¬ natHalfLine.HasVirtuallyNilpotentQuotient ⊤ := by
    rintro ⟨K, _, _, _, _, _, _, hQI⟩
    have : Subsingleton (natHalfLine ≃g natHalfLine) :=
      ⟨fun φ ψ ↦ by ext n; rw [natHalfLine_aut_eq_id φ n, natHalfLine_aut_eq_id ψ n]⟩
    have hfinQ : Finite ((⊤ : Subgroup (natHalfLine ≃g natHalfLine)) ⧸ K) := inferInstance
    have : Infinite ((⊤ : Subgroup (natHalfLine ≃g natHalfLine)) ⧸ K) :=
      hQI.infinite_codomain_of_hasBoundedDegree hbd
    exact Infinite.not_finite hfinQ
  exact ⟨hconn, hbd, hpoly, hnot_vt, hnot_vnq⟩

/-- **Trofimov sharpness 4 (dropping local finiteness, under standard Lean axioms)**: the infinite
complete graph `⊤ : SimpleGraph ℕ` is connected and vertex-transitive, yet is not locally finite
and fails `SimpleGraph.HasWeaklyPolynomialVolumeGrowth` (and
`SimpleGraph.HasPolynomialVolumeGrowth`). -/
theorem trofimov_sharpness_not_locallyFinite_top_nat :
    (⊤ : _root_.SimpleGraph ℕ).Connected ∧
      (⊤ : _root_.SimpleGraph ℕ).IsVertexTransitive ∧
      IsEmpty (⊤ : _root_.SimpleGraph ℕ).LocallyFinite ∧
      ¬ (⊤ : _root_.SimpleGraph ℕ).HasWeaklyPolynomialVolumeGrowth ∧
      ¬ (⊤ : _root_.SimpleGraph ℕ).HasPolynomialVolumeGrowth := by
  have hnot_lf : IsEmpty (⊤ : _root_.SimpleGraph ℕ).LocallyFinite := ⟨fun hlf ↦ by
    have hfin : ((⊤ : _root_.SimpleGraph ℕ).neighborSet 0).Finite := (hlf 0).finite
    have hinf : ((⊤ : _root_.SimpleGraph ℕ).neighborSet 0).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ k + 1)
        (fun _ _ h ↦ Nat.succ.inj h) (fun k ↦ (Nat.succ_ne_zero k).symm)
    exact hinf hfin⟩
  have hnot_weak : ¬ (⊤ : _root_.SimpleGraph ℕ).HasWeaklyPolynomialVolumeGrowth := by
    rintro ⟨_, _, _, u, _, hu0, hbound⟩
    have hfin := (hbound 0 0).1
    have huniv : (⊤ : _root_.SimpleGraph ℕ).vertexMetricBall (u 0) 0 = Set.univ := by
      ext y; simp only [mem_vertexMetricBall, Set.mem_univ, iff_true]
      by_cases hy : y = 0
      · subst hy; simp
      · exact ((edist_eq_one_iff_adj (G := ⊤)).mpr ((top_adj y 0).mpr hy)).le.trans
          (by exact_mod_cast hu0)
    rw [huniv] at hfin; exact Set.infinite_univ hfin
  exact ⟨_root_.SimpleGraph.connected_top, isVertexTransitive_top, hnot_lf, hnot_weak,
    fun h ↦ hnot_weak h.hasWeaklyPolynomialVolumeGrowth⟩

end BaseCasesAndSharpness

end SimpleGraph

end PaperLib
