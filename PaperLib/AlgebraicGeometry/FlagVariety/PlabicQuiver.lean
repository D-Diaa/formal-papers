/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.FlagVariety.SoapFilm
public import PaperLib.Algebra.ClusterAlgebra.IceCluster

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# 3D Plabic Quivers from Soap Films and Braid Variety Cluster Algebras

This module constructs the mutable/frozen bridge partition, canonical vertex ordering,
half-arrow matrix $H^{u, \beta}$, and extended exchange matrix $B^{u, \beta}$ from
combinatorial soap films along a Positive Distinguished Subexpression (PDS), proves
skew-symmetry and mutable-column integrality of $H^{u, \beta}$, and defines the initial ice
cluster seed and extended cluster algebra $\mathcal{A}(k, u, \beta)$.
All definitions and theorems are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicGeometry.FlagVariety.isFrozenBridge`,
  `PaperLib.AlgebraicGeometry.FlagVariety.isMutableBridge`,
  `PaperLib.AlgebraicGeometry.FlagVariety.mutableBridges`,
  `PaperLib.AlgebraicGeometry.FlagVariety.frozenBridges`,
  `PaperLib.AlgebraicGeometry.FlagVariety.orderedBridges`,
  `PaperLib.AlgebraicGeometry.FlagVariety.numMutable`,
  `PaperLib.AlgebraicGeometry.FlagVariety.numFrozen`,
  `PaperLib.AlgebraicGeometry.FlagVariety.numVertices`,
  `PaperLib.AlgebraicGeometry.FlagVariety.mutableEmb`,
  `PaperLib.AlgebraicGeometry.FlagVariety.frozenEmb`,
  `PaperLib.AlgebraicGeometry.FlagVariety.frozenComplEquiv`: mutable/frozen bridge partition
  and canonical vertex ordering.
* `PaperLib.AlgebraicGeometry.FlagVariety.multTop`,
  `PaperLib.AlgebraicGeometry.FlagVariety.multBot`,
  `PaperLib.AlgebraicGeometry.FlagVariety.multRight`,
  `PaperLib.AlgebraicGeometry.FlagVariety.multLeft`,
  `PaperLib.AlgebraicGeometry.FlagVariety.localDoubleHalfArrow`,
  `PaperLib.AlgebraicGeometry.FlagVariety.halfArrowMatrix`: local multiplicities and rational
  half-arrow matrix.
* `PaperLib.AlgebraicGeometry.FlagVariety.plabicExtendedMatrix`,
  `PaperLib.AlgebraicGeometry.FlagVariety.plabicExchangeMatrix`,
  `PaperLib.AlgebraicGeometry.FlagVariety.plabicInitialSeed`,
  `PaperLib.AlgebraicGeometry.FlagVariety.plabicClusterAlgebra`: extended exchange matrix,
  bundled exchange matrix, initial ice seed, and extended cluster algebra.

## Main results

* `PaperLib.AlgebraicGeometry.FlagVariety.isBridge_iff_mutable_or_frozen`,
  `PaperLib.AlgebraicGeometry.FlagVariety.not_isMutableBridge_and_isFrozenBridge`,
  `PaperLib.AlgebraicGeometry.FlagVariety.nodup_orderedBridges`,
  `PaperLib.AlgebraicGeometry.FlagVariety.isMutableBridge_orderedBridges_iff`,
  `PaperLib.AlgebraicGeometry.FlagVariety.orderedBridges_lt_iff`: bridge partition,
  duplicate-freeness, and total order characterization.
* `PaperLib.AlgebraicGeometry.FlagVariety.halfArrowMatrix_self`,
  `PaperLib.AlgebraicGeometry.FlagVariety.halfArrowMatrix_swap`,
  `PaperLib.AlgebraicGeometry.FlagVariety.halfArrowMatrix_transpose`,
  `PaperLib.AlgebraicGeometry.FlagVariety.halfArrowMatrix_mutable_int`,
  `PaperLib.AlgebraicGeometry.FlagVariety.plabicExtendedMatrix_cast`,
  `PaperLib.AlgebraicGeometry.FlagVariety.plabicExtendedMatrix_self`,
  `PaperLib.AlgebraicGeometry.FlagVariety.plabicExtendedMatrix_mutable_swap`: skew-symmetry
  and mutable-column integrality of $H^{u, \beta}$ and $B^{u, \beta}$.

## References

* A. Postnikov, *Total positivity, Grassmannians, and networks*, arXiv:math/0609764 (2006),
  `doi:10.48550/arxiv.math/0609764`.
* P. Galashin, T. Lam, M. Sherman-Bennett, and D. E. Speyer, *Braid variety cluster
  structures, II: general type*, Invent. Math. (2025), `doi:10.1007/s00222-025-01390-5`.
* R. Casals, E. Gorsky, M. Gorsky, I. Le, L. Shen, and J. Simental, *Cluster structures on
  braid varieties*, J. Amer. Math. Soc. (2024), `doi:10.1090/jams/1048`.

## Tags

plabic quiver, soap film, braid variety, cluster algebra, exchange matrix
-/

namespace PaperLib.AlgebraicGeometry.FlagVariety

open BraidVariety ClusterAlgebra

section PlabicQuiverAndExchange

open Matrix
open TauCeti.BraidGroup (strand strandSucc)

variable {n : ℕ}

/-- Whether position `p` is a frozen bridge (a bridge whose soap film reaches slice `0`). -/
@[expose] public def isFrozenBridge (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p : Fin β.length) : Bool :=
  isBridge u β p && (List.finRange (n - 1)).any (soapFilm u β p 0).reg

/-- Definitional unfolding of `isFrozenBridge`. -/
public theorem isFrozenBridge_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p : Fin β.length) :
    isFrozenBridge u β p =
      (isBridge u β p && (List.finRange (n - 1)).any (soapFilm u β p 0).reg) := by rfl

/-- Characterization of frozen bridges. -/
public theorem isFrozenBridge_iff (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p : Fin β.length) :
    isFrozenBridge u β p = true ↔
      isBridge u β p = true ∧ ∃ r : Fin (n - 1), (soapFilm u β p 0).reg r = true := by
  simp [isFrozenBridge_def]

/-- Whether position `p` is a mutable bridge (a bridge whose soap film vanishes at slice `0`). -/
@[expose] public def isMutableBridge (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p : Fin β.length) : Bool :=
  isBridge u β p && !(List.finRange (n - 1)).any (soapFilm u β p 0).reg

/-- Definitional unfolding of `isMutableBridge`. -/
public theorem isMutableBridge_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p : Fin β.length) :
    isMutableBridge u β p =
      (isBridge u β p && !(List.finRange (n - 1)).any (soapFilm u β p 0).reg) := by rfl

/-- Characterization of mutable bridges. -/
public theorem isMutableBridge_iff (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p : Fin β.length) :
    isMutableBridge u β p = true ↔
      isBridge u β p = true ∧ ∀ r : Fin (n - 1), (soapFilm u β p 0).reg r = false := by
  simp [isMutableBridge_def]

/-- Every bridge is either mutable or frozen. -/
public theorem isBridge_iff_mutable_or_frozen (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p : Fin β.length) :
    isBridge u β p = true ↔ isMutableBridge u β p = true ∨ isFrozenBridge u β p = true := by
  rw [isMutableBridge_def, isFrozenBridge_def]
  cases isBridge u β p <;> cases (List.finRange (n - 1)).any (soapFilm u β p 0).reg <;> simp

/-- No position is simultaneously a mutable bridge and a frozen bridge. -/
public theorem not_isMutableBridge_and_isFrozenBridge (u : Equiv.Perm (Fin n))
    (β : List (Fin (n - 1))) (p : Fin β.length) :
    ¬ (isMutableBridge u β p = true ∧ isFrozenBridge u β p = true) := by
  rw [isMutableBridge_def, isFrozenBridge_def]
  cases isBridge u β p <;> cases (List.finRange (n - 1)).any (soapFilm u β p 0).reg <;> simp

/-- Mutable bridge indices ordered from left to right. -/
@[expose] public def mutableBridges (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    List (Fin β.length) :=
  (List.finRange β.length).filter (isMutableBridge u β)

/-- Definitional unfolding of `mutableBridges`. -/
public theorem mutableBridges_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    mutableBridges u β = (List.finRange β.length).filter (isMutableBridge u β) := by rfl

/-- Frozen bridge indices ordered from left to right. -/
@[expose] public def frozenBridges (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    List (Fin β.length) :=
  (List.finRange β.length).filter (isFrozenBridge u β)

/-- Definitional unfolding of `frozenBridges`. -/
public theorem frozenBridges_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    frozenBridges u β = (List.finRange β.length).filter (isFrozenBridge u β) := by rfl

/-- All bridge indices ordered with mutable bridges first, then frozen bridges. -/
@[expose] public def orderedBridges (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    List (Fin β.length) :=
  mutableBridges u β ++ frozenBridges u β

/-- Definitional unfolding of `orderedBridges`. -/
public theorem orderedBridges_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    orderedBridges u β = mutableBridges u β ++ frozenBridges u β := by rfl

/-- Number of mutable vertices of the plabic quiver. -/
@[expose] public def numMutable (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) : ℕ :=
  (mutableBridges u β).length

/-- Definitional unfolding of `numMutable`. -/
public theorem numMutable_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    numMutable u β = (mutableBridges u β).length := by rfl

/-- Number of frozen vertices of the plabic quiver. -/
@[expose] public def numFrozen (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) : ℕ :=
  (frozenBridges u β).length

/-- Definitional unfolding of `numFrozen`. -/
public theorem numFrozen_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    numFrozen u β = (frozenBridges u β).length := by rfl

/-- Total number of vertices of the plabic quiver. -/
@[expose] public def numVertices (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) : ℕ :=
  (orderedBridges u β).length

/-- Definitional unfolding of `numVertices`. -/
public theorem numVertices_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    numVertices u β = (orderedBridges u β).length := by rfl

/-- Total vertex count equals mutable count plus frozen count. -/
@[simp] public theorem numVertices_eq (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    numVertices u β = numMutable u β + numFrozen u β := by
  rw [numVertices_def, orderedBridges_def, List.length_append, numMutable_def, numFrozen_def]

/-- Membership characterization for `mutableBridges`. -/
@[simp] public theorem mem_mutableBridges (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p : Fin β.length) : p ∈ mutableBridges u β ↔ isMutableBridge u β p = true := by
  simp [mutableBridges_def]

/-- Membership characterization for `frozenBridges`. -/
@[simp] public theorem mem_frozenBridges (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p : Fin β.length) : p ∈ frozenBridges u β ↔ isFrozenBridge u β p = true := by
  simp [frozenBridges_def]

/-- Membership characterization for `orderedBridges`. -/
@[simp] public theorem mem_orderedBridges (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p : Fin β.length) : p ∈ orderedBridges u β ↔ isBridge u β p = true := by
  rw [orderedBridges_def, List.mem_append, mem_mutableBridges, mem_frozenBridges,
    isBridge_iff_mutable_or_frozen]

/-- `mutableBridges` is strictly increasing. -/
public theorem pairwise_lt_mutableBridges (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    (mutableBridges u β).Pairwise (· < ·) := (List.pairwise_lt_finRange β.length).filter _

/-- `frozenBridges` is strictly increasing. -/
public theorem pairwise_lt_frozenBridges (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    (frozenBridges u β).Pairwise (· < ·) := (List.pairwise_lt_finRange β.length).filter _

/-- `orderedBridges` contains no duplicates. -/
public theorem nodup_orderedBridges (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    (orderedBridges u β).Nodup := by
  rw [orderedBridges_def, List.nodup_append]
  refine ⟨(pairwise_lt_mutableBridges u β).imp ne_of_lt,
    (pairwise_lt_frozenBridges u β).imp ne_of_lt, fun p hm q hf hpq ↦ ?_⟩
  subst hpq
  exact not_isMutableBridge_and_isFrozenBridge u β p
    ⟨(mem_mutableBridges u β p).mp hm, (mem_frozenBridges u β p).mp hf⟩

/-- Canonical embedding of mutable vertex indices as the first `numMutable u β` vertices. -/
@[expose] public def mutableEmb (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    Fin (numMutable u β) ↪ Fin (numVertices u β) where
  toFun k := ⟨k.val, by rw [numVertices_eq]; omega⟩
  inj' _ _ h := Fin.ext (by have := congrArg Fin.val h; exact this)

/-- Definitional unfolding of `mutableEmb`. -/
public theorem mutableEmb_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (k : Fin (numMutable u β)) :
    mutableEmb u β k = ⟨k.val, by rw [numVertices_eq]; omega⟩ := by rfl

/-- Underlying natural index of `mutableEmb`. -/
@[simp] public theorem val_mutableEmb (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (k : Fin (numMutable u β)) : ((mutableEmb u β k) : ℕ) = k.val := by rfl

/-- Canonical embedding of frozen vertex indices as the last `numFrozen u β` vertices. -/
@[expose] public def frozenEmb (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    Fin (numFrozen u β) ↪ Fin (numVertices u β) where
  toFun j := ⟨numMutable u β + j.val, by rw [numVertices_eq]; omega⟩
  inj' _ _ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

/-- Definitional unfolding of `frozenEmb`. -/
public theorem frozenEmb_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (j : Fin (numFrozen u β)) :
    frozenEmb u β j = ⟨numMutable u β + j.val, by rw [numVertices_eq]; omega⟩ := by rfl

/-- Underlying natural index of `frozenEmb`. -/
@[simp] public theorem val_frozenEmb (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (j : Fin (numFrozen u β)) : ((frozenEmb u β j) : ℕ) = numMutable u β + j.val := by rfl

/-- Range characterization of `mutableEmb`. -/
public theorem mem_range_mutableEmb (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (x : Fin (numVertices u β)) : x ∈ Set.range (mutableEmb u β) ↔ x.val < numMutable u β :=
  ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hx ↦ ⟨⟨x.val, hx⟩, Fin.ext rfl⟩⟩

/-- Every frozen vertex lies outside the range of `mutableEmb`. -/
public theorem frozenEmb_not_mem_range_mutableEmb (u : Equiv.Perm (Fin n))
    (β : List (Fin (n - 1))) (j : Fin (numFrozen u β)) :
    frozenEmb u β j ∉ Set.range (mutableEmb u β) := by
  rw [mem_range_mutableEmb, val_frozenEmb]; omega

/-- Equivalence between non-mutable vertices `{x // x ∉ Set.range (mutableEmb u β)}` and
`Fin (numFrozen u β)`. -/
@[expose] public def frozenComplEquiv (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    {x : Fin (numVertices u β) // x ∉ Set.range (mutableEmb u β)} ≃ Fin (numFrozen u β) where
  toFun x := ⟨x.1.val - numMutable u β, by
    have hx := (mem_range_mutableEmb u β x.1).not.mp x.2
    have hlt : x.1.val < numMutable u β + numFrozen u β := numVertices_eq u β ▸ x.1.isLt
    omega⟩
  invFun j := ⟨frozenEmb u β j, frozenEmb_not_mem_range_mutableEmb u β j⟩
  left_inv x := Subtype.ext <| Fin.ext <| by
    have hx := (mem_range_mutableEmb u β x.1).not.mp x.2
    change numMutable u β + (x.1.val - numMutable u β) = x.1.val; omega
  right_inv j := Fin.ext <| by simp

/-- Inverse action of `frozenComplEquiv` recovers `frozenEmb`. -/
@[simp] public theorem frozenComplEquiv_symm_coe (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (j : Fin (numFrozen u β)) : ((frozenComplEquiv u β).symm j).1 = frozenEmb u β j := by rfl

/-- Lookup in `orderedBridges` at a mutable index agrees with `mutableBridges`. -/
public theorem getElem_orderedBridges_mutableEmb (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (k : Fin (numMutable u β)) :
    (orderedBridges u β)[(mutableEmb u β k).val]'(by
      rw [← numVertices_def]; exact (mutableEmb u β k).isLt) =
      (mutableBridges u β)[k.val]'(by rw [← numMutable_def]; exact k.isLt) := by
  simp only [orderedBridges_def, val_mutableEmb]
  exact List.getElem_append_left (by rw [← numMutable_def]; exact k.isLt)

/-- Lookup in `orderedBridges` at a frozen index agrees with `frozenBridges`. -/
public theorem getElem_orderedBridges_frozenEmb (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (j : Fin (numFrozen u β)) :
    (orderedBridges u β)[(frozenEmb u β j).val]'(by
      rw [← numVertices_def]; exact (frozenEmb u β j).isLt) =
      (frozenBridges u β)[j.val]'(by rw [← numFrozen_def]; exact j.isLt) := by
  simp only [orderedBridges_def, val_frozenEmb]
  rw [List.getElem_append_right (by rw [← numMutable_def]; omega)]
  congr 1; rw [← numMutable_def]; omega

/-- Every entry of `orderedBridges` is a bridge. -/
@[simp] public theorem isBridge_orderedBridges (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (x : Fin (numVertices u β)) :
    isBridge u β ((orderedBridges u β)[x.val]'(by rw [← numVertices_def]; exact x.isLt)) = true :=
  (mem_orderedBridges u β _).mp (List.getElem_mem _)

/-- An entry of `orderedBridges` is mutable iff its index is less than `numMutable u β`. -/
public theorem isMutableBridge_orderedBridges_iff (u : Equiv.Perm (Fin n))
    (β : List (Fin (n - 1))) (x : Fin (numVertices u β)) :
    isMutableBridge u β ((orderedBridges u β)[x.val]'(by rw [← numVertices_def]; exact x.isLt)) =
        true ↔ x.val < numMutable u β := by
  by_cases hx : x.val < numMutable u β
  · refine iff_of_true ?_ hx
    have heq := getElem_orderedBridges_mutableEmb u β ⟨x.val, hx⟩
    simp only [val_mutableEmb] at heq; rw [heq]
    exact (mem_mutableBridges u β _).mp (List.getElem_mem _)
  · refine iff_of_false (fun hm ↦ ?_) hx
    have hlt : x.val < numMutable u β + numFrozen u β := numVertices_eq u β ▸ x.isLt
    obtain ⟨j, rfl⟩ : ∃ j : Fin (numFrozen u β), frozenEmb u β j = x :=
      ⟨⟨x.val - numMutable u β, by omega⟩, Fin.ext (by
        rw [val_frozenEmb]; change numMutable u β + (x.val - numMutable u β) = x.val; omega)⟩
    rw [getElem_orderedBridges_frozenEmb] at hm
    exact not_isMutableBridge_and_isFrozenBridge u β _
      ⟨hm, (mem_frozenBridges u β _).mp (List.getElem_mem _)⟩

/-- The soap film of every mutable bridge vanishes at slice `0`. -/
public theorem soapFilm_zero_mutableBridges_reg (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (k : Fin (numMutable u β)) (r : Fin (n - 1)) :
    (soapFilm u β ((mutableBridges u β)[k.val]'(by rw [← numMutable_def]; exact k.isLt)) 0).reg r =
      false :=
  ((isMutableBridge_iff u β _).mp ((mem_mutableBridges u β _).mp (List.getElem_mem _))).2 r

/-- The soap film of every mutable vertex in `orderedBridges` vanishes at slice `0`. -/
public theorem soapFilm_zero_mutableEmb_reg (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (k : Fin (numMutable u β)) (r : Fin (n - 1)) :
    (soapFilm u β
      ((orderedBridges u β)[(mutableEmb u β k).val]'(by
        rw [← numVertices_def]; exact (mutableEmb u β k).isLt)) 0).reg r = false := by
  rw [getElem_orderedBridges_mutableEmb]; exact soapFilm_zero_mutableBridges_reg u β k r

/-- Characterization of the total order on `Fin (numVertices u β)`: mutable vertices precede
frozen vertices, and vertices of the same type are ordered from left to right along `β`. -/
public theorem orderedBridges_lt_iff (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (x y : Fin (numVertices u β)) :
    x < y ↔
      (x ∈ Set.range (mutableEmb u β) ∧ y ∉ Set.range (mutableEmb u β)) ∨
        ((x ∈ Set.range (mutableEmb u β) ↔ y ∈ Set.range (mutableEmb u β)) ∧
          (orderedBridges u β)[x.val]'(by rw [← numVertices_def]; exact x.isLt) <
            (orderedBridges u β)[y.val]'(by rw [← numVertices_def]; exact y.isLt)) := by
  have hpm := List.pairwise_iff_getElem.mp (pairwise_lt_mutableBridges u β)
  have hpf := List.pairwise_iff_getElem.mp (pairwise_lt_frozenBridges u β)
  simp only [mem_range_mutableEmb]
  by_cases hx : x.val < numMutable u β <;> by_cases hy : y.val < numMutable u β
  · simp only [hx, hy, not_true_eq_false, and_false, iff_self, true_and, false_or]
    have hex := getElem_orderedBridges_mutableEmb u β ⟨x.val, hx⟩
    have hey := getElem_orderedBridges_mutableEmb u β ⟨y.val, hy⟩
    simp only [val_mutableEmb] at hex hey; rw [hex, hey, Fin.lt_def]
    refine ⟨fun h ↦ hpm x.val y.val (by rwa [← numMutable_def]) (by rwa [← numMutable_def]) h,
      fun h ↦ ?_⟩
    rcases lt_trichotomy x.val y.val with hlt | heq | hgt
    · exact hlt
    · simp [heq] at h
    · exact absurd (hpm y.val x.val (by rwa [← numMutable_def]) (by rwa [← numMutable_def]) hgt)
        (not_lt_of_gt h)
  · exact iff_of_true (Fin.lt_def.mpr (by omega)) (Or.inl ⟨hx, hy⟩)
  · exact iff_of_false (by rw [Fin.lt_def]; omega) (by simp [hx, hy])
  · simp only [hx, hy, false_and, iff_self, true_and, false_or]
    have hltx : x.val < numMutable u β + numFrozen u β := numVertices_eq u β ▸ x.isLt
    have hlty : y.val < numMutable u β + numFrozen u β := numVertices_eq u β ▸ y.isLt
    obtain ⟨jx, rfl⟩ : ∃ jx : Fin (numFrozen u β), frozenEmb u β jx = x :=
      ⟨⟨x.val - numMutable u β, by omega⟩, Fin.ext (by
        rw [val_frozenEmb]; change numMutable u β + (x.val - numMutable u β) = x.val; omega)⟩
    obtain ⟨jy, rfl⟩ : ∃ jy : Fin (numFrozen u β), frozenEmb u β jy = y :=
      ⟨⟨y.val - numMutable u β, by omega⟩, Fin.ext (by
        rw [val_frozenEmb]; change numMutable u β + (y.val - numMutable u β) = y.val; omega)⟩
    rw [getElem_orderedBridges_frozenEmb, getElem_orderedBridges_frozenEmb,
      Fin.lt_def, val_frozenEmb, val_frozenEmb]
    refine ⟨fun h ↦ hpf jx.val jy.val (by rw [← numFrozen_def]; exact jx.isLt)
        (by rw [← numFrozen_def]; exact jy.isLt) (by omega), fun h ↦ ?_⟩
    rcases lt_trichotomy jx.val jy.val with hlt | heq | hgt
    · omega
    · simp [heq] at h
    · exact absurd (hpf jy.val jx.val (by rw [← numFrozen_def]; exact jy.isLt)
        (by rw [← numFrozen_def]; exact jx.isLt) hgt) (not_lt_of_gt h)

/-- Multiplicity `a` above simple index `β[j]` for soap film `p` at step `j`. -/
@[expose] public def multTop (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p j : Fin β.length) : ℤ :=
  (((soapFilm u β p (j.val + 1)).above (strandSucc β[j])).toNat : ℤ)

/-- Definitional unfolding of `multTop`. -/
public theorem multTop_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p j : Fin β.length) :
    multTop u β p j = (((soapFilm u β p (j.val + 1)).above (strandSucc β[j])).toNat : ℤ) := by rfl

/-- Multiplicity `c` below simple index `β[j]` for soap film `p` at step `j`. -/
@[expose] public def multBot (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p j : Fin β.length) : ℤ :=
  (((soapFilm u β p (j.val + 1)).below (strand β[j])).toNat : ℤ)

/-- Definitional unfolding of `multBot`. -/
public theorem multBot_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p j : Fin β.length) :
    multBot u β p j = (((soapFilm u β p (j.val + 1)).below (strand β[j])).toNat : ℤ) := by rfl

/-- Multiplicity `b` to the right of step `j` at region `β[j]` for soap film `p`. -/
@[expose] public def multRight (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p j : Fin β.length) : ℤ :=
  (((soapFilm u β p (j.val + 1)).reg β[j]).toNat : ℤ)

/-- Definitional unfolding of `multRight`. -/
public theorem multRight_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p j : Fin β.length) :
    multRight u β p j = (((soapFilm u β p (j.val + 1)).reg β[j]).toNat : ℤ) := by rfl

/-- Multiplicity `d` to the left of step `j` at region `β[j]` for soap film `p`. -/
@[expose] public def multLeft (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p j : Fin β.length) : ℤ :=
  (((soapFilm u β p j.val).reg β[j]).toNat : ℤ)

/-- Definitional unfolding of `multLeft`. -/
public theorem multLeft_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p j : Fin β.length) :
    multLeft u β p j = (((soapFilm u β p j.val).reg β[j]).toNat : ℤ) := by rfl

/-- Twice the local half-arrow contribution at step `j` between soap films `py` and `px`. -/
@[expose] public def localDoubleHalfArrow (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (py px j : Fin β.length) : ℤ :=
  2 * (multLeft u β py j * multRight u β px j - multLeft u β px j * multRight u β py j) +
    (multRight u β py j - multLeft u β py j) * (multTop u β px j + multBot u β px j) -
    (multRight u β px j - multLeft u β px j) * (multTop u β py j + multBot u β py j)

/-- Definitional unfolding of `localDoubleHalfArrow`. -/
public theorem localDoubleHalfArrow_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (py px j : Fin β.length) :
    localDoubleHalfArrow u β py px j =
      2 * (multLeft u β py j * multRight u β px j - multLeft u β px j * multRight u β py j) +
        (multRight u β py j - multLeft u β py j) * (multTop u β px j + multBot u β px j) -
        (multRight u β px j - multLeft u β px j) * (multTop u β py j + multBot u β py j) := by rfl

/-- Half-arrow matrix $H^{u, \beta} \in M_{(m+f) \times (m+f)}(\mathbb{Q})$ summed over all
bridges `j : Fin β.length`. -/
@[expose] public def halfArrowMatrix (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    Matrix (Fin (numVertices u β)) (Fin (numVertices u β)) ℚ :=
  Matrix.of fun y x ↦
    let py := (orderedBridges u β)[y.val]'(by rw [← numVertices_def]; exact y.isLt)
    let px := (orderedBridges u β)[x.val]'(by rw [← numVertices_def]; exact x.isLt)
    ∑ j : Fin β.length,
      if isBridge u β j then (localDoubleHalfArrow u β py px j : ℚ) / 2 else 0

/-- Definitional unfolding of `halfArrowMatrix`. -/
public theorem halfArrowMatrix_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    halfArrowMatrix u β = Matrix.of fun y x ↦
      let py := (orderedBridges u β)[y.val]'(by rw [← numVertices_def]; exact y.isLt)
      let px := (orderedBridges u β)[x.val]'(by rw [← numVertices_def]; exact x.isLt)
      ∑ j : Fin β.length,
        if isBridge u β j then (localDoubleHalfArrow u β py px j : ℚ) / 2 else 0 := by rfl

/-- Entrywise expansion of `halfArrowMatrix` in terms of local multiplicities. -/
public theorem halfArrowMatrix_apply (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (y x : Fin (numVertices u β)) :
    halfArrowMatrix u β y x =
      let py := (orderedBridges u β)[y.val]'(by rw [← numVertices_def]; exact y.isLt)
      let px := (orderedBridges u β)[x.val]'(by rw [← numVertices_def]; exact x.isLt)
      ∑ j : Fin β.length,
        if isBridge u β j then
          ((multLeft u β py j * multRight u β px j -
              multLeft u β px j * multRight u β py j : ℤ) : ℚ) +
            (1 / 2 : ℚ) *
              (((multRight u β py j - multLeft u β py j) *
                  (multTop u β px j + multBot u β px j) -
                (multRight u β px j - multLeft u β px j) *
                  (multTop u β py j + multBot u β py j) : ℤ) : ℚ)
        else 0 := by
  rw [halfArrowMatrix_def, Matrix.of_apply]; dsimp only
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [localDoubleHalfArrow_def]; push_cast; ring
  · rfl

/-- Diagonal entries of `halfArrowMatrix` vanish. -/
@[simp] public theorem halfArrowMatrix_self (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (x : Fin (numVertices u β)) : halfArrowMatrix u β x x = 0 := by
  rw [halfArrowMatrix_def, Matrix.of_apply]; dsimp only
  set px := (orderedBridges u β)[x.val]'(by rw [← numVertices_def]; exact x.isLt)
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs
  · have h0 : localDoubleHalfArrow u β px px j = 0 := by rw [localDoubleHalfArrow_def]; ring
    simp [h0]
  · rfl

/-- `halfArrowMatrix` is skew-symmetric entrywise. -/
public theorem halfArrowMatrix_swap (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (y x : Fin (numVertices u β)) : halfArrowMatrix u β y x = -halfArrowMatrix u β x y := by
  rw [congrFun (congrFun (halfArrowMatrix_def u β) y) x,
    congrFun (congrFun (halfArrowMatrix_def u β) x) y, Matrix.of_apply, Matrix.of_apply]
  dsimp only; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [localDoubleHalfArrow_def, localDoubleHalfArrow_def]; push_cast; ring
  · simp

/-- `halfArrowMatrix` is skew-symmetric as a matrix. -/
@[simp] public theorem halfArrowMatrix_transpose (u : Equiv.Perm (Fin n))
    (β : List (Fin (n - 1))) :
    (halfArrowMatrix u β)ᵀ = -halfArrowMatrix u β := by
  ext y x; exact halfArrowMatrix_swap u β x y

private def adjIndicatorSum (s₁ s₂ : SoapState n) : ℤ :=
  ∑ p : Fin (n - 1), ∑ q : Fin (n - 1),
    if (p.val : ℤ) - q.val = 1 ∨ (q.val : ℤ) - p.val = 1 then
      ((s₁.reg p).toNat : ℤ) * ((s₂.reg q).toNat : ℤ) else 0

private lemma sum_adj_reg_eq_below_add_above (s : SoapState n) (r : Fin (n - 1)) :
    (∑ q : Fin (n - 1),
      if (r.val : ℤ) - q.val = 1 ∨ (q.val : ℤ) - r.val = 1 then ((s.reg q).toNat : ℤ) else 0) =
      ((s.below (strand r)).toNat : ℤ) + ((s.above (strandSucc r)).toNat : ℤ) := by
  have hb : ((s.below (strand r)).toNat : ℤ) =
      ∑ q : Fin (n - 1), if (r.val : ℤ) - q.val = 1 then ((s.reg q).toNat : ℤ) else 0 := by
    rw [SoapState.below_strand]; by_cases hr : 0 < r.val
    · simp only [hr, ↓reduceDIte]; symm
      rw [Finset.sum_eq_single ⟨r.val - 1, by omega⟩]
      · exact ite_eq_left_iff.mpr fun hn ↦ absurd (by dsimp; omega) hn
      · intro q _ hq
        exact ite_eq_right_iff.mpr fun _ ↦ absurd (Fin.ext (by change q.val = r.val - 1; omega)) hq
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hr, ↓reduceDIte, Bool.toNat_false, Nat.cast_zero]; symm
      exact Finset.sum_eq_zero fun q _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega
  have ha : ((s.above (strandSucc r)).toNat : ℤ) =
      ∑ q : Fin (n - 1), if (q.val : ℤ) - r.val = 1 then ((s.reg q).toNat : ℤ) else 0 := by
    rw [SoapState.above_strandSucc]; by_cases hr : r.val + 1 < n - 1
    · simp only [hr, ↓reduceDIte]; symm
      rw [Finset.sum_eq_single ⟨r.val + 1, hr⟩]
      · exact ite_eq_left_iff.mpr fun hn ↦ absurd (by dsimp; omega) hn
      · intro q _ hq
        exact ite_eq_right_iff.mpr fun _ ↦ absurd (Fin.ext (by change q.val = r.val + 1; omega)) hq
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hr, ↓reduceDIte, Bool.toNat_false, Nat.cast_zero]; symm
      exact Finset.sum_eq_zero fun q _ ↦ ite_eq_right_iff.mpr fun _ ↦ by have := q.isLt; omega
  rw [hb, ha, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases h1 : (r.val : ℤ) - q.val = 1 <;> by_cases h2 : (q.val : ℤ) - r.val = 1
  · omega
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma adjIndicatorSum_step_diff (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (py px j : Fin β.length) :
    adjIndicatorSum (soapFilm u β py (j.val + 1)) (soapFilm u β px (j.val + 1)) -
        adjIndicatorSum (soapFilm u β py j.val) (soapFilm u β px j.val) =
      (multRight u β py j - multLeft u β py j) * (multTop u β px j + multBot u β px j) +
        (multRight u β px j - multLeft u β px j) * (multTop u β py j + multBot u β py j) := by
  set sy1 := soapFilm u β py (j.val + 1); set sy0 := soapFilm u β py j.val
  set sx1 := soapFilm u β px (j.val + 1); set sx0 := soapFilm u β px j.val
  set r := β[j]
  have hy_ne : ∀ q : Fin (n - 1), q ≠ r → sy0.reg q = sy1.reg q :=
    fun q hq ↦ soapFilm_reg_of_ne u β py j hq
  have hx_ne : ∀ q : Fin (n - 1), q ≠ r → sx0.reg q = sx1.reg q :=
    fun q hq ↦ soapFilm_reg_of_ne u β px j hq
  rw [adjIndicatorSum, adjIndicatorSum, ← Finset.sum_sub_distrib]
  have hsum1 :
      (∑ p : Fin (n - 1),
        ((∑ q : Fin (n - 1), if (p.val : ℤ) - q.val = 1 ∨ (q.val : ℤ) - p.val = 1 then
            ((sy1.reg p).toNat : ℤ) * ((sx1.reg q).toNat : ℤ) else 0) -
        ∑ q : Fin (n - 1), if (p.val : ℤ) - q.val = 1 ∨ (q.val : ℤ) - p.val = 1 then
            ((sy0.reg p).toNat : ℤ) * ((sx0.reg q).toNat : ℤ) else 0)) =
      ∑ p : Fin (n - 1), ∑ q : Fin (n - 1),
        ((if p = r then (((sy1.reg r).toNat : ℤ) - ((sy0.reg r).toNat : ℤ)) *
            (if (r.val : ℤ) - q.val = 1 ∨ (q.val : ℤ) - r.val = 1 then
              ((sx1.reg q).toNat : ℤ) else 0) else 0) +
         (if q = r then (((sx1.reg r).toNat : ℤ) - ((sx0.reg r).toNat : ℤ)) *
            (if (p.val : ℤ) - r.val = 1 ∨ (r.val : ℤ) - p.val = 1 then
              ((sy1.reg p).toNat : ℤ) else 0) else 0)) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hpr : p = r <;> by_cases hqr : q = r
    · subst hpr; subst hqr; simp
    · subst hpr; rw [hx_ne q hqr]; simp only [↓reduceIte, hqr]; split_ifs <;> ring
    · subst hqr; rw [hy_ne p hpr]; simp only [hpr, ↓reduceIte]; split_ifs <;> ring
    · rw [hy_ne p hpr, hx_ne q hqr]; simp [hpr, hqr]
  rw [hsum1]; simp only [Finset.sum_add_distrib]
  have hL :
      (∑ p : Fin (n - 1), ∑ q : Fin (n - 1),
        if p = r then (((sy1.reg r).toNat : ℤ) - ((sy0.reg r).toNat : ℤ)) *
            (if (r.val : ℤ) - q.val = 1 ∨ (q.val : ℤ) - r.val = 1 then
              ((sx1.reg q).toNat : ℤ) else 0) else 0) =
      (multRight u β py j - multLeft u β py j) * (multTop u β px j + multBot u β px j) := by
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte, ← Finset.mul_sum, sum_adj_reg_eq_below_add_above]
      rw [multRight_def, multLeft_def, multTop_def, multBot_def]; ring
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR :
      (∑ p : Fin (n - 1), ∑ q : Fin (n - 1),
        if q = r then (((sx1.reg r).toNat : ℤ) - ((sx0.reg r).toNat : ℤ)) *
            (if (p.val : ℤ) - r.val = 1 ∨ (r.val : ℤ) - p.val = 1 then
              ((sy1.reg p).toNat : ℤ) else 0) else 0) =
      (multRight u β px j - multLeft u β px j) * (multTop u β py j + multBot u β py j) := by
    rw [Finset.sum_comm, Finset.sum_eq_single r]
    · simp only [↓reduceIte, ← Finset.mul_sum]
      have hsymm :
          (∑ p : Fin (n - 1), if (p.val : ℤ) - r.val = 1 ∨ (r.val : ℤ) - p.val = 1 then
              ((sy1.reg p).toNat : ℤ) else 0) =
          (∑ p : Fin (n - 1), if (r.val : ℤ) - p.val = 1 ∨ (p.val : ℤ) - r.val = 1 then
              ((sy1.reg p).toNat : ℤ) else 0) :=
        Finset.sum_congr rfl fun p _ ↦ by
          by_cases h : (p.val : ℤ) - r.val = 1 ∨ (r.val : ℤ) - p.val = 1
          · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
              ite_eq_left_iff.mpr fun hn ↦ absurd h.symm hn]
          · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h,
              ite_eq_right_iff.mpr fun hp ↦ absurd hp.symm h]
      rw [hsymm, sum_adj_reg_eq_below_add_above, multRight_def, multLeft_def,
        multTop_def, multBot_def]; ring
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR]

private lemma multLeft_crossing_eq {u : Equiv.Perm (Fin n)} {β : List (Fin (n - 1))}
    {j : Fin β.length} (hbf : isBridge u β j = false) (p : Fin β.length) :
    multLeft u β p j = multTop u β p j + multBot u β p j - multRight u β p j := by
  have hrd := (isBridge_eq_false_iff_isRightDescent u β j).mp hbf
  by_cases hlt : j.val < p.val
  · have hm := soapFilm_isMonotoneFor u β p (j.val + 1) (by omega)
    rw [multLeft_def, soapFilm_step u β p hlt,
      show (⟨j.val, by omega⟩ : Fin β.length) = j from rfl, soapStep_def, hbf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hint := soapCrossingStep_reg_int hm hrd β[j]
    simp only [↓reduceIte] at hint
    rw [hint, multTop_def, multBot_def, multRight_def]; ring
  · by_cases hp : isBridge u β p = true
    · have hne : j.val ≠ p.val := fun hjp ↦ by
        obtain rfl : j = p := Fin.ext hjp; simp [hp] at hbf
      rw [multLeft_def, multRight_def, multTop_def, multBot_def,
        soapFilm_gt u β p (by omega), soapFilm_gt u β p (by omega)]; simp
    · rw [multLeft_def, multRight_def, multTop_def, multBot_def,
        soapFilm_of_not_isBridge u β (Bool.eq_false_iff.mpr hp),
        soapFilm_of_not_isBridge u β (Bool.eq_false_iff.mpr hp)]; simp

/-- **Mutable Integrality Theorem**: for every `y : Fin (numVertices u β)` and mutable index
`k : Fin (numMutable u β)`, the entry `halfArrowMatrix u β y (mutableEmb u β k)` is an integer. -/
public theorem halfArrowMatrix_mutable_int (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (y : Fin (numVertices u β)) (k : Fin (numMutable u β)) :
    ∃ z : ℤ, halfArrowMatrix u β y (mutableEmb u β k) = (z : ℚ) := by
  set py := (orderedBridges u β)[y.val]'(by rw [← numVertices_def]; exact y.isLt)
  set px := (orderedBridges u β)[(mutableEmb u β k).val]'(by
    rw [← numVertices_def]; exact (mutableEmb u β k).isLt)
  -- Step 1: Show the step difference between `localDoubleHalfArrow` and `adjIndicatorSum`
  -- is even at every position `j` (both at bridges and at linearized crossings).
  have hstep_even : ∀ j : Fin β.length,
      Even ((if isBridge u β j then localDoubleHalfArrow u β py px j else 0) -
        (adjIndicatorSum (soapFilm u β py (j.val + 1)) (soapFilm u β px (j.val + 1)) -
          adjIndicatorSum (soapFilm u β py j.val) (soapFilm u β px j.val))) := by
    intro j; rw [adjIndicatorSum_step_diff]
    by_cases hbj : isBridge u β j = true
    · rw [hbj]; simp only [↓reduceIte, localDoubleHalfArrow_def]
      exact ⟨(multLeft u β py j * multRight u β px j - multLeft u β px j * multRight u β py j) -
        (multRight u β px j - multLeft u β px j) * (multTop u β py j + multBot u β py j), by ring⟩
    · have hbf := Bool.eq_false_iff.mpr hbj
      rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte, zero_sub]
      rw [multLeft_crossing_eq hbf py, multLeft_crossing_eq hbf px]
      exact ⟨-(multRight u β py j * (multTop u β px j + multBot u β px j) +
        multRight u β px j * (multTop u β py j + multBot u β py j) -
        (multTop u β py j + multBot u β py j) * (multTop u β px j + multBot u β px j)), by ring⟩
  -- Step 2: Telescope the `adjIndicatorSum` difference across all `0 ≤ j < β.length`, using
  -- vanishing of the mutable soap film at slice `0` and at slice `β.length`.
  have hsum_even :
      Even (∑ j : Fin β.length,
        ((if isBridge u β j then localDoubleHalfArrow u β py px j else 0) -
          (adjIndicatorSum (soapFilm u β py (j.val + 1)) (soapFilm u β px (j.val + 1)) -
            adjIndicatorSum (soapFilm u β py j.val) (soapFilm u β px j.val)))) :=
    Finset.even_sum _ fun j _ ↦ hstep_even j
  have htele :
      (∑ j : Fin β.length,
        (adjIndicatorSum (soapFilm u β py (j.val + 1)) (soapFilm u β px (j.val + 1)) -
          adjIndicatorSum (soapFilm u β py j.val) (soapFilm u β px j.val))) =
      adjIndicatorSum (soapFilm u β py β.length) (soapFilm u β px β.length) -
        adjIndicatorSum (soapFilm u β py 0) (soapFilm u β px 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun t ↦
      adjIndicatorSum (soapFilm u β py (t + 1)) (soapFilm u β px (t + 1)) -
        adjIndicatorSum (soapFilm u β py t) (soapFilm u β px t))]
    exact Finset.sum_range_sub (fun t ↦ adjIndicatorSum (soapFilm u β py t) (soapFilm u β px t))
      β.length
  have hpx0 : adjIndicatorSum (soapFilm u β py 0) (soapFilm u β px 0) = 0 := by
    have hreg := soapFilm_zero_mutableEmb_reg u β k
    simp only [val_mutableEmb] at hreg
    simp [adjIndicatorSum, px, hreg]
  have hpxL : adjIndicatorSum (soapFilm u β py β.length) (soapFilm u β px β.length) = 0 := by
    rw [soapFilm_gt u β px px.isLt]; simp [adjIndicatorSum]
  -- Step 3: Conclude that the rational sum divides evenly by `2` into `ℤ`.
  rw [Finset.sum_sub_distrib, htele, hpxL, hpx0, sub_zero, sub_zero] at hsum_even
  obtain ⟨z, hz⟩ := hsum_even
  refine ⟨z, ?_⟩
  rw [congrFun (congrFun (halfArrowMatrix_def u β) y) (mutableEmb u β k), Matrix.of_apply]
  dsimp only
  have hdiv :
      (∑ j : Fin β.length,
        if isBridge u β j then (localDoubleHalfArrow u β py px j : ℚ) / 2 else 0) =
      ((∑ j : Fin β.length,
        if isBridge u β j then localDoubleHalfArrow u β py px j else 0 : ℤ) : ℚ) / 2 := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [hdiv, hz]; push_cast; ring

/-- Extended exchange matrix $B^{u, \beta} \in M_{(m+f) \times m}(\mathbb{Z})$ of the plabic
quiver, formed by the mutable columns of `halfArrowMatrix u β`. -/
@[expose] public def plabicExtendedMatrix (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    Matrix (Fin (numVertices u β)) (Fin (numMutable u β)) ℤ :=
  Matrix.of fun y k ↦ Int.floor (halfArrowMatrix u β y (mutableEmb u β k))

/-- Definitional unfolding of `plabicExtendedMatrix`. -/
public theorem plabicExtendedMatrix_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    plabicExtendedMatrix u β =
      Matrix.of fun y k ↦ Int.floor (halfArrowMatrix u β y (mutableEmb u β k)) := by rfl

/-- Entrywise evaluation of `plabicExtendedMatrix`. -/
public theorem plabicExtendedMatrix_apply (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (y : Fin (numVertices u β)) (k : Fin (numMutable u β)) :
    plabicExtendedMatrix u β y k = Int.floor (halfArrowMatrix u β y (mutableEmb u β k)) := by rfl

/-- Casting an entry of `plabicExtendedMatrix` to `ℚ` recovers `halfArrowMatrix`. -/
@[simp] public theorem plabicExtendedMatrix_cast (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (y : Fin (numVertices u β)) (k : Fin (numMutable u β)) :
    ((plabicExtendedMatrix u β y k : ℤ) : ℚ) = halfArrowMatrix u β y (mutableEmb u β k) := by
  obtain ⟨z, hz⟩ := halfArrowMatrix_mutable_int u β y k
  rw [plabicExtendedMatrix_apply, hz, Int.floor_intCast]

/-- Mutable diagonal entries of `plabicExtendedMatrix` vanish. -/
@[simp] public theorem plabicExtendedMatrix_self (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (k : Fin (numMutable u β)) : plabicExtendedMatrix u β (mutableEmb u β k) k = 0 :=
  Int.cast_injective (α := ℚ) (by simp)

/-- The principal mutable submatrix of `plabicExtendedMatrix` is skew-symmetric. -/
public theorem plabicExtendedMatrix_mutable_swap (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (k₁ k₂ : Fin (numMutable u β)) :
    plabicExtendedMatrix u β (mutableEmb u β k₁) k₂ =
      -plabicExtendedMatrix u β (mutableEmb u β k₂) k₁ :=
  Int.cast_injective (α := ℚ) (by
    rw [Int.cast_neg, plabicExtendedMatrix_cast, plabicExtendedMatrix_cast, halfArrowMatrix_swap])

/-- Bundled skew-symmetric `TauCeti.ExchangeMatrix` of the 3D plabic quiver along
`mutableEmb u β` when `u` is a subword of `β`. -/
@[expose] public def plabicExchangeMatrix (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (_hsub : IsSubword u β) : TauCeti.ExchangeMatrix (mutableEmb u β) where
  matrix := plabicExtendedMatrix u β
  symmetrizer := fun _ ↦ 1
  isSkewSymmetrizer :=
    { pos := fun _ ↦ Int.one_pos
      mul_apply := fun k₁ k₂ ↦ by simp [plabicExtendedMatrix_mutable_swap u β k₁ k₂] }

/-- Definitional unfolding of `plabicExchangeMatrix`. -/
public theorem plabicExchangeMatrix_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (hsub : IsSubword u β) :
    plabicExchangeMatrix u β hsub =
      ⟨plabicExtendedMatrix u β, fun _ ↦ 1,
        ⟨fun _ ↦ Int.one_pos, fun k₁ k₂ ↦ by
          simp [plabicExtendedMatrix_mutable_swap u β k₁ k₂]⟩⟩ := by rfl

/-- Underlying matrix of `plabicExchangeMatrix`. -/
@[simp] public theorem plabicExchangeMatrix_matrix (u : Equiv.Perm (Fin n))
    (β : List (Fin (n - 1))) (hsub : IsSubword u β) :
    (plabicExchangeMatrix u β hsub).matrix = plabicExtendedMatrix u β := by rfl

/-- Symmetrizer of `plabicExchangeMatrix` is identically `1`. -/
@[simp] public theorem plabicExchangeMatrix_symmetrizer (u : Equiv.Perm (Fin n))
    (β : List (Fin (n - 1))) (hsub : IsSubword u β) :
    (plabicExchangeMatrix u β hsub).symmetrizer = fun _ ↦ 1 := by rfl

/-- Initial ice cluster seed of the 3D plabic quiver over a field `k`. -/
@[expose] public noncomputable def plabicInitialSeed (k : Type*) [Field k]
    (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) (hsub : IsSubword u β) :
    IceSeed (Fin (numVertices u β)) (Fin (numMutable u β))
      (FractionRing (MvPolynomial (Fin (numVertices u β)) k)) (mutableEmb u β) :=
  initialSeed k (plabicExchangeMatrix u β hsub)

/-- Definitional unfolding of `plabicInitialSeed`. -/
public theorem plabicInitialSeed_def (k : Type*) [Field k] (u : Equiv.Perm (Fin n))
    (β : List (Fin (n - 1))) (hsub : IsSubword u β) :
    plabicInitialSeed k u β hsub = initialSeed k (plabicExchangeMatrix u β hsub) := by rfl

/-- Initial cluster variables of `plabicInitialSeed`. -/
@[simp] public theorem plabicInitialSeed_x (k : Type*) [Field k] (u : Equiv.Perm (Fin n))
    (β : List (Fin (n - 1))) (hsub : IsSubword u β) (x : Fin (numVertices u β)) :
    (plabicInitialSeed k u β hsub).x x =
      algebraMap (MvPolynomial (Fin (numVertices u β)) k)
        (FractionRing (MvPolynomial (Fin (numVertices u β)) k)) (MvPolynomial.X x) := by
  rw [plabicInitialSeed_def, initialSeed_x]

/-- Exchange matrix field of `plabicInitialSeed`. -/
@[simp] public theorem plabicInitialSeed_B (k : Type*) [Field k] (u : Equiv.Perm (Fin n))
    (β : List (Fin (n - 1))) (hsub : IsSubword u β) :
    (plabicInitialSeed k u β hsub).B = plabicExtendedMatrix u β := by
  rw [plabicInitialSeed_def, initialSeed_B, plabicExchangeMatrix_matrix]

/-- Extended cluster `k`-algebra $\mathcal{A}(Q_{u, \beta})$ generated by cluster variables and
frozen inverses of `plabicInitialSeed k u β hsub`. -/
@[expose] public noncomputable def plabicClusterAlgebra (k : Type*) [Field k]
    (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) (hsub : IsSubword u β) :
    Subalgebra k (FractionRing (MvPolynomial (Fin (numVertices u β)) k)) :=
  (plabicInitialSeed k u β hsub).clusterAlgebra k

/-- Definitional unfolding of `plabicClusterAlgebra`. -/
public theorem plabicClusterAlgebra_def (k : Type*) [Field k] (u : Equiv.Perm (Fin n))
    (β : List (Fin (n - 1))) (hsub : IsSubword u β) :
    plabicClusterAlgebra k u β hsub = (plabicInitialSeed k u β hsub).clusterAlgebra k := by rfl

end PlabicQuiverAndExchange

end PaperLib.AlgebraicGeometry.FlagVariety
