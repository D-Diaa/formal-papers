/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Linarith

/-!
# Lenstra–Shmoys–Tardos LP Rounding over Linearly Ordered Fields

This module formalizes the general polyhedral–combinatorial core of the Lenstra–Shmoys–Tardos
(1990) LP rounding theorem for scheduling unrelated parallel machines ($R \parallel C_{\max}$)
over an arbitrary linearly ordered field $K$ and finite job and machine index types $I$ and $M$,
under standard Lean axioms.

## Main definitions

- `PaperLib.Optimization.UnrelatedMachineRounding.IsFeasibleFractional`: feasibility of a
  fractional assignment matrix $x : I \to M \to K$ for processing times $p$ and capacities $C$.
- `PaperLib.Optimization.UnrelatedMachineRounding.supportEdges`: positive-support edge set
  $E(x) = \{(i, j) : x_{ij} > 0\}$.
- `PaperLib.Optimization.UnrelatedMachineRounding.machineSupport`: machine support fiber
  $N_x(i) = \{j \in M : x_{ij} > 0\}$.
- `PaperLib.Optimization.UnrelatedMachineRounding.assignedLoad`: machine load
  $\sum_{\sigma(i) = j} p_{ij}$ under an integral assignment $\sigma : I \to M$.
- `PaperLib.Optimization.UnrelatedMachineRounding.supportMaxProc`: maximum positive-support
  processing time $p^{\max}_j(p, x)$ on machine $j$ (defaulting to $0$ on empty support).
- `PaperLib.Optimization.UnrelatedMachineRounding.supportConstraintMap`: support-restricted
  assignment–load linear operator $A_{p, E} : (E \to K) \to_K (I \oplus M \to K)$.

## Main results

- `PaperLib.Optimization.UnrelatedMachineRounding.nullspace_pivot`: a nonzero kernel vector of
  $A_{p, E(x)}$ yields a strict support-reducing pivot preserving feasibility and machine loads.
- `PaperLib.Optimization.UnrelatedMachineRounding.exists_sparse_feasible_fractional`: existence
  of a feasible fractional assignment $x^*$ with $E(x^*) \subseteq E(x)$, identical machine loads,
  and $\ker(A_{p, E(x^*)}) = \bot$.
- `PaperLib.Optimization.UnrelatedMachineRounding.card_inter_supportEdges_le`: bipartite density
  bound $|E \cap (S \times T)| \le |S| + |T|$ whenever $\ker(A_{p, E}) = \bot$.
- `PaperLib.Optimization.UnrelatedMachineRounding.hall_condition_of_ker_eq_bot`: Hall's marriage
  condition on jobs of support degree at least $2$.
- `PaperLib.Optimization.UnrelatedMachineRounding.lenstraShmoysTardos_rounding`: general
  Lenstra–Shmoys–Tardos LP rounding theorem over any linearly ordered field.
- `PaperLib.Optimization.UnrelatedMachineRounding.lenstraShmoysTardos_rounding_real_fin`:
  specialization to $\mathbb{R}$ and finite index types `Fin n`, `Fin m`.

## References

- J. K. Lenstra, D. B. Shmoys, and É. Tardos, *Approximation algorithms for scheduling unrelated
  parallel machines*, Mathematical Programming **46** (1990), 259–271,
  `doi:10.1007/BF01585745`.
- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, Springer, 2012,
  `doi:10.1007/3-540-29297-7`.
-/

public section

namespace PaperLib.Optimization.UnrelatedMachineRounding

open scoped BigOperators

section Formulation

variable {K : Type*} {I M : Type*}

/-- A fractional assignment matrix `x : I → M → K` is feasible for processing times `p` and
capacities `C` if all entries are nonnegative, every job sums to `1`, and every machine's
fractional load is at most `C j`. -/
@[expose]
def IsFeasibleFractional [Semiring K] [PartialOrder K] [Fintype I] [Fintype M]
    (p : I → M → K) (C : M → K) (x : I → M → K) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i, ∑ j : M, x i j = 1) ∧ (∀ j, ∑ i : I, p i j * x i j ≤ C j)

/-- Positive-support edge set `E(x) = {(i, j) ∈ I × M | 0 < x i j}`. -/
@[expose]
def supportEdges [Zero K] [LT K] [DecidableLT K] [Fintype I] [Fintype M]
    (x : I → M → K) : Finset (I × M) :=
  Finset.univ.filter fun e ↦ 0 < x e.1 e.2

/-- Machine support fiber `N_x(i) = {j ∈ M | 0 < x i j}` for job `i`. -/
@[expose]
def machineSupport [Zero K] [LT K] [DecidableLT K] [Fintype M]
    (x : I → M → K) (i : I) : Finset M :=
  Finset.univ.filter fun j ↦ 0 < x i j

/-- Assigned processing load on machine `j` under integral assignment `σ : I → M`. -/
@[expose]
def assignedLoad [AddCommMonoid K] [Fintype I] [DecidableEq M]
    (p : I → M → K) (σ : I → M) (j : M) : K :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ σ i = j), p i j

/-- Maximum positive-support processing time on machine `j`, defaulting to `0` when no job has
positive fractional assignment on machine `j`. -/
@[expose]
def supportMaxProc [Zero K] [LinearOrder K] [Fintype I]
    (p : I → M → K) (x : I → M → K) (j : M) : K :=
  let S := Finset.univ.filter fun i : I ↦ 0 < x i j
  if h : S.Nonempty then S.sup' h (fun i ↦ p i j) else 0

/-- Membership characterization for `supportEdges`. -/
@[simp]
theorem mem_supportEdges [Zero K] [LT K] [DecidableLT K] [Fintype I] [Fintype M]
    {x : I → M → K} {e : I × M} :
    e ∈ supportEdges x ↔ 0 < x e.1 e.2 := by
  simp [supportEdges]

/-- Membership characterization for `machineSupport`. -/
@[simp]
theorem mem_machineSupport [Zero K] [LT K] [DecidableLT K] [Fintype M]
    {x : I → M → K} {i : I} {j : M} :
    j ∈ machineSupport x i ↔ 0 < x i j := by
  simp [machineSupport]

/-- When there is a unique job, the assigned load on its machine equals its processing time. -/
theorem assignedLoad_of_unique [AddCommMonoid K] [Unique I] [DecidableEq M]
    (p : I → M → K) (σ : I → M) :
    assignedLoad p σ (σ default) = p default (σ default) := by
  have hf : (Finset.univ.filter fun i : I ↦ σ i = σ default) = {default} := by
    ext i
    simp [Unique.eq_default i]
  dsimp only [assignedLoad]
  rw [hf, Finset.sum_singleton]

end Formulation

section BasicProperties

section FieldProps

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I M : Type*} [Fintype I] [Fintype M]

/-- If there is at least one job and a feasible fractional assignment exists, then the machine
type is nonempty. -/
theorem nonempty_machines_of_nonempty_jobs [Nonempty I]
    {p : I → M → K} {C : M → K} {x : I → M → K}
    (hx : IsFeasibleFractional p C x) : Nonempty M := by
  by_contra hM
  rw [not_nonempty_iff] at hM
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hsum := hx.2.1 i₀
  simp [Finset.univ_eq_empty] at hsum

/-- Every job has nonempty machine support under a feasible fractional assignment. -/
theorem machineSupport_nonempty {p : I → M → K} {C : M → K} {x : I → M → K}
    (hx : IsFeasibleFractional p C x) (i : I) :
    (machineSupport x i).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hzero : ∀ j : M, x i j = 0 := fun j ↦ by
    have hnot : j ∉ machineSupport x i := by simp [hempty]
    rw [mem_machineSupport] at hnot
    exact le_antisymm (le_of_not_gt hnot) (hx.1 i j)
  have hsum := hx.2.1 i
  simp [hzero] at hsum

/-- A job has machine support cardinality `1` if and only if it is integrally assigned (`x i j = 1`
for some machine `j`, with `x i j' = 0` for all `j' ≠ j`). -/
theorem card_machineSupport_eq_one_iff
    {p : I → M → K} {C : M → K} {x : I → M → K}
    (hx : IsFeasibleFractional p C x) (i : I) :
    (machineSupport x i).card = 1 ↔ ∃ j : M, x i j = 1 ∧ ∀ j' ≠ j, x i j' = 0 := by
  classical
  constructor
  · intro hcard
    rw [Finset.card_eq_one] at hcard
    obtain ⟨j, hj⟩ := hcard
    have hother : ∀ j' ≠ j, x i j' = 0 := fun j' hj' ↦ by
      have hnot : j' ∉ machineSupport x i := by simp [hj, hj']
      rw [mem_machineSupport] at hnot
      exact le_antisymm (le_of_not_gt hnot) (hx.1 i j')
    refine ⟨j, ?_, hother⟩
    have hsum := hx.2.1 i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum
    have hrest : ∑ j' ∈ Finset.univ.erase j, x i j' = 0 :=
      Finset.sum_eq_zero fun j' hj' ↦ hother j' (Finset.ne_of_mem_erase hj')
    linarith
  · rintro ⟨j, hj1, hother⟩
    have hset : machineSupport x i = {j} := by
      ext j'
      simp only [mem_machineSupport, Finset.mem_singleton]
      constructor
      · intro hpos
        by_contra hne
        have := hother j' hne
        linarith
      · rintro rfl
        linarith
    simp [hset]

end FieldProps

section SupportMaxProps

variable {K : Type*} [Zero K] [LinearOrder K]
variable {I M : Type*} [Fintype I]

/-- `supportMaxProc p x j` is nonnegative whenever processing times are nonnegative. -/
theorem supportMaxProc_nonneg {p : I → M → K} (hp : ∀ i j, 0 ≤ p i j)
    (x : I → M → K) (j : M) : 0 ≤ supportMaxProc p x j := by
  dsimp only [supportMaxProc]
  split_ifs with h
  · obtain ⟨i₀, hi₀⟩ := h
    exact le_trans (hp i₀ j) (Finset.le_sup' (fun i ↦ p i j) hi₀)
  · exact le_rfl

/-- Every positive-support processing time on machine `j` is bounded by `supportMaxProc p x j`. -/
theorem le_supportMaxProc {p : I → M → K} {x : I → M → K} {i : I} {j : M}
    (hpos : 0 < x i j) : p i j ≤ supportMaxProc p x j := by
  dsimp only [supportMaxProc]
  have hi : i ∈ Finset.univ.filter (fun i : I ↦ 0 < x i j) := by simpa using hpos
  have hne : (Finset.univ.filter (fun i : I ↦ 0 < x i j)).Nonempty := ⟨i, hi⟩
  split_ifs
  exact Finset.le_sup' (fun i ↦ p i j) hi

/-- Upper bound on `supportMaxProc p x j`: if `0 ≤ b` and `p i j ≤ b` for every job `i` with
`0 < x i j`, then `supportMaxProc p x j ≤ b`. -/
theorem supportMaxProc_le {p : I → M → K} {x : I → M → K} {j : M} {b : K}
    (hb : 0 ≤ b) (h : ∀ i : I, 0 < x i j → p i j ≤ b) :
    supportMaxProc p x j ≤ b := by
  dsimp only [supportMaxProc]
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun i hi ↦ h i (Finset.mem_filter.mp hi).2
  · exact hb

/-- Shrinking the positive support of `x` cannot increase `supportMaxProc`. -/
theorem supportMaxProc_mono_of_subset [Fintype M]
    {p : I → M → K} (hp : ∀ i j, 0 ≤ p i j) {x y : I → M → K}
    (hsub : supportEdges y ⊆ supportEdges x) (j : M) :
    supportMaxProc p y j ≤ supportMaxProc p x j := by
  refine supportMaxProc_le (supportMaxProc_nonneg hp x j) fun i hypos ↦ ?_
  have he : (i, j) ∈ supportEdges x := hsub (mem_supportEdges.mpr hypos)
  exact le_supportMaxProc (mem_supportEdges.mp he)

end SupportMaxProps

end BasicProperties

section SupportReduction

section MapDef

variable {K : Type*} [CommSemiring K]
variable {I M : Type*} [DecidableEq I] [DecidableEq M]

/-- The support-restricted assignment–load `K`-linear operator
`A_{p, E} : (E → K) →ₗ[K] (I ⊕ M → K)`, summing incident edge entries at job rows `inl i` and
`p_{ij}`-weighted edge entries at machine rows `inr j`. -/
@[expose]
def supportConstraintMap (p : I → M → K) (E : Finset (I × M)) :
    (↥E → K) →ₗ[K] (I ⊕ M → K) where
  toFun d := fun
    | Sum.inl i => ∑ e : ↥E, if e.1.1 = i then d e else 0
    | Sum.inr j => ∑ e : ↥E, if e.1.2 = j then p e.1.1 j * d e else 0
  map_add' d₁ d₂ := by
    ext r
    cases r with
    | inl i =>
      simp only [Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> simp
    | inr j =>
      simp only [Pi.add_apply, mul_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> simp
  map_smul' c d := by
    ext r
    cases r with
    | inl i =>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> simp
    | inr j =>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs
      · exact (mul_left_comm c _ _).symm
      · simp

/-- Evaluation of `supportConstraintMap` at a job row `Sum.inl i`. -/
theorem supportConstraintMap_inl (p : I → M → K) (E : Finset (I × M))
    (d : ↥E → K) (i : I) :
    supportConstraintMap p E d (Sum.inl i) =
      ∑ e : ↥E, if e.1.1 = i then d e else 0 :=
  rfl

/-- Evaluation of `supportConstraintMap` at a machine row `Sum.inr j`. -/
theorem supportConstraintMap_inr (p : I → M → K) (E : Finset (I × M))
    (d : ↥E → K) (j : M) :
    supportConstraintMap p E d (Sum.inr j) =
      ∑ e : ↥E, if e.1.2 = j then p e.1.1 j * d e else 0 :=
  rfl

/-- Fiber-sum evaluation of `supportConstraintMap` at a job row `Sum.inl i`. -/
theorem supportConstraintMap_inl_eq_sum_fiber [Fintype M] (p : I → M → K) (E : Finset (I × M))
    (d : ↥E → K) (i : I) :
    supportConstraintMap p E d (Sum.inl i) =
      ∑ j : M, if h : (i, j) ∈ E then d ⟨(i, j), h⟩ else 0 := by
  rw [supportConstraintMap_inl, ← Finset.sum_filter (p := fun e : ↥E ↦ e.1.1 = i) (f := d)]
  have hR : (∑ j : M, if h : (i, j) ∈ E then d ⟨(i, j), h⟩ else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : M ↦ (i, j) ∈ E),
        if h : (i, j) ∈ E then d ⟨(i, j), h⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl
  rw [hR]
  refine Finset.sum_bij' (fun e _ ↦ e.1.2)
    (fun j hj ↦ ⟨(i, j), (Finset.mem_filter.mp hj).2⟩)
    (fun e he ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rw [← he]
      exact e.2)
    (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢)
    (fun e he ↦ Subtype.ext (Prod.ext (Finset.mem_filter.mp he).2.symm rfl))
    (fun _ _ ↦ rfl)
    (fun e he ↦ by
      have hfst : e.1.1 = i := (Finset.mem_filter.mp he).2
      have heE : (i, e.1.2) ∈ E := by rw [← hfst]; exact e.2
      simp only [heE, ↓reduceDIte]
      exact congrArg d (Subtype.ext (Prod.ext hfst rfl)))

/-- Fiber-sum evaluation of `supportConstraintMap` at a machine row `Sum.inr j`. -/
theorem supportConstraintMap_inr_eq_sum_fiber [Fintype I] (p : I → M → K) (E : Finset (I × M))
    (d : ↥E → K) (j : M) :
    supportConstraintMap p E d (Sum.inr j) =
      ∑ i : I, if h : (i, j) ∈ E then p i j * d ⟨(i, j), h⟩ else 0 := by
  rw [supportConstraintMap_inr,
    ← Finset.sum_filter (p := fun e : ↥E ↦ e.1.2 = j) (f := fun e ↦ p e.1.1 j * d e)]
  have hR : (∑ i : I, if h : (i, j) ∈ E then p i j * d ⟨(i, j), h⟩ else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : I ↦ (i, j) ∈ E),
        if h : (i, j) ∈ E then p i j * d ⟨(i, j), h⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl
  rw [hR]
  refine Finset.sum_bij' (fun e _ ↦ e.1.1)
    (fun i hi ↦ ⟨(i, j), (Finset.mem_filter.mp hi).2⟩)
    (fun e he ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rw [← he]
      exact e.2)
    (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢)
    (fun e he ↦ Subtype.ext (Prod.ext rfl (Finset.mem_filter.mp he).2.symm))
    (fun _ _ ↦ rfl)
    (fun e he ↦ by
      have hsnd : e.1.2 = j := (Finset.mem_filter.mp he).2
      have heE : (e.1.1, j) ∈ E := by rw [← hsnd]; exact e.2
      simp only [heE, ↓reduceDIte]
      exact congrArg (fun x ↦ p e.1.1 j * d x) (Subtype.ext (Prod.ext rfl hsnd)))

end MapDef

section KerBounds

variable {K : Type*} [Field K]
variable {I M : Type*} [DecidableEq I] [DecidableEq M]

/-- Every nonzero vector in the kernel of `supportConstraintMap p E` has at least one strictly
negative coordinate. -/
theorem exists_neg_of_mem_ker_ne_zero [LinearOrder K] [IsStrictOrderedRing K]
    {p : I → M → K} {E : Finset (I × M)}
    {d : ↥E → K} (hd_ker : d ∈ LinearMap.ker (supportConstraintMap p E)) (hd_ne : d ≠ 0) :
    ∃ e : ↥E, d e < 0 := by
  by_contra hnonneg
  push Not at hnonneg
  obtain ⟨e₀, he₀⟩ := Function.ne_iff.mp hd_ne
  have hpos₀ : 0 < d e₀ := lt_of_le_of_ne (hnonneg e₀) (Ne.symm he₀)
  have hrow := congrFun (LinearMap.mem_ker.mp hd_ker) (Sum.inl e₀.1.1)
  simp only [supportConstraintMap_inl, Pi.zero_apply] at hrow
  have hge : d e₀ ≤ ∑ e : ↥E, if e.1.1 = e₀.1.1 then d e else 0 := by
    have hsingle : d e₀ = (if e₀.1.1 = e₀.1.1 then d e₀ else 0) := by simp
    rw [hsingle]
    refine Finset.single_le_sum (f := fun e : ↥E ↦ if e.1.1 = e₀.1.1 then d e else 0)
      (fun e _ ↦ ?_) (Finset.mem_univ e₀)
    split_ifs
    · exact hnonneg e
    · exact le_rfl
  linarith

/-- Bipartite edge-count density bound: if `LinearMap.ker (supportConstraintMap p E) = ⊥`, then
every induced bipartite subgraph `E ∩ (S × T)` has at most `|S| + |T|` edges. -/
theorem card_inter_supportEdges_le {p : I → M → K} {E : Finset (I × M)}
    (hker : LinearMap.ker (supportConstraintMap p E) = ⊥) (S : Finset I) (T : Finset M) :
    (E.filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ T).card ≤ S.card + T.card := by
  let E_ST := E.filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ T
  let extMap : (↥E_ST → K) →ₗ[K] (↥E → K) :=
    { toFun := fun f e ↦ if h : e.1 ∈ E_ST then f ⟨e.1, h⟩ else 0
      map_add' := fun f g ↦ by ext e; dsimp; split_ifs <;> simp
      map_smul' := fun c f ↦ by ext e; dsimp; split_ifs <;> simp }
  let resMap : (I ⊕ M → K) →ₗ[K] (↥S ⊕ ↥T → K) :=
    { toFun := fun v ↦ fun
        | Sum.inl i => v (Sum.inl i.1)
        | Sum.inr j => v (Sum.inr j.1)
      map_add' := fun v w ↦ by ext r; cases r <;> simp
      map_smul' := fun c v ↦ by ext r; cases r <;> simp }
  let compMap : (↥E_ST → K) →ₗ[K] (↥S ⊕ ↥T → K) :=
    resMap.comp ((supportConstraintMap p E).comp extMap)
  have hinj : Function.Injective compMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    have hcomp_zero : ∀ e : ↥E_ST, f e = 0 := by
      have hext_ker : extMap f ∈ LinearMap.ker (supportConstraintMap p E) := by
        rw [LinearMap.mem_ker]
        ext r
        cases r with
        | inl i =>
          by_cases hi : i ∈ S
          · have hres := congrFun hf (Sum.inl ⟨i, hi⟩)
            simpa [compMap, resMap] using hres
          · simp only [supportConstraintMap_inl, Pi.zero_apply]
            refine Finset.sum_eq_zero fun e _ ↦ ?_
            split_ifs with he1
            · change (if h : e.1 ∈ E_ST then f ⟨e.1, h⟩ else 0) = 0
              split_ifs with he2
              · have heS : e.1.1 ∈ S := (Finset.mem_filter.mp he2).2.1
                exact absurd (he1 ▸ heS) hi
              · rfl
            · rfl
        | inr j =>
          by_cases hj : j ∈ T
          · have hres := congrFun hf (Sum.inr ⟨j, hj⟩)
            simpa [compMap, resMap] using hres
          · simp only [supportConstraintMap_inr, Pi.zero_apply]
            refine Finset.sum_eq_zero fun e _ ↦ ?_
            split_ifs with he1
            · change p e.1.1 j * (if h : e.1 ∈ E_ST then f ⟨e.1, h⟩ else 0) = 0
              split_ifs with he2
              · have heT : e.1.2 ∈ T := (Finset.mem_filter.mp he2).2.2
                exact absurd (he1 ▸ heT) hj
              · simp
            · rfl
      rw [hker, Submodule.mem_bot] at hext_ker
      intro e
      have he_E : e.1 ∈ E := (Finset.mem_filter.mp e.2).1
      have h0 := congrFun hext_ker ⟨e.1, he_E⟩
      simpa [extMap, e.2] using h0
    ext e
    exact hcomp_zero e
  have hrank := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hrank
  exact hrank

end KerBounds

section PivotsAndHall

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I M : Type*} [Fintype I] [Fintype M] [DecidableEq I] [DecidableEq M]

/-- Single nullspace support-reduction pivot: given a feasible fractional assignment `x` and a
nonzero kernel vector `d` of `supportConstraintMap p (supportEdges x)`, pivoting by
`θ = min_{e ∈ E⁻} x_e / (-d_e)` yields a feasible fractional assignment `x'` with strictly smaller
support and identical machine loads. -/
theorem nullspace_pivot {p : I → M → K} {C : M → K} {x : I → M → K}
    (hx : IsFeasibleFractional p C x)
    {d : ↥(supportEdges x) → K}
    (hd_ker : d ∈ LinearMap.ker (supportConstraintMap p (supportEdges x)))
    (hd_ne : d ≠ 0) :
    ∃ (x' : I → M → K) (eStar : I × M),
      eStar ∈ supportEdges x ∧
      IsFeasibleFractional p C x' ∧
      supportEdges x' ⊆ (supportEdges x).erase eStar ∧
      (supportEdges x').card < (supportEdges x).card ∧
      ∀ j : M, ∑ i : I, p i j * x' i j = ∑ i : I, p i j * x i j := by
  let E := supportEdges x
  let E_neg : Finset (↥E) := Finset.univ.filter fun e ↦ d e < 0
  have hE_neg_ne : E_neg.Nonempty := by
    obtain ⟨e, he⟩ := exists_neg_of_mem_ker_ne_zero hd_ker hd_ne
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
  let ratio : ↥E → K := fun e ↦ x e.1.1 e.1.2 / (-d e)
  obtain ⟨eStar, heStar_mem, heStar_min⟩ := E_neg.exists_min_image ratio hE_neg_ne
  have heStar_neg : d eStar < 0 := (Finset.mem_filter.mp heStar_mem).2
  have hx_pos : ∀ e : ↥E, 0 < x e.1.1 e.1.2 := fun e ↦ mem_supportEdges.mp e.2
  let θ : K := ratio eStar
  have hθ_pos : 0 < θ := div_pos (hx_pos eStar) (neg_pos.mpr heStar_neg)
  let x' : I → M → K := fun i j ↦
    if h : (i, j) ∈ E then x i j + θ * d ⟨(i, j), h⟩ else 0
  have hx'_nonneg : ∀ i j, 0 ≤ x' i j := fun i j ↦ by
    dsimp only [x']
    split_ifs with h
    · by_cases hd : d ⟨(i, j), h⟩ < 0
      · have hle : θ ≤ ratio ⟨(i, j), h⟩ :=
          heStar_min ⟨(i, j), h⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
        have hmul := (le_div_iff₀ (neg_pos.mpr hd)).mp hle
        linarith
      · have hge : 0 ≤ d ⟨(i, j), h⟩ := le_of_not_gt hd
        linarith [hx_pos ⟨(i, j), h⟩, mul_nonneg (le_of_lt hθ_pos) hge]
    · exact le_rfl
  have hx'_row : ∀ i, ∑ j : M, x' i j = 1 := fun i ↦ by
    have hsplit : ∑ j : M, x' i j =
        (∑ j : M, if h : (i, j) ∈ E then x i j else 0) +
          θ * supportConstraintMap p E d (Sum.inl i) := by
      have h1 : ∀ j : M, x' i j =
          (if h : (i, j) ∈ E then x i j else 0) +
            θ * (if h : (i, j) ∈ E then d ⟨(i, j), h⟩ else 0) := fun j ↦ by
        dsimp only [x']
        split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← supportConstraintMap_inl_eq_sum_fiber p E d i]
    have hx_eq : (∑ j : M, if h : (i, j) ∈ E then x i j else 0) = ∑ j : M, x i j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · rfl
      · have hnot : ¬ (0 < x i j) := fun hp ↦ h (mem_supportEdges.mpr hp)
        exact (le_antisymm (le_of_not_gt hnot) (hx.1 i j)).symm
    have hker_i : supportConstraintMap p E d (Sum.inl i) = 0 :=
      congrFun (LinearMap.mem_ker.mp hd_ker) (Sum.inl i)
    rw [hsplit, hx_eq, hker_i, hx.2.1 i]
    ring
  have hx'_load : ∀ j, ∑ i : I, p i j * x' i j = ∑ i : I, p i j * x i j := fun j ↦ by
    have hsplit : ∑ i : I, p i j * x' i j =
        (∑ i : I, if h : (i, j) ∈ E then p i j * x i j else 0) +
          θ * supportConstraintMap p E d (Sum.inr j) := by
      have h1 : ∀ i : I, p i j * x' i j =
          (if h : (i, j) ∈ E then p i j * x i j else 0) +
            θ * (if h : (i, j) ∈ E then p i j * d ⟨(i, j), h⟩ else 0) := fun i ↦ by
        dsimp only [x']
        split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← supportConstraintMap_inr_eq_sum_fiber p E d j]
    have hx_eq :
        (∑ i : I, if h : (i, j) ∈ E then p i j * x i j else 0) = ∑ i : I, p i j * x i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · rfl
      · have hnot : ¬ (0 < x i j) := fun hp ↦ h (mem_supportEdges.mpr hp)
        have hzero : x i j = 0 := le_antisymm (le_of_not_gt hnot) (hx.1 i j)
        simp [hzero]
    have hker_j : supportConstraintMap p E d (Sum.inr j) = 0 :=
      congrFun (LinearMap.mem_ker.mp hd_ker) (Sum.inr j)
    rw [hsplit, hx_eq, hker_j]
    ring
  have hx'_feas : IsFeasibleFractional p C x' :=
    ⟨hx'_nonneg, hx'_row, fun j ↦ by rw [hx'_load j]; exact hx.2.2 j⟩
  have hsub : supportEdges x' ⊆ E.erase eStar.1 := by
    intro e he
    rw [mem_supportEdges] at he
    have he_E : e ∈ E := by
      by_contra hnot
      have : x' e.1 e.2 = 0 := by simp [x', hnot]
      linarith
    refine Finset.mem_erase.mpr ⟨?_, he_E⟩
    intro heq
    have hval : x' e.1 e.2 = 0 := by
      have h' : x' eStar.1.1 eStar.1.2 =
          x eStar.1.1 eStar.1.2 + (x eStar.1.1 eStar.1.2 / (-d eStar)) * d eStar := by
        simp [x', θ, ratio, eStar.2]
      have hne0 : d eStar ≠ 0 := ne_of_lt heStar_neg
      have hzero : x eStar.1.1 eStar.1.2 + (x eStar.1.1 eStar.1.2 / (-d eStar)) * d eStar = 0 := by
        field_simp [hne0]
        ring
      rw [heq]
      linarith [h', hzero]
    linarith
  have hcard : (supportEdges x').card < E.card :=
    lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem eStar.2)
  exact ⟨x', eStar.1, eStar.2, hx'_feas, hsub, hcard, hx'_load⟩

/-- Existence of a sparse feasible fractional assignment: every feasible fractional assignment `x`
can be reduced to a feasible fractional assignment `xStar` with
`supportEdges xStar ⊆ supportEdges x`, identical machine loads, and
`LinearMap.ker (supportConstraintMap p (supportEdges xStar)) = ⊥`. -/
theorem exists_sparse_feasible_fractional {p : I → M → K} {C : M → K} {x : I → M → K}
    (hx : IsFeasibleFractional p C x) :
    ∃ xStar : I → M → K,
      IsFeasibleFractional p C xStar ∧
      supportEdges xStar ⊆ supportEdges x ∧
      (∀ j : M, ∑ i : I, p i j * xStar i j = ∑ i : I, p i j * x i j) ∧
      LinearMap.ker (supportConstraintMap p (supportEdges xStar)) = ⊥ := by
  suffices h : ∀ k : ℕ, ∀ x : I → M → K, (supportEdges x).card = k →
      IsFeasibleFractional p C x →
      ∃ xStar : I → M → K,
        IsFeasibleFractional p C xStar ∧
        supportEdges xStar ⊆ supportEdges x ∧
        (∀ j : M, ∑ i : I, p i j * xStar i j = ∑ i : I, p i j * x i j) ∧
        LinearMap.ker (supportConstraintMap p (supportEdges xStar)) = ⊥ by
    exact h (supportEdges x).card x rfl hx
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hcard hx
    by_cases hker : LinearMap.ker (supportConstraintMap p (supportEdges x)) = ⊥
    · exact ⟨x, hx, Finset.Subset.rfl, fun _ ↦ rfl, hker⟩
    · rw [← ne_eq, Submodule.ne_bot_iff] at hker
      obtain ⟨d, hd_ker, hd_ne⟩ := hker
      obtain ⟨x', eStar, _, hx'_feas, hx'_sub, hx'_card, hx'_load⟩ :=
        nullspace_pivot hx hd_ker hd_ne
      have hk' : (supportEdges x').card < k := hcard ▸ hx'_card
      obtain ⟨xStar, hxStar_feas, hxStar_sub, hxStar_load, hxStar_ker⟩ :=
        ih (supportEdges x').card hk' x' rfl hx'_feas
      refine ⟨xStar, hxStar_feas, hxStar_sub.trans (hx'_sub.trans (Finset.erase_subset _ _)),
        fun j ↦ (hxStar_load j).trans (hx'_load j), hxStar_ker⟩

omit [IsStrictOrderedRing K] in
/-- Under `ker (supportConstraintMap p (supportEdges x)) = ⊥`, Hall's condition holds on any
subset `S` of jobs having support degree at least `2`. -/
theorem hall_condition_of_ker_eq_bot {p : I → M → K} {x : I → M → K}
    (hker : LinearMap.ker (supportConstraintMap p (supportEdges x)) = ⊥)
    {S : Finset I} (hS : ∀ i ∈ S, 2 ≤ (machineSupport x i).card) :
    S.card ≤ (S.biUnion (machineSupport x)).card := by
  let T := S.biUnion (machineSupport x)
  have h1 : 2 * S.card ≤ ∑ i ∈ S, (machineSupport x i).card := by
    calc 2 * S.card = ∑ _ ∈ S, 2 := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ S, (machineSupport x i).card := Finset.sum_le_sum hS
  let edgeEmb (i : I) : M ↪ I × M :=
    ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have h2 : ∑ i ∈ S, (machineSupport x i).card =
      ((supportEdges x).filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ T).card := by
    have hbij : ((supportEdges x).filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ T) =
        S.biUnion (fun i ↦ (machineSupport x i).map (edgeEmb i)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, mem_supportEdges, Finset.mem_biUnion, Finset.mem_map,
        mem_machineSupport, edgeEmb]
      constructor
      · rintro ⟨hpos, hiS, _⟩
        exact ⟨i, hiS, j, hpos, rfl⟩
      · rintro ⟨i', hi'S, j', hpos, heq⟩
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨hpos, hi'S, Finset.mem_biUnion.mpr ⟨i, hi'S, mem_machineSupport.mpr hpos⟩⟩
    rw [hbij, Finset.card_biUnion]
    · simp [Finset.card_map]
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ ha hb
      simp only [Finset.mem_map, edgeEmb] at ha hb
      obtain ⟨j₁, _, h₁⟩ := ha
      obtain ⟨j₂, _, h₂⟩ := hb
      have hfst₁ : i₁ = a := congrArg Prod.fst h₁
      have hfst₂ : i₂ = a := congrArg Prod.fst h₂
      exact hne (hfst₁.trans hfst₂.symm)
  have h3 := card_inter_supportEdges_le hker S T
  dsimp only [T] at h2 h3
  omega

end PivotsAndHall

end SupportReduction

section MainTheorem

/-- Additive machine-load guarantee for any positive-support integral assignment `σ : I → M`
derived from a feasible fractional assignment `xStar` with `E(xStar) ⊆ E(x)` that is injective on
jobs of `xStar`-support degree at least `2`. -/
theorem assignedLoad_le_add_supportMaxProc_of_injOn
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {I M : Type*} [Fintype I] [Fintype M] [DecidableEq M]
    {p : I → M → K} {C : M → K} {x xStar : I → M → K} {σ : I → M}
    (hp : ∀ i j, 0 ≤ p i j)
    (hxStar : IsFeasibleFractional p C xStar)
    (hsub : supportEdges xStar ⊆ supportEdges x)
    (hσ_pos : ∀ i : I, 0 < xStar i (σ i))
    (hσ_inj : ∀ i₁ i₂ : I,
      2 ≤ (machineSupport xStar i₁).card →
      2 ≤ (machineSupport xStar i₂).card →
      σ i₁ = σ i₂ → i₁ = i₂) :
    ∀ j : M, assignedLoad p σ j ≤ C j + supportMaxProc p x j := by
  classical
  intro j
  let F := Finset.univ.filter fun i : I ↦ σ i = j
  let I₁ : Finset I := Finset.univ.filter fun i ↦ (machineSupport xStar i).card = 1
  let F₁ := F.filter fun i ↦ i ∈ I₁
  let F₂ := F.filter fun i ↦ i ∉ I₁
  have hF_split : assignedLoad p σ j = ∑ i ∈ F₁, p i j + ∑ i ∈ F₂, p i j := by
    dsimp only [assignedLoad]
    exact (Finset.sum_filter_add_sum_filter_not F (fun i ↦ i ∈ I₁) (fun i ↦ p i j)).symm
  have hF₁_bound : ∑ i ∈ F₁, p i j ≤ C j := by
    calc ∑ i ∈ F₁, p i j
        = ∑ i ∈ F₁, p i j * xStar i j := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiF := (Finset.mem_filter.mp hi).1
          have hi1 := (Finset.mem_filter.mp hi).2
          have hσi : σ i = j := (Finset.mem_filter.mp hiF).2
          obtain ⟨j₀, hj₀_one, hj₀_zero⟩ :=
            (card_machineSupport_eq_one_iff hxStar i).mp (Finset.mem_filter.mp hi1).2
          have hjj₀ : j = j₀ := by
            by_contra hne
            have hzero := hj₀_zero j hne
            have hpos := hσ_pos i
            rw [hσi, hzero] at hpos
            exact lt_irrefl _ hpos
          rw [hjj₀, hj₀_one, mul_one]
      _ ≤ ∑ i : I, p i j * xStar i j :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (hp i j) (hxStar.1 i j)
      _ ≤ C j := hxStar.2.2 j
  have hF₂_card : F₂.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i₁ hi₁ i₂ hi₂
    have hi₁F := (Finset.mem_filter.mp hi₁).1
    have hi₁n1 := (Finset.mem_filter.mp hi₁).2
    have hi₂F := (Finset.mem_filter.mp hi₂).1
    have hi₂n1 := (Finset.mem_filter.mp hi₂).2
    have hd1 : 2 ≤ (machineSupport xStar i₁).card := by
      have hpos : 1 ≤ (machineSupport xStar i₁).card :=
        Finset.card_pos.mpr (machineSupport_nonempty hxStar i₁)
      have hne1 : (machineSupport xStar i₁).card ≠ 1 := by
        simpa only [I₁, Finset.mem_filter, Finset.mem_univ, true_and] using hi₁n1
      exact Nat.lt_of_le_of_ne hpos (Ne.symm hne1)
    have hd2 : 2 ≤ (machineSupport xStar i₂).card := by
      have hpos : 1 ≤ (machineSupport xStar i₂).card :=
        Finset.card_pos.mpr (machineSupport_nonempty hxStar i₂)
      have hne1 : (machineSupport xStar i₂).card ≠ 1 := by
        simpa only [I₁, Finset.mem_filter, Finset.mem_univ, true_and] using hi₂n1
      exact Nat.lt_of_le_of_ne hpos (Ne.symm hne1)
    have hσ1 : σ i₁ = j := (Finset.mem_filter.mp hi₁F).2
    have hσ2 : σ i₂ = j := (Finset.mem_filter.mp hi₂F).2
    exact hσ_inj i₁ i₂ hd1 hd2 (hσ1.trans hσ2.symm)
  have hF₂_bound : ∑ i ∈ F₂, p i j ≤ supportMaxProc p x j := by
    by_cases hne : F₂.Nonempty
    · obtain ⟨i, hi⟩ := hne
      have hF₂_eq : F₂ = {i} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi, fun i' hi' ↦ Finset.card_le_one.mp hF₂_card i' hi' i hi⟩
      rw [hF₂_eq, Finset.sum_singleton]
      have hσi : σ i = j := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have hxpos : 0 < x i j := by
        rw [← hσi]
        exact mem_supportEdges (e := (i, σ i)) |>.mp
          (hsub (mem_supportEdges (e := (i, σ i)) |>.mpr (hσ_pos i)))
      exact le_supportMaxProc hxpos
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne, supportMaxProc_nonneg hp x j]
  linarith

/-- **Lenstra–Shmoys–Tardos LP Rounding Theorem (1990)** over an arbitrary linearly ordered field:
given nonnegative processing times `p_{ij} ≥ 0`, machine capacities `C_j`, and a feasible
fractional assignment `x_{ij} ≥ 0` satisfying `∑_j x_{ij} = 1` and `∑_i p_{ij} x_{ij} ≤ C_j`
(which automatically entails `0 ≤ C_j`), there exists an integral assignment `σ : I → M` using
only positive-support pairs (`x_{i, σ(i)} > 0`) such that every machine `j` incurs load at most
`C_j + supportMaxProc p x j`. -/
theorem lenstraShmoysTardos_rounding
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {I M : Type*} [Fintype I] [Fintype M] [DecidableEq M]
    {p : I → M → K} {C : M → K} {x : I → M → K}
    (hp : ∀ i j, 0 ≤ p i j) (hx : IsFeasibleFractional p C x) :
    ∃ σ : I → M, (∀ i : I, 0 < x i (σ i)) ∧
      ∀ j : M, assignedLoad p σ j ≤ C j + supportMaxProc p x j := by
  classical
  obtain ⟨xStar, hxStar_feas, hxStar_sub, _, hxStar_ker⟩ :=
    exists_sparse_feasible_fractional hx
  let I₁ : Finset I := Finset.univ.filter fun i ↦ (machineSupport xStar i).card = 1
  let I₂ : Finset I := Finset.univ.filter fun i ↦ 2 ≤ (machineSupport xStar i).card
  have hpart : ∀ i : I, i ∈ I₁ ∨ i ∈ I₂ := fun i ↦ by
    have hpos : 1 ≤ (machineSupport xStar i).card :=
      Finset.card_pos.mpr (machineSupport_nonempty hxStar_feas i)
    simp only [I₁, I₂, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hhall : ∀ S : Finset ↥I₂, S.card ≤ (S.biUnion fun i ↦ machineSupport xStar i.1).card := by
    intro S
    let S' : Finset I := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS'_card : S'.card = S.card := Finset.card_map _
    have hS'_deg : ∀ i ∈ S', 2 ≤ (machineSupport xStar i).card := fun i hi ↦ by
      obtain ⟨⟨i', hi'⟩, _, rfl⟩ := Finset.mem_map.mp hi
      exact (Finset.mem_filter.mp hi').2
    have hbiU : S'.biUnion (machineSupport xStar) =
        S.biUnion (fun i ↦ machineSupport xStar i.1) := by
      ext j
      simp [S']
    rw [← hS'_card, ← hbiU]
    exact hall_condition_of_ker_eq_bot hxStar_ker hS'_deg
  obtain ⟨μ, hμ_inj, hμ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun i : ↥I₂ ↦ machineSupport xStar i.1)).mp hhall
  let σ₁ : ↥I₁ → M := fun i ↦
    Classical.choose ((card_machineSupport_eq_one_iff hxStar_feas i.1).mp
      (Finset.mem_filter.mp i.2).2)
  have hσ₁_spec : ∀ i : ↥I₁, xStar i.1 (σ₁ i) = 1 ∧ ∀ j' ≠ σ₁ i, xStar i.1 j' = 0 := fun i ↦
    Classical.choose_spec ((card_machineSupport_eq_one_iff hxStar_feas i.1).mp
      (Finset.mem_filter.mp i.2).2)
  let σ : I → M := fun i ↦
    if h1 : i ∈ I₁ then σ₁ ⟨i, h1⟩
    else μ ⟨i, (hpart i).resolve_left h1⟩
  have hσ_pos_star : ∀ i : I, 0 < xStar i (σ i) := fun i ↦ by
    dsimp only [σ]
    split_ifs with h1
    · rw [(hσ₁_spec ⟨i, h1⟩).1]
      exact zero_lt_one
    · exact mem_machineSupport.mp (hμ_mem ⟨i, (hpart i).resolve_left h1⟩)
  have hσ_inj : ∀ i₁ i₂ : I,
      2 ≤ (machineSupport xStar i₁).card →
      2 ≤ (machineSupport xStar i₂).card →
      σ i₁ = σ i₂ → i₁ = i₂ := fun i₁ i₂ hd₁ hd₂ heq ↦ by
    have h1 : i₁ ∉ I₁ := by simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have h2 : i₂ ∉ I₁ := by simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hμ_eq : μ ⟨i₁, (hpart i₁).resolve_left h1⟩ = μ ⟨i₂, (hpart i₂).resolve_left h2⟩ := by
      simpa [σ, h1, h2] using heq
    exact congrArg Subtype.val (hμ_inj hμ_eq)
  refine ⟨σ, fun i ↦ mem_supportEdges (e := (i, σ i)) |>.mp
    (hxStar_sub (mem_supportEdges (e := (i, σ i)) |>.mpr (hσ_pos_star i))),
    assignedLoad_le_add_supportMaxProc_of_injOn hp hxStar_feas hxStar_sub hσ_pos_star hσ_inj⟩

/-- Real finite-index specialization of the Lenstra–Shmoys–Tardos LP rounding theorem on
`I = Fin n` and `M = Fin m` (nonnegativity `0 ≤ C j` follows automatically from `hp` and
`hx`). -/
theorem lenstraShmoysTardos_rounding_real_fin
    {n m : ℕ} {p : Fin n → Fin m → ℝ} {C : Fin m → ℝ} {x : Fin n → Fin m → ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (hx : IsFeasibleFractional p C x) :
    ∃ σ : Fin n → Fin m, (∀ i : Fin n, 0 < x i (σ i)) ∧
      ∀ j : Fin m, assignedLoad p σ j ≤ C j + supportMaxProc p x j :=
  lenstraShmoysTardos_rounding hp hx

end MainTheorem

end PaperLib.Optimization.UnrelatedMachineRounding
