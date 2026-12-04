/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
public import PaperLib.KnotTheory.Vassiliev.ChordDiagramFourTerm.VassilievFiltrationKontsevichWeightSystem
public import Mathlib.Algebra.Lie.OfAssociative

import PaperLib.Combinatorics.ChordDiagram.ConnectedSum
import PaperLib.Combinatorics.ChordDiagram.WeightSystem
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.PerfectMatching
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis

/-!
# Metrized Lie Algebra Weight Systems, Casimir Operator, and Four-Term Relations

This module constructs Bar-Natan's universal Lie-algebra weight systems on canonical chord
diagrams for any finite-dimensional Lie algebra `𝔤` equipped with a symmetric, nondegenerate,
`ad`-invariant bilinear form `B` (`IsMetricLieForm B`) and linear representation
`ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V` satisfying `IsLieEndRep ρ`, under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.Vassiliev.structureTensor`: trilinear structure tensor
  `(x, y, z) ↦ B ⁅x, y⁆ z`.
* `PaperLib.KnotTheory.Vassiliev.IsLieEndRep`: predicate characterizing Lie algebra representations
  `ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V`.
* `PaperLib.KnotTheory.Vassiliev.casimirEnd`: quadratic Casimir operator attached to `(B, ρ)`.
* `PaperLib.KnotTheory.Vassiliev.chordEvalHom`, `PaperLib.KnotTheory.Vassiliev.lieWeightSum`,
  `PaperLib.KnotTheory.Vassiliev.stdOrientAux`: oriented chord-diagram trace sum and canonical
  orientation.
* `PaperLib.KnotTheory.Vassiliev.metrizedLieWeightSystem`,
  `PaperLib.KnotTheory.Vassiliev.metrizedLieFourTermWeightSystem`: Bar-Natan's metrized Lie weight
  system and bundled four-term weight system.
* `PaperLib.KnotTheory.Vassiliev.subMatchingOfSet`, `PaperLib.KnotTheory.Vassiliev.edgeDarts`,
  `PaperLib.KnotTheory.Vassiliev.subMatchingEdge`: chord-subset sub-matchings and dart
  restrictions.

## Main results

* `PaperLib.KnotTheory.Vassiliev.structureTensor_antisymm`,
  `PaperLib.KnotTheory.Vassiliev.structureTensor_cyclic`,
  `PaperLib.KnotTheory.Vassiliev.sum_bilin_mul_dualBasis`,
  `PaperLib.KnotTheory.Vassiliev.structureTensor_ihx`: `AS`, cyclic invariance, dual-basis
  contraction, and contracted `IHX` relation for the structure tensor.
* `PaperLib.KnotTheory.Vassiliev.isLieEndRep_toEnd`,
  `PaperLib.KnotTheory.Vassiliev.casimirEnd_eq_sum_basis`,
  `PaperLib.KnotTheory.Vassiliev.casimirEnd_comm`: representation compatibility, basis independence,
  and centrality of `casimirEnd`.
* `PaperLib.KnotTheory.Vassiliev.lieWeightSum_basis_orient_indep`,
  `PaperLib.KnotTheory.Vassiliev.metrizedLieWeightSystem_empty`,
  `PaperLib.KnotTheory.Vassiliev.metrizedLieWeightSystem_single`,
  `PaperLib.KnotTheory.Vassiliev.metrizedLieWeightSystem_satisfies_fourTerm`,
  `PaperLib.KnotTheory.Vassiliev.metrizedLieWeightSystem_satisfies_fourTermSTU`: basis and
  orientation invariance, base evaluations, and Bar-Natan's `AS`/`IHX`/`STU`/`4T` theorem.
* `PaperLib.KnotTheory.Vassiliev.subMatchingOfSet_cyclicShift_mk`: cyclic shift invariance of
  induced sub-matchings.

## References

* D. Bar-Natan, *On the Vassiliev knot invariants*, Topology **34** (1995), no. 2, 423–472,
  Section 2.4 and Theorem 4.
* S. Chmutov, S. Duzhin, and J. Mostovoy, *Introduction to Vassiliev Knot Invariants*, Cambridge
  University Press, 2012, Chapter 6.

## Tags

Vassiliev invariant, chord diagram, weight system, metric Lie algebra, Casimir operator, 4T relation
-/

public section

open Equiv Finset TauCeti KnotTheory.ConcordanceTorusVassiliev

namespace PaperLib.KnotTheory.Vassiliev

/-! ### 1. Metrized Lie Algebras, Structure Tensor, and Casimir Operator -/

section StructureTensor

variable {𝕜 𝔤 ι : Type*} [Field 𝕜] [LieRing 𝔤] [LieAlgebra 𝕜 𝔤]

/-- The trilinear structure tensor `(x, y, z) ↦ B ⁅x, y⁆ z` of a metrized Lie algebra `(𝔤, B)`. -/
@[expose] def structureTensor (B : LinearMap.BilinForm 𝕜 𝔤) (x y z : 𝔤) : 𝕜 :=
  B ⁅x, y⁆ z

/-- Definitional expansion of `structureTensor`. -/
theorem structureTensor_def (B : LinearMap.BilinForm 𝕜 𝔤) (x y z : 𝔤) :
    structureTensor B x y z = B ⁅x, y⁆ z := rfl

/-- **AS (Antisymmetry)** of the trilinear structure tensor. -/
theorem structureTensor_antisymm (B : LinearMap.BilinForm 𝕜 𝔤) (x y z : 𝔤) :
    structureTensor B x y z = -structureTensor B y x z := by
  simp only [structureTensor, ← lie_skew x y, map_neg, LinearMap.neg_apply]

private theorem bilin_lie_eq_bilin_lie_right {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B)
    (x y z : 𝔤) : B ⁅x, y⁆ z = B ⁅z, x⁆ y := by
  have h1 : B ⁅x, y⁆ z = -B y ⁅x, z⁆ := eq_neg_of_add_eq_zero_left (hB.2.2 x y z)
  rw [h1, ← lie_skew z x, map_neg, LinearMap.neg_apply, hB.1.eq y ⁅x, z⁆]

/-- Cyclic invariance of `structureTensor B` for any metric Lie form `B`. -/
theorem structureTensor_cyclic {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B)
    (x y z : 𝔤) : structureTensor B x y z = structureTensor B y z x := by
  simp only [structureTensor]
  exact (bilin_lie_eq_bilin_lie_right hB x y z).trans (bilin_lie_eq_bilin_lie_right hB z x y)

/-- Contraction of two metric-form pairings along any basis and its `B`-dual basis. -/
theorem sum_bilin_mul_dualBasis [Fintype ι] [DecidableEq ι] {B : LinearMap.BilinForm 𝕜 𝔤}
    (hB : IsMetricLieForm B) (b : Module.Basis ι 𝕜 𝔤) (u v : 𝔤) :
    ∑ i : ι, B u (b i) * B v (B.dualBasis hB.2.1 b i) = B u v := by
  have h := LinearMap.BilinForm.sum_apply_smul_dualBasis hB.2.1 b u
  have h1 : B (∑ i : ι, B u (b i) • B.dualBasis hB.2.1 b i) v = B u v := congrArg (fun x ↦ B x v) h
  rw [map_sum, LinearMap.sum_apply] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hB.1.eq (B.dualBasis hB.2.1 b i) v]

/-- **IHX (Jacobi identity)** for the contracted trilinear structure tensor of `(𝔤, B)`. -/
theorem structureTensor_ihx [Fintype ι] [DecidableEq ι] {B : LinearMap.BilinForm 𝕜 𝔤}
    (hB : IsMetricLieForm B) (b : Module.Basis ι 𝕜 𝔤) (x₁ x₂ x₃ x₄ : 𝔤) :
    (∑ i : ι, structureTensor B x₁ x₂ (b i) *
      structureTensor B x₃ x₄ (B.dualBasis hB.2.1 b i)) -
    (∑ i : ι, structureTensor B x₁ x₃ (b i) *
      structureTensor B x₂ x₄ (B.dualBasis hB.2.1 b i)) +
    (∑ i : ι, structureTensor B x₁ x₄ (b i) *
      structureTensor B x₂ x₃ (B.dualBasis hB.2.1 b i)) = 0 := by
  simp only [structureTensor, sum_bilin_mul_dualBasis hB b]
  have hshift : ∀ a c d : 𝔤, B ⁅a, c⁆ d = B a ⁅c, d⁆ := fun a c d ↦ by
    have hc : B ⁅a, c⁆ d = B ⁅c, d⁆ a := structureTensor_cyclic hB a c d
    rw [hc, hB.1.eq]
  rw [hshift x₁ x₂ ⁅x₃, x₄⁆, hshift x₁ x₃ ⁅x₂, x₄⁆, hshift x₁ x₄ ⁅x₂, x₃⁆,
    ← lie_skew x₂ x₄, lie_neg, map_neg, sub_neg_eq_add, ← map_add, ← map_add,
    lie_jacobi x₂ x₃ x₄, map_zero]

end StructureTensor

section CasimirAndWeight

variable {𝕜 𝔤 V W ι ι' : Type*} [Field 𝕜] [LieRing 𝔤] [LieAlgebra 𝕜 𝔤]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

private theorem casimir_symm_aux [Fintype ι] [DecidableEq ι] {B : LinearMap.BilinForm 𝕜 𝔤}
    (hB : IsMetricLieForm B) (b : Module.Basis ι 𝕜 𝔤) (f : 𝔤 →ₗ[𝕜] 𝔤 →ₗ[𝕜] W) :
    ∑ i, f (b i) (B.dualBasis hB.2.1 b i) = ∑ i, f (B.dualBasis hB.2.1 b i) (b i) := by
  have hdd : ∀ i, B.dualBasis hB.2.1 (B.dualBasis hB.2.1 b) i = b i := fun i ↦
    sub_eq_zero.mp (hB.2.1.1 _ fun v ↦ by
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      let b' := B.dualBasis hB.2.1 b
      rw [← b'.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
        map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [map_smul]
        congr 1
        rw [LinearMap.BilinForm.apply_dualBasis_left, hB.1.eq (b i) (b' j),
          LinearMap.BilinForm.apply_dualBasis_left]
        simp [eq_comm])
  exact (f.sum_apply_dualBasis_eq hB.2.1 b (B.dualBasis hB.2.1 b)).trans
    (Finset.sum_congr rfl fun i _ ↦ by rw [hdd i])

private theorem casimir_ad_invariant_aux [Fintype ι] [DecidableEq ι] {B : LinearMap.BilinForm 𝕜 𝔤}
    (hB : IsMetricLieForm B) (b : Module.Basis ι 𝕜 𝔤) (f : 𝔤 →ₗ[𝕜] 𝔤 →ₗ[𝕜] W) (x : 𝔤) :
    ∑ i, (f ⁅x, b i⁆ (B.dualBasis hB.2.1 b i) + f (b i) ⁅x, B.dualBasis hB.2.1 b i⁆) = 0 := by
  let adx : 𝔤 →ₗ[𝕜] 𝔤 := LieAlgebra.ad 𝕜 𝔤 x
  have hadj : LinearMap.IsAdjointPair B B (⇑(-adx)) (⇑adx) := fun y z ↦ by
    change B (-⁅x, y⁆) z = B y ⁅x, z⁆
    rw [map_neg, LinearMap.neg_apply, neg_eq_iff_eq_neg]
    exact eq_neg_of_add_eq_zero_left (hB.2.2 x y z)
  have h := f.sum_apply_dualBasis_of_isAdjointPair hB.2.1 b hadj
  change ∑ i, f ⁅x, b i⁆ (B.dualBasis hB.2.1 b i) =
    ∑ i, f (b i) (-⁅x, B.dualBasis hB.2.1 b i⁆) at h
  simp only [map_neg] at h
  rw [Finset.sum_add_distrib, h, Finset.sum_neg_distrib, neg_add_cancel]

/-- Predicate asserting that a linear map `ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V` is a Lie algebra
representation (i.e. satisfies the `STU` commutator identity). -/
@[expose] def IsLieEndRep (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V) : Prop :=
  ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x

/-- Commutator characterization of `IsLieEndRep ρ`. -/
theorem isLieEndRep_iff (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V) :
    IsLieEndRep ρ ↔ ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x := Iff.rfl

/-- Every `LieModule` yields an `IsLieEndRep` via `LieModule.toEnd`. -/
theorem isLieEndRep_toEnd [LieRingModule 𝔤 V] [LieModule 𝕜 𝔤 V] :
    IsLieEndRep (LieModule.toEnd 𝕜 𝔤 V : 𝔤 →ₗ[𝕜] Module.End 𝕜 V) := fun x y ↦ by
  let instLie : LieRing (Module.End 𝕜 V) := LieRing.ofAssociativeRing
  exact (LieModule.toEnd 𝕜 𝔤 V).map_lie x y

/-- The **Casimir endomorphism** `∑ i, ρ (b i) * ρ (b' i) ∈ End_𝕜(V)` attached to a
finite-dimensional metrized Lie algebra `(𝔤, B)` and a linear representation `ρ`. -/
noncomputable def casimirEnd [FiniteDimensional 𝕜 𝔤] {B : LinearMap.BilinForm 𝕜 𝔤}
    (hB : IsMetricLieForm B) (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V) : Module.End 𝕜 V :=
  let b := Module.finBasis 𝕜 𝔤
  ∑ i, ρ (b i) * ρ (B.dualBasis hB.2.1 b i)

/-- Basis-independence of `casimirEnd`. -/
theorem casimirEnd_eq_sum_basis [FiniteDimensional 𝕜 𝔤] [Fintype ι] [DecidableEq ι]
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B) (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V)
    (b : Module.Basis ι 𝕜 𝔤) :
    casimirEnd hB ρ = ∑ i : ι, ρ (b i) * ρ (B.dualBasis hB.2.1 b i) := by
  let f : 𝔤 →ₗ[𝕜] 𝔤 →ₗ[𝕜] Module.End 𝕜 V :=
    LinearMap.mk₂ 𝕜 (fun x y ↦ ρ x * ρ y)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [Algebra.smul_mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [Algebra.mul_smul_comm])
  exact f.sum_apply_dualBasis_eq hB.2.1 (Module.finBasis 𝕜 𝔤) b

/-- **Centrality of the Casimir operator:** `casimirEnd hB ρ` commutes with `ρ x` for all `x`. -/
theorem casimirEnd_comm [FiniteDimensional 𝕜 𝔤] {B : LinearMap.BilinForm 𝕜 𝔤}
    (hB : IsMetricLieForm B) {ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V} (hρ : IsLieEndRep ρ) (x : 𝔤) :
    casimirEnd hB ρ * ρ x = ρ x * casimirEnd hB ρ := by
  let b := Module.finBasis 𝕜 𝔤
  let f : 𝔤 →ₗ[𝕜] 𝔤 →ₗ[𝕜] Module.End 𝕜 V :=
    LinearMap.mk₂ 𝕜 (fun u v ↦ ρ u * ρ v)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [Algebra.smul_mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [Algebra.mul_smul_comm])
  have hinv := casimir_ad_invariant_aux hB b f x
  have hdiff : ρ x * casimirEnd hB ρ - casimirEnd hB ρ * ρ x = 0 := by
    rw [casimirEnd, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hinv
    change ρ x * (ρ (b i) * ρ (B.dualBasis hB.2.1 b i)) -
        (ρ (b i) * ρ (B.dualBasis hB.2.1 b i)) * ρ x =
      ρ ⁅x, b i⁆ * ρ (B.dualBasis hB.2.1 b i) + ρ (b i) * ρ ⁅x, B.dualBasis hB.2.1 b i⁆
    rw [hρ x (b i), hρ x (B.dualBasis hB.2.1 b i)]
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  exact (sub_eq_zero.mp hdiff).symm

private noncomputable def traceSandwich (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V)
    (A B C : Module.End 𝕜 V) : 𝔤 →ₗ[𝕜] 𝔤 →ₗ[𝕜] 𝕜 :=
  LinearMap.mk₂ 𝕜 (fun x y ↦ LinearMap.trace 𝕜 V (A * ρ x * B * ρ y * C))
    (fun _ _ _ ↦ by simp [mul_add, add_mul])
    (fun _ _ _ ↦ by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add, add_mul])
    (fun _ _ _ ↦ by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc])

/-- Endomorphism assigned to dart `a` of an oriented perfect matching `pm` under basis `b`
and dual basis `B.dualBasis hB.2.1 b` for a color assignment `c`. -/
@[expose] noncomputable def chordEvalHom [Fintype ι] [DecidableEq ι] {α : Type*}
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B) (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V)
    (b : Module.Basis ι 𝕜 𝔤) (pm : PerfectMatching α) (o : α → Bool)
    (ho : ∀ a, o (pm.val a) = !(o a)) (c : {a : α // o a = true} → ι) (a : α) :
    Module.End 𝕜 V :=
  ρ (if h : o a = true then b (c ⟨a, h⟩)
    else B.dualBasis hB.2.1 b (c ⟨pm.val a, by rw [ho]; cases hh : o a <;> simp_all⟩))

/-- Formula for `chordEvalHom` at an arbitrary dart `a`. -/
theorem chordEvalHom_apply [Fintype ι] [DecidableEq ι] {α : Type*}
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B) (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V)
    (b : Module.Basis ι 𝕜 𝔤) (pm : PerfectMatching α) (o : α → Bool)
    (ho : ∀ a, o (pm.val a) = !(o a)) (c : {a : α // o a = true} → ι) (a : α) :
    chordEvalHom hB ρ b pm o ho c a =
      ρ (if h : o a = true then b (c ⟨a, h⟩)
        else B.dualBasis hB.2.1 b (c ⟨pm.val a, by rw [ho]; cases hh : o a <;> simp_all⟩)) := by
  rw [chordEvalHom]

/-- Oriented chord-diagram Lie weight sum on an explicit dart list `l` and basis `b`. -/
noncomputable def lieWeightSum [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α] [DecidableEq α]
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B) (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V)
    (b : Module.Basis ι 𝕜 𝔤) (pm : PerfectMatching α) (l : List α) (o : α → Bool)
    (ho : ∀ a, o (pm.val a) = !(o a)) : 𝕜 :=
  ∑ c : {a : α // o a = true} → ι,
    LinearMap.trace 𝕜 V ((l.map (chordEvalHom hB ρ b pm o ho c)).prod)

/-- Explicit sum characterization of `lieWeightSum`. -/
theorem lieWeightSum_def [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α] [DecidableEq α]
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B) (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V)
    (b : Module.Basis ι 𝕜 𝔤) (pm : PerfectMatching α) (l : List α) (o : α → Bool)
    (ho : ∀ a, o (pm.val a) = !(o a)) :
    lieWeightSum hB ρ b pm l o ho =
      ∑ c : {a : α // o a = true} → ι,
        LinearMap.trace 𝕜 V ((l.map (chordEvalHom hB ρ b pm o ho c)).prod) := by rfl

private theorem nodup_split_two {α : Type*} {l : List α} (hnd : l.Nodup) {u v : α}
    (hu : u ∈ l) (hv : v ∈ l) (huv : u ≠ v) :
    (∃ l₁ l₂ l₃, l = l₁ ++ u :: l₂ ++ v :: l₃ ∧
      u ∉ l₁ ∧ u ∉ l₂ ∧ u ∉ l₃ ∧ v ∉ l₁ ∧ v ∉ l₂ ∧ v ∉ l₃) ∨
    (∃ l₁ l₂ l₃, l = l₁ ++ v :: l₂ ++ u :: l₃ ∧
      u ∉ l₁ ∧ u ∉ l₂ ∧ u ∉ l₃ ∧ v ∉ l₁ ∧ v ∉ l₂ ∧ v ∉ l₃) := by
  have h1 : ∀ {x y : α} {a b c : List α}, (a ++ x :: (b ++ y :: c)).Nodup →
      x ∉ a ∧ x ∉ b ∧ x ∉ c ∧ y ∉ a ∧ y ∉ b ∧ y ∉ c := fun h ↦ by
    rw [List.nodup_append] at h
    obtain ⟨_, h2, hd1⟩ := h
    rw [List.nodup_cons, List.mem_append, List.mem_cons, not_or, not_or] at h2
    obtain ⟨⟨hxb, _, hxc⟩, h3⟩ := h2
    rw [List.nodup_append] at h3
    obtain ⟨_, h4, hd2⟩ := h3
    exact ⟨fun ha ↦ hd1 _ ha _ (by simp) rfl, hxb, hxc, fun ha ↦ hd1 _ ha _ (by simp) rfl,
      fun hb ↦ hd2 _ hb _ (by simp) rfl, (List.nodup_cons.mp h4).1⟩
  obtain ⟨a, r, rfl⟩ := List.mem_iff_append.mp hu
  have hv' := hv
  simp only [List.mem_append, List.mem_cons] at hv'
  rcases hv' with hva | rfl | hvr
  · obtain ⟨a₁, a₂, rfl⟩ := List.mem_iff_append.mp hva
    obtain ⟨hv1, hv2, hv3, hu1, hu2, hu3⟩ := h1 (by simpa [List.append_assoc] using hnd)
    exact Or.inr ⟨a₁, a₂, r, by simp [List.append_assoc], hu1, hu2, hu3, hv1, hv2, hv3⟩
  · exact absurd rfl huv
  · obtain ⟨r₁, r₂, rfl⟩ := List.mem_iff_append.mp hvr
    obtain ⟨hu1, hu2, hu3, hv1, hv2, hv3⟩ := h1 hnd
    exact Or.inl ⟨a, r₁, r₂, by simp [List.append_assoc], hu1, hu2, hu3, hv1, hv2, hv3⟩

private theorem trace_prod_split_aux {α : Type*} (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V)
    {l₁ l₂ l₃ : List α} {u v : α} {g f : α → Module.End 𝕜 V} {xu xv : 𝔤}
    (h1 : ∀ a ∈ l₁, g a = f a) (h2 : ∀ a ∈ l₂, g a = f a) (h3 : ∀ a ∈ l₃, g a = f a)
    (hu : g u = ρ xu) (hv : g v = ρ xv) :
    LinearMap.trace 𝕜 V (((l₁ ++ u :: l₂ ++ v :: l₃).map g).prod) =
      traceSandwich ρ (l₁.map f).prod (l₂.map f).prod (l₃.map f).prod xu xv := by
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    List.map_congr_left h1, List.map_congr_left h2, List.map_congr_left h3, hu, hv,
    traceSandwich, LinearMap.mk₂_apply, mul_assoc]

/-! ### 2. Basis- and Orientation-Independence Helpers -/

private def posOfOrient {α : Type*} (pm : PerfectMatching α) (o : α → Bool)
    (ho : ∀ a, o (pm.val a) = !(o a)) (a : α) : {x : α // o x = true} :=
  if h : o a = true then ⟨a, h⟩
  else ⟨pm.val a, by rw [ho]; cases hh : o a <;> simp_all⟩

private theorem posOfOrient_pm {α : Type*} (pm : PerfectMatching α) (o : α → Bool)
    (ho : ∀ a, o (pm.val a) = !(o a)) (a : α) :
    posOfOrient pm o ho (pm.val a) = posOfOrient pm o ho a := by
  dsimp only [posOfOrient]
  by_cases h : o a = true
  · have h' : o (pm.val a) = false := by rw [ho, h]; rfl
    simp [h, h', pm.apply_apply]
  · have h' : o (pm.val a) = true := by rw [ho]; cases hh : o a <;> simp_all
    simp [h, h']

private theorem posOfOrient_ne {α : Type*} (pm : PerfectMatching α) (o : α → Bool)
    (ho : ∀ a, o (pm.val a) = !(o a)) {a : α} {x : {y : α // o y = true}}
    (h1 : a ≠ x.1) (h2 : a ≠ pm.val x.1) : posOfOrient pm o ho a ≠ x := by
  intro hp
  dsimp only [posOfOrient] at hp
  split_ifs at hp with ha
  · exact h1 (congrArg Subtype.val hp)
  · exact h2 (pm.apply_eq_of_apply_eq (congrArg Subtype.val hp)).symm

private noncomputable def evalMixAux [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    {α : Type*} [DecidableEq α] {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B)
    (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V) (b₁ : Module.Basis ι 𝕜 𝔤) (b₂ : Module.Basis ι' 𝕜 𝔤)
    (pm : PerfectMatching α) (o₁ o₂ : α → Bool) (ho₁ : ∀ a, o₁ (pm.val a) = !(o₁ a))
    (T : Finset {a : α // o₁ a = true})
    (c₁ : {x : {a : α // o₁ a = true} // x ∈ T} → ι)
    (c₂ : {x : {a : α // o₁ a = true} // x ∉ T} → ι') (a : α) : Module.End 𝕜 V :=
  if ht : posOfOrient pm o₁ ho₁ a ∈ T then
    ρ (if o₁ a = true then b₁ (c₁ ⟨posOfOrient pm o₁ ho₁ a, ht⟩)
       else B.dualBasis hB.2.1 b₁ (c₁ ⟨posOfOrient pm o₁ ho₁ a, ht⟩))
  else
    ρ (if o₂ a = true then b₂ (c₂ ⟨posOfOrient pm o₁ ho₁ a, ht⟩)
       else B.dualBasis hB.2.1 b₂ (c₂ ⟨posOfOrient pm o₁ ho₁ a, ht⟩))

private noncomputable def sumMixAux [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    {α : Type*} [Fintype α] [DecidableEq α] {B : LinearMap.BilinForm 𝕜 𝔤}
    (hB : IsMetricLieForm B) (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V)
    (b₁ : Module.Basis ι 𝕜 𝔤) (b₂ : Module.Basis ι' 𝕜 𝔤) (pm : PerfectMatching α) (l : List α)
    (o₁ o₂ : α → Bool) (ho₁ : ∀ a, o₁ (pm.val a) = !(o₁ a))
    (T : Finset {a : α // o₁ a = true}) : 𝕜 :=
  ∑ c₁ : {x : {a : α // o₁ a = true} // x ∈ T} → ι,
    ∑ c₂ : {x : {a : α // o₁ a = true} // x ∉ T} → ι',
      LinearMap.trace 𝕜 V ((l.map (evalMixAux hB ρ b₁ b₂ pm o₁ o₂ ho₁ T c₁ c₂)).prod)

private theorem sumMixAux_insert [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    {α : Type*} [Fintype α] [DecidableEq α] {B : LinearMap.BilinForm 𝕜 𝔤}
    (hB : IsMetricLieForm B) (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V)
    (b₁ : Module.Basis ι 𝕜 𝔤) (b₂ : Module.Basis ι' 𝕜 𝔤) (pm : PerfectMatching α) (l : List α)
    (hnd : l.Nodup) (hcov : ∀ a, a ∈ l) (o₁ o₂ : α → Bool)
    (ho₁ : ∀ a, o₁ (pm.val a) = !(o₁ a)) (ho₂ : ∀ a, o₂ (pm.val a) = !(o₂ a))
    (T : Finset {a : α // o₁ a = true}) (x : {a : α // o₁ a = true}) (hx : x ∉ T) :
    sumMixAux hB ρ b₁ b₂ pm l o₁ o₂ ho₁ (insert x T) =
      sumMixAux hB ρ b₁ b₂ pm l o₁ o₂ ho₁ T := by
  classical
  let S := {a : α // o₁ a = true}
  let T' := insert x T
  have hxT' : x ∈ T' := Finset.mem_insert_self x T
  have hpx : posOfOrient pm o₁ ho₁ x.1 = x := by simp [posOfOrient, x.2]
  have hpmx : posOfOrient pm o₁ ho₁ (pm.val x.1) = x := (posOfOrient_pm pm o₁ ho₁ x.1).trans hpx
  have hmx1 : o₁ (pm.val x.1) = false := by rw [ho₁, x.2]; rfl
  let e1 : ({y : S // y ∈ T'} → ι) ≃ ({y : S // y ∈ T} → ι) × ι :=
    { toFun := fun f ↦ (fun y ↦ f ⟨y.1, Finset.mem_insert_of_mem y.2⟩, f ⟨x, hxT'⟩)
      invFun := fun ⟨g, i⟩ y ↦ if h : y.1 = x then i else g ⟨y.1, by
        rcases Finset.mem_insert.mp y.2 with h1 | h1
        · exact absurd h1 h
        · exact h1⟩
      left_inv := fun f ↦ funext fun ⟨y, hy⟩ ↦ by
        by_cases h : y = x
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun ⟨y, hy⟩ ↦ by
        have h : y ≠ x := fun h0 ↦ hx (h0 ▸ hy)
        simp [h]) (by simp) }
  let e2 : ({y : S // y ∉ T} → ι') ≃ ({y : S // y ∉ T'} → ι') × ι' :=
    { toFun := fun f ↦ (fun y ↦ f ⟨y.1, fun h ↦ y.2 (Finset.mem_insert_of_mem h)⟩, f ⟨x, hx⟩)
      invFun := fun ⟨g, j⟩ y ↦ if h : y.1 = x then j else g ⟨y.1, fun h1 ↦ by
        rcases Finset.mem_insert.mp h1 with h2 | h2
        · exact h h2
        · exact y.2 h2⟩
      left_inv := fun f ↦ funext fun ⟨y, hy⟩ ↦ by
        by_cases h : y = x
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun ⟨y, hy⟩ ↦ by
        have h : y ≠ x := fun h0 ↦ hy (h0 ▸ hxT')
        simp [h]) (by simp) }
  dsimp only [sumMixAux]
  rw [← Equiv.sum_comp e1.symm, Fintype.sum_prod_type]
  conv_rhs => arg 2; ext c₁; rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
  conv_lhs => arg 2; ext c₁; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ ?_
  let frest : α → Module.End 𝕜 V := fun a ↦
    if ha : a = x.1 ∨ a = pm.val x.1 then 1
    else if ht : posOfOrient pm o₁ ho₁ a ∈ T then
      ρ (if o₁ a = true then b₁ (c₁ ⟨posOfOrient pm o₁ ho₁ a, ht⟩)
         else B.dualBasis hB.2.1 b₁ (c₁ ⟨posOfOrient pm o₁ ho₁ a, ht⟩))
    else
      let hnt' : posOfOrient pm o₁ ho₁ a ∉ T' := fun h ↦ by
        rcases Finset.mem_insert.mp h with heq | hmem
        · exact posOfOrient_ne pm o₁ ho₁ (fun h0 ↦ ha (Or.inl h0))
            (fun h0 ↦ ha (Or.inr h0)) heq
        · exact ht hmem
      ρ (if o₂ a = true then b₂ (c₂ ⟨posOfOrient pm o₁ ho₁ a, hnt'⟩)
         else B.dualBasis hB.2.1 b₂ (c₂ ⟨posOfOrient pm o₁ ho₁ a, hnt'⟩))
  have hneq_rest : ∀ a : α, a ≠ x.1 → a ≠ pm.val x.1 →
      (∀ i : ι, evalMixAux hB ρ b₁ b₂ pm o₁ o₂ ho₁ T' (e1.symm (c₁, i)) c₂ a = frest a) ∧
      (∀ j : ι', evalMixAux hB ρ b₁ b₂ pm o₁ o₂ ho₁ T c₁ (e2.symm (c₂, j)) a = frest a) :=
    fun a h1 h2 ↦ by
      have ha : ¬ (a = x.1 ∨ a = pm.val x.1) := fun h0 ↦ h0.elim h1 h2
      have hpx' : posOfOrient pm o₁ ho₁ a ≠ x := posOfOrient_ne pm o₁ ho₁ h1 h2
      constructor
      · intro i; simp only [frest, ha, ↓reduceDIte, evalMixAux]
        by_cases ht : posOfOrient pm o₁ ho₁ a ∈ T
        · simp [T', ht, e1, hpx']
        · simp [T', ht, hpx']
      · intro j; simp only [frest, ha, ↓reduceDIte, evalMixAux]
        by_cases ht : posOfOrient pm o₁ ho₁ a ∈ T <;> simp [ht, e2, hpx']
  have hm : ∀ {l' : List α}, x.1 ∉ l' → pm.val x.1 ∉ l' →
      (∀ i a, a ∈ l' → evalMixAux hB ρ b₁ b₂ pm o₁ o₂ ho₁ T' (e1.symm (c₁, i)) c₂ a = frest a) ∧
      (∀ j a, a ∈ l' → evalMixAux hB ρ b₁ b₂ pm o₁ o₂ ho₁ T c₁ (e2.symm (c₂, j)) a = frest a) :=
    fun hx' hm' ↦
      ⟨fun i a ha ↦ (hneq_rest a (fun h0 ↦ hx' (h0 ▸ ha)) (fun h0 ↦ hm' (h0 ▸ ha))).1 i,
       fun j a ha ↦ (hneq_rest a (fun h0 ↦ hx' (h0 ▸ ha)) (fun h0 ↦ hm' (h0 ▸ ha))).2 j⟩
  have h1x : ∀ i, evalMixAux hB ρ b₁ b₂ pm o₁ o₂ ho₁ T' (e1.symm (c₁, i)) c₂ x.1 = ρ (b₁ i) :=
    fun _ ↦ by simp [evalMixAux, hpx, hxT', x.2, e1]
  have h1m : ∀ i, evalMixAux hB ρ b₁ b₂ pm o₁ o₂ ho₁ T' (e1.symm (c₁, i)) c₂ (pm.val x.1) =
      ρ (B.dualBasis hB.2.1 b₁ i) :=
    fun _ ↦ by simp [evalMixAux, hpmx, hxT', hmx1, e1]
  have hbilin : ∀ (A C D : Module.End 𝕜 V),
      ∑ i : ι, traceSandwich ρ A C D (b₁ i) (B.dualBasis hB.2.1 b₁ i) =
      ∑ j : ι', traceSandwich ρ A C D (b₂ j) (B.dualBasis hB.2.1 b₂ j) :=
    fun A C D ↦ LinearMap.sum_apply_dualBasis_eq _ hB.2.1 b₁ b₂
  have hbilin_flip : ∀ (A C D : Module.End 𝕜 V),
      ∑ i : ι, traceSandwich ρ A C D (b₁ i) (B.dualBasis hB.2.1 b₁ i) =
      ∑ j : ι', traceSandwich ρ A C D (B.dualBasis hB.2.1 b₂ j) (b₂ j) :=
    fun A C D ↦ (hbilin A C D).trans (casimir_symm_aux hB b₂ _)
  rcases nodup_split_two hnd (hcov x.1) (hcov (pm.val x.1)) (pm.apply_ne x.1).symm with
      ⟨l₁, l₂, l₃, rfl, hx1, hx2, hx3, hm1, hm2, hm3⟩ |
      ⟨l₁, l₂, l₃, rfl, hx1, hx2, hx3, hm1, hm2, hm3⟩
  · refine (Finset.sum_congr rfl fun i _ ↦ trace_prod_split_aux ρ ((hm hx1 hm1).1 i)
      ((hm hx2 hm2).1 i) ((hm hx3 hm3).1 i) (h1x i) (h1m i)).trans ?_
    cases ho2x : o₂ x.1
    · have hmx2 : o₂ (pm.val x.1) = true := by rw [ho₂, ho2x]; rfl
      refine (hbilin_flip _ _ _).trans (Finset.sum_congr rfl fun j _ ↦
        (trace_prod_split_aux ρ ((hm hx1 hm1).2 j) ((hm hx2 hm2).2 j) ((hm hx3 hm3).2 j)
          (by simp [evalMixAux, hpx, hx, ho2x, e2])
          (by simp [evalMixAux, hpmx, hx, hmx2, e2])).symm)
    · have hmx2 : o₂ (pm.val x.1) = false := by rw [ho₂, ho2x]; rfl
      refine (hbilin _ _ _).trans (Finset.sum_congr rfl fun j _ ↦
        (trace_prod_split_aux ρ ((hm hx1 hm1).2 j) ((hm hx2 hm2).2 j) ((hm hx3 hm3).2 j)
          (by simp [evalMixAux, hpx, hx, ho2x, e2])
          (by simp [evalMixAux, hpmx, hx, hmx2, e2])).symm)
  · refine (Finset.sum_congr rfl fun i _ ↦ trace_prod_split_aux ρ ((hm hx1 hm1).1 i)
      ((hm hx2 hm2).1 i) ((hm hx3 hm3).1 i) (h1m i) (h1x i)).trans
      ((casimir_symm_aux hB b₁ _).symm.trans ?_)
    cases ho2x : o₂ x.1
    · have hmx2 : o₂ (pm.val x.1) = true := by rw [ho₂, ho2x]; rfl
      refine (hbilin _ _ _).trans (Finset.sum_congr rfl fun j _ ↦
        (trace_prod_split_aux ρ ((hm hx1 hm1).2 j) ((hm hx2 hm2).2 j) ((hm hx3 hm3).2 j)
          (by simp [evalMixAux, hpmx, hx, hmx2, e2])
          (by simp [evalMixAux, hpx, hx, ho2x, e2])).symm)
    · have hmx2 : o₂ (pm.val x.1) = false := by rw [ho₂, ho2x]; rfl
      refine (hbilin_flip _ _ _).trans (Finset.sum_congr rfl fun j _ ↦
        (trace_prod_split_aux ρ ((hm hx1 hm1).2 j) ((hm hx2 hm2).2 j) ((hm hx3 hm3).2 j)
          (by simp [evalMixAux, hpmx, hx, hmx2, e2])
          (by simp [evalMixAux, hpx, hx, ho2x, e2])).symm)

private theorem lieWeightSum_eq_sumMixAux_univ [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {α : Type*} [Fintype α] [DecidableEq α]
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B) (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V)
    (b₁ : Module.Basis ι 𝕜 𝔤) (b₂ : Module.Basis ι' 𝕜 𝔤) (pm : PerfectMatching α) (l : List α)
    (o₁ o₂ : α → Bool) (ho₁ : ∀ a, o₁ (pm.val a) = !(o₁ a)) :
    lieWeightSum hB ρ b₁ pm l o₁ ho₁ =
      sumMixAux hB ρ b₁ b₂ pm l o₁ o₂ ho₁ Finset.univ := by
  let S := {a : α // o₁ a = true}
  let eU : ({x : S // x ∈ (Finset.univ : Finset S)} → ι) ≃ (S → ι) :=
    Equiv.arrowCongr (Equiv.subtypeUnivEquiv fun _ ↦ Finset.mem_univ _) (Equiv.refl ι)
  let _instEmpty : IsEmpty {x : S // x ∉ (Finset.univ : Finset S)} :=
    ⟨fun ⟨_, h⟩ ↦ h (Finset.mem_univ _)⟩
  let _instUnique : Unique ({x : S // x ∉ (Finset.univ : Finset S)} → ι') := Unique.mk' _
  dsimp only [sumMixAux, lieWeightSum]
  rw [← Equiv.sum_comp eU.symm]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rw [Fintype.sum_unique]
  congr 2
  refine List.map_congr_left fun a _ ↦ ?_
  by_cases ha : o₁ a = true <;> simp [evalMixAux, chordEvalHom, posOfOrient, ha, eU]

private theorem lieWeightSum_eq_sumMixAux_empty [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {α : Type*} [Fintype α] [DecidableEq α]
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B) (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V)
    (b₁ : Module.Basis ι 𝕜 𝔤) (b₂ : Module.Basis ι' 𝕜 𝔤) (pm : PerfectMatching α) (l : List α)
    (o₁ o₂ : α → Bool) (ho₁ : ∀ a, o₁ (pm.val a) = !(o₁ a))
    (ho₂ : ∀ a, o₂ (pm.val a) = !(o₂ a)) :
    lieWeightSum hB ρ b₂ pm l o₂ ho₂ = sumMixAux hB ρ b₁ b₂ pm l o₁ o₂ ho₁ ∅ := by
  let S := {a : α // o₁ a = true}
  let S₂ := {a : α // o₂ a = true}
  let ePos : S₂ ≃ S :=
    { toFun := fun y ↦ posOfOrient pm o₁ ho₁ y.1
      invFun := fun x ↦ if h : o₂ x.1 = true then ⟨x.1, h⟩
        else ⟨pm.val x.1, by rw [ho₂]; cases hh : o₂ x.1 <;> simp_all⟩
      left_inv := fun ⟨a, ha⟩ ↦ by
        dsimp only [posOfOrient]
        by_cases h1 : o₁ a = true
        · simp [h1, ha]
        · have h2 : o₂ (pm.val a) = false := by rw [ho₂, ha]; rfl
          simp [h1, h2, pm.apply_apply]
      right_inv := fun x ↦ by
        by_cases h2 : o₂ x.1 = true
        · simp [h2, posOfOrient, x.2]
        · have h1 : o₁ (pm.val x.1) = false := by rw [ho₁, x.2]; rfl
          simp [h2, posOfOrient, h1, pm.apply_apply] }
  let eE : ({x : S // x ∉ (∅ : Finset S)} → ι') ≃ (S₂ → ι') :=
    Equiv.arrowCongr (ePos.trans (Equiv.subtypeUnivEquiv fun _ ↦ Finset.notMem_empty _).symm).symm
      (Equiv.refl ι')
  let _instEmpty : IsEmpty {x : S // x ∈ (∅ : Finset S)} := ⟨fun ⟨_, h⟩ ↦ Finset.notMem_empty _ h⟩
  let _instUnique : Unique ({x : S // x ∈ (∅ : Finset S)} → ι) := Unique.mk' _
  dsimp only [sumMixAux, lieWeightSum]
  conv_rhs => rw [Fintype.sum_unique]
  rw [← Equiv.sum_comp eE.symm]
  refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
  congr 2
  refine List.map_congr_left fun a _ ↦ ?_
  have heE : ∀ s : S, eE.symm c₂ ⟨s, Finset.notMem_empty _⟩ = c₂ (ePos.symm s) := fun _ ↦ rfl
  by_cases ha : o₂ a = true
  · simp only [evalMixAux, chordEvalHom, ha, ↓reduceIte, ↓reduceDIte, Finset.notMem_empty, heE]
    have hpos_eq : ePos.symm (posOfOrient pm o₁ ho₁ a) = ⟨a, ha⟩ :=
      ePos.symm_apply_apply ⟨a, ha⟩
    rw [hpos_eq]
  · have hpm2 : o₂ (pm.val a) = true := by rw [ho₂]; cases hh : o₂ a <;> simp_all
    have hpos_eq : ePos.symm (posOfOrient pm o₁ ho₁ a) = ⟨pm.val a, hpm2⟩ := by
      rw [← posOfOrient_pm pm o₁ ho₁ a]
      exact ePos.symm_apply_apply ⟨pm.val a, hpm2⟩
    simp only [evalMixAux, chordEvalHom, ha, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
      Finset.notMem_empty, heE, hpos_eq]

/-- Unified basis- and orientation-independence of `lieWeightSum`. -/
theorem lieWeightSum_basis_orient_indep [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    {α : Type*} [Fintype α] [DecidableEq α] {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B)
    (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V) (b₁ : Module.Basis ι 𝕜 𝔤) (b₂ : Module.Basis ι' 𝕜 𝔤)
    (pm : PerfectMatching α) (l : List α) (hnd : l.Nodup) (hcov : ∀ a, a ∈ l)
    (o₁ o₂ : α → Bool) (ho₁ : ∀ a, o₁ (pm.val a) = !(o₁ a)) (ho₂ : ∀ a, o₂ (pm.val a) = !(o₂ a)) :
    lieWeightSum hB ρ b₁ pm l o₁ ho₁ = lieWeightSum hB ρ b₂ pm l o₂ ho₂ := by
  -- Step 1: induct on the set `T` of chords already converted from `(b₁, o₁)` to `(b₂, o₂)`.
  have hall : ∀ T : Finset {a : α // o₁ a = true},
      sumMixAux hB ρ b₁ b₂ pm l o₁ o₂ ho₁ T =
      sumMixAux hB ρ b₁ b₂ pm l o₁ o₂ ho₁ ∅ := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => rfl
    | @insert x T hx ih =>
      rw [sumMixAux_insert hB ρ b₁ b₂ pm l hnd hcov o₁ o₂ ho₁ ho₂ T x hx, ih]
  -- Step 2: identify the endpoints `T = univ` and `T = ∅` with the two `lieWeightSum`s.
  rw [lieWeightSum_eq_sumMixAux_univ hB ρ b₁ b₂ pm l o₁ o₂ ho₁, hall Finset.univ,
    ← lieWeightSum_eq_sumMixAux_empty hB ρ b₁ b₂ pm l o₁ o₂ ho₁ ho₂]

private theorem lieWeightSum_congr [Fintype ι] [DecidableEq ι] {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] {B : LinearMap.BilinForm 𝕜 𝔤}
    (hB : IsMetricLieForm B) (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V) (b : Module.Basis ι 𝕜 𝔤)
    (e : α ≃ β) (pm : PerfectMatching α) (l : List α) (o : β → Bool)
    (ho : ∀ y, o ((PerfectMatching.congr e pm).val y) = !(o y)) :
    lieWeightSum hB ρ b (PerfectMatching.congr e pm) (l.map e) o ho =
      lieWeightSum hB ρ b pm l (fun a ↦ o (e a)) (fun a ↦ by
        simpa [PerfectMatching.congr_val_apply] using ho (e a)) := by
  let eS : {a : α // o (e a) = true} ≃ {y : β // o y = true} :=
    { toFun := fun a ↦ ⟨e a.1, a.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by simpa using y.2⟩
      left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  rw [lieWeightSum, lieWeightSum, ← Equiv.sum_comp (Equiv.arrowCongr eS (Equiv.refl ι))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 2
  rw [List.map_map]
  refine List.map_congr_left fun a _ ↦ ?_
  by_cases ha : o (e a) = true <;> simp [chordEvalHom, Function.comp_def, ha, eS]

private theorem lieWeightSum_cyclic [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]
    [DecidableEq α] {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B)
    (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V) (b : Module.Basis ι 𝕜 𝔤) (pm : PerfectMatching α)
    (a : α) (t : List α) (o : α → Bool) (ho : ∀ x, o (pm.val x) = !(o x)) :
    lieWeightSum hB ρ b pm (t ++ [a]) o ho = lieWeightSum hB ρ b pm (a :: t) o ho :=
  Finset.sum_congr rfl fun _ _ ↦ by
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, LinearMap.trace_mul_comm]

/-! ### 3. Metrized Lie Weight System and `4T` -/

/-- Canonical orientation of chords of a perfect matching `p` on `Fin N`, marking each chord's
smaller endpoint (`k < p k`) as `true`. -/
@[expose] def stdOrientAux {N : ℕ} (p : PerfectMatching (Fin N)) : Fin N → Bool :=
  fun k ↦ decide (k < p.val k)

/-- Evaluation of `stdOrientAux` at a dart `k`. -/
theorem stdOrientAux_apply {N : ℕ} (p : PerfectMatching (Fin N)) (k : Fin N) :
    stdOrientAux p k = decide (k < p.val k) := by
  rw [stdOrientAux]

/-- `stdOrientAux p` flips orientation across each chord `{k, p k}`. -/
theorem stdOrientAux_matching {N : ℕ} (p : PerfectMatching (Fin N)) (k : Fin N) :
    stdOrientAux p (p.val k) = !(stdOrientAux p k) := by
  dsimp only [stdOrientAux]
  by_cases h : k < p.val k
  · rw [decide_eq_true h, decide_eq_false (by rw [p.apply_apply]; exact lt_asymm h)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by
      rw [p.apply_apply]; exact lt_of_le_of_ne (not_lt.mp h) (p.apply_ne k))]; rfl

private theorem lieWeightSum_cyclicShift [Fintype ι] [DecidableEq ι] {n : ℕ}
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B) (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V)
    (b : Module.Basis ι 𝕜 𝔤) (p : PerfectMatching (Fin (2 * n))) :
    lieWeightSum hB ρ b p (List.finRange (2 * n)) (stdOrientAux p) (stdOrientAux_matching p) =
      lieWeightSum hB ρ b p.cyclicShift (List.finRange (2 * n))
        (stdOrientAux p.cyclicShift) (stdOrientAux_matching p.cyclicShift) := by
  cases n with
  | zero => rw [show p.cyclicShift = p from Subtype.ext (Equiv.ext fun i ↦ Fin.elim0 i)]
  | succ m =>
    let n' := 2 * m + 1
    let r := finRotate (n' + 1)
    let L := List.finRange (n' + 1)
    have hcs : PerfectMatching.congr r.symm p = p.cyclicShift := Subtype.ext (Equiv.ext fun i ↦ by
      simp [PerfectMatching.cyclicShift_val_apply, r])
    have hfr_map : L.map r =
        ((List.finRange n').map fun j ↦ (⟨j.val + 1, by omega⟩ : Fin (n' + 1))) ++ [0] :=
      List.ext_getElem (by simp [L]) fun j hj _ ↦ by
        rw [List.getElem_map, List.getElem_finRange]
        by_cases hl : j < n'
        · rw [List.getElem_append_left (by simp [hl]), List.getElem_map, List.getElem_finRange]
          exact Fin.ext (coe_finRotate_of_ne_last (by simp [Fin.ext_iff, Fin.last]; omega))
        · have hj' : j = n' := by simp [L] at hj; omega
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_finRange, hj', Nat.sub_self,
            List.getElem_singleton]
          exact finRotate_last (n := n')
    have hfr_cons : L =
        0 :: ((List.finRange n').map fun j ↦ (⟨j.val + 1, by omega⟩ : Fin (n' + 1))) :=
      List.ext_getElem (by simp [L]) fun j hj _ ↦ by cases j <;> simp [L, List.getElem_finRange]
    have h1 : lieWeightSum hB ρ b p L (stdOrientAux p) (stdOrientAux_matching p) =
        lieWeightSum hB ρ b p (L.map r) (stdOrientAux p) (stdOrientAux_matching p) := by
      rw [hfr_map, lieWeightSum_cyclic, ← hfr_cons]
    have h2 := lieWeightSum_basis_orient_indep hB ρ b b p (L.map r)
      ((List.nodup_finRange (n' + 1)).map r.injective)
      (fun a ↦ List.mem_map.mpr ⟨r.symm a, List.mem_finRange _, r.apply_symm_apply a⟩)
      (stdOrientAux p) (fun a ↦ stdOrientAux (PerfectMatching.congr r.symm p) (r.symm a))
      (stdOrientAux_matching p) (fun a ↦ by
        simpa [PerfectMatching.congr_val_apply] using
          stdOrientAux_matching (PerfectMatching.congr r.symm p) (r.symm a))
    have h3 := (lieWeightSum_congr hB ρ b r.symm p (L.map r)
      (stdOrientAux (PerfectMatching.congr r.symm p))
      (stdOrientAux_matching (PerfectMatching.congr r.symm p))).symm
    refine h1.trans (h2.trans (h3.trans ?_))
    rw [show (L.map r).map r.symm = L by rw [List.map_map]; simp [Function.comp_def]]
    generalize PerfectMatching.congr r.symm p = q at hcs ⊢
    subst hcs
    rfl

/-- **Bar-Natan's metrized Lie algebra weight system** `W_{𝔤, B, ρ}` on canonical chord diagrams
of degree `n`. -/
noncomputable def metrizedLieWeightSystem {n : ℕ} [FiniteDimensional 𝕜 𝔤]
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B) (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V) :
    Combinatorics.ChordDiagram n → 𝕜 :=
  Quotient.lift (fun p : PerfectMatching (Fin (2 * n)) ↦
      lieWeightSum hB ρ (Module.finBasis 𝕜 𝔤) p (List.finRange (2 * n))
        (stdOrientAux p) (stdOrientAux_matching p)) fun p q hpq ↦ by
    obtain ⟨k, rfl⟩ := (PerfectMatching.cyclicEquiv_iff n p q).mp hpq
    clear hpq
    induction k generalizing p with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, ← ih p.cyclicShift]
      exact lieWeightSum_cyclicShift hB ρ (Module.finBasis 𝕜 𝔤) p

/-- Evaluation of `metrizedLieWeightSystem` on any matching using an arbitrary finite basis `b`
and arbitrary chord orientation `o`. -/
theorem metrizedLieWeightSystem_mk_eq [FiniteDimensional 𝕜 𝔤] [Fintype ι] [DecidableEq ι] {n : ℕ}
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B) (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V)
    (b : Module.Basis ι 𝕜 𝔤) (p : PerfectMatching (Fin (2 * n))) (o : Fin (2 * n) → Bool)
    (ho : ∀ a, o (p.val a) = !(o a)) :
    metrizedLieWeightSystem hB ρ (Combinatorics.ChordDiagram.mk p) =
      lieWeightSum hB ρ b p (List.finRange (2 * n)) o ho :=
  lieWeightSum_basis_orient_indep hB ρ (Module.finBasis 𝕜 𝔤) b p (List.finRange (2 * n))
    (List.nodup_finRange _) List.mem_finRange _ _ _ _

/-- On the empty chord diagram, `metrizedLieWeightSystem` evaluates to `trace 1`. -/
@[simp] theorem metrizedLieWeightSystem_empty [FiniteDimensional 𝕜 𝔤] {B : LinearMap.BilinForm 𝕜 𝔤}
    (hB : IsMetricLieForm B) (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V) :
    metrizedLieWeightSystem hB ρ emptyChordDiagram = LinearMap.trace 𝕜 V (1 : Module.End 𝕜 V) := by
  change metrizedLieWeightSystem hB ρ (Combinatorics.ChordDiagram.mk emptyMatching) = _
  rw [metrizedLieWeightSystem_mk_eq hB ρ (Module.finBasis 𝕜 𝔤) emptyMatching
    (stdOrientAux emptyMatching) (stdOrientAux_matching emptyMatching), lieWeightSum]
  let _instEmpty : IsEmpty {a : Fin (2 * 0) // stdOrientAux emptyMatching a = true} :=
    ⟨fun ⟨a, _⟩ ↦ Fin.elim0 a⟩
  let _instUnique : Unique ({a : Fin (2 * 0) // stdOrientAux emptyMatching a = true} →
      Fin (Module.finrank 𝕜 𝔤)) := Unique.mk' _
  rw [Fintype.sum_unique]
  rfl

/-- On the single chord diagram `Θ`, `metrizedLieWeightSystem` evaluates to `trace (casimirEnd)`. -/
@[simp] theorem metrizedLieWeightSystem_single [FiniteDimensional 𝕜 𝔤] {B : LinearMap.BilinForm 𝕜 𝔤}
    (hB : IsMetricLieForm B) (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V) :
    metrizedLieWeightSystem hB ρ singleChordDiagram = LinearMap.trace 𝕜 V (casimirEnd hB ρ) := by
  let b := Module.finBasis 𝕜 𝔤
  have hsm0 : singleMatching.val 0 = 1 :=
    (Fin.exists_fin_two.mp ⟨singleMatching.val 0, rfl⟩).resolve_left (singleMatching.apply_ne 0)
  have hsm1 : singleMatching.val 1 = 0 := singleMatching.apply_eq_of_apply_eq hsm0
  change metrizedLieWeightSystem hB ρ (Combinatorics.ChordDiagram.mk singleMatching) = _
  rw [metrizedLieWeightSystem_mk_eq hB ρ b singleMatching
    (stdOrientAux singleMatching) (stdOrientAux_matching singleMatching), lieWeightSum]
  have h0 : stdOrientAux singleMatching 0 = true := by simp [stdOrientAux, hsm0]
  have h1 : stdOrientAux singleMatching 1 = false := by simp [stdOrientAux, hsm1]
  let S := {a : Fin (2 * 1) // stdOrientAux singleMatching a = true}
  let e : (S → Fin (Module.finrank 𝕜 𝔤)) ≃ Fin (Module.finrank 𝕜 𝔤) :=
    { toFun := fun c ↦ c ⟨0, h0⟩
      invFun := fun i _ ↦ i
      left_inv := fun c ↦ funext fun ⟨a, ha⟩ ↦ by
        fin_cases a
        · rfl
        · exact absurd ha (by simp [h1])
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp e.symm, casimirEnd, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show List.finRange (2 * 1) = [0, 1] by decide]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, chordEvalHom,
    h0, h1, ↓reduceDIte, Bool.false_eq_true, e, Equiv.coe_fn_symm_mk, b]

private def modelOrientAux {m : ℕ} (ρ : PerfectMatching (Fin (2 * m))) :
    Combinatorics.FourTermConfig.ModelDart m → Bool
  | none => false
  | some (Sum.inl ⟨0, _⟩) => true
  | some (Sum.inl ⟨1, _⟩) => true
  | some (Sum.inl ⟨2, _⟩) => false
  | some (Sum.inr u) => decide (u < ρ.val u)

private theorem modelOrientAux_matching {m : ℕ} (ρ : PerfectMatching (Fin (2 * m)))
    (d : Combinatorics.FourTermConfig.ModelDart m) :
    modelOrientAux ρ ((Combinatorics.FourTermConfig.modelMatching ρ).val d) =
      !(modelOrientAux ρ d) := by
  rcases d with _ | (r | u)
  · simp [modelOrientAux, Combinatorics.FourTermConfig.modelMatching_none]
  · fin_cases r <;> simp [modelOrientAux,
      Combinatorics.FourTermConfig.modelMatching_inl_zero,
      Combinatorics.FourTermConfig.modelMatching_inl_one,
      Combinatorics.FourTermConfig.modelMatching_inl_two]
  · simpa [modelOrientAux, stdOrientAux, Combinatorics.FourTermConfig.modelMatching_inr] using
      stdOrientAux_matching ρ u

private theorem metrizedLieWeightSystem_fourTerm_eval_dartList [FiniteDimensional 𝕜 𝔤] {m : ℕ}
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B) (ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V)
    (cfg : Combinatorics.FourTermConfig m) (idx : Fin 4) :
    metrizedLieWeightSystem hB ρ (cfg.chordDiagram idx) =
      lieWeightSum hB ρ (Module.finBasis 𝕜 𝔤)
        (Combinatorics.FourTermConfig.modelMatching cfg.matching) (cfg.dartList idx)
        (modelOrientAux cfg.matching) (modelOrientAux_matching cfg.matching) := by
  let b := Module.finBasis 𝕜 𝔤
  let pm := Combinatorics.FourTermConfig.modelMatching cfg.matching
  let mOrd := modelOrientAux cfg.matching
  have hmOrd : ∀ d, mOrd (pm.val d) = !(mOrd d) := modelOrientAux_matching cfg.matching
  rw [cfg.chordDiagram_def]
  let e := cfg.dartEquiv idx
  have hmap : (List.finRange (2 * (m + 2))).map e = cfg.dartList idx :=
    List.ext_getElem (by simp [cfg.length_dartList]) fun k hk _ ↦ by
      simp [List.getElem_finRange, e, cfg.dartEquiv_apply]
  have hpm : pm = PerfectMatching.congr e (cfg.diagram idx) := Subtype.ext (Equiv.ext fun x ↦ by
    rw [PerfectMatching.congr_val_apply, cfg.diagram_def idx, PerfectMatching.congr_val_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  calc metrizedLieWeightSystem hB ρ (Combinatorics.ChordDiagram.mk (cfg.diagram idx))
      = lieWeightSum hB ρ b (cfg.diagram idx) (List.finRange (2 * (m + 2)))
          (fun k ↦ mOrd (e k)) (fun k ↦ by
            rw [((cfg.diagram_val_eq_iff idx k _).mp rfl).symm]; exact hmOrd (e k)) :=
        metrizedLieWeightSystem_mk_eq hB ρ b (cfg.diagram idx) _ _
    _ = lieWeightSum hB ρ b (PerfectMatching.congr e (cfg.diagram idx))
          ((List.finRange (2 * (m + 2))).map e) mOrd (by rw [← hpm]; exact hmOrd) :=
        (lieWeightSum_congr hB ρ b e (cfg.diagram idx) _ mOrd _).symm
    _ = lieWeightSum hB ρ b pm (cfg.dartList idx) mOrd hmOrd := by simp only [hmap, ← hpm]

private def fourTermModelSubEquiv {m : ℕ} (ρ : PerfectMatching (Fin (2 * m))) (ι0 : Type*) :
    ({d : Combinatorics.FourTermConfig.ModelDart m // modelOrientAux ρ d = true} → ι0) ≃
      (({u : Fin (2 * m) // u < ρ.val u} → ι0) × ι0) × ι0 where
  toFun c := ((fun u ↦ c ⟨some (Sum.inr u.1), decide_eq_true u.2⟩,
      c ⟨some (Sum.inl 0), rfl⟩), c ⟨some (Sum.inl 1), rfl⟩)
  invFun := fun ⟨⟨cbg, i₀⟩, j⟩ d ↦ match d with
    | ⟨some (Sum.inl ⟨0, _⟩), _⟩ => i₀
    | ⟨some (Sum.inl ⟨1, _⟩), _⟩ => j
    | ⟨some (Sum.inr u), hu⟩ => cbg ⟨u, of_decide_eq_true hu⟩
    | ⟨none, h⟩ => absurd h Bool.false_ne_true
    | ⟨some (Sum.inl ⟨2, _⟩), h⟩ => absurd h Bool.false_ne_true
  left_inv c := funext fun ⟨d, hd⟩ ↦ by
    rcases d with _ | (r | u)
    · exact absurd hd Bool.false_ne_true
    · fin_cases r <;> [rfl; rfl; exact absurd hd Bool.false_ne_true]
    · rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- **Four-term (`4T`) theorem** for `metrizedLieWeightSystem`. -/
theorem metrizedLieWeightSystem_satisfies_fourTerm [FiniteDimensional 𝕜 𝔤] {n : ℕ}
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B) {ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V}
    (hρ : IsLieEndRep ρ) :
    Combinatorics.SatisfiesFourTerm (metrizedLieWeightSystem (n := n) hB ρ) := by
  intro c₁ c₂ c₃ c₄ h
  rw [Combinatorics.isFourTermTuple_def] at h
  obtain ⟨m, rfl, cfg, rfl, rfl, rfl, rfl⟩ := h
  -- Step 1: express all four evaluations using the shared model matching and orientation.
  let b := Module.finBasis 𝕜 𝔤
  let b' := B.dualBasis hB.2.1 b
  let ι0 := Fin (Module.finrank 𝕜 𝔤)
  let pm := Combinatorics.FourTermConfig.modelMatching cfg.matching
  let mOrd := modelOrientAux cfg.matching
  have hmOrd : ∀ d, mOrd (pm.val d) = !(mOrd d) := modelOrientAux_matching cfg.matching
  rw [metrizedLieWeightSystem_fourTerm_eval_dartList hB ρ cfg 0,
    metrizedLieWeightSystem_fourTerm_eval_dartList hB ρ cfg 1,
    metrizedLieWeightSystem_fourTerm_eval_dartList hB ρ cfg 2,
    metrizedLieWeightSystem_fourTerm_eval_dartList hB ρ cfg 3]
  -- Step 2: factor out the background and base-chord colorings `(cbg, i₀)` from `j`.
  let eS := fourTermModelSubEquiv cfg.matching ι0
  have hre : ∀ idx : Fin 4, lieWeightSum hB ρ b pm (cfg.dartList idx) mOrd hmOrd =
      ∑ cbg : {u : Fin (2 * m) // u < cfg.matching.val u} → ι0, ∑ i₀ : ι0, ∑ j : ι0,
        LinearMap.trace 𝕜 V (((cfg.dartList idx).map
          (chordEvalHom hB ρ b pm mOrd hmOrd (eS.symm ((cbg, i₀), j)))).prod) :=
    fun idx ↦ by
      rw [lieWeightSum, ← Equiv.sum_comp eS.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [hre 0, hre 1, hre 2, hre 3]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun cbg _ ↦ Finset.sum_eq_zero fun i₀ _ ↦ ?_
  -- Step 3: combine the four products using the `STU` commutator identity and `ad`-invariance.
  let fbg : Fin (2 * m) → Module.End 𝕜 V := fun u ↦
    ρ (if hu : u < cfg.matching.val u then b (cbg ⟨u, hu⟩)
       else b' (cbg ⟨cfg.matching.val u, by
         rw [cfg.matching.apply_apply]
         exact lt_of_le_of_ne (not_lt.mp hu) (cfg.matching.apply_ne u)⟩))
  have hsum := cfg.sum_eq
  let A := ((List.finRange cfg.a).map fun i ↦ fbg ⟨i.val, by omega⟩).prod
  let B' := ((List.finRange cfg.b).map fun i ↦ fbg ⟨cfg.a + i.val, by omega⟩).prod
  let C := ((List.finRange cfg.c).map fun i ↦ fbg ⟨cfg.a + cfg.b + i.val, by omega⟩).prod
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
    (casimir_ad_invariant_aux hB b (traceSandwich ρ (ρ (b i₀) * A) B' C) (b' i₀))
  let g := chordEvalHom hB ρ b pm mOrd hmOrd (eS.symm ((cbg, i₀), j))
  have hinr : ∀ u : Fin (2 * m), g (some (Sum.inr u)) = fbg u := fun u ↦ by
    by_cases hu : u < cfg.matching.val u <;>
      · simp [g, chordEvalHom, fbg, mOrd, modelOrientAux, pm, hu,
          Combinatorics.FourTermConfig.modelMatching_inr, b']
        rfl
  have ⟨hg0, hgn, hg1, hg2⟩ : g (some (Sum.inl 0)) = ρ (b i₀) ∧ g none = ρ (b' i₀) ∧
      g (some (Sum.inl 1)) = ρ (b j) ∧ g (some (Sum.inl 2)) = ρ (b' j) :=
    ⟨by simp [g, chordEvalHom, mOrd, modelOrientAux]; rfl,
     by simp [g, chordEvalHom, mOrd, modelOrientAux, pm,
       Combinatorics.FourTermConfig.modelMatching_none, b']; rfl,
     by simp [g, chordEvalHom, mOrd, modelOrientAux]; rfl,
     by simp [g, chordEvalHom, mOrd, modelOrientAux, pm,
       Combinatorics.FourTermConfig.modelMatching_inl_two, b']; rfl⟩
  let MD := Combinatorics.FourTermConfig.ModelDart m
  let sA : List MD := (List.finRange cfg.a).map fun i ↦ some (Sum.inr ⟨i.val, by omega⟩)
  let sB : List MD := (List.finRange cfg.b).map fun i ↦ some (Sum.inr ⟨cfg.a + i.val, by omega⟩)
  let sC : List MD := (List.finRange cfg.c).map fun i ↦
    some (Sum.inr ⟨cfg.a + cfg.b + i.val, by omega⟩)
  let d0 : MD := some (Sum.inl 0)
  let d1 : MD := some (Sum.inl 1)
  let d2 : MD := some (Sum.inl 2)
  have ⟨h0, h1, h2, h3⟩ : cfg.dartList 0 = [d0] ++ sA ++ ([none, d1] ++ sB ++ [d2]) ++ sC ∧
      cfg.dartList 1 = [d0] ++ sA ++ ([d1, none] ++ sB ++ [d2]) ++ sC ∧
      cfg.dartList 2 = [d0] ++ sA ++ ([d1] ++ sB ++ [none, d2]) ++ sC ∧
      cfg.dartList 3 = [d0] ++ sA ++ ([d1] ++ sB ++ [d2, none]) ++ sC := ⟨rfl, rfl, rfl, rfl⟩
  change LinearMap.trace 𝕜 V (((cfg.dartList 0).map g).prod) -
    LinearMap.trace 𝕜 V (((cfg.dartList 1).map g).prod) +
    LinearMap.trace 𝕜 V (((cfg.dartList 2).map g).prod) -
    LinearMap.trace 𝕜 V (((cfg.dartList 3).map g).prod) = _
  rw [h0, h1, h2, h3]
  simp only [sA, sB, sC, d0, d1, d2, List.map_append, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, hinr, hg0, hgn, hg1, hg2, List.prod_append, List.prod_cons, List.prod_nil,
    mul_one, traceSandwich, LinearMap.mk₂_apply, A, B', C, ← map_sub, ← map_add]
  congr 1
  rw [hρ (b' i₀) (b j), hρ (b' i₀) (b' j)]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

/-- Bundled four-term weight system attached to `(𝔤, B, ρ)`. -/
noncomputable def metrizedLieFourTermWeightSystem {n : ℕ} [FiniteDimensional 𝕜 𝔤]
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B) {ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V}
    (hρ : IsLieEndRep ρ) : Combinatorics.WeightSystem n 𝕜 :=
  ⟨metrizedLieWeightSystem hB ρ, metrizedLieWeightSystem_satisfies_fourTerm hB hρ⟩

/-- Evaluation of `metrizedLieFourTermWeightSystem` recovers `metrizedLieWeightSystem`. -/
@[simp] theorem metrizedLieFourTermWeightSystem_apply {n : ℕ} [FiniteDimensional 𝕜 𝔤]
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B) {ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V}
    (hρ : IsLieEndRep ρ) (d : Combinatorics.ChordDiagram n) :
    (metrizedLieFourTermWeightSystem hB hρ).1 d = metrizedLieWeightSystem hB ρ d := by
  rfl

/-- **Bar-Natan's `AS` / `IHX` / `STU` / `4T` Theorem for Metrized Lie Weight Systems:**
for any finite-dimensional Lie algebra `𝔤` with metric Lie form `B` and Lie representation
`ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V`, the structure tensor satisfies `AS` and contracted `IHX`,
`ρ` satisfies `STU` with central Casimir `casimirEnd hB ρ`, and `metrizedLieWeightSystem hB ρ`
satisfies the four-term (`4T`) relation in every degree `n`. -/
theorem metrizedLieWeightSystem_satisfies_fourTermSTU [FiniteDimensional 𝕜 𝔤] {n : ℕ}
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B) {ρ : 𝔤 →ₗ[𝕜] Module.End 𝕜 V}
    (hρ : IsLieEndRep ρ) :
    (∀ x y z : 𝔤, structureTensor B x y z = -structureTensor B y x z) ∧
    (∀ x₁ x₂ x₃ x₄ : 𝔤,
      let b := Module.finBasis 𝕜 𝔤
      (∑ i, structureTensor B x₁ x₂ (b i) *
        structureTensor B x₃ x₄ (B.dualBasis hB.2.1 b i)) -
      (∑ i, structureTensor B x₁ x₃ (b i) *
        structureTensor B x₂ x₄ (B.dualBasis hB.2.1 b i)) +
      (∑ i, structureTensor B x₁ x₄ (b i) *
        structureTensor B x₂ x₃ (B.dualBasis hB.2.1 b i)) = 0) ∧
    (∀ x y : 𝔤, ρ x * ρ y - ρ y * ρ x = ρ ⁅x, y⁆) ∧
    (∀ x : 𝔤, casimirEnd hB ρ * ρ x = ρ x * casimirEnd hB ρ) ∧
    Combinatorics.SatisfiesFourTerm (metrizedLieWeightSystem (n := n) hB ρ) :=
  ⟨structureTensor_antisymm B,
   fun x₁ x₂ x₃ x₄ ↦ structureTensor_ihx hB (Module.finBasis 𝕜 𝔤) x₁ x₂ x₃ x₄,
   fun x y ↦ (hρ x y).symm,
   casimirEnd_comm hB hρ,
   metrizedLieWeightSystem_satisfies_fourTerm hB hρ⟩

end CasimirAndWeight

/-! ### 4. Sub-Matchings Induced on Chord Subsets -/

section SubMatchingHelpers

/-- Uniqueness of strict-monotone indexing `Fin k → ↥S` against `S.orderIsoOfFin`. -/
theorem finset_orderIsoOfFin_eq_of_strictMono {N k : ℕ} {S : Finset (Fin N)}
    (hcard : S.card = k) (f : Fin k → ↥S) (hf : StrictMono f) (i : Fin k) :
    (S.orderIsoOfFin hcard i).1 = (f i).1 := by
  have heq := Finset.orderEmbOfFin_unique hcard (fun x ↦ (f x).2) hf
  rw [Finset.coe_orderIsoOfFin_apply]
  exact (congrFun heq i).symm

/-- Sub-matching induced on a `p`-invariant dart set `S` of cardinality `2 * k` in cyclic order. -/
noncomputable def subMatchingOfSet {n k : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (S : Finset (Fin (2 * n))) (hcard : S.card = 2 * k)
    (hinv : ∀ x ∈ S, p.val x ∈ S) : PerfectMatching (Fin (2 * k)) :=
  let e : Fin (2 * k) ≃o ↥S := S.orderIsoOfFin hcard
  let f : Fin (2 * k) → Fin (2 * k) := fun i ↦ e.symm ⟨p.val (e i).1, hinv _ (e i).2⟩
  have hf : Function.Involutive f := fun i ↦ by
    dsimp only [f]
    apply e.injective
    ext
    simp [p.apply_apply]
  PerfectMatching.mk hf.toPerm
    (fun i ↦ by simp only [Function.Involutive.coe_toPerm]; exact hf i)
    (fun i h ↦ p.apply_ne (e i).1 (by
      have h' : f i = i := by simpa [Function.Involutive.coe_toPerm] using h
      have heq := congrArg (fun j ↦ (e j).1) h'
      simp [f] at heq))

/-- Partner formula for `subMatchingOfSet` lifted back into `Fin (2 * n)` via `orderIsoOfFin`. -/
theorem subMatchingOfSet_val {n k : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (S : Finset (Fin (2 * n))) (hcard : S.card = 2 * k) (hinv : ∀ x ∈ S, p.val x ∈ S)
    (i : Fin (2 * k)) :
    (S.orderIsoOfFin hcard ((subMatchingOfSet p S hcard hinv).val i)).1 =
      p.val (S.orderIsoOfFin hcard i).1 := by
  dsimp only [subMatchingOfSet]
  rw [PerfectMatching.val_mk]
  simp [Function.Involutive.coe_toPerm]

/-- The dart subset corresponding to a subset `E` of edges (chords) of `p.toRibbonGraph`. -/
def edgeDarts {n : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (E : Finset p.toRibbonGraph.Edge) : Finset (Fin (2 * n)) :=
  let _instDec : DecidablePred (fun i : Fin (2 * n) ↦ p.toRibbonGraph.edgeOf i ∈ E) :=
    fun i ↦ Finset.decidableMem (p.toRibbonGraph.edgeOf i) E
  Finset.univ.filter fun i : Fin (2 * n) ↦ p.toRibbonGraph.edgeOf i ∈ E

/-- Membership characterization for `edgeDarts p E`. -/
@[simp] theorem mem_edgeDarts_iff {n : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (E : Finset p.toRibbonGraph.Edge) (i : Fin (2 * n)) :
    i ∈ edgeDarts p E ↔ p.toRibbonGraph.edgeOf i ∈ E := by
  dsimp only [edgeDarts]
  simp [Finset.mem_filter]

/-- `edgeDarts p E` is closed under the matching involution `p`. -/
theorem edgeDarts_inv {n : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (E : Finset p.toRibbonGraph.Edge) {x : Fin (2 * n)} (hx : x ∈ edgeDarts p E) :
    p.val x ∈ edgeDarts p E := by
  rw [mem_edgeDarts_iff] at hx ⊢
  have he : p.toRibbonGraph.edgeOf (p.val x) = p.toRibbonGraph.edgeOf x :=
    p.toRibbonGraph.edgeOf_edgeRev x
  rwa [he]

/-- Each chord edge contributes two darts, so `(edgeDarts p E).card = 2 * E.card`. -/
theorem card_edgeDarts {n : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (E : Finset p.toRibbonGraph.Edge) : (edgeDarts p E).card = 2 * E.card := by
  let _instDec : ∀ e : p.toRibbonGraph.Edge,
      DecidablePred (fun i : Fin (2 * n) ↦ p.toRibbonGraph.edgeOf i = e) :=
    fun e i ↦ p.toRibbonGraph.instDecidableEqEdge (p.toRibbonGraph.edgeOf i) e
  have hfib : ∀ e : p.toRibbonGraph.Edge,
      (Finset.univ.filter fun i : Fin (2 * n) ↦ p.toRibbonGraph.edgeOf i = e).card = 2 := by
    intro e
    obtain ⟨i, rfl⟩ := p.toRibbonGraph.edgeOf_surjective e
    let i₀ : Fin (2 * n) := i
    have hset : (Finset.univ.filter fun j : Fin (2 * n) ↦
        p.toRibbonGraph.edgeOf j = p.toRibbonGraph.edgeOf i₀) =
        ({i₀, p.val i₀} : Finset (Fin (2 * n))) := by
      refine Finset.ext fun j ↦ ?_
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      have heqv : p.toRibbonGraph.edgeOf j = p.toRibbonGraph.edgeOf i₀ ↔
          j = i₀ ∨ j = p.val i₀ := p.toRibbonGraph.edgeOf_eq_edgeOf_iff (d := j) (d' := i₀)
      exact ⟨fun h ↦ heqv.mp h.2, fun h ↦ ⟨Finset.mem_univ _, heqv.mpr h⟩⟩
    exact (congrArg Finset.card hset).trans (Finset.card_pair (p.apply_ne i₀).symm)
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun i : Fin (2 * n) ↦ p.toRibbonGraph.edgeOf i)
    (s := edgeDarts p E) (t := E) (fun x hx ↦ (mem_edgeDarts_iff p E x).mp hx)
  rw [hsum]
  refine (Finset.sum_congr rfl fun e he ↦ ?_).trans
    (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  refine (congrArg Finset.card ?_).trans (hfib e)
  refine Finset.ext fun x ↦ ?_
  rw [Finset.mem_filter, Finset.mem_filter, mem_edgeDarts_iff]
  exact ⟨fun h ↦ ⟨Finset.mem_univ _, h.2⟩, fun h ↦ ⟨h.2 ▸ he, h.2⟩⟩

/-- Sub-matching induced on a subset `E` of chords of `p`. -/
noncomputable def subMatchingEdge {n : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (E : Finset p.toRibbonGraph.Edge) : PerfectMatching (Fin (2 * E.card)) :=
  subMatchingOfSet p (edgeDarts p E) (card_edgeDarts p E) (fun _ ↦ edgeDarts_inv p E)

/-- Definitional expansion of `subMatchingEdge` in terms of `subMatchingOfSet`. -/
theorem subMatchingEdge_def {n : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (E : Finset p.toRibbonGraph.Edge) :
    subMatchingEdge p E =
      subMatchingOfSet p (edgeDarts p E) (card_edgeDarts p E) (fun _ ↦ edgeDarts_inv p E) := by
  rfl

/-- Partner formula for `subMatchingEdge` lifted back into `Fin (2 * n)`. -/
theorem subMatchingEdge_val {n : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (E : Finset p.toRibbonGraph.Edge) (i : Fin (2 * E.card)) :
    ((edgeDarts p E).orderIsoOfFin (card_edgeDarts p E)
      ((subMatchingEdge p E).val i)).1 =
      p.val ((edgeDarts p E).orderIsoOfFin (card_edgeDarts p E) i).1 := by
  rw [subMatchingEdge_def]
  exact subMatchingOfSet_val p (edgeDarts p E) (card_edgeDarts p E) (fun _ ↦ edgeDarts_inv p E) i

private theorem finRotate_symm_zero_eq_last (m : ℕ) :
    (finRotate (2 * (m + 1))).symm ⟨0, by omega⟩ = Fin.last (2 * m + 1) := by
  apply (finRotate (2 * (m + 1))).injective
  rw [Equiv.apply_symm_apply]
  exact (finRotate_last (n := 2 * m + 1)).symm

private theorem finRotate_symm_val_of_ne_zero (m : ℕ) {x : Fin (2 * (m + 1))} (hx : x.val ≠ 0) :
    ((finRotate (2 * (m + 1))).symm x).val = x.val - 1 := by
  have hx' : finRotate (2 * (m + 1)) ⟨x.val - 1, by omega⟩ = x := Fin.ext (by
    have hlt : (⟨x.val - 1, by omega⟩ : Fin ((2 * m + 1) + 1)) ≠ Fin.last (2 * m + 1) := by
      simp [Fin.ext_iff, Fin.last]
      omega
    have hrot : (finRotate ((2 * m + 1) + 1) ⟨x.val - 1, by omega⟩).val = (x.val - 1) + 1 :=
      coe_finRotate_of_ne_last (n := 2 * m + 1) hlt
    change (finRotate ((2 * m + 1) + 1) ⟨x.val - 1, by omega⟩).val = x.val
    rw [hrot]
    omega)
  have hsym := congrArg (finRotate (2 * (m + 1))).symm hx'
  rw [Equiv.symm_apply_apply] at hsym
  rw [← hsym]

private lemma card_image_finRotate_symm {n k : ℕ} {S : Finset (Fin (2 * n))}
    (hcard : S.card = 2 * k) :
    (S.image (finRotate (2 * n)).symm).card = 2 * k := by
  rw [Finset.card_image_of_injective _ (finRotate (2 * n)).symm.injective, hcard]

private lemma cyclicShift_image_inv {n : ℕ} {p : PerfectMatching (Fin (2 * n))}
    {S : Finset (Fin (2 * n))} (hinv : ∀ x ∈ S, p.val x ∈ S) :
    ∀ x ∈ S.image (finRotate (2 * n)).symm,
      p.cyclicShift.val x ∈ S.image (finRotate (2 * n)).symm := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
  rw [PerfectMatching.cyclicShift_val_apply, Equiv.apply_symm_apply]
  exact Finset.mem_image_of_mem _ (hinv y hy)

private theorem subMatchingOfSet_cyclicShift_mk_zero_mem {m k : ℕ}
    (p : PerfectMatching (Fin (2 * (m + 1)))) (S : Finset (Fin (2 * (m + 1))))
    (hcard : S.card = 2 * k) (hinv : ∀ x ∈ S, p.val x ∈ S)
    (hzero : (⟨0, by omega⟩ : Fin (2 * (m + 1))) ∈ S) :
    Combinatorics.ChordDiagram.mk
        (subMatchingOfSet p.cyclicShift (S.image (finRotate (2 * (m + 1))).symm)
          (card_image_finRotate_symm hcard) (cyclicShift_image_inv hinv)) =
      Combinatorics.ChordDiagram.mk (subMatchingOfSet p S hcard hinv) := by
  let r := finRotate (2 * (m + 1))
  let S' := S.image r.symm
  let hcard' := card_image_finRotate_symm hcard
  let hinv' := cyclicShift_image_inv hinv
  rcases k with _ | k
  · exfalso; have := Finset.card_pos.mpr ⟨_, hzero⟩; omega
  · let e := S.orderIsoOfFin hcard
    let e' := S'.orderIsoOfFin hcard'
    have h0 : r.symm ⟨0, by omega⟩ = Fin.last (2 * m + 1) := finRotate_symm_zero_eq_last m
    have he0 : (e ⟨0, by omega⟩).1 = ⟨0, by omega⟩ := by
      have hle : (e ⟨0, by omega⟩).1.val ≤ 0 := by
        have h1 : e ⟨0, by omega⟩ ≤ e (e.symm ⟨⟨0, by omega⟩, hzero⟩) :=
          e.map_rel_iff.mpr (Fin.zero_le _)
        rw [OrderIso.apply_symm_apply] at h1
        exact h1
      exact Fin.ext (Nat.eq_zero_of_le_zero hle)
    let f : Fin (2 * (k + 1)) → ↥S' := fun i ↦
      ⟨r.symm (e (finRotate (2 * (k + 1)) i)).1, Finset.mem_image_of_mem _ (e _).2⟩
    have hf_strict : StrictMono f := fun i j hij ↦ by
      change (r.symm (e (finRotate (2 * (k + 1)) i)).1).val <
        (r.symm (e (finRotate (2 * (k + 1)) j)).1).val
      have hri : (finRotate (2 * (k + 1)) i).val = i.val + 1 :=
        coe_finRotate_of_ne_last (by simp [Fin.ext_iff, Fin.last]; omega)
      have hnei : (e (finRotate (2 * (k + 1)) i)).1.val ≠ 0 := by
        have hlt_i : e ⟨0, by omega⟩ < e (finRotate (2 * (k + 1)) i) :=
          e.strictMono (by simp only [Fin.lt_def, hri]; omega)
        have hlt_v : (e ⟨0, by omega⟩).1.val < (e (finRotate (2 * (k + 1)) i)).1.val := hlt_i
        rw [he0] at hlt_v
        exact Nat.pos_iff_ne_zero.mp hlt_v
      by_cases hj : j.val = 2 * k + 1
      · have hrj : finRotate (2 * (k + 1)) j = ⟨0, by omega⟩ := by
          rw [show j = Fin.last (2 * k + 1) from Fin.ext hj]; exact finRotate_last
        rw [hrj, he0, h0, finRotate_symm_val_of_ne_zero m hnei]
        change _ < 2 * m + 1
        have := (e (finRotate (2 * (k + 1)) i)).1.isLt
        omega
      · have hrj : (finRotate (2 * (k + 1)) j).val = j.val + 1 :=
          coe_finRotate_of_ne_last (by simp [Fin.ext_iff, Fin.last]; omega)
        have hnej : (e (finRotate (2 * (k + 1)) j)).1.val ≠ 0 := by
          have hlt_j : e ⟨0, by omega⟩ < e (finRotate (2 * (k + 1)) j) :=
            e.strictMono (by simp only [Fin.lt_def, hrj]; omega)
          have hlt_v : (e ⟨0, by omega⟩).1.val < (e (finRotate (2 * (k + 1)) j)).1.val := hlt_j
          rw [he0] at hlt_v
          exact Nat.pos_iff_ne_zero.mp hlt_v
        have hlt : (e (finRotate (2 * (k + 1)) i)).1.val <
            (e (finRotate (2 * (k + 1)) j)).1.val :=
          e.strictMono (by simp only [Fin.lt_def, hri, hrj]; omega)
        rw [finRotate_symm_val_of_ne_zero m hnei, finRotate_symm_val_of_ne_zero m hnej]
        omega
    have hmono : ∀ i, (e' i).1 = r.symm (e (finRotate (2 * (k + 1)) i)).1 := fun i ↦
      finset_orderIsoOfFin_eq_of_strictMono hcard' f hf_strict i
    have hcs : subMatchingOfSet p.cyclicShift S' hcard' hinv' =
        (subMatchingOfSet p S hcard hinv).cyclicShift := by
      apply Subtype.ext
      ext i
      have hv1 := subMatchingOfSet_val p.cyclicShift S' hcard' hinv' i
      rw [hmono, hmono, PerfectMatching.cyclicShift_val_apply, Equiv.apply_symm_apply] at hv1
      rw [← subMatchingOfSet_val p S hcard hinv (finRotate (2 * (k + 1)) i)] at hv1
      have h3 := congrArg (finRotate (2 * (k + 1))).symm
        (e.injective (Subtype.ext (r.symm.injective hv1)))
      rw [Equiv.symm_apply_apply] at h3
      rw [PerfectMatching.cyclicShift_val_apply]
      exact congrArg Fin.val h3
    rw [hcs, Combinatorics.ChordDiagram.mk_cyclicShift]

private theorem subMatchingOfSet_cyclicShift_mk_zero_notMem {m k : ℕ}
    (p : PerfectMatching (Fin (2 * (m + 1)))) (S : Finset (Fin (2 * (m + 1))))
    (hcard : S.card = 2 * k) (hinv : ∀ x ∈ S, p.val x ∈ S)
    (hzero : (⟨0, by omega⟩ : Fin (2 * (m + 1))) ∉ S) :
    Combinatorics.ChordDiagram.mk
        (subMatchingOfSet p.cyclicShift (S.image (finRotate (2 * (m + 1))).symm)
          (card_image_finRotate_symm hcard) (cyclicShift_image_inv hinv)) =
      Combinatorics.ChordDiagram.mk (subMatchingOfSet p S hcard hinv) := by
  let r := finRotate (2 * (m + 1))
  let S' := S.image r.symm
  let hcard' := card_image_finRotate_symm hcard
  let hinv' := cyclicShift_image_inv hinv
  let e := S.orderIsoOfFin hcard
  let e' := S'.orderIsoOfFin hcard'
  let f : Fin (2 * k) → ↥S' := fun i ↦ ⟨r.symm (e i).1, Finset.mem_image_of_mem _ (e i).2⟩
  have hf_strict : StrictMono f := fun i j hij ↦ by
    change (r.symm (e i).1).val < (r.symm (e j).1).val
    have hnei : (e i).1.val ≠ 0 := fun h ↦
      hzero ((show (⟨0, by omega⟩ : Fin (2 * (m + 1))) = (e i).1 from Fin.ext h.symm) ▸ (e i).2)
    have hnej : (e j).1.val ≠ 0 := fun h ↦
      hzero ((show (⟨0, by omega⟩ : Fin (2 * (m + 1))) = (e j).1 from Fin.ext h.symm) ▸ (e j).2)
    have hlt : (e i).1.val < (e j).1.val := e.strictMono hij
    rw [finRotate_symm_val_of_ne_zero m hnei, finRotate_symm_val_of_ne_zero m hnej]
    omega
  have hmono : ∀ i, (e' i).1 = r.symm (e i).1 := fun i ↦
    finset_orderIsoOfFin_eq_of_strictMono hcard' f hf_strict i
  have heq : subMatchingOfSet p.cyclicShift S' hcard' hinv' =
      subMatchingOfSet p S hcard hinv := by
    apply Subtype.ext
    ext i
    have hv1 := subMatchingOfSet_val p.cyclicShift S' hcard' hinv' i
    rw [hmono, hmono, PerfectMatching.cyclicShift_val_apply, Equiv.apply_symm_apply] at hv1
    rw [← subMatchingOfSet_val p S hcard hinv i] at hv1
    exact congrArg Fin.val (e.injective (Subtype.ext (r.symm.injective hv1)))
  rw [heq]

/-- Cyclic shift compatibility of induced sub-matchings: rotating a `p`-invariant dart set `S`
by one cyclic shift yields a sub-matching representing the same chord diagram. -/
theorem subMatchingOfSet_cyclicShift_mk {n k : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (S : Finset (Fin (2 * n))) (hcard : S.card = 2 * k) (hinv : ∀ x ∈ S, p.val x ∈ S) :
    let r := finRotate (2 * n)
    let S' := S.image r.symm
    have hcard' : S'.card = 2 * k := by
      rw [Finset.card_image_of_injective _ r.symm.injective, hcard]
    have hinv' : ∀ x ∈ S', p.cyclicShift.val x ∈ S' := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rw [PerfectMatching.cyclicShift_val_apply, Equiv.apply_symm_apply]
      exact Finset.mem_image_of_mem _ (hinv y hy)
    Combinatorics.ChordDiagram.mk (subMatchingOfSet p.cyclicShift S' hcard' hinv') =
      Combinatorics.ChordDiagram.mk (subMatchingOfSet p S hcard hinv) := by
  intro r S' hcard' hinv'
  rcases n with _ | m
  · have hle : S.card ≤ 0 := by simpa using S.card_le_univ
    have hk : k = 0 := by omega
    subst hk
    congr 1
    ext i
    exact Fin.elim0 i
  · by_cases hzero : (⟨0, by omega⟩ : Fin (2 * (m + 1))) ∈ S
    · exact subMatchingOfSet_cyclicShift_mk_zero_mem p S hcard hinv hzero
    · exact subMatchingOfSet_cyclicShift_mk_zero_notMem p S hcard hinv hzero

end SubMatchingHelpers

end PaperLib.KnotTheory.Vassiliev

end
