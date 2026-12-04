/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Topology.Circle.Bruschlinsky
public import PaperLib.Topology.Connected.Unicoherent

import Mathlib.Topology.UrysohnsLemma

/-!
# Eilenberg's Circle-Lifting Criterion and Unicoherence of Convex Sets

This module establishes Eilenberg's circle-lifting criterion for unicoherence on normal connected
topological spaces and deduces unicoherence for contractible spaces, locally path-connected simply
connected spaces, real topological vector and seminormed spaces, nonempty star-convex and convex
subsets, and closed and open metric balls:

1. **Eilenberg's circle-lifting and nullhomotopy criteria**: if `X` is a normal connected space in
   which every `f : C(X, Circle)` admits a continuous real phase lift (`f.HasPhaseLift`,
   equivalently `f.Nullhomotopic` or `Subsingleton (ContinuousMap.Homotopic.Quotient X Circle)`),
   then `X` is unicoherent (`TopologicalSpace.IsUnicoherentSpace X`).
2. **Contractible and simply connected normal spaces**: every normal contractible space and every
   normal locally path-connected simply connected space is unicoherent.
3. **Convex sets and metric balls**: every normal real topological vector space, every real
   seminormed space, every normal nonempty star-convex or convex subset of a real topological
   vector space, every closed ball of nonnegative radius, and every open ball of positive radius is
   unicoherent.
4. **Planar disk witness and hypothesis sharpness**: the closed unit disk in
   `EuclideanSpace ℝ (Fin 2)` is a nontrivial compact contractible unicoherent space, negative
   radii yield empty non-unicoherent closed balls, and `Circle` is a nontrivial compact normal
   connected locally path-connected space that is neither simply connected, nor contractible, nor
   unicoherent.

## Main results

- `PaperLib.TopologicalSpace.isUnicoherentSpace_of_forall_hasPhaseLift`,
  `PaperLib.TopologicalSpace.isUnicoherentSpace_of_forall_nullhomotopic_circle`,
  `PaperLib.TopologicalSpace.isUnicoherentSpace_of_subsingleton_quotient_circle`: Eilenberg's
  circle-lifting, nullhomotopy, and cohomotopy-vanishing criteria for unicoherence.
- `PaperLib.TopologicalSpace.isUnicoherentSpace_of_contractibleSpace`,
  `PaperLib.TopologicalSpace.isUnicoherentSpace_of_simplyConnectedSpace`: unicoherence of normal
  contractible spaces and normal locally path-connected simply connected spaces.
- `PaperLib.TopologicalSpace.isUnicoherentSpace_of_realTopologicalVectorSpace`,
  `PaperLib.TopologicalSpace.isUnicoherentSpace_of_normedSpace`,
  `PaperLib.StarConvex.isUnicoherentSpace`, `PaperLib.Convex.isUnicoherentSpace`,
  `PaperLib.Metric.isUnicoherentSpace_closedBall`, `PaperLib.Metric.isUnicoherentSpace_ball`:
  unicoherence of real topological vector spaces, real seminormed spaces, nonempty star-convex and
  convex subsets, and closed and open metric balls.
- `PaperLib.TopologicalSpace.locallyPathConnectedSpace_circle`,
  `PaperLib.TopologicalSpace.not_simplyConnectedSpace_circle`,
  `PaperLib.TopologicalSpace.not_contractibleSpace_circle`: local path-connectedness and failure
  of simple connectivity and contractibility for `Circle`.
- `PaperLib.TopologicalSpace.isUnicoherentSpace_closedUnitDisk_fin_two`,
  `PaperLib.TopologicalSpace.exists_nontrivial_contractible_isUnicoherentSpace`,
  `PaperLib.Metric.not_isUnicoherentSpace_closedBall_of_lt_zero`,
  `PaperLib.TopologicalSpace.circle_locallyPathConnected_not_isUnicoherentSpace`,
  `PaperLib.TopologicalSpace.exists_locallyPathConnected_not_isUnicoherentSpace`: planar
  closed-disk positive witnesses and radius / simple-connectivity sharpness counterexamples.

## References

- S. Eilenberg, *Transformations continues en circonférence et la topologie du plan*, Fund. Math.
  **26** (1936), 61–112, `doi:10.4064/fm-26-1-61-112`.
- G. T. Whyburn, *Analytic Topology*, Amer. Math. Soc. Colloq. Publ. **28**, American Mathematical
  Society, Providence, RI, 1942, ISBN `9780821810286`, `doi:10.1090/coll/028`.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, Cambridge, 2002,
  ISBN `0521795400`.

## Tags

unicoherent space, Eilenberg theorem, phase lift, simply connected, contractible, convex set
-/

public section

open Set TopologicalSpace
open _root_.Metric (ball closedBall mem_closedBall mem_closedBall_self nonempty_ball
  nonempty_closedBall)
open scoped ContinuousMap

namespace PaperLib

namespace TopologicalSpace

section EilenbergCriterion

private lemma nonempty_inter_of_isClosed_cover {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {A B : Set X} (hA_cl : IsClosed A) (hB_cl : IsClosed B) (hA_ne : A.Nonempty)
    (hB_ne : B.Nonempty) (hcov : A ∪ B = univ) : (A ∩ B).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hdisj : univ ∩ (A ∩ B) = ∅ := by rw [univ_inter, hemp]
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_univ A B hA_cl hB_cl
    (hcov.symm ▸ Subset.rfl) hdisj with hsubA | hsubB
  · obtain ⟨b, hb⟩ := hB_ne
    exact eq_empty_iff_forall_notMem.mp hemp b ⟨hsubA (mem_univ b), hb⟩
  · obtain ⟨a, ha⟩ := hA_ne
    exact eq_empty_iff_forall_notMem.mp hemp a ⟨ha, hsubB (mem_univ a)⟩

private lemma frontier_subset_inter_of_isClosed_cover {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA_cl : IsClosed A) (hB_cl : IsClosed B) (hcov : A ∪ B = univ) :
    frontier A ⊆ A ∩ B := by
  intro x ⟨hxcl, hxint⟩
  refine ⟨hA_cl.closure_eq ▸ hxcl, ?_⟩
  have hsub : Bᶜ ⊆ A := fun z hz ↦ (hcov.symm ▸ mem_univ z).resolve_right hz
  by_contra hxnotB
  exact hxint (interior_maximal hsub hB_cl.isOpen_compl hxnotB)

/-- **Eilenberg's Circle-Lifting Criterion**: if `X` is a normal connected topological space such
that every continuous map `f : C(X, Circle)` admits a continuous real phase lift, then `X` is
unicoherent. -/
theorem isUnicoherentSpace_of_forall_hasPhaseLift {X : Type*} [TopologicalSpace X]
    [NormalSpace X] [ConnectedSpace X] (h : ∀ f : C(X, Circle), f.HasPhaseLift) :
    IsUnicoherentSpace X := by
  refine isUnicoherentSpace_iff.mpr
    ⟨inferInstance, fun A B hA_cl hB_cl hA_conn hB_conn hcov ↦ ?_⟩
  refine ⟨nonempty_inter_of_isClosed_cover hA_cl hB_cl hA_conn.nonempty hB_conn.nonempty hcov, ?_⟩
  -- Step 1: Assume `A ∩ B` is disconnected and split it into nonempty closed parts `C₁, C₂`.
  by_contra hnot
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hnot
  push Not at hnot
  rcases hnot with ⟨D₁, D₂, hD₁_cl, hD₂_cl, hD_cov, hD_disj, hnotD₁, hnotD₂⟩
  obtain ⟨y₀, hy₀AB, hy₀notD₁⟩ := not_subset.mp hnotD₁
  obtain ⟨x₀, hx₀AB, hx₀notD₂⟩ := not_subset.mp hnotD₂
  have hy₀D₂ : y₀ ∈ D₂ := (hD_cov hy₀AB).resolve_left hy₀notD₁
  have hx₀D₁ : x₀ ∈ D₁ := (hD_cov hx₀AB).resolve_right hx₀notD₂
  let C₁ : Set X := (A ∩ B) ∩ D₁
  let C₂ : Set X := (A ∩ B) ∩ D₂
  have hAB_cl : IsClosed (A ∩ B) := hA_cl.inter hB_cl
  have hC_disj : Disjoint C₁ C₂ :=
    disjoint_iff_inter_eq_empty.mpr <| Subset.antisymm
      (fun z ⟨⟨hzAB, hzD₁⟩, ⟨_, hzD₂⟩⟩ ↦
        (eq_empty_iff_forall_notMem.mp hD_disj z ⟨hzAB, hzD₁, hzD₂⟩).elim)
      (empty_subset _)
  -- Step 2: Separate `C₁, C₂` by Urysohn's lemma and glue `exp(±πu)` across `A ∪ B = univ`.
  obtain ⟨u, hu₀, hu₁, -⟩ :=
    exists_continuous_zero_one_of_isClosed (hAB_cl.inter hD₁_cl) (hAB_cl.inter hD₂_cl) hC_disj
  let f₁ : X → Circle := fun x ↦ Circle.exp (Real.pi * u x)
  let f₂ : X → Circle := fun x ↦ Circle.exp (-(Real.pi * u x))
  have hf₁_cont : Continuous f₁ :=
    Circle.exp.continuous.comp (continuous_const.mul u.continuous)
  have hf₂_cont : Continuous f₂ :=
    Circle.exp.continuous.comp (continuous_const.mul u.continuous).neg
  have heq_AB : ∀ x ∈ A ∩ B, f₁ x = f₂ x := by
    intro x hxAB
    rcases hD_cov hxAB with hxD₁ | hxD₂
    · have hux : u x = 0 := hu₀ ⟨hxAB, hxD₁⟩
      simp [f₁, f₂, hux]
    · have hux : u x = 1 := hu₁ ⟨hxAB, hxD₂⟩
      simp only [f₁, f₂, hux, mul_one]
      rw [show -Real.pi = Real.pi - 2 * Real.pi by ring, Circle.exp_sub_two_pi]
  classical
  have hfr : ∀ x ∈ frontier A, f₁ x = f₂ x := fun x hx ↦
    heq_AB x (frontier_subset_inter_of_isClosed_cover hA_cl hB_cl hcov hx)
  let f : C(X, Circle) := ⟨A.piecewise f₁ f₂, hf₁_cont.piecewise hfr hf₂_cont⟩
  have hfA : ∀ x ∈ A, f x = f₁ x := fun x hxA ↦ piecewise_eq_of_mem A f₁ f₂ hxA
  have hfB : ∀ x ∈ B, f x = f₂ x := fun x hxB ↦ by
    by_cases hxA : x ∈ A
    · exact (piecewise_eq_of_mem A f₁ f₂ hxA).trans (heq_AB x ⟨hxA, hxB⟩)
    · exact piecewise_eq_of_notMem A f₁ f₂ hxA
  -- Step 3: Lift `f` globally to `θ : C(X, ℝ)` and compare lifts on connected `A` and `B`.
  let θ : C(X, ℝ) := (h f).phaseLift
  have hθ : ∀ x, Circle.exp (θ x) = f x := (h f).exp_phaseLift
  have : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp hA_conn.isPreconnected
  have : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp hB_conn.isPreconnected
  let ιA : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιB : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let φA : C(A, ℝ) :=
    ⟨fun x ↦ Real.pi * u x.1, continuous_const.mul (u.continuous.comp continuous_subtype_val)⟩
  let φB : C(B, ℝ) :=
    ⟨fun x ↦ -(Real.pi * u x.1),
      (continuous_const.mul (u.continuous.comp continuous_subtype_val)).neg⟩
  have hθA : Circle.exp.comp (θ.comp ιA) = f.comp ιA := ContinuousMap.ext fun x ↦ hθ x.1
  have hφA : Circle.exp.comp φA = f.comp ιA := ContinuousMap.ext fun x ↦ (hfA x.1 x.2).symm
  have hθB : Circle.exp.comp (θ.comp ιB) = f.comp ιB := ContinuousMap.ext fun x ↦ hθ x.1
  have hφB : Circle.exp.comp φB = f.comp ιB := ContinuousMap.ext fun x ↦ (hfB x.1 x.2).symm
  obtain ⟨m₁, hm₁⟩ := ContinuousMap.exists_int_forall_eq_add_of_exp_comp_eq hθA hφA
  obtain ⟨m₂, hm₂⟩ := ContinuousMap.exists_int_forall_eq_add_of_exp_comp_eq hθB hφB
  -- Step 4: Evaluate at `x₀ ∈ C₁` and `y₀ ∈ C₂` to obtain `π = -π`.
  have hux₀ : u x₀ = 0 := hu₀ ⟨hx₀AB, hx₀D₁⟩
  have huy₀ : u y₀ = 1 := hu₁ ⟨hy₀AB, hy₀D₂⟩
  have hx₀A := hm₁ ⟨x₀, hx₀AB.1⟩
  have hy₀A := hm₁ ⟨y₀, hy₀AB.1⟩
  have hx₀B := hm₂ ⟨x₀, hx₀AB.2⟩
  have hy₀B := hm₂ ⟨y₀, hy₀AB.2⟩
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ιA, ιB, φA, φB, hux₀, huy₀,
    mul_zero, mul_one, zero_add, neg_zero] at hx₀A hy₀A hx₀B hy₀B
  linarith [Real.pi_pos]

/-- If `X` is a normal connected space in which every continuous map `f : C(X, Circle)` is
nullhomotopic, then `X` is unicoherent. -/
theorem isUnicoherentSpace_of_forall_nullhomotopic_circle {X : Type*} [TopologicalSpace X]
    [NormalSpace X] [ConnectedSpace X] (h : ∀ f : C(X, Circle), f.Nullhomotopic) :
    IsUnicoherentSpace X :=
  isUnicoherentSpace_of_forall_hasPhaseLift fun f ↦
    ContinuousMap.hasPhaseLift_iff_nullhomotopic.mpr (h f)

/-- If `X` is a normal connected space whose free homotopy group
`ContinuousMap.Homotopic.Quotient X Circle` is a subsingleton, then `X` is unicoherent. -/
theorem isUnicoherentSpace_of_subsingleton_quotient_circle {X : Type*} [TopologicalSpace X]
    [NormalSpace X] [ConnectedSpace X]
    [Subsingleton (ContinuousMap.Homotopic.Quotient X Circle)] : IsUnicoherentSpace X :=
  isUnicoherentSpace_of_forall_hasPhaseLift fun f ↦
    ContinuousMap.Homotopic.Quotient.mk_eq_one_iff_hasPhaseLift.mp
      (Subsingleton.elim (ContinuousMap.Homotopic.Quotient.mk f) 1)

/-- Every normal contractible topological space is unicoherent. -/
theorem isUnicoherentSpace_of_contractibleSpace {X : Type*} [TopologicalSpace X]
    [NormalSpace X] [ContractibleSpace X] : IsUnicoherentSpace X :=
  isUnicoherentSpace_of_subsingleton_quotient_circle

/-- Every normal, locally path-connected, simply connected topological space is unicoherent. -/
theorem isUnicoherentSpace_of_simplyConnectedSpace {X : Type*} [TopologicalSpace X]
    [NormalSpace X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X] :
    IsUnicoherentSpace X :=
  isUnicoherentSpace_of_forall_hasPhaseLift ContinuousMap.hasPhaseLift_of_simplyConnectedSpace

/-- Every normal real topological vector space is unicoherent. -/
theorem isUnicoherentSpace_of_realTopologicalVectorSpace {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] [NormalSpace E] :
    IsUnicoherentSpace E :=
  isUnicoherentSpace_of_contractibleSpace

/-- Every real seminormed space is unicoherent. -/
theorem isUnicoherentSpace_of_normedSpace {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] : IsUnicoherentSpace E :=
  isUnicoherentSpace_of_contractibleSpace

end EilenbergCriterion

end TopologicalSpace

namespace StarConvex

/-- Every normal nonempty star-convex subset of a real topological vector space is unicoherent in
the subspace topology. -/
protected theorem isUnicoherentSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {x : E} {s : Set E}
    [NormalSpace s] (hs : _root_.StarConvex ℝ x s) (hne : s.Nonempty) :
    IsUnicoherentSpace s := by
  have : ContractibleSpace s := hs.contractibleSpace hne
  exact TopologicalSpace.isUnicoherentSpace_of_contractibleSpace

end StarConvex

namespace Convex

/-- Every normal nonempty convex subset of a real topological vector space is unicoherent in the
subspace topology. -/
protected theorem isUnicoherentSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {s : Set E} [NormalSpace s]
    (hs : _root_.Convex ℝ s) (hne : s.Nonempty) :
    IsUnicoherentSpace s := by
  have : ContractibleSpace s := hs.contractibleSpace hne
  exact TopologicalSpace.isUnicoherentSpace_of_contractibleSpace

end Convex

namespace Metric

/-- In a real seminormed space, every closed ball `Metric.closedBall x r` of nonnegative radius
`0 ≤ r` is unicoherent. -/
theorem isUnicoherentSpace_closedBall {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {r : ℝ} (hr : 0 ≤ r) :
    IsUnicoherentSpace (closedBall x r) :=
  Convex.isUnicoherentSpace (convex_closedBall x r) (nonempty_closedBall.mpr hr)

/-- In a real seminormed space, every open ball `Metric.ball x r` of positive radius `0 < r` is
unicoherent. -/
theorem isUnicoherentSpace_ball {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {r : ℝ} (hr : 0 < r) :
    IsUnicoherentSpace (ball x r) :=
  Convex.isUnicoherentSpace (convex_ball x r) (nonempty_ball.mpr hr)

/-- Sharpness of the radius bound `0 ≤ r` in `PaperLib.Metric.isUnicoherentSpace_closedBall`: for
`r < 0`, `Metric.closedBall x r` is empty and therefore not unicoherent. -/
theorem not_isUnicoherentSpace_closedBall_of_lt_zero {E : Type*} [PseudoMetricSpace E]
    (x : E) {r : ℝ} (hr : r < 0) :
    ¬ IsUnicoherentSpace (closedBall x r) := fun h ↦ by
  obtain ⟨⟨y, hy⟩⟩ := h.connectedSpace.toNonempty
  exact hr.not_ge (dist_nonneg.trans (mem_closedBall.mp hy))

end Metric

namespace TopologicalSpace

section Witnesses

/-- The closed unit disk `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` in the Euclidean
plane is nontrivial, compact, normal, contractible, and unicoherent. -/
theorem isUnicoherentSpace_closedUnitDisk_fin_two :
    Nontrivial (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      NormalSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      IsUnicoherentSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_mem : e₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp [e₀]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    mem_closedBall_self zero_le_one
  have hne : (⟨0, h0_mem⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ ⟨e₀, he₀_mem⟩ := by
    intro h
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = e₀ 0 := congrArg (fun v ↦ v.1 0) h
    simp [e₀] at h0
  exact ⟨⟨⟨⟨0, h0_mem⟩, ⟨e₀, he₀_mem⟩, hne⟩⟩,
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1),
    inferInstance,
    (convex_closedBall 0 1).contractibleSpace (nonempty_closedBall.mpr zero_le_one),
    Metric.isUnicoherentSpace_closedBall 0 zero_le_one⟩

/-- Existential positive witness: there exists a nontrivial normal compact contractible
unicoherent space (realized by the closed unit disk in `EuclideanSpace ℝ (Fin 2)`). -/
theorem exists_nontrivial_contractible_isUnicoherentSpace :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (_ : NormalSpace X)
      (_ : CompactSpace X) (_ : ContractibleSpace X), IsUnicoherentSpace X := by
  obtain ⟨hnt, hcomp, hnorm, hcontr, huni⟩ := isUnicoherentSpace_closedUnitDisk_fin_two
  exact ⟨closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    inferInstance, hnt, hnorm, hcomp, hcontr, huni⟩

/-- The complex unit circle `Circle` is locally path-connected. -/
theorem locallyPathConnectedSpace_circle : LocallyPathConnectedSpace Circle :=
  (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).locallyPathConnectedSpace

/-- The complex unit circle `Circle` is not simply connected. -/
theorem not_simplyConnectedSpace_circle : ¬ SimplyConnectedSpace Circle := fun _ ↦ by
  have : LocallyPathConnectedSpace Circle := locallyPathConnectedSpace_circle
  exact ContinuousMap.not_hasPhaseLift_id_circle
    (ContinuousMap.hasPhaseLift_of_simplyConnectedSpace (.id Circle))

/-- The complex unit circle `Circle` is not contractible. -/
theorem not_contractibleSpace_circle : ¬ ContractibleSpace Circle := fun _ ↦
  not_simplyConnectedSpace_circle inferInstance

/-- Hypothesis-sharpness witness on `Circle`: the complex unit circle is nontrivial, compact,
normal, connected, and locally path-connected, yet is neither simply connected, nor contractible,
nor unicoherent, showing that neither `SimplyConnectedSpace` nor `ContractibleSpace` can be
dropped. -/
theorem circle_locallyPathConnected_not_isUnicoherentSpace :
    Nontrivial Circle ∧
      CompactSpace Circle ∧
      NormalSpace Circle ∧
      ConnectedSpace Circle ∧
      LocallyPathConnectedSpace Circle ∧
      ¬ SimplyConnectedSpace Circle ∧
      ¬ ContractibleSpace Circle ∧
      ¬ IsUnicoherentSpace Circle :=
  ⟨⟨⟨1, -1, (Circle.neg_ne_self 1).symm⟩⟩, inferInstance, inferInstance, inferInstance,
    locallyPathConnectedSpace_circle, not_simplyConnectedSpace_circle,
    not_contractibleSpace_circle, not_isUnicoherentSpace_circle⟩

/-- Existential hypothesis-sharpness witness: there exists a nontrivial normal connected locally
path-connected space (`Circle`) that is not unicoherent. -/
theorem exists_locallyPathConnected_not_isUnicoherentSpace :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (_ : NormalSpace X)
      (_ : ConnectedSpace X) (_ : LocallyPathConnectedSpace X), ¬ IsUnicoherentSpace X :=
  ⟨Circle, inferInstance, ⟨⟨1, -1, (Circle.neg_ne_self 1).symm⟩⟩, inferInstance, inferInstance,
    locallyPathConnectedSpace_circle, not_isUnicoherentSpace_circle⟩

end Witnesses

end TopologicalSpace

end PaperLib
