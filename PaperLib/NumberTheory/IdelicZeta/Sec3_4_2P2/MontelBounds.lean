/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Montel Locally Convex Spaces and Uniform Bounded-Subset Maximization

This module defines Montel locally convex spaces (`IsMontelSpace`), establishes permanence
properties (finite-dimensional Hausdorff TVSs, complete polynormable Schwartz and nuclear spaces,
continuous linear equivalences, products, finite pi-products, and regular inductive limits),
provides canonical instances (`𝓢(EuclideanSpace ℝ (Fin d), ℂ)`, `EuclideanSpace 𝕜 (Fin d)`) and
an infinite-dimensional Banach separation witness (`lp (fun _ : ℕ ↦ ℂ) 2`), and develops
uniform maximization of continuous real-valued functionals, continuous seminorms, and
Mellin-transform remainder integrals over von Neumann bounded subsets.

## Main declarations

- `NumberField.IdelicZeta.IsMontelSpace`, `NumberField.IdelicZeta.isMontelSpace_iff`
- `NumberField.IdelicZeta.IsMontelSpace.isCompact_closure_of_isVonNBounded`,
  `NumberField.IdelicZeta.IsMontelSpace.totallyBounded_of_isVonNBounded`
- `NumberField.IdelicZeta.IsMontelSpace.of_isSchwartzSpace`,
  `NumberField.IdelicZeta.IsMontelSpace.of_isNuclearSpace`,
  `NumberField.IdelicZeta.IsMontelSpace.of_finiteDimensional`,
  `NumberField.IdelicZeta.IsMontelSpace.of_continuousLinearEquiv`,
  `NumberField.IdelicZeta.ContinuousLinearEquiv.isMontelSpace_iff`,
  `NumberField.IdelicZeta.IsMontelSpace.prod`,
  `NumberField.IdelicZeta.IsMontelSpace.pi`,
  `NumberField.IdelicZeta.IsMontelSpace.of_regular_inductive_limit`
- `NumberField.IdelicZeta.isMontelSpace_schwartzMap`,
  `NumberField.IdelicZeta.isMontelSpace_schwartzMap_complex`,
  `NumberField.IdelicZeta.isMontelSpace_euclideanSpace`,
  `NumberField.IdelicZeta.isMontelSpace_euclideanSpace_real`,
  `NumberField.IdelicZeta.not_isMontelSpace_lp_two`
- `NumberField.IdelicZeta.IsMontelSpace.exists_isMaxOn_closure_of_isVonNBounded`,
  `NumberField.IdelicZeta.IsMontelSpace.bddAbove_image_of_isVonNBounded`,
  `NumberField.IdelicZeta.IsMontelSpace.exists_uniform_bound_of_continuous`,
  `NumberField.IdelicZeta.IsMontelSpace.exists_uniform_bound_of_continuous_nonneg`,
  `NumberField.IdelicZeta.IsMontelSpace.exists_uniform_bound_of_continuous_seminorm`,
  `NumberField.IdelicZeta.IsMontelSpace.exists_uniform_family_bound`,
  `NumberField.IdelicZeta.IsMontelSpace.exists_uniform_mellin_remainder_bound`,
  `NumberField.IdelicZeta.schwartzMap_fin_one_isCompact_closure_and_exists_isMaxOn_seminorm`

## Source correspondence

- Montel compactness and uniform maximization of continuous functionals and seminorms over
  bounded subsets of Schwartz and regular inductive-limit spaces (`S(𝔸_{F,S})` and `S(𝔸_F)`),
  used in the Mellin-inversion remainder estimates and $S$-local theta/zeta bounds.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped SchwartzMap

namespace NumberField.IdelicZeta

/-! ### 1. Montel spaces (`IsMontelSpace`) and permanence properties -/

/-- A topological vector space `E` over `[RCLike 𝕜]` satisfies the Heine–Borel / Montel
compactness property (`IsMontelSpace 𝕜 E`) when every closed von Neumann bounded subset of `E`
is compact. -/
@[mk_iff]
class IsMontelSpace (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Prop where
  /-- Every closed von Neumann bounded subset of `E` is compact. -/
  isCompact_of_isClosed_isVonNBounded :
    ∀ {K : Set E}, IsClosed K → Bornology.IsVonNBounded 𝕜 K → IsCompact K

section MontelBasicAPI

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- In a regular `T1Space` Montel space with continuous scalar multiplication (in particular, any
Hausdorff locally convex or polynormable Montel space), every von Neumann bounded subset has
compact closure. -/
theorem IsMontelSpace.isCompact_closure_of_isVonNBounded [TopologicalSpace E]
    [T1Space E] [RegularSpace E] [ContinuousConstSMul 𝕜 E] [IsMontelSpace 𝕜 E]
    {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B) : IsCompact (closure B) :=
  IsMontelSpace.isCompact_of_isClosed_isVonNBounded isClosed_closure hB.closure

/-- In a `T1Space` uniform Montel space with continuous scalar multiplication, every von Neumann
bounded subset is totally bounded (precompact). -/
theorem IsMontelSpace.totallyBounded_of_isVonNBounded [UniformSpace E]
    [T1Space E] [ContinuousConstSMul 𝕜 E] [IsMontelSpace 𝕜 E]
    {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B) : TotallyBounded B :=
  (IsMontelSpace.isCompact_closure_of_isVonNBounded (𝕜 := 𝕜) hB).totallyBounded.subset
    subset_closure

/-- Every complete polynormable uniform Schwartz space over `[RCLike 𝕜]` is a Montel space. -/
theorem IsMontelSpace.of_isSchwartzSpace [UniformSpace E] [IsUniformAddGroup E]
    [PolynormableSpace 𝕜 E] [CompleteSpace E] [IsSchwartzSpace 𝕜 E] :
    IsMontelSpace 𝕜 E where
  isCompact_of_isClosed_isVonNBounded hclosed hbdd :=
    IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded hclosed hbdd

/-- Every complete polynormable uniform nuclear space over `[RCLike 𝕜]` is a Montel space. -/
theorem IsMontelSpace.of_isNuclearSpace [UniformSpace E] [IsUniformAddGroup E]
    [PolynormableSpace 𝕜 E] [CompleteSpace E] [IsNuclearSpace 𝕜 E] :
    IsMontelSpace 𝕜 E :=
  let _ : IsSchwartzSpace 𝕜 E := IsNuclearSpace.toIsSchwartzSpace
  IsMontelSpace.of_isSchwartzSpace

end MontelBasicAPI

section MontelEquiv

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- The Montel property transfers backward along a continuous linear equivalence `E ≃L[𝕜] F`. -/
theorem IsMontelSpace.of_continuousLinearEquiv [IsMontelSpace 𝕜 F] (e : E ≃L[𝕜] F) :
    IsMontelSpace 𝕜 E where
  isCompact_of_isClosed_isVonNBounded {K} hK_closed hK_bdd := by
    have hImg_closed : IsClosed (e '' K) := e.toHomeomorph.isClosed_image.2 hK_closed
    have hImg_bdd : Bornology.IsVonNBounded 𝕜 (e '' K) :=
      hK_bdd.image e.toContinuousLinearMap
    have hImg_compact : IsCompact (e '' K) :=
      IsMontelSpace.isCompact_of_isClosed_isVonNBounded hImg_closed hImg_bdd
    have hpre : e.symm '' (e '' K) = K := by
      ext x
      simp
    rw [← hpre]
    exact hImg_compact.image e.symm.continuous

/-- A continuous linear equivalence preserves `IsMontelSpace`. -/
theorem ContinuousLinearEquiv.isMontelSpace_iff (e : E ≃L[𝕜] F) :
    IsMontelSpace 𝕜 E ↔ IsMontelSpace 𝕜 F :=
  ⟨fun _ ↦ IsMontelSpace.of_continuousLinearEquiv e.symm,
    fun _ ↦ IsMontelSpace.of_continuousLinearEquiv e⟩

/-- The product of two regular `T1Space` Montel spaces with continuous scalar multiplication is
Montel. -/
theorem IsMontelSpace.prod [T1Space E] [RegularSpace E] [ContinuousConstSMul 𝕜 E]
    [IsMontelSpace 𝕜 E] [T1Space F] [RegularSpace F] [ContinuousConstSMul 𝕜 F]
    [IsMontelSpace 𝕜 F] : IsMontelSpace 𝕜 (E × F) where
  isCompact_of_isClosed_isVonNBounded {K} hK_closed hK_bdd := by
    have h1_bdd : Bornology.IsVonNBounded 𝕜 (Prod.fst '' K) :=
      hK_bdd.image (ContinuousLinearMap.fst 𝕜 E F)
    have h2_bdd : Bornology.IsVonNBounded 𝕜 (Prod.snd '' K) :=
      hK_bdd.image (ContinuousLinearMap.snd 𝕜 E F)
    have h1_comp : IsCompact (closure (Prod.fst '' K)) :=
      IsMontelSpace.isCompact_closure_of_isVonNBounded (𝕜 := 𝕜) h1_bdd
    have h2_comp : IsCompact (closure (Prod.snd '' K)) :=
      IsMontelSpace.isCompact_closure_of_isVonNBounded (𝕜 := 𝕜) h2_bdd
    refine (h1_comp.prod h2_comp).of_isClosed_subset hK_closed ?_
    intro x hx
    exact ⟨subset_closure ⟨x, hx, rfl⟩, subset_closure ⟨x, hx, rfl⟩⟩

end MontelEquiv

section MontelFiniteDimAndLimits

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Every finite-dimensional Hausdorff topological vector space over `[RCLike 𝕜]` is Montel. -/
theorem IsMontelSpace.of_finiteDimensional {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [T2Space E] [FiniteDimensional 𝕜 E] : IsMontelSpace 𝕜 E := by
  let b := Module.finBasis 𝕜 E
  let e : E ≃L[𝕜] (Fin (Module.finrank 𝕜 E) → 𝕜) := b.equivFun.toContinuousLinearEquiv
  have hpi : IsMontelSpace 𝕜 (Fin (Module.finrank 𝕜 E) → 𝕜) := by
    refine ⟨fun {K} hK_closed hK_bdd ↦ ?_⟩
    exact Metric.isCompact_of_isClosed_isBounded hK_closed
      ((NormedSpace.isVonNBounded_iff 𝕜).1 hK_bdd)
  exact IsMontelSpace.of_continuousLinearEquiv e

/-- Any product (in particular, any finite product) of regular `T1Space` Montel spaces with
continuous scalar multiplication is Montel. -/
theorem IsMontelSpace.pi {ι : Type*} {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Module 𝕜 (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, T1Space (G i)] [∀ i, RegularSpace (G i)] [∀ i, ContinuousConstSMul 𝕜 (G i)]
    [∀ i, IsMontelSpace 𝕜 (G i)] : IsMontelSpace 𝕜 (∀ i, G i) where
  isCompact_of_isClosed_isVonNBounded {K} hK_closed hK_bdd := by
    have hcoord : ∀ i, Bornology.IsVonNBounded 𝕜 (Function.eval i '' K) :=
      Bornology.isVonNBounded_pi_iff.1 hK_bdd
    have hcomp : ∀ i, IsCompact (closure (Function.eval i '' K)) := fun i ↦
      IsMontelSpace.isCompact_closure_of_isVonNBounded (𝕜 := 𝕜) (hcoord i)
    refine (isCompact_univ_pi hcomp).of_isClosed_subset hK_closed ?_
    intro x hx i _
    exact subset_closure ⟨x, hx, rfl⟩

/-- **Regular inductive limit of Montel spaces**: let `L` be a topological vector space covered
by continuous linear maps `ι j : G j →L[𝕜] L` from regular `T1Space` Montel spaces `G j` with
continuous scalar multiplication. If every von Neumann bounded subset `B ⊆ L` is contained in
`ι j '' K_j` for some index `j` and von Neumann bounded subset `K_j ⊆ G j` (regularity, e.g.
for strict or compact LF-spaces), then `L` is Montel. -/
theorem IsMontelSpace.of_regular_inductive_limit {ι_idx : Type*} {G : ι_idx → Type*}
    [∀ j, AddCommGroup (G j)] [∀ j, Module 𝕜 (G j)] [∀ j, TopologicalSpace (G j)]
    [∀ j, T1Space (G j)] [∀ j, RegularSpace (G j)] [∀ j, ContinuousConstSMul 𝕜 (G j)]
    [∀ j, IsMontelSpace 𝕜 (G j)]
    {L : Type*} [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
    (ι : ∀ j, G j →L[𝕜] L)
    (hreg : ∀ B : Set L, Bornology.IsVonNBounded 𝕜 B →
      ∃ j : ι_idx, ∃ K : Set (G j), Bornology.IsVonNBounded 𝕜 K ∧ B ⊆ ι j '' K) :
    IsMontelSpace 𝕜 L where
  isCompact_of_isClosed_isVonNBounded {K} hK_closed hK_bdd := by
    obtain ⟨j, Kj, hKj_bdd, hK_sub⟩ := hreg K hK_bdd
    have hKj_comp : IsCompact (closure Kj) :=
      IsMontelSpace.isCompact_closure_of_isVonNBounded (𝕜 := 𝕜) hKj_bdd
    have himg_comp : IsCompact (ι j '' closure Kj) := hKj_comp.image (ι j).continuous
    exact himg_comp.of_isClosed_subset hK_closed
      (hK_sub.trans (Set.image_mono subset_closure))

end MontelFiniteDimAndLimits

/-! ### 2. Canonical Montel instances and separation witnesses -/

section CanonicalInstances

/-- The complex Schwartz space `𝓢(EuclideanSpace ℝ (Fin d), ℂ)` is a Montel space over `ℂ`. -/
theorem isMontelSpace_schwartzMap_complex (d : ℕ) :
    IsMontelSpace ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  let _ : PolynormableSpace ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ).toPolynormableSpace
  let _ : IsSchwartzSpace ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.isSchwartzSpace d
  IsMontelSpace.of_isSchwartzSpace

/-- The Schwartz space `𝓢(EuclideanSpace ℝ (Fin d), ℂ)` is a Montel space over `ℝ`
(matching the real locally convex structure on `𝓢(E, F)`). -/
theorem isMontelSpace_schwartzMap (d : ℕ) :
    IsMontelSpace ℝ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) where
  isCompact_of_isClosed_isVonNBounded {K} hK_closed hK_bdd := by
    have _ : IsMontelSpace ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
      isMontelSpace_schwartzMap_complex d
    have hK_bddC : Bornology.IsVonNBounded ℂ K := hK_bdd.extend_scalars ℂ
    exact IsMontelSpace.isCompact_of_isClosed_isVonNBounded (𝕜 := ℂ) hK_closed hK_bddC

/-- Complex Euclidean space `EuclideanSpace ℂ (Fin d)` is Montel over `ℂ`. -/
theorem isMontelSpace_euclideanSpace (d : ℕ) :
    IsMontelSpace ℂ (EuclideanSpace ℂ (Fin d)) :=
  IsMontelSpace.of_finiteDimensional

/-- Real Euclidean space `EuclideanSpace ℝ (Fin d)` is Montel over `ℝ`. -/
theorem isMontelSpace_euclideanSpace_real (d : ℕ) :
    IsMontelSpace ℝ (EuclideanSpace ℝ (Fin d)) :=
  IsMontelSpace.of_finiteDimensional

/-- Separation witness: the infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2` is not a
Montel space, because its closed unit ball is closed and von Neumann bounded yet non-compact. -/
theorem not_isMontelSpace_lp_two : ¬ IsMontelSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hM
  have hcomp : IsCompact (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1) :=
    hM.isCompact_of_isClosed_isVonNBounded Metric.isClosed_closedBall
      (NormedSpace.isVonNBounded_closedBall ℂ (lp (fun _ : ℕ ↦ ℂ) 2) 1)
  have hfin : FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    FiniteDimensional.of_isCompact_closedBall ℂ zero_lt_one hcomp
  have hli : LinearIndependent ℂ
      (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) :=
    lp.linearIndependent_single_one
  have : Finite ℕ := hli.finite
  exact _root_.not_finite ℕ

end CanonicalInstances

/-! ### 3. Uniform maximization of continuous functionals and seminorms on bounded subsets -/

section MontelMaximization

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [T1Space E] [RegularSpace E] [ContinuousConstSMul 𝕜 E] [IsMontelSpace 𝕜 E]

/-- **Attainment of maximum on closures of bounded sets**: in a regular `T1Space` Montel space
with continuous scalar multiplication, every continuous real-valued functional `C : E → ℝ`
attains its maximum on the closure of any nonempty von Neumann bounded subset `B ⊆ E`. -/
theorem IsMontelSpace.exists_isMaxOn_closure_of_isVonNBounded
    {C : E → ℝ} (hC : Continuous C) {B : Set E} (hB_ne : B.Nonempty)
    (hB : Bornology.IsVonNBounded 𝕜 B) :
    ∃ f₀ ∈ closure B, IsMaxOn C (closure B) f₀ :=
  (IsMontelSpace.isCompact_closure_of_isVonNBounded (𝕜 := 𝕜) hB).exists_isMaxOn
    (hB_ne.mono subset_closure) hC.continuousOn

/-- Every continuous real-valued functional `C : E → ℝ` is bounded above on every von Neumann
bounded subset `B ⊆ E` of a Montel space. -/
theorem IsMontelSpace.bddAbove_image_of_isVonNBounded
    {C : E → ℝ} (hC : Continuous C) {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B) :
    BddAbove (C '' B) := by
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · simp
  · obtain ⟨f₀, -, hmax⟩ :=
      IsMontelSpace.exists_isMaxOn_closure_of_isVonNBounded (𝕜 := 𝕜) hC hB_ne hB
    refine ⟨C f₀, ?_⟩
    rintro _ ⟨f, hfB, rfl⟩
    exact hmax (subset_closure hfB)

/-- Every continuous real-valued functional `C : E → ℝ` admits a finite uniform upper bound
over any von Neumann bounded subset `B ⊆ E` of a Montel space. -/
theorem IsMontelSpace.exists_uniform_bound_of_continuous
    {C : E → ℝ} (hC : Continuous C) {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B) :
    ∃ M : ℝ, ∀ f ∈ B, C f ≤ M := by
  obtain ⟨M, hM⟩ := IsMontelSpace.bddAbove_image_of_isVonNBounded (𝕜 := 𝕜) hC hB
  exact ⟨M, fun f hfB ↦ hM ⟨f, hfB, rfl⟩⟩

/-- Every continuous nonnegative functional `C : E → ℝ` admits a finite nonnegative uniform upper
bound over any von Neumann bounded subset `B ⊆ E` of a Montel space. -/
theorem IsMontelSpace.exists_uniform_bound_of_continuous_nonneg
    {C : E → ℝ} (hC : Continuous C) (hC_nonneg : ∀ f, 0 ≤ C f)
    {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f ∈ B, C f ≤ M := by
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · exact ⟨0, le_rfl, fun _ h ↦ False.elim h⟩
  · obtain ⟨f₀, -, hmax⟩ :=
      IsMontelSpace.exists_isMaxOn_closure_of_isVonNBounded (𝕜 := 𝕜) hC hB_ne hB
    exact ⟨C f₀, hC_nonneg f₀, fun f hfB ↦ hmax (subset_closure hfB)⟩

/-- Every continuous seminorm `p : Seminorm 𝕜 E` admits a finite nonnegative uniform upper bound
over any von Neumann bounded subset `B ⊆ E` of a Montel space. -/
theorem IsMontelSpace.exists_uniform_bound_of_continuous_seminorm
    {p : Seminorm 𝕜 E} (hp : Continuous p) {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f ∈ B, p f ≤ M :=
  IsMontelSpace.exists_uniform_bound_of_continuous_nonneg (𝕜 := 𝕜) hp
    (fun f ↦ apply_nonneg p f) hB

/-- **Uniform family bound via Montel maximization**: if `‖G f x‖ ≤ C f * ψ x` for a continuous
functional `C : E → ℝ` and a nonnegative envelope `ψ : α → ℝ`, then on every von Neumann bounded
subset `B ⊆ E` of a Montel space there is a uniform constant `C_B ≥ 0` such that
`‖G f x‖ ≤ C_B * ψ x` for all `f ∈ B` and all `x : α`. -/
theorem IsMontelSpace.exists_uniform_family_bound {α : Type*}
    {G : E → α → ℂ} {C : E → ℝ} {ψ : α → ℝ}
    (hC : Continuous C) (hψ : ∀ x, 0 ≤ ψ x) (hbound : ∀ f x, ‖G f x‖ ≤ C f * ψ x)
    {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B) :
    ∃ C_B : ℝ, 0 ≤ C_B ∧ ∀ f ∈ B, ∀ x : α, ‖G f x‖ ≤ C_B * ψ x := by
  have hmax_cont : Continuous (fun f ↦ max (C f) 0) := hC.max continuous_const
  obtain ⟨C_B, hCB0, hCB⟩ :=
    IsMontelSpace.exists_uniform_bound_of_continuous_nonneg (𝕜 := 𝕜) hmax_cont
      (fun _ ↦ le_max_right _ _) hB
  refine ⟨C_B, hCB0, fun f hfB x ↦ ?_⟩
  have hCf : C f ≤ C_B := (le_max_left (C f) 0).trans (hCB f hfB)
  exact (hbound f x).trans (mul_le_mul_of_nonneg_right hCf (hψ x))

/-- **Uniform Mellin-inversion remainder bound via Montel maximization**: if the Mellin-line `L¹`
norm functional `f ↦ ∫ x : ℝ, ‖M f (-N + i x)‖` is continuous on a Montel space `E` and controls
a remainder `rem f t` by `t ^ N / (2 π) * ∫ x, ‖M f (-N + i x)‖` for all `t > 0`, then on every
von Neumann bounded subset `B ⊆ E` there exists a uniform constant `C_B ≥ 0` such that
`‖rem f t‖ ≤ C_B * t ^ N` for all `f ∈ B` and all `t > 0`. -/
theorem IsMontelSpace.exists_uniform_mellin_remainder_bound
    (N : ℕ) {rem : E → ℝ → ℂ} {M : E → ℂ → ℂ}
    (hcont : Continuous
      fun f : E ↦ ∫ x : ℝ, ‖M f ((-(N : ℝ) : ℂ) + (x : ℂ) * Complex.I)‖)
    (hbound : ∀ f : E, ∀ t : ℝ, 0 < t →
      ‖rem f t‖ ≤
        t ^ N / (2 * Real.pi) *
          ∫ x : ℝ, ‖M f ((-(N : ℝ) : ℂ) + (x : ℂ) * Complex.I)‖)
    {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B) :
    ∃ C_B : ℝ, 0 ≤ C_B ∧ ∀ f ∈ B, ∀ t : ℝ, 0 < t → ‖rem f t‖ ≤ C_B * t ^ N := by
  let C : E → ℝ := fun f ↦
    (2 * Real.pi)⁻¹ * ∫ x : ℝ, ‖M f ((-(N : ℝ) : ℂ) + (x : ℂ) * Complex.I)‖
  have hC_cont : Continuous C := continuous_const.mul hcont
  have hC_nonneg : ∀ f : E, 0 ≤ C f := fun f ↦
    mul_nonneg (inv_nonneg.2 (by positivity))
      (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
  obtain ⟨C_B, hCB0, hCB⟩ :=
    IsMontelSpace.exists_uniform_bound_of_continuous_nonneg (𝕜 := 𝕜) hC_cont hC_nonneg hB
  refine ⟨C_B, hCB0, fun f hfB t ht ↦ ?_⟩
  have hrew :
      t ^ N / (2 * Real.pi) *
          ∫ x : ℝ, ‖M f ((-(N : ℝ) : ℂ) + (x : ℂ) * Complex.I)‖ =
        C f * t ^ N := by
    simp only [C, div_eq_mul_inv]
    ring
  exact (hbound f t ht).trans <| hrew.le.trans <|
    mul_le_mul_of_nonneg_right (hCB f hfB) (pow_nonneg ht.le N)

end MontelMaximization

section SchwartzWitness

/-- Concrete Montel witness on `𝓢(EuclideanSpace ℝ (Fin 1), ℂ)`: for every nonempty von Neumann
bounded subset `B` and every Schwartz seminorm `SchwartzMap.seminorm ℝ k m`, the closure of `B`
is compact and the seminorm attains a finite maximum on `closure B`. -/
theorem schwartzMap_fin_one_isCompact_closure_and_exists_isMaxOn_seminorm
    (k m : ℕ) {B : Set 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)}
    (hB_ne : B.Nonempty) (hB : Bornology.IsVonNBounded ℝ B) :
    IsCompact (closure B) ∧
      ∃ f₀ ∈ closure B,
        IsMaxOn (SchwartzMap.seminorm ℝ k m : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) → ℝ)
          (closure B) f₀ := by
  have _ : IsMontelSpace ℝ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := isMontelSpace_schwartzMap 1
  have hcont : Continuous
      (SchwartzMap.seminorm ℝ k m : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) → ℝ) :=
    (schwartz_withSeminorms ℝ (EuclideanSpace ℝ (Fin 1)) ℂ).continuous_seminorm (k, m)
  exact ⟨IsMontelSpace.isCompact_closure_of_isVonNBounded (𝕜 := ℝ) hB,
    IsMontelSpace.exists_isMaxOn_closure_of_isVonNBounded (𝕜 := ℝ) hcont hB_ne hB⟩

end SchwartzWitness

end NumberField.IdelicZeta
