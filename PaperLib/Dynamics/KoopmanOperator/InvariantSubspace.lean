module

public import PaperLib.Dynamics.Algebraic.Surjunctivity
public import PaperLib.Dynamics.Semigroup.Koopman
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Dynamics.Flow.Basic
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Finite-Dimensional Koopman-Invariant Subspaces, Piecewise Stitching, and Equivariant Decomposition

This module develops reusable finite-dimensional Koopman-invariant subspace theory, piecewise
indicator stitching on disjoint forward-invariant partitions, and equivariant Koopman
decompositions:

1. **Finite-dimensional Koopman-invariant subspaces and linear state reconstruction**:
   `Dynamics.IsKoopmanInvariantSubspace`, `Dynamics.IsFlowKoopmanInvariantSubspace`,
   `Dynamics.IsKoopmanInvariantOn`, `Dynamics.IsLinearlyReconstructedOn`, finite-dimensional
   iteration `Dynamics.IsKoopmanInvariantOn.iterate`, linear reconstruction
   `Dynamics.IsKoopmanInvariantOn.iterate_reconstruct`, and diagonalization into Koopman modes
   (`Dynamics.IsKoopmanInvariantOn.diagonal_modes`,
   `Dynamics.IsKoopmanInvariantOn.iterate_reconstruct_diagonal`).
2. **Piecewise indicator stitching and $L^2(\mu)$ weak reconstruction**:
   forward invariance of disjoint partition indicators
   (`Dynamics.indicator_comp_eq_of_pairwiseDisjoint_mapsTo`,
   `Dynamics.indicator_comp_ae_eq_of_pairwiseDisjoint_mapsTo`), piecewise stitched observables
   `Dynamics.stitchedObservable`, block-invariant evolution on the partition union
   `Dynamics.stitchedObservable_comp_eq_on_iUnion`, preservation of linear independence
   `Dynamics.linearIndependent_stitchedObservable`, piecewise stitched reconstruction
   `Dynamics.stitchedReconstruction`, $L^2(\mu)$ zero-error collapse
   (`Dynamics.eLpNorm_sub_stitchedReconstruction_eq_zero`,
   `Dynamics.integral_norm_sq_sub_stitchedReconstruction_eq_zero`), and piecewise $L^2(\mu)$ error
   decomposition (`Dynamics.integral_norm_sq_sub_stitchedReconstruction_eq_sum`).
3. **$\Gamma$-equivariant dynamics, Lipschitz flows, and equivariant Koopman decomposition**:
   `Dynamics.IsFlowEquivariant` (paired with `Dynamics.IsEquivariant`), equivariant derivative and
   flow transport (`Dynamics.hasDerivAt_smul_of_isEquivariant`, `Dynamics.flowOfLipschitz_smul`),
   equivariant orbit reconstruction from a single fundamental domain
   (`Dynamics.equivariant_koopman_iterate_pullback_eq_of_mem`,
   `Dynamics.equivariant_koopman_iterate_eq_of_mem`,
   `Dynamics.equivariant_koopman_iterate_ae_eq`), and intertwining dimension reduction with scalar
   group-action specialization (`Dynamics.equivariant_koopman_iterate_reduced_eq_of_mem`,
   `Dynamics.equivariant_koopman_iterate_scalar_eq_of_mem`).
4. **Concrete nontrivial witnesses and counterexamples**:
   a sign-flip $\mathbb{Z}^\times$-equivariant piecewise-affine map on $\mathbb{R}$ with exact
   two-dimensional diagonalizable Koopman dynamics on $(0, \infty)$ and scalar dimension reduction,
   a globally Lipschitz linear contraction flow, piecewise stitched linear independence and
   $L^2(\mathrm{Lebesgue})$ reconstruction, and negative counterexamples for non-equivariant shifts
   and nonlinear non-invariant subspaces.

## Main declarations

- `Dynamics.IsKoopmanInvariantSubspace`, `Dynamics.IsFlowKoopmanInvariantSubspace`,
  `Dynamics.IsKoopmanInvariantOn`, `Dynamics.IsLinearlyReconstructedOn`,
  `Dynamics.IsKoopmanInvariantOn.iterate`, `Dynamics.IsKoopmanInvariantOn.iterate_reconstruct`,
  `Dynamics.IsKoopmanInvariantOn.diagonal_modes`.
- `Dynamics.indicator_comp_eq_of_pairwiseDisjoint_mapsTo`,
  `Dynamics.indicator_comp_ae_eq_of_pairwiseDisjoint_mapsTo`, `Dynamics.stitchedObservable`,
  `Dynamics.stitchedObservable_comp_eq_on_iUnion`, `Dynamics.linearIndependent_stitchedObservable`,
  `Dynamics.stitchedReconstruction`, `Dynamics.stitchedReconstruction_eq_on_iUnion`,
  `Dynamics.eLpNorm_sub_stitchedReconstruction_eq_zero`,
  `Dynamics.integral_norm_sq_sub_stitchedReconstruction_eq_zero`,
  `Dynamics.integral_norm_sq_sub_stitchedReconstruction_eq_sum`.
- `Dynamics.IsFlowEquivariant`,
  `Dynamics.hasDerivAt_smul_of_isEquivariant`, `Dynamics.flowOfLipschitz_smul`,
  `Dynamics.equivariant_koopman_iterate_pullback_eq_of_mem`,
  `Dynamics.equivariant_koopman_iterate_eq_of_mem`,
  `Dynamics.equivariant_koopman_iterate_ae_eq`,
  `Dynamics.equivariant_koopman_iterate_reduced_eq_of_mem`,
  `Dynamics.equivariant_koopman_iterate_scalar_eq_of_mem`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Dynamics

/-! ### 1. Finite-dimensional Koopman-invariant subspaces and linear state reconstruction -/

section InvariantSubspace

/-- A `𝕜`-submodule `V` of observables `X → F` is **Koopman-invariant** under `T : X → X` if it
is closed under the discrete Koopman composition operator `Dynamics.Semigroup.discreteKoopmanOp T`.
-/
def IsKoopmanInvariantSubspace {X : Type*} (T : X → X) (𝕜 : Type*) [Semiring 𝕜] {F : Type*}
    [AddCommMonoid F] [Module 𝕜 F] (V : Submodule 𝕜 (X → F)) : Prop :=
  ∀ g ∈ V, Dynamics.Semigroup.discreteKoopmanOp T g ∈ V

/-- Definitional unfolding of `Dynamics.IsKoopmanInvariantSubspace`. -/
lemma isKoopmanInvariantSubspace_def {X : Type*} (T : X → X) (𝕜 : Type*) [Semiring 𝕜]
    {F : Type*} [AddCommMonoid F] [Module 𝕜 F] (V : Submodule 𝕜 (X → F)) :
    IsKoopmanInvariantSubspace T 𝕜 V =
      ∀ g ∈ V, Dynamics.Semigroup.discreteKoopmanOp T g ∈ V :=
  rfl

/-- Logical characterization of `Dynamics.IsKoopmanInvariantSubspace`. -/
@[simp, grind =]
lemma isKoopmanInvariantSubspace_iff {X : Type*} {T : X → X} {𝕜 : Type*} [Semiring 𝕜]
    {F : Type*} [AddCommMonoid F] [Module 𝕜 F] {V : Submodule 𝕜 (X → F)} :
    IsKoopmanInvariantSubspace T 𝕜 V ↔
      ∀ g ∈ V, Dynamics.Semigroup.discreteKoopmanOp T g ∈ V :=
  Iff.rfl

/-- A submodule `V` is Koopman-invariant under `T` if and only if its image under the bundled
linear Koopman operator `Dynamics.Semigroup.discreteKoopmanLinearMap 𝕜 T` is contained in `V`. -/
theorem isKoopmanInvariantSubspace_iff_map_le {X : Type*} {T : X → X} {𝕜 : Type*} [Semiring 𝕜]
    {F : Type*} [AddCommMonoid F] [Module 𝕜 F] {V : Submodule 𝕜 (X → F)} :
    IsKoopmanInvariantSubspace T 𝕜 V ↔
      V.map (Dynamics.Semigroup.discreteKoopmanLinearMap 𝕜 T) ≤ V := by
  rw [Submodule.map_le_iff_le_comap]
  rfl

/-- Membership preservation under one step of the discrete Koopman operator. -/
lemma IsKoopmanInvariantSubspace.mem_of_mem {X : Type*} {T : X → X} {𝕜 : Type*} [Semiring 𝕜]
    {F : Type*} [AddCommMonoid F] [Module 𝕜 F] {V : Submodule 𝕜 (X → F)}
    (hV : IsKoopmanInvariantSubspace T 𝕜 V) {g : X → F} (hg : g ∈ V) :
    Dynamics.Semigroup.discreteKoopmanOp T g ∈ V :=
  hV g hg

/-- Iterating the discrete Koopman operator preserves membership in a Koopman-invariant
submodule. -/
theorem IsKoopmanInvariantSubspace.iterate {X : Type*} {T : X → X} {𝕜 : Type*} [Semiring 𝕜]
    {F : Type*} [AddCommMonoid F] [Module 𝕜 F] {V : Submodule 𝕜 (X → F)}
    (hV : IsKoopmanInvariantSubspace T 𝕜 V) (n : ℕ) {g : X → F} (hg : g ∈ V) :
    (Dynamics.Semigroup.discreteKoopmanOp T)^[n] g ∈ V := by
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hV _ ih

/-- Precomposing by the `n`-fold iterate `T^[n]` preserves membership in a Koopman-invariant
submodule. -/
theorem IsKoopmanInvariantSubspace.iterate_comp {X : Type*} {T : X → X} {𝕜 : Type*} [Semiring 𝕜]
    {F : Type*} [AddCommMonoid F] [Module 𝕜 F] {V : Submodule 𝕜 (X → F)}
    (hV : IsKoopmanInvariantSubspace T 𝕜 V) (n : ℕ) {g : X → F} (hg : g ∈ V) :
    Dynamics.Semigroup.discreteKoopmanOp (T^[n]) g ∈ V := by
  rw [← Dynamics.Semigroup.discreteKoopmanOp_iterate]
  exact hV.iterate n hg

/-- If `V` is Koopman-invariant under `T`, then `V` is Koopman-invariant under every iterate
`T^[n]`. -/
theorem IsKoopmanInvariantSubspace.isKoopmanInvariantSubspace_iterate {X : Type*} {T : X → X}
    {𝕜 : Type*} [Semiring 𝕜] {F : Type*} [AddCommMonoid F] [Module 𝕜 F]
    {V : Submodule 𝕜 (X → F)} (hV : IsKoopmanInvariantSubspace T 𝕜 V) (n : ℕ) :
    IsKoopmanInvariantSubspace (T^[n]) 𝕜 V :=
  fun _ hg ↦ hV.iterate_comp n hg

/-- A span `Submodule.span 𝕜 S` is Koopman-invariant under `T` whenever the Koopman image of
every generator in `S` lies in `Submodule.span 𝕜 S`. -/
theorem isKoopmanInvariantSubspace_span {X : Type*} {T : X → X} {𝕜 : Type*} [Semiring 𝕜]
    {F : Type*} [AddCommMonoid F] [Module 𝕜 F] {S : Set (X → F)}
    (hgen : ∀ g ∈ S, Dynamics.Semigroup.discreteKoopmanOp T g ∈ Submodule.span 𝕜 S) :
    IsKoopmanInvariantSubspace T 𝕜 (Submodule.span 𝕜 S) := by
  intro g hg
  change Dynamics.Semigroup.discreteKoopmanLinearMap 𝕜 T g ∈ Submodule.span 𝕜 S
  induction hg using Submodule.span_induction with
  | mem x hx => exact hgen x hx
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy => simp only [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => simp only [map_smul]; exact Submodule.smul_mem _ c ihx

/-- A `𝕜`-submodule `V` of observables `X → F` is **flow Koopman-invariant** under a continuous
flow `φ : Flow ℝ X` if it is Koopman-invariant under `φ t` for every `t : ℝ`. -/
def IsFlowKoopmanInvariantSubspace {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X)
    (𝕜 : Type*) [Semiring 𝕜] {F : Type*} [AddCommMonoid F] [Module 𝕜 F]
    (V : Submodule 𝕜 (X → F)) : Prop :=
  ∀ t : ℝ, IsKoopmanInvariantSubspace (φ t) 𝕜 V

/-- Definitional unfolding of `Dynamics.IsFlowKoopmanInvariantSubspace`. -/
lemma isFlowKoopmanInvariantSubspace_def {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X)
    (𝕜 : Type*) [Semiring 𝕜] {F : Type*} [AddCommMonoid F] [Module 𝕜 F]
    (V : Submodule 𝕜 (X → F)) :
    IsFlowKoopmanInvariantSubspace φ 𝕜 V = ∀ t : ℝ, IsKoopmanInvariantSubspace (φ t) 𝕜 V :=
  rfl

/-- Logical characterization of `Dynamics.IsFlowKoopmanInvariantSubspace`. -/
@[simp, grind =]
lemma isFlowKoopmanInvariantSubspace_iff {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X}
    {𝕜 : Type*} [Semiring 𝕜] {F : Type*} [AddCommMonoid F] [Module 𝕜 F]
    {V : Submodule 𝕜 (X → F)} :
    IsFlowKoopmanInvariantSubspace φ 𝕜 V ↔ ∀ t : ℝ, IsKoopmanInvariantSubspace (φ t) 𝕜 V :=
  Iff.rfl

/-- Equivalent formulation of `Dynamics.IsFlowKoopmanInvariantSubspace` via `koopmanOp`. -/
theorem isFlowKoopmanInvariantSubspace_iff_koopmanOp {X : Type*} [TopologicalSpace X]
    {φ : Flow ℝ X} {𝕜 : Type*} [Semiring 𝕜] {F : Type*} [AddCommMonoid F] [Module 𝕜 F]
    {V : Submodule 𝕜 (X → F)} :
    IsFlowKoopmanInvariantSubspace φ 𝕜 V ↔
      ∀ t : ℝ, ∀ g ∈ V, Dynamics.Semigroup.koopmanOp φ t g ∈ V :=
  Iff.rfl

/-- Equivalent formulation of `Dynamics.IsFlowKoopmanInvariantSubspace` as `IsInvariant` on the
carrier set `(V : Set (X → F))`. -/
theorem isFlowKoopmanInvariantSubspace_iff_isInvariant {X : Type*} [TopologicalSpace X]
    {φ : Flow ℝ X} {𝕜 : Type*} [Semiring 𝕜] {F : Type*} [AddCommMonoid F] [Module 𝕜 F]
    {V : Submodule 𝕜 (X → F)} :
    IsFlowKoopmanInvariantSubspace φ 𝕜 V ↔
      IsInvariant (fun t : ℝ ↦ Dynamics.Semigroup.koopmanOp φ t) (V : Set (X → F)) :=
  ⟨fun hV t _ hg ↦ hV t _ hg, fun hV t _ hg ↦ hV t hg⟩

/-- Time-`t` Koopman invariance extracted from `Dynamics.IsFlowKoopmanInvariantSubspace`. -/
lemma IsFlowKoopmanInvariantSubspace.isKoopmanInvariantSubspace {X : Type*} [TopologicalSpace X]
    {φ : Flow ℝ X} {𝕜 : Type*} [Semiring 𝕜] {F : Type*} [AddCommMonoid F] [Module 𝕜 F]
    {V : Submodule 𝕜 (X → F)} (hV : IsFlowKoopmanInvariantSubspace φ 𝕜 V) (t : ℝ) :
    IsKoopmanInvariantSubspace (φ t) 𝕜 V :=
  hV t

/-- Forward and backward time-`t` membership preservation for a flow Koopman-invariant submodule. -/
theorem IsFlowKoopmanInvariantSubspace.koopmanOp_mem_iff {X : Type*} [TopologicalSpace X]
    {φ : Flow ℝ X} {𝕜 : Type*} [Semiring 𝕜] {F : Type*} [AddCommMonoid F] [Module 𝕜 F]
    {V : Submodule 𝕜 (X → F)} (hV : IsFlowKoopmanInvariantSubspace φ 𝕜 V) (t : ℝ) (g : X → F) :
    Dynamics.Semigroup.koopmanOp φ t g ∈ V ↔ g ∈ V := by
  refine ⟨fun h ↦ ?_, fun hg ↦ hV t g hg⟩
  have hback : Dynamics.Semigroup.koopmanOp φ (-t) (Dynamics.Semigroup.koopmanOp φ t g) ∈ V :=
    hV (-t) _ h
  have heq : Dynamics.Semigroup.koopmanOp φ (-t) (Dynamics.Semigroup.koopmanOp φ t g) = g := by
    ext x
    simp [Dynamics.Semigroup.koopmanOp_apply, ← φ.map_add]
  rwa [heq] at hback

/-- A finite dictionary `Φ : X → Fin D → ℝ` is **Koopman-invariant on `M`** with matrix
`K : Matrix (Fin D) (Fin D) ℝ` under `T : X → X` if `Φ (T x) = K.mulVec (Φ x)` for all
`x ∈ M`. -/
def IsKoopmanInvariantOn {X : Type*} (T : X → X) (M : Set X) {D : ℕ} (Φ : X → Fin D → ℝ)
    (K : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∀ x ∈ M, Φ (T x) = K.mulVec (Φ x)

/-- Definitional unfolding of `Dynamics.IsKoopmanInvariantOn`. -/
lemma isKoopmanInvariantOn_def {X : Type*} (T : X → X) (M : Set X) {D : ℕ} (Φ : X → Fin D → ℝ)
    (K : Matrix (Fin D) (Fin D) ℝ) :
    IsKoopmanInvariantOn T M Φ K = ∀ x ∈ M, Φ (T x) = K.mulVec (Φ x) :=
  rfl

/-- Logical characterization of `Dynamics.IsKoopmanInvariantOn`. -/
@[simp, grind =]
lemma isKoopmanInvariantOn_iff {X : Type*} {T : X → X} {M : Set X} {D : ℕ} {Φ : X → Fin D → ℝ}
    {K : Matrix (Fin D) (Fin D) ℝ} :
    IsKoopmanInvariantOn T M Φ K ↔ ∀ x ∈ M, Φ (T x) = K.mulVec (Φ x) :=
  Iff.rfl

/-- Evaluating `Dynamics.IsKoopmanInvariantOn` at a point `x ∈ M`. -/
lemma IsKoopmanInvariantOn.apply {X : Type*} {T : X → X} {M : Set X} {D : ℕ}
    {Φ : X → Fin D → ℝ} {K : Matrix (Fin D) (Fin D) ℝ}
    (h : IsKoopmanInvariantOn T M Φ K) {x : X} (hx : x ∈ M) :
    Φ (T x) = K.mulVec (Φ x) :=
  h x hx

/-- **Finite-dimensional Koopman iteration on a forward-invariant set.** If `Φ` is
Koopman-invariant on `M` with matrix `K` and `M` is forward-invariant under `T`, then
`Φ (T^[l] x) = (K ^ l).mulVec (Φ x)` for all `l : ℕ` and `x ∈ M`. -/
theorem IsKoopmanInvariantOn.iterate {X : Type*} {T : X → X} {M : Set X} {D : ℕ}
    {Φ : X → Fin D → ℝ} {K : Matrix (Fin D) (Fin D) ℝ}
    (h : IsKoopmanInvariantOn T M Φ K) (hM : Set.MapsTo T M M) :
    ∀ l : ℕ, ∀ x ∈ M, Φ (T^[l] x) = (K ^ l).mulVec (Φ x) := by
  intro l
  induction l with
  | zero => intro x _; simp [Matrix.one_mulVec]
  | succ l ih =>
    intro x hx
    rw [Function.iterate_succ_apply', h (T^[l] x) (hM.iterate l hx), ih x hx,
      Matrix.mulVec_mulVec, ← pow_succ']

/-- `Dynamics.IsKoopmanInvariantOn` passes to iterates `T^[l]` with matrix `K ^ l`. -/
theorem IsKoopmanInvariantOn.isKoopmanInvariantOn_iterate {X : Type*} {T : X → X} {M : Set X}
    {D : ℕ} {Φ : X → Fin D → ℝ} {K : Matrix (Fin D) (Fin D) ℝ}
    (h : IsKoopmanInvariantOn T M Φ K) (hM : Set.MapsTo T M M) (l : ℕ) :
    IsKoopmanInvariantOn (T^[l]) M Φ (K ^ l) :=
  h.iterate hM l

/-- When `Φ` is Koopman-invariant on `Set.univ` with matrix `K`, the span of the coordinate
observables `fun x ↦ Φ x i` is a Koopman-invariant submodule under `T`. -/
theorem IsKoopmanInvariantOn.isKoopmanInvariantSubspace_span {X : Type*} {T : X → X} {D : ℕ}
    {Φ : X → Fin D → ℝ} {K : Matrix (Fin D) (Fin D) ℝ}
    (h : IsKoopmanInvariantOn T Set.univ Φ K) :
    IsKoopmanInvariantSubspace T ℝ (Submodule.span ℝ (Set.range fun i x ↦ Φ x i)) := by
  refine Dynamics.isKoopmanInvariantSubspace_span ?_
  rintro g ⟨i, rfl⟩
  have hcomp :
      Dynamics.Semigroup.discreteKoopmanOp T (fun x ↦ Φ x i) =
        ∑ j : Fin D, K i j • (fun x ↦ Φ x j) := by
    ext x
    rw [Dynamics.Semigroup.discreteKoopmanOp_apply]
    have hx := congrFun (h x (Set.mem_univ x)) i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
    exact hx
  rw [hcomp]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ (K i j) (Submodule.subset_span ⟨j, rfl⟩)

/-- A map `f : X → E` is **linearly reconstructed on `M`** from the dictionary `Φ : X → Fin D → ℝ`
via a linear map `C : (Fin D → ℝ) →ₗ[ℝ] E` if `f x = C (Φ x)` for all `x ∈ M`. -/
def IsLinearlyReconstructedOn {X E : Type*} [AddCommMonoid E] [Module ℝ E] (M : Set X) {D : ℕ}
    (f : X → E) (Φ : X → Fin D → ℝ) (C : (Fin D → ℝ) →ₗ[ℝ] E) : Prop :=
  ∀ x ∈ M, f x = C (Φ x)

/-- Definitional unfolding of `Dynamics.IsLinearlyReconstructedOn`. -/
lemma isLinearlyReconstructedOn_def {X E : Type*} [AddCommMonoid E] [Module ℝ E] (M : Set X)
    {D : ℕ} (f : X → E) (Φ : X → Fin D → ℝ) (C : (Fin D → ℝ) →ₗ[ℝ] E) :
    IsLinearlyReconstructedOn M f Φ C = ∀ x ∈ M, f x = C (Φ x) :=
  rfl

/-- Logical characterization of `Dynamics.IsLinearlyReconstructedOn`. -/
@[simp, grind =]
lemma isLinearlyReconstructedOn_iff {X E : Type*} [AddCommMonoid E] [Module ℝ E] {M : Set X}
    {D : ℕ} {f : X → E} {Φ : X → Fin D → ℝ} {C : (Fin D → ℝ) →ₗ[ℝ] E} :
    IsLinearlyReconstructedOn M f Φ C ↔ ∀ x ∈ M, f x = C (Φ x) :=
  Iff.rfl

/-- Evaluating `Dynamics.IsLinearlyReconstructedOn` at a point `x ∈ M`. -/
lemma IsLinearlyReconstructedOn.apply {X E : Type*} [AddCommMonoid E] [Module ℝ E] {M : Set X}
    {D : ℕ} {f : X → E} {Φ : X → Fin D → ℝ} {C : (Fin D → ℝ) →ₗ[ℝ] E}
    (h : IsLinearlyReconstructedOn M f Φ C) {x : X} (hx : x ∈ M) :
    f x = C (Φ x) :=
  h x hx

/-- **Exact linear state reconstruction along Koopman-invariant trajectories.** If `M` is
forward-invariant under `T`, `Φ` is Koopman-invariant on `M` with matrix `K`, and the identity
map is linearly reconstructed on `M` via `C`, then `T^[l] x = C ((K ^ l).mulVec (Φ x))` for all
`l : ℕ` and `x ∈ M`. -/
theorem IsKoopmanInvariantOn.iterate_reconstruct {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {T : E → E} {M : Set E} {D : ℕ} {Φ : E → Fin D → ℝ} {K : Matrix (Fin D) (Fin D) ℝ}
    {C : (Fin D → ℝ) →ₗ[ℝ] E} (hΦ : IsKoopmanInvariantOn T M Φ K) (hM : Set.MapsTo T M M)
    (hC : IsLinearlyReconstructedOn M id Φ C) :
    ∀ l : ℕ, ∀ x ∈ M, T^[l] x = C ((K ^ l).mulVec (Φ x)) := by
  intro l x hx
  have hrec : T^[l] x = C (Φ (T^[l] x)) := hC (T^[l] x) (hM.iterate l hx)
  rw [hrec, hΦ.iterate hM l x hx]

private lemma conj_diagonal_pow {D : ℕ} (P : Matrix (Fin D) (Fin D) ℝ) (Λ : Fin D → ℝ)
    (hP₁ : P * P⁻¹ = 1) (hP₂ : P⁻¹ * P = 1) (l : ℕ) :
    (P * Matrix.diagonal Λ * P⁻¹) ^ l = P * Matrix.diagonal (fun i ↦ Λ i ^ l) * P⁻¹ := by
  induction l with
  | zero => simp [hP₁]
  | succ l ih =>
    rw [pow_succ, ih]
    have hassoc :
        (P * Matrix.diagonal (fun i ↦ Λ i ^ l) * P⁻¹) * (P * Matrix.diagonal Λ * P⁻¹) =
          P * (Matrix.diagonal (fun i ↦ Λ i ^ l) * Matrix.diagonal Λ) * P⁻¹ := by
      calc (P * Matrix.diagonal (fun i ↦ Λ i ^ l) * P⁻¹) * (P * Matrix.diagonal Λ * P⁻¹)
          = P * (Matrix.diagonal (fun i ↦ Λ i ^ l) * ((P⁻¹ * P) * (Matrix.diagonal Λ * P⁻¹))) := by
              simp only [Matrix.mul_assoc]
        _ = P * (Matrix.diagonal (fun i ↦ Λ i ^ l) * Matrix.diagonal Λ) * P⁻¹ := by
              rw [hP₂, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.diagonal_mul_diagonal]
    simp_rw [← pow_succ]

/-- Passing to modal coordinates `x ↦ P⁻¹.mulVec (Φ x)` under a similarity diagonalization
`K = P * Matrix.diagonal Λ * P⁻¹` yields diagonal Koopman invariance on `M`. -/
theorem IsKoopmanInvariantOn.mulVec_inv_diagonal {X : Type*} {T : X → X} {M : Set X} {D : ℕ}
    {Φ : X → Fin D → ℝ} {K P : Matrix (Fin D) (Fin D) ℝ} {Λ : Fin D → ℝ}
    (hΦ : IsKoopmanInvariantOn T M Φ K) (hK : K = P * Matrix.diagonal Λ * P⁻¹)
    (hP₂ : P⁻¹ * P = 1) :
    IsKoopmanInvariantOn T M (fun x ↦ P⁻¹.mulVec (Φ x)) (Matrix.diagonal Λ) := by
  intro x hx
  dsimp only
  rw [hΦ x hx, hK, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  calc P⁻¹ * (P * Matrix.diagonal Λ * P⁻¹)
      = (P⁻¹ * P) * Matrix.diagonal Λ * P⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal Λ * P⁻¹ := by rw [hP₂, Matrix.one_mul]

/-- Each modal coordinate `x ↦ P⁻¹.mulVec (Φ x) i` scales by the eigenvalue `Λ i` under `T`
on `M`. -/
theorem IsKoopmanInvariantOn.diagonal_coord {X : Type*} {T : X → X} {M : Set X} {D : ℕ}
    {Φ : X → Fin D → ℝ} {K P : Matrix (Fin D) (Fin D) ℝ} {Λ : Fin D → ℝ}
    (hΦ : IsKoopmanInvariantOn T M Φ K) (hK : K = P * Matrix.diagonal Λ * P⁻¹)
    (hP₂ : P⁻¹ * P = 1) {x : X} (hx : x ∈ M) (i : Fin D) :
    (P⁻¹.mulVec (Φ (T x))) i = Λ i * (P⁻¹.mulVec (Φ x)) i := by
  have hm := hΦ.mulVec_inv_diagonal hK hP₂ x hx
  dsimp only at hm
  rw [hm, Matrix.mulVec_diagonal]

/-- Changing coordinates via `P` on the reconstruction map `C` preserves linear reconstruction
in modal coordinates `x ↦ P⁻¹.mulVec (Φ x)`. -/
theorem IsLinearlyReconstructedOn.comp_mulVecLin {X E : Type*} [AddCommMonoid E] [Module ℝ E]
    {M : Set X} {D : ℕ} {f : X → E} {Φ : X → Fin D → ℝ} {C : (Fin D → ℝ) →ₗ[ℝ] E}
    {P : Matrix (Fin D) (Fin D) ℝ} (hC : IsLinearlyReconstructedOn M f Φ C)
    (hP₁ : P * P⁻¹ = 1) :
    IsLinearlyReconstructedOn M f (fun x ↦ P⁻¹.mulVec (Φ x))
      (C.comp (Matrix.mulVecLin P)) := by
  intro x hx
  rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hP₁, Matrix.one_mulVec]
  exact hC x hx

/-- **Koopman mode diagonalization on `M`.** Under `K = P * Matrix.diagonal Λ * P⁻¹` with
`P * P⁻¹ = 1` and `P⁻¹ * P = 1`, passing to modal coordinates `Ψ x := P⁻¹.mulVec (Φ x)` and
Koopman modes `B := C.comp (Matrix.mulVecLin P)` diagonalizes the one-step evolution on `M`,
preserves state reconstruction `B (Ψ x) = C (Φ x)`, and expresses `C ((K ^ l).mulVec (Φ x))`
via diagonal powers of eigenvalues. -/
theorem IsKoopmanInvariantOn.diagonal_modes {X E : Type*} [AddCommMonoid E] [Module ℝ E]
    {T : X → X} {M : Set X} {D : ℕ} {Φ : X → Fin D → ℝ} {K P : Matrix (Fin D) (Fin D) ℝ}
    {Λ : Fin D → ℝ} (hΦ : IsKoopmanInvariantOn T M Φ K) (C : (Fin D → ℝ) →ₗ[ℝ] E)
    (hK : K = P * Matrix.diagonal Λ * P⁻¹) (hP₁ : P * P⁻¹ = 1) (hP₂ : P⁻¹ * P = 1) :
    let Ψ : X → Fin D → ℝ := fun x ↦ P⁻¹.mulVec (Φ x)
    let B : (Fin D → ℝ) →ₗ[ℝ] E := C.comp (Matrix.mulVecLin P)
    (∀ x ∈ M, Ψ (T x) = (Matrix.diagonal Λ).mulVec (Ψ x)) ∧
      (∀ x ∈ M, ∀ i : Fin D, Ψ (T x) i = Λ i * Ψ x i) ∧
      (∀ x ∈ M, B (Ψ x) = C (Φ x)) ∧
      (∀ l : ℕ, ∀ x ∈ M,
        C ((K ^ l).mulVec (Φ x)) = B ((Matrix.diagonal (fun i ↦ Λ i ^ l)).mulVec (Ψ x))) := by
  intro Ψ B
  refine ⟨fun x hx ↦ hΦ.mulVec_inv_diagonal hK hP₂ x hx,
    fun x hx i ↦ hΦ.diagonal_coord hK hP₂ hx i,
    fun x _ ↦ ?_,
    fun l x _ ↦ ?_⟩
  · change C (P.mulVec (P⁻¹.mulVec (Φ x))) = C (Φ x)
    rw [Matrix.mulVec_mulVec, hP₁, Matrix.one_mulVec]
  · rw [hK, conj_diagonal_pow P Λ hP₁ hP₂ l]
    change C ((P * Matrix.diagonal (fun i ↦ Λ i ^ l) * P⁻¹).mulVec (Φ x)) =
      C (P.mulVec ((Matrix.diagonal (fun i ↦ Λ i ^ l)).mulVec (P⁻¹.mulVec (Φ x))))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Modal state-reconstruction along iterates.** Under forward invariance of `M`, linear
reconstruction of `id` on `M`, and diagonalization `K = P * Matrix.diagonal Λ * P⁻¹`, iterates
`T^[l] x` equal `B ((Matrix.diagonal (fun i ↦ Λ i ^ l)).mulVec (Ψ x))` for all `x ∈ M`. -/
theorem IsKoopmanInvariantOn.iterate_reconstruct_diagonal {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {T : E → E} {M : Set E} {D : ℕ} {Φ : E → Fin D → ℝ}
    {K P : Matrix (Fin D) (Fin D) ℝ} {Λ : Fin D → ℝ} {C : (Fin D → ℝ) →ₗ[ℝ] E}
    (hΦ : IsKoopmanInvariantOn T M Φ K) (hM : Set.MapsTo T M M)
    (hC : IsLinearlyReconstructedOn M id Φ C) (hK : K = P * Matrix.diagonal Λ * P⁻¹)
    (hP₁ : P * P⁻¹ = 1) (hP₂ : P⁻¹ * P = 1) (l : ℕ) (x : E) (hx : x ∈ M) :
    T^[l] x =
      (C.comp (Matrix.mulVecLin P))
        ((Matrix.diagonal (fun i ↦ Λ i ^ l)).mulVec (P⁻¹.mulVec (Φ x))) := by
  rw [hΦ.iterate_reconstruct hM hC l x hx]
  exact (hΦ.diagonal_modes C hK hP₁ hP₂).2.2.2 l x hx

end InvariantSubspace

/-! ### 2. Piecewise indicator stitching and $L^2(\mu)$ weak reconstruction -/

section PiecewiseStitching

private lemma mem_comp_iff_mem_of_pairwiseDisjoint_mapsTo {X ι : Type*} {T : X → X}
    {M : ι → Set X} (hdisj : Pairwise (Disjoint on M))
    (hmaps : ∀ j, Set.MapsTo T (M j) (M j)) {x : X} (hx : x ∈ ⋃ k, M k) (j : ι) :
    T x ∈ M j ↔ x ∈ M j := by
  refine ⟨fun hTx ↦ ?_, fun hxj ↦ hmaps j hxj⟩
  rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
  have hjk : j = k := by
    by_contra hne
    exact (hdisj hne).le_bot ⟨hTx, hmaps k hxk⟩
  exact hjk ▸ hxk

/-- On the union `⋃ j, M j` of pairwise disjoint forward-invariant sets, every region indicator
`M j` is invariant under composition with `T`. -/
theorem indicator_comp_eq_of_pairwiseDisjoint_mapsTo {X ι : Type*} {T : X → X} {M : ι → Set X}
    (hdisj : Pairwise (Disjoint on M)) (hmaps : ∀ j, Set.MapsTo T (M j) (M j)) {x : X}
    (hx : x ∈ ⋃ j, M j) (j : ι) :
    (M j).indicator (fun _ ↦ (1 : ℝ)) (T x) = (M j).indicator (fun _ ↦ (1 : ℝ)) x := by
  have hmem := mem_comp_iff_mem_of_pairwiseDisjoint_mapsTo hdisj hmaps hx j
  by_cases hxj : x ∈ M j
  · simp [hxj, hmem.mpr hxj]
  · simp [hxj, mt hmem.mp hxj]

/-- Almost-everywhere indicator invariance for a pairwise disjoint family of forward-invariant
sets covering `μ`-almost all of `X`. -/
theorem indicator_comp_ae_eq_of_pairwiseDisjoint_mapsTo {X ι : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {T : X → X} {M : ι → Set X}
    (hdisj : Pairwise (Disjoint on M)) (hmaps : ∀ j, Set.MapsTo T (M j) (M j))
    (hμ : μ (⋃ j, M j)ᶜ = 0) (j : ι) :
    (fun x ↦ (M j).indicator (fun _ ↦ (1 : ℝ)) (T x)) =ᵐ[μ]
      (M j).indicator (fun _ ↦ (1 : ℝ)) := by
  filter_upwards [mem_ae_iff.mpr hμ] with x hx
  exact indicator_comp_eq_of_pairwiseDisjoint_mapsTo hdisj hmaps hx j

/-- **Piecewise stitched observable** associated with a family of regions `M : ι → Set X` and
local observable dictionaries `φ j : Fin (D j) → X → ℝ`: on index `⟨j, l⟩`, it multiplies `φ j l`
by the indicator of `M j`. -/
noncomputable def stitchedObservable {X ι : Type*} (M : ι → Set X) {D : ι → ℕ}
    (φ : ∀ j, Fin (D j) → X → ℝ) (p : Σ j : ι, Fin (D j)) (x : X) : ℝ :=
  (M p.1).indicator (fun _ ↦ (1 : ℝ)) x * φ p.1 p.2 x

/-- Definitional unfolding of `Dynamics.stitchedObservable`. -/
lemma stitchedObservable_def {X ι : Type*} (M : ι → Set X) {D : ι → ℕ}
    (φ : ∀ j, Fin (D j) → X → ℝ) (p : Σ j : ι, Fin (D j)) :
    stitchedObservable M φ p = fun x ↦ (M p.1).indicator (fun _ ↦ (1 : ℝ)) x * φ p.1 p.2 x :=
  rfl

/-- Pointwise evaluation of `Dynamics.stitchedObservable`. -/
@[simp, grind =]
lemma stitchedObservable_apply {X ι : Type*} (M : ι → Set X) {D : ι → ℕ}
    (φ : ∀ j, Fin (D j) → X → ℝ) (p : Σ j : ι, Fin (D j)) (x : X) :
    stitchedObservable M φ p x = (M p.1).indicator (fun _ ↦ (1 : ℝ)) x * φ p.1 p.2 x :=
  rfl

/-- On `M p.1`, `Dynamics.stitchedObservable M φ p x` evaluates to `φ p.1 p.2 x`. -/
lemma stitchedObservable_of_mem {X ι : Type*} {M : ι → Set X} {D : ι → ℕ}
    {φ : ∀ j, Fin (D j) → X → ℝ} {p : Σ j : ι, Fin (D j)} {x : X} (hx : x ∈ M p.1) :
    stitchedObservable M φ p x = φ p.1 p.2 x := by simp [hx]

/-- Outside `M p.1`, `Dynamics.stitchedObservable M φ p x` vanishes. -/
lemma stitchedObservable_of_notMem {X ι : Type*} {M : ι → Set X} {D : ι → ℕ}
    {φ : ∀ j, Fin (D j) → X → ℝ} {p : Σ j : ι, Fin (D j)} {x : X} (hx : x ∉ M p.1) :
    stitchedObservable M φ p x = 0 := by simp [hx]

/-- **Block-diagonal Koopman invariance of stitched observables on `⋃ j, M j`.** If each `M j` is
forward-invariant under `T` and pairwise disjoint from the other regions, and each `φ j` evolves
by `K j` on `M j`, then `stitchedObservable M φ` satisfies the same block relation at every
`x ∈ ⋃ j, M j`. -/
theorem stitchedObservable_comp_eq_on_iUnion {X ι : Type*} {T : X → X} {M : ι → Set X}
    (hdisj : Pairwise (Disjoint on M)) (hmaps : ∀ j, Set.MapsTo T (M j) (M j))
    {D : ι → ℕ} {φ : ∀ j, Fin (D j) → X → ℝ}
    {K : ∀ j, Matrix (Fin (D j)) (Fin (D j)) ℝ}
    (hinv : ∀ j l, ∀ x ∈ M j, φ j l (T x) = ∑ m, K j l m * φ j m x)
    {x : X} (hx : x ∈ ⋃ j, M j) (j : ι) (l : Fin (D j)) :
    stitchedObservable M φ ⟨j, l⟩ (T x) =
      ∑ m, K j l m * stitchedObservable M φ ⟨j, m⟩ x := by
  have hmem := mem_comp_iff_mem_of_pairwiseDisjoint_mapsTo hdisj hmaps hx j
  by_cases hxj : x ∈ M j
  · rw [stitchedObservable_of_mem (hmem.mpr hxj), hinv j l x hxj]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [stitchedObservable_of_mem hxj]
  · rw [stitchedObservable_of_notMem (mt hmem.mp hxj)]; simp [hxj]

/-- Almost-everywhere block-diagonal Koopman invariance of stitched observables when `⋃ j, M j`
has full `μ`-measure. -/
theorem stitchedObservable_comp_ae_eq {X ι : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {T : X → X} {M : ι → Set X}
    (hdisj : Pairwise (Disjoint on M)) (hmaps : ∀ j, Set.MapsTo T (M j) (M j))
    {D : ι → ℕ} {φ : ∀ j, Fin (D j) → X → ℝ}
    {K : ∀ j, Matrix (Fin (D j)) (Fin (D j)) ℝ}
    (hinv : ∀ j l, ∀ x ∈ M j, φ j l (T x) = ∑ m, K j l m * φ j m x)
    (hμ : μ (⋃ j, M j)ᶜ = 0) (j : ι) (l : Fin (D j)) :
    (fun x ↦ stitchedObservable M φ ⟨j, l⟩ (T x)) =ᵐ[μ]
      (fun x ↦ ∑ m, K j l m * stitchedObservable M φ ⟨j, m⟩ x) := by
  filter_upwards [mem_ae_iff.mpr hμ] with x hx
  exact stitchedObservable_comp_eq_on_iUnion hdisj hmaps hinv hx j l

/-- **Linear independence of stitched observables.** If the regions `M j` are pairwise disjoint
and each local dictionary `φ j` is linearly independent when restricted to `M j`, then the global
stitched family `stitchedObservable M φ` is linearly independent on `X`. -/
theorem linearIndependent_stitchedObservable {X ι : Type*} {M : ι → Set X}
    (hdisj : Pairwise (Disjoint on M)) {D : ι → ℕ} {φ : ∀ j, Fin (D j) → X → ℝ}
    (hli : ∀ j : ι, LinearIndependent ℝ (fun l (x : M j) ↦ φ j l x)) :
    LinearIndependent ℝ (stitchedObservable M φ) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc p hp
  rcases p with ⟨j, l⟩
  let w : Fin (D j) → ℝ := fun l' ↦ if (⟨j, l'⟩ : Σ k, Fin (D k)) ∈ s then c ⟨j, l'⟩ else 0
  have hsum_local : ∑ l' : Fin (D j), w l' • (fun x : M j ↦ φ j l' x) = 0 := by
    ext ⟨x, hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have heval := congrFun hc x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    rw [← heval, ← Finset.sum_filter_add_sum_filter_not s (fun q ↦ q.1 = j)]
    have hother : ∑ q ∈ s with q.1 ≠ j, c q * stitchedObservable M φ q x = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hnot : x ∉ M q.1 := fun hx' ↦ (hdisj (Finset.mem_filter.mp hq).2).le_bot ⟨hx', hx⟩
      rw [stitchedObservable_of_notMem hnot, mul_zero]
    rw [hother, add_zero, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun l' : Fin (D j) ↦ (⟨j, l'⟩ : Σ k, Fin (D k)) ∈ s)]
    have hzero_rest :
        ∑ l' ∈ Finset.univ with (⟨j, l'⟩ : Σ k, Fin (D k)) ∉ s, w l' * φ j l' x = 0 := by
      refine Finset.sum_eq_zero fun l' hl' ↦ ?_
      have hnotmem : (⟨j, l'⟩ : Σ k, Fin (D k)) ∉ s := (Finset.mem_filter.mp hl').2
      simp only [w, hnotmem, ↓reduceIte, zero_mul]
    rw [hzero_rest, add_zero]
    refine Finset.sum_bij (fun l' _ ↦ ⟨j, l'⟩) ?_ ?_ ?_ ?_
    · intro l' hl'; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl').2, rfl⟩
    · intro l₁ _ l₂ _ heq; exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    · rintro ⟨k, m⟩ hkm
      obtain ⟨hms, hkj⟩ := Finset.mem_filter.mp hkm
      dsimp only at hkj; subst hkj
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hms⟩, rfl⟩
    · intro l' hl'
      have hmem : (⟨j, l'⟩ : Σ k, Fin (D k)) ∈ s := (Finset.mem_filter.mp hl').2
      simp only [w, hmem, ↓reduceIte, stitchedObservable_of_mem (p := ⟨j, l'⟩) hx]
  have hw0 := linearIndependent_iff'.mp (hli j) Finset.univ w hsum_local l (Finset.mem_univ l)
  simpa [w, hp] using hw0

/-- **Piecewise stitched state reconstruction** on a finite family of regions `M : ι → Set X`
from local weights `w j : Fin (D j) → E` and observables `φ j : Fin (D j) → X → ℝ`. -/
noncomputable def stitchedReconstruction {X E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype ι] (M : ι → Set X) {D : ι → ℕ} (w : ∀ j, Fin (D j) → E)
    (φ : ∀ j, Fin (D j) → X → ℝ) (x : X) : E :=
  ∑ j : ι, (M j).indicator (fun _ ↦ (1 : ℝ)) x • ∑ l : Fin (D j), φ j l x • w j l

/-- Definitional unfolding of `Dynamics.stitchedReconstruction`. -/
lemma stitchedReconstruction_def {X E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι]
    (M : ι → Set X) {D : ι → ℕ} (w : ∀ j, Fin (D j) → E) (φ : ∀ j, Fin (D j) → X → ℝ) :
    stitchedReconstruction M w φ = fun x ↦
      ∑ j : ι, (M j).indicator (fun _ ↦ (1 : ℝ)) x • ∑ l : Fin (D j), φ j l x • w j l :=
  rfl

/-- Pointwise evaluation of `Dynamics.stitchedReconstruction`. -/
@[simp, grind =]
lemma stitchedReconstruction_apply {X E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι]
    (M : ι → Set X) {D : ι → ℕ} (w : ∀ j, Fin (D j) → E) (φ : ∀ j, Fin (D j) → X → ℝ)
    (x : X) :
    stitchedReconstruction M w φ x =
      ∑ j : ι, (M j).indicator (fun _ ↦ (1 : ℝ)) x • ∑ l : Fin (D j), φ j l x • w j l :=
  rfl

/-- On region `M j` of a pairwise disjoint family `M`, `Dynamics.stitchedReconstruction`
collapses to the `j`-th local linear combination. -/
theorem stitchedReconstruction_eq_of_mem {X E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype ι] {M : ι → Set X} (hdisj : Pairwise (Disjoint on M)) {D : ι → ℕ}
    (w : ∀ j, Fin (D j) → E) (φ : ∀ j, Fin (D j) → X → ℝ) {j : ι} {x : X} (hx : x ∈ M j) :
    stitchedReconstruction M w φ x = ∑ l : Fin (D j), φ j l x • w j l := by
  rw [stitchedReconstruction_apply, Finset.sum_eq_single j]
  · simp [hx]
  · intro k _ hkj
    have hnot : x ∉ M k := fun hxk ↦ (hdisj hkj).le_bot ⟨hxk, hx⟩
    simp [hnot]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- Outside `⋃ j, M j`, `Dynamics.stitchedReconstruction` vanishes. -/
theorem stitchedReconstruction_eq_zero_of_notMem_iUnion {X E ι : Type*} [AddCommMonoid E]
    [Module ℝ E] [Fintype ι] (M : ι → Set X) {D : ι → ℕ} (w : ∀ j, Fin (D j) → E)
    (φ : ∀ j, Fin (D j) → X → ℝ) {x : X} (hx : x ∉ ⋃ j, M j) :
    stitchedReconstruction M w φ x = 0 := by
  rw [stitchedReconstruction_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hxj : x ∉ M j := fun h ↦ hx (Set.mem_iUnion.mpr ⟨j, h⟩)
  simp [hxj]

/-- **Exact stitched reconstruction on `⋃ j, M j`.** If the regions `M j` are pairwise disjoint
and each local combination `∑ l, φ j l x • w j l` equals `f x` on `M j`, then
`stitchedReconstruction M w φ x = f x` on `⋃ j, M j`. -/
theorem stitchedReconstruction_eq_on_iUnion {X E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype ι] {M : ι → Set X} (hdisj : Pairwise (Disjoint on M)) {D : ι → ℕ}
    {w : ∀ j, Fin (D j) → E} {φ : ∀ j, Fin (D j) → X → ℝ} {f : X → E}
    (hrec : ∀ j, ∀ x ∈ M j, (∑ l : Fin (D j), φ j l x • w j l) = f x) :
    ∀ x ∈ ⋃ j, M j, stitchedReconstruction M w φ x = f x := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
  rw [stitchedReconstruction_eq_of_mem hdisj w φ hxj, hrec j x hxj]

/-- **$L^2(\mu)$ weak reconstruction error vanishes (`eLpNorm` form).** When `⋃ j, M j` has full
`μ`-measure and exact reconstruction holds on every region `M j`, the `L²` seminorm of the
reconstruction residual is zero. -/
theorem eLpNorm_sub_stitchedReconstruction_eq_zero {X E ι : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {M : ι → Set X} (hdisj : Pairwise (Disjoint on M)) {D : ι → ℕ}
    {w : ∀ j, Fin (D j) → E} {φ : ∀ j, Fin (D j) → X → ℝ} {f : X → E}
    (hrec : ∀ j, ∀ x ∈ M j, (∑ l : Fin (D j), φ j l x • w j l) = f x)
    (hμ : μ (⋃ j, M j)ᶜ = 0) :
    MeasureTheory.eLpNorm (fun x ↦ f x - stitchedReconstruction M w φ x) 2 μ = 0 := by
  have hae : (fun x ↦ f x - stitchedReconstruction M w φ x) =ᵐ[μ] 0 := by
    filter_upwards [mem_ae_iff.mpr hμ] with x hx
    rw [Pi.zero_apply, stitchedReconstruction_eq_on_iUnion hdisj hrec x hx, sub_self]
  rw [MeasureTheory.eLpNorm_congr_ae hae, MeasureTheory.eLpNorm_zero]

/-- **$L^2(\mu)$ weak reconstruction error vanishes (Bochner integral form).** When `⋃ j, M j`
has full `μ`-measure and exact reconstruction holds on every region `M j`, the squared $L^2(\mu)$
residual integral is zero. -/
theorem integral_norm_sq_sub_stitchedReconstruction_eq_zero {X E ι : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {M : ι → Set X} (hdisj : Pairwise (Disjoint on M)) {D : ι → ℕ}
    {w : ∀ j, Fin (D j) → E} {φ : ∀ j, Fin (D j) → X → ℝ} {f : X → E}
    (hrec : ∀ j, ∀ x ∈ M j, (∑ l : Fin (D j), φ j l x • w j l) = f x)
    (hμ : μ (⋃ j, M j)ᶜ = 0) :
    ∫ x, ‖f x - stitchedReconstruction M w φ x‖ ^ 2 ∂μ = 0 := by
  have hae : (fun x ↦ ‖f x - stitchedReconstruction M w φ x‖ ^ 2) =ᵐ[μ] 0 := by
    filter_upwards [mem_ae_iff.mpr hμ] with x hx
    rw [Pi.zero_apply, stitchedReconstruction_eq_on_iUnion hdisj hrec x hx, sub_self, norm_zero,
      zero_pow two_ne_zero]
  rw [MeasureTheory.integral_congr_ae hae]
  simp

/-- Unconditional `ℝ≥0∞` Lebesgue integral decomposition of the squared residual of
`Dynamics.stitchedReconstruction` over a measurable pairwise disjoint full-measure partition. -/
theorem lintegral_enorm_sq_sub_stitchedReconstruction_eq_sum {X E ι : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {M : ι → Set X} (hdisj : Pairwise (Disjoint on M)) (hm : ∀ j, MeasurableSet (M j))
    {D : ι → ℕ} (w : ∀ j, Fin (D j) → E) (φ : ∀ j, Fin (D j) → X → ℝ) (f : X → E)
    (hμ : μ (⋃ j, M j)ᶜ = 0) :
    ∫⁻ x, (‖f x - stitchedReconstruction M w φ x‖ₑ : ℝ≥0∞) ^ 2 ∂μ =
      ∑ j : ι, ∫⁻ x in M j, (‖f x - ∑ l : Fin (D j), φ j l x • w j l‖ₑ : ℝ≥0∞) ^ 2 ∂μ := by
  have hrest : μ.restrict (⋃ j, M j) = μ :=
    MeasureTheory.Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hμ)
  calc ∫⁻ x, (‖f x - stitchedReconstruction M w φ x‖ₑ : ℝ≥0∞) ^ 2 ∂μ
      = ∫⁻ x in ⋃ j, M j, (‖f x - stitchedReconstruction M w φ x‖ₑ : ℝ≥0∞) ^ 2 ∂μ := by
          rw [hrest]
    _ = ∫⁻ x in ⋃ j ∈ Finset.univ, M j,
          (‖f x - stitchedReconstruction M w φ x‖ₑ : ℝ≥0∞) ^ 2 ∂μ := by
          simp
    _ = ∑ j : ι, ∫⁻ x in M j, (‖f x - stitchedReconstruction M w φ x‖ₑ : ℝ≥0∞) ^ 2 ∂μ :=
          MeasureTheory.lintegral_biUnion_finset
            (fun i _ j _ hij ↦ hdisj hij) (fun j _ ↦ hm j) _
    _ = ∑ j : ι, ∫⁻ x in M j,
          (‖f x - ∑ l : Fin (D j), φ j l x • w j l‖ₑ : ℝ≥0∞) ^ 2 ∂μ := by
          refine Finset.sum_congr rfl fun j _ ↦
            MeasureTheory.setLIntegral_congr_fun (hm j) fun x hx ↦ ?_
          rw [stitchedReconstruction_eq_of_mem hdisj w φ hx]

/-- **Piecewise $L^2(\mu)$ reconstruction error decomposition.** Under pairwise disjointness,
measurability of the regions `M j`, full measure `μ (⋃ j, M j)ᶜ = 0`, and local square
integrability on each `M j` (guarding against Bochner integral totalized-zero defaults), the total
squared error decomposes as the sum of regional squared errors. -/
theorem integral_norm_sq_sub_stitchedReconstruction_eq_sum {X E ι : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {M : ι → Set X} (hdisj : Pairwise (Disjoint on M)) (hm : ∀ j, MeasurableSet (M j))
    {D : ι → ℕ} (w : ∀ j, Fin (D j) → E) (φ : ∀ j, Fin (D j) → X → ℝ) (f : X → E)
    (hμ : μ (⋃ j, M j)ᶜ = 0)
    (hint : ∀ j, MeasureTheory.IntegrableOn
      (fun x ↦ ‖f x - ∑ l : Fin (D j), φ j l x • w j l‖ ^ 2) (M j) μ) :
    ∫ x, ‖f x - stitchedReconstruction M w φ x‖ ^ 2 ∂μ =
      ∑ j : ι, ∫ x in M j, ‖f x - ∑ l : Fin (D j), φ j l x • w j l‖ ^ 2 ∂μ := by
  have hEqOn : ∀ j : ι, Set.EqOn
      (fun x ↦ ‖f x - stitchedReconstruction M w φ x‖ ^ 2)
      (fun x ↦ ‖f x - ∑ l : Fin (D j), φ j l x • w j l‖ ^ 2) (M j) := fun j x hx ↦ by
    dsimp only
    rw [stitchedReconstruction_eq_of_mem hdisj w φ hx]
  have hint' : ∀ j, MeasureTheory.IntegrableOn
      (fun x ↦ ‖f x - stitchedReconstruction M w φ x‖ ^ 2) (M j) μ := fun j ↦
    (hint j).congr_fun (fun x hx ↦ (hEqOn j hx).symm) (hm j)
  have hae : ∀ᵐ x ∂μ, x ∈ ⋃ j, M j := mem_ae_iff.mpr hμ
  rw [MeasureTheory.integral_eq_setIntegral hae,
    MeasureTheory.integral_iUnion_fintype hm hdisj hint']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact MeasureTheory.setIntegral_congr_fun (hm j) fun x hx ↦ hEqOn j hx

/-- Version of `Dynamics.integral_norm_sq_sub_stitchedReconstruction_eq_sum` assuming regional
`MemLp ... 2` hypotheses. -/
theorem integral_norm_sq_sub_stitchedReconstruction_eq_sum_of_memLp {X E ι : Type*}
    [MeasurableSpace X] {μ : MeasureTheory.Measure X} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {M : ι → Set X} (hdisj : Pairwise (Disjoint on M))
    (hm : ∀ j, MeasurableSet (M j)) {D : ι → ℕ} (w : ∀ j, Fin (D j) → E)
    (φ : ∀ j, Fin (D j) → X → ℝ) (f : X → E) (hμ : μ (⋃ j, M j)ᶜ = 0)
    (hmem : ∀ j, MeasureTheory.MemLp
      (fun x ↦ f x - ∑ l : Fin (D j), φ j l x • w j l) 2 (μ.restrict (M j))) :
    ∫ x, ‖f x - stitchedReconstruction M w φ x‖ ^ 2 ∂μ =
      ∑ j : ι, ∫ x in M j, ‖f x - ∑ l : Fin (D j), φ j l x • w j l‖ ^ 2 ∂μ :=
  integral_norm_sq_sub_stitchedReconstruction_eq_sum hdisj hm w φ f hμ fun j ↦
    (MeasureTheory.memLp_two_iff_integrable_sq_norm (hmem j).aestronglyMeasurable).mp (hmem j)

end PiecewiseStitching

/-! ### 3. $\Gamma$-equivariant maps, flows, and equivariant Koopman decomposition -/

section EquivariantDynamics

/-- Equivariant maps carry forward-invariant sets to forward-invariant `γ`-images. -/
theorem IsEquivariant.mapsTo_smul_image {Γ X : Type*} [SMul Γ X] {F : X → X}
    (hF : IsEquivariant Γ F) {M : Set X} (hM : Set.MapsTo F M M) (γ : Γ) :
    Set.MapsTo F ((γ • ·) '' M) ((γ • ·) '' M) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨F x, hM hx, (hF γ x).symm⟩

/-- For a group action, forward invariance of `(γ • ·) '' M` under a `Γ`-equivariant map pulls
back to forward invariance of `M`. -/
theorem IsEquivariant.mapsTo_of_mapsTo_smul_image {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {F : X → X} (hF : IsEquivariant Γ F) {M : Set X} (γ : Γ)
    (hM : Set.MapsTo F ((γ • ·) '' M) ((γ • ·) '' M)) : Set.MapsTo F M M := by
  intro x hx
  have hmem : F (γ • x) ∈ (γ • ·) '' M := hM ⟨x, hx, rfl⟩
  rw [hF γ x] at hmem
  rcases hmem with ⟨z, hz, hzx⟩
  have hEq : z = F x := by simpa [inv_smul_smul] using congrArg (γ⁻¹ • ·) hzx
  exact hEq ▸ hz

/-- A continuous flow `φ : Flow ℝ X` is **$\Gamma$-equivariant** if `φ t (γ • x) = γ • φ t x`
for all `γ : Γ`, `t : ℝ`, and `x : X`. -/
def IsFlowEquivariant (Γ : Type*) {X : Type*} [TopologicalSpace X] [SMul Γ X]
    (φ : Flow ℝ X) : Prop :=
  ∀ γ : Γ, ∀ t : ℝ, ∀ x : X, φ t (γ • x) = γ • φ t x

/-- Definitional unfolding of `Dynamics.IsFlowEquivariant`. -/
lemma isFlowEquivariant_def (Γ : Type*) {X : Type*} [TopologicalSpace X] [SMul Γ X]
    (φ : Flow ℝ X) :
    IsFlowEquivariant Γ φ = ∀ γ : Γ, ∀ t : ℝ, ∀ x : X, φ t (γ • x) = γ • φ t x :=
  rfl

/-- Logical characterization of `Dynamics.IsFlowEquivariant`. -/
@[simp, grind =]
lemma isFlowEquivariant_iff {Γ X : Type*} [TopologicalSpace X] [SMul Γ X] {φ : Flow ℝ X} :
    IsFlowEquivariant Γ φ ↔ ∀ γ : Γ, ∀ t : ℝ, ∀ x : X, φ t (γ • x) = γ • φ t x :=
  Iff.rfl

/-- Each time-`t` map of a `Γ`-equivariant flow is a `Γ`-equivariant map. -/
lemma IsFlowEquivariant.isEquivariant {Γ X : Type*} [TopologicalSpace X] [SMul Γ X]
    {φ : Flow ℝ X} (hφ : IsFlowEquivariant Γ φ) (t : ℝ) : IsEquivariant Γ (φ t) :=
  fun γ x ↦ hφ γ t x

/-- Flow equivariance is equivalent to equivariance of every time-`t` map. -/
theorem isFlowEquivariant_iff_isEquivariant {Γ X : Type*} [TopologicalSpace X] [SMul Γ X]
    {φ : Flow ℝ X} : IsFlowEquivariant Γ φ ↔ ∀ t : ℝ, IsEquivariant Γ (φ t) :=
  ⟨fun h t ↦ h.isEquivariant t, fun h γ t x ↦ h t γ x⟩

/-- Flow equivariance carries `IsInvariant φ M` to `IsInvariant φ ((γ • ·) '' M)`. -/
theorem IsFlowEquivariant.isInvariant_smul_image {Γ X : Type*} [TopologicalSpace X] [SMul Γ X]
    {φ : Flow ℝ X} (hφ : IsFlowEquivariant Γ φ) {M : Set X} (hM : IsInvariant φ M) (γ : Γ) :
    IsInvariant φ ((γ • ·) '' M) :=
  fun t ↦ (hφ.isEquivariant t).mapsTo_smul_image (hM t) γ

/-- If `F` is `Γ`-equivariant and `x : ℝ → E` solves `x' = F ∘ x` at `t`, then `s ↦ γ • x s`
has derivative `F (γ • x t)` at `t`. -/
theorem hasDerivAt_smul_of_isEquivariant {Γ E : Type*} [Monoid Γ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [DistribMulAction Γ E] [SMulCommClass ℝ Γ E] [ContinuousConstSMul Γ E]
    {F : E → E} (hF : IsEquivariant Γ F) {x : ℝ → E} {t : ℝ}
    (hx : HasDerivAt x (F (x t)) t) (γ : Γ) :
    HasDerivAt (fun s ↦ γ • x s) (F (γ • x t)) t := by
  rw [hF γ (x t)]
  exact hx.const_smul γ

/-- **Equivariance of Lipschitz ODE flows.** The flow `TauCeti.flowOfLipschitz F hv` generated by
a globally Lipschitz `Γ`-equivariant vector field `F` commutes with the action of `Γ`. -/
theorem flowOfLipschitz_smul {Γ E : Type*} [Monoid Γ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [DistribMulAction Γ E] [SMulCommClass ℝ Γ E] [ContinuousConstSMul Γ E]
    {F : E → E} {K : ℝ≥0} (hv : LipschitzWith K F) (hF : IsEquivariant Γ F)
    (t : ℝ) (γ : Γ) (x : E) :
    TauCeti.flowOfLipschitz F hv t (γ • x) = γ • TauCeti.flowOfLipschitz F hv t x := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun τ ↦ γ • TauCeti.flowOfLipschitz F hv τ x)
        (F (γ • TauCeti.flowOfLipschitz F hv s x)) s :=
    fun s ↦ hasDerivAt_smul_of_isEquivariant hF
      (TauCeti.hasDerivAt_flowOfLipschitz hv x s) γ
  have heq := TauCeti.eq_flowOfLipschitz hv hderiv t
  rw [Flow.map_zero_apply] at heq
  exact heq.symm

/-- `TauCeti.flowOfLipschitz F hv` is a `Γ`-equivariant flow whenever `F` is a `Γ`-equivariant
Lipschitz vector field. -/
theorem isFlowEquivariant_flowOfLipschitz {Γ E : Type*} [Monoid Γ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [DistribMulAction Γ E] [SMulCommClass ℝ Γ E]
    [ContinuousConstSMul Γ E] {F : E → E} {K : ℝ≥0} (hv : LipschitzWith K F)
    (hF : IsEquivariant Γ F) :
    IsFlowEquivariant Γ (TauCeti.flowOfLipschitz F hv) :=
  fun γ t x ↦ flowOfLipschitz_smul hv hF t γ x

private lemma inv_smul_mem_iff_mem_image {Γ E ι : Type*} [Group Γ] [MulAction Γ E]
    {M : ι → Set E} {M₁ : Set E} {γ : ι → Γ} (hM : ∀ j, M j = (γ j • ·) '' M₁)
    (j : ι) (x : E) :
    (γ j)⁻¹ • x ∈ M₁ ↔ x ∈ M j := by
  rw [hM j]
  refine ⟨fun h ↦ ⟨(γ j)⁻¹ • x, h, smul_inv_smul (γ j) x⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  simpa [inv_smul_smul] using hy

private lemma exists_unique_indicator_eq_of_mem_iUnion {Γ E ι : Type*} [Group Γ] [MulAction Γ E]
    {M : ι → Set E} (hdisj : Pairwise (Disjoint on M)) {M₁ : Set E} {γ : ι → Γ}
    (hM : ∀ j, M j = (γ j • ·) '' M₁) {x : E} (hx : x ∈ ⋃ j, M j) :
    ∃ j₀ : ι, x ∈ M j₀ ∧
      M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ j₀)⁻¹ • x) = 1 ∧
      ∀ k : ι, k ≠ j₀ → M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ k)⁻¹ • x) = 0 := by
  rcases Set.mem_iUnion.mp hx with ⟨j₀, hxj₀⟩
  refine ⟨j₀, hxj₀, ?_, ?_⟩
  · exact Set.indicator_of_mem ((inv_smul_mem_iff_mem_image hM j₀ x).mpr hxj₀) _
  · intro k hkj₀
    have hnot : x ∉ M k := fun hxk ↦ (hdisj hkj₀).le_bot ⟨hxk, hxj₀⟩
    exact Set.indicator_of_notMem (mt (inv_smul_mem_iff_mem_image hM k x).mp hnot) _

private lemma sum_indicator_smul_eq {ι E : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι]
    {j₀ : ι} {r : ι → ℝ} (hr₁ : r j₀ = 1) (hr₀ : ∀ k, k ≠ j₀ → r k = 0) (f : ι → E) :
    (∑ j : ι, r j • f j) = f j₀ := by
  rw [Finset.sum_eq_single j₀]
  · rw [hr₁, one_smul]
  · intro k _ hkj₀; rw [hr₀ k hkj₀, zero_smul]
  · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim

/-- On `⋃ j, M j`, the nested pullback sum formula (Formula 1) simplifies to the single-sum
equivariant Koopman formula (Formula 2). -/
theorem equivariant_koopman_pullback_sum_eq {Γ E ι : Type*} [Group Γ] [AddCommGroup E]
    [Module ℝ E] [DistribMulAction Γ E] [Fintype ι] {M : ι → Set E}
    (hdisj : Pairwise (Disjoint on M)) {M₁ : Set E} {γ : ι → Γ}
    (hM : ∀ j, M j = (γ j • ·) '' M₁) {D : ℕ} (Φ : E → Fin D → ℝ)
    (K : Matrix (Fin D) (Fin D) ℝ) (C : (Fin D → ℝ) →ₗ[ℝ] E) (l : ℕ) {x : E}
    (hx : x ∈ ⋃ j, M j) :
    (∑ j : ι, (M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ j)⁻¹ • x)) •
      (γ j • C ((K ^ l).mulVec
        (Φ (∑ k : ι, (M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ k)⁻¹ • x)) • ((γ k)⁻¹ • x)))))) =
      ∑ j : ι, (M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ j)⁻¹ • x)) •
        (γ j • C ((K ^ l).mulVec (Φ ((γ j)⁻¹ • x)))) := by
  obtain ⟨j₀, _, hj₀1, hother⟩ := exists_unique_indicator_eq_of_mem_iUnion hdisj hM hx
  have hinner :
      ∑ k : ι, (M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ k)⁻¹ • x)) • ((γ k)⁻¹ • x) =
        (γ j₀)⁻¹ • x :=
    sum_indicator_smul_eq (r := fun k ↦ M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ k)⁻¹ • x))
      hj₀1 hother (fun k ↦ (γ k)⁻¹ • x)
  rw [hinner,
    sum_indicator_smul_eq (r := fun j ↦ M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ j)⁻¹ • x))
      hj₀1 hother (fun j ↦ γ j • C ((K ^ l).mulVec (Φ ((γ j₀)⁻¹ • x)))),
    sum_indicator_smul_eq (r := fun j ↦ M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ j)⁻¹ • x))
      hj₀1 hother (fun j ↦ γ j • C ((K ^ l).mulVec (Φ ((γ j)⁻¹ • x))))]

/-- **Equivariant Koopman orbit reconstruction (Formula 2) on `⋃ j, M j`.** Given a
`Γ`-equivariant map `F`, pairwise disjoint forward-invariant orbit regions `M j = (γ j • ·) '' M₁`,
and a finite-dimensional Koopman-invariant linear reconstruction `(Φ, K, C)` on the fundamental
region `M₁`, every iterate `F^[l] x` on `⋃ j, M j` is reconstructed by pulling back to `M₁`,
propagating by `K ^ l`, reconstructing via `C`, and pushing forward by `γ j`. -/
theorem equivariant_koopman_iterate_eq_of_mem {Γ E ι : Type*} [Group Γ] [AddCommGroup E]
    [Module ℝ E] [DistribMulAction Γ E] [Fintype ι] {F : E → E} (hF : IsEquivariant Γ F)
    {M : ι → Set E} (hdisj : Pairwise (Disjoint on M)) (hmaps : ∀ j, Set.MapsTo F (M j) (M j))
    {M₁ : Set E} {γ : ι → Γ} (hM : ∀ j, M j = (γ j • ·) '' M₁) {D : ℕ} {Φ : E → Fin D → ℝ}
    {K : Matrix (Fin D) (Fin D) ℝ} {C : (Fin D → ℝ) →ₗ[ℝ] E}
    (hΦ : IsKoopmanInvariantOn F M₁ Φ K) (hC : IsLinearlyReconstructedOn M₁ id Φ C) :
    ∀ x ∈ ⋃ j, M j, ∀ l : ℕ,
      F^[l] x =
        ∑ j : ι, (M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ j)⁻¹ • x)) •
          (γ j • C ((K ^ l).mulVec (Φ ((γ j)⁻¹ • x)))) := by
  intro x hx l
  obtain ⟨j₀, hxj₀, hj₀1, hother⟩ := exists_unique_indicator_eq_of_mem_iUnion hdisj hM hx
  have hM₁_maps : Set.MapsTo F M₁ M₁ :=
    hF.mapsTo_of_mapsTo_smul_image (γ j₀) (by simpa only [← hM j₀] using hmaps j₀)
  have hy : (γ j₀)⁻¹ • x ∈ M₁ := (inv_smul_mem_iff_mem_image hM j₀ x).mpr hxj₀
  have hstep : F^[l] x = γ j₀ • C ((K ^ l).mulVec (Φ ((γ j₀)⁻¹ • x))) := by
    calc F^[l] x = F^[l] (γ j₀ • ((γ j₀)⁻¹ • x)) := by rw [smul_inv_smul]
      _ = γ j₀ • F^[l] ((γ j₀)⁻¹ • x) := hF.iterate l (γ j₀) ((γ j₀)⁻¹ • x)
      _ = γ j₀ • C ((K ^ l).mulVec (Φ ((γ j₀)⁻¹ • x))) := by
            rw [hΦ.iterate_reconstruct hM₁_maps hC l ((γ j₀)⁻¹ • x) hy]
  rw [sum_indicator_smul_eq (r := fun j ↦ M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ j)⁻¹ • x))
    hj₀1 hother (fun j ↦ γ j • C ((K ^ l).mulVec (Φ ((γ j)⁻¹ • x)))), hstep]

/-- **Equivariant Koopman orbit reconstruction (Formula 1, nested pullback sum) on `⋃ j, M j`.** -/
theorem equivariant_koopman_iterate_pullback_eq_of_mem {Γ E ι : Type*} [Group Γ] [AddCommGroup E]
    [Module ℝ E] [DistribMulAction Γ E] [Fintype ι] {F : E → E} (hF : IsEquivariant Γ F)
    {M : ι → Set E} (hdisj : Pairwise (Disjoint on M)) (hmaps : ∀ j, Set.MapsTo F (M j) (M j))
    {M₁ : Set E} {γ : ι → Γ} (hM : ∀ j, M j = (γ j • ·) '' M₁) {D : ℕ} {Φ : E → Fin D → ℝ}
    {K : Matrix (Fin D) (Fin D) ℝ} {C : (Fin D → ℝ) →ₗ[ℝ] E}
    (hΦ : IsKoopmanInvariantOn F M₁ Φ K) (hC : IsLinearlyReconstructedOn M₁ id Φ C) :
    ∀ x ∈ ⋃ j, M j, ∀ l : ℕ,
      F^[l] x =
        ∑ j : ι, (M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ j)⁻¹ • x)) •
          (γ j • C ((K ^ l).mulVec (Φ (∑ k : ι,
            (M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ k)⁻¹ • x)) • ((γ k)⁻¹ • x))))) := by
  intro x hx l
  rw [equivariant_koopman_pullback_sum_eq hdisj hM Φ K C l hx]
  exact equivariant_koopman_iterate_eq_of_mem hF hdisj hmaps hM hΦ hC x hx l

/-- Almost-everywhere equivariant Koopman orbit reconstruction (Formula 2) when `⋃ j, M j` has
full `μ`-measure. -/
theorem equivariant_koopman_iterate_ae_eq {Γ E ι : Type*} [Group Γ] [AddCommGroup E] [Module ℝ E]
    [DistribMulAction Γ E] [Fintype ι] [MeasurableSpace E] {μ : MeasureTheory.Measure E}
    {F : E → E} (hF : IsEquivariant Γ F) {M : ι → Set E} (hdisj : Pairwise (Disjoint on M))
    (hmaps : ∀ j, Set.MapsTo F (M j) (M j)) {M₁ : Set E} {γ : ι → Γ}
    (hM : ∀ j, M j = (γ j • ·) '' M₁) {D : ℕ} {Φ : E → Fin D → ℝ}
    {K : Matrix (Fin D) (Fin D) ℝ} {C : (Fin D → ℝ) →ₗ[ℝ] E}
    (hΦ : IsKoopmanInvariantOn F M₁ Φ K) (hC : IsLinearlyReconstructedOn M₁ id Φ C)
    (hμ : μ (⋃ j, M j)ᶜ = 0) (l : ℕ) :
    (fun x ↦ F^[l] x) =ᵐ[μ] fun x ↦
      ∑ j : ι, (M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ j)⁻¹ • x)) •
        (γ j • C ((K ^ l).mulVec (Φ ((γ j)⁻¹ • x)))) := by
  filter_upwards [mem_ae_iff.mpr hμ] with x hx
  exact equivariant_koopman_iterate_eq_of_mem hF hdisj hmaps hM hΦ hC x hx l

/-- Almost-everywhere equivariant Koopman orbit reconstruction (Formula 1, nested pullback sum)
when `⋃ j, M j` has full `μ`-measure. -/
theorem equivariant_koopman_iterate_pullback_ae_eq {Γ E ι : Type*} [Group Γ] [AddCommGroup E]
    [Module ℝ E] [DistribMulAction Γ E] [Fintype ι] [MeasurableSpace E]
    {μ : MeasureTheory.Measure E} {F : E → E} (hF : IsEquivariant Γ F) {M : ι → Set E}
    (hdisj : Pairwise (Disjoint on M)) (hmaps : ∀ j, Set.MapsTo F (M j) (M j)) {M₁ : Set E}
    {γ : ι → Γ} (hM : ∀ j, M j = (γ j • ·) '' M₁) {D : ℕ} {Φ : E → Fin D → ℝ}
    {K : Matrix (Fin D) (Fin D) ℝ} {C : (Fin D → ℝ) →ₗ[ℝ] E}
    (hΦ : IsKoopmanInvariantOn F M₁ Φ K) (hC : IsLinearlyReconstructedOn M₁ id Φ C)
    (hμ : μ (⋃ j, M j)ᶜ = 0) (l : ℕ) :
    (fun x ↦ F^[l] x) =ᵐ[μ] fun x ↦
      ∑ j : ι, (M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ j)⁻¹ • x)) •
        (γ j • C ((K ^ l).mulVec (Φ (∑ k : ι,
          (M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ k)⁻¹ • x)) • ((γ k)⁻¹ • x))))) := by
  filter_upwards [mem_ae_iff.mpr hμ] with x hx
  exact equivariant_koopman_iterate_pullback_eq_of_mem hF hdisj hmaps hM hΦ hC x hx l

/-- **Algebraic dimension-reduction identity.** Whenever `ρ j : (Fin D → ℝ) →ₗ[ℝ] (Fin D → ℝ)`
intertwines the `γ j`-action with `C ∘ (K ^ l).mulVec`, Formula 2 factors through a single
evaluation of `C ∘ (K ^ l).mulVec` on the `ρ j`-weighted observable sum. -/
theorem equivariant_koopman_reduced_sum_eq {Γ E ι : Type*} [Group Γ] [AddCommGroup E]
    [Module ℝ E] [DistribMulAction Γ E] [Fintype ι] (M₁ : Set E) (γ : ι → Γ) {D : ℕ}
    (Φ : E → Fin D → ℝ) (K : Matrix (Fin D) (Fin D) ℝ) (C : (Fin D → ℝ) →ₗ[ℝ] E)
    (ρ : ι → ((Fin D → ℝ) →ₗ[ℝ] (Fin D → ℝ)))
    (hρ : ∀ j l v, γ j • C ((K ^ l).mulVec v) = C ((K ^ l).mulVec (ρ j v)))
    (l : ℕ) (x : E) :
    (∑ j : ι, (M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ j)⁻¹ • x)) •
      (γ j • C ((K ^ l).mulVec (Φ ((γ j)⁻¹ • x))))) =
      C ((K ^ l).mulVec (∑ j : ι,
        (M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ j)⁻¹ • x)) • ρ j (Φ ((γ j)⁻¹ • x)))) := by
  have hterm : ∀ j : ι,
      (M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ j)⁻¹ • x)) •
        (γ j • C ((K ^ l).mulVec (Φ ((γ j)⁻¹ • x)))) =
      (C.comp (Matrix.mulVecLin (K ^ l)))
        ((M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ j)⁻¹ • x)) • ρ j (Φ ((γ j)⁻¹ • x))) := by
    intro j
    rw [hρ j l (Φ ((γ j)⁻¹ • x)), LinearMap.comp_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_smul, map_smul]
  simp_rw [hterm]
  rw [← map_sum, LinearMap.comp_apply, Matrix.mulVecLin_apply]

/-- **Equivariant Koopman dimension-reduction theorem on `⋃ j, M j`.** Under the intertwining
condition `γ j • C ((K ^ l).mulVec v) = C ((K ^ l).mulVec (ρ j v))`, every iterate `F^[l] x` on
`⋃ j, M j` is reconstructed using the single matrix power `K ^ l` and decoder `C` of dimension `D`
rather than `|ι| · D`. -/
theorem equivariant_koopman_iterate_reduced_eq_of_mem {Γ E ι : Type*} [Group Γ] [AddCommGroup E]
    [Module ℝ E] [DistribMulAction Γ E] [Fintype ι] {F : E → E} (hF : IsEquivariant Γ F)
    {M : ι → Set E} (hdisj : Pairwise (Disjoint on M)) (hmaps : ∀ j, Set.MapsTo F (M j) (M j))
    {M₁ : Set E} {γ : ι → Γ} (hM : ∀ j, M j = (γ j • ·) '' M₁) {D : ℕ} {Φ : E → Fin D → ℝ}
    {K : Matrix (Fin D) (Fin D) ℝ} {C : (Fin D → ℝ) →ₗ[ℝ] E}
    (hΦ : IsKoopmanInvariantOn F M₁ Φ K) (hC : IsLinearlyReconstructedOn M₁ id Φ C)
    (ρ : ι → ((Fin D → ℝ) →ₗ[ℝ] (Fin D → ℝ)))
    (hρ : ∀ j l v, γ j • C ((K ^ l).mulVec v) = C ((K ^ l).mulVec (ρ j v))) :
    ∀ x ∈ ⋃ j, M j, ∀ l : ℕ,
      F^[l] x =
        C ((K ^ l).mulVec (∑ j : ι,
          (M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ j)⁻¹ • x)) • ρ j (Φ ((γ j)⁻¹ • x)))) := by
  intro x hx l
  rw [equivariant_koopman_iterate_eq_of_mem hF hdisj hmaps hM hΦ hC x hx l]
  exact equivariant_koopman_reduced_sum_eq M₁ γ Φ K C ρ hρ l x

/-- Almost-everywhere equivariant Koopman dimension-reduction theorem when `⋃ j, M j` has full
`μ`-measure. -/
theorem equivariant_koopman_iterate_reduced_ae_eq {Γ E ι : Type*} [Group Γ] [AddCommGroup E]
    [Module ℝ E] [DistribMulAction Γ E] [Fintype ι] [MeasurableSpace E]
    {μ : MeasureTheory.Measure E} {F : E → E} (hF : IsEquivariant Γ F) {M : ι → Set E}
    (hdisj : Pairwise (Disjoint on M)) (hmaps : ∀ j, Set.MapsTo F (M j) (M j)) {M₁ : Set E}
    {γ : ι → Γ} (hM : ∀ j, M j = (γ j • ·) '' M₁) {D : ℕ} {Φ : E → Fin D → ℝ}
    {K : Matrix (Fin D) (Fin D) ℝ} {C : (Fin D → ℝ) →ₗ[ℝ] E}
    (hΦ : IsKoopmanInvariantOn F M₁ Φ K) (hC : IsLinearlyReconstructedOn M₁ id Φ C)
    (ρ : ι → ((Fin D → ℝ) →ₗ[ℝ] (Fin D → ℝ)))
    (hρ : ∀ j l v, γ j • C ((K ^ l).mulVec v) = C ((K ^ l).mulVec (ρ j v)))
    (hμ : μ (⋃ j, M j)ᶜ = 0) (l : ℕ) :
    (fun x ↦ F^[l] x) =ᵐ[μ] fun x ↦
      C ((K ^ l).mulVec (∑ j : ι,
        (M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ j)⁻¹ • x)) • ρ j (Φ ((γ j)⁻¹ • x)))) := by
  filter_upwards [mem_ae_iff.mpr hμ] with x hx
  exact equivariant_koopman_iterate_reduced_eq_of_mem hF hdisj hmaps hM hΦ hC ρ hρ x hx l

/-- **Scalar-action specialization on `⋃ j, M j`.** When each `γ j` acts on `E` via multiplication
by a real scalar `c j : ℝ`, choosing `ρ j = c j • LinearMap.id` automatically satisfies the
intertwining condition and reduces `F^[l] x` to a single `D`-dimensional Koopman propagation. -/
theorem equivariant_koopman_iterate_scalar_eq_of_mem {Γ E ι : Type*} [Group Γ] [AddCommGroup E]
    [Module ℝ E] [DistribMulAction Γ E] [Fintype ι] {F : E → E} (hF : IsEquivariant Γ F)
    {M : ι → Set E} (hdisj : Pairwise (Disjoint on M)) (hmaps : ∀ j, Set.MapsTo F (M j) (M j))
    {M₁ : Set E} {γ : ι → Γ} (hM : ∀ j, M j = (γ j • ·) '' M₁) {D : ℕ} {Φ : E → Fin D → ℝ}
    {K : Matrix (Fin D) (Fin D) ℝ} {C : (Fin D → ℝ) →ₗ[ℝ] E}
    (hΦ : IsKoopmanInvariantOn F M₁ Φ K) (hC : IsLinearlyReconstructedOn M₁ id Φ C)
    (c : ι → ℝ) (hc : ∀ j (y : E), γ j • y = c j • y) :
    ∀ x ∈ ⋃ j, M j, ∀ l : ℕ,
      F^[l] x =
        C ((K ^ l).mulVec (∑ j : ι,
          (M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ j)⁻¹ • x)) •
            (c j • LinearMap.id (R := ℝ)) (Φ ((γ j)⁻¹ • x)))) := by
  refine equivariant_koopman_iterate_reduced_eq_of_mem hF hdisj hmaps hM hΦ hC
    (fun j ↦ c j • LinearMap.id) ?_
  intro j l v
  have hv : (c j • LinearMap.id (R := ℝ)) v = c j • v := rfl
  rw [hc j, hv, ← map_smul]
  congr 1
  exact (Matrix.mulVec_smul (K ^ l) (c j) v).symm

/-- Almost-everywhere scalar-action specialization when `⋃ j, M j` has full `μ`-measure. -/
theorem equivariant_koopman_iterate_scalar_ae_eq {Γ E ι : Type*} [Group Γ] [AddCommGroup E]
    [Module ℝ E] [DistribMulAction Γ E] [Fintype ι] [MeasurableSpace E]
    {μ : MeasureTheory.Measure E} {F : E → E} (hF : IsEquivariant Γ F) {M : ι → Set E}
    (hdisj : Pairwise (Disjoint on M)) (hmaps : ∀ j, Set.MapsTo F (M j) (M j)) {M₁ : Set E}
    {γ : ι → Γ} (hM : ∀ j, M j = (γ j • ·) '' M₁) {D : ℕ} {Φ : E → Fin D → ℝ}
    {K : Matrix (Fin D) (Fin D) ℝ} {C : (Fin D → ℝ) →ₗ[ℝ] E}
    (hΦ : IsKoopmanInvariantOn F M₁ Φ K) (hC : IsLinearlyReconstructedOn M₁ id Φ C)
    (c : ι → ℝ) (hc : ∀ j (y : E), γ j • y = c j • y) (hμ : μ (⋃ j, M j)ᶜ = 0) (l : ℕ) :
    (fun x ↦ F^[l] x) =ᵐ[μ] fun x ↦
      C ((K ^ l).mulVec (∑ j : ι,
        (M₁.indicator (fun _ ↦ (1 : ℝ)) ((γ j)⁻¹ • x)) •
          (c j • LinearMap.id (R := ℝ)) (Φ ((γ j)⁻¹ • x)))) := by
  filter_upwards [mem_ae_iff.mpr hμ] with x hx
  exact equivariant_koopman_iterate_scalar_eq_of_mem hF hdisj hmaps hM hΦ hC c hc x hx l

end EquivariantDynamics

/-! ### 4. Concrete nontrivial witnesses and counterexamples -/

section Witnesses

/-- Sign-flip equivariant piecewise-affine contraction on `ℝ`, given by `x / 2 + 1` on `(0, ∞)`,
`x / 2 - 1` on `(-∞, 0)`, and `0` at `0`. -/
noncomputable def signFlipPiecewiseMap (x : ℝ) : ℝ :=
  if 0 < x then (1 / 2 : ℝ) * x + 1 else if x < 0 then (1 / 2 : ℝ) * x - 1 else 0

private lemma signFlipPiecewiseMap_pos {x : ℝ} (hx : 0 < x) :
    signFlipPiecewiseMap x = (1 / 2 : ℝ) * x + 1 := by
  simp [signFlipPiecewiseMap, hx]

private lemma signFlipPiecewiseMap_neg {x : ℝ} (hx : x < 0) :
    signFlipPiecewiseMap x = (1 / 2 : ℝ) * x - 1 := by
  simp [signFlipPiecewiseMap, hx, hx.not_gt]

private lemma signFlipPiecewiseMap_zero : signFlipPiecewiseMap 0 = 0 := by
  simp [signFlipPiecewiseMap]

private lemma neg_one_units_smul (y : ℝ) : (-1 : ℤˣ) • y = -y := by
  rw [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul]

private lemma isEquivariant_signFlipPiecewiseMap :
    IsEquivariant ℤˣ signFlipPiecewiseMap := by
  intro u x
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [neg_one_units_smul, neg_one_units_smul]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [signFlipPiecewiseMap_neg hx, signFlipPiecewiseMap_pos (neg_pos.mpr hx)]; ring
    · simp [signFlipPiecewiseMap_zero]
    · rw [signFlipPiecewiseMap_pos hx, signFlipPiecewiseMap_neg (neg_lt_zero.mpr hx)]; ring

private lemma signFlip_regions_eq :
    let γ : Fin 2 → ℤˣ := ![1, -1]
    let M : Fin 2 → Set ℝ := fun j ↦ (γ j • ·) '' Set.Ioi (0 : ℝ)
    M 0 = Set.Ioi (0 : ℝ) ∧ M 1 = Set.Iio (0 : ℝ) := by
  intro γ M
  refine ⟨?_, ?_⟩
  · ext x; simp [M, γ]
  · ext x
    simp only [M, γ, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_image, Set.mem_Ioi,
      neg_one_units_smul]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ neg_lt_zero.mpr hy,
      fun hx ↦ ⟨-x, neg_pos.mpr hx, neg_neg x⟩⟩

private lemma signFlip_regions_disjoint :
    let γ : Fin 2 → ℤˣ := ![1, -1]
    let M : Fin 2 → Set ℝ := fun j ↦ (γ j • ·) '' Set.Ioi (0 : ℝ)
    Pairwise (Disjoint on M) := by
  intro γ M i j hij
  obtain ⟨hM0, hM1⟩ := signFlip_regions_eq
  have hM0' : M 0 = Set.Ioi 0 := hM0
  have hM1' : M 1 = Set.Iio 0 := hM1
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · change Disjoint (M 0) (M 1); rw [hM0', hM1']
    exact Set.disjoint_left.mpr fun x hx0 hx1 ↦ lt_asymm hx0 hx1
  · change Disjoint (M 1) (M 0); rw [hM1', hM0']
    exact Set.disjoint_left.mpr fun x hx1 hx0 ↦ lt_asymm hx0 hx1
  · exact (hij rfl).elim

private lemma signFlip_regions_iUnion_compl_volume :
    let γ : Fin 2 → ℤˣ := ![1, -1]
    let M : Fin 2 → Set ℝ := fun j ↦ (γ j • ·) '' Set.Ioi (0 : ℝ)
    MeasureTheory.volume (⋃ j : Fin 2, M j)ᶜ = 0 := by
  intro γ M
  obtain ⟨hM0, hM1⟩ := signFlip_regions_eq
  have hM0' : M 0 = Set.Ioi 0 := hM0
  have hM1' : M 1 = Set.Iio 0 := hM1
  have hU : (⋃ j : Fin 2, M j) = ({0} : Set ℝ)ᶜ := by
    ext x
    simp only [Set.mem_iUnion, Fin.exists_fin_two, Set.mem_compl_iff, Set.mem_singleton_iff]
    rw [hM0', hM1']
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
  rw [hU, compl_compl, Real.volume_singleton]

private lemma signFlip_matrix_diag :
    let K : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1 / 2]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![2, 1]]
    let Λ : Fin 2 → ℝ := ![1, 1 / 2]
    P * P⁻¹ = 1 ∧ P⁻¹ * P = 1 ∧ K = P * Matrix.diagonal Λ * P⁻¹ := by
  intro K P Λ
  let Pinv : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![-2, 1]]
  have hR : P * Pinv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> norm_num [P, Pinv]
  have hL : Pinv * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> norm_num [P, Pinv]
  have hinv : P⁻¹ = Pinv := Matrix.inv_eq_right_inv hR
  refine ⟨hinv ▸ hR, hinv ▸ hL, ?_⟩
  rw [hinv]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> norm_num [K, P, Pinv, Λ]

/-- **Combined nontrivial equivariant Koopman witness on `ℝ`.** For `Dynamics.signFlipPiecewiseMap`,
`(0, ∞)` and `(-∞, 0)` form a `ℤˣ`-orbit partition of `ℝ \ {0}` (full Lebesgue measure), the
two-dimensional observable `Φ x = ![1, x]` is Koopman-invariant and diagonalizable on `(0, ∞)`
with eigenvalues `1, 1/2`, and scalar dimension reduction reconstructs `F^[l] x` both everywhere
on `(-∞, 0) ∪ (0, ∞)` and `volume`-almost everywhere. -/
theorem signFlipPiecewise_equivariant_witness :
    let γ : Fin 2 → ℤˣ := ![1, -1]
    let M : Fin 2 → Set ℝ := fun j ↦ (γ j • ·) '' Set.Ioi (0 : ℝ)
    let Φ : ℝ → Fin 2 → ℝ := fun x ↦ ![1, x]
    let K : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1 / 2]]
    let C : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
    let c : Fin 2 → ℝ := ![1, -1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![2, 1]]
    let Λ : Fin 2 → ℝ := ![1, 1 / 2]
    Nontrivial ℝ ∧
      IsEquivariant ℤˣ signFlipPiecewiseMap ∧
      IsKoopmanInvariantOn signFlipPiecewiseMap (Set.Ioi 0) Φ K ∧
      IsLinearlyReconstructedOn (Set.Ioi 0) id Φ C ∧
      (∀ x ∈ ⋃ j, M j, ∀ l : ℕ,
        signFlipPiecewiseMap^[l] x =
          C ((K ^ l).mulVec (∑ j : Fin 2,
            ((Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) ((γ j)⁻¹ • x)) •
              (c j • LinearMap.id (R := ℝ)) (Φ ((γ j)⁻¹ • x))))) ∧
      (∀ l : ℕ, (fun x ↦ signFlipPiecewiseMap^[l] x) =ᵐ[MeasureTheory.volume] fun x ↦
        C ((K ^ l).mulVec (∑ j : Fin 2,
          ((Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) ((γ j)⁻¹ • x)) •
            (c j • LinearMap.id (R := ℝ)) (Φ ((γ j)⁻¹ • x))))) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), ∀ l : ℕ,
        signFlipPiecewiseMap^[l] x =
          (C.comp (Matrix.mulVecLin P))
            ((Matrix.diagonal (fun i ↦ Λ i ^ l)).mulVec (P⁻¹.mulVec (Φ x)))) := by
  intro γ M Φ K C c P Λ
  have hF := isEquivariant_signFlipPiecewiseMap
  have hdisj := signFlip_regions_disjoint
  have hIoi_maps : Set.MapsTo signFlipPiecewiseMap (Set.Ioi 0) (Set.Ioi 0) := by
    intro x hx; rw [Set.mem_Ioi] at hx ⊢; rw [signFlipPiecewiseMap_pos hx]; linarith
  have hmaps : ∀ j : Fin 2, Set.MapsTo signFlipPiecewiseMap (M j) (M j) := fun j ↦
    hF.mapsTo_smul_image hIoi_maps (γ j)
  have hΦ : IsKoopmanInvariantOn signFlipPiecewiseMap (Set.Ioi 0) Φ K := by
    intro x hx; ext i; fin_cases i
    · simp [Φ, K, signFlipPiecewiseMap_pos hx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [Φ, K, signFlipPiecewiseMap_pos hx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hC : IsLinearlyReconstructedOn (Set.Ioi 0) id Φ C := fun x _ ↦ rfl
  have hc : ∀ j (y : ℝ), γ j • y = c j • y := fun j y ↦ by
    rcases j with ⟨_ | _ | k, hk⟩
    · change γ 0 • y = c 0 • y; simp [γ, c]
    · change γ 1 • y = c 1 • y; simp [γ, c]
    · omega
  have hμ : MeasureTheory.volume (⋃ j : Fin 2, M j)ᶜ = 0 := signFlip_regions_iUnion_compl_volume
  obtain ⟨hP₁, hP₂, hKdiag⟩ := signFlip_matrix_diag
  refine ⟨inferInstance, hF, hΦ, hC,
    equivariant_koopman_iterate_scalar_eq_of_mem hF hdisj hmaps (fun _ ↦ rfl) hΦ hC c hc,
    fun l ↦ equivariant_koopman_iterate_scalar_ae_eq hF hdisj hmaps (fun _ ↦ rfl) hΦ hC c hc hμ l,
    fun x hx l ↦ hΦ.iterate_reconstruct_diagonal hIoi_maps hC hKdiag hP₁ hP₂ l x hx⟩

/-- **Continuous-time equivariant Lipschitz flow and Koopman-invariant subspace witness.**
The linear contraction vector field `x ↦ -(1 / 2) * x` on `ℝ` generates a `ℤˣ`-equivariant flow
via `TauCeti.flowOfLipschitz`, for which `Submodule.span ℝ {id}` is flow Koopman-invariant. -/
theorem linearContraction_flow_equivariant :
    let F : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * x
    have hv : LipschitzWith (1 / 2 : ℝ≥0) F := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.dist_eq, Real.dist_eq]
      change |(-(1 / 2 : ℝ) * x) - (-(1 / 2 : ℝ) * y)| ≤ ((1 / 2 : ℝ≥0) : ℝ) * |x - y|
      rw [show (-(1 / 2 : ℝ) * x) - (-(1 / 2 : ℝ) * y) = -(1 / 2 : ℝ) * (x - y) by ring,
        abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
    Nontrivial ℝ ∧ IsEquivariant ℤˣ F ∧
      IsFlowEquivariant ℤˣ (TauCeti.flowOfLipschitz F hv) ∧
      (∀ t : ℝ, ∀ u : ℤˣ, ∀ x : ℝ,
        TauCeti.flowOfLipschitz F hv t (u • x) = u • TauCeti.flowOfLipschitz F hv t x) ∧
      IsFlowKoopmanInvariantSubspace (TauCeti.flowOfLipschitz F hv) ℝ
        (Submodule.span ℝ ({id} : Set (ℝ → ℝ))) := by
  intro F hv
  have hF : IsEquivariant ℤˣ F := fun u x ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simp only [neg_one_units_smul, F]; ring
  have hflow_eq : ∀ t x : ℝ,
      TauCeti.flowOfLipschitz F hv t x = Real.exp (-(1 / 2 : ℝ) * t) * x := fun t x ↦ by
    have hderiv : ∀ s : ℝ, HasDerivAt (fun τ ↦ Real.exp (-(1 / 2 : ℝ) * τ) * x)
        (F (Real.exp (-(1 / 2 : ℝ) * s) * x)) s := fun s ↦ by
      have hmul : HasDerivAt (fun τ : ℝ ↦ -(1 / 2 : ℝ) * τ) (-(1 / 2 : ℝ)) s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul (-(1 / 2 : ℝ))
      refine (hmul.exp.mul_const x).congr_deriv ?_
      change Real.exp (-(1 / 2 : ℝ) * s) * (-(1 / 2 : ℝ)) * x =
        -(1 / 2 : ℝ) * (Real.exp (-(1 / 2 : ℝ) * s) * x); ring
    have heq := TauCeti.eq_flowOfLipschitz hv hderiv t
    simp only [mul_zero, Real.exp_zero, one_mul] at heq
    exact heq.symm
  refine ⟨inferInstance, hF, isFlowEquivariant_flowOfLipschitz hv hF,
    fun t u x ↦ flowOfLipschitz_smul hv hF t u x, fun t g hg ↦ ?_⟩
  change Dynamics.Semigroup.discreteKoopmanLinearMap ℝ (TauCeti.flowOfLipschitz F hv t) g ∈
    Submodule.span ℝ ({id} : Set (ℝ → ℝ))
  induction hg using Submodule.span_induction with
  | mem y hy =>
    rcases Set.mem_singleton_iff.mp hy with rfl
    have hcomp : Dynamics.Semigroup.discreteKoopmanLinearMap ℝ
        (TauCeti.flowOfLipschitz F hv t) id = Real.exp (-(1 / 2 : ℝ) * t) • (id : ℝ → ℝ) := by
      ext x; rw [Dynamics.Semigroup.discreteKoopmanLinearMap_apply, id_eq, hflow_eq t x,
        Pi.smul_apply, smul_eq_mul, id_eq]
    rw [hcomp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton id))
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ iha ihb => simp only [map_add]; exact Submodule.add_mem _ iha ihb
  | smul c a _ iha => simp only [map_smul]; exact Submodule.smul_mem _ c iha

/-- **Piecewise stitched linear independence and $L^2(\mathrm{Lebesgue})$ reconstruction witness.**
Stitching the local affine basis `[1, id]` across the disjoint regions `Ioi 0` and `Iio 0` yields
a four-element linearly independent family on `ℝ` whose stitched reconstruction recovers
`Dynamics.signFlipPiecewiseMap` with zero `L²` norm and zero squared Bochner integral residual. -/
theorem stitchedAffine_linearIndependent_l2_witness :
    let M : Fin 2 → Set ℝ := ![Set.Ioi 0, Set.Iio 0]
    let D : Fin 2 → ℕ := fun _ ↦ 2
    let φ : ∀ j : Fin 2, Fin (D j) → ℝ → ℝ := fun _ l x ↦ if l = 0 then 1 else x
    let w : ∀ j : Fin 2, Fin (D j) → ℝ := ![![1, 1 / 2], ![-1, 1 / 2]]
    LinearIndependent ℝ (stitchedObservable M φ) ∧
      (∀ x ∈ ⋃ j, M j, stitchedReconstruction M w φ x = signFlipPiecewiseMap x) ∧
      MeasureTheory.eLpNorm (fun x ↦ signFlipPiecewiseMap x - stitchedReconstruction M w φ x)
        2 MeasureTheory.volume = 0 ∧
      ∫ x, ‖signFlipPiecewiseMap x - stitchedReconstruction M w φ x‖ ^ 2
        ∂MeasureTheory.volume = 0 := by
  intro M D φ w
  have hdisj : Pairwise (Disjoint on M) := by
    intro i j hij
    rcases i with ⟨_ | _ | k, hk⟩ <;> rcases j with ⟨_ | _ | m, hm⟩
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun x hx0 hx1 ↦ lt_asymm hx0 hx1
    · omega
    · exact Set.disjoint_left.mpr fun x hx1 hx0 ↦ lt_asymm hx0 hx1
    · exact (hij rfl).elim
    · omega
    · omega
    · omega
    · omega
  have hli : ∀ j : Fin 2, LinearIndependent ℝ (fun l (x : M j) ↦ φ j l x) := by
    intro j
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hpt : ∀ x ∈ M j, c 0 + c 1 * x = 0 := fun x hx ↦ by
      have hx' := congrFun hc ⟨x, hx⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx'
      rw [Fin.sum_univ_two] at hx'
      simpa [φ] using hx'
    rcases j with ⟨_ | _ | k, hk⟩
    · have h1 := hpt 1 (by simp [M]); have h2 := hpt 2 (by simp [M])
      intro l; rcases l with ⟨_ | _ | m, hm⟩
      · change c 0 = 0; linarith
      · change c 1 = 0; linarith
      · dsimp only [D] at hm; omega
    · have h1 := hpt (-1) (by simp [M]); have h2 := hpt (-2) (by simp [M])
      intro l; rcases l with ⟨_ | _ | m, hm⟩
      · change c 0 = 0; linarith
      · change c 1 = 0; linarith
      · dsimp only [D] at hm; omega
    · omega
  have hrec : ∀ j : Fin 2, ∀ x ∈ M j,
      (∑ l : Fin (D j), φ j l x • w j l) = signFlipPiecewiseMap x := by
    intro j x hx
    rcases j with ⟨_ | _ | k, hk⟩
    · have hpos : 0 < x := by simpa [M] using hx
      change (∑ l : Fin 2, φ 0 l x • w 0 l) = signFlipPiecewiseMap x
      rw [Fin.sum_univ_two]
      simp only [φ, w, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, signFlipPiecewiseMap_pos hpos]; ring
    · have hneg : x < 0 := by simpa [M] using hx
      change (∑ l : Fin 2, φ 1 l x • w 1 l) = signFlipPiecewiseMap x
      rw [Fin.sum_univ_two]
      simp only [φ, w, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_one,
        Matrix.cons_val_zero, smul_eq_mul, signFlipPiecewiseMap_neg hneg]; ring
    · omega
  have hμ : MeasureTheory.volume (⋃ j : Fin 2, M j)ᶜ = 0 := by
    have hU : (⋃ j : Fin 2, M j) = ({0} : Set ℝ)ᶜ := by
      ext x
      simp only [Set.mem_iUnion, Fin.exists_fin_two, M, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_Ioi, Set.mem_Iio, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
    rw [hU, compl_compl, Real.volume_singleton]
  exact ⟨linearIndependent_stitchedObservable hdisj hli,
    stitchedReconstruction_eq_on_iUnion hdisj hrec,
    eLpNorm_sub_stitchedReconstruction_eq_zero hdisj hrec hμ,
    integral_norm_sq_sub_stitchedReconstruction_eq_zero hdisj hrec hμ⟩

/-- **Non-equivariant counterexample:** the unit translation `x ↦ x + 1` on `ℝ` is not
`ℤˣ`-equivariant, and neither is its globally `1`-Lipschitz flow. -/
theorem shiftMap_not_isEquivariant :
    let F : ℝ → ℝ := fun x ↦ x + 1
    have hv : LipschitzWith (1 : ℝ≥0) F := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp [F, Real.dist_eq]
    ¬ IsEquivariant ℤˣ F ∧ ¬ IsFlowEquivariant ℤˣ (TauCeti.flowOfLipschitz F hv) := by
  intro F hv
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := h (-1) 0; simp only [neg_one_units_smul, neg_zero, F] at h0; norm_num at h0
  · have hdL : HasDerivAt (fun t : ℝ ↦ TauCeti.flowOfLipschitz F hv t 0) (1 : ℝ) 0 := by
      simpa [F, Flow.map_zero_apply] using TauCeti.hasDerivAt_flowOfLipschitz hv 0 0
    have hdR : HasDerivAt (fun t : ℝ ↦ TauCeti.flowOfLipschitz F hv t 0) (-1 : ℝ) 0 := by
      have hneg := (TauCeti.hasDerivAt_flowOfLipschitz hv 0 0).neg
      have hfun : (fun t : ℝ ↦ -TauCeti.flowOfLipschitz F hv t 0) =
          fun t : ℝ ↦ TauCeti.flowOfLipschitz F hv t 0 := by
        ext t; have ht := h (-1) t 0; simpa [neg_one_units_smul, neg_zero] using ht.symm
      change HasDerivAt (fun t : ℝ ↦ -TauCeti.flowOfLipschitz F hv t 0)
        (-(F (TauCeti.flowOfLipschitz F hv 0 0))) 0 at hneg
      rw [hfun] at hneg
      simpa [F, Flow.map_zero_apply] using hneg
    have h1 := hdL.unique hdR; norm_num at h1

/-- **Non-invariant subspace counterexample:** `Submodule.span ℝ {id}` is not Koopman-invariant
under the nonlinear squaring map `x ↦ x ^ 2` on `ℝ`. -/
theorem squareMap_not_isKoopmanInvariantSubspace :
    ¬ IsKoopmanInvariantSubspace (fun x : ℝ ↦ x ^ 2) ℝ
      (Submodule.span ℝ ({id} : Set (ℝ → ℝ))) := by
  intro hinv
  have hmem : Dynamics.Semigroup.discreteKoopmanOp (fun x : ℝ ↦ x ^ 2) id ∈
      Submodule.span ℝ ({id} : Set (ℝ → ℝ)) :=
    hinv id (Submodule.subset_span (Set.mem_singleton id))
  rw [Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨c, hc⟩
  have h1 := congrFun hc 1; have h2 := congrFun hc 2
  simp only [Dynamics.Semigroup.discreteKoopmanOp_apply, id_eq, Pi.smul_apply, smul_eq_mul] at h1 h2
  linarith

end Witnesses

end Dynamics
