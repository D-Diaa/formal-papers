/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P1.QuotientGroup
public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Smooth Periodic Space $\mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$ and Schauder Bases

This module develops general reusable Schauder-basis predicates and permanence results for locally
convex topological vector spaces, together with the smooth periodic Fréchet space
$\mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}}) = C^\infty(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$
for $\gamma > 1$:

1. **General Schauder-basis API**:
   `PaperLib.LocallyConvex.IsBiorthogonalSystem`,
   `PaperLib.LocallyConvex.IsTopologicallyFree`,
   `PaperLib.LocallyConvex.IsBiorthogonalSystem.isTopologicallyFree`,
   `PaperLib.LocallyConvex.IsUnconditionalSchauderBasis`,
   `PaperLib.LocallyConvex.IsAbsoluteSchauderBasis`, coefficient and coordinate uniqueness,
   transport along continuous linear equivalences (`map_equiv`), nonzero scalar rescalings
   (`rescaled`, `of_map_equiv_rescaled`), strong-dual precomposition equivalences and basis
   transfer (`strongDualPrecompCLE`, `map_strongDual`), and `WithSeminorms` criteria.
2. **Smooth periodic Fréchet space $\mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$**:
   `PaperLib.LocallyConvex.SmoothPosRealQuot γ hγ`, its logarithmic pullback and positive-real
   lift, Euler differential operator $t \partial_t$ (`eulerDeriv`, `eulerDerivCLM`), generating
   seminorms `seminorm γ hγ k`, completeness (`CompleteSpace`), Fréchet structure
   (`IsFrechetSpace ℂ`), and continuous point evaluations `evalCLM`.

## Main definitions

- `PaperLib.LocallyConvex.IsBiorthogonalSystem`,
  `PaperLib.LocallyConvex.IsTopologicallyFree`,
  `PaperLib.LocallyConvex.IsUnconditionalSchauderBasis`,
  `PaperLib.LocallyConvex.IsAbsoluteSchauderBasis`
- `PaperLib.LocallyConvex.strongDualPrecompCLE`
- `PaperLib.LocallyConvex.SmoothPosRealQuot`,
  `PaperLib.LocallyConvex.SmoothPosRealQuot.logPullback`,
  `PaperLib.LocallyConvex.SmoothPosRealQuot.posRealLift`,
  `PaperLib.LocallyConvex.SmoothPosRealQuot.ofPeriodicSmooth`,
  `PaperLib.LocallyConvex.SmoothPosRealQuot.eulerDeriv`,
  `PaperLib.LocallyConvex.SmoothPosRealQuot.eulerDerivCLM`,
  `PaperLib.LocallyConvex.SmoothPosRealQuot.seminorm`,
  `PaperLib.LocallyConvex.SmoothPosRealQuot.evalCLM`

## Main results

- `PaperLib.LocallyConvex.IsBiorthogonalSystem.isTopologicallyFree`,
  `PaperLib.LocallyConvex.IsBiorthogonalSystem.coeff_eq_of_hasSum`,
  `PaperLib.LocallyConvex.IsUnconditionalSchauderBasis.ext_coord`,
  `PaperLib.LocallyConvex.IsUnconditionalSchauderBasis.coord_eq_of_hasSum`
- `PaperLib.LocallyConvex.IsBiorthogonalSystem.map_equiv`,
  `PaperLib.LocallyConvex.IsUnconditionalSchauderBasis.map_equiv`,
  `PaperLib.LocallyConvex.IsAbsoluteSchauderBasis.map_equiv`,
  `PaperLib.LocallyConvex.IsBiorthogonalSystem.rescaled`,
  `PaperLib.LocallyConvex.IsUnconditionalSchauderBasis.rescaled`,
  `PaperLib.LocallyConvex.IsAbsoluteSchauderBasis.rescaled`,
  `PaperLib.LocallyConvex.IsAbsoluteSchauderBasis.of_map_equiv_rescaled`,
  `PaperLib.LocallyConvex.IsUnconditionalSchauderBasis.map_strongDual`,
  `PaperLib.LocallyConvex.IsAbsoluteSchauderBasis.map_strongDual`,
  `PaperLib.LocallyConvex.IsAbsoluteSchauderBasis.of_withSeminorms`
- `PaperLib.LocallyConvex.SmoothPosRealQuot.withSeminorms`,
  `PaperLib.LocallyConvex.SmoothPosRealQuot.instCompleteSpace`,
  `PaperLib.LocallyConvex.SmoothPosRealQuot.instIsFrechetSpace`

## References

- R. Meyer, *On a representation of the idele class group related to primes and zeros of
  L-functions*, Duke Math. J. 127 (2005), 519–595.
- Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed., Cambridge Univ. Press, 2004.
- R. G. Meise and D. Vogt, *Introduction to Functional Analysis*, Oxford Univ. Press, 1997.
- H. Jarchow, *Locally Convex Spaces*, B. G. Teubner, Stuttgart, 1981.
- H. H. Schaefer and M. P. Wolff, *Topological Vector Spaces*, 2nd ed., Springer, 1999.
- B. S. Mityagin, *Approximate dimension and bases in nuclear spaces*, Russian Math. Surveys
  16 (1961), 59–127.
- L. J. Weill, *Unconditional and shrinking bases in locally convex spaces*, Pacific J. Math.
  29 (1969), 467–483.
-/

public section

open Filter LocallyConvex MeasureTheory Set Topology UniformSpace
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Real Uniformity

namespace PaperLib.LocallyConvex

/-! ### 1. General Schauder-basis predicates in locally convex spaces -/

section SchauderBasisDefs

/-- A pair `(e, a)` of vectors `e : ι → E` and continuous linear functionals `a : ι → E →L[𝕜] 𝕜`
is a **biorthogonal system** if `a i (e j) = δ_{ij}` for all `i, j : ι`. -/
@[expose] def IsBiorthogonalSystem {𝕜 E ι : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace 𝕜] [TopologicalSpace E] (e : ι → E) (a : ι → E →L[𝕜] 𝕜) : Prop :=
  ∀ i j : ι, a i (e j) = @ite _ (i = j) (Classical.dec _) 1 0

/-- Definitional unfolding of `IsBiorthogonalSystem`. -/
theorem isBiorthogonalSystem_def {𝕜 E ι : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace 𝕜] [TopologicalSpace E] (e : ι → E) (a : ι → E →L[𝕜] 𝕜) :
    IsBiorthogonalSystem e a =
      ∀ i j : ι, a i (e j) = @ite _ (i = j) (Classical.dec _) 1 0 := rfl

/-- Characterization of `IsBiorthogonalSystem` by diagonal and off-diagonal conditions. -/
theorem isBiorthogonalSystem_iff {𝕜 E ι : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace 𝕜] [TopologicalSpace E] (e : ι → E) (a : ι → E →L[𝕜] 𝕜) :
    IsBiorthogonalSystem e a ↔
      (∀ i : ι, a i (e i) = 1) ∧ ∀ i j : ι, i ≠ j → a i (e j) = 0 := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hi := h i i
      rwa [ite_eq_left rfl] at hi
    · have hij' := h i j
      rwa [ite_eq_right hij] at hij'
  · rintro ⟨hdiag, hoff⟩ i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      exact hdiag i
    · rw [ite_eq_right hij]
      exact hoff i j hij

/-- A family `e : ι → E` in a topological `𝕜`-module is **topologically free** if no `e i` lies in
the closure of the `𝕜`-linear span of `{e j | j ≠ i}`. -/
@[expose] def IsTopologicallyFree (𝕜 : Type*) {E ι : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (e : ι → E) : Prop :=
  ∀ i : ι, e i ∉ closure (Submodule.span 𝕜 (e '' {j : ι | j ≠ i}) : Set E)

/-- Definitional unfolding of `IsTopologicallyFree`. -/
theorem isTopologicallyFree_def (𝕜 : Type*) {E ι : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (e : ι → E) :
    IsTopologicallyFree 𝕜 e =
      ∀ i : ι, e i ∉ closure (Submodule.span 𝕜 (e '' {j : ι | j ≠ i}) : Set E) := rfl

/-- Any family admitting continuous biorthogonal functionals over a `T₁` field is topologically
free. -/
theorem IsBiorthogonalSystem.isTopologicallyFree {𝕜 E ι : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [T1Space 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {e : ι → E} {a : ι → E →L[𝕜] 𝕜} (hbio : IsBiorthogonalSystem e a) :
    IsTopologicallyFree 𝕜 e := by
  intro i hmem
  have hker_closed : IsClosed (LinearMap.ker (a i).toLinearMap : Set E) := by
    have : (LinearMap.ker (a i).toLinearMap : Set E) = (a i) ⁻¹' {(0 : 𝕜)} := rfl
    rw [this]
    exact isClosed_singleton.preimage (a i).continuous
  have hsub : (Submodule.span 𝕜 (e '' {j : ι | j ≠ i}) : Set E) ⊆
      (LinearMap.ker (a i).toLinearMap : Set E) := by
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    change a i (e j) = 0
    rw [hbio i j, ite_eq_right (Ne.symm hj)]
  have hei_ker : e i ∈ (LinearMap.ker (a i).toLinearMap : Set E) :=
    (closure_minimal hsub hker_closed) hmem
  change a i (e i) = 0 at hei_ker
  rw [hbio i i, ite_eq_left rfl] at hei_ker
  exact one_ne_zero hei_ker

/-- Uniqueness of expansion coefficients for any biorthogonal system in a `T₂` space: if
`∑' j, c j • e j = x`, then `c i = a i x`. -/
theorem IsBiorthogonalSystem.coeff_eq_of_hasSum {𝕜 E ι : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    [T2Space 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    {e : ι → E} {a : ι → E →L[𝕜] 𝕜} (hbio : IsBiorthogonalSystem e a)
    {c : ι → 𝕜} {x : E} (hx : HasSum (fun j ↦ c j • e j) x) (i : ι) :
    c i = a i x := by
  classical
  have h1 : HasSum (fun j ↦ a i (c j • e j)) (a i x) := (a i).hasSum hx
  have h2 : HasSum (fun j ↦ a i (c j • e j)) (c i) := by
    have hfun : (fun j ↦ a i (c j • e j)) = fun j ↦ if j = i then c i else 0 := by
      funext j
      rw [map_smul, smul_eq_mul, hbio i j]
      by_cases hij : j = i
      · subst hij; simp
      · simp [Ne.symm hij, hij]
    rw [hfun]
    exact hasSum_ite_eq i (c i)
  exact h2.unique h1

/-- A pair `(e, a)` is an **unconditional Schauder basis** of `E` if `(e, a)` is biorthogonal and
every `x : E` equals the unconditionally convergent series `∑' i, a i x • e i`. -/
@[expose] def IsUnconditionalSchauderBasis {𝕜 E ι : Type*} [Semiring 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] [TopologicalSpace 𝕜] [TopologicalSpace E]
    (e : ι → E) (a : ι → E →L[𝕜] 𝕜) : Prop :=
  IsBiorthogonalSystem e a ∧ ∀ x : E, HasSum (fun i ↦ a i x • e i) x

/-- Definitional unfolding of `IsUnconditionalSchauderBasis`. -/
theorem isUnconditionalSchauderBasis_def {𝕜 E ι : Type*} [Semiring 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] [TopologicalSpace 𝕜] [TopologicalSpace E] (e : ι → E) (a : ι → E →L[𝕜] 𝕜) :
    IsUnconditionalSchauderBasis e a =
      (IsBiorthogonalSystem e a ∧ ∀ x : E, HasSum (fun i ↦ a i x • e i) x) := rfl

/-- Characterization of `IsUnconditionalSchauderBasis`. -/
theorem isUnconditionalSchauderBasis_iff {𝕜 E ι : Type*} [Semiring 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] [TopologicalSpace 𝕜] [TopologicalSpace E] (e : ι → E) (a : ι → E →L[𝕜] 𝕜) :
    IsUnconditionalSchauderBasis e a ↔
      IsBiorthogonalSystem e a ∧ ∀ x : E, HasSum (fun i ↦ a i x • e i) x := Iff.rfl

/-- The biorthogonal coordinate functionals of an unconditional Schauder basis uniquely determine
each vector (total dual family). -/
theorem IsUnconditionalSchauderBasis.ext_coord {𝕜 E ι : Type*} [Semiring 𝕜]
    [TopologicalSpace 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] [T2Space E]
    {e : ι → E} {a : ι → E →L[𝕜] 𝕜} (h : IsUnconditionalSchauderBasis e a)
    {x y : E} (hxy : ∀ i, a i x = a i y) : x = y := by
  have hx := h.2 x
  have hy := h.2 y
  have hfun : (fun i ↦ a i x • e i) = fun i ↦ a i y • e i := funext fun i ↦ by rw [hxy i]
  rw [hfun] at hx
  exact hx.unique hy

/-- Uniqueness of expansion coefficients for an unconditional Schauder basis:
if `∑' j, c j • e j = x`, then `a i x = c i`. -/
theorem IsUnconditionalSchauderBasis.coord_eq_of_hasSum {𝕜 E ι : Type*} [Semiring 𝕜]
    [TopologicalSpace 𝕜] [T2Space 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    {e : ι → E} {a : ι → E →L[𝕜] 𝕜} (h : IsUnconditionalSchauderBasis e a)
    {c : ι → 𝕜} {x : E} (hx : HasSum (fun j ↦ c j • e j) x) (i : ι) :
    a i x = c i :=
  (h.1.coeff_eq_of_hasSum hx i).symm

/-- A pair `(e, a)` is an **absolute Schauder basis** of a locally convex space `E` if it is an
unconditional Schauder basis and for every continuous seminorm `p` on `E` and every `x : E`,
`∑' i, p (a i x • e i) < ∞`. -/
@[expose] def IsAbsoluteSchauderBasis {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] (e : ι → E) (a : ι → E →L[𝕜] 𝕜) : Prop :=
  IsUnconditionalSchauderBasis e a ∧
    ∀ p : Seminorm 𝕜 E, Continuous p → ∀ x : E, Summable fun i ↦ p (a i x • e i)

/-- Definitional unfolding of `IsAbsoluteSchauderBasis`. -/
theorem isAbsoluteSchauderBasis_def {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] (e : ι → E) (a : ι → E →L[𝕜] 𝕜) :
    IsAbsoluteSchauderBasis e a =
      (IsUnconditionalSchauderBasis e a ∧
        ∀ p : Seminorm 𝕜 E, Continuous p → ∀ x : E, Summable fun i ↦ p (a i x • e i)) := rfl

/-- Characterization of `IsAbsoluteSchauderBasis` in scalar-norm-times-seminorm form. -/
theorem isAbsoluteSchauderBasis_iff {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] (e : ι → E) (a : ι → E →L[𝕜] 𝕜) :
    IsAbsoluteSchauderBasis e a ↔
      IsUnconditionalSchauderBasis e a ∧
        ∀ p : Seminorm 𝕜 E, Continuous p → ∀ x : E, Summable fun i ↦ ‖a i x‖ * p (e i) := by
  simp only [IsAbsoluteSchauderBasis, map_smul_eq_mul]

/-- Every absolute Schauder basis is an unconditional Schauder basis. -/
theorem IsAbsoluteSchauderBasis.toUnconditional {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {e : ι → E} {a : ι → E →L[𝕜] 𝕜}
    (h : IsAbsoluteSchauderBasis e a) : IsUnconditionalSchauderBasis e a :=
  h.1

/-- Transport of a biorthogonal system along a topological linear equivalence. -/
theorem IsBiorthogonalSystem.map_equiv {𝕜 E F ι : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
    {e : ι → E} {a : ι → E →L[𝕜] 𝕜} (h : IsBiorthogonalSystem e a)
    (Φ : E ≃L[𝕜] F) :
    IsBiorthogonalSystem (fun i ↦ Φ (e i))
      (fun i ↦ (a i).comp Φ.symm.toContinuousLinearMap) := by
  intro i j
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  exact h i j

/-- Transport of an unconditional Schauder basis along a topological linear equivalence. -/
theorem IsUnconditionalSchauderBasis.map_equiv {𝕜 E F ι : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
    {e : ι → E} {a : ι → E →L[𝕜] 𝕜} (h : IsUnconditionalSchauderBasis e a)
    (Φ : E ≃L[𝕜] F) :
    IsUnconditionalSchauderBasis (fun i ↦ Φ (e i))
      (fun i ↦ (a i).comp Φ.symm.toContinuousLinearMap) := by
  refine ⟨h.1.map_equiv Φ, fun y ↦ ?_⟩
  have hsum := Φ.toContinuousLinearMap.hasSum (h.2 (Φ.symm y))
  simpa [map_smul] using hsum

/-- Transport of an absolute Schauder basis along a topological linear equivalence. -/
theorem IsAbsoluteSchauderBasis.map_equiv {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {e : ι → E} {a : ι → E →L[𝕜] 𝕜} (h : IsAbsoluteSchauderBasis e a)
    (Φ : E ≃L[𝕜] F) :
    IsAbsoluteSchauderBasis (fun i ↦ Φ (e i))
      (fun i ↦ (a i).comp Φ.symm.toContinuousLinearMap) := by
  refine ⟨h.1.map_equiv Φ, fun p hp y ↦ ?_⟩
  have hcomp_cont : Continuous (p.comp Φ.toLinearMap) := hp.comp Φ.continuous
  refine (h.2 (p.comp Φ.toLinearMap) hcomp_cont (Φ.symm y)).congr fun i ↦ ?_
  simp [Seminorm.comp_apply, map_smul]

/-- Nonzero scalar rescaling preserves biorthogonal systems: `(c i • e i, (c i)⁻¹ • a i)`
remains biorthogonal whenever `∀ i, c i ≠ 0`. -/
theorem IsBiorthogonalSystem.rescaled {𝕜 E ι : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    {e : ι → E} {a : ι → E →L[𝕜] 𝕜} (h : IsBiorthogonalSystem e a)
    {c : ι → 𝕜} (hc : ∀ i, c i ≠ 0) :
    IsBiorthogonalSystem (fun i ↦ c i • e i) (fun i ↦ (c i)⁻¹ • a i) := by
  intro i j
  simp only [smul_apply, map_smul, smul_eq_mul, h i j]
  by_cases hij : i = j
  · subst hij
    simp [mul_inv_cancel₀ (hc i)]
  · simp [hij]

/-- Nonzero scalar rescaling preserves unconditional Schauder bases. -/
theorem IsUnconditionalSchauderBasis.rescaled {𝕜 E ι : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    {e : ι → E} {a : ι → E →L[𝕜] 𝕜} (h : IsUnconditionalSchauderBasis e a)
    {c : ι → 𝕜} (hc : ∀ i, c i ≠ 0) :
    IsUnconditionalSchauderBasis (fun i ↦ c i • e i) (fun i ↦ (c i)⁻¹ • a i) := by
  refine ⟨h.1.rescaled hc, fun x ↦ ?_⟩
  refine (h.2 x).congr_fun fun i ↦ ?_
  simp only [smul_apply, smul_eq_mul, smul_smul]
  rw [mul_comm ((c i)⁻¹) (a i x), mul_assoc, inv_mul_cancel₀ (hc i), mul_one]

/-- Nonzero scalar rescaling preserves absolute Schauder bases. -/
theorem IsAbsoluteSchauderBasis.rescaled {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {e : ι → E} {a : ι → E →L[𝕜] 𝕜} (h : IsAbsoluteSchauderBasis e a)
    {c : ι → 𝕜} (hc : ∀ i, c i ≠ 0) :
    IsAbsoluteSchauderBasis (fun i ↦ c i • e i) (fun i ↦ (c i)⁻¹ • a i) := by
  refine ⟨h.1.rescaled hc, fun p hp x ↦ ?_⟩
  refine (h.2 p hp x).congr fun i ↦ ?_
  simp only [smul_apply, smul_eq_mul, smul_smul]
  rw [mul_comm ((c i)⁻¹) (a i x), mul_assoc, inv_mul_cancel₀ (hc i), mul_one]

/-- Pullback of an absolute Schauder basis along a topological linear equivalence `Φ : E ≃L[𝕜] F`
up to nonzero scalar factors `c : ι → 𝕜`: if `(f, b)` is an absolute Schauder basis of `F` and
`Φ (c i • e i) = f i`, then `(e, i ↦ c i • (b i).comp Φ)` is an absolute Schauder basis of `E`. -/
theorem IsAbsoluteSchauderBasis.of_map_equiv_rescaled {𝕜 E F ι : Type*}
    [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {e : ι → E} {f : ι → F} {b : ι → F →L[𝕜] 𝕜}
    (hf : IsAbsoluteSchauderBasis f b) (Φ : E ≃L[𝕜] F)
    {c : ι → 𝕜} (hc : ∀ i, c i ≠ 0) (he : ∀ i, Φ (c i • e i) = f i) :
    IsAbsoluteSchauderBasis e (fun i ↦ c i • (b i).comp Φ.toContinuousLinearMap) := by
  have h1 := hf.map_equiv Φ.symm
  have h2 := h1.rescaled (c := fun i ↦ (c i)⁻¹) (fun i ↦ inv_ne_zero (hc i))
  have he_eq : (fun i ↦ (c i)⁻¹ • Φ.symm (f i)) = e := funext fun i ↦ by
    rw [← he i, Φ.symm_apply_apply, inv_smul_smul₀ (hc i)]
  have ha_eq : (fun i ↦ ((c i)⁻¹)⁻¹ • (b i).comp Φ.symm.symm.toContinuousLinearMap) =
      fun i ↦ c i • (b i).comp Φ.toContinuousLinearMap := funext fun i ↦ by
    rw [inv_inv]
    rfl
  rwa [he_eq, ha_eq] at h2

/-- Continuous adjoint (dual transpose) `StrongDual 𝕜 F ≃L[𝕜] StrongDual 𝕜 E` induced by a
continuous linear equivalence `Φ : E ≃L[𝕜] F`, sending `φ` to `φ.comp Φ`. -/
noncomputable def strongDualPrecompCLE {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (Φ : E ≃L[𝕜] F) : StrongDual 𝕜 F ≃L[𝕜] StrongDual 𝕜 E where
  toLinearMap := (Φ.toContinuousLinearMap.precomp 𝕜).toLinearMap
  invFun := Φ.symm.toContinuousLinearMap.precomp 𝕜
  left_inv φ := by
    ext y
    change φ (Φ (Φ.symm y)) = φ y
    rw [Φ.apply_symm_apply]
  right_inv ψ := by
    ext x
    change ψ (Φ.symm (Φ x)) = ψ x
    rw [Φ.symm_apply_apply]
  continuous_toFun := (Φ.toContinuousLinearMap.precomp 𝕜).continuous
  continuous_invFun := (Φ.symm.toContinuousLinearMap.precomp 𝕜).continuous

@[simp]
theorem strongDualPrecompCLE_apply {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (Φ : E ≃L[𝕜] F) (φ : StrongDual 𝕜 F) (x : E) :
    strongDualPrecompCLE Φ φ x = φ (Φ x) := by rfl

@[simp]
theorem strongDualPrecompCLE_symm_apply {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (Φ : E ≃L[𝕜] F) (ψ : StrongDual 𝕜 E) (y : F) :
    (strongDualPrecompCLE Φ).symm ψ y = ψ (Φ.symm y) := by rfl

/-- Transfer of an unconditional Schauder basis on the strong dual `StrongDual 𝕜 F` along the
continuous adjoint `strongDualPrecompCLE Φ : StrongDual 𝕜 F ≃L[𝕜] StrongDual 𝕜 E`. -/
theorem IsUnconditionalSchauderBasis.map_strongDual {𝕜 E F ι : Type*}
    [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {b : ι → StrongDual 𝕜 F} {B : ι → StrongDual 𝕜 (StrongDual 𝕜 F)}
    (hb : IsUnconditionalSchauderBasis b B) (Φ : E ≃L[𝕜] F) :
    IsUnconditionalSchauderBasis (fun i ↦ strongDualPrecompCLE Φ (b i))
      (fun i ↦ (B i).comp (strongDualPrecompCLE Φ).symm.toContinuousLinearMap) :=
  hb.map_equiv (strongDualPrecompCLE Φ)

/-- Transfer of an absolute Schauder basis on the strong dual `StrongDual 𝕜 F` along the
continuous adjoint `strongDualPrecompCLE Φ : StrongDual 𝕜 F ≃L[𝕜] StrongDual 𝕜 E`. -/
theorem IsAbsoluteSchauderBasis.map_strongDual {𝕜 E F ι : Type*}
    [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {b : ι → StrongDual 𝕜 F} {B : ι → StrongDual 𝕜 (StrongDual 𝕜 F)}
    (hb : IsAbsoluteSchauderBasis b B) (Φ : E ≃L[𝕜] F) :
    IsAbsoluteSchauderBasis (fun i ↦ strongDualPrecompCLE Φ (b i))
      (fun i ↦ (B i).comp (strongDualPrecompCLE Φ).symm.toContinuousLinearMap) :=
  hb.map_equiv (strongDualPrecompCLE Φ)

/-- Checking absolute summability on a generating seminorm family `q` suffices for all continuous
seminorms on `E`. -/
theorem IsAbsoluteSchauderBasis.of_withSeminorms {𝕜 E ι κ : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {q : SeminormFamily 𝕜 E κ} (hq : WithSeminorms q)
    {e : ι → E} {a : ι → E →L[𝕜] 𝕜}
    (huncond : IsUnconditionalSchauderBasis e a)
    (hgen : ∀ k : κ, ∀ x : E, Summable fun i ↦ q k (a i x • e i)) :
    IsAbsoluteSchauderBasis e a := by
  refine ⟨huncond, fun p hp x ↦ ?_⟩
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous hq p hp
  have hsum_fin : Summable fun i ↦ (C : ℝ) * ∑ k ∈ s, q k (a i x • e i) :=
    (summable_sum fun k _ ↦ hgen k x).mul_left (C : ℝ)
  refine hsum_fin.of_nonneg_of_le (fun _ ↦ apply_nonneg p _) fun i ↦ ?_
  have hle : p (a i x • e i) ≤ (C : ℝ) * (s.sup q) (a i x • e i) := hC (a i x • e i)
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  refine Seminorm.finset_sup_apply_le
    (Finset.sum_nonneg fun k _ ↦ apply_nonneg (q k) _) fun k hk ↦ ?_
  exact Finset.single_le_sum (fun j _ ↦ apply_nonneg (q j) _) hk

end SchauderBasisDefs

/-! ### 2. The smooth periodic Fréchet space $\mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$ -/

/-- The Fréchet space $\mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}}) =
C^\infty(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$ of smooth complex-valued functions on the compact
quotient group `ℝ≥0ˣ ⧸ gammaSubgroup γ hγ` for `γ > 1`. -/
structure SmoothPosRealQuot (γ : ℝ) (hγ : 1 < γ) where
  /-- The underlying function on the quotient group `ℝ≥0ˣ ⧸ gammaSubgroup γ hγ`. -/
  toFun : (ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) → ℂ
  /-- Smoothness of the logarithmic pullback `u ↦ φ ([exp u])` on `ℝ`. -/
  smooth' : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ toFun (QuotientGroup.mk (expPosReal u)))

namespace SmoothPosRealQuot

section Basic

variable {γ : ℝ} {hγ : 1 < γ}

instance : FunLike (SmoothPosRealQuot γ hγ) (ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) ℂ where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[ext]
theorem ext {φ ψ : SmoothPosRealQuot γ hγ}
    (h : ∀ g : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ, φ g = ψ g) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- The `(Real.log γ)`-periodic smooth pullback `u ↦ φ ([exp u])` on `ℝ`. -/
noncomputable def logPullback (φ : SmoothPosRealQuot γ hγ) (u : ℝ) : ℂ :=
  φ (QuotientGroup.mk (expPosReal u))

theorem logPullback_def (φ : SmoothPosRealQuot γ hγ) (u : ℝ) :
    φ.logPullback u = φ (QuotientGroup.mk (expPosReal u)) := by rfl

theorem contDiff_logPullback (φ : SmoothPosRealQuot γ hγ) :
    ContDiff ℝ (⊤ : ℕ∞) φ.logPullback :=
  φ.smooth'

/-- `φ.logPullback` is periodic with period `Real.log γ`. -/
theorem logPullback_periodic (φ : SmoothPosRealQuot γ hγ) :
    Function.Periodic φ.logPullback (Real.log γ) := by
  intro u
  rw [logPullback_def, logPullback_def, expPosReal_add]
  have hγ_eq : expPosReal (Real.log γ) = posRealUnit γ (zero_lt_one.trans hγ) :=
    Units.ext (NNReal.eq (by simp [Real.exp_log (zero_lt_one.trans hγ)]))
  rw [hγ_eq, mul_comm]
  have hmk := mk_gamma_zpow_mul γ hγ 1 (expPosReal u)
  simpa using congrArg φ hmk

/-- Smooth lift of `φ : SmoothPosRealQuot γ hγ` to `(0, ∞)` (extended by `0` on `(-∞, 0]`). -/
noncomputable def posRealLift (φ : SmoothPosRealQuot γ hγ) (t : ℝ) : ℂ :=
  if ht : 0 < t then φ (QuotientGroup.mk (posRealUnit t ht)) else 0

@[simp]
theorem posRealLift_of_pos (φ : SmoothPosRealQuot γ hγ) {t : ℝ} (ht : 0 < t) :
    φ.posRealLift t = φ (QuotientGroup.mk (posRealUnit t ht)) :=
  dite_eq_left ht

@[simp]
theorem posRealLift_exp (φ : SmoothPosRealQuot γ hγ) (u : ℝ) :
    φ.posRealLift (Real.exp u) = φ.logPullback u := by
  rw [posRealLift_of_pos φ (Real.exp_pos u)]
  rfl

/-- `φ.posRealLift` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_posRealLift (φ : SmoothPosRealQuot γ hγ) :
    ContDiffOn ℝ (⊤ : ℕ∞) φ.posRealLift (Set.Ioi 0) := by
  refine contDiff_comp_exp_iff_contDiffOn_Ioi.mp ?_
  have h : (fun u : ℝ ↦ φ.posRealLift (Real.exp u)) = φ.logPullback :=
    funext fun u ↦ φ.posRealLift_exp u
  rw [h]
  exact φ.contDiff_logPullback

/-- Underlying continuous map on `AddCircle (Real.log γ)`. -/
noncomputable def toAddCircle (φ : SmoothPosRealQuot γ hγ) : C(AddCircle (Real.log γ), ℂ) where
  toFun x := φ ((posRealQuotHomeomorphAddCircle γ hγ).symm x)
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr <|
    φ.contDiff_logPullback.continuous.congr fun u ↦ by
      change φ (QuotientGroup.mk (expPosReal u)) =
        φ ((posRealQuotHomeomorphAddCircle γ hγ).symm (u : AddCircle (Real.log γ)))
      rw [posRealQuotHomeomorphAddCircle_symm_mk]

@[simp]
theorem toAddCircle_coe (φ : SmoothPosRealQuot γ hγ) (u : ℝ) :
    φ.toAddCircle (u : AddCircle (Real.log γ)) = φ.logPullback u := by
  change φ ((posRealQuotHomeomorphAddCircle γ hγ).symm (u : AddCircle (Real.log γ))) =
    φ (QuotientGroup.mk (expPosReal u))
  rw [posRealQuotHomeomorphAddCircle_symm_mk]

/-- Underlying continuous map on `ℝ≥0ˣ ⧸ gammaSubgroup γ hγ`. -/
noncomputable def toContinuousMap (φ : SmoothPosRealQuot γ hγ) :
    C(ℝ≥0ˣ ⧸ gammaSubgroup γ hγ, ℂ) where
  toFun := φ
  continuous_toFun := by
    have h : (φ : (ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) → ℂ) =
        φ.toAddCircle ∘ posRealQuotHomeomorphAddCircle γ hγ := by
      funext g
      simp [toAddCircle]
    rw [h]
    exact φ.toAddCircle.continuous.comp (posRealQuotHomeomorphAddCircle γ hγ).continuous

@[fun_prop]
theorem continuous (φ : SmoothPosRealQuot γ hγ) : Continuous φ :=
  φ.toContinuousMap.continuous

/-- Descent of a smooth `(Real.log γ)`-periodic function `F : ℝ → ℂ` to
`SmoothPosRealQuot γ hγ`. -/
noncomputable def ofPeriodicSmooth (γ : ℝ) (hγ : 1 < γ) (F : ℝ → ℂ)
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) F) (hper : Function.Periodic F (Real.log γ)) :
    SmoothPosRealQuot γ hγ where
  toFun g := hper.lift (posRealQuotHomeomorphAddCircle γ hγ g)
  smooth' := by
    have h : (fun u : ℝ ↦ hper.lift (posRealQuotHomeomorphAddCircle γ hγ
        (QuotientGroup.mk (expPosReal u)))) = F := funext fun u ↦ by
      rw [posRealQuotHomeomorphAddCircle_mk_expPosReal, hper.lift_coe]
    rw [h]
    exact hsmooth

@[simp]
theorem logPullback_ofPeriodicSmooth (γ : ℝ) (hγ : 1 < γ) (F : ℝ → ℂ)
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) F) (hper : Function.Periodic F (Real.log γ)) (u : ℝ) :
    (ofPeriodicSmooth γ hγ F hsmooth hper).logPullback u = F u := by
  change hper.lift (posRealQuotHomeomorphAddCircle γ hγ (QuotientGroup.mk (expPosReal u))) = F u
  rw [posRealQuotHomeomorphAddCircle_mk_expPosReal, hper.lift_coe]

/-- Extensionality via `logPullback`. -/
theorem ext_logPullback {φ ψ : SmoothPosRealQuot γ hγ} (h : φ.logPullback = ψ.logPullback) :
    φ = ψ := by
  ext g
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective g
  have h1 := congrFun h (logPosReal t)
  simpa [logPullback] using h1

instance : Zero (SmoothPosRealQuot γ hγ) where
  zero := { toFun := 0, smooth' := contDiff_const }

instance : Add (SmoothPosRealQuot γ hγ) where
  add φ ψ := { toFun := fun g ↦ φ g + ψ g, smooth' := φ.smooth'.add ψ.smooth' }

instance : Neg (SmoothPosRealQuot γ hγ) where
  neg φ := { toFun := fun g ↦ -φ g, smooth' := φ.smooth'.neg }

instance : Sub (SmoothPosRealQuot γ hγ) where
  sub φ ψ := φ + -ψ

instance instSMulComplex : SMul ℂ (SmoothPosRealQuot γ hγ) where
  smul c φ := { toFun := fun g ↦ c * φ g, smooth' := contDiff_const.mul φ.smooth' }

instance instSMulReal : SMul ℝ (SmoothPosRealQuot γ hγ) where
  smul r φ := (r : ℂ) • φ

@[simp]
theorem zero_apply (g : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) : (0 : SmoothPosRealQuot γ hγ) g = 0 := rfl

@[simp]
theorem add_apply (φ ψ : SmoothPosRealQuot γ hγ) (g : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :
    (φ + ψ) g = φ g + ψ g := rfl

@[simp]
theorem neg_apply (φ : SmoothPosRealQuot γ hγ) (g : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :
    (-φ) g = -φ g := rfl

@[simp]
theorem sub_apply (φ ψ : SmoothPosRealQuot γ hγ) (g : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :
    (φ - ψ) g = φ g - ψ g :=
  (sub_eq_add_neg (φ g) (ψ g)).symm

@[simp]
theorem smul_apply (c : ℂ) (φ : SmoothPosRealQuot γ hγ) (g : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :
    (c • φ) g = c * φ g := rfl

@[simp]
theorem real_smul_apply (r : ℝ) (φ : SmoothPosRealQuot γ hγ) (g : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :
    (r • φ) g = (r : ℂ) * φ g := rfl

instance : AddCommGroup (SmoothPosRealQuot γ hγ) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (SmoothPosRealQuot γ hγ) where
  one_smul _ := ext fun _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ ↦ zero_mul _

noncomputable instance : Module ℝ (SmoothPosRealQuot γ hγ) where
  one_smul _ := ext fun _ ↦ by simp
  mul_smul _ _ _ := ext fun _ ↦ by simp [mul_assoc]
  smul_zero _ := ext fun _ ↦ by simp
  smul_add _ _ _ := ext fun _ ↦ by simp
  add_smul _ _ _ := ext fun _ ↦ by simp [add_mul]
  zero_smul _ := ext fun _ ↦ by simp

instance : IsScalarTower ℝ ℂ (SmoothPosRealQuot γ hγ) where
  smul_assoc r c φ := ext fun _ ↦ by simp [mul_assoc]

instance : SMulCommClass ℝ ℂ (SmoothPosRealQuot γ hγ) where
  smul_comm r c φ := ext fun _ ↦ by simp [mul_left_comm]

@[simp]
theorem logPullback_zero (u : ℝ) : (0 : SmoothPosRealQuot γ hγ).logPullback u = 0 := by rfl

@[simp]
theorem logPullback_add (φ ψ : SmoothPosRealQuot γ hγ) (u : ℝ) :
    (φ + ψ).logPullback u = φ.logPullback u + ψ.logPullback u := by rfl

@[simp]
theorem logPullback_smul (c : ℂ) (φ : SmoothPosRealQuot γ hγ) (u : ℝ) :
    (c • φ).logPullback u = c * φ.logPullback u := by rfl

/-- Iterated derivatives of the logarithmic pullback commute with complex scalar multiplication. -/
theorem iteratedDeriv_logPullback_smul (c : ℂ) (φ : SmoothPosRealQuot γ hγ)
    (k : ℕ) (u : ℝ) :
    iteratedDeriv k (c • φ).logPullback u = c * iteratedDeriv k φ.logPullback u := by
  have h : (c • φ).logPullback = fun v : ℝ ↦ c • φ.logPullback v := rfl
  rw [h]
  exact iteratedDeriv_fun_const_smul_field c φ.logPullback

/-- Every iterated derivative of `φ.logPullback` is `(Real.log γ)`-periodic. -/
theorem periodic_iteratedDeriv_logPullback (φ : SmoothPosRealQuot γ hγ) (k : ℕ) :
    Function.Periodic (iteratedDeriv k φ.logPullback) (Real.log γ) := by
  intro u
  have hshift := congrFun (iteratedDeriv_comp_add_const k φ.logPullback (Real.log γ)) u
  have hper : (fun z : ℝ ↦ φ.logPullback (z + Real.log γ)) = φ.logPullback :=
    funext φ.logPullback_periodic
  rw [hper] at hshift
  exact hshift.symm

/-- The Euler differential operator $t \partial_t$ on `SmoothPosRealQuot γ hγ`, given by
differentiation along the quotient $1$-parameter subgroup $\mathbb{R}_{>0} \to
\mathbb{R}_{>0}/\gamma^{\mathbb{Z}}$. -/
noncomputable def eulerDeriv (φ : SmoothPosRealQuot γ hγ) : SmoothPosRealQuot γ hγ :=
  ofPeriodicSmooth γ hγ (deriv φ.logPullback)
    φ.contDiff_logPullback.deriv'
    (by
      have h1 := periodic_iteratedDeriv_logPullback φ 1
      simpa [iteratedDeriv_one] using h1)

@[simp]
theorem logPullback_eulerDeriv (φ : SmoothPosRealQuot γ hγ) :
    (eulerDeriv φ).logPullback = deriv φ.logPullback :=
  funext fun u ↦ logPullback_ofPeriodicSmooth γ hγ _ _ _ u

theorem logPullback_eulerDeriv_iterate (φ : SmoothPosRealQuot γ hγ) (k : ℕ) :
    (eulerDeriv^[k] φ).logPullback = iteratedDeriv k φ.logPullback := by
  induction k generalizing φ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, logPullback_eulerDeriv]
    funext u
    exact (iteratedDeriv_succ' (f := φ.logPullback) (n := k)).symm ▸ rfl

theorem posRealLift_eulerDeriv_iterate (φ : SmoothPosRealQuot γ hγ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (eulerDeriv^[k] φ).posRealLift t = (MeasureTheory.eulerHomogOp^[k] φ.posRealLift) t := by
  rw [eulerHomogOp_iterate_eq_iteratedDeriv_comp_exp φ.contDiffOn_posRealLift k ht]
  have hcongr : (fun v : ℝ ↦ φ.posRealLift (Real.exp v)) = φ.logPullback :=
    funext fun v ↦ φ.posRealLift_exp v
  rw [hcongr, ← logPullback_eulerDeriv_iterate φ k, ← posRealLift_exp, Real.exp_log ht]

/-! ### 3. Generating seminorms and Fréchet structure on `SmoothPosRealQuot γ hγ` -/

/-- Every iterated derivative of `φ.logPullback` is uniformly bounded on `ℝ` by compactness of a
fundamental period `[0, Real.log γ]`. -/
theorem exists_bound_iteratedDeriv (φ : SmoothPosRealQuot γ hγ) (k : ℕ) :
    {C : ℝ | 0 ≤ C ∧ ∀ u : ℝ, ‖iteratedDeriv k φ.logPullback u‖ ≤ C}.Nonempty := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  have hcont : Continuous (fun u : ℝ ↦ ‖iteratedDeriv k φ.logPullback u‖) :=
    (φ.contDiff_logPullback.continuous_iteratedDeriv k (mod_cast le_top)).norm
  obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hlog.le) hcont.continuousOn
  refine ⟨‖iteratedDeriv k φ.logPullback u₀‖, norm_nonneg _, fun u ↦ ?_⟩
  let m : ℤ := ⌊u / Real.log γ⌋
  let v : ℝ := u - (m : ℝ) * Real.log γ
  have hv_mem : v ∈ Set.Icc (0 : ℝ) (Real.log γ) := by
    constructor
    · have hfl : (m : ℝ) ≤ u / Real.log γ := Int.floor_le (u / Real.log γ)
      have := (le_div_iff₀ hlog).mp hfl
      dsimp only [v]; linarith
    · have hfl : u / Real.log γ < (m : ℝ) + 1 := Int.lt_floor_add_one (u / Real.log γ)
      have := (div_lt_iff₀ hlog).mp hfl
      dsimp only [v]; linarith
  have hper_eq : iteratedDeriv k φ.logPullback u = iteratedDeriv k φ.logPullback v := by
    have h := (periodic_iteratedDeriv_logPullback φ k).int_mul m v
    have huv : v + (m : ℝ) * Real.log γ = u := by dsimp only [v]; ring
    simpa [huv] using h
  rw [hper_eq]
  exact hu₀ hv_mem

/-- The `k`-th `C^∞` seminorm `q_k(φ) = sup_g ‖(t ∂_t)^k φ(g)‖` on `SmoothPosRealQuot γ hγ`. -/
noncomputable def seminorm (γ : ℝ) (hγ : 1 < γ) (k : ℕ) : Seminorm ℂ (SmoothPosRealQuot γ hγ) where
  toFun φ := sInf {C : ℝ | 0 ≤ C ∧ ∀ u : ℝ, ‖iteratedDeriv k φ.logPullback u‖ ≤ C}
  map_zero' := le_antisymm
    (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨le_rfl, fun u ↦ by
      change ‖iteratedDeriv k (fun _ : ℝ ↦ (0 : ℂ)) u‖ ≤ 0
      simp⟩)
    (Real.sInf_nonneg fun _ h ↦ h.1)
  add_le' φ ψ := csInf_le ⟨0, fun _ h ↦ h.1⟩
    ⟨add_nonneg (Real.sInf_nonneg fun _ h ↦ h.1) (Real.sInf_nonneg fun _ h ↦ h.1), fun u ↦ by
      have hadd : iteratedDeriv k (φ + ψ).logPullback u =
          iteratedDeriv k φ.logPullback u + iteratedDeriv k ψ.logPullback u :=
        iteratedDeriv_fun_add
          (φ.contDiff_logPullback.contDiffAt.of_le (mod_cast le_top))
          (ψ.contDiff_logPullback.contDiffAt.of_le (mod_cast le_top))
      rw [hadd]
      exact (norm_add_le _ _).trans
        (add_le_add (le_csInf (exists_bound_iteratedDeriv φ k) fun _ h ↦ h.2 u)
          (le_csInf (exists_bound_iteratedDeriv ψ k) fun _ h ↦ h.2 u))⟩
  neg' φ := le_antisymm
    (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨Real.sInf_nonneg fun _ h ↦ h.1, fun u ↦ by
      have hneg : iteratedDeriv k (-φ).logPullback u = -iteratedDeriv k φ.logPullback u :=
        iteratedDeriv_fun_neg k φ.logPullback u
      rw [hneg, norm_neg]
      exact le_csInf (exists_bound_iteratedDeriv φ k) fun _ h ↦ h.2 u⟩)
    (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨Real.sInf_nonneg fun _ h ↦ h.1, fun u ↦ by
      have h := le_csInf (exists_bound_iteratedDeriv (-φ) k) fun _ h ↦ h.2 u
      have hneg : iteratedDeriv k (-φ).logPullback u = -iteratedDeriv k φ.logPullback u :=
        iteratedDeriv_fun_neg k φ.logPullback u
      rwa [hneg, norm_neg] at h⟩)
  smul' c φ := by
    refine le_antisymm
      (csInf_le ⟨0, fun _ h ↦ h.1⟩
        ⟨mul_nonneg (norm_nonneg c) (Real.sInf_nonneg fun _ h ↦ h.1), fun u ↦ ?_⟩) ?_
    · rw [iteratedDeriv_logPullback_smul c φ k u, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (le_csInf (exists_bound_iteratedDeriv φ k) fun _ h ↦ h.2 u) (norm_nonneg c)
    · by_cases hc : c = 0
      · subst hc
        simp only [norm_zero, zero_mul]
        exact Real.sInf_nonneg fun _ h ↦ h.1
      · have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
        rw [← le_div_iff₀' hc']
        refine csInf_le ⟨0, fun _ h ↦ h.1⟩
          ⟨div_nonneg (Real.sInf_nonneg fun _ h ↦ h.1) hc'.le, fun u ↦ ?_⟩
        rw [le_div_iff₀' hc']
        have h := le_csInf (exists_bound_iteratedDeriv (c • φ) k) fun _ h ↦ h.2 u
        rwa [iteratedDeriv_logPullback_smul c φ k u, norm_mul] at h

theorem norm_iteratedDeriv_logPullback_le_seminorm (k : ℕ) (φ : SmoothPosRealQuot γ hγ) (u : ℝ) :
    ‖iteratedDeriv k φ.logPullback u‖ ≤ seminorm γ hγ k φ :=
  le_csInf (exists_bound_iteratedDeriv φ k) fun _ h ↦ h.2 u

theorem seminorm_le_bound (k : ℕ) (φ : SmoothPosRealQuot γ hγ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : ℝ, ‖iteratedDeriv k φ.logPullback u‖ ≤ C) : seminorm γ hγ k φ ≤ C :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hC, h⟩

theorem norm_apply_le_seminorm_zero (φ : SmoothPosRealQuot γ hγ)
    (g : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) : ‖φ g‖ ≤ seminorm γ hγ 0 φ := by
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective g
  have h := norm_iteratedDeriv_logPullback_le_seminorm 0 φ (logPosReal t)
  simpa [logPullback] using h

theorem seminorm_eulerDeriv (k : ℕ) (φ : SmoothPosRealQuot γ hγ) :
    seminorm γ hγ k (eulerDeriv φ) = seminorm γ hγ (k + 1) φ := by
  refine le_antisymm ?_ ?_
  · refine seminorm_le_bound k (eulerDeriv φ) (apply_nonneg _ _) fun u ↦ ?_
    rw [logPullback_eulerDeriv, ← iteratedDeriv_succ']
    exact norm_iteratedDeriv_logPullback_le_seminorm (k + 1) φ u
  · refine seminorm_le_bound (k + 1) φ (apply_nonneg _ _) fun u ↦ ?_
    have h := norm_iteratedDeriv_logPullback_le_seminorm k (eulerDeriv φ) u
    rwa [logPullback_eulerDeriv, ← iteratedDeriv_succ'] at h

/-- The `k`-th derivative of `φ.logPullback` as a bounded continuous function `ℝ →ᵇ ℂ`. -/
noncomputable def derivBCF (k : ℕ) (φ : SmoothPosRealQuot γ hγ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨iteratedDeriv k φ.logPullback,
      φ.contDiff_logPullback.continuous_iteratedDeriv k (mod_cast le_top)⟩
    (2 * seminorm γ hγ k φ) fun u v ↦ by
      rw [dist_eq_norm]
      change ‖iteratedDeriv k φ.logPullback u - iteratedDeriv k φ.logPullback v‖ ≤ _
      exact (norm_sub_le _ _).trans (by
        linarith [norm_iteratedDeriv_logPullback_le_seminorm k φ u,
          norm_iteratedDeriv_logPullback_le_seminorm k φ v])

@[simp]
theorem derivBCF_apply (k : ℕ) (φ : SmoothPosRealQuot γ hγ) (u : ℝ) :
    derivBCF k φ u = iteratedDeriv k φ.logPullback u := by rfl

theorem norm_derivBCF (k : ℕ) (φ : SmoothPosRealQuot γ hγ) :
    ‖derivBCF k φ‖ = seminorm γ hγ k φ := by
  apply le_antisymm
  · rw [BoundedContinuousFunction.norm_le (apply_nonneg _ _)]
    intro u
    exact norm_iteratedDeriv_logPullback_le_seminorm k φ u
  · refine seminorm_le_bound k φ (norm_nonneg _) fun u ↦ ?_
    exact (derivBCF k φ).norm_coe_le_norm u

/-- Canonical Fréchet uniform space on `SmoothPosRealQuot γ hγ`. -/
noncomputable instance instUniformSpace : UniformSpace (SmoothPosRealQuot γ hγ) :=
  (SeminormFamily.moduleFilterBasis (𝕜 := ℂ) (seminorm γ hγ)).toAddGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup (SmoothPosRealQuot γ hγ) :=
  (SeminormFamily.moduleFilterBasis (𝕜 := ℂ)
    (seminorm γ hγ)).toAddGroupFilterBasis.isUniformAddGroup

theorem withSeminorms (γ : ℝ) (hγ : 1 < γ) : WithSeminorms (seminorm γ hγ) := ⟨rfl⟩

instance instContinuousSMulComplex : ContinuousSMul ℂ (SmoothPosRealQuot γ hγ) :=
  (withSeminorms γ hγ).continuousSMul

instance instContinuousSMulReal : ContinuousSMul ℝ (SmoothPosRealQuot γ hγ) :=
  IsScalarTower.continuousSMul ℂ

instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (SmoothPosRealQuot γ hγ) :=
  (withSeminorms γ hγ).toLocallyConvexSpace

instance instT1Space : T1Space (SmoothPosRealQuot γ hγ) := by
  refine (withSeminorms γ hγ).T1_of_separating fun φ hφ ↦ ?_
  refine ⟨0, fun hzero ↦ hφ ?_⟩
  ext g
  have hle := norm_apply_le_seminorm_zero φ g
  rw [hzero] at hle
  exact norm_le_zero_iff.mp hle

instance instT2Space : T2Space (SmoothPosRealQuot γ hγ) := inferInstance

private noncomputable def derivPiLM (γ : ℝ) (hγ : 1 < γ) :
    SmoothPosRealQuot γ hγ →ₗ[ℂ] (∀ _ : ℕ, ℝ →ᵇ ℂ) where
  toFun φ k := derivBCF k φ
  map_add' φ ψ := funext fun k ↦ by
    ext u
    change derivBCF k (φ + ψ) u = derivBCF k φ u + derivBCF k ψ u
    simp only [derivBCF_apply]
    exact iteratedDeriv_fun_add
      (φ.contDiff_logPullback.contDiffAt.of_le (mod_cast le_top))
      (ψ.contDiff_logPullback.contDiffAt.of_le (mod_cast le_top))
  map_smul' c φ := funext fun k ↦ by
    ext u
    change derivBCF k (c • φ) u = c * derivBCF k φ u
    simp only [derivBCF_apply]
    exact iteratedDeriv_logPullback_smul c φ k u

private theorem isUniformInducing_derivPiLM (γ : ℝ) (hγ : 1 < γ) :
    IsUniformInducing (derivPiLM γ hγ) := by
  have hpi := (withSeminorms_pi (𝕜 := ℂ) (E := fun _ : ℕ ↦ ℝ →ᵇ ℂ)
    fun _ ↦ norm_withSeminorms ℂ _).congr_equiv (Equiv.sigmaPUnit ℕ).symm
  have hnhds : 𝓝 (0 : SmoothPosRealQuot γ hγ) =
      (𝓝 (0 : ∀ _ : ℕ, ℝ →ᵇ ℂ)).comap (derivPiLM γ hγ) := by
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 (withSeminorms γ hγ),
      (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hpi, Filter.comap_iInf]
    refine iInf_congr fun k ↦ ?_
    rw [Filter.comap_comap]
    congr 1
    ext φ
    exact (norm_derivBCF k φ).symm
  rw [isUniformInducing_iff_uniformSpace]
  apply UniformSpace.ext
  change Filter.comap (Prod.map (derivPiLM γ hγ) (derivPiLM γ hγ)) (𝓤 _) =
    𝓤 (SmoothPosRealQuot γ hγ)
  rw [uniformity_eq_comap_nhds_zero, uniformity_eq_comap_nhds_zero, Filter.comap_comap, hnhds,
    Filter.comap_comap]
  congr 1
  funext ⟨φ, ψ⟩
  exact (map_sub (derivPiLM γ hγ) ψ φ).symm

/-- `SmoothPosRealQuot γ hγ` is a complete uniform space. -/
instance instCompleteSpace : CompleteSpace (SmoothPosRealQuot γ hγ) := by
  refine ⟨fun {l} hl ↦ ?_⟩
  have := hl.1
  have huni := isUniformInducing_derivPiLM γ hγ
  obtain ⟨g, hg⟩ := CompleteSpace.complete (hl.map huni.uniformContinuous)
  have hderiv (k : ℕ) :
      TendstoUniformly (fun φ : SmoothPosRealQuot γ hγ ↦ iteratedDeriv k φ.logPullback) (g k) l :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (tendsto_pi_nhds.1 hg k)
  have hfderiv (k : ℕ) :
      TendstoUniformly (fun φ : SmoothPosRealQuot γ hγ ↦ iteratedFDeriv ℝ k φ.logPullback)
        (fun u ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (g k u)) l := by
    have hd := Metric.tendstoUniformly_iff.1 (hderiv k)
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hd ε hε] with φ hφ u
    have heq : iteratedFDeriv ℝ k φ.logPullback u =
        ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (iteratedDeriv k φ.logPullback u) := by
      refine ContinuousMultilinearMap.ext fun m ↦ ?_
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, ContinuousMultilinearMap.mkPiRing_apply]
    have hsub : ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (g k u) -
          ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (iteratedDeriv k φ.logPullback u) =
        ContinuousMultilinearMap.mkPiRing ℝ (Fin k)
          (g k u - iteratedDeriv k φ.logPullback u) := by
      refine ContinuousMultilinearMap.ext fun m ↦ ?_
      simp [ContinuousMultilinearMap.mkPiRing_apply, smul_sub]
    rw [heq, dist_eq_norm, hsub, ContinuousMultilinearMap.norm_mkPiRing, ← dist_eq_norm]
    exact hφ u
  let h : ℝ → ℂ := fun u ↦ g 0 u
  have hlim (u : ℝ) : Tendsto (fun φ : SmoothPosRealQuot γ hγ ↦ φ.logPullback u) l (𝓝 (h u)) := by
    simpa [h, iteratedDeriv_zero] using (hderiv 0).tendsto_at u
  have hp : HasFTaylorSeriesUpTo (⊤ : ℕ∞) h
      (fun u k ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (g k u)) :=
    .of_tendstoLocallyUniformly (fun φ ↦ φ.contDiff_logPullback.ftaylorSeries)
      (fun k _ ↦ (hfderiv k).tendstoLocallyUniformly) hlim
  have hiter (k : ℕ) (u : ℝ) : iteratedDeriv k h u = g k u := by
    rw [iteratedDeriv, ← hp.eq_iteratedFDeriv (mod_cast le_top) u]
    simp [ContinuousMultilinearMap.mkPiRing_apply]
  have hper : Function.Periodic h (Real.log γ) := by
    intro u
    have h1 := hlim (u + Real.log γ)
    have h2 : Tendsto (fun φ : SmoothPosRealQuot γ hγ ↦ φ.logPullback (u + Real.log γ)) l
        (𝓝 (h u)) :=
      (hlim u).congr fun φ ↦ (φ.logPullback_periodic u).symm
    exact tendsto_nhds_unique h1 h2
  let φ₀ : SmoothPosRealQuot γ hγ := ofPeriodicSmooth γ hγ h hp.contDiff hper
  have hφ₀ : derivPiLM γ hγ φ₀ = g := funext fun k ↦ by
    ext u
    have hcongr : φ₀.logPullback = h :=
      funext fun v ↦ logPullback_ofPeriodicSmooth γ hγ h _ hper v
    rw [derivPiLM, LinearMap.coe_mk, AddHom.coe_mk, derivBCF_apply, hcongr]
    exact hiter k u
  exact ⟨φ₀, huni.isInducing.tendsto_nhds_iff.2 (hφ₀ ▸ hg)⟩

/-- `SmoothPosRealQuot γ hγ` is a complex Fréchet space. -/
instance instIsFrechetSpace : IsFrechetSpace ℂ (SmoothPosRealQuot γ hγ) :=
  IsFrechetSpace.of_withSeminorms (withSeminorms γ hγ)

/-- The Euler derivative `t ∂_t` as a continuous linear operator on `SmoothPosRealQuot γ hγ`. -/
noncomputable def eulerDerivCLM (γ : ℝ) (hγ : 1 < γ) :
    SmoothPosRealQuot γ hγ →L[ℂ] SmoothPosRealQuot γ hγ :=
  let L : SmoothPosRealQuot γ hγ →ₗ[ℂ] SmoothPosRealQuot γ hγ :=
    { toFun := eulerDeriv
      map_add' := fun φ ψ ↦ ext_logPullback <| by
        funext u
        rw [logPullback_eulerDeriv, logPullback_add, logPullback_eulerDeriv, logPullback_eulerDeriv]
        exact deriv_fun_add (φ.contDiff_logPullback.differentiable (by simp) _)
          (ψ.contDiff_logPullback.differentiable (by simp) _)
      map_smul' := fun c φ ↦ ext_logPullback <| by
        funext u
        rw [logPullback_eulerDeriv, RingHom.id_apply, logPullback_smul, logPullback_eulerDeriv]
        change deriv (fun v ↦ c * φ.logPullback v) u = c * deriv φ.logPullback u
        exact deriv_const_mul_field c }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded (withSeminorms γ hγ) (withSeminorms γ hγ) L
      fun k ↦ ⟨{k + 1}, 1, fun φ ↦ by
        change seminorm γ hγ k (eulerDeriv φ) ≤ 1 * (({k + 1} : Finset ℕ).sup (seminorm γ hγ)) φ
        rw [Finset.sup_singleton, one_mul, seminorm_eulerDeriv]⟩ }

@[simp]
theorem eulerDerivCLM_apply (φ : SmoothPosRealQuot γ hγ) : eulerDerivCLM γ hγ φ = eulerDeriv φ := by
  rfl

/-- Point evaluation `φ ↦ φ g` as a continuous linear functional on `SmoothPosRealQuot γ hγ`. -/
noncomputable def evalCLM (γ : ℝ) (hγ : 1 < γ) (g : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :
    StrongDual ℂ (SmoothPosRealQuot γ hγ) :=
  let L : SmoothPosRealQuot γ hγ →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ φ g
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := L
    cont := WithSeminorms.continuous_normedSpace_rng ℂ (withSeminorms γ hγ) L <|
      ⟨{0}, 1, fun φ ↦ by simpa [L] using norm_apply_le_seminorm_zero φ g⟩ }

@[simp]
theorem evalCLM_apply (g : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) (φ : SmoothPosRealQuot γ hγ) :
    evalCLM γ hγ g φ = φ g := by rfl

end Basic

end SmoothPosRealQuot

end PaperLib.LocallyConvex
