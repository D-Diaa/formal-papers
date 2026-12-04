module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness

/-!
# Spectral Projections and Galerkin Semigroup Operators

This module develops the functional-analytic foundations for eigenmode spectral Galerkin
approximations of abstract evolution equations on real Hilbert spaces, following Chekroun, Kröner,
and Liu:

1. **Ball-Lipschitz regularity**: `OptimalControl.IsBallLipschitzOn` and
   `OptimalControl.IsBallLipschitz` for mappings that are Lipschitz on every closed ball centered
   at the origin.
2. **Spectral Galerkin subspaces, projections, and truncated flows**: finite-dimensional eigenmode
   subspaces `OptimalControl.galerkinSubspace`, explicit orthogonal projections
   `OptimalControl.galerkinProj` and `OptimalControl.galerkinProjPerp`, truncated generators
   `OptimalControl.galerkinGen`, truncated semigroup flows `OptimalControl.galerkinFlow`, and full
   approximating semigroup operators `OptimalControl.galerkinSemigroupOp`, together with
   identification with `Submodule.starProjection`, Parseval identities, strong convergence, and
   uniform exponential stability bounds.
3. **Spectral semigroup identities and generator consistency**: eigenmode action
   `OptimalControl.realOperator_eigenvec`, projection commutation
   `OptimalControl.galerkinProj_comp_realOperator`,
   `OptimalControl.realOperator_comp_galerkinProj`, and
   `OptimalControl.galerkinProjPerp_comp_realOperator`, high-mode exponential tail contraction
   `OptimalControl.norm_galerkinProjPerp_realOperator_le`, and strong generator consistency
   `OptimalControl.tendsto_galerkinGen_of_mem_domain`.

## Main declarations

- `OptimalControl.IsBallLipschitzOn`, `OptimalControl.IsBallLipschitz`,
  `OptimalControl.IsBallLipschitz.exists_const`, `OptimalControl.IsBallLipschitzOn.mono_radius`.
- `OptimalControl.galerkinSubspace`, `OptimalControl.galerkinProj`,
  `OptimalControl.galerkinProjPerp`, `OptimalControl.galerkinGen`, `OptimalControl.galerkinFlow`,
  `OptimalControl.galerkinSemigroupOp`.
- `OptimalControl.galerkinProj_eq_starProjection`, `OptimalControl.norm_galerkinProj_sq`,
  `OptimalControl.norm_sq_eq_norm_galerkinProj_sq_add_perp`,
  `OptimalControl.norm_galerkinProj_le_one`, `OptimalControl.norm_galerkinProjPerp_le_one`,
  `OptimalControl.norm_galerkinProjPerp_sq_eq_tsum`, `OptimalControl.tendsto_galerkinProj`,
  `OptimalControl.tendsto_galerkinProjPerp`, `OptimalControl.hasDerivAt_galerkinFlow`,
  `OptimalControl.norm_galerkinFlow_le`, `OptimalControl.norm_galerkinSemigroupOp_le`.
- `OptimalControl.realOperator_eigenvec`, `OptimalControl.inner_eigenvec_realOperator`,
  `OptimalControl.galerkinProj_comp_realOperator`,
  `OptimalControl.realOperator_comp_galerkinProj`,
  `OptimalControl.galerkinProjPerp_comp_realOperator`,
  `OptimalControl.norm_galerkinProjPerp_realOperator_le`,
  `OptimalControl.tendsto_galerkinGen_of_mem_domain`.

## References

- M. D. Chekroun, A. Kröner, and H. Liu, *Galerkin approximations of nonlinear optimal control
  problems in Hilbert spaces*, Electronic Journal of Differential Equations **2017** (2017),
  no. 189, 1–40.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace OptimalControl

/-! ### 1. Ball-Lipschitz Regularity -/

section BallLipschitz

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- `f : E → F` is Lipschitz with constant `L` on the closed ball of radius `r` around `0`. -/
def IsBallLipschitzOn (f : E → F) (r L : ℝ) : Prop :=
  ∀ x y : E, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖f x - f y‖ ≤ L * ‖x - y‖

lemma isBallLipschitzOn_def (f : E → F) (r L : ℝ) :
    IsBallLipschitzOn f r L =
      (∀ x y : E, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖f x - f y‖ ≤ L * ‖x - y‖) := rfl

@[simp, grind =]
lemma isBallLipschitzOn_iff {f : E → F} {r L : ℝ} :
    IsBallLipschitzOn f r L ↔
      ∀ x y : E, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖f x - f y‖ ≤ L * ‖x - y‖ := Iff.rfl

/-- `f : E → F` is Lipschitz on every closed ball of positive radius around `0`. -/
def IsBallLipschitz (f : E → F) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ L : ℝ, 0 < L ∧ IsBallLipschitzOn f r L

lemma isBallLipschitz_def (f : E → F) :
    IsBallLipschitz f = (∀ r : ℝ, 0 < r → ∃ L : ℝ, 0 < L ∧ IsBallLipschitzOn f r L) := rfl

@[simp, grind =]
lemma isBallLipschitz_iff {f : E → F} :
    IsBallLipschitz f ↔ ∀ r : ℝ, 0 < r → ∃ L : ℝ, 0 < L ∧ IsBallLipschitzOn f r L := Iff.rfl

/-- Extracting a positive Lipschitz constant on the closed ball of radius `r > 0`. -/
lemma IsBallLipschitz.exists_const {f : E → F} (hf : IsBallLipschitz f) {r : ℝ} (hr : 0 < r) :
    ∃ L : ℝ, 0 < L ∧ IsBallLipschitzOn f r L :=
  hf r hr

/-- A map that is Lipschitz on the closed ball of radius `r₂` is Lipschitz on any smaller ball. -/
lemma IsBallLipschitzOn.mono_radius {f : E → F} {r₁ r₂ L : ℝ} (hf : IsBallLipschitzOn f r₂ L)
    (hr : r₁ ≤ r₂) : IsBallLipschitzOn f r₁ L :=
  fun x y hx hy ↦ hf x y (hx.trans hr) (hy.trans hr)

end BallLipschitz

/-! ### 2. Spectral Galerkin Subspaces, Projections, and Truncated Flows -/

section GalerkinOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The `N`-dimensional Galerkin subspace spanned by `e 0, ..., e (N - 1)`. -/
def galerkinSubspace (e : HilbertBasis ℕ ℝ H) (N : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ (e '' Set.Iio N)

lemma galerkinSubspace_def (e : HilbertBasis ℕ ℝ H) (N : ℕ) :
    galerkinSubspace e N = Submodule.span ℝ (e '' Set.Iio N) := rfl

/-- The `k`-th basis vector belongs to `galerkinSubspace e N` whenever `k < N`. -/
lemma eigenvec_mem_galerkinSubspace (e : HilbertBasis ℕ ℝ H) {N k : ℕ} (hk : k < N) :
    e k ∈ galerkinSubspace e N :=
  Submodule.subset_span ⟨k, hk, rfl⟩

/-- The orthogonal projection `Π_N : H →L[ℝ] H` onto the first `N` modes of `e`. -/
def galerkinProj (e : HilbertBasis ℕ ℝ H) (N : ℕ) : H →L[ℝ] H :=
  ∑ k ∈ Finset.range N, (innerSL ℝ (e k)).smulRight (e k)

lemma galerkinProj_def (e : HilbertBasis ℕ ℝ H) (N : ℕ) :
    galerkinProj e N = ∑ k ∈ Finset.range N, (innerSL ℝ (e k)).smulRight (e k) := rfl

lemma galerkinProj_apply (e : HilbertBasis ℕ ℝ H) (N : ℕ) (x : H) :
    galerkinProj e N x = ∑ k ∈ Finset.range N, ⟪e k, x⟫_ℝ • e k := by
  simp [galerkinProj, ContinuousLinearMap.smulRight_apply]

/-- The complementary orthogonal projection `Π_N^⊥ = I - Π_N`. -/
def galerkinProjPerp (e : HilbertBasis ℕ ℝ H) (N : ℕ) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - galerkinProj e N

lemma galerkinProjPerp_def (e : HilbertBasis ℕ ℝ H) (N : ℕ) :
    galerkinProjPerp e N = ContinuousLinearMap.id ℝ H - galerkinProj e N := rfl

lemma galerkinProjPerp_apply (e : HilbertBasis ℕ ℝ H) (N : ℕ) (x : H) :
    galerkinProjPerp e N x = x - galerkinProj e N x := rfl

/-- The truncated Galerkin generator `L_N x = ∑_{k < N} β_k ⟪e_k, x⟫ e_k`. -/
def galerkinGen (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) : H →L[ℝ] H :=
  ∑ k ∈ Finset.range N, (β k • innerSL ℝ (e k)).smulRight (e k)

lemma galerkinGen_def (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) :
    galerkinGen e β N = ∑ k ∈ Finset.range N, (β k • innerSL ℝ (e k)).smulRight (e k) := rfl

lemma galerkinGen_apply (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) (x : H) :
    galerkinGen e β N x = ∑ k ∈ Finset.range N, (β k * ⟪e k, x⟫_ℝ) • e k := by
  simp [galerkinGen, ContinuousLinearMap.smulRight_apply]

/-- The projected Galerkin flow `e^{L_N t} Π_N x = ∑_{k < N} e^{β_k t} ⟪e_k, x⟫ e_k`. -/
def galerkinFlow (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) (t : ℝ) : H →L[ℝ] H :=
  ∑ k ∈ Finset.range N, (Real.exp (β k * t) • innerSL ℝ (e k)).smulRight (e k)

lemma galerkinFlow_def (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    galerkinFlow e β N t =
      ∑ k ∈ Finset.range N, (Real.exp (β k * t) • innerSL ℝ (e k)).smulRight (e k) := rfl

lemma galerkinFlow_apply (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) (t : ℝ) (x : H) :
    galerkinFlow e β N t x = ∑ k ∈ Finset.range N, (Real.exp (β k * t) * ⟪e k, x⟫_ℝ) • e k := by
  simp [galerkinFlow, ContinuousLinearMap.smulRight_apply]

/-- The full Galerkin semigroup operator `T_N(t) = e^{L_N t} Π_N + Π_N^⊥` acting as the identity
on modes `k ≥ N`. -/
def galerkinSemigroupOp (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) (t : ℝ) : H →L[ℝ] H :=
  galerkinFlow e β N t + galerkinProjPerp e N

lemma galerkinSemigroupOp_def (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    galerkinSemigroupOp e β N t = galerkinFlow e β N t + galerkinProjPerp e N := rfl

@[simp, grind =]
lemma galerkinSemigroupOp_apply (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) (t : ℝ) (x : H) :
    galerkinSemigroupOp e β N t x = galerkinFlow e β N t x + galerkinProjPerp e N x := rfl

/-- Coordinate inner product of `galerkinProj e N x` against basis vector `e j`. -/
@[simp, grind =]
theorem inner_eigenvec_galerkinProj (e : HilbertBasis ℕ ℝ H) (N j : ℕ) (x : H) :
    ⟪e j, galerkinProj e N x⟫_ℝ = if j < N then ⟪e j, x⟫_ℝ else 0 := by
  rw [galerkinProj_apply, inner_sum]
  have hterm :
      ∀ k ∈ Finset.range N, ⟪e j, ⟪e k, x⟫_ℝ • e k⟫_ℝ = if k = j then ⟪e j, x⟫_ℝ else 0 := by
    intro k _
    rw [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal j k]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

/-- Coordinate inner product of `galerkinProjPerp e N x` against basis vector `e j`. -/
@[simp, grind =]
theorem inner_eigenvec_galerkinProjPerp (e : HilbertBasis ℕ ℝ H) (N j : ℕ) (x : H) :
    ⟪e j, galerkinProjPerp e N x⟫_ℝ = if j < N then 0 else ⟪e j, x⟫_ℝ := by
  rw [galerkinProjPerp_apply, inner_sub_right, inner_eigenvec_galerkinProj]
  split_ifs <;> ring

/-- Coordinate inner product of `galerkinGen e β N x` against basis vector `e j`. -/
@[simp, grind =]
theorem inner_eigenvec_galerkinGen (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N j : ℕ) (x : H) :
    ⟪e j, galerkinGen e β N x⟫_ℝ = if j < N then β j * ⟪e j, x⟫_ℝ else 0 := by
  rw [galerkinGen_apply, inner_sum]
  have hterm : ∀ k ∈ Finset.range N,
      ⟪e j, (β k * ⟪e k, x⟫_ℝ) • e k⟫_ℝ = if k = j then β j * ⟪e j, x⟫_ℝ else 0 := by
    intro k _
    rw [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal j k]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

/-- Coordinate inner product of `galerkinFlow e β N t x` against basis vector `e j`. -/
@[simp, grind =]
theorem inner_eigenvec_galerkinFlow (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N j : ℕ) (t : ℝ)
    (x : H) :
    ⟪e j, galerkinFlow e β N t x⟫_ℝ = if j < N then Real.exp (β j * t) * ⟪e j, x⟫_ℝ else 0 := by
  rw [galerkinFlow_apply, inner_sum]
  have hterm : ∀ k ∈ Finset.range N,
      ⟪e j, (Real.exp (β k * t) * ⟪e k, x⟫_ℝ) • e k⟫_ℝ =
        if k = j then Real.exp (β j * t) * ⟪e j, x⟫_ℝ else 0 := by
    intro k _
    rw [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal j k]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

/-- Action of `galerkinProj e N` on an eigenbasis vector `e k`. -/
@[simp, grind =]
theorem galerkinProj_eigenvec (e : HilbertBasis ℕ ℝ H) (N k : ℕ) :
    galerkinProj e N (e k) = if k < N then e k else 0 := by
  rw [galerkinProj_apply]
  have hterm : ∀ j ∈ Finset.range N, ⟪e j, e k⟫_ℝ • e j = if j = k then e k else 0 := by
    intro j _
    rw [orthonormal_iff_ite.mp e.orthonormal j k]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

/-- `galerkinProj e N x` always belongs to `galerkinSubspace e N`. -/
theorem galerkinProj_mem_galerkinSubspace (e : HilbertBasis ℕ ℝ H) (N : ℕ) (x : H) :
    galerkinProj e N x ∈ galerkinSubspace e N := by
  rw [galerkinProj_apply]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  exact Submodule.smul_mem _ _ (eigenvec_mem_galerkinSubspace e (Finset.mem_range.mp hk))

/-- Every vector in `galerkinSubspace e N` is fixed by `galerkinProj e N`. -/
theorem galerkinProj_eq_self_of_mem (e : HilbertBasis ℕ ℝ H) {N : ℕ} {x : H}
    (hx : x ∈ galerkinSubspace e N) : galerkinProj e N x = x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨k, hk, rfl⟩
    simp [galerkinProj_eigenvec, Set.mem_Iio.mp hk]
  · simp
  · intro u v _ _ hu hv
    rw [map_add, hu, hv]
  · intro c u _ hu
    rw [map_smul, hu]

/-- `galerkinProj e N` is idempotent: `Π_N (Π_N x) = Π_N x`. -/
@[simp, grind =]
theorem galerkinProj_idempotent (e : HilbertBasis ℕ ℝ H) (N : ℕ) (x : H) :
    galerkinProj e N (galerkinProj e N x) = galerkinProj e N x :=
  galerkinProj_eq_self_of_mem e (galerkinProj_mem_galerkinSubspace e N x)

/-- `galerkinProjPerp e N x` is orthogonal to `galerkinSubspace e N`. -/
theorem galerkinProjPerp_mem_orthogonal (e : HilbertBasis ℕ ℝ H) (N : ℕ) (x : H) :
    galerkinProjPerp e N x ∈ (galerkinSubspace e N)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨k, hk, rfl⟩
    simp [inner_eigenvec_galerkinProjPerp, Set.mem_Iio.mp hk]
  · simp
  · intro u v _ _ hu hv
    rw [inner_add_left, hu, hv, add_zero]
  · intro c u _ hu
    rw [inner_smul_left, hu, mul_zero]

/-- `galerkinProj e N` is symmetric with respect to the inner product. -/
theorem inner_galerkinProj_left (e : HilbertBasis ℕ ℝ H) (N : ℕ) (x y : H) :
    ⟪galerkinProj e N x, y⟫_ℝ = ⟪x, galerkinProj e N y⟫_ℝ := by
  simp only [galerkinProj_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    conj_trivial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_comm (e k) x, mul_comm]

/-- `galerkinProj e N` is self-adjoint in `H →L[ℝ] H`. -/
theorem galerkinProj_isSelfAdjoint [CompleteSpace H] (e : HilbertBasis ℕ ℝ H) (N : ℕ) :
    IsSelfAdjoint (galerkinProj e N) :=
  LinearMap.IsSymmetric.isSelfAdjoint fun x y ↦ inner_galerkinProj_left e N x y

/-- `galerkinSubspace e N` is finite-dimensional. -/
theorem finiteDimensional_galerkinSubspace (e : HilbertBasis ℕ ℝ H) (N : ℕ) :
    FiniteDimensional ℝ (galerkinSubspace e N) := by
  rw [galerkinSubspace_def]
  have hfin : (e '' Set.Iio N).Finite := (Set.finite_lt_nat N).image e
  exact FiniteDimensional.span_of_finite ℝ hfin

/-- `galerkinProj e N` coincides with Mathlib's orthogonal projection `Submodule.starProjection`
onto `galerkinSubspace e N`. -/
theorem galerkinProj_eq_starProjection (e : HilbertBasis ℕ ℝ H) (N : ℕ) :
    let _ : FiniteDimensional ℝ (galerkinSubspace e N) := finiteDimensional_galerkinSubspace e N
    let _ : CompleteSpace (galerkinSubspace e N) := FiniteDimensional.completeSpace ℝ _
    galerkinProj e N = (galerkinSubspace e N).starProjection := by
  intro instFin instComp
  ext x
  exact ((galerkinSubspace e N).eq_starProjection_of_mem_orthogonal
    (galerkinProj_mem_galerkinSubspace e N x) (galerkinProjPerp_mem_orthogonal e N x)).symm

/-- Squared norm of a finite linear combination of orthonormal vectors `e 0, ..., e (N - 1)`. -/
private lemma norm_sum_smul_eigenvec_sq (e : HilbertBasis ℕ ℝ H) (N : ℕ) (c : ℕ → ℝ) :
    ‖∑ k ∈ Finset.range N, c k • e k‖ ^ 2 = ∑ k ∈ Finset.range N, (c k) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [inner_smul_left, inner_sum, conj_trivial]
  have hterm : ∀ j ∈ Finset.range N, ⟪e k, c j • e j⟫_ℝ = if j = k then c k else 0 := by
    intro j _
    rw [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal k j]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hk, sq]

/-- Squared norm of `galerkinProj e N x` equals the finite partial Parseval sum. -/
theorem norm_galerkinProj_sq (e : HilbertBasis ℕ ℝ H) (N : ℕ) (x : H) :
    ‖galerkinProj e N x‖ ^ 2 = ∑ k ∈ Finset.range N, ⟪e k, x⟫_ℝ ^ 2 := by
  rw [galerkinProj_apply, norm_sum_smul_eigenvec_sq]

/-- Pythagorean decomposition `‖x‖² = ‖Π_N x‖² + ‖Π_N^⊥ x‖²`. -/
theorem norm_sq_eq_norm_galerkinProj_sq_add_perp (e : HilbertBasis ℕ ℝ H) (N : ℕ) (x : H) :
    ‖x‖ ^ 2 = ‖galerkinProj e N x‖ ^ 2 + ‖galerkinProjPerp e N x‖ ^ 2 := by
  have horth : ⟪galerkinProj e N x, galerkinProjPerp e N x⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (galerkinProjPerp_mem_orthogonal e N x) _
      (galerkinProj_mem_galerkinSubspace e N x)
  have hsplit : x = galerkinProj e N x + galerkinProjPerp e N x := by
    rw [galerkinProjPerp_apply, add_sub_cancel]
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, horth]
  ring

/-- `galerkinProj e N` has operator norm at most `1`. -/
theorem norm_galerkinProj_le_one (e : HilbertBasis ℕ ℝ H) (N : ℕ) :
    ‖galerkinProj e N‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖galerkinProj e N x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [norm_sq_eq_norm_galerkinProj_sq_add_perp e N x, sq_nonneg ‖galerkinProjPerp e N x‖]
  nlinarith [norm_nonneg (galerkinProj e N x), norm_nonneg x]

/-- `galerkinProjPerp e N` has operator norm at most `1`. -/
theorem norm_galerkinProjPerp_le_one (e : HilbertBasis ℕ ℝ H) (N : ℕ) :
    ‖galerkinProjPerp e N‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖galerkinProjPerp e N x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [norm_sq_eq_norm_galerkinProj_sq_add_perp e N x, sq_nonneg ‖galerkinProj e N x‖]
  nlinarith [norm_nonneg (galerkinProjPerp e N x), norm_nonneg x]

/-- Parseval tail formula: `‖Π_N^⊥ x‖² = ∑' k, ⟪e (k + N), x⟫²`. -/
theorem norm_galerkinProjPerp_sq_eq_tsum (e : HilbertBasis ℕ ℝ H) (N : ℕ) (x : H) :
    ‖galerkinProjPerp e N x‖ ^ 2 = ∑' k : ℕ, ⟪e (k + N), x⟫_ℝ ^ 2 := by
  have hparseval : HasSum (fun k : ℕ ↦ ⟪e k, x⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using e.hasSum_norm_sq_inner x
  have hsplit := hparseval.summable.sum_add_tsum_nat_add N
  rw [hparseval.tsum_eq, ← norm_galerkinProj_sq e N x,
    norm_sq_eq_norm_galerkinProj_sq_add_perp e N x] at hsplit
  linarith

/-- Strong convergence `Π_N x → x` as `N → ∞`. -/
theorem tendsto_galerkinProj (e : HilbertBasis ℕ ℝ H) (x : H) :
    Tendsto (fun N ↦ galerkinProj e N x) atTop (𝓝 x) := by
  have hsum : HasSum (fun k : ℕ ↦ ⟪e k, x⟫_ℝ • e k) x := by
    simpa only [e.repr_apply_apply] using e.hasSum_repr x
  simpa only [galerkinProj_apply] using hsum.tendsto_sum_nat

/-- Strong convergence `Π_N^⊥ x → 0` as `N → ∞`. -/
theorem tendsto_galerkinProjPerp (e : HilbertBasis ℕ ℝ H) (x : H) :
    Tendsto (fun N ↦ galerkinProjPerp e N x) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := x)).sub (tendsto_galerkinProj e x)
  simpa only [galerkinProjPerp_apply, sub_self] using h

/-- `galerkinFlow e β N t` commutes with `galerkinProj e N` and vanishes on `Π_N^⊥`. -/
theorem galerkinFlow_galerkinProj (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) (t : ℝ) (x : H) :
    galerkinFlow e β N t (galerkinProj e N x) = galerkinFlow e β N t x := by
  simp only [galerkinFlow_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  simp [hkN]

/-- Group law for `galerkinFlow`: `e^{L_N (s + t)} Π_N = e^{L_N s} Π_N ∘ e^{L_N t} Π_N`. -/
theorem galerkinFlow_add (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) (s t : ℝ) (x : H) :
    galerkinFlow e β N (s + t) x = galerkinFlow e β N s (galerkinFlow e β N t x) := by
  rw [galerkinFlow_apply, galerkinFlow_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  simp only [inner_eigenvec_galerkinFlow, hkN, ↓reduceIte, mul_add, Real.exp_add, mul_assoc]

/-- `galerkinFlow e β N 0 = galerkinProj e N`. -/
@[simp, grind =]
theorem galerkinFlow_zero (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) :
    galerkinFlow e β N 0 = galerkinProj e N := by
  ext x
  simp [galerkinFlow_apply, galerkinProj_apply]

/-- Time derivative of `t ↦ galerkinFlow e β N t x` is `galerkinGen e β N (galerkinFlow e β N t x)`.
-/
theorem hasDerivAt_galerkinFlow (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) (t : ℝ) (x : H) :
    HasDerivAt (fun s ↦ galerkinFlow e β N s x)
      (galerkinGen e β N (galerkinFlow e β N t x)) t := by
  have hfun : (fun s ↦ galerkinFlow e β N s x) =
      fun s ↦ ∑ k ∈ Finset.range N, (Real.exp (β k * s) * ⟪e k, x⟫_ℝ) • e k := by
    funext s; exact galerkinFlow_apply e β N s x
  rw [hfun]
  have hd : HasDerivAt (fun s ↦ ∑ k ∈ Finset.range N, (Real.exp (β k * s) * ⟪e k, x⟫_ℝ) • e k)
      (∑ k ∈ Finset.range N, (Real.exp (β k * t) * β k * ⟪e k, x⟫_ℝ) • e k) t := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hmul : HasDerivAt (fun s ↦ β k * s) (β k) t := by
      simpa using (hasDerivAt_id t).const_mul (β k)
    have hexp : HasDerivAt (fun s ↦ Real.exp (β k * s)) (Real.exp (β k * t) * β k) t :=
      hmul.exp
    exact (hexp.mul_const ⟪e k, x⟫_ℝ).smul_const (e k)
  refine hd.congr_deriv ?_
  rw [galerkinGen_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  simp only [inner_eigenvec_galerkinFlow, hkN, ↓reduceIte]
  congr 1; ring

/-- Operator norm bound `‖galerkinFlow e β N t‖ ≤ exp (β 0 * t)` for `0 ≤ t` and antitone `β`. -/
theorem norm_galerkinFlow_le (e : HilbertBasis ℕ ℝ H) {β : ℕ → ℝ} (hβ : Antitone β) (N : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖galerkinFlow e β N t‖ ≤ Real.exp (β 0 * t) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun x ↦ ?_
  have hsq : ‖galerkinFlow e β N t x‖ ^ 2 ≤ (Real.exp (β 0 * t) * ‖x‖) ^ 2 := by
    rw [galerkinFlow_apply, norm_sum_smul_eigenvec_sq]
    calc ∑ k ∈ Finset.range N, (Real.exp (β k * t) * ⟪e k, x⟫_ℝ) ^ 2
        ≤ ∑ k ∈ Finset.range N, (Real.exp (β 0 * t)) ^ 2 * ⟪e k, x⟫_ℝ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [mul_pow]
          have hle : Real.exp (β k * t) ≤ Real.exp (β 0 * t) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hβ (Nat.zero_le k)) ht)
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Real.exp_nonneg _) hle 2) (sq_nonneg _)
      _ = (Real.exp (β 0 * t)) ^ 2 * ∑ k ∈ Finset.range N, ⟪e k, x⟫_ℝ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = (Real.exp (β 0 * t)) ^ 2 * ‖galerkinProj e N x‖ ^ 2 := by
          rw [norm_galerkinProj_sq]
      _ ≤ (Real.exp (β 0 * t)) ^ 2 * ‖x‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          linarith [norm_sq_eq_norm_galerkinProj_sq_add_perp e N x,
            sq_nonneg ‖galerkinProjPerp e N x‖]
      _ = (Real.exp (β 0 * t) * ‖x‖) ^ 2 := by ring
  nlinarith [norm_nonneg (galerkinFlow e β N t x),
    mul_nonneg (Real.exp_nonneg (β 0 * t)) (norm_nonneg x)]

/-- Uniform stability bound: `‖T_N(t)‖ ≤ exp (max (β 0) 0 * t)` for `0 ≤ t` and antitone `β`. -/
theorem norm_galerkinSemigroupOp_le (e : HilbertBasis ℕ ℝ H) {β : ℕ → ℝ} (hβ : Antitone β) (N : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖galerkinSemigroupOp e β N t‖ ≤ Real.exp (max (β 0) 0 * t) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun x ↦ ?_
  have horth : ⟪galerkinFlow e β N t x, galerkinProjPerp e N x⟫_ℝ = 0 := by
    have hmem : galerkinFlow e β N t x ∈ galerkinSubspace e N := by
      rw [galerkinFlow_apply]
      exact Submodule.sum_mem _ fun k hk ↦
        Submodule.smul_mem _ _ (eigenvec_mem_galerkinSubspace e (Finset.mem_range.mp hk))
    exact (Submodule.mem_orthogonal _ _).mp (galerkinProjPerp_mem_orthogonal e N x) _ hmem
  have hexp0 : 1 ≤ Real.exp (max (β 0) 0 * t) :=
    Real.one_le_exp (mul_nonneg (le_max_right _ _) ht)
  have hexpb : Real.exp (β 0 * t) ≤ Real.exp (max (β 0) 0 * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)
  have hflow_le : ‖galerkinFlow e β N t x‖ ≤ Real.exp (β 0 * t) * ‖galerkinProj e N x‖ := by
    rw [← galerkinFlow_galerkinProj]
    exact (galerkinFlow e β N t).le_opNorm (galerkinProj e N x) |>.trans
      (mul_le_mul_of_nonneg_right (norm_galerkinFlow_le e hβ N ht) (norm_nonneg _))
  have hsq : ‖galerkinSemigroupOp e β N t x‖ ^ 2 ≤ (Real.exp (max (β 0) 0 * t) * ‖x‖) ^ 2 := by
    rw [galerkinSemigroupOp_apply, norm_add_sq_real, horth, mul_zero, add_zero]
    have h1 : ‖galerkinFlow e β N t x‖ ^ 2 ≤
        (Real.exp (max (β 0) 0 * t)) ^ 2 * ‖galerkinProj e N x‖ ^ 2 := by
      calc ‖galerkinFlow e β N t x‖ ^ 2
          ≤ (Real.exp (β 0 * t) * ‖galerkinProj e N x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hflow_le 2
        _ = (Real.exp (β 0 * t)) ^ 2 * ‖galerkinProj e N x‖ ^ 2 := mul_pow _ _ 2
        _ ≤ (Real.exp (max (β 0) 0 * t)) ^ 2 * ‖galerkinProj e N x‖ ^ 2 := by
            gcongr
    have h2 : ‖galerkinProjPerp e N x‖ ^ 2 ≤
        (Real.exp (max (β 0) 0 * t)) ^ 2 * ‖galerkinProjPerp e N x‖ ^ 2 := by
      have hsq1 : (1 : ℝ) ≤ (Real.exp (max (β 0) 0 * t)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖galerkinProjPerp e N x‖]
    calc ‖galerkinFlow e β N t x‖ ^ 2 + ‖galerkinProjPerp e N x‖ ^ 2
        ≤ (Real.exp (max (β 0) 0 * t)) ^ 2 *
            (‖galerkinProj e N x‖ ^ 2 + ‖galerkinProjPerp e N x‖ ^ 2) := by linarith
      _ = (Real.exp (max (β 0) 0 * t)) ^ 2 * ‖x‖ ^ 2 := by
          rw [← norm_sq_eq_norm_galerkinProj_sq_add_perp]
      _ = (Real.exp (max (β 0) 0 * t) * ‖x‖) ^ 2 := by ring
  nlinarith [norm_nonneg (galerkinSemigroupOp e β N t x),
    mul_nonneg (Real.exp_nonneg (max (β 0) 0 * t)) (norm_nonneg x)]

end GalerkinOperators

/-! ### 3. Spectral Semigroup Identities and Generator Consistency -/

section SpectralSemigroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Action of a $C_0$-semigroup on an eigenvector of its generator:
`S.realOperator t x = exp (μ * t) • x` for `0 ≤ t`. -/
theorem realOperator_eigenvec (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    {x : H} {μ : ℝ} (hx : x ∈ S.domain)
    (heig : S.generator ⟨x, by rw [S.generator_domain]; exact hx⟩ = μ • x)
    {t : ℝ} (ht : 0 ≤ t) :
    S.realOperator t x = Real.exp (μ * t) • x := by
  let u : ℝ → H := fun s ↦ Real.exp (μ * s) • x
  have hu_class : TauCeti.Semigroups.IsClassicalSolution S.generator x u := by
    rw [TauCeti.Semigroups.isClassicalSolution_iff]
    refine ⟨by simp [u], fun s ↦ (μ * Real.exp (μ * s)) • x, ?_, fun s _ ↦ ?_⟩
    · exact ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).smul continuous_const).continuousOn
    · have hdom : u s ∈ S.generator.domain := by
        rw [S.generator_domain]
        exact S.domain.smul_mem (Real.exp (μ * s)) hx
      refine ⟨hdom, ?_, ?_⟩
      · have hd : HasDerivAt (fun r ↦ Real.exp (μ * r) • x) ((Real.exp (μ * s) * μ) • x) s := by
          have hm : HasDerivAt (fun r ↦ μ * r) μ s := by
            simpa using (hasDerivAt_id s).const_mul μ
          exact hm.exp.smul_const x
        simpa [u, mul_comm] using hd.hasDerivWithinAt
      · have harg : (⟨u s, hdom⟩ : S.generator.domain) =
            Real.exp (μ * s) • ⟨x, by rw [S.generator_domain]; exact hx⟩ := by
          ext; rfl
        rw [harg, S.generator.map_smul, heig, smul_smul, mul_comm]
  exact (hu_class.eq_realOperator ht).symm

/-- Spectral representation of a $C_0$-semigroup with orthonormal eigenbasis `e` and eigenvalues
`β`: the `k`-th coordinate of `S.realOperator t x` is `exp (β k * t) * ⟪e k, x⟫` for `0 ≤ t`. -/
theorem inner_eigenvec_realOperator (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ)
    (heig : ∀ k, ∃ hk : e k ∈ S.domain,
      S.generator ⟨e k, by rw [S.generator_domain]; exact hk⟩ = β k • e k)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) (x : H) :
    ⟪e k, S.realOperator t x⟫_ℝ = Real.exp (β k * t) * ⟪e k, x⟫_ℝ := by
  have hsum : HasSum (fun j : ℕ ↦ ⟪e j, x⟫_ℝ • e j) x := by
    simpa only [e.repr_apply_apply] using e.hasSum_repr x
  have hSsum :
      HasSum (fun j : ℕ ↦ ⟪e j, x⟫_ℝ • S.realOperator t (e j)) (S.realOperator t x) := by
    simpa only [map_smul] using hsum.mapL (S.realOperator t)
  have hinner := hSsum.mapL (innerSL ℝ (e k))
  have hsingle : HasSum (fun j : ℕ ↦ ⟪e k, ⟪e j, x⟫_ℝ • S.realOperator t (e j)⟫_ℝ)
      (Real.exp (β k * t) * ⟪e k, x⟫_ℝ) := by
    have hfun : (fun j : ℕ ↦ ⟪e k, ⟪e j, x⟫_ℝ • S.realOperator t (e j)⟫_ℝ) =
        fun j ↦ if j = k then Real.exp (β k * t) * ⟪e k, x⟫_ℝ else 0 := by
      funext j
      obtain ⟨hj, hgj⟩ := heig j
      rw [realOperator_eigenvec S hj hgj ht, smul_smul, inner_smul_right,
        orthonormal_iff_ite.mp e.orthonormal k j]
      by_cases hjk : j = k
      · subst hjk; simp [mul_comm]
      · simp [hjk, Ne.symm hjk]
    rw [hfun]
    exact hasSum_ite_eq k (Real.exp (β k * t) * ⟪e k, x⟫_ℝ)
  exact hinner.unique hsingle

/-- Projection commutation `Π_N (S(t) x) = e^{L_N t} Π_N x` for `0 ≤ t`. -/
theorem galerkinProj_comp_realOperator (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ)
    (heig : ∀ k, ∃ hk : e k ∈ S.domain,
      S.generator ⟨e k, by rw [S.generator_domain]; exact hk⟩ = β k • e k)
    (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : H) :
    galerkinProj e N (S.realOperator t x) = galerkinFlow e β N t x := by
  rw [galerkinProj_apply, galerkinFlow_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_eigenvec_realOperator S e β heig ht k x]

/-- Commutation `S(t) (Π_N x) = e^{L_N t} Π_N x` for `0 ≤ t`. -/
theorem realOperator_comp_galerkinProj (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ)
    (heig : ∀ k, ∃ hk : e k ∈ S.domain,
      S.generator ⟨e k, by rw [S.generator_domain]; exact hk⟩ = β k • e k)
    (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : H) :
    S.realOperator t (galerkinProj e N x) = galerkinFlow e β N t x := by
  rw [galerkinProj_apply, map_sum, galerkinFlow_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨hk, hgk⟩ := heig k
  rw [map_smul, realOperator_eigenvec S hk hgk ht, smul_smul, mul_comm]

/-- Complementary projection commutes with the semigroup: `Π_N^⊥ (S(t) x) = S(t) (Π_N^⊥ x)`. -/
theorem galerkinProjPerp_comp_realOperator (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ)
    (heig : ∀ k, ∃ hk : e k ∈ S.domain,
      S.generator ⟨e k, by rw [S.generator_domain]; exact hk⟩ = β k • e k)
    (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : H) :
    galerkinProjPerp e N (S.realOperator t x) = S.realOperator t (galerkinProjPerp e N x) := by
  rw [galerkinProjPerp_apply, galerkinProjPerp_apply, map_sub,
    galerkinProj_comp_realOperator S e β heig N ht x,
    realOperator_comp_galerkinProj S e β heig N ht x]

/-- Spectral tail decay of the semigroup on high modes:
`‖Π_N^⊥ (S(t) x)‖ ≤ exp (β N * t) * ‖Π_N^⊥ x‖` for `0 ≤ t` and antitone `β`. -/
theorem norm_galerkinProjPerp_realOperator_le
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (e : HilbertBasis ℕ ℝ H) {β : ℕ → ℝ} (hβ : Antitone β)
    (heig : ∀ k, ∃ hk : e k ∈ S.domain,
      S.generator ⟨e k, by rw [S.generator_domain]; exact hk⟩ = β k • e k)
    (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : H) :
    ‖galerkinProjPerp e N (S.realOperator t x)‖ ≤
      Real.exp (β N * t) * ‖galerkinProjPerp e N x‖ := by
  have hsum_x : Summable (fun k : ℕ ↦ ⟪e (k + N), x⟫_ℝ ^ 2) := by
    have hparseval : Summable (fun k : ℕ ↦ ⟪e k, x⟫_ℝ ^ 2) := by
      simpa only [Real.norm_eq_abs, sq_abs] using e.summable_norm_sq_inner x
    exact hparseval.comp_injective (add_left_injective N)
  have hsum_Sx : Summable (fun k : ℕ ↦ ⟪e (k + N), S.realOperator t x⟫_ℝ ^ 2) := by
    have hparseval : Summable (fun k : ℕ ↦ ⟪e k, S.realOperator t x⟫_ℝ ^ 2) := by
      simpa only [Real.norm_eq_abs, sq_abs] using e.summable_norm_sq_inner (S.realOperator t x)
    exact hparseval.comp_injective (add_left_injective N)
  have hsq : ‖galerkinProjPerp e N (S.realOperator t x)‖ ^ 2 ≤
      (Real.exp (β N * t) * ‖galerkinProjPerp e N x‖) ^ 2 := by
    rw [norm_galerkinProjPerp_sq_eq_tsum, mul_pow, norm_galerkinProjPerp_sq_eq_tsum,
      ← tsum_mul_left]
    refine hsum_Sx.tsum_le_tsum (fun k ↦ ?_) (hsum_x.mul_left _)
    rw [inner_eigenvec_realOperator S e β heig ht (k + N) x, mul_pow]
    have hle : Real.exp (β (k + N) * t) ≤ Real.exp (β N * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hβ (Nat.le_add_left N k)) ht)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_nonneg _) hle 2) (sq_nonneg _)
  nlinarith [norm_nonneg (galerkinProjPerp e N (S.realOperator t x)),
    mul_nonneg (Real.exp_nonneg (β N * t)) (norm_nonneg (galerkinProjPerp e N x))]

/-- Strong generator consistency: for `φ ∈ S.domain`,
`galerkinGen e β N φ → S.generator ⟨φ, hφ⟩` as `N → ∞`. -/
theorem tendsto_galerkinGen_of_mem_domain (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ)
    (heig : ∀ k, ∃ hk : e k ∈ S.domain,
      S.generator ⟨e k, by rw [S.generator_domain]; exact hk⟩ = β k • e k)
    {φ : H} (hφ : φ ∈ S.domain) :
    Tendsto (fun N ↦ galerkinGen e β N φ) atTop
      (𝓝 (S.generator ⟨φ, by rw [S.generator_domain]; exact hφ⟩)) := by
  have hcoord : ∀ k : ℕ,
      ⟪e k, S.generator ⟨φ, by rw [S.generator_domain]; exact hφ⟩⟫_ℝ = β k * ⟪e k, φ⟫_ℝ := by
    intro k
    have hdiff : Tendsto
        (fun t : ℝ ↦ ⟪e k, (1 / t) • (S.realOperator t φ - φ)⟫_ℝ)
        (𝓝[>] (0 : ℝ))
        (𝓝 ⟪e k, S.generator ⟨φ, by rw [S.generator_domain]; exact hφ⟩⟫_ℝ) :=
      (innerSL ℝ (e k)).continuous.continuousAt.tendsto.comp (S.generator_tendsto ⟨φ, hφ⟩)
    have hexp_deriv : HasDerivAt (fun t : ℝ ↦ Real.exp (β k * t) * ⟪e k, φ⟫_ℝ)
        (β k * ⟪e k, φ⟫_ℝ) 0 := by
      have hm : HasDerivAt (fun t : ℝ ↦ β k * t) (β k) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (β k)
      simpa [mul_comm] using (hm.exp.mul_const ⟪e k, φ⟫_ℝ)
    have hslope := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Ioi 0)).mp
      hexp_deriv.hasDerivWithinAt
    have hlim2 : Tendsto
        (fun t : ℝ ↦ ⟪e k, (1 / t) • (S.realOperator t φ - φ)⟫_ℝ)
        (𝓝[>] (0 : ℝ)) (𝓝 (β k * ⟪e k, φ⟫_ℝ)) := by
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [slope_def_field, sub_zero, mul_zero, Real.exp_zero, one_mul,
        inner_smul_right, inner_sub_right, inner_eigenvec_realOperator S e β heig ht.le k φ]
      ring
    exact tendsto_nhds_unique hdiff hlim2
  have hproj := tendsto_galerkinProj e (S.generator ⟨φ, by rw [S.generator_domain]; exact hφ⟩)
  refine hproj.congr fun N ↦ ?_
  rw [galerkinProj_apply, galerkinGen_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hcoord k]

end SpectralSemigroup

end OptimalControl
