module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Fredholm.FiniteRank
import TauCeti.Analysis.Fredholm.Prod

/-!
# Augmented Jacobians and Keller Pseudo-Arclength Bordering

This module develops the functional-analytic and linear-algebraic foundations of Keller's
pseudo-arclength continuation and bordering theory for parameter-dependent equations
`F(u, λ) = 0` on real normed, Banach, and Hilbert spaces:
1. Parameter-augmented Jacobians `PaperLib.Bifurcation.augmentedJacobian A b : E × ℝ →L[ℝ] G`
   sending `(v, μ) ↦ A v + μ • b`, with exact kernel/range decompositions, Banach-space Fredholm
   index shift `(augmentedJacobian A b).index = A.index + 1`, the index-zero regular/fold
   dichotomy, finite-dimensional `EuclideanSpace ℝ (Fin N)` rank-`N` / 1D-nullspace
   specializations (plus the `N = 2`, `A = 0`, `b = e₀` sharpness counterexample), and Keller's
   simple-singular 2D-nullspace identity;
2. Keller's pseudo-arclength continuation map `PaperLib.Bifurcation.pseudoArclengthMap` and
   bordered linear operator `PaperLib.Bifurcation.borderedJacobian`, their Fréchet derivative
   bridge, Fredholm index preservation `(borderedJacobian A b du₀ dlam₀).index = A.index`,
   **Keller's Bordering Nonsingularity Theorem**, orientation-preserving tangent updates, regular
   Schur-complement bordering solves, and the higher-nullity / bifurcation **singular converse**;
3. Explicit finite- and infinite-dimensional regular, turning-point fold, and singular witnesses on
   `EuclideanSpace ℝ (Fin 2)` and `lp (fun _ : ℕ ↦ ℝ) 2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.Bifurcation.augmentedJacobian`, `PaperLib.Bifurcation.isFredholm_augmentedJacobian`,
  `PaperLib.Bifurcation.index_augmentedJacobian`,
  `PaperLib.Bifurcation.finrank_ker_eq_one_and_range_augmentedJacobian_eq_top_iff`,
  `PaperLib.Bifurcation.finrank_range_augmentedJacobian_euclidean_eq_iff`,
  `PaperLib.Bifurcation.augmentedJacobian_zero_euclidean_fin_two_sharpness`,
  `PaperLib.Bifurcation.finrank_ker_augmentedJacobian_eq_two_iff`.
- `PaperLib.Bifurcation.pseudoArclengthMap`, `PaperLib.Bifurcation.borderedJacobian`,
  `PaperLib.Bifurcation.hasStrictFDerivAt_pseudoArclengthMap`,
  `PaperLib.Bifurcation.hasFDerivAt_pseudoArclengthMap`,
  `PaperLib.Bifurcation.isFredholm_borderedJacobian`,
  `PaperLib.Bifurcation.index_borderedJacobian`,
  `PaperLib.Bifurcation.isInvertible_borderedJacobian_iff`,
  `PaperLib.Bifurcation.borderedJacobian_tangent_update`,
  `PaperLib.Bifurcation.isInvertible_borderedJacobian_iff_schur_ne_zero`,
  `PaperLib.Bifurcation.borderedJacobian_eq_iff_schur_solve`,
  `PaperLib.Bifurcation.ker_borderedJacobian_ne_bot_of_singular`.
- `PaperLib.Bifurcation.planarCoordProjOne`, `PaperLib.Bifurcation.planarQuadraticFoldMap`,
  `PaperLib.Bifurcation.isInvertible_borderedJacobian_planar_regular`,
  `PaperLib.Bifurcation.l2CoordProj`, `PaperLib.Bifurcation.l2FoldOperator`,
  `PaperLib.Bifurcation.l2CorankTwoOperator`,
  `PaperLib.Bifurcation.isInvertible_borderedJacobian_l2_regular`.

## References

- E. L. Allgower and K. Georg, *Introduction to Numerical Continuation Methods*, Classics in
  Applied Mathematics 45, SIAM, Philadelphia, PA, 2003, doi:10.1137/1.9780898719154.
- M. G. Crandall and P. H. Rabinowitz, *Bifurcation from simple eigenvalues*, J. Funct. Anal. 8
  (1971), 321–340, doi:10.1016/0022-1236(71)90015-2.
- J. M. Ortega and W. C. Rheinboldt, *Iterative Solution of Nonlinear Equations in Several
  Variables*, Classics in Applied Mathematics 30, SIAM, Philadelphia, PA, 2000,
  doi:10.1137/1.9780898719468.
-/

public section

open scoped InnerProductSpace

namespace PaperLib.Bifurcation

/-! ### 1. Parameter-Augmented Jacobians and Algebraic Kernel/Range Structure -/

section AugmentedJacobian

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The parameter-augmented Jacobian operator `J_aug(A, b) : (E × ℝ) →L[ℝ] G` sending `(v, μ)` to
`A v + μ • b`, for a continuous linear state operator `A : E →L[ℝ] G` and parameter sensitivity
vector `b : G`. -/
def augmentedJacobian (A : E →L[ℝ] G) (b : G) : (E × ℝ) →L[ℝ] G :=
  A.coprod (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) b)

/-- Definitional unfolding of `PaperLib.Bifurcation.augmentedJacobian`. -/
theorem augmentedJacobian_def (A : E →L[ℝ] G) (b : G) :
    augmentedJacobian A b =
      A.coprod (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) b) := by rfl

@[simp, grind =]
theorem augmentedJacobian_apply (A : E →L[ℝ] G) (b : G) (p : E × ℝ) :
    augmentedJacobian A b p = A p.1 + p.2 • b := by rfl

@[simp]
theorem augmentedJacobian_comp_inl (A : E →L[ℝ] G) (b : G) :
    (augmentedJacobian A b).comp (ContinuousLinearMap.inl ℝ E ℝ) = A := by
  ext v
  simp

@[simp]
theorem augmentedJacobian_zero_right (A : E →L[ℝ] G) :
    augmentedJacobian A 0 = A.comp (ContinuousLinearMap.fst ℝ E ℝ) :=
  ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp

/-- Every continuous linear operator `L : (E × ℝ) →L[ℝ] G` decomposes uniquely as
`augmentedJacobian (L.comp (inl ℝ E ℝ)) (L (0, 1))`. -/
theorem eq_augmentedJacobian (L : (E × ℝ) →L[ℝ] G) :
    L = augmentedJacobian (L.comp (ContinuousLinearMap.inl ℝ E ℝ)) (L (0, 1)) := by
  refine ContinuousLinearMap.ext fun ⟨v, μ⟩ ↦ ?_
  have hdecomp : ((v, μ) : E × ℝ) = (v, 0) + μ • ((0 : E), (1 : ℝ)) := by
    ext <;> simp
  calc
    L (v, μ) = L ((v, 0) + μ • ((0 : E), (1 : ℝ))) := congr_arg L hdecomp
    _ = L (v, 0) + μ • L (0, 1) := by rw [map_add, map_smul]
    _ = augmentedJacobian (L.comp (ContinuousLinearMap.inl ℝ E ℝ)) (L (0, 1)) (v, μ) := by rfl

/-- The Fréchet derivative of `F : E × ℝ → G` at `(u₀, lam₀)` equals the augmented Jacobian formed
from its partial state derivative and partial parameter derivative. -/
theorem fderiv_eq_augmentedJacobian (F : E × ℝ → G) (u₀ : E) (lam₀ : ℝ) :
    fderiv ℝ F (u₀, lam₀) =
      augmentedJacobian ((fderiv ℝ F (u₀, lam₀)).comp (ContinuousLinearMap.inl ℝ E ℝ))
        (fderiv ℝ F (u₀, lam₀) (0, 1)) :=
  eq_augmentedJacobian (fderiv ℝ F (u₀, lam₀))

/-- The range of `augmentedJacobian A b` is the sum `range A ⊔ ℝ ∙ b`. -/
theorem range_augmentedJacobian (A : E →L[ℝ] G) (b : G) :
    (augmentedJacobian A b).range = A.range ⊔ Submodule.span ℝ {b} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨v, μ⟩, rfl⟩
    exact Submodule.add_mem_sup ⟨v, rfl⟩ (Submodule.smul_mem _ μ (Submodule.subset_span rfl))
  · refine sup_le ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨(v, 0), by simp⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨(0, 1), by simp⟩

/-- When `b ∈ range A`, augmenting `A` by `b` leaves the range unchanged. -/
theorem range_augmentedJacobian_of_mem_range {A : E →L[ℝ] G} {b : G} (hb : b ∈ A.range) :
    (augmentedJacobian A b).range = A.range := by
  rw [range_augmentedJacobian, sup_eq_left, Submodule.span_singleton_le_iff_mem]
  exact hb

/-- Shear linear equivalence `(ker A × ℝ) ≃ₗ[ℝ] ker (augmentedJacobian A b)` sending
`(z, μ) ↦ (z - μ • w₀, μ)` whenever `A w₀ = b`. -/
def kerAugmentedJacobianEquivOfMemRange {A : E →L[ℝ] G} {b : G} {w₀ : E} (hw₀ : A w₀ = b) :
    (A.ker × ℝ) ≃ₗ[ℝ] (augmentedJacobian A b).ker where
  toFun q := ⟨(q.1.1 - q.2 • w₀, q.2), by
    have hq : A q.1.1 = 0 := LinearMap.mem_ker.mp q.1.2
    simp [LinearMap.mem_ker, hq, hw₀]⟩
  map_add' q₁ q₂ := by
    apply Subtype.ext
    ext
    · change (q₁.1.1 + q₂.1.1) - (q₁.2 + q₂.2) • w₀ =
        (q₁.1.1 - q₁.2 • w₀) + (q₂.1.1 - q₂.2 • w₀)
      rw [add_smul]
      abel
    · rfl
  map_smul' c q := by
    apply Subtype.ext
    ext
    · change c • q.1.1 - (c * q.2) • w₀ = c • (q.1.1 - q.2 • w₀)
      rw [smul_sub, mul_smul]
    · rfl
  invFun p := (⟨p.1.1 + p.1.2 • w₀, by
    have hp : A p.1.1 + p.1.2 • b = 0 := LinearMap.mem_ker.mp p.2
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_add, map_smul, hw₀]
    exact hp⟩, p.1.2)
  left_inv q := by
    ext
    · change q.1.1 - q.2 • w₀ + q.2 • w₀ = q.1.1
      abel
    · rfl
  right_inv p := by
    apply Subtype.ext
    ext
    · change p.1.1 + p.1.2 • w₀ - p.1.2 • w₀ = p.1.1
      abel
    · rfl

@[simp]
theorem kerAugmentedJacobianEquivOfMemRange_apply {A : E →L[ℝ] G} {b : G} {w₀ : E}
    (hw₀ : A w₀ = b) (q : A.ker × ℝ) :
    (kerAugmentedJacobianEquivOfMemRange hw₀ q : E × ℝ) = (q.1.1 - q.2 • w₀, q.2) := by rfl

@[simp]
theorem kerAugmentedJacobianEquivOfMemRange_symm_apply {A : E →L[ℝ] G} {b : G} {w₀ : E}
    (hw₀ : A w₀ = b) (p : (augmentedJacobian A b).ker) :
    ((kerAugmentedJacobianEquivOfMemRange hw₀).symm p).1.1 = p.1.1 + p.1.2 • w₀ ∧
      ((kerAugmentedJacobianEquivOfMemRange hw₀).symm p).2 = p.1.2 := by
  exact ⟨rfl, rfl⟩

/-- When `b ∈ range A` and `ker A` is finite-dimensional, augmenting `A` by `b` increases the
kernel dimension by `1`. -/
theorem finrank_ker_augmentedJacobian_of_mem_range {A : E →L[ℝ] G} {b : G}
    [FiniteDimensional ℝ A.ker] (hb : b ∈ A.range) :
    Module.finrank ℝ (augmentedJacobian A b).ker = Module.finrank ℝ A.ker + 1 := by
  obtain ⟨w₀, hw₀⟩ := hb
  rw [← (kerAugmentedJacobianEquivOfMemRange hw₀).finrank_eq, Module.finrank_prod,
    Module.finrank_self]

/-- When `b ∉ range A`, a pair `(v, μ)` lies in `ker (augmentedJacobian A b)` if and only if
`v ∈ ker A` and `μ = 0`. -/
theorem mem_ker_augmentedJacobian_iff_of_notMem_range {A : E →L[ℝ] G} {b : G}
    (hb : b ∉ A.range) {p : E × ℝ} :
    p ∈ (augmentedJacobian A b).ker ↔ p.1 ∈ A.ker ∧ p.2 = 0 := by
  constructor
  · intro hp
    have hp' : A p.1 + p.2 • b = 0 := by simpa [LinearMap.mem_ker] using hp
    have hμ : p.2 = 0 := by
      by_contra hne
      apply hb
      refine ⟨-(p.2⁻¹ • p.1), ?_⟩
      change A (-(p.2⁻¹ • p.1)) = b
      calc
        A (-(p.2⁻¹ • p.1)) = -(p.2⁻¹ • A p.1) := by rw [map_neg, map_smul]
        _ = -(p.2⁻¹ • -(p.2 • b)) := by rw [eq_neg_of_add_eq_zero_left hp']
        _ = b := by rw [smul_neg, neg_neg, inv_smul_smul₀ hne]
    refine ⟨?_, hμ⟩
    rw [hμ, zero_smul, add_zero] at hp'
    exact LinearMap.mem_ker.mpr hp'
  · rintro ⟨hv, hμ⟩
    have hv' : A p.1 = 0 := LinearMap.mem_ker.mp hv
    simp [LinearMap.mem_ker, hv', hμ]

/-- Linear equivalence `ker A ≃ₗ[ℝ] ker (augmentedJacobian A b)` sending `z ↦ (z, 0)` whenever
`b ∉ range A`. -/
def kerAugmentedJacobianEquivOfNotMemRange {A : E →L[ℝ] G} {b : G} (hb : b ∉ A.range) :
    A.ker ≃ₗ[ℝ] (augmentedJacobian A b).ker where
  toFun z := ⟨(z.1, 0), (mem_ker_augmentedJacobian_iff_of_notMem_range hb).mpr ⟨z.2, rfl⟩⟩
  map_add' _ _ := by apply Subtype.ext; ext <;> simp
  map_smul' _ _ := by apply Subtype.ext; ext <;> simp
  invFun p := ⟨p.1.1, ((mem_ker_augmentedJacobian_iff_of_notMem_range hb).mp p.2).1⟩
  left_inv _ := by ext; rfl
  right_inv p := by
    apply Subtype.ext
    ext
    · rfl
    · exact ((mem_ker_augmentedJacobian_iff_of_notMem_range hb).mp p.2).2.symm

@[simp]
theorem kerAugmentedJacobianEquivOfNotMemRange_apply {A : E →L[ℝ] G} {b : G}
    (hb : b ∉ A.range) (z : A.ker) :
    (kerAugmentedJacobianEquivOfNotMemRange hb z : E × ℝ) = (z.1, 0) := by rfl

@[simp]
theorem kerAugmentedJacobianEquivOfNotMemRange_symm_apply {A : E →L[ℝ] G} {b : G}
    (hb : b ∉ A.range) (p : (augmentedJacobian A b).ker) :
    ((kerAugmentedJacobianEquivOfNotMemRange hb).symm p : E) = p.1.1 := by rfl

/-- When `b ∉ range A`, `ker (augmentedJacobian A b)` has the same `finrank` as `ker A`. -/
theorem finrank_ker_augmentedJacobian_of_notMem_range {A : E →L[ℝ] G} {b : G}
    (hb : b ∉ A.range) :
    Module.finrank ℝ (augmentedJacobian A b).ker = Module.finrank ℝ A.ker :=
  (kerAugmentedJacobianEquivOfNotMemRange hb).symm.finrank_eq

/-- **Keller's Simple-Singular-Point 2D-Nullspace Identity**: for any Fredholm operator
`A : E →L[ℝ] G` between real normed spaces, `ker (augmentedJacobian A b)` has dimension `2` if and
only if either `dim ker A = 1` and `b ∈ range A` (simple bifurcation) or `dim ker A = 2` and
`b ∉ range A` (corank-two fold/isola point). -/
theorem finrank_ker_augmentedJacobian_eq_two_iff {A : E →L[ℝ] G} (hA : A.IsFredholm) (b : G) :
    Module.finrank ℝ (augmentedJacobian A b).ker = 2 ↔
      (Module.finrank ℝ A.ker = 1 ∧ b ∈ A.range) ∨
        (Module.finrank ℝ A.ker = 2 ∧ b ∉ A.range) := by
  have := hA.finite_ker
  by_cases hb : b ∈ A.range
  · rw [finrank_ker_augmentedJacobian_of_mem_range hb]
    constructor
    · intro h2
      exact Or.inl ⟨by omega, hb⟩
    · rintro (⟨h1, _⟩ | ⟨_, hnot⟩)
      · omega
      · exact False.elim (hnot hb)
  · rw [finrank_ker_augmentedJacobian_of_notMem_range hb]
    constructor
    · intro h2
      exact Or.inr ⟨h2, hb⟩
    · rintro (⟨_, hmem⟩ | ⟨h2, _⟩)
      · exact False.elim (hb hmem)
      · exact h2

/-! ### 2. Banach-Space Fredholm Index Shift and Regular/Fold Dichotomy -/

private theorem hasFiniteRange_paramRankOne (b : G) :
    LinearMap.HasFiniteRange
      (((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) b).comp
        (ContinuousLinearMap.snd ℝ E ℝ) : (E × ℝ) →L[ℝ] G) : (E × ℝ) →ₗ[ℝ] G) := by
  rw [LinearMap.HasFiniteRange, ← Module.Finite.iff_fg]
  have hle : LinearMap.range
      (((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) b).comp
        (ContinuousLinearMap.snd ℝ E ℝ) : (E × ℝ) →L[ℝ] G) : (E × ℝ) →ₗ[ℝ] G) ≤
      Submodule.span ℝ {b} := by
    rintro _ ⟨⟨_, μ⟩, rfl⟩
    exact Submodule.smul_mem _ μ (Submodule.subset_span rfl)
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private theorem index_comp_fst {A : E →L[ℝ] G} (hA : A.IsFredholm) :
    (A.comp (ContinuousLinearMap.fst ℝ E ℝ)).index = A.index + 1 := by
  have := hA.finite_ker
  have hker_eq : (A.comp (ContinuousLinearMap.fst ℝ E ℝ)).ker =
      A.ker.prod (⊤ : Submodule ℝ ℝ) := by
    ext ⟨v, μ⟩
    simp
  have hrange_eq : (A.comp (ContinuousLinearMap.fst ℝ E ℝ)).range = A.range := by
    ext y
    exact ⟨fun ⟨⟨v, _⟩, hy⟩ ↦ ⟨v, hy⟩, fun ⟨v, hy⟩ ↦ ⟨(v, 0), hy⟩⟩
  have hfinrank_ker : Module.finrank ℝ (A.comp (ContinuousLinearMap.fst ℝ E ℝ)).ker =
      Module.finrank ℝ A.ker + 1 := by
    rw [hker_eq]
    calc
      Module.finrank ℝ ↥(A.ker.prod (⊤ : Submodule ℝ ℝ))
          = Module.finrank ℝ (↥A.ker × ↥(⊤ : Submodule ℝ ℝ)) :=
        (Submodule.prodEquiv A.ker (⊤ : Submodule ℝ ℝ)).finrank_eq
      _ = Module.finrank ℝ A.ker + 1 := by
        rw [Module.finrank_prod, finrank_top, Module.finrank_self]
  rw [ContinuousLinearMap.index_eq_finrank_sub, ContinuousLinearMap.index_eq_finrank_sub,
    hfinrank_ker, hrange_eq]
  push_cast
  ring

section Banach

variable [CompleteSpace E] [CompleteSpace G]

private theorem isFredholm_comp_fst {A : E →L[ℝ] G} (hA : A.IsFredholm) :
    (A.comp (ContinuousLinearMap.fst ℝ E ℝ)).IsFredholm := by
  have hker_eq : (A.comp (ContinuousLinearMap.fst ℝ E ℝ)).ker =
      A.ker.prod (⊤ : Submodule ℝ ℝ) := by
    ext ⟨v, μ⟩
    simp
  have hrange_eq : (A.comp (ContinuousLinearMap.fst ℝ E ℝ)).range = A.range := by
    ext y
    exact ⟨fun ⟨⟨v, _⟩, hy⟩ ↦ ⟨v, hy⟩, fun ⟨v, hy⟩ ↦ ⟨(v, 0), hy⟩⟩
  have := hA.finite_ker
  have := hA.finite_coker
  refine ContinuousLinearMap.IsFredholm.of_finite_ker_coker _ ?_ ?_
  · rw [hker_eq]
    exact (Submodule.prodEquiv A.ker (⊤ : Submodule ℝ ℝ)).symm.finiteDimensional
  · rw [hrange_eq]
    exact hA.finite_coker

/-- When `A : E →L[ℝ] G` is Fredholm between real Banach spaces, the augmented Jacobian
`augmentedJacobian A b` is Fredholm for every `b : G`. -/
theorem isFredholm_augmentedJacobian {A : E →L[ℝ] G} (hA : A.IsFredholm) (b : G) :
    (augmentedJacobian A b).IsFredholm := by
  have hsplit : augmentedJacobian A b =
      A.comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) b).comp
          (ContinuousLinearMap.snd ℝ E ℝ) :=
    ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp
  rw [hsplit]
  exact (isFredholm_comp_fst hA).add_hasFiniteRange (hasFiniteRange_paramRankOne b)

/-- When `A : E →L[ℝ] G` is Fredholm between real Banach spaces, augmenting `A` by a single scalar
parameter increases its Fredholm index by `1`: `(augmentedJacobian A b).index = A.index + 1`. -/
theorem index_augmentedJacobian {A : E →L[ℝ] G} (hA : A.IsFredholm) (b : G) :
    (augmentedJacobian A b).index = A.index + 1 := by
  have hsplit : augmentedJacobian A b =
      A.comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) b).comp
          (ContinuousLinearMap.snd ℝ E ℝ) :=
    ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp
  rw [hsplit, ContinuousLinearMap.index_add_of_hasFiniteRange (isFredholm_comp_fst hA)
    (hasFiniteRange_paramRankOne b), index_comp_fst hA]

/-- For a Fredholm operator `A` of index `0` between real Banach spaces, `augmentedJacobian A b` is
surjective if and only if its kernel has dimension `1`. -/
theorem surjective_augmentedJacobian_iff_finrank_ker_eq_one {A : E →L[ℝ] G} (hA : A.IsFredholm)
    (h0 : A.index = 0) (b : G) :
    Function.Surjective (augmentedJacobian A b) ↔
      Module.finrank ℝ (augmentedJacobian A b).ker = 1 := by
  have hF := isFredholm_augmentedJacobian hA b
  have := hF.finite_coker
  have hind : (augmentedJacobian A b).index = 1 := by
    rw [index_augmentedJacobian hA b, h0, zero_add]
  rw [ContinuousLinearMap.index_eq_finrank_sub] at hind
  constructor
  · intro hsurj
    have htop : (augmentedJacobian A b).range = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hcoker : Module.finrank ℝ (G ⧸ (augmentedJacobian A b).range) = 0 := by
      rw [htop]
      exact Module.finrank_zero_of_subsingleton
    omega
  · intro hker1
    have hcoker : Module.finrank ℝ (G ⧸ (augmentedJacobian A b).range) = 0 := by omega
    have htop : (augmentedJacobian A b).range = ⊤ :=
      Submodule.Quotient.subsingleton_iff.mp (Module.finrank_zero_iff.mp hcoker)
    exact LinearMap.range_eq_top.mp htop

/-- **Regular/Fold Dichotomy for Index-Zero Fredholm Operators**: for `A : E →L[ℝ] G` Fredholm of
index `0` between real Banach spaces, `ker (augmentedJacobian A b)` is one-dimensional and
`range (augmentedJacobian A b) = ⊤` if and only if either `A` is invertible or `ker A` is
one-dimensional with `b ∉ range A`. -/
theorem finrank_ker_eq_one_and_range_augmentedJacobian_eq_top_iff {A : E →L[ℝ] G}
    (hA : A.IsFredholm) (h0 : A.index = 0) (b : G) :
    Module.finrank ℝ (augmentedJacobian A b).ker = 1 ∧ (augmentedJacobian A b).range = ⊤ ↔
      A.IsInvertible ∨ (Module.finrank ℝ A.ker = 1 ∧ b ∉ A.range) := by
  have := hA.finite_ker
  have hsurj_iff : (augmentedJacobian A b).range = ⊤ ↔
      Module.finrank ℝ (augmentedJacobian A b).ker = 1 :=
    LinearMap.range_eq_top.trans (surjective_augmentedJacobian_iff_finrank_ker_eq_one hA h0 b)
  have hker_iff : Module.finrank ℝ (augmentedJacobian A b).ker = 1 ↔
      A.IsInvertible ∨ (Module.finrank ℝ A.ker = 1 ∧ b ∉ A.range) := by
    by_cases hb : b ∈ A.range
    · rw [finrank_ker_augmentedJacobian_of_mem_range hb]
      constructor
      · intro h1
        left
        have hker0 : Module.finrank ℝ A.ker = 0 := by omega
        have hinj : Function.Injective A :=
          LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
        exact hA.isInvertible_of_injective_of_index_eq_zero hinj h0
      · rintro (hinv | ⟨_, hnot⟩)
        · have hinj : Function.Injective A := hinv.bijective.injective
          have hker0 : Module.finrank ℝ A.ker = 0 :=
            Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot.mpr hinj)
          omega
        · exact False.elim (hnot hb)
    · rw [finrank_ker_augmentedJacobian_of_notMem_range hb]
      constructor
      · intro h1
        exact Or.inr ⟨h1, hb⟩
      · rintro (hinv | ⟨h1, _⟩)
        · exact False.elim (hb (hinv.bijective.surjective b))
        · exact h1
  exact ⟨fun ⟨h1, _⟩ ↦ hker_iff.mp h1, fun h ↦ ⟨hker_iff.mpr h, hsurj_iff.mpr (hker_iff.mpr h)⟩⟩

/-- Kernel-dimension form of the index-zero regular/fold dichotomy for `augmentedJacobian A b`. -/
theorem finrank_ker_augmentedJacobian_eq_one_iff {A : E →L[ℝ] G} (hA : A.IsFredholm)
    (h0 : A.index = 0) (b : G) :
    Module.finrank ℝ (augmentedJacobian A b).ker = 1 ↔
      A.IsInvertible ∨ (Module.finrank ℝ A.ker = 1 ∧ b ∉ A.range) := by
  rw [← finrank_ker_eq_one_and_range_augmentedJacobian_eq_top_iff hA h0 b]
  refine ⟨fun h1 ↦ ⟨h1, LinearMap.range_eq_top.mpr
    ((surjective_augmentedJacobian_iff_finrank_ker_eq_one hA h0 b).mpr h1)⟩, And.left⟩

/-- Surjectivity form of the index-zero regular/fold dichotomy for `augmentedJacobian A b`. -/
theorem range_augmentedJacobian_eq_top_iff {A : E →L[ℝ] G} (hA : A.IsFredholm)
    (h0 : A.index = 0) (b : G) :
    (augmentedJacobian A b).range = ⊤ ↔
      A.IsInvertible ∨ (Module.finrank ℝ A.ker = 1 ∧ b ∉ A.range) :=
  LinearMap.range_eq_top.trans <|
    (surjective_augmentedJacobian_iff_finrank_ker_eq_one hA h0 b).trans
      (finrank_ker_augmentedJacobian_eq_one_iff hA h0 b)

/-- When `A` is Fredholm of index `0` and `dim ker (augmentedJacobian A b) = 2`, the cokernel
`G ⧸ range (augmentedJacobian A b)` has dimension `1`. -/
theorem finrank_coker_augmentedJacobian_eq_one_of_finrank_ker_eq_two {A : E →L[ℝ] G}
    (hA : A.IsFredholm) (h0 : A.index = 0) {b : G}
    (h2 : Module.finrank ℝ (augmentedJacobian A b).ker = 2) :
    Module.finrank ℝ (G ⧸ (augmentedJacobian A b).range) = 1 := by
  have hind : (augmentedJacobian A b).index = 1 := by
    rw [index_augmentedJacobian hA b, h0, zero_add]
  rw [ContinuousLinearMap.index_eq_finrank_sub, h2] at hind
  omega

end Banach

end AugmentedJacobian

/-! ### 3. Finite-Dimensional `EuclideanSpace ℝ (Fin N)` Specialization and `N = 2` Sharpness -/

section EuclideanSpecialization

/-- On `EuclideanSpace ℝ (Fin N)`, `augmentedJacobian A b` has full rank `N` if and only if either
`A` is invertible or `dim ker A = 1` and `b ∉ range A`. -/
theorem finrank_range_augmentedJacobian_euclidean_eq_iff {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b : EuclideanSpace ℝ (Fin N)) :
    Module.finrank ℝ (augmentedJacobian A b).range = N ↔
      A.IsInvertible ∨ (Module.finrank ℝ A.ker = 1 ∧ b ∉ A.range) := by
  have hA : A.IsFredholm := ContinuousLinearMap.isFredholm_of_finiteDimensional A
  have h0 : A.index = 0 := by
    rw [ContinuousLinearMap.index_eq_of_finiteDimensional, sub_self]
  have htop_iff : Module.finrank ℝ (augmentedJacobian A b).range = N ↔
      (augmentedJacobian A b).range = ⊤ := by
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by simp
    constructor
    · intro hN
      exact Submodule.eq_top_of_finrank_eq (hN.trans hdim.symm)
    · intro htop
      rw [htop, finrank_top, hdim]
  rw [htop_iff, range_augmentedJacobian_eq_top_iff hA h0 b]

/-- On `EuclideanSpace ℝ (Fin N)`, `ker (augmentedJacobian A b)` has dimension `1` if and only if
either `A` is invertible or `dim ker A = 1` and `b ∉ range A`. -/
theorem finrank_ker_augmentedJacobian_euclidean_eq_one_iff {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b : EuclideanSpace ℝ (Fin N)) :
    Module.finrank ℝ (augmentedJacobian A b).ker = 1 ↔
      A.IsInvertible ∨ (Module.finrank ℝ A.ker = 1 ∧ b ∉ A.range) := by
  have hA : A.IsFredholm := ContinuousLinearMap.isFredholm_of_finiteDimensional A
  have h0 : A.index = 0 := by
    rw [ContinuousLinearMap.index_eq_of_finiteDimensional, sub_self]
  exact finrank_ker_augmentedJacobian_eq_one_iff hA h0 b

/-- **Rank-Deficiency Sharpness Counterexample on `ℝ²`**: for `A = 0` and `b = e₀ = (1, 0)` on
`EuclideanSpace ℝ (Fin 2)`, one has `b ∉ range A`, yet `dim ker A = 2 ≠ 1`,
`dim range (augmentedJacobian 0 e₀) = 1 < 2`, and `dim ker (augmentedJacobian 0 e₀) = 2`, proving
that `b ∉ range A` alone does not imply full rank `N` without `dim ker A = 1`. -/
theorem augmentedJacobian_zero_euclidean_fin_two_sharpness :
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 0
    let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    b ∉ A.range ∧
      Module.finrank ℝ A.ker = 2 ∧
      Module.finrank ℝ (augmentedJacobian A b).range = 1 ∧
      Module.finrank ℝ (augmentedJacobian A b).ker = 2 := by
  intro A b
  have hb_ne : b ≠ 0 := by
    intro h
    have h0 : b 0 = 0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [b] at h0
  have hb_notMem : b ∉ A.range := by
    simp [A, hb_ne]
  have hkerA : Module.finrank ℝ A.ker = 2 := by
    have htop : A.ker = ⊤ := LinearMap.ker_zero
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  have hrange : (augmentedJacobian A b).range = Submodule.span ℝ {b} := by
    rw [range_augmentedJacobian]
    simp [A]
  refine ⟨hb_notMem, hkerA, ?_, ?_⟩
  · rw [hrange, finrank_span_singleton hb_ne]
  · rw [finrank_ker_augmentedJacobian_of_notMem_range hb_notMem, hkerA]

end EuclideanSpecialization

/-! ### 4. Keller's Pseudo-Arclength Continuation Map and Bordered Nonsingularity Theorem -/

private theorem norm_sq_add_sq_pos_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    {du₀ : E} {dlam₀ : ℝ} (hne : (du₀, dlam₀) ≠ 0) :
    0 < ‖du₀‖ ^ 2 + dlam₀ ^ 2 := by
  by_cases hdu : du₀ = 0
  · have hdlam : dlam₀ ≠ 0 := fun hd ↦ hne (Prod.ext hdu hd)
    have : 0 < dlam₀ ^ 2 := sq_pos_of_ne_zero hdlam
    positivity
  · have : 0 < ‖du₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdu)
    positivity

section PseudoArclengthDef

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Keller's pseudo-arclength continuation map
`𝒫(u, λ) = (F(u, λ), ⟪u - u₀, du₀⟫_ℝ + (λ - lam₀) * dlam₀ - ds)` on `E × ℝ → G × ℝ`. -/
def pseudoArclengthMap (F : E × ℝ → G) (u₀ : E) (lam₀ : ℝ) (du₀ : E) (dlam₀ ds : ℝ)
    (p : E × ℝ) : G × ℝ :=
  (F p, ⟪p.1 - u₀, du₀⟫_ℝ + (p.2 - lam₀) * dlam₀ - ds)

/-- Definitional unfolding of `PaperLib.Bifurcation.pseudoArclengthMap`. -/
theorem pseudoArclengthMap_def (F : E × ℝ → G) (u₀ : E) (lam₀ : ℝ) (du₀ : E) (dlam₀ ds : ℝ) :
    pseudoArclengthMap F u₀ lam₀ du₀ dlam₀ ds =
      fun p ↦ (F p, ⟪p.1 - u₀, du₀⟫_ℝ + (p.2 - lam₀) * dlam₀ - ds) := by rfl

@[simp, grind =]
theorem pseudoArclengthMap_apply (F : E × ℝ → G) (u₀ : E) (lam₀ : ℝ) (du₀ : E) (dlam₀ ds : ℝ)
    (p : E × ℝ) :
    pseudoArclengthMap F u₀ lam₀ du₀ dlam₀ ds p =
      (F p, ⟪p.1 - u₀, du₀⟫_ℝ + (p.2 - lam₀) * dlam₀ - ds) := by rfl

end PseudoArclengthDef

section BorderedJacobian

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Keller's bordered Jacobian operator `𝒥(A, b; du₀, dlam₀) : (E × ℝ) →L[ℝ] (G × ℝ)` sending
`(v, μ)` to `(A v + μ • b, ⟪v, du₀⟫_ℝ + μ * dlam₀)`. -/
noncomputable def borderedJacobian (A : E →L[ℝ] G) (b : G) (du₀ : E) (dlam₀ : ℝ) :
    (E × ℝ) →L[ℝ] G × ℝ :=
  (augmentedJacobian A b).prod
    ((innerSL ℝ du₀).coprod (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) dlam₀))

/-- Definitional unfolding of `PaperLib.Bifurcation.borderedJacobian`. -/
theorem borderedJacobian_def (A : E →L[ℝ] G) (b : G) (du₀ : E) (dlam₀ : ℝ) :
    borderedJacobian A b du₀ dlam₀ =
      (augmentedJacobian A b).prod
        ((innerSL ℝ du₀).coprod
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) dlam₀)) := by rfl

@[simp, grind =]
theorem borderedJacobian_apply (A : E →L[ℝ] G) (b : G) (du₀ : E) (dlam₀ : ℝ) (p : E × ℝ) :
    borderedJacobian A b du₀ dlam₀ p = (A p.1 + p.2 • b, ⟪p.1, du₀⟫_ℝ + p.2 * dlam₀) := by
  simp [borderedJacobian_def, real_inner_comm]

@[simp]
theorem fst_comp_borderedJacobian (A : E →L[ℝ] G) (b : G) (du₀ : E) (dlam₀ : ℝ) :
    (ContinuousLinearMap.fst ℝ G ℝ).comp (borderedJacobian A b du₀ dlam₀) =
      augmentedJacobian A b := by rfl

private theorem hasStrictFDerivAt_arclengthConstraint (u₀ du₀ : E) (lam₀ dlam₀ ds : ℝ) :
    HasStrictFDerivAt (fun p : E × ℝ ↦ ⟪p.1 - u₀, du₀⟫_ℝ + (p.2 - lam₀) * dlam₀ - ds)
      ((innerSL ℝ du₀).coprod
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) dlam₀))
      (u₀, lam₀) := by
  let L : (E × ℝ) →L[ℝ] ℝ :=
    (innerSL ℝ du₀).coprod (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) dlam₀)
  have hfun : (fun p : E × ℝ ↦ ⟪p.1 - u₀, du₀⟫_ℝ + (p.2 - lam₀) * dlam₀ - ds) =
      fun p : E × ℝ ↦ L p - (L (u₀, lam₀) + ds) := by
    ext ⟨u, lam⟩
    simp [L, inner_sub_left, real_inner_comm]
    ring
  rw [hfun]
  simpa using L.hasStrictFDerivAt.sub_const (L (u₀, lam₀) + ds)

/-- Strict Fréchet differentiability of Keller's pseudo-arclength continuation map at `(u₀, lam₀)`
with derivative `borderedJacobian A b du₀ dlam₀`. -/
theorem hasStrictFDerivAt_pseudoArclengthMap {F : E × ℝ → G} {A : E →L[ℝ] G} {b : G}
    {u₀ : E} {lam₀ : ℝ} (hF : HasStrictFDerivAt F (augmentedJacobian A b) (u₀, lam₀))
    (du₀ : E) (dlam₀ ds : ℝ) :
    HasStrictFDerivAt (pseudoArclengthMap F u₀ lam₀ du₀ dlam₀ ds)
      (borderedJacobian A b du₀ dlam₀) (u₀, lam₀) :=
  hF.prodMk (hasStrictFDerivAt_arclengthConstraint u₀ du₀ lam₀ dlam₀ ds)

/-- Fréchet differentiability of Keller's pseudo-arclength continuation map at `(u₀, lam₀)` with
derivative `borderedJacobian A b du₀ dlam₀`. -/
theorem hasFDerivAt_pseudoArclengthMap {F : E × ℝ → G} {A : E →L[ℝ] G} {b : G}
    {u₀ : E} {lam₀ : ℝ} (hF : HasFDerivAt F (augmentedJacobian A b) (u₀, lam₀))
    (du₀ : E) (dlam₀ ds : ℝ) :
    HasFDerivAt (pseudoArclengthMap F u₀ lam₀ du₀ dlam₀ ds)
      (borderedJacobian A b du₀ dlam₀) (u₀, lam₀) :=
  hF.prodMk (hasStrictFDerivAt_arclengthConstraint u₀ du₀ lam₀ dlam₀ ds).hasFDerivAt

/-- Exact Fréchet derivative formula for `pseudoArclengthMap` at `(u₀, lam₀)`. -/
theorem fderiv_pseudoArclengthMap {F : E × ℝ → G} {A : E →L[ℝ] G} {b : G}
    {u₀ : E} {lam₀ : ℝ} (hF : HasFDerivAt F (augmentedJacobian A b) (u₀, lam₀))
    (du₀ : E) (dlam₀ ds : ℝ) :
    fderiv ℝ (pseudoArclengthMap F u₀ lam₀ du₀ dlam₀ ds) (u₀, lam₀) =
      borderedJacobian A b du₀ dlam₀ :=
  (hasFDerivAt_pseudoArclengthMap hF du₀ dlam₀ ds).fderiv

private noncomputable def borderPerturbation (b : G) (du₀ : E) (dlam₀ : ℝ) :
    (E × ℝ) →L[ℝ] G × ℝ :=
  ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) b).comp
    (ContinuousLinearMap.snd ℝ E ℝ)).prod
    ((innerSL ℝ du₀).coprod (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) dlam₀))

private theorem borderedJacobian_eq_prodMap_add (A : E →L[ℝ] G) (b : G) (du₀ : E) (dlam₀ : ℝ) :
    borderedJacobian A b du₀ dlam₀ =
      A.prodMap (0 : ℝ →L[ℝ] ℝ) + borderPerturbation b du₀ dlam₀ :=
  ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp [borderPerturbation])
    (by simp [borderPerturbation, real_inner_comm])

private theorem hasFiniteRange_borderPerturbation (b : G) (du₀ : E) (dlam₀ : ℝ) :
    LinearMap.HasFiniteRange (borderPerturbation b du₀ dlam₀ : (E × ℝ) →ₗ[ℝ] G × ℝ) := by
  rw [LinearMap.HasFiniteRange, ← Module.Finite.iff_fg]
  have hle : (borderPerturbation b du₀ dlam₀).range ≤
      Submodule.span ℝ {((b : G), (0 : ℝ)), ((0 : G), (1 : ℝ))} := by
    rintro _ ⟨⟨v, μ⟩, rfl⟩
    have hdecomp : (borderPerturbation b du₀ dlam₀ : (E × ℝ) →ₗ[ℝ] G × ℝ) (v, μ) =
        μ • ((b : G), (0 : ℝ)) + (⟪v, du₀⟫_ℝ + μ * dlam₀) • ((0 : G), (1 : ℝ)) := by
      ext <;> simp [borderPerturbation, real_inner_comm]
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ μ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have : FiniteDimensional ℝ (Submodule.span ℝ {((b : G), (0 : ℝ)), ((0 : G), (1 : ℝ))}) :=
    FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- When `A : E →L[ℝ] G` is Fredholm, Keller's bordered operator
`borderedJacobian A b du₀ dlam₀` is Fredholm for every `b`, `du₀`, and `dlam₀`. -/
theorem isFredholm_borderedJacobian {A : E →L[ℝ] G} (hA : A.IsFredholm) (b : G) (du₀ : E)
    (dlam₀ : ℝ) :
    (borderedJacobian A b du₀ dlam₀).IsFredholm := by
  rw [borderedJacobian_eq_prodMap_add]
  have h0 : (0 : ℝ →L[ℝ] ℝ).IsFredholm :=
    ContinuousLinearMap.isFredholm_of_finiteDimensional (0 : ℝ →L[ℝ] ℝ)
  exact (hA.prodMap h0).add_hasFiniteRange (hasFiniteRange_borderPerturbation b du₀ dlam₀)

/-- Keller bordering preserves the Fredholm index: when `A : E →L[ℝ] G` is Fredholm,
`(borderedJacobian A b du₀ dlam₀).index = A.index`. -/
theorem index_borderedJacobian {A : E →L[ℝ] G} (hA : A.IsFredholm) (b : G) (du₀ : E)
    (dlam₀ : ℝ) :
    (borderedJacobian A b du₀ dlam₀).index = A.index := by
  have := hA.finite_ker
  have := hA.finite_coker
  have h0 : (0 : ℝ →L[ℝ] ℝ).IsFredholm :=
    ContinuousLinearMap.isFredholm_of_finiteDimensional (0 : ℝ →L[ℝ] ℝ)
  rw [borderedJacobian_eq_prodMap_add,
    ContinuousLinearMap.index_add_of_hasFiniteRange (hA.prodMap h0)
      (hasFiniteRange_borderPerturbation b du₀ dlam₀),
    ContinuousLinearMap.index_prodMap, ContinuousLinearMap.index_zero, sub_self, add_zero]

/-- For any nonzero tangent vector `(du₀, dlam₀) ∈ ker (augmentedJacobian A b) \ {0}`, the
rescaled tangent `(‖du₀‖ ^ 2 + dlam₀ ^ 2)⁻¹ • (du₀, dlam₀)` solves the bordered tangent-update
equation `borderedJacobian A b du₀ dlam₀ p = (0, 1)`. -/
theorem borderedJacobian_tangent_update {A : E →L[ℝ] G} {b : G} {du₀ : E} {dlam₀ : ℝ}
    (htan : (du₀, dlam₀) ∈ (augmentedJacobian A b).ker) (hne : (du₀, dlam₀) ≠ 0) :
    borderedJacobian A b du₀ dlam₀ ((‖du₀‖ ^ 2 + dlam₀ ^ 2)⁻¹ • (du₀, dlam₀)) = (0, 1) := by
  have hpos : ‖du₀‖ ^ 2 + dlam₀ ^ 2 ≠ 0 := ne_of_gt (norm_sq_add_sq_pos_of_ne_zero hne)
  rw [map_smul, borderedJacobian_apply]
  have haug0 : A du₀ + dlam₀ • b = 0 := by simpa [LinearMap.mem_ker] using htan
  ext
  · simp [haug0]
  · simp only [Prod.smul_snd, real_inner_self_eq_norm_sq, smul_eq_mul]
    have hsq : ‖du₀‖ ^ 2 + dlam₀ * dlam₀ = ‖du₀‖ ^ 2 + dlam₀ ^ 2 := by ring
    rw [hsq, inv_mul_cancel₀ hpos]

/-- When `borderedJacobian A b du₀ dlam₀` is invertible along a nonzero tangent
`(du₀, dlam₀) ∈ ker (augmentedJacobian A b) \ {0}`, the tangent-update equation
`borderedJacobian A b du₀ dlam₀ p = (0, 1)` has the unique solution
`(‖du₀‖ ^ 2 + dlam₀ ^ 2)⁻¹ • (du₀, dlam₀)`. -/
theorem existsUnique_borderedJacobian_eq_zero_one {A : E →L[ℝ] G} {b : G} {du₀ : E} {dlam₀ : ℝ}
    (hinv : (borderedJacobian A b du₀ dlam₀).IsInvertible)
    (htan : (du₀, dlam₀) ∈ (augmentedJacobian A b).ker) (hne : (du₀, dlam₀) ≠ 0) :
    ∃! p : E × ℝ, borderedJacobian A b du₀ dlam₀ p = (0, 1) ∧
      p = (‖du₀‖ ^ 2 + dlam₀ ^ 2)⁻¹ • (du₀, dlam₀) := by
  refine ⟨(‖du₀‖ ^ 2 + dlam₀ ^ 2)⁻¹ • (du₀, dlam₀),
    ⟨borderedJacobian_tangent_update htan hne, rfl⟩, ?_⟩
  rintro p ⟨hp, _⟩
  exact hinv.bijective.injective (hp.trans (borderedJacobian_tangent_update htan hne).symm)

/-! ### 5. Keller's Nonsingularity Criterion, Schur Solve, and Singular Converse -/

section HilbertBanach

variable [CompleteSpace E] [CompleteSpace G]

/-- **Keller's Bordering Nonsingularity Theorem**: for `A : E →L[ℝ] G` Fredholm of index `0` from a
real Hilbert space `E` to a real Banach space `G` and any nonzero tangent vector
`(du₀, dlam₀) ∈ ker (augmentedJacobian A b) \ {0}`, Keller's bordered operator
`borderedJacobian A b du₀ dlam₀` is a topological linear isomorphism if and only if either `A` is
invertible or `dim ker A = 1` and `b ∉ range A`. -/
theorem isInvertible_borderedJacobian_iff {A : E →L[ℝ] G} (hA : A.IsFredholm) (h0 : A.index = 0)
    {b : G} {du₀ : E} {dlam₀ : ℝ} (htan : (du₀, dlam₀) ∈ (augmentedJacobian A b).ker)
    (hne : (du₀, dlam₀) ≠ 0) :
    (borderedJacobian A b du₀ dlam₀).IsInvertible ↔
      A.IsInvertible ∨ (Module.finrank ℝ A.ker = 1 ∧ b ∉ A.range) := by
  constructor
  · intro hinv
    have hsurjJ : Function.Surjective (borderedJacobian A b du₀ dlam₀) := hinv.bijective.surjective
    have hsurjAug : Function.Surjective (augmentedJacobian A b) := by
      intro y
      obtain ⟨p, hp⟩ := hsurjJ (y, 0)
      exact ⟨p, congr_arg Prod.fst hp⟩
    exact (range_augmentedJacobian_eq_top_iff hA h0 b).mp (LinearMap.range_eq_top.mpr hsurjAug)
  · intro hreg
    have hF : (borderedJacobian A b du₀ dlam₀).IsFredholm :=
      isFredholm_borderedJacobian hA b du₀ dlam₀
    have hind : (borderedJacobian A b du₀ dlam₀).index = 0 := by
      rw [index_borderedJacobian hA b du₀ dlam₀, h0]
    refine hF.isInvertible_of_injective_of_index_eq_zero ?_ hind
    refine LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun p hp ↦ ?_)
    have hp' : A p.1 + p.2 • b = 0 ∧ ⟪p.1, du₀⟫_ℝ + p.2 * dlam₀ = 0 := by
      simpa [LinearMap.mem_ker, Prod.mk_eq_zero] using hp
    have hp_aug : p ∈ (augmentedJacobian A b).ker := by
      simpa [LinearMap.mem_ker] using hp'.1
    have hker1 : Module.finrank ℝ (augmentedJacobian A b).ker = 1 :=
      (finrank_ker_augmentedJacobian_eq_one_iff hA h0 b).mpr hreg
    let tSub : (augmentedJacobian A b).ker := ⟨(du₀, dlam₀), htan⟩
    have htSub_ne : tSub ≠ 0 := fun h ↦ hne (congr_arg Subtype.val h)
    have := (isFredholm_augmentedJacobian hA b).finite_ker
    have hspan : Submodule.span ℝ {tSub} = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton htSub_ne).trans hker1.symm)
    have hp_mem : (⟨p, hp_aug⟩ : (augmentedJacobian A b).ker) ∈ Submodule.span ℝ {tSub} := by
      rw [hspan]
      trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hp_mem
    have hp_eq : p = c • (du₀, dlam₀) := (congr_arg Subtype.val hc).symm
    have hscal : c * (‖du₀‖ ^ 2 + dlam₀ ^ 2) = 0 := by
      have hp2 := hp'.2
      rw [hp_eq] at hp2
      simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, smul_eq_mul] at hp2
      linarith
    have hc0 : c = 0 :=
      (mul_eq_zero.mp hscal).resolve_right (ne_of_gt (norm_sq_add_sq_pos_of_ne_zero hne))
    rw [hp_eq, hc0, zero_smul]

end HilbertBanach

/-- **Regular Schur-Complement Bordering Criterion**: when `A : E →L[ℝ] G` comes from a continuous
linear equivalence `eA : E ≃L[ℝ] G`, Keller's bordered operator `borderedJacobian A b du₀ dlam₀` is
invertible if and only if the scalar Schur complement `dlam₀ - ⟪eA.symm b, du₀⟫_ℝ` is nonzero. -/
theorem isInvertible_borderedJacobian_iff_schur_ne_zero {A : E →L[ℝ] G} (eA : E ≃L[ℝ] G)
    (heA : (eA : E →L[ℝ] G) = A) (b : G) (du₀ : E) (dlam₀ : ℝ) :
    (borderedJacobian A b du₀ dlam₀).IsInvertible ↔ dlam₀ - ⟪eA.symm b, du₀⟫_ℝ ≠ 0 := by
  subst heA
  have hA : (eA : E →L[ℝ] G).IsFredholm := by
    simpa using (ContinuousLinearMap.IsFredholm.id (𝕜 := ℝ) (E := E)).equiv_comp eA
  have h0 : (eA : E →L[ℝ] G).index = 0 := ContinuousLinearEquiv.index_eq_zero eA
  have hF : (borderedJacobian (eA : E →L[ℝ] G) b du₀ dlam₀).IsFredholm :=
    isFredholm_borderedJacobian hA b du₀ dlam₀
  have hind : (borderedJacobian (eA : E →L[ℝ] G) b du₀ dlam₀).index = 0 := by
    rw [index_borderedJacobian hA b du₀ dlam₀, h0]
  constructor
  · intro hinv hΔ
    have hinj := hinv.bijective.injective
    have hker : borderedJacobian (eA : E →L[ℝ] G) b du₀ dlam₀ (-eA.symm b, 1) = 0 := by
      rw [borderedJacobian_apply]
      ext
      · simp
      · simp only [inner_neg_left, one_mul, Prod.snd_zero]
        linarith
    have hzero : ((-eA.symm b, (1 : ℝ)) : E × ℝ) = 0 :=
      hinj (hker.trans (map_zero _).symm)
    exact one_ne_zero (congr_arg Prod.snd hzero)
  · intro hΔ
    refine hF.isInvertible_of_injective_of_index_eq_zero ?_ hind
    refine LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun ⟨v, μ⟩ hp ↦ ?_)
    have hp' : eA v + μ • b = 0 ∧ ⟪v, du₀⟫_ℝ + μ * dlam₀ = 0 := by
      simpa [LinearMap.mem_ker, Prod.mk_eq_zero] using hp
    have hv : v = -(μ • eA.symm b) := by
      apply eA.injective
      rw [map_neg, map_smul, eA.apply_symm_apply]
      exact eq_neg_of_add_eq_zero_left hp'.1
    have hμ_eq : μ * (dlam₀ - ⟪eA.symm b, du₀⟫_ℝ) = 0 := by
      have hp2 := hp'.2
      rw [hv, inner_neg_left, inner_smul_left, RCLike.conj_to_real] at hp2
      linarith
    have hμ0 : μ = 0 := (mul_eq_zero.mp hμ_eq).resolve_right hΔ
    subst hμ0
    simp [hv]

/-- **Keller's Regular Schur-Complement Block Elimination Formula**: when `A = eA` is invertible
with nonzero Schur complement `Δ = dlam₀ - ⟪eA.symm b, du₀⟫_ℝ ≠ 0`, solving
`borderedJacobian A b du₀ dlam₀ (v, μ) = (r, σ)` reduces to the two state solves `eA.symm r` and
`eA.symm b`. -/
theorem borderedJacobian_eq_iff_schur_solve {A : E →L[ℝ] G} (eA : E ≃L[ℝ] G)
    (heA : (eA : E →L[ℝ] G) = A) {b r : G} {du₀ v : E} {dlam₀ σ μ : ℝ}
    (hΔ : dlam₀ - ⟪eA.symm b, du₀⟫_ℝ ≠ 0) :
    borderedJacobian A b du₀ dlam₀ (v, μ) = (r, σ) ↔
      μ = (σ - ⟪eA.symm r, du₀⟫_ℝ) / (dlam₀ - ⟪eA.symm b, du₀⟫_ℝ) ∧
        v = eA.symm r - μ • eA.symm b := by
  subst heA
  rw [borderedJacobian_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have hv : v = eA.symm r - μ • eA.symm b := by
      apply eA.injective
      rw [map_sub, map_smul, eA.apply_symm_apply, eA.apply_symm_apply, eq_sub_iff_add_eq]
      exact h1
    have hμ : μ * (dlam₀ - ⟪eA.symm b, du₀⟫_ℝ) = σ - ⟪eA.symm r, du₀⟫_ℝ := by
      have h2' : ⟪v, du₀⟫_ℝ + μ * dlam₀ = σ := h2
      rw [hv, inner_sub_left, inner_smul_left, RCLike.conj_to_real] at h2'
      linarith
    exact ⟨eq_div_of_mul_eq hΔ hμ, hv⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · simp
    · change ⟪eA.symm r - ((σ - ⟪eA.symm r, du₀⟫_ℝ) / (dlam₀ - ⟪eA.symm b, du₀⟫_ℝ)) • eA.symm b,
        du₀⟫_ℝ + (σ - ⟪eA.symm r, du₀⟫_ℝ) / (dlam₀ - ⟪eA.symm b, du₀⟫_ℝ) * dlam₀ = σ
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      have hmul :
          (σ - ⟪eA.symm r, du₀⟫_ℝ) / (dlam₀ - ⟪eA.symm b, du₀⟫_ℝ) *
            (dlam₀ - ⟪eA.symm b, du₀⟫_ℝ) = σ - ⟪eA.symm r, du₀⟫_ℝ :=
        div_mul_cancel₀ _ hΔ
      linarith

/-- **Singular Converse (Higher Nullity)**: whenever `1 < Module.rank ℝ A.ker` (either finite and
at least `2`, or infinite), `ker (borderedJacobian A b du₀ dlam₀)` is nontrivial for every choice
of `(du₀, dlam₀) ∈ E × ℝ`. -/
theorem ker_borderedJacobian_ne_bot_of_one_lt_rank {A : E →L[ℝ] G}
    (hker : 1 < Module.rank ℝ A.ker) (b : G) (du₀ : E) (dlam₀ : ℝ) :
    (borderedJacobian A b du₀ dlam₀).ker ≠ ⊥ := by
  obtain ⟨v₁, hv₁_ne0⟩ := rank_pos_iff_exists_ne_zero.mp (zero_lt_one.trans hker)
  obtain ⟨v₂, hind⟩ := exists_linearIndependent_pair_of_one_lt_rank hker hv₁_ne0
  have hv₁_ne : (v₁ : E) ≠ 0 := fun h0 ↦ hv₁_ne0 (Subtype.ext h0)
  let α₁ : ℝ := ⟪(v₁ : E), du₀⟫_ℝ
  let α₂ : ℝ := ⟪(v₂ : E), du₀⟫_ℝ
  rw [Submodule.ne_bot_iff]
  by_cases hα₁ : α₁ = 0
  · refine ⟨((v₁ : E), 0), ?_, fun h ↦ hv₁_ne (congr_arg Prod.fst h)⟩
    have hv₁_ker : A (v₁ : E) = 0 := LinearMap.mem_ker.mp v₁.2
    simp [LinearMap.mem_ker, hv₁_ker, α₁, hα₁]
  · let w : A.ker := α₁ • v₂ - α₂ • v₁
    have hw_ne : (w : E) ≠ 0 := by
      intro hw0
      have hcomb : (-α₂) • v₁ + α₁ • v₂ = 0 := by
        apply Subtype.ext
        simpa [w, sub_eq_add_neg, add_comm] using hw0
      have h1 : (![-α₂, α₁] : Fin 2 → ℝ) 1 = 0 :=
        Fintype.linearIndependent_iff.mp hind ![-α₂, α₁]
          (by simpa [Fin.sum_univ_two] using hcomb) 1
      exact hα₁ (by simpa using h1)
    refine ⟨((w : E), 0), ?_, fun h ↦ hw_ne (congr_arg Prod.fst h)⟩
    have hw_ker : A (w : E) = 0 := LinearMap.mem_ker.mp w.2
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, borderedJacobian_apply]
    ext
    · simp [hw_ker]
    · change ⟪α₁ • (v₂ : E) - α₂ • (v₁ : E), du₀⟫_ℝ + 0 * dlam₀ = 0
      simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real, zero_mul, add_zero]
      change α₁ * α₂ - α₂ * α₁ = 0
      ring

/-- **Singular Converse (`finrank` Form)**: whenever `1 < Module.finrank ℝ A.ker`,
`ker (borderedJacobian A b du₀ dlam₀)` is nontrivial for every `(du₀, dlam₀) ∈ E × ℝ`. -/
theorem ker_borderedJacobian_ne_bot_of_one_lt_finrank {A : E →L[ℝ] G}
    (hker : 1 < Module.finrank ℝ A.ker) (b : G) (du₀ : E) (dlam₀ : ℝ) :
    (borderedJacobian A b du₀ dlam₀).ker ≠ ⊥ :=
  ker_borderedJacobian_ne_bot_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank hker) b du₀ dlam₀

/-- **Singular Converse (Non-Transverse Bifurcation)**: whenever `A.ker ≠ ⊥` and `b ∈ A.range`,
`ker (borderedJacobian A b du₀ dlam₀)` is nontrivial for every `(du₀, dlam₀) ∈ E × ℝ`. -/
theorem ker_borderedJacobian_ne_bot_of_ker_ne_bot_of_mem_range {A : E →L[ℝ] G} {b : G}
    (hker : A.ker ≠ ⊥) (hb : b ∈ A.range) (du₀ : E) (dlam₀ : ℝ) :
    (borderedJacobian A b du₀ dlam₀).ker ≠ ⊥ := by
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  obtain ⟨w₀, hw₀⟩ := hb
  have hw₀' : A w₀ = b := hw₀
  let β₁ : ℝ := ⟪z, du₀⟫_ℝ
  let β₂ : ℝ := ⟪-w₀, du₀⟫_ℝ + dlam₀
  have hz_ker : A z = 0 := LinearMap.mem_ker.mp hz_mem
  rw [Submodule.ne_bot_iff]
  by_cases hβ₁ : β₁ = 0
  · refine ⟨(z, 0), ?_, fun h ↦ hz_ne (congr_arg Prod.fst h)⟩
    simp [LinearMap.mem_ker, hz_ker, β₁, hβ₁]
  · refine ⟨(-(β₁ • w₀) - β₂ • z, β₁), ?_, fun h ↦ hβ₁ (congr_arg Prod.snd h)⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, borderedJacobian_apply]
    ext
    · simp [hw₀', hz_ker]
    · dsimp only [β₁, β₂]
      simp only [inner_sub_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
        Prod.snd_zero]
      ring

/-- **Combined Singular Converse**: whenever either `1 < Module.rank ℝ A.ker` or
`A.ker ≠ ⊥ ∧ b ∈ A.range`, Keller's bordered operator `borderedJacobian A b du₀ dlam₀` has
nontrivial kernel for every bordering vector `(du₀, dlam₀) ∈ E × ℝ`. -/
theorem ker_borderedJacobian_ne_bot_of_singular {A : E →L[ℝ] G} {b : G}
    (hsing : 1 < Module.rank ℝ A.ker ∨ (A.ker ≠ ⊥ ∧ b ∈ A.range)) (du₀ : E) (dlam₀ : ℝ) :
    (borderedJacobian A b du₀ dlam₀).ker ≠ ⊥ :=
  hsing.elim (fun h ↦ ker_borderedJacobian_ne_bot_of_one_lt_rank h b du₀ dlam₀)
    (fun ⟨hk, hb⟩ ↦ ker_borderedJacobian_ne_bot_of_ker_ne_bot_of_mem_range hk hb du₀ dlam₀)

/-- Under the singular converse hypotheses, `borderedJacobian A b du₀ dlam₀` is never invertible
for any choice of `(du₀, dlam₀) ∈ E × ℝ`. -/
theorem not_isInvertible_borderedJacobian_of_singular {A : E →L[ℝ] G} {b : G}
    (hsing : 1 < Module.rank ℝ A.ker ∨ (A.ker ≠ ⊥ ∧ b ∈ A.range)) (du₀ : E) (dlam₀ : ℝ) :
    ¬ (borderedJacobian A b du₀ dlam₀).IsInvertible := by
  intro hinv
  exact ker_borderedJacobian_ne_bot_of_singular hsing du₀ dlam₀
    (LinearMap.ker_eq_bot.mpr hinv.bijective.injective)

end BorderedJacobian

/-! ### 6. Explicit Regular, Fold, and Singular Witnesses on `ℝ²` and `ℓ²(ℕ, ℝ)` -/

section PlanarWitnesses

/-- Orthogonal coordinate projection `P₁(x₀, x₁) = (0, x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarCoordProjOne :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- Definitional unfolding of `PaperLib.Bifurcation.planarCoordProjOne`. -/
theorem planarCoordProjOne_def :
    planarCoordProjOne =
      ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by rfl

@[simp, grind =]
theorem planarCoordProjOne_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarCoordProjOne x = x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by rfl

/-- Canonical planar quadratic fold map `F((x₀, x₁), λ) = (λ - x₀², x₁)` on
`EuclideanSpace ℝ (Fin 2) × ℝ`. -/
noncomputable def planarQuadraticFoldMap (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (p.2 - p.1 0 ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    p.1 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Definitional unfolding of `PaperLib.Bifurcation.planarQuadraticFoldMap`. -/
theorem planarQuadraticFoldMap_def (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    planarQuadraticFoldMap p =
      (p.2 - p.1 0 ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        p.1 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by rfl

@[simp, grind =]
theorem planarQuadraticFoldMap_apply (u : EuclideanSpace ℝ (Fin 2)) (lam : ℝ) :
    planarQuadraticFoldMap (u, lam) =
      (lam - u 0 ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        u 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by rfl

private theorem ker_planarCoordProjOne :
    planarCoordProjOne.ker = Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} := by
  ext x
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, planarCoordProjOne_apply,
    Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hx1 : x 1 = 0 := by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i <;> simp [hx1]
  · rintro ⟨c, rfl⟩
    simp

private theorem finrank_ker_planarCoordProjOne :
    Module.finrank ℝ planarCoordProjOne.ker = 1 := by
  have he0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at h0
  rw [ker_planarCoordProjOne, finrank_span_singleton he0]

/-- **Planar Regular Witness**: on `EuclideanSpace ℝ (Fin 2)`, Keller's bordered operator for
`A = id`, `b = e₀`, and tangent `(-e₀, 1)` is invertible. -/
theorem isInvertible_borderedJacobian_planar_regular :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    (borderedJacobian (.id ℝ (EuclideanSpace ℝ (Fin 2))) e₀ (-e₀) 1).IsInvertible := by
  intro e₀
  have hA : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).IsFredholm := .id
  have h0 : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).index = 0 :=
    ContinuousLinearMap.index_id
  have htan : (-e₀, (1 : ℝ)) ∈ (augmentedJacobian (.id ℝ _) e₀).ker := by
    simp [LinearMap.mem_ker]
  have hne : (-e₀, (1 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congr_arg Prod.snd h)
  exact (isInvertible_borderedJacobian_iff hA h0 htan hne).mpr
    (Or.inl ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩)

-- Planar fold bordering witness on `EuclideanSpace ℝ (Fin 2)`.
private theorem planar_fold_bordering_witness (ds : ℝ) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ¬ planarCoordProjOne.IsInvertible ∧
      Module.finrank ℝ planarCoordProjOne.ker = 1 ∧
      e₀ ∉ planarCoordProjOne.range ∧
      (e₀, (0 : ℝ)) ∈ (augmentedJacobian planarCoordProjOne e₀).ker ∧
      (e₀, (0 : ℝ)) ≠ 0 ∧
      (borderedJacobian planarCoordProjOne e₀ e₀ 0).IsInvertible ∧
      HasStrictFDerivAt (pseudoArclengthMap planarQuadraticFoldMap 0 0 e₀ 0 ds)
        (borderedJacobian planarCoordProjOne e₀ e₀ 0) (0, 0) := by
  intro e₀
  have he0_ne : e₀ ≠ 0 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [e₀] at h0
  have hnot_inv : ¬ planarCoordProjOne.IsInvertible := by
    intro hinv
    apply he0_ne
    exact hinv.bijective.injective (by simp [e₀])
  have he0_notMem : e₀ ∉ planarCoordProjOne.range := by
    rintro ⟨x, hx⟩
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx
    simp [e₀] at h0
  have htan : (e₀, (0 : ℝ)) ∈ (augmentedJacobian planarCoordProjOne e₀).ker := by
    simp [LinearMap.mem_ker, e₀]
  have hne : (e₀, (0 : ℝ)) ≠ 0 := fun h ↦ he0_ne (congr_arg Prod.fst h)
  have hA : planarCoordProjOne.IsFredholm :=
    ContinuousLinearMap.isFredholm_of_finiteDimensional planarCoordProjOne
  have h0 : planarCoordProjOne.index = 0 := by
    rw [ContinuousLinearMap.index_eq_of_finiteDimensional, sub_self]
  have hinvJ : (borderedJacobian planarCoordProjOne e₀ e₀ 0).IsInvertible :=
    (isInvertible_borderedJacobian_iff hA h0 htan hne).mpr
      (Or.inr ⟨finrank_ker_planarCoordProjOne, he0_notMem⟩)
  have hstrictF : HasStrictFDerivAt planarQuadraticFoldMap
      (augmentedJacobian planarCoordProjOne e₀) (0, 0) := by
    let l0 : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (.fst ℝ _ ℝ)
    let l1 : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (.fst ℝ _ ℝ)
    let l2 : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ := .snd ℝ _ ℝ
    have hsq_raw := (l0.hasStrictFDerivAt (x := (0, 0))).pow 2
    have hsq0 : ((2 : ℕ) • l0 (0, 0) ^ (2 - 1)) • l0 = 0 := by simp [l0]
    rw [hsq0] at hsq_raw
    have hcoord0_raw := (l2.hasStrictFDerivAt (x := (0, 0))).sub hsq_raw
    rw [sub_zero] at hcoord0_raw
    have hsum : HasStrictFDerivAt
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          (l2 p - l0 p ^ 2) • e₀ + l1 p • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (l2.smulRight e₀ + l1.smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) (0, 0) :=
      (hcoord0_raw.smul_const e₀).add
        ((l1.hasStrictFDerivAt (x := (0, 0))).smul_const
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    have hfun : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (l2 p - l0 p ^ 2) • e₀ + l1 p • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
        planarQuadraticFoldMap := by
      ext ⟨v, μ⟩ i
      fin_cases i <;> simp [planarQuadraticFoldMap_def, l0, l1, l2, e₀]
    have hderiv : l2.smulRight e₀ + l1.smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
        augmentedJacobian planarCoordProjOne e₀ := by
      refine ContinuousLinearMap.ext fun ⟨v, μ⟩ ↦ ?_
      ext i
      fin_cases i <;> simp [l1, l2, e₀, add_comm]
    rw [hfun, hderiv] at hsum
    exact hsum
  exact ⟨hnot_inv, finrank_ker_planarCoordProjOne, he0_notMem, htan, hne, hinvJ,
    hasStrictFDerivAt_pseudoArclengthMap hstrictF e₀ 0 ds⟩

-- Planar singular bifurcation witness on `EuclideanSpace ℝ (Fin 2)`.
private theorem planar_singular_bordering_witness :
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    e₁ ∈ planarCoordProjOne.range ∧
      Module.finrank ℝ (augmentedJacobian planarCoordProjOne e₁).ker = 2 ∧
      ∀ (du₀ : EuclideanSpace ℝ (Fin 2)) (dlam₀ : ℝ),
        (borderedJacobian planarCoordProjOne e₁ du₀ dlam₀).ker ≠ ⊥ := by
  intro e₁
  have he1_mem : e₁ ∈ planarCoordProjOne.range := ⟨e₁, by simp [e₁]⟩
  have hA : planarCoordProjOne.IsFredholm :=
    ContinuousLinearMap.isFredholm_of_finiteDimensional planarCoordProjOne
  have hker2 : Module.finrank ℝ (augmentedJacobian planarCoordProjOne e₁).ker = 2 :=
    (finrank_ker_augmentedJacobian_eq_two_iff hA e₁).mpr
      (Or.inl ⟨finrank_ker_planarCoordProjOne, he1_mem⟩)
  have hker_ne_bot : planarCoordProjOne.ker ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank ℝ planarCoordProjOne.ker = 0 := by rw [hbot, finrank_bot]
    linarith [finrank_ker_planarCoordProjOne]
  exact ⟨he1_mem, hker2, fun du₀ dlam₀ ↦
    ker_borderedJacobian_ne_bot_of_ker_ne_bot_of_mem_range hker_ne_bot he1_mem du₀ dlam₀⟩

end PlanarWitnesses

section L2Witnesses

/-- Rank-one orthogonal coordinate projection `Q_n(x) = ⟪x, δ_n⟫_ℝ • δ_n` onto the `n`-th standard
unit vector `δ_n = lp.single 2 n 1` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def l2CoordProj (n : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  ContinuousLinearMap.smulRight (innerSL ℝ (lp.single 2 n (1 : ℝ))) (lp.single 2 n (1 : ℝ))

/-- Definitional unfolding of `PaperLib.Bifurcation.l2CoordProj`. -/
theorem l2CoordProj_def (n : ℕ) :
    l2CoordProj n =
      ContinuousLinearMap.smulRight (innerSL ℝ (lp.single 2 n (1 : ℝ)))
        (lp.single 2 n (1 : ℝ)) := by rfl

@[simp, grind =]
theorem l2CoordProj_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2CoordProj n x = ⟪x, lp.single 2 n (1 : ℝ)⟫_ℝ • lp.single 2 n (1 : ℝ) := by
  simp [l2CoordProj_def, real_inner_comm]

/-- Infinite-dimensional corank-one Fredholm operator `id - Q₀` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def l2FoldOperator :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) - l2CoordProj 0

/-- Definitional unfolding of `PaperLib.Bifurcation.l2FoldOperator`. -/
theorem l2FoldOperator_def :
    l2FoldOperator = ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) - l2CoordProj 0 := by rfl

@[simp, grind =]
theorem l2FoldOperator_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2FoldOperator x = x - ⟪x, lp.single 2 0 (1 : ℝ)⟫_ℝ • lp.single 2 0 (1 : ℝ) := by
  simp [l2FoldOperator_def]

/-- Infinite-dimensional corank-two Fredholm operator `id - Q₀ - Q₁` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def l2CorankTwoOperator :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) - l2CoordProj 0 - l2CoordProj 1

/-- Definitional unfolding of `PaperLib.Bifurcation.l2CorankTwoOperator`. -/
theorem l2CorankTwoOperator_def :
    l2CorankTwoOperator =
      ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) - l2CoordProj 0 - l2CoordProj 1 := by rfl

@[simp, grind =]
theorem l2CorankTwoOperator_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2CorankTwoOperator x =
      x - ⟪x, lp.single 2 0 (1 : ℝ)⟫_ℝ • lp.single 2 0 (1 : ℝ) -
        ⟪x, lp.single 2 1 (1 : ℝ)⟫_ℝ • lp.single 2 1 (1 : ℝ) := by
  simp [l2CorankTwoOperator_def]

private theorem inner_lp_single_one (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪x, lp.single 2 n (1 : ℝ)⟫_ℝ = x n := by
  change ∑' i : ℕ, inner ℝ (x i) ((lp.single 2 n (1 : ℝ) : ℕ → ℝ) i) = x n
  rw [tsum_eq_single n]
  · simp
  · intro i hi
    simp [lp.single_apply, hi]

private theorem lp_single_one_ne_zero (n : ℕ) :
    (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) ≠ 0 := by
  intro h
  have hn : (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) n = 0 :=
    congr_arg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x n) h
  simp at hn

private theorem hasFiniteRange_neg_l2CoordProj (n : ℕ) :
    LinearMap.HasFiniteRange
      ((-l2CoordProj n : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :
        lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
  rw [LinearMap.HasFiniteRange, ← Module.Finite.iff_fg]
  let δn : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 n 1
  have hle : LinearMap.range
      ((-l2CoordProj n : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :
        lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ≤
      Submodule.span ℝ {δn} := by
    rintro _ ⟨x, rfl⟩
    change -(l2CoordProj n x) ∈ Submodule.span ℝ {δn}
    rw [l2CoordProj_apply, ← neg_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private theorem isFredholm_l2FoldOperator : l2FoldOperator.IsFredholm := by
  have hrw : l2FoldOperator = .id ℝ _ + (-l2CoordProj 0) := sub_eq_add_neg _ _
  rw [hrw]
  exact ContinuousLinearMap.IsFredholm.id.add_hasFiniteRange (hasFiniteRange_neg_l2CoordProj 0)

private theorem index_l2FoldOperator : l2FoldOperator.index = 0 := by
  have hrw : l2FoldOperator = .id ℝ _ + (-l2CoordProj 0) := sub_eq_add_neg _ _
  rw [hrw, ContinuousLinearMap.index_add_of_hasFiniteRange .id (hasFiniteRange_neg_l2CoordProj 0),
    ContinuousLinearMap.index_id]

private theorem ker_l2FoldOperator :
    l2FoldOperator.ker = Submodule.span ℝ {lp.single 2 0 (1 : ℝ)} := by
  ext x
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, l2FoldOperator_apply, inner_lp_single_one,
    sub_eq_zero, Submodule.mem_span_singleton]
  exact ⟨fun hx ↦ ⟨x 0, hx.symm⟩, fun ⟨c, hc⟩ ↦ by
    rw [← hc]
    simp⟩

private theorem finrank_ker_l2FoldOperator : Module.finrank ℝ l2FoldOperator.ker = 1 := by
  rw [ker_l2FoldOperator, finrank_span_singleton (lp_single_one_ne_zero 0)]

/-- **Infinite-Dimensional Regular Witness on `ℓ²(ℕ, ℝ)`**: Keller's bordered operator for
`A = id`, `b = δ₀`, and tangent `(-δ₀, 1)` is a topological linear isomorphism on
`lp (fun _ : ℕ ↦ ℝ) 2 × ℝ`. -/
theorem isInvertible_borderedJacobian_l2_regular :
    let δ₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
    (borderedJacobian (.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) δ₀ (-δ₀) 1).IsInvertible := by
  intro δ₀
  have htan : (-δ₀, (1 : ℝ)) ∈ (augmentedJacobian (.id ℝ _) δ₀).ker := by
    simp [LinearMap.mem_ker]
  have hne : (-δ₀, (1 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congr_arg Prod.snd h)
  exact (isInvertible_borderedJacobian_iff .id ContinuousLinearMap.index_id htan hne).mpr
    (Or.inl ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩)

-- Infinite-dimensional fold witness on `ℓ²(ℕ, ℝ)`.
private theorem l2_fold_bordering_witness :
    let δ₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
    l2FoldOperator.IsFredholm ∧
      l2FoldOperator.index = 0 ∧
      ¬ l2FoldOperator.IsInvertible ∧
      Module.finrank ℝ l2FoldOperator.ker = 1 ∧
      δ₀ ∉ l2FoldOperator.range ∧
      (δ₀, (0 : ℝ)) ∈ (augmentedJacobian l2FoldOperator δ₀).ker ∧
      (δ₀, (0 : ℝ)) ≠ 0 ∧
      (borderedJacobian l2FoldOperator δ₀ δ₀ 0).IsInvertible := by
  intro δ₀
  have hδ0_ne : δ₀ ≠ 0 := lp_single_one_ne_zero 0
  have happ0 : l2FoldOperator δ₀ = 0 := by
    rw [l2FoldOperator_apply, inner_lp_single_one]
    simp [δ₀]
  have hnot_inv : ¬ l2FoldOperator.IsInvertible := fun hinv ↦
    hδ0_ne (hinv.bijective.injective (happ0.trans (map_zero _).symm))
  have hnotMem : δ₀ ∉ l2FoldOperator.range := by
    rintro ⟨x, hx⟩
    have h0 := congr_arg (fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦ y 0) hx
    change (l2FoldOperator x) 0 = δ₀ 0 at h0
    rw [l2FoldOperator_apply, inner_lp_single_one, lp.coeFn_sub, lp.coeFn_smul] at h0
    simp [δ₀, lp.single_apply] at h0
  have htan : (δ₀, (0 : ℝ)) ∈ (augmentedJacobian l2FoldOperator δ₀).ker := by
    simp [LinearMap.mem_ker, happ0]
  have hne : (δ₀, (0 : ℝ)) ≠ 0 := fun h ↦ hδ0_ne (congr_arg Prod.fst h)
  have hinvJ : (borderedJacobian l2FoldOperator δ₀ δ₀ 0).IsInvertible :=
    (isInvertible_borderedJacobian_iff isFredholm_l2FoldOperator index_l2FoldOperator htan hne).mpr
      (Or.inr ⟨finrank_ker_l2FoldOperator, hnotMem⟩)
  exact ⟨isFredholm_l2FoldOperator, index_l2FoldOperator, hnot_inv, finrank_ker_l2FoldOperator,
    hnotMem, htan, hne, hinvJ⟩

-- Infinite-dimensional simple-bifurcation singular witness on `ℓ²(ℕ, ℝ)`.
private theorem l2_simple_bifurcation_singular_witness :
    let δ₁ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 1
    δ₁ ∈ l2FoldOperator.range ∧
      Module.finrank ℝ (augmentedJacobian l2FoldOperator δ₁).ker = 2 ∧
      ∀ (du₀ : lp (fun _ : ℕ ↦ ℝ) 2) (dlam₀ : ℝ),
        (borderedJacobian l2FoldOperator δ₁ du₀ dlam₀).ker ≠ ⊥ := by
  intro δ₁
  have hδ1_mem : δ₁ ∈ l2FoldOperator.range := by
    refine ⟨δ₁, ?_⟩
    change l2FoldOperator δ₁ = δ₁
    rw [l2FoldOperator_apply, inner_lp_single_one]
    simp [δ₁, lp.single_apply]
  have hker2 : Module.finrank ℝ (augmentedJacobian l2FoldOperator δ₁).ker = 2 :=
    (finrank_ker_augmentedJacobian_eq_two_iff isFredholm_l2FoldOperator δ₁).mpr
      (Or.inl ⟨finrank_ker_l2FoldOperator, hδ1_mem⟩)
  have hker_ne_bot : l2FoldOperator.ker ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank ℝ l2FoldOperator.ker = 0 := by rw [hbot, finrank_bot]
    linarith [finrank_ker_l2FoldOperator]
  exact ⟨hδ1_mem, hker2, fun du₀ dlam₀ ↦
    ker_borderedJacobian_ne_bot_of_ker_ne_bot_of_mem_range hker_ne_bot hδ1_mem du₀ dlam₀⟩

-- Infinite-dimensional corank-two singular witness on `ℓ²(ℕ, ℝ)`.
private theorem l2_corank_two_singular_witness :
    let δ₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
    l2CorankTwoOperator.IsFredholm ∧
      l2CorankTwoOperator.index = 0 ∧
      Module.finrank ℝ l2CorankTwoOperator.ker = 2 ∧
      δ₀ ∉ l2CorankTwoOperator.range ∧
      Module.finrank ℝ (augmentedJacobian l2CorankTwoOperator δ₀).ker = 2 ∧
      ∀ (du₀ : lp (fun _ : ℕ ↦ ℝ) 2) (dlam₀ : ℝ),
        (borderedJacobian l2CorankTwoOperator δ₀ du₀ dlam₀).ker ≠ ⊥ := by
  intro δ₀
  let δ₁ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 1
  have hrw : l2CorankTwoOperator = l2FoldOperator + (-l2CoordProj 1) := by
    ext x
    simp [l2CorankTwoOperator_def, l2FoldOperator_def, sub_eq_add_neg, add_assoc]
  have hFred : l2CorankTwoOperator.IsFredholm := by
    rw [hrw]
    exact isFredholm_l2FoldOperator.add_hasFiniteRange (hasFiniteRange_neg_l2CoordProj 1)
  have hind : l2CorankTwoOperator.index = 0 := by
    rw [hrw, ContinuousLinearMap.index_add_of_hasFiniteRange isFredholm_l2FoldOperator
      (hasFiniteRange_neg_l2CoordProj 1), index_l2FoldOperator]
  have hker_eq : l2CorankTwoOperator.ker = Submodule.span ℝ {δ₀, δ₁} := by
    ext x
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, l2CorankTwoOperator_apply,
      inner_lp_single_one, inner_lp_single_one, Submodule.mem_span_pair]
    constructor
    · intro hx
      refine ⟨x 0, x 1, ?_⟩
      have hx' : x = x 0 • δ₀ + x 1 • δ₁ := by
        calc
          x = x - x 0 • δ₀ - x 1 • δ₁ + x 0 • δ₀ + x 1 • δ₁ := by abel
          _ = 0 + x 0 • δ₀ + x 1 • δ₁ := by rw [hx]
          _ = x 0 • δ₀ + x 1 • δ₁ := by abel
      exact hx'.symm
    · rintro ⟨a, b, rfl⟩
      have h0 : (a • δ₀ + b • δ₁) 0 = a := by
        rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul]
        simp [δ₀, δ₁, lp.single_apply]
      have h1 : (a • δ₀ + b • δ₁) 1 = b := by
        rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul]
        simp [δ₀, δ₁, lp.single_apply]
      rw [h0, h1]
      abel
  have hindep : LinearIndependent ℝ ![δ₀, δ₁] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    fin_cases i
    · have h0 := congr_arg (fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦ y 0) hg
      rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul] at h0
      simpa [δ₀, δ₁, lp.single_apply] using h0
    · have h1 := congr_arg (fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦ y 1) hg
      rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul] at h1
      simpa [δ₀, δ₁, lp.single_apply] using h1
  have hfinrank2 : Module.finrank ℝ l2CorankTwoOperator.ker = 2 := by
    have hrange_pair : Set.range ![δ₀, δ₁] = {δ₀, δ₁} := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [hker_eq, ← hrange_pair, finrank_span_eq_card hindep, Fintype.card_fin]
  have hnotMem : δ₀ ∉ l2CorankTwoOperator.range := by
    rintro ⟨x, hx⟩
    have h0 := congr_arg (fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦ y 0) hx
    change (l2CorankTwoOperator x) 0 = δ₀ 0 at h0
    rw [l2CorankTwoOperator_apply, inner_lp_single_one, inner_lp_single_one,
      lp.coeFn_sub, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_smul] at h0
    simp [δ₀, lp.single_apply] at h0
  have haug2 : Module.finrank ℝ (augmentedJacobian l2CorankTwoOperator δ₀).ker = 2 :=
    (finrank_ker_augmentedJacobian_eq_two_iff hFred δ₀).mpr (Or.inr ⟨hfinrank2, hnotMem⟩)
  exact ⟨hFred, hind, hfinrank2, hnotMem, haug2, fun du₀ dlam₀ ↦
    ker_borderedJacobian_ne_bot_of_one_lt_finrank (by omega) δ₀ du₀ dlam₀⟩

end L2Witnesses

end PaperLib.Bifurcation
