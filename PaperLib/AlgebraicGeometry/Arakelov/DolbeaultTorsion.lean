/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.AlgebraicGeometry.Cohomology.KollarChernCurvature
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexAbelianVariety.TorusDolbeault

/-!
# Hermitian Dolbeault Hodge Laplacians, Supersymmetry, and Ray–Singer Holomorphic Torsion

This module develops the operator-theoretic and combinatorial foundations of holomorphic analytic
torsion following D. B. Ray and I. M. Singer (*Ann. of Math.* 98 (1973), 154–177) and
J.-M. Bismut, H. Gillet, and C. Soulé (*Comm. Math. Phys.* 115 (1988), Part I, §§1b–1d):

1. **Hermitian Adjoint Dolbeault Operators and Hodge Laplacians**: Over arbitrary complex
   pre-Hilbert spaces `E₀, E₁, E₂` with formally adjoint `ℂ`-linear differentials `(d₀, d₀Adj)`
   and `(d₁, d₁Adj)` satisfying `d₁ ∘ d₀ = 0`, we prove `d₀Adj ∘ d₁Adj = 0`, define
   `bottomDolbeaultLaplacian`, `hodgeDolbeaultLaplacian`, and `topDolbeaultLaplacian`, and prove
   formal `L²` self-adjointness, the Dirichlet energy identity, nonnegativity, harmonic
   characterizations, and orthogonal Hodge splitting.
2. **Hodge Supersymmetry Intertwining and Positive-Eigenspace Isometries**: We prove the four
   intertwining relations `Box₁ ∘ d₀ = d₀ ∘ Box₀`, `Box₂ ∘ d₁ = d₁ ∘ Box₁`,
   `Box₀ ∘ d₀* = d₀* ∘ Box₁`, and `Box₁ ∘ d₁* = d₁* ∘ Box₂`, show `(√μ)⁻¹ d₀` and `(√μ)⁻¹ d₀*`
   give mutually inverse norm-preserving bijections on positive `μ`-eigenspaces (`μ > 0`), and
   decompose every positive `Box₁`-eigenmode orthogonally into exact and coexact parts.
3. **Complex Manifold Chern Curvature and Complex Torus Dolbeault Theory**: We connect to twisted
   `(p, q)`-forms and Chern curvature `Θ(L, h)` (`KollarChernCurvature`) and establish existence
   and uniqueness of the constant harmonic `(0, 1)`-representative on `UnitAddTorus d`
   (`TorusDolbeault`).
4. **Ray–Singer Holomorphic Analytic Torsion, McKean–Singer, and Serre–Hodge Parity**: We define
   `raySingerTorsion`, `supersymmetricModeProfile`, and `dualZetaProfile`, proving unconditional
   McKean–Singer supertrace vanishing, number-operator telescoping, and the Serre–Hodge parity law
   `T(dualZetaProfile d ζ') = (-1)^(d + 1) T(ζ')`.
5. **Concrete Euclidean Witnesses and `d² = 0` Sharpness**: We exhibit a Hermitian Dolbeault
   complex `ℂ² → ℂ³ → ℂ¹` with nontrivial harmonic cohomology and positive eigenvalues `4, 9`,
   evaluate `raySingerTorsion` for `d = 1, 2, 3`, and prove on `ℂ¹ →[id] ℂ¹ →[id] ℂ¹` that
   intertwining, McKean–Singer cancellation, and Serre–Hodge parity fail when `d₁ ∘ d₀ ≠ 0`.

## Main declarations

* `AlgebraicGeometry.Arakelov.bottomDolbeaultLaplacian`,
  `AlgebraicGeometry.Arakelov.hodgeDolbeaultLaplacian`,
  `AlgebraicGeometry.Arakelov.topDolbeaultLaplacian`: Hodge–Dolbeault Laplacians with
  `adjoint_comp_eq_zero`, `hodgeDolbeaultLaplacian_selfAdjoint`,
  `inner_hodgeDolbeaultLaplacian_self`, `hodgeDolbeaultLaplacian_eq_zero_iff`,
  `inner_exact_coexact_eq_zero`, and `norm_sq_hodge_triple`.
* `AlgebraicGeometry.Arakelov.hodgeDolbeaultLaplacian_comp_left`,
  `AlgebraicGeometry.Arakelov.topDolbeaultLaplacian_comp`,
  `AlgebraicGeometry.Arakelov.positiveEigenmode_supersymmetry_bottom`,
  `AlgebraicGeometry.Arakelov.positiveEigenmode_supersymmetry_closed`: supersymmetry intertwining
  and norm-preserving positive-eigenspace bijections.
* `AlgebraicGeometry.Arakelov.bundleCurvatureAnticomm`,
  `AlgebraicGeometry.Arakelov.constTorusOneForm`,
  `AlgebraicGeometry.Arakelov.torusDolbeault_harmonic_unique`: bridges to `Kollar.chernCurvature`
  and global Fourier Dolbeault decomposition on `UnitAddTorus d`.
* `AlgebraicGeometry.Arakelov.raySingerTorsion`,
  `AlgebraicGeometry.Arakelov.supersymmetricModeProfile`,
  `AlgebraicGeometry.Arakelov.dualZetaProfile`: Ray–Singer holomorphic analytic torsion,
  `sum_alternating_supersymmetricModeProfile`, `raySingerTorsion_supersymmetricModeProfile`, and
  `raySingerTorsion_dualZetaProfile_of_supertrace_eq_zero`.
* `AlgebraicGeometry.Arakelov.witnessDolbeaultD0`, `AlgebraicGeometry.Arakelov.witnessDolbeaultD1`,
  `AlgebraicGeometry.Arakelov.witnessDolbeault_harmonic_and_spectrum`,
  `AlgebraicGeometry.Arakelov.nonComplex_sharpness_counterexample`: concrete witnesses and
  sharpness counterexamples.

## Source correspondence

* D. B. Ray and I. M. Singer, *Analytic torsion for complex manifolds*, Ann. of Math. (2) **98**
  (1973), 154–177, §§1–2.
* J.-M. Bismut, H. Gillet, and C. Soulé, *Analytic torsion and holomorphic determinant bundles I*,
  Comm. Math. Phys. **115** (1988), 49–78, §§1b–1d.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate TauCeti TopologicalSpace UnitAddTorus
open scoped ContDiff Manifold Real TauCeti.ComplexManifold

namespace AlgebraicGeometry.Arakelov

/-! ### 1. Hermitian Adjoint Dolbeault Operators and Hodge Laplacians -/

section HodgeDolbeaultLaplacian

section Algebraic

variable {E₀ E₁ E₂ : Type*} [AddCommGroup E₀] [Module ℂ E₀]
  [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
/-- The bottom-degree Hodge–Dolbeault Laplacian `Box₀ = d₀* ∘ d₀ : E₀ →ₗ[ℂ] E₀`. -/
def bottomDolbeaultLaplacian (d₀ : E₀ →ₗ[ℂ] E₁) (d₀Adj : E₁ →ₗ[ℂ] E₀) : E₀ →ₗ[ℂ] E₀ :=
  d₀Adj.comp d₀
/-- Definitional unfolding of `bottomDolbeaultLaplacian`. -/
theorem bottomDolbeaultLaplacian_def (d₀ : E₀ →ₗ[ℂ] E₁) (d₀Adj : E₁ →ₗ[ℂ] E₀) :
    bottomDolbeaultLaplacian d₀ d₀Adj = d₀Adj.comp d₀ := rfl
/-- Pointwise evaluation of `bottomDolbeaultLaplacian`. -/
@[simp] theorem bottomDolbeaultLaplacian_apply (d₀ : E₀ →ₗ[ℂ] E₁) (d₀Adj : E₁ →ₗ[ℂ] E₀) (u : E₀) :
    bottomDolbeaultLaplacian d₀ d₀Adj u = d₀Adj (d₀ u) := rfl
/-- Vanishing of `bottomDolbeaultLaplacian` when `d₀ = 0`. -/
@[simp] theorem bottomDolbeaultLaplacian_zero_left (d₀Adj : E₁ →ₗ[ℂ] E₀) :
    bottomDolbeaultLaplacian (0 : E₀ →ₗ[ℂ] E₁) d₀Adj = 0 := LinearMap.comp_zero d₀Adj
/-- Vanishing of `bottomDolbeaultLaplacian` when `d₀Adj = 0`. -/
@[simp] theorem bottomDolbeaultLaplacian_zero_right (d₀ : E₀ →ₗ[ℂ] E₁) :
    bottomDolbeaultLaplacian d₀ (0 : E₁ →ₗ[ℂ] E₀) = 0 := LinearMap.zero_comp d₀
/-- The top-degree Hodge–Dolbeault Laplacian `Box₂ = d₁ ∘ d₁* : E₂ →ₗ[ℂ] E₂`. -/
def topDolbeaultLaplacian (d₁ : E₁ →ₗ[ℂ] E₂) (d₁Adj : E₂ →ₗ[ℂ] E₁) : E₂ →ₗ[ℂ] E₂ :=
  d₁.comp d₁Adj
/-- Definitional unfolding of `topDolbeaultLaplacian`. -/
theorem topDolbeaultLaplacian_def (d₁ : E₁ →ₗ[ℂ] E₂) (d₁Adj : E₂ →ₗ[ℂ] E₁) :
    topDolbeaultLaplacian d₁ d₁Adj = d₁.comp d₁Adj := rfl
/-- Pointwise evaluation of `topDolbeaultLaplacian`. -/
@[simp] theorem topDolbeaultLaplacian_apply (d₁ : E₁ →ₗ[ℂ] E₂) (d₁Adj : E₂ →ₗ[ℂ] E₁) (w : E₂) :
    topDolbeaultLaplacian d₁ d₁Adj w = d₁ (d₁Adj w) := rfl
/-- Vanishing of `topDolbeaultLaplacian` when `d₁ = 0`. -/
@[simp] theorem topDolbeaultLaplacian_zero_left (d₁Adj : E₂ →ₗ[ℂ] E₁) :
    topDolbeaultLaplacian (0 : E₁ →ₗ[ℂ] E₂) d₁Adj = 0 := LinearMap.zero_comp d₁Adj
/-- Vanishing of `topDolbeaultLaplacian` when `d₁Adj = 0`. -/
@[simp] theorem topDolbeaultLaplacian_zero_right (d₁ : E₁ →ₗ[ℂ] E₂) :
    topDolbeaultLaplacian d₁ (0 : E₂ →ₗ[ℂ] E₁) = 0 := LinearMap.comp_zero d₁
/-- The middle-degree Hodge–Dolbeault Laplacian `Box₁ = d₀ ∘ d₀* + d₁* ∘ d₁ : E₁ →ₗ[ℂ] E₁`. -/
def hodgeDolbeaultLaplacian (d₀ : E₀ →ₗ[ℂ] E₁) (d₀Adj : E₁ →ₗ[ℂ] E₀)
    (d₁ : E₁ →ₗ[ℂ] E₂) (d₁Adj : E₂ →ₗ[ℂ] E₁) : E₁ →ₗ[ℂ] E₁ :=
  d₀.comp d₀Adj + d₁Adj.comp d₁
/-- Definitional unfolding of `hodgeDolbeaultLaplacian`. -/
theorem hodgeDolbeaultLaplacian_def (d₀ : E₀ →ₗ[ℂ] E₁) (d₀Adj : E₁ →ₗ[ℂ] E₀)
    (d₁ : E₁ →ₗ[ℂ] E₂) (d₁Adj : E₂ →ₗ[ℂ] E₁) :
    hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj = d₀.comp d₀Adj + d₁Adj.comp d₁ := rfl
/-- Pointwise evaluation of `hodgeDolbeaultLaplacian`. -/
@[simp] theorem hodgeDolbeaultLaplacian_apply (d₀ : E₀ →ₗ[ℂ] E₁) (d₀Adj : E₁ →ₗ[ℂ] E₀)
    (d₁ : E₁ →ₗ[ℂ] E₂) (d₁Adj : E₂ →ₗ[ℂ] E₁) (u : E₁) :
    hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj u = d₀ (d₀Adj u) + d₁Adj (d₁ u) := rfl
/-- Reduction of `hodgeDolbeaultLaplacian` to `bottomDolbeaultLaplacian` when `d₀, d₀Adj = 0`. -/
@[simp] theorem hodgeDolbeaultLaplacian_zero_left (d₁ : E₁ →ₗ[ℂ] E₂) (d₁Adj : E₂ →ₗ[ℂ] E₁) :
    hodgeDolbeaultLaplacian (0 : E₀ →ₗ[ℂ] E₁) (0 : E₁ →ₗ[ℂ] E₀) d₁ d₁Adj =
      bottomDolbeaultLaplacian d₁ d₁Adj := by
  ext u
  simp
/-- Reduction of `hodgeDolbeaultLaplacian` to `topDolbeaultLaplacian` when `d₁, d₁Adj = 0`. -/
@[simp] theorem hodgeDolbeaultLaplacian_zero_right (d₀ : E₀ →ₗ[ℂ] E₁) (d₀Adj : E₁ →ₗ[ℂ] E₀) :
    hodgeDolbeaultLaplacian d₀ d₀Adj (0 : E₁ →ₗ[ℂ] E₂) (0 : E₂ →ₗ[ℂ] E₁) =
      topDolbeaultLaplacian d₀ d₀Adj := by
  ext u
  simp

end Algebraic

section PreHilbert

variable {E₀ E₁ E₂ : Type*}
  [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
  {d₀ : E₀ →ₗ[ℂ] E₁} {d₀Adj : E₁ →ₗ[ℂ] E₀}
  {d₁ : E₁ →ₗ[ℂ] E₂} {d₁Adj : E₂ →ₗ[ℂ] E₁}
/-- **Dual Adjoint Cochain Identity (pointwise)**: if `(d₀, d₀Adj)` and `(d₁, d₁Adj)` are formally
adjoint over complex pre-Hilbert spaces and `d₁ ∘ d₀ = 0`, then `d₀Adj (d₁Adj w) = 0`. -/
theorem adjoint_apply_apply_eq_zero (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v)) (hcomp : d₁.comp d₀ = 0) (w : E₂) :
    d₀Adj (d₁Adj w) = 0 := by
  apply inner_self_eq_zero (𝕜 := ℂ).mp
  have hstep1 : inner ℂ (d₀Adj (d₁Adj w)) (d₀Adj (d₁Adj w)) =
      inner ℂ (d₁ (d₀ (d₀Adj (d₁Adj w)))) w := by rw [← hd₀, ← hd₁]
  have hstep2 : d₁ (d₀ (d₀Adj (d₁Adj w))) = 0 := LinearMap.congr_fun hcomp (d₀Adj (d₁Adj w))
  rw [hstep1, hstep2, inner_zero_left]
/-- **Dual Adjoint Cochain Identity**: formal adjointness and `d₁ ∘ d₀ = 0` imply
`d₀Adj ∘ d₁Adj = 0`. -/
theorem adjoint_comp_eq_zero (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v)) (hcomp : d₁.comp d₀ = 0) :
    d₀Adj.comp d₁Adj = 0 :=
  LinearMap.ext (adjoint_apply_apply_eq_zero hd₀ hd₁ hcomp)
private theorem inner_adj_left {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] {T : F →ₗ[ℂ] G} {TAdj : G →ₗ[ℂ] F}
    (hT : ∀ u v, inner ℂ (T u) v = inner ℂ u (TAdj v)) (x : G) (y : F) :
    inner ℂ (TAdj x) y = inner ℂ x (T y) := by
  rw [← inner_conj_symm (TAdj x) y, ← hT y x, inner_conj_symm]
/-- Bilinear Dirichlet form `⟪Box₀ u, v⟫ = ⟪d₀ u, d₀ v⟫` of `bottomDolbeaultLaplacian`. -/
theorem inner_bottomDolbeaultLaplacian (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (u v : E₀) : inner ℂ (bottomDolbeaultLaplacian d₀ d₀Adj u) v = inner ℂ (d₀ u) (d₀ v) :=
  inner_adj_left hd₀ (d₀ u) v
/-- Formal `L²` self-adjointness of `bottomDolbeaultLaplacian`. -/
theorem bottomDolbeaultLaplacian_selfAdjoint (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (u v : E₀) : inner ℂ (bottomDolbeaultLaplacian d₀ d₀Adj u) v =
      inner ℂ u (bottomDolbeaultLaplacian d₀ d₀Adj v) := by
  rw [inner_bottomDolbeaultLaplacian hd₀ u v, hd₀ u (d₀ v), bottomDolbeaultLaplacian_apply]
/-- Bilinear Dirichlet form `⟪Box₂ u, v⟫ = ⟪d₁* u, d₁* v⟫` of `topDolbeaultLaplacian`. -/
theorem inner_topDolbeaultLaplacian (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v))
    (u v : E₂) : inner ℂ (topDolbeaultLaplacian d₁ d₁Adj u) v = inner ℂ (d₁Adj u) (d₁Adj v) :=
  hd₁ (d₁Adj u) v
/-- Formal `L²` self-adjointness of `topDolbeaultLaplacian`. -/
theorem topDolbeaultLaplacian_selfAdjoint (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v))
    (u v : E₂) : inner ℂ (topDolbeaultLaplacian d₁ d₁Adj u) v =
      inner ℂ u (topDolbeaultLaplacian d₁ d₁Adj v) := by
  rw [inner_topDolbeaultLaplacian hd₁ u v, topDolbeaultLaplacian_apply,
    inner_adj_left hd₁ u (d₁Adj v)]
/-- **Bilinear Hodge–Dirichlet Identity**: `⟪Box₁ u, v⟫ = ⟪d₀* u, d₀* v⟫ + ⟪d₁ u, d₁ v⟫`. -/
theorem inner_hodgeDolbeaultLaplacian (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v)) (u v : E₁) :
    inner ℂ (hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj u) v =
      inner ℂ (d₀Adj u) (d₀Adj v) + inner ℂ (d₁ u) (d₁ v) := by
  rw [hodgeDolbeaultLaplacian_apply, inner_add_left, hd₀ (d₀Adj u) v, inner_adj_left hd₁ (d₁ u) v]
/-- **Formal `L²` Self-Adjointness of `hodgeDolbeaultLaplacian`**: `⟪Box₁ u, v⟫ = ⟪u, Box₁ v⟫`. -/
theorem hodgeDolbeaultLaplacian_selfAdjoint (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v)) (u v : E₁) :
    inner ℂ (hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj u) v =
      inner ℂ u (hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj v) := by
  rw [← inner_conj_symm u (hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj v),
    inner_hodgeDolbeaultLaplacian hd₀ hd₁ u v, inner_hodgeDolbeaultLaplacian hd₀ hd₁ v u,
    map_add, inner_conj_symm, inner_conj_symm]
/-- Diagonal Dirichlet energy `⟪Box₀ u, u⟫ = (‖d₀ u‖ ^ 2 : ℂ)` of `bottomDolbeaultLaplacian`. -/
theorem inner_bottomDolbeaultLaplacian_self (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (u : E₀) : inner ℂ (bottomDolbeaultLaplacian d₀ d₀Adj u) u = (‖d₀ u‖ ^ 2 : ℂ) := by
  rw [inner_bottomDolbeaultLaplacian hd₀ u u, inner_self_eq_norm_sq_to_K]
  rfl
/-- Diagonal Dirichlet energy `⟪Box₂ w, w⟫ = (‖d₁* w‖ ^ 2 : ℂ)` of `topDolbeaultLaplacian`. -/
theorem inner_topDolbeaultLaplacian_self (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v))
    (w : E₂) : inner ℂ (topDolbeaultLaplacian d₁ d₁Adj w) w = (‖d₁Adj w‖ ^ 2 : ℂ) := by
  rw [inner_topDolbeaultLaplacian hd₁ w w, inner_self_eq_norm_sq_to_K]
  rfl
/-- **Exact Dirichlet Energy Identity**: `⟪Box₁ u, u⟫ = (‖d₀* u‖ ^ 2 : ℂ) + (‖d₁ u‖ ^ 2 : ℂ)`. -/
theorem inner_hodgeDolbeaultLaplacian_self (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v)) (u : E₁) :
    inner ℂ (hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj u) u =
      (‖d₀Adj u‖ ^ 2 : ℂ) + (‖d₁ u‖ ^ 2 : ℂ) := by
  rw [inner_hodgeDolbeaultLaplacian hd₀ hd₁ u u, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K]
  rfl
/-- Real part of the Dirichlet energy `⟪Box₁ u, u⟫`. -/
theorem re_inner_hodgeDolbeaultLaplacian_self (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v)) (u : E₁) :
    (inner ℂ (hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj u) u).re =
      ‖d₀Adj u‖ ^ 2 + ‖d₁ u‖ ^ 2 := by
  rw [inner_hodgeDolbeaultLaplacian_self hd₀ hd₁ u, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
/-- **Spectral Nonnegativity of `hodgeDolbeaultLaplacian`**: `0 ≤ Re ⟪Box₁ u, u⟫`. -/
theorem re_inner_hodgeDolbeaultLaplacian_self_nonneg
    (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v)) (u : E₁) :
    0 ≤ (inner ℂ (hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj u) u).re := by
  rw [re_inner_hodgeDolbeaultLaplacian_self hd₀ hd₁ u]
  positivity
/-- **Bottom Harmonic Characterization**: `Box₀ u = 0 ↔ d₀ u = 0`. -/
theorem bottomDolbeaultLaplacian_eq_zero_iff (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (u : E₀) : bottomDolbeaultLaplacian d₀ d₀Adj u = 0 ↔ d₀ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hu ↦ by rw [bottomDolbeaultLaplacian_apply, hu, map_zero]⟩
  have hinner := inner_bottomDolbeaultLaplacian_self hd₀ u
  rw [h0, inner_zero_left, ← Complex.ofReal_pow] at hinner
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hinner.symm))
/-- **Top Harmonic Characterization**: `Box₂ w = 0 ↔ d₁* w = 0`. -/
theorem topDolbeaultLaplacian_eq_zero_iff (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v))
    (w : E₂) : topDolbeaultLaplacian d₁ d₁Adj w = 0 ↔ d₁Adj w = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hw ↦ by rw [topDolbeaultLaplacian_apply, hw, map_zero]⟩
  have hinner := inner_topDolbeaultLaplacian_self hd₁ w
  rw [h0, inner_zero_left, ← Complex.ofReal_pow] at hinner
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hinner.symm))
/-- **Middle-Degree Harmonic Characterization**: `Box₁ u = 0 ↔ d₀* u = 0 ∧ d₁ u = 0`. -/
theorem hodgeDolbeaultLaplacian_eq_zero_iff (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v)) (u : E₁) :
    hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj u = 0 ↔ d₀Adj u = 0 ∧ d₁ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨h1, h2⟩ ↦ by
    rw [hodgeDolbeaultLaplacian_apply, h1, h2, map_zero, map_zero, add_zero]⟩
  have hre := re_inner_hodgeDolbeaultLaplacian_self hd₀ hd₁ u
  rw [h0, inner_zero_left, Complex.zero_re] at hre
  have hsq1 : ‖d₀Adj u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖d₀Adj u‖, sq_nonneg ‖d₁ u‖]
  have hsq2 : ‖d₁ u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖d₀Adj u‖, sq_nonneg ‖d₁ u‖]
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hsq1), norm_eq_zero.mp (sq_eq_zero_iff.mp hsq2)⟩
/-- **Orthogonality of Exact and Coexact Subspaces**: under `d₁ ∘ d₀ = 0` and formal adjointness
of `(d₁, d₁Adj)`, `⟪d₀ x, d₁* z⟫ = 0` for all `x : E₀` and `z : E₂`. -/
theorem inner_exact_coexact_eq_zero (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v))
    (hcomp : d₁.comp d₀ = 0) (x : E₀) (z : E₂) : inner ℂ (d₀ x) (d₁Adj z) = 0 := by
  have hdx : d₁ (d₀ x) = 0 := LinearMap.congr_fun hcomp x
  rw [← hd₁ (d₀ x) z, hdx, inner_zero_left]
/-- **Harmonic–Exact Orthogonality**: if `Box₁ u = 0`, then `⟪u, d₀ x⟫ = 0` for all `x : E₀`. -/
theorem inner_harmonic_exact_eq_zero (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v))
    {u : E₁} (hu : hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj u = 0) (x : E₀) :
    inner ℂ u (d₀ x) = 0 := by
  rw [← inner_adj_left hd₀ u x, ((hodgeDolbeaultLaplacian_eq_zero_iff hd₀ hd₁ u).mp hu).1,
    inner_zero_left]
/-- **Harmonic–Coexact Orthogonality**: if `Box₁ u = 0`, then `⟪u, d₁* z⟫ = 0` for all `z : E₂`. -/
theorem inner_harmonic_coexact_eq_zero (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v))
    {u : E₁} (hu : hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj u = 0) (z : E₂) :
    inner ℂ u (d₁Adj z) = 0 := by
  rw [← hd₁ u z, ((hodgeDolbeaultLaplacian_eq_zero_iff hd₀ hd₁ u).mp hu).2, inner_zero_left]
/-- **Pythagorean Identity for Hodge–Dolbeault Decomposition**: for any `Box₁`-harmonic element
`u`, exact element `d₀ x`, and coexact element `d₁Adj z`,
`‖u + d₀ x + d₁Adj z‖² = ‖u‖² + ‖d₀ x‖² + ‖d₁Adj z‖²`. -/
theorem norm_sq_hodge_triple (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v)) (hcomp : d₁.comp d₀ = 0)
    {u : E₁} (hu : hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj u = 0) (x : E₀) (z : E₂) :
    ‖u + d₀ x + d₁Adj z‖ ^ 2 = ‖u‖ ^ 2 + ‖d₀ x‖ ^ 2 + ‖d₁Adj z‖ ^ 2 := by
  have h1 : inner ℂ (u + d₀ x) (d₁Adj z) = 0 := by
    rw [inner_add_left, inner_harmonic_coexact_eq_zero hd₀ hd₁ hu z,
      inner_exact_coexact_eq_zero hd₁ hcomp x z, add_zero]
  rw [norm_add_sq (𝕜 := ℂ) (u + d₀ x) (d₁Adj z), norm_add_sq (𝕜 := ℂ) u (d₀ x), h1,
    inner_harmonic_exact_eq_zero hd₀ hd₁ hu x]
  simp

/-- **Uniqueness of Orthogonal Hodge–Dolbeault Decomposition**: if `u` is `Box₁`-harmonic and
`u + d₀ x + d₁Adj z = 0`, then `u = 0`, `d₀ x = 0`, and `d₁Adj z = 0`. -/
theorem hodge_triple_eq_zero_iff (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v)) (hcomp : d₁.comp d₀ = 0)
    {u : E₁} (hu : hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj u = 0) (x : E₀) (z : E₂) :
    u + d₀ x + d₁Adj z = 0 ↔ u = 0 ∧ d₀ x = 0 ∧ d₁Adj z = 0 := by
  refine ⟨fun hsum ↦ ?_, fun ⟨h0, hx, hz⟩ ↦ by rw [h0, hx, hz, add_zero, add_zero]⟩
  have hpyth := norm_sq_hodge_triple hd₀ hd₁ hcomp hu x z
  rw [hsum, norm_zero, zero_pow two_ne_zero] at hpyth
  have hu0 : ‖u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖d₀ x‖, sq_nonneg ‖d₁Adj z‖]
  have hx0 : ‖d₀ x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖d₀ x‖, sq_nonneg ‖d₁Adj z‖]
  have hz0 : ‖d₁Adj z‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖d₀ x‖, sq_nonneg ‖d₁Adj z‖]
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hu0), norm_eq_zero.mp (sq_eq_zero_iff.mp hx0),
    norm_eq_zero.mp (sq_eq_zero_iff.mp hz0)⟩

end PreHilbert

end HodgeDolbeaultLaplacian

/-! ### 2. Hodge Supersymmetry Intertwining and Positive-Eigenspace Bijections -/

section SupersymmetryIntertwining

section ForwardIntertwining

variable {E₀ E₁ E₂ : Type*} [AddCommGroup E₀] [Module ℂ E₀]
  [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]

/-- **First Supersymmetry Intertwining Identity**: under `d₁ ∘ d₀ = 0`, `Box₁ ∘ d₀ = d₀ ∘ Box₀`. -/
theorem hodgeDolbeaultLaplacian_comp_left {d₀ : E₀ →ₗ[ℂ] E₁} (d₀Adj : E₁ →ₗ[ℂ] E₀)
    {d₁ : E₁ →ₗ[ℂ] E₂} (d₁Adj : E₂ →ₗ[ℂ] E₁) (hcomp : d₁.comp d₀ = 0) :
    (hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj).comp d₀ =
      d₀.comp (bottomDolbeaultLaplacian d₀ d₀Adj) := by
  ext x
  have hdx : d₁ (d₀ x) = 0 := LinearMap.congr_fun hcomp x
  simp [hdx]
/-- Pointwise form of `Box₁ (d₀ x) = d₀ (Box₀ x)`. -/
theorem hodgeDolbeaultLaplacian_apply_left {d₀ : E₀ →ₗ[ℂ] E₁} (d₀Adj : E₁ →ₗ[ℂ] E₀)
    {d₁ : E₁ →ₗ[ℂ] E₂} (d₁Adj : E₂ →ₗ[ℂ] E₁) (hcomp : d₁.comp d₀ = 0) (x : E₀) :
    hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj (d₀ x) =
      d₀ (bottomDolbeaultLaplacian d₀ d₀Adj x) :=
  LinearMap.congr_fun (hodgeDolbeaultLaplacian_comp_left d₀Adj d₁Adj hcomp) x

/-- **Second Supersymmetry Intertwining Identity**: under `d₁ ∘ d₀ = 0`, `Box₂ ∘ d₁ = d₁ ∘ Box₁`. -/
theorem topDolbeaultLaplacian_comp {d₀ : E₀ →ₗ[ℂ] E₁} (d₀Adj : E₁ →ₗ[ℂ] E₀)
    {d₁ : E₁ →ₗ[ℂ] E₂} (d₁Adj : E₂ →ₗ[ℂ] E₁) (hcomp : d₁.comp d₀ = 0) :
    (topDolbeaultLaplacian d₁ d₁Adj).comp d₁ =
      d₁.comp (hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj) := by
  ext u
  have hdu : d₁ (d₀ (d₀Adj u)) = 0 := LinearMap.congr_fun hcomp (d₀Adj u)
  simp [hdu]
/-- Pointwise form of `Box₂ (d₁ u) = d₁ (Box₁ u)`. -/
theorem topDolbeaultLaplacian_apply_right {d₀ : E₀ →ₗ[ℂ] E₁} (d₀Adj : E₁ →ₗ[ℂ] E₀)
    {d₁ : E₁ →ₗ[ℂ] E₂} (d₁Adj : E₂ →ₗ[ℂ] E₁) (hcomp : d₁.comp d₀ = 0) (u : E₁) :
    topDolbeaultLaplacian d₁ d₁Adj (d₁ u) =
      d₁ (hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj u) :=
  LinearMap.congr_fun (topDolbeaultLaplacian_comp d₀Adj d₁Adj hcomp) u

end ForwardIntertwining

section AdjointIntertwiningAndEigenspaces

variable {E₀ E₁ E₂ : Type*}
  [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
  {d₀ : E₀ →ₗ[ℂ] E₁} {d₀Adj : E₁ →ₗ[ℂ] E₀}
  {d₁ : E₁ →ₗ[ℂ] E₂} {d₁Adj : E₂ →ₗ[ℂ] E₁}

/-- **Dual Adjoint Intertwining for `d₀Adj`**: `Box₀ ∘ d₀* = d₀* ∘ Box₁`. -/
theorem bottomDolbeaultLaplacian_comp_adj (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v)) (hcomp : d₁.comp d₀ = 0) :
    (bottomDolbeaultLaplacian d₀ d₀Adj).comp d₀Adj =
      d₀Adj.comp (hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj) := by
  ext u
  simp [adjoint_apply_apply_eq_zero hd₀ hd₁ hcomp (d₁ u)]
/-- Pointwise form of `Box₀ (d₀* u) = d₀* (Box₁ u)`. -/
theorem bottomDolbeaultLaplacian_apply_adj (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v)) (hcomp : d₁.comp d₀ = 0) (u : E₁) :
    bottomDolbeaultLaplacian d₀ d₀Adj (d₀Adj u) =
      d₀Adj (hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj u) :=
  LinearMap.congr_fun (bottomDolbeaultLaplacian_comp_adj hd₀ hd₁ hcomp) u

/-- **Dual Adjoint Intertwining for `d₁Adj`**: `Box₁ ∘ d₁* = d₁* ∘ Box₂`. -/
theorem hodgeDolbeaultLaplacian_comp_right_adj
    (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v)) (hcomp : d₁.comp d₀ = 0) :
    (hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj).comp d₁Adj =
      d₁Adj.comp (topDolbeaultLaplacian d₁ d₁Adj) := by
  ext w
  simp [adjoint_apply_apply_eq_zero hd₀ hd₁ hcomp w]
/-- Pointwise form of `Box₁ (d₁* w) = d₁* (Box₂ w)`. -/
theorem hodgeDolbeaultLaplacian_apply_right_adj
    (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v)) (hcomp : d₁.comp d₀ = 0) (w : E₂) :
    hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj (d₁Adj w) =
      d₁Adj (topDolbeaultLaplacian d₁ d₁Adj w) :=
  LinearMap.congr_fun (hodgeDolbeaultLaplacian_comp_right_adj hd₀ hd₁ hcomp) w
private theorem inv_sqrt_mul_inv_sqrt_mul_ofReal {μ : ℝ} (hμ : 0 < μ) :
    (Real.sqrt μ : ℂ)⁻¹ * (Real.sqrt μ : ℂ)⁻¹ * (μ : ℂ) = 1 := by
  have hspos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hsne : (Real.sqrt μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hspos.ne'
  have hsq : (Real.sqrt μ : ℂ) * (Real.sqrt μ : ℂ) = (μ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hμ.le]
  rw [← hsq]
  field_simp [hsne]
private theorem norm_inv_sqrt_of_norm_sq {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] {μ : ℝ} (hμ : 0 < μ) (w : F) (z : G) (hsq : ‖w‖ ^ 2 = μ * ‖z‖ ^ 2) :
    ‖(Real.sqrt μ : ℂ)⁻¹ • w‖ = ‖z‖ := by
  have hspos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hprod : ‖w‖ ^ 2 = (Real.sqrt μ * ‖z‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hμ.le, hsq]
  have hnn : 0 ≤ Real.sqrt μ * ‖z‖ := mul_nonneg hspos.le (norm_nonneg z)
  have hnorm : ‖w‖ = Real.sqrt μ * ‖z‖ := by nlinarith [norm_nonneg w]
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hspos.le, hnorm,
    inv_mul_cancel_left₀ hspos.ne']
private theorem inner_smul_real_self_re {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (μ : ℝ) (x : F) : (inner ℂ ((μ : ℂ) • x) x).re = μ * ‖x‖ ^ 2 := by
  rw [inner_smul_left, conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact congrArg (μ * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) x)
/-- Exact norm scaling `‖d₀ u‖ = √μ · ‖u‖` on a `Box₀`-eigenmode of eigenvalue `μ ≥ 0`. -/
theorem norm_apply_of_bottom_eigenmode (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    {μ : ℝ} (hμ : 0 ≤ μ) {u : E₀} (hu : bottomDolbeaultLaplacian d₀ d₀Adj u = (μ : ℂ) • u) :
    ‖d₀ u‖ = Real.sqrt μ * ‖u‖ := by
  have hre := congrArg Complex.re (inner_bottomDolbeaultLaplacian_self hd₀ u)
  rw [hu, inner_smul_real_self_re, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  have hsq : ‖d₀ u‖ ^ 2 = (Real.sqrt μ * ‖u‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hμ, ← hre]
  have hnn : 0 ≤ Real.sqrt μ * ‖u‖ := mul_nonneg (Real.sqrt_nonneg μ) (norm_nonneg u)
  nlinarith [norm_nonneg (d₀ u)]

/-- **Positive-Eigenvalue Supersymmetry Bijection (Bottom to Middle Degree)**: for any eigenvalue
`μ > 0` and nonzero `u : E₀` with `Box₀ u = μ • u`, `d₀ u ≠ 0`, `Box₁ (d₀ u) = μ • d₀ u`,
`d₁ (d₀ u) = 0`, `(√μ)⁻¹ • d₀Adj ((√μ)⁻¹ • d₀ u) = u`, and `‖(√μ)⁻¹ • d₀ u‖ = ‖u‖`. -/
theorem positiveEigenmode_supersymmetry_bottom (d₁Adj : E₂ →ₗ[ℂ] E₁)
    (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (hcomp : d₁.comp d₀ = 0) {μ : ℝ} (hμ : 0 < μ) {u : E₀} (hu_ne : u ≠ 0)
    (hu : bottomDolbeaultLaplacian d₀ d₀Adj u = (μ : ℂ) • u) :
    d₀ u ≠ 0 ∧
      hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj (d₀ u) = (μ : ℂ) • d₀ u ∧
      d₁ (d₀ u) = 0 ∧
      (Real.sqrt μ : ℂ)⁻¹ • d₀Adj ((Real.sqrt μ : ℂ)⁻¹ • d₀ u) = u ∧
      ‖(Real.sqrt μ : ℂ)⁻¹ • d₀ u‖ = ‖u‖ := by
  refine ⟨?_, ?_, LinearMap.congr_fun hcomp u, ?_, ?_⟩
  · intro hd0
    have h0 : (μ : ℂ) • u = 0 := by rw [← hu, bottomDolbeaultLaplacian_apply, hd0, map_zero]
    exact hu_ne ((smul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hμ.ne'))
  · rw [hodgeDolbeaultLaplacian_apply_left d₀Adj d₁Adj hcomp u, hu, LinearMap.map_smul]
  · rw [LinearMap.map_smul, smul_smul, ← bottomDolbeaultLaplacian_apply, hu, smul_smul,
      inv_sqrt_mul_inv_sqrt_mul_ofReal hμ, one_smul]
  · have hnorm := norm_apply_of_bottom_eigenmode hd₀ hμ.le hu
    exact norm_inv_sqrt_of_norm_sq hμ (d₀ u) u (by rw [hnorm, mul_pow, Real.sq_sqrt hμ.le])

/-- **Positive-Eigenvalue Supersymmetry Bijection (Closed Middle to Bottom Degree)**: if
`Box₁ v = μ • v` (`μ > 0`) and `d₁ v = 0`, then `Box₀ (d₀Adj v) = μ • d₀Adj v`,
`(√μ)⁻¹ • d₀ ((√μ)⁻¹ • d₀Adj v) = v`, and `‖(√μ)⁻¹ • d₀Adj v‖ = ‖v‖`. -/
theorem positiveEigenmode_supersymmetry_closed
    (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v))
    (hcomp : d₁.comp d₀ = 0) {μ : ℝ} (hμ : 0 < μ) {v : E₁}
    (hv : hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj v = (μ : ℂ) • v) (hclosed : d₁ v = 0) :
    bottomDolbeaultLaplacian d₀ d₀Adj (d₀Adj v) = (μ : ℂ) • d₀Adj v ∧
      (Real.sqrt μ : ℂ)⁻¹ • d₀ ((Real.sqrt μ : ℂ)⁻¹ • d₀Adj v) = v ∧
      ‖(Real.sqrt μ : ℂ)⁻¹ • d₀Adj v‖ = ‖v‖ := by
  have hd0adj : d₀ (d₀Adj v) = (μ : ℂ) • v := by
    have hv' := hv
    rw [hodgeDolbeaultLaplacian_apply, hclosed, map_zero, add_zero] at hv'
    exact hv'
  refine ⟨?_, ?_, ?_⟩
  · rw [bottomDolbeaultLaplacian_apply_adj hd₀ hd₁ hcomp v, hv, LinearMap.map_smul]
  · rw [LinearMap.map_smul, smul_smul, hd0adj, smul_smul,
      inv_sqrt_mul_inv_sqrt_mul_ofReal hμ, one_smul]
  · have hre := re_inner_hodgeDolbeaultLaplacian_self hd₀ hd₁ v
    rw [hv, inner_smul_real_self_re, hclosed, norm_zero, zero_pow two_ne_zero, add_zero] at hre
    exact norm_inv_sqrt_of_norm_sq hμ (d₀Adj v) v hre.symm

/-- **Positive-Eigenvalue Supersymmetry Bijection (Coclosed Middle to Top Degree)**: if
`Box₁ v = μ • v` (`μ > 0`) and `d₀Adj v = 0`, then `Box₂ (d₁ v) = μ • d₁ v`,
`(√μ)⁻¹ • d₁Adj ((√μ)⁻¹ • d₁ v) = v`, and `‖(√μ)⁻¹ • d₁ v‖ = ‖v‖`. -/
theorem positiveEigenmode_supersymmetry_coclosed
    (hd₀ : ∀ u v, inner ℂ (d₀ u) v = inner ℂ u (d₀Adj v))
    (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v))
    (hcomp : d₁.comp d₀ = 0) {μ : ℝ} (hμ : 0 < μ) {v : E₁}
    (hv : hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj v = (μ : ℂ) • v) (hcoclosed : d₀Adj v = 0) :
    topDolbeaultLaplacian d₁ d₁Adj (d₁ v) = (μ : ℂ) • d₁ v ∧
      (Real.sqrt μ : ℂ)⁻¹ • d₁Adj ((Real.sqrt μ : ℂ)⁻¹ • d₁ v) = v ∧
      ‖(Real.sqrt μ : ℂ)⁻¹ • d₁ v‖ = ‖v‖ := by
  have hd1adj : d₁Adj (d₁ v) = (μ : ℂ) • v := by
    have hv' := hv
    rw [hodgeDolbeaultLaplacian_apply, hcoclosed, map_zero, zero_add] at hv'
    exact hv'
  refine ⟨?_, ?_, ?_⟩
  · rw [topDolbeaultLaplacian_apply_right d₀Adj d₁Adj hcomp v, hv, LinearMap.map_smul]
  · rw [LinearMap.map_smul, smul_smul, hd1adj, smul_smul,
      inv_sqrt_mul_inv_sqrt_mul_ofReal hμ, one_smul]
  · have hre := re_inner_hodgeDolbeaultLaplacian_self hd₀ hd₁ v
    rw [hv, inner_smul_real_self_re, hcoclosed, norm_zero, zero_pow two_ne_zero, zero_add] at hre
    exact norm_inv_sqrt_of_norm_sq hμ (d₁ v) v hre.symm

/-- **Orthogonal Exact–Coexact Splitting of Every Positive `Box₁`-Eigenmode**: any `v : E₁`
satisfying `Box₁ v = μ • v` (`μ ≠ 0`) splits orthogonally into `μ⁻¹ • d₀ (d₀* v)` and
`μ⁻¹ • d₁* (d₁ v)`. -/
theorem eigenmode_exact_coexact_decomp (d₀Adj : E₁ →ₗ[ℂ] E₀)
    (hd₁ : ∀ u v, inner ℂ (d₁ u) v = inner ℂ u (d₁Adj v))
    (hcomp : d₁.comp d₀ = 0) {μ : ℝ} (hμ : μ ≠ 0) {v : E₁}
    (hv : hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj v = (μ : ℂ) • v) :
    v = (μ : ℂ)⁻¹ • d₀ (d₀Adj v) + (μ : ℂ)⁻¹ • d₁Adj (d₁ v) ∧
      inner ℂ ((μ : ℂ)⁻¹ • d₀ (d₀Adj v)) ((μ : ℂ)⁻¹ • d₁Adj (d₁ v)) = 0 := by
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  refine ⟨?_, ?_⟩
  · rw [← smul_add, ← hodgeDolbeaultLaplacian_apply, hv, inv_smul_smul₀ hμc]
  · rw [inner_smul_left, inner_smul_right, inner_exact_coexact_eq_zero hd₁ hcomp,
      mul_zero, mul_zero]

end AdjointIntertwiningAndEigenspaces

end SupersymmetryIntertwining

/-! ### 3. Complex Manifold Chern Curvature and Complex Torus Dolbeault Theory -/

section ComplexManifoldAndTorusBridges

section ChernCurvatureBridge

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
/-- Linear-map cochain complex identity `(∂̄_L) ∘ (∂̄_L) = 0` on `L`-valued `(p, q)`-forms. -/
@[scoped simp] theorem delBarBundle_comp_eq_zero (L : Kollar.HolomorphicLineBundle E M)
    (W : Opens M) (p q : ℕ) :
    (Kollar.BundleDolbeaultForm.delBarBundle L W p (q + 1)).comp
      (Kollar.BundleDolbeaultForm.delBarBundle L W p q) = 0 := by
  ext α i x v
  rw [LinearMap.comp_apply, Kollar.BundleDolbeaultForm.delBarBundle_delBarBundle]
  rfl
/-- Supersymmetry intertwining of `hodgeDolbeaultLaplacian` along the twisted `(0, q)`-Dolbeault
complex `Ω^{0,q}(W, L) →[∂̄_L] Ω^{0,q+1}(W, L) →[∂̄_L] Ω^{0,q+2}(W, L)` on a complex manifold. -/
theorem hodgeDolbeaultLaplacian_comp_delBarBundle (L : Kollar.HolomorphicLineBundle E M)
    (W : Opens M) (q : ℕ)
    (adj₀ : Kollar.BundleDolbeaultForm L W 0 (q + 1) →ₗ[ℂ] Kollar.BundleDolbeaultForm L W 0 q)
    (adj₁ : Kollar.BundleDolbeaultForm L W 0 (q + 2) →ₗ[ℂ]
      Kollar.BundleDolbeaultForm L W 0 (q + 1)) :
    (hodgeDolbeaultLaplacian (Kollar.BundleDolbeaultForm.delBarBundle L W 0 q) adj₀
        (Kollar.BundleDolbeaultForm.delBarBundle L W 0 (q + 1)) adj₁).comp
      (Kollar.BundleDolbeaultForm.delBarBundle L W 0 q) =
    (Kollar.BundleDolbeaultForm.delBarBundle L W 0 q).comp
      (bottomDolbeaultLaplacian (Kollar.BundleDolbeaultForm.delBarBundle L W 0 q) adj₀) :=
  hodgeDolbeaultLaplacian_comp_left adj₀ adj₁ (delBarBundle_comp_eq_zero L W 0 q)
/-- The `ℂ`-linear **Chern connection anticommutator** `[D'_L, ∂̄_L] = D'_L ∘ ∂̄_L + ∂̄_L ∘ D'_L`
on smooth `L`-valued `(p, q)`-forms over `W ⊆ M`. -/
def bundleCurvatureAnticomm {L : Kollar.HolomorphicLineBundle E M}
    (h : Kollar.HermitianLineMetric L) (W : Opens M) (p q : ℕ) :
    Kollar.BundleDolbeaultForm L W p q →ₗ[ℂ] Kollar.BundleDolbeaultForm L W (p + 1) (q + 1) :=
  (Kollar.BundleDolbeaultForm.delBundle h W p (q + 1)).comp
    (Kollar.BundleDolbeaultForm.delBarBundle L W p q) +
  (Kollar.BundleDolbeaultForm.delBarBundle L W (p + 1) q).comp
    (Kollar.BundleDolbeaultForm.delBundle h W p q)
/-- Pointwise evaluation of `bundleCurvatureAnticomm`. -/
@[simp] theorem bundleCurvatureAnticomm_apply {L : Kollar.HolomorphicLineBundle E M}
    (h : Kollar.HermitianLineMetric L) (W : Opens M) (p q : ℕ)
    (α : Kollar.BundleDolbeaultForm L W p q) :
    bundleCurvatureAnticomm h W p q α =
      Kollar.BundleDolbeaultForm.delBundle h W p (q + 1)
        (Kollar.BundleDolbeaultForm.delBarBundle L W p q α) +
      Kollar.BundleDolbeaultForm.delBarBundle L W (p + 1) q
        (Kollar.BundleDolbeaultForm.delBundle h W p q α) := rfl
/-- **Operator Chern Curvature Identity**: `[D'_L, ∂̄_L]` equals exterior multiplication by the
global Chern curvature `(1, 1)`-form `Θ(L, h)`. -/
theorem bundleCurvatureAnticomm_eq_wedgeCurvature {L : Kollar.HolomorphicLineBundle E M}
    (h : Kollar.HermitianLineMetric L) (W : Opens M) (p q : ℕ) :
    bundleCurvatureAnticomm h W p q =
      Kollar.BundleDolbeaultForm.wedgeCurvature (Kollar.chernCurvature h) W p q := by
  ext α i x v
  rw [bundleCurvatureAnticomm_apply,
    Kollar.BundleDolbeaultForm.delBundle_delBarBundle_add_delBarBundle_delBundle]

/-- **Griffiths–Atiyah Obstruction Formula on `∂̄_L`-Closed `(0, q)`-Forms**: if `∂̄_L α = 0`, then
`∂̄_L (D'_L α) = Θ(L, h) ∧ α`, together with Bianchi `d`-closedness `d Θ(L, h) = 0`. -/
theorem delBarBundle_delBundle_of_delBar_eq_zero {L : Kollar.HolomorphicLineBundle E M}
    (h : Kollar.HermitianLineMetric L) (W : Opens M) (q : ℕ)
    {α : Kollar.BundleDolbeaultForm L W 0 q}
    (hclosed : Kollar.BundleDolbeaultForm.delBarBundle L W 0 q α = 0) :
    Kollar.BundleDolbeaultForm.delBarBundle L W 1 q
        (Kollar.BundleDolbeaultForm.delBundle h W 0 q α) =
      Kollar.BundleDolbeaultForm.wedgeCurvature (Kollar.chernCurvature h) W 0 q α ∧
      mextDerivₗ 𝓘(ℝ, E) 2 (Kollar.chernCurvature h).1 = 0 := by
  refine ⟨?_, Kollar.chernCurvature_closed h⟩
  have hanti := Kollar.BundleDolbeaultForm.delBundle_delBarBundle_add_delBarBundle_delBundle
    h W 0 q α
  rw [hclosed, map_zero] at hanti
  exact (zero_add _).symm.trans hanti

end ChernCurvatureBridge

section TorusDolbeaultBridge

open PaperLib.AlgebraicGeometry

/-- The translation-invariant harmonic `1`-form `(x, v) ↦ η₀ v` on `UnitAddTorus d`. -/
def constTorusOneForm {d : Type*} (η₀ : (d → ℝ) →ₗ[ℝ] ℂ) : UnitAddTorus d → (d → ℝ) → ℂ :=
  fun _ v ↦ η₀ v
/-- Pointwise evaluation of `constTorusOneForm`. -/
@[simp] theorem constTorusOneForm_apply {d : Type*} (η₀ : (d → ℝ) →ₗ[ℝ] ℂ)
    (x : UnitAddTorus d) (v : d → ℝ) : constTorusOneForm η₀ x v = η₀ v := rfl
/-- Vanishing of `constTorusOneForm 0`. -/
@[simp] theorem constTorusOneForm_zero (d : Type*) :
    constTorusOneForm (0 : (d → ℝ) →ₗ[ℝ] ℂ) = 0 := rfl
private theorem const_mem_smoothFunctions {d : Type*} [Fintype d] (c : ℂ) :
    (fun _ : UnitAddTorus d ↦ c) ∈ TauCeti.UnitAddTorus.smoothFunctions d := by
  have hmem := (TauCeti.UnitAddTorus.smoothFunctions d).smul_mem c
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions (0 : d → ℤ))
  convert hmem using 1
  ext z
  simp [mFourier_zero]
/-- Every `constTorusOneForm η₀` is a smooth `1`-form on `UnitAddTorus d`. -/
theorem isSmoothTorusOneForm_constTorusOneForm {d : Type*} [Fintype d]
    (η₀ : (d → ℝ) →ₗ[ℝ] ℂ) : IsSmoothTorusOneForm (constTorusOneForm η₀) := by
  rw [isSmoothTorusOneForm_iff]
  exact fun v ↦ const_mem_smoothFunctions (η₀ v)
/-- Every `constTorusOneForm η₀` is `∂̄`-closed on `UnitAddTorus d`. -/
theorem isTorusDelBarClosed_constTorusOneForm {d : Type*} (J : (d → ℝ) →ₗ[ℝ] (d → ℝ))
    (η₀ : (d → ℝ) →ₗ[ℝ] ℂ) : IsTorusDelBarClosed J (constTorusOneForm η₀) := by
  rw [isTorusDelBarClosed_iff]
  intro u w
  simp [constTorusOneForm_apply]
/-- When `η₀ (J v) = -I * η₀ v`, `constTorusOneForm η₀` is `J`-antilinear. -/
theorem isTorusAntilinearForm_constTorusOneForm {d : Type*} {J : (d → ℝ) →ₗ[ℝ] (d → ℝ)}
    {η₀ : (d → ℝ) →ₗ[ℝ] ℂ} (hJ : ∀ v, η₀ (J v) = -Complex.I * η₀ v) :
    IsTorusAntilinearForm J (constTorusOneForm η₀) :=
  IsTorusAntilinearForm.of_add_smul (fun _ u v ↦ η₀.map_add u v)
    (fun _ r v ↦ η₀.map_smul r v) (fun _ v ↦ hJ v)
/-- The `0`-th Fourier mode of any exact `(0, 1)`-component `torusDelBar J u v` vanishes. -/
theorem mFourierCoeff_torusDelBar_zero {d : Type*} [Fintype d]
    (J : (d → ℝ) →ₗ[ℝ] (d → ℝ)) {u : UnitAddTorus d → ℂ}
    (hu : u ∈ TauCeti.UnitAddTorus.smoothFunctions d) (v : d → ℝ) :
    mFourierCoeff (torusDelBar J u v) 0 = 0 := by
  have h1 := UnitAddTorus.lineDeriv_mem_smoothFunctions hu v
  have h2 := UnitAddTorus.lineDeriv_mem_smoothFunctions hu (J v)
  have heq : torusDelBar J u v =
      (1 / 2 : ℂ) • (UnitAddTorus.lineDeriv u v + Complex.I • UnitAddTorus.lineDeriv u (J v)) := by
    ext z
    simp [torusDelBar_apply]
  rw [heq, UnitAddTorus.mFourierCoeff_smul,
    UnitAddTorus.mFourierCoeff_add (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions h1)
      (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
        ((TauCeti.UnitAddTorus.smoothFunctions d).smul_mem Complex.I h2)),
    UnitAddTorus.mFourierCoeff_smul, UnitAddTorus.mFourierCoeff_lineDeriv hu v 0,
    UnitAddTorus.mFourierCoeff_lineDeriv hu (J v) 0]
  simp
private theorem torusDelBar_const_add {d : Type*} [Fintype d] (J : (d → ℝ) →ₗ[ℝ] (d → ℝ))
    (c : ℂ) {g : UnitAddTorus d → ℂ} (hg : g ∈ TauCeti.UnitAddTorus.smoothFunctions d)
    (dir : d → ℝ) : torusDelBar J (fun x ↦ c + g x) dir = torusDelBar J g dir := by
  let fc : UnitAddTorus d → ℂ := fun _ ↦ c
  have hfc : fc ∈ TauCeti.UnitAddTorus.smoothFunctions d := const_mem_smoothFunctions c
  have hsum : fc + g ∈ TauCeti.UnitAddTorus.smoothFunctions d :=
    (TauCeti.UnitAddTorus.smoothFunctions d).add_mem hfc hg
  have hld : ∀ ξ : d → ℝ, UnitAddTorus.lineDeriv (fc + g) ξ = UnitAddTorus.lineDeriv g ξ := by
    intro ξ
    refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
      (UnitAddTorus.lineDeriv_mem_smoothFunctions hsum ξ)
      (UnitAddTorus.lineDeriv_mem_smoothFunctions hg ξ) fun n ↦ ?_
    rw [UnitAddTorus.mFourierCoeff_lineDeriv hsum ξ n,
      UnitAddTorus.mFourierCoeff_lineDeriv hg ξ n,
      UnitAddTorus.mFourierCoeff_add (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions hfc)
        (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions hg) n]
    have hfc0 : (2 * ↑Real.pi * Complex.I * ∑ i, (n i : ℂ) * (ξ i : ℂ)) *
        mFourierCoeff fc n = 0 := by
      by_cases hn : n = 0
      · subst hn
        simp
      · have hfc_eq : fc = c • ⇑(mFourier (0 : d → ℤ)) := by
          ext z
          simp [fc, mFourier_zero]
        rw [hfc_eq, UnitAddTorus.mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
          Pi.single_eq_of_ne hn, smul_zero, mul_zero]
    linear_combination hfc0
  ext z
  have hfg : (fun x ↦ c + g x) = fc + g := rfl
  rw [torusDelBar_apply, torusDelBar_apply, hfg, hld dir, hld (J dir)]

/-- **Global Torus Harmonic–Exact `(0, 1)` Decomposition**: every smooth `J`-antilinear `∂̄`-closed
`1`-form `η` on `UnitAddTorus d` splits into `constTorusOneForm η₀ + torusDelBar J u`. -/
theorem torusDolbeault_harmonic_decomp {d : Type*} [Fintype d]
    {J : (d → ℝ) →ₗ[ℝ] (d → ℝ)} {η : UnitAddTorus d → (d → ℝ) → ℂ}
    (hSmooth : IsSmoothTorusOneForm η) (hAnti : IsTorusAntilinearForm J η)
    (hClosed : IsTorusDelBarClosed J η) :
    ∃ (η₀ : (d → ℝ) →ₗ[ℝ] ℂ) (u : UnitAddTorus d → ℂ),
      u ∈ TauCeti.UnitAddTorus.smoothFunctions d ∧
        IsTorusAntilinearForm J (constTorusOneForm η₀) ∧
        ∀ x v, η x v = constTorusOneForm η₀ x v + torusDelBar J u v x := by
  obtain ⟨u, hu, η₀, hη₀_J, hdecomp⟩ := exists_torus_delBar_eq_sub_const hSmooth hAnti hClosed
  exact ⟨η₀, u, hu, isTorusAntilinearForm_constTorusOneForm hη₀_J, hdecomp⟩

/-- **Uniqueness of the Harmonic `(0, 1)`-Representative on `UnitAddTorus d`**: in any global
decomposition `constTorusOneForm η₀ + ∂̄_J u₁ = constTorusOneForm η₁ + ∂̄_J u₂` with smooth
potentials `u₁, u₂`, the constant harmonic covectors satisfy `η₀ = η₁`. -/
theorem torusDolbeault_harmonic_unique {d : Type*} [Fintype d]
    (J : (d → ℝ) →ₗ[ℝ] (d → ℝ)) {η₀ η₁ : (d → ℝ) →ₗ[ℝ] ℂ}
    {u₁ u₂ : UnitAddTorus d → ℂ}
    (hu₁ : u₁ ∈ TauCeti.UnitAddTorus.smoothFunctions d)
    (hu₂ : u₂ ∈ TauCeti.UnitAddTorus.smoothFunctions d)
    (heq : ∀ x v, constTorusOneForm η₀ x v + torusDelBar J u₁ v x =
      constTorusOneForm η₁ x v + torusDelBar J u₂ v x) : η₀ = η₁ := by
  ext v
  have hm := congrArg (fun g ↦ mFourierCoeff g 0) (funext fun x ↦ heq x v)
  have hc0 : ∀ c : ℂ, mFourierCoeff (fun _ : UnitAddTorus d ↦ c) 0 = c := fun c ↦ by
    have hcf : (fun _ : UnitAddTorus d ↦ c) = c • ⇑(mFourier (0 : d → ℤ)) := by
      ext z
      simp [mFourier_zero]
    rw [hcf, UnitAddTorus.mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
    simp
  have hint0 := TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
    (const_mem_smoothFunctions (d := d) (η₀ v))
  have hint1 := TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
    (const_mem_smoothFunctions (d := d) (η₁ v))
  have hdu1 := TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
    (torusDelBar_mem_smoothFunctions J hu₁ v)
  have hdu2 := TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
    (torusDelBar_mem_smoothFunctions J hu₂ v)
  have hlhs : mFourierCoeff (fun x ↦ constTorusOneForm η₀ x v + torusDelBar J u₁ v x) 0 = η₀ v := by
    change mFourierCoeff ((fun _ ↦ η₀ v) + torusDelBar J u₁ v) 0 = η₀ v
    rw [UnitAddTorus.mFourierCoeff_add hint0 hdu1 0, hc0 (η₀ v),
      mFourierCoeff_torusDelBar_zero J hu₁ v, add_zero]
  have hrhs : mFourierCoeff (fun x ↦ constTorusOneForm η₁ x v + torusDelBar J u₂ v x) 0 = η₁ v := by
    change mFourierCoeff ((fun _ ↦ η₁ v) + torusDelBar J u₂ v) 0 = η₁ v
    rw [UnitAddTorus.mFourierCoeff_add hint1 hdu2 0, hc0 (η₁ v),
      mFourierCoeff_torusDelBar_zero J hu₂ v, add_zero]
  rw [hlhs, hrhs] at hm
  exact hm
/-- On `UnitAddTorus (Fin 2)`, `torusExactWitnessForm` has uniquely zero harmonic class `η₀ = 0`,
whereas `torusNonClosedWitnessForm` admits no harmonic-plus-exact Dolbeault decomposition. -/
theorem torusExact_and_nonClosed_dolbeault_compat :
    (∀ (η₀ : (Fin 2 → ℝ) →ₗ[ℝ] ℂ) (u : UnitAddTorus (Fin 2) → ℂ),
      u ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2) →
      (∀ x v, torusExactWitnessForm x v =
        constTorusOneForm η₀ x v + torusDelBar stdTorusComplexStructure u v x) →
      η₀ = 0) ∧
    ¬ ∃ (η₀ : (Fin 2 → ℝ) →ₗ[ℝ] ℂ) (u : UnitAddTorus (Fin 2) → ℂ),
      u ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2) ∧
      ∀ x v, torusNonClosedWitnessForm x v =
        constTorusOneForm η₀ x v + torusDelBar stdTorusComplexStructure u v x := by
  refine ⟨fun η₀ u hu hdec ↦ ?_, ?_⟩
  · refine torusDolbeault_harmonic_unique stdTorusComplexStructure hu
      (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions torusModeOneZero) fun x v ↦ ?_
    rw [← hdec x v, constTorusOneForm_zero, Pi.zero_apply, Pi.zero_apply, zero_add,
      torusExactWitnessForm_apply]
  · rintro ⟨η₀, u, hu, hdec⟩
    refine not_isTorusDelBarClosed_torusNonClosedWitnessForm ?_
    rw [isTorusDelBarClosed_iff]
    intro v w
    have hv : (fun x ↦ torusNonClosedWitnessForm x w) =
        fun x ↦ η₀ w + torusDelBar stdTorusComplexStructure u w x := funext fun x ↦ hdec x w
    have hw : (fun x ↦ torusNonClosedWitnessForm x v) =
        fun x ↦ η₀ v + torusDelBar stdTorusComplexStructure u v x := funext fun x ↦ hdec x v
    rw [hv, hw,
      torusDelBar_const_add stdTorusComplexStructure (η₀ w)
        (torusDelBar_mem_smoothFunctions stdTorusComplexStructure hu w) v,
      torusDelBar_const_add stdTorusComplexStructure (η₀ v)
        (torusDelBar_mem_smoothFunctions stdTorusComplexStructure hu v) w]
    exact (isTorusDelBarClosed_iff.mp
      (isTorusDelBarClosed_torusDelBar stdTorusComplexStructure hu)) v w

end TorusDolbeaultBridge

end ComplexManifoldAndTorusBridges

/-! ### 4. Ray–Singer Holomorphic Analytic Torsion, McKean–Singer, and Serre–Hodge Parity -/

section RaySingerAnalyticTorsion

/-- **Ray–Singer Holomorphic Analytic Torsion**: `T(ζ') = ∑_{q=0}^d (-1)^q · q · ζ'_q(0)`. -/
def raySingerTorsion (d : ℕ) (ζDeriv : Fin (d + 1) → ℝ) : ℝ :=
  ∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * (q : ℝ) * ζDeriv q
/-- Definitional unfolding of `raySingerTorsion`. -/
theorem raySingerTorsion_def (d : ℕ) (ζDeriv : Fin (d + 1) → ℝ) :
    raySingerTorsion d ζDeriv = ∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * (q : ℝ) * ζDeriv q := rfl
/-- Over a point (`d = 0`), Ray–Singer holomorphic analytic torsion vanishes identically. -/
@[simp] theorem raySingerTorsion_zero_dim (ζDeriv : Fin 1 → ℝ) :
    raySingerTorsion 0 ζDeriv = 0 := by simp [raySingerTorsion]
/-- Vanishing of `raySingerTorsion` on the zero spectral zeta profile. -/
@[simp] theorem raySingerTorsion_zero (d : ℕ) : raySingerTorsion d 0 = 0 := by
  simp [raySingerTorsion]

/-- **Riemann Surface Formula (`d = 1`)**: `raySingerTorsion 1 ζDeriv = -ζDeriv 1`. -/
@[simp] theorem raySingerTorsion_one (ζDeriv : Fin 2 → ℝ) :
    raySingerTorsion 1 ζDeriv = -ζDeriv 1 := by
  rw [raySingerTorsion_def, Fin.sum_univ_two]
  simp
/-- On a Riemann surface (`d = 1`), when `ζDeriv 0 = ζDeriv 1`, `T = -ζDeriv 0`. -/
theorem raySingerTorsion_one_of_eq {ζDeriv : Fin 2 → ℝ} (h : ζDeriv 0 = ζDeriv 1) :
    raySingerTorsion 1 ζDeriv = -ζDeriv 0 := by rw [raySingerTorsion_one, h]
/-- Explicit complex surface (`d = 2`) torsion expansion `-ζDeriv 1 + 2 * ζDeriv 2`. -/
theorem raySingerTorsion_two (ζDeriv : Fin 3 → ℝ) :
    raySingerTorsion 2 ζDeriv = -ζDeriv 1 + 2 * ζDeriv 2 := by
  rw [raySingerTorsion_def, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

/-- **Orthogonal Direct Sum Additivity**: `T(ζ₁ + ζ₂) = T(ζ₁) + T(ζ₂)`. -/
theorem raySingerTorsion_add (d : ℕ) (ζ₁ ζ₂ : Fin (d + 1) → ℝ) :
    raySingerTorsion d (ζ₁ + ζ₂) = raySingerTorsion d ζ₁ + raySingerTorsion d ζ₂ := by
  simp only [raySingerTorsion_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
/-- Real scalar homogeneity of `raySingerTorsion`. -/
theorem raySingerTorsion_smul (d : ℕ) (r : ℝ) (ζDeriv : Fin (d + 1) → ℝ) :
    raySingerTorsion d (r • ζDeriv) = r * raySingerTorsion d ζDeriv := by
  rw [raySingerTorsion_def, raySingerTorsion_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring
/-- `raySingerTorsion d` packaged as an `ℝ`-linear functional `(Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ`. -/
def raySingerTorsionLinear (d : ℕ) : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun := raySingerTorsion d
  map_add' := raySingerTorsion_add d
  map_smul' r ζDeriv := by simp [raySingerTorsion_smul]
/-- Evaluation of `raySingerTorsionLinear`. -/
@[simp] theorem raySingerTorsionLinear_apply (d : ℕ) (ζDeriv : Fin (d + 1) → ℝ) :
    raySingerTorsionLinear d ζDeriv = raySingerTorsion d ζDeriv := rfl
/-- Vanishing of `raySingerTorsionLinear 0`. -/
@[simp] theorem raySingerTorsionLinear_zero_dim : raySingerTorsionLinear 0 = 0 := by
  ext ζDeriv
  simp

/-- **Supersymmetric Positive-Mode Profile**: given coclosed positive-mode spectral quantities
`c : Fin d → ℝ`, pairs `V^{coclosed}_q` with `V^{exact}_{q+1}` as
`z q = Fin.lastCases 0 c q + Fin.cases 0 c q`. -/
def supersymmetricModeProfile (d : ℕ) (c : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  fun q ↦ Fin.lastCases 0 c q + Fin.cases 0 c q
/-- Definitional unfolding of `supersymmetricModeProfile`. -/
theorem supersymmetricModeProfile_def (d : ℕ) (c : Fin d → ℝ) (q : Fin (d + 1)) :
    supersymmetricModeProfile d c q = Fin.lastCases 0 c q + Fin.cases 0 c q := rfl
/-- Zero coclosed profile produces the zero degree profile. -/
@[simp] theorem supersymmetricModeProfile_zero (d : ℕ) :
    supersymmetricModeProfile d 0 = 0 := by
  ext q
  rw [supersymmetricModeProfile_def, Pi.zero_apply, ← add_zero (0 : ℝ)]
  refine congrArg₂ (· + ·) ?_ ?_
  · rcases Fin.eq_castSucc_or_eq_last q with ⟨j, rfl⟩ | rfl
    · simp
    · simp
  · rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨j, rfl⟩
    · simp
    · simp
/-- In positive dimension `d + 1`, degree `0` of `supersymmetricModeProfile` equals `c 0`. -/
@[simp] theorem supersymmetricModeProfile_zero_deg (d : ℕ) (c : Fin (d + 1) → ℝ) :
    supersymmetricModeProfile (d + 1) c 0 = c 0 := by
  change Fin.lastCases 0 c (Fin.castSucc 0) + Fin.cases 0 c 0 = c 0
  rw [Fin.lastCases_castSucc, Fin.cases_zero, add_zero]
/-- In positive dimension `d + 1`, top degree `d + 1` of `supersymmetricModeProfile` equals
`c (Fin.last d)`. -/
@[simp] theorem supersymmetricModeProfile_last_deg (d : ℕ) (c : Fin (d + 1) → ℝ) :
    supersymmetricModeProfile (d + 1) c (Fin.last (d + 1)) = c (Fin.last d) := by
  have hlast : (Fin.last (d + 1) : Fin (d + 2)) = Fin.succ (Fin.last d) := Fin.ext (by simp)
  rw [supersymmetricModeProfile_def, Fin.lastCases_last, zero_add, hlast, Fin.cases_succ]
/-- In interior degrees `0 < q < d`, `supersymmetricModeProfile d c q = c (q - 1) + c q`. -/
theorem supersymmetricModeProfile_interior_deg {d : ℕ} (c : Fin d → ℝ) {q : Fin (d + 1)}
    (hq0 : 0 < (q : ℕ)) (hqd : (q : ℕ) < d) :
    supersymmetricModeProfile d c q =
      c ⟨(q : ℕ) - 1, by omega⟩ + c ⟨(q : ℕ), hqd⟩ := by
  let j₀ : Fin d := ⟨(q : ℕ) - 1, by omega⟩
  let j₁ : Fin d := ⟨(q : ℕ), hqd⟩
  have hcast : q = Fin.castSucc j₁ := Fin.ext rfl
  have hsucc : q = Fin.succ j₀ := by
    ext
    rw [Fin.val_succ]
    change (q : ℕ) = ((q : ℕ) - 1) + 1
    omega
  change supersymmetricModeProfile d c q = c j₀ + c j₁
  rw [supersymmetricModeProfile_def, add_comm (c j₀) (c j₁)]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [hcast, Fin.lastCases_castSucc]
  · rw [hsucc, Fin.cases_succ]

/-- **McKean–Singer Supertrace Vanishing Theorem**: the alternating unweighted sum of any
supersymmetrically paired positive-mode profile vanishes identically in every dimension `d : ℕ`. -/
theorem sum_alternating_supersymmetricModeProfile (d : ℕ) (c : Fin d → ℝ) :
    ∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * supersymmetricModeProfile d c q = 0 := by
  simp only [supersymmetricModeProfile_def, mul_add, Finset.sum_add_distrib]
  rw [Fin.sum_univ_castSucc, Fin.lastCases_last, mul_zero, add_zero]
  simp only [Fin.val_castSucc, Fin.lastCases_castSucc]
  rw [Fin.sum_univ_succ, Fin.cases_zero, mul_zero, zero_add]
  simp only [Fin.val_succ, Fin.cases_succ]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [pow_succ]
  ring

/-- **Ray–Singer Number-Operator Telescoping Theorem**: the number-weighted alternating sum
`raySingerTorsion d (supersymmetricModeProfile d c)` telescopes to
`∑_{j=0}^{d-1} (-1)^{j + 1} c_j`. -/
theorem raySingerTorsion_supersymmetricModeProfile (d : ℕ) (c : Fin d → ℝ) :
    raySingerTorsion d (supersymmetricModeProfile d c) =
      ∑ j : Fin d, (-1 : ℝ) ^ ((j : ℕ) + 1) * c j := by
  rw [raySingerTorsion_def]
  simp only [supersymmetricModeProfile_def, mul_add, Finset.sum_add_distrib]
  rw [Fin.sum_univ_castSucc, Fin.lastCases_last, mul_zero, add_zero]
  simp only [Fin.val_castSucc, Fin.lastCases_castSucc]
  rw [Fin.sum_univ_succ, Fin.cases_zero, mul_zero, zero_add]
  simp only [Fin.val_succ, Fin.cases_succ, Nat.cast_add, Nat.cast_one]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ]
  ring

/-- **Dual Reversed Spectral Zeta Profile** (`q ↦ d - q`), modeling Serre–Hodge duality
`Ω^{0,q}(X, E) ≃ Ω^{0,d-q}(X, E^∨ ⊗ K_X)` on spectral zeta derivatives. -/
def dualZetaProfile (d : ℕ) (ζDeriv : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  fun q ↦ ζDeriv (Fin.rev q)
/-- Pointwise evaluation of `dualZetaProfile`. -/
@[simp] theorem dualZetaProfile_apply (d : ℕ) (ζDeriv : Fin (d + 1) → ℝ) (q : Fin (d + 1)) :
    dualZetaProfile d ζDeriv q = ζDeriv (Fin.rev q) := rfl
/-- Involution law `dualZetaProfile d (dualZetaProfile d ζDeriv) = ζDeriv`. -/
@[simp] theorem dualZetaProfile_dualZetaProfile (d : ℕ) (ζDeriv : Fin (d + 1) → ℝ) :
    dualZetaProfile d (dualZetaProfile d ζDeriv) = ζDeriv :=
  funext fun q ↦ congrArg ζDeriv (Fin.rev_rev q)
private theorem neg_one_pow_rev {d : ℕ} (p : Fin (d + 1)) :
    (-1 : ℝ) ^ (p.rev : ℕ) = (-1 : ℝ) ^ d * (-1 : ℝ) ^ (p : ℕ) := by
  have h1 : (-1 : ℝ) ^ (p.rev : ℕ) * (-1 : ℝ) ^ (p : ℕ) = (-1 : ℝ) ^ d := by
    rw [← pow_add, p.rev_add_cast]
  have hsq : (-1 : ℝ) ^ (p : ℕ) * (-1 : ℝ) ^ (p : ℕ) = 1 := by
    rw [← mul_pow]
    norm_num
  calc (-1 : ℝ) ^ (p.rev : ℕ)
      = (-1 : ℝ) ^ (p.rev : ℕ) * ((-1 : ℝ) ^ (p : ℕ) * (-1 : ℝ) ^ (p : ℕ)) := by rw [hsq, mul_one]
    _ = ((-1 : ℝ) ^ (p.rev : ℕ) * (-1 : ℝ) ^ (p : ℕ)) * (-1 : ℝ) ^ (p : ℕ) := by ring
    _ = (-1 : ℝ) ^ d * (-1 : ℝ) ^ (p : ℕ) := by rw [h1]
/-- General Serre–Hodge reversal identity relating `raySingerTorsion d (dualZetaProfile d ζDeriv)`
to `raySingerTorsion d ζDeriv` and the McKean–Singer supertrace. -/
theorem raySingerTorsion_dualZetaProfile_eq (d : ℕ) (ζDeriv : Fin (d + 1) → ℝ) :
    raySingerTorsion d (dualZetaProfile d ζDeriv) =
      (-1 : ℝ) ^ d * (d : ℝ) * (∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * ζDeriv q) +
        (-1 : ℝ) ^ (d + 1) * raySingerTorsion d ζDeriv := by
  rw [raySingerTorsion_def, raySingerTorsion_def, ← Equiv.sum_comp Fin.revPerm]
  have hterm : ∀ p : Fin (d + 1),
      (-1 : ℝ) ^ (Fin.revPerm p : ℕ) * ((Fin.revPerm p : ℕ) : ℝ) *
          dualZetaProfile d ζDeriv (Fin.revPerm p) =
        (-1 : ℝ) ^ d * (d : ℝ) * ((-1 : ℝ) ^ (p : ℕ) * ζDeriv p) +
          (-1 : ℝ) ^ (d + 1) * ((-1 : ℝ) ^ (p : ℕ) * (p : ℝ) * ζDeriv p) := by
    intro p
    have hrev_val : ((p.rev : ℕ) : ℝ) = (d : ℝ) - (p : ℝ) := by
      have hcast : ((p.rev : ℕ) : ℝ) + (p : ℝ) = (d : ℝ) := by exact_mod_cast p.rev_add_cast
      linarith
    simp only [Fin.revPerm_apply, dualZetaProfile_apply, Fin.rev_rev, neg_one_pow_rev p,
      hrev_val, pow_succ]
    ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Serre–Hodge Duality Parity Theorem**: whenever McKean–Singer supertrace vanishing holds,
`T(dualZetaProfile d ζDeriv) = (-1)^{d + 1} * T(ζDeriv)`. -/
theorem raySingerTorsion_dualZetaProfile_of_supertrace_eq_zero (d : ℕ)
    {ζDeriv : Fin (d + 1) → ℝ}
    (hms : ∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * ζDeriv q = 0) :
    raySingerTorsion d (dualZetaProfile d ζDeriv) =
      (-1 : ℝ) ^ (d + 1) * raySingerTorsion d ζDeriv := by
  rw [raySingerTorsion_dualZetaProfile_eq d ζDeriv, hms, mul_zero, zero_add]
/-- Unconditional Serre–Hodge duality parity on `supersymmetricModeProfile d c`. -/
theorem raySingerTorsion_dualZetaProfile_supersymmetricModeProfile (d : ℕ) (c : Fin d → ℝ) :
    raySingerTorsion d (dualZetaProfile d (supersymmetricModeProfile d c)) =
      (-1 : ℝ) ^ (d + 1) * raySingerTorsion d (supersymmetricModeProfile d c) :=
  raySingerTorsion_dualZetaProfile_of_supertrace_eq_zero d
    (sum_alternating_supersymmetricModeProfile d c)

/-- **Curve Serre Duality Invariance (`d = 1`)**: `T(E^∨ ⊗ K_X) = +T(E)` under McKean–Singer. -/
theorem raySingerTorsion_dualZetaProfile_curve {ζDeriv : Fin 2 → ℝ}
    (hms : ∑ q : Fin 2, (-1 : ℝ) ^ (q : ℕ) * ζDeriv q = 0) :
    raySingerTorsion 1 (dualZetaProfile 1 ζDeriv) = raySingerTorsion 1 ζDeriv := by
  rw [raySingerTorsion_dualZetaProfile_of_supertrace_eq_zero 1 hms]
  norm_num

/-- **Surface Serre Duality Anti-Invariance (`d = 2`)**: `T(E^∨ ⊗ K_X) = -T(E)`. -/
theorem raySingerTorsion_dualZetaProfile_surface {ζDeriv : Fin 3 → ℝ}
    (hms : ∑ q : Fin 3, (-1 : ℝ) ^ (q : ℕ) * ζDeriv q = 0) :
    raySingerTorsion 2 (dualZetaProfile 2 ζDeriv) = -raySingerTorsion 2 ζDeriv := by
  rw [raySingerTorsion_dualZetaProfile_of_supertrace_eq_zero 2 hms]
  norm_num

/-- **Even-Dimensional Self-Dual Vanishing Theorem**: in even complex dimension `d = 2 * k`,
every Serre-self-dual spectral zeta profile satisfying McKean–Singer vanishing has zero torsion. -/
theorem raySingerTorsion_eq_zero_of_even_selfDual (k : ℕ) {ζDeriv : Fin (2 * k + 1) → ℝ}
    (hself : dualZetaProfile (2 * k) ζDeriv = ζDeriv)
    (hms : ∑ q : Fin (2 * k + 1), (-1 : ℝ) ^ (q : ℕ) * ζDeriv q = 0) :
    raySingerTorsion (2 * k) ζDeriv = 0 := by
  have hpar := raySingerTorsion_dualZetaProfile_of_supertrace_eq_zero (2 * k) hms
  have hsign : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [hself, hsign, neg_one_mul] at hpar
  linarith

end RaySingerAnalyticTorsion

/-! ### 5. Concrete Euclidean Witnesses and Cochain `d² = 0` Sharpness Counterexamples -/

section ConcreteWitnessesAndSharpness

/-- Concrete differential `d₀ : ℂ² →ₗ[ℂ] ℂ³` sending `(z₀, z₁) ↦ (2 z₀, 0, 0)`. -/
def witnessDolbeaultD0 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) :=
  (EuclideanSpace.projₗ (𝕜 := ℂ) (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 3) (2 : ℂ))
/-- Formal `L²` adjoint `d₀* : ℂ³ →ₗ[ℂ] ℂ²` sending `(w₀, w₁, w₂) ↦ (2 w₀, 0)`. -/
def witnessDolbeaultD0Adj : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.projₗ (𝕜 := ℂ) (0 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 2) (2 : ℂ))
/-- Concrete differential `d₁ : ℂ³ →ₗ[ℂ] ℂ¹` sending `(w₀, w₁, w₂) ↦ (3 w₂)`. -/
def witnessDolbeaultD1 : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 1) :=
  (EuclideanSpace.projₗ (𝕜 := ℂ) (2 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 1) (3 : ℂ))
/-- Formal `L²` adjoint `d₁* : ℂ¹ →ₗ[ℂ] ℂ³` sending `(u₀) ↦ (0, 0, 3 u₀)`. -/
def witnessDolbeaultD1Adj : EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) :=
  (EuclideanSpace.projₗ (𝕜 := ℂ) (0 : Fin 1)).smulRight (EuclideanSpace.single (2 : Fin 3) (3 : ℂ))
/-- Coordinate formula for `witnessDolbeaultD0`. -/
@[simp] theorem witnessDolbeaultD0_apply (u : EuclideanSpace ℂ (Fin 2)) (i : Fin 3) :
    witnessDolbeaultD0 u i = if i = 0 then 2 * u 0 else 0 := by
  change (u 0 • EuclideanSpace.single (0 : Fin 3) (2 : ℂ)) i = _
  rw [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs with hi
  · ring
  · ring
/-- Coordinate formula for `witnessDolbeaultD0Adj`. -/
@[simp] theorem witnessDolbeaultD0Adj_apply (v : EuclideanSpace ℂ (Fin 3)) (j : Fin 2) :
    witnessDolbeaultD0Adj v j = if j = 0 then 2 * v 0 else 0 := by
  change (v 0 • EuclideanSpace.single (0 : Fin 2) (2 : ℂ)) j = _
  rw [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs with hj
  · ring
  · ring
/-- Coordinate formula for `witnessDolbeaultD1`. -/
@[simp] theorem witnessDolbeaultD1_apply (v : EuclideanSpace ℂ (Fin 3)) (k : Fin 1) :
    witnessDolbeaultD1 v k = 3 * v 2 := by
  fin_cases k
  change (v 2 • EuclideanSpace.single (0 : Fin 1) (3 : ℂ)) 0 = 3 * v 2
  simp [PiLp.smul_apply, mul_comm]
/-- Coordinate formula for `witnessDolbeaultD1Adj`. -/
@[simp] theorem witnessDolbeaultD1Adj_apply (w : EuclideanSpace ℂ (Fin 1)) (i : Fin 3) :
    witnessDolbeaultD1Adj w i = if i = 2 then 3 * w 0 else 0 := by
  change (w 0 • EuclideanSpace.single (2 : Fin 3) (3 : ℂ)) i = _
  rw [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs with hi
  · ring
  · ring
/-- Formal `L²` adjointness of `(witnessDolbeaultD0, witnessDolbeaultD0Adj)`. -/
theorem witnessDolbeaultD0_adjoint (u : EuclideanSpace ℂ (Fin 2))
    (v : EuclideanSpace ℂ (Fin 3)) :
    inner ℂ (witnessDolbeaultD0 u) v = inner ℂ u (witnessDolbeaultD0Adj v) := by
  change inner ℂ (u 0 • EuclideanSpace.single (0 : Fin 3) (2 : ℂ)) v =
    inner ℂ u (v 0 • EuclideanSpace.single (0 : Fin 2) (2 : ℂ))
  rw [inner_smul_left, EuclideanSpace.inner_single_left, inner_smul_right,
    EuclideanSpace.inner_single_right, conj_ofNat]
  ring
/-- Formal `L²` adjointness of `(witnessDolbeaultD1, witnessDolbeaultD1Adj)`. -/
theorem witnessDolbeaultD1_adjoint (v : EuclideanSpace ℂ (Fin 3))
    (w : EuclideanSpace ℂ (Fin 1)) :
    inner ℂ (witnessDolbeaultD1 v) w = inner ℂ v (witnessDolbeaultD1Adj w) := by
  change inner ℂ (v 2 • EuclideanSpace.single (0 : Fin 1) (3 : ℂ)) w =
    inner ℂ v (w 0 • EuclideanSpace.single (2 : Fin 3) (3 : ℂ))
  rw [inner_smul_left, EuclideanSpace.inner_single_left, inner_smul_right,
    EuclideanSpace.inner_single_right, conj_ofNat]
  ring
/-- Cochain complex condition `witnessDolbeaultD1 ∘ witnessDolbeaultD0 = 0`. -/
@[simp] theorem witnessDolbeault_comp_eq_zero :
    witnessDolbeaultD1.comp witnessDolbeaultD0 = 0 := by
  ext u k
  simp
/-- Dual adjoint cochain identity `witnessDolbeaultD0Adj ∘ witnessDolbeaultD1Adj = 0`. -/
@[simp] theorem witnessDolbeault_adj_comp_eq_zero :
    witnessDolbeaultD0Adj.comp witnessDolbeaultD1Adj = 0 :=
  adjoint_comp_eq_zero witnessDolbeaultD0_adjoint witnessDolbeaultD1_adjoint
    witnessDolbeault_comp_eq_zero

/-- **Concrete Euclidean `ℂ² → ℂ³ → ℂ¹` Witness**: `(witnessDolbeaultD0, witnessDolbeaultD1)`
exhibits a nonzero harmonic `(0, 1)`-mode `e₁`, an isometric positive `Box₀`-eigenmode `e₀` of
eigenvalue `4`, and a coclosed `Box₁`-eigenmode `e₂` of eigenvalue `9`. -/
theorem witnessDolbeault_harmonic_and_spectrum :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
    let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
    let box₀ := bottomDolbeaultLaplacian witnessDolbeaultD0 witnessDolbeaultD0Adj
    let box₁ := hodgeDolbeaultLaplacian witnessDolbeaultD0 witnessDolbeaultD0Adj
      witnessDolbeaultD1 witnessDolbeaultD1Adj
    let box₂ := topDolbeaultLaplacian witnessDolbeaultD1 witnessDolbeaultD1Adj
    e₁ ≠ 0 ∧ box₁ e₁ = 0 ∧
      box₀ e₀ = (4 : ℂ) • e₀ ∧
      box₁ (witnessDolbeaultD0 e₀) = (4 : ℂ) • witnessDolbeaultD0 e₀ ∧
      ‖(Real.sqrt 4 : ℂ)⁻¹ • witnessDolbeaultD0 e₀‖ = ‖e₀‖ ∧
      box₁ e₂ = (9 : ℂ) • e₂ ∧
      box₂ (witnessDolbeaultD1 e₂) = (9 : ℂ) • witnessDolbeaultD1 e₂ := by
  intro e₀ e₁ e₂ box₀ box₁ box₂
  have he0_ne : e₀ ≠ 0 := by
    intro h0
    have h1 : e₀ 0 = 0 := by rw [h0, PiLp.zero_apply]
    simp [e₀] at h1
  have he1_ne : e₁ ≠ 0 := by
    intro h0
    have h1 : e₁ 1 = 0 := by rw [h0, PiLp.zero_apply]
    simp [e₁] at h1
  have hbox0 : box₀ e₀ = (4 : ℂ) • e₀ := by
    ext j
    fin_cases j
    · simp [box₀, e₀]
      norm_num
    · simp [box₀, e₀]
  have hpair := positiveEigenmode_supersymmetry_bottom witnessDolbeaultD1Adj
    witnessDolbeaultD0_adjoint witnessDolbeault_comp_eq_zero (by norm_num : (0 : ℝ) < 4)
    he0_ne hbox0
  have hbox1_e1 : box₁ e₁ = 0 := by
    ext i
    fin_cases i
    · simp [box₁, e₁]
    · simp [box₁, e₁]
    · simp [box₁, e₁]
  have hbox1_e2 : box₁ e₂ = (9 : ℂ) • e₂ := by
    ext i
    fin_cases i
    · simp [box₁, e₂]
    · simp [box₁, e₂]
    · simp [box₁, e₂]
      norm_num
  have hbox2_e2 : box₂ (witnessDolbeaultD1 e₂) = (9 : ℂ) • witnessDolbeaultD1 e₂ := by
    rw [topDolbeaultLaplacian_apply_right witnessDolbeaultD0Adj witnessDolbeaultD1Adj
      witnessDolbeault_comp_eq_zero e₂, hbox1_e2, LinearMap.map_smul]
  exact ⟨he1_ne, hbox1_e1, hbox0, hpair.2.1, hpair.2.2.2.2, hbox1_e2, hbox2_e2⟩
/-- Explicit evaluations of `raySingerTorsion` in complex dimensions `d = 1, 2, 3`. -/
theorem raySingerTorsion_concrete_dim_evaluations :
    raySingerTorsion 1 (supersymmetricModeProfile 1 ![-Real.log 4]) = Real.log 4 ∧
      raySingerTorsion 2 (supersymmetricModeProfile 2 ![-Real.log 4, -Real.log 9]) =
        Real.log 4 - Real.log 9 ∧
      raySingerTorsion 3 (supersymmetricModeProfile 3 ![-2, 5, -3]) = 10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [raySingerTorsion_supersymmetricModeProfile, Fin.sum_univ_one]
    simp
  · rw [raySingerTorsion_supersymmetricModeProfile, Fin.sum_univ_two]
    norm_num
    ring
  · rw [raySingerTorsion_supersymmetricModeProfile, Fin.sum_univ_three]
    norm_num

/-- **Sharpness Counterexample (`d₁ ∘ d₀ ≠ 0`)**: on `E = EuclideanSpace ℂ (Fin 1)` with formally
self-adjoint differentials `d₀ = id` and `d₁ = id`, `d₁ ∘ d₀ ≠ 0`, supersymmetry intertwining
`(Box₁ ∘ d₀ = d₀ ∘ Box₀)` fails (`2 ≠ 1`), McKean–Singer alternating heat-trace cancellation fails
for every `t ≥ 0`, and Serre–Hodge duality parity fails on `![0, -Real.log 2, 0]`. -/
theorem nonComplex_sharpness_counterexample :
    let id₁ : EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 1) := LinearMap.id
    let ζBroken : Fin 3 → ℝ := ![0, -Real.log 2, 0]
    (∀ u v, inner ℂ (id₁ u) v = inner ℂ u (id₁ v)) ∧
      id₁.comp id₁ ≠ 0 ∧
      (hodgeDolbeaultLaplacian id₁ id₁ id₁ id₁).comp id₁ ≠
        id₁.comp (bottomDolbeaultLaplacian id₁ id₁) ∧
      (∀ t : ℝ, 0 ≤ t →
        ∑ q : Fin 3, (-1 : ℝ) ^ (q : ℕ) *
          ![Real.exp (-t), Real.exp (-2 * t), Real.exp (-t)] q ≠ 0) ∧
      dualZetaProfile 2 ζBroken = ζBroken ∧
      raySingerTorsion 2 (dualZetaProfile 2 ζBroken) ≠
        (-1 : ℝ) ^ (2 + 1) * raySingerTorsion 2 ζBroken := by
  intro id₁ ζBroken
  let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  have hdual : dualZetaProfile 2 ζBroken = ζBroken := by
    ext q
    fin_cases q
    · rfl
    · rfl
    · rfl
  refine ⟨fun _ _ ↦ rfl, ?_, ?_, ?_, hdual, ?_⟩
  · intro hcomp
    have hpt := congrArg (fun f ↦ f e₀ 0) hcomp
    simp [id₁, e₀] at hpt
  · intro hinter
    have hpt := congrArg (fun f ↦ f e₀ 0) hinter
    simp [id₁, e₀] at hpt
  · intro t ht heq
    rw [Fin.sum_univ_three] at heq
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq
    norm_num at heq
    have hle : Real.exp (-(2 * t)) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    have hpos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    linarith
  · have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hval : raySingerTorsion 2 ζBroken = Real.log 2 := by
      rw [raySingerTorsion_two]
      simp [ζBroken]
    rw [hdual, hval]
    intro heq
    norm_num at heq
    exact hlog (by linarith)
/-- Unconditional evaluation of the non-complex `hodgeDolbeaultLaplacian` and
`topDolbeaultLaplacian` on `EuclideanSpace ℂ (Fin 1)` (`Box₁ = 2 • id`, `Box₂ = id`). -/
theorem nonComplex_laplacians_apply (v : EuclideanSpace ℂ (Fin 1)) :
    hodgeDolbeaultLaplacian LinearMap.id LinearMap.id LinearMap.id LinearMap.id v = (2 : ℂ) • v ∧
      topDolbeaultLaplacian (E₁ := EuclideanSpace ℂ (Fin 1)) LinearMap.id LinearMap.id v = v :=
  ⟨(two_smul ℂ v).symm, rfl⟩

end ConcreteWitnessesAndSharpness

end AlgebraicGeometry.Arakelov

end
