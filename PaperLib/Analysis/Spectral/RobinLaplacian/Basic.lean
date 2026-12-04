/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.DirichletMaxMin.Basic
public import PaperLib.Analysis.Spectral.NeumannSpectrum.Basic
public import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Trace
public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import PaperLib.Analysis.Sobolev.Duality.Basic
import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
import PaperLib.Analysis.Spectral.CompactCoercive
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.InfiniteDimensional
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Variational Spectrum and Parameter Limits of the Robin Laplacian

Under standard Lean axioms, variational spectral theory and endpoint parameter limits for the
unweighted Robin Laplacian `-\Delta u = \lambda u` in `\Omega`, `\partial_\nu u + \sigma u = 0` on
`\partial\Omega` (`\sigma \in \mathbb{R}`) on bounded Lipschitz domains `\Omega \subset
\mathbb{R}^d`, formulated directly on the Sobolev Hilbert spaces `W^{1,2}(\Omega)` and
`W^{1,2}_0(\Omega)`:

1. **Variational forms, Courant–Fischer eigenvalues, and spectral gaps**:
   defines `robinLaplacianBilin`, `robinLaplacianFormL`, `robinLaplacianL2FormL`, the `0`-indexed
   Courant–Fischer Robin eigenvalues `robinLaplacianEigenvalue`, the `0`-indexed Courant–Fischer
   Dirichlet eigenvalues `dirichletLaplacianEigenvalue`, the Robin-to-Neumann eigenvalue gaps
   `robinLaplacianGap`, and their Cesàro cumulative averages `robinLaplacianCesaroGap`.
2. **Neumann reduction, shifted coercivity, discrete eigenbases, and max-min identification**:
   establishes the reduction at `\sigma = 0` to `neumannDirichletBilin` and `neumannEigenvalue`,
   proves shifted coercivity `exists_pos_isCoercive_robinLaplacianFormL_add_smul`, constructs
   complete `L^2(\Omega)`-orthonormal weak Robin and Dirichlet eigenbases coinciding with
   `robinLaplacianEigenvalue` and `dirichletLaplacianEigenvalue`, and identifies
   `dirichletLaplacianEigenvalue Ω k = dirichletVariationalEigenvalue Ω (k + 1)`.
3. **Parameter monotonicity, strict ground-state inequality, and endpoint limits**:
   proves monotonicity in `\sigma`, the universal Dirichlet upper bound
   `robinLaplacianEigenvalue hΩ σ k ≤ dirichletLaplacianEigenvalue Ω k`, the strict ground-state
   inequality `robinLaplacianEigenvalue hΩ σ 0 < dirichletLaplacianEigenvalue Ω 0` via the
   Stampacchia modulus `|u_0| \in W^{1,2}_0(\Omega)` and testing against `constOneW1p`, the
   quantitative small-coupling Lipschitz estimate `\lambda_k^\sigma - \mu_k = \mathcal{O}(|\sigma|)`
   as `\sigma \to 0`, the unconditional Dirichlet limit
   `\lim_{\sigma \to +\infty} \lambda_k^\sigma(\Omega) = \lambda_k^D(\Omega)` on every bounded
   Lipschitz domain, and a concrete unit-disk witness `unitDisk_robinLaplacian_witness`.

## Main declarations

* `TauCeti.PDE.robinLaplacianBilin`, `TauCeti.PDE.robinLaplacianFormL`,
  `TauCeti.PDE.robinLaplacianL2FormL`: algebraic and continuous Robin and `L²` bilinear forms on
  `W^{1,2}(\Omega)`.
* `TauCeti.PDE.robinLaplacianEigenvalue`, `TauCeti.PDE.dirichletLaplacianEigenvalue`: `0`-indexed
  Courant–Fischer Robin and Dirichlet Laplacian eigenvalues.
* `TauCeti.PDE.robinLaplacianGap`, `TauCeti.PDE.robinLaplacianCesaroGap`: individual and Cesàro
  mean Robin-to-Neumann eigenvalue shifts.
* `TauCeti.PDE.robinLaplacianBilin_zero`, `TauCeti.PDE.robinLaplacianEigenvalue_zero`,
  `TauCeti.PDE.robinLaplacianGap_zero`, `TauCeti.PDE.robinLaplacianCesaroGap_zero`: exact reduction
  at `\sigma = 0`.
* `TauCeti.PDE.exists_pos_isCoercive_robinLaplacianFormL_add_smul`,
  `TauCeti.PDE.exists_robinLaplacian_hilbertBasis`,
  `TauCeti.PDE.exists_dirichletLaplacian_hilbertBasis`,
  `TauCeti.PDE.dirichletLaplacianEigenvalue_eq_dirichletVariationalEigenvalue`: shifted coercivity,
  discrete Robin and Dirichlet eigenbases, and bridge to `1`-indexed max-min Dirichlet eigenvalues.
* `TauCeti.PDE.monotone_robinLaplacianEigenvalue`,
  `TauCeti.PDE.robinLaplacianEigenvalue_le_dirichletLaplacianEigenvalue`,
  `TauCeti.PDE.robinLaplacianEigenvalue_zero_lt_dirichletLaplacianEigenvalue_zero`,
  `TauCeti.PDE.isBigO_robinLaplacianEigenvalue_sub_neumannEigenvalue`,
  `TauCeti.PDE.tendsto_robinLaplacianEigenvalue_atTop`,
  `TauCeti.PDE.unitDisk_robinLaplacian_witness`: parameter comparison, strict ground-state gap,
  small-coupling rate, large-coupling Dirichlet limit, and unit-disk realization.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Asymptotics Bornology Filter _root_.MeasureTheory Metric Module Set TopologicalSpace Topology
open PaperLib.Analysis.Sobolev
open scoped ENNReal InnerProductSpace NNReal

private lemma orthonormal_inner_eq_ite {ι H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : ι → H} (hb : Orthonormal ℝ b)
    (i j : ι) : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [hb.1 i]
  · simp [h, hb.2 h]

private lemma courantFischer_eq_zero_of_subsingleton {X : Type*} [AddCommGroup X] [Module ℝ X]
    [Subsingleton X] (a b : LinearMap.BilinForm ℝ X) (V : Submodule ℝ X) (k : ℕ) :
    a.courantFischer b V k = 0 := by
  have hempty : a.courantFischerSet b V k = ∅ := by
    ext r
    simp only [LinearMap.BilinForm.mem_courantFischerSet_iff, mem_empty_iff_false, iff_false,
      not_exists, not_and]
    intro W _ _ hdim
    have h0 : Module.finrank ℝ W = 0 := Module.finrank_zero_of_subsingleton
    omega
  rw [LinearMap.BilinForm.courantFischer_def, hempty, Real.sInf_empty]

private lemma subsingleton_w1p_of_empty {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hemp : (Ω : Set (EuclideanSpace ℝ (Fin d))) = ∅) :
    Subsingleton (W1p volume Ω 2) :=
  ⟨fun u v ↦ W1p.ext_value <| Lp.ext <| by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [hemp] at hx
    exact hx.elim⟩

/-! ### Section 1: Variational Forms, Eigenvalues, and Spectral Gaps -/

section Definitions

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Unweighted Robin Laplacian bilinear form
`a_σ(u, v) = ⟪∇u, ∇v⟫_{L²(Ω)} + σ ⟪γ_Ω u, γ_Ω v⟫_{L²(∂Ω)}` on `W^{1,2}(Ω)`. -/
def robinLaplacianBilin
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ : ℝ) :
    LinearMap.BilinForm ℝ (W1p volume Ω 2) :=
  neumannDirichletBilin Ω +
    σ • LinearMap.mk₂ ℝ
      (fun u v ↦ ⟪euclideanFrontierTraceL hΩ u, euclideanFrontierTraceL hΩ v⟫_ℝ)
      (fun u₁ u₂ v ↦ by simp only [map_add, inner_add_left])
      (fun c u v ↦ by simp only [map_smul, real_inner_smul_left, smul_eq_mul])
      (fun u v₁ v₂ ↦ by simp only [map_add, inner_add_right])
      (fun c u v ↦ by simp only [map_smul, real_inner_smul_right, smul_eq_mul])

/-- Definitional formula for `robinLaplacianBilin`. -/
theorem robinLaplacianBilin_def
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ : ℝ) :
    robinLaplacianBilin hΩ σ =
      neumannDirichletBilin Ω +
        σ • LinearMap.mk₂ ℝ
          (fun u v ↦ ⟪euclideanFrontierTraceL hΩ u, euclideanFrontierTraceL hΩ v⟫_ℝ)
          (fun u₁ u₂ v ↦ by simp only [map_add, inner_add_left])
          (fun c u v ↦ by simp only [map_smul, real_inner_smul_left, smul_eq_mul])
          (fun u v₁ v₂ ↦ by simp only [map_add, inner_add_right])
          (fun c u v ↦ by simp only [map_smul, real_inner_smul_right, smul_eq_mul]) :=
  rfl

/-- Pointwise evaluation of `robinLaplacianBilin` on `W^{1,2}(Ω)`. -/
@[simp, grind =]
theorem robinLaplacianBilin_apply
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ : ℝ)
    (u v : W1p volume Ω 2) :
    robinLaplacianBilin hΩ σ u v =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ +
        σ * ⟪euclideanFrontierTraceL hΩ u, euclideanFrontierTraceL hΩ v⟫_ℝ :=
  rfl

/-- Diagonal evaluation of `robinLaplacianBilin`:
`a_σ(u, u) = ‖∇u‖²_{L²(Ω)} + σ ‖γ_Ω u‖²_{L²(∂Ω)}`. -/
theorem robinLaplacianBilin_self
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ : ℝ)
    (u : W1p volume Ω 2) :
    robinLaplacianBilin hΩ σ u u =
      ‖W1p.gradient u‖ ^ 2 + σ * ‖euclideanFrontierTraceL hΩ u‖ ^ 2 := by
  rw [robinLaplacianBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Symmetry of `robinLaplacianBilin`. -/
theorem robinLaplacianBilin_symm
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ : ℝ) :
    (robinLaplacianBilin hΩ σ).IsSymm :=
  ⟨fun u v ↦ by
    rw [robinLaplacianBilin_apply, robinLaplacianBilin_apply, real_inner_comm (W1p.gradient u),
      real_inner_comm (euclideanFrontierTraceL hΩ u)]⟩

/-- Continuous unweighted Robin bilinear form on `W^{1,2}(Ω)`. -/
def robinLaplacianFormL
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ : ℝ) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (innerSL ℝ (E := Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).bilinearComp
    (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
    (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)) +
  σ • (innerSL ℝ (E := Lp ℝ 2
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))).bilinearComp
    (euclideanFrontierTraceL hΩ) (euclideanFrontierTraceL hΩ)

/-- Definitional formula for `robinLaplacianFormL`. -/
theorem robinLaplacianFormL_def
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ : ℝ) :
    robinLaplacianFormL hΩ σ =
      (innerSL ℝ (E := Lp (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).bilinearComp
        (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
        (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)) +
      σ • (innerSL ℝ (E := Lp ℝ 2
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))).bilinearComp
        (euclideanFrontierTraceL hΩ) (euclideanFrontierTraceL hΩ) :=
  rfl

/-- Pointwise evaluation of `robinLaplacianFormL` on `W^{1,2}(Ω)`. -/
@[simp, grind =]
theorem robinLaplacianFormL_apply
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ : ℝ)
    (u v : W1p volume Ω 2) :
    robinLaplacianFormL hΩ σ u v =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ +
        σ * ⟪euclideanFrontierTraceL hΩ u, euclideanFrontierTraceL hΩ v⟫_ℝ := by
  simp [robinLaplacianFormL_def]

/-- Agreement between `robinLaplacianFormL` and `robinLaplacianBilin`. -/
theorem robinLaplacianFormL_eq_robinLaplacianBilin
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ : ℝ)
    (u v : W1p volume Ω 2) :
    robinLaplacianFormL hΩ σ u v = robinLaplacianBilin hΩ σ u v := by
  rw [robinLaplacianFormL_apply, robinLaplacianBilin_apply]

/-- Continuous `L²(Ω)` inner-product bilinear form `(u, v) ↦ ⟪u, v⟫_{L²(Ω)}` on `W^{1,2}(Ω)`. -/
def robinLaplacianL2FormL (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (innerSL ℝ (E := Lp ℝ 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).bilinearComp
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))

/-- Definitional formula for `robinLaplacianL2FormL`. -/
theorem robinLaplacianL2FormL_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    robinLaplacianL2FormL Ω =
      (innerSL ℝ (E := Lp ℝ 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).bilinearComp
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
  rfl

/-- Pointwise evaluation of `robinLaplacianL2FormL`. -/
@[simp, grind =]
theorem robinLaplacianL2FormL_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : W1p volume Ω 2) :
    robinLaplacianL2FormL Ω u v = ⟪W1p.value u, W1p.value v⟫_ℝ := by
  simp [robinLaplacianL2FormL_def]

/-- The `k`-th (`0`-indexed) Courant–Fischer Robin Laplacian eigenvalue `λ_k^σ(Ω)` on
`W^{1,2}(Ω)`. -/
def robinLaplacianEigenvalue
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ : ℝ) (k : ℕ) : ℝ :=
  LinearMap.BilinForm.courantFischer (robinLaplacianBilin hΩ σ) (neumannL2Bilin Ω) ⊤ k

/-- Definitional formula for `robinLaplacianEigenvalue`. -/
theorem robinLaplacianEigenvalue_def
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ : ℝ) (k : ℕ) :
    robinLaplacianEigenvalue hΩ σ k =
      LinearMap.BilinForm.courantFischer (robinLaplacianBilin hΩ σ) (neumannL2Bilin Ω) ⊤ k :=
  rfl

/-- The `k`-th (`0`-indexed) Courant–Fischer Dirichlet Laplacian eigenvalue `λ_k^D(Ω)` on
`W^{1,2}_0(Ω) ≤ W^{1,2}(Ω)`. -/
def dirichletLaplacianEigenvalue (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ) : ℝ :=
  LinearMap.BilinForm.courantFischer (neumannDirichletBilin Ω) (neumannL2Bilin Ω)
    (w1p0Submodule volume Ω 2).toSubmodule k

/-- Definitional formula for `dirichletLaplacianEigenvalue`. -/
theorem dirichletLaplacianEigenvalue_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    dirichletLaplacianEigenvalue Ω k =
      LinearMap.BilinForm.courantFischer (neumannDirichletBilin Ω) (neumannL2Bilin Ω)
        (w1p0Submodule volume Ω 2).toSubmodule k :=
  rfl

/-- Every Courant–Fischer Dirichlet eigenvalue is nonnegative. -/
theorem dirichletLaplacianEigenvalue_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    0 ≤ dirichletLaplacianEigenvalue Ω k := by
  rw [dirichletLaplacianEigenvalue_def, LinearMap.BilinForm.courantFischer_def]
  refine Real.sInf_nonneg ?_
  rintro r ⟨W, _, _, _, rfl⟩
  rw [LinearMap.BilinForm.subspaceRayleighSup_def]
  refine Real.sSup_nonneg ?_
  rintro q ⟨u, _, rfl⟩
  rw [LinearMap.BilinForm.rayleighQuotient_def, neumannDirichletBilin_self, neumannL2Bilin_self]
  positivity

/-- The `k`-th Robin-to-Neumann eigenvalue gap `g_k(Ω, σ) = λ_k^σ(Ω) - μ_k(Ω)`. -/
def robinLaplacianGap
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ : ℝ) (k : ℕ) : ℝ :=
  robinLaplacianEigenvalue hΩ σ k - neumannEigenvalue Ω k

/-- Definitional formula for `robinLaplacianGap`. -/
theorem robinLaplacianGap_def
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ : ℝ) (k : ℕ) :
    robinLaplacianGap hΩ σ k = robinLaplacianEigenvalue hΩ σ k - neumannEigenvalue Ω k :=
  rfl

/-- The `N`-term Cesàro cumulative average `G_N(Ω, σ) = N⁻¹ ∑_{k < N} (λ_k^σ(Ω) - μ_k(Ω))`. -/
def robinLaplacianCesaroGap
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, robinLaplacianGap hΩ σ k

/-- Definitional formula for `robinLaplacianCesaroGap`. -/
theorem robinLaplacianCesaroGap_def
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ : ℝ) (N : ℕ) :
    robinLaplacianCesaroGap hΩ σ N =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, robinLaplacianGap hΩ σ k :=
  rfl

/-- At `σ = 0`, `robinLaplacianBilin` reduces identically to `neumannDirichletBilin`. -/
@[simp, grind =]
theorem robinLaplacianBilin_zero
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    robinLaplacianBilin hΩ 0 = neumannDirichletBilin Ω := by
  ext u v
  simp

/-- At `σ = 0`, `robinLaplacianEigenvalue` coincides with `neumannEigenvalue`. -/
@[simp, grind =]
theorem robinLaplacianEigenvalue_zero
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    robinLaplacianEigenvalue hΩ 0 k = neumannEigenvalue Ω k := by
  rw [robinLaplacianEigenvalue_def, robinLaplacianBilin_zero, neumannEigenvalue_def]

/-- At `σ = 0`, every Robin-to-Neumann eigenvalue gap vanishes. -/
@[simp, grind =]
theorem robinLaplacianGap_zero
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    robinLaplacianGap hΩ 0 k = 0 := by
  rw [robinLaplacianGap_def, robinLaplacianEigenvalue_zero, sub_self]

/-- At `σ = 0`, every Cesàro mean Robin-to-Neumann gap vanishes. -/
@[simp, grind =]
theorem robinLaplacianCesaroGap_zero
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (N : ℕ) :
    robinLaplacianCesaroGap hΩ 0 N = 0 := by
  simp [robinLaplacianCesaroGap_def]

end Definitions

/-! ### Section 2: Shifted Coercivity, Discrete Robin & Dirichlet Eigenbases, and Max-Min Bridge -/

section DiscreteSpectra

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Young trace inequality in `W^{1,2}(Ω)`: for every `ε > 0`, there exists `C ≥ 0` such that
`‖γ_Ω u‖²_{L²(∂Ω)} ≤ ε ‖∇u‖²_{L²(Ω)} + C ‖u‖²_{L²(Ω)}`. -/
theorem exists_norm_euclideanFrontierTraceL_sq_le_add
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p volume Ω 2,
      ‖euclideanFrontierTraceL hΩ u‖ ^ 2 ≤
        ε * ‖W1p.gradient u‖ ^ 2 + C * ‖W1p.value u‖ ^ 2 := by
  obtain ⟨K, hK, htr⟩ := exists_norm_euclideanFrontierTraceL_le_mul_rpow hΩ
  refine ⟨ε + K ^ 4 / (4 * ε), by positivity, fun u ↦ ?_⟩
  have htr' : ‖euclideanFrontierTraceL hΩ u‖ ≤ K * √‖W1p.value u‖ * √‖u‖ := by
    simpa only [← Real.sqrt_eq_rpow] using htr u
  have hsq : ‖euclideanFrontierTraceL hΩ u‖ ^ 2 ≤ K ^ 2 * ‖W1p.value u‖ * ‖u‖ :=
    (pow_le_pow_left₀ (norm_nonneg _) htr' 2).trans_eq <| by
      rw [mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]
  have hamgm : K ^ 2 * ‖W1p.value u‖ * ‖u‖ ≤
      ε * ‖u‖ ^ 2 + (K ^ 4 / (4 * ε)) * ‖W1p.value u‖ ^ 2 := by
    have h4ε : 0 < 4 * ε := by positivity
    refine le_of_mul_le_mul_left ?_ h4ε
    have hdiff : 4 * ε * (ε * ‖u‖ ^ 2 + (K ^ 4 / (4 * ε)) * ‖W1p.value u‖ ^ 2) -
        4 * ε * (K ^ 2 * ‖W1p.value u‖ * ‖u‖) =
        (2 * ε * ‖u‖ - K ^ 2 * ‖W1p.value u‖) ^ 2 := by
      field_simp; ring
    linarith [sq_nonneg (2 * ε * ‖u‖ - K ^ 2 * ‖W1p.value u‖)]
  have hnorm := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  rw [hnorm] at hamgm
  linarith

private lemma coercive_trace_arith {σ K val2 grad2 tr2 ε C : ℝ}
    (hε : 0 < ε) (hσε : |σ| * ε ≤ 1 / 2) (hC : C = ε + K ^ 4 / (4 * ε))
    (hval2 : 0 ≤ val2) (hgrad2 : 0 ≤ grad2) (htr0 : 0 ≤ tr2)
    (htr : tr2 ≤ K ^ 2 * Real.sqrt val2 * Real.sqrt (val2 + grad2)) :
    (1 / 2) * (val2 + grad2) ≤
      grad2 + σ * tr2 + (|σ| * C + 1) * val2 := by
  have h4ε : 0 < 4 * ε := by positivity
  have hamgm : K ^ 2 * Real.sqrt val2 * Real.sqrt (val2 + grad2) ≤
      ε * (val2 + grad2) + (K ^ 4 / (4 * ε)) * val2 := by
    refine le_of_mul_le_mul_left ?_ h4ε
    have hdiff : 4 * ε * (K ^ 2 * Real.sqrt val2 * Real.sqrt (val2 + grad2)) +
        (2 * ε * Real.sqrt (val2 + grad2) - K ^ 2 * Real.sqrt val2) ^ 2 =
        4 * ε * (ε * (val2 + grad2) + (K ^ 4 / (4 * ε)) * val2) := by
      have hne : ε ≠ 0 := hε.ne'
      have hsq1 : Real.sqrt val2 ^ 2 = val2 := Real.sq_sqrt hval2
      have hsq2 : Real.sqrt (val2 + grad2) ^ 2 = val2 + grad2 := Real.sq_sqrt (by linarith)
      calc
        4 * ε * (K ^ 2 * Real.sqrt val2 * Real.sqrt (val2 + grad2)) +
            (2 * ε * Real.sqrt (val2 + grad2) - K ^ 2 * Real.sqrt val2) ^ 2
          = 4 * ε ^ 2 * Real.sqrt (val2 + grad2) ^ 2 + K ^ 4 * Real.sqrt val2 ^ 2 := by ring
        _ = 4 * ε ^ 2 * (val2 + grad2) + K ^ 4 * val2 := by rw [hsq1, hsq2]
        _ = 4 * ε * (ε * (val2 + grad2) + (K ^ 4 / (4 * ε)) * val2) := by field_simp [hne]
    linarith only [hdiff, sq_nonneg (2 * ε * Real.sqrt (val2 + grad2) - K ^ 2 * Real.sqrt val2)]
  have htrC : tr2 ≤ ε * grad2 + C * val2 := by
    have heq : ε * (val2 + grad2) + (K ^ 4 / (4 * ε)) * val2 = ε * grad2 + C * val2 := by
      rw [hC]; ring
    exact htr.trans (hamgm.trans_eq heq)
  have hneg : -(σ * tr2) ≤ |σ| * tr2 := by
    simpa [neg_mul] using mul_le_mul_of_nonneg_right (neg_le_abs σ) htr0
  have h1 : |σ| * tr2 ≤ (1 / 2) * grad2 + (|σ| * C) * val2 := by
    calc |σ| * tr2 ≤ |σ| * (ε * grad2 + C * val2) := mul_le_mul_of_nonneg_left htrC (abs_nonneg σ)
      _ = (|σ| * ε) * grad2 + (|σ| * C) * val2 := by ring
      _ ≤ (1 / 2) * grad2 + (|σ| * C) * val2 :=
        add_le_add_left (mul_le_mul_of_nonneg_right hσε hgrad2) _
  linarith only [hneg, h1, hval2, hgrad2]

private lemma exists_pos_isCoercive_robin_of_trace
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (σ K ε : ℝ) (hε : 0 < ε) (hσε : |σ| * ε ≤ 1 / 2)
    (htr : ∀ u : W1p volume Ω 2,
      ‖euclideanFrontierTraceL hΩ u‖ ≤ K * ‖W1p.value u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      IsCoercive (robinLaplacianFormL hΩ σ + c₀ • robinLaplacianL2FormL Ω) := by
  refine ⟨|σ| * (ε + K ^ 4 / (4 * ε)) + 1, by positivity, 1 / 2, by norm_num, fun u ↦ ?_⟩
  have htr' : ‖euclideanFrontierTraceL hΩ u‖ ≤ K * √‖W1p.value u‖ * √‖u‖ := by
    simpa only [← Real.sqrt_eq_rpow] using htr u
  have hsq : ‖euclideanFrontierTraceL hΩ u‖ ^ 2 ≤ K ^ 2 * ‖W1p.value u‖ * ‖u‖ :=
    (pow_le_pow_left₀ (norm_nonneg _) htr' 2).trans_eq <| by
      rw [mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]
  have hnorm : ‖u‖ = √(‖W1p.value u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2) := by
    rw [← W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u, Real.sqrt_sq (norm_nonneg u)]
  have hval_sq : ‖W1p.value u‖ = √(‖W1p.value u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
  have htr_scal : ‖euclideanFrontierTraceL hΩ u‖ ^ 2 ≤
      K ^ 2 * √(‖W1p.value u‖ ^ 2) * √(‖W1p.value u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2) := by
    rwa [← hval_sq, ← hnorm]
  have hlhs : (1 / 2 : ℝ) * ‖u‖ * ‖u‖ =
      (1 / 2 : ℝ) * (‖W1p.value u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2) := by
    calc (1 / 2 : ℝ) * ‖u‖ * ‖u‖ = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by ring
      _ = (1 / 2 : ℝ) * (‖W1p.value u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2) := by
          rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]
  have hrhs : (robinLaplacianFormL hΩ σ +
      (|σ| * (ε + K ^ 4 / (4 * ε)) + 1) • robinLaplacianL2FormL Ω) u u =
      ‖W1p.gradient u‖ ^ 2 + σ * ‖euclideanFrontierTraceL hΩ u‖ ^ 2 +
        (|σ| * (ε + K ^ 4 / (4 * ε)) + 1) * ‖W1p.value u‖ ^ 2 := by
    simp only [add_apply, smul_apply, smul_eq_mul, robinLaplacianFormL_eq_robinLaplacianBilin,
      robinLaplacianBilin_self, robinLaplacianL2FormL_apply, real_inner_self_eq_norm_sq]
  calc (1 / 2 : ℝ) * ‖u‖ * ‖u‖
      = (1 / 2 : ℝ) * (‖W1p.value u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2) := hlhs
    _ ≤ ‖W1p.gradient u‖ ^ 2 + σ * ‖euclideanFrontierTraceL hΩ u‖ ^ 2 +
          (|σ| * (ε + K ^ 4 / (4 * ε)) + 1) * ‖W1p.value u‖ ^ 2 :=
        coercive_trace_arith hε hσε rfl (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) htr_scal
    _ = (robinLaplacianFormL hΩ σ +
          (|σ| * (ε + K ^ 4 / (4 * ε)) + 1) • robinLaplacianL2FormL Ω) u u := hrhs.symm

/-- **Shifted coercivity of the Robin bilinear form**: for every `σ ∈ ℝ`, there exists `c₀ > 0`
such that `robinLaplacianFormL hΩ σ + c₀ • robinLaplacianL2FormL Ω` is coercive on `W^{1,2}(Ω)`. -/
theorem exists_pos_isCoercive_robinLaplacianFormL_add_smul
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      IsCoercive (robinLaplacianFormL hΩ σ + c₀ • robinLaplacianL2FormL Ω) := by
  obtain ⟨K, _, htr⟩ := exists_norm_euclideanFrontierTraceL_le_mul_rpow hΩ
  refine exists_pos_isCoercive_robin_of_trace hΩ σ K (2 * (|σ| + 1))⁻¹ (by positivity) ?_ htr
  rw [mul_inv_le_iff₀ (by positivity)]
  linarith [abs_nonneg σ]

private lemma bddBelow_robinCourantFischerSet
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ : ℝ) (k : ℕ) :
    BddBelow ((robinLaplacianBilin hΩ σ).courantFischerSet (neumannL2Bilin Ω) ⊤ k) := by
  obtain ⟨c₀, _, hcoerc⟩ := exists_pos_isCoercive_robinLaplacianFormL_add_smul hΩ σ
  refine ⟨-c₀, ?_⟩
  rintro r ⟨W, ⟨_, _, hdim⟩, rfl⟩
  obtain ⟨u₀, hu₀W, hu₀ne⟩ :=
    LinearMap.BilinForm.exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  have hpos := neumannL2Bilin_isPosDefOn_top Ω u₀ trivial hu₀ne
  have hnn : 0 ≤ robinLaplacianBilin hΩ σ u₀ u₀ + c₀ * neumannL2Bilin Ω u₀ u₀ := by
    have h := hcoerc.apply_self_nonneg u₀
    simpa [robinLaplacianFormL_eq_robinLaplacianBilin, neumannL2Bilin_apply] using h
  have hray : -c₀ ≤ (robinLaplacianBilin hΩ σ).rayleighQuotient (neumannL2Bilin Ω) u₀ := by
    rw [LinearMap.BilinForm.le_rayleighQuotient_iff hpos]
    linarith
  have hbddW := LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite
    (a := robinLaplacianBilin hΩ σ) (W := W) ((neumannL2Bilin_isPosDefOn_top Ω).mono le_top)
  exact hray.trans (le_csSup hbddW ⟨u₀, ⟨hu₀W, hu₀ne⟩, rfl⟩)

/-- Subspace upper bound for Courant–Fischer Robin eigenvalues: if `W ≤ W^{1,2}(Ω)` has dimension
`k + 1` and `a_σ(u, u) ≤ C ‖u‖²_{L²}` on `W`, then `λ_k^σ(Ω) ≤ C`. -/
theorem robinLaplacianEigenvalue_le_of_finrank
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ : ℝ)
    {W : Submodule ℝ (W1p volume Ω 2)} [Module.Finite ℝ W] {k : ℕ}
    (hdim : Module.finrank ℝ W = k + 1) {C : ℝ}
    (hW : ∀ u ∈ W, u ≠ 0 → robinLaplacianBilin hΩ σ u u ≤ C * neumannL2Bilin Ω u u) :
    robinLaplacianEigenvalue hΩ σ k ≤ C := by
  rw [robinLaplacianEigenvalue_def, LinearMap.BilinForm.courantFischer_def]
  have hmem : (robinLaplacianBilin hΩ σ).subspaceRayleighSup (neumannL2Bilin Ω) W ∈
      (robinLaplacianBilin hΩ σ).courantFischerSet (neumannL2Bilin Ω) ⊤ k :=
    ⟨W, ⟨le_top, inferInstance, hdim⟩, rfl⟩
  refine (csInf_le (bddBelow_robinCourantFischerSet hΩ σ k) hmem).trans ?_
  obtain ⟨u₀, hu₀W, hu₀ne⟩ :=
    LinearMap.BilinForm.exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  rw [LinearMap.BilinForm.subspaceRayleighSup_def]
  refine csSup_le ⟨_, u₀, ⟨hu₀W, hu₀ne⟩, rfl⟩ ?_
  rintro r ⟨u, ⟨huW, hune⟩, rfl⟩
  rw [LinearMap.BilinForm.rayleighQuotient_le_iff (neumannL2Bilin_isPosDefOn_top Ω u trivial hune)]
  exact hW u huW hune

/-- Subspace upper bound for Courant–Fischer Dirichlet eigenvalues: if `W ≤ W^{1,2}_0(Ω)` has
dimension `k + 1` and `‖∇u‖²_{L²} ≤ C ‖u‖²_{L²}` on `W`, then `λ_k^D(Ω) ≤ C`. -/
theorem dirichletLaplacianEigenvalue_le_of_finrank
    {W : Submodule ℝ (W1p volume Ω 2)} [Module.Finite ℝ W]
    (hW₀ : W ≤ (w1p0Submodule volume Ω 2).toSubmodule) {k : ℕ}
    (hdim : Module.finrank ℝ W = k + 1) {C : ℝ}
    (hW : ∀ u ∈ W, u ≠ 0 → neumannDirichletBilin Ω u u ≤ C * neumannL2Bilin Ω u u) :
    dirichletLaplacianEigenvalue Ω k ≤ C := by
  rw [dirichletLaplacianEigenvalue_def, LinearMap.BilinForm.courantFischer_def]
  have hbdd : BddBelow ((neumannDirichletBilin Ω).courantFischerSet (neumannL2Bilin Ω)
      (w1p0Submodule volume Ω 2).toSubmodule k) := by
    refine ⟨0, ?_⟩
    rintro r ⟨U, _, _, _, rfl⟩
    rw [LinearMap.BilinForm.subspaceRayleighSup_def]
    refine Real.sSup_nonneg ?_
    rintro q ⟨u, _, rfl⟩
    rw [LinearMap.BilinForm.rayleighQuotient_def, neumannDirichletBilin_self, neumannL2Bilin_self]
    positivity
  have hmem : (neumannDirichletBilin Ω).subspaceRayleighSup (neumannL2Bilin Ω) W ∈
      (neumannDirichletBilin Ω).courantFischerSet (neumannL2Bilin Ω)
        (w1p0Submodule volume Ω 2).toSubmodule k :=
    ⟨W, ⟨hW₀, inferInstance, hdim⟩, rfl⟩
  refine (csInf_le hbdd hmem).trans ?_
  obtain ⟨u₀, hu₀W, hu₀ne⟩ :=
    LinearMap.BilinForm.exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  rw [LinearMap.BilinForm.subspaceRayleighSup_def]
  refine csSup_le ⟨_, u₀, ⟨hu₀W, hu₀ne⟩, rfl⟩ ?_
  rintro r ⟨u, ⟨huW, hune⟩, rfl⟩
  rw [LinearMap.BilinForm.rayleighQuotient_le_iff (neumannL2Bilin_isPosDefOn_top Ω u trivial hune)]
  exact hW u huW hune

/-- Bessel–Parseval orthogonal complement lower bound for any `b`-orthonormal eigenbasis of a
nonnegative symmetric bilinear form `A` on a submodule `V ≤ W^{1,2}(Ω)`. -/
private lemma bessel_parseval_ortho_lower
    {A : LinearMap.BilinForm ℝ (W1p volume Ω 2)} (hAsymm : A.IsSymm)
    {V : Submodule ℝ (W1p volume Ω 2)} (hAnn : ∀ w ∈ V, 0 ≤ A w w)
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} (hmono : Monotone kappa)
    {eigvec : ℕ → W1p volume Ω 2} (hmem : ∀ j, eigvec j ∈ V)
    (hval : ∀ j, W1p.value (eigvec j) = basis j)
    (heig : ∀ j, ∀ v ∈ V, A (eigvec j) v = kappa j * neumannL2Bilin Ω (eigvec j) v)
    (k : ℕ) {v : W1p volume Ω 2} (hvV : v ∈ V)
    (hortho : ∀ i < k, ⟪basis i, W1p.value v⟫_ℝ = 0) :
    kappa k * neumannL2Bilin Ω v v ≤ A v v := by
  let c : ℕ → ℝ := fun j ↦ basis.repr (W1p.value v) j
  have hc_eq (j : ℕ) : c j = ⟪basis j, W1p.value v⟫_ℝ := basis.repr_apply_apply (W1p.value v) j
  have hgram (N : ℕ) : ∑ j ∈ Finset.range N, kappa j * (c j) ^ 2 ≤ A v v := by
    let sN : W1p volume Ω 2 := ∑ j ∈ Finset.range N, c j • eigvec j
    have hsN_mem : sN ∈ V := V.sum_mem fun j _ ↦ V.smul_mem (c j) (hmem j)
    have hnn : 0 ≤ A (v - sN) (v - sN) := hAnn (v - sN) (V.sub_mem hvV hsN_mem)
    have hae (i j : ℕ) : A (eigvec i) (eigvec j) = if i = j then kappa i else 0 := by
      rw [heig i (eigvec j) (hmem j), neumannL2Bilin_apply, hval i, hval j,
        orthonormal_inner_eq_ite basis.orthonormal i j]
      split_ifs <;> ring
    have hsNv : A sN v = ∑ j ∈ Finset.range N, kappa j * (c j) ^ 2 := by
      simp only [sN, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [heig j v hvV, neumannL2Bilin_apply, hval j, ← hc_eq j]
      ring
    have hvsN : A v sN = ∑ j ∈ Finset.range N, kappa j * (c j) ^ 2 := by
      rw [hAsymm.eq v sN, hsNv]
    have hsNsN : A sN sN = ∑ j ∈ Finset.range N, kappa j * (c j) ^ 2 := by
      simp only [sN, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        hae]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hinner : (∑ x ∈ Finset.range N, c x * if x = j then kappa x else 0) = c j * kappa j := by
        rw [Finset.sum_eq_single j (fun x _ hxj ↦ by simp [hxj]) (fun h ↦ (h hj).elim)]
        simp
      rw [hinner]
      ring
    have hexp : A (v - sN) (v - sN) = A v v - ∑ j ∈ Finset.range N, kappa j * (c j) ^ 2 := by
      simp only [map_sub, LinearMap.sub_apply, hsNv, hvsN, hsNsN]
      ring
    linarith
  have hpartial (N : ℕ) : kappa k * ∑ j ∈ Finset.range N, (c j) ^ 2 ≤ A v v := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (hgram N)
    by_cases hjk : j < k
    · have hcj : c j = 0 := by rw [hc_eq, hortho j hjk]
      simp [hcj]
    · exact mul_le_mul_of_nonneg_right (hmono (not_lt.mp hjk)) (sq_nonneg _)
  have hparseval : HasSum (fun j : ℕ ↦ (c j) ^ 2) (‖W1p.value v‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (basis.repr (W1p.value v))
    rw [ENNReal.toReal_ofNat, Real.rpow_two, basis.repr.norm_map] at h
    exact h.congr_fun fun j ↦ by simp [c, Real.norm_eq_abs, sq_abs]
  rw [neumannL2Bilin_self]
  exact le_of_tendsto (hparseval.tendsto_sum_nat.const_mul (kappa k))
    (Eventually.of_forall hpartial)

private lemma scalar_sub_mul_le {x y c₀ kappa : ℝ} (h : kappa * y ≤ x + c₀ * y) :
    (kappa - c₀) * y ≤ x := by
  linarith

private lemma robinLaplacian_cf_eq
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ c₀ : ℝ)
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} (hmono_k : Monotone kappa)
    {eigvec : ℕ → W1p volume Ω 2}
    (hval : ∀ k, W1p.value (eigvec k) = basis k)
    (heig_lam : ∀ k v, robinLaplacianBilin hΩ σ (eigvec k) v =
      (kappa k - c₀) * neumannL2Bilin Ω (eigvec k) v)
    (hAnn : ∀ w : W1p volume Ω 2, w ∈ (⊤ : Submodule ℝ (W1p volume Ω 2)) →
      0 ≤ (robinLaplacianBilin hΩ σ + c₀ • neumannL2Bilin Ω) w w)
    (k : ℕ) :
    robinLaplacianEigenvalue hΩ σ k = kappa k - c₀ := by
  let A : LinearMap.BilinForm ℝ (W1p volume Ω 2) :=
    robinLaplacianBilin hΩ σ + c₀ • neumannL2Bilin Ω
  have hAsymm : A.IsSymm := ⟨fun u v ↦ by
    simp only [A, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      (robinLaplacianBilin_symm hΩ σ).eq u v, (neumannL2Bilin_symm Ω).eq u v]⟩
  have heigA (j : ℕ) (v : W1p volume Ω 2) (_ : v ∈ (⊤ : Submodule ℝ (W1p volume Ω 2))) :
      A (eigvec j) v = kappa j * neumannL2Bilin Ω (eigvec j) v := by
    simp only [A, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, heig_lam j v]
    ring
  have hortho (i j : ℕ) : neumannL2Bilin Ω (eigvec i) (eigvec j) = if i = j then 1 else 0 := by
    rw [neumannL2Bilin_apply, hval i, hval j, orthonormal_inner_eq_ite basis.orthonormal i j]
  rw [robinLaplacianEigenvalue_def]
  refine LinearMap.BilinForm.courantFischer_eq_eigenvalue_of_b_orthonormal
    (neumannL2Bilin_isPosDefOn_top Ω) (e := fun i : Fin (k + 1) ↦ eigvec i.1)
    (μ := fun i : Fin (k + 1) ↦ kappa i.1 - c₀)
    (fun _ _ hij ↦ sub_le_sub_right (hmono_k hij) c₀)
    (fun i ↦ ⟨trivial, fun v _ ↦ heig_lam i.1 v⟩)
    (fun i j ↦ by simpa [Fin.ext_iff] using hortho i.1 j.1)
    (fun v _ hv ↦ ?_)
  have hlow := bessel_parseval_ortho_lower hAsymm hAnn hmono_k (fun _ ↦ trivial) hval heigA k
    trivial (fun i hi ↦ by
      have h := hv ⟨i, hi⟩
      rwa [neumannL2Bilin_apply, hval] at h)
  have hfl : (Fin.last k : Fin (k + 1)).1 = k := Fin.val_last k
  rw [hfl]
  exact scalar_sub_mul_le hlow

/-- **Discrete Robin Laplacian spectral resolution and Courant–Fischer identification**: on any
nonempty bounded Lipschitz domain `Ω ⊆ ℝ^d` and for any `σ ∈ ℝ`, there exist a complete orthonormal
Hilbert basis `basis` of `L²(Ω)` and weak Robin eigenfunctions `eigvec : ℕ → W^{1,2}(Ω)` whose
`L²` values are `basis` and whose eigenvalues are `robinLaplacianEigenvalue hΩ σ`, which form a
nondecreasing sequence diverging to `+∞`. -/
theorem exists_robinLaplacian_hilbertBasis
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (σ : ℝ) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
      (eigvec : ℕ → W1p volume Ω 2),
      (∀ k, W1p.value (eigvec k) = basis k) ∧
      (∀ (k : ℕ) (v : W1p volume Ω 2),
        robinLaplacianBilin hΩ σ (eigvec k) v =
          robinLaplacianEigenvalue hΩ σ k * neumannL2Bilin Ω (eigvec k) v) ∧
      Monotone (robinLaplacianEigenvalue hΩ σ) ∧
      Tendsto (robinLaplacianEigenvalue hΩ σ) atTop atTop := by
  have : Nonempty (Fin d) := ⟨⟨0, dim_pos_of_isBoundedLipschitzDomain hΩ⟩⟩
  have hdense : DenseRange (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
    (W1p0.denseRange_valueL_two (mu := volume) (Omega := Ω)).mono <| by
      rintro _ ⟨w, rfl⟩
      exact ⟨(w : W1p volume Ω 2), by rw [W1p.valueL_apply, W1p0.valueL_apply]⟩
  have hinf :
      ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
    intro hfin
    have hinj : Function.Injective (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
      fun u v h ↦ W1p.ext_value (by simpa only [W1p.valueL_apply] using h)
    exact W1p.not_finiteDimensional (mu := volume) (Omega := Ω) (p := 2) hne
      (Module.Finite.of_injective
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap hinj)
  obtain ⟨c₀, _, hcoerc⟩ := exists_pos_isCoercive_robinLaplacianFormL_add_smul hΩ σ
  have hsymmL : ∀ u v : W1p volume Ω 2,
      (robinLaplacianFormL hΩ σ + c₀ • robinLaplacianL2FormL Ω) u v =
        (robinLaplacianFormL hΩ σ + c₀ • robinLaplacianL2FormL Ω) v u := fun u v ↦ by
    simp only [add_apply, smul_apply, smul_eq_mul,
      robinLaplacianFormL_eq_robinLaplacianBilin, robinLaplacianL2FormL_apply]
    rw [(robinLaplacianBilin_symm hΩ σ).eq u v, real_inner_comm (W1p.value u)]
  obtain ⟨basis, kappa, eigvec, _, hmono_k, htend_k, hvalL, heig_k, -⟩ :=
    hcoerc.exists_hilbertBasis_nat_forall_apply_eq_smul_inner
      (isCompactOperator_valueL_of_isBoundedLipschitzDomain hΩ) hdense hsymmL hinf
  have hval (k : ℕ) : W1p.value (eigvec k) = basis k := by
    simpa only [W1p.valueL_apply] using hvalL k
  have heig_lam (k : ℕ) (v : W1p volume Ω 2) :
      robinLaplacianBilin hΩ σ (eigvec k) v =
        (kappa k - c₀) * neumannL2Bilin Ω (eigvec k) v := by
    have h := heig_k k v
    simp only [add_apply, smul_apply, smul_eq_mul,
      robinLaplacianFormL_eq_robinLaplacianBilin, robinLaplacianL2FormL_apply,
      W1p.valueL_apply, ← neumannL2Bilin_apply] at h
    linarith
  have hAnn (w : W1p volume Ω 2) (_ : w ∈ (⊤ : Submodule ℝ (W1p volume Ω 2))) :
      0 ≤ (robinLaplacianBilin hΩ σ + c₀ • neumannL2Bilin Ω) w w := by
    have h := hcoerc.apply_self_nonneg w
    simpa [robinLaplacianFormL_eq_robinLaplacianBilin, neumannL2Bilin_apply] using h
  have hcf_eq (k : ℕ) : robinLaplacianEigenvalue hΩ σ k = kappa k - c₀ :=
    robinLaplacian_cf_eq hΩ σ c₀ hmono_k hval heig_lam hAnn k
  have hmono : Monotone (robinLaplacianEigenvalue hΩ σ) := fun i j hij ↦ by
    rw [hcf_eq i, hcf_eq j]
    exact sub_le_sub_right (hmono_k hij) c₀
  have htend : Tendsto (robinLaplacianEigenvalue hΩ σ) atTop atTop :=
    (htend_k.atTop_add tendsto_const_nhds).congr fun k ↦ (hcf_eq k).symm
  exact ⟨basis, eigvec, hval, fun k v ↦ by rw [hcf_eq k]; exact heig_lam k v, hmono, htend⟩

private lemma dirichletLaplacianEigenvalue_eq_of_hilbertBasis
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {tau : ℕ → ℝ} {eigvec : ℕ → W1p0 volume Ω 2}
    (hmono_t : Monotone tau) (hval : ∀ k, W1p.value (eigvec k : W1p volume Ω 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      neumannDirichletBilin Ω (eigvec k).1 v.1 = tau k * neumannL2Bilin Ω (eigvec k).1 v.1)
    (k : ℕ) : dirichletLaplacianEigenvalue Ω k = tau k := by
  have hortho (i j : ℕ) : neumannL2Bilin Ω (eigvec i).1 (eigvec j).1 = if i = j then 1 else 0 := by
    rw [neumannL2Bilin_apply, hval i, hval j, orthonormal_inner_eq_ite basis.orthonormal i j]
  rw [dirichletLaplacianEigenvalue_def]
  refine LinearMap.BilinForm.courantFischer_eq_eigenvalue_of_b_orthonormal
    ((neumannL2Bilin_isPosDefOn_top Ω).mono le_top)
    (e := fun i : Fin (k + 1) ↦ (eigvec i.1).1) (μ := fun i : Fin (k + 1) ↦ tau i.1)
    (fun _ _ hij ↦ hmono_t hij) (fun i ↦ ⟨(eigvec i.1).2, fun v hv ↦ heig i.1 ⟨v, hv⟩⟩)
    (fun i j ↦ by simpa [Fin.ext_iff] using hortho i.1 j.1) (fun v hvV hv ↦ ?_)
  exact bessel_parseval_ortho_lower (neumannDirichletBilin_symm Ω)
    (fun w _ ↦ by rw [neumannDirichletBilin_self]; exact sq_nonneg _) hmono_t
    (fun j ↦ (eigvec j).2) hval (fun j z hz ↦ heig j ⟨z, hz⟩) k hvV
    (fun i hi ↦ by have h := hv ⟨i, hi⟩; rwa [neumannL2Bilin_apply, hval] at h)

attribute [local instance] W1p0.instInnerProductSpace in
private noncomputable def dirichletGradFormL {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    W1p0 volume Ω 2 →L[ℝ] W1p0 volume Ω 2 →L[ℝ] ℝ :=
  ((innerSL ℝ (E := Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))).bilinearComp
    (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
    (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))).bilinearComp
    (w1p0Submodule volume Ω 2).subtypeL (w1p0Submodule volume Ω 2).subtypeL

attribute [local instance] W1p0.instInnerProductSpace in
private lemma isCoercive_dirichletGrad {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    IsCoercive (dirichletGradFormL Ω) := by
  obtain ⟨R₀, hsub₀⟩ := hb.subset_ball 0
  let R : ℝ := max R₀ 1
  have hsub : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball 0 R :=
    hsub₀.trans (ball_subset_ball (le_max_left R₀ 1))
  refine ⟨((2 * R) ^ 2 + 1)⁻¹, by positivity, fun u ↦ ?_⟩
  have hp := W1p.norm_value_le_mul_norm_gradient_of_subset_ball (p := 2) hsub u.2
  have hp_sq : ‖W1p.value u.1‖ ^ 2 ≤ (2 * R) ^ 2 * ‖W1p.gradient u.1‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans_eq (mul_pow _ _ 2)
  have hnorm : ‖u‖ ^ 2 = ‖W1p.value u.1‖ ^ 2 + ‖W1p.gradient u.1‖ ^ 2 := by
    change ‖u.1‖ ^ 2 = _
    exact W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.1
  have hB : dirichletGradFormL Ω u u = ‖W1p.gradient u.1‖ ^ 2 := by
    simp [dirichletGradFormL]
  have hinv : ((2 * R) ^ 2 + 1)⁻¹ * ((2 * R) ^ 2 + 1) = 1 := inv_mul_cancel₀ (by positivity)
  calc ((2 * R) ^ 2 + 1)⁻¹ * ‖u‖ * ‖u‖
      = ((2 * R) ^ 2 + 1)⁻¹ * ‖u‖ ^ 2 := by ring
    _ = ((2 * R) ^ 2 + 1)⁻¹ * (‖W1p.value u.1‖ ^ 2 + ‖W1p.gradient u.1‖ ^ 2) :=
        congrArg (((2 * R) ^ 2 + 1)⁻¹ * ·) hnorm
    _ ≤ ((2 * R) ^ 2 + 1)⁻¹ * ((2 * R) ^ 2 * ‖W1p.gradient u.1‖ ^ 2 + ‖W1p.gradient u.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hp_sq _) (by positivity)
    _ = (((2 * R) ^ 2 + 1)⁻¹ * ((2 * R) ^ 2 + 1)) * ‖W1p.gradient u.1‖ ^ 2 := by ring
    _ = 1 * ‖W1p.gradient u.1‖ ^ 2 := congrArg (· * ‖W1p.gradient u.1‖ ^ 2) hinv
    _ = ‖W1p.gradient u.1‖ ^ 2 := one_mul _
    _ = dirichletGradFormL Ω u u := hB.symm

attribute [local instance] W1p0.instInnerProductSpace in
/-- **Discrete Dirichlet Laplacian spectral resolution and Courant–Fischer identification**: on any
nonempty bounded open set `Ω ⊆ ℝ^d` (`0 < d`), there exist a complete orthonormal Hilbert basis
`basis` of `L²(Ω)` and weak Dirichlet eigenfunctions `eigvec : ℕ → W^{1,2}_0(Ω)` whose `L²` values
are `basis` and whose eigenvalues coincide with `dirichletLaplacianEigenvalue Ω`, forming a strictly
positive nondecreasing sequence diverging to `+∞`. -/
theorem exists_dirichletLaplacian_hilbertBasis (hd : 0 < d)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
      (eigvec : ℕ → W1p0 volume Ω 2),
      0 < dirichletLaplacianEigenvalue Ω 0 ∧
      Monotone (dirichletLaplacianEigenvalue Ω) ∧
      Tendsto (dirichletLaplacianEigenvalue Ω) atTop atTop ∧
      (∀ k, W1p.value (eigvec k : W1p volume Ω 2) = basis k) ∧
      ∀ (k : ℕ) (v : W1p0 volume Ω 2),
        neumannDirichletBilin Ω (eigvec k : W1p volume Ω 2) (v : W1p volume Ω 2) =
          dirichletLaplacianEigenvalue Ω k *
            neumannL2Bilin Ω (eigvec k : W1p volume Ω 2) (v : W1p volume Ω 2) := by
  rcases Nat.exists_eq_succ_of_ne_zero hd.ne' with ⟨n, rfl⟩
  have hsymm : ∀ u v : W1p0 volume Ω 2, dirichletGradFormL Ω u v = dirichletGradFormL Ω v u :=
    fun u v ↦ by
      simp only [dirichletGradFormL, ContinuousLinearMap.bilinearComp_apply,
        Submodule.coe_subtypeL, Submodule.coe_subtype, W1p.gradientL_apply, innerSL_apply_apply]
      exact real_inner_comm _ _
  have hinf : ¬ FiniteDimensional ℝ
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :=
    L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) volume Ω.isOpen hne
  obtain ⟨basis, tau, eigvec, hpos_t, hmono_t, htend_t, hvalL, heig_t, -⟩ :=
    (isCoercive_dirichletGrad hb).exists_hilbertBasis_nat_forall_apply_eq_smul_inner
      (W1p0.isCompactOperator_valueL ENNReal.ofNat_ne_top hb) W1p0.denseRange_valueL_two hsymm hinf
  have hval (k : ℕ) : W1p.value (eigvec k : W1p volume Ω 2) = basis k := by
    simpa only [W1p0.valueL_apply] using hvalL k
  have heig (k : ℕ) (v : W1p0 volume Ω 2) :
      neumannDirichletBilin Ω (eigvec k).1 v.1 = tau k * neumannL2Bilin Ω (eigvec k).1 v.1 := by
    have h := heig_t k v
    simp only [dirichletGradFormL, ContinuousLinearMap.bilinearComp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, W1p.gradientL_apply, innerSL_apply_apply,
      W1p0.valueL_apply] at h
    exact h
  have hcf_eq := dirichletLaplacianEigenvalue_eq_of_hilbertBasis hmono_t hval heig
  exact ⟨basis, eigvec, by rw [hcf_eq 0]; exact hpos_t 0,
    fun i j hij ↦ by rw [hcf_eq i, hcf_eq j]; exact hmono_t hij,
    htend_t.congr fun k ↦ (hcf_eq k).symm, hval,
    fun k v ↦ (heig k v).trans (congrArg (· * neumannL2Bilin Ω (eigvec k).1 v.1) (hcf_eq k).symm)⟩

attribute [local instance] W1p0.instInnerProductSpace in
private lemma dirichlet_span_rayleigh_le {k : ℕ} {eigvec : ℕ → W1p0 volume Ω 2}
    (hmono : Monotone (dirichletLaplacianEigenvalue Ω))
    (heig : ∀ (j : ℕ) (v : W1p0 volume Ω 2),
      neumannDirichletBilin Ω (eigvec j).1 v.1 =
        dirichletLaplacianEigenvalue Ω j * neumannL2Bilin Ω (eigvec j).1 v.1)
    (horthoΦ : ∀ i j : Fin (k + 1),
      dirichletL2Inner (eigvec i.1) (eigvec j.1) = if i = j then 1 else 0)
    (c : Fin (k + 1) → ℝ) (hune : (∑ i : Fin (k + 1), c i • eigvec i.1) ≠ 0) :
    dirichletRayleighQuotient (∑ i : Fin (k + 1), c i • eigvec i.1) ≤
      dirichletLaplacianEigenvalue Ω k := by
  have hortho0 (i j : Fin (k + 1)) :
      neumannL2Bilin Ω (eigvec i.1).1 (eigvec j.1).1 = if i = j then 1 else 0 := by
    simpa [neumannL2Bilin_apply, dirichletL2Inner_def] using horthoΦ i j
  have hlin : (∑ i : Fin (k + 1), c i • eigvec i.1 : W1p0 volume Ω 2).1 =
      ∑ i : Fin (k + 1), c i • (eigvec i.1).1 := by simp
  have hE : dirichletEnergy (∑ i : Fin (k + 1), c i • eigvec i.1) =
      ∑ i : Fin (k + 1), (c i) ^ 2 * dirichletLaplacianEigenvalue Ω i.1 := by
    rw [dirichletEnergy_def, ← neumannDirichletBilin_self, hlin]
    exact LinearMap.BilinForm.apply_sum_smul_of_b_orthonormal_eigenvecs
      (fun i ↦ ⟨(eigvec i.1).2, fun v hv ↦ heig i.1 ⟨v, hv⟩⟩) hortho0 c
  have hN : dirichletL2NormSq (∑ i : Fin (k + 1), c i • eigvec i.1) =
      ∑ i : Fin (k + 1), (c i) ^ 2 := by
    rw [dirichletL2NormSq_def, ← neumannL2Bilin_self, hlin]
    exact LinearMap.BilinForm.b_apply_sum_smul_of_b_orthonormal hortho0 c
  rw [dirichletRayleighQuotient_def, div_le_iff₀ (dirichletL2NormSq_pos_iff.mpr hune), hE, hN,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    (mul_le_mul_of_nonneg_left (hmono (Nat.le_of_lt_succ i.2)) (sq_nonneg _)).trans_eq
      (mul_comm _ _)

/-- **Equivalence of `0`-indexed min-max and `1`-indexed max-min Dirichlet eigenvalues**: on any
nonempty bounded open set `Ω ⊆ ℝ^d` (`0 < d`), for every `k : ℕ`,
`dirichletLaplacianEigenvalue Ω k = dirichletVariationalEigenvalue Ω (k + 1)`. -/
theorem dirichletLaplacianEigenvalue_eq_dirichletVariationalEigenvalue (hd : 0 < d)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (k : ℕ) :
    dirichletLaplacianEigenvalue Ω k = dirichletVariationalEigenvalue Ω (k + 1) := by
  obtain ⟨basis, eigvec, _, hmono, _, hval, heig⟩ :=
    exists_dirichletLaplacian_hilbertBasis hd hb hne
  let Φ : Fin (k + 1) → W1p0 volume Ω 2 := fun i ↦ eigvec i.1
  have horthoΦ (i j : Fin (k + 1)) :
      dirichletL2Inner (Φ i) (Φ j) = if i = j then 1 else 0 := by
    rw [dirichletL2Inner_def, hval i.1, hval j.1, orthonormal_inner_eq_ite basis.orthonormal]
    simp [Fin.ext_iff]
  have hli : LinearIndependent ℝ Φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : dirichletL2Inner (∑ j, c j • Φ j) (Φ i) = 0 := by
      rw [hc, dirichletL2Inner_def, Submodule.coe_zero, ← W1p.valueL_apply, map_zero,
        inner_zero_left]
    have hexp : dirichletL2Inner (∑ j, c j • Φ j) (Φ i) = c i := by
      have hlin : (∑ j, c j • Φ j : W1p0 volume Ω 2).1 = ∑ j, c j • (Φ j).1 := by simp
      rw [dirichletL2Inner_def, hlin, ← W1p.valueL_apply, map_sum]
      simp only [map_smul, W1p.valueL_apply, sum_inner, real_inner_smul_left,
        ← dirichletL2Inner_def, horthoΦ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    linarith
  let L : Submodule ℝ (W1p0 volume Ω 2) := Submodule.span ℝ (Set.range Φ)
  have hfinL : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ (Set.finite_range Φ)
  have hrankL : Module.finrank ℝ L = k + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hrayL : ∀ u ∈ L, u ≠ 0 →
      dirichletRayleighQuotient u ≤ dirichletLaplacianEigenvalue Ω k := by
    intro u huL hune
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huL
    exact dirichlet_span_rayleigh_le hmono heig horthoΦ c hune
  have hvar_le : dirichletVariationalEigenvalue Ω (k + 1) ≤ dirichletLaplacianEigenvalue Ω k :=
    dirichletVariationalEigenvalue_le_of_finrank (by omega : 1 ≤ k + 1) hrankL hrayL
  refine le_antisymm ?_ hvar_le
  let F₀ : W1p0 volume Ω 2 →ₗ[ℝ] (Fin ((k + 1) - 1) → ℝ) :=
    LinearMap.pi fun i ↦
      ((innerSL ℝ (basis i.1)).comp (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))).toLinearMap
  have hwk_ker : eigvec k ∈ LinearMap.ker F₀ := by
    rw [LinearMap.mem_ker]
    ext i
    simp only [F₀, LinearMap.pi_apply, Pi.zero_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p0.valueL_apply, hval k]
    exact basis.orthonormal.2 (by have := i.2; omega)
  have hwk_ne : eigvec k ≠ 0 := fun h0 ↦ by
    have h1 : ‖W1p.value (eigvec k : W1p volume Ω 2)‖ = 1 := by
      rw [hval k, basis.orthonormal.1 k]
    rw [h0, Submodule.coe_zero, ← W1p.valueL_apply, map_zero, norm_zero] at h1
    exact zero_ne_one h1
  have hker_nt : (LinearMap.ker F₀ : Set (W1p0 volume Ω 2)).Nontrivial :=
    ⟨eigvec k, hwk_ker, 0, (LinearMap.ker F₀).zero_mem, hwk_ne⟩
  have hlow_inf : dirichletLaplacianEigenvalue Ω k ≤ subspaceRayleighInf (LinearMap.ker F₀) := by
    refine le_subspaceRayleighInf hker_nt fun v hvF hvnz ↦ ?_
    rw [dirichletRayleighQuotient_def, le_div_iff₀ (dirichletL2NormSq_pos_iff.mpr hvnz),
      dirichletEnergy_def, dirichletL2NormSq_def, ← neumannDirichletBilin_self,
      ← neumannL2Bilin_self]
    refine bessel_parseval_ortho_lower (neumannDirichletBilin_symm Ω)
      (fun w _ ↦ by rw [neumannDirichletBilin_self]; positivity) hmono
      (fun j ↦ (eigvec j).2) hval (fun j z hz ↦ heig j ⟨z, hz⟩) k v.2 (fun i hi ↦ ?_)
    have hFi := congr_fun (LinearMap.mem_ker.mp hvF) ⟨i, by omega⟩
    simpa [F₀] using hFi
  have hbdd_sup : BddAbove {m : ℝ | ∃ (F : W1p0 volume Ω 2 →ₗ[ℝ] (Fin ((k + 1) - 1) → ℝ)),
      (LinearMap.ker F : Set (W1p0 volume Ω 2)).Nontrivial ∧
      subspaceRayleighInf (LinearMap.ker F) = m} := by
    refine ⟨dirichletLaplacianEigenvalue Ω k, ?_⟩
    rintro m ⟨F, _, rfl⟩
    let G : L →ₗ[ℝ] (Fin ((k + 1) - 1) → ℝ) := F.comp L.subtype
    have hrk := LinearMap.finrank_range_add_finrank_ker G
    have hrg : Module.finrank ℝ (LinearMap.range G) ≤ k :=
      (Submodule.finrank_le _).trans_eq (by simp)
    have hkerG : Nontrivial (LinearMap.ker G) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨⟨⟨u, huL⟩, huG⟩, hune⟩ := exists_ne (0 : LinearMap.ker G)
    have hu_ne : u ≠ 0 := fun h ↦ hune (Subtype.ext (Subtype.ext h))
    have hu_ker : u ∈ LinearMap.ker F := by simpa [G, LinearMap.mem_ker] using huG
    exact (subspaceRayleighInf_le hu_ker hu_ne).trans (hrayL u huL hu_ne)
  rw [dirichletVariationalEigenvalue_def]
  exact hlow_inf.trans (le_csSup hbdd_sup ⟨F₀, hker_nt, rfl⟩)

end DiscreteSpectra

/-! ### Section 3: Parameter Comparison, Strict Ground-State Gap, and Endpoint Limits -/

section ParameterLimits

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma span_orthonormal_eigen_bound {X : Type*} [AddCommGroup X] [Module ℝ X]
    (A B : LinearMap.BilinForm ℝ X) {V : Submodule ℝ X} {k : ℕ}
    {e : Fin (k + 1) → X} {μ : Fin (k + 1) → ℝ}
    (he : ∀ i, e i ∈ A.genEigenspace B V (μ i))
    (hortho : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    {M : ℝ} (hμM : ∀ i : Fin (k + 1), μ i ≤ M) (c : Fin (k + 1) → ℝ) :
    A (∑ i, c i • e i) (∑ i, c i • e i) ≤ M * B (∑ i, c i • e i) (∑ i, c i • e i) := by
  rw [LinearMap.BilinForm.apply_sum_smul_of_b_orthonormal_eigenvecs he hortho c,
    LinearMap.BilinForm.b_apply_sum_smul_of_b_orthonormal hortho c, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have := hμM i
  nlinarith [sq_nonneg (c i)]

/-- **Monotonicity of Robin Laplacian eigenvalues in the boundary parameter `σ`**:
`σ₁ ≤ σ₂ → robinLaplacianEigenvalue hΩ σ₁ k ≤ robinLaplacianEigenvalue hΩ σ₂ k`. -/
theorem monotone_robinLaplacianEigenvalue
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    Monotone (fun σ ↦ robinLaplacianEigenvalue hΩ σ k) := by
  intro σ₁ σ₂ hσ
  dsimp only
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty
  · obtain ⟨basis, eigvec, hval, heig, hmono, _⟩ := exists_robinLaplacian_hilbertBasis hΩ hne σ₂
    let e : Fin (k + 1) → W1p volume Ω 2 := fun i ↦ eigvec i.1
    have hortho (i j : Fin (k + 1)) :
        neumannL2Bilin Ω (e i) (e j) = if i = j then 1 else 0 := by
      rw [neumannL2Bilin_apply, hval i.1, hval j.1, orthonormal_inner_eq_ite basis.orthonormal]
      simp [Fin.ext_iff]
    let W : Submodule ℝ (W1p volume Ω 2) := Submodule.span ℝ (Set.range e)
    have hfinW : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range e)
    have hdimW : Module.finrank ℝ W = k + 1 := by
      rw [finrank_span_eq_card (LinearMap.BilinForm.linearIndependent_of_b_orthonormal _ hortho),
        Fintype.card_fin]
    refine robinLaplacianEigenvalue_le_of_finrank hΩ σ₁ hdimW fun u huW _ ↦ ?_
    have hle12 : robinLaplacianBilin hΩ σ₁ u u ≤ robinLaplacianBilin hΩ σ₂ u u := by
      rw [robinLaplacianBilin_self, robinLaplacianBilin_self]
      linarith [mul_le_mul_of_nonneg_right hσ (sq_nonneg ‖euclideanFrontierTraceL hΩ u‖)]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huW
    have he2 (i : Fin (k + 1)) :
        e i ∈ (robinLaplacianBilin hΩ σ₂).genEigenspace (neumannL2Bilin Ω) ⊤
          (robinLaplacianEigenvalue hΩ σ₂ i.1) :=
      ⟨trivial, fun v _ ↦ heig i.1 v⟩
    exact hle12.trans (span_orthonormal_eigen_bound (robinLaplacianBilin hΩ σ₂) (neumannL2Bilin Ω)
      he2 hortho (fun i ↦ hmono (Nat.le_of_lt_succ i.2)) c)
  · have := subsingleton_w1p_of_empty (Set.not_nonempty_iff_eq_empty.mp hne)
    rw [robinLaplacianEigenvalue_def, robinLaplacianEigenvalue_def,
      courantFischer_eq_zero_of_subsingleton, courantFischer_eq_zero_of_subsingleton]

/-- **Universal Dirichlet upper bound**: for every `σ ∈ ℝ` and `k ∈ ℕ`,
`robinLaplacianEigenvalue hΩ σ k ≤ dirichletLaplacianEigenvalue Ω k`. -/
theorem robinLaplacianEigenvalue_le_dirichletLaplacianEigenvalue
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ : ℝ) (k : ℕ) :
    robinLaplacianEigenvalue hΩ σ k ≤ dirichletLaplacianEigenvalue Ω k := by
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty
  · obtain ⟨basis, eigvec, _, hmono, _, hval, heig⟩ :=
      exists_dirichletLaplacian_hilbertBasis (dim_pos_of_isBoundedLipschitzDomain hΩ)
        (isBounded_of_isBoundedLipschitzDomain hΩ) hne
    let e : Fin (k + 1) → W1p volume Ω 2 := fun i ↦ (eigvec i.1 : W1p volume Ω 2)
    have hortho (i j : Fin (k + 1)) :
        neumannL2Bilin Ω (e i) (e j) = if i = j then 1 else 0 := by
      rw [neumannL2Bilin_apply, hval i.1, hval j.1, orthonormal_inner_eq_ite basis.orthonormal]
      simp [Fin.ext_iff]
    let W : Submodule ℝ (W1p volume Ω 2) := Submodule.span ℝ (Set.range e)
    have hfinW : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range e)
    have hdimW : Module.finrank ℝ W = k + 1 := by
      rw [finrank_span_eq_card (LinearMap.BilinForm.linearIndependent_of_b_orthonormal _ hortho),
        Fintype.card_fin]
    have hW₀ : W ≤ (w1p0Submodule volume Ω 2).toSubmodule :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (eigvec i.1).2)
    refine robinLaplacianEigenvalue_le_of_finrank hΩ σ hdimW fun u huW _ ↦ ?_
    have htr0 : euclideanFrontierTraceL hΩ u = 0 :=
      (mem_w1p0Submodule_iff_euclideanFrontierTraceL_eq_zero hΩ u).mp (hW₀ huW)
    have heq_form : robinLaplacianBilin hΩ σ u u = neumannDirichletBilin Ω u u := by
      rw [robinLaplacianBilin_self, htr0, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
        neumannDirichletBilin_self]
    rw [heq_form]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huW
    have heD (i : Fin (k + 1)) :
        e i ∈ (neumannDirichletBilin Ω).genEigenspace (neumannL2Bilin Ω)
          (w1p0Submodule volume Ω 2).toSubmodule (dirichletLaplacianEigenvalue Ω i.1) :=
      ⟨(eigvec i.1).2, fun v hv ↦ heig i.1 ⟨v, hv⟩⟩
    exact span_orthonormal_eigen_bound (neumannDirichletBilin Ω) (neumannL2Bilin Ω)
      heD hortho (fun i ↦ hmono (Nat.le_of_lt_succ i.2)) c
  · have := subsingleton_w1p_of_empty (Set.not_nonempty_iff_eq_empty.mp hne)
    rw [robinLaplacianEigenvalue_def, dirichletLaplacianEigenvalue_def,
      courantFischer_eq_zero_of_subsingleton, courantFischer_eq_zero_of_subsingleton]

/-- Rayleigh lower bound for the ground-state Courant–Fischer Robin eigenvalue `λ_0^σ(Ω)`. -/
theorem robinLaplacianEigenvalue_zero_mul_le
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ : ℝ)
    (u : W1p volume Ω 2) :
    robinLaplacianEigenvalue hΩ σ 0 * neumannL2Bilin Ω u u ≤ robinLaplacianBilin hΩ σ u u := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hle := LinearMap.BilinForm.courantFischer_zero_le_rayleighQuotient
      (V := (⊤ : Submodule ℝ (W1p volume Ω 2))) trivial hu (bddBelow_robinCourantFischerSet hΩ σ 0)
    rwa [← robinLaplacianEigenvalue_def,
      LinearMap.BilinForm.le_rayleighQuotient_iff (neumannL2Bilin_isPosDefOn_top Ω u trivial hu)]
      at hle

private lemma quad_nonneg_linear_eq_zero {A B : ℝ} (hquad : ∀ t : ℝ, 0 ≤ 2 * t * A + t ^ 2 * B) :
    A = 0 := by
  by_contra hAne
  have hden : 0 < |B| + 1 := by positivity
  have htest := hquad (-A / (|B| + 1))
  have hmul := mul_le_mul_of_nonneg_left htest (sq_nonneg (|B| + 1))
  have hsimp : (|B| + 1) ^ 2 * (2 * (-A / (|B| + 1)) * A + (-A / (|B| + 1)) ^ 2 * B) =
      -(A ^ 2 * (2 * |B| + 2 - B)) := by
    field_simp [hden.ne']; ring
  rw [mul_zero, hsimp] at hmul
  have hB_lt : B ≤ |B| := le_abs_self B
  have hpos_rhs : 0 < A ^ 2 * (2 * |B| + 2 - B) :=
    mul_pos (sq_pos_of_ne_zero hAne) (by linarith [abs_nonneg B])
  linarith

private lemma bilin_add_smul_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : LinearMap.BilinForm ℝ E) (hB : B.IsSymm) (u v : E) (t : ℝ) :
    B (u + t • v) (u + t • v) = B u u + 2 * t * B u v + t ^ 2 * B v v := by
  have hsym : B v u = B u v := hB.eq v u
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hsym]
  ring

private lemma ground_state_ortho_constOne
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (σ : ℝ) (z₀ : W1p volume Ω 2)
    (htr₀ : euclideanFrontierTraceL hΩ z₀ = 0)
    (hz₀_robin : robinLaplacianBilin hΩ σ z₀ z₀ =
      robinLaplacianEigenvalue hΩ σ 0 * neumannL2Bilin Ω z₀ z₀) :
    robinLaplacianEigenvalue hΩ σ 0 *
      neumannL2Bilin Ω z₀ (constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)) = 0 := by
  let c₁ : W1p volume Ω 2 := constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)
  have hA0 : robinLaplacianBilin hΩ σ z₀ c₁ -
      robinLaplacianEigenvalue hΩ σ 0 * neumannL2Bilin Ω z₀ c₁ = 0 := by
    refine quad_nonneg_linear_eq_zero
      (B := robinLaplacianBilin hΩ σ c₁ c₁ -
        robinLaplacianEigenvalue hΩ σ 0 * neumannL2Bilin Ω c₁ c₁) fun t ↦ ?_
    have hineq := robinLaplacianEigenvalue_zero_mul_le hΩ σ (z₀ + t • c₁)
    rw [bilin_add_smul_self (robinLaplacianBilin hΩ σ) (robinLaplacianBilin_symm hΩ σ) z₀ c₁ t,
      bilin_add_smul_self (neumannL2Bilin Ω) (neumannL2Bilin_symm Ω) z₀ c₁ t, hz₀_robin] at hineq
    linarith
  have hRc₁ : robinLaplacianBilin hΩ σ z₀ c₁ = 0 := by
    rw [robinLaplacianBilin_apply, gradient_constOneW1p, htr₀, inner_zero_right, inner_zero_left,
      mul_zero, add_zero]
  linarith

private lemma abs_w1p0_robin_rayleigh
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (σ lam : ℝ) (w₀ : W1p0 volume Ω 2)
    (hw₀_l2 : neumannL2Bilin Ω w₀.1 w₀.1 = 1)
    (heig : neumannDirichletBilin Ω w₀.1 w₀.1 = lam * neumannL2Bilin Ω w₀.1 w₀.1) :
    ∃ z₀ : W1p volume Ω 2,
      euclideanFrontierTraceL hΩ z₀ = 0 ∧ neumannL2Bilin Ω z₀ z₀ = 1 ∧
      (0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] W1p.value z₀) ∧
      robinLaplacianBilin hΩ σ z₀ z₀ = lam * neumannL2Bilin Ω z₀ z₀ := by
  obtain ⟨u, hu_eq⟩ : ∃ u : W1p volume Ω 2, u = W1p.abs ENNReal.ofNat_ne_top w₀.1 := ⟨_, rfl⟩
  have htr0 : euclideanFrontierTraceL hΩ u = 0 := by
    rw [hu_eq]
    exact (mem_w1p0Submodule_iff_euclideanFrontierTraceL_eq_zero hΩ _).mp
      (W1p.abs_mem_w1p0Submodule ENNReal.ofNat_ne_top w₀.2)
  have hl2 : neumannL2Bilin Ω u u = 1 := by
    have hsq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (W1p.value u x) ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (W1p.value w₀.1 x) ^ 2 := by
      rw [hu_eq]
      exact integral_congr_ae <| (W1p.value_abs_ae ENNReal.ofNat_ne_top w₀.1).mono fun _ hx ↦ by
        dsimp only at hx ⊢; rw [hx, sq_abs]
    rw [neumannL2Bilin_self, ← W1p.integral_value_sq_eq_norm_value_sq, hsq,
      W1p.integral_value_sq_eq_norm_value_sq, ← neumannL2Bilin_self, hw₀_l2]
  have hgrad : ‖W1p.gradient u‖ ^ 2 = ‖W1p.gradient w₀.1‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, hu_eq]
    exact integral_congr_ae <| (W1p.norm_gradient_abs_ae ENNReal.ofNat_ne_top w₀.1).mono
      fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]
  refine ⟨u, htr0, hl2, ?_, ?_⟩
  · rw [hu_eq]
    exact (W1p.value_abs_ae ENNReal.ofNat_ne_top w₀.1).mono fun _ hx ↦ by
      dsimp only [Pi.zero_apply] at hx ⊢; rw [hx]; exact abs_nonneg _
  · rw [robinLaplacianBilin_self, htr0, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
      hgrad, ← neumannDirichletBilin_self, heig, hw₀_l2, hl2]

/-- **Strict ground-state gap**: on any nonempty bounded Lipschitz domain `Ω ⊆ ℝ^d` and for every
`σ ∈ ℝ`, `robinLaplacianEigenvalue hΩ σ 0 < dirichletLaplacianEigenvalue Ω 0`. -/
theorem robinLaplacianEigenvalue_zero_lt_dirichletLaplacianEigenvalue_zero
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (σ : ℝ) :
    robinLaplacianEigenvalue hΩ σ 0 < dirichletLaplacianEigenvalue Ω 0 := by
  refine lt_of_le_of_ne (robinLaplacianEigenvalue_le_dirichletLaplacianEigenvalue hΩ σ 0)
    fun heq ↦ ?_
  obtain ⟨basis, eigvec, hposD, _, _, hval, heig⟩ :=
    exists_dirichletLaplacian_hilbertBasis (dim_pos_of_isBoundedLipschitzDomain hΩ)
      (isBounded_of_isBoundedLipschitzDomain hΩ) hne
  have hw₀_l2 : neumannL2Bilin Ω (eigvec 0).1 (eigvec 0).1 = 1 := by
    rw [neumannL2Bilin_self, hval 0, basis.orthonormal.1 0, one_pow]
  obtain ⟨z₀, htr₀, hz₀_l2, hnn_z₀, hz₀_robin⟩ :=
    abs_w1p0_robin_rayleigh hΩ σ _ (eigvec 0) hw₀_l2 (heig 0 (eigvec 0))
  have hz₀_robin' := hz₀_robin.trans (congrArg (· * neumannL2Bilin Ω z₀ z₀) heq.symm)
  have heul := (congrArg
    (· * neumannL2Bilin Ω z₀ (constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)))
    heq.symm).trans (ground_state_ortho_constOne hΩ σ z₀ htr₀ hz₀_robin')
  have hint0 :
      neumannL2Bilin Ω z₀ (constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)) = 0 :=
    (mul_eq_zero.mp heul).resolve_left hposD.ne'
  have := isFiniteMeasure_restrict_of_isBounded (isBounded_of_isBoundedLipschitzDomain hΩ)
  have hint_eq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value z₀ x = 0 := by
    rw [← hint0, neumannL2Bilin_apply, W1p.inner_value_eq_setIntegral]
    exact integral_congr_ae <|
      (value_constOneW1p_ae Ω (isBounded_of_isBoundedLipschitzDomain hΩ)).mono fun _ hx ↦ by
      dsimp only at hx ⊢; rw [hx, mul_one]
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn_z₀
    ((Lp.memLp (W1p.value z₀)).integrable one_le_two)).mp hint_eq
  have hz₀_val0 : W1p.value z₀ = 0 := Lp.ext (hae0.trans (Lp.coeFn_zero _ _ _).symm)
  rw [neumannL2Bilin_self, hz₀_val0, norm_zero, zero_pow two_ne_zero] at hz₀_l2
  exact zero_ne_one hz₀_l2

/-- **Quantitative small-parameter Lipschitz rate**: for every `k ∈ ℕ`,
`robinLaplacianEigenvalue hΩ σ k - neumannEigenvalue Ω k = O(|σ|)` as `σ → 0`. -/
theorem isBigO_robinLaplacianEigenvalue_sub_neumannEigenvalue
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    Asymptotics.IsBigO (𝓝 0)
      (fun σ ↦ robinLaplacianEigenvalue hΩ σ k - neumannEigenvalue Ω k) (fun σ ↦ |σ|) := by
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty
  · obtain ⟨C₀, hC₀, htr⟩ := exists_norm_euclideanFrontierTraceL_sq_le_add hΩ one_pos
    refine Asymptotics.IsBigO.of_bound (neumannEigenvalue Ω k + C₀) ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with σ hσ
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hσ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_sub_le_iff]
    constructor
    · obtain ⟨basisN, μN, eigN, _, hmonoN, _, hvalN, heigN, hμN⟩ :=
        exists_neumann_hilbertBasis (dim_pos_of_isBoundedLipschitzDomain hΩ) hne
          (isCompactOperator_valueL_of_isBoundedLipschitzDomain hΩ)
      let eN : Fin (k + 1) → W1p volume Ω 2 := fun i ↦ eigN i.1
      have horthoN (i j : Fin (k + 1)) :
          neumannL2Bilin Ω (eN i) (eN j) = if i = j then 1 else 0 := by
        rw [neumannL2Bilin_apply, hvalN i.1, hvalN j.1,
          orthonormal_inner_eq_ite basisN.orthonormal]
        simp [Fin.ext_iff]
      let WN : Submodule ℝ (W1p volume Ω 2) := Submodule.span ℝ (Set.range eN)
      have hfinN : Module.Finite ℝ WN := Module.Finite.span_of_finite ℝ (Set.finite_range eN)
      have hdimN : Module.finrank ℝ WN = k + 1 := by
        rw [finrank_span_eq_card (LinearMap.BilinForm.linearIndependent_of_b_orthonormal _ horthoN),
          Fintype.card_fin]
      have hle : robinLaplacianEigenvalue hΩ σ k ≤
          neumannEigenvalue Ω k + (neumannEigenvalue Ω k + C₀) * |σ| := by
        refine robinLaplacianEigenvalue_le_of_finrank hΩ σ hdimN fun u huW _ ↦ ?_
        have huN : neumannDirichletBilin Ω u u ≤ neumannEigenvalue Ω k * neumannL2Bilin Ω u u := by
          obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huW
          have he (i : Fin (k + 1)) :
              eN i ∈ (neumannDirichletBilin Ω).genEigenspace (neumannL2Bilin Ω) ⊤ (μN i.1) :=
            ⟨trivial, fun v _ ↦ heigN i.1 v⟩
          exact span_orthonormal_eigen_bound (neumannDirichletBilin Ω) (neumannL2Bilin Ω)
            he horthoN (fun i ↦ (hμN k).symm ▸ hmonoN (Nat.le_of_lt_succ i.2)) c
        have hbdry : σ * ‖euclideanFrontierTraceL hΩ u‖ ^ 2 ≤
            |σ| * (neumannDirichletBilin Ω u u + C₀ * neumannL2Bilin Ω u u) := by
          have h1 := mul_le_mul_of_nonneg_right (le_abs_self σ)
            (sq_nonneg ‖euclideanFrontierTraceL hΩ u‖)
          have h2 := mul_le_mul_of_nonneg_left (htr u) (abs_nonneg σ)
          rw [one_mul, ← neumannDirichletBilin_self, ← neumannL2Bilin_self] at h2
          exact h1.trans h2
        rw [robinLaplacianBilin_self, ← neumannDirichletBilin_self]
        nlinarith [abs_nonneg σ]
      linarith
    · obtain ⟨basisR, eigR, hvalR, heigR, hmonoR, _⟩ := exists_robinLaplacian_hilbertBasis hΩ hne σ
      let eR : Fin (k + 1) → W1p volume Ω 2 := fun i ↦ eigR i.1
      have horthoR (i j : Fin (k + 1)) :
          neumannL2Bilin Ω (eR i) (eR j) = if i = j then 1 else 0 := by
        rw [neumannL2Bilin_apply, hvalR i.1, hvalR j.1,
          orthonormal_inner_eq_ite basisR.orthonormal]
        simp [Fin.ext_iff]
      let WR : Submodule ℝ (W1p volume Ω 2) := Submodule.span ℝ (Set.range eR)
      have hfinR : Module.Finite ℝ WR := Module.Finite.span_of_finite ℝ (Set.finite_range eR)
      have hdimR : Module.finrank ℝ WR = k + 1 := by
        rw [finrank_span_eq_card (LinearMap.BilinForm.linearIndependent_of_b_orthonormal _ horthoR),
          Fintype.card_fin]
      have h1σ : 0 < 1 - |σ| := by linarith
      have hN_le : neumannEigenvalue Ω k ≤
          (robinLaplacianEigenvalue hΩ σ k + C₀ * |σ|) / (1 - |σ|) := by
        refine neumannEigenvalue_le_of_finrank (W := WR) hdimR fun u huW _ ↦ ?_
        have huR : robinLaplacianBilin hΩ σ u u ≤
            robinLaplacianEigenvalue hΩ σ k * neumannL2Bilin Ω u u := by
          obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huW
          have he (i : Fin (k + 1)) :
              eR i ∈ (robinLaplacianBilin hΩ σ).genEigenspace (neumannL2Bilin Ω) ⊤
                (robinLaplacianEigenvalue hΩ σ i.1) :=
            ⟨trivial, fun v _ ↦ heigR i.1 v⟩
          exact span_orthonormal_eigen_bound (robinLaplacianBilin hΩ σ) (neumannL2Bilin Ω)
            he horthoR (fun i ↦ hmonoR (Nat.le_of_lt_succ i.2)) c
        have hbdry : -(σ * ‖euclideanFrontierTraceL hΩ u‖ ^ 2) ≤
            |σ| * (‖W1p.gradient u‖ ^ 2 + C₀ * ‖W1p.value u‖ ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_right (neg_le_abs σ)
            (sq_nonneg ‖euclideanFrontierTraceL hΩ u‖)
          have h2 := mul_le_mul_of_nonneg_left (htr u) (abs_nonneg σ)
          linarith
        rw [robinLaplacianBilin_self, neumannL2Bilin_self] at huR
        rw [div_mul_eq_mul_div, le_div_iff₀ h1σ]
        nlinarith
      have hmul := (le_div_iff₀ h1σ).mp hN_le
      linarith
  · have := subsingleton_w1p_of_empty (Set.not_nonempty_iff_eq_empty.mp hne)
    have h0 : (fun σ ↦ robinLaplacianEigenvalue hΩ σ k - neumannEigenvalue Ω k) = fun _ ↦ 0 := by
      funext σ
      rw [robinLaplacianEigenvalue_def, neumannEigenvalue_def,
        courantFischer_eq_zero_of_subsingleton, courantFischer_eq_zero_of_subsingleton, sub_self]
    rw [h0]
    exact Asymptotics.isBigO_zero _ _

/-- Single-sequence weak `W^{1,2}(Ω)` and strong `L²(Ω)` Rellich–Kondrachov extraction. -/
private lemma exists_single_weak_and_l2_subseq
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : ℕ → W1p volume Ω 2} (hu : IsBounded (Set.range u)) :
    ∃ (v : W1p volume Ω 2) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ ℓ : StrongDual ℝ (W1p volume Ω 2), Tendsto (fun n ↦ ℓ (u (φ n))) atTop (𝓝 (ℓ v))) ∧
      Tendsto (fun n ↦ W1p.value (u (φ n))) atTop (𝓝 (W1p.value v)) := by
  obtain ⟨v, φ₁, hφ₁, hwk⟩ := TauCeti.W1p.exists_subseq_tendsto_toWeakSpace
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top hu
  have hK := isCompactOperator_valueL_of_isBoundedLipschitzDomain (q := 2) hΩ
  have hcpt : IsCompact (closure (W1p.valueL (mu := volume) (Omega := Ω) (p := 2) ''
      Set.range u)) :=
    hK.isCompact_closure_image_of_bounded (𝕜₁ := ℝ) hu
  have hmem_cl (n : ℕ) : W1p.value (u (φ₁ n)) ∈
      closure (W1p.valueL (mu := volume) (Omega := Ω) (p := 2) '' Set.range u) :=
    subset_closure ⟨u (φ₁ n), mem_range_self _, W1p.valueL_apply _⟩
  obtain ⟨f, _, φ₂, hφ₂, hstr⟩ := hcpt.isSeqCompact hmem_cl
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hdual (ℓ : StrongDual ℝ (W1p volume Ω 2)) :
      Tendsto (fun n ↦ ℓ (u (φ n))) atTop (𝓝 (ℓ v)) :=
    ((WeakBilin.eval_continuous (topDualPairing ℝ (W1p volume Ω 2)).flip ℓ).tendsto
      (toWeakSpace ℝ (W1p volume Ω 2) v)).comp (hwk.comp hφ₂.tendsto_atTop)
  have hf_eq : f = W1p.value v := by
    let z := W1p.value v - f
    let ℓz : StrongDual ℝ (W1p volume Ω 2) :=
      (innerSL ℝ z).comp (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
    have hlim1 : Tendsto (fun n ↦ ⟪z, W1p.value (u (φ n))⟫_ℝ) atTop (𝓝 ⟪z, W1p.value v⟫_ℝ) := by
      simpa only [ℓz, ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p.valueL_apply] using
        hdual ℓz
    have hlim2 : Tendsto (fun n ↦ ⟪z, W1p.value (u (φ n))⟫_ℝ) atTop (𝓝 ⟪z, f⟫_ℝ) :=
      tendsto_const_nhds.inner hstr
    have heq_in : ⟪z, W1p.value v⟫_ℝ = ⟪z, f⟫_ℝ := tendsto_nhds_unique hlim1 hlim2
    have h0 : ⟪z, z⟫_ℝ = 0 := by
      dsimp only [z]
      rw [inner_sub_right, heq_in, sub_self]
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp h0)).symm
  rw [hf_eq] at hstr
  exact ⟨v, φ, hφ, hdual, hstr⟩

/-- Joint subsequence extraction for finitely many bounded sequences in `W^{1,2}(Ω)`. -/
private lemma exists_joint_weak_and_l2_subseq
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (N : ℕ) {U : Fin N → ℕ → W1p volume Ω 2}
    (hU : ∀ j : Fin N, IsBounded (Set.range (U j))) :
    ∃ (v : Fin N → W1p volume Ω 2) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ j : Fin N,
        (∀ ℓ : StrongDual ℝ (W1p volume Ω 2),
          Tendsto (fun n ↦ ℓ (U j (φ n))) atTop (𝓝 (ℓ (v j)))) ∧
        Tendsto (fun n ↦ W1p.value (U j (φ n))) atTop (𝓝 (W1p.value (v j))) := by
  induction N with
  | zero =>
    exact ⟨Fin.elim0, id, strictMono_id, fun j ↦ Fin.elim0 j⟩
  | succ N ih =>
    obtain ⟨v₀, φ₀, hφ₀, hv₀⟩ :=
      ih (U := fun i : Fin N ↦ U i.castSucc) (fun i ↦ hU i.castSucc)
    have hbdd_last : IsBounded (Set.range fun n ↦ U (Fin.last N) (φ₀ n)) :=
      (hU (Fin.last N)).subset (by rintro _ ⟨n, rfl⟩; exact mem_range_self _)
    obtain ⟨v_last, φ₁, hφ₁, hdual_last, hstr_last⟩ :=
      exists_single_weak_and_l2_subseq hΩ hbdd_last
    refine ⟨Fin.snoc v₀ v_last, φ₀ ∘ φ₁, hφ₀.comp hφ₁, ?_⟩
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.snoc_last, Function.comp_apply]
      exact ⟨hdual_last, hstr_last⟩
    · simp only [Fin.snoc_castSucc, Function.comp_apply]
      exact ⟨fun ℓ ↦ (hv₀ i).1 ℓ |>.comp hφ₁.tendsto_atTop,
        (hv₀ i).2.comp hφ₁.tendsto_atTop⟩

private lemma weak_sum_gradient_sq_le
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {m : ℕ}
    {U : Fin m → ℕ → W1p volume Ω 2} {v : Fin m → W1p volume Ω 2}
    (hwk : ∀ j : Fin m, ∀ ℓ : StrongDual ℝ (W1p volume Ω 2),
      Tendsto (fun n ↦ ℓ (U j n)) atTop (𝓝 (ℓ (v j))))
    (c : Fin m → ℝ) {R : ℝ}
    (hgrad : ∀ n : ℕ, ‖W1p.gradient (∑ j : Fin m, c j • U j n)‖ ^ 2 ≤ R) :
    neumannDirichletBilin Ω (∑ j : Fin m, c j • v j) (∑ j : Fin m, c j • v j) ≤ R := by
  let wn : ℕ → W1p volume Ω 2 := fun n ↦ ∑ j : Fin m, c j • U j n
  let w₀ : W1p volume Ω 2 := ∑ j : Fin m, c j • v j
  let ℓ_grad : StrongDual ℝ (W1p volume Ω 2) :=
    (innerSL ℝ (W1p.gradient w₀)).comp (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
  have hgrad_lim : Tendsto (fun n ↦ 2 * ℓ_grad (wn n) - ‖W1p.gradient w₀‖ ^ 2) atTop
      (𝓝 (‖W1p.gradient w₀‖ ^ 2)) := by
    have hsum_lim : Tendsto (fun n ↦ ℓ_grad (wn n)) atTop (𝓝 (ℓ_grad w₀)) := by
      have hexp (n : ℕ) : ℓ_grad (wn n) = ∑ j : Fin m, c j * ℓ_grad (U j n) := by
        simp [wn, map_sum, map_smul]
      have hexp₀ : ℓ_grad w₀ = ∑ j : Fin m, c j * ℓ_grad (v j) := by simp [w₀, map_sum, map_smul]
      simp_rw [hexp, hexp₀]
      refine Finset.induction_on (Finset.univ : Finset (Fin m)) (by simp) fun a s ha ih ↦ ?_
      simp only [Finset.sum_insert ha]
      exact ((hwk a ℓ_grad).const_mul (c a)).add ih
    have hw₀_eq : ℓ_grad w₀ = ‖W1p.gradient w₀‖ ^ 2 := by simp [ℓ_grad]
    rw [hw₀_eq] at hsum_lim
    have hlim2 := (hsum_lim.const_mul 2).sub (tendsto_const_nhds (x := ‖W1p.gradient w₀‖ ^ 2))
    rwa [show 2 * ‖W1p.gradient w₀‖ ^ 2 - ‖W1p.gradient w₀‖ ^ 2 = ‖W1p.gradient w₀‖ ^ 2 by ring]
      at hlim2
  have hstep (n : ℕ) : 2 * ℓ_grad (wn n) - ‖W1p.gradient w₀‖ ^ 2 ≤ R := by
    have hsub_nn : 0 ≤ ‖W1p.gradient (wn n) - W1p.gradient w₀‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, real_inner_comm] at hsub_nn
    have hℓ_eq : ℓ_grad (wn n) = ⟪W1p.gradient w₀, W1p.gradient (wn n)⟫_ℝ := by simp [ℓ_grad]
    have hgn : ‖W1p.gradient (wn n)‖ ^ 2 ≤ R := hgrad n
    linarith
  rw [neumannDirichletBilin_self]
  exact le_of_tendsto hgrad_lim (Eventually.of_forall hstep)

/-- **Unconditional large-coupling Dirichlet limit**: on every bounded Lipschitz domain
`Ω ⊆ ℝ^d` and for every `k ∈ ℕ`,
`lim_{σ → +∞} robinLaplacianEigenvalue hΩ σ k = dirichletLaplacianEigenvalue Ω k`. -/
theorem tendsto_robinLaplacianEigenvalue_atTop
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    Tendsto (fun σ ↦ robinLaplacianEigenvalue hΩ σ k) atTop
      (𝓝 (dirichletLaplacianEigenvalue Ω k)) := by
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty
  · let f : ℝ → ℝ := fun σ ↦ robinLaplacianEigenvalue hΩ σ k
    have hmono : Monotone f := monotone_robinLaplacianEigenvalue hΩ k
    have hbdd : BddAbove (Set.range f) :=
      ⟨dirichletLaplacianEigenvalue Ω k, by
        rintro _ ⟨σ, rfl⟩; exact robinLaplacianEigenvalue_le_dirichletLaplacianEigenvalue hΩ σ k⟩
    let L : ℝ := ⨆ σ : ℝ, f σ
    have htendL : Tendsto f atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
    have hL_le : L ≤ dirichletLaplacianEigenvalue Ω k :=
      ciSup_le fun σ ↦ robinLaplacianEigenvalue_le_dirichletLaplacianEigenvalue hΩ σ k
    have hL_nn : 0 ≤ L :=
      (by dsimp only [f]; rw [robinLaplacianEigenvalue_zero]; exact neumannEigenvalue_nonneg Ω k :
        0 ≤ f 0).trans (le_ciSup hbdd 0)
    suffices hD_le : dirichletLaplacianEigenvalue Ω k ≤ L by rwa [le_antisymm hL_le hD_le] at htendL
    choose basisM eigM hvalM heigM hmonoM _ using
      fun m : ℕ ↦ exists_robinLaplacian_hilbertBasis hΩ hne ((m : ℝ) + 1)
    let U : Fin (k + 1) → ℕ → W1p volume Ω 2 := fun j m ↦ eigM m j.1
    have heig_le_L (j : Fin (k + 1)) (m : ℕ) :
        robinLaplacianEigenvalue hΩ ((m : ℝ) + 1) j.1 ≤ L :=
      (hmonoM m (Nat.le_of_lt_succ j.2)).trans (le_ciSup hbdd ((m : ℝ) + 1))
    have henergy (j : Fin (k + 1)) (m : ℕ) :
        ‖W1p.gradient (U j m)‖ ^ 2 +
          ((m : ℝ) + 1) * ‖euclideanFrontierTraceL hΩ (U j m)‖ ^ 2 ≤ L := by
      have hdiag := heigM m j.1 (U j m)
      have hl2 : neumannL2Bilin Ω (U j m) (U j m) = 1 := by
        rw [neumannL2Bilin_self, hvalM m j.1, (basisM m).orthonormal.1 j.1, one_pow]
      rw [robinLaplacianBilin_self, hl2, mul_one] at hdiag
      exact hdiag.trans_le (heig_le_L j m)
    have hU_bdd (j : Fin (k + 1)) : IsBounded (Set.range (U j)) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨√(1 + L), ?_⟩
      rintro _ ⟨m, rfl⟩
      rw [← Real.sqrt_sq (norm_nonneg (U j m))]
      refine Real.sqrt_le_sqrt ?_
      have hval1 : ‖W1p.value (U j m)‖ ^ 2 = 1 := by
        rw [hvalM m j.1, (basisM m).orthonormal.1 j.1, one_pow]
      have hgrad_le : ‖W1p.gradient (U j m)‖ ^ 2 ≤ L := by
        have hpos : 0 ≤ ((m : ℝ) + 1) * ‖euclideanFrontierTraceL hΩ (U j m)‖ ^ 2 := by positivity
        linarith [henergy j m]
      rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hval1]
      linarith
    have htr_tend (j : Fin (k + 1)) :
        Tendsto (fun m ↦ ‖euclideanFrontierTraceL hΩ (U j m)‖) atTop (𝓝 0) := by
      have hsq_le (m : ℕ) : ‖euclideanFrontierTraceL hΩ (U j m)‖ ^ 2 ≤ L / ((m : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        linarith [henergy j m, sq_nonneg ‖W1p.gradient (U j m)‖]
      have hdiv0 : Tendsto (fun m : ℕ ↦ L / ((m : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [mul_zero, div_eq_mul_inv, Function.comp_apply] using
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul L
      have hsq0 : Tendsto (fun m ↦ ‖euclideanFrontierTraceL hΩ (U j m)‖ ^ 2) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv0
          (fun _ ↦ sq_nonneg _) hsq_le
      have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsq0
      rw [Real.sqrt_zero] at hcomp
      exact hcomp.congr fun m ↦ Real.sqrt_sq (norm_nonneg _)
    obtain ⟨v, φ, hφ, hv⟩ := exists_joint_weak_and_l2_subseq hΩ (k + 1) hU_bdd
    have hortho_v (i j : Fin (k + 1)) :
        neumannL2Bilin Ω (v i) (v j) = if i = j then 1 else 0 := by
      have hconst (n : ℕ) :
          ⟪W1p.value (U i (φ n)), W1p.value (U j (φ n))⟫_ℝ = if i = j then 1 else 0 := by
        rw [hvalM (φ n) i.1, hvalM (φ n) j.1, orthonormal_inner_eq_ite (basisM (φ n)).orthonormal]
        simp [Fin.ext_iff]
      exact tendsto_nhds_unique ((hv i).2.inner (hv j).2)
        (by simp_rw [hconst]; exact tendsto_const_nhds)
    have hv_w1p0 (j : Fin (k + 1)) : v j ∈ w1p0Submodule volume Ω 2 := by
      rw [mem_w1p0Submodule_iff_euclideanFrontierTraceL_eq_zero hΩ]
      let g := euclideanFrontierTraceL hΩ (v j)
      let ℓg : StrongDual ℝ (W1p volume Ω 2) := (innerSL ℝ g).comp (euclideanFrontierTraceL hΩ)
      have hlim1 : Tendsto (fun n ↦ ℓg (U j (φ n))) atTop (𝓝 (‖g‖ ^ 2)) := by
        simpa [ℓg, g, real_inner_self_eq_norm_sq] using (hv j).1 ℓg
      have hlim2 : Tendsto (fun n ↦ ℓg (U j (φ n))) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n ↦ ?_)
          (((htr_tend j).comp hφ.tendsto_atTop).const_mul ‖g‖ |>.trans_eq (by simp))
        dsimp only [ℓg, ContinuousLinearMap.comp_apply, innerSL_apply_apply, Function.comp_apply]
        exact norm_inner_le_norm g (euclideanFrontierTraceL hΩ (U j (φ n)))
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique hlim1 hlim2))
    let W : Submodule ℝ (W1p volume Ω 2) := Submodule.span ℝ (Set.range v)
    have hfinW : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range v)
    have hdimW : Module.finrank ℝ W = k + 1 := by
      rw [finrank_span_eq_card (LinearMap.BilinForm.linearIndependent_of_b_orthonormal _ hortho_v),
        Fintype.card_fin]
    have hW₀ : W ≤ (w1p0Submodule volume Ω 2).toSubmodule :=
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hv_w1p0 j)
    refine dirichletLaplacianEigenvalue_le_of_finrank hW₀ hdimW fun w hwW _ ↦ ?_
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hwW
    refine weak_sum_gradient_sq_le (U := fun j n ↦ U j (φ n)) (fun j ℓ ↦ (hv j).1 ℓ) c fun n ↦ ?_
    let wn : W1p volume Ω 2 := ∑ j : Fin (k + 1), c j • U j (φ n)
    have hortho_n (i j : Fin (k + 1)) :
        neumannL2Bilin Ω (U i (φ n)) (U j (φ n)) = if i = j then 1 else 0 := by
      rw [neumannL2Bilin_apply, hvalM (φ n) i.1, hvalM (φ n) j.1,
        orthonormal_inner_eq_ite (basisM (φ n)).orthonormal]
      simp [Fin.ext_iff]
    have he_n (j : Fin (k + 1)) :
        U j (φ n) ∈ (robinLaplacianBilin hΩ ((φ n : ℝ) + 1)).genEigenspace
          (neumannL2Bilin Ω) ⊤ (robinLaplacianEigenvalue hΩ ((φ n : ℝ) + 1) j.1) :=
      ⟨trivial, fun z _ ↦ heigM (φ n) j.1 z⟩
    have hbdry_nn : 0 ≤ ((φ n : ℝ) + 1) * ‖euclideanFrontierTraceL hΩ wn‖ ^ 2 := by positivity
    have hb_eq : neumannL2Bilin Ω wn wn =
        neumannL2Bilin Ω (∑ j : Fin (k + 1), c j • v j) (∑ j : Fin (k + 1), c j • v j) := by
      dsimp only [wn]
      rw [LinearMap.BilinForm.b_apply_sum_smul_of_b_orthonormal hortho_n c,
        LinearMap.BilinForm.b_apply_sum_smul_of_b_orthonormal hortho_v c]
    have hR_le : robinLaplacianBilin hΩ ((φ n : ℝ) + 1) wn wn ≤
        L * neumannL2Bilin Ω (∑ j : Fin (k + 1), c j • v j) (∑ j : Fin (k + 1), c j • v j) := by
      rw [← hb_eq]
      exact span_orthonormal_eigen_bound (robinLaplacianBilin hΩ ((φ n : ℝ) + 1))
        (neumannL2Bilin Ω) he_n hortho_n (fun j ↦ heig_le_L j (φ n)) c
    rw [robinLaplacianBilin_self] at hR_le
    linarith
  · have := subsingleton_w1p_of_empty (Set.not_nonempty_iff_eq_empty.mp hne)
    simp [robinLaplacianEigenvalue_def, dirichletLaplacianEigenvalue_def,
      courantFischer_eq_zero_of_subsingleton]

/-- **Concrete non-vacuity witness on the planar open unit disk `B(0, 1) ⊂ ℝ²`**: all variational
Robin and Dirichlet spectral theorems, strict ground-state inequalities, small-coupling rates, and
large-coupling Dirichlet limits hold simultaneously on `B(0, 1)`. -/
theorem unitDisk_robinLaplacian_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    ∃ hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      robinLaplacianEigenvalue hΩ 0 0 = 0 ∧ 0 < dirichletLaplacianEigenvalue Ω 0 ∧
      dirichletLaplacianEigenvalue Ω 0 = dirichletVariationalEigenvalue Ω 1 ∧
      (∀ σ : ℝ, robinLaplacianEigenvalue hΩ σ 0 < dirichletLaplacianEigenvalue Ω 0) ∧
      (∀ k : ℕ, Monotone (fun σ ↦ robinLaplacianEigenvalue hΩ σ k)) ∧
      (∀ k : ℕ, Asymptotics.IsBigO (𝓝 0)
        (fun σ ↦ robinLaplacianEigenvalue hΩ σ k - neumannEigenvalue Ω k) (fun σ ↦ |σ|)) ∧
      (∀ k : ℕ, Tendsto (fun σ ↦ robinLaplacianEigenvalue hΩ σ k) atTop
        (𝓝 (dirichletLaplacianEigenvalue Ω k))) ∧
      ∀ N : ℕ, robinLaplacianCesaroGap hΩ 0 N = 0 := by
  intro Ω
  have hΩ := (isBoundedCkHolderDomain_ball (by omega : 2 ≤ 2) le_rfl le_rfl zero_le_one
    one_pos 0).isBoundedLipschitzDomain
  have hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := ⟨0, mem_ball_self one_pos⟩
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
    have := isFiniteMeasure_restrict_of_isBounded (isBounded_of_isBoundedLipschitzDomain hΩ)
    by simpa [Measure.restrict_apply_univ] using
      measure_lt_top (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) univ
  obtain ⟨_, _, hposD, _, _, _, _⟩ := exists_dirichletLaplacian_hilbertBasis (by omega : 0 < 2)
    (isBounded_of_isBoundedLipschitzDomain hΩ) hne
  exact ⟨hΩ, (robinLaplacianEigenvalue_zero hΩ 0).trans (neumannEigenvalue_zero_eq_zero hne hfin),
    hposD, dirichletLaplacianEigenvalue_eq_dirichletVariationalEigenvalue (by omega)
      (isBounded_of_isBoundedLipschitzDomain hΩ) hne 0,
    robinLaplacianEigenvalue_zero_lt_dirichletLaplacianEigenvalue_zero hΩ hne,
    monotone_robinLaplacianEigenvalue hΩ, isBigO_robinLaplacianEigenvalue_sub_neumannEigenvalue hΩ,
    tendsto_robinLaplacianEigenvalue_atTop hΩ, robinLaplacianCesaroGap_zero hΩ⟩

end ParameterLimits
end TauCeti.PDE
end
