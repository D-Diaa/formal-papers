module

public import PaperLib.NumericalAnalysis.FiniteElement.RaviartThomas
public import PaperLib.NumericalAnalysis.Quadrature.GaussRadau

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Huynh Flux Reconstruction, Raviart–Thomas Closure, Upwind Fluxes, and DG Equivalence

This module develops the foundational spatial operators of Huynh's high-order flux reconstruction
(FR) method for conservation and kinetic transport laws: cardinal nodal expansions
(`nodalExpansion`, `IsCardinalNodalBasis`) instantiated by univariate Lagrange bases;
multidimensional normal-trace flux reconstruction (`discontinuousAdvectionFlux`,
`IsNormalCardinalCorrection`, `correctedFlux`) on `EuclideanSpace ℝ (Fin d)` with exact normal
trace interpolation; polynomial Raviart–Thomas closure (`polyAdvectionFlux`, `correctedPolyFlux`)
in `FiniteElement.localRTSpace d p`; scalar upwind interface fluxes (`upwindInterfaceFlux`) with
the Rusanov jump representation, opposite-normal conservation, monotonicity, and quadratic jump
dissipation; and 1D reference-interval Huynh Radau correction polynomials (`huynhLeftCorrection`,
`huynhRightCorrection`, `correctedPolyFlux1D`) with exact degree `p + 1`, Legendre orthogonality,
element conservation, Huynh's DG Equivalence Theorem, 1D upwind $L^2$ dissipation, and degree
sharpness counterexamples.

## Main declarations

* Cardinal nodal expansions: `nodalExpansion`, `IsCardinalNodalBasis`, `nodalExpansion_node`,
  `nodalExpansion_const_of_sum_eq_one`, `isCardinalNodalBasis_lagrangeBasis`.
* Multidimensional flux reconstruction: `discontinuousAdvectionFlux`,
  `IsNormalCardinalCorrection`, `correctedFlux`, `inner_correctedFlux_face_eq`,
  `inner_correctedFlux_face_right_eq`, `correctedFlux_eq_of_consistent`.
* Polynomial Raviart–Thomas flux reconstruction: `polyAdvectionFlux`,
  `polyAdvectionFlux_mem_localRTSpace`, `correctedPolyFlux`, `correctedPolyFlux_mem_localRTSpace`,
  `polyDiv_correctedPolyFlux_mem_restrictTotalDegree`.
* Scalar upwind interface flux: `upwindInterfaceFlux`, `upwindInterfaceFlux_eq_avg_sub_abs_jump`,
  `upwindInterfaceFlux_neg_add`, `upwindInterfaceFlux_inner_neg_normal_add`,
  `upwindInterfaceFlux_mono_left`, `upwindInterfaceFlux_anti_right`,
  `upwindInterfaceFlux_energy_jump_eq`, `upwindInterfaceFlux_energy_jump_nonneg`.
* 1D Huynh Radau corrections and DG equivalence: `huynhLeftCorrection`, `huynhRightCorrection`,
  `eval_neg_one_huynhLeftCorrection`, `eval_one_huynhLeftCorrection`,
  `eval_neg_one_huynhRightCorrection`, `eval_one_huynhRightCorrection`,
  `natDegree_huynhLeftCorrection`, `natDegree_huynhRightCorrection`,
  `integral_huynhLeftCorrection_mul_eq_zero`, `integral_huynhRightCorrection_mul_eq_zero`,
  `correctedPolyFlux1D`, `degree_correctedPolyFlux1D_le`,
  `natDegree_derivative_correctedPolyFlux1D_le`, `degree_derivative_correctedPolyFlux1D_le`,
  `integral_deriv_correctedPolyFlux1D`, `integral_deriv_correctedPolyFlux1D_mul_eq_dgWeakForm`,
  `integral_deriv_correctedPolyFlux1D_mul_eq_dgWeakForm_of_degree_le`,
  `integral_deriv_correctedPolyFlux1D_upwind_periodic`,
  `integral_deriv_correctedPolyFlux1D_upwind_zeroInflow`.
* Concrete witnesses and sharpness: `huynhLeftCorrection_zero`, `huynhRightCorrection_zero`,
  `huynhLeftCorrection_one`, `huynhRightCorrection_one`, `isNormalCardinalCorrection_huynh1D`,
  `integral_deriv_correctedPolyFlux1D_ne_dgWeakForm_jacobiPoly`,
  `integral_deriv_correctedPolyFlux1D_one_ne_dgWeakForm_sq`.
-/

public section

namespace PaperLib.NumericalAnalysis.FluxReconstruction

open Finset MeasureTheory
open scoped Polynomial RealInnerProductSpace

/-! ### 1. Cardinal Nodal Bases and Nodal Expansions -/

section NodalExpansion

/-- Nodal expansion `x ↦ ∑ i, u i * φ i x` of a finite family of nodal values `u : ι → ℝ` along
basis functions `φ : ι → X → ℝ`. -/
noncomputable def nodalExpansion {ι X : Type*} [Fintype ι]
    (u : ι → ℝ) (φ : ι → X → ℝ) (x : X) : ℝ :=
  ∑ i, u i * φ i x

/-- Definitional unfolding of `nodalExpansion`. -/
theorem nodalExpansion_def {ι X : Type*} [Fintype ι] (u : ι → ℝ) (φ : ι → X → ℝ) (x : X) :
    nodalExpansion u φ x = ∑ i, u i * φ i x := by rfl

@[grind =] theorem nodalExpansion_apply {ι X : Type*} [Fintype ι]
    (u : ι → ℝ) (φ : ι → X → ℝ) (x : X) :
    nodalExpansion u φ x = ∑ i, u i * φ i x := by rfl

@[simp] theorem nodalExpansion_zero {ι X : Type*} [Fintype ι] (φ : ι → X → ℝ) (x : X) :
    nodalExpansion (0 : ι → ℝ) φ x = 0 := by simp [nodalExpansion_def]

/-- Additivity of `nodalExpansion` in the nodal coefficient vector. -/
theorem nodalExpansion_add {ι X : Type*} [Fintype ι]
    (u v : ι → ℝ) (φ : ι → X → ℝ) (x : X) :
    nodalExpansion (u + v) φ x = nodalExpansion u φ x + nodalExpansion v φ x := by
  simp only [nodalExpansion_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `nodalExpansion` in the nodal coefficient vector. -/
theorem nodalExpansion_smul {ι X : Type*} [Fintype ι]
    (c : ℝ) (u : ι → ℝ) (φ : ι → X → ℝ) (x : X) :
    nodalExpansion (c • u) φ x = c * nodalExpansion u φ x := by
  simp only [nodalExpansion_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Expansion of a constant nodal vector `fun _ ↦ c` factors out `c` times the basis sum. -/
theorem nodalExpansion_const {ι X : Type*} [Fintype ι] (c : ℝ) (φ : ι → X → ℝ) (x : X) :
    nodalExpansion (fun _ ↦ c) φ x = c * ∑ i, φ i x := by
  rw [nodalExpansion_def, ← Finset.mul_sum]

/-- Cardinal Kronecker-delta property `φ i (xs j) = δ_{ij}` (`φ i (xs i) = 1` and `φ i (xs j) = 0`
for `i ≠ j`) of a nodal basis `φ` at solution nodes `xs : ι → X`. -/
def IsCardinalNodalBasis {ι X : Type*} (xs : ι → X) (φ : ι → X → ℝ) : Prop :=
  (∀ i, φ i (xs i) = 1) ∧ ∀ i j, i ≠ j → φ i (xs j) = 0

/-- Definitional characterization of `IsCardinalNodalBasis`. -/
theorem isCardinalNodalBasis_def {ι X : Type*} (xs : ι → X) (φ : ι → X → ℝ) :
    IsCardinalNodalBasis xs φ = ((∀ i, φ i (xs i) = 1) ∧ ∀ i j, i ≠ j → φ i (xs j) = 0) := by rfl

/-- Characterization of `IsCardinalNodalBasis`. -/
theorem isCardinalNodalBasis_iff {ι X : Type*} {xs : ι → X} {φ : ι → X → ℝ} :
    IsCardinalNodalBasis xs φ ↔ (∀ i, φ i (xs i) = 1) ∧ ∀ i j, i ≠ j → φ i (xs j) = 0 := Iff.rfl

/-- Kronecker `if`-characterization of `IsCardinalNodalBasis` when `DecidableEq ι` is
available. -/
theorem isCardinalNodalBasis_iff_ite {ι X : Type*} [DecidableEq ι] {xs : ι → X} {φ : ι → X → ℝ} :
    IsCardinalNodalBasis xs φ ↔ ∀ i j, φ i (xs j) = if i = j then 1 else 0 := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ⟨fun i ↦ by simpa using h i i,
    fun i j hij ↦ by simpa [hij] using h i j⟩⟩
  split_ifs with hij
  · exact hij ▸ h.1 i
  · exact h.2 i j hij

/-- Diagonal evaluation `φ i (xs i) = 1` for a cardinal nodal basis. -/
theorem IsCardinalNodalBasis.apply_self {ι X : Type*} {xs : ι → X} {φ : ι → X → ℝ}
    (hφ : IsCardinalNodalBasis xs φ) (i : ι) : φ i (xs i) = 1 := hφ.1 i

/-- Off-diagonal vanishing `φ i (xs j) = 0` (`i ≠ j`) for a cardinal nodal basis. -/
theorem IsCardinalNodalBasis.apply_ne {ι X : Type*} {xs : ι → X} {φ : ι → X → ℝ}
    (hφ : IsCardinalNodalBasis xs φ) {i j : ι} (hij : i ≠ j) : φ i (xs j) = 0 := hφ.2 i j hij

/-- Exact nodal interpolation: if `φ` is a cardinal nodal basis at `xs`, then `nodalExpansion u φ`
evaluates to `u j` at `xs j`. -/
theorem nodalExpansion_node {ι X : Type*} [Fintype ι] {xs : ι → X} {φ : ι → X → ℝ}
    (hφ : IsCardinalNodalBasis xs φ) (u : ι → ℝ) (j : ι) :
    nodalExpansion u φ (xs j) = u j := by
  classical
  rw [nodalExpansion_def]
  have hterm : ∀ i : ι, u i * φ i (xs j) = if i = j then u i else 0 := fun i ↦ by
    split_ifs with hij
    · subst hij; rw [hφ.apply_self, mul_one]
    · rw [hφ.apply_ne hij, mul_zero]
  simp_rw [hterm]; simp

/-- Constant reproduction: if `φ` forms a partition of unity at `x` (`∑ i, φ i x = 1`), then
`nodalExpansion` reproduces every constant `c` at `x`. -/
theorem nodalExpansion_const_of_sum_eq_one {ι X : Type*} [Fintype ι]
    {φ : ι → X → ℝ} {x : X} (hsum : ∑ i, φ i x = 1) (c : ℝ) :
    nodalExpansion (fun _ ↦ c) φ x = c := by
  rw [nodalExpansion_const, hsum, mul_one]

/-- Univariate Lagrange basis polynomials `Lagrange.basis Finset.univ xs` over pairwise distinct
real nodes `xs : ι → ℝ` satisfy `IsCardinalNodalBasis`. -/
theorem isCardinalNodalBasis_lagrangeBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {xs : ι → ℝ} (hinj : Function.Injective xs) :
    IsCardinalNodalBasis xs (fun i x ↦ (Lagrange.basis Finset.univ xs i).eval x) := by
  have hinjOn : Set.InjOn xs (Finset.univ : Finset ι) := fun _ _ _ _ h ↦ hinj h
  exact ⟨fun i ↦ Lagrange.eval_basis_self hinjOn (Finset.mem_univ i),
    fun i j hij ↦ Lagrange.eval_basis_of_ne hij (Finset.mem_univ j)⟩

/-- Partition of unity `∑ i, (Lagrange.basis Finset.univ xs i).eval x = 1` for univariate Lagrange
basis polynomials over a nonempty injective node family `xs`. -/
theorem sum_eval_lagrangeBasis_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {xs : ι → ℝ} (hinj : Function.Injective xs) (x : ℝ) :
    ∑ i, (Lagrange.basis Finset.univ xs i).eval x = 1 := by
  have hinjOn : Set.InjOn xs (Finset.univ : Finset ι) := fun _ _ _ _ h ↦ hinj h
  rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hinjOn Finset.univ_nonempty,
    Polynomial.eval_one]

end NodalExpansion

/-! ### 2. Multidimensional Normal-Trace Flux Reconstruction -/

section MultidimensionalFR

/-- Discontinuous advection vector flux `F^D(x) = f(x) • u₀` on `EuclideanSpace ℝ (Fin d)` for a
constant advection velocity `u₀` and scalar distribution `f`. -/
noncomputable def discontinuousAdvectionFlux {d : ℕ}
    (u₀ : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  f x • u₀

/-- Definitional unfolding of `discontinuousAdvectionFlux`. -/
theorem discontinuousAdvectionFlux_def {d : ℕ} (u₀ : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    discontinuousAdvectionFlux u₀ f x = f x • u₀ := by rfl

@[grind =] theorem discontinuousAdvectionFlux_apply {d : ℕ} (u₀ : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    discontinuousAdvectionFlux u₀ f x = f x • u₀ := by rfl

@[simp] theorem discontinuousAdvectionFlux_zero_right {d : ℕ}
    (u₀ : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    discontinuousAdvectionFlux u₀ 0 x = 0 := by simp [discontinuousAdvectionFlux_def]

@[simp] theorem discontinuousAdvectionFlux_zero_left {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    discontinuousAdvectionFlux (0 : EuclideanSpace ℝ (Fin d)) f x = 0 := by
  simp [discontinuousAdvectionFlux_def]

/-- Normal trace `⟪discontinuousAdvectionFlux u₀ f x, n⟫ = f x * ⟪u₀, n⟫` of the discontinuous
advection flux along a normal vector `n`. -/
theorem inner_discontinuousAdvectionFlux_left {d : ℕ}
    (u₀ n : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (discontinuousAdvectionFlux u₀ f x) n = f x * inner ℝ u₀ n := by
  rw [discontinuousAdvectionFlux_def, real_inner_smul_left]

/-- Normal-cardinal Kronecker-delta condition `⟪n i, g j (xf i)⟫ = δ_{ij}`
(`⟪n i, g i (xf i)⟫ = 1` and `⟪n i, g j (xf i)⟫ = 0` for `i ≠ j`) for a multidimensional flux
correction family `g` at interface flux points `xf` with outward normals `n`. -/
def IsNormalCardinalCorrection {ι : Type*} {d : ℕ} (xf n : ι → EuclideanSpace ℝ (Fin d))
    (g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, inner ℝ (n i) (g i (xf i)) = 1) ∧ ∀ i j, i ≠ j → inner ℝ (n i) (g j (xf i)) = 0

/-- Definitional characterization of `IsNormalCardinalCorrection`. -/
theorem isNormalCardinalCorrection_def {ι : Type*} {d : ℕ} (xf n : ι → EuclideanSpace ℝ (Fin d))
    (g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsNormalCardinalCorrection xf n g =
      ((∀ i, inner ℝ (n i) (g i (xf i)) = 1) ∧
        ∀ i j, i ≠ j → inner ℝ (n i) (g j (xf i)) = 0) := by rfl

/-- Characterization of `IsNormalCardinalCorrection`. -/
theorem isNormalCardinalCorrection_iff {ι : Type*} {d : ℕ}
    {xf n : ι → EuclideanSpace ℝ (Fin d)}
    {g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsNormalCardinalCorrection xf n g ↔
      (∀ i, inner ℝ (n i) (g i (xf i)) = 1) ∧
        ∀ i j, i ≠ j → inner ℝ (n i) (g j (xf i)) = 0 := Iff.rfl

/-- Kronecker `if`-characterization of `IsNormalCardinalCorrection` when `DecidableEq ι` is
available. -/
theorem isNormalCardinalCorrection_iff_ite {ι : Type*} [DecidableEq ι] {d : ℕ}
    {xf n : ι → EuclideanSpace ℝ (Fin d)}
    {g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsNormalCardinalCorrection xf n g ↔
      ∀ i j, inner ℝ (n i) (g j (xf i)) = if i = j then 1 else 0 := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ⟨fun i ↦ by simpa using h i i,
    fun i j hij ↦ by simpa [hij] using h i j⟩⟩
  split_ifs with hij
  · exact hij ▸ h.1 i
  · exact h.2 i j hij

/-- Diagonal normal evaluation `⟪n i, g i (xf i)⟫ = 1` for a normal-cardinal correction family. -/
theorem IsNormalCardinalCorrection.inner_self {ι : Type*} {d : ℕ}
    {xf n : ι → EuclideanSpace ℝ (Fin d)}
    {g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : IsNormalCardinalCorrection xf n g) (i : ι) :
    inner ℝ (n i) (g i (xf i)) = 1 := hg.1 i

/-- Off-diagonal normal vanishing `⟪n i, g j (xf i)⟫ = 0` (`i ≠ j`) for a normal-cardinal
correction family. -/
theorem IsNormalCardinalCorrection.inner_ne {ι : Type*} {d : ℕ}
    {xf n : ι → EuclideanSpace ℝ (Fin d)}
    {g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : IsNormalCardinalCorrection xf n g) {i j : ι} (hij : i ≠ j) :
    inner ℝ (n i) (g j (xf i)) = 0 := hg.2 i j hij

/-- Multidimensional Huynh reconstructed flux
`F^C(x) = F^D(x) + ∑ i, (FI i - ⟪F^D(xf i), n i⟫) • g i x` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def correctedFlux {ι : Type*} [Fintype ι] {d : ℕ}
    (FD : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xf n : ι → EuclideanSpace ℝ (Fin d)) (FI : ι → ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  FD x + ∑ i, (FI i - inner ℝ (FD (xf i)) (n i)) • g i x

/-- Definitional unfolding of `correctedFlux`. -/
theorem correctedFlux_def {ι : Type*} [Fintype ι] {d : ℕ}
    (FD : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xf n : ι → EuclideanSpace ℝ (Fin d)) (FI : ι → ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    correctedFlux FD xf n FI g x = FD x + ∑ i, (FI i - inner ℝ (FD (xf i)) (n i)) • g i x := by rfl

@[grind =] theorem correctedFlux_apply {ι : Type*} [Fintype ι] {d : ℕ}
    (FD : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xf n : ι → EuclideanSpace ℝ (Fin d)) (FI : ι → ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    correctedFlux FD xf n FI g x = FD x + ∑ i, (FI i - inner ℝ (FD (xf i)) (n i)) • g i x := by rfl

/-- Exact normal trace interpolation: under `IsNormalCardinalCorrection xf n g`, the normal trace
`⟪n j, correctedFlux FD xf n FI g (xf j)⟫` at every interface node `xf j` equals `FI j`. -/
theorem inner_correctedFlux_face_eq {ι : Type*} [Fintype ι] {d : ℕ}
    (FD : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {xf n : ι → EuclideanSpace ℝ (Fin d)} (FI : ι → ℝ)
    {g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : IsNormalCardinalCorrection xf n g) (j : ι) :
    inner ℝ (n j) (correctedFlux FD xf n FI g (xf j)) = FI j := by
  classical
  rw [correctedFlux_def, inner_add_right, inner_sum]
  have hterm : ∀ i : ι,
      inner ℝ (n j) ((FI i - inner ℝ (FD (xf i)) (n i)) • g i (xf j)) =
        if j = i then FI i - inner ℝ (FD (xf i)) (n i) else 0 := fun i ↦ by
    rw [real_inner_smul_right]
    split_ifs with hji
    · subst hji; rw [hg.inner_self, mul_one]
    · rw [hg.inner_ne hji, mul_zero]
  simp_rw [hterm]; simp [real_inner_comm (n j) (FD (xf j))]

/-- Symmetric inner-product form of exact normal trace interpolation:
`⟪correctedFlux FD xf n FI g (xf j), n j⟫ = FI j`. -/
theorem inner_correctedFlux_face_right_eq {ι : Type*} [Fintype ι] {d : ℕ}
    (FD : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {xf n : ι → EuclideanSpace ℝ (Fin d)} (FI : ι → ℝ)
    {g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : IsNormalCardinalCorrection xf n g) (j : ι) :
    inner ℝ (correctedFlux FD xf n FI g (xf j)) (n j) = FI j := by
  rw [real_inner_comm, inner_correctedFlux_face_eq FD FI hg j]

/-- Zero-jump consistency: if every prescribed interface flux `FI i` already matches the normal
trace `⟪FD (xf i), n i⟫`, then `correctedFlux` equals `FD` identically. -/
theorem correctedFlux_eq_of_consistent {ι : Type*} [Fintype ι] {d : ℕ}
    (FD : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xf n : ι → EuclideanSpace ℝ (Fin d)) {FI : ι → ℝ}
    (hFI : ∀ i, FI i = inner ℝ (FD (xf i)) (n i))
    (g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    correctedFlux FD xf n FI g x = FD x := by simp [correctedFlux_def, hFI]

end MultidimensionalFR

/-! ### 3. Polynomial Raviart–Thomas Flux Reconstruction -/

section PolynomialRaviartThomas

/-- Polynomial discontinuous advection flux `r ↦ u₀ r • f` on `Fin d → MvPolynomial (Fin d) ℝ` for
a constant velocity `u₀ : Fin d → ℝ` and scalar multivariate polynomial `f`. -/
noncomputable def polyAdvectionFlux {d : ℕ}
    (u₀ : Fin d → ℝ) (f : MvPolynomial (Fin d) ℝ) : Fin d → MvPolynomial (Fin d) ℝ :=
  fun r ↦ u₀ r • f

/-- Definitional unfolding of `polyAdvectionFlux`. -/
theorem polyAdvectionFlux_def {d : ℕ} (u₀ : Fin d → ℝ) (f : MvPolynomial (Fin d) ℝ) :
    polyAdvectionFlux u₀ f = fun r ↦ u₀ r • f := by rfl

@[simp, grind =] theorem polyAdvectionFlux_apply {d : ℕ}
    (u₀ : Fin d → ℝ) (f : MvPolynomial (Fin d) ℝ) (r : Fin d) :
    polyAdvectionFlux u₀ f r = u₀ r • f := by rfl

/-- If `f` has total degree at most `p`, then `polyAdvectionFlux u₀ f` belongs to
`FiniteElement.localBDMSpace d p`. -/
theorem polyAdvectionFlux_mem_localBDMSpace {d p : ℕ} (u₀ : Fin d → ℝ)
    {f : MvPolynomial (Fin d) ℝ} (hf : f ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    polyAdvectionFlux u₀ f ∈ FiniteElement.localBDMSpace d p := by
  rw [FiniteElement.mem_localBDMSpace_iff]; intro r; rw [polyAdvectionFlux_apply]
  have hsmul : u₀ r • f ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p :=
    Submodule.smul_mem _ (u₀ r) hf
  rwa [MvPolynomial.mem_restrictTotalDegree] at hsmul

/-- If `f` has total degree at most `p`, then `polyAdvectionFlux u₀ f` belongs to the local
Raviart–Thomas space `FiniteElement.localRTSpace d p`. -/
theorem polyAdvectionFlux_mem_localRTSpace {d p : ℕ} (u₀ : Fin d → ℝ)
    {f : MvPolynomial (Fin d) ℝ} (hf : f ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    polyAdvectionFlux u₀ f ∈ FiniteElement.localRTSpace d p :=
  FiniteElement.localBDMSpace_le_localRTSpace d p (polyAdvectionFlux_mem_localBDMSpace u₀ hf)

/-- Polynomial reconstructed flux `FD + ∑ i, c i • g i` combining a polynomial discontinuous flux
`FD : Fin d → MvPolynomial (Fin d) ℝ`, scalar interface jump coefficients `c : ι → ℝ`, and
polynomial vector correction fields `g : ι → Fin d → MvPolynomial (Fin d) ℝ`. -/
noncomputable def correctedPolyFlux {ι : Type*} [Fintype ι] {d : ℕ}
    (FD : Fin d → MvPolynomial (Fin d) ℝ) (c : ι → ℝ)
    (g : ι → Fin d → MvPolynomial (Fin d) ℝ) : Fin d → MvPolynomial (Fin d) ℝ :=
  FD + ∑ i, c i • g i

/-- Definitional unfolding of `correctedPolyFlux`. -/
theorem correctedPolyFlux_def {ι : Type*} [Fintype ι] {d : ℕ}
    (FD : Fin d → MvPolynomial (Fin d) ℝ) (c : ι → ℝ)
    (g : ι → Fin d → MvPolynomial (Fin d) ℝ) :
    correctedPolyFlux FD c g = FD + ∑ i, c i • g i := by rfl

@[grind =] theorem correctedPolyFlux_apply {ι : Type*} [Fintype ι] {d : ℕ}
    (FD : Fin d → MvPolynomial (Fin d) ℝ) (c : ι → ℝ)
    (g : ι → Fin d → MvPolynomial (Fin d) ℝ) (r : Fin d) :
    correctedPolyFlux FD c g r = FD r + ∑ i, c i • g i r := by simp [correctedPolyFlux_def]

@[simp] theorem correctedPolyFlux_zero_coeff {ι : Type*} [Fintype ι] {d : ℕ}
    (FD : Fin d → MvPolynomial (Fin d) ℝ) (g : ι → Fin d → MvPolynomial (Fin d) ℝ) :
    correctedPolyFlux FD 0 g = FD := by simp [correctedPolyFlux_def]

/-- Raviart–Thomas closure of polynomial flux reconstruction: if `FD ∈ localRTSpace d p` and every
correction field `g i ∈ localRTSpace d p`, then `correctedPolyFlux FD c g ∈ localRTSpace d p`. -/
theorem correctedPolyFlux_mem_localRTSpace {ι : Type*} [Fintype ι] {d p : ℕ}
    {FD : Fin d → MvPolynomial (Fin d) ℝ} (c : ι → ℝ)
    {g : ι → Fin d → MvPolynomial (Fin d) ℝ}
    (hFD : FD ∈ FiniteElement.localRTSpace d p)
    (hg : ∀ i, g i ∈ FiniteElement.localRTSpace d p) :
    correctedPolyFlux FD c g ∈ FiniteElement.localRTSpace d p := by
  rw [correctedPolyFlux_def]
  exact Submodule.add_mem _ hFD (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (c i) (hg i))

/-- Linearity expansion of the polynomial divergence `FiniteElement.polyDiv` on
`correctedPolyFlux`. -/
theorem polyDiv_correctedPolyFlux_eq {ι : Type*} [Fintype ι] {d : ℕ}
    (FD : Fin d → MvPolynomial (Fin d) ℝ) (c : ι → ℝ)
    (g : ι → Fin d → MvPolynomial (Fin d) ℝ) :
    FiniteElement.polyDiv (correctedPolyFlux FD c g) =
      FiniteElement.polyDiv FD + ∑ i, c i • FiniteElement.polyDiv (g i) := by
  rw [correctedPolyFlux_def, map_add, map_sum]; simp only [map_smul]

/-- Polynomial divergence degree bound: if `FD ∈ localRTSpace d p` and
`∀ i, g i ∈ localRTSpace d p`, then `FiniteElement.polyDiv (correctedPolyFlux FD c g)` has total
degree at most `p`. -/
theorem polyDiv_correctedPolyFlux_mem_restrictTotalDegree {ι : Type*} [Fintype ι] {d p : ℕ}
    {FD : Fin d → MvPolynomial (Fin d) ℝ} (c : ι → ℝ)
    {g : ι → Fin d → MvPolynomial (Fin d) ℝ}
    (hFD : FD ∈ FiniteElement.localRTSpace d p)
    (hg : ∀ i, g i ∈ FiniteElement.localRTSpace d p) :
    FiniteElement.polyDiv (correctedPolyFlux FD c g) ∈
      MvPolynomial.restrictTotalDegree (Fin d) ℝ p :=
  FiniteElement.polyDiv_mem_restrictTotalDegree_of_mem_localRTSpace
    (correctedPolyFlux_mem_localRTSpace c hFD hg)

end PolynomialRaviartThomas

/-! ### 4. Scalar Upwind Interface Flux -/

section UpwindInterfaceFlux

/-- Scalar upwind interface numerical flux `F^I(u_n, f⁻, f⁺)` selecting the interior trace
`u_n f⁻` on outflow (`0 < u_n`) and the exterior trace `u_n f⁺` on inflow or tangential faces
(`u_n ≤ 0`). -/
noncomputable def upwindInterfaceFlux (un fMinus fPlus : ℝ) : ℝ :=
  if 0 < un then un * fMinus else un * fPlus

/-- Definitional unfolding of `upwindInterfaceFlux`. -/
theorem upwindInterfaceFlux_def (un fMinus fPlus : ℝ) :
    upwindInterfaceFlux un fMinus fPlus = if 0 < un then un * fMinus else un * fPlus := by rfl

@[grind =] theorem upwindInterfaceFlux_apply (un fMinus fPlus : ℝ) :
    upwindInterfaceFlux un fMinus fPlus = if 0 < un then un * fMinus else un * fPlus := by rfl

/-- Outflow evaluation `upwindInterfaceFlux un fMinus fPlus = un * fMinus` when `0 < un`. -/
theorem upwindInterfaceFlux_of_pos {un : ℝ} (h : 0 < un) (fMinus fPlus : ℝ) :
    upwindInterfaceFlux un fMinus fPlus = un * fMinus := by
  rw [upwindInterfaceFlux_def]; split_ifs; rfl

/-- Inflow/tangential evaluation `upwindInterfaceFlux un fMinus fPlus = un * fPlus` when
`un ≤ 0`. -/
theorem upwindInterfaceFlux_of_nonpos {un : ℝ} (h : un ≤ 0) (fMinus fPlus : ℝ) :
    upwindInterfaceFlux un fMinus fPlus = un * fPlus := by
  rw [upwindInterfaceFlux_def]
  split_ifs with hpos
  · exact absurd hpos (not_lt.mpr h)
  · rfl

/-- Zero-speed vanishing of the scalar upwind interface flux: `F^I(0, f⁻, f⁺) = 0`. -/
@[simp] theorem upwindInterfaceFlux_zero (fMinus fPlus : ℝ) :
    upwindInterfaceFlux 0 fMinus fPlus = 0 := by simp [upwindInterfaceFlux_def]

/-- Consistency of the scalar upwind interface flux: `F^I(u_n, f, f) = u_n * f`. -/
@[simp] theorem upwindInterfaceFlux_same (un f : ℝ) :
    upwindInterfaceFlux un f f = un * f := by rw [upwindInterfaceFlux_def]; split_ifs <;> rfl

/-- Central-average minus upwind-dissipation (Rusanov) representation of `upwindInterfaceFlux`:
`F^I(u_n, f⁻, f⁺) = u_n * (f⁻ + f⁺) / 2 - |u_n| * (f⁺ - f⁻) / 2`. -/
theorem upwindInterfaceFlux_eq_avg_sub_abs_jump (un fMinus fPlus : ℝ) :
    upwindInterfaceFlux un fMinus fPlus =
      un * (fMinus + fPlus) / 2 - |un| * (fPlus - fMinus) / 2 := by
  rw [upwindInterfaceFlux_def]
  split_ifs with h
  · rw [abs_of_pos h]; ring
  · rw [abs_of_nonpos (not_lt.mp h)]; ring

/-- Exact opposite-normal conservation of `upwindInterfaceFlux`:
`F^I(-u_n, f⁺, f⁻) + F^I(u_n, f⁻, f⁺) = 0`. -/
theorem upwindInterfaceFlux_neg_add (un fMinus fPlus : ℝ) :
    upwindInterfaceFlux (-un) fPlus fMinus + upwindInterfaceFlux un fMinus fPlus = 0 := by
  rw [upwindInterfaceFlux_eq_avg_sub_abs_jump (-un),
    upwindInterfaceFlux_eq_avg_sub_abs_jump un, abs_neg]; ring

/-- Commuted form of opposite-normal conservation:
`F^I(u_n, f⁻, f⁺) + F^I(-u_n, f⁺, f⁻) = 0`. -/
theorem upwindInterfaceFlux_add_neg (un fMinus fPlus : ℝ) :
    upwindInterfaceFlux un fMinus fPlus + upwindInterfaceFlux (-un) fPlus fMinus = 0 := by
  rw [add_comm, upwindInterfaceFlux_neg_add]

/-- Vector-normal conservation across a shared element interface with opposite outward normals
`n` and `-n`: `F^I(⟪u₀, n⟫, f⁻, f⁺) + F^I(⟪u₀, -n⟫, f⁺, f⁻) = 0`. -/
theorem upwindInterfaceFlux_inner_neg_normal_add {d : ℕ}
    (u₀ n : EuclideanSpace ℝ (Fin d)) (fMinus fPlus : ℝ) :
    upwindInterfaceFlux (inner ℝ u₀ n) fMinus fPlus +
      upwindInterfaceFlux (inner ℝ u₀ (-n)) fPlus fMinus = 0 := by
  rw [inner_neg_right, upwindInterfaceFlux_add_neg]

/-- Monotonicity (non-decreasing property) of `upwindInterfaceFlux` in its interior argument
`fMinus`. -/
theorem upwindInterfaceFlux_mono_left (un : ℝ) {f₁ f₂ : ℝ} (hf : f₁ ≤ f₂) (fPlus : ℝ) :
    upwindInterfaceFlux un f₁ fPlus ≤ upwindInterfaceFlux un f₂ fPlus := by
  rw [upwindInterfaceFlux_def, upwindInterfaceFlux_def]
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left hf h.le
  · exact le_rfl

/-- Antitonicity (non-increasing property) of `upwindInterfaceFlux` in its exterior argument
`fPlus`. -/
theorem upwindInterfaceFlux_anti_right (un fMinus : ℝ) {f₁ f₂ : ℝ} (hf : f₁ ≤ f₂) :
    upwindInterfaceFlux un fMinus f₂ ≤ upwindInterfaceFlux un fMinus f₁ := by
  rw [upwindInterfaceFlux_def, upwindInterfaceFlux_def]
  split_ifs with h
  · exact le_rfl
  · exact mul_le_mul_of_nonpos_left hf (not_lt.mp h)

/-- Outflow non-negativity: if `0 ≤ un` and `0 ≤ fMinus`, then
`0 ≤ upwindInterfaceFlux un fMinus fPlus`. -/
theorem upwindInterfaceFlux_nonneg_of_nonneg {un fMinus : ℝ}
    (hun : 0 ≤ un) (hf : 0 ≤ fMinus) (fPlus : ℝ) :
    0 ≤ upwindInterfaceFlux un fMinus fPlus := by
  rcases eq_or_lt_of_le hun with rfl | hpos
  · simp
  · rw [upwindInterfaceFlux_of_pos hpos]; exact mul_nonneg hpos.le hf

/-- Inflow non-positivity: if `un ≤ 0` and `0 ≤ fPlus`, then
`upwindInterfaceFlux un fMinus fPlus ≤ 0`. -/
theorem upwindInterfaceFlux_nonpos_of_nonpos {un fPlus : ℝ}
    (hun : un ≤ 0) (hf : 0 ≤ fPlus) (fMinus : ℝ) :
    upwindInterfaceFlux un fMinus fPlus ≤ 0 := by
  rw [upwindInterfaceFlux_of_nonpos hun]; exact mul_nonpos_of_nonpos_of_nonneg hun hf

/-- Exact quadratic interface energy jump identity for the scalar upwind flux: the interface work
minus the continuous entropy-flux jump equals `|un| * (fPlus - fMinus) ^ 2 / 2`. -/
theorem upwindInterfaceFlux_energy_jump_eq (un fMinus fPlus : ℝ) :
    upwindInterfaceFlux un fMinus fPlus * fMinus +
      upwindInterfaceFlux (-un) fPlus fMinus * fPlus -
      (un * fMinus ^ 2 / 2 - un * fPlus ^ 2 / 2) =
      |un| * (fPlus - fMinus) ^ 2 / 2 := by
  rw [upwindInterfaceFlux_eq_avg_sub_abs_jump un,
    upwindInterfaceFlux_eq_avg_sub_abs_jump (-un), abs_neg]; ring

/-- Non-negativity of the quadratic interface energy jump dissipation for
`upwindInterfaceFlux`. -/
theorem upwindInterfaceFlux_energy_jump_nonneg (un fMinus fPlus : ℝ) :
    0 ≤ upwindInterfaceFlux un fMinus fPlus * fMinus +
      upwindInterfaceFlux (-un) fPlus fMinus * fPlus -
      (un * fMinus ^ 2 / 2 - un * fPlus ^ 2 / 2) := by
  rw [upwindInterfaceFlux_energy_jump_eq]; positivity

end UpwindInterfaceFlux

/-! ### 5. 1D Huynh Radau Correction Polynomials and DG Equivalence -/

section HuynhRadau1D

private lemma eval_one_legendre (n : ℕ) : (Polynomial.jacobiPoly ℝ 0 0 n).eval 1 = 1 := by
  rw [Polynomial.eval_one_jacobiPoly, zero_add, Ring.choose_natCast, Nat.choose_self,
    Nat.cast_one]

private lemma eval_neg_one_legendre (n : ℕ) :
    (Polynomial.jacobiPoly ℝ 0 0 n).eval (-1) = (-1 : ℝ) ^ n := by
  rw [Polynomial.eval_neg_one_jacobiPoly, zero_add, Ring.choose_natCast, Nat.choose_self,
    Nat.cast_one, mul_one]

private lemma natDegree_legendre (n : ℕ) : (Polynomial.jacobiPoly ℝ 0 0 n).natDegree = n :=
  Polynomial.natDegree_jacobiPoly 0 0 n fun k _ ↦ by positivity

private lemma integral_legendre_mul_poly_eq_zero (n : ℕ) {q : ℝ[X]}
    (hq : q.degree < (n : WithBot ℕ)) :
    ∫ x in (-1 : ℝ)..1, (Polynomial.jacobiPoly ℝ 0 0 n).eval x * q.eval x = 0 := by
  have h := Polynomial.integral_jacobiWeight_mul_poly_eq_zero (α := 0) (β := 0)
    (by norm_num) (by norm_num) n hq
  simpa [mul_comm] using h

private lemma poly_mul_integrable (P Q : ℝ[X]) :
    IntervalIntegrable (fun x ↦ P.eval x * Q.eval x) volume (-1) 1 :=
  (P.continuous.mul Q.continuous).intervalIntegrable (-1) 1

private lemma integral_poly_derivative (P : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, P.derivative.eval x = P.eval 1 - P.eval (-1) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ P.hasDerivAt x)
    (P.derivative.continuous.intervalIntegrable (-1) 1)

private lemma integral_const_mul_poly_mul_derivative (c : ℝ) (f : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, (Polynomial.C c * f).eval x * f.derivative.eval x =
      c * f.eval 1 ^ 2 / 2 - c * f.eval (-1) ^ 2 / 2 := by
  have hftc := integral_poly_derivative (Polynomial.C (c / 2) * (f * f))
  have hder : (fun x : ℝ ↦ (Polynomial.C c * f).eval x * f.derivative.eval x) =
      fun x ↦ (Polynomial.C (c / 2) * (f * f)).derivative.eval x := by
    ext x
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
    ring
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at hftc
  rw [hder, hftc]; ring

/-- Huynh's left Radau (`g_DG`) correction polynomial on `[-1, 1]` of order `p`:
`g_{L, p}(X) = -((-1)^p / 2) * (P_p(X) - P_{p+1}(X))`. -/
noncomputable def huynhLeftCorrection (p : ℕ) : Polynomial ℝ :=
  Polynomial.C (-((-1 : ℝ) ^ p / 2)) *
    (Polynomial.jacobiPoly ℝ 0 0 p - Polynomial.jacobiPoly ℝ 0 0 (p + 1))

/-- Huynh's right Radau (`g_DG`) correction polynomial on `[-1, 1]` of order `p`:
`g_{R, p}(X) = (1 / 2) * (P_p(X) + P_{p+1}(X))`. -/
noncomputable def huynhRightCorrection (p : ℕ) : Polynomial ℝ :=
  Polynomial.C (1 / 2 : ℝ) *
    (Polynomial.jacobiPoly ℝ 0 0 p + Polynomial.jacobiPoly ℝ 0 0 (p + 1))

/-- Definitional unfolding of `huynhLeftCorrection`. -/
theorem huynhLeftCorrection_def (p : ℕ) :
    huynhLeftCorrection p = Polynomial.C (-((-1 : ℝ) ^ p / 2)) *
      (Polynomial.jacobiPoly ℝ 0 0 p - Polynomial.jacobiPoly ℝ 0 0 (p + 1)) := by rfl

/-- Definitional unfolding of `huynhRightCorrection`. -/
theorem huynhRightCorrection_def (p : ℕ) :
    huynhRightCorrection p = Polynomial.C (1 / 2 : ℝ) *
      (Polynomial.jacobiPoly ℝ 0 0 p + Polynomial.jacobiPoly ℝ 0 0 (p + 1)) := by rfl

/-- Pointwise reflection symmetry `g_{L, p}(x) = -g_{R, p}(-x)`. -/
theorem eval_huynhLeftCorrection_eq_neg_eval_neg (p : ℕ) (x : ℝ) :
    (huynhLeftCorrection p).eval x = -(huynhRightCorrection p).eval (-x) := by
  rw [huynhLeftCorrection_def, huynhRightCorrection_def, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.jacobiPoly_eval_neg, Polynomial.jacobiPoly_eval_neg, pow_succ]
  ring

/-- Polynomial reflection symmetry
`(huynhRightCorrection p).comp (-X) = -huynhLeftCorrection p`. -/
theorem huynhRightCorrection_comp_neg_X (p : ℕ) :
    (huynhRightCorrection p).comp (-Polynomial.X) = -huynhLeftCorrection p := by
  refine Polynomial.funext fun x ↦ ?_
  rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_neg,
    eval_huynhLeftCorrection_eq_neg_eval_neg, neg_neg]

/-- Right-endpoint evaluation `(huynhRightCorrection p).eval 1 = 1`. -/
@[simp] theorem eval_one_huynhRightCorrection (p : ℕ) : (huynhRightCorrection p).eval 1 = 1 := by
  rw [huynhRightCorrection_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    eval_one_legendre, eval_one_legendre]; norm_num

/-- Left-endpoint vanishing `(huynhRightCorrection p).eval (-1) = 0`. -/
@[simp] theorem eval_neg_one_huynhRightCorrection (p : ℕ) :
    (huynhRightCorrection p).eval (-1) = 0 := by
  rw [huynhRightCorrection_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    eval_neg_one_legendre, eval_neg_one_legendre, pow_succ]; ring

/-- Left-endpoint evaluation `(huynhLeftCorrection p).eval (-1) = -1`. -/
@[simp] theorem eval_neg_one_huynhLeftCorrection (p : ℕ) :
    (huynhLeftCorrection p).eval (-1) = -1 := by
  rw [eval_huynhLeftCorrection_eq_neg_eval_neg, neg_neg, eval_one_huynhRightCorrection]

/-- Right-endpoint vanishing `(huynhLeftCorrection p).eval 1 = 0`. -/
@[simp] theorem eval_one_huynhLeftCorrection (p : ℕ) : (huynhLeftCorrection p).eval 1 = 0 := by
  rw [eval_huynhLeftCorrection_eq_neg_eval_neg, eval_neg_one_huynhRightCorrection, neg_zero]

/-- Outward-normal Kronecker-delta boundary identities on `[-1, 1]` with `n_L = -1` and
`n_R = 1`. -/
theorem normal_cardinal_huynhCorrection (p : ℕ) :
    (-1 : ℝ) * (huynhLeftCorrection p).eval (-1) = 1 ∧
      (1 : ℝ) * (huynhLeftCorrection p).eval 1 = 0 ∧
      (-1 : ℝ) * (huynhRightCorrection p).eval (-1) = 0 ∧
      (1 : ℝ) * (huynhRightCorrection p).eval 1 = 1 := by simp

/-- Real roots of `huynhLeftCorrection p` are precisely the `p + 1` flipped Legendre–Gauss–Radau
nodes `Quadrature.flgrNode (p + 1) j` in `(-1, 1]`. -/
theorem eval_huynhLeftCorrection_eq_zero_iff (p : ℕ) (x : ℝ) :
    (huynhLeftCorrection p).eval x = 0 ↔
      ∃ j : Fin (p + 1), x = Quadrature.flgrNode (p + 1) j := by
  have hc : -((-1 : ℝ) ^ p / 2) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (pow_ne_zero p (by norm_num)) two_ne_zero)
  rw [huynhLeftCorrection_def, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero,
    or_iff_right hc, ← neg_eq_zero,
    show -(Polynomial.jacobiPoly ℝ 0 0 p - Polynomial.jacobiPoly ℝ 0 0 (p + 1)).eval x =
      (Polynomial.jacobiPoly ℝ 0 0 (p + 1) - Polynomial.jacobiPoly ℝ 0 0 p).eval x by
      simp [Polynomial.eval_sub],
    Quadrature.eval_jacobiPoly_sub_prev_eq_zero_iff]

/-- Real roots of `huynhRightCorrection p` are precisely the `p + 1` standard Legendre–Gauss–Radau
nodes `Quadrature.lgrNode (p + 1) j` in `[-1, 1)`. -/
theorem eval_huynhRightCorrection_eq_zero_iff (p : ℕ) (x : ℝ) :
    (huynhRightCorrection p).eval x = 0 ↔
      ∃ j : Fin (p + 1), x = Quadrature.lgrNode (p + 1) j := by
  rw [huynhRightCorrection_def, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero,
    or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0), add_comm,
    Quadrature.eval_jacobiPoly_add_prev_eq_zero_iff]

/-- Exact natural degree `(huynhLeftCorrection p).natDegree = p + 1`. -/
@[simp] theorem natDegree_huynhLeftCorrection (p : ℕ) :
    (huynhLeftCorrection p).natDegree = p + 1 := by
  have hc : -((-1 : ℝ) ^ p / 2) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (pow_ne_zero p (by norm_num)) two_ne_zero)
  rw [huynhLeftCorrection_def, Polynomial.natDegree_C_mul hc,
    Polynomial.natDegree_sub_eq_right_of_natDegree_lt, natDegree_legendre]
  rw [natDegree_legendre, natDegree_legendre]; exact Nat.lt_succ_self p

/-- Exact natural degree `(huynhRightCorrection p).natDegree = p + 1`. -/
@[simp] theorem natDegree_huynhRightCorrection (p : ℕ) :
    (huynhRightCorrection p).natDegree = p + 1 := by
  rw [huynhRightCorrection_def, Polynomial.natDegree_C_mul (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Polynomial.natDegree_add_eq_right_of_natDegree_lt, natDegree_legendre]
  rw [natDegree_legendre, natDegree_legendre]; exact Nat.lt_succ_self p

/-- Nonvanishing of `huynhLeftCorrection p`. -/
theorem huynhLeftCorrection_ne_zero (p : ℕ) : huynhLeftCorrection p ≠ 0 := fun h0 ↦
  Nat.succ_ne_zero p (by simpa [h0] using (natDegree_huynhLeftCorrection p).symm)

/-- Nonvanishing of `huynhRightCorrection p`. -/
theorem huynhRightCorrection_ne_zero (p : ℕ) : huynhRightCorrection p ≠ 0 := fun h0 ↦
  Nat.succ_ne_zero p (by simpa [h0] using (natDegree_huynhRightCorrection p).symm)

/-- Exact `WithBot ℕ` degree `(huynhLeftCorrection p).degree = p + 1`. -/
theorem degree_huynhLeftCorrection (p : ℕ) :
    (huynhLeftCorrection p).degree = ((p + 1 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (huynhLeftCorrection_ne_zero p),
    natDegree_huynhLeftCorrection]

/-- Exact `WithBot ℕ` degree `(huynhRightCorrection p).degree = p + 1`. -/
theorem degree_huynhRightCorrection (p : ℕ) :
    (huynhRightCorrection p).degree = ((p + 1 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (huynhRightCorrection_ne_zero p),
    natDegree_huynhRightCorrection]

/-- Orthogonality of `huynhLeftCorrection p` on `[-1, 1]` against every polynomial `q` of degree
strictly less than `p`. -/
theorem integral_huynhLeftCorrection_mul_eq_zero (p : ℕ) {q : Polynomial ℝ}
    (hq : q.degree < (p : WithBot ℕ)) :
    ∫ x in (-1 : ℝ)..1, (huynhLeftCorrection p).eval x * q.eval x = 0 := by
  have hq1 : q.degree < ((p + 1 : ℕ) : WithBot ℕ) :=
    hq.trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self p))
  have hsplit : (fun x : ℝ ↦ (huynhLeftCorrection p).eval x * q.eval x) =
      fun x ↦ (-((-1 : ℝ) ^ p / 2)) * ((Polynomial.jacobiPoly ℝ 0 0 p).eval x * q.eval x -
        (Polynomial.jacobiPoly ℝ 0 0 (p + 1)).eval x * q.eval x) := by
    ext x
    simp only [huynhLeftCorrection_def, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub]
    ring
  rw [hsplit, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (poly_mul_integrable _ _) (poly_mul_integrable _ _),
    integral_legendre_mul_poly_eq_zero p hq, integral_legendre_mul_poly_eq_zero (p + 1) hq1,
    sub_zero, mul_zero]

/-- Orthogonality of `huynhRightCorrection p` on `[-1, 1]` against every polynomial `q` of degree
strictly less than `p`. -/
theorem integral_huynhRightCorrection_mul_eq_zero (p : ℕ) {q : Polynomial ℝ}
    (hq : q.degree < (p : WithBot ℕ)) :
    ∫ x in (-1 : ℝ)..1, (huynhRightCorrection p).eval x * q.eval x = 0 := by
  have hq1 : q.degree < ((p + 1 : ℕ) : WithBot ℕ) :=
    hq.trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self p))
  have hsplit : (fun x : ℝ ↦ (huynhRightCorrection p).eval x * q.eval x) =
      fun x ↦ (1 / 2 : ℝ) * ((Polynomial.jacobiPoly ℝ 0 0 p).eval x * q.eval x +
        (Polynomial.jacobiPoly ℝ 0 0 (p + 1)).eval x * q.eval x) := by
    ext x
    simp only [huynhRightCorrection_def, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add]
    ring
  rw [hsplit, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (poly_mul_integrable _ _) (poly_mul_integrable _ _),
    integral_legendre_mul_poly_eq_zero p hq, integral_legendre_mul_poly_eq_zero (p + 1) hq1,
    add_zero, mul_zero]

/-- 1D Huynh reconstructed polynomial flux on `[-1, 1]` of order `p` from a polynomial
discontinuous flux `FD` and outward-normal interface fluxes `FIL` (at `-1`, normal `-1`) and `FIR`
(at `+1`, normal `+1`). -/
noncomputable def correctedPolyFlux1D (p : ℕ) (FD : Polynomial ℝ) (FIL FIR : ℝ) : Polynomial ℝ :=
  FD + Polynomial.C (FIL - (-FD.eval (-1))) * huynhLeftCorrection p +
    Polynomial.C (FIR - FD.eval 1) * huynhRightCorrection p

/-- Definitional unfolding of `correctedPolyFlux1D`. -/
theorem correctedPolyFlux1D_def (p : ℕ) (FD : Polynomial ℝ) (FIL FIR : ℝ) :
    correctedPolyFlux1D p FD FIL FIR =
      FD + Polynomial.C (FIL - (-FD.eval (-1))) * huynhLeftCorrection p +
        Polynomial.C (FIR - FD.eval 1) * huynhRightCorrection p := by rfl

/-- Right-endpoint evaluation `(correctedPolyFlux1D p FD FIL FIR).eval 1 = FIR`. -/
@[simp] theorem eval_one_correctedPolyFlux1D (p : ℕ) (FD : Polynomial ℝ) (FIL FIR : ℝ) :
    (correctedPolyFlux1D p FD FIL FIR).eval 1 = FIR := by simp [correctedPolyFlux1D_def]

/-- Left-endpoint evaluation `(correctedPolyFlux1D p FD FIL FIR).eval (-1) = -FIL`. -/
@[simp] theorem eval_neg_one_correctedPolyFlux1D (p : ℕ) (FD : Polynomial ℝ) (FIL FIR : ℝ) :
    (correctedPolyFlux1D p FD FIL FIR).eval (-1) = -FIL := by simp [correctedPolyFlux1D_def]

/-- Consistency of `correctedPolyFlux1D`: when `FIL = -FD.eval (-1)` and `FIR = FD.eval 1`, the
reconstructed polynomial flux equals `FD`. -/
@[simp] theorem correctedPolyFlux1D_consistent (p : ℕ) (FD : Polynomial ℝ) :
    correctedPolyFlux1D p FD (-FD.eval (-1)) (FD.eval 1) = FD := by simp [correctedPolyFlux1D_def]

/-- Degree bound for `correctedPolyFlux1D`: if `FD.degree ≤ p + 1`, then
`(correctedPolyFlux1D p FD FIL FIR).degree ≤ p + 1`. -/
theorem degree_correctedPolyFlux1D_le (p : ℕ) {FD : Polynomial ℝ}
    (hFD : FD.degree ≤ ((p + 1 : ℕ) : WithBot ℕ)) (FIL FIR : ℝ) :
    (correctedPolyFlux1D p FD FIL FIR).degree ≤ ((p + 1 : ℕ) : WithBot ℕ) := by
  rw [← Polynomial.natDegree_le_iff_degree_le] at hFD ⊢
  rw [correctedPolyFlux1D_def]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le hFD ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_huynhLeftCorrection p).le
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_huynhRightCorrection p).le

/-- Natural-degree bound for the derivative of `correctedPolyFlux1D`: if `FD.natDegree ≤ p + 1`,
then `(correctedPolyFlux1D p FD FIL FIR).derivative.natDegree ≤ p`. -/
theorem natDegree_derivative_correctedPolyFlux1D_le (p : ℕ) {FD : Polynomial ℝ}
    (hFD : FD.natDegree ≤ p + 1) (FIL FIR : ℝ) :
    (correctedPolyFlux1D p FD FIL FIR).derivative.natDegree ≤ p := by
  have hfc : (correctedPolyFlux1D p FD FIL FIR).natDegree ≤ p + 1 :=
    Polynomial.natDegree_le_iff_degree_le.mpr
      (degree_correctedPolyFlux1D_le p (Polynomial.natDegree_le_iff_degree_le.mp hFD) FIL FIR)
  exact (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_iff_le_add.mpr hfc)

/-- Degree bound for the derivative of `correctedPolyFlux1D`: if `FD.degree ≤ p + 1`, then
`(correctedPolyFlux1D p FD FIL FIR).derivative.degree ≤ p`. -/
theorem degree_derivative_correctedPolyFlux1D_le (p : ℕ) {FD : Polynomial ℝ}
    (hFD : FD.degree ≤ ((p + 1 : ℕ) : WithBot ℕ)) (FIL FIR : ℝ) :
    (correctedPolyFlux1D p FD FIL FIR).derivative.degree ≤ (p : WithBot ℕ) :=
  Polynomial.natDegree_le_iff_degree_le.mp
    (natDegree_derivative_correctedPolyFlux1D_le p
      (Polynomial.natDegree_le_iff_degree_le.mpr hFD) FIL FIR)

/-- Exact element-integral conservation on `[-1, 1]`:
`∫_{-1}^1 (correctedPolyFlux1D p FD FIL FIR)'(x) dx = FIR + FIL`. -/
theorem integral_deriv_correctedPolyFlux1D (p : ℕ) (FD : Polynomial ℝ) (FIL FIR : ℝ) :
    ∫ x in (-1 : ℝ)..1, (correctedPolyFlux1D p FD FIL FIR).derivative.eval x = FIR + FIL := by
  rw [integral_poly_derivative, eval_one_correctedPolyFlux1D, eval_neg_one_correctedPolyFlux1D,
    sub_neg_eq_add]

private lemma degree_derivative_lt_of_natDegree_le {p : ℕ} {v : Polynomial ℝ}
    (hv : v.natDegree ≤ p) : v.derivative.degree < (p : WithBot ℕ) := by
  by_cases h0 : v.derivative = 0
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe p
  · have hvpos : 0 < v.natDegree := Nat.pos_of_ne_zero fun hnd ↦
      h0 (Polynomial.derivative_of_natDegree_zero hnd)
    rw [Polynomial.degree_eq_natDegree h0]
    exact WithBot.coe_lt_coe.mpr ((Polynomial.natDegree_derivative_lt hvpos.ne').trans_le hv)

/-- **Huynh's Discontinuous Galerkin Equivalence Theorem**: for every order `p : ℕ`, every
discontinuous polynomial flux `FD : Polynomial ℝ`, all interface fluxes `FIL FIR : ℝ`, and every
test polynomial `v : Polynomial ℝ` with `v.natDegree ≤ p`, testing `(F_p^C)'` against `v` on
`[-1, 1]` equals the weak nodal DG form `-∫_{-1}^1 FD(x) v'(x) dx + FIR * v(1) + FIL * v(-1)`. -/
theorem integral_deriv_correctedPolyFlux1D_mul_eq_dgWeakForm (p : ℕ)
    (FD : Polynomial ℝ) (FIL FIR : ℝ) {v : Polynomial ℝ} (hv : v.natDegree ≤ p) :
    ∫ x in (-1 : ℝ)..1, (correctedPolyFlux1D p FD FIL FIR).derivative.eval x * v.eval x =
      -(∫ x in (-1 : ℝ)..1, FD.eval x * v.derivative.eval x) +
        FIR * v.eval 1 + FIL * v.eval (-1) := by
  set FC := correctedPolyFlux1D p FD FIL FIR
  have hprod := integral_poly_derivative (FC * v)
  simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    eval_one_correctedPolyFlux1D, eval_neg_one_correctedPolyFlux1D, FC] at hprod
  set fc := correctedPolyFlux1D p FD FIL FIR
  rw [intervalIntegral.integral_add (poly_mul_integrable fc.derivative v)
    (poly_mul_integrable fc v.derivative)] at hprod
  have hvdeg : v.derivative.degree < (p : WithBot ℕ) := degree_derivative_lt_of_natDegree_le hv
  have hvol : ∫ x in (-1 : ℝ)..1, fc.eval x * v.derivative.eval x =
      ∫ x in (-1 : ℝ)..1, FD.eval x * v.derivative.eval x := by
    have hexp : (fun x : ℝ ↦ fc.eval x * v.derivative.eval x) =
        fun x ↦ (FD.eval x * v.derivative.eval x +
            (FIL + FD.eval (-1)) * ((huynhLeftCorrection p).eval x * v.derivative.eval x)) +
          (FIR - FD.eval 1) * ((huynhRightCorrection p).eval x * v.derivative.eval x) := by
      ext x
      simp only [fc, correctedPolyFlux1D_def, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C]
      ring
    have hiFD := poly_mul_integrable FD v.derivative
    have hiL := (poly_mul_integrable (huynhLeftCorrection p) v.derivative).const_mul
      (FIL + FD.eval (-1))
    have hiR := (poly_mul_integrable (huynhRightCorrection p) v.derivative).const_mul
      (FIR - FD.eval 1)
    rw [hexp, intervalIntegral.integral_add (hiFD.add hiL) hiR,
      intervalIntegral.integral_add hiFD hiL, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_huynhLeftCorrection_mul_eq_zero p hvdeg,
      integral_huynhRightCorrection_mul_eq_zero p hvdeg, mul_zero, mul_zero, add_zero, add_zero]
  rw [hvol] at hprod; linarith

/-- `WithBot ℕ`-degree formulation of Huynh's Discontinuous Galerkin Equivalence Theorem for every
test polynomial `v : Polynomial ℝ` satisfying `v.degree ≤ p`. -/
theorem integral_deriv_correctedPolyFlux1D_mul_eq_dgWeakForm_of_degree_le (p : ℕ)
    (FD : Polynomial ℝ) (FIL FIR : ℝ) {v : Polynomial ℝ} (hv : v.degree ≤ (p : WithBot ℕ)) :
    ∫ x in (-1 : ℝ)..1, (correctedPolyFlux1D p FD FIL FIR).derivative.eval x * v.eval x =
      -(∫ x in (-1 : ℝ)..1, FD.eval x * v.derivative.eval x) +
        FIR * v.eval 1 + FIL * v.eval (-1) :=
  integral_deriv_correctedPolyFlux1D_mul_eq_dgWeakForm p FD FIL FIR
    (Polynomial.natDegree_le_iff_degree_le.mpr hv)

/-- 1D periodic-interface upwind $L^2$ jump dissipation for Huynh flux reconstruction: for any
`f : Polynomial ℝ` with `f.natDegree ≤ p` and advection speed `c : ℝ`, testing the reconstructed
advection flux derivative against `f` with periodic upwind interface coupling yields
`|c| * (f.eval 1 - f.eval (-1)) ^ 2 / 2`. -/
theorem integral_deriv_correctedPolyFlux1D_upwind_periodic (p : ℕ) (c : ℝ)
    {f : Polynomial ℝ} (hf : f.natDegree ≤ p) :
    ∫ x in (-1 : ℝ)..1,
      (correctedPolyFlux1D p (Polynomial.C c * f)
        (upwindInterfaceFlux (-c) (f.eval (-1)) (f.eval 1))
        (upwindInterfaceFlux c (f.eval 1) (f.eval (-1)))).derivative.eval x * f.eval x =
      |c| * (f.eval 1 - f.eval (-1)) ^ 2 / 2 := by
  rw [integral_deriv_correctedPolyFlux1D_mul_eq_dgWeakForm p _ _ _ hf,
    integral_const_mul_poly_mul_derivative]
  have hj := upwindInterfaceFlux_energy_jump_eq c (f.eval 1) (f.eval (-1))
  linarith [show (f.eval (-1) - f.eval 1) ^ 2 = (f.eval 1 - f.eval (-1)) ^ 2 by ring]

/-- Homogeneous-inflow 1D upwind $L^2$ dissipation for Huynh flux reconstruction: with zero
exterior inflow data at both endpoints, testing the reconstructed advection flux derivative
against `f` yields `|c| * (f.eval 1 ^ 2 + f.eval (-1) ^ 2) / 2`. -/
theorem integral_deriv_correctedPolyFlux1D_upwind_zeroInflow (p : ℕ) (c : ℝ)
    {f : Polynomial ℝ} (hf : f.natDegree ≤ p) :
    ∫ x in (-1 : ℝ)..1,
      (correctedPolyFlux1D p (Polynomial.C c * f)
        (upwindInterfaceFlux (-c) (f.eval (-1)) 0)
        (upwindInterfaceFlux c (f.eval 1) 0)).derivative.eval x * f.eval x =
      |c| * (f.eval 1 ^ 2 + f.eval (-1) ^ 2) / 2 := by
  rw [integral_deriv_correctedPolyFlux1D_mul_eq_dgWeakForm p _ _ _ hf,
    integral_const_mul_poly_mul_derivative, upwindInterfaceFlux_eq_avg_sub_abs_jump (-c),
    upwindInterfaceFlux_eq_avg_sub_abs_jump c, abs_neg]
  ring

end HuynhRadau1D

/-! ### 6. Concrete Low-Order Forms, Multidimensional Instantiation, and Sharpness Witnesses -/

section WitnessesAndSharpness

/-- Closed form of the degree-`0` left Huynh correction polynomial:
`huynhLeftCorrection 0 = (1 / 2) * (X - 1)`. -/
theorem huynhLeftCorrection_zero :
    huynhLeftCorrection 0 = Polynomial.C (1 / 2 : ℝ) * (Polynomial.X - 1) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [huynhLeftCorrection_def, Polynomial.jacobiPoly_zero, Polynomial.jacobiPoly_one]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]; ring

/-- Closed form of the degree-`0` right Huynh correction polynomial:
`huynhRightCorrection 0 = (1 / 2) * (X + 1)`. -/
theorem huynhRightCorrection_zero :
    huynhRightCorrection 0 = Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [huynhRightCorrection_def, Polynomial.jacobiPoly_zero, Polynomial.jacobiPoly_one]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]; ring

private lemma legendre_two_eq :
    Polynomial.jacobiPoly ℝ 0 0 2 =
      Polynomial.C (3 / 2 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (1 / 2 : ℝ) := by
  have h := Quadrature.jacobiPoly_zero_zero_sub_prev 1
  rw [Polynomial.jacobiPoly_one, Polynomial.jacobiPoly_one] at h
  refine Polynomial.funext fun x ↦ ?_
  have hx := congrArg (Polynomial.eval x) h
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] at hx ⊢
  linarith

/-- Closed form of the degree-`1` left Huynh correction polynomial:
`huynhLeftCorrection 1 = -(3 / 4) * X ^ 2 + (1 / 2) * X + 1 / 4`. -/
theorem huynhLeftCorrection_one :
    huynhLeftCorrection 1 =
      Polynomial.C (-(3 / 4 : ℝ)) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 4 : ℝ) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [huynhLeftCorrection_def, Polynomial.jacobiPoly_one, legendre_two_eq]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]; ring

/-- Closed form of the degree-`1` right Huynh correction polynomial:
`huynhRightCorrection 1 = (3 / 4) * X ^ 2 + (1 / 2) * X - 1 / 4`. -/
theorem huynhRightCorrection_one :
    huynhRightCorrection 1 =
      Polynomial.C (3 / 4 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 2 : ℝ) * Polynomial.X - Polynomial.C (1 / 4 : ℝ) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [huynhRightCorrection_def, Polynomial.jacobiPoly_one, legendre_two_eq]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]; ring

/-- Genuine instantiation of `IsNormalCardinalCorrection` on `EuclideanSpace ℝ (Fin 1)` for every
polynomial order `p : ℕ` by lifting `huynhLeftCorrection p` (at `-1` with outward normal `-1`) and
`huynhRightCorrection p` (at `+1` with outward normal `+1`) over `Fin 2`. -/
theorem isNormalCardinalCorrection_huynh1D (p : ℕ) :
    IsNormalCardinalCorrection
      (fun i : Fin 2 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ if i = 0 then (-1 : ℝ) else 1))
      (fun i : Fin 2 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ if i = 0 then (-1 : ℝ) else 1))
      (fun j x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦
        if j = 0 then (huynhLeftCorrection p).eval (x.ofLp 0)
        else (huynhRightCorrection p).eval (x.ofLp 0))) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [PiLp.inner_apply]; fin_cases i <;> simp
  · rw [PiLp.inner_apply]; fin_cases i <;> fin_cases j <;> simp_all

/-- General-`p` degree-`(p + 1)` sharpness of Huynh's DG Equivalence Theorem: for every `p : ℕ`,
taking `FD = 0`, `FIL = 0`, `FIR = 1`, and the Legendre test polynomial `P_{p+1}` of degree
`p + 1`, the FR volume integral vanishes by Legendre orthogonality whereas the DG weak-form
expression equals `1`. -/
theorem integral_deriv_correctedPolyFlux1D_ne_dgWeakForm_jacobiPoly (p : ℕ) :
    ∫ x in (-1 : ℝ)..1,
      (correctedPolyFlux1D p 0 0 1).derivative.eval x *
        (Polynomial.jacobiPoly ℝ 0 0 (p + 1)).eval x ≠
    -(∫ x in (-1 : ℝ)..1,
        (0 : ℝ[X]).eval x * (Polynomial.jacobiPoly ℝ 0 0 (p + 1)).derivative.eval x) +
      (1 : ℝ) * (Polynomial.jacobiPoly ℝ 0 0 (p + 1)).eval 1 +
      (0 : ℝ) * (Polynomial.jacobiPoly ℝ 0 0 (p + 1)).eval (-1) := by
  have hfc : correctedPolyFlux1D p 0 0 1 = huynhRightCorrection p := by
    simp [correctedPolyFlux1D_def]
  have hdeg : (huynhRightCorrection p).derivative.degree < ((p + 1 : ℕ) : WithBot ℕ) :=
    degree_derivative_lt_of_natDegree_le (natDegree_huynhRightCorrection p).le
  have hlhs : ∫ x in (-1 : ℝ)..1,
      (huynhRightCorrection p).derivative.eval x *
        (Polynomial.jacobiPoly ℝ 0 0 (p + 1)).eval x = 0 := by
    have hcomm : (fun x : ℝ ↦ (huynhRightCorrection p).derivative.eval x *
        (Polynomial.jacobiPoly ℝ 0 0 (p + 1)).eval x) =
        fun x ↦ (Polynomial.jacobiPoly ℝ 0 0 (p + 1)).eval x *
          (huynhRightCorrection p).derivative.eval x := by
      ext x; exact mul_comm _ _
    rw [hcomm, integral_legendre_mul_poly_eq_zero (p + 1) hdeg]
  rw [hfc, hlhs, eval_one_legendre]
  simp only [Polynomial.eval_zero, zero_mul, intervalIntegral.integral_zero, neg_zero]
  norm_num

/-- Degree-`(p + 1)` sharpness of Huynh's DG Equivalence Theorem: at `p = 1`, for the quadratic
test polynomial `v = X ^ 2` (`v.natDegree = 2 > 1`) with `FD = 0`, `FIL = 0`, and `FIR = 1`, the
FR volume integral equals `1 / 3` whereas the DG weak-form expression equals `1`. -/
theorem integral_deriv_correctedPolyFlux1D_one_ne_dgWeakForm_sq :
    ∫ x in (-1 : ℝ)..1,
      (correctedPolyFlux1D 1 0 0 1).derivative.eval x * (Polynomial.X ^ 2 : ℝ[X]).eval x ≠
      -(∫ x in (-1 : ℝ)..1, (0 : ℝ[X]).eval x * (Polynomial.X ^ 2 : ℝ[X]).derivative.eval x) +
        (1 : ℝ) * (Polynomial.X ^ 2 : ℝ[X]).eval 1 +
        (0 : ℝ) * (Polynomial.X ^ 2 : ℝ[X]).eval (-1) := by
  have hfc : correctedPolyFlux1D 1 0 0 1 = huynhRightCorrection 1 := by
    simp [correctedPolyFlux1D_def]
  have hder : ∀ x : ℝ, (huynhRightCorrection 1).derivative.eval x = 3 / 2 * x + 1 / 2 :=
    fun x ↦ by
    have hp : huynhRightCorrection 1 =
        Polynomial.C (3 / 4 : ℝ) * (Polynomial.X * Polynomial.X) +
          Polynomial.C (1 / 2 : ℝ) * Polynomial.X - Polynomial.C (1 / 4 : ℝ) := by
      rw [huynhRightCorrection_one, sq]
    rw [hp]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_zero]; ring
  have hanti : ∫ x in (-1 : ℝ)..1,
      (huynhRightCorrection 1).derivative.eval x * (Polynomial.X ^ 2 : ℝ[X]).eval x = 1 / 3 := by
    have hftc := integral_poly_derivative
      (Polynomial.C (3 / 8 : ℝ) * (Polynomial.X * Polynomial.X * Polynomial.X * Polynomial.X) +
        Polynomial.C (1 / 6 : ℝ) * (Polynomial.X * Polynomial.X * Polynomial.X))
    have heq : (fun x : ℝ ↦
        (huynhRightCorrection 1).derivative.eval x * (Polynomial.X ^ 2 : ℝ[X]).eval x) =
        fun x ↦ (Polynomial.C (3 / 8 : ℝ) *
            (Polynomial.X * Polynomial.X * Polynomial.X * Polynomial.X) +
          Polynomial.C (1 / 6 : ℝ) *
            (Polynomial.X * Polynomial.X * Polynomial.X)).derivative.eval x := by
      ext x; rw [hder x]
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
        Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero]; ring
    rw [heq, hftc]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    norm_num
  rw [hfc, hanti]
  simp only [Polynomial.eval_zero, zero_mul, intervalIntegral.integral_zero, neg_zero,
    Polynomial.eval_pow, Polynomial.eval_X]; norm_num

end WitnessesAndSharpness

end PaperLib.NumericalAnalysis.FluxReconstruction
