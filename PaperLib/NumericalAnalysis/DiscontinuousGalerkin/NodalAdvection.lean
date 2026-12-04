module

public import PaperLib.NumericalAnalysis.FiniteDifference.StreamVorticity
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nodal Discontinuous Galerkin Discretization of Planar Advection

Mathematical infrastructure for nodal discontinuous Galerkin (DG) discretizations
of two-dimensional scalar advection on tensor-product rectangular elements using Gauss–Lobatto–
Legendre (GLL) quadrature and local Lax–Friedrichs numerical fluxes.

## Main declarations

* **Affine reference mappings and physical GLL nodes**: `affineFromUnit`, `affineFromRef`,
  `gllPhysNodes`, `gllRefWeights`, with strict monotonicity (`strictMono_gllPhysNodes`),
  injectivity (`injective_gllPhysNodes`), endpoint interpolation (`gllPhysNodes_zero`,
  `gllPhysNodes_last`), strict weight positivity (`gllRefWeights_pos`), and weight normalization
  (`sum_gllRefWeights`).
* **Tensor-product 2D Lagrange nodal basis and expansion**: `tensorLagrange2D`,
  `nodalExpansion2D`, with cardinal Kronecker-delta property (`tensorLagrange2D_node`), partition
  of unity (`sum_tensorLagrange2D`), nodal evaluation (`nodalExpansion2D_node`), and linearity.
* **1D and 2D GLL mass, differentiation, and stiffness matrices**: `massMatrix1D`, `massMatrix2D`,
  `refMassMatrix2D`, `diffMatrix1D`, `diffMatrix2DX`, `diffMatrix2DY`, `stiffnessMatrix2DX`,
  `stiffnessMatrix2DY`, with symmetry (`isSymm_massMatrix1D`, `isSymm_massMatrix2D`), positive
  definiteness (`posDef_massMatrix1D`, `posDef_massMatrix2D`, `posDef_massMatrix2D_gll`),
  explicit invertibility (`isUnit_det_massMatrix2D`, `isUnit_det_massMatrix2D_gll`), and zero
  row-sum property of `diffMatrix1D` (`sum_diffMatrix1D_row`).
* **Local Lax–Friedrichs numerical flux and inflow boundary**: `inflowBoundary`,
  `laxFriedrichsWaveSpeed`, `laxFriedrichsFlux`, with consistency (`laxFriedrichsFlux_consistent`),
  free-exit recovery (`laxFriedrichsFlux_freeExit`), normal flux conservation
  (`laxFriedrichsFlux_normal_conservative`), affine interior/exterior normal splitting
  (`laxFriedrichsFlux_normal_affine_split`), and exact upwinding on outflow and inflow faces
  (`laxFriedrichsFlux_normal_upwind_outflow`, `laxFriedrichsFlux_normal_upwind_inflow`).
* **Conservative/convective advection equivalence and rectangular integration by parts**:
  `conservativeAdvection_eq_convective_of_divFree`, `rect_advection_ibp_of_divFree`.
* **Non-vacuity and non-tautology witnesses**: explicit nontrivial witnesses for `inflowBoundary`,
  `laxFriedrichsFlux`, and `massMatrix2D` on `Fin 2 × Fin 2` (`N = 1`).
-/

@[expose] public section

open scoped Polynomial Kronecker

namespace NumericalAnalysis.DiscontinuousGalerkin

/-! ### Affine reference mappings and physical Gauss–Lobatto–Legendre nodes -/

section AffineGLL

/-- Affine mapping from the unit reference interval `[0, 1]` to `[a, b]`:
`ξ ↦ a + (b - a) * ξ`. -/
def affineFromUnit (a b ξ : ℝ) : ℝ := a + (b - a) * ξ

theorem affineFromUnit_def (a b : ℝ) :
    affineFromUnit a b = fun ξ ↦ a + (b - a) * ξ := rfl

@[grind =]
theorem affineFromUnit_apply (a b ξ : ℝ) :
    affineFromUnit a b ξ = a + (b - a) * ξ := rfl

/-- `affineFromUnit a b` maps `0` to `a`. -/
@[simp, grind =]
theorem affineFromUnit_zero (a b : ℝ) : affineFromUnit a b 0 = a := by
  simp [affineFromUnit_apply]

/-- `affineFromUnit a b` maps `1` to `b`. -/
@[simp, grind =]
theorem affineFromUnit_one (a b : ℝ) : affineFromUnit a b 1 = b := by
  simp [affineFromUnit_apply]

/-- For `a < b`, `affineFromUnit a b` is strictly increasing. -/
theorem strictMono_affineFromUnit {a b : ℝ} (hab : a < b) :
    StrictMono (affineFromUnit a b) := fun _ _ h ↦ by
  have hpos : 0 < b - a := sub_pos.mpr hab
  simp only [affineFromUnit_apply]
  nlinarith

/-- For `a < b`, `affineFromUnit a b` is injective. -/
theorem injective_affineFromUnit {a b : ℝ} (hab : a < b) :
    Function.Injective (affineFromUnit a b) :=
  (strictMono_affineFromUnit hab).injective

/-- For `a ≤ b` and `ξ ∈ [0, 1]`, `affineFromUnit a b ξ ∈ [a, b]`. -/
theorem affineFromUnit_mem_Icc {a b ξ : ℝ} (hab : a ≤ b) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    affineFromUnit a b ξ ∈ Set.Icc a b := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  simp only [affineFromUnit_apply, Set.mem_Icc]
  exact ⟨by nlinarith [hξ.1], by nlinarith [hξ.2]⟩

/-- Affine mapping from the symmetric reference interval `[-1, 1]` to `[a, b]`:
`ξ ↦ a + ((1 + ξ) / 2) * (b - a)`. -/
noncomputable def affineFromRef (a b ξ : ℝ) : ℝ := a + ((1 + ξ) / 2) * (b - a)

theorem affineFromRef_def (a b : ℝ) :
    affineFromRef a b = fun ξ ↦ a + ((1 + ξ) / 2) * (b - a) := rfl

@[grind =]
theorem affineFromRef_apply (a b ξ : ℝ) :
    affineFromRef a b ξ = a + ((1 + ξ) / 2) * (b - a) := rfl

/-- `affineFromRef a b` maps `-1` to `a`. -/
@[simp, grind =]
theorem affineFromRef_neg_one (a b : ℝ) : affineFromRef a b (-1) = a := by
  simp [affineFromRef_apply]

/-- `affineFromRef a b` maps `1` to `b`. -/
@[simp, grind =]
theorem affineFromRef_one (a b : ℝ) : affineFromRef a b 1 = b := by
  simp only [affineFromRef_apply]
  ring

/-- `affineFromRef a b` maps `0` to the midpoint `(a + b) / 2`. -/
theorem affineFromRef_zero (a b : ℝ) : affineFromRef a b 0 = (a + b) / 2 := by
  simp only [affineFromRef_apply]
  ring

/-- Relation between `affineFromRef` and `affineFromUnit`:
`affineFromRef a b ξ = affineFromUnit a b ((1 + ξ) / 2)`. -/
theorem affineFromRef_eq_affineFromUnit (a b ξ : ℝ) :
    affineFromRef a b ξ = affineFromUnit a b ((1 + ξ) / 2) := by
  simp only [affineFromRef_apply, affineFromUnit_apply]
  ring

/-- For `a < b`, `affineFromRef a b` is strictly increasing. -/
theorem strictMono_affineFromRef {a b : ℝ} (hab : a < b) :
    StrictMono (affineFromRef a b) := fun _ _ h ↦ by
  have hpos : 0 < b - a := sub_pos.mpr hab
  simp only [affineFromRef_apply]
  nlinarith

/-- For `a < b`, `affineFromRef a b` is injective. -/
theorem injective_affineFromRef {a b : ℝ} (hab : a < b) :
    Function.Injective (affineFromRef a b) :=
  (strictMono_affineFromRef hab).injective

/-- For `a ≤ b` and `ξ ∈ [-1, 1]`, `affineFromRef a b ξ ∈ [a, b]`. -/
theorem affineFromRef_mem_Icc {a b ξ : ℝ} (hab : a ≤ b) (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) :
    affineFromRef a b ξ ∈ Set.Icc a b := by
  rw [affineFromRef_eq_affineFromUnit]
  exact affineFromUnit_mem_Icc hab ⟨by linarith [hξ.1], by linarith [hξ.2]⟩

/-- Physical `(N + 1)`-point Gauss–Lobatto–Legendre (GLL) nodes on `[a, b]`, obtained by mapping
`Quadrature.gaussLobattoUnitNodes N` from `[0, 1]` via `affineFromUnit a b`. -/
noncomputable def gllPhysNodes (a b : ℝ) (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  affineFromUnit a b (Quadrature.gaussLobattoUnitNodes N i)

theorem gllPhysNodes_def (a b : ℝ) (N : ℕ) :
    gllPhysNodes a b N = fun i ↦ affineFromUnit a b (Quadrature.gaussLobattoUnitNodes N i) := rfl

@[grind =]
theorem gllPhysNodes_apply (a b : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    gllPhysNodes a b N i = affineFromUnit a b (Quadrature.gaussLobattoUnitNodes N i) := rfl

/-- Reference `(N + 1)`-point Gauss–Lobatto–Legendre quadrature weights on `[-1, 1]`, scaled by
the Jacobian factor `2` from `Quadrature.gaussLobattoUnitRule N` on `[0, 1]`. -/
noncomputable def gllRefWeights (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  2 * (Quadrature.gaussLobattoUnitRule N).weights i

theorem gllRefWeights_def (N : ℕ) :
    gllRefWeights N = fun i ↦ 2 * (Quadrature.gaussLobattoUnitRule N).weights i := rfl

@[simp, grind =]
theorem gllRefWeights_apply (N : ℕ) (i : Fin (N + 1)) :
    gllRefWeights N i = 2 * (Quadrature.gaussLobattoUnitRule N).weights i := rfl

/-- For `a < b` and `1 ≤ N`, the physical GLL nodes on `[a, b]` are strictly increasing. -/
theorem strictMono_gllPhysNodes {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 1 ≤ N) :
    StrictMono (gllPhysNodes a b N) :=
  (strictMono_affineFromUnit hab).comp (Quadrature.strictMono_gaussLobattoUnitNodes hN)

/-- For `a < b` and every `N : ℕ`, the physical GLL nodes on `[a, b]` are pairwise distinct. -/
theorem injective_gllPhysNodes {a b : ℝ} (hab : a < b) (N : ℕ) :
    Function.Injective (gllPhysNodes a b N) :=
  (injective_affineFromUnit hab).comp (Quadrature.injective_gaussLobattoUnitNodes N)

/-- The initial physical GLL node on `[a, b]` is always the left endpoint `a`. -/
@[simp, grind =]
theorem gllPhysNodes_zero (a b : ℝ) (N : ℕ) : gllPhysNodes a b N 0 = a := by
  rw [gllPhysNodes_apply, Quadrature.gaussLobattoUnitNodes_zero, affineFromUnit_zero]

/-- For `1 ≤ N`, the final physical GLL node on `[a, b]` is the right endpoint `b`. -/
theorem gllPhysNodes_last (a b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    gllPhysNodes a b N (Fin.last N) = b := by
  have hlast : Quadrature.gaussLobattoUnitNodes N (Fin.last N) = 1 := by
    simpa only [Quadrature.gaussLobattoUnitRule_nodes] using
      (Quadrature.isLobatto_gaussLobattoUnitRule hN).2
  rw [gllPhysNodes_apply, hlast, affineFromUnit_one]

/-- For `a ≤ b`, every physical GLL node on `[a, b]` lies in `[a, b]`. -/
theorem gllPhysNodes_mem_Icc {a b : ℝ} (hab : a ≤ b) (N : ℕ) (i : Fin (N + 1)) :
    gllPhysNodes a b N i ∈ Set.Icc a b :=
  affineFromUnit_mem_Icc hab (Quadrature.gaussLobattoUnitNodes_mem_Icc N i)

/-- For `1 ≤ N`, every reference GLL quadrature weight on `[-1, 1]` is strictly positive. -/
theorem gllRefWeights_pos {N : ℕ} (hN : 1 ≤ N) (i : Fin (N + 1)) :
    0 < gllRefWeights N i := by
  rw [gllRefWeights_apply]
  exact mul_pos two_pos (Quadrature.isPositive_gaussLobattoUnitRule hN i)

/-- For `1 ≤ N`, the reference GLL quadrature weights on `[-1, 1]` sum to `2`. -/
theorem sum_gllRefWeights {N : ℕ} (hN : 1 ≤ N) :
    ∑ i : Fin (N + 1), gllRefWeights N i = 2 := by
  simp_rw [gllRefWeights_apply, ← Finset.mul_sum]
  rw [(Quadrature.isExactOfDegree_gaussLobattoUnitRule hN).sum_weights, mul_one]

end AffineGLL

/-! ### Tensor-product 2D Lagrange nodal basis and expansion -/

section TensorLagrange

/-- Tensor-product 2D Lagrange nodal basis function associated with node index
`ij = (i, j) : Fin (Nx + 1) × Fin (Ny + 1)` on 1D node tuples `ξx` and `ξy`:
`ℓ_i(x) * ℓ_j(y)`. -/
noncomputable def tensorLagrange2D {Nx Ny : ℕ} (ξx : Fin (Nx + 1) → ℝ) (ξy : Fin (Ny + 1) → ℝ)
    (ij : Fin (Nx + 1) × Fin (Ny + 1)) (x y : ℝ) : ℝ :=
  (Lagrange.basis Finset.univ ξx ij.1).eval x * (Lagrange.basis Finset.univ ξy ij.2).eval y

theorem tensorLagrange2D_def {Nx Ny : ℕ} (ξx : Fin (Nx + 1) → ℝ) (ξy : Fin (Ny + 1) → ℝ)
    (ij : Fin (Nx + 1) × Fin (Ny + 1)) :
    tensorLagrange2D ξx ξy ij =
      fun x y ↦ (Lagrange.basis Finset.univ ξx ij.1).eval x *
        (Lagrange.basis Finset.univ ξy ij.2).eval y := rfl

@[simp, grind =]
theorem tensorLagrange2D_apply {Nx Ny : ℕ} (ξx : Fin (Nx + 1) → ℝ) (ξy : Fin (Ny + 1) → ℝ)
    (ij : Fin (Nx + 1) × Fin (Ny + 1)) (x y : ℝ) :
    tensorLagrange2D ξx ξy ij x y =
      (Lagrange.basis Finset.univ ξx ij.1).eval x * (Lagrange.basis Finset.univ ξy ij.2).eval y :=
  rfl

/-- Cardinal Kronecker-delta property of the 2D tensor-product Lagrange basis at tensor nodes
`(ξx kl.1, ξy kl.2)` when `ξx` and `ξy` are injective. -/
theorem tensorLagrange2D_node {Nx Ny : ℕ} {ξx : Fin (Nx + 1) → ℝ} {ξy : Fin (Ny + 1) → ℝ}
    (hξx : Function.Injective ξx) (hξy : Function.Injective ξy)
    (ij kl : Fin (Nx + 1) × Fin (Ny + 1)) :
    tensorLagrange2D ξx ξy ij (ξx kl.1) (ξy kl.2) = if ij = kl then 1 else 0 := by
  rw [tensorLagrange2D_apply]
  by_cases h1 : ij.1 = kl.1
  · by_cases h2 : ij.2 = kl.2
    · have heq : ij = kl := Prod.ext h1 h2
      rw [ite_eq_left_iff.mpr fun h ↦ (h heq).elim, h1, h2,
        Lagrange.eval_basis_self hξx.injOn (Finset.mem_univ _),
        Lagrange.eval_basis_self hξy.injOn (Finset.mem_univ _), mul_one]
    · have hne : ij ≠ kl := fun h ↦ h2 (congrArg Prod.snd h)
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
        Lagrange.eval_basis_of_ne h2 (Finset.mem_univ _), mul_zero]
  · have hne : ij ≠ kl := fun h ↦ h1 (congrArg Prod.fst h)
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
      Lagrange.eval_basis_of_ne h1 (Finset.mem_univ _), zero_mul]

/-- Partition of unity for the 2D tensor-product Lagrange basis when `ξx` and `ξy` are injective:
`∑ ij, tensorLagrange2D ξx ξy ij x y = 1`. -/
theorem sum_tensorLagrange2D {Nx Ny : ℕ} {ξx : Fin (Nx + 1) → ℝ} {ξy : Fin (Ny + 1) → ℝ}
    (hξx : Function.Injective ξx) (hξy : Function.Injective ξy) (x y : ℝ) :
    ∑ ij : Fin (Nx + 1) × Fin (Ny + 1), tensorLagrange2D ξx ξy ij x y = 1 := by
  have hx : ∑ i : Fin (Nx + 1), (Lagrange.basis Finset.univ ξx i).eval x = 1 := by
    rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hξx.injOn Finset.univ_nonempty,
      Polynomial.eval_one]
  have hy : ∑ j : Fin (Ny + 1), (Lagrange.basis Finset.univ ξy j).eval y = 1 := by
    rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hξy.injOn Finset.univ_nonempty,
      Polynomial.eval_one]
  rw [Fintype.sum_prod_type]
  simp_rw [tensorLagrange2D_apply, ← Finset.mul_sum, hy, mul_one, hx]

/-- Affine invariance of the 2D tensor-product Lagrange basis under independent coordinate scalings
`τx ↦ x₀ + dx * τx` (`dx ≠ 0`) and `τy ↦ y₀ + dy * τy` (`dy ≠ 0`). -/
theorem tensorLagrange2D_affine {Nx Ny : ℕ} (ξx : Fin (Nx + 1) → ℝ) (ξy : Fin (Ny + 1) → ℝ)
    {x₀ dx y₀ dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (ij : Fin (Nx + 1) × Fin (Ny + 1)) (τx τy : ℝ) :
    tensorLagrange2D (fun i ↦ x₀ + dx * ξx i) (fun j ↦ y₀ + dy * ξy j) ij
        (x₀ + dx * τx) (y₀ + dy * τy) =
      tensorLagrange2D ξx ξy ij τx τy := by
  rw [tensorLagrange2D_apply, tensorLagrange2D_apply,
    Lagrange.eval_basis_affine hdx, Lagrange.eval_basis_affine hdy]

/-- Nodal polynomial expansion on a 2D tensor-product grid:
`∑ ij, c ij * tensorLagrange2D ξx ξy ij x y`. -/
noncomputable def nodalExpansion2D {Nx Ny : ℕ} (ξx : Fin (Nx + 1) → ℝ) (ξy : Fin (Ny + 1) → ℝ)
    (c : Fin (Nx + 1) × Fin (Ny + 1) → ℝ) (x y : ℝ) : ℝ :=
  ∑ ij : Fin (Nx + 1) × Fin (Ny + 1), c ij * tensorLagrange2D ξx ξy ij x y

theorem nodalExpansion2D_def {Nx Ny : ℕ} (ξx : Fin (Nx + 1) → ℝ) (ξy : Fin (Ny + 1) → ℝ)
    (c : Fin (Nx + 1) × Fin (Ny + 1) → ℝ) :
    nodalExpansion2D ξx ξy c =
      fun x y ↦ ∑ ij : Fin (Nx + 1) × Fin (Ny + 1), c ij * tensorLagrange2D ξx ξy ij x y := rfl

@[grind =]
theorem nodalExpansion2D_apply {Nx Ny : ℕ} (ξx : Fin (Nx + 1) → ℝ) (ξy : Fin (Ny + 1) → ℝ)
    (c : Fin (Nx + 1) × Fin (Ny + 1) → ℝ) (x y : ℝ) :
    nodalExpansion2D ξx ξy c x y =
      ∑ ij : Fin (Nx + 1) × Fin (Ny + 1), c ij * tensorLagrange2D ξx ξy ij x y := rfl

/-- Cardinal interpolation property of `nodalExpansion2D`: evaluating at `(ξx kl.1, ξy kl.2)`
recovers the nodal coefficient `c kl` when `ξx` and `ξy` are injective. -/
theorem nodalExpansion2D_node {Nx Ny : ℕ} {ξx : Fin (Nx + 1) → ℝ} {ξy : Fin (Ny + 1) → ℝ}
    (hξx : Function.Injective ξx) (hξy : Function.Injective ξy)
    (c : Fin (Nx + 1) × Fin (Ny + 1) → ℝ) (kl : Fin (Nx + 1) × Fin (Ny + 1)) :
    nodalExpansion2D ξx ξy c (ξx kl.1) (ξy kl.2) = c kl := by
  rw [nodalExpansion2D_apply]
  simp_rw [tensorLagrange2D_node hξx hξy, mul_ite, mul_one, mul_zero]
  simp

/-- The nodal expansion of the zero coefficient vector vanishes identically. -/
@[simp, grind =]
theorem nodalExpansion2D_zero {Nx Ny : ℕ} (ξx : Fin (Nx + 1) → ℝ) (ξy : Fin (Ny + 1) → ℝ)
    (x y : ℝ) : nodalExpansion2D ξx ξy 0 x y = 0 := by
  simp [nodalExpansion2D_apply]

/-- Additivity of `nodalExpansion2D` in the nodal coefficients. -/
theorem nodalExpansion2D_add {Nx Ny : ℕ} (ξx : Fin (Nx + 1) → ℝ) (ξy : Fin (Ny + 1) → ℝ)
    (c₁ c₂ : Fin (Nx + 1) × Fin (Ny + 1) → ℝ) (x y : ℝ) :
    nodalExpansion2D ξx ξy (c₁ + c₂) x y =
      nodalExpansion2D ξx ξy c₁ x y + nodalExpansion2D ξx ξy c₂ x y := by
  simp only [nodalExpansion2D_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `nodalExpansion2D` in the nodal coefficients. -/
theorem nodalExpansion2D_smul {Nx Ny : ℕ} (ξx : Fin (Nx + 1) → ℝ) (ξy : Fin (Ny + 1) → ℝ)
    (α : ℝ) (c : Fin (Nx + 1) × Fin (Ny + 1) → ℝ) (x y : ℝ) :
    nodalExpansion2D ξx ξy (α • c) x y = α * nodalExpansion2D ξx ξy c x y := by
  simp only [nodalExpansion2D_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Constant reproduction of `nodalExpansion2D` when `ξx` and `ξy` are injective. -/
theorem nodalExpansion2D_const {Nx Ny : ℕ} {ξx : Fin (Nx + 1) → ℝ} {ξy : Fin (Ny + 1) → ℝ}
    (hξx : Function.Injective ξx) (hξy : Function.Injective ξy) (a x y : ℝ) :
    nodalExpansion2D ξx ξy (fun _ ↦ a) x y = a := by
  rw [nodalExpansion2D_apply, ← Finset.mul_sum, sum_tensorLagrange2D hξx hξy, mul_one]

end TensorLagrange

/-! ### 1D and 2D GLL mass, differentiation, and stiffness matrices -/

section DGMatrices

/-- Lumped 1D nodal mass matrix `(h / 2) • diag(w)` on a physical interval of length `h` with
reference quadrature weights `w : Fin (N + 1) → ℝ` on `[-1, 1]`. -/
noncomputable def massMatrix1D {N : ℕ} (h : ℝ) (w : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (h / 2) • Matrix.diagonal w

theorem massMatrix1D_def {N : ℕ} (h : ℝ) (w : Fin (N + 1) → ℝ) :
    massMatrix1D h w = (h / 2) • Matrix.diagonal w := rfl

@[simp, grind =]
theorem massMatrix1D_apply {N : ℕ} (h : ℝ) (w : Fin (N + 1) → ℝ) (i j : Fin (N + 1)) :
    massMatrix1D h w i j = if i = j then (h / 2) * w i else 0 := by
  rw [massMatrix1D_def, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `massMatrix1D h w` equals the diagonal matrix with entries `(h / 2) * w i`. -/
theorem massMatrix1D_eq_diagonal {N : ℕ} (h : ℝ) (w : Fin (N + 1) → ℝ) :
    massMatrix1D h w = Matrix.diagonal (fun i ↦ (h / 2) * w i) := by
  ext i j
  simp [massMatrix1D_apply, Matrix.diagonal_apply]

/-- Every 1D lumped mass matrix `massMatrix1D h w` is symmetric. -/
theorem isSymm_massMatrix1D {N : ℕ} (h : ℝ) (w : Fin (N + 1) → ℝ) :
    (massMatrix1D h w).IsSymm := by
  rw [massMatrix1D_eq_diagonal]
  exact Matrix.isSymm_diagonal _

/-- For `0 < h` and strictly positive weights `w`, the 1D lumped mass matrix `massMatrix1D h w`
is symmetric positive definite. -/
theorem posDef_massMatrix1D {N : ℕ} {h : ℝ} {w : Fin (N + 1) → ℝ}
    (hh : 0 < h) (hw : ∀ i, 0 < w i) :
    (massMatrix1D h w).PosDef := by
  rw [massMatrix1D_eq_diagonal, Matrix.posDef_diagonal_iff]
  intro i
  exact mul_pos (half_pos hh) (hw i)

/-- Lumped 2D tensor-product nodal mass matrix `massMatrix1D hx w ⊗ₖ massMatrix1D hy w` on a
rectangular element of side lengths `hx` and `hy`. -/
noncomputable def massMatrix2D {N : ℕ} (hx hy : ℝ) (w : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  Matrix.kroneckerMap (· * ·) (massMatrix1D hx w) (massMatrix1D hy w)

theorem massMatrix2D_def {N : ℕ} (hx hy : ℝ) (w : Fin (N + 1) → ℝ) :
    massMatrix2D hx hy w =
      Matrix.kroneckerMap (· * ·) (massMatrix1D hx w) (massMatrix1D hy w) := rfl

@[simp, grind =]
theorem massMatrix2D_apply {N : ℕ} (hx hy : ℝ) (w : Fin (N + 1) → ℝ)
    (ij kl : Fin (N + 1) × Fin (N + 1)) :
    massMatrix2D hx hy w ij kl =
      if ij = kl then (hx / 2) * (hy / 2) * (w ij.1 * w ij.2) else 0 := by
  rw [massMatrix2D_def, Matrix.kroneckerMap_apply, massMatrix1D_apply, massMatrix1D_apply]
  rcases ij with ⟨i, j⟩
  rcases kl with ⟨k, l⟩
  by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2]
  ring

/-- `massMatrix2D hx hy w` equals the diagonal matrix with entries
`(hx / 2) * (hy / 2) * (w ij.1 * w ij.2)`. -/
theorem massMatrix2D_eq_diagonal {N : ℕ} (hx hy : ℝ) (w : Fin (N + 1) → ℝ) :
    massMatrix2D hx hy w = Matrix.diagonal (fun ij ↦ (hx / 2) * (hy / 2) * (w ij.1 * w ij.2)) := by
  ext ij kl
  simp [massMatrix2D_apply, Matrix.diagonal_apply]

/-- Every 2D lumped mass matrix `massMatrix2D hx hy w` is symmetric. -/
theorem isSymm_massMatrix2D {N : ℕ} (hx hy : ℝ) (w : Fin (N + 1) → ℝ) :
    (massMatrix2D hx hy w).IsSymm := by
  rw [massMatrix2D_eq_diagonal]
  exact Matrix.isSymm_diagonal _

/-- For `0 < hx`, `0 < hy`, and strictly positive weights `w`, the 2D lumped mass matrix
`massMatrix2D hx hy w` is symmetric positive definite. -/
theorem posDef_massMatrix2D {N : ℕ} {hx hy : ℝ} {w : Fin (N + 1) → ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hw : ∀ i, 0 < w i) :
    (massMatrix2D hx hy w).PosDef := by
  rw [massMatrix2D_eq_diagonal, Matrix.posDef_diagonal_iff]
  intro ij
  exact mul_pos (mul_pos (half_pos hhx) (half_pos hhy)) (mul_pos (hw ij.1) (hw ij.2))

/-- Unconditional positive definiteness of the 2D GLL lumped mass matrix for all polynomial orders
`1 ≤ N` and positive element side lengths `0 < hx`, `0 < hy`. -/
theorem posDef_massMatrix2D_gll {N : ℕ} {hx hy : ℝ} (hN : 1 ≤ N) (hhx : 0 < hx) (hhy : 0 < hy) :
    (massMatrix2D hx hy (gllRefWeights N)).PosDef :=
  posDef_massMatrix2D hhx hhy (gllRefWeights_pos hN)

/-- For `0 < hx`, `0 < hy`, and strictly positive weights `w`, the determinant of
`massMatrix2D hx hy w` is strictly positive. -/
theorem det_massMatrix2D_pos {N : ℕ} {hx hy : ℝ} {w : Fin (N + 1) → ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hw : ∀ i, 0 < w i) :
    0 < (massMatrix2D hx hy w).det :=
  (posDef_massMatrix2D hhx hhy hw).det_pos

/-- Explicit invertibility of the 2D lumped mass matrix `massMatrix2D hx hy w` for `0 < hx`,
`0 < hy`, and strictly positive weights `w`. -/
theorem isUnit_det_massMatrix2D {N : ℕ} {hx hy : ℝ} {w : Fin (N + 1) → ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hw : ∀ i, 0 < w i) :
    IsUnit (massMatrix2D hx hy w).det :=
  (det_massMatrix2D_pos hhx hhy hw).ne'.isUnit

/-- Unconditional invertibility of the 2D GLL lumped mass matrix for `1 ≤ N`, `0 < hx`, and
`0 < hy`. -/
theorem isUnit_det_massMatrix2D_gll {N : ℕ} {hx hy : ℝ} (hN : 1 ≤ N) (hhx : 0 < hx) (hhy : 0 < hy) :
    IsUnit (massMatrix2D hx hy (gllRefWeights N)).det :=
  isUnit_det_massMatrix2D hhx hhy (gllRefWeights_pos hN)

/-- Reference 2D lumped mass matrix `diag(w) ⊗ₖ diag(w)` on the reference square `[-1, 1]^2`. -/
def refMassMatrix2D {N : ℕ} (w : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  Matrix.kroneckerMap (· * ·) (Matrix.diagonal w) (Matrix.diagonal w)

theorem refMassMatrix2D_def {N : ℕ} (w : Fin (N + 1) → ℝ) :
    refMassMatrix2D w =
      Matrix.kroneckerMap (· * ·) (Matrix.diagonal w) (Matrix.diagonal w) := rfl

@[simp, grind =]
theorem refMassMatrix2D_apply {N : ℕ} (w : Fin (N + 1) → ℝ) (ij kl : Fin (N + 1) × Fin (N + 1)) :
    refMassMatrix2D w ij kl = if ij = kl then w ij.1 * w ij.2 else 0 := by
  rw [refMassMatrix2D_def, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  rcases ij with ⟨i, j⟩
  rcases kl with ⟨k, l⟩
  by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2]

/-- The physical 2D mass matrix is the Jacobian scaling `((hx / 2) * (hy / 2)) • refMassMatrix2D w`
of the reference mass matrix. -/
theorem massMatrix2D_eq_smul_refMassMatrix2D {N : ℕ} (hx hy : ℝ) (w : Fin (N + 1) → ℝ) :
    massMatrix2D hx hy w = ((hx / 2) * (hy / 2)) • refMassMatrix2D w := by
  ext ij kl
  simp only [massMatrix2D_apply, Matrix.smul_apply, refMassMatrix2D_apply, smul_eq_mul]
  split_ifs <;> ring

/-- 1D nodal Lagrange differentiation matrix `D` with entries `D_{ij} = ℓ'_j(ξ_i)`. -/
noncomputable def diffMatrix1D {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ (Lagrange.basis Finset.univ ξ j).derivative.eval (ξ i)

theorem diffMatrix1D_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    diffMatrix1D ξ = Matrix.of fun i j ↦ (Lagrange.basis Finset.univ ξ j).derivative.eval (ξ i) :=
  rfl

@[simp, grind =]
theorem diffMatrix1D_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (i j : Fin (N + 1)) :
    diffMatrix1D ξ i j = (Lagrange.basis Finset.univ ξ j).derivative.eval (ξ i) := rfl

/-- Zero row-sum identity for `diffMatrix1D`: for pairwise distinct nodes `ξ`, every row of
`diffMatrix1D ξ` sums to `0` (differentiation annihilates constants). -/
theorem sum_diffMatrix1D_row {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (i : Fin (N + 1)) :
    ∑ j : Fin (N + 1), diffMatrix1D ξ i j = 0 := by
  simp_rw [diffMatrix1D_apply]
  rw [← Polynomial.eval_finsetSum, ← map_sum,
    Lagrange.sum_basis hξ.injOn Finset.univ_nonempty, Polynomial.derivative_one,
    Polynomial.eval_zero]

/-- Affine scaling of the 1D differentiation matrix under `k ↦ t₀ + dt * ξ k` (`dt ≠ 0`):
`diffMatrix1D (fun k ↦ t₀ + dt * ξ k) = dt⁻¹ • diffMatrix1D ξ`. -/
theorem diffMatrix1D_affine {N : ℕ} (ξ : Fin (N + 1) → ℝ) {t₀ dt : ℝ} (hdt : dt ≠ 0) :
    diffMatrix1D (fun k ↦ t₀ + dt * ξ k) = dt⁻¹ • diffMatrix1D ξ := by
  ext i j
  simp only [diffMatrix1D_apply, Matrix.smul_apply, smul_eq_mul]
  exact Lagrange.eval_derivative_basis_affine hdt j (ξ i)

/-- 2D horizontal differentiation operator scaled by the transverse Jacobian `hy / 2`:
`(hy / 2) • (diffMatrix1D ξ ⊗ₖ 1)`. -/
noncomputable def diffMatrix2DX {N : ℕ} (hy : ℝ) (ξ : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  (hy / 2) • (diffMatrix1D ξ ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))

theorem diffMatrix2DX_def {N : ℕ} (hy : ℝ) (ξ : Fin (N + 1) → ℝ) :
    diffMatrix2DX hy ξ =
      (hy / 2) • (diffMatrix1D ξ ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) := rfl

@[simp, grind =]
theorem diffMatrix2DX_apply {N : ℕ} (hy : ℝ) (ξ : Fin (N + 1) → ℝ)
    (ij kl : Fin (N + 1) × Fin (N + 1)) :
    diffMatrix2DX hy ξ ij kl =
      if ij.2 = kl.2 then (hy / 2) * diffMatrix1D ξ ij.1 kl.1 else 0 := by
  rw [diffMatrix2DX_def, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> simp

/-- 2D vertical differentiation operator scaled by the transverse Jacobian `hx / 2`:
`(hx / 2) • (1 ⊗ₖ diffMatrix1D ξ)`. -/
noncomputable def diffMatrix2DY {N : ℕ} (hx : ℝ) (ξ : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  (hx / 2) • ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ diffMatrix1D ξ)

theorem diffMatrix2DY_def {N : ℕ} (hx : ℝ) (ξ : Fin (N + 1) → ℝ) :
    diffMatrix2DY hx ξ =
      (hx / 2) • ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ diffMatrix1D ξ) := rfl

@[simp, grind =]
theorem diffMatrix2DY_apply {N : ℕ} (hx : ℝ) (ξ : Fin (N + 1) → ℝ)
    (ij kl : Fin (N + 1) × Fin (N + 1)) :
    diffMatrix2DY hx ξ ij kl =
      if ij.1 = kl.1 then (hx / 2) * diffMatrix1D ξ ij.2 kl.2 else 0 := by
  rw [diffMatrix2DY_def, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> simp

/-- 2D horizontal nodal DG stiffness matrix `refMassMatrix2D w * diffMatrix2DX hy ξ`. -/
noncomputable def stiffnessMatrix2DX {N : ℕ} (hy : ℝ) (w ξ : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  refMassMatrix2D w * diffMatrix2DX hy ξ

theorem stiffnessMatrix2DX_def {N : ℕ} (hy : ℝ) (w ξ : Fin (N + 1) → ℝ) :
    stiffnessMatrix2DX hy w ξ = refMassMatrix2D w * diffMatrix2DX hy ξ := rfl

@[simp, grind =]
theorem stiffnessMatrix2DX_apply {N : ℕ} (hy : ℝ) (w ξ : Fin (N + 1) → ℝ)
    (ij kl : Fin (N + 1) × Fin (N + 1)) :
    stiffnessMatrix2DX hy w ξ ij kl =
      if ij.2 = kl.2 then (hy / 2) * (w ij.1 * w ij.2) * diffMatrix1D ξ ij.1 kl.1 else 0 := by
  rw [stiffnessMatrix2DX_def, Matrix.mul_apply]
  have hsum : ∑ mn : Fin (N + 1) × Fin (N + 1),
      refMassMatrix2D w ij mn * diffMatrix2DX hy ξ mn kl =
      (w ij.1 * w ij.2) * diffMatrix2DX hy ξ ij kl := by
    simp_rw [refMassMatrix2D_apply, ite_mul, zero_mul]
    simp
  rw [hsum, diffMatrix2DX_apply]
  split_ifs <;> ring

/-- 2D vertical nodal DG stiffness matrix `refMassMatrix2D w * diffMatrix2DY hx ξ`. -/
noncomputable def stiffnessMatrix2DY {N : ℕ} (hx : ℝ) (w ξ : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  refMassMatrix2D w * diffMatrix2DY hx ξ

theorem stiffnessMatrix2DY_def {N : ℕ} (hx : ℝ) (w ξ : Fin (N + 1) → ℝ) :
    stiffnessMatrix2DY hx w ξ = refMassMatrix2D w * diffMatrix2DY hx ξ := rfl

@[simp, grind =]
theorem stiffnessMatrix2DY_apply {N : ℕ} (hx : ℝ) (w ξ : Fin (N + 1) → ℝ)
    (ij kl : Fin (N + 1) × Fin (N + 1)) :
    stiffnessMatrix2DY hx w ξ ij kl =
      if ij.1 = kl.1 then (hx / 2) * (w ij.1 * w ij.2) * diffMatrix1D ξ ij.2 kl.2 else 0 := by
  rw [stiffnessMatrix2DY_def, Matrix.mul_apply]
  have hsum : ∑ mn : Fin (N + 1) × Fin (N + 1),
      refMassMatrix2D w ij mn * diffMatrix2DY hx ξ mn kl =
      (w ij.1 * w ij.2) * diffMatrix2DY hx ξ ij kl := by
    simp_rw [refMassMatrix2D_apply, ite_mul, zero_mul]
    simp
  rw [hsum, diffMatrix2DY_apply]
  split_ifs <;> ring

/-- Zero row-sum identity for `stiffnessMatrix2DX` when `ξ` is injective. -/
theorem sum_stiffnessMatrix2DX_row {N : ℕ} (hy : ℝ) (w : Fin (N + 1) → ℝ)
    {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ) (ij : Fin (N + 1) × Fin (N + 1)) :
    ∑ kl : Fin (N + 1) × Fin (N + 1), stiffnessMatrix2DX hy w ξ ij kl = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [stiffnessMatrix2DX_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, sum_diffMatrix1D_row hξ, mul_zero]

/-- Zero row-sum identity for `stiffnessMatrix2DY` when `ξ` is injective. -/
theorem sum_stiffnessMatrix2DY_row {N : ℕ} (hx : ℝ) (w : Fin (N + 1) → ℝ)
    {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ) (ij : Fin (N + 1) × Fin (N + 1)) :
    ∑ kl : Fin (N + 1) × Fin (N + 1), stiffnessMatrix2DY hx w ξ ij kl = 0 := by
  rw [Fintype.sum_prod_type_right]
  simp only [stiffnessMatrix2DY_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, sum_diffMatrix1D_row hξ, mul_zero]

end DGMatrices

/-! ### Local Lax–Friedrichs numerical flux and inflow boundary -/

section LaxFriedrichs

/-- The inflow subset of a boundary `Γ ⊆ ℝ × ℝ` with respect to velocity field `(u, v)` and
outward normal field `(nx, ny)`: points where `u · nx + v · ny < 0`. -/
def inflowBoundary (Γ : Set (ℝ × ℝ)) (u v nx ny : ℝ → ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p ∈ Γ | u p.1 p.2 * nx p.1 p.2 + v p.1 p.2 * ny p.1 p.2 < 0}

theorem inflowBoundary_def (Γ : Set (ℝ × ℝ)) (u v nx ny : ℝ → ℝ → ℝ) :
    inflowBoundary Γ u v nx ny =
      {p ∈ Γ | u p.1 p.2 * nx p.1 p.2 + v p.1 p.2 * ny p.1 p.2 < 0} := rfl

@[simp, grind =]
theorem mem_inflowBoundary_iff (Γ : Set (ℝ × ℝ)) (u v nx ny : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    p ∈ inflowBoundary Γ u v nx ny ↔
      p ∈ Γ ∧ u p.1 p.2 * nx p.1 p.2 + v p.1 p.2 * ny p.1 p.2 < 0 := Iff.rfl

/-- Local Lax–Friedrichs maximum normal wave speed across an element face:
`max |ui * nx + vi * ny| |ue * nx + ve * ny|`. -/
def laxFriedrichsWaveSpeed (ui vi ue ve nx ny : ℝ) : ℝ :=
  max |ui * nx + vi * ny| |ue * nx + ve * ny|

theorem laxFriedrichsWaveSpeed_def (ui vi ue ve nx ny : ℝ) :
    laxFriedrichsWaveSpeed ui vi ue ve nx ny =
      max |ui * nx + vi * ny| |ue * nx + ve * ny| := rfl

@[simp, grind =]
theorem laxFriedrichsWaveSpeed_apply (ui vi ue ve nx ny : ℝ) :
    laxFriedrichsWaveSpeed ui vi ue ve nx ny =
      max |ui * nx + vi * ny| |ue * nx + ve * ny| := rfl

/-- The local Lax–Friedrichs wave speed is nonnegative. -/
theorem laxFriedrichsWaveSpeed_nonneg (ui vi ue ve nx ny : ℝ) :
    0 ≤ laxFriedrichsWaveSpeed ui vi ue ve nx ny :=
  le_max_of_le_left (abs_nonneg _)

/-- Symmetry of the local Lax–Friedrichs wave speed under swapping interior/exterior states and
reversing the face normal. -/
theorem laxFriedrichsWaveSpeed_swap_neg (ui vi ue ve nx ny : ℝ) :
    laxFriedrichsWaveSpeed ue ve ui vi (-nx) (-ny) =
      laxFriedrichsWaveSpeed ui vi ue ve nx ny := by
  simp only [laxFriedrichsWaveSpeed_apply]
  have h1 : ue * -nx + ve * -ny = -(ue * nx + ve * ny) := by ring
  have h2 : ui * -nx + vi * -ny = -(ui * nx + vi * ny) := by ring
  rw [h1, h2, abs_neg, abs_neg, max_comm]

/-- Local Lax–Friedrichs vector numerical flux across an interface with interior state
`(ci, ui, vi)`, exterior state `(ce, ue, ve)`, and outward normal `(nx, ny)`. -/
noncomputable def laxFriedrichsFlux (ci ce ui vi ue ve nx ny : ℝ) : ℝ × ℝ :=
  (((ci * ui + ce * ue) / 2 + (laxFriedrichsWaveSpeed ui vi ue ve nx ny / 2) * nx * (ci - ce)),
   ((ci * vi + ce * ve) / 2 + (laxFriedrichsWaveSpeed ui vi ue ve nx ny / 2) * ny * (ci - ce)))

theorem laxFriedrichsFlux_def (ci ce ui vi ue ve nx ny : ℝ) :
    laxFriedrichsFlux ci ce ui vi ue ve nx ny =
      ((ci * ui + ce * ue) / 2 +
          (laxFriedrichsWaveSpeed ui vi ue ve nx ny / 2) * nx * (ci - ce),
       (ci * vi + ce * ve) / 2 +
          (laxFriedrichsWaveSpeed ui vi ue ve nx ny / 2) * ny * (ci - ce)) := rfl

@[simp, grind =]
theorem laxFriedrichsFlux_fst (ci ce ui vi ue ve nx ny : ℝ) :
    (laxFriedrichsFlux ci ce ui vi ue ve nx ny).1 =
      (ci * ui + ce * ue) / 2 + (laxFriedrichsWaveSpeed ui vi ue ve nx ny / 2) * nx * (ci - ce) :=
  rfl

@[simp, grind =]
theorem laxFriedrichsFlux_snd (ci ce ui vi ue ve nx ny : ℝ) :
    (laxFriedrichsFlux ci ce ui vi ue ve nx ny).2 =
      (ci * vi + ce * ve) / 2 + (laxFriedrichsWaveSpeed ui vi ue ve nx ny / 2) * ny * (ci - ce) :=
  rfl

/-- **Consistency of the local Lax–Friedrichs numerical flux**: when interior and exterior scalar
and velocity states agree, `laxFriedrichsFlux` reduces to the physical advective flux
`(ci * ui, ci * vi)`. -/
theorem laxFriedrichsFlux_consistent {ci ce ui vi ue ve : ℝ}
    (hc : ci = ce) (hu : ui = ue) (hv : vi = ve) (nx ny : ℝ) :
    laxFriedrichsFlux ci ce ui vi ue ve nx ny = (ci * ui, ci * vi) := by
  subst hc; subst hu; subst hv
  ext <;> simp only [laxFriedrichsFlux_fst, laxFriedrichsFlux_snd] <;> ring

/-- **Free-exit recovery**: setting the exterior state equal to the interior state recovers the
physical advective flux `(ci * ui, ci * vi)`. -/
theorem laxFriedrichsFlux_freeExit (ci ui vi nx ny : ℝ) :
    laxFriedrichsFlux ci ci ui vi ui vi nx ny = (ci * ui, ci * vi) :=
  laxFriedrichsFlux_consistent rfl rfl rfl nx ny

/-- **Normal conservation of the local Lax–Friedrichs numerical flux**: the outward normal fluxes
computed from the two sides of an interface with opposite normals `(nx, ny)` and `(-nx, -ny)`
sum to zero. -/
theorem laxFriedrichsFlux_normal_conservative (ci ce ui vi ue ve nx ny : ℝ) :
    let fL := laxFriedrichsFlux ci ce ui vi ue ve nx ny
    let fR := laxFriedrichsFlux ce ci ue ve ui vi (-nx) (-ny)
    (fL.1 * nx + fL.2 * ny) + (fR.1 * (-nx) + fR.2 * (-ny)) = 0 := by
  dsimp only
  simp only [laxFriedrichsFlux_fst, laxFriedrichsFlux_snd, laxFriedrichsWaveSpeed_swap_neg]
  ring

/-- **Affine interior/exterior normal splitting**: for a unit normal `nx^2 + ny^2 = 1`, the normal
component of the local Lax–Friedrichs flux splits cleanly into its linear interior contribution
`((ui·n + μ) / 2) * ci` and exterior contribution `((ue·n - μ) / 2) * ce`. -/
theorem laxFriedrichsFlux_normal_affine_split (ci ce ui vi ue ve nx ny : ℝ)
    (hn : nx ^ 2 + ny ^ 2 = 1) :
    let f := laxFriedrichsFlux ci ce ui vi ue ve nx ny
    let μ := laxFriedrichsWaveSpeed ui vi ue ve nx ny
    f.1 * nx + f.2 * ny =
      ((ui * nx + vi * ny + μ) / 2) * ci + ((ue * nx + ve * ny - μ) / 2) * ce := by
  dsimp only
  simp only [laxFriedrichsFlux_fst, laxFriedrichsFlux_snd]
  linear_combination ((laxFriedrichsWaveSpeed ui vi ue ve nx ny / 2) * (ci - ce)) * hn

/-- **Exact upwinding on outflow faces**: for a continuous velocity `(u, v)` and unit normal
`nx^2 + ny^2 = 1` with `u * nx + v * ny ≥ 0`, the normal Lax–Friedrichs flux equals the interior
upwind flux `(u * nx + v * ny) * ci`. -/
theorem laxFriedrichsFlux_normal_upwind_outflow (ci ce u v nx ny : ℝ)
    (hn : nx ^ 2 + ny ^ 2 = 1) (hout : 0 ≤ u * nx + v * ny) :
    let f := laxFriedrichsFlux ci ce u v u v nx ny
    f.1 * nx + f.2 * ny = (u * nx + v * ny) * ci := by
  dsimp only
  rw [laxFriedrichsFlux_normal_affine_split ci ce u v u v nx ny hn]
  simp only [laxFriedrichsWaveSpeed_apply, max_self, abs_of_nonneg hout]
  ring

/-- **Exact upwinding on inflow faces**: for a continuous velocity `(u, v)` and unit normal
`nx^2 + ny^2 = 1` with `u * nx + v * ny ≤ 0`, the normal Lax–Friedrichs flux equals the exterior
upwind flux `(u * nx + v * ny) * ce`. -/
theorem laxFriedrichsFlux_normal_upwind_inflow (ci ce u v nx ny : ℝ)
    (hn : nx ^ 2 + ny ^ 2 = 1) (hin : u * nx + v * ny ≤ 0) :
    let f := laxFriedrichsFlux ci ce u v u v nx ny
    f.1 * nx + f.2 * ny = (u * nx + v * ny) * ce := by
  dsimp only
  rw [laxFriedrichsFlux_normal_affine_split ci ce u v u v nx ny hn]
  simp only [laxFriedrichsWaveSpeed_apply, max_self, abs_of_nonpos hin]
  ring

end LaxFriedrichs

/-! ### Conservative/convective advection equivalence and rectangular integration by parts -/

section AdvectionIBP

/-- **Equivalence of conservative and convective advection for divergence-free velocity**: if
`u, v, c` have pointwise partial derivatives at `(x, y)` and `curriedDiv2D u v x y = 0`, then
`curriedDiv2D (fun x y ↦ u x y * c x y) (fun x y ↦ v x y * c x y) x y =
curriedConvectiveDeriv2D u v c x y`. -/
theorem conservativeAdvection_eq_convective_of_divFree (u v c : ℝ → ℝ → ℝ) (x y : ℝ)
    {ux vy cx cy : ℝ}
    (hux : HasDerivAt (fun x' ↦ u x' y) ux x)
    (hvy : HasDerivAt (fun y' ↦ v x y') vy y)
    (hcx : HasDerivAt (fun x' ↦ c x' y) cx x)
    (hcy : HasDerivAt (fun y' ↦ c x y') cy y)
    (hdiv : curriedDiv2D u v x y = 0) :
    curriedDiv2D (fun x' y' ↦ u x' y' * c x' y') (fun x' y' ↦ v x' y' * c x' y') x y =
      curriedConvectiveDeriv2D u v c x y := by
  have hux_eq : curriedPartialX u x y = ux := curriedPartialX_eq_of_hasDerivAt hux
  have hvy_eq : curriedPartialY v x y = vy := curriedPartialY_eq_of_hasDerivAt hvy
  have hcx_eq : curriedPartialX c x y = cx := curriedPartialX_eq_of_hasDerivAt hcx
  have hcy_eq : curriedPartialY c x y = cy := curriedPartialY_eq_of_hasDerivAt hcy
  have hdiv_eq : ux + vy = 0 := by
    rw [curriedDiv2D_apply, hux_eq, hvy_eq] at hdiv
    exact hdiv
  have huc : curriedPartialX (fun x' y' ↦ u x' y' * c x' y') x y = ux * c x y + u x y * cx :=
    curriedPartialX_eq_of_hasDerivAt (hux.mul hcx)
  have hvc : curriedPartialY (fun x' y' ↦ v x' y' * c x' y') x y = vy * c x y + v x y * cy :=
    curriedPartialY_eq_of_hasDerivAt (hvy.mul hcy)
  rw [curriedDiv2D_apply, curriedConvectiveDeriv2D_apply, huc, hvc, hcx_eq, hcy_eq]
  linear_combination c x y * hdiv_eq

/-- **Rectangular 2D advection integration by parts**: on `[xa, xb] × [ya, yb]`, for a
divergence-free velocity field `(u, v)` (`dxU + dyV = 0`), a scalar field `c`, and a test
function `φ`, the sum of the convective volume integral and the integrated-by-parts flux volume
integral equals the four-edge boundary flux integral around the rectangle. -/
theorem rect_advection_ibp_of_divFree
    {xa xb ya yb : ℝ}
    {u v c φ dxU dyV dxC dyC dxφ dyφ : ℝ → ℝ → ℝ}
    (hux : ∀ y ∈ Set.uIcc ya yb, ∀ x ∈ Set.uIcc xa xb, HasDerivAt (fun x' ↦ u x' y) (dxU x y) x)
    (hvy : ∀ x ∈ Set.uIcc xa xb, ∀ y ∈ Set.uIcc ya yb, HasDerivAt (fun y' ↦ v x y') (dyV x y) y)
    (hcx : ∀ y ∈ Set.uIcc ya yb, ∀ x ∈ Set.uIcc xa xb, HasDerivAt (fun x' ↦ c x' y) (dxC x y) x)
    (hcy : ∀ x ∈ Set.uIcc xa xb, ∀ y ∈ Set.uIcc ya yb, HasDerivAt (fun y' ↦ c x y') (dyC x y) y)
    (hφx : ∀ y ∈ Set.uIcc ya yb, ∀ x ∈ Set.uIcc xa xb, HasDerivAt (fun x' ↦ φ x' y) (dxφ x y) x)
    (hφy : ∀ x ∈ Set.uIcc xa xb, ∀ y ∈ Set.uIcc ya yb, HasDerivAt (fun y' ↦ φ x y') (dyφ x y) y)
    (hdiv : ∀ x ∈ Set.uIcc xa xb, ∀ y ∈ Set.uIcc ya yb, dxU x y + dyV x y = 0)
    (hFx_int : ∀ y ∈ Set.uIcc ya yb,
      IntervalIntegrable
        (fun x ↦ dxU x y * c x y * φ x y + u x y * dxC x y * φ x y + u x y * c x y * dxφ x y)
        MeasureTheory.volume xa xb)
    (hFy_intx : ∀ y ∈ Set.uIcc ya yb,
      IntervalIntegrable
        (fun x ↦ dyV x y * c x y * φ x y + v x y * dyC x y * φ x y + v x y * c x y * dyφ x y)
        MeasureTheory.volume xa xb)
    (hFy_inty : ∀ x ∈ Set.uIcc xa xb,
      IntervalIntegrable
        (fun y ↦ dyV x y * c x y * φ x y + v x y * dyC x y * φ x y + v x y * c x y * dyφ x y)
        MeasureTheory.volume ya yb)
    (hFx_outer : IntervalIntegrable
      (fun y ↦ ∫ x in xa..xb,
        (dxU x y * c x y * φ x y + u x y * dxC x y * φ x y + u x y * c x y * dxφ x y))
      MeasureTheory.volume ya yb)
    (hFy_outer : IntervalIntegrable
      (fun y ↦ ∫ x in xa..xb,
        (dyV x y * c x y * φ x y + v x y * dyC x y * φ x y + v x y * c x y * dyφ x y))
      MeasureTheory.volume ya yb)
    (hFy_fubini : MeasureTheory.IntegrableOn
      (Function.uncurry fun y x ↦
        dyV x y * c x y * φ x y + v x y * dyC x y * φ x y + v x y * c x y * dyφ x y)
      (Set.uIoc ya yb ×ˢ Set.uIoc xa xb)) :
    ∫ y in ya..yb, ∫ x in xa..xb,
        ((u x y * dxC x y + v x y * dyC x y) * φ x y +
          (u x y * c x y * dxφ x y + v x y * c x y * dyφ x y)) =
      (∫ y in ya..yb, (u xb y * c xb y * φ xb y - u xa y * c xa y * φ xa y)) +
        (∫ x in xa..xb, (v x yb * c x yb * φ x yb - v x ya * c x ya * φ x ya)) := by
  let Fx : ℝ → ℝ → ℝ := fun x y ↦
    dxU x y * c x y * φ x y + u x y * dxC x y * φ x y + u x y * c x y * dxφ x y
  let Fy : ℝ → ℝ → ℝ := fun x y ↦
    dyV x y * c x y * φ x y + v x y * dyC x y * φ x y + v x y * c x y * dyφ x y
  have hpoint : ∀ y ∈ Set.uIcc ya yb, ∀ x ∈ Set.uIcc xa xb,
      ((u x y * dxC x y + v x y * dyC x y) * φ x y +
        (u x y * c x y * dxφ x y + v x y * c x y * dyφ x y)) = Fx x y + Fy x y := by
    intro y hy x hx
    dsimp only [Fx, Fy]
    linear_combination -(c x y * φ x y) * hdiv x hx y hy
  have hinner_split : ∀ y ∈ Set.uIcc ya yb,
      (∫ x in xa..xb,
        ((u x y * dxC x y + v x y * dyC x y) * φ x y +
          (u x y * c x y * dxφ x y + v x y * c x y * dyφ x y))) =
      (∫ x in xa..xb, Fx x y) + (∫ x in xa..xb, Fy x y) := by
    intro y hy
    rw [intervalIntegral.integral_congr fun x hx ↦ hpoint y hy x hx]
    exact intervalIntegral.integral_add (hFx_int y hy) (hFy_intx y hy)
  have houter_split :
      (∫ y in ya..yb, ∫ x in xa..xb,
        ((u x y * dxC x y + v x y * dyC x y) * φ x y +
          (u x y * c x y * dxφ x y + v x y * c x y * dyφ x y))) =
      (∫ y in ya..yb, ∫ x in xa..xb, Fx x y) + (∫ y in ya..yb, ∫ x in xa..xb, Fy x y) := by
    rw [intervalIntegral.integral_congr hinner_split]
    exact intervalIntegral.integral_add hFx_outer hFy_outer
  have hX_edge : (∫ y in ya..yb, ∫ x in xa..xb, Fx x y) =
      ∫ y in ya..yb, (u xb y * c xb y * φ xb y - u xa y * c xa y * φ xa y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ u x y * c x y * φ x y) (f' := fun x ↦ Fx x y) (fun x hx ↦ ?_) (hFx_int y hy)
    have hprod := ((hux y hy x hx).fun_mul (hcx y hy x hx)).fun_mul (hφx y hy x hx)
    have hEq : (dxU x y * c x y + u x y * dxC x y) * φ x y + u x y * c x y * dxφ x y = Fx x y := by
      dsimp only [Fx]; ring
    rwa [hEq] at hprod
  have hY_edge : (∫ y in ya..yb, ∫ x in xa..xb, Fy x y) =
      ∫ x in xa..xb, (v x yb * c x yb * φ x yb - v x ya * c x ya * φ x ya) := by
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap (F := fun y x ↦ Fy x y) hFy_fubini]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y ↦ v x y * c x y * φ x y) (f' := fun y ↦ Fy x y) (fun y hy ↦ ?_) (hFy_inty x hx)
    have hprod := ((hvy x hx y hy).fun_mul (hcy x hx y hy)).fun_mul (hφy x hx y hy)
    have hEq : (dyV x y * c x y + v x y * dyC x y) * φ x y + v x y * c x y * dyφ x y = Fy x y := by
      dsimp only [Fy]; ring
    rwa [hEq] at hprod
  rw [houter_split, hX_edge, hY_edge]

end AdvectionIBP

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive witness for `inflowBoundary`: on the unit square boundary, the left edge point
`(0, 1/2)` with outward normal `(-1, 0)` and constant velocity `(1, 0)` lies in the inflow
boundary. -/
theorem witness_mem_inflowBoundary :
    ((0 : ℝ), (1 / 2 : ℝ)) ∈
      inflowBoundary ({p : ℝ × ℝ | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1})
        (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ -1) (fun _ _ ↦ 0) := by
  simp only [mem_inflowBoundary_iff, Set.mem_ofPred_eq]
  exact ⟨Or.inl trivial, by norm_num⟩

/-- Negative witness for `inflowBoundary`: on the unit square boundary, the right edge point
`(1, 1/2)` with outward normal `(1, 0)` and constant velocity `(1, 0)` does not lie in the inflow
boundary. -/
theorem witness_notMem_inflowBoundary :
    ((1 : ℝ), (1 / 2 : ℝ)) ∉
      inflowBoundary ({p : ℝ × ℝ | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1})
        (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 0) := by
  simp only [mem_inflowBoundary_iff, Set.mem_ofPred_eq, not_and, not_lt]
  intro _
  norm_num

/-- Concrete nontrivial witness for `laxFriedrichsFlux` with distinct interior and exterior
states across an interface with outward normal `(1, 0)`: for `ci = 3`, `ce = 1`, `ui = 2`,
`ue = -1`, `vi = ve = 0`, the wave speed is `2` and the numerical flux evaluates to `(9 / 2, 0)`. -/
theorem witness_laxFriedrichsFlux_jump :
    laxFriedrichsFlux 3 1 2 0 (-1) 0 1 0 = (9 / 2, 0) := by
  ext <;> simp only [laxFriedrichsFlux_fst, laxFriedrichsFlux_snd, laxFriedrichsWaveSpeed_apply] <;>
    norm_num

/-- Concrete nontrivial positive-definiteness and invertibility witness for `massMatrix2D` on
`Fin 2 × Fin 2` (`N = 1`, unit square `hx = hy = 1` with GLL weights). -/
theorem witness_massMatrix2D_gll_one :
    (massMatrix2D 1 1 (gllRefWeights 1)).PosDef ∧
      IsUnit (massMatrix2D 1 1 (gllRefWeights 1)).det :=
  ⟨posDef_massMatrix2D_gll le_rfl one_pos one_pos,
   isUnit_det_massMatrix2D_gll le_rfl one_pos one_pos⟩

end Witnesses

end NumericalAnalysis.DiscontinuousGalerkin
