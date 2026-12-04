module

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.NodalAdvection

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Algebra.Polynomial

/-!
# Interior Gauss–Legendre Spectral-Element Collocation and Exact Diagonal Mass Matrices

Paper-independent mathematical infrastructure for interior Gauss–Legendre (GL) spectral-element
collocation on `[a, b]` and `[ax, bx] × [ay, by_]`: physical GL nodes and quadrature weights,
affine polynomial quadrature exactness up to degree `2 * p + 1`, exact univariate and bivariate
`L^2` orthogonality of Lagrange cardinal nodal bases (yielding an exact diagonal `L^2` Gram matrix
without mass lumping, per Kopriva–Gassner 2010 and Gassner–Kopriva 2011), and diagonal Jacobian-area
collocation moment transfer operators.

## Main declarations

* **Physical Gauss–Legendre nodes and weights on `[a, b]`**: `glPhysNodes`, `glPhysWeights`, with
  strict interiority (`lt_glPhysNodes`, `glPhysNodes_lt`, `glPhysNodes_mem_Ioo`), closed-interval
  containment (`glPhysNodes_mem_Icc`), strict monotonicity (`strictMono_glPhysNodes`), injectivity
  (`injective_glPhysNodes`), strict weight positivity (`glPhysWeights_pos`), and weight sum
  (`sum_glPhysWeights`).
* **Affine polynomial quadrature exactness on `[a, b]`**: `integral_eval_poly_eq_sum_glPhysWeights`
  establishing exactness for all polynomials `P : ℝ[X]` of degree `P.natDegree ≤ 2 * p + 1` and all
  endpoints `a, b : ℝ`.
* **1D interior GL Lagrange cardinal basis and exact `L^2` orthogonality**: `glLagrange1D`, with
  cardinal Kronecker-delta evaluation (`eval_glLagrange1D_node`), partition of unity
  (`sum_eval_glLagrange1D`), degree bound (`natDegree_glLagrange1D_le`), exact `L^2` orthogonality
  (`integral_glLagrange1D_mul`), and weight-integral identity (`integral_glLagrange1D`).
* **2D tensor-product GL Lagrange basis, nodal expansion, and exact diagonal `L^2` Gram matrix**:
  `glTensorLagrange2D`, `glNodalExpansion2D`, `glExactMassMatrix2D`, with cardinal evaluation,
  partition of unity, constant reproduction, linearity, exact 2D `L^2` orthogonality
  (`integral_glTensorLagrange2D_mul`), Parseval inner-product and mean identities
  (`integral_glNodalExpansion2D_mul`, `integral_glNodalExpansion2D`), `L^2` norm faithfulness
  (`integral_glNodalExpansion2D_sq_eq_zero_iff`), diagonal factorization
  (`glExactMassMatrix2D_eq_diagonal`), symmetry (`isSymm_glExactMassMatrix2D`), positive
  definiteness (`posDef_glExactMassMatrix2D`), and determinant invertibility
  (`isUnit_det_glExactMassMatrix2D`).
* **Diagonal collocation subcell moment transfer and cubic (`p = 3`) witnesses**:
  `subcellMomentMap`, `toMatrix'_subcellMomentMap`, `det_toMatrix'_subcellMomentMap`, and concrete
  `p = 3` (`4 × 4 = 16` DOF) witnesses contrasting strict interiority `0 < glPhysNodes 0 1 3 0`
  with the Gauss–Lobatto boundary node `gllPhysNodes 0 1 3 0 = 0`.
-/

@[expose] public section

open scoped Polynomial

namespace NumericalAnalysis.DiscontinuousGalerkin

/-! ### Physical Gauss–Legendre nodes and weights on `[a, b]` -/

section PhysGaussLegendre

/-- Physical `(p + 1)`-point interior Gauss–Legendre (GL) nodes on `[a, b]`, obtained by mapping
`Quadrature.gaussLegendreUnitNodes p` from `(0, 1)` via `affineFromUnit a b`. -/
noncomputable def glPhysNodes (a b : ℝ) (p : ℕ) (i : Fin (p + 1)) : ℝ :=
  affineFromUnit a b (Quadrature.gaussLegendreUnitNodes p i)

theorem glPhysNodes_def (a b : ℝ) (p : ℕ) :
    glPhysNodes a b p = fun i ↦ affineFromUnit a b (Quadrature.gaussLegendreUnitNodes p i) := rfl

@[grind =]
theorem glPhysNodes_apply (a b : ℝ) (p : ℕ) (i : Fin (p + 1)) :
    glPhysNodes a b p i = affineFromUnit a b (Quadrature.gaussLegendreUnitNodes p i) := rfl

/-- Physical `(p + 1)`-point Gauss–Legendre quadrature weights on `[a, b]`, scaled by the interval
Jacobian `b - a` from `Quadrature.gaussLegendreUnitRule p` on `[0, 1]`. -/
noncomputable def glPhysWeights (a b : ℝ) (p : ℕ) (i : Fin (p + 1)) : ℝ :=
  (b - a) * (Quadrature.gaussLegendreUnitRule p).weights i

theorem glPhysWeights_def (a b : ℝ) (p : ℕ) :
    glPhysWeights a b p = fun i ↦ (b - a) * (Quadrature.gaussLegendreUnitRule p).weights i := rfl

@[grind =]
theorem glPhysWeights_apply (a b : ℝ) (p : ℕ) (i : Fin (p + 1)) :
    glPhysWeights a b p i = (b - a) * (Quadrature.gaussLegendreUnitRule p).weights i := rfl

/-- Strict left interiority of physical Gauss–Legendre nodes: for `a < b`, every node satisfies
`a < glPhysNodes a b p i`. -/
theorem lt_glPhysNodes {a b : ℝ} (hab : a < b) (p : ℕ) (i : Fin (p + 1)) :
    a < glPhysNodes a b p i := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hξ := (Quadrature.gaussLegendreUnitNodes_mem_Ioo p i).1
  rw [glPhysNodes_apply, affineFromUnit_apply]
  nlinarith

/-- Strict right interiority of physical Gauss–Legendre nodes: for `a < b`, every node satisfies
`glPhysNodes a b p i < b`. -/
theorem glPhysNodes_lt {a b : ℝ} (hab : a < b) (p : ℕ) (i : Fin (p + 1)) :
    glPhysNodes a b p i < b := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hξ := (Quadrature.gaussLegendreUnitNodes_mem_Ioo p i).2
  rw [glPhysNodes_apply, affineFromUnit_apply]
  nlinarith

/-- For `a < b`, every physical Gauss–Legendre node lies strictly inside the open interval
`(a, b)`. -/
theorem glPhysNodes_mem_Ioo {a b : ℝ} (hab : a < b) (p : ℕ) (i : Fin (p + 1)) :
    glPhysNodes a b p i ∈ Set.Ioo a b :=
  ⟨lt_glPhysNodes hab p i, glPhysNodes_lt hab p i⟩

/-- For `a ≤ b`, every physical Gauss–Legendre node lies in the closed interval `[a, b]`. -/
theorem glPhysNodes_mem_Icc {a b : ℝ} (hab : a ≤ b) (p : ℕ) (i : Fin (p + 1)) :
    glPhysNodes a b p i ∈ Set.Icc a b :=
  affineFromUnit_mem_Icc hab (Quadrature.gaussLegendreUnitNodes_mem_Icc p i)

/-- For `a < b`, the physical Gauss–Legendre nodes on `[a, b]` are strictly increasing. -/
theorem strictMono_glPhysNodes {a b : ℝ} (hab : a < b) (p : ℕ) :
    StrictMono (glPhysNodes a b p) :=
  (strictMono_affineFromUnit hab).comp (Quadrature.strictMono_gaussLegendreUnitNodes p)

/-- For `a < b`, the physical Gauss–Legendre nodes on `[a, b]` are pairwise distinct. -/
theorem injective_glPhysNodes {a b : ℝ} (hab : a < b) (p : ℕ) :
    Function.Injective (glPhysNodes a b p) :=
  (strictMono_glPhysNodes hab p).injective

/-- For `a < b`, every physical Gauss–Legendre quadrature weight on `[a, b]` is strictly
positive. -/
theorem glPhysWeights_pos {a b : ℝ} (hab : a < b) (p : ℕ) (i : Fin (p + 1)) :
    0 < glPhysWeights a b p i := by
  rw [glPhysWeights_apply]
  exact mul_pos (sub_pos.mpr hab) (Quadrature.isPositive_gaussLegendreUnitRule p i)

/-- For all `a, b : ℝ` and `p : ℕ`, the physical Gauss–Legendre quadrature weights sum to
`b - a`. -/
theorem sum_glPhysWeights (a b : ℝ) (p : ℕ) :
    ∑ i : Fin (p + 1), glPhysWeights a b p i = b - a := by
  simp_rw [glPhysWeights_apply, ← Finset.mul_sum]
  rw [(Quadrature.isExactOfDegree_gaussLegendreUnitRule p).sum_weights, mul_one]

end PhysGaussLegendre

/-! ### Affine polynomial quadrature exactness on `[a, b]` -/

section PolyQuadratureExactness

/-- **Affine Gauss–Legendre polynomial quadrature exactness**: for all `a, b : ℝ`, `p : ℕ`, and
every polynomial `P : ℝ[X]` with `P.natDegree ≤ 2 * p + 1`, the `(p + 1)`-point physical
Gauss–Legendre rule integrates `P` over `a..b` with zero quadrature error. -/
theorem integral_eval_poly_eq_sum_glPhysWeights (a b : ℝ) (p : ℕ) {P : ℝ[X]}
    (hP : P.natDegree ≤ 2 * p + 1) :
    ∫ x in a..b, P.eval x =
      ∑ i : Fin (p + 1), glPhysWeights a b p i * P.eval (glPhysNodes a b p i) := by
  have hexact :=
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule p).evalInterval_poly a (b - a) hP
  rw [add_sub_cancel] at hexact
  rw [← hexact, Quadrature.UnitRule.evalInterval_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, ← mul_assoc, Quadrature.gaussLegendreUnitRule_nodes, ← affineFromUnit_apply,
    ← glPhysNodes_apply, ← glPhysWeights_apply]

end PolyQuadratureExactness

/-! ### 1D interior Gauss–Legendre Lagrange cardinal basis and exact `L^2` orthogonality -/

section UnivariateGLLagrange

/-- Univariate Lagrange cardinal basis polynomial associated with the `i`-th physical
Gauss–Legendre node on `[a, b]` (`i : Fin (p + 1)`). -/
noncomputable def glLagrange1D (a b : ℝ) (p : ℕ) (i : Fin (p + 1)) : ℝ[X] :=
  Lagrange.basis Finset.univ (glPhysNodes a b p) i

theorem glLagrange1D_def (a b : ℝ) (p : ℕ) (i : Fin (p + 1)) :
    glLagrange1D a b p i = Lagrange.basis Finset.univ (glPhysNodes a b p) i := rfl

@[grind =]
theorem glLagrange1D_apply (a b : ℝ) (p : ℕ) (i : Fin (p + 1)) :
    glLagrange1D a b p i = Lagrange.basis Finset.univ (glPhysNodes a b p) i := rfl

/-- Cardinal Kronecker-delta property of `glLagrange1D` at the physical Gauss–Legendre nodes when
`a < b`. -/
theorem eval_glLagrange1D_node {a b : ℝ} (hab : a < b) (p : ℕ) (i k : Fin (p + 1)) :
    (glLagrange1D a b p i).eval (glPhysNodes a b p k) = if i = k then 1 else 0 := by
  rw [glLagrange1D_def]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    exact Lagrange.eval_basis_self (injective_glPhysNodes hab p).injOn (Finset.mem_univ i)
  · simp only [hik, ↓reduceIte]
    exact Lagrange.eval_basis_of_ne hik (Finset.mem_univ k)

/-- Partition of unity for the 1D Gauss–Legendre Lagrange basis when `a < b`:
`∑ i, (glLagrange1D a b p i).eval x = 1`. -/
theorem sum_eval_glLagrange1D {a b : ℝ} (hab : a < b) (p : ℕ) (x : ℝ) :
    ∑ i : Fin (p + 1), (glLagrange1D a b p i).eval x = 1 := by
  simp_rw [glLagrange1D_def]
  rw [← Polynomial.eval_finsetSum,
    Lagrange.sum_basis (injective_glPhysNodes hab p).injOn Finset.univ_nonempty,
    Polynomial.eval_one]

/-- Every 1D Gauss–Legendre Lagrange basis polynomial `glLagrange1D a b p i` has degree at most
`p`. -/
theorem natDegree_glLagrange1D_le (a b : ℝ) (p : ℕ) (i : Fin (p + 1)) :
    (glLagrange1D a b p i).natDegree ≤ p := by
  rw [glLagrange1D_def, Lagrange.basis]
  calc
    (∏ j ∈ Finset.univ.erase i,
        Lagrange.basisDivisor (glPhysNodes a b p i) (glPhysNodes a b p j)).natDegree
      ≤ ∑ j ∈ Finset.univ.erase i,
          (Lagrange.basisDivisor (glPhysNodes a b p i) (glPhysNodes a b p j)).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Lagrange.basisDivisor]
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_sub_le _ _).trans (by simp))
    _ = p := by
      rw [Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel]

/-- **Exact 1D `L^2` orthogonality of the Gauss–Legendre Lagrange basis**: because the product of
two degree-`≤ p` basis polynomials has degree `≤ 2 * p ≤ 2 * p + 1`, `(p + 1)`-point
Gauss–Legendre quadrature integrates their product *exactly*, collapsing the continuous `L^2` inner
product on `[a, b]` to `glPhysWeights a b p i * δ_{i, k}` without mass-lumping error. -/
theorem integral_glLagrange1D_mul {a b : ℝ} (hab : a < b) (p : ℕ) (i k : Fin (p + 1)) :
    ∫ x in a..b, (glLagrange1D a b p i).eval x * (glLagrange1D a b p k).eval x =
      if i = k then glPhysWeights a b p i else 0 := by
  have hdeg : (glLagrange1D a b p i * glLagrange1D a b p k).natDegree ≤ 2 * p + 1 := by
    have hi := natDegree_glLagrange1D_le a b p i
    have hk := natDegree_glLagrange1D_le a b p k
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have heval : ∀ x : ℝ, (glLagrange1D a b p i).eval x * (glLagrange1D a b p k).eval x =
      (glLagrange1D a b p i * glLagrange1D a b p k).eval x :=
    fun _ ↦ Polynomial.eval_mul.symm
  simp_rw [heval]
  rw [integral_eval_poly_eq_sum_glPhysWeights a b p hdeg]
  simp_rw [Polynomial.eval_mul, eval_glLagrange1D_node hab p]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, mul_one]
    have hrest : ∑ m ∈ Finset.univ.erase i,
        glPhysWeights a b p m * ((if i = m then (1 : ℝ) else 0) * if i = m then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        have hne : i ≠ m := (Finset.mem_erase.mp hm).1.symm
        simp [hne]
    rw [hrest, add_zero]
  · simp only [hik, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases him : i = m
    · subst him
      have hki : k ≠ i := Ne.symm hik
      simp [hki]
    · simp [him]

/-- Exact integral of a single 1D Gauss–Legendre Lagrange basis polynomial over `[a, b]` (`a < b`):
its integral equals the corresponding physical quadrature weight `glPhysWeights a b p i`. -/
theorem integral_glLagrange1D {a b : ℝ} (hab : a < b) (p : ℕ) (i : Fin (p + 1)) :
    ∫ x in a..b, (glLagrange1D a b p i).eval x = glPhysWeights a b p i := by
  have hdeg : (glLagrange1D a b p i).natDegree ≤ 2 * p + 1 :=
    (natDegree_glLagrange1D_le a b p i).trans (by omega)
  rw [integral_eval_poly_eq_sum_glPhysWeights a b p hdeg]
  simp_rw [eval_glLagrange1D_node hab p, mul_ite, mul_one, mul_zero]
  simp

end UnivariateGLLagrange

/-! ### 2D tensor-product Gauss–Legendre Lagrange basis, nodal expansion, and exact Gram matrix -/

section BivariateGLLagrange

private theorem poly_eval_continuous (P : ℝ[X]) : Continuous fun x : ℝ ↦ P.eval x :=
  P.continuous

/-- Tensor-product 2D interior Gauss–Legendre Lagrange basis function on `[ax, bx] × [ay, by_]`
associated with node indices `i, j : Fin (p + 1)`. -/
noncomputable def glTensorLagrange2D (ax bx ay by_ : ℝ) (p : ℕ) (i j : Fin (p + 1))
    (x y : ℝ) : ℝ :=
  tensorLagrange2D (glPhysNodes ax bx p) (glPhysNodes ay by_ p) (i, j) x y

theorem glTensorLagrange2D_def (ax bx ay by_ : ℝ) (p : ℕ) (i j : Fin (p + 1)) :
    glTensorLagrange2D ax bx ay by_ p i j =
      tensorLagrange2D (glPhysNodes ax bx p) (glPhysNodes ay by_ p) (i, j) := rfl

@[grind =]
theorem glTensorLagrange2D_apply (ax bx ay by_ : ℝ) (p : ℕ) (i j : Fin (p + 1)) (x y : ℝ) :
    glTensorLagrange2D ax bx ay by_ p i j x y =
      (glLagrange1D ax bx p i).eval x * (glLagrange1D ay by_ p j).eval y := rfl

/-- Tensor-product 2D interior Gauss–Legendre nodal polynomial expansion on
`[ax, bx] × [ay, by_]` with coefficient array `c : Fin (p + 1) → Fin (p + 1) → ℝ`. -/
noncomputable def glNodalExpansion2D (ax bx ay by_ : ℝ) (p : ℕ)
    (c : Fin (p + 1) → Fin (p + 1) → ℝ) (x y : ℝ) : ℝ :=
  nodalExpansion2D (glPhysNodes ax bx p) (glPhysNodes ay by_ p) (fun q ↦ c q.1 q.2) x y

theorem glNodalExpansion2D_def (ax bx ay by_ : ℝ) (p : ℕ)
    (c : Fin (p + 1) → Fin (p + 1) → ℝ) :
    glNodalExpansion2D ax bx ay by_ p c =
      nodalExpansion2D (glPhysNodes ax bx p) (glPhysNodes ay by_ p) (fun q ↦ c q.1 q.2) := rfl

@[grind =]
theorem glNodalExpansion2D_apply (ax bx ay by_ : ℝ) (p : ℕ)
    (c : Fin (p + 1) → Fin (p + 1) → ℝ) (x y : ℝ) :
    glNodalExpansion2D ax bx ay by_ p c x y =
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), c i j * glTensorLagrange2D ax bx ay by_ p i j x y := by
  rw [glNodalExpansion2D_def, nodalExpansion2D_apply, Fintype.sum_prod_type]
  rfl

/-- Cardinal Kronecker-delta evaluation of `glTensorLagrange2D` at the 2D physical Gauss–Legendre
nodes `(glPhysNodes ax bx p k, glPhysNodes ay by_ p l)` when `ax < bx` and `ay < by_`. -/
theorem glTensorLagrange2D_node {ax bx ay by_ : ℝ} (hax : ax < bx) (hay : ay < by_)
    (p : ℕ) (i j k l : Fin (p + 1)) :
    glTensorLagrange2D ax bx ay by_ p i j (glPhysNodes ax bx p k) (glPhysNodes ay by_ p l) =
      if i = k ∧ j = l then 1 else 0 := by
  rw [glTensorLagrange2D_def,
    tensorLagrange2D_node (injective_glPhysNodes hax p) (injective_glPhysNodes hay p) (i, j) (k, l)]
  simp [Prod.mk.injEq]

/-- Partition of unity for the 2D Gauss–Legendre Lagrange basis when `ax < bx` and `ay < by_`:
`∑ i, ∑ j, glTensorLagrange2D ax bx ay by_ p i j x y = 1`. -/
theorem sum_glTensorLagrange2D {ax bx ay by_ : ℝ} (hax : ax < bx) (hay : ay < by_)
    (p : ℕ) (x y : ℝ) :
    ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), glTensorLagrange2D ax bx ay by_ p i j x y = 1 := by
  have h := sum_tensorLagrange2D (injective_glPhysNodes hax p) (injective_glPhysNodes hay p) x y
  rwa [Fintype.sum_prod_type] at h

/-- Nodal interpolation property of `glNodalExpansion2D` at the 2D physical Gauss–Legendre nodes
when `ax < bx` and `ay < by_`. -/
theorem glNodalExpansion2D_node {ax bx ay by_ : ℝ} (hax : ax < bx) (hay : ay < by_)
    (p : ℕ) (c : Fin (p + 1) → Fin (p + 1) → ℝ) (k l : Fin (p + 1)) :
    glNodalExpansion2D ax bx ay by_ p c (glPhysNodes ax bx p k) (glPhysNodes ay by_ p l) =
      c k l := by
  simpa [glNodalExpansion2D_def] using
    nodalExpansion2D_node (injective_glPhysNodes hax p) (injective_glPhysNodes hay p)
      (fun q ↦ c q.1 q.2) (k, l)

/-- Constant reproduction of `glNodalExpansion2D` when `ax < bx` and `ay < by_`. -/
theorem glNodalExpansion2D_const {ax bx ay by_ : ℝ} (hax : ax < bx) (hay : ay < by_)
    (p : ℕ) (a x y : ℝ) :
    glNodalExpansion2D ax bx ay by_ p (fun _ _ ↦ a) x y = a := by
  simpa [glNodalExpansion2D_def] using
    nodalExpansion2D_const (injective_glPhysNodes hax p) (injective_glPhysNodes hay p) a x y

/-- The 2D Gauss–Legendre nodal expansion of `0` vanishes identically. -/
@[simp, grind =]
theorem glNodalExpansion2D_zero (ax bx ay by_ : ℝ) (p : ℕ) (x y : ℝ) :
    glNodalExpansion2D ax bx ay by_ p 0 x y = 0 := by
  simp [glNodalExpansion2D_apply]

/-- Additivity of `glNodalExpansion2D` in the nodal coefficient array. -/
theorem glNodalExpansion2D_add (ax bx ay by_ : ℝ) (p : ℕ)
    (c₁ c₂ : Fin (p + 1) → Fin (p + 1) → ℝ) (x y : ℝ) :
    glNodalExpansion2D ax bx ay by_ p (c₁ + c₂) x y =
      glNodalExpansion2D ax bx ay by_ p c₁ x y + glNodalExpansion2D ax bx ay by_ p c₂ x y := by
  simp only [glNodalExpansion2D_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `glNodalExpansion2D` in the nodal coefficient array. -/
theorem glNodalExpansion2D_smul (ax bx ay by_ : ℝ) (p : ℕ) (α : ℝ)
    (c : Fin (p + 1) → Fin (p + 1) → ℝ) (x y : ℝ) :
    glNodalExpansion2D ax bx ay by_ p (α • c) x y =
      α * glNodalExpansion2D ax bx ay by_ p c x y := by
  simp only [glNodalExpansion2D_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- **Exact 2D `L^2` orthogonality of the tensor-product Gauss–Legendre Lagrange basis**: for
`ax < bx` and `ay < by_`, the iterated `L^2` integral of two 2D GL Lagrange basis functions over
`[ax, bx] × [ay, by_]` vanishes unless `(i, j) = (k, l)`, where it equals the product of physical
quadrature weights `glPhysWeights ax bx p i * glPhysWeights ay by_ p j`. -/
theorem integral_glTensorLagrange2D_mul {ax bx ay by_ : ℝ} (hax : ax < bx) (hay : ay < by_)
    (p : ℕ) (i j k l : Fin (p + 1)) :
    (∫ y in ay..by_, ∫ x in ax..bx,
        glTensorLagrange2D ax bx ay by_ p i j x y *
          glTensorLagrange2D ax bx ay by_ p k l x y) =
      if i = k ∧ j = l then glPhysWeights ax bx p i * glPhysWeights ay by_ p j else 0 := by
  have hfactor : ∀ y : ℝ,
      (∫ x in ax..bx,
          glTensorLagrange2D ax bx ay by_ p i j x y *
            glTensorLagrange2D ax bx ay by_ p k l x y) =
        ((∫ x in ax..bx, (glLagrange1D ax bx p i).eval x * (glLagrange1D ax bx p k).eval x) *
          ((glLagrange1D ay by_ p j).eval y * (glLagrange1D ay by_ p l).eval y)) := fun y ↦ by
    have hpt : ∀ x : ℝ,
        glTensorLagrange2D ax bx ay by_ p i j x y *
            glTensorLagrange2D ax bx ay by_ p k l x y =
          ((glLagrange1D ax bx p i).eval x * (glLagrange1D ax bx p k).eval x) *
            ((glLagrange1D ay by_ p j).eval y * (glLagrange1D ay by_ p l).eval y) := fun x ↦ by
      simp only [glTensorLagrange2D_apply]; ring
    simp_rw [hpt, intervalIntegral.integral_mul_const]
  simp_rw [hfactor]
  rw [intervalIntegral.integral_const_mul, integral_glLagrange1D_mul hax p i k,
    integral_glLagrange1D_mul hay p j l]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

/-- **Exact 2D Parseval inner-product identity** for interior Gauss–Legendre nodal expansions on
`[ax, bx] × [ay, by_]`: the continuous `L^2` inner product equals the quadrature-weighted Euclidean
dot product of the nodal coefficients. -/
theorem integral_glNodalExpansion2D_mul {ax bx ay by_ : ℝ} (hax : ax < bx) (hay : ay < by_)
    (p : ℕ) (c d : Fin (p + 1) → Fin (p + 1) → ℝ) :
    (∫ y in ay..by_, ∫ x in ax..bx,
        glNodalExpansion2D ax bx ay by_ p c x y * glNodalExpansion2D ax bx ay by_ p d x y) =
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        glPhysWeights ax bx p i * glPhysWeights ay by_ p j * c i j * d i j := by
  have hcontL : ∀ (i j : Fin (p + 1)) (y : ℝ),
      Continuous fun x : ℝ ↦ glTensorLagrange2D ax bx ay by_ p i j x y := fun i j y ↦ by
    simp only [glTensorLagrange2D_apply]
    exact (poly_eval_continuous _).mul continuous_const
  have hcontInner : ∀ i j k l : Fin (p + 1),
      Continuous fun y : ℝ ↦
        ∫ x in ax..bx,
          c i j * d k l *
            (glTensorLagrange2D ax bx ay by_ p i j x y *
              glTensorLagrange2D ax bx ay by_ p k l x y) := fun i j k l ↦ by
    have hpt : (fun y : ℝ ↦
        ∫ x in ax..bx,
          c i j * d k l *
            (glTensorLagrange2D ax bx ay by_ p i j x y *
              glTensorLagrange2D ax bx ay by_ p k l x y)) =
        fun y : ℝ ↦
          (c i j * d k l *
            ∫ x in ax..bx, (glLagrange1D ax bx p i).eval x * (glLagrange1D ax bx p k).eval x) *
            ((glLagrange1D ay by_ p j).eval y * (glLagrange1D ay by_ p l).eval y) := by
      ext y
      have h1 : ∀ x : ℝ,
          c i j * d k l *
              (glTensorLagrange2D ax bx ay by_ p i j x y *
                glTensorLagrange2D ax bx ay by_ p k l x y) =
            (c i j * d k l *
              ((glLagrange1D ax bx p i).eval x * (glLagrange1D ax bx p k).eval x)) *
              ((glLagrange1D ay by_ p j).eval y * (glLagrange1D ay by_ p l).eval y) := fun x ↦ by
        simp only [glTensorLagrange2D_apply]; ring
      simp_rw [h1]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    rw [hpt]
    exact continuous_const.mul ((poly_eval_continuous _).mul (poly_eval_continuous _))
  have hexpand : ∀ x y : ℝ,
      glNodalExpansion2D ax bx ay by_ p c x y * glNodalExpansion2D ax bx ay by_ p d x y =
        ∑ q : Fin (p + 1) × Fin (p + 1), ∑ r : Fin (p + 1) × Fin (p + 1),
          c q.1 q.2 * d r.1 r.2 *
            (glTensorLagrange2D ax bx ay by_ p q.1 q.2 x y *
              glTensorLagrange2D ax bx ay by_ p r.1 r.2 x y) := fun x y ↦ by
    rw [glNodalExpansion2D_def, glNodalExpansion2D_def, nodalExpansion2D_apply,
      nodalExpansion2D_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change (c q.1 q.2 * glTensorLagrange2D ax bx ay by_ p q.1 q.2 x y) *
        (d r.1 r.2 * glTensorLagrange2D ax bx ay by_ p r.1 r.2 x y) = _
    ring
  simp_rw [hexpand]
  have hinner : ∀ y : ℝ,
      (∫ x in ax..bx,
        ∑ q : Fin (p + 1) × Fin (p + 1), ∑ r : Fin (p + 1) × Fin (p + 1),
          c q.1 q.2 * d r.1 r.2 *
            (glTensorLagrange2D ax bx ay by_ p q.1 q.2 x y *
              glTensorLagrange2D ax bx ay by_ p r.1 r.2 x y)) =
      ∑ q : Fin (p + 1) × Fin (p + 1), ∑ r : Fin (p + 1) × Fin (p + 1),
        ∫ x in ax..bx,
          c q.1 q.2 * d r.1 r.2 *
            (glTensorLagrange2D ax bx ay by_ p q.1 q.2 x y *
              glTensorLagrange2D ax bx ay by_ p r.1 r.2 x y) := fun y ↦ by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      intro r _
      exact (continuous_const.mul
        ((hcontL q.1 q.2 y).mul (hcontL r.1 r.2 y))).intervalIntegrable _ _
    · intro q _
      refine Continuous.intervalIntegrable ?_ _ _
      have hcontTerm : ∀ r : Fin (p + 1) × Fin (p + 1),
          Continuous fun x : ℝ ↦
            c q.1 q.2 * d r.1 r.2 *
              (glTensorLagrange2D ax bx ay by_ p q.1 q.2 x y *
                glTensorLagrange2D ax bx ay by_ p r.1 r.2 x y) :=
        fun r ↦ continuous_const.mul ((hcontL q.1 q.2 y).mul (hcontL r.1 r.2 y))
      fun_prop
  simp_rw [hinner]
  rw [intervalIntegral.integral_finsetSum]
  · trans (∑ q : Fin (p + 1) × Fin (p + 1),
        glPhysWeights ax bx p q.1 * glPhysWeights ay by_ p q.2 * c q.1 q.2 * d q.1 q.2)
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul]
        have hterm : ∀ r : Fin (p + 1) × Fin (p + 1),
            c q.1 q.2 * d r.1 r.2 *
                (∫ y in ay..by_, ∫ x in ax..bx,
                  glTensorLagrange2D ax bx ay by_ p q.1 q.2 x y *
                    glTensorLagrange2D ax bx ay by_ p r.1 r.2 x y) =
              if q = r then
                glPhysWeights ax bx p q.1 * glPhysWeights ay by_ p q.2 * c q.1 q.2 * d q.1 q.2
              else 0 := fun r ↦ by
          rw [integral_glTensorLagrange2D_mul hax hay p q.1 q.2 r.1 r.2]
          rcases q with ⟨i, j⟩
          rcases r with ⟨k, l⟩
          by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]
          ring
        simp_rw [hterm]
        simp
      · intro r _
        exact (hcontInner q.1 q.2 r.1 r.2).intervalIntegrable _ _
    · exact Fintype.sum_prod_type _
  · intro q _
    refine Continuous.intervalIntegrable ?_ _ _
    have hcontTerm : ∀ r : Fin (p + 1) × Fin (p + 1),
        Continuous fun y : ℝ ↦
          ∫ x in ax..bx,
            c q.1 q.2 * d r.1 r.2 *
              (glTensorLagrange2D ax bx ay by_ p q.1 q.2 x y *
                glTensorLagrange2D ax bx ay by_ p r.1 r.2 x y) :=
      fun r ↦ hcontInner q.1 q.2 r.1 r.2
    fun_prop

/-- Exact cell-integral formula for a 2D Gauss–Legendre nodal expansion over `[ax, bx] × [ay, by_]`
when `ax < bx` and `ay < by_`. -/
theorem integral_glNodalExpansion2D {ax bx ay by_ : ℝ} (hax : ax < bx) (hay : ay < by_)
    (p : ℕ) (c : Fin (p + 1) → Fin (p + 1) → ℝ) :
    (∫ y in ay..by_, ∫ x in ax..bx, glNodalExpansion2D ax bx ay by_ p c x y) =
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        glPhysWeights ax bx p i * glPhysWeights ay by_ p j * c i j := by
  have h1 := integral_glNodalExpansion2D_mul hax hay p c (fun _ _ ↦ 1)
  have hpt : ∀ x y : ℝ,
      glNodalExpansion2D ax bx ay by_ p c x y *
          glNodalExpansion2D ax bx ay by_ p (fun _ _ ↦ 1) x y =
        glNodalExpansion2D ax bx ay by_ p c x y := fun x y ↦ by
    rw [glNodalExpansion2D_const hax hay p 1 x y, mul_one]
  simp_rw [hpt, mul_one] at h1
  exact h1

/-- Faithfulness of the continuous `L^2` squared norm on 2D Gauss–Legendre nodal expansions
(`ax < bx`, `ay < by_`): the integrated square vanishes if and only if all nodal coefficients
vanish. -/
theorem integral_glNodalExpansion2D_sq_eq_zero_iff {ax bx ay by_ : ℝ}
    (hax : ax < bx) (hay : ay < by_) (p : ℕ) (c : Fin (p + 1) → Fin (p + 1) → ℝ) :
    (∫ y in ay..by_, ∫ x in ax..bx, (glNodalExpansion2D ax bx ay by_ p c x y) ^ 2) = 0 ↔
      c = 0 := by
  simp_rw [sq]
  rw [integral_glNodalExpansion2D_mul hax hay p c c]
  have hprod :
      (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          glPhysWeights ax bx p i * glPhysWeights ay by_ p j * c i j * c i j) =
        ∑ q : Fin (p + 1) × Fin (p + 1),
          glPhysWeights ax bx p q.1 * glPhysWeights ay by_ p q.2 * c q.1 q.2 * c q.1 q.2 :=
    (Fintype.sum_prod_type fun q : Fin (p + 1) × Fin (p + 1) ↦
      glPhysWeights ax bx p q.1 * glPhysWeights ay by_ p q.2 * c q.1 q.2 * c q.1 q.2).symm
  rw [hprod]
  have hnonneg : ∀ q : Fin (p + 1) × Fin (p + 1),
      0 ≤ glPhysWeights ax bx p q.1 * glPhysWeights ay by_ p q.2 * c q.1 q.2 * c q.1 q.2 :=
    fun q ↦ by
      have hw : 0 < glPhysWeights ax bx p q.1 * glPhysWeights ay by_ p q.2 :=
        mul_pos (glPhysWeights_pos hax p q.1) (glPhysWeights_pos hay p q.2)
      nlinarith [sq_nonneg (c q.1 q.2)]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hnonneg q]
  constructor
  · intro h
    ext i j
    have hij := h (i, j) (Finset.mem_univ (i, j))
    dsimp only at hij
    have hw : glPhysWeights ax bx p i * glPhysWeights ay by_ p j ≠ 0 :=
      (mul_pos (glPhysWeights_pos hax p i) (glPhysWeights_pos hay p j)).ne'
    rw [mul_assoc] at hij
    have hcij : c i j * c i j = 0 := (mul_eq_zero.mp hij).resolve_left hw
    simpa using mul_self_eq_zero.mp hcij
  · rintro rfl q _
    simp

/-- **Exact 2D `L^2` Gram (mass) matrix** of the tensor-product interior Gauss–Legendre Lagrange
basis on `[ax, bx] × [ay, by_]`, defined directly by the continuous `L^2` inner product of the
basis functions (with *zero* quadrature mass-lumping approximation). -/
noncomputable def glExactMassMatrix2D (ax bx ay by_ : ℝ) (p : ℕ) :
    Matrix (Fin (p + 1) × Fin (p + 1)) (Fin (p + 1) × Fin (p + 1)) ℝ :=
  Matrix.of fun q r ↦
    ∫ y in ay..by_, ∫ x in ax..bx,
      glTensorLagrange2D ax bx ay by_ p q.1 q.2 x y *
        glTensorLagrange2D ax bx ay by_ p r.1 r.2 x y

theorem glExactMassMatrix2D_def (ax bx ay by_ : ℝ) (p : ℕ) :
    glExactMassMatrix2D ax bx ay by_ p =
      Matrix.of fun q r ↦
        ∫ y in ay..by_, ∫ x in ax..bx,
          glTensorLagrange2D ax bx ay by_ p q.1 q.2 x y *
            glTensorLagrange2D ax bx ay by_ p r.1 r.2 x y := rfl

@[simp, grind =]
theorem glExactMassMatrix2D_apply (ax bx ay by_ : ℝ) (p : ℕ)
    (q r : Fin (p + 1) × Fin (p + 1)) :
    glExactMassMatrix2D ax bx ay by_ p q r =
      ∫ y in ay..by_, ∫ x in ax..bx,
        glTensorLagrange2D ax bx ay by_ p q.1 q.2 x y *
          glTensorLagrange2D ax bx ay by_ p r.1 r.2 x y := rfl

/-- **Exact diagonalization of the 2D Gauss–Legendre `L^2` Gram matrix**: for `ax < bx` and
`ay < by_`, the exact continuous `L^2` Gram matrix `glExactMassMatrix2D ax bx ay by_ p` equals the
diagonal matrix of tensor-product physical quadrature weights. -/
theorem glExactMassMatrix2D_eq_diagonal {ax bx ay by_ : ℝ} (hax : ax < bx) (hay : ay < by_)
    (p : ℕ) :
    glExactMassMatrix2D ax bx ay by_ p =
      Matrix.diagonal fun q ↦ glPhysWeights ax bx p q.1 * glPhysWeights ay by_ p q.2 := by
  ext q r
  rw [glExactMassMatrix2D_apply, integral_glTensorLagrange2D_mul hax hay p q.1 q.2 r.1 r.2,
    Matrix.diagonal_apply]
  rcases q with ⟨i, j⟩
  rcases r with ⟨k, l⟩
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

/-- Every exact 2D Gauss–Legendre `L^2` Gram matrix is symmetric. -/
theorem isSymm_glExactMassMatrix2D (ax bx ay by_ : ℝ) (p : ℕ) :
    (glExactMassMatrix2D ax bx ay by_ p).IsSymm := by
  ext q r
  simp only [Matrix.transpose_apply, glExactMassMatrix2D_apply]
  simp_rw [mul_comm (glTensorLagrange2D ax bx ay by_ p r.1 r.2 _ _)]

/-- For `ax < bx` and `ay < by_`, the exact 2D Gauss–Legendre `L^2` Gram matrix is symmetric
positive definite for every polynomial degree `p : ℕ` (including `p = 0`). -/
theorem posDef_glExactMassMatrix2D {ax bx ay by_ : ℝ} (hax : ax < bx) (hay : ay < by_)
    (p : ℕ) :
    (glExactMassMatrix2D ax bx ay by_ p).PosDef := by
  rw [glExactMassMatrix2D_eq_diagonal hax hay p, Matrix.posDef_diagonal_iff]
  intro q
  exact mul_pos (glPhysWeights_pos hax p q.1) (glPhysWeights_pos hay p q.2)

/-- For `ax < bx` and `ay < by_`, the determinant of `glExactMassMatrix2D ax bx ay by_ p` is a unit
(hence the exact 2D `L^2` Gram matrix is invertible for all `p : ℕ`). -/
theorem isUnit_det_glExactMassMatrix2D {ax bx ay by_ : ℝ} (hax : ax < bx) (hay : ay < by_)
    (p : ℕ) :
    IsUnit (glExactMassMatrix2D ax bx ay by_ p).det :=
  (posDef_glExactMassMatrix2D hax hay p).det_pos.ne'.isUnit

end BivariateGLLagrange

/-! ### Collocation subcell moment transfer and cubic (`p = 3`) spectral-element witnesses -/

section SubcellMomentAndWitnesses

/-- Diagonal Jacobian-determinant collocation moment transfer operator mapping nodal values on the
`(p + 1) × (p + 1)` interior Gauss–Legendre grid to cell-integrated moments on a collocated
`(p + 1) × (p + 1)` subcell partition with subcell areas `area : Fin (p + 1) × Fin (p + 1) → ℝ`. -/
def subcellMomentMap {p : ℕ} (area : Fin (p + 1) × Fin (p + 1) → ℝ) :
    (Fin (p + 1) × Fin (p + 1) → ℝ) →ₗ[ℝ] (Fin (p + 1) × Fin (p + 1) → ℝ) where
  toFun v q := area q * v q
  map_add' u v := by ext q; simp [mul_add]
  map_smul' α v := by ext q; simp [mul_left_comm]

theorem subcellMomentMap_def {p : ℕ} (area : Fin (p + 1) × Fin (p + 1) → ℝ) :
    ⇑(subcellMomentMap area) = fun v q ↦ area q * v q := rfl

@[simp, grind =]
theorem subcellMomentMap_apply {p : ℕ} (area : Fin (p + 1) × Fin (p + 1) → ℝ)
    (v : Fin (p + 1) × Fin (p + 1) → ℝ) (q : Fin (p + 1) × Fin (p + 1)) :
    subcellMomentMap area v q = area q * v q := rfl

/-- In the standard nodal basis, the matrix of `subcellMomentMap area` is precisely the diagonal
matrix `Matrix.diagonal area` of subcell Jacobian determinants. -/
theorem toMatrix'_subcellMomentMap {p : ℕ} (area : Fin (p + 1) × Fin (p + 1) → ℝ) :
    LinearMap.toMatrix' (subcellMomentMap area) = Matrix.diagonal area := by
  ext q r
  rw [LinearMap.toMatrix'_apply, subcellMomentMap_apply, Pi.single_apply, Matrix.diagonal_apply]
  by_cases hqr : q = r
  · subst hqr; simp
  · simp [hqr]

/-- The determinant of `LinearMap.toMatrix' (subcellMomentMap area)` equals the product
`∏ q, area q` of the subcell areas. -/
theorem det_toMatrix'_subcellMomentMap {p : ℕ} (area : Fin (p + 1) × Fin (p + 1) → ℝ) :
    (LinearMap.toMatrix' (subcellMomentMap area)).det =
      ∏ q : Fin (p + 1) × Fin (p + 1), area q := by
  rw [toMatrix'_subcellMomentMap, Matrix.det_diagonal]

/-- When all collocated subcell areas are strictly positive, `subcellMomentMap area` has a unit
determinant (so the high-to-low collocation moment transfer is an isomorphism). -/
theorem isUnit_det_toMatrix'_subcellMomentMap {p : ℕ} {area : Fin (p + 1) × Fin (p + 1) → ℝ}
    (harea : ∀ q, 0 < area q) :
    IsUnit (LinearMap.toMatrix' (subcellMomentMap area)).det := by
  rw [det_toMatrix'_subcellMomentMap]
  exact (Finset.prod_pos fun q _ ↦ harea q).ne'.isUnit

/-- Concrete witness for the cubic (`p = 3`, `4 × 4 = 16` DOF) interior Gauss–Legendre spectral
element on `[0, 1] × [0, 1]`: its exact `16 × 16` `L^2` Gram matrix is symmetric positive definite
with invertible determinant. -/
theorem witness_cubic_glExactMassMatrix2D_unitSquare :
    (glExactMassMatrix2D 0 1 0 1 3).PosDef ∧
      IsUnit (glExactMassMatrix2D 0 1 0 1 3).det :=
  ⟨posDef_glExactMassMatrix2D zero_lt_one zero_lt_one 3,
   isUnit_det_glExactMassMatrix2D zero_lt_one zero_lt_one 3⟩

/-- Concrete witness contrasting interior Gauss–Legendre nodes with boundary-interpolating
Gauss–Lobatto–Legendre nodes at cubic order `p = 3` on `[0, 1]`: `0 < glPhysNodes 0 1 3 0` and
`glPhysNodes 0 1 3 3 < 1`, whereas `gllPhysNodes 0 1 3 0 = 0` and `gllPhysNodes 0 1 3 3 = 1`. -/
theorem witness_cubic_glPhysNodes_strict_interior_vs_gll :
    0 < glPhysNodes 0 1 3 0 ∧ glPhysNodes 0 1 3 (Fin.last 3) < 1 ∧
      gllPhysNodes 0 1 3 0 = 0 ∧ gllPhysNodes 0 1 3 (Fin.last 3) = 1 ∧
      glPhysNodes 0 1 3 0 ≠ gllPhysNodes 0 1 3 0 := by
  have h0 : 0 < glPhysNodes 0 1 3 0 := lt_glPhysNodes zero_lt_one 3 0
  have h3 : glPhysNodes 0 1 3 (Fin.last 3) < 1 := glPhysNodes_lt zero_lt_one 3 (Fin.last 3)
  have hgll0 : gllPhysNodes 0 1 3 0 = 0 := gllPhysNodes_zero 0 1 3
  have hgll3 : gllPhysNodes 0 1 3 (Fin.last 3) = 1 := gllPhysNodes_last 0 1 (by omega)
  exact ⟨h0, h3, hgll0, hgll3, by rw [hgll0]; exact h0.ne'⟩

end SubcellMomentAndWitnesses

end NumericalAnalysis.DiscontinuousGalerkin
