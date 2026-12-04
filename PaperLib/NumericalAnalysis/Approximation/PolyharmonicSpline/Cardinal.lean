module

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.SaddleSystem
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.MvPolynomial.Laplacian

/-!
# Cardinal PHS Lagrange Basis, Bayona Schur Formula, and Cubic Kernel Laplacian

This module develops the foundational analytic and algebraic machinery for Polyharmonic Spline
RBF-FD approximations built over `PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline`:

1. **Cardinal PHS Lagrange basis (`RadialBasis`)**: cardinal coefficients `phsCardinalCoeffs`,
   cardinal functions `phsCardinalBasis`, Kronecker-delta nodal property, exact cardinal expansion
   of `polyharmonicInterpolant`, polynomial reproduction and partition of unity, continuity and
   off-diagonal smoothness, and functional duality $w_i = L(\psi_i)$.
2. **Bayona's Schur-complement representation (`RadialBasis`)**: pure-RBF cardinal vector
   `rbfPureCardinal`, Schur Gram matrix `bayonaGramMatrix`, weight matrix `bayonaWeightMatrix`,
   Schur invertibility of $P^T A^{-1} P$, and Bayona's explicit cardinal identity
   $\boldsymbol{\psi}(z) = (I - W P^T)\hat{\boldsymbol{\psi}}(z) + W \mathbf{p}(z)$.
3. **Global $C^2$ regularity and exact Euclidean Laplacian of radial cubics (`RadialBasis`)**:
   global $C^2$ regularity of $z \mapsto \|z - y\|^3$ (including at $z = y$), exact closed-form
   Laplacian $\Delta(\|\cdot - y\|^3)(x) = 3(d + 1)\|x - y\|$ everywhere on $\mathbb{R}^d$, global
   $C^2$ regularity of cubic PHS interpolants and cardinal functions, and vanishing of the
   Laplacian at the center for centered monomials of degree $\ne 2$.

## Main declarations

* `RadialBasis.phsCardinalCoeffs`, `RadialBasis.phsCardinalBasis`,
  `RadialBasis.phsSaddleMatrix_mulVec_phsCardinalCoeffs`, `RadialBasis.phsCardinalBasis_node`,
  `RadialBasis.sum_phsCardinalCoeffs_mul_monomial_eq_zero`,
  `RadialBasis.phsCoeffs_eq_sum_mul_phsCardinalCoeffs`,
  `RadialBasis.polyharmonicInterpolant_eq_sum_cardinalBasis`,
  `RadialBasis.sum_cardinalBasis_mul_eq_of_mem_euclideanPolySubspace`,
  `RadialBasis.sum_phsCardinalBasis_eq_one`, `RadialBasis.continuous_phsCardinalBasis`,
  `RadialBasis.contDiffAt_phsCardinalBasis`,
  `RadialBasis.rbfFunctionalWeights_eq_apply_phsCardinalBasis`.
* `RadialBasis.rbfPureCardinal`, `RadialBasis.bayonaGramMatrix`, `RadialBasis.bayonaWeightMatrix`,
  `RadialBasis.isUnit_bayonaGramMatrix`, `RadialBasis.phsCardinalBasis_eq_bayona_formula`.
* `RadialBasis.contDiff_norm_cube`, `RadialBasis.contDiff_polyharmonicKernel_three`,
  `RadialBasis.laplacian_polyharmonicKernel_three`,
  `RadialBasis.contDiff_polyharmonicInterpolant_three`,
  `RadialBasis.contDiff_phsCardinalBasis_three`, `RadialBasis.centeredMonomial`,
  `RadialBasis.centeredMonomial_mem_euclideanPolySubspace`,
  `RadialBasis.laplacian_euclideanMonomial_zero`, `RadialBasis.laplacian_centeredMonomial_self`.
-/

@[expose] public section

open Function Matrix Set Filter Topology InnerProductSpace Laplacian
open scoped Matrix InnerProductSpace

namespace RadialBasis

/-! ### 1. Cardinal PHS Lagrange Basis -/

section CardinalBasis

/-- The saddle-point coefficient vector of the `i`-th cardinal PHS Lagrange function on stencil `x`,
solving `phsSaddleMatrix d ℓ deg x *ᵥ v = Sum.elim (Pi.single i 1) 0`. -/
noncomputable def phsCardinalCoeffs (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ :=
  (phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ Sum.elim (Pi.single i 1) 0

/-- Definitional formula for `RadialBasis.phsCardinalCoeffs`. -/
theorem phsCardinalCoeffs_def (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    phsCardinalCoeffs d ℓ deg x i =
      (phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ Sum.elim (Pi.single i 1) 0 := rfl

/-- The `i`-th cardinal polyharmonic spline Lagrange function $\psi_i(z)$ associated with stencil
`x`, taking value `1` at `x i` and `0` at `x j` for `j ≠ i` whenever the saddle-point matrix is
invertible. -/
noncomputable def phsCardinalBasis (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j, phsCardinalCoeffs d ℓ deg x i (Sum.inl j) * polyharmonicKernel ℓ z (x j) +
    ∑ α, phsCardinalCoeffs d ℓ deg x i (Sum.inr α) * euclideanMonomial d α.1 z

/-- Definitional formula for `RadialBasis.phsCardinalBasis`. -/
theorem phsCardinalBasis_def (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) (z : EuclideanSpace ℝ (Fin d)) :
    phsCardinalBasis d ℓ deg x i z =
      ∑ j, phsCardinalCoeffs d ℓ deg x i (Sum.inl j) * polyharmonicKernel ℓ z (x j) +
        ∑ α, phsCardinalCoeffs d ℓ deg x i (Sum.inr α) * euclideanMonomial d α.1 z := rfl

/-- When `phsSaddleMatrix d ℓ deg x` is invertible, `phsCardinalCoeffs d ℓ deg x i` solves the
cardinal saddle-point equation. -/
theorem phsSaddleMatrix_mulVec_phsCardinalCoeffs {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x)) (i : ι) :
    phsSaddleMatrix d ℓ deg x *ᵥ phsCardinalCoeffs d ℓ deg x i = Sum.elim (Pi.single i 1) 0 := by
  rw [phsCardinalCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

/-- **Kronecker-delta nodal property**: when `phsSaddleMatrix d ℓ deg x` is invertible,
$\psi_i(x_j) = \delta_{ij}$. -/
@[simp]
theorem phsCardinalBasis_node {d ℓ deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d ℓ deg x)) (i j : ι) :
    phsCardinalBasis d ℓ deg x i (x j) = if j = i then 1 else 0 := by
  have hsol := phsSaddleMatrix_mulVec_phsCardinalCoeffs hunit i
  have helim : phsCardinalCoeffs d ℓ deg x i =
      Sum.elim (fun k ↦ phsCardinalCoeffs d ℓ deg x i (Sum.inl k))
        (fun α ↦ phsCardinalCoeffs d ℓ deg x i (Sum.inr α)) := by
    ext k; cases k <;> rfl
  rw [helim, phsSaddleMatrix_mulVec_iff] at hsol
  simpa [phsCardinalBasis_def, Pi.single_apply] using hsol.1 j

/-- Vanishing polynomial moments of the cardinal radial coefficients. -/
theorem sum_phsCardinalCoeffs_mul_monomial_eq_zero {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x)) (i : ι)
    (α : MvPolynomial.PrincipalLattice d deg) :
    ∑ j, phsCardinalCoeffs d ℓ deg x i (Sum.inl j) * euclideanMonomial d α.1 (x j) = 0 := by
  have hsol := phsSaddleMatrix_mulVec_phsCardinalCoeffs hunit i
  have helim : phsCardinalCoeffs d ℓ deg x i =
      Sum.elim (fun k ↦ phsCardinalCoeffs d ℓ deg x i (Sum.inl k))
        (fun β ↦ phsCardinalCoeffs d ℓ deg x i (Sum.inr β)) := by
    ext k; cases k <;> rfl
  rw [helim, phsSaddleMatrix_mulVec_iff] at hsol
  exact hsol.2 α

/-- Linear decomposition of `phsCoeffs` in terms of `phsCardinalCoeffs`. -/
theorem phsCoeffs_eq_sum_mul_phsCardinalCoeffs (d ℓ deg : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ι ⊕ MvPolynomial.PrincipalLattice d deg) :
    phsCoeffs d ℓ deg x f k = ∑ i, f (x i) * phsCardinalCoeffs d ℓ deg x i k := by
  have hrhs : Sum.elim (fun j ↦ f (x j)) (0 : MvPolynomial.PrincipalLattice d deg → ℝ) =
      ∑ i, f (x i) •
        Sum.elim (Pi.single i (1 : ℝ)) (0 : MvPolynomial.PrincipalLattice d deg → ℝ) := by
    ext j
    cases j with
    | inl j =>
      simp only [Sum.elim_inl, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    | inr α => simp
  rw [phsCoeffs_def, hrhs]
  have hlin : (phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ
        ∑ i, f (x i) • Sum.elim (Pi.single i (1 : ℝ))
          (0 : MvPolynomial.PrincipalLattice d deg → ℝ) =
      ∑ i, f (x i) • phsCardinalCoeffs d ℓ deg x i := by
    change Matrix.mulVecLin (phsSaddleMatrix d ℓ deg x)⁻¹ _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
  rw [hlin]
  simp [Finset.sum_apply, smul_eq_mul]

/-- **Cardinal Lagrange representation of the PHS interpolant**: for any function `f`,
$\hat{f}(z) = \sum_i f(x_i) \psi_i(z)$. -/
theorem polyharmonicInterpolant_eq_sum_cardinalBasis (d ℓ deg : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    polyharmonicInterpolant d ℓ deg x f z = ∑ i, f (x i) * phsCardinalBasis d ℓ deg x i z := by
  rw [polyharmonicInterpolant_def]
  simp_rw [phsCoeffs_eq_sum_mul_phsCardinalCoeffs, phsCardinalBasis_def, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring

/-- **Polynomial reproduction in cardinal form**: when `phsSaddleMatrix d ℓ deg x` is invertible,
$\sum_i p(x_i) \psi_i(z) = p(z)$ for every $p \in \Pi_{\mathrm{deg}}(\mathbb{R}^d)$. -/
theorem sum_cardinalBasis_mul_eq_of_mem_euclideanPolySubspace {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d deg)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∑ i, p (x i) * phsCardinalBasis d ℓ deg x i z = p z := by
  rw [← polyharmonicInterpolant_eq_sum_cardinalBasis]
  exact polyharmonicInterpolant_eq_of_mem_euclideanPolySubspace hunit hp z

/-- **Partition of unity**: when `phsSaddleMatrix d ℓ deg x` is invertible,
$\sum_i \psi_i(z) = 1$ everywhere. -/
theorem sum_phsCardinalBasis_eq_one {d ℓ deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    (z : EuclideanSpace ℝ (Fin d)) :
    ∑ i, phsCardinalBasis d ℓ deg x i z = 1 := by
  simpa using sum_cardinalBasis_mul_eq_of_mem_euclideanPolySubspace hunit
    (const_mem_euclideanPolySubspace d deg 1) z

/-- Global continuity of `phsCardinalBasis d ℓ deg x i` for every order $\ell \ge 1$. -/
theorem continuous_phsCardinalBasis {d ℓ deg : ℕ} (hℓ : 0 < ℓ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    Continuous (phsCardinalBasis d ℓ deg x i) := by
  rw [show phsCardinalBasis d ℓ deg x i = fun z ↦
      ∑ j, phsCardinalCoeffs d ℓ deg x i (Sum.inl j) * polyharmonicKernel ℓ z (x j) +
        ∑ α, phsCardinalCoeffs d ℓ deg x i (Sum.inr α) * euclideanMonomial d α.1 z from
    funext (phsCardinalBasis_def d ℓ deg x i)]
  refine (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul ?_).add
    (continuous_finsetSum Finset.univ fun α _ ↦
      continuous_const.mul (contDiff_euclideanMonomial d α.1 0).continuous)
  exact (continuous_polyharmonicKernel hℓ).comp (continuous_id.prodMk continuous_const)

/-- Off-node $C^n$ smoothness of `phsCardinalBasis d ℓ deg x i` at every `z ∉ Set.range x`. -/
theorem contDiffAt_phsCardinalBasis {d ℓ deg : ℕ} (n : WithTop ℕ∞) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)} (i : ι) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∉ Set.range x) :
    ContDiffAt ℝ n (phsCardinalBasis d ℓ deg x i) z := by
  rw [show phsCardinalBasis d ℓ deg x i = fun w ↦
      ∑ j, phsCardinalCoeffs d ℓ deg x i (Sum.inl j) * polyharmonicKernel ℓ w (x j) +
        ∑ α, phsCardinalCoeffs d ℓ deg x i (Sum.inr α) * euclideanMonomial d α.1 w from
    funext (phsCardinalBasis_def d ℓ deg x i)]
  refine (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul ?_).add
    (ContDiffAt.sum fun α _ ↦
      contDiffAt_const.mul (contDiff_euclideanMonomial d α.1 n).contDiffAt)
  exact contDiffAt_polyharmonicKernel ℓ n (fun h ↦ hz ⟨j, h.symm⟩)

/-- **Exact functional-weight duality on cardinal basis**: for every linear functional `L`,
the RBF functional weights equal $w_i = L(\psi_i)$. -/
theorem rbfFunctionalWeights_eq_apply_phsCardinalBasis {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] ℝ) (i : ι) :
    rbfFunctionalWeights d ℓ deg x
        (fun j ↦ L fun z ↦ polyharmonicKernel ℓ z (x j))
        (fun α ↦ L (euclideanMonomial d α.1)) i =
      L (phsCardinalBasis d ℓ deg x i) := by
  let M := phsSaddleMatrix d ℓ deg x
  let mΦ : ι → ℝ := fun j ↦ L fun z ↦ polyharmonicKernel ℓ z (x j)
  let mP : MvPolynomial.PrincipalLattice d deg → ℝ := fun α ↦ L (euclideanMonomial d α.1)
  let u : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ := M⁻¹ *ᵥ Sum.elim mΦ mP
  let v : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ := phsCardinalCoeffs d ℓ deg x i
  have hMu : M *ᵥ u = Sum.elim mΦ mP := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have hMv : M *ᵥ v = Sum.elim (Pi.single i 1) 0 := phsSaddleMatrix_mulVec_phsCardinalCoeffs hunit i
  have hdual : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
    calc
      u ⬝ᵥ (M *ᵥ v) = (u ᵥ* M) ⬝ᵥ v := Matrix.dotProduct_mulVec u M v
      _ = (Mᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = (M *ᵥ u) ⬝ᵥ v := by rw [isSymm_phsSaddleMatrix d ℓ deg x]
      _ = v ⬝ᵥ (M *ᵥ u) := dotProduct_comm _ _
  rw [hMv, hMu] at hdual
  have hdot : u (Sum.inl i) =
      ∑ j, v (Sum.inl j) * mΦ j + ∑ α, v (Sum.inr α) * mP α := by
    simpa [dotProduct, Fintype.sum_sum_type, Pi.single_apply] using hdual
  have hfun : phsCardinalBasis d ℓ deg x i =
      (∑ j, v (Sum.inl j) • fun z ↦ polyharmonicKernel ℓ z (x j)) +
        ∑ α, v (Sum.inr α) • euclideanMonomial d α.1 := by
    ext z; simp [phsCardinalBasis_def, v, Finset.sum_apply]
  rw [rbfFunctionalWeights_def, hfun, map_add, map_sum, map_sum]
  simpa [u, mΦ, mP, map_smul, smul_eq_mul] using hdot

/-! ### 2. Bayona's Explicit Schur-Complement Cardinal Formula -/

/-- The pure-RBF cardinal vector $\hat{\boldsymbol{\psi}}(z) = A^{-1}\boldsymbol{\phi}(z)$. -/
noncomputable def rbfPureCardinal (ℓ : ℕ) {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) : ι → ℝ :=
  (phsKernelMatrix ℓ x)⁻¹ *ᵥ fun j ↦ polyharmonicKernel ℓ z (x j)

/-- Definitional formula for `RadialBasis.rbfPureCardinal`. -/
theorem rbfPureCardinal_def (ℓ : ℕ) {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    rbfPureCardinal ℓ x z =
      (phsKernelMatrix ℓ x)⁻¹ *ᵥ fun j ↦ polyharmonicKernel ℓ z (x j) := rfl

/-- The negative Schur-complement Gram matrix $G = P^T A^{-1} P$ in Bayona's formulation. -/
noncomputable def bayonaGramMatrix (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    Matrix (MvPolynomial.PrincipalLattice d deg) (MvPolynomial.PrincipalLattice d deg) ℝ :=
  (polyEvalMatrix d deg x)ᵀ * (phsKernelMatrix ℓ x)⁻¹ * polyEvalMatrix d deg x

/-- Definitional formula for `RadialBasis.bayonaGramMatrix`. -/
theorem bayonaGramMatrix_def (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    bayonaGramMatrix d ℓ deg x =
      (polyEvalMatrix d deg x)ᵀ * (phsKernelMatrix ℓ x)⁻¹ * polyEvalMatrix d deg x := rfl

/-- Bayona's polynomial projection weight matrix $W = A^{-1} P (P^T A^{-1} P)^{-1}$. -/
noncomputable def bayonaWeightMatrix (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    Matrix ι (MvPolynomial.PrincipalLattice d deg) ℝ :=
  (phsKernelMatrix ℓ x)⁻¹ * polyEvalMatrix d deg x * (bayonaGramMatrix d ℓ deg x)⁻¹

/-- Definitional formula for `RadialBasis.bayonaWeightMatrix`. -/
theorem bayonaWeightMatrix_def (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    bayonaWeightMatrix d ℓ deg x =
      (phsKernelMatrix ℓ x)⁻¹ * polyEvalMatrix d deg x * (bayonaGramMatrix d ℓ deg x)⁻¹ := rfl

/-- **Schur-complement invertibility of $P^T A^{-1} P$**: whenever both `phsKernelMatrix ℓ x` and
`phsSaddleMatrix d ℓ deg x` are invertible, `bayonaGramMatrix d ℓ deg x` is invertible. -/
theorem isUnit_bayonaGramMatrix {d ℓ deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)}
    (hA : IsUnit (phsKernelMatrix ℓ x)) (hM : IsUnit (phsSaddleMatrix d ℓ deg x)) :
    IsUnit (bayonaGramMatrix d ℓ deg x) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (LinearMap.ker_eq_bot (f := Matrix.mulVecLin (bayonaGramMatrix d ℓ deg x))).mp ?_
  rw [Submodule.eq_bot_iff]
  intro a ha
  have hGa : bayonaGramMatrix d ℓ deg x *ᵥ a = 0 := LinearMap.mem_ker.mp ha
  let A := phsKernelMatrix ℓ x
  let P := polyEvalMatrix d deg x
  let c : ι → ℝ := -(A⁻¹ *ᵥ (P *ᵥ a))
  have hMc : phsSaddleMatrix d ℓ deg x *ᵥ Sum.elim c a = 0 := by
    rw [phsSaddleMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
    have hL : (Sum.elim c a) ∘ Sum.inl = c := funext fun _ ↦ rfl
    have hR : (Sum.elim c a) ∘ Sum.inr = a := funext fun _ ↦ rfl
    rw [hL, hR]
    ext k
    cases k with
    | inl i =>
      change (A *ᵥ c + P *ᵥ a) i = 0
      have hAc : A *ᵥ c = -(P *ᵥ a) := by
        dsimp [c]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA), Matrix.one_mulVec]
      simp [hAc]
    | inr α =>
      change (Pᵀ *ᵥ c) α = 0
      have hPc : Pᵀ *ᵥ c = -(bayonaGramMatrix d ℓ deg x *ᵥ a) := by
        dsimp [c]
        rw [Matrix.mulVec_neg, bayonaGramMatrix_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      simp [hPc, hGa]
  have hv0 : Sum.elim c a = 0 :=
    (Matrix.mulVec_injective_iff_isUnit.mpr hM) (by rw [hMc, Matrix.mulVec_zero])
  exact funext fun α ↦ congrFun hv0 (Sum.inr α)

/-- **Bayona's explicit cardinal-function formula**: whenever both `phsKernelMatrix ℓ x` and
`phsSaddleMatrix d ℓ deg x` are invertible,
$$\boldsymbol{\psi}(z) = (I - W P^T) \hat{\boldsymbol{\psi}}(z) + W \mathbf{p}(z).$$ -/
theorem phsCardinalBasis_eq_bayona_formula {d ℓ deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)}
    (hA : IsUnit (phsKernelMatrix ℓ x)) (hM : IsUnit (phsSaddleMatrix d ℓ deg x))
    (z : EuclideanSpace ℝ (Fin d)) :
    (fun i ↦ phsCardinalBasis d ℓ deg x i z) =
      ((1 : Matrix ι ι ℝ) - bayonaWeightMatrix d ℓ deg x * (polyEvalMatrix d deg x)ᵀ) *ᵥ
          rbfPureCardinal ℓ x z +
        bayonaWeightMatrix d ℓ deg x *ᵥ fun α ↦ euclideanMonomial d α.1 z := by
  let A := phsKernelMatrix ℓ x
  let P := polyEvalMatrix d deg x
  let G := bayonaGramMatrix d ℓ deg x
  let W := bayonaWeightMatrix d ℓ deg x
  let φ : ι → ℝ := fun j ↦ polyharmonicKernel ℓ z (x j)
  let pvec : MvPolynomial.PrincipalLattice d deg → ℝ := fun α ↦ euclideanMonomial d α.1 z
  have hG : IsUnit G := isUnit_bayonaGramMatrix hA hM
  have hAAinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hGGinv : G * G⁻¹ = 1 :=
    Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG)
  have hPTW : Pᵀ * W = 1 := by
    dsimp [W]
    rw [bayonaWeightMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact hGGinv
  let ψB : ι → ℝ := ((1 : Matrix ι ι ℝ) - W * Pᵀ) *ᵥ rbfPureCardinal ℓ x z + W *ᵥ pvec
  let γB : MvPolynomial.PrincipalLattice d deg → ℝ :=
    G⁻¹ *ᵥ (Pᵀ *ᵥ rbfPureCardinal ℓ x z - pvec)
  have hsol : phsSaddleMatrix d ℓ deg x *ᵥ Sum.elim ψB γB = Sum.elim φ pvec := by
    rw [phsSaddleMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
    have hL : (Sum.elim ψB γB) ∘ Sum.inl = ψB := funext fun _ ↦ rfl
    have hR : (Sum.elim ψB γB) ∘ Sum.inr = γB := funext fun _ ↦ rfl
    rw [hL, hR]
    ext k
    cases k with
    | inl i =>
      change (A *ᵥ ψB + P *ᵥ γB) i = φ i
      have hAW : A * W = P * G⁻¹ := by
        dsimp [W]
        rw [bayonaWeightMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAAinv, Matrix.one_mul]
      have hAψ : A *ᵥ ψB = φ - P *ᵥ (G⁻¹ *ᵥ (Pᵀ *ᵥ rbfPureCardinal ℓ x z)) +
          P *ᵥ (G⁻¹ *ᵥ pvec) := by
        dsimp [ψB]
        rw [Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hAW,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          rbfPureCardinal_def, Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
      have hPγ : P *ᵥ γB = P *ᵥ (G⁻¹ *ᵥ (Pᵀ *ᵥ rbfPureCardinal ℓ x z)) - P *ᵥ (G⁻¹ *ᵥ pvec) := by
        dsimp [γB]; rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
      have hsum : A *ᵥ ψB + P *ᵥ γB = φ := by rw [hAψ, hPγ]; abel
      exact congrFun hsum i
    | inr α =>
      change (Pᵀ *ᵥ ψB) α = pvec α
      have hPψ : Pᵀ *ᵥ ψB = pvec := by
        dsimp [ψB]
        rw [Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPTW, Matrix.one_mul,
          Matrix.one_mulVec, sub_self, zero_add]
      exact congrFun hPψ α
  have hinv : Sum.elim ψB γB = (phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ Sum.elim φ pvec := by
    have hmul := congrArg ((phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ ·) hsol
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM), Matrix.one_mulVec] at hmul
    exact hmul
  ext i
  have heval := rbfFunctionalWeights_eq_apply_phsCardinalBasis hM (LinearMap.proj (R := ℝ) z) i
  have heq_w : rbfFunctionalWeights d ℓ deg x φ pvec i = ψB i := by
    rw [rbfFunctionalWeights_def, ← hinv]; rfl
  exact heval.symm.trans heq_w

end CardinalBasis

/-! ### 3. Global $C^2$ Regularity and Exact Euclidean Laplacian of Radial Cubics -/

section CubicLaplacian

private lemma hasFDerivAt_norm_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun z : E ↦ ‖z‖) ((‖x‖⁻¹) • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsqrt := (Real.hasDerivAt_sqrt (pow_pos (norm_pos_iff.mpr hx) 2).ne').hasFDerivAt.comp x hsq
  have hfun : (fun x : ℝ ↦ Real.sqrt x) ∘ (fun z : E ↦ ‖z‖ ^ 2) = fun z : E ↦ ‖z‖ :=
    funext fun z ↦ Real.sqrt_sq (norm_nonneg z)
  rw [hfun] at hsqrt
  convert hsqrt using 1
  ext v
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
    Real.sqrt_sq (norm_nonneg x)]
  field_simp [hx0]

private lemma hasFDerivAt_norm_cube {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) :
    HasFDerivAt (fun z : E ↦ ‖z‖ ^ 3) ((3 * ‖x‖) • innerSL ℝ x) x := by
  by_cases hx : x = 0
  · subst hx
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [norm_zero, zero_pow (by norm_num : 3 ≠ 0), sub_zero, mul_zero, zero_smul,
      zero_apply, zero_add]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : E) (Real.sqrt_pos.mpr hc)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hsq : ‖h‖ ^ 2 ≤ c := by
      have hlt : ‖h‖ ^ 2 < Real.sqrt c ^ 2 :=
        pow_lt_pow_left₀ hh (norm_nonneg h) (by norm_num)
      rw [Real.sq_sqrt hc.le] at hlt
      exact hlt.le
    calc
      ‖‖h‖ ^ 3‖ = ‖h‖ ^ 2 * ‖h‖ := by rw [Real.norm_of_nonneg (by positivity)]; ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg h)
  · have hpow := (hasDerivAt_pow 3 ‖x‖).hasFDerivAt.comp x (hasFDerivAt_norm_real hx)
    have heq : (ContinuousLinearMap.toSpanSingleton ℝ ((3 : ℕ) * ‖x‖ ^ (3 - 1))).comp
        ((‖x‖⁻¹) • innerSL ℝ x) = (3 * ‖x‖) • innerSL ℝ x := by
      ext v
      have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_apply, smul_eq_mul, Nat.cast_ofNat]
      field_simp [hx0]
      norm_num
      ring
    exact heq ▸ hpow

private noncomputable def realInnerCLM (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : E →L[ℝ] E →L[ℝ] ℝ :=
  innerSL ℝ

private lemma hasFDerivAt_norm_smul_innerSL_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    HasFDerivAt (fun z : E ↦ (3 * ‖z‖) • innerSL ℝ z) (0 : E →L[ℝ] E →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [norm_zero, mul_zero, zero_smul, sub_zero, zero_apply, zero_add]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hc (by norm_num : (0 : ℝ) < 3))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hle : ‖(3 * ‖h‖) • innerSL ℝ h‖ ≤ 3 * ‖h‖ * ‖h‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg h) fun v ↦
      by simpa [innerSL_apply_apply] using abs_real_inner_le_norm h v) (by positivity)
  calc
    ‖(3 * ‖h‖) • innerSL ℝ h‖ ≤ (3 * ‖h‖) * ‖h‖ := hle
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)

private lemma hasFDerivAt_norm_smul_innerSL_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun z : E ↦ (3 * ‖z‖) • innerSL ℝ z)
      (ContinuousLinearMap.smulRight ((3 * ‖x‖⁻¹) • innerSL ℝ x) (innerSL ℝ x) +
        (3 * ‖x‖) • realInnerCLM E) x := by
  have hnorm : HasFDerivAt (fun z : E ↦ 3 * ‖z‖) ((3 * ‖x‖⁻¹) • innerSL ℝ x) x := by
    have h1 := (hasFDerivAt_norm_real hx).const_mul (3 : ℝ)
    convert h1 using 1
    rw [smul_smul]
  have hlin : HasFDerivAt (fun z : E ↦ innerSL ℝ z) (realInnerCLM E) x :=
    (realInnerCLM E).hasFDerivAt
  have hsmul := hnorm.smul hlin
  convert hsmul using 1
  ext u v
  simp [realInnerCLM, innerSL_apply_apply]
  ring

/-- Global $C^2$ regularity of $z \mapsto \|z\|^3$ on any real inner product space, including at
the origin $z = 0$. -/
theorem contDiff_norm_cube {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiff ℝ 2 (fun z : E ↦ ‖z‖ ^ 3) := by
  have hf1 : fderiv ℝ (fun z : E ↦ ‖z‖ ^ 3) = fun z ↦ (3 * ‖z‖) • innerSL ℝ z :=
    funext fun z ↦ (hasFDerivAt_norm_cube z).fderiv
  have hdiff1 : Differentiable ℝ (fun z : E ↦ ‖z‖ ^ 3) :=
    fun z ↦ (hasFDerivAt_norm_cube z).differentiableAt
  have hdiff2 : Differentiable ℝ (fun z : E ↦ (3 * ‖z‖) • innerSL ℝ z) := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; exact hasFDerivAt_norm_smul_innerSL_zero.differentiableAt
    · exact (hasFDerivAt_norm_smul_innerSL_ne_zero hz).differentiableAt
  have hcont2 : Continuous (fderiv ℝ (fun z : E ↦ (3 * ‖z‖) • innerSL ℝ z)) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / 6, div_pos hε (by norm_num), fun z hz ↦ ?_⟩
      rw [dist_zero_right] at hz
      have hf0 : fderiv ℝ (fun w : E ↦ (3 * ‖w‖) • innerSL ℝ w) 0 = 0 :=
        hasFDerivAt_norm_smul_innerSL_zero.fderiv
      rw [hf0, dist_zero_right]
      by_cases hz0 : z = 0
      · subst hz0; simp [hf0, hε]
      · rw [(hasFDerivAt_norm_smul_innerSL_ne_zero hz0).fderiv]
        have h1 : ‖ContinuousLinearMap.smulRight ((3 * ‖z‖⁻¹) • innerSL ℝ z) (innerSL ℝ z)‖ ≤
            3 * ‖z‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
          simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
            smul_eq_mul, Real.norm_eq_abs, abs_mul]
          have hzu : |⟪z, u⟫_ℝ| ≤ ‖z‖ * ‖u‖ := abs_real_inner_le_norm z u
          have hzv : |⟪z, v⟫_ℝ| ≤ ‖z‖ * ‖v‖ := abs_real_inner_le_norm z v
          have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (inv_pos.mpr hnz)]
          calc
            3 * ‖z‖⁻¹ * |⟪z, u⟫_ℝ| * |⟪z, v⟫_ℝ|
                ≤ 3 * ‖z‖⁻¹ * (‖z‖ * ‖u‖) * (‖z‖ * ‖v‖) := by gcongr
            _ = 3 * ‖z‖ * ‖u‖ * ‖v‖ := by field_simp [hnz.ne']
        have h2 : ‖(3 * ‖z‖) • realInnerCLM E‖ ≤ 3 * ‖z‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
          simp only [smul_apply, realInnerCLM, smul_eq_mul, Real.norm_eq_abs, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_norm]
          calc
            3 * ‖z‖ * |((innerSL ℝ) u) v| ≤ 3 * ‖z‖ * (‖u‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left
                (by simpa [innerSL_apply_apply] using abs_real_inner_le_norm u v) (by positivity)
            _ = 3 * ‖z‖ * ‖u‖ * ‖v‖ := by ring
        calc
          ‖ContinuousLinearMap.smulRight ((3 * ‖z‖⁻¹) • innerSL ℝ z) (innerSL ℝ z) +
              (3 * ‖z‖) • realInnerCLM E‖
              ≤ 3 * ‖z‖ + 3 * ‖z‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
          _ = 6 * ‖z‖ := by ring
          _ < ε := by linarith
    · have hnhd : fderiv ℝ (fun z : E ↦ (3 * ‖z‖) • innerSL ℝ z) =ᶠ[𝓝 x]
          fun z ↦ ContinuousLinearMap.smulRight ((3 * ‖z‖⁻¹) • innerSL ℝ z) (innerSL ℝ z) +
            (3 * ‖z‖) • realInnerCLM E := by
        filter_upwards [isOpen_ne.mem_nhds hx] with z hz
        exact (hasFDerivAt_norm_smul_innerSL_ne_zero hz).fderiv
      refine ContinuousAt.congr ?_ hnhd.symm
      have h1 : ContinuousAt (fun z : E ↦ (3 * ‖z‖⁻¹) • innerSL ℝ z) x :=
        (continuousAt_const.mul (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx))).smul
          (realInnerCLM E).continuous.continuousAt
      have h2 : ContinuousAt (fun z : E ↦ innerSL ℝ z) x :=
        (realInnerCLM E).continuous.continuousAt
      have hsmulRight : ContinuousAt
          (fun z : E ↦ ContinuousLinearMap.smulRight ((3 * ‖z‖⁻¹) • innerSL ℝ z) (innerSL ℝ z))
          x :=
        (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).continuous₂.continuousAt.comp
          (h1.prodMk h2)
      exact hsmulRight.add
        ((continuousAt_const.mul continuousAt_id.norm).smul
          (continuousAt_const (y := realInnerCLM E)))
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨hdiff1, by simp, ?_⟩
  rw [hf1]
  exact contDiff_one_iff_fderiv.mpr ⟨hdiff2, hcont2⟩

/-- Global $C^2$ regularity of the cubic polyharmonic kernel `z ↦ polyharmonicKernel 3 z y`. -/
theorem contDiff_polyharmonicKernel_three {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y : E) :
    ContDiff ℝ 2 (fun z : E ↦ polyharmonicKernel 3 z y) := by
  have hfun : (fun z : E ↦ polyharmonicKernel 3 z y) = fun z ↦ ‖z - y‖ ^ 3 :=
    funext fun z ↦ by rw [polyharmonicKernel_def, polyharmonicProfile_of_odd (by decide)]
  rw [hfun]
  exact contDiff_norm_cube.comp (contDiff_id.sub contDiff_const)

/-- **Exact closed-form Euclidean Laplacian of the radial cubic kernel**: for every
`x y : EuclideanSpace ℝ (Fin d)` (including $x = y$),
$$\Delta(\|\cdot - y\|^3)(x) = 3 (d + 1) \|x - y\|.$$ -/
theorem laplacian_polyharmonicKernel_three {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    Δ (fun z : EuclideanSpace ℝ (Fin d) ↦ polyharmonicKernel 3 z y) x =
      3 * ((d : ℝ) + 1) * ‖x - y‖ := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ polyharmonicKernel 3 z y) =
      fun z ↦ ‖z - y‖ ^ 3 :=
    funext fun z ↦ by rw [polyharmonicKernel_def, polyharmonicProfile_of_odd (by decide)]
  rw [hfun]
  have htrans : Δ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - y‖ ^ 3) x =
      Δ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 3) (x - y) := by
    have h := congrFun
      (TauCeti.laplacian_comp_add_right (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 3) (-y)) x
    simpa [sub_eq_add_neg] using h
  rw [htrans]
  generalize x - y = u
  have hf1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 3) =
      fun z ↦ (3 * ‖z‖) • innerSL ℝ z :=
    funext fun z ↦ (hasFDerivAt_norm_cube z).fderiv
  rw [TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply, hf1]
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  by_cases hu : u = 0
  · subst hu
    rw [hasFDerivAt_norm_smul_innerSL_zero.fderiv]
    simp
  · rw [(hasFDerivAt_norm_smul_innerSL_ne_zero hu).fderiv]
    have hsq : ∑ i, ⟪u, b i⟫_ℝ ^ 2 = ‖u‖ ^ 2 := by
      simpa [real_inner_comm] using b.sum_sq_inner_right u
    have hcard : (Finset.univ : Finset (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))))).card =
        d := by simp
    have hsum : ∑ i,
        (3 * ‖u‖⁻¹ * ⟪u, b i⟫_ℝ * ⟪u, b i⟫_ℝ + 3 * ‖u‖ * ⟪b i, b i⟫_ℝ) =
        3 * ‖u‖⁻¹ * ‖u‖ ^ 2 + 3 * ‖u‖ * (d : ℝ) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · calc
          ∑ i, 3 * ‖u‖⁻¹ * ⟪u, b i⟫_ℝ * ⟪u, b i⟫_ℝ
              = 3 * ‖u‖⁻¹ * ∑ i, ⟪u, b i⟫_ℝ ^ 2 := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = 3 * ‖u‖⁻¹ * ‖u‖ ^ 2 := by rw [hsq]
      · simp [b.orthonormal.1, hcard, mul_comm]
    have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    calc
      ∑ i,
          (ContinuousLinearMap.smulRight ((3 * ‖u‖⁻¹) • innerSL ℝ u) (innerSL ℝ u) +
            (3 * ‖u‖) • realInnerCLM (EuclideanSpace ℝ (Fin d))) (b i) (b i)
          = ∑ i, (3 * ‖u‖⁻¹ * ⟪u, b i⟫_ℝ * ⟪u, b i⟫_ℝ + 3 * ‖u‖ * ⟪b i, b i⟫_ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change (3 * ‖u‖⁻¹ * ⟪u, b i⟫_ℝ) * ⟪u, b i⟫_ℝ + 3 * ‖u‖ * ⟪b i, b i⟫_ℝ = _
            ring
      _ = 3 * ‖u‖⁻¹ * ‖u‖ ^ 2 + 3 * ‖u‖ * (d : ℝ) := hsum
      _ = 3 * ((d : ℝ) + 1) * ‖u‖ := by field_simp [hnu]; ring

/-- Global $C^2$ regularity of the cubic PHS interpolant `polyharmonicInterpolant d 3`. -/
theorem contDiff_polyharmonicInterpolant_three {d deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ContDiff ℝ 2 (polyharmonicInterpolant d 3 deg x f) := by
  rw [show polyharmonicInterpolant d 3 deg x f = fun z ↦
      ∑ i, phsCoeffs d 3 deg x f (Sum.inl i) * polyharmonicKernel 3 z (x i) +
        ∑ α, phsCoeffs d 3 deg x f (Sum.inr α) * euclideanMonomial d α.1 z from
    funext (polyharmonicInterpolant_def d 3 deg x f)]
  refine (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_polyharmonicKernel_three (x i))).add
    (ContDiff.sum fun α _ ↦ contDiff_const.mul (contDiff_euclideanMonomial d α.1 2))

/-- Global $C^2$ regularity of each cubic PHS cardinal basis function `phsCardinalBasis d 3`. -/
theorem contDiff_phsCardinalBasis_three {d deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    ContDiff ℝ 2 (phsCardinalBasis d 3 deg x i) := by
  rw [show phsCardinalBasis d 3 deg x i = fun z ↦
      ∑ j, phsCardinalCoeffs d 3 deg x i (Sum.inl j) * polyharmonicKernel 3 z (x j) +
        ∑ α, phsCardinalCoeffs d 3 deg x i (Sum.inr α) * euclideanMonomial d α.1 z from
    funext (phsCardinalBasis_def d 3 deg x i)]
  refine (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_polyharmonicKernel_three (x j))).add
    (ContDiff.sum fun α _ ↦ contDiff_const.mul (contDiff_euclideanMonomial d α.1 2))

/-- **Vanishing of the Laplacian at the origin for monomials of degree $\ne 2$**: if
$\sum_j \alpha_j \ne 2$, then $\Delta (z \mapsto z^\alpha)(0) = 0$. -/
theorem laplacian_euclideanMonomial_zero {d : ℕ} {α : Fin d → ℕ}
    (hdeg : ∑ j : Fin d, α j ≠ 2) :
    Δ (euclideanMonomial d α) (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  classical
  let s : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm α
  have hs_apply : ∀ k : Fin d, s k = α k := fun _ ↦ rfl
  have hfun : euclideanMonomial d α =
      fun x : EuclideanSpace ℝ (Fin d) ↦
        MvPolynomial.eval (x : Fin d → ℝ) (MvPolynomial.monomial s (1 : ℝ)) := by
    ext x
    rw [euclideanMonomial_def, MvPolynomial.eval_monomial, one_mul,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
    · rfl
    · intro j _; simp
  rw [hfun, MvPolynomial.laplacian_eval_euclidean]
  dsimp only
  rw [MvPolynomial.laplacian_apply, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial]
  let t : Fin d →₀ ℕ := s - Finsupp.single j 1 - Finsupp.single j 1
  have ht_apply : ∀ k : Fin d, t k = if k = j then α k - 2 else α k := fun k ↦ by
    simp only [t, Finsupp.tsub_apply, Finsupp.single_apply, hs_apply]
    split_ifs <;> omega
  by_cases hj : α j ≥ 2
  · have hsum_sub : ∑ k : Fin d, t k = (∑ k : Fin d, α k) - 2 := by
      simp_rw [ht_apply]
      have hsplit : ∑ k : Fin d, α k = α j + ∑ k ∈ Finset.univ.erase j, α k :=
        (Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)).symm
      have hsplit2 : ∑ k : Fin d, (if k = j then α k - 2 else α k) =
          (α j - 2) + ∑ k ∈ Finset.univ.erase j, α k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [↓reduceIte]
        congr 1
        exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
      omega
    have hpos : ∃ k : Fin d, t k ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ k : Fin d, t k = 0 := Finset.sum_eq_zero fun k _ ↦ hall k
      rw [hsum_sub] at h0
      have hge : 2 ≤ ∑ k : Fin d, α k := le_trans hj
        (Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
      omega
    obtain ⟨k, hk⟩ := hpos
    change MvPolynomial.eval ((0 : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ)
        (MvPolynomial.monomial t _) = 0
    rw [MvPolynomial.eval_monomial]
    have hzero : (t.prod fun i n ↦ ((0 : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ) i ^ n) = 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hk) (by simp [zero_pow hk])
    rw [hzero, mul_zero]
  · let s₁ : Fin d →₀ ℕ := s - Finsupp.single j 1
    have hs₁j : s₁ j = α j - 1 := by simp [s₁, Finsupp.tsub_apply, hs_apply]
    have hcase : s j = 0 ∨ s₁ j = 0 := by rw [hs_apply, hs₁j]; omega
    rw [MvPolynomial.eval_monomial]
    rcases hcase with h0 | h1
    · simp [h0]
    · simp [s₁] at h1; simp [h1]

/-- Centered monomial $p_{x_0, \alpha}(z) = (z - x_0)^\alpha$ around a base point `x₀`. -/
def centeredMonomial (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℕ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  euclideanMonomial d α (z - x₀)

/-- Definitional formula for `RadialBasis.centeredMonomial`. -/
theorem centeredMonomial_def (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    centeredMonomial d x₀ α z = euclideanMonomial d α (z - x₀) := rfl

/-- Centered monomials of total degree at most `deg` belong to `euclideanPolySubspace d deg`. -/
theorem centeredMonomial_mem_euclideanPolySubspace {d deg : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {α : Fin d → ℕ} (hα : ∑ j : Fin d, α j ≤ deg) :
    centeredMonomial d x₀ α ∈ euclideanPolySubspace d deg := by
  have hfun : centeredMonomial d x₀ α =
      fun z : EuclideanSpace ℝ (Fin d) ↦
        euclideanMonomial d α
          ((LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin d))) z + (-x₀)) := by
    ext z; simp [centeredMonomial_def, sub_eq_add_neg]
  rw [hfun]
  exact comp_linearMap_add_mem_euclideanPolySubspace
    (euclideanMonomial_mem_euclideanPolySubspace hα) LinearMap.id (-x₀)

/-- Vanishing of the Laplacian of a centered monomial at its center `x₀` for degree $\ne 2$. -/
theorem laplacian_centeredMonomial_self {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {α : Fin d → ℕ}
    (hdeg : ∑ j : Fin d, α j ≠ 2) :
    Δ (centeredMonomial d x₀ α) x₀ = 0 := by
  have h := congrFun (TauCeti.laplacian_comp_add_right (euclideanMonomial d α) (-x₀)) x₀
  have hfun : centeredMonomial d x₀ α = fun z ↦ euclideanMonomial d α (z + (-x₀)) := by
    ext z; simp [centeredMonomial_def, sub_eq_add_neg]
  rw [hfun, h, add_neg_cancel]
  exact laplacian_euclideanMonomial_zero hdeg

end CubicLaplacian

end RadialBasis
