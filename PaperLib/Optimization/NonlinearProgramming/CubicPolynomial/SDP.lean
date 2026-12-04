module

public import PaperLib.Optimization.NonlinearProgramming.CubicPolynomial.LocalMin

import Mathlib.Data.Matrix.Block
import TauCeti.Analysis.Matrix.SchurComplement

/-!
# Semidefinite Programming Characterization of Second-Order Points of Cubic Polynomials

Semidefinite programming (SDP) relaxation of Ahmadi--Zhang for local minima and second-order
stationary points of multivariate cubic polynomials $p = (c, b, Q, H)$, together with exactness
theorems (nonnegativity, zero-objective characterization, rank-one completeness, and recovery of
strict local minima) and concrete $\mathbb{R}^2$ non-vacuity and sharpness witnesses covering all
three local-minimum trichotomy regimes.

## Main declarations

* `PaperLib.Optimization.CubicPolynomial.sdpMomentBlock`,
  `PaperLib.Optimization.CubicPolynomial.sdpGradVec`,
  `PaperLib.Optimization.CubicPolynomial.sdpHessianBlock`: explicit block matrix and vector
  constituents of the cubic SDP formulation.
* `PaperLib.Optimization.CubicPolynomial.IsSDPBasicFeasible`,
  `PaperLib.Optimization.CubicPolynomial.sdpObj`,
  `PaperLib.Optimization.CubicPolynomial.IsSDPZeroFeasible`: basic SDP constraint predicate, scalar
  objective $\Psi_p(X, x, y)$, and zero-objective feasibility.
* `PaperLib.Optimization.CubicPolynomial.sdpObj_nonneg_of_isSDPBasicFeasible`,
  `PaperLib.Optimization.CubicPolynomial.isSecondOrderPoint_of_isSDPZeroFeasible`,
  `PaperLib.Optimization.CubicPolynomial.isSDPZeroFeasible_outerSelf`,
  `PaperLib.Optimization.CubicPolynomial.isSDPZeroFeasible_iff_exists_isSecondOrderPoint`,
  `PaperLib.Optimization.CubicPolynomial.eq_of_isStrictLocalMin_of_isSDPZeroFeasible`: exactness
  of the cubic SDP relaxation.
* `PaperLib.Optimization.CubicPolynomial.witnessStrictPoly`,
  `PaperLib.Optimization.CubicPolynomial.witnessInfiniteMinPoly`,
  `PaperLib.Optimization.CubicPolynomial.witnessNoMinPoly`: explicit $\mathbb{R}^2$ witnesses
  demonstrating unique strict local minimum + unique SDP recovery, continuum of non-strict local
  minima, and no local minima / infeasible zero-objective SDP.

## References

* A. A. Ahmadi and J. Zhang, *On the complexity of finding a local minimizer of a quadratic
  function over a polytope*, Mathematical Programming (2022),
  DOI: `10.1007/s10107-021-01714-2`.
* J. B. Lasserre, *Global Optimization with Polynomials and the Problem of Moments*,
  SIAM Journal on Optimization (2001), DOI: `10.1137/s1052623400366802`.
* Y. E. Nesterov and B. T. Polyak, *Cubic regularization of Newton method and its global
  performance*, Mathematical Programming (2006), DOI: `10.1007/s10107-006-0706-8`.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  DOI: `10.1017/cbo9780511804441`.
* Y. Nesterov, *Lectures on Convex Optimization*, Springer, Cham (2018),
  DOI: `10.1007/978-3-319-91578-4`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace PaperLib.Optimization

namespace CubicPolynomial

/-! ### Cubic Local-Minimum Semidefinite Program -/

section CubicSDP

variable {n : ℕ}

/-- The $(n + 1) \times (n + 1)$ moment block matrix
$\begin{bmatrix} X & x \\ x^\top & 1 \end{bmatrix}$ on `Fin n ⊕ Unit`. -/
@[expose]
noncomputable def sdpMomentBlock (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks X.toMatrix (Matrix.of fun i (_ : Unit) ↦ x.ofLp i)
    (Matrix.of fun (_ : Unit) j ↦ x.ofLp j) 1

lemma sdpMomentBlock_def (X : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    sdpMomentBlock X x =
      Matrix.fromBlocks X.toMatrix (Matrix.of fun i (_ : Unit) ↦ x.ofLp i)
        (Matrix.of fun (_ : Unit) j ↦ x.ofLp j) 1 := rfl

/-- The off-diagonal vector $v(X, x) := \sum_i \mathrm{Tr}(H_i X) e_i + Q x$ in the second
block LMI constraint of the cubic SDP. -/
@[expose]
noncomputable def sdpGradVec (p : CubicPolynomial n) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ (p.cubic.slices i * X.toMatrix).trace) +
    p.quad.toMatrix.toEuclideanLin x

lemma sdpGradVec_def (p : CubicPolynomial n) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    p.sdpGradVec X x =
      WithLp.toLp 2 (fun i : Fin n ↦ (p.cubic.slices i * X.toMatrix).trace) +
        p.quad.toMatrix.toEuclideanLin x := rfl

/-- The $(n + 1) \times (n + 1)$ second-order Hessian block matrix
$\begin{bmatrix} \nabla^2 p(x) & v(X, x) \\ v(X, x)^\top & y \end{bmatrix}$ on `Fin n ⊕ Unit`. -/
@[expose]
noncomputable def sdpHessianBlock (p : CubicPolynomial n) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks (p.hessian x) (Matrix.of fun i (_ : Unit) ↦ (p.sdpGradVec X x).ofLp i)
    (Matrix.of fun (_ : Unit) j ↦ (p.sdpGradVec X x).ofLp j) (Matrix.diagonal fun _ ↦ y)

lemma sdpHessianBlock_def (p : CubicPolynomial n) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    p.sdpHessianBlock X x y =
      Matrix.fromBlocks (p.hessian x) (Matrix.of fun i (_ : Unit) ↦ (p.sdpGradVec X x).ofLp i)
        (Matrix.of fun (_ : Unit) j ↦ (p.sdpGradVec X x).ofLp j) (Matrix.diagonal fun _ ↦ y) := rfl

/-- Basic SDP constraints for `p : CubicPolynomial n` at `(X, x, y)`:
1. $\frac{1}{2} \mathrm{Tr}(H_i X) + (Q x)_i + b_i = 0$ for all `i : Fin n`;
2. `p.sdpHessianBlock X x y` is positive semidefinite; and
3. `sdpMomentBlock X x` is positive semidefinite. -/
@[expose]
def IsSDPBasicFeasible (p : CubicPolynomial n) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) : Prop :=
  (∀ i : Fin n,
      (1 / 2 : ℝ) * (p.cubic.slices i * X.toMatrix).trace +
        (p.quad.toMatrix.toEuclideanLin x).ofLp i + p.lin.ofLp i = 0) ∧
    (p.sdpHessianBlock X x y).PosSemidef ∧
    (sdpMomentBlock X x).PosSemidef

lemma isSDPBasicFeasible_def (p : CubicPolynomial n) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    p.IsSDPBasicFeasible X x y =
      ((∀ i : Fin n,
          (1 / 2 : ℝ) * (p.cubic.slices i * X.toMatrix).trace +
            (p.quad.toMatrix.toEuclideanLin x).ofLp i + p.lin.ofLp i = 0) ∧
        (p.sdpHessianBlock X x y).PosSemidef ∧
        (sdpMomentBlock X x).PosSemidef) := rfl

@[grind =]
lemma isSDPBasicFeasible_iff (p : CubicPolynomial n) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    p.IsSDPBasicFeasible X x y ↔
      (∀ i : Fin n,
          (1 / 2 : ℝ) * (p.cubic.slices i * X.toMatrix).trace +
            (p.quad.toMatrix.toEuclideanLin x).ofLp i + p.lin.ofLp i = 0) ∧
        (p.sdpHessianBlock X x y).PosSemidef ∧
        (sdpMomentBlock X x).PosSemidef := Iff.rfl

/-- Scalar SDP objective $\Psi_p(X, x, y) := \frac{1}{2}\mathrm{Tr}(Q X) + b^\top x +
\frac{y}{2}$. -/
@[expose]
noncomputable def sdpObj (p : CubicPolynomial n) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (p.quad.toMatrix * X.toMatrix).trace + ⟪p.lin, x⟫_ℝ + y / 2

lemma sdpObj_def (p : CubicPolynomial n) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    p.sdpObj X x y =
      (1 / 2 : ℝ) * (p.quad.toMatrix * X.toMatrix).trace + ⟪p.lin, x⟫_ℝ + y / 2 := rfl

/-- Zero-objective feasibility for the cubic SDP: basic constraints hold and
`p.sdpObj X x y = 0`. -/
@[expose]
def IsSDPZeroFeasible (p : CubicPolynomial n) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) : Prop :=
  p.IsSDPBasicFeasible X x y ∧ p.sdpObj X x y = 0

lemma isSDPZeroFeasible_def (p : CubicPolynomial n) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    p.IsSDPZeroFeasible X x y = (p.IsSDPBasicFeasible X x y ∧ p.sdpObj X x y = 0) := rfl

@[simp, grind =]
lemma isSDPZeroFeasible_iff (p : CubicPolynomial n) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    p.IsSDPZeroFeasible X x y ↔ p.IsSDPBasicFeasible X x y ∧ p.sdpObj X x y = 0 := Iff.rfl

private lemma inner_sdpGradVec (p : CubicPolynomial n) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, p.sdpGradVec X x⟫_ℝ =
      (∑ i : Fin n, x.ofLp i * (p.cubic.slices i * X.toMatrix).trace) +
        ⟪x, p.quad.toMatrix.toEuclideanLin x⟫_ℝ := by
  rw [sdpGradVec_def, inner_add_right]
  congr 1
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private lemma trace_hessian_mul (p : CubicPolynomial n) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (p.hessian x * X.toMatrix).trace =
      (∑ i : Fin n, x.ofLp i * (p.cubic.slices i * X.toMatrix).trace) +
        (p.quad.toMatrix * X.toMatrix).trace := by
  simp only [CubicPolynomial.hessian_def, SymmetricThreeTensor.contract_def, Matrix.add_mul,
    Matrix.trace_add, Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]

private lemma sdpMomentBlock_schur (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (hm : (sdpMomentBlock X x).PosSemidef) :
    (X.toMatrix - (Matrix.SymmFrobenius.outerSelf x).toMatrix).PosSemidef := by
  have hrow : (Matrix.of fun (_ : Unit) j ↦ x.ofLp j)ᴴ =
      Matrix.of fun i (_ : Unit) ↦ x.ofLp i := by
    ext i j
    simp [Matrix.conjTranspose_apply, star_trivial]
  have hm' :
      (Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun (_ : Unit) j ↦ x.ofLp j)
        (Matrix.of fun (_ : Unit) j ↦ x.ofLp j)ᴴ X.toMatrix).PosSemidef := by
    have hsub := hm.submatrix (Equiv.sumComm Unit (Fin n))
    convert hsub using 1
    ext i j
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;>
      simp [sdpMomentBlock_def]
  have hschur := Matrix.PosSemidef.schur_complement₁₁_covariancePseudoInverse hm'
  have hcp : (1 : Matrix Unit Unit ℝ).covariancePseudoInverse = 1 := by
    rw [Matrix.covariancePseudoInverse_of_posDef Matrix.PosDef.one, inv_one]
  have hout :
      (Matrix.of fun (_ : Unit) j ↦ x.ofLp j)ᴴ * (Matrix.of fun (_ : Unit) j ↦ x.ofLp j) =
        (Matrix.SymmFrobenius.outerSelf x).toMatrix := by
    rw [hrow]
    ext i j
    simp [Matrix.mul_apply]
  rwa [hcp, Matrix.mul_one, hout] at hschur

private lemma quad_sdpHessianBlock_elim (p : CubicPolynomial n)
    (X : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (w1 : Fin n → ℝ) (c : ℝ) :
    star (Sum.elim w1 (fun _ : Unit ↦ c)) ⬝ᵥ
        (p.sdpHessianBlock X x y *ᵥ Sum.elim w1 (fun _ : Unit ↦ c)) =
      w1 ⬝ᵥ (p.hessian x *ᵥ w1) + 2 * c * (w1 ⬝ᵥ (p.sdpGradVec X x).ofLp) + c ^ 2 * y := by
  simp only [sdpHessianBlock_def, star_trivial, Matrix.fromBlocks_mulVec,
    Matrix.dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hcol : (Matrix.of fun i (_ : Unit) ↦ (p.sdpGradVec X x).ofLp i) *ᵥ (fun _ : Unit ↦ c) =
      fun i : Fin n ↦ (p.sdpGradVec X x).ofLp i * c := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  have hrow : (Matrix.of fun (_ : Unit) j ↦ (p.sdpGradVec X x).ofLp j) *ᵥ w1 =
      fun _ : Unit ↦ (p.sdpGradVec X x).ofLp ⬝ᵥ w1 := by
    ext ⟨⟩
    simp [Matrix.mulVec, dotProduct]
  have hdiag : (Matrix.diagonal fun _ : Unit ↦ y) *ᵥ (fun _ : Unit ↦ c) =
      fun _ : Unit ↦ y * c := by
    ext ⟨⟩; simp [Matrix.mulVec_diagonal]
  rw [hcol, hrow, hdiag]
  have ha : w1 ⬝ᵥ (p.hessian x *ᵥ w1 + fun i ↦ (p.sdpGradVec X x).ofLp i * c) =
      w1 ⬝ᵥ (p.hessian x *ᵥ w1) + c * (w1 ⬝ᵥ (p.sdpGradVec X x).ofLp) := by
    rw [dotProduct_add]
    congr 1
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hb : (fun _ : Unit ↦ c) ⬝ᵥ
      ((fun _ : Unit ↦ (p.sdpGradVec X x).ofLp ⬝ᵥ w1) + fun _ : Unit ↦ y * c) =
      c * (w1 ⬝ᵥ (p.sdpGradVec X x).ofLp) + c ^ 2 * y := by
    simp only [dotProduct, Pi.add_apply, Finset.sum_const, Finset.card_univ, Fintype.card_unit,
      one_smul, mul_add]
    have hsum : c * ∑ i : Fin n, (p.sdpGradVec X x).ofLp i * w1 i =
        c * ∑ i : Fin n, w1 i * (p.sdpGradVec X x).ofLp i := by
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hsum]
    ring
  rw [ha, hb]
  ring

private lemma quadratic_sdpHessianBlock (p : CubicPolynomial n) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) (hh : (p.sdpHessianBlock X x y).PosSemidef) :
    0 ≤ ⟪x, (p.hessian x).toEuclideanLin x⟫_ℝ - 2 * ⟪x, p.sdpGradVec X x⟫_ℝ + y := by
  let z : Fin n ⊕ Unit → ℝ := Sum.elim (-x.ofLp) (fun _ : Unit ↦ 1)
  have hnn : 0 ≤ star z ⬝ᵥ (p.sdpHessianBlock X x y *ᵥ z) := hh.dotProduct_mulVec_nonneg z
  have hcalc := quad_sdpHessianBlock_elim p X x y (-x.ofLp) 1
  have h1 : (-x.ofLp) ⬝ᵥ (p.hessian x *ᵥ (-x.ofLp)) =
      ⟪x, (p.hessian x).toEuclideanLin x⟫_ℝ := by
    rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, real_inner_comm]
    simp [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, dotProduct]
  have h2 : (-x.ofLp) ⬝ᵥ (p.sdpGradVec X x).ofLp = -⟪x, p.sdpGradVec X x⟫_ℝ := by
    rw [neg_dotProduct]
    congr 1
    rw [real_inner_comm]
    simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct]
  rw [h1, h2] at hcalc
  linarith

private lemma trace_sub_outerSelf (p : CubicPolynomial n) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (p.hessian x * (X.toMatrix - (Matrix.SymmFrobenius.outerSelf x).toMatrix)).trace =
      (p.hessian x * X.toMatrix).trace - ⟪x, (p.hessian x).toEuclideanLin x⟫_ℝ := by
  rw [Matrix.mul_sub, Matrix.trace_sub]
  congr 1
  let H : Matrix.SymmFrobenius (Fin n) :=
    Matrix.SymmFrobenius.ofIsSymm (p.hessian x) (p.isSymm_hessian x)
  have h1 : inner ℝ (Matrix.SymmFrobenius.outerSelf x) H =
      ⟪x, (p.hessian x).toEuclideanLin x⟫_ℝ := by
    simpa [H] using Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin x H
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.trace_mul_comm] at h1
  simpa [H] using h1

private lemma sdp_identity_aux (p : CubicPolynomial n) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (hgrad : ∀ i : Fin n,
      (1 / 2 : ℝ) * (p.cubic.slices i * X.toMatrix).trace +
        (p.quad.toMatrix.toEuclideanLin x).ofLp i + p.lin.ofLp i = 0) :
    2 * p.sdpObj X x y =
      ((p.hessian x * (X.toMatrix - (Matrix.SymmFrobenius.outerSelf x).toMatrix)).trace) +
        (⟪x, (p.hessian x).toEuclideanLin x⟫_ℝ - 2 * ⟪x, p.sdpGradVec X x⟫_ℝ + y) := by
  have hdot : (∑ i : Fin n, x.ofLp i * (p.cubic.slices i * X.toMatrix).trace) =
      -2 * ⟪x, p.quad.toMatrix.toEuclideanLin x⟫_ℝ - 2 * ⟪p.lin, x⟫_ℝ := by
    have hsum : ∑ i : Fin n, x.ofLp i *
        ((1 / 2 : ℝ) * (p.cubic.slices i * X.toMatrix).trace +
          (p.quad.toMatrix.toEuclideanLin x).ofLp i + p.lin.ofLp i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hgrad i, mul_zero]
    have hsum2 : (1 / 2 : ℝ) * (∑ i : Fin n, x.ofLp i * (p.cubic.slices i * X.toMatrix).trace) +
        ⟪x, p.quad.toMatrix.toEuclideanLin x⟫_ℝ + ⟪p.lin, x⟫_ℝ = 0 := by
      rw [← hsum]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ by ring
        · refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  rw [p.trace_sub_outerSelf X x, p.trace_hessian_mul X x, p.inner_sdpGradVec X x, sdpObj_def]
  linarith

/-- **Nonnegativity of the cubic SDP objective (`\label{thm:cubic_sdp_exactness}` part 1)**:
every basic feasible triple `(X, x, y)` satisfies `0 ≤ p.sdpObj X x y`. -/
theorem sdpObj_nonneg_of_isSDPBasicFeasible {p : CubicPolynomial n}
    {X : Matrix.SymmFrobenius (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {y : ℝ}
    (hf : p.IsSDPBasicFeasible X x y) : 0 ≤ p.sdpObj X x y := by
  rcases hf with ⟨hgrad, hhess, hmom⟩
  have hM : (p.hessian x).PosSemidef := by
    simpa [sdpHessianBlock_def] using hhess.toBlocks₁₁
  have hXsub : (X.toMatrix - (Matrix.SymmFrobenius.outerSelf x).toMatrix).PosSemidef :=
    sdpMomentBlock_schur X x hmom
  have h1 : 0 ≤ (p.hessian x * (X.toMatrix - (Matrix.SymmFrobenius.outerSelf x).toMatrix)).trace :=
    hM.trace_mul_nonneg hXsub
  have h2 : 0 ≤ ⟪x, (p.hessian x).toEuclideanLin x⟫_ℝ - 2 * ⟪x, p.sdpGradVec X x⟫_ℝ + y :=
    p.quadratic_sdpHessianBlock X x y hhess
  have hid := p.sdp_identity_aux X x y hgrad
  linarith

/-- **Zero-objective characterization (`\label{thm:cubic_sdp_exactness}` part 2)**:
any zero-objective feasible triple `(X, x, y)` yields a second-order stationary point `x` of `p`. -/
theorem isSecondOrderPoint_of_isSDPZeroFeasible {p : CubicPolynomial n}
    {X : Matrix.SymmFrobenius (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {y : ℝ}
    (hf : p.IsSDPZeroFeasible X x y) : p.IsSecondOrderPoint x := by
  rcases hf with ⟨⟨hgrad, hhess, hmom⟩, hobj⟩
  have hM : (p.hessian x).PosSemidef := by
    simpa [sdpHessianBlock_def] using hhess.toBlocks₁₁
  have hXsub : (X.toMatrix - (Matrix.SymmFrobenius.outerSelf x).toMatrix).PosSemidef :=
    sdpMomentBlock_schur X x hmom
  have h1 : 0 ≤ (p.hessian x * (X.toMatrix - (Matrix.SymmFrobenius.outerSelf x).toMatrix)).trace :=
    hM.trace_mul_nonneg hXsub
  have h2 : 0 ≤ ⟪x, (p.hessian x).toEuclideanLin x⟫_ℝ - 2 * ⟪x, p.sdpGradVec X x⟫_ℝ + y :=
    p.quadratic_sdpHessianBlock X x y hhess
  have hid := p.sdp_identity_aux X x y hgrad
  have hq0 : ⟪x, (p.hessian x).toEuclideanLin x⟫_ℝ - 2 * ⟪x, p.sdpGradVec X x⟫_ℝ + y = 0 := by
    linarith
  let z : Fin n ⊕ Unit → ℝ := Sum.elim (-x.ofLp) (fun _ ↦ 1)
  have hquad_z0 : star z ⬝ᵥ (p.sdpHessianBlock X x y *ᵥ z) = 0 := by
    have hcalc := quad_sdpHessianBlock_elim p X x y (-x.ofLp) 1
    have h_a : (-x.ofLp) ⬝ᵥ (p.hessian x *ᵥ (-x.ofLp)) =
        ⟪x, (p.hessian x).toEuclideanLin x⟫_ℝ := by
      rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, real_inner_comm]
      simp [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, dotProduct]
    have h_b : (-x.ofLp) ⬝ᵥ (p.sdpGradVec X x).ofLp = -⟪x, p.sdpGradVec X x⟫_ℝ := by
      rw [neg_dotProduct]
      congr 1
      rw [real_inner_comm]
      simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct]
    rw [h_a, h_b] at hcalc
    linarith [hcalc, hq0]
  have hmv0 : p.sdpHessianBlock X x y *ᵥ z = 0 := hhess.dotProduct_mulVec_zero_iff.mp hquad_z0
  have hv_eq : p.sdpGradVec X x = (p.hessian x).toEuclideanLin x := by
    have hinl : ∀ i : Fin n, (p.sdpHessianBlock X x y *ᵥ z) (Sum.inl i) = 0 := fun i ↦ by
      rw [hmv0]; rfl
    ext i
    have hi := hinl i
    simp only [z, sdpHessianBlock_def, Matrix.fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_neg] at hi
    have hcol_i : ((Matrix.of fun k (_ : Unit) ↦ (p.sdpGradVec X x).ofLp k) *ᵥ
        (fun _ : Unit ↦ (1 : ℝ))) i = (p.sdpGradVec X x).ofLp i := by
      simp [Matrix.mulVec, dotProduct]
    rw [hcol_i] at hi
    have hi'' : (p.sdpGradVec X x).ofLp i = (p.hessian x *ᵥ x.ofLp) i := by
      have hi''' : -(p.hessian x *ᵥ x.ofLp) i + (p.sdpGradVec X x).ofLp i = 0 := hi
      linarith
    simpa [Matrix.toLpLin_apply] using hi''
  have htrace_eq : ∀ i : Fin n,
      (p.cubic.slices i * X.toMatrix).trace = x.ofLp ⬝ᵥ (p.cubic.slices i *ᵥ x.ofLp) := by
    intro i
    have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hv_eq
    simp only [sdpGradVec_def, WithLp.ofLp_add, Pi.add_apply,
      CubicPolynomial.hessian_def, map_add, LinearMap.add_apply] at hcomp
    have hcomp' : (p.cubic.slices i * X.toMatrix).trace =
        ((p.cubic.contract x).toEuclideanLin x).ofLp i := by linarith
    rw [hcomp']
    change (p.cubic.contract x *ᵥ x.ofLp) i = _
    exact p.cubic.contract_mulVec_apply x x i
  have hgrad_zero : p.grad x = 0 := by
    ext i
    have hi := hgrad i
    rw [htrace_eq i, ← p.cubic.contract_mulVec_apply x x i] at hi
    simp only [CubicPolynomial.grad_def, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply]
    simpa [Matrix.toLpLin_apply] using hi
  exact ⟨hgrad_zero, hM⟩

/-- **Rank-one completeness (`\label{thm:cubic_sdp_exactness}` part 3)**:
if `x` is a second-order stationary point of `p`, then `(outerSelf x, x, xᵀ ∇²p(x) x)` is
zero-objective feasible for the cubic SDP. -/
theorem isSDPZeroFeasible_outerSelf {p : CubicPolynomial n} {x : EuclideanSpace ℝ (Fin n)}
    (hx : p.IsSecondOrderPoint x) :
    p.IsSDPZeroFeasible (Matrix.SymmFrobenius.outerSelf x) x
      ⟪x, (p.hessian x).toEuclideanLin x⟫_ℝ := by
  rcases hx with ⟨hgrad, hhess⟩
  set X : Matrix.SymmFrobenius (Fin n) := Matrix.SymmFrobenius.outerSelf x
  set y : ℝ := ⟪x, (p.hessian x).toEuclideanLin x⟫_ℝ
  have htrace_outer : ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
      (A * X.toMatrix).trace = x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
    intro A hA
    have h1 := (Matrix.SymmFrobenius.ofIsSymm A hA).inner_outerSelf_right x
    rw [(Matrix.SymmFrobenius.ofIsSymm A hA).inner_eq_trace_mul] at h1
    simpa [X] using h1
  have hgrad_sdp : ∀ i : Fin n,
      (1 / 2 : ℝ) * (p.cubic.slices i * X.toMatrix).trace +
        (p.quad.toMatrix.toEuclideanLin x).ofLp i + p.lin.ofLp i = 0 := by
    intro i
    rw [htrace_outer (p.cubic.slices i) (p.cubic.isSymm_slices i),
      ← p.cubic.contract_mulVec_apply x x i]
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hgrad
    simpa [CubicPolynomial.grad_def, Matrix.toLpLin_apply] using hi
  have hv_eq : p.sdpGradVec X x = (p.hessian x).toEuclideanLin x := by
    ext i
    rw [sdpGradVec_def]
    simp only [WithLp.ofLp_add, Pi.add_apply, CubicPolynomial.hessian_def,
      map_add, LinearMap.add_apply]
    rw [htrace_outer (p.cubic.slices i) (p.cubic.isSymm_slices i),
      ← p.cubic.contract_mulVec_apply x x i]
    rfl
  have hhess_block : (p.sdpHessianBlock X x y).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w ↦ ?_⟩
    · ext a b
      simp only [Matrix.conjTranspose_apply, star_trivial, sdpHessianBlock_def]
      rcases a with i | ⟨⟩ <;> rcases b with j | ⟨⟩
      · simpa [Matrix.fromBlocks_apply₁₁] using ((p.isSymm_hessian x).apply j i).symm
      · simp [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁]
      · simp [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁]
      · simp [Matrix.fromBlocks_apply₂₂]
    · set u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (w ∘ Sum.inl) + w (Sum.inr ()) • x
      have hquad : star w ⬝ᵥ (p.sdpHessianBlock X x y *ᵥ w) =
          u.ofLp ⬝ᵥ (p.hessian x *ᵥ u.ofLp) := by
        let w1 : Fin n → ℝ := w ∘ Sum.inl
        let c : ℝ := w (Sum.inr ())
        have hw_eq : w = Sum.elim w1 (fun _ ↦ c) := by
          ext k; rcases k with i | ⟨⟩ <;> rfl
        have hw_sum : star w ⬝ᵥ (p.sdpHessianBlock X x y *ᵥ w) =
            w1 ⬝ᵥ (p.hessian x *ᵥ w1) + 2 * c * ⟪WithLp.toLp 2 w1, p.sdpGradVec X x⟫_ℝ +
              c ^ 2 * y := by
          rw [hw_eq, quad_sdpHessianBlock_elim]
          have hdot : w1 ⬝ᵥ (p.sdpGradVec X x).ofLp = ⟪WithLp.toLp 2 w1, p.sdpGradVec X x⟫_ℝ := by
            rw [real_inner_comm]
            simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct]
          rw [hdot]
        have hu_exp : u.ofLp ⬝ᵥ (p.hessian x *ᵥ u.ofLp) =
            w1 ⬝ᵥ (p.hessian x *ᵥ w1) +
              2 * c * ⟪WithLp.toLp 2 w1, (p.hessian x).toEuclideanLin x⟫_ℝ + c ^ 2 * y := by
          have hu_of : u.ofLp = w1 + c • x.ofLp := rfl
          rw [hu_of, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add]
          rw [add_dotProduct w1 (c • x.ofLp) (p.hessian x *ᵥ w1),
            add_dotProduct w1 (c • x.ofLp) (c • (p.hessian x *ᵥ x.ofLp)),
            dotProduct_smul, smul_dotProduct, smul_dotProduct,
            smul_eq_mul, smul_eq_mul, smul_eq_mul]
          have hsym_w1x : x.ofLp ⬝ᵥ (p.hessian x *ᵥ w1) = w1 ⬝ᵥ (p.hessian x *ᵥ x.ofLp) := by
            have hc := p.inner_toEuclideanLin_hessian_comm x x (WithLp.toLp 2 w1)
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
              Matrix.toLpLin_apply] at hc
            simpa [dotProduct, mul_comm] using hc
          have hlin1 : w1 ⬝ᵥ (p.hessian x *ᵥ x.ofLp) =
              ⟪WithLp.toLp 2 w1, (p.hessian x).toEuclideanLin x⟫_ℝ := by
            rw [real_inner_comm]
            simp [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, dotProduct]
          have hy_eq : x.ofLp ⬝ᵥ (p.hessian x *ᵥ x.ofLp) = y := by
            simp only [y, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
              Matrix.toLpLin_apply, dotProduct]
            refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
          rw [hsym_w1x, hlin1, dotProduct_smul, smul_eq_mul, hy_eq]
          ring
        rw [hw_sum, hu_exp, hv_eq]
      rw [hquad]
      simpa [star_trivial] using hhess.dotProduct_mulVec_nonneg u.ofLp
  have hmom_block : (sdpMomentBlock X x).PosSemidef := by
    let v : Fin n ⊕ Unit → ℝ := Sum.elim x.ofLp (fun _ ↦ 1)
    have heq : sdpMomentBlock X x = Matrix.vecMulVec v (star v) := by
      ext a b
      rcases a with i | ⟨⟩ <;> rcases b with j | ⟨⟩ <;>
        simp [sdpMomentBlock_def, v, Matrix.vecMulVec_apply, star_trivial, X]
    rw [heq]
    exact Matrix.posSemidef_vecMulVec_self_star v
  have hobj_zero : p.sdpObj X x y = 0 := by
    have hid := p.sdp_identity_aux X x y hgrad_sdp
    have htr0 : (p.hessian x * (X.toMatrix - (Matrix.SymmFrobenius.outerSelf x).toMatrix)).trace =
        0 := by
      simp [X]
    have hq0 : ⟪x, (p.hessian x).toEuclideanLin x⟫_ℝ - 2 * ⟪x, p.sdpGradVec X x⟫_ℝ + y = 0 := by
      rw [hv_eq]
      simp [y]
      ring
    linarith
  exact ⟨⟨hgrad_sdp, hhess_block, hmom_block⟩, hobj_zero⟩

/-- Equivalence: `p` has a second-order stationary point iff its cubic SDP is zero-objective
feasible. -/
theorem isSDPZeroFeasible_iff_exists_isSecondOrderPoint (p : CubicPolynomial n) :
    (∃ X x y, p.IsSDPZeroFeasible X x y) ↔ ∃ x, p.IsSecondOrderPoint x :=
  ⟨fun ⟨_, x, _, hf⟩ ↦ ⟨x, isSecondOrderPoint_of_isSDPZeroFeasible hf⟩,
    fun ⟨x, hx⟩ ↦ ⟨Matrix.SymmFrobenius.outerSelf x, x, ⟪x, (p.hessian x).toEuclideanLin x⟫_ℝ,
      isSDPZeroFeasible_outerSelf hx⟩⟩

/-- **Recovery of strict local minima (`\label{thm:cubic_sdp_exactness}` part 4)**:
if `p` has a strict local minimum `xStar`, then the cubic SDP is zero-objective feasible and any
zero-objective feasible triple `(X, x, y)` satisfies `x = xStar`. -/
theorem eq_of_isStrictLocalMin_of_isSDPZeroFeasible {p : CubicPolynomial n}
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : p.IsStrictLocalMin xStar) :
    (∃ X x y, p.IsSDPZeroFeasible X x y) ∧
      ∀ X _x y, p.IsSDPZeroFeasible X _x y → _x = xStar :=
  ⟨⟨Matrix.SymmFrobenius.outerSelf xStar, xStar,
      ⟪xStar, (p.hessian xStar).toEuclideanLin xStar⟫_ℝ,
      isSDPZeroFeasible_outerSelf hxStar.isSecondOrderPoint⟩,
    fun _ _x _ hf ↦ eq_of_isStrictLocalMin_of_isSecondOrderPoint hxStar
      (isSecondOrderPoint_of_isSDPZeroFeasible hf)⟩

end CubicSDP

/-! ### Non-Vacuity and Sharpness Witnesses on ℝ² -/

section Witnesses

/-- Witness 1 on `ℝ²`: $p_1(x_1, x_2) = \frac{1}{6} x_1^3 - \frac{1}{2} x_1 + \frac{1}{2} x_2^2$.
Has a unique strict local minimum at `(1, 0)` with Hessian `I ≻ 0`. -/
@[expose]
noncomputable def witnessStrictPoly : CubicPolynomial 2 where
  const := 0
  lin := WithLp.toLp 2 ![-(1 / 2 : ℝ), 0]
  quad := Matrix.SymmFrobenius.ofIsSymm (Matrix.of fun i j : Fin 2 ↦
    if i = 1 ∧ j = 1 then (1 : ℝ) else 0) (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  cubic := SymmetricThreeTensor.ofSlices
    (fun i ↦ Matrix.of fun j k : Fin 2 ↦
      if i = 0 ∧ j = 0 ∧ k = 0 then (1 : ℝ) else 0)
    (fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp)

theorem witnessStrictPoly_eval (x : EuclideanSpace ℝ (Fin 2)) :
    witnessStrictPoly.eval x =
      (1 / 6 : ℝ) * (x.ofLp 0) ^ 3 - (1 / 2 : ℝ) * x.ofLp 0 + (1 / 2 : ℝ) * (x.ofLp 1) ^ 2 := by
  simp only [CubicPolynomial.eval_def, witnessStrictPoly,
    SymmetricThreeTensor.contract_def, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, SymmetricThreeTensor.slices_ofSlices, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    Fin.sum_univ_two, Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num
  ring

theorem witnessStrictPoly_isStrictLocalMin :
    witnessStrictPoly.IsStrictLocalMin (WithLp.toLp 2 ![1, 0]) := by
  rw [isStrictLocalMin_iff_grad_eq_zero_and_posDef]
  constructor
  · ext i
    fin_cases i <;>
    · simp only [CubicPolynomial.grad_def, witnessStrictPoly,
        SymmetricThreeTensor.contract_def, Matrix.toLpLin_apply,
        SymmetricThreeTensor.slices_ofSlices, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
        WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
  · have hhess : witnessStrictPoly.hessian (WithLp.toLp 2 ![1, 0]) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
      · simp [CubicPolynomial.hessian_def, witnessStrictPoly,
          SymmetricThreeTensor.contract_def, Fin.sum_univ_two]
    rw [hhess]
    exact Matrix.PosDef.one

theorem witnessStrictPoly_sdp_unique :
    (∃ X x y, witnessStrictPoly.IsSDPZeroFeasible X x y) ∧
      ∀ X x y, witnessStrictPoly.IsSDPZeroFeasible X x y → x = WithLp.toLp 2 ![1, 0] :=
  eq_of_isStrictLocalMin_of_isSDPZeroFeasible witnessStrictPoly_isStrictLocalMin

/-- Witness 2 on `ℝ²`: $p_2(x_1, x_2) = x_1^2 (1 + x_2)$.
Has infinitely many non-strict local minima `{(0, t) : t > -1}` and no strict local minima. -/
@[expose]
noncomputable def witnessInfiniteMinPoly : CubicPolynomial 2 where
  const := 0
  lin := 0
  quad := Matrix.SymmFrobenius.ofIsSymm (Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then (2 : ℝ) else 0) (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  cubic := SymmetricThreeTensor.ofSlices
    (fun i ↦ Matrix.of fun j k : Fin 2 ↦
      if (i = 0 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 0)
      then (2 : ℝ) else 0)
    (fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp)

theorem witnessInfiniteMinPoly_eval (x : EuclideanSpace ℝ (Fin 2)) :
    witnessInfiniteMinPoly.eval x = (x.ofLp 0) ^ 2 * (1 + x.ofLp 1) := by
  simp only [CubicPolynomial.eval_def, witnessInfiniteMinPoly,
    SymmetricThreeTensor.contract_def, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, SymmetricThreeTensor.slices_ofSlices, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    Fin.sum_univ_two, Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply, WithLp.ofLp_zero,
    Pi.zero_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num
  ring

theorem witnessInfiniteMinPoly_localMin_trichotomy_third :
    (∀ x : EuclideanSpace ℝ (Fin 2), ¬ witnessInfiniteMinPoly.IsStrictLocalMin x) ∧
      Set.Infinite {x : EuclideanSpace ℝ (Fin 2) |
        IsLocalMin witnessInfiniteMinPoly.eval x ∧
          ¬ witnessInfiniteMinPoly.IsStrictLocalMin x} := by
  have hmin0 : IsLocalMin witnessInfiniteMinPoly.eval 0 := by
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
    refine ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
    have hy1 : |y.ofLp 1| < 1 / 2 := by
      have hle : |y.ofLp 1| ≤ ‖y‖ := PiLp.norm_apply_le y 1
      have hnorm : ‖y‖ < 1 / 2 := by simpa [dist_zero_right] using hy
      linarith
    have hpos : 0 ≤ 1 + y.ofLp 1 := by linarith [(abs_lt.mp hy1).1]
    rw [witnessInfiniteMinPoly_eval, witnessInfiniteMinPoly_eval]
    simp only [WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul]
    exact mul_nonneg (sq_nonneg _) hpos
  have hnpd0 : ¬ (witnessInfiniteMinPoly.hessian 0).PosDef := by
    intro hpd
    have hpos := hpd.dotProduct_mulVec_pos (x := ![0, 1]) (by simp)
    have hzero : star ![0, 1] ⬝ᵥ (witnessInfiniteMinPoly.hessian 0 *ᵥ ![0, 1]) = 0 := by
      simp [CubicPolynomial.hessian_def, witnessInfiniteMinPoly, Fin.sum_univ_two, dotProduct,
        Matrix.mulVec]
    linarith
  rcases witnessInfiniteMinPoly.localMin_trichotomy with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
  · exact False.elim (h1 0 hmin0)
  · obtain ⟨⟨xStar, hxStar, _⟩, hstrict⟩ := h2
    have hxStrict : witnessInfiniteMinPoly.IsStrictLocalMin xStar := hstrict xStar hxStar
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = xStar :=
      eq_of_isStrictLocalMin_of_isLocalMin hxStrict hmin0
    exact False.elim (hnpd0 (h0 ▸
      ((witnessInfiniteMinPoly.isStrictLocalMin_iff_grad_eq_zero_and_posDef
        xStar).mp hxStrict).2))
  · exact h3

/-- Witness 3 on `ℝ²`: $p_3(x_1, x_2) = x_1^3 + x_1 + x_2^2$.
Has no second-order stationary points, no local minima, and no zero-objective feasible SDP
triple. -/
@[expose]
noncomputable def witnessNoMinPoly : CubicPolynomial 2 where
  const := 0
  lin := WithLp.toLp 2 ![1, 0]
  quad := Matrix.SymmFrobenius.ofIsSymm (Matrix.of fun i j : Fin 2 ↦
    if i = 1 ∧ j = 1 then (2 : ℝ) else 0) (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  cubic := SymmetricThreeTensor.ofSlices
    (fun i ↦ Matrix.of fun j k : Fin 2 ↦
      if i = 0 ∧ j = 0 ∧ k = 0 then (6 : ℝ) else 0)
    (fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp)

theorem witnessNoMinPoly_eval (x : EuclideanSpace ℝ (Fin 2)) :
    witnessNoMinPoly.eval x = (x.ofLp 0) ^ 3 + x.ofLp 0 + (x.ofLp 1) ^ 2 := by
  simp only [CubicPolynomial.eval_def, witnessNoMinPoly,
    SymmetricThreeTensor.contract_def, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, SymmetricThreeTensor.slices_ofSlices, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    Fin.sum_univ_two, Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num
  ring

theorem witnessNoMinPoly_no_secondOrderPoint (x : EuclideanSpace ℝ (Fin 2)) :
    ¬ witnessNoMinPoly.IsSecondOrderPoint x := by
  intro hx
  have hg0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hx.1
  have hpos : 3 * (x.ofLp 0) ^ 2 + 1 = 0 := by
    have h0 : 2⁻¹ * (x.ofLp 0 * 6 * x.ofLp 0) + 1 = 0 := by
      simpa [CubicPolynomial.grad_def, witnessNoMinPoly,
        SymmetricThreeTensor.contract_def, Matrix.toLpLin_apply, Fin.sum_univ_two,
        Matrix.mulVec, dotProduct] using hg0
    linarith
  nlinarith [sq_nonneg (x.ofLp 0)]

theorem witnessNoMinPoly_no_localMin (x : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsLocalMin witnessNoMinPoly.eval x := fun hx ↦
  witnessNoMinPoly_no_secondOrderPoint x (IsLocalMin.isSecondOrderPoint hx)

theorem witnessNoMinPoly_not_isSDPZeroFeasible :
    ∀ X x y, ¬ witnessNoMinPoly.IsSDPZeroFeasible X x y := fun _ x _ hf ↦
  witnessNoMinPoly_no_secondOrderPoint x (isSecondOrderPoint_of_isSDPZeroFeasible hf)

end Witnesses

end CubicPolynomial

end PaperLib.Optimization
