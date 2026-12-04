module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.FluxReconstruction.FilterMatrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Hybridized Flux-Reconstruction Semi-Discretization, Conservation, and Modified-Norm Stability

Reusable mathematical infrastructure for hybridized skew-symmetric flux-differencing
summation-by-parts and flux reconstruction (SBP/FR) semi-discretizations on curvilinear elements:

1. **Skew-symmetric Hadamard flux differencing (`hadamardProduct`, `frHybridDiv`, `frSurfaceDiv`,
   `frResidual`, `frSemiDiscreteRHS`)**:
   entrywise Hadamard product `(A ⊙ B)_{ab} = A_{ab} • B_{ab}` for scalar matrices `A` and
   module-valued two-point matrices `B`, hybridized volume-facet divergence
   `[χ(ξ_v^r)ᵀ, χ(ξ_f^r)ᵀ] [(Q̃ - Q̃ᵀ) ⊙ F^r] 1ᵀ`, surface numerical flux residual, and
   modified-mass `(M + K)⁻¹` semi-discrete evolution operator.
2. **Elementwise local and global telescopic conservation**:
   exact annihilation of the skew-symmetric Hadamard term under symmetric two-point reference
   fluxes and constant-mode partition of unity, yielding filter-independent local conservation
   `hasDerivAt_localConservation` for all adaptive filter matrices `K(t)` annihilating the constant
   mode, together with global multi-element telescopic face cancellation
   (`sum_globalConservation_eq_boundary`).
3. **Modified-norm coercivity**:
   domination of the element mass norm by the `(M + K(c))`-norm for all nonnegative filter weights
   `c α ≥ 0` (`modifiedMassNorm_ge_massNorm`, `modifiedMassNorm_pos`).

## Main declarations (in `PaperLib.NumericalAnalysis.FiniteElement.FluxReconstruction`)

- `hadamardProduct`, `hadamardProduct_eq_matrixHadamard`, `hadamardProduct_skew_of_skew_symm`,
  `sum_hadamardProduct_skew_symm_eq_zero`, `sub_transpose_add_transpose`,
  `frHybridDiv`, `frSurfaceDiv`, `frResidual`, `frSemiDiscreteRHS`,
  `mulVec_add_frResidual_eq_zero_iff`.
- `dotProduct_one_frHybridDiv_eq_zero`, `dotProduct_one_frSurfaceDiv_eq`,
  `dotProduct_one_frResidual_eq_surface`, `localConservation_of_semiDiscreteODE`,
  `hasDerivAt_localConservation`, `sum_globalConservation_eq_boundary`.
- `modifiedMassNorm_ge_massNorm`, `modifiedMassNorm_pos`.
-/

public section

open NumericalAnalysis
open scoped Matrix

namespace PaperLib.NumericalAnalysis.FiniteElement.FluxReconstruction

open PaperLib.NumericalAnalysis.FluxReconstruction (esfrFilterMatrix esfrFilterMatrix_posSemidef)

/-! ### 1. Skew-Symmetric Hadamard Product and Hybridized Flux-Reconstruction Residual -/

section HybridizedResidual

/-- Entrywise Hadamard product `(A ⊙ B)_{ab} = A_{ab} • B_{ab}` of a scalar matrix `A` with a
module-valued two-point array `B`. -/
def hadamardProduct {ι R V : Type*} [SMul R V] (A : Matrix ι ι R) (B : ι → ι → V)
    (a b : ι) : V :=
  A a b • B a b

theorem hadamardProduct_def {ι R V : Type*} [SMul R V] (A : Matrix ι ι R)
    (B : ι → ι → V) :
    hadamardProduct A B = fun a b ↦ A a b • B a b := by
  rfl

@[simp, grind =]
theorem hadamardProduct_apply {ι R V : Type*} [SMul R V] (A : Matrix ι ι R)
    (B : ι → ι → V) (a b : ι) :
    hadamardProduct A B a b = A a b • B a b := by
  rfl

/-- For a scalar matrix `B : Matrix ι ι R`, `hadamardProduct A B` coincides with
`Matrix.hadamard`. -/
theorem hadamardProduct_eq_matrixHadamard {ι R : Type*} [Monoid R] (A B : Matrix ι ι R) :
    hadamardProduct A B = Matrix.hadamard A B := by
  rfl

/-- When `A` is skew-symmetric (`A + Aᵀ = 0`) and `B` is symmetric (`B a b = B b a`), their
entrywise Hadamard product is skew-symmetric: `(A ⊙ B)_{ab} = -(A ⊙ B)_{ba}`. -/
theorem hadamardProduct_skew_of_skew_symm {ι R V : Type*} [Ring R] [AddCommGroup V]
    [Module R V] {A : Matrix ι ι R} {B : ι → ι → V} (hA : A + Aᵀ = 0)
    (hB : ∀ a b, B a b = B b a) (a b : ι) :
    hadamardProduct A B a b = -hadamardProduct A B b a := by
  have hab : A a b + A b a = 0 := by
    simpa [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] using
      congrFun (congrFun hA a) b
  have hAs : A a b = -A b a := eq_neg_of_add_eq_zero_left hab
  rw [hadamardProduct_apply, hadamardProduct_apply, hAs, hB a b, neg_smul]

/-- The grand sum `∑_{a,b} (A ⊙ B)_{ab}` vanishes identically whenever `A` is skew-symmetric
(`A + Aᵀ = 0`) and `B` is symmetric (`B a b = B b a`). -/
theorem sum_hadamardProduct_skew_symm_eq_zero {ι R V : Type*} [Fintype ι] [Field R]
    [CharZero R] [AddCommGroup V] [Module R V] {A : Matrix ι ι R} {B : ι → ι → V}
    (hA : A + Aᵀ = 0) (hB : ∀ a b, B a b = B b a) :
    ∑ a : ι, ∑ b : ι, hadamardProduct A B a b = 0 := by
  have hswap :
      ∑ a : ι, ∑ b : ι, hadamardProduct A B a b =
        ∑ a : ι, ∑ b : ι, hadamardProduct A B b a := Finset.sum_comm
  have hsum :
      (∑ a : ι, ∑ b : ι, hadamardProduct A B a b) +
        (∑ a : ι, ∑ b : ι, hadamardProduct A B b a) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [hadamardProduct_skew_of_skew_symm hA hB a b, neg_add_cancel]
  have htwo : (2 : R) • (∑ a : ι, ∑ b : ι, hadamardProduct A B a b) = 0 := by
    rw [two_smul]
    nth_rw 2 [hswap]
    exact hsum
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Every difference `Qtilde - Qtildeᵀ` of a square matrix with its transpose is skew-symmetric. -/
theorem sub_transpose_add_transpose {ι R : Type*} [AddCommGroup R] (Qtilde : Matrix ι ι R) :
    (Qtilde - Qtildeᵀ) + (Qtilde - Qtildeᵀ)ᵀ = 0 := by
  rw [Matrix.transpose_sub, Matrix.transpose_transpose]
  abel

/-- Hybridized volume-facet skew-symmetric Hadamard divergence operator
`[χ(ξ_v^r)ᵀ, χ(ξ_f^r)ᵀ] [(Q̃ - Q̃ᵀ) ⊙ F^r] 1ᵀ`. -/
def frHybridDiv {Np Nvf : ℕ} {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (χVF : Fin Np → Fin Nvf → ℝ) (Qtilde : Matrix (Fin Nvf) (Fin Nvf) ℝ)
    (Fr : Fin Nvf → Fin Nvf → V) (i : Fin Np) : V :=
  ∑ a : Fin Nvf, χVF i a • ∑ b : Fin Nvf, hadamardProduct (Qtilde - Qtildeᵀ) Fr a b

theorem frHybridDiv_def {Np Nvf : ℕ} {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (χVF : Fin Np → Fin Nvf → ℝ) (Qtilde : Matrix (Fin Nvf) (Fin Nvf) ℝ)
    (Fr : Fin Nvf → Fin Nvf → V) :
    frHybridDiv χVF Qtilde Fr = fun i ↦
      ∑ a : Fin Nvf, χVF i a • ∑ b : Fin Nvf, hadamardProduct (Qtilde - Qtildeᵀ) Fr a b := by
  rfl

@[grind =]
theorem frHybridDiv_apply {Np Nvf : ℕ} {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (χVF : Fin Np → Fin Nvf → ℝ) (Qtilde : Matrix (Fin Nvf) (Fin Nvf) ℝ)
    (Fr : Fin Nvf → Fin Nvf → V) (i : Fin Np) :
    frHybridDiv χVF Qtilde Fr i =
      ∑ a : Fin Nvf, χVF i a • ∑ b : Fin Nvf, hadamardProduct (Qtilde - Qtildeᵀ) Fr a b := by
  rfl

/-- Boundary surface numerical flux term `∑_{f,k} χ_i(ξ_{f,k}^r) W_{f,k} (n̂^r · f^{*,r})`. -/
def frSurfaceDiv {d Np Nf Nfp m : ℕ} (χf : Fin Nf → Fin Nfp → Fin Np → ℝ)
    (Wf : Fin Nf → Fin Nfp → ℝ) (nf : Fin Nf → Fin Nfp → Fin d → ℝ)
    (fStar : Fin Nf → Fin Nfp → Fin d → Fin m → ℝ) (i : Fin Np) (s : Fin m) : ℝ :=
  ∑ f : Fin Nf, ∑ k : Fin Nfp, Wf f k * χf f k i * ∑ dir : Fin d, nf f k dir * fStar f k dir s

theorem frSurfaceDiv_def {d Np Nf Nfp m : ℕ} (χf : Fin Nf → Fin Nfp → Fin Np → ℝ)
    (Wf : Fin Nf → Fin Nfp → ℝ) (nf : Fin Nf → Fin Nfp → Fin d → ℝ)
    (fStar : Fin Nf → Fin Nfp → Fin d → Fin m → ℝ) :
    frSurfaceDiv χf Wf nf fStar = fun i s ↦
      ∑ f : Fin Nf, ∑ k : Fin Nfp,
        Wf f k * χf f k i * ∑ dir : Fin d, nf f k dir * fStar f k dir s := by
  rfl

@[grind =]
theorem frSurfaceDiv_apply {d Np Nf Nfp m : ℕ} (χf : Fin Nf → Fin Nfp → Fin Np → ℝ)
    (Wf : Fin Nf → Fin Nfp → ℝ) (nf : Fin Nf → Fin Nfp → Fin d → ℝ)
    (fStar : Fin Nf → Fin Nfp → Fin d → Fin m → ℝ) (i : Fin Np) (s : Fin m) :
    frSurfaceDiv χf Wf nf fStar i s =
      ∑ f : Fin Nf, ∑ k : Fin Nfp,
        Wf f k * χf f k i * ∑ dir : Fin d, nf f k dir * fStar f k dir s := by
  rfl

/-- Total spatial residual of the hybridized skew-symmetric flux-reconstruction semi-discretization:
`R_{s,i} = frHybridDiv_{i,s} + frSurfaceDiv_{i,s}`. -/
def frResidual {d Np Nvf Nf Nfp m : ℕ} (χVF : Fin Np → Fin Nvf → ℝ)
    (Qtilde : Matrix (Fin Nvf) (Fin Nvf) ℝ) (Fr : Fin Nvf → Fin Nvf → Fin m → ℝ)
    (χf : Fin Nf → Fin Nfp → Fin Np → ℝ) (Wf : Fin Nf → Fin Nfp → ℝ)
    (nf : Fin Nf → Fin Nfp → Fin d → ℝ) (fStar : Fin Nf → Fin Nfp → Fin d → Fin m → ℝ)
    (s : Fin m) (i : Fin Np) : ℝ :=
  frHybridDiv χVF Qtilde Fr i s + frSurfaceDiv χf Wf nf fStar i s

theorem frResidual_def {d Np Nvf Nf Nfp m : ℕ} (χVF : Fin Np → Fin Nvf → ℝ)
    (Qtilde : Matrix (Fin Nvf) (Fin Nvf) ℝ) (Fr : Fin Nvf → Fin Nvf → Fin m → ℝ)
    (χf : Fin Nf → Fin Nfp → Fin Np → ℝ) (Wf : Fin Nf → Fin Nfp → ℝ)
    (nf : Fin Nf → Fin Nfp → Fin d → ℝ) (fStar : Fin Nf → Fin Nfp → Fin d → Fin m → ℝ) :
    frResidual χVF Qtilde Fr χf Wf nf fStar = fun s i ↦
      frHybridDiv χVF Qtilde Fr i s + frSurfaceDiv χf Wf nf fStar i s := by
  rfl

@[grind =]
theorem frResidual_apply {d Np Nvf Nf Nfp m : ℕ} (χVF : Fin Np → Fin Nvf → ℝ)
    (Qtilde : Matrix (Fin Nvf) (Fin Nvf) ℝ) (Fr : Fin Nvf → Fin Nvf → Fin m → ℝ)
    (χf : Fin Nf → Fin Nfp → Fin Np → ℝ) (Wf : Fin Nf → Fin Nfp → ℝ)
    (nf : Fin Nf → Fin Nfp → Fin d → ℝ) (fStar : Fin Nf → Fin Nfp → Fin d → Fin m → ℝ)
    (s : Fin m) (i : Fin Np) :
    frResidual χVF Qtilde Fr χf Wf nf fStar s i =
      frHybridDiv χVF Qtilde Fr i s + frSurfaceDiv χf Wf nf fStar i s := by
  rfl

/-- Filtered flux-reconstruction semi-discrete right-hand side
`-(M + K)⁻¹ *ᵥ frResidual ... s`, satisfying `(M + K) *ᵥ frSemiDiscreteRHS + frResidual = 0`
whenever `IsUnit (M + K).det`. -/
noncomputable def frSemiDiscreteRHS {d Np Nvf Nf Nfp m : ℕ}
    (M K : Matrix (Fin Np) (Fin Np) ℝ) (χVF : Fin Np → Fin Nvf → ℝ)
    (Qtilde : Matrix (Fin Nvf) (Fin Nvf) ℝ) (Fr : Fin Nvf → Fin Nvf → Fin m → ℝ)
    (χf : Fin Nf → Fin Nfp → Fin Np → ℝ) (Wf : Fin Nf → Fin Nfp → ℝ)
    (nf : Fin Nf → Fin Nfp → Fin d → ℝ) (fStar : Fin Nf → Fin Nfp → Fin d → Fin m → ℝ) :
    Fin m → Fin Np → ℝ :=
  fun s ↦ -((M + K)⁻¹ *ᵥ frResidual χVF Qtilde Fr χf Wf nf fStar s)

theorem frSemiDiscreteRHS_def {d Np Nvf Nf Nfp m : ℕ}
    (M K : Matrix (Fin Np) (Fin Np) ℝ) (χVF : Fin Np → Fin Nvf → ℝ)
    (Qtilde : Matrix (Fin Nvf) (Fin Nvf) ℝ) (Fr : Fin Nvf → Fin Nvf → Fin m → ℝ)
    (χf : Fin Nf → Fin Nfp → Fin Np → ℝ) (Wf : Fin Nf → Fin Nfp → ℝ)
    (nf : Fin Nf → Fin Nfp → Fin d → ℝ) (fStar : Fin Nf → Fin Nfp → Fin d → Fin m → ℝ) :
    frSemiDiscreteRHS M K χVF Qtilde Fr χf Wf nf fStar =
      fun s ↦ -((M + K)⁻¹ *ᵥ frResidual χVF Qtilde Fr χf Wf nf fStar s) := by
  rfl

/-- Solving `(M + K) *ᵥ u' + R = 0` is equivalent to `u' = frSemiDiscreteRHS ...` when `M + K` is
invertible (`IsUnit (M + K).det`). -/
theorem mulVec_add_frResidual_eq_zero_iff {d Np Nvf Nf Nfp m : ℕ}
    {M K : Matrix (Fin Np) (Fin Np) ℝ} (hdet : IsUnit (M + K).det)
    (χVF : Fin Np → Fin Nvf → ℝ) (Qtilde : Matrix (Fin Nvf) (Fin Nvf) ℝ)
    (Fr : Fin Nvf → Fin Nvf → Fin m → ℝ) (χf : Fin Nf → Fin Nfp → Fin Np → ℝ)
    (Wf : Fin Nf → Fin Nfp → ℝ) (nf : Fin Nf → Fin Nfp → Fin d → ℝ)
    (fStar : Fin Nf → Fin Nfp → Fin d → Fin m → ℝ) (u' : Fin m → Fin Np → ℝ) (s : Fin m) :
    (M + K) *ᵥ u' s + frResidual χVF Qtilde Fr χf Wf nf fStar s = 0 ↔
      u' s = frSemiDiscreteRHS M K χVF Qtilde Fr χf Wf nf fStar s := by
  constructor
  · intro h
    have hmul : (M + K) *ᵥ u' s = -frResidual χVF Qtilde Fr χf Wf nf fStar s :=
      eq_neg_of_add_eq_zero_left h
    have hinv := congrArg ((M + K)⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_neg] at hinv
    exact hinv
  · intro h
    rw [h, frSemiDiscreteRHS_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, neg_add_cancel]

end HybridizedResidual

/-! ### 2. Local Conservation and Global Telescopic Conservation -/

section Conservation

/-- Under constant-mode reproduction `∑ i, oneVec i * χVF i a = 1` at every volume/facet point
and symmetry `Fr a b = Fr b a` of the two-point flux matrix, pairing `frHybridDiv` with `oneVec`
annihilates the hybridized volume-facet term identically. -/
theorem dotProduct_one_frHybridDiv_eq_zero {Np Nvf : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V] {χVF : Fin Np → Fin Nvf → ℝ} {oneVec : Fin Np → ℝ}
    (honeVF : ∀ a : Fin Nvf, ∑ i : Fin Np, oneVec i * χVF i a = 1)
    (Qtilde : Matrix (Fin Nvf) (Fin Nvf) ℝ) {Fr : Fin Nvf → Fin Nvf → V}
    (hFr : ∀ a b, Fr a b = Fr b a) :
    ∑ i : Fin Np, oneVec i • frHybridDiv χVF Qtilde Fr i = 0 := by
  have hdist :
      (∑ i : Fin Np, oneVec i • frHybridDiv χVF Qtilde Fr i) =
        ∑ i : Fin Np, ∑ a : Fin Nvf, (oneVec i * χVF i a) •
          ∑ b : Fin Nvf, hadamardProduct (Qtilde - Qtildeᵀ) Fr a b := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [frHybridDiv_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ smul_smul _ _ _
  rw [hdist, Finset.sum_comm]
  have hred :
      (∑ a : Fin Nvf, ∑ i : Fin Np, (oneVec i * χVF i a) •
          ∑ b : Fin Nvf, hadamardProduct (Qtilde - Qtildeᵀ) Fr a b) =
        ∑ a : Fin Nvf, ∑ b : Fin Nvf, hadamardProduct (Qtilde - Qtildeᵀ) Fr a b := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_smul, honeVF a, one_smul]
  rw [hred]
  exact sum_hadamardProduct_skew_symm_eq_zero (sub_transpose_add_transpose Qtilde) hFr

/-- Under constant-mode reproduction `oneVec ⬝ᵥ χf f k = 1` on every facet quadrature node,
left-multiplying `frSurfaceDiv` by `oneVec` recovers the exact boundary surface flux integral
`∑_{f,k} W_{f,k} (n̂^r · f^{*,r})`. -/
theorem dotProduct_one_frSurfaceDiv_eq {d Np Nf Nfp m : ℕ}
    {χf : Fin Nf → Fin Nfp → Fin Np → ℝ} {oneVec : Fin Np → ℝ}
    (hχf : ∀ f k, oneVec ⬝ᵥ χf f k = 1) (Wf : Fin Nf → Fin Nfp → ℝ)
    (nf : Fin Nf → Fin Nfp → Fin d → ℝ) (fStar : Fin Nf → Fin Nfp → Fin d → Fin m → ℝ)
    (s : Fin m) :
    oneVec ⬝ᵥ (fun i ↦ frSurfaceDiv χf Wf nf fStar i s) =
      ∑ f : Fin Nf, ∑ k : Fin Nfp, Wf f k * ∑ dir : Fin d, nf f k dir * fStar f k dir s := by
  simp only [dotProduct, frSurfaceDiv_apply]
  have hdist :
      (∑ i : Fin Np, oneVec i * ∑ f : Fin Nf, ∑ k : Fin Nfp,
          Wf f k * χf f k i * ∑ dir : Fin d, nf f k dir * fStar f k dir s) =
        ∑ i : Fin Np, ∑ f : Fin Nf, ∑ k : Fin Nfp,
          oneVec i * χf f k i * (Wf f k * ∑ dir : Fin d, nf f k dir * fStar f k dir s) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdist, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul]
  change (oneVec ⬝ᵥ χf f k) * (Wf f k * ∑ dir : Fin d, nf f k dir * fStar f k dir s) = _
  rw [hχf f k, one_mul]

/-- Total residual annihilation under constant-mode pairing:
`oneVec ⬝ᵥ frResidual ... s = ∑_{f,k} W_{f,k} (n̂^r · f^{*,r})`. -/
theorem dotProduct_one_frResidual_eq_surface {d Np Nvf Nf Nfp m : ℕ}
    {χVF : Fin Np → Fin Nvf → ℝ} {oneVec : Fin Np → ℝ}
    (honeVF : ∀ a : Fin Nvf, ∑ i : Fin Np, oneVec i * χVF i a = 1)
    (Qtilde : Matrix (Fin Nvf) (Fin Nvf) ℝ) {Fr : Fin Nvf → Fin Nvf → Fin m → ℝ}
    (hFr : ∀ a b, Fr a b = Fr b a)
    {χf : Fin Nf → Fin Nfp → Fin Np → ℝ} (hχf : ∀ f k, oneVec ⬝ᵥ χf f k = 1)
    (Wf : Fin Nf → Fin Nfp → ℝ) (nf : Fin Nf → Fin Nfp → Fin d → ℝ)
    (fStar : Fin Nf → Fin Nfp → Fin d → Fin m → ℝ) (s : Fin m) :
    oneVec ⬝ᵥ frResidual χVF Qtilde Fr χf Wf nf fStar s =
      ∑ f : Fin Nf, ∑ k : Fin Nfp, Wf f k * ∑ dir : Fin d, nf f k dir * fStar f k dir s := by
  have hhyb : oneVec ⬝ᵥ (fun i ↦ frHybridDiv χVF Qtilde Fr i s) = 0 := by
    have h0 := congrFun (dotProduct_one_frHybridDiv_eq_zero honeVF Qtilde hFr) s
    simpa [dotProduct, Finset.sum_apply, smul_eq_mul] using h0
  have hsplit :
      oneVec ⬝ᵥ frResidual χVF Qtilde Fr χf Wf nf fStar s =
        oneVec ⬝ᵥ (fun i ↦ frHybridDiv χVF Qtilde Fr i s) +
          oneVec ⬝ᵥ (fun i ↦ frSurfaceDiv χf Wf nf fStar i s) := by
    simp only [dotProduct, frResidual_apply, mul_add, Finset.sum_add_distrib]
  rw [hsplit, hhyb, zero_add, dotProduct_one_frSurfaceDiv_eq hχf Wf nf fStar s]

/-- **Local conservation of the filtered flux-reconstruction semi-discretization**: whenever
`oneVec ᵥ* K = 0` and `(M + K) *ᵥ u' s + frResidual ... s = 0`, the filter matrix `K` drops out
completely and the mass-weighted discrete integral satisfies
`(oneVec ᵥ* M) ⬝ᵥ u' s = -∑_{f,k} W_{f,k} (n̂^r · f^{*,r})`. -/
theorem localConservation_of_semiDiscreteODE {d Np Nvf Nf Nfp m : ℕ}
    (M K : Matrix (Fin Np) (Fin Np) ℝ) {oneVec : Fin Np → ℝ} (hK : oneVec ᵥ* K = 0)
    {χVF : Fin Np → Fin Nvf → ℝ} (honeVF : ∀ a : Fin Nvf, ∑ i : Fin Np, oneVec i * χVF i a = 1)
    (Qtilde : Matrix (Fin Nvf) (Fin Nvf) ℝ) {Fr : Fin Nvf → Fin Nvf → Fin m → ℝ}
    (hFr : ∀ a b, Fr a b = Fr b a)
    {χf : Fin Nf → Fin Nfp → Fin Np → ℝ} (hχf : ∀ f k, oneVec ⬝ᵥ χf f k = 1)
    (Wf : Fin Nf → Fin Nfp → ℝ) (nf : Fin Nf → Fin Nfp → Fin d → ℝ)
    (fStar : Fin Nf → Fin Nfp → Fin d → Fin m → ℝ)
    {u' : Fin m → Fin Np → ℝ} (s : Fin m)
    (hode : (M + K) *ᵥ u' s + frResidual χVF Qtilde Fr χf Wf nf fStar s = 0) :
    (oneVec ᵥ* M) ⬝ᵥ u' s =
      -(∑ f : Fin Nf, ∑ k : Fin Nfp, Wf f k * ∑ dir : Fin d, nf f k dir * fStar f k dir s) := by
  have hMK : oneVec ᵥ* (M + K) = oneVec ᵥ* M := by
    rw [Matrix.vecMul_add, hK, add_zero]
  have hdot := congrArg (oneVec ⬝ᵥ ·) hode
  rw [dotProduct_add, dotProduct_zero, Matrix.dotProduct_mulVec, hMK,
    dotProduct_one_frResidual_eq_surface honeVF Qtilde hFr hχf Wf nf fStar s] at hdot
  exact eq_neg_of_add_eq_zero_left hdot

/-- **Time-derivative form of local conservation** along any time-differentiable modal trajectory
`uHat` with time-varying adaptive filter matrix `K t` satisfying `oneVec ᵥ* K t = 0`. -/
theorem hasDerivAt_localConservation {d Np Nvf Nf Nfp m : ℕ}
    (M : Matrix (Fin Np) (Fin Np) ℝ) (K : ℝ → Matrix (Fin Np) (Fin Np) ℝ)
    {oneVec : Fin Np → ℝ} (hK : ∀ t, oneVec ᵥ* K t = 0)
    {χVF : Fin Np → Fin Nvf → ℝ} (honeVF : ∀ a : Fin Nvf, ∑ i : Fin Np, oneVec i * χVF i a = 1)
    (Qtilde : Matrix (Fin Nvf) (Fin Nvf) ℝ) {Fr : Fin Nvf → Fin Nvf → Fin m → ℝ}
    (hFr : ∀ a b, Fr a b = Fr b a)
    {χf : Fin Nf → Fin Nfp → Fin Np → ℝ} (hχf : ∀ f k, oneVec ⬝ᵥ χf f k = 1)
    (Wf : Fin Nf → Fin Nfp → ℝ) (nf : Fin Nf → Fin Nfp → Fin d → ℝ)
    (fStar : ℝ → Fin Nf → Fin Nfp → Fin d → Fin m → ℝ)
    {uHat : ℝ → Fin m → Fin Np → ℝ} {uHat' : ℝ → Fin m → Fin Np → ℝ} {t : ℝ} (s : Fin m)
    (hderiv : ∀ i : Fin Np, HasDerivAt (fun τ ↦ uHat τ s i) (uHat' t s i) t)
    (hode : (M + K t) *ᵥ uHat' t s +
      frResidual χVF Qtilde Fr χf Wf nf (fStar t) s = 0) :
    HasDerivAt (fun τ ↦ (oneVec ᵥ* M) ⬝ᵥ uHat τ s)
      (-(∑ f : Fin Nf, ∑ k : Fin Nfp, Wf f k * ∑ dir : Fin d, nf f k dir * fStar t f k dir s))
      t := by
  have hcons := localConservation_of_semiDiscreteODE M (K t) (hK t) honeVF Qtilde hFr hχf
    Wf nf (fStar t) s hode
  rw [← hcons]
  have hfun : (fun τ ↦ (oneVec ᵥ* M) ⬝ᵥ uHat τ s) =
      fun τ ↦ ∑ i : Fin Np, (oneVec ᵥ* M) i * uHat τ s i := rfl
  rw [hfun]
  have hterm : ∀ i : Fin Np,
      HasDerivAt (fun τ ↦ (oneVec ᵥ* M) i * uHat τ s i) ((oneVec ᵥ* M) i * uHat' t s i) t :=
    fun i ↦ (hderiv i).const_mul ((oneVec ᵥ* M) i)
  simpa only [dotProduct] using HasDerivAt.fun_sum fun i _ ↦ hterm i

/-- **Global telescopic conservation across multi-element meshes**: when paired interior
quadrature nodes `(e, f, k) ↔ some (e', f', k')` have opposite weighted normal fluxes
`Wf e f k * (n̂ · f*) = - Wf e' f' k' * (n̂' · f*')`, summing the local element conservation
rates across all elements `e : Fin Ne` cancels every interior face contribution and leaves only
the physical domain boundary faces (`opp b = none`). -/
theorem sum_globalConservation_eq_boundary {d Ne Nf Nfp : ℕ}
    (Wf : Fin Ne → Fin Nf → Fin Nfp → ℝ) (nf : Fin Ne → Fin Nf → Fin Nfp → Fin d → ℝ)
    (fStar : Fin Ne → Fin Nf → Fin Nfp → Fin d → ℝ)
    (opp : Fin Ne × Fin Nf × Fin Nfp → Option (Fin Ne × Fin Nf × Fin Nfp))
    (hopp_symm : ∀ b b', opp b = some b' → opp b' = some b)
    (hflux_antisym : ∀ b b', opp b = some b' →
      Wf b.1 b.2.1 b.2.2 * (∑ dir : Fin d, nf b.1 b.2.1 b.2.2 dir * fStar b.1 b.2.1 b.2.2 dir) =
        -(Wf b'.1 b'.2.1 b'.2.2 *
          (∑ dir : Fin d, nf b'.1 b'.2.1 b'.2.2 dir * fStar b'.1 b'.2.1 b'.2.2 dir))) :
    (∑ e : Fin Ne, -(∑ f : Fin Nf, ∑ k : Fin Nfp,
        Wf e f k * ∑ dir : Fin d, nf e f k dir * fStar e f k dir)) =
      -(∑ b ∈ Finset.univ.filter (fun b : Fin Ne × Fin Nf × Fin Nfp ↦ opp b = none),
        Wf b.1 b.2.1 b.2.2 *
          ∑ dir : Fin d, nf b.1 b.2.1 b.2.2 dir * fStar b.1 b.2.1 b.2.2 dir) := by
  let g : Fin Ne × Fin Nf × Fin Nfp → ℝ := fun b ↦
    Wf b.1 b.2.1 b.2.2 *
      ∑ dir : Fin d, nf b.1 b.2.1 b.2.2 dir * fStar b.1 b.2.1 b.2.2 dir
  have hsum_all :
      (∑ e : Fin Ne, ∑ f : Fin Nf, ∑ k : Fin Nfp, g (e, f, k)) =
        ∑ b : Fin Ne × Fin Nf × Fin Nfp, g b := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    exact (Fintype.sum_prod_type (f := fun p : Fin Nf × Fin Nfp ↦ g (e, p))).symm
  have hint_zero :
      ∑ b ∈ Finset.univ.filter (fun b : Fin Ne × Fin Nf × Fin Nfp ↦ (opp b).isSome), g b = 0 := by
    let sInt := Finset.univ.filter (fun b : Fin Ne × Fin Nf × Fin Nfp ↦ (opp b).isSome)
    let τ : Fin Ne × Fin Nf × Fin Nfp → Fin Ne × Fin Nf × Fin Nfp := fun b ↦
      match opp b with
      | some b' => b'
      | none => b
    have hτ_mem : ∀ b ∈ sInt, τ b ∈ sInt := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists,
        sInt] at hb ⊢
      rcases hb with ⟨b', hb'⟩
      refine ⟨b, ?_⟩
      simpa [τ, hb'] using hopp_symm b b' hb'
    have hτ_invol : ∀ b ∈ sInt, τ (τ b) = b := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists,
        sInt] at hb
      rcases hb with ⟨b', hb'⟩
      have hb'' := hopp_symm b b' hb'
      simp [τ, hb', hb'']
    have hτ_swap : ∑ b ∈ sInt, g b = ∑ b ∈ sInt, g (τ b) :=
      Finset.sum_bij' (fun b _ ↦ τ b) (fun b _ ↦ τ b) hτ_mem hτ_mem hτ_invol hτ_invol
        fun b hb ↦ by rw [hτ_invol b hb]
    have hadd : (∑ b ∈ sInt, g b) + (∑ b ∈ sInt, g (τ b)) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists,
        sInt] at hb
      rcases hb with ⟨b', hb'⟩
      have hant := hflux_antisym b b' hb'
      change g b = -g b' at hant
      simp [τ, hb', hant]
    linarith
  have hpart :
      (∑ b : Fin Ne × Fin Nf × Fin Nfp, g b) =
        (∑ b ∈ Finset.univ.filter (fun b : Fin Ne × Fin Nf × Fin Nfp ↦ (opp b).isSome), g b) +
        (∑ b ∈ Finset.univ.filter (fun b : Fin Ne × Fin Nf × Fin Nfp ↦ opp b = none), g b) := by
    have hcompl :
        Finset.univ.filter (fun b : Fin Ne × Fin Nf × Fin Nfp ↦ opp b = none) =
          Finset.univ.filter (fun b : Fin Ne × Fin Nf × Fin Nfp ↦ ¬(opp b).isSome) := by
      ext b
      cases h : opp b <;> simp [h]
    rw [hcompl]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ g).symm
  rw [Finset.sum_neg_distrib, hsum_all, hpart, hint_zero, zero_add]

end Conservation

/-! ### 3. Modified-Norm Stability -/

section Stability

/-- **Modified-norm coercivity (`vᵀ M v ≤ vᵀ (M + K(c)) v`)**: for any nonnegative filter weights
`c α ≥ 0`, nonnegative quadrature weights `wq ≥ 0`, and nonnegative Jacobians `Jq ≥ 0`, the
modified mass quadratic form `M + K(c)` dominates the element mass quadratic form `M`. -/
theorem modifiedMassNorm_ge_massNorm {d Np Nq : ℕ}
    (M : Matrix (Fin Np) (Fin Np) ℝ) (χ : Fin Np → MvPolynomial (Fin d) ℝ)
    (αs : Finset (Fin d → ℕ)) {c : (Fin d → ℕ) → ℝ} (hc : ∀ α ∈ αs, 0 ≤ c α)
    (ξq : Fin Nq → Fin d → ℝ) {wq Jq : Fin Nq → ℝ} (hw : ∀ q, 0 ≤ wq q) (hJ : ∀ q, 0 ≤ Jq q)
    (v : Fin Np → ℝ) :
    v ⬝ᵥ (M *ᵥ v) ≤ v ⬝ᵥ ((M + esfrFilterMatrix χ αs c ξq wq Jq) *ᵥ v) := by
  have hpsd := (esfrFilterMatrix_posSemidef χ αs hc ξq hw hJ).dotProduct_mulVec_nonneg v
  simp only [star_trivial] at hpsd
  rw [Matrix.add_mulVec, dotProduct_add]
  linarith

/-- Strict positivity of the modified mass quadratic form `vᵀ (M + K(c)) v` for all nonzero
vectors when `M` is positive definite and `c α ≥ 0`. -/
theorem modifiedMassNorm_pos {d Np Nq : ℕ}
    {M : Matrix (Fin Np) (Fin Np) ℝ} (hM : M.PosDef)
    (χ : Fin Np → MvPolynomial (Fin d) ℝ) (αs : Finset (Fin d → ℕ))
    {c : (Fin d → ℕ) → ℝ} (hc : ∀ α ∈ αs, 0 ≤ c α)
    (ξq : Fin Nq → Fin d → ℝ) {wq Jq : Fin Nq → ℝ} (hw : ∀ q, 0 ≤ wq q) (hJ : ∀ q, 0 ≤ Jq q)
    {v : Fin Np → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ ((M + esfrFilterMatrix χ αs c ξq wq Jq) *ᵥ v) :=
  lt_of_lt_of_le (hM.dotProduct_mulVec_pos hv)
    (modifiedMassNorm_ge_massNorm M χ αs hc ξq hw hJ v)

end Stability

end PaperLib.NumericalAnalysis.FiniteElement.FluxReconstruction
