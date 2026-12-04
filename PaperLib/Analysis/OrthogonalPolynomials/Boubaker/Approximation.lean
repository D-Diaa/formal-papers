module

public import PaperLib.Analysis.OrthogonalPolynomials.Boubaker.Basic
public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import PaperLib.NumericalAnalysis.Approximation.LeastSquares
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.Polynomial

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Unit-Interval $L^2$ Hilbert-Space Theory and Best Approximation by Boubaker Polynomials

This module establishes the real inner-product Gram-matrix criterion and develops best
$L^2([0, 1])$ approximation in the Boubaker polynomial basis:

1. **Real inner-product Gram matrix criterion (`PaperLib.InnerProductSpace.innerGramMatrix`)**:
   symmetry, positive semidefiniteness, bilinear and quadratic form identities, kernel
   characterization, and the five-way equivalence between linear independence, strict positive
   definiteness, positivity of the Gram determinant, nonvanishing of the Gram determinant, and
   matrix invertibility.
2. **Unit-interval $L^2([0, 1])$ Hilbert space, Boubaker subspace, and Gram matrix
   (`PaperLib.Polynomial.UnitIntervalL2`, `PaperLib.Polynomial.boubakerLp`,
   `PaperLib.Polynomial.boubakerSubspace`, `PaperLib.Polynomial.boubakerGramMatrix`)**:
   injective polynomial evaluation into $L^2([0, 1])$, strict positive definiteness of the Hilbert
   matrix, the congruence `Q_N = M_N * H_{N + 1} * M_Nᵀ` via `PaperLib.Polynomial.boubakerMatrix`,
   the determinant identity `det Q_N = det H_{N + 1} > 0`, dimension `N + 1` and degree-`≤ N`
   characterization of `boubakerSubspace N`, and concrete non-orthogonality witnesses.
3. **Best $L^2([0, 1])$ approximation, normal equations, Taylor rate, and $L^2$ completeness
   (`PaperLib.Polynomial.boubakerBestApprox`, `PaperLib.Polynomial.boubakerApproxCoeff`)**:
   orthogonal projection onto `boubakerSubspace N`, Pythagorean optimality and uniqueness, normal
   equations via `(boubakerGramMatrix N)⁻¹`, quantitative $C^{N + 1}([0, 1])$ Taylor error bounds
   with denominators `(N + 1)! * √(2N + 3)` and `(N + 1) * √(2N + 3)`, low-degree comparison on
   `x ↦ x`, and density and norm convergence as `N → ∞` for every `u ∈ L^2([0, 1])`.

## Main definitions

* `PaperLib.InnerProductSpace.innerGramMatrix`, `PaperLib.Polynomial.UnitIntervalL2`,
  `PaperLib.Polynomial.toUnitIntervalL2`, `PaperLib.ContinuousOn.toUnitIntervalL2`,
  `PaperLib.Polynomial.evalUnitIntervalL2`, `PaperLib.Polynomial.boubakerLp`,
  `PaperLib.Polynomial.boubakerSubspace`, `PaperLib.Polynomial.boubakerGramMatrix`,
  `PaperLib.Polynomial.boubakerBestApprox`, `PaperLib.Polynomial.boubakerApproxCoeff`.

## Main results

* `namespace PaperLib.InnerProductSpace`: `isSymm_innerGramMatrix`,
  `posSemidef_innerGramMatrix`, `dotProduct_innerGramMatrix_mulVec`,
  `dotProduct_innerGramMatrix_mulVec_self`, `innerGramMatrix_mulVec_eq_zero_iff`,
  `posDef_innerGramMatrix_iff_linearIndependent`, `det_innerGramMatrix_pos_iff_linearIndependent`,
  `det_innerGramMatrix_ne_zero_iff_linearIndependent`,
  `isUnit_innerGramMatrix_iff_linearIndependent`, `tfae_innerGramMatrix`.
* `namespace PaperLib.Polynomial` ($L^2([0, 1])$ subspace and Gram matrix):
  `PaperLib.ContinuousOn.memLp_unitInterval`, `inner_toUnitIntervalL2_eq_setIntegral`,
  `inner_toUnitIntervalL2_eq_intervalIntegral`, `norm_sq_toUnitIntervalL2_eq_intervalIntegral`,
  `evalUnitIntervalL2_injective`, `inner_boubakerLp_eq_intervalIntegral`,
  `inner_boubakerLp_right_eq_setIntegral`, `boubakerSubspace_mono`,
  `polynomial_mem_boubakerSubspace`, `finrank_boubakerSubspace`,
  `boubakerGramMatrix_eq_leastSquares_gramMatrix`, `boubakerGramMatrix_eq_mul_hilbertMatrix`,
  `isSymm_boubakerGramMatrix`, `posDef_boubakerGramMatrix`,
  `det_boubakerGramMatrix_eq_det_hilbertMatrix`, `det_boubakerGramMatrix_pos`,
  `det_boubakerGramMatrix_ne_zero`, `isUnit_boubakerGramMatrix`,
  `inv_boubakerGramMatrix_eq_mul_inv_hilbertMatrix`, `isSymm_inv_boubakerGramMatrix`,
  `posDef_inv_boubakerGramMatrix`, `linearIndependent_boubakerLp`.
* `namespace PaperLib.Polynomial` (best approximation, Taylor rate, and density):
  `norm_sub_boubakerBestApprox_le`, `eq_boubakerBestApprox_iff`,
  `boubakerApproxCoeff_eq_vecMul`, `boubakerGramMatrix_mulVec_boubakerApproxCoeff`,
  `boubakerBestApprox_eq_sum`, `eq_boubakerApproxCoeff_iff`, `eq_boubakerApproxCoeff_iff_mulVec`,
  `norm_sub_boubakerBestApprox_le_div_factorial_mul_sqrt`,
  `norm_sub_boubakerBestApprox_le_div_succ_mul_sqrt`,
  `norm_sub_boubakerBestApprox_le_div_factorial_mul_sqrt_of_contDiff`,
  `norm_sub_boubakerBestApprox_le_div_succ_mul_sqrt_of_contDiff`,
  `exists_mem_Icc_max_iteratedDeriv_boubakerBestApprox_le`,
  `tendsto_norm_sub_boubakerBestApprox_atTop`,
  `tendsto_norm_sub_sum_boubakerApproxCoeff_atTop`, `tendsto_boubakerBestApprox_atTop`,
  `dense_iUnion_boubakerSubspace`.

## References

* K. Boubaker, *On Modified Boubaker Polynomials: Some Differential and Analytical Properties of the
  New Polynomials Issued from an Attempt for Solving Bi-varied Heat Equation*, Trends Appl. Sci.
  Res. **2** (2007), 540–544, `doi:10.3923/tasr.2007.540.544`.
* K. Rabiei, Y. Ordokhani, and E. Babolian, *The Boubaker polynomials and their application to
  solve fractional optimal control problems*, Nonlinear Dyn. **88** (2017), 1013–1026,
  `doi:10.1007/s11071-016-3291-2`.
* J. A. Wilson, *Orthogonal Functions from Gram Determinants*, SIAM J. Math. Anal. **22** (1991),
  1147–1155, `doi:10.1137/0522074`.
* F. Deutsch, *Best Approximation in Inner Product Spaces*, CMS Books in Mathematics, Springer,
  2001, `doi:10.1007/978-1-4684-9298-9`.
-/

public section

open Polynomial InnerProductSpace
open scoped ENNReal InnerProductSpace Matrix Polynomial Topology

namespace PaperLib

/-! ### Part 1: General Real Inner-Product Gram Matrix Criterion -/

namespace InnerProductSpace

section GeneralIndex

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real Gram matrix of `v : ι → E` in a real inner product space, with `(i, j)`-entry
`⟪v i, v j⟫_ℝ`. -/
def innerGramMatrix (v : ι → E) : Matrix ι ι ℝ := Matrix.of fun i j ↦ ⟪v i, v j⟫_ℝ

theorem innerGramMatrix_def (v : ι → E) :
    innerGramMatrix v = Matrix.of fun i j ↦ ⟪v i, v j⟫_ℝ := by rfl

@[simp, grind =]
theorem innerGramMatrix_apply (v : ι → E) (i j : ι) : innerGramMatrix v i j = ⟪v i, v j⟫_ℝ := by rfl

@[simp]
theorem innerGramMatrix_transpose (v : ι → E) : (innerGramMatrix v)ᵀ = innerGramMatrix v := by
  ext i j; simp [real_inner_comm]

/-- Every real inner-product Gram matrix is symmetric. -/
theorem isSymm_innerGramMatrix (v : ι → E) : (innerGramMatrix v).IsSymm :=
  innerGramMatrix_transpose v

/-- Every real inner-product Gram matrix is Hermitian. -/
theorem isHermitian_innerGramMatrix (v : ι → E) : (innerGramMatrix v).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact innerGramMatrix_transpose v

end GeneralIndex

section FintypeIndex

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bilinear form identity `c ⬝ᵥ (innerGramMatrix v *ᵥ d) = ⟪∑ i, c i • v i, ∑ j, d j • v j⟫_ℝ`. -/
theorem dotProduct_innerGramMatrix_mulVec (v : ι → E) (c d : ι → ℝ) :
    dotProduct c (innerGramMatrix v *ᵥ d) = ⟪∑ i, c i • v i, ∑ j, d j • v j⟫_ℝ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]; simp_rw [real_inner_smul_left, real_inner_smul_right]
  simp only [Matrix.mulVec, dotProduct, innerGramMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic form identity `c ⬝ᵥ (innerGramMatrix v *ᵥ c) = ‖∑ i, c i • v i‖ ^ 2`. -/
theorem dotProduct_innerGramMatrix_mulVec_self (v : ι → E) (c : ι → ℝ) :
    dotProduct c (innerGramMatrix v *ᵥ c) = ‖∑ i, c i • v i‖ ^ 2 := by
  rw [dotProduct_innerGramMatrix_mulVec, real_inner_self_eq_norm_sq]

/-- Kernel characterization for `innerGramMatrix`: `G *ᵥ c = 0` iff `∑ i, c i • v i = 0`. -/
theorem innerGramMatrix_mulVec_eq_zero_iff (v : ι → E) (c : ι → ℝ) :
    innerGramMatrix v *ᵥ c = 0 ↔ ∑ i, c i • v i = 0 := by
  refine ⟨fun hc ↦ ?_, fun hsum ↦ ?_⟩
  · have hsq : ‖∑ i, c i • v i‖ ^ 2 = 0 := by
      rw [← dotProduct_innerGramMatrix_mulVec_self, hc, dotProduct_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · ext i
    have hi : ⟪v i, ∑ j, c j • v j⟫_ℝ = 0 := by rw [hsum, inner_zero_right]
    rw [inner_sum] at hi
    simpa [Matrix.mulVec, dotProduct, real_inner_smul_right, mul_comm] using hi

end FintypeIndex

section FiniteIndex

variable {ι : Type*} [Finite ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every finite real inner-product Gram matrix is positive semidefinite. -/
theorem posSemidef_innerGramMatrix (v : ι → E) : (innerGramMatrix v).PosSemidef := by
  cases nonempty_fintype ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_innerGramMatrix v) fun c ↦ ?_
  rw [star_trivial, dotProduct_innerGramMatrix_mulVec_self]; exact sq_nonneg _

/-- `innerGramMatrix v` is strictly positive definite iff `v` is linearly independent over `ℝ`. -/
theorem posDef_innerGramMatrix_iff_linearIndependent (v : ι → E) :
    (innerGramMatrix v).PosDef ↔ LinearIndependent ℝ v := by
  cases nonempty_fintype ι
  rw [Matrix.posDef_iff_dotProduct_mulVec, Fintype.linearIndependent_iff]
  refine ⟨fun ⟨_, hpos⟩ c hc i ↦ ?_, fun hli ↦ ⟨isHermitian_innerGramMatrix v, fun c hc ↦ ?_⟩⟩
  · by_contra hci
    have hgt := hpos (fun h0 : c = 0 ↦ hci (by simp [h0]))
    rw [star_trivial, dotProduct_innerGramMatrix_mulVec_self, hc, norm_zero, sq, mul_zero] at hgt
    exact lt_irrefl 0 hgt
  · rw [star_trivial, dotProduct_innerGramMatrix_mulVec_self]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun hsum ↦ hc (funext (hli c hsum)))

end FiniteIndex

section DecidableFintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nonvanishing of `(innerGramMatrix v).det` is equivalent to `ℝ`-linear independence of `v`. -/
theorem det_innerGramMatrix_ne_zero_iff_linearIndependent (v : ι → E) :
    (innerGramMatrix v).det ≠ 0 ↔ LinearIndependent ℝ v := by
  rw [← (posSemidef_innerGramMatrix v).posDef_iff_det_ne_zero,
    posDef_innerGramMatrix_iff_linearIndependent]

/-- Matrix invertibility of `innerGramMatrix v` is equivalent to `ℝ`-linear independence of `v`. -/
theorem isUnit_innerGramMatrix_iff_linearIndependent (v : ι → E) :
    IsUnit (innerGramMatrix v) ↔ LinearIndependent ℝ v := by
  rw [← (posSemidef_innerGramMatrix v).posDef_iff_isUnit,
    posDef_innerGramMatrix_iff_linearIndependent]

/-- Strict positivity `0 < (innerGramMatrix v).det` is equivalent to `ℝ`-linear independence of
`v`. -/
theorem det_innerGramMatrix_pos_iff_linearIndependent (v : ι → E) :
    0 < (innerGramMatrix v).det ↔ LinearIndependent ℝ v :=
  ⟨fun h ↦ (det_innerGramMatrix_ne_zero_iff_linearIndependent v).mp h.ne',
    fun h ↦ ((posDef_innerGramMatrix_iff_linearIndependent v).mpr h).det_pos⟩

/-- Five-way `List.TFAE` equivalence between linear independence of `v`, positive definiteness of
`innerGramMatrix v`, strict positivity of its determinant, nonvanishing of its determinant, and
invertibility of `innerGramMatrix v`. -/
theorem tfae_innerGramMatrix (v : ι → E) :
    List.TFAE [LinearIndependent ℝ v, (innerGramMatrix v).PosDef, 0 < (innerGramMatrix v).det,
      (innerGramMatrix v).det ≠ 0, IsUnit (innerGramMatrix v)] := by
  tfae_have 1 ↔ 2 := (posDef_innerGramMatrix_iff_linearIndependent v).symm
  tfae_have 1 ↔ 3 := (det_innerGramMatrix_pos_iff_linearIndependent v).symm
  tfae_have 1 ↔ 4 := (det_innerGramMatrix_ne_zero_iff_linearIndependent v).symm
  tfae_have 1 ↔ 5 := (isUnit_innerGramMatrix_iff_linearIndependent v).symm
  tfae_finish

end DecidableFintype

end InnerProductSpace

/-! ### Part 2: Unit-Interval $L^2([0, 1])$ Hilbert Space, Boubaker Subspace, and Gram Matrix -/

/-- Any real-valued function continuous on `Set.Icc 0 1` belongs to
`MemLp f 2 (volume.restrict (Set.Icc 0 1))`. -/
theorem ContinuousOn.memLp_unitInterval {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MeasureTheory.MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc hC)

namespace Polynomial

/-- The real Hilbert space $L^2([0, 1])$ of square-integrable real-valued functions with respect to
Lebesgue measure restricted to `Set.Icc (0 : ℝ) 1`. -/
abbrev UnitIntervalL2 : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Constructor embedding a square-integrable function `f : ℝ → ℝ` on `Set.Icc (0 : ℝ) 1` into
`PaperLib.Polynomial.UnitIntervalL2`. -/
noncomputable def toUnitIntervalL2 (f : ℝ → ℝ)
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    UnitIntervalL2 := hf.toLp f

theorem toUnitIntervalL2_def (f : ℝ → ℝ)
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    toUnitIntervalL2 f hf = hf.toLp f := by rfl

theorem coeFn_toUnitIntervalL2 (f : ℝ → ℝ)
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    (toUnitIntervalL2 f hf : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] f :=
  hf.coeFn_toLp

/-- Inner product of two `toUnitIntervalL2` elements as a set integral over `Set.Icc (0 : ℝ) 1`. -/
theorem inner_toUnitIntervalL2_eq_setIntegral {f g : ℝ → ℝ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ⟪toUnitIntervalL2 f hf, toUnitIntervalL2 g hg⟫_ℝ = ∫ x in Set.Icc (0 : ℝ) 1, f x * g x := by
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [coeFn_toUnitIntervalL2 f hf, coeFn_toUnitIntervalL2 g hg] with x hfx hgx
  rw [hfx, hgx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Inner product of two `toUnitIntervalL2` elements as an interval integral on `0..1`. -/
theorem inner_toUnitIntervalL2_eq_intervalIntegral {f g : ℝ → ℝ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ⟪toUnitIntervalL2 f hf, toUnitIntervalL2 g hg⟫_ℝ = ∫ x in (0 : ℝ)..1, f x * g x := by
  rw [inner_toUnitIntervalL2_eq_setIntegral, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Squared $L^2([0, 1])$ norm of `toUnitIntervalL2 f hf` as an interval integral on `0..1`. -/
theorem norm_sq_toUnitIntervalL2_eq_intervalIntegral {f : ℝ → ℝ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ‖toUnitIntervalL2 f hf‖ ^ 2 = ∫ x in (0 : ℝ)..1, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toUnitIntervalL2_eq_intervalIntegral]; simp_rw [sq]

end Polynomial

/-- Canonical embedding of a function `f : ℝ → ℝ` continuous on `Set.Icc 0 1` into
`PaperLib.Polynomial.UnitIntervalL2`. -/
noncomputable def ContinuousOn.toUnitIntervalL2 {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) : Polynomial.UnitIntervalL2 :=
  Polynomial.toUnitIntervalL2 f (ContinuousOn.memLp_unitInterval hf)

theorem ContinuousOn.toUnitIntervalL2_def {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ContinuousOn.toUnitIntervalL2 hf =
      Polynomial.toUnitIntervalL2 f (ContinuousOn.memLp_unitInterval hf) := by rfl

namespace Polynomial

theorem coeFn_continuousOn_toUnitIntervalL2 {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    (ContinuousOn.toUnitIntervalL2 hf : ℝ →
      ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] f :=
  coeFn_toUnitIntervalL2 f (ContinuousOn.memLp_unitInterval hf)

private lemma continuousOn_toUnitIntervalL2_sub {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1)) :
    ContinuousOn.toUnitIntervalL2 hf - ContinuousOn.toUnitIntervalL2 hg =
      ContinuousOn.toUnitIntervalL2 (hf.sub hg) := by
  apply MeasureTheory.Lp.ext
  filter_upwards [MeasureTheory.Lp.coeFn_sub (ContinuousOn.toUnitIntervalL2 hf)
    (ContinuousOn.toUnitIntervalL2 hg),
    coeFn_continuousOn_toUnitIntervalL2 hf, coeFn_continuousOn_toUnitIntervalL2 hg,
    coeFn_continuousOn_toUnitIntervalL2 (hf.sub hg)] with x hsub hfx hgx hfgx
  rw [hsub, Pi.sub_apply, hfx, hgx, hfgx, Pi.sub_apply]

/-- The `ℝ`-linear evaluation map `ι : ℝ[X] →ₗ[ℝ] UnitIntervalL2` sending each polynomial `p` to
its equivalence class `x ↦ p.eval x` in $L^2([0, 1])$. -/
noncomputable def evalUnitIntervalL2 : ℝ[X] →ₗ[ℝ] UnitIntervalL2 where
  toFun p := ContinuousOn.toUnitIntervalL2 p.continuousOn
  map_add' p q := by
    apply MeasureTheory.Lp.ext
    filter_upwards [coeFn_continuousOn_toUnitIntervalL2 (p + q).continuousOn,
      MeasureTheory.Lp.coeFn_add (ContinuousOn.toUnitIntervalL2 p.continuousOn)
        (ContinuousOn.toUnitIntervalL2 q.continuousOn),
      coeFn_continuousOn_toUnitIntervalL2 p.continuousOn,
      coeFn_continuousOn_toUnitIntervalL2 q.continuousOn] with x hpq hadd hp hq
    rw [hpq, eval_add, hadd, Pi.add_apply, hp, hq]
  map_smul' c p := by
    apply MeasureTheory.Lp.ext
    filter_upwards [coeFn_continuousOn_toUnitIntervalL2 (c • p).continuousOn,
      MeasureTheory.Lp.coeFn_smul c (ContinuousOn.toUnitIntervalL2 p.continuousOn),
      coeFn_continuousOn_toUnitIntervalL2 p.continuousOn] with x hcp hsmul hp
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hsmul ⊢
    rw [hcp, eval_smul, smul_eq_mul, hsmul, hp]

theorem evalUnitIntervalL2_apply (p : ℝ[X]) :
    evalUnitIntervalL2 p = ContinuousOn.toUnitIntervalL2 p.continuousOn := by rfl

theorem coeFn_evalUnitIntervalL2_ae (p : ℝ[X]) :
    (evalUnitIntervalL2 p : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun x ↦ p.eval x := coeFn_continuousOn_toUnitIntervalL2 p.continuousOn

theorem inner_evalUnitIntervalL2 (p q : ℝ[X]) :
    ⟪evalUnitIntervalL2 p, evalUnitIntervalL2 q⟫_ℝ = ∫ x in (0 : ℝ)..1, p.eval x * q.eval x := by
  rw [evalUnitIntervalL2_apply, evalUnitIntervalL2_apply, ContinuousOn.toUnitIntervalL2_def,
    ContinuousOn.toUnitIntervalL2_def, inner_toUnitIntervalL2_eq_intervalIntegral]

/-- Unit-interval polynomial evaluation `evalUnitIntervalL2 : ℝ[X] →ₗ[ℝ] UnitIntervalL2` is
injective. -/
theorem evalUnitIntervalL2_injective : Function.Injective evalUnitIntervalL2 := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro p hp; rw [LinearMap.mem_ker] at hp
  have hnorm : ∫ x in (0 : ℝ)..1, (p.eval x) ^ 2 = 0 := by
    rw [← norm_sq_toUnitIntervalL2_eq_intervalIntegral
        (ContinuousOn.memLp_unitInterval p.continuousOn),
      ← ContinuousOn.toUnitIntervalL2_def p.continuousOn, ← evalUnitIntervalL2_apply, hp,
      norm_zero, sq, mul_zero]
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, p.eval x = 0 := fun x hx ↦ by
    by_contra hx0
    exact (intervalIntegral.integral_pos zero_lt_one (p.continuousOn.pow 2)
      (fun _ _ ↦ sq_nonneg _) ⟨x, hx, sq_pos_of_ne_zero hx0⟩).ne' hnorm
  exact eq_zero_of_infinite_isRoot p ((Set.Icc_infinite zero_lt_one).mono fun x hx ↦ hpt x hx)

/-- The `UnitIntervalL2` Gram matrix of `1, X, …, X ^ (m - 1)` is `Matrix.hilbertMatrix ℝ m`. -/
theorem innerGramMatrix_evalUnitIntervalL2_pow (m : ℕ) :
    InnerProductSpace.innerGramMatrix (fun i : Fin m ↦ evalUnitIntervalL2 (X ^ (i : ℕ))) =
      Matrix.hilbertMatrix ℝ m := by
  ext i j
  rw [InnerProductSpace.innerGramMatrix_apply, inner_evalUnitIntervalL2, Matrix.hilbertMatrix_apply]
  have heq : (fun x : ℝ ↦ ((X : ℝ[X]) ^ (i : ℕ)).eval x * ((X : ℝ[X]) ^ (j : ℕ)).eval x) =
      fun x : ℝ ↦ MeasureTheory.monomialBasis m i x * MeasureTheory.monomialBasis m j x := by
    ext x; simp
  rw [heq, ← MeasureTheory.gramMatrix_apply, MeasureTheory.gramMatrix_monomialBasis, one_div]

theorem hilbertMatrix_real_eq_gramMatrix_monomialBasis (m : ℕ) :
    Matrix.hilbertMatrix ℝ m = MeasureTheory.gramMatrix 0 1 (MeasureTheory.monomialBasis m) := by
  ext i j; rw [Matrix.hilbertMatrix_apply, MeasureTheory.gramMatrix_monomialBasis, one_div]

/-- Over `ℝ`, every classical Hilbert matrix `Matrix.hilbertMatrix ℝ m` is strictly positive
definite. -/
theorem posDef_hilbertMatrix_real (m : ℕ) : (Matrix.hilbertMatrix ℝ m).PosDef := by
  rw [hilbertMatrix_real_eq_gramMatrix_monomialBasis]
  exact MeasureTheory.posDef_gramMatrix_monomialBasis m

/-- Over `ℝ`, every classical Hilbert matrix `Matrix.hilbertMatrix ℝ m` has strictly positive
determinant. -/
theorem det_hilbertMatrix_real_pos (m : ℕ) : 0 < (Matrix.hilbertMatrix ℝ m).det :=
  (posDef_hilbertMatrix_real m).det_pos

/-- The `n`-th Boubaker polynomial embedded as an element of
`PaperLib.Polynomial.UnitIntervalL2`. -/
noncomputable def boubakerLp (n : ℕ) : UnitIntervalL2 :=
  ContinuousOn.toUnitIntervalL2 (boubaker ℝ n).continuousOn

theorem boubakerLp_def (n : ℕ) :
    boubakerLp n = ContinuousOn.toUnitIntervalL2 (boubaker ℝ n).continuousOn := by
  rfl

theorem boubakerLp_eq_evalUnitIntervalL2 (n : ℕ) :
    boubakerLp n = evalUnitIntervalL2 (boubaker ℝ n) := by rfl

theorem coeFn_boubakerLp_ae (n : ℕ) :
    (boubakerLp n : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun x ↦ (boubaker ℝ n).eval x :=
  coeFn_continuousOn_toUnitIntervalL2 (boubaker ℝ n).continuousOn

/-- Inner product of `boubakerLp i` and `boubakerLp j` as an interval integral on `0..1`. -/
theorem inner_boubakerLp_eq_intervalIntegral (i j : ℕ) :
    ⟪boubakerLp i, boubakerLp j⟫_ℝ =
      ∫ x in (0 : ℝ)..1, (boubaker ℝ i).eval x * (boubaker ℝ j).eval x := by
  rw [boubakerLp_def, boubakerLp_def, ContinuousOn.toUnitIntervalL2_def,
    ContinuousOn.toUnitIntervalL2_def, inner_toUnitIntervalL2_eq_intervalIntegral]

/-- Pairing `⟪u, boubakerLp i⟫_ℝ` of an arbitrary `u : UnitIntervalL2` with `boubakerLp i` as a
Lebesgue set integral over `Set.Icc (0 : ℝ) 1`. -/
theorem inner_boubakerLp_right_eq_setIntegral (u : UnitIntervalL2) (i : ℕ) :
    ⟪u, boubakerLp i⟫_ℝ = ∫ x in Set.Icc (0 : ℝ) 1, u x * (boubaker ℝ i).eval x := by
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [coeFn_boubakerLp_ae i] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- The unit-interval Boubaker subspace `S_N = span_ℝ {B_0, …, B_N} ≤ UnitIntervalL2`. -/
noncomputable def boubakerSubspace (N : ℕ) : Submodule ℝ UnitIntervalL2 :=
  Submodule.span ℝ (Set.range fun i : Fin (N + 1) ↦ boubakerLp (i : ℕ))

theorem boubakerSubspace_def (N : ℕ) :
    boubakerSubspace N = Submodule.span ℝ (Set.range fun i : Fin (N + 1) ↦ boubakerLp (i : ℕ)) := by
  rfl

@[simp]
theorem boubakerLp_coe_mem_boubakerSubspace (N : ℕ) (i : Fin (N + 1)) :
    boubakerLp (i : ℕ) ∈ boubakerSubspace N := by
  rw [boubakerSubspace_def]; exact Submodule.subset_span ⟨i, rfl⟩

/-- Every `boubakerLp i` with `i ≤ N` belongs to `boubakerSubspace N`. -/
theorem boubakerLp_mem_boubakerSubspace {N i : ℕ} (hi : i ≤ N) :
    boubakerLp i ∈ boubakerSubspace N :=
  boubakerLp_coe_mem_boubakerSubspace N ⟨i, Nat.lt_succ_of_le hi⟩

/-- Monotonicity of `boubakerSubspace` in the truncation degree: `M ≤ N → S_M ≤ S_N`. -/
theorem boubakerSubspace_mono {M N : ℕ} (h : M ≤ N) :
    boubakerSubspace M ≤ boubakerSubspace N := by
  rw [boubakerSubspace_def]; refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact boubakerLp_mem_boubakerSubspace (Nat.le_of_lt_succ (lt_of_lt_of_le i.isLt (by omega)))

theorem monotone_boubakerSubspace : Monotone boubakerSubspace := fun _ _ h ↦ boubakerSubspace_mono h

/-- `boubakerSubspace N` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalBoubakerSubspace (N : ℕ) :
    FiniteDimensional ℝ (boubakerSubspace N) := by
  rw [boubakerSubspace_def]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- As a finite-dimensional real normed subspace, `boubakerSubspace N` is complete. -/
instance instCompleteSpaceBoubakerSubspace (N : ℕ) : CompleteSpace (boubakerSubspace N) :=
  FiniteDimensional.completeSpace ℝ (boubakerSubspace N)

/-- Every `boubakerSubspace N` admits an orthogonal projection in `UnitIntervalL2`. -/
instance instHasOrthogonalProjectionBoubakerSubspace (N : ℕ) :
    (boubakerSubspace N).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (boubakerSubspace N)

/-- `boubakerSubspace N` coincides with `(Polynomial.degreeLE ℝ N).map evalUnitIntervalL2`. -/
theorem boubakerSubspace_eq_map_degreeLE (N : ℕ) :
    boubakerSubspace N = (Polynomial.degreeLE ℝ N).map evalUnitIntervalL2 := by
  rw [boubakerSubspace_def, ← span_boubaker_eq_degreeLE ℝ N, Submodule.map_span, ← Set.range_comp]
  rfl

/-- For any `p ∈ Polynomial.degreeLE ℝ N`, its $L^2([0, 1])$ class belongs to
`boubakerSubspace N`. -/
theorem polynomial_mem_boubakerSubspace {p : ℝ[X]} {N : ℕ} (hp : p ∈ Polynomial.degreeLE ℝ N) :
    ContinuousOn.toUnitIntervalL2 p.continuousOn ∈ boubakerSubspace N := by
  rw [boubakerSubspace_eq_map_degreeLE]; exact ⟨p, hp, rfl⟩

/-- The `(N + 1) × (N + 1)` unit-interval Boubaker Gram matrix `Q_N`. -/
noncomputable def boubakerGramMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  InnerProductSpace.innerGramMatrix (fun i : Fin (N + 1) ↦ boubakerLp (i : ℕ))

theorem boubakerGramMatrix_def (N : ℕ) :
    boubakerGramMatrix N =
      InnerProductSpace.innerGramMatrix (fun i : Fin (N + 1) ↦ boubakerLp (i : ℕ)) := by rfl

@[simp, grind =]
theorem boubakerGramMatrix_apply (N : ℕ) (i j : Fin (N + 1)) :
    boubakerGramMatrix N i j = ⟪boubakerLp (i : ℕ), boubakerLp (j : ℕ)⟫_ℝ := by rfl

/-- `boubakerGramMatrix N` agrees with `MeasureTheory.gramMatrix 0 1` of the Boubaker polynomial
evaluations on `[0, 1]`. -/
theorem boubakerGramMatrix_eq_leastSquares_gramMatrix (N : ℕ) :
    boubakerGramMatrix N =
      MeasureTheory.gramMatrix 0 1 (fun (i : Fin (N + 1)) x ↦ (boubaker ℝ (i : ℕ)).eval x) := by
  ext i j
  rw [boubakerGramMatrix_apply, MeasureTheory.gramMatrix_apply,
    inner_boubakerLp_eq_intervalIntegral]

/-- **Hilbert-matrix congruence**: `boubakerGramMatrix N = M_N * H_{N + 1} * M_Nᵀ`. -/
theorem boubakerGramMatrix_eq_mul_hilbertMatrix (N : ℕ) :
    boubakerGramMatrix N =
      boubakerMatrix ℝ N * Matrix.hilbertMatrix ℝ (N + 1) * (boubakerMatrix ℝ N)ᵀ := by
  ext i j
  have hexp (r : Fin (N + 1)) : evalUnitIntervalL2 (boubaker ℝ (r : ℕ)) =
      ∑ k : Fin (N + 1), boubakerMatrix ℝ N r k • evalUnitIntervalL2 (X ^ (k : ℕ)) := by
    rw [boubaker_eq_sum_boubakerMatrix ℝ N r, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_eq_C_mul, map_smul]
  rw [boubakerGramMatrix_apply, boubakerLp_eq_evalUnitIntervalL2, boubakerLp_eq_evalUnitIntervalL2,
    hexp i, hexp j, sum_inner, Matrix.mul_apply]
  have hrhs : ∑ l : Fin (N + 1), (boubakerMatrix ℝ N * Matrix.hilbertMatrix ℝ (N + 1)) i l *
        (boubakerMatrix ℝ N)ᵀ l j =
      ∑ k : Fin (N + 1), ∑ l : Fin (N + 1),
        boubakerMatrix ℝ N i k * Matrix.hilbertMatrix ℝ (N + 1) k l *
          boubakerMatrix ℝ N j l := by
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; exact Finset.sum_comm
  rw [hrhs]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hkl : ⟪evalUnitIntervalL2 (X ^ (k : ℕ)), evalUnitIntervalL2 (X ^ (l : ℕ))⟫_ℝ =
      Matrix.hilbertMatrix ℝ (N + 1) k l := by
    rw [← InnerProductSpace.innerGramMatrix_apply (fun m : Fin (N + 1) ↦
      evalUnitIntervalL2 (X ^ (m : ℕ))), innerGramMatrix_evalUnitIntervalL2_pow]
  rw [real_inner_smul_left, real_inner_smul_right, hkl]; ring

@[simp]
theorem boubakerGramMatrix_transpose (N : ℕ) : (boubakerGramMatrix N)ᵀ = boubakerGramMatrix N :=
  InnerProductSpace.innerGramMatrix_transpose _

/-- `boubakerGramMatrix N` is symmetric. -/
theorem isSymm_boubakerGramMatrix (N : ℕ) : (boubakerGramMatrix N).IsSymm :=
  InnerProductSpace.isSymm_innerGramMatrix _

/-- `det (boubakerGramMatrix N) = det (Matrix.hilbertMatrix ℝ (N + 1))`. -/
theorem det_boubakerGramMatrix_eq_det_hilbertMatrix (N : ℕ) :
    (boubakerGramMatrix N).det = (Matrix.hilbertMatrix ℝ (N + 1)).det := by
  rw [boubakerGramMatrix_eq_mul_hilbertMatrix, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, det_boubakerMatrix, one_mul, mul_one]

/-- The determinant of `boubakerGramMatrix N` is strictly positive for all `N : ℕ`. -/
theorem det_boubakerGramMatrix_pos (N : ℕ) : 0 < (boubakerGramMatrix N).det := by
  rw [det_boubakerGramMatrix_eq_det_hilbertMatrix]; exact det_hilbertMatrix_real_pos (N + 1)

/-- The determinant of `boubakerGramMatrix N` is nonzero for all `N : ℕ`. -/
theorem det_boubakerGramMatrix_ne_zero (N : ℕ) : (boubakerGramMatrix N).det ≠ 0 :=
  (det_boubakerGramMatrix_pos N).ne'

/-- `boubakerLp 0, …, boubakerLp N` are linearly independent over `ℝ` in `UnitIntervalL2`. -/
theorem linearIndependent_boubakerLp (N : ℕ) :
    LinearIndependent ℝ (fun i : Fin (N + 1) ↦ boubakerLp (i : ℕ)) :=
  (InnerProductSpace.det_innerGramMatrix_pos_iff_linearIndependent _).mp
    (det_boubakerGramMatrix_pos N)

/-- `boubakerGramMatrix N` is strictly positive definite for all `N : ℕ`. -/
theorem posDef_boubakerGramMatrix (N : ℕ) : (boubakerGramMatrix N).PosDef :=
  (InnerProductSpace.posDef_innerGramMatrix_iff_linearIndependent _).mpr
    (linearIndependent_boubakerLp N)

/-- `boubakerGramMatrix N` is invertible in `Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ`. -/
theorem isUnit_boubakerGramMatrix (N : ℕ) : IsUnit (boubakerGramMatrix N) :=
  (InnerProductSpace.isUnit_innerGramMatrix_iff_linearIndependent _).mpr
    (linearIndependent_boubakerLp N)

/-- Explicit congruence formula for the inverse Boubaker Gram matrix:
`(boubakerGramMatrix N)⁻¹ = ((boubakerMatrix ℝ N)ᵀ)⁻¹ * (Matrix.hilbertMatrix ℝ (N + 1))⁻¹ *`
`(boubakerMatrix ℝ N)⁻¹`. -/
theorem inv_boubakerGramMatrix_eq_mul_inv_hilbertMatrix (N : ℕ) :
    (boubakerGramMatrix N)⁻¹ =
      ((boubakerMatrix ℝ N)ᵀ)⁻¹ * (Matrix.hilbertMatrix ℝ (N + 1))⁻¹ *
        (boubakerMatrix ℝ N)⁻¹ := by
  have hMt : IsUnit (boubakerMatrix ℝ N)ᵀ.det := by
    rw [Matrix.det_transpose, det_boubakerMatrix]
    exact isUnit_one
  have hH : IsUnit (Matrix.hilbertMatrix ℝ (N + 1)).det :=
    isUnit_iff_ne_zero.mpr (det_hilbertMatrix_real_pos (N + 1)).ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [boubakerGramMatrix_eq_mul_hilbertMatrix]
  calc
    boubakerMatrix ℝ N * Matrix.hilbertMatrix ℝ (N + 1) * (boubakerMatrix ℝ N)ᵀ *
        (((boubakerMatrix ℝ N)ᵀ)⁻¹ * (Matrix.hilbertMatrix ℝ (N + 1))⁻¹ *
          (boubakerMatrix ℝ N)⁻¹)
      = boubakerMatrix ℝ N * Matrix.hilbertMatrix ℝ (N + 1) *
          ((boubakerMatrix ℝ N)ᵀ * ((boubakerMatrix ℝ N)ᵀ)⁻¹) *
          (Matrix.hilbertMatrix ℝ (N + 1))⁻¹ * (boubakerMatrix ℝ N)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = boubakerMatrix ℝ N *
          (Matrix.hilbertMatrix ℝ (N + 1) * (Matrix.hilbertMatrix ℝ (N + 1))⁻¹) *
          (boubakerMatrix ℝ N)⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hMt, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.mul_nonsing_inv _ hH, Matrix.mul_one, boubakerMatrix_mul_inv]

/-- The inverse Boubaker Gram matrix `(boubakerGramMatrix N)⁻¹` is symmetric. -/
theorem isSymm_inv_boubakerGramMatrix (N : ℕ) : ((boubakerGramMatrix N)⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, boubakerGramMatrix_transpose]

/-- The inverse Boubaker Gram matrix `(boubakerGramMatrix N)⁻¹` is strictly positive definite. -/
theorem posDef_inv_boubakerGramMatrix (N : ℕ) : ((boubakerGramMatrix N)⁻¹).PosDef :=
  (posDef_boubakerGramMatrix N).inv

/-- The unit-interval Boubaker subspace `boubakerSubspace N` has dimension `N + 1`. -/
@[simp]
theorem finrank_boubakerSubspace (N : ℕ) : Module.finrank ℝ (boubakerSubspace N) = N + 1 := by
  rw [boubakerSubspace_def, finrank_span_eq_card (linearIndependent_boubakerLp N), Fintype.card_fin]

/-- Off-diagonal inner product `⟪boubakerLp 0, boubakerLp 1⟫_ℝ = 1 / 2`, witnessing
non-orthogonality of Boubaker polynomials on `[0, 1]`. -/
theorem inner_boubakerLp_zero_one : ⟪boubakerLp 0, boubakerLp 1⟫_ℝ = 1 / 2 := by
  rw [inner_boubakerLp_eq_intervalIntegral, boubaker_zero, boubaker_one]
  simp only [eval_one, eval_X, one_mul]
  have hx : (fun x : ℝ ↦ x) = fun x : ℝ ↦ x ^ 1 := by ext x; simp
  rw [hx, integral_pow]; norm_num

/-- For `1 ≤ N`, the Boubaker basis on `[0, 1]` is not pairwise $L^2([0, 1])$-orthogonal. -/
theorem not_pairwiseL2OrthogonalOn_boubaker {N : ℕ} (hN : 1 ≤ N) :
    ¬ MeasureTheory.PairwiseL2OrthogonalOn 0 1
      (fun (i : Fin (N + 1)) x ↦ (boubaker ℝ (i : ℕ)).eval x) := by
  intro horth
  have h01 := MeasureTheory.pairwiseL2OrthogonalOn_iff.mp horth ⟨0, by omega⟩ ⟨1, by omega⟩
    (by simp)
  rw [← inner_boubakerLp_eq_intervalIntegral 0 1, inner_boubakerLp_zero_one] at h01; norm_num at h01

/-- Explicit `N = 2` determinant `det (boubakerGramMatrix 2) = 1 / 2160`. -/
theorem det_boubakerGramMatrix_two : (boubakerGramMatrix 2).det = 1 / 2160 := by
  rw [det_boubakerGramMatrix_eq_det_hilbertMatrix, Matrix.det_hilbertMatrix, Fin.prod_univ_three]
  norm_num [Nat.factorial]

/-! ### Part 3: Best $L^2([0, 1])$ Approximation, Normal Equations, Taylor Bound, and Density -/

/-- Best $L^2([0, 1])$ Boubaker approximation `(boubakerSubspace N).starProjection u`. -/
noncomputable def boubakerBestApprox (N : ℕ) (u : UnitIntervalL2) : UnitIntervalL2 :=
  (boubakerSubspace N).starProjection u

theorem boubakerBestApprox_def (N : ℕ) (u : UnitIntervalL2) :
    boubakerBestApprox N u = (boubakerSubspace N).starProjection u := by rfl

@[simp]
theorem boubakerBestApprox_mem (N : ℕ) (u : UnitIntervalL2) :
    boubakerBestApprox N u ∈ boubakerSubspace N := by
  rw [boubakerBestApprox_def]; exact Submodule.starProjection_apply_mem (boubakerSubspace N) u

/-- Orthogonal projection onto `boubakerSubspace N` fixes every element of `boubakerSubspace N`. -/
theorem boubakerBestApprox_eq_self_of_mem {N : ℕ} {u : UnitIntervalL2}
    (hu : u ∈ boubakerSubspace N) : boubakerBestApprox N u = u := by
  rw [boubakerBestApprox_def]; exact Submodule.starProjection_eq_self_iff.mpr hu

theorem inner_sub_boubakerBestApprox_eq_zero (N : ℕ) (u : UnitIntervalL2) {y : UnitIntervalL2}
    (hy : y ∈ boubakerSubspace N) : ⟪u - boubakerBestApprox N u, y⟫_ℝ = 0 := by
  rw [boubakerBestApprox_def]; exact (boubakerSubspace N).starProjection_inner_eq_zero u y hy

/-- **Pythagorean identity** for `boubakerBestApprox N u` and any `y ∈ boubakerSubspace N`. -/
theorem norm_sub_sq_eq_norm_sub_boubakerBestApprox_sq_add (N : ℕ) (u : UnitIntervalL2)
    {y : UnitIntervalL2} (hy : y ∈ boubakerSubspace N) :
    ‖u - y‖ ^ 2 = ‖u - boubakerBestApprox N u‖ ^ 2 + ‖boubakerBestApprox N u - y‖ ^ 2 := by
  have horth := inner_sub_boubakerBestApprox_eq_zero N u
    (Submodule.sub_mem _ (boubakerBestApprox_mem N u) hy)
  have hsplit : u - y = (u - boubakerBestApprox N u) + (boubakerBestApprox N u - y) := by abel
  rw [hsplit, norm_add_sq_real, horth]; ring

/-- **Best-approximation optimality**: `boubakerBestApprox N u` minimizes `‖u - y‖` over
`y ∈ boubakerSubspace N`. -/
theorem norm_sub_boubakerBestApprox_le (N : ℕ) (u : UnitIntervalL2) {y : UnitIntervalL2}
    (hy : y ∈ boubakerSubspace N) : ‖u - boubakerBestApprox N u‖ ≤ ‖u - y‖ := by
  have hpyth := norm_sub_sq_eq_norm_sub_boubakerBestApprox_sq_add N u hy
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by nlinarith [sq_nonneg ‖boubakerBestApprox N u - y‖])

/-- For `y ∈ boubakerSubspace N`, `‖u - boubakerBestApprox N u‖ = ‖u - y‖` iff
`y = boubakerBestApprox N u`. -/
theorem norm_sub_boubakerBestApprox_eq_iff (N : ℕ) (u : UnitIntervalL2) {y : UnitIntervalL2}
    (hy : y ∈ boubakerSubspace N) :
    ‖u - boubakerBestApprox N u‖ = ‖u - y‖ ↔ y = boubakerBestApprox N u := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hpyth := norm_sub_sq_eq_norm_sub_boubakerBestApprox_sq_add N u hy; rw [heq] at hpyth
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))).symm

/-- Variational characterization of `boubakerBestApprox N u` as the unique best $L^2([0, 1])$
approximant in `boubakerSubspace N`. -/
theorem eq_boubakerBestApprox_iff (N : ℕ) (u y : UnitIntervalL2) :
    y = boubakerBestApprox N u ↔
      y ∈ boubakerSubspace N ∧ ∀ z ∈ boubakerSubspace N, ‖u - y‖ ≤ ‖u - z‖ := by
  refine ⟨?_, fun ⟨hy, hmin⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨boubakerBestApprox_mem N u, fun _ hz ↦ norm_sub_boubakerBestApprox_le N u hz⟩
  · exact (norm_sub_boubakerBestApprox_eq_iff N u hy).mp
      (le_antisymm (norm_sub_boubakerBestApprox_le N u hy)
        (hmin (boubakerBestApprox N u) (boubakerBestApprox_mem N u)))

/-- Orthogonal projection onto `boubakerSubspace N` is norm-nonexpansive. -/
theorem norm_boubakerBestApprox_le (N : ℕ) (u : UnitIntervalL2) :
    ‖boubakerBestApprox N u‖ ≤ ‖u‖ := by
  rw [boubakerBestApprox_def]; exact (boubakerSubspace N).norm_starProjection_apply_le u

/-- Squared residual energy identity
`‖u - boubakerBestApprox N u‖ ^ 2 = ‖u‖ ^ 2 - ‖boubakerBestApprox N u‖ ^ 2`. -/
theorem norm_sub_boubakerBestApprox_sq (N : ℕ) (u : UnitIntervalL2) :
    ‖u - boubakerBestApprox N u‖ ^ 2 = ‖u‖ ^ 2 - ‖boubakerBestApprox N u‖ ^ 2 := by
  have h0 := norm_sub_sq_eq_norm_sub_boubakerBestApprox_sq_add N u (Submodule.zero_mem _)
  simp only [sub_zero] at h0; linarith

/-- Unique normal-equation coefficient vector
`c^{(N)}(u) = (boubakerGramMatrix N)⁻¹ *ᵥ (i ↦ ⟪u, boubakerLp i⟫_ℝ)`. -/
noncomputable def boubakerApproxCoeff (N : ℕ) (u : UnitIntervalL2) : Fin (N + 1) → ℝ :=
  (boubakerGramMatrix N)⁻¹ *ᵥ fun i : Fin (N + 1) ↦ ⟪u, boubakerLp (i : ℕ)⟫_ℝ

theorem boubakerApproxCoeff_def (N : ℕ) (u : UnitIntervalL2) :
    boubakerApproxCoeff N u =
      (boubakerGramMatrix N)⁻¹ *ᵥ fun i : Fin (N + 1) ↦ ⟪u, boubakerLp (i : ℕ)⟫_ℝ := by rfl

/-- Transpose row-vector form
`boubakerApproxCoeff N u = Matrix.vecMul (i ↦ ⟪u, boubakerLp i⟫_ℝ) (boubakerGramMatrix N)⁻¹`. -/
theorem boubakerApproxCoeff_eq_vecMul (N : ℕ) (u : UnitIntervalL2) :
    boubakerApproxCoeff N u =
      Matrix.vecMul (fun i : Fin (N + 1) ↦ ⟪u, boubakerLp (i : ℕ)⟫_ℝ) (boubakerGramMatrix N)⁻¹ := by
  have hinv_symm : ((boubakerGramMatrix N)⁻¹)ᵀ = (boubakerGramMatrix N)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, boubakerGramMatrix_transpose]
  rw [boubakerApproxCoeff_def, ← hinv_symm, Matrix.mulVec_transpose, hinv_symm]

/-- `boubakerApproxCoeff N u` solves `boubakerGramMatrix N *ᵥ c = (i ↦ ⟪u, boubakerLp i⟫_ℝ)`. -/
theorem boubakerGramMatrix_mulVec_boubakerApproxCoeff (N : ℕ) (u : UnitIntervalL2) :
    boubakerGramMatrix N *ᵥ boubakerApproxCoeff N u =
      fun i : Fin (N + 1) ↦ ⟪u, boubakerLp (i : ℕ)⟫_ℝ := by
  rw [boubakerApproxCoeff_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_boubakerGramMatrix_ne_zero N)),
    Matrix.one_mulVec]

/-- Expansion of `boubakerBestApprox N u` in `boubakerLp 0, …, boubakerLp N` with coefficients
`boubakerApproxCoeff N u`. -/
theorem boubakerBestApprox_eq_sum (N : ℕ) (u : UnitIntervalL2) :
    boubakerBestApprox N u =
      ∑ i : Fin (N + 1), boubakerApproxCoeff N u i • boubakerLp (i : ℕ) := by
  let y : UnitIntervalL2 := ∑ j : Fin (N + 1), boubakerApproxCoeff N u j • boubakerLp (j : ℕ)
  have hy : y ∈ boubakerSubspace N :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (boubakerLp_coe_mem_boubakerSubspace N j)
  rw [boubakerBestApprox_def]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hy fun w hw ↦ ?_
  rw [boubakerSubspace_def] at hw
  refine Submodule.span_induction ?_ (inner_zero_right _) ?_ ?_ hw
  · rintro _ ⟨i, rfl⟩
    have hyi : ⟪y, boubakerLp (i : ℕ)⟫_ℝ = ⟪u, boubakerLp (i : ℕ)⟫_ℝ := by
      rw [← congr_fun (boubakerGramMatrix_mulVec_boubakerApproxCoeff N u) i, Matrix.mulVec,
        dotProduct]
      dsimp only [y]; rw [sum_inner]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, boubakerGramMatrix_apply, real_inner_comm (boubakerLp (i : ℕ)),
        mul_comm]
    rw [inner_sub_left, hyi, sub_self]
  · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
  · intro r a _ ha; rw [real_inner_smul_right, ha, mul_zero]

/-- `boubakerApproxCoeff N u` is the unique solution of the Gram normal equations. -/
theorem eq_boubakerApproxCoeff_iff_mulVec (N : ℕ) (u : UnitIntervalL2) (c : Fin (N + 1) → ℝ) :
    c = boubakerApproxCoeff N u ↔
      boubakerGramMatrix N *ᵥ c = fun i : Fin (N + 1) ↦ ⟪u, boubakerLp (i : ℕ)⟫_ℝ := by
  refine ⟨?_, fun hc ↦ ?_⟩
  · rintro rfl; exact boubakerGramMatrix_mulVec_boubakerApproxCoeff N u
  · rw [boubakerApproxCoeff_def, ← hc, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_boubakerGramMatrix_ne_zero N)),
      Matrix.one_mulVec]

/-- `boubakerApproxCoeff N u` is the unique coordinate vector expanding `boubakerBestApprox N u` in
`boubakerLp 0, …, boubakerLp N`. -/
theorem eq_boubakerApproxCoeff_iff (N : ℕ) (u : UnitIntervalL2) (c : Fin (N + 1) → ℝ) :
    c = boubakerApproxCoeff N u ↔
      ∑ i : Fin (N + 1), c i • boubakerLp (i : ℕ) = boubakerBestApprox N u := by
  refine ⟨fun hc ↦ by rw [hc, boubakerBestApprox_eq_sum], fun hsum ↦ ?_⟩
  rw [boubakerBestApprox_eq_sum] at hsum
  have hdiff : ∑ i : Fin (N + 1), (c i - boubakerApproxCoeff N u i) • boubakerLp (i : ℕ) = 0 := by
    simp_rw [sub_smul]; rw [Finset.sum_sub_distrib, hsum, sub_self]
  ext i
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (linearIndependent_boubakerLp N)
    (fun j ↦ c j - boubakerApproxCoeff N u j) hdiff i)

theorem boubakerBestApprox_eq_sum_iff_mulVec (N : ℕ) (u : UnitIntervalL2) (c : Fin (N + 1) → ℝ) :
    ∑ i : Fin (N + 1), c i • boubakerLp (i : ℕ) = boubakerBestApprox N u ↔
      boubakerGramMatrix N *ᵥ c = fun i : Fin (N + 1) ↦ ⟪u, boubakerLp (i : ℕ)⟫_ℝ := by
  rw [← eq_boubakerApproxCoeff_iff, eq_boubakerApproxCoeff_iff_mulVec]

/-- Quadratic form formula `‖boubakerBestApprox N u‖ ^ 2 = bᵀ Q_N⁻¹ b` for
`b i = ⟪u, boubakerLp i⟫_ℝ`. -/
theorem norm_boubakerBestApprox_sq_eq_dotProduct (N : ℕ) (u : UnitIntervalL2) :
    ‖boubakerBestApprox N u‖ ^ 2 =
      dotProduct (fun i : Fin (N + 1) ↦ ⟪u, boubakerLp (i : ℕ)⟫_ℝ)
        ((boubakerGramMatrix N)⁻¹ *ᵥ fun i : Fin (N + 1) ↦ ⟪u, boubakerLp (i : ℕ)⟫_ℝ) := by
  rw [boubakerBestApprox_eq_sum, ← InnerProductSpace.dotProduct_innerGramMatrix_mulVec_self,
    ← boubakerGramMatrix_def, boubakerGramMatrix_mulVec_boubakerApproxCoeff, dotProduct_comm,
    ← boubakerApproxCoeff_def]

/-! #### Quantitative $C^{N + 1}([0, 1])$ Taylor Error Bounds -/

/-- Extreme-value attainment for `|iteratedDerivWithin (N + 1) u (Set.Icc 0 1) x|` on the compact
interval `Set.Icc 0 1` when `ContDiffOn ℝ (N + 1) u (Set.Icc 0 1)`. -/
theorem exists_mem_Icc_isGreatest_abs_iteratedDerivWithin {u : ℝ → ℝ} {N : ℕ}
    (hu : ContDiffOn ℝ (N + 1) u (Set.Icc 0 1)) :
    ∃ x₀ ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin (N + 1) u (Set.Icc 0 1) x₀| =
        sSup ((fun x ↦ |iteratedDerivWithin (N + 1) u (Set.Icc 0 1) x|) '' Set.Icc 0 1) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin (N + 1) u (Set.Icc 0 1) x| ≤
          |iteratedDerivWithin (N + 1) u (Set.Icc 0 1) x₀| := by
  have hcont : ContinuousOn
      (fun x ↦ |iteratedDerivWithin (N + 1) u (Set.Icc 0 1) x|) (Set.Icc 0 1) :=
    (hu.continuousOn_iteratedDerivWithin (by norm_cast) (uniqueDiffOn_Icc zero_lt_one)).abs
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hcont
  have hbdd := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hsup_le : sSup ((fun x ↦ |iteratedDerivWithin (N + 1) u (Set.Icc 0 1) x|) '' Set.Icc 0 1) ≤
      |iteratedDerivWithin (N + 1) u (Set.Icc 0 1) x₀| := by
    refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_; rintro _ ⟨x, hx, rfl⟩; exact hmax hx
  exact ⟨x₀, hx₀, le_antisymm (le_csSup hbdd ⟨x₀, hx₀, rfl⟩) hsup_le, fun x hx ↦ hmax hx⟩

private lemma integral_sub_pow_eq (x : ℝ) (N : ℕ) :
    ∫ t in (0 : ℝ)..x, (x - t) ^ N = x ^ (N + 1) / ((N : ℝ) + 1) := by
  let ψ : ℝ → ℝ := fun t ↦ -(x - t) ^ (N + 1) / ((N : ℝ) + 1)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt ψ ((x - t) ^ N) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub x
    have h2 : HasDerivAt (fun s : ℝ ↦ -(x - s) ^ (N + 1)) (((N : ℝ) + 1) * (x - t) ^ N) t := by
      convert (h1.pow (N + 1)).neg using 1; push_cast; ring
    have hpos : ((N : ℝ) + 1) ≠ 0 := by positivity
    convert h2.div_const ((N : ℝ) + 1) using 1; field_simp [hpos]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.sub continuous_id).pow N).intervalIntegrable 0 x)]
  simp only [ψ, sub_self, zero_pow (Nat.succ_ne_zero N), neg_zero, zero_div, sub_zero, neg_div]
  ring

private lemma maclaurin_remainder_bound {u : ℝ → ℝ} {N : ℕ}
    (hu : ContDiffOn ℝ (N + 1) u (Set.Icc 0 1)) :
    ∃ P : ℝ[X], P ∈ Polynomial.degreeLE ℝ N ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |u x - P.eval x| ≤
        sSup ((fun y ↦ |iteratedDerivWithin (N + 1) u (Set.Icc 0 1) y|) '' Set.Icc 0 1) *
          x ^ (N + 1) / ((N + 1).factorial : ℝ) := by
  let M : ℝ := sSup ((fun x ↦ |iteratedDerivWithin (N + 1) u (Set.Icc 0 1) x|) '' Set.Icc 0 1)
  obtain ⟨x₀, _, hx₀_eq, hx₀_max⟩ := exists_mem_Icc_isGreatest_abs_iteratedDerivWithin hu
  have hM_bound (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      |iteratedDerivWithin (N + 1) u (Set.Icc 0 1) y| ≤ M := by
    dsimp only [M]; rw [← hx₀_eq]; exact hx₀_max y hy
  let P : ℝ[X] := ∑ k ∈ Finset.range (N + 1),
    C ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k u (Set.Icc 0 1) 0) * X ^ k
  have hP_deg : P ∈ Polynomial.degreeLE ℝ N := Submodule.sum_mem _ fun k hk ↦
    mem_degreeLE.mpr ((degree_C_mul_X_pow_le k _).trans
      (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
  have hP_eval (x : ℝ) : P.eval x = taylorWithinEval u N (Set.Icc 0 1) 0 x := by
    rw [taylor_within_apply, eval_finsetSum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X, sub_zero, smul_eq_mul]; ring
  refine ⟨P, hP_deg, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [hP_eval 0, taylorWithinEval_self, sub_self, abs_zero, zero_pow (Nat.succ_ne_zero N),
      mul_zero, zero_div]
  · let φ : ℝ → ℝ := fun y ↦ taylorWithinEval u N (Set.Icc 0 1) y x
    let φ' : ℝ → ℝ := fun t ↦
      ((N.factorial : ℝ)⁻¹ * (x - t) ^ N) * iteratedDerivWithin (N + 1) u (Set.Icc 0 1) t
    have hcont_φ : ContinuousOn φ (Set.Icc 0 x) :=
      (continuousOn_taylorWithinEval (uniqueDiffOn_Icc zero_lt_one) hu.of_succ).mono
        (Set.Icc_subset_Icc_right hx.2)
    have hdiff_uN : DifferentiableOn ℝ (iteratedDerivWithin N u (Set.Icc 0 1)) (Set.Ioo 0 1) :=
      (hu.differentiableOn_iteratedDerivWithin (mod_cast N.lt_succ_self)
        (uniqueDiffOn_Icc zero_lt_one)).mono Set.Ioo_subset_Icc_self
    have hderiv_φ (t : ℝ) (ht : t ∈ Set.Ioo 0 x) : HasDerivAt φ (φ' t) t := by
      simpa [φ, φ', smul_eq_mul] using
        taylorWithinEval_hasDerivAt_Ioo x ⟨ht.1, ht.2.trans_le hx.2⟩ hu.of_succ hdiff_uN
    have hcont_deriv : ContinuousOn (iteratedDerivWithin (N + 1) u (Set.Icc 0 1)) (Set.Icc 0 1) :=
      hu.continuousOn_iteratedDerivWithin (by norm_cast) (uniqueDiffOn_Icc zero_lt_one)
    have hint_φ' : IntervalIntegrable φ' MeasureTheory.volume 0 x :=
      ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow N)).mul
        (hcont_deriv.mono (Set.Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx_pos.le
    have hftc : ∫ t in (0 : ℝ)..x, φ' t = u x - P.eval x := by
      simpa [φ, taylorWithinEval_self, hP_eval x] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx_pos.le hcont_φ hderiv_φ hint_φ'
    have hint_maj : IntervalIntegrable (fun t : ℝ ↦ (N.factorial : ℝ)⁻¹ * M * (x - t) ^ N)
        MeasureTheory.volume 0 x :=
      (continuous_const.mul ((continuous_const.sub continuous_id).pow N)).intervalIntegrable 0 x
    have hpt_maj (t : ℝ) (ht : t ∈ Set.Ioc 0 x) :
        ‖φ' t‖ ≤ (N.factorial : ℝ)⁻¹ * M * (x - t) ^ N := by
      have hMt := hM_bound t ⟨ht.1.le, ht.2.trans hx.2⟩
      have hsub_nn : 0 ≤ x - t := sub_nonneg.mpr ht.2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
        abs_of_nonneg (pow_nonneg hsub_nn N)]
      calc
        (N.factorial : ℝ)⁻¹ * (x - t) ^ N * |iteratedDerivWithin (N + 1) u (Set.Icc 0 1) t|
          ≤ (N.factorial : ℝ)⁻¹ * (x - t) ^ N * M := by gcongr
        _ = (N.factorial : ℝ)⁻¹ * M * (x - t) ^ N := by ring
    calc
      |u x - P.eval x| = ‖∫ t in (0 : ℝ)..x, φ' t‖ := by rw [hftc, Real.norm_eq_abs]
      _ ≤ ∫ t in (0 : ℝ)..x, ‖φ' t‖ := intervalIntegral.norm_integral_le_integral_norm hx_pos.le
      _ ≤ ∫ t in (0 : ℝ)..x, (N.factorial : ℝ)⁻¹ * M * (x - t) ^ N :=
        intervalIntegral.integral_mono_on_of_le_Ioo hx_pos.le hint_φ'.norm hint_maj
          fun t ht ↦ hpt_maj t ⟨ht.1, ht.2.le⟩
      _ = (N.factorial : ℝ)⁻¹ * M * ∫ t in (0 : ℝ)..x, (x - t) ^ N :=
        intervalIntegral.integral_const_mul _ _
      _ = M * x ^ (N + 1) / ((N + 1).factorial : ℝ) := by
        rw [integral_sub_pow_eq, Nat.factorial_succ]; push_cast
        have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
        have hNf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
        field_simp [hN1, hNf]

/-- **Quantitative $C^{N + 1}([0, 1])$ Taylor error bound (factorial form)**:
`‖u - Π_N u‖ ≤ (sup_{x ∈ [0, 1]} |u^{(N + 1)}(x)|) / ((N + 1)! * √(2N + 3))`. -/
theorem norm_sub_boubakerBestApprox_le_div_factorial_mul_sqrt {u : ℝ → ℝ} {N : ℕ}
    (hu : ContDiffOn ℝ (N + 1) u (Set.Icc 0 1)) :
    ‖ContinuousOn.toUnitIntervalL2 hu.continuousOn -
        boubakerBestApprox N (ContinuousOn.toUnitIntervalL2 hu.continuousOn)‖ ≤
      sSup ((fun x ↦ |iteratedDerivWithin (N + 1) u (Set.Icc 0 1) x|) '' Set.Icc 0 1) /
        (((N + 1).factorial : ℝ) * Real.sqrt (2 * (N : ℝ) + 3)) := by
  let M : ℝ := sSup ((fun x ↦ |iteratedDerivWithin (N + 1) u (Set.Icc 0 1) x|) '' Set.Icc 0 1)
  obtain ⟨x₀, _, hx₀_eq, _⟩ := exists_mem_Icc_isGreatest_abs_iteratedDerivWithin hu
  have hM_nonneg : 0 ≤ M := by change 0 ≤ sSup _; rw [← hx₀_eq]; exact abs_nonneg _
  obtain ⟨P, hP_deg, hP_rem⟩ := maclaurin_remainder_bound hu
  have hopt := norm_sub_boubakerBestApprox_le N (ContinuousOn.toUnitIntervalL2 hu.continuousOn)
    (polynomial_mem_boubakerSubspace hP_deg)
  have hnorm_P_sq :
      ‖ContinuousOn.toUnitIntervalL2 hu.continuousOn -
        ContinuousOn.toUnitIntervalL2 P.continuousOn‖ ^ 2 ≤
      (M / (((N + 1).factorial : ℝ) * Real.sqrt (2 * (N : ℝ) + 3))) ^ 2 := by
    rw [continuousOn_toUnitIntervalL2_sub, ContinuousOn.toUnitIntervalL2_def,
      norm_sq_toUnitIntervalL2_eq_intervalIntegral]
    have hint_lhs : IntervalIntegrable (fun x : ℝ ↦ (u x - P.eval x) ^ 2)
        MeasureTheory.volume 0 1 :=
      ((hu.continuousOn.sub P.continuousOn).pow 2).intervalIntegrable_of_Icc zero_le_one
    let C : ℝ := (M / ((N + 1).factorial : ℝ)) ^ 2
    have hint_rhs : IntervalIntegrable (fun x : ℝ ↦ C * x ^ (2 * N + 2))
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul (continuous_pow (2 * N + 2))).intervalIntegrable 0 1
    have hle_int : ∫ x in (0 : ℝ)..1, (u x - P.eval x) ^ 2 ≤
        ∫ x in (0 : ℝ)..1, C * x ^ (2 * N + 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun x hx ↦ ?_
      have hsq_pt := pow_le_pow_left₀ (abs_nonneg _) (hP_rem x hx) 2; rw [sq_abs] at hsq_pt
      refine hsq_pt.trans_eq ?_
      change (M * x ^ (N + 1) / ((N + 1).factorial : ℝ)) ^ 2 = C * x ^ (2 * N + 2)
      dsimp only [C]; rw [div_pow, mul_pow, ← pow_mul]; ring_nf
    have hrhs_val : ∫ x in (0 : ℝ)..1, C * x ^ (2 * N + 2) =
        (M / (((N + 1).factorial : ℝ) * Real.sqrt (2 * (N : ℝ) + 3))) ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
        zero_pow (Nat.succ_ne_zero _), sub_zero]
      have hsqrt_sq : Real.sqrt (2 * (N : ℝ) + 3) ^ 2 = 2 * (N : ℝ) + 3 :=
        Real.sq_sqrt (by positivity)
      have hcast : ((2 * N + 2 : ℕ) : ℝ) + 1 = 2 * (N : ℝ) + 3 := by push_cast; ring
      rw [hcast]; dsimp only [C]; rw [div_pow, div_pow, mul_pow, hsqrt_sq, ← div_div]; ring
    exact hle_int.trans_eq hrhs_val
  exact hopt.trans ((sq_le_sq₀ (norm_nonneg _) (div_nonneg hM_nonneg (by positivity))).mp
    hnorm_P_sq)

/-- **Quantitative $C^{N + 1}([0, 1])$ Taylor error bound (factorial form, a.e. representative)**:
valid for any `uLp : UnitIntervalL2` agreeing almost everywhere on `Set.Icc 0 1` with `u`. -/
theorem norm_sub_boubakerBestApprox_le_div_factorial_mul_sqrt_of_ae {u : ℝ → ℝ}
    {uLp : UnitIntervalL2} {N : ℕ} (hu : ContDiffOn ℝ (N + 1) u (Set.Icc 0 1))
    (huLp : (uLp : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] u) :
    ‖uLp - boubakerBestApprox N uLp‖ ≤
      sSup ((fun x ↦ |iteratedDerivWithin (N + 1) u (Set.Icc 0 1) x|) '' Set.Icc 0 1) /
        (((N + 1).factorial : ℝ) * Real.sqrt (2 * (N : ℝ) + 3)) := by
  have heq : uLp = ContinuousOn.toUnitIntervalL2 hu.continuousOn :=
    MeasureTheory.Lp.ext (huLp.trans (coeFn_continuousOn_toUnitIntervalL2 hu.continuousOn).symm)
  rw [heq]; exact norm_sub_boubakerBestApprox_le_div_factorial_mul_sqrt hu

/-- **Quantitative $C^{N + 1}([0, 1])$ Taylor error bound (`(N + 1) * √(2N + 3)` form)**:
`‖u - Π_N u‖ ≤ (sup_{x ∈ [0, 1]} |u^{(N + 1)}(x)|) / ((N + 1) * √(2N + 3))`. -/
theorem norm_sub_boubakerBestApprox_le_div_succ_mul_sqrt {u : ℝ → ℝ} {N : ℕ}
    (hu : ContDiffOn ℝ (N + 1) u (Set.Icc 0 1)) :
    ‖ContinuousOn.toUnitIntervalL2 hu.continuousOn -
        boubakerBestApprox N (ContinuousOn.toUnitIntervalL2 hu.continuousOn)‖ ≤
      sSup ((fun x ↦ |iteratedDerivWithin (N + 1) u (Set.Icc 0 1) x|) '' Set.Icc 0 1) /
        (((N : ℝ) + 1) * Real.sqrt (2 * (N : ℝ) + 3)) := by
  refine (norm_sub_boubakerBestApprox_le_div_factorial_mul_sqrt hu).trans ?_
  obtain ⟨x₀, _, hx₀_eq, _⟩ := exists_mem_Icc_isGreatest_abs_iteratedDerivWithin hu
  have hM_nn : 0 ≤ sSup ((fun x ↦ |iteratedDerivWithin (N + 1) u (Set.Icc 0 1) x|) ''
      Set.Icc 0 1) := by rw [← hx₀_eq]; exact abs_nonneg _
  have hfac_ge : (N : ℝ) + 1 ≤ ((N + 1).factorial : ℝ) := by
    exact_mod_cast (Nat.factorial_succ N ▸ Nat.le_mul_of_pos_right (N + 1) (Nat.factorial_pos N))
  exact div_le_div_of_nonneg_left hM_nn (by positivity)
    (mul_le_mul_of_nonneg_right hfac_ge (Real.sqrt_nonneg _))

/-- **Quantitative $C^{N + 1}([0, 1])$ Taylor error bound (`(N + 1) * √(2N + 3)` form, a.e.
representative)**: valid for any `uLp : UnitIntervalL2` agreeing a.e. on `Set.Icc 0 1` with `u`. -/
theorem norm_sub_boubakerBestApprox_le_div_succ_mul_sqrt_of_ae {u : ℝ → ℝ}
    {uLp : UnitIntervalL2} {N : ℕ} (hu : ContDiffOn ℝ (N + 1) u (Set.Icc 0 1))
    (huLp : (uLp : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] u) :
    ‖uLp - boubakerBestApprox N uLp‖ ≤
      sSup ((fun x ↦ |iteratedDerivWithin (N + 1) u (Set.Icc 0 1) x|) '' Set.Icc 0 1) /
        (((N : ℝ) + 1) * Real.sqrt (2 * (N : ℝ) + 3)) := by
  have heq : uLp = ContinuousOn.toUnitIntervalL2 hu.continuousOn :=
    MeasureTheory.Lp.ext (huLp.trans (coeFn_continuousOn_toUnitIntervalL2 hu.continuousOn).symm)
  rw [heq]; exact norm_sub_boubakerBestApprox_le_div_succ_mul_sqrt hu

private lemma sSup_abs_iteratedDerivWithin_eq_iteratedDeriv {u : ℝ → ℝ} {N : ℕ}
    (hu : ContDiff ℝ (N + 1) u) :
    sSup ((fun x ↦ |iteratedDerivWithin (N + 1) u (Set.Icc 0 1) x|) '' Set.Icc 0 1) =
      sSup ((fun x ↦ |iteratedDeriv (N + 1) u x|) '' Set.Icc 0 1) := by
  congr 1; refine Set.image_congr fun x hx ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hu.contDiffAt hx]

/-- Global `ContDiff ℝ (N + 1) u` factorial Taylor error bound in terms of `iteratedDeriv`. -/
theorem norm_sub_boubakerBestApprox_le_div_factorial_mul_sqrt_of_contDiff {u : ℝ → ℝ} {N : ℕ}
    (hu : ContDiff ℝ (N + 1) u) :
    ‖ContinuousOn.toUnitIntervalL2 hu.continuous.continuousOn -
        boubakerBestApprox N (ContinuousOn.toUnitIntervalL2 hu.continuous.continuousOn)‖ ≤
      sSup ((fun x ↦ |iteratedDeriv (N + 1) u x|) '' Set.Icc 0 1) /
        (((N + 1).factorial : ℝ) * Real.sqrt (2 * (N : ℝ) + 3)) := by
  rw [← sSup_abs_iteratedDerivWithin_eq_iteratedDeriv hu]
  exact norm_sub_boubakerBestApprox_le_div_factorial_mul_sqrt hu.contDiffOn

/-- Global `ContDiff ℝ (N + 1) u` `(N + 1) * √(2N + 3)` Taylor error bound in terms of
`iteratedDeriv`. -/
theorem norm_sub_boubakerBestApprox_le_div_succ_mul_sqrt_of_contDiff {u : ℝ → ℝ} {N : ℕ}
    (hu : ContDiff ℝ (N + 1) u) :
    ‖ContinuousOn.toUnitIntervalL2 hu.continuous.continuousOn -
        boubakerBestApprox N (ContinuousOn.toUnitIntervalL2 hu.continuous.continuousOn)‖ ≤
      sSup ((fun x ↦ |iteratedDeriv (N + 1) u x|) '' Set.Icc 0 1) /
        (((N : ℝ) + 1) * Real.sqrt (2 * (N : ℝ) + 3)) := by
  rw [← sSup_abs_iteratedDerivWithin_eq_iteratedDeriv hu]
  exact norm_sub_boubakerBestApprox_le_div_succ_mul_sqrt hu.contDiffOn

/-- For globally smooth `u : ℝ → ℝ` (`ContDiff ℝ (N + 1) u`), there exists a maximum point
`x₀ ∈ Set.Icc 0 1` attaining `sSup ((x ↦ |iteratedDeriv (N + 1) u x|) '' Set.Icc 0 1)` such that
both Boubaker $L^2([0, 1])$ error bounds hold at `|iteratedDeriv (N + 1) u x₀|`. -/
theorem exists_mem_Icc_max_iteratedDeriv_boubakerBestApprox_le {u : ℝ → ℝ} {N : ℕ}
    (hu : ContDiff ℝ (N + 1) u) :
    ∃ x₀ ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv (N + 1) u x₀| =
        sSup ((fun x ↦ |iteratedDeriv (N + 1) u x|) '' Set.Icc 0 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv (N + 1) u x| ≤ |iteratedDeriv (N + 1) u x₀|) ∧
      ‖ContinuousOn.toUnitIntervalL2 hu.continuous.continuousOn -
          boubakerBestApprox N (ContinuousOn.toUnitIntervalL2 hu.continuous.continuousOn)‖ ≤
        |iteratedDeriv (N + 1) u x₀| /
          (((N + 1).factorial : ℝ) * Real.sqrt (2 * (N : ℝ) + 3)) ∧
      ‖ContinuousOn.toUnitIntervalL2 hu.continuous.continuousOn -
          boubakerBestApprox N (ContinuousOn.toUnitIntervalL2 hu.continuous.continuousOn)‖ ≤
        |iteratedDeriv (N + 1) u x₀| / (((N : ℝ) + 1) * Real.sqrt (2 * (N : ℝ) + 3)) := by
  obtain ⟨x₀, hx₀, hx₀_eq, hx₀_max⟩ :=
    exists_mem_Icc_isGreatest_abs_iteratedDerivWithin hu.contDiffOn
  have heq_pt (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      iteratedDerivWithin (N + 1) u (Set.Icc 0 1) x = iteratedDeriv (N + 1) u x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hu.contDiffAt hx
  rw [heq_pt x₀ hx₀, sSup_abs_iteratedDerivWithin_eq_iteratedDeriv hu] at hx₀_eq
  refine ⟨x₀, hx₀, hx₀_eq, fun x hx ↦ by simpa only [heq_pt x hx, heq_pt x₀ hx₀] using hx₀_max x hx,
    hx₀_eq ▸ norm_sub_boubakerBestApprox_le_div_factorial_mul_sqrt_of_contDiff hu,
    hx₀_eq ▸ norm_sub_boubakerBestApprox_le_div_succ_mul_sqrt_of_contDiff hu⟩

/-- At `N = 0` for `u(x) = x`, the best $L^2([0, 1])$ Boubaker approximation is `(1 / 2) • B_0`. -/
theorem boubakerBestApprox_zero_id :
    boubakerBestApprox 0 (ContinuousOn.toUnitIntervalL2 continuousOn_id) =
      (1 / 2 : ℝ) • boubakerLp 0 := by
  have h00 : ⟪boubakerLp 0, boubakerLp 0⟫_ℝ = 1 := by
    rw [inner_boubakerLp_eq_intervalIntegral, boubaker_zero]; simp
  have hb0 : ⟪ContinuousOn.toUnitIntervalL2 continuousOn_id, boubakerLp 0⟫_ℝ = 1 / 2 := by
    rw [boubakerLp_def, ContinuousOn.toUnitIntervalL2_def, ContinuousOn.toUnitIntervalL2_def,
      inner_toUnitIntervalL2_eq_intervalIntegral, boubaker_zero]
    simp only [id_eq, eval_one, mul_one]
    have hx : (fun x : ℝ ↦ x) = fun x : ℝ ↦ x ^ 1 := by ext x; simp
    rw [hx, integral_pow]; norm_num
  have hc : boubakerApproxCoeff 0 (ContinuousOn.toUnitIntervalL2 continuousOn_id) =
      fun _ ↦ (1 / 2 : ℝ) := by
    symm; rw [eq_boubakerApproxCoeff_iff_mulVec 0 _ (fun _ ↦ (1 / 2 : ℝ))]
    ext i; fin_cases i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, boubakerGramMatrix_apply, Fin.val_zero, h00,
      one_mul, hb0]
  rw [boubakerBestApprox_eq_sum, Fin.sum_univ_one, hc]; simp

/-- At `N = 0` for `u(x) = x`, `‖x - Π_0 x‖ = 1 / (2 * √3) < 1 / √3`. -/
theorem norm_id_sub_boubakerBestApprox_zero :
    ‖ContinuousOn.toUnitIntervalL2 continuousOn_id -
        boubakerBestApprox 0 (ContinuousOn.toUnitIntervalL2 continuousOn_id)‖ =
      1 / (2 * Real.sqrt 3) ∧
      1 / (2 * Real.sqrt 3) < 1 / Real.sqrt 3 := by
  refine ⟨?_, ?_⟩
  · have hhalf : (1 / 2 : ℝ) • boubakerLp 0 =
        ContinuousOn.toUnitIntervalL2
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Set.Icc 0 1)) := by
      have hC : ContinuousOn.toUnitIntervalL2
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Set.Icc 0 1)) =
          evalUnitIntervalL2 (C (1 / 2 : ℝ)) := by
        apply MeasureTheory.Lp.ext
        filter_upwards [coeFn_continuousOn_toUnitIntervalL2
            (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Set.Icc 0 1)),
          coeFn_evalUnitIntervalL2_ae (C (1 / 2 : ℝ))] with x h1 h2
        rw [h1, h2, eval_C]
      rw [hC, boubakerLp_eq_evalUnitIntervalL2, boubaker_zero, ← map_smul, Algebra.smul_def,
        mul_one]; rfl
    have hsq : ‖ContinuousOn.toUnitIntervalL2 continuousOn_id -
        boubakerBestApprox 0 (ContinuousOn.toUnitIntervalL2 continuousOn_id)‖ ^ 2 =
        (1 / (2 * Real.sqrt 3)) ^ 2 := by
      rw [boubakerBestApprox_zero_id, hhalf, continuousOn_toUnitIntervalL2_sub,
        ContinuousOn.toUnitIntervalL2_def, norm_sq_toUnitIntervalL2_eq_intervalIntegral]
      have hpoly : (fun x : ℝ ↦ (x - 1 / 2) ^ 2) =
          fun x : ℝ ↦ x ^ 2 + (-1 : ℝ) * x ^ 1 + (1 / 4 : ℝ) := by ext x; ring
      have hint2 : IntervalIntegrable (fun x : ℝ ↦ x ^ 2) MeasureTheory.volume 0 1 :=
        (continuous_pow 2).intervalIntegrable 0 1
      have hint1 : IntervalIntegrable (fun x : ℝ ↦ (-1 : ℝ) * x ^ 1) MeasureTheory.volume 0 1 :=
        (continuous_const.mul (continuous_pow 1)).intervalIntegrable 0 1
      simp only [Pi.sub_apply, id_eq]
      rw [hpoly, intervalIntegral.integral_add (hint2.add hint1) intervalIntegrable_const,
        intervalIntegral.integral_add hint2 hint1, intervalIntegral.integral_const_mul,
        integral_pow, integral_pow, intervalIntegral.integral_const, div_pow, mul_pow,
        Real.sq_sqrt (by positivity)]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-! #### Completeness and $L^2([0, 1])$ Convergence of Boubaker Projections -/

/-- The sequence of residual norms `N ↦ ‖u - boubakerBestApprox N u‖` is nonincreasing. -/
theorem antitone_norm_sub_boubakerBestApprox (u : UnitIntervalL2) :
    Antitone (fun N : ℕ ↦ ‖u - boubakerBestApprox N u‖) := fun M N hMN ↦
  norm_sub_boubakerBestApprox_le N u (boubakerSubspace_mono hMN (boubakerBestApprox_mem M u))

/-- **Completeness of Boubaker projections in $L^2([0, 1])$**: for every `u : UnitIntervalL2`,
`‖u - boubakerBestApprox N u‖ → 0` as `N → ∞`. -/
theorem tendsto_norm_sub_boubakerBestApprox_atTop (u : UnitIntervalL2) :
    Filter.Tendsto (fun N : ℕ ↦ ‖u - boubakerBestApprox N u‖) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (u : ℝ → ℝ)
  have hf : MeasureTheory.MemLp f 2 MeasureTheory.volume :=
    (MeasureTheory.memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
      (MeasureTheory.Lp.memLp u)
  have hε3 : (0 : ℝ) < ε / 3 := by linarith
  obtain ⟨g, _, hgeLp, hg_cont, _⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (ε := ENNReal.ofReal (ε / 3)) ENNReal.coe_ne_top
      (by simp [hε3])
  let gLp : UnitIntervalL2 := ContinuousOn.toUnitIntervalL2 hg_cont.continuousOn
  have hug_norm : ‖u - gLp‖ ≤ ε / 3 := by
    have hae_fg : ((u - gLp : UnitIntervalL2) : ℝ → ℝ) =ᵐ[μ] f - g := by
      filter_upwards [MeasureTheory.Lp.coeFn_sub u gLp,
        coeFn_continuousOn_toUnitIntervalL2 hg_cont.continuousOn,
        MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hsub hg_ae hx
      rw [hsub, Pi.sub_apply, hg_ae, Pi.sub_apply]; simp [f, hx]
    have heLp_μ : MeasureTheory.eLpNorm (u - gLp) 2 μ ≤ ENNReal.ofReal (ε / 3) := by
      rw [MeasureTheory.eLpNorm_congr_ae hae_fg]
      exact (MeasureTheory.eLpNorm_mono_measure (f - g)
        MeasureTheory.Measure.restrict_le_self).trans hgeLp
    rw [MeasureTheory.Lp.norm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_μ).trans_eq
      (ENNReal.toReal_ofReal hε3.le)
  obtain ⟨p, hp_near⟩ :=
    exists_polynomial_near_of_continuousOn 0 1 g hg_cont.continuousOn (ε / 3) hε3
  let pLp : UnitIntervalL2 := ContinuousOn.toUnitIntervalL2 p.continuousOn
  have hgp_norm : ‖gLp - pLp‖ ≤ ε / 3 := by
    have hgp_sq : ‖gLp - pLp‖ ^ 2 ≤ (ε / 3) ^ 2 := by
      rw [continuousOn_toUnitIntervalL2_sub, ContinuousOn.toUnitIntervalL2_def,
        norm_sq_toUnitIntervalL2_eq_intervalIntegral]
      have hint : IntervalIntegrable (fun x : ℝ ↦ (g x - p.eval x) ^ 2)
          MeasureTheory.volume 0 1 :=
        ((hg_cont.continuousOn.sub p.continuousOn).pow 2).intervalIntegrable_of_Icc zero_le_one
      have hmono : ∫ x in (0 : ℝ)..1, (g x - p.eval x) ^ 2 ≤ ∫ x in (0 : ℝ)..1, (ε / 3) ^ 2 := by
        refine intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
          fun x hx ↦ ?_
        have hlt := hp_near x hx; rw [abs_sub_comm] at hlt
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
      simpa using hmono
    exact (sq_le_sq₀ (norm_nonneg _) hε3.le).mp hgp_sq
  have hp_mem : pLp ∈ boubakerSubspace p.natDegree :=
    polynomial_mem_boubakerSubspace (mem_degreeLE.mpr degree_le_natDegree)
  refine ⟨p.natDegree, fun N hN ↦ ?_⟩
  have hproj_le := norm_sub_boubakerBestApprox_le N u (boubakerSubspace_mono hN hp_mem)
  have htri : ‖u - pLp‖ ≤ ‖u - gLp‖ + ‖gLp - pLp‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (u - gLp) (gLp - pLp)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]; linarith

/-- For every `u : UnitIntervalL2`,
`‖u - ∑ i : Fin (N + 1), boubakerApproxCoeff N u i • boubakerLp i‖ → 0` as `N → ∞`. -/
theorem tendsto_norm_sub_sum_boubakerApproxCoeff_atTop (u : UnitIntervalL2) :
    Filter.Tendsto
      (fun N : ℕ ↦ ‖u - ∑ i : Fin (N + 1), boubakerApproxCoeff N u i • boubakerLp (i : ℕ)‖)
      Filter.atTop (nhds 0) := by
  simp_rw [← boubakerBestApprox_eq_sum]; exact tendsto_norm_sub_boubakerBestApprox_atTop u

/-- For every `u : UnitIntervalL2`, `boubakerBestApprox N u → u` in `UnitIntervalL2` as
`N → ∞`. -/
theorem tendsto_boubakerBestApprox_atTop (u : UnitIntervalL2) :
    Filter.Tendsto (fun N : ℕ ↦ boubakerBestApprox N u) Filter.atTop (nhds u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]; simp_rw [norm_sub_rev]
  exact tendsto_norm_sub_boubakerBestApprox_atTop u

/-- The union `⋃ N : ℕ, boubakerSubspace N` is dense in `UnitIntervalL2`. -/
theorem dense_iUnion_boubakerSubspace :
    Dense (⋃ N : ℕ, (boubakerSubspace N : Set UnitIntervalL2)) := fun u ↦
  mem_closure_of_tendsto (tendsto_boubakerBestApprox_atTop u)
    (Filter.Eventually.of_forall fun N ↦ Set.mem_iUnion.mpr ⟨N, boubakerBestApprox_mem N u⟩)

/-- The topological closure of `⨆ N : ℕ, boubakerSubspace N` is `⊤` in `UnitIntervalL2`. -/
theorem topologicalClosure_iSup_boubakerSubspace :
    (⨆ N : ℕ, boubakerSubspace N).topologicalClosure = ⊤ := by
  rw [eq_top_iff]; rintro u -
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  refine closure_mono ?_ (dense_iUnion_boubakerSubspace u)
  rintro x ⟨_, ⟨N, rfl⟩, hx⟩; exact Submodule.mem_iSup_of_mem N hx

/-- Energy convergence `‖boubakerBestApprox N u‖ ^ 2 → ‖u‖ ^ 2` as `N → ∞`. -/
theorem tendsto_norm_boubakerBestApprox_sq_atTop (u : UnitIntervalL2) :
    Filter.Tendsto (fun N : ℕ ↦ ‖boubakerBestApprox N u‖ ^ 2) Filter.atTop (nhds (‖u‖ ^ 2)) :=
  ((tendsto_boubakerBestApprox_atTop u).norm).pow 2

end Polynomial

end PaperLib
