module

public import PaperLib.Analysis.PDE.PlanarBiotSavart
public import PaperLib.NumericalAnalysis.FiniteElement.BarycentricCalculus.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Barycentric Monomial Calculus, Planar Triangle Stokes Theorems, and Bubble Inner Products

This module builds on `PaperLib.NumericalAnalysis.FiniteElement.BarycentricCalculus.Basic` to
develop:

1. **Barycentric monomial derivatives and degree-lowering moment identities**:
   `barycentricMonomial`, its everywhere Fréchet derivative `hasFDerivAt_barycentricMonomial`,
   `gradient`, and `perpGrad2D` expanded in terms of `affineGrad (barycentricCoord T i)`, together
   with degree-lowering integral pairings against continuous scalar/vector fields.
2. **Planar triangle divergence, scalar-curl Stokes, and integration-by-parts theorems**: using
   `ContDiffOn.integral_fderivWithin_fullSimplex` pulled back along `T.coordMap`, exact Green,
   divergence, scalar-curl Stokes, and `perpGrad2D`-gradient integration-by-parts identities for
   $C^1$ and $C^2$ fields on any `T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`.
3. **Bubble-weighted polynomial positive definiteness**: vanishing of bubble-weighted $L^2$
   squares implies global vanishing for `q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m`,
   positive-definite symmetric bilinear form `bubbleL2Bilin`, positive definiteness of
   `bubbleGramMatrix` on linearly independent polynomial families, and the bundled real
   `InnerProductSpace` structure on `BubblePolySpace`.
4. **Concrete witnesses**: positive and negative area/orientation, Stokes circulation, and
   non-polynomial bubble-square vanishing witnesses on `refTriangle2D`,
   `Affine.Simplex.stdEuclideanSimplex 2`, and `Affine.Simplex.reflectedStdSimplexTwo`.

## Main declarations

* `FiniteElement.barycentricMonomial`, `FiniteElement.hasFDerivAt_barycentricMonomial`,
  `FiniteElement.gradient_barycentricMonomial`, `FiniteElement.perpGrad2D_barycentricMonomial`,
  `FiniteElement.integral_gradient_barycentricMonomial_dot`,
  `FiniteElement.integral_perpGrad2D_barycentricMonomial_dot`.
* `FiniteElement.integral_fderiv_closedSimplex`, `FiniteElement.integral_gradient_closedSimplex`,
  `FiniteElement.integral_perpGrad2D_closedSimplex`,
  `FiniteElement.integral_pointwiseDiv_closedSimplex`,
  `FiniteElement.integral_scalarCurl2D_closedSimplex`,
  `FiniteElement.integral_inner_gradient_closedSimplex`,
  `FiniteElement.integral_inner_perpGrad2D_closedSimplex`,
  `FiniteElement.integral_inner_perpGrad2D_gradient_closedSimplex`.
* `FiniteElement.eq_zero_of_integral_triBubble_mul_sq_eq_zero`,
  `FiniteElement.bubbleL2Bilin`, `FiniteElement.bubbleGramMatrix`,
  `FiniteElement.posDef_bubbleGramMatrix`, `FiniteElement.BubblePolySpace`.
* `FiniteElement.exists_isPositivelyOriented_and_not_triangle`,
  `FiniteElement.exists_stokes_nonzero_circulation_refTriangle2D`,
  `FiniteElement.exists_not_poly_integral_triBubble_mul_sq_eq_zero`.
-/

@[expose] public section

namespace FiniteElement

open Finset Filter MeasureTheory Set WithLp
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix Topology

/-! ### 1. Barycentric Monomial Derivatives and Degree-Lowering Moment Identities -/

section MonomialCalculus

/-- Barycentric monomial `λ^μ(x) = ∏ i, (barycentricCoord T i x) ^ (μ i)` on a `d`-simplex `T`. -/
noncomputable def barycentricMonomial {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (μ : Fin (d + 1) → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin (d + 1), (barycentricCoord T i x) ^ (μ i)

theorem barycentricMonomial_def {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (μ : Fin (d + 1) → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    barycentricMonomial T μ x = ∏ i : Fin (d + 1), (barycentricCoord T i x) ^ (μ i) := rfl

@[simp, grind =]
theorem barycentricMonomial_zero {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (x : EuclideanSpace ℝ (Fin d)) : barycentricMonomial T 0 x = 1 := by
  simp [barycentricMonomial_def]

@[simp, grind =]
theorem barycentricMonomial_single_one {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    barycentricMonomial T (Pi.single i 1) x = barycentricCoord T i x := by
  classical
  rw [barycentricMonomial_def, Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem barycentricMonomial_add {d : ℕ} (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (μ ν : Fin (d + 1) → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    barycentricMonomial T (μ + ν) x =
      barycentricMonomial T μ x * barycentricMonomial T ν x := by
  simp only [barycentricMonomial_def, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- The cubic bubble `triBubble T x` equals `barycentricMonomial T (fun _ ↦ 1) x`. -/
theorem triBubble_eq_barycentricMonomial (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    triBubble T x = barycentricMonomial T (fun _ ↦ 1) x := by
  rw [triBubble_def, barycentricMonomial_def, Fin.prod_univ_three]; simp [mul_assoc]

/-- `barycentricMonomial T μ` belongs to `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m`
whenever `∑ i, μ i ≤ m`. -/
theorem barycentricMonomial_mem_polyFunSubmodule {d m : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {μ : Fin (d + 1) → ℕ}
    (hμ : ∑ i : Fin (d + 1), μ i ≤ m) :
    barycentricMonomial T μ ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m := by
  let e := (T.refAffineEquiv finrank_euclideanSpace_fin).symm
  rw [Module.mem_polyFunSubmodule_iff_of_affineEquiv e]
  let l : Fin (d + 1) → MvPolynomial (Fin d) ℝ :=
    Fin.snoc (fun j : Fin d ↦ MvPolynomial.X j) (1 - ∑ j : Fin d, MvPolynomial.X j)
  have hldeg : ∀ i : Fin (d + 1), (l i).totalDegree ≤ 1 := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · dsimp only [l]; rw [Fin.snoc_last]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le 1
      · exact MvPolynomial.totalDegree_finsetSum_le fun k _ ↦
          (MvPolynomial.totalDegree_X k).le
    · dsimp only [l]; rw [Fin.snoc_castSucc]; exact (MvPolynomial.totalDegree_X j).le
  refine ⟨∏ i : Fin (d + 1), (l i) ^ (μ i),
    (MvPolynomial.mem_restrictTotalDegree (Fin d) m _).mpr ?_, fun x ↦ ?_⟩
  · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ (MvPolynomial.totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left (μ i) (hldeg i))).trans ?_
    simpa only [mul_one] using hμ
  · have hx_bary : ∀ i : Fin (d + 1),
        barycentricCoord T i x = MvPolynomial.eval (e x) (l i) := by
      have hx_aff : x = Finset.univ.affineCombination ℝ T.points
          (Fin.snoc (fun j : Fin d ↦ e x j) (1 - ∑ j : Fin d, e x j)) := by
        have happly := (T.refAffineEquiv finrank_euclideanSpace_fin).apply_symm_apply x
        change T.refAffineEquiv finrank_euclideanSpace_fin (e x) = x at happly
        rw [T.refAffineEquiv_apply_eq_barycentric finrank_euclideanSpace_fin] at happly
        have hsum : ∑ i : Fin (d + 1),
            Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin d ↦ e x j) (1 - ∑ j : Fin d, e x j) i = 1 := by
          rw [Fin.sum_univ_castSucc]; simp
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [add_comm]
        exact happly.symm
      intro i
      rw [barycentricCoord_def]
      have hcoord := (simplexAffineBasis T).coord_apply_combination_of_mem (Finset.mem_univ i)
        (by rw [Fin.sum_univ_castSucc]; simp :
          ∑ i : Fin (d + 1),
            Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin d ↦ e x j) (1 - ∑ j : Fin d, e x j) i = 1)
      change (simplexAffineBasis T).coord i
          (Finset.univ.affineCombination ℝ (simplexAffineBasis T)
            (Fin.snoc (fun j : Fin d ↦ e x j) (1 - ∑ j : Fin d, e x j))) = _ at hcoord
      rw [simplexAffineBasis_def, ← hx_aff] at hcoord
      rw [hcoord]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [l]
      · simp [l]
    rw [barycentricMonomial_def, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow, hx_bary i]

private lemma continuous_barycentricCoord {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    Continuous (barycentricCoord T i) := by
  have hfun : (barycentricCoord T i : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun x ↦ barycentricCoord T i 0 + ⟪affineGrad (barycentricCoord T i), x⟫_ℝ := by
    ext x
    have h := inner_affineGrad_sub (barycentricCoord T i) 0 x
    rw [sub_zero] at h
    exact eq_add_of_sub_eq' h.symm
  rw [hfun]
  exact continuous_const.add (continuous_inner.comp (continuous_const.prodMk continuous_id))

@[fun_prop]
theorem continuous_barycentricMonomial {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (μ : Fin (d + 1) → ℕ) :
    Continuous (barycentricMonomial T μ) := by
  rw [show barycentricMonomial T μ = fun x ↦ ∏ i : Fin (d + 1), (barycentricCoord T i x) ^ (μ i)
    from rfl]
  exact continuous_finsetProd Finset.univ fun i _ ↦ (continuous_barycentricCoord T i).pow (μ i)

private lemma hasFDerivAt_barycentricCoord {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (barycentricCoord T i) (innerSL ℝ (affineGrad (barycentricCoord T i))) x := by
  have hfun : (barycentricCoord T i : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun y ↦ barycentricCoord T i 0 +
        innerSL ℝ (affineGrad (barycentricCoord T i)) y := by
    ext y
    have h := inner_affineGrad_sub (barycentricCoord T i) 0 y
    rw [sub_zero] at h
    simpa [innerSL_apply_apply] using eq_add_of_sub_eq' h.symm
  rw [hfun]
  exact (innerSL ℝ (affineGrad (barycentricCoord T i))).hasFDerivAt.const_add _

/-- Decremented multi-index `μ - e_i` (defined pointwise as `μ j - if j = i then 1 else 0`). -/
def subOneMultiIndex {n : ℕ} (μ : Fin n → ℕ) (i j : Fin n) : ℕ :=
  if j = i then μ j - 1 else μ j

@[simp]
theorem subOneMultiIndex_self {n : ℕ} (μ : Fin n → ℕ) (i : Fin n) :
    subOneMultiIndex μ i i = μ i - 1 := ite_eq_left rfl

@[simp]
theorem subOneMultiIndex_of_ne {n : ℕ} (μ : Fin n → ℕ) {i j : Fin n} (hij : j ≠ i) :
    subOneMultiIndex μ i j = μ j := ite_eq_right hij

private lemma prod_subOneMultiIndex_mul_single {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (μ : Fin (d + 1) → ℕ)
    (i : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    (∏ j ∈ Finset.univ.erase i, (barycentricCoord T j x) ^ (μ j)) *
        ((μ i : ℝ) * (barycentricCoord T i x) ^ (μ i - 1)) =
      (μ i : ℝ) * barycentricMonomial T (subOneMultiIndex μ i) x := by
  have hprod_erase :
      ∏ j ∈ Finset.univ.erase i, (barycentricCoord T j x) ^ (subOneMultiIndex μ i j) =
        ∏ j ∈ Finset.univ.erase i, (barycentricCoord T j x) ^ (μ j) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [subOneMultiIndex_of_ne μ (Finset.ne_of_mem_erase hj)]
  rw [barycentricMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    subOneMultiIndex_self, hprod_erase]
  ring

/-- **Exact Fréchet derivative of a barycentric monomial `λ^μ`**:
`D(λ^μ)(x) v = ∑ i, μ_i * λ^(μ - e_i)(x) * ⟪affineGrad (barycentricCoord T i), v⟫`. -/
theorem hasFDerivAt_barycentricMonomial {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (μ : Fin (d + 1) → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (barycentricMonomial T μ)
      (∑ i : Fin (d + 1),
        ((μ i : ℝ) * barycentricMonomial T (subOneMultiIndex μ i) x) •
          innerSL ℝ (affineGrad (barycentricCoord T i))) x := by
  classical
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))),
      HasFDerivAt (fun y ↦ (barycentricCoord T i y) ^ (μ i))
        (((μ i : ℝ) * (barycentricCoord T i x) ^ (μ i - 1)) •
          innerSL ℝ (affineGrad (barycentricCoord T i))) x := by
    intro i _
    cases hμ : μ i with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, zero_smul]
      exact hasFDerivAt_const (1 : ℝ) x
    | succ k =>
      have hp := ((hasFDerivAt_id (barycentricCoord T i x)).pow (k + 1)).comp x
        (hasFDerivAt_barycentricCoord T i x)
      refine hp.congr_fderiv ?_
      ext v
      simp [Nat.cast_add, Nat.cast_one, mul_assoc]
  have hprod := HasFDerivAt.finsetProd (u := Finset.univ)
    (g := fun i y ↦ (barycentricCoord T i y) ^ (μ i)) hf
  refine hprod.congr_fderiv ?_
  ext v
  simp only [sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : μ i = 0
  · simp [hi]
  · rw [← prod_subOneMultiIndex_mul_single T μ i x]
    ring

/-- **Exact gradient of a barycentric monomial `λ^μ`**:
`∇(λ^μ)(x) = ∑ i, (μ i * λ^(μ - e_i)(x)) • affineGrad (barycentricCoord T i)`. -/
theorem gradient_barycentricMonomial {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (μ : Fin (d + 1) → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (barycentricMonomial T μ) x =
      ∑ i : Fin (d + 1),
        ((μ i : ℝ) * barycentricMonomial T (subOneMultiIndex μ i) x) •
          affineGrad (barycentricCoord T i) := by
  apply ext_inner_right ℝ; intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, (hasFDerivAt_barycentricMonomial T μ x).fderiv,
    sum_inner]
  simp only [sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
    conj_trivial]

/-- **Exact perpendicular gradient of a planar barycentric monomial**:
`∇^⊥(λ^μ)(x) = ∑ i, (μ i * λ^(μ - e_i)(x)) • J (affineGrad (barycentricCoord T i))`. -/
theorem perpGrad2D_barycentricMonomial
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (μ : Fin 3 → ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.perpGrad2D (barycentricMonomial T μ) x =
      ∑ i : Fin 3,
        ((μ i : ℝ) * barycentricMonomial T (subOneMultiIndex μ i) x) •
          EuclideanSpace.rotQuarterFinTwoₗᵢ (affineGrad (barycentricCoord T i)) := by
  rw [TauCeti.PDE.perpGrad2D_def, gradient_barycentricMonomial, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]

/-- **Degree-lowering scalar moment pairing with `∇(λ^μ)`**: integrating `⟪∇(λ^μ), F⟫` over `T`
reduces to a linear combination of lower-degree moments `∫_T λ^(μ - e_i) • F`. -/
theorem integral_gradient_barycentricMonomial_dot {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (μ : Fin (d + 1) → ℕ)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContinuousOn F T.closedSimplex) :
    ∫ x in T.closedSimplex, ⟪gradient (barycentricMonomial T μ) x, F x⟫_ℝ =
      ∑ i : Fin (d + 1), (μ i : ℝ) *
        ∫ x in T.closedSimplex,
          barycentricMonomial T (subOneMultiIndex μ i) x *
            ⟪affineGrad (barycentricCoord T i), F x⟫_ℝ := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))),
      IntegrableOn (fun x ↦ (μ i : ℝ) *
        (barycentricMonomial T (subOneMultiIndex μ i) x *
          ⟪affineGrad (barycentricCoord T i), F x⟫_ℝ)) T.closedSimplex := fun i _ ↦
    ((continuousOn_const.mul (((continuous_barycentricMonomial T _).continuousOn).mul
      (continuousOn_const.inner hF))).integrableOn_compact T.isCompact_closedSimplex)
  have hfun : (fun x ↦ ⟪gradient (barycentricMonomial T μ) x, F x⟫_ℝ) =
      fun x ↦ ∑ i : Fin (d + 1), (μ i : ℝ) *
        (barycentricMonomial T (subOneMultiIndex μ i) x *
          ⟪affineGrad (barycentricCoord T i), F x⟫_ℝ) := by
    ext x
    rw [gradient_barycentricMonomial, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, conj_trivial]; ring
  rw [hfun, integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]

/-- **Degree-lowering planar moment pairing with `∇^⊥(λ^μ)`**: integrating `⟪∇^⊥(λ^μ), F⟫` over
`T` reduces to a linear combination of lower-degree moments against
`rotQuarterFinTwoₗᵢ (affineGrad (barycentricCoord T i))`. -/
theorem integral_perpGrad2D_barycentricMonomial_dot
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (μ : Fin 3 → ℕ)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ContinuousOn F T.closedSimplex) :
    ∫ x in T.closedSimplex, ⟪TauCeti.PDE.perpGrad2D (barycentricMonomial T μ) x, F x⟫_ℝ =
      ∑ i : Fin 3, (μ i : ℝ) *
        ∫ x in T.closedSimplex,
          barycentricMonomial T (subOneMultiIndex μ i) x *
            ⟪EuclideanSpace.rotQuarterFinTwoₗᵢ (affineGrad (barycentricCoord T i)), F x⟫_ℝ := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      IntegrableOn (fun x ↦ (μ i : ℝ) *
        (barycentricMonomial T (subOneMultiIndex μ i) x *
          ⟪EuclideanSpace.rotQuarterFinTwoₗᵢ (affineGrad (barycentricCoord T i)), F x⟫_ℝ))
        T.closedSimplex := fun i _ ↦
    ((continuousOn_const.mul (((continuous_barycentricMonomial T _).continuousOn).mul
      (continuousOn_const.inner hF))).integrableOn_compact T.isCompact_closedSimplex)
  have hfun : (fun x ↦ ⟪TauCeti.PDE.perpGrad2D (barycentricMonomial T μ) x, F x⟫_ℝ) =
      fun x ↦ ∑ i : Fin 3, (μ i : ℝ) *
        (barycentricMonomial T (subOneMultiIndex μ i) x *
          ⟪EuclideanSpace.rotQuarterFinTwoₗᵢ (affineGrad (barycentricCoord T i)), F x⟫_ℝ) := by
    ext x
    rw [perpGrad2D_barycentricMonomial, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, conj_trivial]; ring
  rw [hfun, integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]

end MonomialCalculus

/-! ### 2. Planar Triangle Divergence, Scalar-Curl Stokes, and Integration by Parts -/

section TriangleStokes

private lemma edgeParam_zero_coordMap (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (t : ℝ) :
    T.coordMap (toLp 2 (Fin.insertNth (0 : Fin 2) (1 - t) (fun _ : Fin 1 ↦ t))) =
      edgeParam T 0 t := by
  rw [T.coordMap_apply, Fin.sum_univ_two, edgeParam_def, edgeStart_zero, edgeEnd_zero]
  have ha : (toLp 2 (Fin.insertNth (0 : Fin 2) (1 - t) (fun _ : Fin 1 ↦ t)) :
      EuclideanSpace ℝ (Fin 2)) 0 = 1 - t := rfl
  have hb : (toLp 2 (Fin.insertNth (0 : Fin 2) (1 - t) (fun _ : Fin 1 ↦ t)) :
      EuclideanSpace ℝ (Fin 2)) 1 = t := rfl
  rw [ha, hb, show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
  ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma edgeParam_one_coordMap (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (t : ℝ) :
    T.coordMap (toLp 2 (Fin.insertNth (0 : Fin 2) (0 : ℝ) (fun _ : Fin 1 ↦ t))) =
      edgeParam T 1 (1 - t) := by
  rw [T.coordMap_apply, Fin.sum_univ_two, edgeParam_def, edgeStart_one, edgeEnd_one]
  have ha : (toLp 2 (Fin.insertNth (0 : Fin 2) (0 : ℝ) (fun _ : Fin 1 ↦ t)) :
      EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
  have hb : (toLp 2 (Fin.insertNth (0 : Fin 2) (0 : ℝ) (fun _ : Fin 1 ↦ t)) :
      EuclideanSpace ℝ (Fin 2)) 1 = t := rfl
  rw [ha, hb, show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
  ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma edgeParam_two_coordMap (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (t : ℝ) :
    T.coordMap (toLp 2 (Fin.insertNth (1 : Fin 2) (0 : ℝ) (fun _ : Fin 1 ↦ t))) =
      edgeParam T 2 t := by
  rw [T.coordMap_apply, Fin.sum_univ_two, edgeParam_def, edgeStart_two, edgeEnd_two]
  have ha : (toLp 2 (Fin.insertNth (1 : Fin 2) (0 : ℝ) (fun _ : Fin 1 ↦ t)) :
      EuclideanSpace ℝ (Fin 2)) 0 = t := rfl
  have hb : (toLp 2 (Fin.insertNth (1 : Fin 2) (0 : ℝ) (fun _ : Fin 1 ↦ t)) :
      EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
  rw [ha, hb, show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
  ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma edgeParam_zero_coordMap_one (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (t : ℝ) :
    T.coordMap (toLp 2 (Fin.insertNth (1 : Fin 2) (1 - t) (fun _ : Fin 1 ↦ t))) =
      edgeParam T 0 (1 - t) := by
  rw [T.coordMap_apply, Fin.sum_univ_two, edgeParam_def, edgeStart_zero, edgeEnd_zero]
  have ha : (toLp 2 (Fin.insertNth (1 : Fin 2) (1 - t) (fun _ : Fin 1 ↦ t)) :
      EuclideanSpace ℝ (Fin 2)) 0 = t := rfl
  have hb : (toLp 2 (Fin.insertNth (1 : Fin 2) (1 - t) (fun _ : Fin 1 ↦ t)) :
      EuclideanSpace ℝ (Fin 2)) 1 = 1 - t := rfl
  rw [ha, hb, show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
  ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma fullSimplex_one_eq_Icc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℝ → F) :
    ∫ y in TauCeti.fullSimplex 1, h (y 0) = ∫ t in (0 : ℝ)..1, h t := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  have hpre : e ⁻¹' Set.Icc (0 : ℝ) 1 = TauCeti.fullSimplex 1 := by
    ext y; simp [e, TauCeti.mem_fullSimplex_iff]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ h (y 0)) = fun y ↦ h (e y) := rfl
  rw [hfun, ← hpre, he.setIntegral_preimage_emb e.measurableEmbedding h (Set.Icc (0 : ℝ) 1),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

private lemma setIntegral_closedSimplex_eq_vec {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (g : EuclideanSpace ℝ (Fin 2) → F) :
    ∫ x in T.closedSimplex, g x =
      (2 * triArea T) • ∫ u in TauCeti.fullSimplex 2, g (T.coordMap u) := by
  rw [← T.image_coordMap_fullSimplex,
    integral_image_eq_integral_abs_det_fderiv_smul volume (TauCeti.measurableSet_fullSimplex 2)
      (fun u _ ↦ (T.hasFDerivAt_coordMap u).hasFDerivWithinAt) T.coordMap_injective.injOn g,
    integral_smul]
  change |(LinearMap.det T.coordLinear)| •
      ∫ u in TauCeti.fullSimplex 2, g (T.coordMap u) = _
  rw [← two_mul_triSignedArea, abs_mul, abs_two, ← triArea_eq_abs_triSignedArea]

/-- **Planar triangle Gauss–Green integral of `fderiv`**: for any function `g : ℝ² → F` that is `C¹`
on an open set `U` containing `T.closedSimplex` and any direction `v : ℝ²`,
`∫_T Dg(x)(v) = ∑ i, (edgeLength T i * ⟪v, edgeOutwardNormal T i⟫) • ∫_0^1 g(edgeParam T i t)`. -/
theorem integral_fderiv_closedSimplex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hTU : T.closedSimplex ⊆ U)
    {g : EuclideanSpace ℝ (Fin 2) → F} (hg : ContDiffOn ℝ 1 g U)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ∫ x in T.closedSimplex, fderiv ℝ g x v =
      ∑ i : Fin 3,
        (edgeLength T i * ⟪v, edgeOutwardNormal T i⟫_ℝ) •
          ∫ t in (0 : ℝ)..1, g (edgeParam T i t) := by
  let φ : EuclideanSpace ℝ (Fin 2) → F := g ∘ T.coordMap
  have hφ : ContDiffOn ℝ 1 φ (TauCeti.fullSimplex 2) := by
    have hcm : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin 2) ↦ T.coordMap u) := by
      have hfun : (fun u ↦ T.coordMap u) =
          fun u ↦ T.points 0 + T.coordLinear.toContinuousLinearMap u := rfl
      rw [hfun]
      exact contDiff_const.add T.coordLinear.toContinuousLinearMap.contDiff
    exact hg.comp hcm.contDiffOn fun u hu ↦ hTU (T.coordMap_mem_closedSimplex_iff.mpr hu)
  have he_diff (j : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) (hu : u ∈ TauCeti.fullSimplex 2) :
      fderivWithin ℝ φ (TauCeti.fullSimplex 2) u (EuclideanSpace.single j 1) =
        fderiv ℝ g (T.coordMap u) (T.coordLinear (EuclideanSpace.single j 1)) := by
    have hgAt : DifferentiableAt ℝ g (T.coordMap u) :=
      (hg.contDiffAt (hU.mem_nhds (hTU (T.coordMap_mem_closedSimplex_iff.mpr hu)))).differentiableAt
        one_ne_zero
    have hcomp := hgAt.hasFDerivAt.comp u (T.hasFDerivAt_coordMap u)
    have hfw := hcomp.hasFDerivWithinAt (s := TauCeti.fullSimplex 2)
    rw [hfw.fderivWithin ((TauCeti.uniqueDiffOn_fullSimplex 2) u hu)]
    rfl
  have hftc (j : Fin 2) :
      ∫ u in TauCeti.fullSimplex 2,
          fderiv ℝ g (T.coordMap u) (T.coordLinear (EuclideanSpace.single j 1)) =
        ∫ y in TauCeti.fullSimplex 1,
          (g (T.coordMap (toLp 2 (j.insertNth (1 - y 0) y.ofLp))) -
            g (T.coordMap (toLp 2 (j.insertNth 0 y.ofLp)))) := by
    have hcongr := setIntegral_congr_fun (μ := volume) (TauCeti.measurableSet_fullSimplex 2)
      fun u hu ↦ (he_diff j u hu).symm
    rw [hcongr, hφ.integral_fderivWithin_fullSimplex j]
    refine setIntegral_congr_fun (TauCeti.measurableSet_fullSimplex 1) fun y _ ↦ ?_
    simp only [Fin.sum_univ_one, φ, Function.comp_apply]
  have hv_coords : ∃ c₀ c₁ : ℝ,
      v = c₀ • (T.points 1 - T.points 0) + c₁ • (T.points 2 - T.points 0) := by
    obtain ⟨α, hα⟩ := T.coordLinear_bijective.2 v
    refine ⟨α 0, α 1, ?_⟩
    rw [← hα, Affine.Simplex.coordLinear_apply, Fin.sum_univ_two]
    rfl
  obtain ⟨c₀, c₁, hv⟩ := hv_coords
  have hIntg : ∀ u ∈ TauCeti.fullSimplex 2,
      fderiv ℝ g (T.coordMap u) v =
        c₀ • fderiv ℝ g (T.coordMap u) (T.coordLinear (EuclideanSpace.single 0 1)) +
          c₁ • fderiv ℝ g (T.coordMap u) (T.coordLinear (EuclideanSpace.single 1 1)) := by
    intro u _
    rw [hv, map_add, map_smul, map_smul, Affine.Simplex.coordLinear_single,
      Affine.Simplex.coordLinear_single, one_smul, one_smul]
    rfl
  have hint_j (j : Fin 2) : IntegrableOn (fun u ↦
      fderiv ℝ g (T.coordMap u) (T.coordLinear (EuclideanSpace.single j 1)))
      (TauCeti.fullSimplex 2) := by
    have hcont : ContinuousOn (fun u ↦
        fderivWithin ℝ φ (TauCeti.fullSimplex 2) u (EuclideanSpace.single j 1))
        (TauCeti.fullSimplex 2) :=
      (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single j 1)).continuous.comp_continuousOn
        (hφ.continuousOn_fderivWithin (TauCeti.uniqueDiffOn_fullSimplex 2) le_rfl)
    exact (hcont.congr fun u hu ↦ (he_diff j u hu).symm).integrableOn_compact
      (TauCeti.isCompact_fullSimplex 2)
  have hint_face : ∀ i : Fin 3,
      IntervalIntegrable (fun t : ℝ ↦ g (edgeParam T i t)) volume 0 1 := fun i ↦
    ((hg.continuousOn.comp (continuous_edgeParam T i).continuousOn
      fun t ht ↦ hTU (edgeParam_mem_closedSimplex T i ht)).intervalIntegrable_of_Icc
      zero_le_one)
  have hint_face_rev : ∀ i : Fin 3,
      IntervalIntegrable (fun t : ℝ ↦ g (edgeParam T i (1 - t))) volume 0 1 := fun i ↦ by
    have hcont : ContinuousOn (fun t : ℝ ↦ g (edgeParam T i (1 - t))) (Set.Icc 0 1) :=
      hg.continuousOn.comp
        ((continuous_edgeParam T i).comp (continuous_const.sub continuous_id)).continuousOn
        fun t ht ↦ hTU (edgeParam_mem_closedSimplex T i ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have h0_face :
      ∫ y in TauCeti.fullSimplex 1,
          (g (T.coordMap (toLp 2 ((0 : Fin 2).insertNth (1 - y 0) y.ofLp))) -
            g (T.coordMap (toLp 2 ((0 : Fin 2).insertNth 0 y.ofLp)))) =
        (∫ t in (0 : ℝ)..1, g (edgeParam T 0 t)) -
          ∫ t in (0 : ℝ)..1, g (edgeParam T 1 t) := by
    have hsub :
        (fun y : EuclideanSpace ℝ (Fin 1) ↦
          g (T.coordMap (toLp 2 ((0 : Fin 2).insertNth (1 - y 0) y.ofLp))) -
            g (T.coordMap (toLp 2 ((0 : Fin 2).insertNth 0 y.ofLp)))) =
          fun y ↦ g (edgeParam T 0 (y 0)) - g (edgeParam T 1 (1 - y 0)) := by
      ext y
      have hy : y.ofLp = fun _ : Fin 1 ↦ y 0 :=
        funext fun k ↦ congrArg (fun j ↦ y j) (Subsingleton.elim k 0)
      rw [hy, edgeParam_zero_coordMap, edgeParam_one_coordMap]
    rw [hsub, fullSimplex_one_eq_Icc (fun t ↦ g (edgeParam T 0 t) - g (edgeParam T 1 (1 - t))),
      intervalIntegral.integral_sub (hint_face 0) (hint_face_rev 1),
      intervalIntegral.integral_comp_sub_left (fun t ↦ g (edgeParam T 1 t)) 1, sub_self, sub_zero]
  have h1_face :
      ∫ y in TauCeti.fullSimplex 1,
          (g (T.coordMap (toLp 2 ((1 : Fin 2).insertNth (1 - y 0) y.ofLp))) -
            g (T.coordMap (toLp 2 ((1 : Fin 2).insertNth 0 y.ofLp)))) =
        (∫ t in (0 : ℝ)..1, g (edgeParam T 0 t)) -
          ∫ t in (0 : ℝ)..1, g (edgeParam T 2 t) := by
    have h0' :
        (fun y : EuclideanSpace ℝ (Fin 1) ↦
          g (T.coordMap (toLp 2 ((1 : Fin 2).insertNth (1 - y 0) y.ofLp))) -
            g (T.coordMap (toLp 2 ((1 : Fin 2).insertNth 0 y.ofLp)))) =
          fun y ↦ g (edgeParam T 0 (1 - y 0)) - g (edgeParam T 2 (y 0)) := by
      ext y
      have hy : y.ofLp = fun _ : Fin 1 ↦ y 0 :=
        funext fun k ↦ congrArg (fun j ↦ y j) (Subsingleton.elim k 0)
      rw [hy, edgeParam_zero_coordMap_one, edgeParam_two_coordMap]
    rw [h0', fullSimplex_one_eq_Icc (fun t ↦ g (edgeParam T 0 (1 - t)) - g (edgeParam T 2 t)),
      intervalIntegral.integral_sub (hint_face_rev 0) (hint_face 2),
      intervalIntegral.integral_comp_sub_left (fun t ↦ g (edgeParam T 0 t)) 1, sub_self, sub_zero]
  have hc_coeff : ∀ i : Fin 3,
      edgeLength T i * ⟪v, edgeOutwardNormal T i⟫_ℝ =
        ![c₀ + c₁, -c₀, -c₁] i * (2 * triArea T) := by
    have hpair (k : Fin 3) :
        edgeLength T k * ⟪v, edgeOutwardNormal T k⟫_ℝ =
          -(2 * triArea T) * ⟪affineGrad (barycentricCoord T k), v⟫_ℝ := by
      have hn := congrArg (⟪v, ·⟫_ℝ) (two_mul_triArea_smul_affineGrad_barycentricCoord T k)
      rw [inner_smul_right, inner_smul_right] at hn
      rw [real_inner_comm v (affineGrad (barycentricCoord T k))]
      linarith
    intro i
    have hgrad : ∀ k : Fin 3, ⟪affineGrad (barycentricCoord T k), v⟫_ℝ =
        ![-(c₀ + c₁), c₀, c₁] k := fun k ↦ by
      rw [inner_affineGrad, hv, map_add, map_smul, map_smul]
      have hdiff : ∀ j : Fin 2, (barycentricCoord T k).linear (T.points j.succ - T.points 0) =
          barycentricCoord T k (T.points j.succ) - barycentricCoord T k (T.points 0) := by
        intro j
        have hv' := (barycentricCoord T k).map_vadd (T.points 0) (T.points j.succ - T.points 0)
        simp only [vadd_eq_add] at hv'
        rw [sub_add_cancel] at hv'
        linarith
      rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
        show (2 : Fin 3) = (1 : Fin 2).succ from rfl, hdiff 0, hdiff 1,
        barycentricCoord_apply_vertex, barycentricCoord_apply_vertex,
        barycentricCoord_apply_vertex]
      fin_cases k <;> simp; ring
    rw [hpair i, hgrad i]
    fin_cases i <;> simp <;> ring
  have hI : ∀ i : Fin 3,
      (edgeLength T i * ⟪v, edgeOutwardNormal T i⟫_ℝ) •
        ∫ t in (0 : ℝ)..1, g (edgeParam T i t) =
      (2 * triArea T) • (![c₀ + c₁, -c₀, -c₁] i •
        ∫ t in (0 : ℝ)..1, g (edgeParam T i t)) := fun i ↦ by
    rw [hc_coeff i, mul_comm, mul_smul]
  have hlin : ∫ u in TauCeti.fullSimplex 2,
      (c₀ • fderiv ℝ g (T.coordMap u) (T.coordLinear (EuclideanSpace.single 0 1)) +
        c₁ • fderiv ℝ g (T.coordMap u) (T.coordLinear (EuclideanSpace.single 1 1))) =
      c₀ • (∫ u in TauCeti.fullSimplex 2,
          fderiv ℝ g (T.coordMap u) (T.coordLinear (EuclideanSpace.single 0 1))) +
        c₁ • (∫ u in TauCeti.fullSimplex 2,
          fderiv ℝ g (T.coordMap u) (T.coordLinear (EuclideanSpace.single 1 1))) := by
    have hadd := integral_add ((hint_j 0).smul c₀) ((hint_j 1).smul c₁)
    simpa only [Pi.add_apply, Pi.smul_apply, integral_smul] using hadd
  rw [setIntegral_closedSimplex_eq_vec,
    setIntegral_congr_fun (TauCeti.measurableSet_fullSimplex 2) hIntg, hlin,
    hftc 0, hftc 1, h0_face, h1_face,
    Finset.sum_congr rfl fun i _ ↦ hI i, ← Finset.smul_sum, Fin.sum_univ_three]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    smul_sub, neg_smul, add_smul]
  abel

/-- **Planar triangle gradient integral**: for any `C¹` scalar field `f : ℝ² → ℝ` on an open
neighborhood `U` of `T.closedSimplex`,
`∫_T ∇f = ∑ i, edgeLength T i • (∫_0^1 f(edgeParam T i t)) • edgeOutwardNormal T i`. -/
theorem integral_gradient_closedSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hTU : T.closedSimplex ⊆ U)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    ∫ x in T.closedSimplex, gradient f x =
      ∑ i : Fin 3,
        (edgeLength T i * ∫ t in (0 : ℝ)..1, f (edgeParam T i t)) •
          edgeOutwardNormal T i := by
  have hcont : ContinuousOn (gradient f) T.closedSimplex := by
    refine (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp_continuousOn
      ?_
    exact (hf.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).mono hTU |>.congr fun x hx ↦
      (fderivWithin_of_isOpen hU (hTU hx)).symm
  have hint : IntegrableOn (gradient f) T.closedSimplex :=
    hcont.integrableOn_compact T.isCompact_closedSimplex
  apply ext_inner_left ℝ; intro v
  have hlhs : ∫ x in T.closedSimplex, ⟪v, gradient f x⟫_ℝ =
      ⟪v, ∫ x in T.closedSimplex, gradient f x⟫_ℝ := by
    simpa only [innerSL_apply_apply] using (innerSL ℝ v).integral_comp_comm hint
  rw [← hlhs]
  have hgrad_fderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      ⟪v, gradient f x⟫_ℝ = fderiv ℝ f x v := fun x ↦ by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  simp_rw [hgrad_fderiv, integral_fderiv_closedSimplex T hU hTU hf v, smul_eq_mul, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right]
  ring

/-- **Planar triangle perpendicular gradient integral**: for any `C¹` scalar field `f : ℝ² → ℝ` on
an open neighborhood `U` of `T.closedSimplex`,
`∫_T ∇^⊥ f = ∑ i, (edgeLength T i * ∫_0^1 f(edgeParam T i t)) • edgeUnitTangent T i`. -/
theorem integral_perpGrad2D_closedSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hTU : T.closedSimplex ⊆ U)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    ∫ x in T.closedSimplex, TauCeti.PDE.perpGrad2D f x =
      ∑ i : Fin 3,
        (edgeLength T i * ∫ t in (0 : ℝ)..1, f (edgeParam T i t)) •
          edgeUnitTangent T i := by
  have hcont : ContinuousOn (gradient f) T.closedSimplex := by
    refine (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp_continuousOn
      ?_
    exact (hf.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).mono hTU |>.congr fun x hx ↦
      (fderivWithin_of_isOpen hU (hTU hx)).symm
  have hint : IntegrableOn (gradient f) T.closedSimplex :=
    hcont.integrableOn_compact T.isCompact_closedSimplex
  have hrot : ∫ x in T.closedSimplex, TauCeti.PDE.perpGrad2D f x =
      EuclideanSpace.rotQuarterFinTwoₗᵢ (∫ x in T.closedSimplex, gradient f x) := by
    simpa [TauCeti.PDE.perpGrad2D_def] using
      EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap.integral_comp_comm hint
  rw [hrot, integral_gradient_closedSimplex T hU hTU hf, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, rotQuarterFinTwoₗᵢ_edgeOutwardNormal]

/-- **Planar triangle Divergence Theorem**: for any `C¹` vector field `F : ℝ² → ℝ²` on an open
neighborhood `U` of `T.closedSimplex`,
`∫_T div F = ∑ i, edgeLength T i * ∫_0^1 ⟪F (edgeParam T i t), edgeOutwardNormal T i⟫`. -/
theorem integral_pointwiseDiv_closedSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hTU : T.closedSimplex ⊆ U)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F U) :
    ∫ x in T.closedSimplex, TauCeti.PDE.pointwiseDiv F x =
      ∑ i : Fin 3,
        edgeLength T i *
          ∫ t in (0 : ℝ)..1, ⟪F (edgeParam T i t), edgeOutwardNormal T i⟫_ℝ := by
  have hdiv : ∀ x, TauCeti.PDE.pointwiseDiv F x =
      fderiv ℝ F x (EuclideanSpace.single 0 1) 0 +
        fderiv ℝ F x (EuclideanSpace.single 1 1) 1 := TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq F
  have hcont_j (j : Fin 2) :
      ContinuousOn (fun x ↦ fderiv ℝ F x (EuclideanSpace.single j 1) j) T.closedSimplex :=
    ((EuclideanSpace.proj j).continuous.comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single j 1)).continuous)).comp_continuousOn
      ((hF.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).mono hTU |>.congr fun x hx ↦
        (fderivWithin_of_isOpen hU (hTU hx)).symm)
  have hint_j (j : Fin 2) :
      IntegrableOn (fun x ↦ fderiv ℝ F x (EuclideanSpace.single j 1) j) T.closedSimplex :=
    (hcont_j j).integrableOn_compact T.isCompact_closedSimplex
  have hcoord (j : Fin 2) :
      ∫ x in T.closedSimplex, fderiv ℝ F x (EuclideanSpace.single j 1) j =
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (∫ x in T.closedSimplex, fderiv ℝ F x (EuclideanSpace.single j 1)) := by
    have hcont : ContinuousOn (fun x ↦ fderiv ℝ F x (EuclideanSpace.single j 1)) T.closedSimplex :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single j 1)).continuous.comp_continuousOn
        ((hF.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).mono hTU |>.congr fun x hx ↦
          (fderivWithin_of_isOpen hU (hTU hx)).symm)
    have hcomp := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).integral_comp_comm
      (hcont.integrableOn_compact (K := T.closedSimplex) (μ := volume) T.isCompact_closedSimplex)
    simpa using hcomp
  have hint_face : ∀ i : Fin 3,
      IntervalIntegrable (fun t ↦ F (edgeParam T i t)) volume 0 1 := fun i ↦
    (hF.continuousOn.comp (continuous_edgeParam T i).continuousOn
      fun t ht ↦ hTU (edgeParam_mem_closedSimplex T i ht)).intervalIntegrable_of_Icc zero_le_one
  rw [setIntegral_congr_fun T.measurableSet_closedSimplex fun x _ ↦ hdiv x,
    integral_add (hint_j 0) (hint_j 1), hcoord 0, hcoord 1,
    integral_fderiv_closedSimplex T hU hTU hF (EuclideanSpace.single 0 1),
    integral_fderiv_closedSimplex T hU hTU hF (EuclideanSpace.single 1 1),
    map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hproj (j : Fin 2) :
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (∫ t in (0 : ℝ)..1, F (edgeParam T i t)) =
      ∫ t in (0 : ℝ)..1, F (edgeParam T i t) j := by
    simpa using
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).intervalIntegral_comp_comm
        (hint_face i)).symm
  have hinner_edge :
      (fun t : ℝ ↦ ⟪F (edgeParam T i t), edgeOutwardNormal T i⟫_ℝ) =
        fun t ↦ (F (edgeParam T i t) 0) * edgeOutwardNormal T i 0 +
          (F (edgeParam T i t) 1) * edgeOutwardNormal T i 1 := by
    ext t; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hint_c (j : Fin 2) :
      IntervalIntegrable (fun t ↦ F (edgeParam T i t) j * edgeOutwardNormal T i j) volume 0 1 := by
    have hcont : ContinuousOn (fun t ↦ F (edgeParam T i t) j) (Set.Icc 0 1) :=
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp_continuousOn
        (hF.continuousOn.comp (continuous_edgeParam T i).continuousOn
          fun t ht ↦ hTU (edgeParam_mem_closedSimplex T i ht))
    exact (hcont.intervalIntegrable_of_Icc zero_le_one).mul_const _
  simp only [map_smul, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul,
    hproj 0, hproj 1, smul_eq_mul]
  rw [hinner_edge, intervalIntegral.integral_add (hint_c 0) (hint_c 1),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  ring

/-- **Planar triangle Stokes / scalar-curl theorem**: for any `C¹` vector field `F : ℝ² → ℝ²` on an
open neighborhood `U` of `T.closedSimplex`,
`∫_T curl₂D F = ∑ i, edgeLength T i * ∫_0^1 ⟪F (edgeParam T i t), edgeUnitTangent T i⟫`. -/
theorem integral_scalarCurl2D_closedSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hTU : T.closedSimplex ⊆ U)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F U) :
    ∫ x in T.closedSimplex, TauCeti.PDE.scalarCurl2D F x =
      ∑ i : Fin 3,
        edgeLength T i *
          ∫ t in (0 : ℝ)..1, ⟪F (edgeParam T i t), edgeUnitTangent T i⟫_ℝ := by
  have hG : ContDiffOn ℝ 1 (fun x ↦ EuclideanSpace.curl2Dₗᵢ (F x)) U :=
    EuclideanSpace.curl2Dₗᵢ.toContinuousLinearMap.contDiff.comp_contDiffOn hF
  have hdiv_eq : ∀ x ∈ T.closedSimplex,
      TauCeti.PDE.scalarCurl2D F x =
        TauCeti.PDE.pointwiseDiv (fun y ↦ EuclideanSpace.curl2Dₗᵢ (F y)) x := by
    intro x hx
    have hFAt : DifferentiableAt ℝ F x :=
      (hF.contDiffAt (hU.mem_nhds (hTU hx))).differentiableAt one_ne_zero
    have hfderiv : fderiv ℝ (fun y ↦ EuclideanSpace.curl2Dₗᵢ (F y)) x =
        EuclideanSpace.curl2Dₗᵢ.toContinuousLinearMap.comp (fderiv ℝ F x) :=
      (EuclideanSpace.curl2Dₗᵢ.toContinuousLinearMap.hasFDerivAt.comp x hFAt.hasFDerivAt).fderiv
    rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, TauCeti.PDE.scalarCurl2D_def, hfderiv]
    simp only [ContinuousLinearMap.comp_apply]
    change ((fderiv ℝ F x) (EuclideanSpace.single 0 1)).ofLp 1 -
        ((fderiv ℝ F x) (EuclideanSpace.single 1 1)).ofLp 0 =
      (EuclideanSpace.curl2Dₗᵢ ((fderiv ℝ F x) (EuclideanSpace.single 0 1))).ofLp 0 +
        (EuclideanSpace.curl2Dₗᵢ ((fderiv ℝ F x) (EuclideanSpace.single 1 1))).ofLp 1
    rw [EuclideanSpace.curl2Dₗᵢ_apply_zero, EuclideanSpace.curl2Dₗᵢ_apply_one]
    ring
  rw [setIntegral_congr_fun T.measurableSet_closedSimplex hdiv_eq,
    integral_pointwiseDiv_closedSimplex T hU hTU hG]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (edgeLength T i * ·) ?_
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [EuclideanSpace.inner_curl2Dₗᵢ_eq_inner_rotQuarterFinTwoₗᵢ,
    rotQuarterFinTwoₗᵢ_edgeOutwardNormal]

/-- **Planar triangle Stokes theorem written with `curl2Dₗᵢ (edgeOutwardNormal T i)`**:
`∫_T curl₂D F = - ∑ i, edgeLength T i *
  ∫_0^1 ⟪F (edgeParam T i t), curl2Dₗᵢ (edgeOutwardNormal T i)⟫`. -/
theorem integral_scalarCurl2D_closedSimplex_eq_neg_curl2Dₗᵢ
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hTU : T.closedSimplex ⊆ U)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F U) :
    ∫ x in T.closedSimplex, TauCeti.PDE.scalarCurl2D F x =
      -∑ i : Fin 3,
        edgeLength T i *
          ∫ t in (0 : ℝ)..1,
            ⟪F (edgeParam T i t), EuclideanSpace.curl2Dₗᵢ (edgeOutwardNormal T i)⟫_ℝ := by
  rw [integral_scalarCurl2D_closedSimplex T hU hTU hF, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [curl2Dₗᵢ_edgeOutwardNormal, inner_neg_right, intervalIntegral.integral_neg]
  ring

/-- **Scalar-vector gradient integration by parts on `T.closedSimplex`**: for `C¹` scalar `φ` and
vector `F`, `∫_T ⟪∇φ, F⟫ = ∑ i, |e_i| ∫_0^1 φ ⟪F, n_i⟫ - ∫_T φ · div F`. -/
theorem integral_inner_gradient_closedSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hTU : T.closedSimplex ⊆ U)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiffOn ℝ 1 φ U)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F U) :
    ∫ x in T.closedSimplex, ⟪gradient φ x, F x⟫_ℝ =
      (∑ i : Fin 3, edgeLength T i *
          ∫ t in (0 : ℝ)..1, φ (edgeParam T i t) * ⟪F (edgeParam T i t), edgeOutwardNormal T i⟫_ℝ) -
        ∫ x in T.closedSimplex, φ x * TauCeti.PDE.pointwiseDiv F x := by
  have hprod : ContDiffOn ℝ 1 (fun x ↦ φ x • F x) U := hφ.smul hF
  have hdiv_prod : ∀ x ∈ T.closedSimplex,
      TauCeti.PDE.pointwiseDiv (fun y ↦ φ y • F y) x =
        ⟪gradient φ x, F x⟫_ℝ + φ x * TauCeti.PDE.pointwiseDiv F x := by
    intro x hx
    have hφAt : DifferentiableAt ℝ φ x :=
      (hφ.contDiffAt (hU.mem_nhds (hTU hx))).differentiableAt one_ne_zero
    have hFAt : DifferentiableAt ℝ F x :=
      (hF.contDiffAt (hU.mem_nhds (hTU hx))).differentiableAt one_ne_zero
    have hfderiv : fderiv ℝ (fun y ↦ φ y • F y) x =
        φ x • fderiv ℝ F x + (fderiv ℝ φ x).smulRight (F x) :=
      (hφAt.hasFDerivAt.smul hFAt.hasFDerivAt).fderiv
    rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, hfderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hgrad_coord (j : Fin 2) :
        fderiv ℝ φ x (EuclideanSpace.single j 1) = gradient φ x j := by
      have h : ⟪gradient φ x, EuclideanSpace.single j 1⟫_ℝ =
          fderiv ℝ φ x (EuclideanSpace.single j 1) := by
        rw [gradient, InnerProductSpace.toDual_symm_apply]
      rw [← h, EuclideanSpace.inner_single_right]
      simp
    rw [hgrad_coord 0, hgrad_coord 1, PiLp.inner_apply, Fin.sum_univ_two,
      TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hcont1 : ContinuousOn (fun x ↦ ⟪gradient φ x, F x⟫_ℝ) T.closedSimplex := by
    refine ContinuousOn.inner ?_ (hF.continuousOn.mono hTU)
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp_continuousOn
      ((hφ.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).mono hTU |>.congr fun x hx ↦
        (fderivWithin_of_isOpen hU (hTU hx)).symm)
  have hcont2 : ContinuousOn (fun x ↦ φ x * TauCeti.PDE.pointwiseDiv F x) T.closedSimplex := by
    refine (hφ.continuousOn.mono hTU).mul ?_
    have hdivF : ∀ x ∈ T.closedSimplex, TauCeti.PDE.pointwiseDiv F x =
        fderiv ℝ F x (EuclideanSpace.single 0 1) 0 +
          fderiv ℝ F x (EuclideanSpace.single 1 1) 1 := fun x _ ↦
      TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq F x
    refine ContinuousOn.congr (f := fun x ↦
        fderiv ℝ F x (EuclideanSpace.single 0 1) 0 +
          fderiv ℝ F x (EuclideanSpace.single 1 1) 1) ?_ fun x hx ↦ hdivF x hx
    exact ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 1)).continuous)).comp_continuousOn
      ((hF.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).mono hTU |>.congr fun x hx ↦
        (fderivWithin_of_isOpen hU (hTU hx)).symm) |>.add
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace.single 1 1)).continuous)).comp_continuousOn
        ((hF.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).mono hTU |>.congr fun x hx ↦
          (fderivWithin_of_isOpen hU (hTU hx)).symm))
  have hint1 : IntegrableOn (fun x ↦ ⟪gradient φ x, F x⟫_ℝ) T.closedSimplex :=
    hcont1.integrableOn_compact T.isCompact_closedSimplex
  have hint2 : IntegrableOn (fun x ↦ φ x * TauCeti.PDE.pointwiseDiv F x) T.closedSimplex :=
    hcont2.integrableOn_compact T.isCompact_closedSimplex
  have htot := integral_pointwiseDiv_closedSimplex T hU hTU hprod
  rw [setIntegral_congr_fun T.measurableSet_closedSimplex hdiv_prod,
    integral_add hint1 hint2] at htot
  have hbdry : ∀ i : Fin 3, ∀ t : ℝ,
      ⟪φ (edgeParam T i t) • F (edgeParam T i t), edgeOutwardNormal T i⟫_ℝ =
        φ (edgeParam T i t) * ⟪F (edgeParam T i t), edgeOutwardNormal T i⟫_ℝ := fun i t ↦ by
    rw [inner_smul_left, conj_trivial]
  simp_rw [hbdry] at htot
  linarith

/-- **Perpendicular-gradient Stokes integration by parts on `T.closedSimplex`**: for `C¹` scalar
`φ` and vector `F`,
`∫_T ⟪∇^⊥ φ, F⟫ = ∑ i, |e_i| ∫_0^1 φ ⟪F, τ_i⟫ - ∫_T φ · curl₂D F`. -/
theorem integral_inner_perpGrad2D_closedSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hTU : T.closedSimplex ⊆ U)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiffOn ℝ 1 φ U)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F U) :
    ∫ x in T.closedSimplex, ⟪TauCeti.PDE.perpGrad2D φ x, F x⟫_ℝ =
      (∑ i : Fin 3, edgeLength T i *
          ∫ t in (0 : ℝ)..1, φ (edgeParam T i t) * ⟪F (edgeParam T i t), edgeUnitTangent T i⟫_ℝ) -
        ∫ x in T.closedSimplex, φ x * TauCeti.PDE.scalarCurl2D F x := by
  have hG : ContDiffOn ℝ 1 (fun x ↦ EuclideanSpace.curl2Dₗᵢ (F x)) U :=
    EuclideanSpace.curl2Dₗᵢ.toContinuousLinearMap.contDiff.comp_contDiffOn hF
  have hibp := integral_inner_gradient_closedSimplex T hU hTU hφ hG
  have hlhs : ∀ x ∈ T.closedSimplex,
      ⟪TauCeti.PDE.perpGrad2D φ x, F x⟫_ℝ =
        ⟪gradient φ x, EuclideanSpace.curl2Dₗᵢ (F x)⟫_ℝ := fun x _ ↦
    TauCeti.PDE.inner_perpGrad2D_eq_inner_gradient_curl2Dₗᵢ φ x (F x)
  have hrhs_curl : ∀ x ∈ T.closedSimplex,
      φ x * TauCeti.PDE.pointwiseDiv (fun y ↦ EuclideanSpace.curl2Dₗᵢ (F y)) x =
        φ x * TauCeti.PDE.scalarCurl2D F x := by
    intro x hx
    have hFAt : DifferentiableAt ℝ F x :=
      (hF.contDiffAt (hU.mem_nhds (hTU hx))).differentiableAt one_ne_zero
    have hfderiv : fderiv ℝ (fun y ↦ EuclideanSpace.curl2Dₗᵢ (F y)) x =
        EuclideanSpace.curl2Dₗᵢ.toContinuousLinearMap.comp (fderiv ℝ F x) :=
      (EuclideanSpace.curl2Dₗᵢ.toContinuousLinearMap.hasFDerivAt.comp x hFAt.hasFDerivAt).fderiv
    rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, TauCeti.PDE.scalarCurl2D_def, hfderiv]
    simp only [ContinuousLinearMap.comp_apply]
    change φ x * ((EuclideanSpace.curl2Dₗᵢ ((fderiv ℝ F x) (EuclideanSpace.single 0 1))).ofLp 0 +
        (EuclideanSpace.curl2Dₗᵢ ((fderiv ℝ F x) (EuclideanSpace.single 1 1))).ofLp 1) =
      φ x * (((fderiv ℝ F x) (EuclideanSpace.single 0 1)).ofLp 1 -
        ((fderiv ℝ F x) (EuclideanSpace.single 1 1)).ofLp 0)
    rw [EuclideanSpace.curl2Dₗᵢ_apply_zero, EuclideanSpace.curl2Dₗᵢ_apply_one]
    ring
  rw [setIntegral_congr_fun T.measurableSet_closedSimplex hlhs, hibp,
    setIntegral_congr_fun T.measurableSet_closedSimplex hrhs_curl]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (edgeLength T i * ·) ?_
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [EuclideanSpace.inner_curl2Dₗᵢ_eq_inner_rotQuarterFinTwoₗᵢ,
    rotQuarterFinTwoₗᵢ_edgeOutwardNormal]

/-- **Perpendicular-gradient vs gradient exact boundary identity (Schwarz symmetry)**: for `φ ∈ C¹`
and `p ∈ C²` on an open neighborhood `U` of `T.closedSimplex`,
`∫_T ⟪∇^⊥ φ, ∇p⟫ = ∑ i, |e_i| ∫_0^1 φ ⟪∇p, τ_i⟫` (zero interior residual since `curl₂D(∇p) = 0`). -/
theorem integral_inner_perpGrad2D_gradient_closedSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hTU : T.closedSimplex ⊆ U)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiffOn ℝ 1 φ U)
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} (hp : ContDiffOn ℝ 2 p U) :
    ∫ x in T.closedSimplex, ⟪TauCeti.PDE.perpGrad2D φ x, gradient p x⟫_ℝ =
      ∑ i : Fin 3, edgeLength T i *
        ∫ t in (0 : ℝ)..1,
          φ (edgeParam T i t) * ⟪gradient p (edgeParam T i t), edgeUnitTangent T i⟫_ℝ := by
  have hgp : ContDiffOn ℝ 1 (gradient p) U := by
    have hfw : ContDiffOn ℝ 1 (fderivWithin ℝ p U) U :=
      hp.fderivWithin hU.uniqueDiffOn (by norm_num)
    let Jdual := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap
    have hdual : ContDiffOn ℝ 1 (fun x ↦ Jdual (fderivWithin ℝ p U x)) U :=
      Jdual.contDiff.comp_contDiffOn hfw
    refine hdual.congr fun x hx ↦ ?_
    rw [gradient, fderivWithin_of_isOpen hU hx]
    rfl
  have hcurl : ∀ x ∈ T.closedSimplex, TauCeti.PDE.scalarCurl2D (gradient p) x = 0 := by
    intro x hx
    have hpAt : ContDiffAt ℝ 2 p x := hp.contDiffAt (hU.mem_nhds (hTU hx))
    have hsymm := hpAt.isSymmSndFDerivAt (by norm_num)
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    have hD : DifferentiableAt ℝ (fderiv ℝ p) x :=
      (hpAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hderiv (i j : Fin 2) :
        fderiv ℝ (gradient p) x (EuclideanSpace.single i 1) j =
          fderiv ℝ (fderiv ℝ p) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      let Jdual : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap
      let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp Jdual
      have hL : ∀ f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)),
          L f = f (EuclideanSpace.single j 1) := fun f ↦ by
        change (Jdual f) j = f (EuclideanSpace.single j 1)
        have hev : ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f,
            EuclideanSpace.single j 1⟫_ℝ = f (EuclideanSpace.single j 1) := by
          rw [InnerProductSpace.toDual_symm_apply]
        rw [EuclideanSpace.inner_single_right] at hev
        simpa [Jdual] using hev
      have hfd1 := (L.hasFDerivAt.comp x hD.hasFDerivAt).fderiv
      have hfd2 := ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp x
        ((hgp.contDiffAt (hU.mem_nhds (hTU hx))).differentiableAt
          one_ne_zero).hasFDerivAt).fderiv
      have hcomp_eq : (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∘ gradient p =
          L ∘ fderiv ℝ p := rfl
      have heq := congrArg (fun ψ ↦ ψ (EuclideanSpace.single i 1))
        ((hfd2.symm.trans (congrArg (fderiv ℝ · x) hcomp_eq)).trans hfd1)
      simpa [ContinuousLinearMap.comp_apply, hL] using heq
    rw [TauCeti.PDE.scalarCurl2D_def, hderiv 0 1, hderiv 1 0, hsymm, sub_self]
  rw [integral_inner_perpGrad2D_closedSimplex T hU hTU hφ hgp,
    setIntegral_congr_fun T.measurableSet_closedSimplex fun x hx ↦
      by rw [hcurl x hx, mul_zero],
    integral_zero, sub_zero]

end TriangleStokes

/-! ### 3. Bubble-Weighted Polynomial Positive Definiteness and Inner Product Space -/

section BubbleInnerProduct

private lemma integrableOn_triBubble_mul_of_continuousOn
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f T.closedSimplex) :
    IntegrableOn (fun x ↦ triBubble T x * f x) T.closedSimplex :=
  ((continuous_barycentricMonomial T (fun _ ↦ 1)).continuousOn.congr fun x _ ↦
    triBubble_eq_barycentricMonomial T x).mul hf |>.integrableOn_compact
    T.isCompact_closedSimplex

private lemma continuous_of_mem_polyFunSubmodule {k : ℕ}
    {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k) : Continuous q :=
  (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq).1.continuous

/-- **Bubble-weighted polynomial positive definiteness**: if
`q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m` satisfies
`∫_T (λ₀ λ₁ λ₂) q(x)^2 = 0`, then `q = 0` everywhere on `ℝ²`. -/
theorem eq_zero_of_integral_triBubble_mul_sq_eq_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {m : ℕ}
    {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m)
    (hint0 : ∫ x in T.closedSimplex,
      (barycentricCoord T 0 x * barycentricCoord T 1 x * barycentricCoord T 2 x) *
        (q x) ^ 2 = 0) : q = 0 := by
  have hcont : Continuous (fun x ↦ triBubble T x * (q x) ^ 2) := by
    have hq_cont := continuous_of_mem_polyFunSubmodule hq
    have hb_cont : Continuous (triBubble T) := by
      rw [show triBubble T = barycentricMonomial T (fun _ ↦ 1) from
        funext (triBubble_eq_barycentricMonomial T)]
      exact continuous_barycentricMonomial T (fun _ ↦ 1)
    exact hb_cont.mul (hq_cont.pow 2)
  have hnonneg : 0 ≤ᵐ[volume.restrict T.closedSimplex] fun x ↦ triBubble T x * (q x) ^ 2 := by
    filter_upwards [ae_restrict_mem T.measurableSet_closedSimplex] with x hx
    exact mul_nonneg (triBubble_nonneg_of_mem_closedSimplex hx) (sq_nonneg _)
  have hae : (fun x ↦ triBubble T x * (q x) ^ 2) =ᵐ[volume.restrict T.closedSimplex] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hnonneg
      (hcont.continuousOn.integrableOn_compact T.isCompact_closedSimplex)).mp hint0
  have hzero_open : ∀ x ∈ T.openSimplex, q x = 0 := by
    intro x hx
    have hprod_zero : triBubble T x * (q x) ^ 2 = 0 := by
      by_contra hne
      have hopen : IsOpen {y ∈ T.openSimplex | triBubble T y * (q y) ^ 2 ≠ 0} :=
        T.isOpen_openSimplex.inter (isOpen_ne_fun hcont continuous_const)
      have hx_mem : x ∈ {y ∈ T.openSimplex | triBubble T y * (q y) ^ 2 ≠ 0} := ⟨hx, hne⟩
      have hpos_meas : 0 < volume {y ∈ T.openSimplex | triBubble T y * (q y) ^ 2 ≠ 0} :=
        hopen.measure_pos volume ⟨x, hx_mem⟩
      have hnull : volume {y ∈ T.openSimplex | triBubble T y * (q y) ^ 2 ≠ 0} = 0 := by
        have hsub : {y ∈ T.openSimplex | triBubble T y * (q y) ^ 2 ≠ 0} ⊆
            {y | triBubble T y * (q y) ^ 2 ≠ 0} ∩ T.closedSimplex :=
          fun y ⟨hyo, hyne⟩ ↦ ⟨hyne, T.openSimplex_subset_closedSimplex hyo⟩
        have hmeas_ne : MeasurableSet {y | triBubble T y * (q y) ^ 2 ≠ 0} :=
          (isOpen_ne_fun hcont continuous_const).measurableSet
        have hae' : volume ({y | triBubble T y * (q y) ^ 2 ≠ 0} ∩ T.closedSimplex) = 0 := by
          rw [← Measure.restrict_apply hmeas_ne]
          exact ae_iff.mp hae
        exact measure_mono_null hsub hae'
      exact hpos_meas.ne' hnull
    have hbpos : 0 < triBubble T x := triBubble_pos_of_mem_openSimplex hx
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod_zero).resolve_left hbpos.ne')
  have hInt : (interior T.openSimplex).Nonempty := by
    rw [T.isOpen_openSimplex.interior_eq]
    exact T.openSimplex_nonempty
  exact polyFunSubmodule_eq_zero_of_eqOn_zero hInt hq hzero_open

/-- Strict positivity of the bubble-weighted $L^2(T)$ integral for any nonzero polynomial
`q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m`. -/
theorem integral_triBubble_mul_sq_pos_of_ne_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {m : ℕ}
    {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m) (hq_ne : q ≠ 0) :
    0 < ∫ x in T.closedSimplex, triBubble T x * (q x) ^ 2 := by
  have hnonneg : 0 ≤ ∫ x in T.closedSimplex, triBubble T x * (q x) ^ 2 :=
    setIntegral_nonneg T.measurableSet_closedSimplex fun x hx ↦
      mul_nonneg (triBubble_nonneg_of_mem_closedSimplex hx) (sq_nonneg _)
  refine lt_of_le_of_ne hnonneg fun heq ↦ hq_ne ?_
  exact eq_zero_of_integral_triBubble_mul_sq_eq_zero T hq heq.symm

/-- The bubble-weighted $L^2(T)$ bilinear form
`(p, q) ↦ ∫_T (λ₀ λ₁ λ₂) p q` on `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m`. -/
noncomputable def bubbleL2Bilin (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : ℕ) :
    LinearMap.BilinForm ℝ (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m) :=
  LinearMap.mk₂ ℝ
    (fun p q ↦ ∫ x in T.closedSimplex, triBubble T x * (p.1 x * q.1 x))
    (fun p₁ p₂ q ↦ by
      have hfun : (fun x ↦ triBubble T x * ((p₁ + p₂).1 x * q.1 x)) =
          fun x ↦ triBubble T x * (p₁.1 x * q.1 x) + triBubble T x * (p₂.1 x * q.1 x) := by
        ext x
        change triBubble T x * ((p₁.1 x + p₂.1 x) * q.1 x) = _
        ring
      rw [hfun]
      exact integral_add
        (integrableOn_triBubble_mul_of_continuousOn T
          ((continuous_of_mem_polyFunSubmodule p₁.2).mul
            (continuous_of_mem_polyFunSubmodule q.2)).continuousOn)
        (integrableOn_triBubble_mul_of_continuousOn T
          ((continuous_of_mem_polyFunSubmodule p₂.2).mul
            (continuous_of_mem_polyFunSubmodule q.2)).continuousOn))
    (fun c p q ↦ by
      have hfun : (fun x ↦ triBubble T x * ((c • p).1 x * q.1 x)) =
          fun x ↦ c * (triBubble T x * (p.1 x * q.1 x)) := by
        ext x
        change triBubble T x * ((c * p.1 x) * q.1 x) = _
        ring
      rw [hfun, integral_const_mul]; rfl)
    (fun p q₁ q₂ ↦ by
      have hfun : (fun x ↦ triBubble T x * (p.1 x * (q₁ + q₂).1 x)) =
          fun x ↦ triBubble T x * (p.1 x * q₁.1 x) + triBubble T x * (p.1 x * q₂.1 x) := by
        ext x
        change triBubble T x * (p.1 x * (q₁.1 x + q₂.1 x)) = _
        ring
      rw [hfun]
      exact integral_add
        (integrableOn_triBubble_mul_of_continuousOn T
          ((continuous_of_mem_polyFunSubmodule p.2).mul
            (continuous_of_mem_polyFunSubmodule q₁.2)).continuousOn)
        (integrableOn_triBubble_mul_of_continuousOn T
          ((continuous_of_mem_polyFunSubmodule p.2).mul
            (continuous_of_mem_polyFunSubmodule q₂.2)).continuousOn))
    (fun c p q ↦ by
      have hfun : (fun x ↦ triBubble T x * (p.1 x * (c • q).1 x)) =
          fun x ↦ c * (triBubble T x * (p.1 x * q.1 x)) := by
        ext x
        change triBubble T x * (p.1 x * (c * q.1 x)) = _
        ring
      rw [hfun, integral_const_mul]; rfl)

theorem bubbleL2Bilin_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : ℕ)
    (p q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m) :
    bubbleL2Bilin T m p q = ∫ x in T.closedSimplex, triBubble T x * (p.1 x * q.1 x) := rfl

theorem bubbleL2Bilin_symm (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : ℕ)
    (p q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m) :
    bubbleL2Bilin T m p q = bubbleL2Bilin T m q p := by
  rw [bubbleL2Bilin_apply, bubbleL2Bilin_apply]
  refine setIntegral_congr_fun T.measurableSet_closedSimplex fun x _ ↦ ?_
  rw [mul_comm (p.1 x) (q.1 x)]

theorem bubbleL2Bilin_self_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : ℕ)
    {p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m} (hp : p ≠ 0) :
    0 < bubbleL2Bilin T m p p := by
  rw [bubbleL2Bilin_apply]
  have hfun : (fun x ↦ triBubble T x * (p.1 x * p.1 x)) =
      fun x ↦ triBubble T x * (p.1 x) ^ 2 := by ext x; ring
  rw [hfun]
  exact integral_triBubble_mul_sq_pos_of_ne_zero T p.2 fun h0 ↦ hp (Subtype.ext h0)

/-- The bubble-weighted Gram matrix `(i, j) ↦ ∫_T (λ₀ λ₁ λ₂) (ψ i) (ψ j)` of a polynomial family
`ψ : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m`. -/
noncomputable def bubbleGramMatrix {ι : Type*}
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {m : ℕ}
    (ψ : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ bubbleL2Bilin T m (ψ i) (ψ j)

theorem bubbleGramMatrix_apply {ι : Type*}
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {m : ℕ}
    (ψ : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m) (i j : ι) :
    bubbleGramMatrix T ψ i j = ∫ x in T.closedSimplex, triBubble T x * ((ψ i).1 x * (ψ j).1 x) :=
  rfl

/-- Symmetry of `bubbleGramMatrix`. -/
theorem isSymm_bubbleGramMatrix {ι : Type*}
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {m : ℕ}
    (ψ : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m) :
    (bubbleGramMatrix T ψ).IsSymm := by
  ext i j; exact bubbleL2Bilin_symm T m (ψ j) (ψ i)

/-- **Positive definiteness of `bubbleGramMatrix`** for any linearly independent polynomial family
`ψ : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m`. -/
theorem posDef_bubbleGramMatrix {ι : Type*} [Finite ι]
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {m : ℕ}
    {ψ : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m}
    (hψ : LinearIndependent ℝ ψ) :
    (bubbleGramMatrix T ψ).PosDef := by
  let _ := Fintype.ofFinite ι
  have hherm : (bubbleGramMatrix T ψ).IsHermitian := isSymm_bubbleGramMatrix T ψ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm ?_
  intro x hx
  let p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m := ∑ i : ι, x i • ψ i
  have hp_ne : p ≠ 0 := by
    intro h0
    have hl := Fintype.linearIndependent_iff.mp hψ x h0
    exact hx (funext hl)
  have hquad : star x ⬝ᵥ (bubbleGramMatrix T ψ *ᵥ x) = bubbleL2Bilin T m p p := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, bubbleGramMatrix_apply]
    change ∑ i : ι, x i * ∑ j : ι, bubbleL2Bilin T m (ψ i) (ψ j) * x j =
      bubbleL2Bilin T m (∑ i : ι, x i • ψ i) (∑ j : ι, x j • ψ j)
    rw [map_sum]
    conv_rhs =>
      arg 2; ext j
      rw [map_smul, smul_eq_mul, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad]
  exact bubbleL2Bilin_self_pos T m hp_ne

/-- Type synonym for `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m` equipped with the
bubble-weighted $L^2(T)$ inner product `(p, q) ↦ ∫_T (λ₀ λ₁ λ₂) p q`. -/
structure BubblePolySpace (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : ℕ) where
  /-- Underlying polynomial function in `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m`. -/
  val : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m

namespace BubblePolySpace

variable {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {m : ℕ}

@[ext]
theorem ext {p q : BubblePolySpace T m} (h : p.val = q.val) : p = q := by
  cases p; cases q; simp_all

noncomputable instance : Zero (BubblePolySpace T m) := ⟨⟨0⟩⟩

noncomputable instance : Add (BubblePolySpace T m) := ⟨fun p q ↦ ⟨p.val + q.val⟩⟩

noncomputable instance : Neg (BubblePolySpace T m) := ⟨fun p ↦ ⟨-p.val⟩⟩

noncomputable instance : Sub (BubblePolySpace T m) := ⟨fun p q ↦ ⟨p.val - q.val⟩⟩

noncomputable instance : SMul ℝ (BubblePolySpace T m) := ⟨fun c p ↦ ⟨c • p.val⟩⟩

noncomputable instance : AddCommGroup (BubblePolySpace T m) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance : Module ℝ (BubblePolySpace T m) where
  one_smul a := ext (one_smul ℝ a.val)
  mul_smul c₁ c₂ a := ext (mul_smul c₁ c₂ a.val)
  smul_zero c := ext (smul_zero c)
  smul_add c a b := ext (smul_add c a.val b.val)
  add_smul c₁ c₂ a := ext (add_smul c₁ c₂ a.val)
  zero_smul a := ext (zero_smul ℝ a.val)

noncomputable instance : Inner ℝ (BubblePolySpace T m) :=
  ⟨fun p q ↦ bubbleL2Bilin T m p.val q.val⟩

/-- Core inner product space structure induced by `bubbleL2Bilin` on `BubblePolySpace T m`. -/
@[instance_reducible]
noncomputable def bubbleCore (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : ℕ) :
    InnerProductSpace.Core ℝ (BubblePolySpace T m) where
  inner p q := bubbleL2Bilin T m p.val q.val
  conj_inner_symm p q := by
    change bubbleL2Bilin T m q.val p.val = bubbleL2Bilin T m p.val q.val
    exact bubbleL2Bilin_symm T m q.val p.val
  re_inner_nonneg p := by
    change 0 ≤ bubbleL2Bilin T m p.val p.val
    by_cases hp : p.val = 0
    · simp [hp]
    · exact (bubbleL2Bilin_self_pos T m hp).le
  definite p hp := by
    by_contra hp_ne
    have hval : p.val ≠ 0 := fun h0 ↦ hp_ne (ext h0)
    exact (bubbleL2Bilin_self_pos T m hval).ne' hp
  add_left p q r := by
    change bubbleL2Bilin T m (p.val + q.val) r.val =
      bubbleL2Bilin T m p.val r.val + bubbleL2Bilin T m q.val r.val
    rw [map_add, LinearMap.add_apply]
  smul_left p q r := by
    change bubbleL2Bilin T m (r • p.val) q.val = r * bubbleL2Bilin T m p.val q.val
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

noncomputable instance : NormedAddCommGroup (BubblePolySpace T m) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (BubblePolySpace T m) _ _ _ (bubbleCore T m)

noncomputable instance : InnerProductSpace ℝ (BubblePolySpace T m) :=
  @InnerProductSpace.ofCore ℝ (BubblePolySpace T m) _ _ _
    (bubbleCore T m).toCore

@[simp]
theorem inner_apply (p q : BubblePolySpace T m) :
    ⟪p, q⟫_ℝ = ∫ x in T.closedSimplex, triBubble T x * (p.val.1 x * q.val.1 x) := rfl

end BubblePolySpace

end BubbleInnerProduct

/-! ### 4. Concrete Positive and Negative Witnesses -/

section ConcreteWitnesses

/-- **Orientation non-vacuity and non-tautology witness**: `Affine.Simplex.stdEuclideanSimplex 2`
has positive orientation (`triOrientation = 1`, `triSignedArea = 1/2`), while
`Affine.Simplex.reflectedStdSimplexTwo` has negative orientation (`triOrientation = -1`,
`triSignedArea = -1/2`), with both sharing `triArea = 1/2`. -/
theorem exists_isPositivelyOriented_and_not_triangle :
    (∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      T.IsPositivelyOriented ∧ triSignedArea T = 1 / 2 ∧ triArea T = 1 / 2 ∧
        triOrientation T = 1) ∧
    (∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      ¬ T.IsPositivelyOriented ∧ triSignedArea T = -(1 / 2) ∧ triArea T = 1 / 2 ∧
        triOrientation T = -1) := by
  refine ⟨⟨Affine.Simplex.stdEuclideanSimplex 2,
      Affine.Simplex.isPositivelyOriented_stdEuclideanSimplex 2, ?_, ?_, ?_⟩,
    ⟨Affine.Simplex.reflectedStdSimplexTwo,
      Affine.Simplex.not_isPositivelyOriented_reflectedStdSimplexTwo, ?_, ?_, ?_⟩⟩
  · rw [triSignedArea_def, Affine.Simplex.orientationDet_stdEuclideanSimplex]
  · rw [triArea_eq_abs_triSignedArea, triSignedArea_def,
      Affine.Simplex.orientationDet_stdEuclideanSimplex]
    norm_num
  · exact triOrientation_of_isPositivelyOriented
      (Affine.Simplex.isPositivelyOriented_stdEuclideanSimplex 2)
  · rw [triSignedArea_def, Affine.Simplex.orientationDet_reflectedStdSimplexTwo]; ring
  · rw [triArea_eq_abs_triSignedArea, triSignedArea_def,
      Affine.Simplex.orientationDet_reflectedStdSimplexTwo]
    norm_num
  · exact triOrientation_of_not_isPositivelyOriented
      Affine.Simplex.not_isPositivelyOriented_reflectedStdSimplexTwo

/-- **Stokes circulation witness on `refTriangle2D`**: for the solid-body rotation vector field
`F(x₀, x₁) = (-x₁, x₀)`, `scalarCurl2D F = 2` everywhere, so both sides of
`integral_scalarCurl2D_closedSimplex` equal `1` (`2 * triArea refTriangle2D = 1`). -/
theorem exists_stokes_nonzero_circulation_refTriangle2D :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.rotQuarterFinTwoₗᵢ
    ∫ x in refTriangle2D.closedSimplex, TauCeti.PDE.scalarCurl2D F x = 1 ∧
      ∑ i : Fin 3, edgeLength refTriangle2D i *
        ∫ t in (0 : ℝ)..1, ⟪F (edgeParam refTriangle2D i t), edgeUnitTangent refTriangle2D i⟫_ℝ =
          1 := by
  dsimp only
  have hcurl : ∀ x, TauCeti.PDE.scalarCurl2D EuclideanSpace.rotQuarterFinTwoₗᵢ x = 2 :=
    TauCeti.PDE.scalarCurl2D_rotQuarterFinTwoₗᵢ
  have harea : triArea refTriangle2D = 1 / 2 := by
    rw [triArea_eq_abs_triSignedArea, triSignedArea_eq_coords]
    norm_num
  have hlhs : ∫ x in refTriangle2D.closedSimplex,
      TauCeti.PDE.scalarCurl2D EuclideanSpace.rotQuarterFinTwoₗᵢ x = 1 := by
    simp_rw [hcurl, setIntegral_const, smul_eq_mul, ← triArea_def, harea]
    norm_num
  have hrhs := (integral_scalarCurl2D_closedSimplex refTriangle2D isOpen_univ
    (Set.subset_univ _)
    EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap.contDiff.contDiffOn).symm.trans hlhs
  exact ⟨hlhs, hrhs⟩

/-- **Sharpness witness for polynomial hypothesis**: on `Affine.Simplex.stdEuclideanSimplex 2`,
the non-polynomial continuous function `q(x) = max 0 (-x₀)` vanishes on the entire triangle
(so its bubble-weighted $L^2$ integral is zero), yet `q ≠ 0` globally because `q(-1, 0) = 1`. -/
theorem exists_not_poly_integral_triBubble_mul_sq_eq_zero :
    ∃ q : EuclideanSpace ℝ (Fin 2) → ℝ,
      Continuous q ∧
      (∫ x in (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex,
        triBubble (Affine.Simplex.stdEuclideanSimplex 2) x * (q x) ^ 2 = 0) ∧
      q ≠ 0 := by
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ max 0 (-x 0)
  refine ⟨q, continuous_const.max (continuous_neg.comp (EuclideanSpace.proj 0).continuous), ?_,
    fun h0 ↦ ?_⟩
  · have hzero : ∀ x ∈ (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex,
        triBubble (Affine.Simplex.stdEuclideanSimplex 2) x * (q x) ^ 2 = 0 := by
      intro x hx
      rw [Affine.Simplex.stdEuclideanSimplex_closedSimplex, TauCeti.mem_fullSimplex_iff] at hx
      have hx0 : 0 ≤ x 0 := hx.1 0
      have hqx : q x = 0 := max_eq_left (by linarith)
      simp [hqx]
    rw [setIntegral_congr_fun (Affine.Simplex.stdEuclideanSimplex 2).measurableSet_closedSimplex
      hzero, integral_zero]
  · have hval := congrFun h0 (EuclideanSpace.single 0 (-1 : ℝ))
    simp [q] at hval

end ConcreteWitnesses

end FiniteElement
