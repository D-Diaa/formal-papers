module

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevLobatto
public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Clenshaw--Curtis Quadrature Weights and Spectral Galerkin Operators

Clenshaw--Curtis nodal quadrature weights on the Chebyshev--Gauss--Lobatto (CGL) grid
`Polynomial.Chebyshev.cglNode (n + 1)` and Spectral Galerkin with Numerical Integration (G--NI)
operators on `Fin (n + 1)`:

1. **Clenshaw--Curtis nodal weights (`Polynomial.Chebyshev.clenshawCurtisWeight`)**: defined via
   `clenshawCurtisQuadrature n` on cardinal Lagrange basis polynomials of `cglNode (n + 1)`, with
   integral representation `clenshawCurtisWeight_eq_integral_lagrangeBasis`, quadrature bridge
   `clenshawCurtisQuadrature_eq_sum_clenshawCurtisWeight` via
   `clenshawCurtisNode n j.rev = cglNode (n + 1) j`, degree-`n` exactness
   `sum_clenshawCurtisWeight_mul_eval_poly`, uniqueness `clenshawCurtisWeight_unique`, and
   reflection symmetry `clenshawCurtisWeight_symm`.
2. **Discrete Chebyshev orthogonality, Fejér cosine series, and positivity**: discrete
   trapezoidal cosine orthogonality `cgl_discrete_chebyshev_orthogonality`, Fejér cosine series
   `clenshawCurtisWeight_eq_cosine_sum` via `∫_{-1}^1 T_{2k}(x) dx = 2 / (1 - 4k^2)`, and strict
   positivity `clenshawCurtisWeight_pos` (`1 ≤ n`).
3. **Spectral G--NI discrete operators**: diagonal mass matrix `galerkinMassMatrix n`, weighted
   stiffness matrix `galerkinStiffnessMatrix n c := Dᵀ * diag(c * w) * D`, and biharmonic matrix
   `galerkinBiharmonicMatrix n := (D ^ 2)ᵀ * diag(w) * (D ^ 2)`, with symmetry (`IsSymm`),
   bilinear/quadratic form identities, positive definiteness of `galerkinMassMatrix n` (`1 ≤ n`),
   and positive semidefiniteness of `galerkinStiffnessMatrix n c` (`0 ≤ c`) and
   `galerkinBiharmonicMatrix n` (`1 ≤ n`).
4. **Exact G--NI variational equivalence**: nodal derivative evaluation for Lagrange interpolants
   `p = ∑ j, v j • Lagrange.basis Finset.univ (cglNode (n + 1)) j`, bilinear-form equivalences,
   and variational problem equivalences over `Polynomial.degreeLE ℝ n`.
5. **Non-vacuity and non-symmetry sharpness witnesses**: Simpson weights `(1/3, 4/3, 1/3)` and
   non-symmetry of `D` and `D ^ 2` on `cglNode 3` (`n = 2`), nilpotency `D ^ (n + 1) = 0`
   (`D ^ 4 = 0` at `n = 2`), and the minimal `n = 4` (`cglNode 5`) quartic non-symmetry witness
   for `D ^ 4` and `M * D ^ 4` contrasting with `(galerkinBiharmonicMatrix 4).IsSymm`.

## Main declarations

* `clenshawCurtisWeight`, `clenshawCurtisWeight_def`,
  `clenshawCurtisWeight_eq_integral_lagrangeBasis`, `clenshawCurtisNode_rev_eq_cglNode`,
  `clenshawCurtisQuadrature_eq_sum_clenshawCurtisWeight`,
  `sum_clenshawCurtisWeight_mul_eval_poly`, `sum_clenshawCurtisWeight`,
  `clenshawCurtisWeight_unique`, `clenshawCurtisWeight_symm`.
* `integral_eval_T_two_mul`, `cgl_trapezoidal_cos_sum`, `cgl_discrete_chebyshev_orthogonality`,
  `clenshawCurtisWeight_eq_cosine_sum`, `clenshawCurtisWeight_pos`, `clenshawCurtisWeight_nonneg`.
* `galerkinMassMatrix`, `galerkinMassMatrix_isSymm`, `dotProduct_mulVec_galerkinMassMatrix`,
  `dotProduct_mulVec_galerkinMassMatrix_self`, `galerkinMassMatrix_posDef`,
  `galerkinStiffnessMatrix`, `galerkinStiffnessMatrix_isSymm`,
  `dotProduct_mulVec_galerkinStiffnessMatrix`, `dotProduct_mulVec_galerkinStiffnessMatrix_self`,
  `galerkinStiffnessMatrix_posSemidef`, `galerkinBiharmonicMatrix`,
  `galerkinBiharmonicMatrix_isSymm`, `dotProduct_mulVec_galerkinBiharmonicMatrix`,
  `dotProduct_mulVec_galerkinBiharmonicMatrix_self`, `galerkinBiharmonicMatrix_posSemidef`.
* `eval_lagrangeInterpolate_cglNode`, `eval_derivative_lagrangeInterpolate_cglNode`,
  `eval_iterate_derivative_two_lagrangeInterpolate_cglNode`,
  `collocationDiffMatrix_cglNode_pow_succ_eq_zero`, `galerkinMassMatrix_bilinear_eq_sum`,
  `galerkinStiffnessMatrix_bilinear_eq_sum`, `galerkinBiharmonicMatrix_bilinear_eq_sum`,
  `galerkinStiffnessMatrix_mulVec_eq_iff_variational`,
  `galerkinBiharmonicMatrix_mulVec_eq_iff_variational`,
  `galerkinHelmholtz_mulVec_eq_iff_variational`.
* `cgl_three_clenshawCurtisWeight_witness`, `cgl_three_collocationDiffMatrix_not_isSymm`,
  `cgl_three_collocationDiffMatrix_sq_not_isSymm`, `cgl_three_biharmonic_sharpness_witness`,
  `cgl_five_collocationDiffMatrix_pow_four_not_isSymm`.
-/

public section

open scoped Polynomial Matrix

namespace Polynomial.Chebyshev

open Polynomial

/-! ### Section 1: Clenshaw--Curtis Quadrature Weights, Exactness, and Symmetry -/

/-- For every `n : ℕ`, `cglNode (n + 1) : Fin (n + 1) → ℝ` is injective. -/
theorem injective_cglNode_succ (n : ℕ) : Function.Injective (cglNode (n + 1)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · intro a b _; exact Fin.ext (by omega)
  · exact injective_cglNode (by omega)

/-- Every cardinal Lagrange basis polynomial on `cglNode (n + 1)` belongs to
`Polynomial.degreeLE ℝ n`. -/
theorem lagrangeBasis_cglNode_mem_degreeLE (n : ℕ) (j : Fin (n + 1)) :
    Lagrange.basis Finset.univ (cglNode (n + 1)) j ∈ Polynomial.degreeLE ℝ n := by
  rw [Polynomial.mem_degreeLE, Lagrange.basis]
  calc (∏ i ∈ Finset.univ.erase j,
        Lagrange.basisDivisor (cglNode (n + 1) j) (cglNode (n + 1) i)).degree
      ≤ ∑ i ∈ Finset.univ.erase j,
          (Lagrange.basisDivisor (cglNode (n + 1) j) (cglNode (n + 1) i)).degree :=
        Polynomial.degree_prod_le _ _
    _ ≤ ∑ _i ∈ Finset.univ.erase j, (1 : WithBot ℕ) := Finset.sum_le_sum fun i _ ↦ by
        rw [Lagrange.basisDivisor]
        exact (Polynomial.degree_mul_le _ _).trans
          ((add_le_add Polynomial.degree_C_le (Polynomial.degree_X_sub_C_le _)).trans
            (zero_add 1).le)
    _ = (n : WithBot ℕ) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]

/-- Reversed-index identification between `clenshawCurtisNode n` and `cglNode (n + 1)` for
`1 ≤ n`: `clenshawCurtisNode n j.rev = cglNode (n + 1) j`. -/
theorem clenshawCurtisNode_rev_eq_cglNode {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    clenshawCurtisNode n j.rev = cglNode (n + 1) j := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrev : ((j.rev : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by
    rw [Fin.val_rev, show n + 1 - (j.val + 1) = n - j.val by omega,
      Nat.cast_sub (Nat.le_of_lt_succ j.isLt)]
  have hang : ((j.rev : ℕ) : ℝ) * Real.pi / (n : ℝ) =
      Real.pi - (j : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) * Real.pi := by
    rw [hrev, show (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) by push_cast; ring,
      sub_mul, sub_div, mul_div_cancel_left₀ _ hn0]; ring
  rw [clenshawCurtisNode_eq_cos, cglNode_of_two_le (by omega), hang, Real.cos_pi_sub]

/-- The `j`-th Clenshaw--Curtis nodal quadrature weight on `cglNode (n + 1)`, defined via
`clenshawCurtisQuadrature n` applied to the `j`-th cardinal Lagrange basis polynomial. -/
noncomputable def clenshawCurtisWeight (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  clenshawCurtisQuadrature n
    ((Lagrange.basis Finset.univ (cglNode (n + 1)) j).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))

/-- Definitional unfolding of `Polynomial.Chebyshev.clenshawCurtisWeight`. -/
theorem clenshawCurtisWeight_def (n : ℕ) (j : Fin (n + 1)) :
    clenshawCurtisWeight n j = clenshawCurtisQuadrature n
      ((Lagrange.basis Finset.univ (cglNode (n + 1)) j).toContinuousMapOn
        (Set.Icc (-1 : ℝ) 1)) := by rfl

/-- Integral representation of `Polynomial.Chebyshev.clenshawCurtisWeight` as the `[-1, 1]`
integral of the `j`-th cardinal Lagrange basis polynomial on `cglNode (n + 1)`. -/
theorem clenshawCurtisWeight_eq_integral_lagrangeBasis (n : ℕ) (j : Fin (n + 1)) :
    clenshawCurtisWeight n j =
      ∫ x in (-1 : ℝ)..1, (Lagrange.basis Finset.univ (cglNode (n + 1)) j).eval x :=
  clenshawCurtisQuadrature_toContinuousMapOn n (lagrangeBasis_cglNode_mem_degreeLE n j)

private lemma erase_image_rev {m : ℕ} (j : Fin m) :
    (Finset.univ.erase j).image Fin.rev = Finset.univ.erase j.rev := by
  ext k; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun ⟨i, hij, h⟩ ↦ h ▸ Fin.rev_injective.ne hij,
    fun hk ↦ ⟨k.rev, fun h ↦ hk (by rw [← h, Fin.rev_rev]), Fin.rev_rev k⟩⟩

private lemma lagrangeBasis_clenshawCurtisNode_rev {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    Lagrange.basis Finset.univ (clenshawCurtisNode n) j.rev =
      Lagrange.basis Finset.univ (cglNode (n + 1)) j := by
  simp only [Lagrange.basis]
  rw [← erase_image_rev j, Finset.prod_image fun a _ b _ hab ↦ Fin.rev_injective hab]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [clenshawCurtisNode_rev_eq_cglNode hn j, clenshawCurtisNode_rev_eq_cglNode hn i]

/-- **Clenshaw--Curtis quadrature nodal sum representation**: for `1 ≤ n` and every
`f : C(Set.Icc (-1 : ℝ) 1, ℝ)`, `clenshawCurtisQuadrature n f` equals the nodal weighted sum over
`cglNode (n + 1)` with weights `clenshawCurtisWeight n`. -/
theorem clenshawCurtisQuadrature_eq_sum_clenshawCurtisWeight {n : ℕ} (hn : 1 ≤ n)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    clenshawCurtisQuadrature n f = ∑ j : Fin (n + 1),
      clenshawCurtisWeight n j * f ⟨cglNode (n + 1) j, cglNode_mem_Icc (n + 1) j⟩ := by
  have hpt : ∀ y : Set.Icc (-1 : ℝ) 1, clenshawCurtisProjector n f y =
      ∑ j : Fin (n + 1), f ⟨cglNode (n + 1) j, cglNode_mem_Icc (n + 1) j⟩ *
        (Lagrange.basis Finset.univ (cglNode (n + 1)) j).eval y.1 := fun y ↦ by
    rw [clenshawCurtisProjector_def, Lagrange.nodalProjector_apply]
    let revEquiv : Fin (n + 1) ≃ Fin (n + 1) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
    rw [← revEquiv.sum_comp]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change f ⟨clenshawCurtisNode n j.rev, clenshawCurtisNode_mem_Icc n j.rev⟩ *
        (Lagrange.basis Finset.univ (clenshawCurtisNode n) j.rev).eval y.1 = _
    have hnode : (⟨clenshawCurtisNode n j.rev, clenshawCurtisNode_mem_Icc n j.rev⟩ :
        Set.Icc (-1 : ℝ) 1) = ⟨cglNode (n + 1) j, cglNode_mem_Icc (n + 1) j⟩ :=
      Subtype.ext (clenshawCurtisNode_rev_eq_cglNode hn j)
    rw [hnode, lagrangeBasis_clenshawCurtisNode_rev hn j]
  rw [clenshawCurtisQuadrature_def]; simp_rw [hpt]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), IntervalIntegrable (fun x ↦
      f ⟨cglNode (n + 1) j, cglNode_mem_Icc (n + 1) j⟩ *
        (Lagrange.basis Finset.univ (cglNode (n + 1)) j).eval
          (Set.projIcc (-1) 1 (by norm_num) x).1) MeasureTheory.volume (-1) 1 := fun j _ ↦
    (continuous_const.mul ((Lagrange.basis Finset.univ (cglNode (n + 1)) j).continuous.comp
      (continuous_subtype_val.comp continuous_projIcc))).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_finsetSum hint]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, mul_comm, clenshawCurtisWeight_eq_integral_lagrangeBasis]
  congr 1; refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
  rw [Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hx]

/-- **Polynomial exactness of Clenshaw--Curtis nodal weights**: for every `n : ℕ` and every
polynomial `p ∈ Polynomial.degreeLE ℝ n`,
`∑ j, clenshawCurtisWeight n j * p.eval (cglNode (n + 1) j) = ∫ x in (-1 : ℝ)..1, p.eval x`. -/
theorem sum_clenshawCurtisWeight_mul_eval_poly (n : ℕ) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ n) :
    ∑ j : Fin (n + 1), clenshawCurtisWeight n j * p.eval (cglNode (n + 1) j) =
      ∫ x in (-1 : ℝ)..1, p.eval x := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Polynomial.mem_degreeLE.mp hp)
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
  have hinterp := Lagrange.eq_interpolate (injective_cglNode_succ n).injOn hdeg
  have heval : (fun x : ℝ ↦ p.eval x) = fun x : ℝ ↦ ∑ j : Fin (n + 1),
      p.eval (cglNode (n + 1) j) * (Lagrange.basis Finset.univ (cglNode (n + 1)) j).eval x := by
    ext x; nth_rw 1 [hinterp]; simp [Polynomial.eval_finsetSum, Polynomial.eval_mul]
  rw [heval, intervalIntegral.integral_finsetSum fun j _ ↦
    ((Lagrange.basis Finset.univ (cglNode (n + 1)) j).continuous.const_mul
      _).intervalIntegrable (-1) 1]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [intervalIntegral.integral_const_mul, mul_comm,
      ← clenshawCurtisWeight_eq_integral_lagrangeBasis]

/-- Total weight identity: the `(n + 1)` Clenshaw--Curtis weights sum to `2`. -/
theorem sum_clenshawCurtisWeight (n : ℕ) :
    ∑ j : Fin (n + 1), clenshawCurtisWeight n j = 2 := by
  have hex := sum_clenshawCurtisWeight_mul_eval_poly n (p := 1)
    (by rw [Polynomial.mem_degreeLE, Polynomial.degree_one]; exact Nat.cast_nonneg n)
  simp only [Polynomial.eval_one, mul_one] at hex; rw [hex]; simp; norm_num

/-- **Uniqueness of Clenshaw--Curtis nodal weights**: any weight vector `w : Fin (n + 1) → ℝ` on
`cglNode (n + 1)` integrating every polynomial in `Polynomial.degreeLE ℝ n` over `[-1, 1]`
equals `clenshawCurtisWeight n`. -/
theorem clenshawCurtisWeight_unique {n : ℕ} {w : Fin (n + 1) → ℝ}
    (hw : ∀ p ∈ Polynomial.degreeLE ℝ n,
      ∑ j : Fin (n + 1), w j * p.eval (cglNode (n + 1) j) = ∫ x in (-1 : ℝ)..1, p.eval x) :
    w = clenshawCurtisWeight n := by
  ext j; have heq := hw _ (lagrangeBasis_cglNode_mem_degreeLE n j)
  rw [← clenshawCurtisWeight_eq_integral_lagrangeBasis n j] at heq
  rw [← heq, Finset.sum_eq_single j
    (fun i _ hij ↦ by rw [Lagrange.eval_basis_of_ne hij.symm (Finset.mem_univ i), mul_zero])
    (fun hj ↦ absurd (Finset.mem_univ j) hj),
    Lagrange.eval_basis_self (injective_cglNode_succ n).injOn (Finset.mem_univ j), mul_one]

/-- Reflection symmetry of cardinal Lagrange basis polynomials on `cglNode (n + 1)`:
`ℓ_{j.rev}(x) = ℓ_j(-x)`. -/
theorem eval_lagrangeBasis_cglNode_rev (n : ℕ) (j : Fin (n + 1)) (x : ℝ) :
    (Lagrange.basis Finset.univ (cglNode (n + 1)) j.rev).eval x =
      (Lagrange.basis Finset.univ (cglNode (n + 1)) j).eval (-x) := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  rw [← erase_image_rev j, Finset.prod_image fun a _ b _ hab ↦ Fin.rev_injective hab]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [cglNode_rev (n + 1) j, cglNode_rev (n + 1) i,
    show -cglNode (n + 1) j - -cglNode (n + 1) i = -(cglNode (n + 1) j - cglNode (n + 1) i) by ring,
    show x - -cglNode (n + 1) i = -(-x - cglNode (n + 1) i) by ring, inv_neg, neg_mul_neg]

/-- **Reflection symmetry of Clenshaw--Curtis quadrature weights**:
`clenshawCurtisWeight n j.rev = clenshawCurtisWeight n j` (`w_{n - j} = w_j`). -/
theorem clenshawCurtisWeight_symm (n : ℕ) (j : Fin (n + 1)) :
    clenshawCurtisWeight n j.rev = clenshawCurtisWeight n j := by
  rw [clenshawCurtisWeight_eq_integral_lagrangeBasis,
    clenshawCurtisWeight_eq_integral_lagrangeBasis]
  simp_rw [eval_lagrangeBasis_cglNode_rev n j]
  rw [intervalIntegral.integral_comp_neg
    (fun y ↦ (Lagrange.basis Finset.univ (cglNode (n + 1)) j).eval y), neg_neg]

/-! ### Section 2: Discrete Cosine Orthogonality, Fejér Cosine Sum, and Positivity -/

/-- Exact even Chebyshev moment on `[-1, 1]` for all `k : ℕ` (including `k = 0`):
`∫ x in (-1 : ℝ)..1, (T ℝ (2 * k : ℕ)).eval x = 2 / (1 - 4 * (k : ℝ) ^ 2)`. -/
theorem integral_eval_T_two_mul (k : ℕ) :
    ∫ x in (-1 : ℝ)..1, (T ℝ (2 * k : ℕ)).eval x = 2 / (1 - 4 * (k : ℝ) ^ 2) := by
  cases k with
  | zero => simpa using integral_eval_T_zero
  | succ m =>
    have h := integral_eval_T_even (m := m + 1) (by omega)
    rw [show ((2 * (m + 1) : ℕ) : ℤ) = 2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring, h]; push_cast
    rw [div_eq_mul_inv, div_eq_mul_inv,
      show 1 - 4 * ((m : ℝ) + 1) ^ 2 = -(4 * ((m : ℝ) + 1) ^ 2 - 1) by ring, inv_neg]; ring

private noncomputable def cglBoundaryFactor (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  if j.val = 0 ∨ j.val = n then 1 / 2 else 1

private lemma sum_cglBoundaryFactor_mul {n : ℕ} (hn : 1 ≤ n) (g : ℕ → ℝ) :
    ∑ j : Fin (n + 1), cglBoundaryFactor n j * g j.val =
      (1 / 2 : ℝ) * ((∑ k ∈ Finset.range n, g k) + (∑ k ∈ Finset.range n, g (k + 1))) := by
  have h1 : ∑ k ∈ Finset.range n, g k = ∑ j : Fin (n + 1), (if j.val < n then g j.val else 0) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, add_zero, Fin.val_castSucc]
    rw [Finset.sum_congr rfl fun k hk ↦ (ite_eq_left (Finset.mem_range.mp hk)).symm,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ if k < n then g k else 0) n]
  have h2 : ∑ k ∈ Finset.range n, g (k + 1) =
      ∑ j : Fin (n + 1), (if 0 < j.val then g j.val else 0) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_succ]
    rw [Finset.sum_congr rfl fun k _ ↦ (ite_eq_left (Nat.succ_pos k)).symm,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ if 0 < k + 1 then g (k + 1) else 0) n]
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [cglBoundaryFactor]; have hj_le : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  by_cases hj0 : j.val = 0
  · rw [ite_eq_left (Or.inl hj0), ite_eq_left (by omega), ite_eq_right (by omega)]; ring
  · by_cases hjn : j.val = n
    · rw [ite_eq_left (Or.inr hjn), ite_eq_right (by omega), ite_eq_left (by omega)]; ring
    · rw [ite_eq_right (by tauto), ite_eq_left (by omega), ite_eq_left (by omega)]; ring

/-- Discrete trapezoidal cosine sum on the `(n + 1)`-point CGL grid (`1 ≤ n`): for every
`s : ℤ`, `∑ j, cglBoundaryFactor n j * cos(s * j * π / n)` equals `n` when `(2 * n) ∣ s` and `0`
otherwise. -/
theorem cgl_trapezoidal_cos_sum {n : ℕ} (hn : 1 ≤ n) (s : ℤ) :
    ∑ j : Fin (n + 1), (if j.val = 0 ∨ j.val = n then (1 / 2 : ℝ) else 1) *
        Real.cos ((s : ℝ) * (j : ℝ) * Real.pi / (n : ℝ)) =
      if (2 * (n : ℤ)) ∣ s then (n : ℝ) else 0 := by
  change ∑ j : Fin (n + 1),
      cglBoundaryFactor n j * Real.cos ((s : ℝ) * (j.val : ℝ) * Real.pi / (n : ℝ)) = _
  rw [sum_cglBoundaryFactor_mul hn (fun k : ℕ ↦ Real.cos ((s : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)))]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let α : ℝ := (s : ℝ) * Real.pi / (n : ℝ)
  have hs1 : ∑ k ∈ Finset.range n, Real.cos ((s : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) =
      ∑ k ∈ Finset.range n, Real.cos ((k : ℝ) * α) :=
    Finset.sum_congr rfl fun k _ ↦ by congr 1; dsimp [α]; ring
  have hs2 : ∑ k ∈ Finset.range n, Real.cos ((s : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) =
      ∑ k ∈ Finset.range n, Real.cos (((k + 1 : ℕ) : ℝ) * α) :=
    Finset.sum_congr rfl fun k _ ↦ by congr 1; dsimp [α]; ring
  rw [hs1, hs2]
  by_cases hdvd : (2 * (n : ℤ)) ∣ s
  · rw [ite_eq_left hdvd]; rcases hdvd with ⟨q, rfl⟩
    have hcos_eq : ∀ m : ℕ, Real.cos ((m : ℝ) * α) = 1 := fun m ↦ by
      rw [show (m : ℝ) * α = (((2 * q * (m : ℤ) : ℤ) : ℝ) * Real.pi) by
          dsimp [α]; push_cast; field_simp,
        Real.cos_int_mul_pi]
      exact Even.neg_one_zpow ⟨q * m, by ring⟩
    have hsum1 : ∑ k ∈ Finset.range n, Real.cos ((k : ℝ) * α) = n := by
      rw [Finset.sum_congr rfl fun k _ ↦ hcos_eq k]; simp
    have hsum2 : ∑ k ∈ Finset.range n, Real.cos (((k + 1 : ℕ) : ℝ) * α) = n := by
      rw [Finset.sum_congr rfl fun k _ ↦ hcos_eq (k + 1)]; simp
    rw [hsum1, hsum2]; ring
  · rw [ite_eq_right hdvd]
    have hsin_ne : Real.sin (α / 2) ≠ 0 := fun hsin0 ↦ by
      rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨m, hm⟩
      rw [show α / 2 = (s : ℝ) * Real.pi / (2 * (n : ℝ)) by dsimp [α]; ring] at hm
      have h1 : (s : ℝ) * Real.pi = (m : ℝ) * Real.pi * (2 * (n : ℝ)) :=
        (div_eq_iff (mul_ne_zero two_ne_zero hn_ne)).mp hm.symm
      exact hdvd ⟨m, Int.cast_injective (show (s : ℝ) = ((2 * (n : ℤ) * m : ℤ) : ℝ) by
        push_cast; exact mul_right_cancel₀ Real.pi_ne_zero (by linear_combination h1))⟩
    suffices hsum0 : (∑ k ∈ Finset.range n, Real.cos ((k : ℝ) * α)) +
        (∑ k ∈ Finset.range n, Real.cos (((k + 1 : ℕ) : ℝ) * α)) = 0 by rw [hsum0, mul_zero]
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hsin_ne)
    rw [mul_zero, mul_add, Finset.mul_sum, Finset.mul_sum]
    let F : ℕ → ℝ := fun k ↦ Real.sin (((k : ℝ) - 1 / 2) * α)
    have htel : ∀ k : ℕ,
        2 * Real.sin (α / 2) * Real.cos ((k : ℝ) * α) = F (k + 1) - F k := fun k ↦ by
      dsimp [F]
      rw [show (((k + 1 : ℕ) : ℝ) - 1 / 2) * α = (k : ℝ) * α + α / 2 by push_cast; ring,
        show ((k : ℝ) - 1 / 2) * α = (k : ℝ) * α - α / 2 by ring, Real.sin_add, Real.sin_sub]; ring
    rw [Finset.sum_congr rfl (fun k _ ↦ htel k), Finset.sum_range_sub F n,
      Finset.sum_congr rfl (fun k _ ↦ htel (k + 1)), Finset.sum_range_sub (fun k ↦ F (k + 1)) n]
    have hF01 : F 0 + F 1 = 0 := by
      dsimp [F]; rw [show ((0 : ℕ) : ℝ) - 1 / 2 = -((1 : ℝ) / 2) by norm_num,
        show ((1 : ℕ) : ℝ) - 1 / 2 = (1 : ℝ) / 2 by norm_num, neg_mul, Real.sin_neg]; ring
    have hnα : (n : ℝ) * α = (s : ℝ) * Real.pi := by dsimp [α]; field_simp
    have hFn : F n + F (n + 1) = 0 := by
      dsimp [F]
      rw [show ((n : ℝ) - 1 / 2) * α = (s : ℝ) * Real.pi - α / 2 by linear_combination hnα,
        show (((n + 1 : ℕ) : ℝ) - 1 / 2) * α = (s : ℝ) * Real.pi + α / 2 by
          push_cast; linear_combination hnα,
        Real.sin_sub, Real.sin_add, Real.sin_int_mul_pi]; ring
    linarith

/-- Evaluation of `T ℝ m` at `cglNode (n + 1) j` for `1 ≤ n`:
`(T ℝ m).eval (cglNode (n + 1) j) = (-1 : ℝ) ^ m * Real.cos (m * j * π / n)`. -/
theorem eval_T_cglNode_succ {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (j : Fin (n + 1)) :
    (T ℝ m).eval (cglNode (n + 1) j) =
      (-1 : ℝ) ^ m * Real.cos ((m : ℝ) * (j : ℝ) * Real.pi / (n : ℝ)) := by
  have hneg1 : ((((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) : ℝ) = (-1 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg,
        Int.cast_one, ih, pow_succ]
  rw [cglNode_of_two_le (by omega), T_eval_neg, T_real_cos, Int.cast_natCast, Int.negOnePow_def,
    zpow_natCast, hneg1,
    show (j : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) * Real.pi = (j : ℝ) * Real.pi / (n : ℝ) by
      rw [show (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) by push_cast; ring]; ring]
  congr 1; congr 1; ring

/-- **Discrete Chebyshev orthogonality on the CGL grid**: for `1 ≤ n` and `a, b ≤ n`,
`∑ j, cglBoundaryFactor n j * T_a(x_j) * T_b(x_j)` vanishes for `a ≠ b` and equals `n` (when
`a = 0 ∨ a = n`) or `n / 2` (when `0 < a < n`) for `a = b`. -/
theorem cgl_discrete_chebyshev_orthogonality {n : ℕ} (hn : 1 ≤ n) {a b : ℕ}
    (ha : a ≤ n) (hb : b ≤ n) :
    ∑ j : Fin (n + 1), (if j.val = 0 ∨ j.val = n then (1 / 2 : ℝ) else 1) *
        (T ℝ a).eval (cglNode (n + 1) j) * (T ℝ b).eval (cglNode (n + 1) j) =
      if a = b then (n : ℝ) * (if a = 0 ∨ a = n then 1 else 1 / 2) else 0 := by
  have hterm : ∀ j : Fin (n + 1),
      (if j.val = 0 ∨ j.val = n then (1 / 2 : ℝ) else 1) *
        (T ℝ a).eval (cglNode (n + 1) j) * (T ℝ b).eval (cglNode (n + 1) j) =
      ((-1 : ℝ) ^ (a + b) / 2) *
        ((if j.val = 0 ∨ j.val = n then (1 / 2 : ℝ) else 1) *
          Real.cos ((((a : ℤ) + b : ℤ) : ℝ) * (j : ℝ) * Real.pi / (n : ℝ)) +
         (if j.val = 0 ∨ j.val = n then (1 / 2 : ℝ) else 1) *
          Real.cos ((((a : ℤ) - b : ℤ) : ℝ) * (j : ℝ) * Real.pi / (n : ℝ))) := fun j ↦ by
    rw [eval_T_cglNode_succ hn a j, eval_T_cglNode_succ hn b j]
    let θ : ℝ := (j : ℝ) * Real.pi / (n : ℝ); push_cast
    rw [show ((a : ℝ) + (b : ℝ)) * (j : ℝ) * Real.pi / (n : ℝ) = (a : ℝ) * θ + (b : ℝ) * θ by
        dsimp [θ]; ring,
      show ((a : ℝ) - (b : ℝ)) * (j : ℝ) * Real.pi / (n : ℝ) = (a : ℝ) * θ - (b : ℝ) * θ by
        dsimp [θ]; ring,
      show (a : ℝ) * (j : ℝ) * Real.pi / (n : ℝ) = (a : ℝ) * θ by dsimp [θ]; ring,
      show (b : ℝ) * (j : ℝ) * Real.pi / (n : ℝ) = (b : ℝ) * θ by dsimp [θ]; ring,
      Real.cos_add, Real.cos_sub, pow_add]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [cgl_trapezoidal_cos_sum hn ((a : ℤ) + b), cgl_trapezoidal_cos_sum hn ((a : ℤ) - b)]
  have hdvd_add : (2 * (n : ℤ)) ∣ ((a : ℤ) + b) ↔ (a = 0 ∧ b = 0) ∨ (a = n ∧ b = n) := by
    constructor
    · rintro ⟨q, hq⟩
      obtain rfl | rfl : q = 0 ∨ q = 1 := by
        have : 0 ≤ q := by nlinarith
        have : q ≤ 1 := by nlinarith
        omega
      · left; omega
      · right; omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨0, by ring⟩
      · exact ⟨1, by ring⟩
  have hdvd_sub : (2 * (n : ℤ)) ∣ ((a : ℤ) - b) ↔ a = b := ⟨fun ⟨q, hq⟩ ↦ by
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq; omega, fun h ↦ ⟨0, by subst h; ring⟩⟩
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, ite_eq_left (hdvd_sub.mpr rfl),
      show (-1 : ℝ) ^ (a + a) = 1 by rw [← two_mul, pow_mul]; norm_num]
    by_cases ha0 : a = 0 ∨ a = n
    · rw [ite_eq_left (hdvd_add.mpr (ha0.elim (fun h ↦ Or.inl ⟨h, h⟩) (fun h ↦ Or.inr ⟨h, h⟩))),
        ite_eq_left ha0]; ring
    · rw [ite_eq_right (fun h ↦ ha0 ((hdvd_add.mp h).elim (fun h0 ↦ Or.inl h0.1)
        (fun hn0 ↦ Or.inr hn0.1))), ite_eq_right ha0]; ring
  · rw [ite_eq_right (fun h ↦ by
        rcases hdvd_add.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hab rfl),
      ite_eq_right (fun h ↦ hab (hdvd_sub.mp h)), ite_eq_right hab]; ring

private lemma sum_Icc_one_eq_sum_range (m : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 m, f k = ∑ r ∈ Finset.range m, f (r + 1) := by
  have hIcc : Finset.Icc 1 m = (Finset.range m).image (· + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨r, hr, hkr⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab)]

private lemma cgl_cosine_sum_eval_T {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : m ≤ n) :
    ∑ i : Fin (n + 1),
      (((if i.val = 0 ∨ i.val = n then (1 : ℝ) else 2) / (n : ℝ)) *
        (1 + ∑ k ∈ Finset.Icc 1 (n / 2),
          (if 2 * k = n then (1 : ℝ) else 2) / (1 - 4 * (k : ℝ) ^ 2) *
            Real.cos (2 * (k : ℝ) * (i : ℝ) * Real.pi / (n : ℝ)))) *
        (T ℝ m).eval (cglNode (n + 1) i) =
      ∫ x in (-1 : ℝ)..1, (T ℝ m).eval x := by
  have hw_rew : ∀ i : Fin (n + 1),
      ((if i.val = 0 ∨ i.val = n then (1 : ℝ) else 2) / (n : ℝ)) *
        (1 + ∑ k ∈ Finset.Icc 1 (n / 2),
          (if 2 * k = n then (1 : ℝ) else 2) / (1 - 4 * (k : ℝ) ^ 2) *
            Real.cos (2 * (k : ℝ) * (i : ℝ) * Real.pi / (n : ℝ))) =
      (2 / (n : ℝ)) * (if i.val = 0 ∨ i.val = n then (1 / 2 : ℝ) else 1) *
        ∑ k ∈ Finset.range (n / 2 + 1),
          ((if k = 0 ∨ 2 * k = n then (1 : ℝ) else 2) / (1 - 4 * (k : ℝ) ^ 2)) *
            (T ℝ (2 * k)).eval (cglNode (n + 1) i) := fun i ↦ by
    have hsplit :
        ∑ k ∈ Finset.range (n / 2 + 1),
          ((if k = 0 ∨ 2 * k = n then (1 : ℝ) else 2) / (1 - 4 * (k : ℝ) ^ 2)) *
            (T ℝ (2 * k)).eval (cglNode (n + 1) i) =
        1 + ∑ k ∈ Finset.Icc 1 (n / 2),
          (if 2 * k = n then (1 : ℝ) else 2) / (1 - 4 * (k : ℝ) ^ 2) *
            Real.cos (2 * (k : ℝ) * (i : ℝ) * Real.pi / (n : ℝ)) := by
      rw [Finset.sum_range_succ', sum_Icc_one_eq_sum_range]
      simp only [mul_zero, CharP.cast_eq_zero, sq, sub_zero, div_one, true_or, ↓reduceIte,
        one_mul, T_zero, Polynomial.eval_one]
      rw [add_comm, add_left_cancel_iff]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Nat.succ_ne_zero, false_or]
      rw [show (2 : ℤ) * ↑(k + 1) = ↑(2 * (k + 1)) by push_cast; ring,
        eval_T_cglNode_succ hn (2 * (k + 1)) i,
        show (-1 : ℝ) ^ (2 * (k + 1)) = 1 by rw [pow_mul]; norm_num, one_mul]
      push_cast; ring_nf
    rw [hsplit]; split_ifs <;> ring
  simp_rw [hw_rew]
  have h1 : ∀ i : Fin (n + 1),
      ((2 / (n : ℝ)) * (if i.val = 0 ∨ i.val = n then (1 / 2 : ℝ) else 1) *
        ∑ k ∈ Finset.range (n / 2 + 1),
          ((if k = 0 ∨ 2 * k = n then (1 : ℝ) else 2) / (1 - 4 * (k : ℝ) ^ 2)) *
            (T ℝ (2 * k)).eval (cglNode (n + 1) i)) * (T ℝ m).eval (cglNode (n + 1) i) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        ((if k = 0 ∨ 2 * k = n then (1 : ℝ) else 2) / (1 - 4 * (k : ℝ) ^ 2)) * (2 / (n : ℝ)) *
          ((if i.val = 0 ∨ i.val = n then (1 / 2 : ℝ) else 1) *
            (T ℝ (2 * k)).eval (cglNode (n + 1) i) * (T ℝ m).eval (cglNode (n + 1) i)) := fun i ↦ by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [h1]; rw [Finset.sum_comm]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm_k : ∀ k ∈ Finset.range (n / 2 + 1),
      (∑ i : Fin (n + 1),
        ((if k = 0 ∨ 2 * k = n then (1 : ℝ) else 2) / (1 - 4 * (k : ℝ) ^ 2)) * (2 / (n : ℝ)) *
          ((if i.val = 0 ∨ i.val = n then (1 / 2 : ℝ) else 1) *
            (T ℝ (2 * k)).eval (cglNode (n + 1) i) * (T ℝ m).eval (cglNode (n + 1) i))) =
      if 2 * k = m then 2 / (1 - 4 * (k : ℝ) ^ 2) else 0 := fun k hk_mem ↦ by
    have hpull :
        (∑ i : Fin (n + 1),
          ((if k = 0 ∨ 2 * k = n then (1 : ℝ) else 2) / (1 - 4 * (k : ℝ) ^ 2)) * (2 / (n : ℝ)) *
            ((if i.val = 0 ∨ i.val = n then (1 / 2 : ℝ) else 1) *
              (T ℝ (2 * k)).eval (cglNode (n + 1) i) * (T ℝ m).eval (cglNode (n + 1) i))) =
        (((if k = 0 ∨ 2 * k = n then (1 : ℝ) else 2) / (1 - 4 * (k : ℝ) ^ 2)) * (2 / (n : ℝ))) *
          ∑ i : Fin (n + 1), (if i.val = 0 ∨ i.val = n then (1 / 2 : ℝ) else 1) *
            (T ℝ (2 * k)).eval (cglNode (n + 1) i) * (T ℝ m).eval (cglNode (n + 1) i) := by
      rw [Finset.mul_sum]
    rw [hpull, show (2 : ℤ) * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring,
      cgl_discrete_chebyshev_orthogonality hn (by have := Finset.mem_range.mp hk_mem; omega) hm]
    by_cases hkm : 2 * k = m
    · rw [ite_eq_left hkm, ite_eq_left hkm]
      simp only [Nat.mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
      split_ifs <;> field_simp
    · rw [ite_eq_right hkm, ite_eq_right hkm, mul_zero]
  rw [Finset.sum_congr rfl hterm_k]
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hr_mem : r ∈ Finset.range (n / 2 + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single r (fun k _ hkr ↦ ite_eq_right fun h ↦ hkr (by omega))
        (fun hr ↦ absurd hr_mem hr), ite_eq_left (by omega), show r + r = 2 * r by omega,
      integral_eval_T_two_mul r]
  · rw [Finset.sum_eq_zero (fun k _ ↦ ite_eq_right fun h ↦ by omega),
      show ((2 * r + 1 : ℕ) : ℤ) = 2 * (r : ℤ) + 1 by push_cast; ring, integral_eval_T_odd r]

/-- **Explicit Fejér / Clenshaw--Curtis cosine series formula**: for `1 ≤ n` and `j : Fin (n + 1)`,
`clenshawCurtisWeight n j` equals
`(c_j / n) * (1 + ∑ k ∈ Finset.Icc 1 (n / 2), (b_k / (1 - 4k^2)) * cos(2k j π / n))`,
where `c_0 = c_n = 1`, `c_j = 2` (`0 < j < n`), and `b_k = 1` if `2k = n` else `2`. -/
theorem clenshawCurtisWeight_eq_cosine_sum {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    clenshawCurtisWeight n j =
      ((if j.val = 0 ∨ j.val = n then (1 : ℝ) else 2) / (n : ℝ)) *
        (1 + ∑ k ∈ Finset.Icc 1 (n / 2),
          (if 2 * k = n then (1 : ℝ) else 2) / (1 - 4 * (k : ℝ) ^ 2) *
            Real.cos (2 * (k : ℝ) * (j : ℝ) * Real.pi / (n : ℝ))) := by
  let wCos : Fin (n + 1) → ℝ := fun i ↦
    ((if i.val = 0 ∨ i.val = n then (1 : ℝ) else 2) / (n : ℝ)) *
      (1 + ∑ k ∈ Finset.Icc 1 (n / 2),
        (if 2 * k = n then (1 : ℝ) else 2) / (1 - 4 * (k : ℝ) ^ 2) *
          Real.cos (2 * (k : ℝ) * (i : ℝ) * Real.pi / (n : ℝ)))
  suffices huniq : wCos = clenshawCurtisWeight n from (congrFun huniq j).symm
  refine clenshawCurtisWeight_unique fun p hp ↦ ?_
  have hunit : ∀ m ≤ n, IsUnit ((chebyshevTSequence ℝ) m).leadingCoeff := fun m _ ↦ by
    change IsUnit (T ℝ m).leadingCoeff; rw [leadingCoeff_T]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  rw [← Polynomial.Sequence.span_degreeLE (chebyshevTSequence ℝ) hunit,
    show Set.Iic n = ↑(Finset.range (n + 1)) by ext m; simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hp
  obtain ⟨a, rfl⟩ := hp
  have heval : ∀ x : ℝ, (∑ m ∈ Finset.range (n + 1), a m • chebyshevTSequence ℝ m).eval x =
      ∑ m ∈ Finset.range (n + 1), a m * (T ℝ m).eval x := fun x ↦ by
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change (a m • T ℝ m).eval x = _
    rw [Polynomial.eval_smul, smul_eq_mul]
  have hswap :
      ∑ i : Fin (n + 1), wCos i * (∑ m ∈ Finset.range (n + 1), a m • chebyshevTSequence ℝ m).eval
        (cglNode (n + 1) i) =
      ∑ m ∈ Finset.range (n + 1), a m *
        ∑ i : Fin (n + 1), wCos i * (T ℝ m).eval (cglNode (n + 1) i) := by
    simp_rw [heval, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hswap]; simp_rw [heval]
  have hint : ∀ m ∈ Finset.range (n + 1),
      IntervalIntegrable (fun x ↦ a m * (T ℝ m).eval x) MeasureTheory.volume (-1) 1 :=
    fun m _ ↦ (continuous_const.mul (T ℝ m).continuous).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_finsetSum hint]
  exact Finset.sum_congr rfl fun m hm_mem ↦ by
    rw [intervalIntegral.integral_const_mul,
      cgl_cosine_sum_eval_T hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem))]

/-- **Strict positivity of Clenshaw--Curtis quadrature weights**: for every `1 ≤ n` and
`j : Fin (n + 1)`, `0 < clenshawCurtisWeight n j`. -/
theorem clenshawCurtisWeight_pos {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    0 < clenshawCurtisWeight n j := by
  rw [clenshawCurtisWeight_eq_cosine_sum hn j]
  have hpre : 0 < (if j.val = 0 ∨ j.val = n then (1 : ℝ) else 2) / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    split_ifs <;> positivity
  refine mul_pos hpre ?_
  have hterm : ∀ k ∈ Finset.Icc 1 (n / 2),
      1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) - 1) ≤
        (if 2 * k = n then (1 : ℝ) else 2) / (1 - 4 * (k : ℝ) ^ 2) *
          Real.cos (2 * (k : ℝ) * (j : ℝ) * Real.pi / (n : ℝ)) := fun k hk_mem ↦ by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk_mem).1
    have hden_pos : 0 < 4 * (k : ℝ) ^ 2 - 1 := by nlinarith
    rw [show 1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) - 1) = (-2 : ℝ) / (4 * (k : ℝ) ^ 2 - 1) by
      rw [div_sub_div _ _ (by linarith) (by linarith)]; congr 1 <;> ring]
    let c : ℝ := if 2 * k = n then 1 else 2
    have hc_pos : 0 < c := by dsimp [c]; split_ifs <;> norm_num
    have hc_le : c ≤ 2 := by dsimp [c]; split_ifs <;> norm_num
    have hinv_nonpos : (1 - 4 * (k : ℝ) ^ 2)⁻¹ ≤ 0 := inv_nonpos.mpr (by linarith)
    calc (-2 : ℝ) / (4 * (k : ℝ) ^ 2 - 1) = 2 * (1 - 4 * (k : ℝ) ^ 2)⁻¹ := by
          rw [show (4 : ℝ) * (k : ℝ) ^ 2 - 1 = -(1 - 4 * (k : ℝ) ^ 2) by ring, div_neg, neg_div,
            neg_neg, div_eq_mul_inv]
      _ ≤ c * (1 - 4 * (k : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonpos_right hc_le hinv_nonpos
      _ = (c / (1 - 4 * (k : ℝ) ^ 2)) * 1 := by rw [div_eq_mul_inv, mul_one]
      _ ≤ (c / (1 - 4 * (k : ℝ) ^ 2)) * Real.cos (2 * (k : ℝ) * (j : ℝ) * Real.pi / (n : ℝ)) :=
          mul_le_mul_of_nonpos_left (Real.cos_le_one _)
            (div_nonpos_of_nonneg_of_nonpos hc_pos.le (by linarith))
  have htel : ∑ k ∈ Finset.Icc 1 (n / 2), (1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) - 1)) =
      1 / (2 * ((n / 2 : ℕ) : ℝ) + 1) - 1 := by
    rw [sum_Icc_one_eq_sum_range]
    let g : ℕ → ℝ := fun r ↦ 1 / (2 * (r : ℝ) + 1)
    rw [Finset.sum_congr rfl (fun r _ ↦ show
        1 / (2 * ((r + 1 : ℕ) : ℝ) + 1) - 1 / (2 * ((r + 1 : ℕ) : ℝ) - 1) = g (r + 1) - g r by
        dsimp [g]; push_cast; ring_nf), Finset.sum_range_sub g (n / 2)]; dsimp [g]; norm_num
  have hsum_le := Finset.sum_le_sum hterm
  have hpos_inv : (0 : ℝ) < 1 / (2 * ((n / 2 : ℕ) : ℝ) + 1) := by positivity
  linarith

/-- Nonnegativity of `clenshawCurtisWeight n j` for all `n : ℕ` (including `n = 0`). -/
theorem clenshawCurtisWeight_nonneg (n : ℕ) (j : Fin (n + 1)) :
    0 ≤ clenshawCurtisWeight n j := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hsum := sum_clenshawCurtisWeight 0
    rw [Finset.sum_eq_single j (fun i _ hij ↦ absurd (Fin.ext (by omega)) hij)
      (fun hj ↦ absurd (Finset.mem_univ j) hj)] at hsum; linarith
  · exact (clenshawCurtisWeight_pos (Nat.pos_of_ne_zero hn) j).le

/-! ### Section 3: Spectral Galerkin with Numerical Integration (G--NI) Operators -/

/-- The `(n + 1) × (n + 1)` Clenshaw--Curtis G--NI discrete mass matrix
`M = diag(clenshawCurtisWeight n)`. -/
noncomputable def galerkinMassMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal (clenshawCurtisWeight n)

/-- Definitional unfolding of `Polynomial.Chebyshev.galerkinMassMatrix`. -/
theorem galerkinMassMatrix_def (n : ℕ) :
    galerkinMassMatrix n = Matrix.diagonal (clenshawCurtisWeight n) := by rfl

/-- Entrywise evaluation of `Polynomial.Chebyshev.galerkinMassMatrix`. -/
@[simp, grind =]
theorem galerkinMassMatrix_apply (n : ℕ) (i j : Fin (n + 1)) :
    galerkinMassMatrix n i j = if i = j then clenshawCurtisWeight n i else 0 :=
  Matrix.diagonal_apply (clenshawCurtisWeight n) i j

/-- Exact symmetry of `Polynomial.Chebyshev.galerkinMassMatrix`. -/
theorem galerkinMassMatrix_isSymm (n : ℕ) : (galerkinMassMatrix n).IsSymm :=
  Matrix.isSymm_diagonal (clenshawCurtisWeight n)

/-- Bilinear form identity for `Polynomial.Chebyshev.galerkinMassMatrix`. -/
theorem dotProduct_mulVec_galerkinMassMatrix (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    u ⬝ᵥ (galerkinMassMatrix n *ᵥ v) =
      ∑ j : Fin (n + 1), clenshawCurtisWeight n j * u j * v j := by
  simp only [galerkinMassMatrix_def, Matrix.mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic form identity for `Polynomial.Chebyshev.galerkinMassMatrix`. -/
theorem dotProduct_mulVec_galerkinMassMatrix_self (n : ℕ) (v : Fin (n + 1) → ℝ) :
    v ⬝ᵥ (galerkinMassMatrix n *ᵥ v) =
      ∑ j : Fin (n + 1), clenshawCurtisWeight n j * v j ^ 2 := by
  rw [dotProduct_mulVec_galerkinMassMatrix]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Strict positivity of the G--NI mass quadratic form on nonzero vectors for `1 ≤ n`. -/
theorem dotProduct_mulVec_galerkinMassMatrix_pos {n : ℕ} (hn : 1 ≤ n)
    {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (galerkinMassMatrix n *ᵥ v) := by
  rw [dotProduct_mulVec_galerkinMassMatrix_self]
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (clenshawCurtisWeight_nonneg n j) (sq_nonneg _))
    ⟨j₀, Finset.mem_univ j₀, mul_pos (clenshawCurtisWeight_pos hn j₀) (sq_pos_of_ne_zero hj₀)⟩

/-- Positive definiteness of `Polynomial.Chebyshev.galerkinMassMatrix n` for `1 ≤ n`. -/
theorem galerkinMassMatrix_posDef {n : ℕ} (hn : 1 ≤ n) : (galerkinMassMatrix n).PosDef :=
  Matrix.PosDef.diagonal (clenshawCurtisWeight_pos hn)

/-- Positive semidefiniteness of `Polynomial.Chebyshev.galerkinMassMatrix n` for all `n : ℕ`. -/
theorem galerkinMassMatrix_posSemidef (n : ℕ) : (galerkinMassMatrix n).PosSemidef :=
  Matrix.PosSemidef.diagonal (clenshawCurtisWeight_nonneg n)

private lemma transpose_mul_diagonal_mul_apply {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (w : Fin m → ℝ) (i j : Fin k) :
    (Aᵀ * Matrix.diagonal w * A) i j = ∑ r : Fin m, w r * A r i * A r j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single r (fun s _ hsr ↦ by simp [hsr])
    (fun hr ↦ absurd (Finset.mem_univ r) hr)]
  simp only [↓reduceIte]; ring

private lemma transpose_mul_diagonal_mul_isSymm {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (w : Fin m → ℝ) : (Aᵀ * Matrix.diagonal w * A).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, transpose_mul_diagonal_mul_apply,
    transpose_mul_diagonal_mul_apply]; exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma dotProduct_mulVec_transpose_mul_diagonal_mul {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (w : Fin m → ℝ) (u v : Fin k → ℝ) :
    u ⬝ᵥ ((Aᵀ * Matrix.diagonal w * A) *ᵥ v) =
      ∑ r : Fin m, w r * (A *ᵥ u) r * (A *ᵥ v) r := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [Matrix.mulVec_diagonal, dotProduct]; exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma transpose_mul_diagonal_mul_posSemidef {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    {w : Fin m → ℝ} (hw : 0 ≤ w) : (Aᵀ * Matrix.diagonal w * A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (transpose_mul_diagonal_mul_isSymm A w) fun v ↦ ?_
  have hquad : v ⬝ᵥ ((Aᵀ * Matrix.diagonal w * A) *ᵥ v) = ∑ r : Fin m, w r * (A *ᵥ v) r ^ 2 := by
    rw [dotProduct_mulVec_transpose_mul_diagonal_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  simpa [hquad] using Finset.sum_nonneg fun r _ ↦ mul_nonneg (hw r) (sq_nonneg _)

/-- The `(n + 1) × (n + 1)` weighted Clenshaw--Curtis G--NI first-order stiffness matrix
`K(c) = Dᵀ * diag(c * w) * D`, where
`D = Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1))`. -/
noncomputable def galerkinStiffnessMatrix (n : ℕ) (c : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let D := Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1))
  Dᵀ * Matrix.diagonal (fun j ↦ c j * clenshawCurtisWeight n j) * D

/-- Definitional unfolding of `Polynomial.Chebyshev.galerkinStiffnessMatrix`. -/
theorem galerkinStiffnessMatrix_def (n : ℕ) (c : Fin (n + 1) → ℝ) :
    galerkinStiffnessMatrix n c =
      (Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1)))ᵀ *
        Matrix.diagonal (fun j ↦ c j * clenshawCurtisWeight n j) *
        Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1)) := by rfl

/-- Entrywise formula for `Polynomial.Chebyshev.galerkinStiffnessMatrix`. -/
theorem galerkinStiffnessMatrix_apply (n : ℕ) (c : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    galerkinStiffnessMatrix n c i j =
      ∑ r : Fin (n + 1), c r * clenshawCurtisWeight n r *
        Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1)) r i *
        Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1)) r j :=
  transpose_mul_diagonal_mul_apply _ _ i j

/-- Exact symmetry of `Polynomial.Chebyshev.galerkinStiffnessMatrix n c`. -/
theorem galerkinStiffnessMatrix_isSymm (n : ℕ) (c : Fin (n + 1) → ℝ) :
    (galerkinStiffnessMatrix n c).IsSymm := transpose_mul_diagonal_mul_isSymm _ _

/-- Bilinear form identity for `Polynomial.Chebyshev.galerkinStiffnessMatrix`. -/
theorem dotProduct_mulVec_galerkinStiffnessMatrix (n : ℕ) (c u v : Fin (n + 1) → ℝ) :
    u ⬝ᵥ (galerkinStiffnessMatrix n c *ᵥ v) =
      ∑ j : Fin (n + 1), c j * clenshawCurtisWeight n j *
        (Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1)) *ᵥ u) j *
        (Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1)) *ᵥ v) j :=
  dotProduct_mulVec_transpose_mul_diagonal_mul _ _ u v

/-- Quadratic form identity for `Polynomial.Chebyshev.galerkinStiffnessMatrix`:
`v ⬝ᵥ (galerkinStiffnessMatrix n c *ᵥ v) = ∑ j, c j * clenshawCurtisWeight n j * (D *ᵥ v) j ^ 2`. -/
theorem dotProduct_mulVec_galerkinStiffnessMatrix_self (n : ℕ) (c v : Fin (n + 1) → ℝ) :
    v ⬝ᵥ (galerkinStiffnessMatrix n c *ᵥ v) =
      ∑ j : Fin (n + 1), c j * clenshawCurtisWeight n j *
        (Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1)) *ᵥ v) j ^ 2 := by
  rw [dotProduct_mulVec_galerkinStiffnessMatrix]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Nonnegativity of the G--NI stiffness quadratic form when `0 ≤ c`. -/
theorem dotProduct_mulVec_galerkinStiffnessMatrix_nonneg (n : ℕ) {c : Fin (n + 1) → ℝ}
    (hc : 0 ≤ c) (v : Fin (n + 1) → ℝ) :
    0 ≤ v ⬝ᵥ (galerkinStiffnessMatrix n c *ᵥ v) := by
  rw [dotProduct_mulVec_galerkinStiffnessMatrix_self]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hc j) (clenshawCurtisWeight_nonneg n j)) (sq_nonneg _)

/-- Positive semidefiniteness of `Polynomial.Chebyshev.galerkinStiffnessMatrix n c` whenever
`0 ≤ c`. -/
theorem galerkinStiffnessMatrix_posSemidef (n : ℕ) {c : Fin (n + 1) → ℝ} (hc : 0 ≤ c) :
    (galerkinStiffnessMatrix n c).PosSemidef :=
  transpose_mul_diagonal_mul_posSemidef _ fun j ↦
    mul_nonneg (hc j) (clenshawCurtisWeight_nonneg n j)

/-- The `(n + 1) × (n + 1)` Clenshaw--Curtis G--NI second-order biharmonic matrix
`B = (D ^ 2)ᵀ * diag(clenshawCurtisWeight n) * (D ^ 2)`, where
`D = Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1))`. -/
noncomputable def galerkinBiharmonicMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let D := Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1))
  (D ^ 2)ᵀ * Matrix.diagonal (clenshawCurtisWeight n) * (D ^ 2)

/-- Definitional unfolding of `Polynomial.Chebyshev.galerkinBiharmonicMatrix`. -/
theorem galerkinBiharmonicMatrix_def (n : ℕ) :
    galerkinBiharmonicMatrix n =
      ((Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1))) ^ 2)ᵀ *
        Matrix.diagonal (clenshawCurtisWeight n) *
        ((Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1))) ^ 2) := by rfl

/-- Entrywise formula for `Polynomial.Chebyshev.galerkinBiharmonicMatrix`. -/
theorem galerkinBiharmonicMatrix_apply (n : ℕ) (i j : Fin (n + 1)) :
    galerkinBiharmonicMatrix n i j =
      ∑ r : Fin (n + 1), clenshawCurtisWeight n r *
        ((Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1)) ^ 2) r i) *
        ((Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1)) ^ 2) r j) :=
  transpose_mul_diagonal_mul_apply _ _ i j

/-- Exact symmetry of `Polynomial.Chebyshev.galerkinBiharmonicMatrix n`. -/
theorem galerkinBiharmonicMatrix_isSymm (n : ℕ) : (galerkinBiharmonicMatrix n).IsSymm :=
  transpose_mul_diagonal_mul_isSymm _ _

/-- Bilinear form identity for `Polynomial.Chebyshev.galerkinBiharmonicMatrix`. -/
theorem dotProduct_mulVec_galerkinBiharmonicMatrix (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    u ⬝ᵥ (galerkinBiharmonicMatrix n *ᵥ v) =
      ∑ j : Fin (n + 1), clenshawCurtisWeight n j *
        (((Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1)) ^ 2) *ᵥ u) j) *
        (((Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1)) ^ 2) *ᵥ v) j) :=
  dotProduct_mulVec_transpose_mul_diagonal_mul _ _ u v

/-- Quadratic form identity for `Polynomial.Chebyshev.galerkinBiharmonicMatrix`:
`v ⬝ᵥ (galerkinBiharmonicMatrix n *ᵥ v) =`
`∑ j, clenshawCurtisWeight n j * ((D ^ 2) *ᵥ v) j ^ 2`. -/
theorem dotProduct_mulVec_galerkinBiharmonicMatrix_self (n : ℕ) (v : Fin (n + 1) → ℝ) :
    v ⬝ᵥ (galerkinBiharmonicMatrix n *ᵥ v) =
      ∑ j : Fin (n + 1), clenshawCurtisWeight n j *
        (((Lagrange.collocationDiffMatrix (cglNode (n + 1))
          (cglNode (n + 1)) ^ 2) *ᵥ v) j) ^ 2 := by
  rw [dotProduct_mulVec_galerkinBiharmonicMatrix]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Nonnegativity of the G--NI biharmonic quadratic form for `1 ≤ n`. -/
theorem dotProduct_mulVec_galerkinBiharmonicMatrix_nonneg {n : ℕ} (hn : 1 ≤ n)
    (v : Fin (n + 1) → ℝ) :
    0 ≤ v ⬝ᵥ (galerkinBiharmonicMatrix n *ᵥ v) := by
  rw [dotProduct_mulVec_galerkinBiharmonicMatrix_self]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (clenshawCurtisWeight_pos hn j).le (sq_nonneg _)

/-- Positive semidefiniteness of `Polynomial.Chebyshev.galerkinBiharmonicMatrix n` for `1 ≤ n`. -/
theorem galerkinBiharmonicMatrix_posSemidef {n : ℕ} (hn : 1 ≤ n) :
    (galerkinBiharmonicMatrix n).PosSemidef :=
  transpose_mul_diagonal_mul_posSemidef _ fun j ↦ (clenshawCurtisWeight_pos hn j).le

/-! ### Section 4: Exact G--NI Variational Equivalence for Nodal Lagrange Interpolants -/

/-- Equivalence between `∑ j, v j • ℓ_j` and
`Lagrange.interpolate Finset.univ (cglNode (n + 1)) v`. -/
theorem sum_smul_lagrangeBasis_eq_interpolate (n : ℕ) (v : Fin (n + 1) → ℝ) :
    (∑ j : Fin (n + 1), v j • Lagrange.basis Finset.univ (cglNode (n + 1)) j) =
      Lagrange.interpolate Finset.univ (cglNode (n + 1)) v := by
  simp [Lagrange.interpolate_apply, Polynomial.smul_eq_C_mul]

private lemma sum_smul_lagrangeBasis_mem_degreeLE (n : ℕ) (v : Fin (n + 1) → ℝ) :
    (∑ j : Fin (n + 1), v j • Lagrange.basis Finset.univ (cglNode (n + 1)) j) ∈
      Polynomial.degreeLE ℝ n :=
  Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (lagrangeBasis_cglNode_mem_degreeLE n j)

/-- Nodal evaluation of a CGL Lagrange interpolant `p = ∑ i, v i • ℓ_i` recovers `v j`. -/
theorem eval_lagrangeInterpolate_cglNode (n : ℕ) (v : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (∑ i : Fin (n + 1), v i • Lagrange.basis Finset.univ (cglNode (n + 1)) i).eval
        (cglNode (n + 1) j) = v j := by
  rw [sum_smul_lagrangeBasis_eq_interpolate]
  exact Lagrange.eval_interpolate_at_node v (injective_cglNode_succ n).injOn (Finset.mem_univ j)

/-- First-derivative nodal evaluation of a CGL Lagrange interpolant `p = ∑ i, v i • ℓ_i` equals
`(D *ᵥ v) j`, where `D = Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1))`. -/
theorem eval_derivative_lagrangeInterpolate_cglNode (n : ℕ) (v : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) :
    (∑ i : Fin (n + 1), v i • Lagrange.basis Finset.univ (cglNode (n + 1)) i).derivative.eval
        (cglNode (n + 1) j) =
      (Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1)) *ᵥ v) j := by
  let p := ∑ i : Fin (n + 1), v i • Lagrange.basis Finset.univ (cglNode (n + 1)) i
  have hp_deg : p.degree < n + 1 :=
    lt_of_le_of_lt (Polynomial.mem_degreeLE.mp (sum_smul_lagrangeBasis_mem_degreeLE n v))
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
  have hmul := Lagrange.collocationDiffMatrix_mulVec_eval_poly (injective_cglNode_succ n)
    (cglNode (n + 1)) hp_deg
  have hv_eq : (fun i : Fin (n + 1) ↦ p.eval (cglNode (n + 1) i)) = v := by
    ext i; exact eval_lagrangeInterpolate_cglNode n v i
  rw [hv_eq] at hmul; exact (congrFun hmul j).symm

/-- Iterated `k`-th derivative nodal evaluation of a CGL Lagrange interpolant `p = ∑ i, v i • ℓ_i`
equals `((D ^ k) *ᵥ v) j` for every `k : ℕ`. -/
theorem eval_iterate_derivative_lagrangeInterpolate_cglNode (n k : ℕ) (v : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) :
    (Polynomial.derivative^[k]
        (∑ i : Fin (n + 1), v i • Lagrange.basis Finset.univ (cglNode (n + 1)) i)).eval
        (cglNode (n + 1) j) =
      ((Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1)) ^ k) *ᵥ v) j := by
  let p := ∑ i : Fin (n + 1), v i • Lagrange.basis Finset.univ (cglNode (n + 1)) i
  let D := Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1))
  have hp_mem : p ∈ Polynomial.degreeLE ℝ n := sum_smul_lagrangeBasis_mem_degreeLE n v
  suffices h : ∀ r : ℕ, (fun i : Fin (n + 1) ↦ (Polynomial.derivative^[r] p).eval
      (cglNode (n + 1) i)) = (D ^ r) *ᵥ v from congrFun (h k) j
  intro r; induction r with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, Matrix.one_mulVec]
    ext i; exact eval_lagrangeInterpolate_cglNode n v i
  | succ r ih =>
    have hdeg_r : (Polynomial.derivative^[r] p).degree < n + 1 := by
      have hle : (Polynomial.derivative^[r] p).degree ≤ p.degree := by
        clear ih; induction r with
        | zero => simp
        | succ m ihm =>
          rw [Function.iterate_succ_apply']; exact Polynomial.degree_derivative_le.trans ihm
      exact lt_of_le_of_lt (hle.trans (Polynomial.mem_degreeLE.mp hp_mem))
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
    have hmul := Lagrange.collocationDiffMatrix_mulVec_eval_poly (injective_cglNode_succ n)
      (cglNode (n + 1)) hdeg_r
    rw [ih, Matrix.mulVec_mulVec, ← pow_succ'] at hmul
    ext i; rw [Function.iterate_succ_apply']; exact (congrFun hmul i).symm

/-- Second-derivative nodal evaluation of a CGL Lagrange interpolant `p = ∑ i, v i • ℓ_i` equals
`((D ^ 2) *ᵥ v) j`. -/
theorem eval_iterate_derivative_two_lagrangeInterpolate_cglNode (n : ℕ) (v : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) :
    (Polynomial.derivative^[2]
        (∑ i : Fin (n + 1), v i • Lagrange.basis Finset.univ (cglNode (n + 1)) i)).eval
        (cglNode (n + 1) j) =
      ((Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1)) ^ 2) *ᵥ v) j :=
  eval_iterate_derivative_lagrangeInterpolate_cglNode n 2 v j

/-- Nilpotency of square CGL collocation differentiation:
`(Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1))) ^ (n + 1) = 0`. -/
theorem collocationDiffMatrix_cglNode_pow_succ_eq_zero (n : ℕ) :
    (Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1))) ^ (n + 1) = 0 := by
  ext j i
  let v : Fin (n + 1) → ℝ := fun r ↦ if r = i then 1 else 0
  have hcol : ((Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1)) ^ (n + 1)) *ᵥ
      v) j =
      (Lagrange.collocationDiffMatrix (cglNode (n + 1)) (cglNode (n + 1)) ^ (n + 1)) j i := by
    simp only [Matrix.mulVec, dotProduct, v]
    rw [Finset.sum_eq_single i (fun r _ hri ↦ by simp [hri])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
  rw [← hcol, ← eval_iterate_derivative_lagrangeInterpolate_cglNode]
  have hp_nat : (∑ r : Fin (n + 1),
      v r • Lagrange.basis Finset.univ (cglNode (n + 1)) r).natDegree < n + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le
      (Polynomial.mem_degreeLE.mp (sum_smul_lagrangeBasis_mem_degreeLE n v)))
  rw [Polynomial.iterate_derivative_eq_zero hp_nat, Polynomial.eval_zero, Matrix.zero_apply]

/-- **G--NI mass bilinear form equivalence**: for nodal vectors `u, v : Fin (n + 1) → ℝ` with
Lagrange interpolants `p, q`, `u ⬝ᵥ (galerkinMassMatrix n *ᵥ v)` equals
`∑ j, w_j * p(x_j) * q(x_j)`. -/
theorem galerkinMassMatrix_bilinear_eq_sum (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    let p := ∑ j : Fin (n + 1), u j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    let q := ∑ j : Fin (n + 1), v j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    u ⬝ᵥ (galerkinMassMatrix n *ᵥ v) =
      ∑ j : Fin (n + 1),
        clenshawCurtisWeight n j * p.eval (cglNode (n + 1) j) * q.eval (cglNode (n + 1) j) := by
  intro p q; rw [dotProduct_mulVec_galerkinMassMatrix]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [eval_lagrangeInterpolate_cglNode n u j, eval_lagrangeInterpolate_cglNode n v j]

/-- **G--NI mass quadratic form equivalence**: for `v : Fin (n + 1) → ℝ` with nodal Lagrange
interpolant `p`, `v ⬝ᵥ (galerkinMassMatrix n *ᵥ v) = ∑ j, w_j * p(x_j) ^ 2`. -/
theorem galerkinMassMatrix_quadratic_eq_sum (n : ℕ) (v : Fin (n + 1) → ℝ) :
    let p := ∑ j : Fin (n + 1), v j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    v ⬝ᵥ (galerkinMassMatrix n *ᵥ v) =
      ∑ j : Fin (n + 1), clenshawCurtisWeight n j * p.eval (cglNode (n + 1) j) ^ 2 := by
  intro p; rw [galerkinMassMatrix_bilinear_eq_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma bilinear_eq_quadrature_of_eq_sum {n : ℕ} (hn : 1 ≤ n) (f g : ℝ[X]) (lhs : ℝ)
    (hlhs : lhs = ∑ j : Fin (n + 1),
      clenshawCurtisWeight n j * f.eval (cglNode (n + 1) j) * g.eval (cglNode (n + 1) j)) :
    lhs = clenshawCurtisQuadrature n ((f * g).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by
  rw [clenshawCurtisQuadrature_eq_sum_clenshawCurtisWeight hn, hlhs]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
      Polynomial.eval_mul]; ring

private lemma bilinear_eq_integral_of_eq_sum (n : ℕ) (f g : ℝ[X]) (lhs : ℝ)
    (hlhs : lhs = ∑ j : Fin (n + 1),
      clenshawCurtisWeight n j * f.eval (cglNode (n + 1) j) * g.eval (cglNode (n + 1) j))
    (hfg : f * g ∈ Polynomial.degreeLE ℝ n) :
    lhs = ∫ x in (-1 : ℝ)..1, f.eval x * g.eval x := by
  have hex := sum_clenshawCurtisWeight_mul_eval_poly n hfg
  simp only [Polynomial.eval_mul] at hex
  rw [hlhs, ← hex]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **G--NI mass bilinear form via `clenshawCurtisQuadrature`**: for `1 ≤ n`,
`u ⬝ᵥ (galerkinMassMatrix n *ᵥ v) = clenshawCurtisQuadrature n ((p * q)|_{[-1, 1]})`. -/
theorem galerkinMassMatrix_bilinear_eq_quadrature {n : ℕ} (hn : 1 ≤ n)
    (u v : Fin (n + 1) → ℝ) :
    let p := ∑ j : Fin (n + 1), u j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    let q := ∑ j : Fin (n + 1), v j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    u ⬝ᵥ (galerkinMassMatrix n *ᵥ v) =
      clenshawCurtisQuadrature n ((p * q).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) :=
  bilinear_eq_quadrature_of_eq_sum hn _ _ _ (galerkinMassMatrix_bilinear_eq_sum n u v)

/-- **Exact continuous `L²` inner product recovery**: when `p * q ∈ Polynomial.degreeLE ℝ n`,
`u ⬝ᵥ (galerkinMassMatrix n *ᵥ v) = ∫ x in (-1 : ℝ)..1, p.eval x * q.eval x`. -/
theorem galerkinMassMatrix_bilinear_eq_integral (n : ℕ) (u v : Fin (n + 1) → ℝ)
    (hpq : (∑ j : Fin (n + 1), u j • Lagrange.basis Finset.univ (cglNode (n + 1)) j) *
        (∑ j : Fin (n + 1), v j • Lagrange.basis Finset.univ (cglNode (n + 1)) j) ∈
      Polynomial.degreeLE ℝ n) :
    let p := ∑ j : Fin (n + 1), u j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    let q := ∑ j : Fin (n + 1), v j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    u ⬝ᵥ (galerkinMassMatrix n *ᵥ v) = ∫ x in (-1 : ℝ)..1, p.eval x * q.eval x :=
  bilinear_eq_integral_of_eq_sum n _ _ _ (galerkinMassMatrix_bilinear_eq_sum n u v) hpq

/-- **G--NI stiffness bilinear form equivalence**: for nodal vectors `u, v : Fin (n + 1) → ℝ` with
Lagrange interpolants `p, q`, `u ⬝ᵥ (galerkinStiffnessMatrix n c *ᵥ v)` equals
`∑ j, c j * clenshawCurtisWeight n j * p'(x_j) * q'(x_j)`. -/
theorem galerkinStiffnessMatrix_bilinear_eq_sum (n : ℕ) (c u v : Fin (n + 1) → ℝ) :
    let p := ∑ j : Fin (n + 1), u j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    let q := ∑ j : Fin (n + 1), v j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    u ⬝ᵥ (galerkinStiffnessMatrix n c *ᵥ v) =
      ∑ j : Fin (n + 1), c j * clenshawCurtisWeight n j *
        p.derivative.eval (cglNode (n + 1) j) * q.derivative.eval (cglNode (n + 1) j) := by
  intro p q; rw [dotProduct_mulVec_galerkinStiffnessMatrix]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [eval_derivative_lagrangeInterpolate_cglNode n u j,
      eval_derivative_lagrangeInterpolate_cglNode n v j]

/-- **G--NI stiffness quadratic form equivalence**: for `v : Fin (n + 1) → ℝ` with nodal Lagrange
interpolant `p`, `v ⬝ᵥ (galerkinStiffnessMatrix n c *ᵥ v) = ∑ j, c j * w_j * p'(x_j) ^ 2`. -/
theorem galerkinStiffnessMatrix_quadratic_eq_sum (n : ℕ) (c v : Fin (n + 1) → ℝ) :
    let p := ∑ j : Fin (n + 1), v j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    v ⬝ᵥ (galerkinStiffnessMatrix n c *ᵥ v) =
      ∑ j : Fin (n + 1),
        c j * clenshawCurtisWeight n j * p.derivative.eval (cglNode (n + 1) j) ^ 2 := by
  intro p; rw [galerkinStiffnessMatrix_bilinear_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **G--NI stiffness bilinear form via `clenshawCurtisQuadrature`**: for `1 ≤ n` and
`a : C(Set.Icc (-1 : ℝ) 1, ℝ)` sampled at CGL nodes, `u ⬝ᵥ (galerkinStiffnessMatrix n c *ᵥ v)`
equals `clenshawCurtisQuadrature n (a * (p' * q')|_{[-1, 1]})`. -/
theorem galerkinStiffnessMatrix_bilinear_eq_quadrature {n : ℕ} (hn : 1 ≤ n)
    (a : C(Set.Icc (-1 : ℝ) 1, ℝ)) (u v : Fin (n + 1) → ℝ) :
    let p := ∑ j : Fin (n + 1), u j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    let q := ∑ j : Fin (n + 1), v j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    let c : Fin (n + 1) → ℝ := fun j ↦ a ⟨cglNode (n + 1) j, cglNode_mem_Icc (n + 1) j⟩
    u ⬝ᵥ (galerkinStiffnessMatrix n c *ᵥ v) =
      clenshawCurtisQuadrature n
        (a * (p.derivative * q.derivative).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by
  intro p q c
  rw [clenshawCurtisQuadrature_eq_sum_clenshawCurtisWeight hn,
    galerkinStiffnessMatrix_bilinear_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [c, ContinuousMap.mul_apply, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply, Polynomial.eval_mul]; ring

/-- **Exact continuous Dirichlet inner product recovery**: for unit weight `c = fun _ ↦ 1`, when
`p' * q' ∈ Polynomial.degreeLE ℝ n`,
`u ⬝ᵥ (galerkinStiffnessMatrix n (fun _ ↦ 1) *ᵥ v) = ∫ x in (-1 : ℝ)..1, p'(x) * q'(x)`. -/
theorem galerkinStiffnessMatrix_bilinear_eq_integral (n : ℕ) (u v : Fin (n + 1) → ℝ)
    (hpq : (∑ j : Fin (n + 1), u j • Lagrange.basis Finset.univ (cglNode (n + 1)) j).derivative *
        (∑ j : Fin (n + 1), v j • Lagrange.basis Finset.univ (cglNode (n + 1)) j).derivative ∈
      Polynomial.degreeLE ℝ n) :
    let p := ∑ j : Fin (n + 1), u j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    let q := ∑ j : Fin (n + 1), v j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    u ⬝ᵥ (galerkinStiffnessMatrix n (fun _ ↦ 1) *ᵥ v) =
      ∫ x in (-1 : ℝ)..1, p.derivative.eval x * q.derivative.eval x :=
  bilinear_eq_integral_of_eq_sum n _ _ _ (by
    simpa only [one_mul] using galerkinStiffnessMatrix_bilinear_eq_sum n (fun _ ↦ 1) u v) hpq

/-- **G--NI biharmonic bilinear form equivalence**: for nodal vectors `u, v : Fin (n + 1) → ℝ` with
Lagrange interpolants `p, q`, `u ⬝ᵥ (galerkinBiharmonicMatrix n *ᵥ v)` equals
`∑ j, clenshawCurtisWeight n j * p''(x_j) * q''(x_j)`. -/
theorem galerkinBiharmonicMatrix_bilinear_eq_sum (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    let p := ∑ j : Fin (n + 1), u j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    let q := ∑ j : Fin (n + 1), v j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    u ⬝ᵥ (galerkinBiharmonicMatrix n *ᵥ v) =
      ∑ j : Fin (n + 1), clenshawCurtisWeight n j *
        (Polynomial.derivative^[2] p).eval (cglNode (n + 1) j) *
        (Polynomial.derivative^[2] q).eval (cglNode (n + 1) j) := by
  intro p q; rw [dotProduct_mulVec_galerkinBiharmonicMatrix]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [eval_iterate_derivative_two_lagrangeInterpolate_cglNode n u j,
      eval_iterate_derivative_two_lagrangeInterpolate_cglNode n v j]

/-- **G--NI biharmonic quadratic form equivalence**: for `v : Fin (n + 1) → ℝ` with nodal Lagrange
interpolant `p`, `v ⬝ᵥ (galerkinBiharmonicMatrix n *ᵥ v) = ∑ j, w_j * p''(x_j) ^ 2`. -/
theorem galerkinBiharmonicMatrix_quadratic_eq_sum (n : ℕ) (v : Fin (n + 1) → ℝ) :
    let p := ∑ j : Fin (n + 1), v j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    v ⬝ᵥ (galerkinBiharmonicMatrix n *ᵥ v) =
      ∑ j : Fin (n + 1),
        clenshawCurtisWeight n j * (Polynomial.derivative^[2] p).eval (cglNode (n + 1) j) ^ 2 := by
  intro p; rw [galerkinBiharmonicMatrix_bilinear_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **G--NI biharmonic bilinear form via `clenshawCurtisQuadrature`**: for `1 ≤ n`,
`u ⬝ᵥ (galerkinBiharmonicMatrix n *ᵥ v) = clenshawCurtisQuadrature n ((p'' * q'')|_{[-1, 1]})`. -/
theorem galerkinBiharmonicMatrix_bilinear_eq_quadrature {n : ℕ} (hn : 1 ≤ n)
    (u v : Fin (n + 1) → ℝ) :
    let p := ∑ j : Fin (n + 1), u j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    let q := ∑ j : Fin (n + 1), v j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    u ⬝ᵥ (galerkinBiharmonicMatrix n *ᵥ v) =
      clenshawCurtisQuadrature n
        ((Polynomial.derivative^[2] p * Polynomial.derivative^[2] q).toContinuousMapOn
          (Set.Icc (-1 : ℝ) 1)) :=
  bilinear_eq_quadrature_of_eq_sum hn _ _ _ (galerkinBiharmonicMatrix_bilinear_eq_sum n u v)

private lemma mulVec_eq_iff_forall_dotProduct {m : ℕ} (x y : Fin m → ℝ) :
    x = y ↔ ∀ v : Fin m → ℝ, v ⬝ᵥ x = v ⬝ᵥ y := by
  refine ⟨fun h v ↦ by rw [h], fun h ↦ ?_⟩
  ext i; have hi := h (fun j ↦ if j = i then 1 else 0); simp only [dotProduct] at hi
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
      (fun hmem ↦ absurd (Finset.mem_univ i) hmem),
    Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
      (fun hmem ↦ absurd (Finset.mem_univ i) hmem)] at hi
  simpa using hi

private lemma eq_sum_lagrangeBasis_of_mem_degreeLE (n : ℕ) {q : ℝ[X]}
    (hq : q ∈ Polynomial.degreeLE ℝ n) :
    q = ∑ j : Fin (n + 1),
      q.eval (cglNode (n + 1) j) • Lagrange.basis Finset.univ (cglNode (n + 1)) j := by
  have hdeg : q.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Polynomial.mem_degreeLE.mp hq)
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
  have hinterp := Lagrange.eq_interpolate (injective_cglNode_succ n).injOn hdeg
  rw [Lagrange.interpolate_apply] at hinterp
  simpa [Polynomial.smul_eq_C_mul] using hinterp

private lemma mulVec_eq_galerkinMassMatrix_mulVec_iff {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (B : ℝ[X] → ℝ[X] → ℝ)
    (hB : ∀ u v : Fin (n + 1) → ℝ, v ⬝ᵥ (A *ᵥ u) = B
      (∑ j : Fin (n + 1), u j • Lagrange.basis Finset.univ (cglNode (n + 1)) j)
      (∑ j : Fin (n + 1), v j • Lagrange.basis Finset.univ (cglNode (n + 1)) j))
    (u f : Fin (n + 1) → ℝ) :
    let p := ∑ j : Fin (n + 1), u j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    A *ᵥ u = galerkinMassMatrix n *ᵥ f ↔ ∀ q ∈ Polynomial.degreeLE ℝ n,
      B p q = ∑ j : Fin (n + 1), clenshawCurtisWeight n j * f j * q.eval (cglNode (n + 1) j) := by
  intro p; rw [mulVec_eq_iff_forall_dotProduct]
  have hrhs : ∀ v : Fin (n + 1) → ℝ,
      let q := ∑ j : Fin (n + 1), v j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
      v ⬝ᵥ (galerkinMassMatrix n *ᵥ f) =
        ∑ j : Fin (n + 1), clenshawCurtisWeight n j * f j * q.eval (cglNode (n + 1) j) := by
    intro v q; rw [galerkinMassMatrix_bilinear_eq_sum n v f]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [eval_lagrangeInterpolate_cglNode n f j]; ring
  constructor
  · intro h q hq
    let v : Fin (n + 1) → ℝ := fun j ↦ q.eval (cglNode (n + 1) j)
    have hv := h v; rw [hB u v, hrhs v, ← eq_sum_lagrangeBasis_of_mem_degreeLE n hq] at hv; exact hv
  · intro h v; rw [hB u v, hrhs v]; exact h _ (sum_smul_lagrangeBasis_mem_degreeLE n v)

/-- **Stiffness G--NI variational equivalence**: for nodal vectors `u, f : Fin (n + 1) → ℝ` with
interpolant `p = ∑ j, u j • ℓ_j`,
`galerkinStiffnessMatrix n c *ᵥ u = galerkinMassMatrix n *ᵥ f` holds if and only if for every
test polynomial `q ∈ Polynomial.degreeLE ℝ n`,
`∑ j, c j * w_j * p'(x_j) * q'(x_j) = ∑ j, w_j * f j * q(x_j)`. -/
theorem galerkinStiffnessMatrix_mulVec_eq_iff_variational (n : ℕ) (c u f : Fin (n + 1) → ℝ) :
    let p := ∑ j : Fin (n + 1), u j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    galerkinStiffnessMatrix n c *ᵥ u = galerkinMassMatrix n *ᵥ f ↔
      ∀ q ∈ Polynomial.degreeLE ℝ n,
        ∑ j : Fin (n + 1), c j * clenshawCurtisWeight n j *
          p.derivative.eval (cglNode (n + 1) j) * q.derivative.eval (cglNode (n + 1) j) =
        ∑ j : Fin (n + 1), clenshawCurtisWeight n j * f j * q.eval (cglNode (n + 1) j) :=
  mulVec_eq_galerkinMassMatrix_mulVec_iff (galerkinStiffnessMatrix n c)
    (fun p q ↦ ∑ j : Fin (n + 1), c j * clenshawCurtisWeight n j *
      p.derivative.eval (cglNode (n + 1) j) * q.derivative.eval (cglNode (n + 1) j))
    (fun u v ↦ by
      rw [galerkinStiffnessMatrix_bilinear_eq_sum n c v u]
      exact Finset.sum_congr rfl fun j _ ↦ by ring) u f

/-- **Biharmonic G--NI variational equivalence**: for nodal vectors `u, f : Fin (n + 1) → ℝ` with
interpolant `p = ∑ j, u j • ℓ_j`,
`galerkinBiharmonicMatrix n *ᵥ u = galerkinMassMatrix n *ᵥ f` holds if and only if for every test
polynomial `q ∈ Polynomial.degreeLE ℝ n`,
`∑ j, w_j * p''(x_j) * q''(x_j) = ∑ j, w_j * f j * q(x_j)`. -/
theorem galerkinBiharmonicMatrix_mulVec_eq_iff_variational (n : ℕ) (u f : Fin (n + 1) → ℝ) :
    let p := ∑ j : Fin (n + 1), u j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    galerkinBiharmonicMatrix n *ᵥ u = galerkinMassMatrix n *ᵥ f ↔
      ∀ q ∈ Polynomial.degreeLE ℝ n,
        ∑ j : Fin (n + 1), clenshawCurtisWeight n j *
          (Polynomial.derivative^[2] p).eval (cglNode (n + 1) j) *
          (Polynomial.derivative^[2] q).eval (cglNode (n + 1) j) =
        ∑ j : Fin (n + 1), clenshawCurtisWeight n j * f j * q.eval (cglNode (n + 1) j) :=
  mulVec_eq_galerkinMassMatrix_mulVec_iff (galerkinBiharmonicMatrix n)
    (fun p q ↦ ∑ j : Fin (n + 1), clenshawCurtisWeight n j *
      (Polynomial.derivative^[2] p).eval (cglNode (n + 1) j) *
      (Polynomial.derivative^[2] q).eval (cglNode (n + 1) j))
    (fun u v ↦ by
      rw [galerkinBiharmonicMatrix_bilinear_eq_sum n v u]
      exact Finset.sum_congr rfl fun j _ ↦ by ring) u f

/-- **Reaction-diffusion / Helmholtz G--NI variational equivalence**: for `α : ℝ` and nodal vectors
`u, f : Fin (n + 1) → ℝ` with interpolant `p = ∑ j, u j • ℓ_j`,
`(α • galerkinMassMatrix n + galerkinStiffnessMatrix n c) *ᵥ u = galerkinMassMatrix n *ᵥ f`
holds if and only if for every test polynomial `q ∈ Polynomial.degreeLE ℝ n`,
`α * (∑ j, w_j * p(x_j) * q(x_j)) + (∑ j, c j * w_j * p'(x_j) * q'(x_j)) =`
`∑ j, w_j * f j * q(x_j)`. -/
theorem galerkinHelmholtz_mulVec_eq_iff_variational (n : ℕ) (α : ℝ) (c u f : Fin (n + 1) → ℝ) :
    let p := ∑ j : Fin (n + 1), u j • Lagrange.basis Finset.univ (cglNode (n + 1)) j
    (α • galerkinMassMatrix n + galerkinStiffnessMatrix n c) *ᵥ u = galerkinMassMatrix n *ᵥ f ↔
      ∀ q ∈ Polynomial.degreeLE ℝ n,
        α * (∑ j : Fin (n + 1),
          clenshawCurtisWeight n j * p.eval (cglNode (n + 1) j) * q.eval (cglNode (n + 1) j)) +
        (∑ j : Fin (n + 1), c j * clenshawCurtisWeight n j *
          p.derivative.eval (cglNode (n + 1) j) * q.derivative.eval (cglNode (n + 1) j)) =
        ∑ j : Fin (n + 1), clenshawCurtisWeight n j * f j * q.eval (cglNode (n + 1) j) :=
  mulVec_eq_galerkinMassMatrix_mulVec_iff
    (α • galerkinMassMatrix n + galerkinStiffnessMatrix n c)
    (fun p q ↦ α * (∑ j : Fin (n + 1),
        clenshawCurtisWeight n j * p.eval (cglNode (n + 1) j) * q.eval (cglNode (n + 1) j)) +
      (∑ j : Fin (n + 1), c j * clenshawCurtisWeight n j *
        p.derivative.eval (cglNode (n + 1) j) * q.derivative.eval (cglNode (n + 1) j)))
    (fun u v ↦ by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        galerkinMassMatrix_bilinear_eq_sum n v u, galerkinStiffnessMatrix_bilinear_eq_sum n c v u]
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      · exact Finset.sum_congr rfl fun j _ ↦ by ring) u f

/-! ### Section 5: Non-Vacuity and Non-Symmetry Sharpness Witnesses -/

/-- Concrete `n = 2` (3-node CGL grid `![-1, 0, 1]`) Clenshaw--Curtis weights witness:
`clenshawCurtisWeight 2 = ![1 / 3, 4 / 3, 1 / 3]` (Simpson's quadrature weights on `[-1, 1]`). -/
theorem cgl_three_clenshawCurtisWeight_witness :
    clenshawCurtisWeight 2 = ![1 / 3, 4 / 3, 1 / 3] := by
  funext j
  rw [clenshawCurtisWeight_eq_cosine_sum (n := 2) (by omega) j]
  have hIcc : Finset.Icc 1 (2 / 2) = {1} := by decide
  rw [hIcc, Finset.sum_singleton]
  fin_cases j <;> dsimp only
  · simp; norm_num
  · simp; norm_num
  · have hcos :
        Real.cos (2 * ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * Real.pi / ((2 : ℕ) : ℝ)) = 1 := by
      rw [show (2 : ℝ) * ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * Real.pi / ((2 : ℕ) : ℝ) =
        2 * Real.pi by norm_num; ring, Real.cos_two_pi]
    rw [hcos]; simp; norm_num

private lemma cgl_three_basis_deriv_eval (i : Fin 3) (x : ℝ) :
    (Lagrange.basis Finset.univ (cglNode 3) i).derivative.eval x =
      if i = 0 then x - 1 / 2 else if i = 1 then -2 * x else x + 1 / 2 := by
  have hcgl := cglNode_three_eq.1
  have hpair : ∀ a b : Fin 3, a ≠ b → Finset.univ.erase i = {a, b} →
      (Lagrange.basis Finset.univ (cglNode 3) i).derivative.eval x =
        (cglNode 3 i - cglNode 3 a)⁻¹ * (cglNode 3 i - cglNode 3 b)⁻¹ *
          ((x - cglNode 3 b) + (x - cglNode 3 a)) := fun a b hab her ↦ by
    have hp : Lagrange.basis Finset.univ (cglNode 3) i =
        Lagrange.basisDivisor (cglNode 3 i) (cglNode 3 a) *
        Lagrange.basisDivisor (cglNode 3 i) (cglNode 3 b) := by
      simp only [Lagrange.basis, her]; rw [Finset.prod_pair hab]
    rw [hp]
    simp only [Lagrange.basisDivisor, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      zero_add, Polynomial.derivative_X_sub_C, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    ring
  fin_cases i
  · rw [hpair 1 2 (by decide) (by decide), hcgl]; simp; ring
  · rw [hpair 0 2 (by decide) (by decide), hcgl]; simp; ring
  · rw [hpair 0 1 (by decide) (by decide), hcgl]; simp; norm_num; ring

private lemma cgl_three_collocationDiffMatrix_entry (j i : Fin 3) :
    Lagrange.collocationDiffMatrix (cglNode 3) (cglNode 3) j i =
      ![![-3 / 2, 2, -1 / 2], ![-1 / 2, 0, 1 / 2], ![1 / 2, -2, 3 / 2]] j i := by
  have hcgl := cglNode_three_eq.1
  rw [Lagrange.collocationDiffMatrix_apply, cgl_three_basis_deriv_eval, hcgl]
  fin_cases j <;> fin_cases i <;> simp <;> norm_num

/-- **First-order non-symmetry sharpness witness on `cglNode 3` (`n = 2`)**: the 3-node CGL
collocation differentiation matrix `D = Lagrange.collocationDiffMatrix (cglNode 3) (cglNode 3)` is
not symmetric (`D 0 1 = 2 ≠ -1 / 2 = D 1 0`), contrasting with
`(galerkinStiffnessMatrix 2 c).IsSymm`. -/
theorem cgl_three_collocationDiffMatrix_not_isSymm :
    let D := Lagrange.collocationDiffMatrix (cglNode 3) (cglNode 3)
    ¬ D.IsSymm ∧ D 0 1 = 2 ∧ D 1 0 = -1 / 2 ∧
      ∀ c : Fin 3 → ℝ, (galerkinStiffnessMatrix 2 c).IsSymm := by
  intro D; dsimp only [D]
  have h01 : Lagrange.collocationDiffMatrix (cglNode 3) (cglNode 3) 0 1 = 2 := by
    rw [cgl_three_collocationDiffMatrix_entry]; norm_num
  have h10 : Lagrange.collocationDiffMatrix (cglNode 3) (cglNode 3) 1 0 = -1 / 2 := by
    rw [cgl_three_collocationDiffMatrix_entry]; norm_num
  refine ⟨fun hsym ↦ ?_, h01, h10, galerkinStiffnessMatrix_isSymm 2⟩
  have h01' := congrFun (congrFun hsym 0) 1
  rw [Matrix.transpose_apply, h10, h01] at h01'; norm_num at h01'

/-- **Second-order non-symmetry sharpness witness on `cglNode 3` (`n = 2`)**: `D ^ 2` has constant
rows `(1, -2, 1)` and is not symmetric (`(D ^ 2) 0 1 = -2 ≠ 1 = (D ^ 2) 1 0`), contrasting with
`(galerkinBiharmonicMatrix 2).IsSymm`. -/
theorem cgl_three_collocationDiffMatrix_sq_not_isSymm :
    let D := Lagrange.collocationDiffMatrix (cglNode 3) (cglNode 3)
    ¬ (D ^ 2).IsSymm ∧ (D ^ 2) 0 1 = -2 ∧ (D ^ 2) 1 0 = 1 ∧
      (galerkinBiharmonicMatrix 2).IsSymm := by
  intro D; dsimp only [D]
  have hsq01 : (Lagrange.collocationDiffMatrix (cglNode 3) (cglNode 3) ^ 2) 0 1 = -2 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [cgl_three_collocationDiffMatrix_entry]; norm_num
  have hsq10 : (Lagrange.collocationDiffMatrix (cglNode 3) (cglNode 3) ^ 2) 1 0 = 1 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [cgl_three_collocationDiffMatrix_entry]; norm_num
  refine ⟨fun hsym ↦ ?_, hsq01, hsq10, galerkinBiharmonicMatrix_isSymm 2⟩
  have h01' := congrFun (congrFun hsym 0) 1
  rw [Matrix.transpose_apply, hsq10, hsq01] at h01'; norm_num at h01'

/-- **3-node CGL biharmonic witness (`n = 2`)**: on `cglNode 3`, `D ^ 4 = 0` by degree-`2`
nilpotency (`D ^ 3 = 0`), whereas the G--NI biharmonic matrix `galerkinBiharmonicMatrix 2` is
symmetric, positive semidefinite, and nonzero (`galerkinBiharmonicMatrix 2 0 0 = 2`). -/
theorem cgl_three_biharmonic_sharpness_witness :
    let D := Lagrange.collocationDiffMatrix (cglNode 3) (cglNode 3)
    D ^ 4 = 0 ∧ (galerkinBiharmonicMatrix 2).IsSymm ∧
      (galerkinBiharmonicMatrix 2).PosSemidef ∧ galerkinBiharmonicMatrix 2 0 0 = 2 := by
  intro D
  have hD3 : D ^ 3 = 0 := collocationDiffMatrix_cglNode_pow_succ_eq_zero 2
  have hD4 : D ^ 4 = 0 := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, hD3, zero_mul]
  have hsq : ∀ r : Fin 3,
      (Lagrange.collocationDiffMatrix (cglNode 3) (cglNode 3) ^ 2) r 0 = 1 := fun r ↦ by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [cgl_three_collocationDiffMatrix_entry]
    fin_cases r <;> norm_num
  have hB00 : galerkinBiharmonicMatrix 2 0 0 = 2 := by
    rw [galerkinBiharmonicMatrix_apply, Fin.sum_univ_three, cgl_three_clenshawCurtisWeight_witness]
    have h0 := hsq 0; have h1 := hsq 1; have h2 := hsq 2
    change ![1 / 3, 4 / 3, 1 / 3] 0 * _ * _ + ![1 / 3, 4 / 3, 1 / 3] 1 * _ * _ +
      ![1 / 3, 4 / 3, 1 / 3] 2 * _ * _ = 2
    rw [h0, h1, h2]; norm_num
  exact ⟨hD4, galerkinBiharmonicMatrix_isSymm 2,
    galerkinBiharmonicMatrix_posSemidef (n := 2) (by omega), hB00⟩

private lemma iterate_derivative_add (k : ℕ) (p q : ℝ[X]) :
    Polynomial.derivative^[k] (p + q) =
      Polynomial.derivative^[k] p + Polynomial.derivative^[k] q := by
  induction k with
  | zero => simp
  | succ k ih => simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_add]

private lemma iterate_derivative_four_lagrangeBasis_five (i : Fin 5) :
    Polynomial.derivative^[4] (Lagrange.basis Finset.univ (cglNode 5) i) =
      Polynomial.C (24 * ∏ r ∈ Finset.univ.erase i, (cglNode 5 i - cglNode 5 r)⁻¹) := by
  let L := Lagrange.basis Finset.univ (cglNode 5) i
  have hL_nat : L.natDegree ≤ 4 :=
    Polynomial.natDegree_le_of_degree_le
      (Polynomial.mem_degreeLE.mp (lagrangeBasis_cglNode_mem_degreeLE 4 i))
  have hcoeff4 : L.coeff 4 = ∏ r ∈ Finset.univ.erase i, (cglNode 5 i - cglNode 5 r)⁻¹ := by
    have hprod_eq : L =
        Polynomial.C (∏ r ∈ Finset.univ.erase i, (cglNode 5 i - cglNode 5 r)⁻¹) *
          ∏ r ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (cglNode 5 r)) := by
      simp only [L, Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, map_prod]
    rw [hprod_eq, Polynomial.coeff_C_mul]
    have hmonic : (∏ r ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (cglNode 5 r))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C _
    have hnat_monic :
        (∏ r ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (cglNode 5 r))).natDegree = 4 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C _]
      simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    rw [← hnat_monic, ← Polynomial.leadingCoeff, hmonic.leadingCoeff, mul_one]
  have hrem_nat : (L - Polynomial.C (L.coeff 4) * Polynomial.X ^ 4).natDegree < 4 := by
    have hdeg_le : (L - Polynomial.C (L.coeff 4) * Polynomial.X ^ 4).degree ≤ 3 := by
      refine (Polynomial.degree_le_iff_coeff_zero _ 3).mpr fun m hm ↦ ?_
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
      rcases eq_or_ne m 4 with rfl | hm4
      · simp
      · have hm_gt : 3 < m := WithBot.coe_lt_coe.mp hm
        rw [ite_eq_right hm4, sub_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hL_nat (by omega))
    exact Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hdeg_le)
  change Polynomial.derivative^[4] L = _
  rw [show L = Polynomial.C (L.coeff 4) * Polynomial.X ^ 4 +
      (L - Polynomial.C (L.coeff 4) * Polynomial.X ^ 4) by ring,
    iterate_derivative_add, Polynomial.iterate_derivative_eq_zero hrem_nat, add_zero,
    Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_succ_apply', Function.iterate_zero, id_eq]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_X_pow, Nat.cast_ofNat, Nat.reduceSub, pow_zero, mul_one]
  rw [hcoeff4]
  simp only [← Polynomial.C_mul]
  congr 1; ring

/-- **Minimal 5-node (`n = 4`) fourth-order non-symmetry sharpness witness**: on `cglNode 5` (the
smallest CGL grid supporting non-vanishing quartic polynomials), neither `D ^ 4` nor
`M * D ^ 4` is symmetric (`(D ^ 4) 0 1 = -48 ≠ 24 = (D ^ 4) 1 0`), contrasting with
`(galerkinBiharmonicMatrix 4).IsSymm`. -/
theorem cgl_five_collocationDiffMatrix_pow_four_not_isSymm :
    let D := Lagrange.collocationDiffMatrix (cglNode 5) (cglNode 5)
    ¬ (D ^ 4).IsSymm ∧ (D ^ 4) 0 1 = -48 ∧ (D ^ 4) 1 0 = 24 ∧
      ¬ (galerkinMassMatrix 4 * D ^ 4).IsSymm ∧ (galerkinBiharmonicMatrix 4).IsSymm := by
  intro D
  have hD4_entry : ∀ j i : Fin 5,
      (D ^ 4) j i = 24 * ∏ r ∈ Finset.univ.erase i, (cglNode 5 i - cglNode 5 r)⁻¹ := fun j i ↦ by
    let v : Fin 5 → ℝ := fun r ↦ if r = i then 1 else 0
    have hcol : ((D ^ 4) *ᵥ v) j = (D ^ 4) j i := by
      simp only [Matrix.mulVec, dotProduct, v]
      rw [Finset.sum_eq_single i (fun r _ hri ↦ by simp [hri])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
    have hp_eq : (∑ r : Fin 5, v r • Lagrange.basis Finset.univ (cglNode 5) r) =
        Lagrange.basis Finset.univ (cglNode 5) i := by
      rw [Finset.sum_eq_single i (fun r _ hri ↦ by simp [v, hri])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [v]
    rw [← hcol, ← eval_iterate_derivative_lagrangeInterpolate_cglNode 4 4 v j, hp_eq,
      iterate_derivative_four_lagrangeBasis_five i, Polynomial.eval_C]
  have hx0 : cglNode 5 0 = -1 := cglNode_zero (by omega)
  have hx1 : cglNode 5 1 = -Real.sqrt 2 / 2 := by
    rw [cglNode_of_two_le (by omega)]
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
    rw [show (1 : ℝ) / (5 - 1) * Real.pi = Real.pi / 4 by ring, Real.cos_pi_div_four]; ring
  have hx2 : cglNode 5 2 = 0 := by
    rw [cglNode_of_two_le (by omega)]
    simp only [Fin.val_two, Nat.cast_ofNat]
    rw [show (2 : ℝ) / (5 - 1) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two, neg_zero]
  have hx3 : cglNode 5 3 = Real.sqrt 2 / 2 := by
    rw [cglNode_of_two_le (by omega), show ((3 : Fin 5) : ℝ) = 3 from rfl, Nat.cast_ofNat,
      show (3 : ℝ) / (5 - 1) * Real.pi = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]; ring
  have hx4 : cglNode 5 4 = 1 := cglNode_last (by omega)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have her0 : (Finset.univ : Finset (Fin 5)).erase 0 = {1, 2, 3, 4} := by decide
  have her1 : (Finset.univ : Finset (Fin 5)).erase 1 = {0, 2, 3, 4} := by decide
  have h10 : (D ^ 4) 1 0 = 24 := by
    rw [hD4_entry 1 0, her0, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton, hx0, hx1, hx2, hx3, hx4]
    have h1 : (-1 - -Real.sqrt 2 / 2) * (-1 - Real.sqrt 2 / 2) = 1 / 2 := by
      calc (-1 - -Real.sqrt 2 / 2) * (-1 - Real.sqrt 2 / 2) = 1 - Real.sqrt 2 ^ 2 / 4 := by ring
        _ = 1 / 2 := by rw [hsq2]; norm_num
    calc 24 * ((-1 - -Real.sqrt 2 / 2)⁻¹ * ((-1 - 0)⁻¹ *
          ((-1 - Real.sqrt 2 / 2)⁻¹ * (-1 - 1)⁻¹)))
        = 24 * (((-1 - -Real.sqrt 2 / 2) * (-1 - Real.sqrt 2 / 2))⁻¹ * (1 / 2)) := by norm_num; ring
      _ = 24 := by rw [h1]; norm_num
  have h01 : (D ^ 4) 0 1 = -48 := by
    rw [hD4_entry 0 1, her1, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton, hx0, hx1, hx2, hx3, hx4]
    have h1 : (-Real.sqrt 2 / 2 - -1) * (-Real.sqrt 2 / 2 - 1) = -1 / 2 := by
      calc (-Real.sqrt 2 / 2 - -1) * (-Real.sqrt 2 / 2 - 1) = Real.sqrt 2 ^ 2 / 4 - 1 := by ring
        _ = -1 / 2 := by rw [hsq2]; norm_num
    have h2 : (-Real.sqrt 2 / 2 - 0) * (-Real.sqrt 2 / 2 - Real.sqrt 2 / 2) = 1 := by
      calc (-Real.sqrt 2 / 2 - 0) * (-Real.sqrt 2 / 2 - Real.sqrt 2 / 2)
          = Real.sqrt 2 ^ 2 / 2 := by ring
        _ = 1 := by rw [hsq2]; norm_num
    calc 24 * ((-Real.sqrt 2 / 2 - -1)⁻¹ * ((-Real.sqrt 2 / 2 - 0)⁻¹ *
          ((-Real.sqrt 2 / 2 - Real.sqrt 2 / 2)⁻¹ * (-Real.sqrt 2 / 2 - 1)⁻¹)))
        = 24 * (((-Real.sqrt 2 / 2 - -1) * (-Real.sqrt 2 / 2 - 1))⁻¹ *
          ((-Real.sqrt 2 / 2 - 0) * (-Real.sqrt 2 / 2 - Real.sqrt 2 / 2))⁻¹) := by norm_num; ring
      _ = -48 := by rw [h1, h2]; norm_num
  have hnot_D4 : ¬ (D ^ 4).IsSymm := fun hsym ↦ by
    have h := congrFun (congrFun hsym 0) 1; rw [Matrix.transpose_apply, h10, h01] at h; linarith
  have hw0 : clenshawCurtisWeight 4 0 = 1 / 15 := by
    rw [clenshawCurtisWeight_eq_cosine_sum (n := 4) (by omega) 0]
    rw [show Finset.Icc 1 (4 / 2) = {1, 2} by decide, Finset.sum_pair (by decide)]; simp; norm_num
  have hw1 : clenshawCurtisWeight 4 1 = 8 / 15 := by
    rw [clenshawCurtisWeight_eq_cosine_sum (n := 4) (by omega) 1]
    have hIcc : Finset.Icc 1 (4 / 2) = {1, 2} := by decide
    have hcos : Real.cos (2 * ((1 : ℕ) : ℝ) * ((1 : Fin 5) : ℝ) * Real.pi / ((4 : ℕ) : ℝ)) = 0 := by
      rw [show (2 : ℝ) * ((1 : ℕ) : ℝ) * ((1 : Fin 5) : ℝ) * Real.pi / ((4 : ℕ) : ℝ) =
        Real.pi / 2 by norm_num; ring, Real.cos_pi_div_two]
    rw [hIcc, Finset.sum_pair (by decide), hcos]; simp; norm_num
  have hnot_MD4 : ¬ (galerkinMassMatrix 4 * D ^ 4).IsSymm := fun hsym ↦ by
    have h := congrFun (congrFun hsym 0) 1; rw [Matrix.transpose_apply] at h
    simp only [galerkinMassMatrix_def, Matrix.diagonal_mul] at h
    rw [hw0, hw1, h01, h10] at h; norm_num at h
  exact ⟨hnot_D4, h01, h10, hnot_MD4, galerkinBiharmonicMatrix_isSymm 4⟩

end Polynomial.Chebyshev

end
