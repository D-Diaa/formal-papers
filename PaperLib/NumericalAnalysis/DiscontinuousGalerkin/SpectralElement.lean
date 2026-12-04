module

public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Reference Gauss–Legendre Identities and Weak-to-Strong Spectral Element Operators

Reusable Discontinuous Galerkin Spectral Element Method (DGSEM) infrastructure on the symmetric
reference interval `[-1, 1]`, extending `NodalAdvection` and `SummationByParts.CurvilinearTensor`:

1. **Complementary symmetric reference Gauss–Legendre identities**:
   `glRefNodes_eq_two_mul_sub_one`, `glRefNodes_mem_Icc`, Lagrange-integral weight identity
   `glRefWeights_eq_integral_lagrange`, and explicit formulas for `N = 0, 1, 2`
   (`SummationByParts.glRefNodes` / `SummationByParts.glRefWeights`).
2. **Scaled nodal basis and weak-form collocation differentiation matrix**: `scaledLagrange`
   ($\hat{\ell}_i = \ell_i / \omega_i$) and `collocDiffMatrix`
   ($\hat{D}_{ij} = -(\omega_j / \omega_i)\,\ell'_i(\xi_j)$), expressed in terms of
   `diffMatrix1D`.
3. **Weak-to-strong summation-by-parts equivalence and free-stream preservation**: discrete
   integration-by-parts equivalence over any real module `E` for arbitrary distinct nodes and
   weights exact of degree `2 * N - 1`, exact derivative reproduction for polynomials of degree at
   most `N`, specialization to Gauss–Legendre (`SummationByParts.glRefNodes`,
   `SummationByParts.glRefWeights`) and GLL (`gllPhysNodes (-1) 1`, `gllRefWeights`) rules,
   constant free-stream metric identity, and non-vacuity / weight-ratio sharpness witnesses at
   `N = 2`.

## Main declarations

* `NumericalAnalysis.SummationByParts.glRefNodes_eq_two_mul_sub_one`,
  `NumericalAnalysis.SummationByParts.glRefNodes_mem_Icc`,
  `NumericalAnalysis.SummationByParts.glRefWeights_eq_integral_lagrange`,
  `NumericalAnalysis.SummationByParts.glRefNodes_zero_zero`,
  `NumericalAnalysis.SummationByParts.glRefWeights_zero_zero`,
  `NumericalAnalysis.SummationByParts.glRefNodes_one_zero`,
  `NumericalAnalysis.SummationByParts.glRefNodes_one_one`,
  `NumericalAnalysis.SummationByParts.glRefWeights_one_zero`,
  `NumericalAnalysis.SummationByParts.glRefWeights_one_one`,
  `NumericalAnalysis.SummationByParts.glRefNodes_two`,
  `NumericalAnalysis.SummationByParts.glRefWeights_two`.
* `NumericalAnalysis.DiscontinuousGalerkin.scaledLagrange`,
  `NumericalAnalysis.DiscontinuousGalerkin.collocDiffMatrix`,
  `NumericalAnalysis.DiscontinuousGalerkin.collocDiffMatrix_eq_neg_div_mul_diffMatrix1D`,
  `NumericalAnalysis.DiscontinuousGalerkin.collocDiffMatrix_add_boundary_eq_diffMatrix1D`,
  `NumericalAnalysis.DiscontinuousGalerkin.collocDiffMatrix_add_boundary_poly`,
  `NumericalAnalysis.DiscontinuousGalerkin.collocDiffMatrix_add_boundary_eq_diffMatrix1D_gl`,
  `NumericalAnalysis.DiscontinuousGalerkin.collocDiffMatrix_add_boundary_eq_diffMatrix1D_gll`,
  `NumericalAnalysis.DiscontinuousGalerkin.sum_collocDiffMatrix_add_boundary_eq_zero`,
  `NumericalAnalysis.DiscontinuousGalerkin.sum_collocDiffMatrix_add_boundary_gl`,
  `NumericalAnalysis.DiscontinuousGalerkin.witness_freeStream_gl_two`,
  `NumericalAnalysis.DiscontinuousGalerkin.witness_not_freeStream_transposedRatio_gl_two`.
-/

@[expose] public section

open scoped BigOperators Polynomial

/-! ### Complementary reference Gauss–Legendre identities on `[-1, 1]` -/

namespace NumericalAnalysis.SummationByParts

section ReferenceGaussLegendre

/-- Explicit affine formula `glRefNodes N i = 2 * Quadrature.gaussLegendreUnitNodes N i - 1`. -/
theorem glRefNodes_eq_two_mul_sub_one (N : ℕ) (i : Fin (N + 1)) :
    glRefNodes N i = 2 * Quadrature.gaussLegendreUnitNodes N i - 1 := by
  rw [glRefNodes_apply, DiscontinuousGalerkin.affineFromUnit_apply]
  ring

/-- Every reference Gauss–Legendre node lies in the closed interval `[-1, 1]`. -/
theorem glRefNodes_mem_Icc (N : ℕ) (i : Fin (N + 1)) : glRefNodes N i ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (glRefNodes_mem_Ioo N i)

/-- Each reference Gauss–Legendre weight equals the integral over `[-1, 1]` of the corresponding
Lagrange basis polynomial on `glRefNodes N`. -/
theorem glRefWeights_eq_integral_lagrange (N : ℕ) (i : Fin (N + 1)) :
    glRefWeights N i =
      ∫ x in (-1 : ℝ)..1, (Lagrange.basis Finset.univ (glRefNodes N) i).eval x := by
  let ℓ : ℝ[X] := Lagrange.basis Finset.univ (glRefNodes N) i
  have hdeg_le : ℓ.natDegree ≤ 2 * N + 1 := by
    have hd := Lagrange.natDegree_basis (s := (Finset.univ : Finset (Fin (N + 1))))
      (injective_glRefNodes N).injOn (Finset.mem_univ i)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hd
    change ℓ.natDegree = N at hd
    omega
  rw [← glRefWeights_exact N hdeg_le]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Lagrange.eval_basis_self (injective_glRefNodes N).injOn (Finset.mem_univ i), mul_one]
  have hzero : ∑ j ∈ Finset.univ.erase i, glRefWeights N j * ℓ.eval (glRefNodes N j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Lagrange.eval_basis_of_ne (Finset.mem_erase.mp hj).1.symm (Finset.mem_univ j), mul_zero]
  rw [hzero, add_zero]

/-! #### Explicit low-order Gauss–Legendre reference nodes and weights (`N = 0, 1, 2`) -/

/-- The unique `1`-point Gauss–Legendre node on `[-1, 1]` is `0`. -/
@[grind =]
theorem glRefNodes_zero_zero' : glRefNodes 0 0 = 0 := by
  rw [glRefNodes_eq_two_mul_sub_one, Quadrature.gaussLegendreUnitNodes_zero_zero]
  norm_num

/-- The unique `1`-point Gauss–Legendre weight on `[-1, 1]` is `2`. -/
@[grind =]
theorem glRefWeights_zero_zero' : glRefWeights 0 0 = 2 := by
  rw [glRefWeights_apply, Quadrature.gaussLegendreUnitRule_zero_weights_zero]
  norm_num

/-- First node of the `2`-point Gauss–Legendre rule on `[-1, 1]`: `-1 / √3`. -/
private theorem glRefNodes_one_zero : glRefNodes 1 0 = -(1 / Real.sqrt 3) := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [glRefNodes_eq_two_mul_sub_one, Quadrature.gaussLegendreUnitNodes_one_zero]
  field_simp [hpos.ne']
  ring

/-- Second node of the `2`-point Gauss–Legendre rule on `[-1, 1]`: `1 / √3`. -/
private theorem glRefNodes_one_one : glRefNodes 1 1 = 1 / Real.sqrt 3 := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [glRefNodes_eq_two_mul_sub_one, Quadrature.gaussLegendreUnitNodes_one_one]
  field_simp [hpos.ne']
  ring

/-- First weight of the `2`-point Gauss–Legendre rule on `[-1, 1]`: `1`. -/
@[grind =]
theorem glRefWeights_one_zero' : glRefWeights 1 0 = 1 := by
  rw [glRefWeights_apply, Quadrature.gaussLegendreUnitRule_one_weights_zero]
  norm_num

/-- Second weight of the `2`-point Gauss–Legendre rule on `[-1, 1]`: `1`. -/
@[grind =]
theorem glRefWeights_one_one' : glRefWeights 1 1 = 1 := by
  rw [glRefWeights_apply, Quadrature.gaussLegendreUnitRule_one_weights_one]
  norm_num

private theorem shiftedLegendreReal_three_eval (x : ℝ) :
    (Quadrature.shiftedLegendreReal 3).eval x = -(20 * x ^ 3 - 30 * x ^ 2 + 12 * x - 1) := by
  have hc41 : Nat.choose 4 1 = 4 := by decide
  have hc52 : Nat.choose 5 2 = 10 := by decide
  have hc53 : Nat.choose 5 3 = 10 := by decide
  have hc63 : Nat.choose 6 3 = 20 := by decide
  simp only [Quadrature.shiftedLegendreReal_def, Polynomial.shiftedLegendre, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [hc41, hc52, hc53, hc63]
  ring

private theorem gaussLegendreUnitNodes_two_eq :
    Quadrature.gaussLegendreUnitNodes 2 =
      ![(1 - Real.sqrt (3 / 5)) / 2, 1 / 2, (1 + Real.sqrt (3 / 5)) / 2] := by
  let r : ℝ := Real.sqrt (3 / 5)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  let ξ : Fin 3 → ℝ := ![(1 - r) / 2, 1 / 2, (1 + r) / 2]
  have hmono : StrictMono ξ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · change (1 - r) / 2 < 1 / 2; linarith
    · change (1 - r) / 2 < (1 + r) / 2; linarith
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
    · change 1 / 2 < (1 + r) / 2; linarith
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  have hroot : ∀ j : Fin 3, (Quadrature.shiftedLegendreReal 3).eval (ξ j) = 0 := by
    intro j
    fin_cases j
    · change (Quadrature.shiftedLegendreReal 3).eval ((1 - r) / 2) = 0
      rw [shiftedLegendreReal_three_eval]; linear_combination (5 / 2 * r) * hr_sq
    · change (Quadrature.shiftedLegendreReal 3).eval (1 / 2) = 0
      rw [shiftedLegendreReal_three_eval]; norm_num
    · change (Quadrature.shiftedLegendreReal 3).eval ((1 + r) / 2) = 0
      rw [shiftedLegendreReal_three_eval]; linear_combination (-5 / 2 * r) * hr_sq
  exact (Quadrature.eq_gaussLegendreUnitNodes_of_strictMono_roots hmono hroot).symm

/-- Explicit node vector of the `3`-point (`N = 2`) Gauss–Legendre rule on `[-1, 1]`:
`![-√(3 / 5), 0, √(3 / 5)]`. -/
theorem glRefNodes_two :
    glRefNodes 2 = ![-Real.sqrt (3 / 5), 0, Real.sqrt (3 / 5)] := by
  ext i
  rw [glRefNodes_eq_two_mul_sub_one, gaussLegendreUnitNodes_two_eq]
  fin_cases i <;> simp <;> ring

private theorem gaussLegendreUnitRule_two_weights_eq :
    (Quadrature.gaussLegendreUnitRule 2).weights = ![(5 / 18 : ℝ), 4 / 9, 5 / 18] := by
  let r : ℝ := Real.sqrt (3 / 5)
  let w : Fin 3 → ℝ := ![(5 / 18 : ℝ), 4 / 9, 5 / 18]
  have hw0 : w 0 = 5 / 18 := rfl
  have hw1 : w 1 = 4 / 9 := rfl
  have hw2 : w 2 = 5 / 18 := rfl
  let Q : Quadrature.UnitRule 3 := ⟨Quadrature.gaussLegendreUnitNodes 2, w⟩
  have hQ : Q.IsExactOfDegree 2 := Quadrature.UnitRule.isExactOfDegree_iff_pow.mpr fun k hk ↦ by
    have hr_sq : r ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
    have h0 : Quadrature.gaussLegendreUnitNodes 2 0 = (1 - r) / 2 := by
      rw [gaussLegendreUnitNodes_two_eq]; rfl
    have h1 : Quadrature.gaussLegendreUnitNodes 2 1 = 1 / 2 := by
      rw [gaussLegendreUnitNodes_two_eq]; rfl
    have h2 : Quadrature.gaussLegendreUnitNodes 2 2 = (1 + r) / 2 := by
      rw [gaussLegendreUnitNodes_two_eq]; rfl
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl
    · simp only [Q, Quadrature.UnitRule.eval_apply, Fin.sum_univ_three, hw0, hw1, hw2, smul_eq_mul,
        pow_zero, Nat.cast_zero]
      norm_num
    · simp only [Q, Quadrature.UnitRule.eval_apply, Fin.sum_univ_three, h0, h1, h2, hw0, hw1, hw2,
        smul_eq_mul, pow_one, Nat.cast_one]
      ring
    · simp only [Q, Quadrature.UnitRule.eval_apply, Fin.sum_univ_three, h0, h1, h2, hw0, hw1, hw2,
        smul_eq_mul, Nat.cast_ofNat]
      linear_combination (5 / 36) * hr_sq
  have hEq : Q = Quadrature.gaussLegendreUnitRule 2 :=
    Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree
      (Quadrature.injective_gaussLegendreUnitNodes 2) hQ
  exact (congrArg Quadrature.UnitRule.weights hEq).symm

/-- Explicit quadrature weight vector of the `3`-point (`N = 2`) Gauss–Legendre rule on
`[-1, 1]`: `![5 / 9, 8 / 9, 5 / 9]`. -/
theorem glRefWeights_two :
    glRefWeights 2 = ![(5 / 9 : ℝ), 8 / 9, 5 / 9] := by
  ext i
  rw [glRefWeights_apply, gaussLegendreUnitRule_two_weights_eq]
  fin_cases i <;> norm_num

end ReferenceGaussLegendre

end NumericalAnalysis.SummationByParts

namespace NumericalAnalysis.DiscontinuousGalerkin

/-! ### Scaled nodal basis and weak-form collocation differentiation matrix -/

section CollocDiffMatrix

/-- Weight-scaled Lagrange nodal basis function $\hat{\ell}_i(t) = \ell_i(t) / \omega_i$. -/
noncomputable def scaledLagrange {N : ℕ} (ξ w : Fin (N + 1) → ℝ) (i : Fin (N + 1)) (t : ℝ) : ℝ :=
  (Lagrange.basis Finset.univ ξ i).eval t / w i

theorem scaledLagrange_def {N : ℕ} (ξ w : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    scaledLagrange ξ w i = fun t ↦ (Lagrange.basis Finset.univ ξ i).eval t / w i := rfl

@[simp, grind =]
theorem scaledLagrange_apply {N : ℕ} (ξ w : Fin (N + 1) → ℝ) (i : Fin (N + 1)) (t : ℝ) :
    scaledLagrange ξ w i t = (Lagrange.basis Finset.univ ξ i).eval t / w i := rfl

/-- Weak-form DGSEM collocation differentiation matrix
$\hat{D}_{ij} = -(\omega_j / \omega_i)\,\ell'_i(\xi_j)$. -/
noncomputable def collocDiffMatrix {N : ℕ} (ξ w : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ -(w j / w i) * (Lagrange.basis Finset.univ ξ i).derivative.eval (ξ j)

theorem collocDiffMatrix_def {N : ℕ} (ξ w : Fin (N + 1) → ℝ) :
    collocDiffMatrix ξ w =
      Matrix.of fun i j ↦ -(w j / w i) * (Lagrange.basis Finset.univ ξ i).derivative.eval (ξ j) :=
  rfl

@[simp, grind =]
theorem collocDiffMatrix_apply {N : ℕ} (ξ w : Fin (N + 1) → ℝ) (i j : Fin (N + 1)) :
    collocDiffMatrix ξ w i j =
      -(w j / w i) * (Lagrange.basis Finset.univ ξ i).derivative.eval (ξ j) := rfl

/-- Entrywise identification of `collocDiffMatrix` with `-((w j / w i) * diffMatrix1D ξ j i)`. -/
theorem collocDiffMatrix_eq_neg_div_mul_diffMatrix1D {N : ℕ} (ξ w : Fin (N + 1) → ℝ)
    (i j : Fin (N + 1)) :
    collocDiffMatrix ξ w i j = -((w j / w i) * diffMatrix1D ξ j i) := by
  rw [collocDiffMatrix_apply, diffMatrix1D_apply]
  ring

end CollocDiffMatrix

/-! ### Weak-to-strong summation-by-parts equivalence and free-stream preservation -/

section WeakStrongSBP

private theorem poly_eval_intervalIntegrable (p : ℝ[X]) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ p.eval x) MeasureTheory.volume a b :=
  (continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt).intervalIntegrable a b

private theorem collocDiffMatrix_add_boundary_scalar {N : ℕ} {ξ w : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (hw : ∀ i, w i ≠ 0)
    (hQ : ∀ p : ℝ[X], p.natDegree ≤ 2 * N - 1 →
      ∫ x in (-1 : ℝ)..1, p.eval x = ∑ j : Fin (N + 1), w j * p.eval (ξ j))
    (i : Fin (N + 1)) (f : Fin (N + 1) → ℝ) :
    ∑ k : Fin (N + 1), collocDiffMatrix ξ w i k * f k +
        scaledLagrange ξ w i 1 * Lagrange.nodalReconstruct ξ f 1 -
        scaledLagrange ξ w i (-1) * Lagrange.nodalReconstruct ξ f (-1) =
      ∑ k : Fin (N + 1), diffMatrix1D ξ i k * f k := by
  let p : ℝ[X] := Lagrange.interpolate Finset.univ ξ f
  let l_i : ℝ[X] := Lagrange.basis Finset.univ ξ i
  have hp_deg : p.natDegree ≤ N := by
    rcases eq_or_ne p 0 with hp0 | hp0
    · simp [hp0]
    · have hlt : p.degree < (Finset.univ : Finset (Fin (N + 1))).card :=
        Lagrange.degree_interpolate_lt f hξ.injOn
      rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_eq_natDegree hp0] at hlt
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
  have hl_deg : l_i.natDegree ≤ N := by
    have hd := Lagrange.natDegree_basis (s := (Finset.univ : Finset (Fin (N + 1)))) hξ.injOn
      (Finset.mem_univ i)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hd
    exact hd.le
  have hp_eval : ∀ t : ℝ, p.eval t = Lagrange.nodalReconstruct ξ f t := fun t ↦ by
    simp only [p, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Lagrange.nodalReconstruct_apply, smul_eq_mul, mul_comm]
  have hp_node : ∀ k : Fin (N + 1), p.eval (ξ k) = f k := fun k ↦ by
    rw [hp_eval (ξ k), Lagrange.nodalReconstruct_node hξ f k]
  have hdeg1 : (p * l_i.derivative).natDegree ≤ 2 * N - 1 := by
    cases N with
    | zero =>
      have hl0 : l_i.natDegree = 0 := Nat.eq_zero_of_le_zero hl_deg
      rw [Polynomial.natDegree_eq_zero] at hl0
      obtain ⟨c, hc⟩ := hl0
      rw [← hc, Polynomial.derivative_C, mul_zero, Polynomial.natDegree_zero]
    | succ m =>
      have hld : l_i.derivative.natDegree ≤ m :=
        (Polynomial.natDegree_derivative_le l_i).trans (Nat.sub_le_sub_right hl_deg 1)
      refine Polynomial.natDegree_mul_le.trans ?_
      omega
  have hdeg2 : (p.derivative * l_i).natDegree ≤ 2 * N - 1 := by
    cases N with
    | zero =>
      have hp0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hp_deg
      rw [Polynomial.natDegree_eq_zero] at hp0
      obtain ⟨c, hc⟩ := hp0
      rw [← hc, Polynomial.derivative_C, zero_mul, Polynomial.natDegree_zero]
    | succ m =>
      have hpd : p.derivative.natDegree ≤ m :=
        (Polynomial.natDegree_derivative_le p).trans (Nat.sub_le_sub_right hp_deg 1)
      refine Polynomial.natDegree_mul_le.trans ?_
      omega
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (-1 : ℝ)) (b := 1)
    (u := fun x ↦ p.eval x) (u' := fun x ↦ p.derivative.eval x)
    (v := fun x ↦ l_i.eval x) (v' := fun x ↦ l_i.derivative.eval x)
    (fun x _ ↦ p.hasDerivAt x) (fun x _ ↦ l_i.hasDerivAt x)
    (poly_eval_intervalIntegrable p.derivative (-1) 1)
    (poly_eval_intervalIntegrable l_i.derivative (-1) 1)
  have hq1 : ∫ x in (-1 : ℝ)..1, p.eval x * l_i.derivative.eval x =
      ∑ k : Fin (N + 1), w k * (f k * l_i.derivative.eval (ξ k)) := by
    simpa [Polynomial.eval_mul, hp_node] using hQ (p * l_i.derivative) hdeg1
  have hq2 : ∫ x in (-1 : ℝ)..1, p.derivative.eval x * l_i.eval x =
      ∑ k : Fin (N + 1), w k * (p.derivative.eval (ξ k) * l_i.eval (ξ k)) := by
    simpa [Polynomial.eval_mul] using hQ (p.derivative * l_i) hdeg2
  have hq2_collapse : ∑ k : Fin (N + 1), w k * (p.derivative.eval (ξ k) * l_i.eval (ξ k)) =
      w i * p.derivative.eval (ξ i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ i), mul_one]
    have hzero : ∑ k ∈ Finset.univ.erase i, w k * (p.derivative.eval (ξ k) * l_i.eval (ξ k)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Lagrange.eval_basis_of_ne (Finset.mem_erase.mp hk).1.symm (Finset.mem_univ k),
          mul_zero, mul_zero]
    rw [hzero, add_zero]
  have hp_deriv_at : p.derivative.eval (ξ i) = ∑ k : Fin (N + 1), diffMatrix1D ξ i k * f k := by
    have hderiv_reconstruct :
        HasDerivAt (Lagrange.nodalReconstruct ξ f) (∑ k : Fin (N + 1), diffMatrix1D ξ i k * f k)
          (ξ i) := by
      simpa [diffMatrix1D_apply, smul_eq_mul] using Lagrange.hasDerivAt_nodalReconstruct ξ f (ξ i)
    have hp_eq_reconstruct : (fun t ↦ p.eval t) = Lagrange.nodalReconstruct ξ f := funext hp_eval
    exact ((hp_eq_reconstruct ▸ p.hasDerivAt (ξ i)).unique hderiv_reconstruct)
  rw [hq1, hq2, hq2_collapse, hp_deriv_at] at hibp
  have hwi : w i ≠ 0 := hw i
  have hcol : ∑ k : Fin (N + 1), collocDiffMatrix ξ w i k * f k =
      -(∑ k : Fin (N + 1), w k * (f k * l_i.derivative.eval (ξ k))) / w i := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [collocDiffMatrix_apply]
    dsimp only [l_i]
    field_simp [hwi]
  have hbd1 : scaledLagrange ξ w i 1 * Lagrange.nodalReconstruct ξ f 1 =
      (p.eval 1 * l_i.eval 1) / w i := by
    rw [scaledLagrange_apply, hp_eval 1]
    ring
  have hbd2 : scaledLagrange ξ w i (-1) * Lagrange.nodalReconstruct ξ f (-1) =
      (p.eval (-1) * l_i.eval (-1)) / w i := by
    rw [scaledLagrange_apply, hp_eval (-1)]
    ring
  rw [hcol, hbd1, hbd2, hibp]
  field_simp [hwi]
  ring

/-- **Weak-to-strong DGSEM summation-by-parts equivalence over any real module `E`**: for any
injective nodes `ξ`, nonzero weights `w` exact for polynomials of degree at most `2 * N - 1` on
`[-1, 1]`, and nodal values `v : Fin (N + 1) → E`, the weak-form differentiation operator with
Lagrange boundary traces equals the strong-form nodal differentiation operator `diffMatrix1D ξ`. -/
theorem collocDiffMatrix_add_boundary_eq_diffMatrix1D {N : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] {ξ w : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ) (hw : ∀ i, w i ≠ 0)
    (hQ : ∀ p : ℝ[X], p.natDegree ≤ 2 * N - 1 →
      ∫ x in (-1 : ℝ)..1, p.eval x = ∑ j : Fin (N + 1), w j * p.eval (ξ j))
    (i : Fin (N + 1)) (v : Fin (N + 1) → E) :
    ∑ k : Fin (N + 1), collocDiffMatrix ξ w i k • v k +
        scaledLagrange ξ w i 1 • Lagrange.nodalReconstruct ξ v 1 -
        scaledLagrange ξ w i (-1) • Lagrange.nodalReconstruct ξ v (-1) =
      ∑ k : Fin (N + 1), diffMatrix1D ξ i k • v k := by
  classical
  have hcoeff : ∀ m : Fin (N + 1),
      collocDiffMatrix ξ w i m +
          scaledLagrange ξ w i 1 * (Lagrange.basis Finset.univ ξ m).eval 1 -
          scaledLagrange ξ w i (-1) * (Lagrange.basis Finset.univ ξ m).eval (-1) =
        diffMatrix1D ξ i m := by
    intro m
    have hsc := collocDiffMatrix_add_boundary_scalar hξ hw hQ i (Pi.single m (1 : ℝ))
    have hrec_e : ∀ t : ℝ,
        Lagrange.nodalReconstruct ξ (Pi.single m (1 : ℝ) : Fin (N + 1) → ℝ) t =
          (Lagrange.basis Finset.univ ξ m).eval t := fun t ↦ by
      rw [Lagrange.nodalReconstruct_apply]
      simp [Pi.single_apply]
    simpa [hrec_e 1, hrec_e (-1), Pi.single_apply] using hsc
  have hbd : ∀ t : ℝ, scaledLagrange ξ w i t • Lagrange.nodalReconstruct ξ v t =
      ∑ m : Fin (N + 1),
        (scaledLagrange ξ w i t * (Lagrange.basis Finset.univ ξ m).eval t) • v m := fun t ↦ by
    rw [Lagrange.nodalReconstruct_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_smul]
  rw [hbd 1, hbd (-1), ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← add_smul, ← sub_smul, hcoeff m]

/-- Exact polynomial derivative reproduction via the weak-form DGSEM operator for every real
polynomial of degree at most `N`. -/
theorem collocDiffMatrix_add_boundary_poly {N : ℕ} {ξ w : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (hw : ∀ i, w i ≠ 0)
    (hQ : ∀ q : ℝ[X], q.natDegree ≤ 2 * N - 1 →
      ∫ x in (-1 : ℝ)..1, q.eval x = ∑ j : Fin (N + 1), w j * q.eval (ξ j))
    (i : Fin (N + 1)) {p : ℝ[X]} (hp : p.natDegree ≤ N) :
    ∑ k : Fin (N + 1), collocDiffMatrix ξ w i k * p.eval (ξ k) +
        scaledLagrange ξ w i 1 * p.eval 1 -
        scaledLagrange ξ w i (-1) * p.eval (-1) =
      p.derivative.eval (ξ i) := by
  have hrec : ∀ t : ℝ, Lagrange.nodalReconstruct ξ (fun k ↦ p.eval (ξ k)) t = p.eval t :=
    fun t ↦ Lagrange.nodalReconstruct_eval_poly hξ hp t
  have hderiv : ∑ k : Fin (N + 1), diffMatrix1D ξ i k * p.eval (ξ k) = p.derivative.eval (ξ i) := by
    have hd := Lagrange.hasDerivAt_nodalReconstruct ξ (fun k ↦ p.eval (ξ k)) (ξ i)
    rw [show Lagrange.nodalReconstruct ξ (fun k ↦ p.eval (ξ k)) = fun t ↦ p.eval t from
      funext hrec] at hd
    have huniq := (p.hasDerivAt (ξ i)).unique hd
    simpa [diffMatrix1D_apply, smul_eq_mul] using huniq.symm
  have hsbp := collocDiffMatrix_add_boundary_eq_diffMatrix1D hξ hw hQ i (fun k ↦ p.eval (ξ k))
  rw [hrec 1, hrec (-1)] at hsbp
  simp only [smul_eq_mul] at hsbp
  exact hsbp.trans hderiv

/-- **Weak-to-strong DGSEM equivalence on Gauss–Legendre nodes and weights**: unconditional
summation-by-parts identity for `(SummationByParts.glRefNodes N, SummationByParts.glRefWeights N)`
for all `N : ℕ`. -/
theorem collocDiffMatrix_add_boundary_eq_diffMatrix1D_gl (N : ℕ) {E : Type*} [AddCommGroup E]
    [Module ℝ E] (i : Fin (N + 1)) (v : Fin (N + 1) → E) :
    ∑ k : Fin (N + 1),
        collocDiffMatrix (SummationByParts.glRefNodes N) (SummationByParts.glRefWeights N) i k •
          v k +
        scaledLagrange (SummationByParts.glRefNodes N) (SummationByParts.glRefWeights N) i 1 •
          Lagrange.nodalReconstruct (SummationByParts.glRefNodes N) v 1 -
        scaledLagrange (SummationByParts.glRefNodes N) (SummationByParts.glRefWeights N) i (-1) •
          Lagrange.nodalReconstruct (SummationByParts.glRefNodes N) v (-1) =
      ∑ k : Fin (N + 1), diffMatrix1D (SummationByParts.glRefNodes N) i k • v k :=
  collocDiffMatrix_add_boundary_eq_diffMatrix1D (SummationByParts.injective_glRefNodes N)
    (fun j ↦ (SummationByParts.glRefWeights_pos N j).ne')
    (fun _ hdeg ↦ (SummationByParts.glRefWeights_exact N (hdeg.trans (by omega))).symm) i v

/-- **Weak-to-strong DGSEM equivalence on Gauss–Lobatto–Legendre nodes and weights** (`1 ≤ N`). -/
theorem collocDiffMatrix_add_boundary_eq_diffMatrix1D_gll {N : ℕ} (hN : 1 ≤ N) {E : Type*}
    [AddCommGroup E] [Module ℝ E] (i : Fin (N + 1)) (v : Fin (N + 1) → E) :
    ∑ k : Fin (N + 1), collocDiffMatrix (gllPhysNodes (-1) 1 N) (gllRefWeights N) i k • v k +
        scaledLagrange (gllPhysNodes (-1) 1 N) (gllRefWeights N) i 1 •
          Lagrange.nodalReconstruct (gllPhysNodes (-1) 1 N) v 1 -
        scaledLagrange (gllPhysNodes (-1) 1 N) (gllRefWeights N) i (-1) •
          Lagrange.nodalReconstruct (gllPhysNodes (-1) 1 N) v (-1) =
      ∑ k : Fin (N + 1), diffMatrix1D (gllPhysNodes (-1) 1 N) i k • v k :=
  collocDiffMatrix_add_boundary_eq_diffMatrix1D (injective_gllPhysNodes (by norm_num) N)
    (fun j ↦ (gllRefWeights_pos hN j).ne')
    (fun _ hdeg ↦ (SummationByParts.gllRefWeights_exact hN hdeg).symm) i v

/-- **Constant free-stream preservation**: under degree-`(2N - 1)` exact quadrature, the row sum of
`collocDiffMatrix ξ w` plus the boundary trace difference
`scaledLagrange ξ w i 1 - scaledLagrange ξ w i (-1)` vanishes identically. -/
theorem sum_collocDiffMatrix_add_boundary_eq_zero {N : ℕ} {ξ w : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (hw : ∀ i, w i ≠ 0)
    (hQ : ∀ p : ℝ[X], p.natDegree ≤ 2 * N - 1 →
      ∫ x in (-1 : ℝ)..1, p.eval x = ∑ j : Fin (N + 1), w j * p.eval (ξ j))
    (i : Fin (N + 1)) :
    ∑ k : Fin (N + 1), collocDiffMatrix ξ w i k +
        scaledLagrange ξ w i 1 - scaledLagrange ξ w i (-1) = 0 := by
  have h := collocDiffMatrix_add_boundary_poly hξ hw hQ i (p := 1) (by simp)
  simpa using h

/-- **Unconditional constant free-stream preservation for reference Gauss–Legendre nodes and
weights**. -/
theorem sum_collocDiffMatrix_add_boundary_gl (N : ℕ) (i : Fin (N + 1)) :
    ∑ k : Fin (N + 1),
        collocDiffMatrix (SummationByParts.glRefNodes N) (SummationByParts.glRefWeights N) i k +
        scaledLagrange (SummationByParts.glRefNodes N) (SummationByParts.glRefWeights N) i 1 -
        scaledLagrange (SummationByParts.glRefNodes N) (SummationByParts.glRefWeights N) i (-1) =
      0 :=
  sum_collocDiffMatrix_add_boundary_eq_zero (SummationByParts.injective_glRefNodes N)
    (fun j ↦ (SummationByParts.glRefWeights_pos N j).ne')
    (fun _ hdeg ↦ (SummationByParts.glRefWeights_exact N (hdeg.trans (by omega))).symm) i

end WeakStrongSBP

/-! ### Non-vacuity and weight-ratio sharpness witnesses (`N = 2`) -/

section Witnesses

/-- Positive witness: `N = 2` (`3`-point) reference Gauss–Legendre DGSEM preserves constant
free-stream states across every node `i : Fin 3`. -/
theorem witness_freeStream_gl_two (i : Fin 3) :
    ∑ k : Fin 3,
        collocDiffMatrix (SummationByParts.glRefNodes 2) (SummationByParts.glRefWeights 2) i k +
        scaledLagrange (SummationByParts.glRefNodes 2) (SummationByParts.glRefWeights 2) i 1 -
        scaledLagrange (SummationByParts.glRefNodes 2) (SummationByParts.glRefWeights 2) i (-1) =
      0 :=
  sum_collocDiffMatrix_add_boundary_gl 2 i

/-- Sharpness witness: inverting the quadrature weight ratio to `-(w i / w k)` in the collocation
derivative matrix breaks constant free-stream preservation at node `0` of the `N = 2`
Gauss–Legendre rule (`-(13 / 16) * √(3 / 5) ≠ 0`). -/
theorem witness_not_freeStream_transposedRatio_gl_two :
    (∑ k : Fin 3,
      (-(SummationByParts.glRefWeights 2 0 / SummationByParts.glRefWeights 2 k) *
        (Lagrange.basis Finset.univ (SummationByParts.glRefNodes 2) 0).derivative.eval
          (SummationByParts.glRefNodes 2 k)) +
        scaledLagrange (SummationByParts.glRefNodes 2) (SummationByParts.glRefWeights 2) 0 1 -
        scaledLagrange (SummationByParts.glRefNodes 2) (SummationByParts.glRefWeights 2) 0 (-1)) ≠
      0 := by
  let r : ℝ := Real.sqrt (3 / 5)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have hn0 : SummationByParts.glRefNodes 2 0 = -r := by
    rw [SummationByParts.glRefNodes_two]; rfl
  have hn1 : SummationByParts.glRefNodes 2 1 = 0 := by
    rw [SummationByParts.glRefNodes_two]; rfl
  have hn2 : SummationByParts.glRefNodes 2 2 = r := by
    rw [SummationByParts.glRefNodes_two]; rfl
  have hw0 : SummationByParts.glRefWeights 2 0 = 5 / 9 := by
    rw [SummationByParts.glRefWeights_two]; rfl
  have hw1 : SummationByParts.glRefWeights 2 1 = 8 / 9 := by
    rw [SummationByParts.glRefWeights_two]; rfl
  have hw2 : SummationByParts.glRefWeights 2 2 = 5 / 9 := by
    rw [SummationByParts.glRefWeights_two]; rfl
  have hbasis0 : Lagrange.basis Finset.univ (SummationByParts.glRefNodes 2) 0 =
      Polynomial.C (5 / 6 : ℝ) * (Polynomial.X * (Polynomial.X - Polynomial.C r)) := by
    have he : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    rw [Lagrange.basis, he, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Lagrange.basisDivisor, Lagrange.basisDivisor]
    simp only [hn0, hn1, hn2, sub_zero]
    have hcoeff : (-r)⁻¹ * (-r - r)⁻¹ = (5 / 6 : ℝ) := by
      have hmul : (-r) * (-r - r) = 6 / 5 := by linear_combination 2 * hr_sq
      calc (-r)⁻¹ * (-r - r)⁻¹ = ((-r) * (-r - r))⁻¹ := (mul_inv _ _).symm
        _ = (6 / 5 : ℝ)⁻¹ := by rw [hmul]
        _ = 5 / 6 := by norm_num
    calc (Polynomial.C (-r)⁻¹ * (Polynomial.X - Polynomial.C 0)) *
          (Polynomial.C (-r - r)⁻¹ * (Polynomial.X - Polynomial.C r))
        = (Polynomial.C (-r)⁻¹ * Polynomial.C (-r - r)⁻¹) *
            ((Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C r)) := by ring
      _ = Polynomial.C ((-r)⁻¹ * (-r - r)⁻¹) *
            (Polynomial.X * (Polynomial.X - Polynomial.C r)) := by
          rw [map_mul, map_zero, sub_zero]
      _ = Polynomial.C (5 / 6 : ℝ) * (Polynomial.X * (Polynomial.X - Polynomial.C r)) := by
          rw [hcoeff]
  have hderiv0 : (Lagrange.basis Finset.univ (SummationByParts.glRefNodes 2) 0).derivative =
      Polynomial.C (5 / 6 : ℝ) * (Polynomial.C 2 * Polynomial.X - Polynomial.C r) := by
    rw [hbasis0]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_sub, Polynomial.derivative_X, sub_zero, mul_one]
    ring_nf
    simp [Polynomial.C_ofNat]
  have hev_sum : ∑ k : Fin 3,
      (-(SummationByParts.glRefWeights 2 0 / SummationByParts.glRefWeights 2 k) *
        (Lagrange.basis Finset.univ (SummationByParts.glRefNodes 2) 0).derivative.eval
          (SummationByParts.glRefNodes 2 k)) =
      (35 / 16 : ℝ) * r := by
    rw [Fin.sum_univ_three]
    simp only [hderiv0, hw0, hw1, hw2, hn0, hn1, hn2, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hbd1 :
      scaledLagrange (SummationByParts.glRefNodes 2) (SummationByParts.glRefWeights 2) 0 1 =
      (3 / 2 : ℝ) * (1 - r) := by
    rw [scaledLagrange_apply, hbasis0, hw0]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      one_mul]
    ring
  have hbd2 :
      scaledLagrange (SummationByParts.glRefNodes 2) (SummationByParts.glRefWeights 2) 0 (-1) =
      (3 / 2 : ℝ) * (1 + r) := by
    rw [scaledLagrange_apply, hbasis0, hw0]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    ring
  rw [hev_sum, hbd1, hbd2]
  have hval : (35 / 16 : ℝ) * r + 3 / 2 * (1 - r) - 3 / 2 * (1 + r) = -(13 / 16) * r := by ring
  rw [hval]
  exact mul_ne_zero (by norm_num) hr_pos.ne'

end Witnesses

end NumericalAnalysis.DiscontinuousGalerkin
