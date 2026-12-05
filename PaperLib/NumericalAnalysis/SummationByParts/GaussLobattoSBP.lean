module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Closed-Form Legendre–Gauss–Lobatto Weights and Adaptive Polynomial Transfer

Builds atop the reference Gauss–Lobatto–Legendre (LGL) and Gauss–Legendre (GL) collocation
infrastructure in `PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor` to establish:

* `NumericalAnalysis.SummationByParts.gllRefWeights_eq_integral_basis`: Lagrange-basis integral
  characterization of reference LGL weights on `[-1, 1]`.
* `NumericalAnalysis.SummationByParts.eval_lobattoPoly_gllRefNodes`,
  `legendre_eval_gllRefNodes_ne_zero`, `gllRefWeights_eq_legendre_sq`: Legendre nodal
  characterization and closed-form LGL weight formula `ω_i = 2 / (N * (N + 1) * P_N(ξ_i) ^ 2)`.
* `NumericalAnalysis.SummationByParts.sbpBoundaryOp_eq_outer_sub`,
  `diffMatrix1D_gllRefNodes_mulVec_one`, `dotProduct_one_diffMatrix1D_transpose_gll`: rank-two
  endpoint outer-product representation of `sbpBoundaryOp` and discrete column-conservation
  identities for collocated LGL differentiation matrices.
* `NumericalAnalysis.SummationByParts.refineLeftPoly`, `refineRightPoly`, `gllInterp`,
  `refineLeftNodal`, `refineRightNodal`, `sum_gllRefWeights_refine_eq`: binary `h`-refinement
  polynomial and nodal restriction operators with discrete mass conservation.
* `NumericalAnalysis.SummationByParts.IsCoarsenL2Proj`, `isCoarsenL2Proj_iff_glQuadrature`,
  `existsUnique_isCoarsenL2Proj`, `coarsenL2Proj`, `coarsenL2Nodal`,
  `sum_gllRefWeights_coarsen_eq`, `coarsenL2Nodal_refine`: degree-`N` `L²([-1, 1])` coarsening
  projection, exact Gauss–Legendre quadrature characterization, discrete mass conservation, and
  exact left-inverse property `coarsen ∘ refine = id`.

## Main declarations

* `NumericalAnalysis.SummationByParts.gllRefWeights_eq_integral_basis`
* `NumericalAnalysis.SummationByParts.eval_lobattoPoly_gllRefNodes`
* `NumericalAnalysis.SummationByParts.legendre_eval_gllRefNodes_ne_zero`
* `NumericalAnalysis.SummationByParts.gllRefWeights_eq_legendre_sq`
* `NumericalAnalysis.SummationByParts.sbpBoundaryOp_eq_outer_sub`
* `NumericalAnalysis.SummationByParts.diffMatrix1D_gllRefNodes_mulVec_one`
* `NumericalAnalysis.SummationByParts.dotProduct_one_diffMatrix1D_transpose_gll`
* `NumericalAnalysis.SummationByParts.refineLeftPoly`, `refineRightPoly`, `gllInterp`,
  `refineLeftNodal`, `refineRightNodal`, `sum_gllRefWeights_refine_eq`
* `NumericalAnalysis.SummationByParts.IsCoarsenL2Proj`, `isCoarsenL2Proj_iff_glQuadrature`,
  `existsUnique_isCoarsenL2Proj`, `coarsenL2Proj`, `coarsenL2Nodal`,
  `sum_gllRefWeights_coarsen_eq`, `coarsenL2Nodal_refine`
-/

@[expose] public section

open scoped Polynomial Matrix
open NumericalAnalysis.DiscontinuousGalerkin

namespace NumericalAnalysis.SummationByParts

/-! ### 1. Reference LGL Lagrange-Basis Weight Integral -/
section ReferenceQuadrature

private lemma poly_continuous (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private lemma poly_intervalIntegrable (p : ℝ[X]) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ p.eval x) MeasureTheory.volume a b :=
  (poly_continuous p).intervalIntegrable a b

private lemma sum_mul_basis_eval {n : ℕ} {ξ : Fin n → ℝ} (hξ : Function.Injective ξ)
    (w f : Fin n → ℝ) (i : Fin n) :
    ∑ k : Fin n, w k * ((Lagrange.basis Finset.univ ξ i).eval (ξ k) * f k) = w i * f i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ i), one_mul]
  rw [Finset.sum_eq_zero fun k hk ↦ by
    rw [Lagrange.eval_basis_of_ne (Finset.mem_erase.mp hk).1.symm (Finset.mem_univ k),
      zero_mul, mul_zero], add_zero]

private lemma integral_sum_mul_poly_eval {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (p : ℝ[X]) (q : ι → ℝ[X]) :
    ∫ t in (-1 : ℝ)..1, ∑ j ∈ s, c j * (p.eval t * (q j).eval t) =
      ∑ j ∈ s, c j * ∫ t in (-1 : ℝ)..1, p.eval t * (q j).eval t := by
  have hInt := intervalIntegral.integral_finsetSum (a := (-1 : ℝ)) (b := 1)
    (μ := MeasureTheory.volume) (s := s) (f := fun j t ↦ c j * (p.eval t * (q j).eval t))
    fun j _ ↦ (continuous_const.mul ((poly_continuous p).mul
      (poly_continuous (q j)))).intervalIntegrable _ _
  rw [hInt]; exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _

/-- Each reference LGL weight is the integral over `[-1, 1]` of its Lagrange basis polynomial. -/
theorem gllRefWeights_eq_integral_basis (N : ℕ) (i : Fin (N + 1)) :
    gllRefWeights N i =
      ∫ ξ in (-1 : ℝ)..1, (Lagrange.basis Finset.univ (gllRefNodes N) i).eval ξ := by
  have hnodes : gllRefNodes N = fun k ↦ (-1 : ℝ) + 2 * Quadrature.gaussLobattoUnitNodes N k := by
    ext k; rw [gllRefNodes_apply, gllPhysNodes_apply, affineFromUnit_apply]; ring
  have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (f := fun ξ ↦ (Lagrange.basis Finset.univ (gllRefNodes N) i).eval ξ)
    (by norm_num : (2 : ℝ) ≠ 0) (-1)
  rw [show (2 : ℝ) * 0 + (-1) = -1 by ring, show (2 : ℝ) * 1 + (-1) = 1 by ring] at hsub
  rw [gllRefWeights_apply, Quadrature.gaussLobattoUnitRule_weights]
  have hmul := congrArg (2 * ·) hsub
  simp only [smul_eq_mul, ← mul_assoc] at hmul; norm_num at hmul; rw [← hmul]; congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [hnodes, show (2 : ℝ) * t + (-1) = -1 + 2 * t by ring]
  exact (Lagrange.eval_basis_affine (by norm_num : (2 : ℝ) ≠ 0) i t).symm

end ReferenceQuadrature

/-! ### 2. Closed-Form LGL Weight Formula and Legendre Nodal Characterization -/
section LegendreWeightFormula

private lemma legendre_eq_shiftedLegendreReal_comp (n : ℕ) :
    Polynomial.legendre n = ((-1 : ℝ) ^ n) •
      (Quadrature.shiftedLegendreReal n).comp (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)) := by
  apply Polynomial.funext; intro t
  rw [Polynomial.legendre_eval_eq_neg_one_pow_mul_aeval_add_one_div_two, Polynomial.eval_smul,
    smul_eq_mul, Polynomial.eval_comp, Quadrature.shiftedLegendreReal_def, Polynomial.aeval_def,
    Polynomial.eval₂_eq_eval_map]
  change _ = _ * (Polynomial.map (Int.castRingHom ℝ) _).eval _; congr 2
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]; ring

private lemma lobattoPoly_derivative (n : ℕ) :
    ((1 - Polynomial.X ^ 2) * (Polynomial.legendre n).derivative).derivative =
      -Polynomial.C ((n : ℝ) * ((n : ℝ) + 1)) * Polynomial.legendre n := by
  have hode := Polynomial.legendre_ode n
  rw [Function.iterate_succ_apply', Function.iterate_one] at hode
  have hd : ((1 - Polynomial.X ^ 2) * (Polynomial.legendre n).derivative).derivative =
      (1 - Polynomial.X ^ 2) * (Polynomial.legendre n).derivative.derivative -
        Polynomial.C (2 : ℝ) * Polynomial.X * (Polynomial.legendre n).derivative := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X_sq, zero_sub]; ring
  rw [hd]; linear_combination hode

private lemma natDegree_one_sub_X_sq : (1 - Polynomial.X ^ 2 : ℝ[X]).natDegree = 2 := by
  rw [show (1 - Polynomial.X ^ 2 : ℝ[X]) = -(Polynomial.X ^ 2 - Polynomial.C (1 : ℝ)) by
    simp only [map_one]; ring, Polynomial.natDegree_neg]
  exact Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (1 : ℝ))

private lemma leadingCoeff_one_sub_X_sq : (1 - Polynomial.X ^ 2 : ℝ[X]).leadingCoeff = -1 := by
  rw [Polynomial.leadingCoeff, natDegree_one_sub_X_sq]; simp [Polynomial.coeff_one]

private lemma one_sub_X_sq_ne_zero : (1 - Polynomial.X ^ 2 : ℝ[X]) ≠ 0 := fun h ↦ by
  have hlc := leadingCoeff_one_sub_X_sq
  rw [h, Polynomial.leadingCoeff_zero] at hlc; norm_num at hlc

private lemma integral_legendre_mul_eq_zero {n : ℕ} {q : ℝ[X]} (hq : q.natDegree < n) :
    ∫ ξ in (-1 : ℝ)..1, (Polynomial.legendre n).eval ξ * q.eval ξ = 0 := by
  let r : ℝ[X] := q.comp (Polynomial.C (-1 : ℝ) + Polynomial.C (2 : ℝ) * Polynomial.X)
  have haff_deg : (Polynomial.C (-1 : ℝ) + Polynomial.C (2 : ℝ) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by
      simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
      exact (Polynomial.natDegree_C_mul_le (2 : ℝ) Polynomial.X).trans Polynomial.natDegree_X_le)
  have hr_deg : r.natDegree < n := lt_of_le_of_lt
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ haff_deg)) (by simpa using hq)
  have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (f := fun ξ ↦ (Polynomial.legendre n).eval ξ * q.eval ξ) (by norm_num : (2 : ℝ) ≠ 0) (-1)
  rw [show (2 : ℝ) * 0 + (-1) = -1 by ring, show (2 : ℝ) * 1 + (-1) = 1 by ring,
    smul_eq_mul] at hsub
  have heval : ∀ t : ℝ, (Polynomial.legendre n).eval (2 * t + (-1)) * q.eval (2 * t + (-1)) =
      (-1 : ℝ) ^ n * ((Quadrature.shiftedLegendreReal n).eval t * r.eval t) := fun t ↦ by
    rw [legendre_eq_shiftedLegendreReal_comp]
    simp only [r, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    rw [show (1 / 2 : ℝ) * (2 * t + -1 + 1) = t by ring,
      show 2 * t + (-1) = -1 + 2 * t by ring, mul_assoc]
  have hint0 : ∫ t in (0 : ℝ)..1,
      (Polynomial.legendre n).eval (2 * t + (-1)) * q.eval (2 * t + (-1)) = 0 := by
    simp_rw [heval, intervalIntegral.integral_const_mul,
      Quadrature.integral_shiftedLegendreReal_mul_eq_zero hr_deg, mul_zero]
  rw [hint0] at hsub; linarith [hsub]

/-- Every reference LGL node on `[-1, 1]` is a root of `(1 - X ^ 2) * (legendre N).derivative`. -/
theorem eval_lobattoPoly_gllRefNodes {N : ℕ} (hN : 1 ≤ N) (i : Fin (N + 1)) :
    ((1 - Polynomial.X ^ 2) * (Polynomial.legendre N).derivative).eval (gllRefNodes N i) = 0 := by
  have hd : (Polynomial.legendre N).derivative = ((-1 : ℝ) ^ N * (1 / 2 : ℝ)) •
      ((Quadrature.shiftedLegendreReal N).derivative.comp
        (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1))) := by
    have hlin : (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)).derivative =
        Polynomial.C (1 / 2 : ℝ) := by
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_one, add_zero, mul_one]
    rw [legendre_eq_shiftedLegendreReal_comp, Polynomial.derivative_smul,
      Polynomial.derivative_comp, hlin, ← Polynomial.smul_eq_C_mul, smul_smul]
  set u := Quadrature.gaussLobattoUnitNodes N i
  have hrel : ((1 - Polynomial.X ^ 2) * (Polynomial.legendre N).derivative).eval
      (gllRefNodes N i) = 2 * (-1 : ℝ) ^ N * (Polynomial.X * (1 - Polynomial.X) *
        (Quadrature.shiftedLegendreReal N).derivative).eval u := by
    rw [gllRefNodes_apply, gllPhysNodes_apply, affineFromUnit_apply, Polynomial.eval_mul, hd]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_add]
    rw [show (1 / 2 : ℝ) * (-1 + (1 - -1) * u + 1) = u by ring]; ring
  rw [hrel, Quadrature.eval_lobattoPoly_gaussLobattoUnitNodes hN i, mul_zero]

/-- For `1 ≤ N`, `Polynomial.legendre N` never vanishes at any reference LGL node on `[-1, 1]`. -/
theorem legendre_eval_gllRefNodes_ne_zero {N : ℕ} (hN : 1 ≤ N) (i : Fin (N + 1)) :
    (Polynomial.legendre N).eval (gllRefNodes N i) ≠ 0 := by
  by_cases hi0 : i = 0
  · subst hi0; rw [gllRefNodes_zero, Polynomial.legendre_eval_neg_one]
    exact pow_ne_zero N (by norm_num)
  · by_cases hil : i = Fin.last N
    · subst hil; rw [gllRefNodes_last hN, Polynomial.legendre_eval_one]; exact one_ne_zero
    · intro hPN; set ξ := gllRefNodes N i; have hmono := strictMono_gllRefNodes hN
      have hgt : -1 < ξ := gllRefNodes_zero N ▸ hmono (Fin.pos_of_ne_zero hi0)
      have hlt : ξ < 1 := gllRefNodes_last hN ▸ hmono (lt_of_le_of_ne (Fin.le_last i) hil)
      have h1_sub_sq : 1 - ξ ^ 2 ≠ 0 := by nlinarith
      have hlob := eval_lobattoPoly_gllRefNodes hN i
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
        Polynomial.eval_X] at hlob
      have hd1 := (mul_eq_zero.mp hlob).resolve_left h1_sub_sq
      have h_ind : ∀ k : ℕ, (Polynomial.derivative^[k] (Polynomial.legendre N)).eval ξ = 0 := by
        intro k; induction k using Nat.strong_induction_on with | ind k ih =>
          rcases k with _ | _ | m
          · simpa using hPN
          · simpa using hd1
          · have hode := Polynomial.iterate_derivative_legendre_eval_ode N m ξ
            rw [ih m (by omega), ih (m + 1) (by omega)] at hode
            simp only [mul_zero, sub_zero, add_zero] at hode
            exact (mul_eq_zero.mp hode).resolve_left h1_sub_sq
      have hdeg0 : (Polynomial.derivative^[N] (Polynomial.legendre N)).natDegree = 0 :=
        Nat.eq_zero_of_le_zero ((Polynomial.natDegree_iterate_derivative _ N).trans
          (by rw [Polynomial.natDegree_legendre]; omega))
      have htop : (Polynomial.derivative^[N] (Polynomial.legendre N)).eval ξ =
          (N.factorial : ℝ) * (Polynomial.legendre N).leadingCoeff := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.eval_C,
          Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
          Polynomial.leadingCoeff, Polynomial.natDegree_legendre, nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
        (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero N)) (htop ▸ h_ind N)

private lemma basis_mul_X_sub_C_gllRefNodes {N : ℕ} (hN : 1 ≤ N) (i : Fin (N + 1)) :
    Lagrange.basis Finset.univ (gllRefNodes N) i * (Polynomial.X - Polynomial.C (gllRefNodes N i)) =
      Polynomial.C (-((N : ℝ) * ((N : ℝ) + 1) *
          (Polynomial.legendre N).eval (gllRefNodes N i)))⁻¹ *
        ((1 - Polynomial.X ^ 2) * (Polynomial.legendre N).derivative) := by
  set ξ := gllRefNodes N
  set q : ℝ[X] := (1 - Polynomial.X ^ 2) * (Polynomial.legendre N).derivative
  set ω : ℝ[X] := ∏ j : Fin (N + 1), (Polynomial.X - Polynomial.C (ξ j))
  have hξ : Function.Injective ξ := injective_gllRefNodes N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc_ne : -((N : ℝ) * ((N : ℝ) + 1) * (Polynomial.legendre N).eval (ξ i)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (by positivity) (legendre_eval_gllRefNodes_ne_zero hN i))
  have hω_deg : ω.natDegree = N + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_sub_C _)]; simp
  have hω_monic : ω.Monic := Polynomial.monic_prod_X_sub_C ξ Finset.univ
  have hd_ne : (Polynomial.legendre N).derivative ≠ 0 := fun h0 ↦ by
    have hlc : (Polynomial.legendre N).derivative.coeff (N - 1) = 0 := by simp [h0]
    rw [Polynomial.coeff_derivative, show N - 1 + 1 = N by omega] at hlc
    have hlead := Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero N)
    rw [Polynomial.leadingCoeff, Polynomial.natDegree_legendre] at hlead
    exact mul_ne_zero hlead (by positivity : ((N - 1 : ℕ) + 1 : ℝ) ≠ 0) hlc
  have hq_ne : q ≠ 0 := mul_ne_zero one_sub_X_sq_ne_zero hd_ne
  have hq_deg : q.natDegree = N + 1 := by
    rw [Polynomial.natDegree_mul one_sub_X_sq_ne_zero hd_ne, natDegree_one_sub_X_sq,
      Polynomial.natDegree_derivative, Polynomial.natDegree_legendre]; omega
  have hq_eq_lc_ω : q = Polynomial.C q.leadingCoeff * ω := by
    have h_rhs_ne : Polynomial.C q.leadingCoeff * ω ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq_ne))
        hω_monic.ne_zero
    refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ hξ.injOn ?_ ?_ ?_ fun j _ ↦ ?_
    · rw [Polynomial.degree_eq_natDegree hq_ne, hq_deg, Finset.card_univ, Fintype.card_fin]
    · rw [Polynomial.degree_eq_natDegree hq_ne, Polynomial.degree_eq_natDegree h_rhs_ne, hq_deg,
        Polynomial.natDegree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hq_ne), hω_deg]
    · rw [Polynomial.leadingCoeff_mul (Polynomial.C q.leadingCoeff) ω,
        Polynomial.leadingCoeff_C, hω_monic.leadingCoeff, mul_one]
    · rw [eval_lobattoPoly_gllRefNodes hN j, Polynomial.eval_mul, Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero]
  set ω_i : ℝ[X] := ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (ξ j))
  have hω_split : ω = (Polynomial.X - Polynomial.C (ξ i)) * ω_i :=
    (Finset.mul_prod_erase _ (fun j ↦ Polynomial.X - Polynomial.C (ξ j)) (Finset.mem_univ i)).symm
  have hq_deriv_eq : q.leadingCoeff * ω_i.eval (ξ i) =
      -((N : ℝ) * ((N : ℝ) + 1) * (Polynomial.legendre N).eval (ξ i)) := by
    have hd := congrArg (fun p : ℝ[X] ↦ p.derivative.eval (ξ i)) hq_eq_lc_ω
    have hω_deriv_i : ω.derivative.eval (ξ i) = ω_i.eval (ξ i) := by
      rw [hω_split, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul]; simp
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, hω_deriv_i] at hd
    rw [← hd, lobattoPoly_derivative]; simp [mul_assoc]
  have hbasis_eq : Lagrange.basis Finset.univ ξ i = Polynomial.C (ω_i.eval (ξ i))⁻¹ * ω_i := by
    rw [show ω_i.eval (ξ i) = ∏ j ∈ Finset.univ.erase i, (ξ i - ξ j) by
      simp [ω_i, Polynomial.eval_prod]]
    simp [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, ← map_prod, ω_i]
  have hrel_coeff : (ω_i.eval (ξ i))⁻¹ =
      (-((N : ℝ) * ((N : ℝ) + 1) * (Polynomial.legendre N).eval (ξ i)))⁻¹ * q.leadingCoeff := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [show ω_i.eval (ξ i) *
        ((-((N : ℝ) * ((N : ℝ) + 1) * (Polynomial.legendre N).eval (ξ i)))⁻¹ * q.leadingCoeff) =
      (-((N : ℝ) * ((N : ℝ) + 1) * (Polynomial.legendre N).eval (ξ i)))⁻¹ *
        (q.leadingCoeff * ω_i.eval (ξ i)) by ring, hq_deriv_eq]
    exact inv_mul_cancel₀ hc_ne
  calc Lagrange.basis Finset.univ ξ i * (Polynomial.X - Polynomial.C (ξ i))
      = Polynomial.C (ω_i.eval (ξ i))⁻¹ * ((Polynomial.X - Polynomial.C (ξ i)) * ω_i) := by
          rw [hbasis_eq]; ring
    _ = Polynomial.C (-((N : ℝ) * ((N : ℝ) + 1) * (Polynomial.legendre N).eval (ξ i)))⁻¹ * q := by
          rw [← hω_split, hrel_coeff, map_mul, mul_assoc, ← hq_eq_lc_ω]

private lemma gllRefWeights_last_eq {N : ℕ} (hN : 1 ≤ N) :
    gllRefWeights N (Fin.last N) = 2 / ((N : ℝ) * ((N : ℝ) + 1)) := by
  set P := Polynomial.legendre N; have hfac := basis_mul_X_sub_C_gllRefNodes hN (Fin.last N)
  rw [gllRefNodes_last hN, Polynomial.legendre_eval_one, mul_one] at hfac
  have h1X2 : (1 - Polynomial.X ^ 2 : ℝ[X]) =
      -(Polynomial.X + 1) * (Polynomial.X - Polynomial.C (1 : ℝ)) := by simp only [map_one]; ring
  have hcancel : (Lagrange.basis Finset.univ (gllRefNodes N) (Fin.last N) -
      Polynomial.C (((N : ℝ) * ((N : ℝ) + 1))⁻¹) * ((Polynomial.X + 1) * P.derivative)) *
        (Polynomial.X - Polynomial.C (1 : ℝ)) = 0 := by
    rw [sub_mul, hfac, h1X2, inv_neg, map_neg]; ring
  have hℓN_eq : Lagrange.basis Finset.univ (gllRefNodes N) (Fin.last N) =
      Polynomial.C (((N : ℝ) * ((N : ℝ) + 1))⁻¹) * ((Polynomial.X + 1) * P.derivative) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_right (Polynomial.X_sub_C_ne_zero 1))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (-1 : ℝ)) (b := 1)
    (u := fun t ↦ t + 1) (u' := fun _ ↦ 1) (v := fun t ↦ P.eval t)
    (v' := fun t ↦ P.derivative.eval t) (fun t _ ↦ (hasDerivAt_id t).add_const 1)
    (fun t _ ↦ P.hasDerivAt t) (continuous_const.intervalIntegrable _ _)
    (poly_intervalIntegrable P.derivative _ _)
  have hint_P : ∫ t in (-1 : ℝ)..1, (1 : ℝ) * P.eval t = 0 := by
    have h0 := integral_legendre_mul_eq_zero (n := N) (q := 1)
      (by rw [Polynomial.natDegree_one]; omega)
    simp_rw [Polynomial.eval_one, mul_one] at h0; simp_rw [one_mul]; exact h0
  rw [hint_P, Polynomial.legendre_eval_one, sub_zero] at hibp
  rw [gllRefWeights_eq_integral_basis, hℓN_eq]
  have hev : ∀ t : ℝ,
      (Polynomial.C (((N : ℝ) * ((N : ℝ) + 1))⁻¹) * ((Polynomial.X + 1) * P.derivative)).eval t =
        (((N : ℝ) * ((N : ℝ) + 1))⁻¹) * ((t + 1) * P.derivative.eval t) := fun t ↦ by
    simp [Polynomial.eval_mul, Polynomial.eval_add]
  simp_rw [hev, intervalIntegral.integral_const_mul,
    show ∫ t in (-1 : ℝ)..1, (t + 1) * P.derivative.eval t = 2 by linarith [hibp]]; ring

/-- **Closed-form reference LGL quadrature weight formula** on `[-1, 1]`. -/
theorem gllRefWeights_eq_legendre_sq {N : ℕ} (hN : 1 ≤ N) (i : Fin (N + 1)) :
    gllRefWeights N i =
      2 / ((N : ℝ) * ((N : ℝ) + 1) * ((Polynomial.legendre N).eval (gllRefNodes N i)) ^ 2) := by
  set ξ := gllRefNodes N; set P := Polynomial.legendre N
  have hξ : Function.Injective ξ := injective_gllRefNodes N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNN1_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) + 1) := by positivity
  have hd_lc : P.derivative.leadingCoeff = (N : ℝ) * P.leadingCoeff := by
    rw [Polynomial.leadingCoeff, Polynomial.natDegree_derivative, Polynomial.natDegree_legendre,
      Polynomial.coeff_derivative, show N - 1 + 1 = N by omega,
      show (((N - 1 : ℕ) : ℝ) + 1) = (N : ℝ) by exact_mod_cast (show N - 1 + 1 = N by omega),
      Polynomial.leadingCoeff, Polynomial.natDegree_legendre, mul_comm]
  have hconst_prod : ∀ j : Fin (N + 1), gllRefWeights N j * (P.eval (ξ j)) ^ 2 =
      (((N : ℝ) + 1)⁻¹) * ∑ k : Fin (N + 1), gllRefWeights N k * (P.eval (ξ k)) ^ 2 := fun j ↦ by
    set ℓj := Lagrange.basis Finset.univ ξ j; set α : ℝ := (((N : ℝ) + 1) * P.eval (ξ j))⁻¹
    have hPj_ne : P.eval (ξ j) ≠ 0 := legendre_eval_gllRefNodes_ne_zero hN j
    have hℓj_deg : ℓj.natDegree = N := by
      simpa using Lagrange.natDegree_basis hξ.injOn (Finset.mem_univ j)
    have hℓj_ne : ℓj ≠ 0 := Lagrange.basis_ne_zero hξ.injOn (Finset.mem_univ j)
    have hα_ne : α ≠ 0 := inv_ne_zero (mul_ne_zero (by positivity) hPj_ne)
    have hℓj_lc : ℓj.leadingCoeff = α * P.leadingCoeff := by
      have hfac := congrArg Polynomial.leadingCoeff (basis_mul_X_sub_C_gllRefNodes hN j)
      rw [Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C _).leadingCoeff, mul_one,
        Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_mul,
        leadingCoeff_one_sub_X_sq, hd_lc] at hfac
      change ℓj.leadingCoeff =
        (-((N : ℝ) * ((N : ℝ) + 1) * P.eval (ξ j)))⁻¹ * (-1 * ((N : ℝ) * P.leadingCoeff)) at hfac
      rw [hfac]; dsimp only [α]
      field_simp [hN_pos.ne', (show (N : ℝ) + 1 ≠ 0 by positivity), hPj_ne]
    set h_poly : ℝ[X] := ℓj - Polynomial.C α * P
    have hh_deg : h_poly.natDegree < N := by
      have hCP_ne : Polynomial.C α * P ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr hα_ne) (Polynomial.legendre_ne_zero N)
      have hdeg_eq : ℓj.degree = (Polynomial.C α * P).degree := by
        rw [Polynomial.degree_eq_natDegree hℓj_ne, Polynomial.degree_eq_natDegree hCP_ne, hℓj_deg,
          Polynomial.natDegree_C_mul hα_ne, Polynomial.natDegree_legendre]
      have hd_lt := Polynomial.degree_sub_lt_left hdeg_eq hℓj_ne
        (by rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hℓj_lc])
      rcases eq_or_ne h_poly 0 with hh0 | hh0
      · rw [hh0, Polynomial.natDegree_zero]; omega
      · rw [Polynomial.degree_eq_natDegree hh0, Polynomial.degree_eq_natDegree hℓj_ne,
          hℓj_deg] at hd_lt; exact WithBot.coe_lt_coe.mp hd_lt
    have hquad := (gllRefWeights_exact hN (q := h_poly * P)
      (Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_legendre]; omega))).symm
    rw [show ∫ t in (-1 : ℝ)..1, (h_poly * P).eval t = 0 by
      simp_rw [Polynomial.eval_mul, mul_comm]; exact integral_legendre_mul_eq_zero hh_deg] at hquad
    have hsum : ∑ k : Fin (N + 1), gllRefWeights N k * (h_poly * P).eval (ξ k) =
        gllRefWeights N j * P.eval (ξ j) -
          α * ∑ k : Fin (N + 1), gllRefWeights N k * (P.eval (ξ k)) ^ 2 := by
      simp_rw [show ∀ k : Fin (N + 1), gllRefWeights N k * (h_poly * P).eval (ξ k) =
        gllRefWeights N k * (ℓj.eval (ξ k) * P.eval (ξ k)) -
          α * (gllRefWeights N k * (P.eval (ξ k)) ^ 2) from fun k ↦ by
            simp only [h_poly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C]; ring,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [sum_mul_basis_eval hξ (gllRefWeights N) (fun k ↦ P.eval (ξ k)) j]
    have hmul_Pj := congrArg (· * P.eval (ξ j)) (sub_eq_zero.mp (hsum.symm.trans hquad.symm))
    dsimp only [α] at hmul_Pj
    calc gllRefWeights N j * (P.eval (ξ j)) ^ 2
        = ((((N : ℝ) + 1) * P.eval (ξ j))⁻¹ *
            ∑ k : Fin (N + 1), gllRefWeights N k * (P.eval (ξ k)) ^ 2) * P.eval (ξ j) := by
          rw [← hmul_Pj]; ring
      _ = (((N : ℝ) + 1)⁻¹) * ∑ k : Fin (N + 1), gllRefWeights N k * (P.eval (ξ k)) ^ 2 := by
          field_simp [hPj_ne, (show (N : ℝ) + 1 ≠ 0 by positivity)]
  have hprod_eq : gllRefWeights N i * (P.eval (ξ i)) ^ 2 = 2 / ((N : ℝ) * ((N : ℝ) + 1)) := by
    rw [hconst_prod i, ← hconst_prod (Fin.last N), gllRefWeights_last_eq hN]
    change _ * ((Polynomial.legendre N).eval (gllRefNodes N (Fin.last N))) ^ 2 = _
    rw [gllRefNodes_last hN, Polynomial.legendre_eval_one, one_pow, mul_one]
  have hPi_sq_pos : 0 < ((Polynomial.legendre N).eval (gllRefNodes N i)) ^ 2 :=
    sq_pos_of_ne_zero (legendre_eval_gllRefNodes_ne_zero hN i)
  rw [eq_div_iff (mul_ne_zero hNN1_pos.ne' hPi_sq_pos.ne')]
  calc gllRefWeights N i * ((N : ℝ) * ((N : ℝ) + 1) *
        ((Polynomial.legendre N).eval (gllRefNodes N i)) ^ 2)
      = (gllRefWeights N i * (P.eval (ξ i)) ^ 2) * ((N : ℝ) * ((N : ℝ) + 1)) := by ring
    _ = 2 := by rw [hprod_eq]; exact div_mul_cancel₀ 2 hNN1_pos.ne'

end LegendreWeightFormula

/-! ### 3. Outer-Product SBP Boundary Representation and Column Conservation -/
section GassnerSBP

/-- Rank-two endpoint outer-product representation `sbpBoundaryOp (N + 1) = e_N e_Nᵀ - e_0 e_0ᵀ`. -/
theorem sbpBoundaryOp_eq_outer_sub {N : ℕ} (hN : 1 ≤ N) :
    sbpBoundaryOp (N + 1) =
      Matrix.vecMulVec (Pi.single (Fin.last N) 1) (Pi.single (Fin.last N) 1) -
        Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1) := by
  ext i j; have hN0 : N ≠ 0 := by omega
  rw [sbpBoundaryOp_apply_of_two_le (by omega), Matrix.sub_apply, Matrix.vecMulVec_apply,
    Matrix.vecMulVec_apply]
  by_cases hij : i = j
  · subst hij; by_cases hi0 : i = 0
    · subst hi0
      have hne : (0 : Fin (N + 1)) ≠ Fin.last N := Fin.ext_iff.not.mpr (by simp [hN0.symm])
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hne]
    · by_cases hil : i = Fin.last N
      · subst hil; simp [Pi.single_eq_same, hN0]
      · simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hil,
          show i.val ≠ 0 from fun h ↦ hi0 (Fin.ext h), show i.val ≠ N from fun h ↦ hil (Fin.ext h)]
  · have h_prod {k : Fin (N + 1)} :
        (Pi.single k (1 : ℝ) : Fin (N + 1) → ℝ) i * (Pi.single k (1 : ℝ) : Fin (N + 1) → ℝ) j =
          0 := by
      by_cases hik : i = k
      · rw [Pi.single_eq_of_ne (fun hjk ↦ hij (hik.trans hjk.symm)), mul_zero]
      · rw [Pi.single_eq_of_ne hik, zero_mul]
    simp [hij, h_prod]

/-- `diffMatrix1D (gllRefNodes N)` annihilates the all-ones vector for every `N : ℕ`. -/
theorem diffMatrix1D_gllRefNodes_mulVec_one (N : ℕ) :
    diffMatrix1D (gllRefNodes N) *ᵥ (fun _ ↦ 1) = 0 := by
  ext i; simpa [Matrix.mulVec, dotProduct] using sum_diffMatrix1D_row (injective_gllRefNodes N) i

/-- Discrete conservation identity `1ᵀ (Dᵀ W f) = 0` on reference LGL nodes for every `N : ℕ`. -/
theorem dotProduct_one_diffMatrix1D_transpose_gll (N : ℕ) (f : Fin (N + 1) → ℝ) :
    (fun _ ↦ 1) ⬝ᵥ ((diffMatrix1D (gllRefNodes N))ᵀ *ᵥ (Matrix.diagonal (gllRefWeights N) *ᵥ f)) =
      0 := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, diffMatrix1D_gllRefNodes_mulVec_one,
    zero_dotProduct]

end GassnerSBP

/-! ### 4. 1D Polynomial `h`-Adaptive Refinement and `L²`-Projection Coarsening -/
section AdaptiveTransfer

/-- Left-child polynomial restriction pulling `p` back along `ζ ↦ (ζ - 1) / 2` onto `[-1, 0]`. -/
noncomputable def refineLeftPoly (p : ℝ[X]) : ℝ[X] :=
  p.comp (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X - 1))

/-- Right-child polynomial restriction pulling `p` back along `ζ ↦ (ζ + 1) / 2` onto `[0, 1]`. -/
noncomputable def refineRightPoly (p : ℝ[X]) : ℝ[X] :=
  p.comp (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1))

theorem refineLeftPoly_def (p : ℝ[X]) :
    refineLeftPoly p = p.comp (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X - 1)) := rfl

theorem refineRightPoly_def (p : ℝ[X]) :
    refineRightPoly p = p.comp (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)) := rfl

@[simp, grind =] theorem refineLeftPoly_eval (p : ℝ[X]) (ζ : ℝ) :
    (refineLeftPoly p).eval ζ = p.eval ((ζ - 1) / 2) := by
  rw [refineLeftPoly_def, Polynomial.eval_comp]; congr 1
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one]; ring

@[simp, grind =] theorem refineRightPoly_eval (p : ℝ[X]) (ζ : ℝ) :
    (refineRightPoly p).eval ζ = p.eval ((ζ + 1) / 2) := by
  rw [refineRightPoly_def, Polynomial.eval_comp]; congr 1
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]; ring

/-- `refineLeftPoly` does not increase polynomial degree. -/
theorem natDegree_refineLeftPoly_le (p : ℝ[X]) : (refineLeftPoly p).natDegree ≤ p.natDegree := by
  have hdeg : (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X - 1)).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (by simp))
  exact Polynomial.natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left p.natDegree hdeg)

/-- `refineRightPoly` does not increase polynomial degree. -/
theorem natDegree_refineRightPoly_le (p : ℝ[X]) : (refineRightPoly p).natDegree ≤ p.natDegree := by
  have hdeg : (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans (by simp))
  exact Polynomial.natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left p.natDegree hdeg)

/-- **Continuous conservation under binary polynomial refinement** on `[-1, 1]`. -/
theorem integral_refineLeft_add_refineRight (p : ℝ[X]) :
    (1 / 2 : ℝ) * (∫ ζ in (-1 : ℝ)..1, (refineLeftPoly p).eval ζ) +
        (1 / 2 : ℝ) * (∫ ζ in (-1 : ℝ)..1, (refineRightPoly p).eval ζ) =
      ∫ ξ in (-1 : ℝ)..1, p.eval ξ := by
  have hL := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := fun ξ ↦ p.eval ξ) (by norm_num : (1 / 2 : ℝ) ≠ 0) (-1 / 2)
  have hR := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := fun ξ ↦ p.eval ξ) (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2)
  rw [show (1 / 2 : ℝ) * (-1) + (-1 / 2) = -1 by ring,
    show (1 / 2 : ℝ) * 1 + (-1 / 2) = 0 by ring, smul_eq_mul,
    show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hL
  rw [show (1 / 2 : ℝ) * (-1) + 1 / 2 = 0 by ring, show (1 / 2 : ℝ) * 1 + 1 / 2 = 1 by ring,
    smul_eq_mul, show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hR
  simp_rw [show ∀ ζ : ℝ, (refineLeftPoly p).eval ζ = p.eval ((1 / 2 : ℝ) * ζ + (-1 / 2)) from
      fun ζ ↦ by rw [refineLeftPoly_eval]; congr 1; ring,
    show ∀ ζ : ℝ, (refineRightPoly p).eval ζ = p.eval ((1 / 2 : ℝ) * ζ + 1 / 2) from
      fun ζ ↦ by rw [refineRightPoly_eval]; congr 1; ring, hL, hR]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (poly_intervalIntegrable p (-1) 0) (poly_intervalIntegrable p 0 1)]

/-- Reference `(N + 1)`-node Lagrange interpolating polynomial on `gllRefNodes N`. -/
noncomputable def gllInterp (N : ℕ) (u : Fin (N + 1) → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (gllRefNodes N) u

theorem gllInterp_def (N : ℕ) (u : Fin (N + 1) → ℝ) :
    gllInterp N u = Lagrange.interpolate Finset.univ (gllRefNodes N) u := rfl

/-- The degree of `gllInterp N u` is at most `N`. -/
theorem natDegree_gllInterp_le (N : ℕ) (u : Fin (N + 1) → ℝ) : (gllInterp N u).natDegree ≤ N := by
  have hd := Lagrange.degree_interpolate_le (s := Finset.univ) u (injective_gllRefNodes N).injOn
  simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hd
  exact Polynomial.natDegree_le_of_degree_le hd

/-- Evaluating `gllInterp N u` at `gllRefNodes N i` recovers `u i`. -/
@[simp, grind =] theorem eval_gllInterp_node (N : ℕ) (u : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (gllInterp N u).eval (gllRefNodes N i) = u i :=
  Lagrange.eval_interpolate_at_node u (injective_gllRefNodes N).injOn (Finset.mem_univ i)

/-- For `1 ≤ N`, the reference integral of `gllInterp N u` equals the LGL quadrature sum of `u`. -/
theorem integral_gllInterp_eq_sum_gllRefWeights {N : ℕ} (hN : 1 ≤ N) (u : Fin (N + 1) → ℝ) :
    ∫ ξ in (-1 : ℝ)..1, (gllInterp N u).eval ξ = ∑ i : Fin (N + 1), gllRefWeights N i * u i := by
  rw [(gllRefWeights_exact hN ((natDegree_gllInterp_le N u).trans (by omega))).symm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [eval_gllInterp_node]

/-- Nodal left-child refinement operator on `[-1, 1]`. -/
noncomputable def refineLeftNodal (N : ℕ) (u : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun i ↦ (refineLeftPoly (gllInterp N u)).eval (gllRefNodes N i)

/-- Nodal right-child refinement operator on `[-1, 1]`. -/
noncomputable def refineRightNodal (N : ℕ) (u : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun i ↦ (refineRightPoly (gllInterp N u)).eval (gllRefNodes N i)

theorem refineLeftNodal_def (N : ℕ) (u : Fin (N + 1) → ℝ) :
    refineLeftNodal N u = fun i ↦ (refineLeftPoly (gllInterp N u)).eval (gllRefNodes N i) := rfl

theorem refineRightNodal_def (N : ℕ) (u : Fin (N + 1) → ℝ) :
    refineRightNodal N u = fun i ↦ (refineRightPoly (gllInterp N u)).eval (gllRefNodes N i) := rfl

@[simp, grind =] theorem refineLeftNodal_apply (N : ℕ) (u : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    refineLeftNodal N u i = (gllInterp N u).eval ((gllRefNodes N i - 1) / 2) :=
  refineLeftPoly_eval (gllInterp N u) (gllRefNodes N i)

@[simp, grind =] theorem refineRightNodal_apply (N : ℕ) (u : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    refineRightNodal N u i = (gllInterp N u).eval ((gllRefNodes N i + 1) / 2) :=
  refineRightPoly_eval (gllInterp N u) (gllRefNodes N i)

/-- **Discrete mass conservation of nodal LGL refinement** for `1 ≤ N`. -/
theorem sum_gllRefWeights_refine_eq {N : ℕ} (hN : 1 ≤ N) (u : Fin (N + 1) → ℝ) :
    (1 / 2 : ℝ) * (∑ i : Fin (N + 1), gllRefWeights N i * refineLeftNodal N u i) +
        (1 / 2 : ℝ) * (∑ i : Fin (N + 1), gllRefWeights N i * refineRightNodal N u i) =
      ∑ i : Fin (N + 1), gllRefWeights N i * u i := by
  rw [refineLeftNodal_def, refineRightNodal_def,
    gllRefWeights_exact hN
      ((natDegree_refineLeftPoly_le _).trans ((natDegree_gllInterp_le N u).trans (by omega))),
    gllRefWeights_exact hN
      ((natDegree_refineRightPoly_le _).trans ((natDegree_gllInterp_le N u).trans (by omega))),
    integral_refineLeft_add_refineRight, integral_gllInterp_eq_sum_gllRefWeights hN]

/-- Variational characterization of the degree-`N` `L²([-1, 1])` coarsening projection `p` of
child polynomials `pL` (on `[-1, 0]`) and `pR` (on `[0, 1]`). -/
def IsCoarsenL2Proj (N : ℕ) (pL pR p : ℝ[X]) : Prop :=
  p.natDegree ≤ N ∧ ∀ v : ℝ[X], v.natDegree ≤ N →
    ∫ ξ in (-1 : ℝ)..1, p.eval ξ * v.eval ξ =
      (1 / 2 : ℝ) * (∫ ζ in (-1 : ℝ)..1, pL.eval ζ * v.eval ((ζ - 1) / 2)) +
        (1 / 2 : ℝ) * (∫ ζ in (-1 : ℝ)..1, pR.eval ζ * v.eval ((ζ + 1) / 2))

theorem isCoarsenL2Proj_def (N : ℕ) (pL pR p : ℝ[X]) :
    IsCoarsenL2Proj N pL pR p = (p.natDegree ≤ N ∧ ∀ v : ℝ[X], v.natDegree ≤ N →
      ∫ ξ in (-1 : ℝ)..1, p.eval ξ * v.eval ξ =
        (1 / 2 : ℝ) * (∫ ζ in (-1 : ℝ)..1, pL.eval ζ * v.eval ((ζ - 1) / 2)) +
          (1 / 2 : ℝ) * (∫ ζ in (-1 : ℝ)..1, pR.eval ζ * v.eval ((ζ + 1) / 2))) := rfl

@[simp, grind =] theorem isCoarsenL2Proj_iff (N : ℕ) (pL pR p : ℝ[X]) :
    IsCoarsenL2Proj N pL pR p ↔ p.natDegree ≤ N ∧ ∀ v : ℝ[X], v.natDegree ≤ N →
      ∫ ξ in (-1 : ℝ)..1, p.eval ξ * v.eval ξ =
        (1 / 2 : ℝ) * (∫ ζ in (-1 : ℝ)..1, pL.eval ζ * v.eval ((ζ - 1) / 2)) +
          (1 / 2 : ℝ) * (∫ ζ in (-1 : ℝ)..1, pR.eval ζ * v.eval ((ζ + 1) / 2)) := Iff.rfl

/-- **Exact Gauss–Legendre quadrature characterization of `L²` coarsening** when `pL, pR` have
degree at most `N`. -/
theorem isCoarsenL2Proj_iff_glQuadrature {N : ℕ} {pL pR p : ℝ[X]}
    (hpL : pL.natDegree ≤ N) (hpR : pR.natDegree ≤ N) :
    IsCoarsenL2Proj N pL pR p ↔ p.natDegree ≤ N ∧ ∀ v : ℝ[X], v.natDegree ≤ N →
      ∑ i : Fin (N + 1), glRefWeights N i * (p.eval (glRefNodes N i) * v.eval (glRefNodes N i)) =
        (1 / 2 : ℝ) * (∑ i : Fin (N + 1),
            glRefWeights N i * (pL.eval (glRefNodes N i) * v.eval ((glRefNodes N i - 1) / 2))) +
          (1 / 2 : ℝ) * (∑ i : Fin (N + 1),
            glRefWeights N i * (pR.eval (glRefNodes N i) * v.eval ((glRefNodes N i + 1) / 2))) := by
  rw [isCoarsenL2Proj_iff]; refine and_congr_right fun hp ↦ forall₂_congr fun v hv ↦ ?_
  have hInt_pv : ∫ ξ in (-1 : ℝ)..1, p.eval ξ * v.eval ξ =
      ∑ i : Fin (N + 1), glRefWeights N i * (p.eval (glRefNodes N i) * v.eval (glRefNodes N i)) :=
    by simpa [Polynomial.eval_mul] using (glRefWeights_exact N (q := p * v)
         (Polynomial.natDegree_mul_le.trans (by omega))).symm
  have hInt_L : ∫ ζ in (-1 : ℝ)..1, pL.eval ζ * v.eval ((ζ - 1) / 2) = ∑ i : Fin (N + 1),
      glRefWeights N i * (pL.eval (glRefNodes N i) * v.eval ((glRefNodes N i - 1) / 2)) := by
    simpa [Polynomial.eval_mul, refineLeftPoly_eval] using
      (glRefWeights_exact N (q := pL * refineLeftPoly v) (Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add hpL ((natDegree_refineLeftPoly_le v).trans hv) |>.trans (by omega)))).symm
  have hInt_R : ∫ ζ in (-1 : ℝ)..1, pR.eval ζ * v.eval ((ζ + 1) / 2) = ∑ i : Fin (N + 1),
      glRefWeights N i * (pR.eval (glRefNodes N i) * v.eval ((glRefNodes N i + 1) / 2)) := by
    simpa [Polynomial.eval_mul, refineRightPoly_eval] using
      (glRefWeights_exact N (q := pR * refineRightPoly v)
        (Polynomial.natDegree_mul_le.trans
          (Nat.add_le_add hpR ((natDegree_refineRightPoly_le v).trans hv) |>.trans
            (by omega)))).symm
  rw [hInt_pv, hInt_L, hInt_R]

private lemma gl_basis_ortho (N : ℕ) (i j : Fin (N + 1)) :
    ∫ t in (-1 : ℝ)..1, (Lagrange.basis Finset.univ (glRefNodes N) i).eval t *
        (Lagrange.basis Finset.univ (glRefNodes N) j).eval t =
      if i = j then glRefWeights N i else 0 := by
  set ξ := glRefNodes N; have hξ : Function.Injective ξ := injective_glRefNodes N
  have hi : (Lagrange.basis Finset.univ ξ i).natDegree = N := by
    simpa using Lagrange.natDegree_basis hξ.injOn (Finset.mem_univ i)
  have hj : (Lagrange.basis Finset.univ ξ j).natDegree = N := by
    simpa using Lagrange.natDegree_basis hξ.injOn (Finset.mem_univ j)
  have hq := (glRefWeights_exact N
    (q := Lagrange.basis Finset.univ ξ i * Lagrange.basis Finset.univ ξ j)
    (Polynomial.natDegree_mul_le.trans (by omega))).symm
  simp_rw [Polynomial.eval_mul] at hq
  rw [hq, sum_mul_basis_eval hξ (glRefWeights N)
    (fun k ↦ (Lagrange.basis Finset.univ ξ j).eval (ξ k)) i]
  by_cases hij : i = j
  · subst hij; simp [Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ i)]
  · rw [ite_eq_right hij, Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i), mul_zero]

/-- **Existence and uniqueness of the degree-`N` `L²` coarsening projection**. -/
theorem existsUnique_isCoarsenL2Proj (N : ℕ) (pL pR : ℝ[X]) :
    ∃! p : ℝ[X], IsCoarsenL2Proj N pL pR p := by
  set ξ := glRefNodes N; set w := glRefWeights N
  have hξ : Function.Injective ξ := injective_glRefNodes N
  let ℓ : Fin (N + 1) → ℝ[X] := fun i ↦ Lagrange.basis Finset.univ ξ i
  have hℓ_deg : ∀ i : Fin (N + 1), (ℓ i).natDegree ≤ N := fun i ↦ by
    have hd := Lagrange.natDegree_basis hξ.injOn (Finset.mem_univ i)
    simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hd; exact hd.le
  let rhs : ℝ[X] → ℝ := fun v ↦
    (1 / 2 : ℝ) * (∫ ζ in (-1 : ℝ)..1, pL.eval ζ * v.eval ((ζ - 1) / 2)) +
      (1 / 2 : ℝ) * (∫ ζ in (-1 : ℝ)..1, pR.eval ζ * v.eval ((ζ + 1) / 2))
  let c : Fin (N + 1) → ℝ := fun i ↦ rhs (ℓ i) / w i
  let p : ℝ[X] := Lagrange.interpolate Finset.univ ξ c
  have hp_deg : p.natDegree ≤ N := by
    have hd := Lagrange.degree_interpolate_le (s := Finset.univ) c hξ.injOn
    simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hd
    exact Polynomial.natDegree_le_of_degree_le hd
  have hp_basis : ∀ j : Fin (N + 1), ∫ t in (-1 : ℝ)..1, p.eval t * (ℓ j).eval t = rhs (ℓ j) :=
    fun j ↦ by
      simp_rw [show ∀ t : ℝ, p.eval t * (ℓ j).eval t =
        ∑ i : Fin (N + 1), c i * ((ℓ j).eval t * (ℓ i).eval t) from fun t ↦ by
          simp only [p, ℓ, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
            Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring,
        integral_sum_mul_poly_eval Finset.univ c (ℓ j) ℓ]
      have hortho : ∀ i : Fin (N + 1),
          ∫ t in (-1 : ℝ)..1, (ℓ j).eval t * (ℓ i).eval t = if j = i then w j else 0 :=
        fun i ↦ gl_basis_ortho N j i
      simp_rw [hortho]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact div_mul_cancel₀ (rhs (ℓ j)) (glRefWeights_pos N j).ne'
  refine ⟨p, ⟨hp_deg, fun v hv ↦ ?_⟩, fun q ⟨hq_deg, hq_var⟩ ↦ ?_⟩
  · have hv_recon : ∀ t : ℝ, v.eval t = ∑ j : Fin (N + 1), v.eval (ξ j) * (ℓ j).eval t :=
      fun t ↦ by simpa [Lagrange.nodalReconstruct_apply, smul_eq_mul, mul_comm, ℓ] using
        (Lagrange.nodalReconstruct_eval_poly hξ hv t).symm
    have hlhs : ∫ t in (-1 : ℝ)..1, p.eval t * v.eval t =
        ∑ j : Fin (N + 1), v.eval (ξ j) * ∫ t in (-1 : ℝ)..1, p.eval t * (ℓ j).eval t := by
      simp_rw [show ∀ t : ℝ, p.eval t * v.eval t =
        ∑ j : Fin (N + 1), v.eval (ξ j) * (p.eval t * (ℓ j).eval t) from fun t ↦ by
          rw [hv_recon t, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact integral_sum_mul_poly_eval Finset.univ (fun j ↦ v.eval (ξ j)) p ℓ
    have hrhs_L : ∫ ζ in (-1 : ℝ)..1, pL.eval ζ * v.eval ((ζ - 1) / 2) =
        ∑ j : Fin (N + 1), v.eval (ξ j) *
          ∫ ζ in (-1 : ℝ)..1, pL.eval ζ * (ℓ j).eval ((ζ - 1) / 2) := by
      simp_rw [show ∀ ζ : ℝ, pL.eval ζ * v.eval ((ζ - 1) / 2) =
        ∑ j : Fin (N + 1), v.eval (ξ j) * (pL.eval ζ * (refineLeftPoly (ℓ j)).eval ζ) from
          fun ζ ↦ by rw [hv_recon ((ζ - 1) / 2), Finset.mul_sum]
                     exact Finset.sum_congr rfl fun _ _ ↦ by rw [refineLeftPoly_eval]; ring,
        integral_sum_mul_poly_eval Finset.univ (fun j ↦ v.eval (ξ j)) pL
          (fun j ↦ refineLeftPoly (ℓ j)), refineLeftPoly_eval]
    have hrhs_R : ∫ ζ in (-1 : ℝ)..1, pR.eval ζ * v.eval ((ζ + 1) / 2) =
        ∑ j : Fin (N + 1), v.eval (ξ j) *
          ∫ ζ in (-1 : ℝ)..1, pR.eval ζ * (ℓ j).eval ((ζ + 1) / 2) := by
      simp_rw [show ∀ ζ : ℝ, pR.eval ζ * v.eval ((ζ + 1) / 2) =
        ∑ j : Fin (N + 1), v.eval (ξ j) * (pR.eval ζ * (refineRightPoly (ℓ j)).eval ζ) from
          fun ζ ↦ by rw [hv_recon ((ζ + 1) / 2), Finset.mul_sum]
                     exact Finset.sum_congr rfl fun _ _ ↦ by rw [refineRightPoly_eval]; ring,
        integral_sum_mul_poly_eval Finset.univ (fun j ↦ v.eval (ξ j)) pR
          (fun j ↦ refineRightPoly (ℓ j)), refineRightPoly_eval]
    rw [hlhs]; simp_rw [hp_basis, rhs]
    rw [hrhs_L, hrhs_R, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · have hqp_deg : (q - p).natDegree ≤ N :=
      (Polynomial.natDegree_sub_le q p).trans (max_le hq_deg hp_deg)
    have hq_eq : ∀ j : Fin (N + 1), q.eval (ξ j) = p.eval (ξ j) := fun j ↦ by
      have hdiff : ∫ t in (-1 : ℝ)..1, (ℓ j).eval t * (q - p).eval t = 0 := by
        simp_rw [show ∀ t : ℝ, (ℓ j).eval t * (q - p).eval t =
          (q * ℓ j).eval t - (p * ℓ j).eval t from fun t ↦ by simp; ring]
        rw [intervalIntegral.integral_sub (poly_intervalIntegrable (q * ℓ j) (-1) 1)
          (poly_intervalIntegrable (p * ℓ j) (-1) 1)]
        simp_rw [Polynomial.eval_mul]; rw [hq_var (ℓ j) (hℓ_deg j), hp_basis j, sub_self]
      have hquad := (glRefWeights_exact N (q := ℓ j * (q - p))
        (Polynomial.natDegree_mul_le.trans (by have := hℓ_deg j; omega))).symm
      simp_rw [Polynomial.eval_mul] at hquad
      rw [hdiff, sum_mul_basis_eval hξ w (fun i ↦ (q - p).eval (ξ i)) j] at hquad
      rw [← sub_eq_zero, ← Polynomial.eval_sub,
        ← mul_eq_zero.mp hquad.symm |>.resolve_left (glRefWeights_pos N j).ne']
    have hdeg_lt {r : ℝ[X]} (hr : r.natDegree ≤ N) :
        r.degree < (Finset.univ : Finset (Fin (N + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hr))
    exact Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hξ.injOn
      (hdeg_lt hq_deg) (hdeg_lt hp_deg) fun j _ ↦ hq_eq j

/-- The unique degree-`N` `L²([-1, 1])` coarsening projection of child polynomials `pL, pR`. -/
noncomputable def coarsenL2Proj (N : ℕ) (pL pR : ℝ[X]) : ℝ[X] :=
  (existsUnique_isCoarsenL2Proj N pL pR).choose

theorem coarsenL2Proj_def (N : ℕ) (pL pR : ℝ[X]) :
    coarsenL2Proj N pL pR = (existsUnique_isCoarsenL2Proj N pL pR).choose := rfl

/-- `coarsenL2Proj N pL pR` satisfies `IsCoarsenL2Proj N pL pR`. -/
theorem isCoarsenL2Proj_coarsenL2Proj (N : ℕ) (pL pR : ℝ[X]) :
    IsCoarsenL2Proj N pL pR (coarsenL2Proj N pL pR) :=
  (existsUnique_isCoarsenL2Proj N pL pR).choose_spec.1

/-- Any polynomial satisfying `IsCoarsenL2Proj N pL pR p` equals `coarsenL2Proj N pL pR`. -/
theorem eq_coarsenL2Proj_of_isCoarsenL2Proj {N : ℕ} {pL pR p : ℝ[X]}
    (hp : IsCoarsenL2Proj N pL pR p) : p = coarsenL2Proj N pL pR :=
  (existsUnique_isCoarsenL2Proj N pL pR).choose_spec.2 p hp

/-- `coarsenL2Proj N pL pR` has degree at most `N`. -/
theorem natDegree_coarsenL2Proj_le (N : ℕ) (pL pR : ℝ[X]) :
    (coarsenL2Proj N pL pR).natDegree ≤ N := (isCoarsenL2Proj_coarsenL2Proj N pL pR).1

/-- **Continuous conservation under `L²` coarsening** on `[-1, 1]`. -/
theorem integral_coarsenL2Proj (N : ℕ) (pL pR : ℝ[X]) :
    ∫ ξ in (-1 : ℝ)..1, (coarsenL2Proj N pL pR).eval ξ =
      (1 / 2 : ℝ) * (∫ ζ in (-1 : ℝ)..1, pL.eval ζ) +
        (1 / 2 : ℝ) * (∫ ζ in (-1 : ℝ)..1, pR.eval ζ) := by
  simpa using (isCoarsenL2Proj_coarsenL2Proj N pL pR).2 1 (by simp)

/-- Nodal `L²`-projection coarsening operator on `[-1, 1]`. -/
noncomputable def coarsenL2Nodal (N : ℕ) (uL uR : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun i ↦ (coarsenL2Proj N (gllInterp N uL) (gllInterp N uR)).eval (gllRefNodes N i)

theorem coarsenL2Nodal_def (N : ℕ) (uL uR : Fin (N + 1) → ℝ) :
    coarsenL2Nodal N uL uR =
      fun i ↦ (coarsenL2Proj N (gllInterp N uL) (gllInterp N uR)).eval (gllRefNodes N i) := rfl

@[simp, grind =] theorem coarsenL2Nodal_apply (N : ℕ) (uL uR : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    coarsenL2Nodal N uL uR i =
      (coarsenL2Proj N (gllInterp N uL) (gllInterp N uR)).eval (gllRefNodes N i) := rfl

/-- **Discrete mass conservation of nodal `L²` coarsening** for `1 ≤ N`. -/
theorem sum_gllRefWeights_coarsen_eq {N : ℕ} (hN : 1 ≤ N) (uL uR : Fin (N + 1) → ℝ) :
    ∑ i : Fin (N + 1), gllRefWeights N i * coarsenL2Nodal N uL uR i =
      (1 / 2 : ℝ) * (∑ i : Fin (N + 1), gllRefWeights N i * uL i) +
        (1 / 2 : ℝ) * (∑ i : Fin (N + 1), gllRefWeights N i * uR i) := by
  rw [coarsenL2Nodal_def, gllRefWeights_exact hN
      ((natDegree_coarsenL2Proj_le N _ _).trans (by omega)), integral_coarsenL2Proj,
    integral_gllInterp_eq_sum_gllRefWeights hN, integral_gllInterp_eq_sum_gllRefWeights hN]

/-- **Exact left-inverse property (`coarsen ∘ refine = id`)** on nodal LGL vectors. -/
@[simp] theorem coarsenL2Nodal_refine (N : ℕ) (u : Fin (N + 1) → ℝ) :
    coarsenL2Nodal N (refineLeftNodal N u) (refineRightNodal N u) = u := by
  have hξ : Function.Injective (gllRefNodes N) := injective_gllRefNodes N
  have hdeg_lt {r : ℝ[X]} (hr : r.natDegree ≤ N) :
      r.degree < (Finset.univ : Finset (Fin (N + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hr))
  have hpL_eq : gllInterp N (refineLeftNodal N u) = refineLeftPoly (gllInterp N u) :=
    (Lagrange.eq_interpolate_of_eval_eq _ hξ.injOn
      (hdeg_lt ((natDegree_refineLeftPoly_le _).trans (natDegree_gllInterp_le N u)))
      fun _ _ ↦ rfl).symm
  have hpR_eq : gllInterp N (refineRightNodal N u) = refineRightPoly (gllInterp N u) :=
    (Lagrange.eq_interpolate_of_eval_eq _ hξ.injOn
      (hdeg_lt ((natDegree_refineRightPoly_le _).trans (natDegree_gllInterp_le N u)))
      fun _ _ ↦ rfl).symm
  have hproj : IsCoarsenL2Proj N (refineLeftPoly (gllInterp N u))
      (refineRightPoly (gllInterp N u)) (gllInterp N u) :=
    ⟨natDegree_gllInterp_le N u, fun v _ ↦ by
      simpa [Polynomial.eval_mul, refineLeftPoly_eval, refineRightPoly_eval] using
        (integral_refineLeft_add_refineRight (gllInterp N u * v)).symm⟩
  ext i; rw [coarsenL2Nodal_apply, hpL_eq, hpR_eq, ← eq_coarsenL2Proj_of_isCoarsenL2Proj hproj,
    eval_gllInterp_node]

end AdaptiveTransfer

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses -/
section Witnesses

/-- Explicit two-node (`N = 1`) reference LGL nodes on `[-1, 1]`: `![-1, 1]`. -/
theorem gllRefNodes_one_eq : gllRefNodes 1 = ![-1, 1] := by
  ext i; fin_cases i
  · simp [gllRefNodes_zero]
  · simpa [Fin.last] using gllRefNodes_last (P := 1) le_rfl

/-- Explicit two-node (`N = 1`) reference LGL weights on `[-1, 1]`: `![1, 1]`. -/
theorem gllRefWeights_one_eq : gllRefWeights 1 = ![1, 1] := by
  ext i; fin_cases i
  · change gllRefWeights 1 0 = 1
    rw [gllRefWeights_eq_legendre_sq le_rfl, gllRefNodes_zero,
      Polynomial.legendre_eval_neg_one]; norm_num
  · change gllRefWeights 1 (Fin.last 1) = 1
    rw [gllRefWeights_eq_legendre_sq le_rfl, gllRefNodes_last le_rfl,
      Polynomial.legendre_eval_one]; norm_num

/-- Positive non-vacuity witness at `N = 1`: `(gllRefWeights 1, gllDiffMatrix 1)` is a
`(polySubmodule 1)`-exact FSBP operator on `Fin 2`. -/
theorem isFSBPOperator_gll_one : IsFSBPOperator (polySubmodule 1) (gllRefNodes 1)
    (gllRefWeights 1) (gllDiffMatrix 1) := isFSBPOperator_gll le_rfl

/-- Positive witness for `IsCoarsenL2Proj`: constant unit children project to `1` at `N = 1`. -/
theorem isCoarsenL2Proj_one_one_one : IsCoarsenL2Proj 1 1 1 1 :=
  ⟨by simp, fun v _ ↦ by simpa [refineLeftPoly_eval, refineRightPoly_eval] using
    (integral_refineLeft_add_refineRight v).symm⟩

/-- **Degree-sharpness witness for `(N + 1)`-point LGL quadrature**: at `N = 1` (`2 * N - 1 = 1`),
`X ^ 2` is NOT integrated exactly on `[-1, 1]` (`2 / 3 ≠ 2`). -/
theorem integral_X_sq_ne_sum_gllRefWeights_one :
    (∫ ξ in (-1 : ℝ)..1, (Polynomial.X ^ 2 : ℝ[X]).eval ξ) ≠
      ∑ i : Fin 2, gllRefWeights 1 i * (Polynomial.X ^ 2 : ℝ[X]).eval (gllRefNodes 1 i) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (f := fun t : ℝ ↦ t ^ 3 / 3) (f' := fun t : ℝ ↦ (Polynomial.X ^ 2 : ℝ[X]).eval t)
    (fun t _ ↦ by simp only [Polynomial.eval_pow, Polynomial.eval_X]
                  exact ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring))
    (poly_intervalIntegrable (Polynomial.X ^ 2) (-1) 1)
  rw [show ∫ ξ in (-1 : ℝ)..1, (Polynomial.X ^ 2 : ℝ[X]).eval ξ = 2 / 3 by linarith [hftc],
    Fin.sum_univ_two, gllRefWeights_one_eq, gllRefNodes_one_eq]; norm_num

/-- **Non-tautology witness for `IsCoarsenL2Proj`**: `0` is not the `L²` coarsening projection of
`pL = 1`, `pR = 1` at `N = 1`. -/
theorem not_isCoarsenL2Proj_one_one_zero : ¬ IsCoarsenL2Proj 1 1 1 0 := fun h ↦ by
  have h1 := h.2 1 (by simp); norm_num at h1

end Witnesses
end NumericalAnalysis.SummationByParts
