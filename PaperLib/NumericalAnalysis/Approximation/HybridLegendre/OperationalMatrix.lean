module

public import PaperLib.NumericalAnalysis.Approximation.HybridLegendre.Projection

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Polynomial
import PaperLib.NumericalAnalysis.Approximation.HybridLegendre.Legendre
import TauCeti.Algebra.Polynomial.Derivative

/-!
# Hybrid Legendre Operational Matrices of Integration and Differentiation

Develops the local and global hybrid Legendre--block-pulse operational matrices of integration and
differentiation on $[0, 1)$:

* **Operational matrices of integration**: `PaperLib.HybridLegendre.blockH`,
  `PaperLib.HybridLegendre.blockE`, and the global block-upper-triangular operational integration
  matrix `PaperLib.HybridLegendre.opIntMatrix : Matrix (Fin (q * r)) (Fin (q * r)) ℝ`.
* **Exact integration and $L^2$-projection identities**:
  `PaperLib.HybridLegendre.integral_hybridFun_eq_opIntMatrix_of_lt` for interior degrees
  `m + 1 < r`, `PaperLib.HybridLegendre.integral_hybridFun_top` with explicit degree-`r`
  remainder at `m = r - 1`, and `PaperLib.HybridLegendre.hybridProj_integral_hybridFun` showing
  that the hybrid $L^2$ projection of the indefinite integral of every basis function is
  represented identically by `opIntMatrix q r`.
* **Nonsingularity and operational matrix of differentiation**: exact determinant formulas
  `PaperLib.HybridLegendre.det_blockE` and `PaperLib.HybridLegendre.det_opIntMatrix`, strict
  positivity, invertibility (`PaperLib.HybridLegendre.isUnit_opIntMatrix`,
  `PaperLib.HybridLegendre.isUnit_opIntMatrix_transpose`), and the operational matrix of
  differentiation `PaperLib.HybridLegendre.opDiffMatrix q r = ((opIntMatrix q r)ᵀ)⁻¹` with
  two-sided inverse identities.
* **Inductive operational derivative formula and polynomial exactness**:
  `PaperLib.HybridLegendre.opDerivVec`, the closed-form expansion
  `PaperLib.HybridLegendre.opDerivVec_eq_sum`, initial-value encoding
  `PaperLib.HybridLegendre.polyInitVec`, exact recovery of hybrid coefficients of all derivatives
  of polynomials of degree `< r`
  (`PaperLib.HybridLegendre.opDerivVec_eq_hybridCoeffVec_of_degree_lt`), and sharpness
  (`PaperLib.HybridLegendre.opDerivVec_one_one_X_sq_ne`).

## Main definitions

* `PaperLib.HybridLegendre.blockH`, `PaperLib.HybridLegendre.blockE`,
  `PaperLib.HybridLegendre.opIntMatrix`: local and global operational matrices of integration.
* `PaperLib.HybridLegendre.opDiffMatrix`: global operational matrix of differentiation
  `((opIntMatrix q r)ᵀ)⁻¹`.
* `PaperLib.HybridLegendre.opDerivVec`, `PaperLib.HybridLegendre.polyInitVec`: inductive
  operational derivative coefficient sequence and polynomial initial-value vector.

## Main results

* **Integration identities**: `PaperLib.HybridLegendre.blockH_def`,
  `PaperLib.HybridLegendre.blockH_apply`, `PaperLib.HybridLegendre.blockE_def`,
  `PaperLib.HybridLegendre.blockE_apply`, `PaperLib.HybridLegendre.opIntMatrix_def`,
  `PaperLib.HybridLegendre.opIntMatrix_apply`,
  `PaperLib.HybridLegendre.integral_hybridFun_eq_opIntMatrix_of_lt`,
  `PaperLib.HybridLegendre.integral_hybridFun_top`,
  `PaperLib.HybridLegendre.hybridProj_integral_hybridFun`.
* **Determinants & operational differentiation**: `PaperLib.HybridLegendre.det_blockE`,
  `PaperLib.HybridLegendre.det_blockE_pos`, `PaperLib.HybridLegendre.det_opIntMatrix`,
  `PaperLib.HybridLegendre.det_opIntMatrix_pos`, `PaperLib.HybridLegendre.isUnit_opIntMatrix`,
  `PaperLib.HybridLegendre.isUnit_opIntMatrix_transpose`,
  `PaperLib.HybridLegendre.opDiffMatrix_def`,
  `PaperLib.HybridLegendre.opDiffMatrix_mul_transpose`,
  `PaperLib.HybridLegendre.transpose_mul_opDiffMatrix`.
* **Operational derivatives of polynomials**: `PaperLib.HybridLegendre.opDerivVec_zero`,
  `PaperLib.HybridLegendre.opDerivVec_succ`, `PaperLib.HybridLegendre.opDerivVec_eq_sum`,
  `PaperLib.HybridLegendre.polyInitVec_def`, `PaperLib.HybridLegendre.polyInitVec_apply`,
  `PaperLib.HybridLegendre.opDerivVec_eq_hybridCoeffVec_of_degree_lt`,
  `PaperLib.HybridLegendre.opDerivVec_one_one_X_sq_ne`.

## References

* Jie Shen, Tao Tang, and Li-Lian Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer, 2011 (DOI: 10.1007/978-3-540-71041-7).
* Z. H. Jiang and W. Schaufelberger, *Block Pulse Functions and Their Applications in Control
  Systems*, Springer, 1992 (DOI: 10.1007/bfb0009162).
* Hamid Reza Marzban and Mohsen Razzaghi, *Optimal control of linear delay systems via hybrid of
  block-pulse and Legendre polynomials*, Journal of the Franklin Institute, 2004
  (DOI: 10.1016/j.jfranklin.2003.12.011).
* Mohsen Razzaghi and Sohrab Yousefi, *The Legendre wavelets operational matrix of integration*,
  International Journal of Systems Science, 2001 (DOI: 10.1080/00207720120227).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Matrix Real Nat Polynomial

namespace PaperLib.HybridLegendre

-- ## Operational matrices of integration

section OperationalIntegrationDef

/-- Local inter-block operational integration matrix `H ∈ ℝ^{r × r}`:
`(H)_{m, n} = q⁻¹` when `m = 0` and `n = 0`, and `0` otherwise. -/
@[expose] def blockH (q r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun m n : Fin r ↦ if m.1 = 0 ∧ n.1 = 0 then (q : ℝ)⁻¹ else 0

/-- Definitional unfolding of `PaperLib.HybridLegendre.blockH`. -/
theorem blockH_def (q r : ℕ) :
    blockH q r = Matrix.of fun m n : Fin r ↦ if m.1 = 0 ∧ n.1 = 0 then (q : ℝ)⁻¹ else 0 :=
  rfl

/-- Entrywise evaluation formula for `PaperLib.HybridLegendre.blockH`. -/
@[grind =]
theorem blockH_apply (q r : ℕ) (m n : Fin r) :
    blockH q r m n = if m.1 = 0 ∧ n.1 = 0 then (q : ℝ)⁻¹ else 0 := rfl

/-- Local intra-block operational matrix of integration `E ∈ ℝ^{r × r}` scaled by `(2q)⁻¹`. -/
@[expose] def blockE (q r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun m n : Fin r ↦
    if m.1 = 0 ∧ (n.1 = 0 ∨ n.1 = 1) then (2 * (q : ℝ))⁻¹
    else if 1 ≤ m.1 ∧ n.1 + 1 = m.1 then -((2 * (q : ℝ) * (2 * (m : ℝ) + 1))⁻¹)
    else if 1 ≤ m.1 ∧ m.1 + 1 = n.1 then (2 * (q : ℝ) * (2 * (m : ℝ) + 1))⁻¹
    else 0

/-- Definitional unfolding of `PaperLib.HybridLegendre.blockE`. -/
theorem blockE_def (q r : ℕ) :
    blockE q r =
      Matrix.of fun m n : Fin r ↦
        if m.1 = 0 ∧ (n.1 = 0 ∨ n.1 = 1) then (2 * (q : ℝ))⁻¹
        else if 1 ≤ m.1 ∧ n.1 + 1 = m.1 then -((2 * (q : ℝ) * (2 * (m : ℝ) + 1))⁻¹)
        else if 1 ≤ m.1 ∧ m.1 + 1 = n.1 then (2 * (q : ℝ) * (2 * (m : ℝ) + 1))⁻¹
        else 0 := rfl

/-- Entrywise evaluation formula for `PaperLib.HybridLegendre.blockE`. -/
@[grind =]
theorem blockE_apply (q r : ℕ) (m n : Fin r) :
    blockE q r m n =
      if m.1 = 0 ∧ (n.1 = 0 ∨ n.1 = 1) then (2 * (q : ℝ))⁻¹
      else if 1 ≤ m.1 ∧ n.1 + 1 = m.1 then -((2 * (q : ℝ) * (2 * (m : ℝ) + 1))⁻¹)
      else if 1 ≤ m.1 ∧ m.1 + 1 = n.1 then (2 * (q : ℝ) * (2 * (m : ℝ) + 1))⁻¹
      else 0 := rfl

/-- Global order-`(q, r)` hybrid operational matrix of integration `P ∈ ℝ^{(qr) × (qr)}`:
block-upper-triangular with diagonal blocks `blockE q r` and strict superdiagonal blocks
`blockH q r`. -/
@[expose] def opIntMatrix (q r : ℕ) : Matrix (Fin (q * r)) (Fin (q * r)) ℝ :=
  Matrix.of fun i j : Fin (q * r) ↦
    let km := finProdFinEquiv.symm i
    let ln := finProdFinEquiv.symm j
    if km.1 = ln.1 then blockE q r km.2 ln.2
    else if km.1 < ln.1 then blockH q r km.2 ln.2
    else 0

/-- Definitional unfolding of `PaperLib.HybridLegendre.opIntMatrix`. -/
theorem opIntMatrix_def (q r : ℕ) :
    opIntMatrix q r =
      Matrix.of fun i j : Fin (q * r) ↦
        let km := finProdFinEquiv.symm i
        let ln := finProdFinEquiv.symm j
        if km.1 = ln.1 then blockE q r km.2 ln.2
        else if km.1 < ln.1 then blockH q r km.2 ln.2
        else 0 := rfl

/-- Entrywise evaluation formula for `PaperLib.HybridLegendre.opIntMatrix`. -/
@[grind =]
theorem opIntMatrix_apply (q r : ℕ) (i j : Fin (q * r)) :
    opIntMatrix q r i j =
      let km := finProdFinEquiv.symm i
      let ln := finProdFinEquiv.symm j
      if km.1 = ln.1 then blockE q r km.2 ln.2
      else if km.1 < ln.1 then blockH q r km.2 ln.2
      else 0 := rfl

end OperationalIntegrationDef

-- ## Exact integration identities and $L^2$-projection identity

section IntegrationIdentities

private lemma intervalIntegrable_hybridFun (q k m : ℕ) (a b : ℝ) :
    IntervalIntegrable (hybridFun q k m) volume a b := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono'
    (measurable_hybridFun q k m).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs] using abs_hybridFun_le_one q k m x

private lemma integral_hybridFun_of_lt_subinterval {q : ℕ} (hq : 0 < q) {k l : Fin q}
    (hkl : k < l) (m : ℕ) {t : ℝ} (ht : t ∈ subinterval q l) :
    ∫ s in (0 : ℝ)..t, hybridFun q k m s = if m = 0 then (q : ℝ)⁻¹ else 0 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hk_le_l : ((k : ℝ) + 1) / q ≤ (l : ℝ) / q :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hkl) hq_pos.le
  have ht_ge : ((k : ℝ) + 1) / q ≤ t := hk_le_l.trans ht.1
  have htail : ∫ s in t..1, hybridFun q k m s = 0 := by
    have hcongr : ∫ s in t..1, hybridFun q k m s = ∫ _ in t..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have ht1 : t ≤ 1 := (subinterval_subset_Ico l.isLt ht).2.le
      rw [Set.uIcc_of_le ht1] at hs
      rw [hybridFun_apply, blockPulse_of_notMem ?_, zero_mul]
      rw [mem_subinterval_iff q k.1 s, not_and_or]
      exact Or.inr (not_lt.mpr (ht_ge.trans hs.1))
    rw [hcongr, intervalIntegral.integral_zero]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_hybridFun q k m 0 t) (intervalIntegrable_hybridFun q k m t 1)
  rw [htail, add_zero] at hadj
  rw [hadj]
  rcases eq_or_ne m 0 with rfl | hm0
  · have h0 : hybridFun q k 0 = blockPulse q k := by
      ext s; simp [hybridFun_apply, Polynomial.legendre_zero]
    simp only [↓reduceIte, h0, integral_blockPulse k.isLt]
  · simp only [hm0, ↓reduceIte]
    have hmul : hybridFun q k m = fun s ↦ hybridFun q k m s * hybridFun q k 0 s := by
      ext s
      simp only [hybridFun_apply, Polynomial.legendre_zero, Polynomial.eval_one, mul_one]
      rw [mul_right_comm (blockPulse q k s), blockPulse_mul_blockPulse]
      simp
    rw [hmul, integral_hybridFun_mul_hybridFun k.isLt k.isLt m 0]
    simp [hm0]

private lemma integral_hybridFun_of_gt_subinterval {q : ℕ} (hq : 0 < q) {k l : Fin q}
    (hlk : l < k) (m : ℕ) {t : ℝ} (ht : t ∈ subinterval q l) :
    ∫ s in (0 : ℝ)..t, hybridFun q k m s = 0 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hl_le_k : ((l : ℝ) + 1) / q ≤ (k : ℝ) / q :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlk) hq_pos.le
  have ht_nonneg : 0 ≤ t := (subinterval_subset_Ico l.isLt ht).1
  have hcongr : ∫ s in (0 : ℝ)..t, hybridFun q k m s = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht_nonneg] at hs
    rw [hybridFun_apply, blockPulse_of_notMem ?_, zero_mul]
    rw [mem_subinterval_iff q k.1 s, not_and_or]
    exact Or.inl (not_le.mpr (hs.2.trans_lt (ht.2.trans_le hl_le_k)))
  rw [hcongr, intervalIntegral.integral_zero]

private lemma integral_hybridFun_of_mem_subinterval {q : ℕ} (hq : 0 < q) (k : Fin q) (m : ℕ)
    {t : ℝ} (ht : t ∈ subinterval q k) :
    ∫ s in (0 : ℝ)..t, hybridFun q k m s =
      if m = 0 then (2 * (q : ℝ))⁻¹ * (hybridFun q k 0 t + hybridFun q k 1 t)
      else (2 * (q : ℝ) * (2 * (m : ℝ) + 1))⁻¹ *
        (hybridFun q k (m + 1) t - hybridFun q k (m - 1) t) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hk_nonneg : 0 ≤ (k : ℝ) / q := div_nonneg (Nat.cast_nonneg _) hq_pos.le
  have hleft : ∫ s in (0 : ℝ)..((k : ℝ) / q), hybridFun q k m s = 0 := by
    have hcongr : ∫ s in (0 : ℝ)..((k : ℝ) / q), hybridFun q k m s =
        ∫ _ in (0 : ℝ)..((k : ℝ) / q), (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ s ∂volume, s ≠ (k : ℝ) / q := ae_iff.mpr (by simp)
      filter_upwards [hne] with s hs_ne hs
      rw [Set.uIoc_of_le hk_nonneg] at hs
      rw [hybridFun_apply, blockPulse_of_notMem ?_, zero_mul]
      rw [mem_subinterval_iff q k.1 s, not_and_or]
      exact Or.inl (not_le.mpr (lt_of_le_of_ne hs.2 hs_ne))
    rw [hcongr, intervalIntegral.integral_zero]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_hybridFun q k m 0 ((k : ℝ) / q))
    (intervalIntegrable_hybridFun q k m ((k : ℝ) / q) t)
  rw [hleft, zero_add] at hadj
  rw [← hadj]
  have hcongr2 : ∫ s in ((k : ℝ) / q)..t, hybridFun q k m s =
      ∫ s in ((k : ℝ) / q)..t,
        (Polynomial.legendre m).eval (2 * (q : ℝ) * s - 2 * (k : ℝ) - 1) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    rw [hybridFun_apply, blockPulse_of_mem k.isLt ⟨hs.1, hs.2.trans_lt ht.2⟩, one_mul]
  rw [hcongr2]
  have h2q : 2 * (q : ℝ) ≠ 0 := by positivity
  have harg_at_k : 2 * (q : ℝ) * ((k : ℝ) / q) - 2 * (k : ℝ) - 1 = -1 := by
    field_simp [hq_pos.ne']; ring
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [↓reduceIte]
    let F : ℝ → ℝ := fun s ↦ (2 * (q : ℝ))⁻¹ *
      ((Polynomial.legendre 0).eval (2 * (q : ℝ) * s - 2 * (k : ℝ) - 1) +
        (Polynomial.legendre 1).eval (2 * (q : ℝ) * s - 2 * (k : ℝ) - 1))
    have hF_eq : F = fun s ↦ s - (k : ℝ) / q := by
      ext s
      simp only [F, Polynomial.legendre_zero, Polynomial.legendre_one, Polynomial.eval_one,
        Polynomial.eval_X]
      field_simp [hq_pos.ne']; ring
    have hderiv : ∀ s ∈ Set.uIcc ((k : ℝ) / q) t,
        HasDerivAt F ((Polynomial.legendre 0).eval (2 * (q : ℝ) * s - 2 * (k : ℝ) - 1)) s := by
      intro s _
      rw [hF_eq, Polynomial.legendre_zero, Polynomial.eval_one]
      simpa using (hasDerivAt_id s).sub_const ((k : ℝ) / q)
    have hcont0 : Continuous
        (fun s : ℝ ↦ (Polynomial.legendre 0).eval (2 * (q : ℝ) * s - 2 * (k : ℝ) - 1)) :=
      (Polynomial.legendre 0).continuous.comp (by fun_prop)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont0.intervalIntegrable _ _)
    have hFk : F ((k : ℝ) / q) = 0 := by simp [hF_eq]
    have hFt : F t = (2 * (q : ℝ))⁻¹ * (hybridFun q k 0 t + hybridFun q k 1 t) := by
      simp only [F, hybridFun_apply, blockPulse_of_mem k.isLt ht, one_mul]
    rw [hftc, hFk, hFt, sub_zero]
  · simp only [hm0, ↓reduceIte]
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    let F : ℝ → ℝ := fun s ↦ (2 * (q : ℝ) * (2 * (m : ℝ) + 1))⁻¹ *
      ((Polynomial.legendre (m + 1)).eval (2 * (q : ℝ) * s - 2 * (k : ℝ) - 1) -
        (Polynomial.legendre (m - 1)).eval (2 * (q : ℝ) * s - 2 * (k : ℝ) - 1))
    have hderiv : ∀ s ∈ Set.uIcc ((k : ℝ) / q) t,
        HasDerivAt F ((Polynomial.legendre m).eval (2 * (q : ℝ) * s - 2 * (k : ℝ) - 1)) s := by
      intro s _
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * (q : ℝ) * x - 2 * (k : ℝ) - 1) (2 * (q : ℝ)) s := by
        simpa using ((hasDerivAt_id s).const_mul (2 * (q : ℝ))).sub_const (2 * (k : ℝ) + 1)
      have h1 := ((Polynomial.legendre (m + 1)).hasDerivAt _).comp s hlin
      have h2 := ((Polynomial.legendre (m - 1)).hasDerivAt _).comp s hlin
      refine ((h1.sub h2).const_mul (2 * (q : ℝ) * (2 * (m : ℝ) + 1))⁻¹).congr_deriv ?_
      have hrel := congrArg (Polynomial.eval (2 * (q : ℝ) * s - 2 * (k : ℝ) - 1))
        (PaperLib.Polynomial.derivative_legendre_succ_sub_of_one_le hm1)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hrel
      calc
        (2 * (q : ℝ) * (2 * (m : ℝ) + 1))⁻¹ *
            ((Polynomial.derivative (Polynomial.legendre (m + 1))).eval _ * (2 * (q : ℝ)) -
              (Polynomial.derivative (Polynomial.legendre (m - 1))).eval _ * (2 * (q : ℝ)))
          = (2 * (q : ℝ) * (2 * (m : ℝ) + 1))⁻¹ * (2 * (q : ℝ)) *
              ((Polynomial.derivative (Polynomial.legendre (m + 1))).eval _ -
                (Polynomial.derivative (Polynomial.legendre (m - 1))).eval _) := by ring
        _ = (2 * (q : ℝ) * (2 * (m : ℝ) + 1))⁻¹ * (2 * (q : ℝ)) *
              ((2 * (m : ℝ) + 1) *
                (Polynomial.legendre m).eval (2 * (q : ℝ) * s - 2 * (k : ℝ) - 1)) := by rw [hrel]
        _ = (Polynomial.legendre m).eval (2 * (q : ℝ) * s - 2 * (k : ℝ) - 1) := by
              field_simp [h2q, h2m1]
    have hcontm : Continuous
        (fun s : ℝ ↦ (Polynomial.legendre m).eval (2 * (q : ℝ) * s - 2 * (k : ℝ) - 1)) :=
      (Polynomial.legendre m).continuous.comp (by fun_prop)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcontm.intervalIntegrable _ _)
    have hFk : F ((k : ℝ) / q) = 0 := by
      simp only [F, harg_at_k]
      obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      rw [Nat.add_sub_cancel, Polynomial.legendre_eval_neg_one, Polynomial.legendre_eval_neg_one,
        show p + 1 + 1 = p + 2 by ring, pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one,
        sub_self, mul_zero]
    have hFt : F t = (2 * (q : ℝ) * (2 * (m : ℝ) + 1))⁻¹ *
        (hybridFun q k (m + 1) t - hybridFun q k (m - 1) t) := by
      simp only [F, hybridFun_apply, blockPulse_of_mem k.isLt ht, one_mul]
    rw [hftc, hFk, hFt, sub_zero]

private lemma opIntMatrix_mulVec_of_mem_subinterval {q r : ℕ} (k l : Fin q) (m : Fin r)
    {t : ℝ} (ht : t ∈ subinterval q l) :
    (opIntMatrix q r *ᵥ hybridVec q r t) (finProdFinEquiv (k, m)) =
      if k = l then ∑ n : Fin r, blockE q r m n * hybridFun q k n t
      else if k < l then (if m.1 = 0 then (q : ℝ)⁻¹ else 0)
      else 0 := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single l]
  · simp only [opIntMatrix_apply, Equiv.symm_apply_apply, hybridVec_finProdFinEquiv]
    split_ifs with hkl hlt hm0
    · subst hkl; rfl
    · rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_of_lt m.isLt⟩]
      · simp [blockH_apply, hybridFun_apply, blockPulse_of_mem l.isLt ht,
          Polynomial.legendre_zero, hm0]
      · intro n _ hn
        have hn0 : n.1 ≠ 0 := fun h ↦ hn (Fin.ext h)
        simp [blockH_apply, hn0]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun n _ ↦ ?_
      simp [blockH_apply, hm0]
    · simp [zero_mul]
  · intro l' _ hl'
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [hybridVec_finProdFinEquiv, hybridFun_apply]
    have hnot : t ∉ subinterval q l' :=
      Set.disjoint_left.mp (pairwise_disjoint_subinterval q (fun h ↦ hl' (Fin.ext h.symm))) ht
    rw [blockPulse_of_notMem hnot, zero_mul, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma sum_blockE_mul_hybridFun_of_lt {q r : ℕ} (k : Fin q) (m : Fin r)
    (hm : m.1 + 1 < r) (t : ℝ) :
    ∑ n : Fin r, blockE q r m n * hybridFun q k n t =
      if m.1 = 0 then (2 * (q : ℝ))⁻¹ * (hybridFun q k 0 t + hybridFun q k 1 t)
      else (2 * (q : ℝ) * (2 * (m : ℝ) + 1))⁻¹ *
        (hybridFun q k (m + 1) t - hybridFun q k (m - 1) t) := by
  rcases eq_or_ne m.1 0 with hm0 | hm0
  · simp only [hm0, ↓reduceIte]
    let n0 : Fin r := ⟨0, Nat.zero_lt_of_lt hm⟩
    let n1 : Fin r := ⟨1, by omega⟩
    have hn01 : n0 ≠ n1 := by simp [Fin.ext_iff, n0, n1]
    have hsum : ∑ n : Fin r, blockE q r m n * hybridFun q k n t =
        blockE q r m n0 * hybridFun q k n0 t + blockE q r m n1 * hybridFun q k n1 t := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hn01.symm, Finset.mem_univ n1⟩)]
      have hrest :
          ∑ n ∈ (Finset.univ.erase n0).erase n1, blockE q r m n * hybridFun q k n t = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have h1 : n ≠ n1 := (Finset.mem_erase.mp hn).1
        have h0 : n ≠ n0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
        have hv1 : n.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
        have hv0 : n.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
        simp [blockE_apply, hm0, hv0, hv1]
      rw [hrest, add_zero]
    have hE0 : blockE q r m n0 = (2 * (q : ℝ))⁻¹ := by
      simp [blockE_apply, hm0, n0]
    have hE1 : blockE q r m n1 = (2 * (q : ℝ))⁻¹ := by
      simp [blockE_apply, hm0, n1]
    rw [hsum, hE0, hE1]
    dsimp only [n0, n1]
    ring
  · simp only [hm0, ↓reduceIte]
    have hm1 : 1 ≤ m.1 := Nat.one_le_iff_ne_zero.mpr hm0
    let n_prev : Fin r := ⟨m.1 - 1, by omega⟩
    let n_next : Fin r := ⟨m.1 + 1, hm⟩
    have hnp_nn : n_prev ≠ n_next := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only [n_prev, n_next] at hv
      omega
    have hsum : ∑ n : Fin r, blockE q r m n * hybridFun q k n t =
        blockE q r m n_prev * hybridFun q k n_prev t +
          blockE q r m n_next * hybridFun q k n_next t := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n_prev),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨hnp_nn.symm, Finset.mem_univ n_next⟩)]
      have hrest : ∑ n ∈ (Finset.univ.erase n_prev).erase n_next,
          blockE q r m n * hybridFun q k n t = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have h1 : n ≠ n_next := (Finset.mem_erase.mp hn).1
        have h0 : n ≠ n_prev := (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
        have hv1' : n.1 ≠ m.1 + 1 := fun h ↦ h1 (Fin.ext h)
        have hv0' : n.1 ≠ m.1 - 1 := fun h ↦ h0 (Fin.ext h)
        have hv1 : m.1 + 1 ≠ n.1 := by omega
        have hv0 : n.1 + 1 ≠ m.1 := by omega
        simp [blockE_apply, hm0, hm1, hv0, hv1]
      rw [hrest, add_zero]
    have hE_prev : blockE q r m n_prev = -((2 * (q : ℝ) * (2 * (m : ℝ) + 1))⁻¹) := by
      have hprev_eq : n_prev.1 + 1 = m.1 := Nat.sub_add_cancel hm1
      simp [blockE_apply, hm0, hm1, hprev_eq]
    have hE_next : blockE q r m n_next = (2 * (q : ℝ) * (2 * (m : ℝ) + 1))⁻¹ := by
      have hnot_next : ¬(n_next.1 + 1 = m.1) := by dsimp only [n_next]; omega
      have hnext_eq : m.1 + 1 = n_next.1 := rfl
      simp [blockE_apply, hm0, hm1, hnot_next, hnext_eq]
    rw [hsum, hE_prev, hE_next]
    dsimp only [n_prev, n_next]
    ring

/-- **Exact integration identity for interior degrees `m + 1 < r`**:
`∫ s in 0..t, b_{km}(s) ds = (P *ᵥ B(t))_{(k, m)}` for every `t ∈ [0, 1)`. -/
theorem integral_hybridFun_eq_opIntMatrix_of_lt {q r : ℕ} (hq : 0 < q) (k : Fin q) (m : Fin r)
    (hm : m.1 + 1 < r) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..t, hybridFun q k m s =
      (opIntMatrix q r *ᵥ hybridVec q r t) (finProdFinEquiv (k, m)) := by
  have ht_u : t ∈ ⋃ l : Fin q, subinterval q l := (iUnion_subinterval_eq_Ico hq).symm ▸ ht
  obtain ⟨l, htl⟩ := Set.mem_iUnion.mp ht_u
  rw [opIntMatrix_mulVec_of_mem_subinterval k l m htl]
  rcases lt_trichotomy (k : ℕ) (l : ℕ) with hkl | hkl | hlk
  · have hne : k ≠ l := fun h ↦ hkl.ne (congrArg Fin.val h)
    have hlt : k < l := hkl
    simp only [hne, hlt, ↓reduceIte]
    exact integral_hybridFun_of_lt_subinterval hq hlt m htl
  · obtain rfl : k = l := Fin.ext hkl
    simp only [↓reduceIte, sum_blockE_mul_hybridFun_of_lt k m hm t,
      integral_hybridFun_of_mem_subinterval hq k m htl]
  · have hne : k ≠ l := fun h ↦ hlk.ne' (congrArg Fin.val h)
    have hnot_lt : ¬(k < l) := not_lt.mpr hlk.le
    simp only [hne, hnot_lt, ↓reduceIte]
    exact integral_hybridFun_of_gt_subinterval hq hlk m htl

/-- **Exact integration identity at the top degree `m = r - 1`**:
`∫ s in 0..t, b_{k, r-1}(s) ds = (P *ᵥ B(t))_{(k, r-1)} + (2q(2r - 1))⁻¹ b_{kr}(t)` for every
`t ∈ [0, 1)`. -/
theorem integral_hybridFun_top {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (k : Fin q)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..t, hybridFun q k (r - 1) s =
      (opIntMatrix q r *ᵥ hybridVec q r t)
        (finProdFinEquiv (k, ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)) +
        (1 / (2 * (q : ℝ) * (2 * (r : ℝ) - 1))) * hybridFun q k r t := by
  have ht_u : t ∈ ⋃ l : Fin q, subinterval q l := (iUnion_subinterval_eq_Ico hq).symm ▸ ht
  obtain ⟨l, htl⟩ := Set.mem_iUnion.mp ht_u
  let mTop : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  rw [opIntMatrix_mulVec_of_mem_subinterval k l mTop htl]
  rcases lt_trichotomy (k : ℕ) (l : ℕ) with hkl | hkl | hlk
  · have hne : k ≠ l := fun h ↦ hkl.ne (congrArg Fin.val h)
    have hlt : k < l := hkl
    have hnot : t ∉ subinterval q k :=
      Set.disjoint_left.mp (pairwise_disjoint_subinterval q (fun h ↦ hne (Fin.ext h.symm))) htl
    rw [integral_hybridFun_of_lt_subinterval hq hlt (r - 1) htl]
    simp only [hne, hlt, ↓reduceIte, hybridFun_apply, blockPulse_of_notMem hnot, zero_mul,
      mul_zero, add_zero, mTop]
  · obtain rfl : k = l := Fin.ext hkl
    simp only [↓reduceIte, integral_hybridFun_of_mem_subinterval hq k (r - 1) htl]
    rcases eq_or_ne r 1 with rfl | hr1
    · simp only [Nat.sub_self, ↓reduceIte, Nat.cast_one, mTop, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, blockE_apply, Fin.val_eq_zero, true_and,
        true_or, one_div]
      ring
    · have hm0 : r - 1 ≠ 0 := by omega
      have hm1 : 1 ≤ r - 1 := by omega
      simp only [hm0, ↓reduceIte]
      let n_prev : Fin r := ⟨r - 2, by omega⟩
      rw [Finset.sum_eq_single n_prev]
      · have hprev_eq : n_prev.1 + 1 = mTop.1 := by simp [n_prev, mTop]; omega
        have hcast1 : 2 * ((r - 1 : ℕ) : ℝ) + 1 = 2 * (r : ℝ) - 1 := by
          rw [Nat.cast_sub hr]; push_cast; ring
        have hsub1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
        have hsub2 : r - 1 - 1 = r - 2 := by omega
        simp only [blockE_apply, mTop, hm0, false_and, ↓reduceIte, hm1, hprev_eq, and_self,
          n_prev, hcast1, hsub1, hsub2, one_div]
        ring
      · intro n _ hn
        have hn_ne : n.1 ≠ r - 2 := fun h ↦ hn (Fin.ext h)
        have hprev_ne : n.1 + 1 ≠ mTop.1 := by simp [mTop]; omega
        have hnext_ne : mTop.1 + 1 ≠ n.1 := by simp [mTop]; omega
        simp [blockE_apply, mTop, hm0, hm1, hprev_ne, hnext_ne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hne : k ≠ l := fun h ↦ hlk.ne' (congrArg Fin.val h)
    have hnot_lt : ¬(k < l) := not_lt.mpr hlk.le
    have hnot : t ∉ subinterval q k :=
      Set.disjoint_left.mp (pairwise_disjoint_subinterval q (fun h ↦ hne (Fin.ext h.symm))) htl
    rw [integral_hybridFun_of_gt_subinterval hq hlk (r - 1) htl]
    simp only [hne, hnot_lt, ↓reduceIte, hybridFun_apply, blockPulse_of_notMem hnot, zero_mul,
      mul_zero, add_zero]

private lemma hybridProj_add {q r : ℕ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) (t : ℝ) :
    hybridProj q r (fun u ↦ f u + g u) t = hybridProj q r f t + hybridProj q r g t := by
  rw [hybridProj_eq_sum, hybridProj_eq_sum, hybridProj_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hybridCoeff_def, hybridCoeff_def, hybridCoeff_def]
  have hrew : (fun u ↦ (f u + g u) * hybridFun q k m u) =
      fun u ↦ f u * hybridFun q k m u + g u * hybridFun q k m u := by ext u; ring
  have hbd : ∀ u, ‖hybridFun q k m u‖ ≤ 1 := fun u ↦ by
    simpa only [Real.norm_eq_abs] using abs_hybridFun_le_one q k m u
  have hmeas : AEStronglyMeasurable (hybridFun q k m) (volume.restrict (Set.Ioo 0 1)) :=
    (measurable_hybridFun q k m).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono Set.Ioo_subset_Ico_self le_rfl)
  have hf1 : IntervalIntegrable (fun u ↦ f u * hybridFun q k m u) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hf).bdd_mul hmeas
      (Filter.Eventually.of_forall hbd)).congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hg1 : IntervalIntegrable (fun u ↦ g u * hybridFun q k m u) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hg).bdd_mul hmeas
      (Filter.Eventually.of_forall hbd)).congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [hrew, intervalIntegral.integral_add hf1 hg1]
  ring

private lemma hybridProj_const_mul (q r : ℕ) (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    hybridProj q r (fun u ↦ c * f u) t = c * hybridProj q r f t := by
  rw [hybridProj_eq_sum, hybridProj_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hybridCoeff_def, hybridCoeff_def]
  have hrew : (fun u ↦ c * f u * hybridFun q k m u) =
      fun u ↦ c * (f u * hybridFun q k m u) := by ext u; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  ring

private lemma hybridProj_hybridFun_eq_zero_of_le {q r k n : ℕ} (hn : r ≤ n) (t : ℝ) :
    hybridProj q r (hybridFun q k n) t = 0 := by
  rw [hybridProj_eq_sum]
  refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
  rcases lt_or_ge k q with hk | hk
  · rw [hybridCoeff_hybridFun l.isLt hk m.1 n]
    simp only [show ¬(l.1 = k ∧ m.1 = n) by intro h; have := h.2; omega, ↓reduceIte, zero_mul]
  · have hfn : hybridFun q k n = 0 := funext fun s ↦ hybridFun_eq_zero_of_le hk s
    rw [hfn]
    have h0 : hybridCoeff q (0 : ℝ → ℝ) l m = 0 := by simp [hybridCoeff_def]
    rw [h0, zero_mul]

private lemma hybridProj_opIntMatrix_row {q r : ℕ} (hq : 0 < q) (i₀ : Fin (q * r)) (t : ℝ) :
    hybridProj q r (fun u ↦ (opIntMatrix q r *ᵥ hybridVec q r u) i₀) t =
      (opIntMatrix q r *ᵥ hybridVec q r t) i₀ := by
  let c : Fin (q * r) → ℝ := fun j ↦ opIntMatrix q r i₀ j
  have hc : c = hybridCoeffVec q r (fun u ↦ (opIntMatrix q r *ᵥ hybridVec q r u) i₀) :=
    eq_hybridCoeffVec_of_eqOn hq fun u _ ↦ rfl
  rw [hybridProj_apply, ← hc]
  rfl

/-- **$L^2$-projection identity for indefinite integrals of hybrid basis functions**:
for all `k < q` and `m < r`, the order-`(q, r)` hybrid $L^2$ projection of
`u ↦ ∫ s in 0..u, b_{km}(s) ds` equals `(P *ᵥ B(t))_{(k, m)}` for every `t ∈ [0, 1)`. -/
theorem hybridProj_integral_hybridFun {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (k : Fin q) (m : Fin r)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    hybridProj q r (fun u ↦ ∫ s in (0 : ℝ)..u, hybridFun q k m s) t =
      (opIntMatrix q r *ᵥ hybridVec q r t) (finProdFinEquiv (k, m)) := by
  have _ := ht
  by_cases hm : m.1 + 1 < r
  · have hcongr : hybridProj q r (fun u ↦ ∫ s in (0 : ℝ)..u, hybridFun q k m s) t =
        hybridProj q r
          (fun u ↦ (opIntMatrix q r *ᵥ hybridVec q r u) (finProdFinEquiv (k, m))) t := by
      rw [hybridProj_apply, hybridProj_apply]
      congr 1; ext j
      obtain ⟨⟨l, n⟩, rfl⟩ := finProdFinEquiv.surjective j
      rw [hybridCoeffVec_finProdFinEquiv, hybridCoeffVec_finProdFinEquiv]
      refine hybridCoeff_congr_ae ?_ l n
      filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
      exact integral_hybridFun_eq_opIntMatrix_of_lt hq k m hm hu
    rw [hcongr, hybridProj_opIntMatrix_row hq]
  · have hmlt : m.1 < r := m.isLt
    have hm_eq : m = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := by
      refine Fin.ext ?_; dsimp; omega
    subst hm_eq
    let g : ℝ → ℝ := fun u ↦ (opIntMatrix q r *ᵥ hybridVec q r u)
      (finProdFinEquiv (k, ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩))
    let α : ℝ := 1 / (2 * (q : ℝ) * (2 * (r : ℝ) - 1))
    have hcongr : hybridProj q r (fun u ↦ ∫ s in (0 : ℝ)..u, hybridFun q k (r - 1) s) t =
        hybridProj q r (fun u ↦ g u + α * hybridFun q k r u) t := by
      rw [hybridProj_apply, hybridProj_apply]
      congr 1; ext j
      obtain ⟨⟨l, n⟩, rfl⟩ := finProdFinEquiv.surjective j
      rw [hybridCoeffVec_finProdFinEquiv, hybridCoeffVec_finProdFinEquiv]
      refine hybridCoeff_congr_ae ?_ l n
      filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
      exact integral_hybridFun_top hq hr k hu
    have hg_int : IntervalIntegrable g volume 0 1 := by
      have hrew : g = fun u ↦
          ∑ j : Fin (q * r),
            opIntMatrix q r (finProdFinEquiv (k, ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)) j *
              hybridVec q r u j := by ext u; rfl
      rw [hrew]
      have heq_sum : (fun u ↦
            ∑ j : Fin (q * r),
              opIntMatrix q r (finProdFinEquiv (k, ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)) j *
                hybridVec q r u j) =
          ∑ j : Fin (q * r), fun u ↦
            opIntMatrix q r (finProdFinEquiv (k, ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)) j *
              hybridVec q r u j := by ext u; simp
      rw [heq_sum]
      refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
      have hmem : MemLp (hybridVec q r · j) 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
        memLp_hybridVec_coord q r j
      have hico : IntegrableOn (hybridVec q r · j) (Set.Ico (0 : ℝ) 1) volume :=
        hmem.integrable one_le_two
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      exact (hico.mono_set Set.Ioo_subset_Ico_self).const_mul _
    rw [hcongr, hybridProj_add hg_int ((intervalIntegrable_hybridFun q k r 0 1).const_mul α) t,
      hybridProj_opIntMatrix_row hq, hybridProj_const_mul,
      hybridProj_hybridFun_eq_zero_of_le le_rfl t, mul_zero, add_zero]

end IntegrationIdentities

-- ## Nonsingularity and operational matrix of differentiation

section OperationalDifferentiation

private lemma blockE_submatrix_corner (q k : ℕ) :
    let j₀ : Fin (k + 3) := (Fin.last (k + 1)).castSucc
    let M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
      (blockE q (k + 3)).submatrix (Fin.last (k + 2)).succAbove j₀.succAbove
    M.submatrix (Fin.last (k + 1)).succAbove (Fin.last (k + 1)).succAbove = blockE q (k + 1) := by
  ext a b
  have ha : ((Fin.last (k + 2)).succAbove ((Fin.last (k + 1)).succAbove a) : ℕ) = a.1 := by
    simp [Fin.succAbove_of_castSucc_lt]
  have hb_inner : ((Fin.last (k + 1)).succAbove b : ℕ) = b.1 := by
    simp [Fin.succAbove_of_castSucc_lt]
  have hb : (((Fin.last (k + 1)).castSucc).succAbove ((Fin.last (k + 1)).succAbove b) : ℕ) =
      b.1 := by
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
    exact hb_inner
  simp only [Matrix.submatrix_apply, blockE_apply, ha, hb]

/-- Exact determinant formula for the local operational integration matrix `blockE q r`:
`det(blockE q r) = r! / (q^r (2r)!)` for all `0 < q` and `0 < r`. -/
theorem det_blockE {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    (blockE q r).det = (r ! : ℝ) / ((q : ℝ) ^ r * ((2 * r) ! : ℝ)) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | _ | _ | k
    · exact absurd hr (lt_irrefl 0)
    · rw [Matrix.det_fin_one, blockE_apply]
      simp only [Fin.val_zero]
      norm_num
      ring
    · rw [Matrix.det_fin_two]
      simp only [blockE_apply, Fin.val_zero, Fin.val_one, or_true, and_self, ↓reduceIte,
        or_false, zero_ne_one, and_false, false_and, le_refl, zero_add,
        Nat.add_eq_left, one_ne_zero, Nat.cast_one]
      have h4 : ((2 * 2)! : ℝ) = 24 := by norm_num
      rw [h4]
      field_simp [hq_ne]; ring
    · have hrow := Matrix.det_succ_row (blockE q (k + 3)) (Fin.last (k + 2))
      let j₀ : Fin (k + 3) := (Fin.last (k + 1)).castSucc
      have hj₀_val : j₀.1 = k + 1 := rfl
      rw [Finset.sum_eq_single j₀] at hrow
      · let M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
          (blockE q (k + 3)).submatrix (Fin.last (k + 2)).succAbove j₀.succAbove
        have hcol := Matrix.det_succ_column M (Fin.last (k + 1))
        let i₀ : Fin (k + 2) := Fin.last (k + 1)
        rw [Finset.sum_eq_single i₀] at hcol
        · have hcorner : M.submatrix i₀.succAbove (Fin.last (k + 1)).succAbove = blockE q (k + 1) :=
            blockE_submatrix_corner q k
          rw [hcorner, ih (k + 1) (by omega) (by omega)] at hcol
          have hsign1 : (-1 : ℝ) ^ ((Fin.last (k + 2) : ℕ) + (j₀ : ℕ)) = -1 := by
            have hodd : Odd ((Fin.last (k + 2) : ℕ) + (j₀ : ℕ)) :=
              ⟨k + 1, by simp [hj₀_val]; omega⟩
            exact hodd.neg_one_pow
          have hsign2 : (-1 : ℝ) ^ ((i₀ : ℕ) + ((Fin.last (k + 1) : Fin (k + 2)) : ℕ)) = 1 := by
            have heven : Even ((i₀ : ℕ) + ((Fin.last (k + 1) : Fin (k + 2)) : ℕ)) :=
              ⟨k + 1, by simp [i₀]⟩
            exact heven.neg_one_pow
          have hentry1 : blockE q (k + 3) (Fin.last (k + 2)) j₀ =
              -((2 * (q : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) + 1))⁻¹) := by
            have hn1 : 1 ≤ k + 2 := by omega
            have hrel : (k + 1) + 1 = k + 2 := rfl
            simp [blockE_apply, hj₀_val, hn1, hrel]
          have hentry2 : M i₀ (Fin.last (k + 1)) =
              (2 * (q : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 1))⁻¹ := by
            have hi_cast : ((Fin.last (k + 2)).succAbove i₀ : ℕ) = k + 1 := by
              simp [i₀, Fin.succAbove_of_castSucc_lt]
            have hj_cast : (j₀.succAbove (Fin.last (k + 1)) : ℕ) = k + 2 := by
              rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]; rfl
            have hne0 : ¬(k + 1 = 0 ∧ (k + 2 = 0 ∨ k + 2 = 1)) := by omega
            have hne1 : k + 2 + 1 ≠ k + 1 := by omega
            have hpos : 1 ≤ k + 1 ∧ (k + 1) + 1 = k + 2 := by omega
            simp only [M, Matrix.submatrix_apply, blockE_apply, hi_cast, hj_cast, hne0, hne1,
              hpos, true_and, and_self, ↓reduceIte]
          rw [hcol, hsign1, hsign2, hentry1, hentry2] at hrow
          change (blockE q (k + 3)).det = _ at hrow
          rw [hrow]
          have hfac_n : ((k + 3)! : ℝ) = ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k + 1)! : ℝ) := by
            rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
          have hfac_2n : ((2 * (k + 3))! : ℝ) =
              (2 * (k : ℝ) + 6) * (2 * (k : ℝ) + 5) * (2 * (k : ℝ) + 4) * (2 * (k : ℝ) + 3) *
                ((2 * (k + 1))! : ℝ) := by
            rw [show 2 * (k + 3) = (((2 * (k + 1) + 1) + 1) + 1) + 1 by omega,
              Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
            push_cast; ring
          have hpow_q : (q : ℝ) ^ (k + 3) = (q : ℝ) ^ 2 * (q : ℝ) ^ (k + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hfac_n, hfac_2n, hpow_q]
          have hne_f1 : ((k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hne_f2 : ((2 * (k + 1))! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hne_qk : (q : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hq_ne
          have hne1 : 2 * ((k + 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
          have hne2 : 2 * ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
          have hne3 : (2 * (k : ℝ) + 6) * (2 * (k : ℝ) + 5) * (2 * (k : ℝ) + 4) *
              (2 * (k : ℝ) + 3) ≠ 0 := by positivity
          push_cast at hne1 hne2 ⊢
          field_simp [hq_ne, hne_f1, hne_f2, hne_qk, hne1, hne2, hne3]
          ring
        · intro i _ hi
          have hi_val : i.1 ≠ k + 1 := fun h ↦ hi (Fin.ext h)
          have hi_cast : ((Fin.last (k + 2)).succAbove i : ℕ) = i.1 := by
            simp [Fin.succAbove_of_castSucc_lt]
          have hj_cast : (j₀.succAbove (Fin.last (k + 1)) : ℕ) = k + 2 := by
            rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]; rfl
          simp only [M, Matrix.submatrix_apply, blockE_apply, hi_cast, hj_cast]
          have hne0 : ¬(i.1 = 0 ∧ (k + 2 = 0 ∨ k + 2 = 1)) := by omega
          have hne1 : ¬(1 ≤ i.1 ∧ (k + 2) + 1 = i.1) := by omega
          have hne2 : ¬(1 ≤ i.1 ∧ i.1 + 1 = k + 2) := by omega
          rw [ite_eq_right (fun h ↦ absurd h hne0), ite_eq_right (fun h ↦ absurd h hne1),
            ite_eq_right (fun h ↦ absurd h hne2), mul_zero, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro j _ hj
        have hj_val : j.1 ≠ k + 1 := fun h ↦ hj (Fin.ext h)
        simp only [blockE_apply, Fin.val_last]
        have hne0 : ¬(k + 2 = 0 ∧ (j.1 = 0 ∨ j.1 = 1)) := by omega
        have hne1 : ¬(1 ≤ k + 2 ∧ j.1 + 1 = k + 2) := by omega
        have hne2 : ¬(1 ≤ k + 2 ∧ (k + 2) + 1 = j.1) := by omega
        rw [ite_eq_right (fun h ↦ absurd h hne0), ite_eq_right (fun h ↦ absurd h hne1),
          ite_eq_right (fun h ↦ absurd h hne2), mul_zero, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Strict positivity of `det(blockE q r)` for all `0 < q` and `0 < r`. -/
theorem det_blockE_pos {q r : ℕ} (hq : 0 < q) (hr : 0 < r) : 0 < (blockE q r).det := by
  rw [det_blockE hq hr]
  have : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  positivity

private def blockTriMat (q r : ℕ) (E H : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin (q * r)) (Fin (q * r)) ℝ :=
  Matrix.of fun i j : Fin (q * r) ↦
    let km := finProdFinEquiv.symm i
    let ln := finProdFinEquiv.symm j
    if km.1 = ln.1 then E km.2 ln.2
    else if km.1 < ln.1 then H km.2 ln.2
    else 0

private def shiftBlockEquiv (q r : ℕ) : Fin r ⊕ Fin (q * r) ≃ Fin ((q + 1) * r) where
  toFun
    | Sum.inl m => finProdFinEquiv ((0 : Fin (q + 1)), m)
    | Sum.inr j =>
      let km := finProdFinEquiv.symm j
      finProdFinEquiv (km.1.succ, km.2)
  invFun i :=
    let km := finProdFinEquiv.symm i
    Fin.cases (Sum.inl km.2) (fun k' ↦ Sum.inr (finProdFinEquiv (k', km.2))) km.1
  left_inv x := by
    rcases x with m | j
    · simp only [Equiv.symm_apply_apply, Fin.cases_zero]
    · simp only [Equiv.symm_apply_apply, Fin.cases_succ, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv i := by
    dsimp only
    have hi : finProdFinEquiv (finProdFinEquiv.symm i) = i := finProdFinEquiv.apply_symm_apply i
    generalize hkm : finProdFinEquiv.symm i = km at hi ⊢
    rcases km with ⟨k, m⟩
    cases k using Fin.cases with
    | zero => simpa only [Fin.cases_zero] using hi
    | succ k' => simpa only [Fin.cases_succ, Equiv.symm_apply_apply] using hi

private lemma shiftBlockEquiv_inl (q r : ℕ) (m : Fin r) :
    shiftBlockEquiv q r (Sum.inl m) = finProdFinEquiv ((0 : Fin (q + 1)), m) := rfl

private lemma shiftBlockEquiv_inr (q r : ℕ) (j : Fin (q * r)) :
    shiftBlockEquiv q r (Sum.inr j) =
      finProdFinEquiv ((finProdFinEquiv.symm j).1.succ, (finProdFinEquiv.symm j).2) := rfl

private lemma det_blockTriMat (q r : ℕ) (E H : Matrix (Fin r) (Fin r) ℝ) :
    (blockTriMat q r E H).det = E.det ^ q := by
  induction q with
  | zero =>
    rw [pow_zero]
    have hemp : IsEmpty (Fin (0 * r)) := by rw [Nat.zero_mul]; infer_instance
    exact Matrix.det_isEmpty (n := Fin (0 * r))
  | succ q ih =>
    let eAll : Fin r ⊕ Fin (q * r) ≃ Fin ((q + 1) * r) := shiftBlockEquiv q r
    let B : Matrix (Fin r) (Fin (q * r)) ℝ :=
      Matrix.of fun m j ↦ H m (finProdFinEquiv.symm j).2
    have hreindex : (blockTriMat (q + 1) r E H).reindex eAll.symm eAll.symm =
        Matrix.fromBlocks E B 0 (blockTriMat q r E H) := by
      ext x y
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      dsimp only [eAll]
      rcases x with m | i <;> rcases y with n | j
      · simp only [shiftBlockEquiv_inl, blockTriMat, Matrix.of_apply, Equiv.symm_apply_apply,
          ↓reduceIte, Matrix.fromBlocks_apply₁₁]
      · simp only [shiftBlockEquiv_inl, shiftBlockEquiv_inr, blockTriMat, B, Matrix.of_apply,
          Equiv.symm_apply_apply, (Fin.succ_ne_zero _).symm, ↓reduceIte, Fin.succ_pos,
          Matrix.fromBlocks_apply₁₂]
      · have hnot_lt : ¬((finProdFinEquiv.symm i).1.succ < (0 : Fin (q + 1))) :=
          not_lt.mpr (Fin.zero_le _)
        simp only [shiftBlockEquiv_inr, shiftBlockEquiv_inl, blockTriMat, Matrix.of_apply,
          Equiv.symm_apply_apply, Fin.succ_ne_zero, ↓reduceIte, hnot_lt,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      · simp only [shiftBlockEquiv_inr, blockTriMat, Matrix.of_apply, Equiv.symm_apply_apply,
          Fin.succ_inj, Fin.succ_lt_succ_iff, Matrix.fromBlocks_apply₂₂]
    rw [← Matrix.det_reindex_self eAll.symm (blockTriMat (q + 1) r E H), hreindex,
      Matrix.det_fromBlocks_zero₂₁, ih, pow_succ']

/-- Exact determinant formula for the global operational matrix of integration:
`det(opIntMatrix q r) = det(blockE q r)^q`. -/
theorem det_opIntMatrix {q r : ℕ} (_hq : 0 < q) (_hr : 0 < r) :
    (opIntMatrix q r).det = ((blockE q r).det) ^ q :=
  det_blockTriMat q r (blockE q r) (blockH q r)

/-- Strict positivity of `det(opIntMatrix q r)` for all `0 < q` and `0 < r`. -/
theorem det_opIntMatrix_pos {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    0 < (opIntMatrix q r).det := by
  rw [det_opIntMatrix hq hr]
  exact pow_pos (det_blockE_pos hq hr) q

/-- Nonsingularity of `opIntMatrix q r` for all `0 < q` and `0 < r`. -/
theorem isUnit_opIntMatrix {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    IsUnit (opIntMatrix q r) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (det_opIntMatrix_pos hq hr).ne'

/-- Nonsingularity of `(opIntMatrix q r)ᵀ` for all `0 < q` and `0 < r`. -/
theorem isUnit_opIntMatrix_transpose {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    IsUnit (opIntMatrix q r)ᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact isUnit_iff_ne_zero.mpr (det_opIntMatrix_pos hq hr).ne'

/-- Global order-`(q, r)` hybrid operational matrix of differentiation `J = (Pᵀ)⁻¹`. -/
@[expose] def opDiffMatrix (q r : ℕ) : Matrix (Fin (q * r)) (Fin (q * r)) ℝ :=
  ((opIntMatrix q r)ᵀ)⁻¹

/-- Definitional unfolding of `PaperLib.HybridLegendre.opDiffMatrix`. -/
theorem opDiffMatrix_def (q r : ℕ) : opDiffMatrix q r = ((opIntMatrix q r)ᵀ)⁻¹ := rfl

/-- Left-inverse identity `opDiffMatrix q r * (opIntMatrix q r)ᵀ = 1` for `0 < q`, `0 < r`. -/
theorem opDiffMatrix_mul_transpose {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    opDiffMatrix q r * (opIntMatrix q r)ᵀ = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_opIntMatrix_transpose hq hr))

/-- Right-inverse identity `(opIntMatrix q r)ᵀ * opDiffMatrix q r = 1` for `0 < q`, `0 < r`. -/
theorem transpose_mul_opDiffMatrix {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    (opIntMatrix q r)ᵀ * opDiffMatrix q r = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_opIntMatrix_transpose hq hr))

end OperationalDifferentiation

-- ## Inductive operational derivative formula and polynomial exactness

section OperationalDerivativePolynomial

/-- Inductive operational derivative coefficient sequence `Y^{(n)}`:
`Y^{(0)} = Y` and `Y^{(n+1)} = J *ᵥ (Y^{(n)} - Y0 n)`. -/
@[expose] def opDerivVec (q r : ℕ) (Y : Fin (q * r) → ℝ) (Y0 : ℕ → Fin (q * r) → ℝ) :
    ℕ → Fin (q * r) → ℝ
  | 0 => Y
  | n + 1 => opDiffMatrix q r *ᵥ (opDerivVec q r Y Y0 n - Y0 n)

/-- Base case `opDerivVec q r Y Y0 0 = Y`. -/
@[simp]
theorem opDerivVec_zero (q r : ℕ) (Y : Fin (q * r) → ℝ) (Y0 : ℕ → Fin (q * r) → ℝ) :
    opDerivVec q r Y Y0 0 = Y := rfl

/-- Step recurrence
`opDerivVec q r Y Y0 (n + 1) = opDiffMatrix q r *ᵥ (opDerivVec q r Y Y0 n - Y0 n)`. -/
@[simp]
theorem opDerivVec_succ (q r : ℕ) (Y : Fin (q * r) → ℝ) (Y0 : ℕ → Fin (q * r) → ℝ) (n : ℕ) :
    opDerivVec q r Y Y0 (n + 1) = opDiffMatrix q r *ᵥ (opDerivVec q r Y Y0 n - Y0 n) := rfl

/-- Closed-form expansion of `opDerivVec q r Y Y0 n` for `1 ≤ n`:
`Y^{(n)} = J^n *ᵥ Y - ∑ k ∈ Icc 1 n, J^k *ᵥ Y0 (n - k)`. -/
theorem opDerivVec_eq_sum (q r : ℕ) (Y : Fin (q * r) → ℝ) (Y0 : ℕ → Fin (q * r) → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    opDerivVec q r Y Y0 n =
      (opDiffMatrix q r ^ n) *ᵥ Y -
        ∑ k ∈ Finset.Icc 1 n, (opDiffMatrix q r ^ k) *ᵥ Y0 (n - k) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [opDerivVec_succ, opDerivVec_zero, Matrix.mulVec_sub]
  | succ n hn ih =>
    rw [opDerivVec_succ, ih, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      ← pow_succ', Matrix.mulVec_sum]
    have hshift : ∑ k ∈ Finset.Icc 1 n, opDiffMatrix q r *ᵥ ((opDiffMatrix q r ^ k) *ᵥ Y0 (n - k)) =
        ∑ k ∈ Finset.Icc 2 (n + 1), (opDiffMatrix q r ^ k) *ᵥ Y0 (n + 1 - k) := by
      have himg : Finset.Icc 2 (n + 1) = (Finset.Icc 1 n).image (· + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_image]; constructor
        · rintro ⟨h1, h2⟩; exact ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; omega
      rw [himg, Finset.sum_image (fun a _ b _ h ↦ Nat.add_right_cancel h)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_mulVec, ← pow_succ', Nat.add_sub_add_right]
    have hsplit : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_mem : (1 : ℕ) ∉ Finset.Icc 2 (n + 1) := by simp
    rw [hshift, hsplit, Finset.sum_insert hnot_mem, pow_one, Nat.add_sub_cancel]
    abel

/-- Initial-condition vector `Y^{(j)}_0` encoding `(d^j p / dt^j)(0)` in the constant (`m = 0`)
Legendre mode of every block. -/
@[expose] def polyInitVec (q r : ℕ) (p : ℝ[X]) (j : ℕ) : Fin (q * r) → ℝ :=
  fun i ↦ if (finProdFinEquiv.symm i).2.1 = 0 then (Polynomial.derivative^[j] p).eval 0 else 0

/-- Definitional unfolding of `PaperLib.HybridLegendre.polyInitVec`. -/
theorem polyInitVec_def (q r : ℕ) (p : ℝ[X]) (j : ℕ) :
    polyInitVec q r p j =
      fun i ↦
        if (finProdFinEquiv.symm i).2.1 = 0 then (Polynomial.derivative^[j] p).eval 0 else 0 :=
  rfl

/-- Coordinate evaluation formula for `PaperLib.HybridLegendre.polyInitVec`. -/
@[grind =]
theorem polyInitVec_apply (q r : ℕ) (p : ℝ[X]) (j : ℕ) (i : Fin (q * r)) :
    polyInitVec q r p j i =
      if (finProdFinEquiv.symm i).2.1 = 0 then (Polynomial.derivative^[j] p).eval 0 else 0 := rfl

private lemma polyInitVec_eq_hybridCoeffVec_const {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (p : ℝ[X]) (j : ℕ) :
    polyInitVec q r p j =
      hybridCoeffVec q r (fun _ ↦ (Polynomial.derivative^[j] p).eval 0) := by
  refine eq_hybridCoeffVec_of_eqOn hq fun t ht ↦ ?_
  rw [dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hsum : ∑ k : Fin q, ∑ m : Fin r,
      polyInitVec q r p j (finProdFinEquiv (k, m)) *
        hybridVec q r t (finProdFinEquiv (k, m)) =
      ∑ k : Fin q, (Polynomial.derivative^[j] p).eval 0 * blockPulse q k t := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single ⟨0, hr⟩]
    · simp [polyInitVec_apply, hybridVec_finProdFinEquiv, hybridFun_apply]
    · intro m _ hm
      have hm0 : m.1 ≠ 0 := fun h ↦ hm (Fin.ext h)
      simp [polyInitVec_apply, hm0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum, ← Finset.mul_sum, sum_blockPulse_eq_one hq ht, mul_one]

private lemma degree_iterate_derivative_le (p : ℝ[X]) (n : ℕ) :
    (Polynomial.derivative^[n] p).degree ≤ p.degree := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases h0 : Polynomial.derivative^[n] p = 0
    · simp [h0]
    · exact (Polynomial.degree_derivative_lt h0).le.trans ih

private lemma degree_derivative_lt_pred {r : ℕ} (hr : 0 < r) {g : ℝ[X]}
    (hg : g.degree < (r : WithBot ℕ)) :
    (Polynomial.derivative g).degree < ((r - 1 : ℕ) : WithBot ℕ) := by
  by_cases hg0 : g = 0
  · subst hg0; simp
  · have hnat : g.natDegree < r := (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr hg
    rcases eq_or_ne g.natDegree 0 with hd0 | hd0
    · rw [Polynomial.derivative_of_natDegree_zero hd0]; simp
    · have hnat' : (Polynomial.derivative g).natDegree < r - 1 := by
        have hlt := Polynomial.natDegree_derivative_lt hd0
        omega
      exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hnat')

private lemma intervalIntegrable_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume 0 1 := by
  have heq : (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i := by ext t; simp
  rw [heq]
  exact IntervalIntegrable.sum s hf

private lemma hybridCoeffVec_sub_polyInitVec_eq {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (g : ℝ[X]) (hg : g.degree < (r : WithBot ℕ)) :
    hybridCoeffVec q r (fun t ↦ g.eval t) - polyInitVec q r g 0 =
      (opIntMatrix q r)ᵀ *ᵥ hybridCoeffVec q r (fun t ↦ (Polynomial.derivative g).eval t) := by
  have hinit : polyInitVec q r g 0 = hybridCoeffVec q r (fun _ ↦ g.eval 0) :=
    polyInitVec_eq_hybridCoeffVec_const hq hr g 0
  rw [hinit]
  have hsub_eq : hybridCoeffVec q r (fun t ↦ g.eval t) - hybridCoeffVec q r (fun _ ↦ g.eval 0) =
      hybridCoeffVec q r (fun t ↦ g.eval t - g.eval 0) := by
    ext j
    obtain ⟨⟨k, m⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [Pi.sub_apply, hybridCoeffVec_finProdFinEquiv, hybridCoeff_def]
    have hrew : (fun t ↦ (g.eval t - g.eval 0) * hybridFun q k m t) =
        fun t ↦ g.eval t * hybridFun q k m t - g.eval 0 * hybridFun q k m t := by ext t; ring
    have hbd : ∀ t, ‖hybridFun q k m t‖ ≤ 1 := fun t ↦ by
      simpa only [Real.norm_eq_abs] using abs_hybridFun_le_one q k m t
    have hmeas : AEStronglyMeasurable (hybridFun q k m) (volume.restrict (Set.Ioo 0 1)) :=
      (measurable_hybridFun q k m).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Set.Ioo_subset_Ico_self le_rfl)
    have hint1 : IntervalIntegrable (fun t ↦ g.eval t * hybridFun q k m t) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      have hg_int : Integrable (fun t ↦ g.eval t) (volume.restrict (Set.Ioo 0 1)) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
          ((Polynomial.differentiable g).continuous.intervalIntegrable 0 1)
      exact (hg_int.bdd_mul hmeas (Filter.Eventually.of_forall hbd)).congr
        (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hint2 : IntervalIntegrable (fun t ↦ g.eval 0 * hybridFun q k m t) volume 0 1 :=
      (intervalIntegrable_hybridFun q k m 0 1).const_mul _
    rw [hrew, intervalIntegral.integral_sub hint1 hint2]
    ring
  rw [hsub_eq]
  refine (eq_hybridCoeffVec_of_eqOn hq fun t ht ↦ ?_).symm
  have hftc : g.eval t - g.eval 0 = ∫ s in (0 : ℝ)..t, (Polynomial.derivative g).eval s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
      (fun s _ ↦ g.hasDerivAt s)
      ((Polynomial.differentiable (Polynomial.derivative g)).continuous.intervalIntegrable
        0 t)).symm
  have hdot : dotProduct
      ((opIntMatrix q r)ᵀ *ᵥ hybridCoeffVec q r (fun s ↦ (Polynomial.derivative g).eval s))
      (hybridVec q r t) =
      ∑ l : Fin q, ∑ n : Fin r,
        hybridCoeff q (fun s ↦ (Polynomial.derivative g).eval s) l n *
          (opIntMatrix q r *ᵥ hybridVec q r t) (finProdFinEquiv (l, n)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hybridCoeffVec_finProdFinEquiv]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hftc, hdot]
  have hdeg' : (Polynomial.derivative g).degree < ((r - 1 : ℕ) : WithBot ℕ) :=
    degree_derivative_lt_pred hr hg
  rcases eq_or_ne r 1 with rfl | hr1
  · have hderiv0 : Polynomial.derivative g = 0 := by
      by_contra hne
      exact not_lt_of_ge (Polynomial.zero_le_degree_iff.mpr hne) hdeg'
    simp [hderiv0, hybridCoeff_def]
  · have hproj_eq : ∫ s in (0 : ℝ)..t, (Polynomial.derivative g).eval s =
        ∫ s in (0 : ℝ)..t,
          hybridProj q (r - 1) (fun u ↦ (Polynomial.derivative g).eval u) s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hs
      exact (hybridProj_eval_eq_of_degree_lt hq (Polynomial.derivative g) hdeg'
        ⟨hs.1, hs.2.trans_lt ht.2⟩).symm
    rw [hproj_eq]
    have hsum_fn : (fun s ↦ hybridProj q (r - 1) (fun u ↦ (Polynomial.derivative g).eval u) s) =
        fun s ↦ ∑ l : Fin q, ∑ n : Fin (r - 1),
          hybridCoeff q (fun u ↦ (Polynomial.derivative g).eval u) l n * hybridFun q l n s := by
      ext s; exact hybridProj_eq_sum q (r - 1) _ s
    rw [hsum_fn, intervalIntegral.integral_finsetSum]
    · have hinner_sum : ∀ l : Fin q, ∫ s in (0 : ℝ)..t,
          ∑ n : Fin (r - 1),
            hybridCoeff q (fun u ↦ (Polynomial.derivative g).eval u) l n * hybridFun q l n s =
          ∑ n : Fin (r - 1),
            hybridCoeff q (fun u ↦ (Polynomial.derivative g).eval u) l n *
              ∫ s in (0 : ℝ)..t, hybridFun q l n s := by
        intro l
        rw [intervalIntegral.integral_finsetSum fun (n : Fin (r - 1)) _ ↦
          (intervalIntegrable_hybridFun q l (n : ℕ) 0 t).const_mul _]
        exact Finset.sum_congr rfl fun (n : Fin (r - 1)) _ ↦
          intervalIntegral.integral_const_mul _ _
      simp_rw [hinner_sum]
      have htop_zero : ∀ l : Fin q,
          hybridCoeff q (fun s ↦ (Polynomial.derivative g).eval s) l (r - 1) = 0 := by
        intro l
        rw [hybridCoeff_def]
        have hcongr0 : ∫ s in (0 : ℝ)..1,
              (Polynomial.derivative g).eval s * hybridFun q l (r - 1) s =
            ∫ s in (0 : ℝ)..1,
              hybridProj q (r - 1) (fun u ↦ (Polynomial.derivative g).eval u) s *
                hybridFun q l (r - 1) s := by
          rw [intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_of_le zero_le_one,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
            ← integral_Ico_eq_integral_Ioo, ← integral_Ico_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ico fun s hs ↦ ?_
          rw [hybridProj_eval_eq_of_degree_lt hq (Polynomial.derivative g) hdeg' hs]
        rw [hcongr0]
        have hprod_fn : (fun s ↦
              hybridProj q (r - 1) (fun u ↦ (Polynomial.derivative g).eval u) s *
                hybridFun q l (r - 1) s) =
            fun s ↦ ∑ l' : Fin q, ∑ n' : Fin (r - 1),
              hybridCoeff q (fun u ↦ (Polynomial.derivative g).eval u) l' n' *
                (hybridFun q l' n' s * hybridFun q l (r - 1) s) := by
          ext s; rw [hybridProj_eq_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l' _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n' _ ↦ by ring
        have hint_prod : ∀ l' : Fin q, ∀ n' : Fin (r - 1),
            IntervalIntegrable (fun s ↦
              hybridCoeff q (fun u ↦ (Polynomial.derivative g).eval u) l' n' *
                (hybridFun q l' n' s * hybridFun q l (r - 1) s)) volume 0 1 := by
          intro l' n'
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
          exact (((memLp_hybridFun q l' n').integrable_mul
            (memLp_hybridFun q l (r - 1))).mono_measure
              (Measure.restrict_mono Set.Ioo_subset_Ico_self le_rfl)).const_mul _
        rw [hprod_fn, intervalIntegral.integral_finsetSum fun l' _ ↦
          intervalIntegrable_finset_sum_fun Finset.univ fun n' _ ↦ hint_prod l' n']
        have hzero_sum : ∑ l' : Fin q, ∫ s in (0 : ℝ)..1,
            ∑ n' : Fin (r - 1),
              hybridCoeff q (fun u ↦ (Polynomial.derivative g).eval u) l' n' *
                (hybridFun q l' n' s * hybridFun q l (r - 1) s) = 0 := by
          refine Finset.sum_eq_zero fun l' _ ↦ ?_
          rw [intervalIntegral.integral_finsetSum fun n' _ ↦ hint_prod l' n']
          refine Finset.sum_eq_zero fun n' _ ↦ ?_
          rw [intervalIntegral.integral_const_mul,
            integral_hybridFun_mul_hybridFun l'.isLt l.isLt n'.1 (r - 1),
            ite_eq_right (by intro h; have := h.2; omega), mul_zero]
        rw [hzero_sum, mul_zero]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hsplit_r : ∑ n : Fin r,
            hybridCoeff q (fun s ↦ (Polynomial.derivative g).eval s) l n *
              (opIntMatrix q r *ᵥ hybridVec q r t) (finProdFinEquiv (l, n)) =
          (∑ n : Fin (r - 1),
            hybridCoeff q (fun s ↦ (Polynomial.derivative g).eval s) l n.1 *
              (opIntMatrix q r *ᵥ hybridVec q r t)
                (finProdFinEquiv (l, ⟨n.1, Nat.lt_trans n.isLt (Nat.sub_lt hr Nat.one_pos)⟩))) +
          hybridCoeff q (fun s ↦ (Polynomial.derivative g).eval s) l (r - 1) *
            (opIntMatrix q r *ᵥ hybridVec q r t)
              (finProdFinEquiv (l, ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
        subst hd
        rw [Fin.sum_univ_castSucc]
        rfl
      rw [hsplit_r, htop_zero l, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      let n' : Fin r := ⟨n.1, Nat.lt_trans n.isLt (Nat.sub_lt hr Nat.one_pos)⟩
      have hn'_lt : n'.1 + 1 < r := by simp [n']; omega
      rw [integral_hybridFun_eq_opIntMatrix_of_lt hq l n' hn'_lt ht]
    · intro l _
      have heq_fn : (fun s ↦ ∑ n : Fin (r - 1),
            hybridCoeff q (fun u ↦ (Polynomial.derivative g).eval u) l n * hybridFun q l n s) =
          ∑ n : Fin (r - 1), fun s ↦
            hybridCoeff q (fun u ↦ (Polynomial.derivative g).eval u) l n * hybridFun q l n s := by
        ext s; simp
      rw [heq_fn]
      exact IntervalIntegrable.sum Finset.univ fun (n : Fin (r - 1)) _ ↦
        (intervalIntegrable_hybridFun q l (n : ℕ) 0 t).const_mul _

/-- **Exact operational derivative identity for polynomials of degree `< r`**:
for all `0 < q`, `0 < r`, every polynomial `p : ℝ[X]` of degree `< r`, and every `n : ℕ`,
`opDerivVec q r (hybridCoeffVec q r (fun t ↦ p.eval t)) (polyInitVec q r p) n` equals
`hybridCoeffVec q r (fun t ↦ (Polynomial.derivative^[n] p).eval t)`. -/
theorem opDerivVec_eq_hybridCoeffVec_of_degree_lt {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (p : ℝ[X]) (hp : p.degree < (r : WithBot ℕ)) (n : ℕ) :
    opDerivVec q r (hybridCoeffVec q r (fun t ↦ p.eval t)) (polyInitVec q r p) n =
      hybridCoeffVec q r (fun t ↦ (Polynomial.derivative^[n] p).eval t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [opDerivVec_succ, ih]
    have hdeg_n : (Polynomial.derivative^[n] p).degree < (r : WithBot ℕ) :=
      (degree_iterate_derivative_le p n).trans_lt hp
    have hinit_n : polyInitVec q r p n = polyInitVec q r (Polynomial.derivative^[n] p) 0 := by
      ext i; simp [polyInitVec_apply]
    rw [hinit_n, hybridCoeffVec_sub_polyInitVec_eq hq hr (Polynomial.derivative^[n] p) hdeg_n,
      Matrix.mulVec_mulVec, opDiffMatrix_mul_transpose hq hr, Matrix.one_mulVec,
      Function.iterate_succ_apply']

-- ## Non-vacuity and sharpness witnesses

-- Non-vacuity witness at `q = 2, r = 2, p = X, n = 1`: operational differentiation recovers the
-- exact hybrid Fourier coefficients of `p'(t) = 1`.
example :
    opDerivVec 2 2
      (hybridCoeffVec 2 2 (fun t ↦ (Polynomial.X : ℝ[X]).eval t))
      (polyInitVec 2 2 (Polynomial.X : ℝ[X])) 1 =
    hybridCoeffVec 2 2 (fun _ ↦ (1 : ℝ)) := by
  have hp : (Polynomial.X : ℝ[X]).degree < ((2 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_X]; exact_mod_cast (by omega : 1 < 2)
  simpa using opDerivVec_eq_hybridCoeffVec_of_degree_lt
    (by decide : 0 < 2) (by decide : 0 < 2) (Polynomial.X : ℝ[X]) hp 1

/-- Sharpness witness at `q = 1, r = 1, p = X^2, n = 1`: when `deg p = 2 ≥ r = 1`, the first
operational derivative vector yields `2/3 ≠ 1`, so `deg p < r` is sharp. -/
theorem opDerivVec_one_one_X_sq_ne :
    opDerivVec 1 1
      (hybridCoeffVec 1 1 (fun t ↦ ((Polynomial.X : ℝ[X]) ^ 2).eval t))
      (polyInitVec 1 1 ((Polynomial.X : ℝ[X]) ^ 2)) 1 ≠
    hybridCoeffVec 1 1 (fun t ↦ 2 * t) := by
  intro heq
  have h0 := congrFun heq 0
  have hP : opIntMatrix 1 1 = Matrix.of (fun _ _ ↦ (1 / 2 : ℝ)) := by
    ext i j
    fin_cases i; fin_cases j
    simp [opIntMatrix_apply, blockE_apply]
  have hPt : (opIntMatrix 1 1)ᵀ = Matrix.of (fun _ _ ↦ (1 / 2 : ℝ)) := by
    rw [hP]; ext i j; fin_cases i; fin_cases j; simp
  have hJ : opDiffMatrix 1 1 = Matrix.of (fun _ _ ↦ (2 : ℝ)) := by
    rw [opDiffMatrix_def, hPt, Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one]
    ext i j; fin_cases i; fin_cases j; simp
  have hc_lhs : hybridCoeff 1 (fun t : ℝ ↦ t ^ 2) 0 0 = 1 / 3 := by
    rw [hybridCoeff_def, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← integral_Ico_eq_integral_Ioo]
    have hcongr : ∫ t in Set.Ico (0 : ℝ) 1, t ^ 2 * hybridFun 1 0 0 t =
        ∫ t in Set.Ico (0 : ℝ) 1, t ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
      rw [hybridFun_apply, blockPulse_eq_indicator Nat.one_pos]
      have hsub : subinterval 1 0 = Set.Ico (0 : ℝ) 1 := by simp [subinterval_def]
      rw [hsub, Set.indicator_of_mem ht]
      simp [Polynomial.legendre_zero]
    rw [hcongr, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp only [Nat.cast_one, Nat.cast_zero, mul_zero, zero_add, one_mul, integral_pow,
      Nat.reduceAdd, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, one_pow]
    norm_num
  have hc_rhs : hybridCoeff 1 (fun t : ℝ ↦ 2 * t) 0 0 = 1 := by
    rw [hybridCoeff_def, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← integral_Ico_eq_integral_Ioo]
    have hcongr : ∫ t in Set.Ico (0 : ℝ) 1, (2 * t) * hybridFun 1 0 0 t =
        ∫ t in Set.Ico (0 : ℝ) 1, 2 * t := by
      refine setIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
      rw [hybridFun_apply, blockPulse_eq_indicator Nat.one_pos]
      have hsub : subinterval 1 0 = Set.Ico (0 : ℝ) 1 := by simp [subinterval_def]
      rw [hsub, Set.indicator_of_mem ht]
      simp [Polynomial.legendre_zero]
    rw [hcongr, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hidx0 : (0 : Fin (1 * 1)) = finProdFinEquiv (0, 0) := rfl
  have hlhs_val :
      opDerivVec 1 1
        (hybridCoeffVec 1 1 (fun t ↦ ((Polynomial.X : ℝ[X]) ^ 2).eval t))
        (polyInitVec 1 1 ((Polynomial.X : ℝ[X]) ^ 2)) 1 0 = 2 / 3 := by
    rw [opDerivVec_succ, opDerivVec_zero, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (0 : Fin (1 * 1))
      (fun j _ hj ↦ absurd (Fin.ext (by omega : j.1 = (0 : Fin (1 * 1)).1)) hj)
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
    rw [hJ, Pi.sub_apply, hidx0, hybridCoeffVec_finProdFinEquiv]
    simp only [Fin.val_zero, polyInitVec_apply, Equiv.symm_apply_apply, ↓reduceIte,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [hc_lhs]
    norm_num
  have hrhs_val : hybridCoeffVec 1 1 (fun t ↦ 2 * t) 0 = 1 := by
    rw [hidx0, hybridCoeffVec_finProdFinEquiv]
    simp only [Fin.val_zero, hc_rhs]
  rw [hlhs_val, hrhs_val] at h0
  norm_num at h0

end OperationalDerivativePolynomial

end PaperLib.HybridLegendre
