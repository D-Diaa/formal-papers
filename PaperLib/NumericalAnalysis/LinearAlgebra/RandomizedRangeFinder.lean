module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianHutchinson
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import PaperLib.Probability.RandomMatrix.WishartInverseTrace
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.InverseGamma.Basic
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Gaussian Randomized Range Finder Frobenius and Weighted Inverse-Wishart Tail Bounds

Universal non-asymptotic Frobenius approximation error bounds for the Halko–Martinsson–Tropp
Gaussian randomized range finder (`(A * Ω).complRangeProjector * A` for
`Ω ~ stdGaussianMatrix n (k + p)`), weighted inverse-Wishart trace tail bounds, and positive
semidefinite trace-rate concentration:

1. **Weighted inverse-Wishart trace tail**: for any positive-definite weight matrix
   `M : Matrix (Fin k) (Fin k) ℝ`, `1 ≤ k`, `4 ≤ p`, and `1 ≤ t`, orthogonal diagonalization of
   `M⁻¹`, invariance of `stdGaussianMatrix k (k + p)`, and convex `(p / 2)`-th moment bounds yield
   a Borel measurable good event with complement probability at most `t ^ (-p)`.
2. **Gaussian randomized range finder Frobenius tails**: full real SVD reduction, orthogonal
   invariance of `stdGaussianMatrix`, block complementary projector Loewner bounds, and a
   Weierstrass product MGF bound for Gaussian quadratic forms establish the universal
   `t ^ (-p) + exp (-s ^ 2)` Frobenius tail bounds for `1 ≤ k`, `4 ≤ p`, `1 ≤ t`, and `1 ≤ s`,
   with no upper bound on `k + p` relative to `n`.
3. **Positive semidefinite trace-rate specialization**: for real positive semidefinite `A`, the
   singular values sum to `A.trace`, `‖A - A.truncatedSVD k‖_F ^ 2 ≤ A.trace ^ 2 / k`, and the
   sub-gamma Kronecker quadratic-form bound gives `‖(A * Ω).complRangeProjector * A‖_F ≤
   11 * A.trace / √k` with probability at least `1 - δ / 2` whenever `k ≥ log(4 / δ)` and
   `p ≥ max k 4`.

## Main declarations

- `Matrix.measureReal_weighted_wishart_trace_inv_gt_le`.
- `Matrix.measureReal_frobenius_complRangeProjector_mul_gt_le_hmt`,
  `Matrix.measureReal_frobenius_complRangeProjector_mul_gt_le_hmt_exp`,
  `Matrix.measureReal_frobenius_complRangeProjector_mul_gt_le_hmt_linear`.
- `Matrix.PosSemidef.sum_singularValues_eq_trace`,
  `Matrix.PosSemidef.frobenius_norm_sub_truncatedSVD_sq_le_trace_sq_div`,
  `Matrix.PosSemidef.measureReal_frobenius_complRangeProjector_mul_gt_le_trace_div_sqrt`,
  `Matrix.PosSemidef.measureReal_frobenius_complRangeProjector_mul_le_ge_trace_div_sqrt`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Kronecker Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Matrix

/-! ### 1. Weighted Inverse-Wishart Trace Tail Bound -/

section WeightedWishartTail

private abbrev SymMat (k : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)

private lemma lintegral_diag_rpow_inverseWishartMeasure_le {k p : ℕ} (hp : 4 ≤ p) (i : Fin k) :
    ∫⁻ B : SymMat k,
        ENNReal.ofReal (((B : Matrix (Fin k) (Fin k) ℝ) i i) ^ ((p : ℝ) / 2))
        ∂inverseWishartMeasure ((k : ℝ) + p) 1 ≤
      ENNReal.ofReal ((3 / ((p : ℝ) + 1)) ^ ((p : ℝ) / 2)) := by
  have hpR : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal (x ^ ((p : ℝ) / 2)) :=
    (measurable_id.pow_const _).ennreal_ofReal
  have hmap_k := map_coe_apply_inverseWishartMeasure_one
    (p := k) (n := (k : ℝ) + p) (by linarith) i
  rw [show ((k : ℝ) + p - k + 1) / 2 = ((p : ℝ) + 1) / 2 by ring] at hmap_k
  have hmap_1 := map_coe_apply_inverseWishartMeasure_one
    (p := 1) (n := (1 : ℝ) + p) (by norm_num; linarith) (0 : Fin 1)
  rw [show ((1 : ℝ) + p - (1 : ℕ) + 1) / 2 = ((p : ℝ) + 1) / 2 by push_cast; ring] at hmap_1
  have hk_eq : ∫⁻ B : SymMat k,
        ENNReal.ofReal (((B : Matrix (Fin k) (Fin k) ℝ) i i) ^ ((p : ℝ) / 2))
        ∂inverseWishartMeasure ((k : ℝ) + p) 1 =
      ∫⁻ x : ℝ, ENNReal.ofReal (x ^ ((p : ℝ) / 2))
        ∂inverseGammaMeasure (((p : ℝ) + 1) / 2) (1 / 2) := by
    rw [← hmap_k, lintegral_map hm (selfAdjoint.measurable_coe_apply i i)]
  have h1_eq : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ ((p : ℝ) / 2))
        ∂inverseGammaMeasure (((p : ℝ) + 1) / 2) (1 / 2) =
      ∫⁻ W : SymMat 1,
        ENNReal.ofReal (((W : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.trace) ^ ((p : ℝ) / 2))
        ∂nonsingularWishartMeasure ((1 : ℝ) + p) 1 := by
    rw [← hmap_1, lintegral_map hm (selfAdjoint.measurable_coe_apply 0 0),
      inverseWishartMeasure_def, inv_one,
      lintegral_map ((selfAdjoint.measurable_coe_apply 0 0).pow_const _).ennreal_ofReal
        measurable_symmetricInv]
    refine lintegral_congr fun W ↦ ?_
    simp [coe_symmetricInv, Matrix.trace]
  rw [hk_eq, h1_eq]
  simpa only [Nat.cast_one, mul_one] using
    lintegral_trace_inv_rpow_nonsingularWishartMeasure_le (le_rfl : 1 ≤ 1) hp

private lemma lintegral_weighted_diag_rpow_nonsingularWishartMeasure_le {k p : ℕ}
    (hk : 1 ≤ k) (hp : 4 ≤ p) {d : Fin k → ℝ} (hd : ∀ i, 0 < d i) :
    ∫⁻ W : SymMat k,
        ENNReal.ofReal
          ((∑ i : Fin k, d i * ((W : Matrix (Fin k) (Fin k) ℝ)⁻¹ i i)) ^ ((p : ℝ) / 2))
        ∂nonsingularWishartMeasure ((k : ℝ) + p) 1 ≤
      ENNReal.ofReal ((3 * (∑ i : Fin k, d i) / ((p : ℝ) + 1)) ^ ((p : ℝ) / 2)) := by
  have hpR : (4 : ℝ) ≤ p := by exact_mod_cast hp
  set S : ℝ := ∑ i : Fin k, d i
  let i0 : Fin k := ⟨0, hk⟩
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (hd i0) (Finset.single_le_sum (fun i _ ↦ (hd i).le) (Finset.mem_univ i0))
  have hmeas_sum : Measurable fun B : SymMat k ↦
      ENNReal.ofReal
        ((∑ i : Fin k, d i * ((B : Matrix (Fin k) (Fin k) ℝ) i i)) ^ ((p : ℝ) / 2)) :=
    ((Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul (selfAdjoint.measurable_coe_apply i i)).pow_const _).ennreal_ofReal
  have hpush : ∫⁻ W : SymMat k,
        ENNReal.ofReal
          ((∑ i : Fin k, d i * ((W : Matrix (Fin k) (Fin k) ℝ)⁻¹ i i)) ^ ((p : ℝ) / 2))
        ∂nonsingularWishartMeasure ((k : ℝ) + p) 1 =
      ∫⁻ B : SymMat k,
        ENNReal.ofReal
          ((∑ i : Fin k, d i * ((B : Matrix (Fin k) (Fin k) ℝ) i i)) ^ ((p : ℝ) / 2))
        ∂inverseWishartMeasure ((k : ℝ) + p) 1 := by
    rw [inverseWishartMeasure_def, inv_one, lintegral_map hmeas_sum measurable_symmetricInv]
    exact lintegral_congr fun W ↦ by simp [coe_symmetricInv]
  rw [hpush]
  have hjensen : ∀ᵐ B : SymMat k ∂inverseWishartMeasure ((k : ℝ) + p) 1,
      ENNReal.ofReal
          ((∑ i : Fin k, d i * ((B : Matrix (Fin k) (Fin k) ℝ) i i)) ^ ((p : ℝ) / 2)) ≤
        ENNReal.ofReal (S ^ ((p : ℝ) / 2 - 1)) *
          ∑ i : Fin k, ENNReal.ofReal (d i) *
            ENNReal.ofReal (((B : Matrix (Fin k) (Fin k) ℝ) i i) ^ ((p : ℝ) / 2)) := by
    filter_upwards [ae_posDef_inverseWishartMeasure ((k : ℝ) + p)
      (1 : Matrix (Fin k) (Fin k) ℝ)] with B hB
    have hdiag : ∀ i : Fin k, 0 ≤ (B : Matrix (Fin k) (Fin k) ℝ) i i :=
      fun i ↦ hB.posSemidef.diag_nonneg
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ d i / S :=
      fun i _ ↦ div_nonneg (hd i).le hS_pos.le
    have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin k)), d i / S = 1 := by
      rw [← Finset.sum_div, div_self hS_pos.ne']
    have hJ := (convexOn_rpow (by linarith : (1 : ℝ) ≤ (p : ℝ) / 2)).map_sum_le
      (t := Finset.univ) (w := fun i : Fin k ↦ d i / S)
      (p := fun i : Fin k ↦ (B : Matrix (Fin k) (Fin k) ℝ) i i)
      hw_nn hw_sum fun i _ ↦ hdiag i
    simp only [smul_eq_mul] at hJ
    have hlhs_w : ∑ i : Fin k, d i / S * (B : Matrix (Fin k) (Fin k) ℝ) i i =
        S⁻¹ * ∑ i : Fin k, d i * (B : Matrix (Fin k) (Fin k) ℝ) i i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hrhs_w : ∑ i : Fin k, d i / S * ((B : Matrix (Fin k) (Fin k) ℝ) i i) ^ ((p : ℝ) / 2) =
        S⁻¹ * ∑ i : Fin k, d i * ((B : Matrix (Fin k) (Fin k) ℝ) i i) ^ ((p : ℝ) / 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlhs_w, hrhs_w] at hJ
    have hsum_nn : 0 ≤ ∑ i : Fin k, d i * (B : Matrix (Fin k) (Fin k) ℝ) i i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i).le (hdiag i)
    have hineq : (∑ i : Fin k, d i * (B : Matrix (Fin k) (Fin k) ℝ) i i) ^ ((p : ℝ) / 2) ≤
        S ^ ((p : ℝ) / 2 - 1) *
          ∑ i : Fin k, d i * ((B : Matrix (Fin k) (Fin k) ℝ) i i) ^ ((p : ℝ) / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hJ (Real.rpow_nonneg hS_pos.le ((p : ℝ) / 2))
      rw [Real.mul_rpow (inv_nonneg.mpr hS_pos.le) hsum_nn, ← mul_assoc,
        Real.inv_rpow hS_pos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hS_pos _).ne', one_mul,
        show S ^ ((p : ℝ) / 2) *
            (S⁻¹ * ∑ i : Fin k, d i * ((B : Matrix (Fin k) (Fin k) ℝ) i i) ^ ((p : ℝ) / 2)) =
          S ^ ((p : ℝ) / 2 - 1) *
            ∑ i : Fin k, d i * ((B : Matrix (Fin k) (Fin k) ℝ) i i) ^ ((p : ℝ) / 2) by
          rw [Real.rpow_sub hS_pos, Real.rpow_one]; ring] at hmul
      exact hmul
    refine (ENNReal.ofReal_le_ofReal hineq).trans_eq ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hS_pos.le _),
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        mul_nonneg (hd i).le (Real.rpow_nonneg (hdiag i) _)]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (hd i).le
  calc ∫⁻ B : SymMat k,
        ENNReal.ofReal
          ((∑ i : Fin k, d i * ((B : Matrix (Fin k) (Fin k) ℝ) i i)) ^ ((p : ℝ) / 2))
        ∂inverseWishartMeasure ((k : ℝ) + p) 1
      ≤ ∫⁻ B : SymMat k, ENNReal.ofReal (S ^ ((p : ℝ) / 2 - 1)) *
          ∑ i : Fin k, ENNReal.ofReal (d i) *
            ENNReal.ofReal (((B : Matrix (Fin k) (Fin k) ℝ) i i) ^ ((p : ℝ) / 2))
        ∂inverseWishartMeasure ((k : ℝ) + p) 1 := lintegral_mono_ae hjensen
    _ = ENNReal.ofReal (S ^ ((p : ℝ) / 2 - 1)) *
          ∑ i : Fin k, ENNReal.ofReal (d i) *
            ∫⁻ B : SymMat k,
              ENNReal.ofReal (((B : Matrix (Fin k) (Fin k) ℝ) i i) ^ ((p : ℝ) / 2))
              ∂inverseWishartMeasure ((k : ℝ) + p) 1 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum _ fun i _ ↦
            (((selfAdjoint.measurable_coe_apply i i).pow_const _).ennreal_ofReal).const_mul _]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (S ^ ((p : ℝ) / 2 - 1)) *
          ∑ i : Fin k, ENNReal.ofReal (d i) *
            ENNReal.ofReal ((3 / ((p : ℝ) + 1)) ^ ((p : ℝ) / 2)) := by
        gcongr with i
        exact lintegral_diag_rpow_inverseWishartMeasure_le hp i
    _ = ENNReal.ofReal ((3 * S / ((p : ℝ) + 1)) ^ ((p : ℝ) / 2)) := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hd i).le]
        change ENNReal.ofReal (S ^ ((p : ℝ) / 2 - 1)) *
            (ENNReal.ofReal S * ENNReal.ofReal ((3 / ((p : ℝ) + 1)) ^ ((p : ℝ) / 2))) = _
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hS_pos.le _),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.rpow_sub hS_pos, Real.rpow_one, div_mul_cancel₀ _ hS_pos.ne',
          ← Real.mul_rpow hS_pos.le (by positivity)]
        congr 1; ring

private lemma measureReal_weighted_diag_inv_gt_le {k p : ℕ} (hk : 1 ≤ k) (hp : 4 ≤ p)
    {d : Fin k → ℝ} (hd : ∀ i, 0 < d i) {t : ℝ} (ht : 1 ≤ t) :
    (stdGaussianMatrix k (k + p)).real
      {Z : Matrix (Fin k) (Fin (k + p)) ℝ |
        t * Real.sqrt (3 * (∑ i : Fin k, d i) / ((p : ℝ) + 1)) <
          Real.sqrt (∑ i : Fin k, d i * ((Z * Zᵀ)⁻¹ i i))} ≤
      t ^ (-(p : ℝ)) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  let i0 : Fin k := ⟨0, hk⟩
  have hS_pos : 0 < ∑ i : Fin k, d i :=
    lt_of_lt_of_le (hd i0) (Finset.single_le_sum (fun i _ ↦ (hd i).le) (Finset.mem_univ i0))
  set c : ℝ := 3 * (∑ i : Fin k, d i) / ((p : ℝ) + 1)
  have hc_pos : 0 < c := div_pos (mul_pos (by norm_num) hS_pos) (by positivity)
  set cF : ℝ := t * Real.sqrt c
  let μW := nonsingularWishartMeasure ((k : ℝ) + p) (1 : Matrix (Fin k) (Fin k) ℝ)
  have hmap := map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure (k := k) (n := k + p)
    (Nat.le_add_right k p)
  rw [show ((k + p : ℕ) : ℝ) = (k : ℝ) + p by push_cast; ring] at hmap
  have hm_dsum : Measurable (fun W : SymMat k ↦
      ∑ i : Fin k, d i * ((W : Matrix (Fin k) (Fin k) ℝ)⁻¹ i i)) := by
    have h1 : Measurable (fun B : SymMat k ↦
        ∑ i : Fin k, d i * ((B : Matrix (Fin k) (Fin k) ℝ) i i)) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (selfAdjoint.measurable_coe_apply i i)
    simpa [Function.comp_def, coe_symmetricInv] using h1.comp measurable_symmetricInv
  let S_W : Set (SymMat k) :=
    {W | cF < Real.sqrt (∑ i : Fin k, d i * ((W : Matrix (Fin k) (Fin k) ℝ)⁻¹ i i))}
  have hSW_meas : MeasurableSet S_W := measurableSet_lt measurable_const hm_dsum.sqrt
  have hpre_W : {Z : Matrix (Fin k) (Fin (k + p)) ℝ |
      cF < Real.sqrt (∑ i : Fin k, d i * ((Z * Zᵀ)⁻¹ i i))} = gramSym ⁻¹' S_W := by
    ext Z; simp [S_W, coe_gramSym]
  rw [hpre_W, Measure.real, ← Measure.map_apply (measurable_gramSym k (k + p)) hSW_meas, hmap]
  set f : SymMat k → ℝ≥0∞ := fun W ↦ ENNReal.ofReal
    ((∑ i : Fin k, d i * ((W : Matrix (Fin k) (Fin k) ℝ)⁻¹ i i)) ^ ((p : ℝ) / 2))
  have hf_meas : Measurable f := (hm_dsum.pow_const _).ennreal_ofReal
  set ε : ℝ≥0∞ := ENNReal.ofReal ((t ^ 2 * c) ^ ((p : ℝ) / 2))
  have hsub_markov : S_W ⊆ {W | ε ≤ f W} := by
    intro W (hW : cF < _)
    simp only [Set.mem_ofPred_eq, ε, f]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
    have hpos : 0 < ∑ i : Fin k, d i * ((W : Matrix (Fin k) (Fin k) ℝ)⁻¹ i i) := by
      by_contra hle; push Not at hle
      rw [Real.sqrt_eq_zero_of_nonpos hle] at hW
      linarith [mul_pos ht0 (Real.sqrt_pos.mpr hc_pos)]
    have hsq := mul_self_lt_mul_self (by positivity) hW
    rw [show cF * cF = t ^ 2 * c by
        dsimp [cF]; rw [show (t * Real.sqrt c) * (t * Real.sqrt c) =
          (t * t) * (Real.sqrt c * Real.sqrt c) by ring, Real.mul_self_sqrt hc_pos.le, sq],
      Real.mul_self_sqrt hpos.le] at hsq
    exact hsq.le
  have hbound : μW S_W ≤ ENNReal.ofReal (t ^ (-(p : ℝ))) := by
    calc μW S_W ≤ μW {W | ε ≤ f W} := measure_mono hsub_markov
      _ ≤ (∫⁻ W, f W ∂μW) / ε := meas_ge_le_lintegral_div hf_meas.aemeasurable
            (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (c ^ ((p : ℝ) / 2)) / ε :=
            ENNReal.div_le_div_right
              (lintegral_weighted_diag_rpow_nonsingularWishartMeasure_le hk hp hd) ε
      _ = ENNReal.ofReal (t ^ (-(p : ℝ))) := by
            rw [← ENNReal.ofReal_div_of_pos (by positivity : 0 < (t ^ 2 * c) ^ ((p : ℝ) / 2))]
            congr 1
            have ht2p : (t ^ 2) ^ ((p : ℝ) / 2) = t ^ (p : ℝ) := by
              rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]; congr 1; ring
            rw [Real.mul_rpow (sq_nonneg t) hc_pos.le, ht2p, mul_comm (t ^ (p : ℝ)),
              div_mul_eq_div_div, div_self (Real.rpow_pos_of_pos hc_pos _).ne',
              one_div, Real.rpow_neg ht0.le]
  exact ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
    ENNReal.ofReal_ne_top).mpr hbound).trans_eq (ENNReal.toReal_ofReal (Real.rpow_nonneg ht0.le _))

/-- **Weighted inverse-Wishart trace tail bound**: for any `1 ≤ k`, `4 ≤ p`, `1 ≤ t`, and
positive-definite matrix `M : Matrix (Fin k) (Fin k) ℝ`, the event where `Ω₁ * Ω₁ᵀ` is positive
definite and `√(M⁻¹ * (Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ t * √(3 * M⁻¹.trace / (p + 1))` is Borel measurable
and its complement has probability at most `t ^ (-p)` under `stdGaussianMatrix k (k + p)`. -/
theorem measureReal_weighted_wishart_trace_inv_gt_le {k p : ℕ} (hk : 1 ≤ k) (hp : 4 ≤ p)
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) {t : ℝ} (ht : 1 ≤ t) :
    MeasurableSet {Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ |
        (Ω₁ * Ω₁ᵀ).PosDef ∧
          Real.sqrt (M⁻¹ * (Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ t * Real.sqrt (3 * M⁻¹.trace / ((p : ℝ) + 1))} ∧
      (stdGaussianMatrix k (k + p)).real
        {Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ |
          (Ω₁ * Ω₁ᵀ).PosDef ∧
            Real.sqrt (M⁻¹ * (Ω₁ * Ω₁ᵀ)⁻¹).trace ≤
              t * Real.sqrt (3 * M⁻¹.trace / ((p : ℝ) + 1))}ᶜ ≤
        t ^ (-(p : ℝ)) := by
  set cF : ℝ := t * Real.sqrt (3 * M⁻¹.trace / ((p : ℝ) + 1))
  let E : Set (Matrix (Fin k) (Fin (k + p)) ℝ) :=
    {Ω₁ | (Ω₁ * Ω₁ᵀ).PosDef ∧ Real.sqrt (M⁻¹ * (Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ cF}
  have hms_wtr : Measurable (fun W : SymMat k ↦
      (M⁻¹ * (W : Matrix (Fin k) (Fin k) ℝ)⁻¹).trace) := by
    have hlin : Measurable (fun B : SymMat k ↦ (M⁻¹ * (B : Matrix (Fin k) (Fin k) ℝ)).trace) := by
      have heq : (fun B : SymMat k ↦ (M⁻¹ * (B : Matrix (Fin k) (Fin k) ℝ)).trace) =
          fun B : SymMat k ↦
            ∑ i : Fin k, ∑ j : Fin k, M⁻¹ i j * (B : Matrix (Fin k) (Fin k) ℝ) j i :=
        funext fun B ↦ by simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [heq]
      exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul (selfAdjoint.measurable_coe_apply j i)
    simpa [Function.comp_def, coe_symmetricInv] using hlin.comp measurable_symmetricInv
  have hE_meas : MeasurableSet E := by
    have hpre : E = gramSym ⁻¹' {W : SymMat k | (W : Matrix (Fin k) (Fin k) ℝ).PosDef ∧
        Real.sqrt (M⁻¹ * (W : Matrix (Fin k) (Fin k) ℝ)⁻¹).trace ≤ cF} := by
      ext Ω₁; simp [E, coe_gramSym]
    rw [hpre]
    exact ((isOpen_posDefMatrix k).measurableSet.inter
      (measurableSet_le hms_wtr.sqrt measurable_const)).preimage (measurable_gramSym k (k + p))
  refine ⟨hE_meas, ?_⟩
  have hMinv : M⁻¹.PosDef := hM.inv
  have hH : M⁻¹.IsHermitian := hMinv.isHermitian
  let U : Matrix (Fin k) (Fin k) ℝ := (hH.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  let d : Fin k → ℝ := hH.eigenvalues
  have hd_pos : ∀ i : Fin k, 0 < d i := hMinv.eigenvalues_pos
  have hd_sum : ∑ i : Fin k, d i = M⁻¹.trace := by
    simpa [d] using hH.trace_eq_sum_eigenvalues.symm
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : M⁻¹ = U * Matrix.diagonal d * Uᵀ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  let μ₁ := stdGaussianMatrix k (k + p)
  have hmp_U : MeasurePreserving (fun Z : Matrix (Fin k) (Fin (k + p)) ℝ ↦ U * Z) μ₁ μ₁ :=
    measurePreserving_mul_left_stdGaussianMatrix hUtU
  have hUZ_eq (Z : Matrix (Fin k) (Fin (k + p)) ℝ) (hZ : (Z * Zᵀ).PosDef) :
      ((U * Z) * (U * Z)ᵀ).PosDef ∧
        (M⁻¹ * ((U * Z) * (U * Z)ᵀ)⁻¹).trace = ∑ i : Fin k, d i * ((Z * Zᵀ)⁻¹ i i) := by
    have hgram : (U * Z) * (U * Z)ᵀ = U * (Z * Zᵀ) * Uᵀ := by
      rw [transpose_mul]; simp only [Matrix.mul_assoc]
    have hUt_inj : Function.Injective Uᵀ.mulVec := by
      intro x y hxy
      have := congrArg U.mulVec hxy
      simpa [mulVec_mulVec, hUUt] using this
    have hpd_UZ : ((U * Z) * (U * Z)ᵀ).PosDef := by
      rw [hgram]
      simpa [conjTranspose_eq_transpose_of_trivial] using hZ.conjTranspose_mul_mul_same hUt_inj
    have hZ_det : IsUnit (Z * Zᵀ).det := (isUnit_iff_isUnit_det _).mp hZ.isUnit
    have hinv_UZ : ((U * Z) * (U * Z)ᵀ)⁻¹ = U * (Z * Zᵀ)⁻¹ * Uᵀ := by
      rw [hgram]
      refine inv_eq_right_inv ?_
      calc (U * (Z * Zᵀ) * Uᵀ) * (U * (Z * Zᵀ)⁻¹ * Uᵀ)
          = U * (Z * Zᵀ) * (Uᵀ * U) * (Z * Zᵀ)⁻¹ * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * ((Z * Zᵀ) * (Z * Zᵀ)⁻¹) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [mul_nonsing_inv _ hZ_det, Matrix.mul_one, hUUt]
    refine ⟨hpd_UZ, ?_⟩
    rw [hinv_UZ, hspec]
    have hmid : Matrix.diagonal d * (Uᵀ * U) * (Z * Zᵀ)⁻¹ = Matrix.diagonal d * (Z * Zᵀ)⁻¹ := by
      rw [hUtU, Matrix.mul_one]
    calc (U * Matrix.diagonal d * Uᵀ * (U * (Z * Zᵀ)⁻¹ * Uᵀ)).trace
        = (U * (Matrix.diagonal d * (Uᵀ * U) * (Z * Zᵀ)⁻¹) * Uᵀ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (U * (Matrix.diagonal d * (Z * Zᵀ)⁻¹) * Uᵀ).trace := by rw [hmid]
      _ = ((Uᵀ * U) * (Matrix.diagonal d * (Z * Zᵀ)⁻¹)).trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      _ = (Matrix.diagonal d * (Z * Zᵀ)⁻¹).trace := by rw [hUtU, Matrix.one_mul]
      _ = ∑ i : Fin k, d i * ((Z * Zᵀ)⁻¹ i i) := by
          simp [Matrix.trace, Matrix.diagonal_mul]
  have hpre_sub : (fun Z : Matrix (Fin k) (Fin (k + p)) ℝ ↦ U * Z) ⁻¹' Eᶜ ⊆
      {Z | ¬ (Z * Zᵀ).PosDef} ∪ {Z | cF < Real.sqrt (∑ i : Fin k, d i * ((Z * Zᵀ)⁻¹ i i))} := by
    intro Z hZ
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, E] at hZ ⊢
    by_cases hpd : (Z * Zᵀ).PosDef
    · refine Or.inr (lt_of_not_ge fun hle ↦ hZ ?_)
      obtain ⟨hpd_UZ, htr_UZ⟩ := hUZ_eq Z hpd
      exact ⟨hpd_UZ, by rwa [htr_UZ]⟩
    · exact Or.inl hpd
  have hEc_map : μ₁.real Eᶜ = μ₁.real ((fun Z ↦ U * Z) ⁻¹' Eᶜ) := by
    conv_lhs => rw [Measure.real, ← hmp_U.map_eq, Measure.map_apply hmp_U.measurable hE_meas.compl]
    rfl
  have hnull_pd : μ₁.real {Z : Matrix (Fin k) (Fin (k + p)) ℝ | ¬ (Z * Zᵀ).PosDef} = 0 := by
    have h0 : μ₁ {Z | ¬ (Z * Zᵀ).PosDef} = 0 :=
      ae_iff.mp (ae_posDef_mul_transpose_stdGaussianMatrix (Nat.le_add_right k p))
    rw [Measure.real, h0, ENNReal.toReal_zero]
  have htail_W : μ₁.real {Z : Matrix (Fin k) (Fin (k + p)) ℝ |
      cF < Real.sqrt (∑ i : Fin k, d i * ((Z * Zᵀ)⁻¹ i i))} ≤ t ^ (-(p : ℝ)) := by
    simpa only [cF, hd_sum] using measureReal_weighted_diag_inv_gt_le hk hp hd_pos ht
  rw [hEc_map]
  calc μ₁.real ((fun Z ↦ U * Z) ⁻¹' Eᶜ)
      ≤ μ₁.real ({Z | ¬ (Z * Zᵀ).PosDef} ∪
          {Z | cF < Real.sqrt (∑ i : Fin k, d i * ((Z * Zᵀ)⁻¹ i i))}) :=
        measureReal_mono hpre_sub
    _ ≤ μ₁.real {Z | ¬ (Z * Zᵀ).PosDef} +
          μ₁.real {Z | cF < Real.sqrt (∑ i : Fin k, d i * ((Z * Zᵀ)⁻¹ i i))} :=
        measureReal_union_le _ _
    _ ≤ t ^ (-(p : ℝ)) := by rw [hnull_pd, zero_add]; exact htail_W

private lemma measureReal_wishart_trace_inv_gt_le {k p : ℕ} (hk : 1 ≤ k) (hp : 4 ≤ p)
    {t : ℝ} (ht : 1 ≤ t) :
    MeasurableSet {Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ |
        (Ω₁ * Ω₁ᵀ).PosDef ∧ √((Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ t * √(3 * (k : ℝ) / ((p : ℝ) + 1))} ∧
      (stdGaussianMatrix k (k + p)).real
        {Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ |
          (Ω₁ * Ω₁ᵀ).PosDef ∧ √((Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ t * √(3 * (k : ℝ) / ((p : ℝ) + 1))}ᶜ ≤
        t ^ (-(p : ℝ)) := by
  simpa [inv_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin] using
    measureReal_weighted_wishart_trace_inv_gt_le hk hp (M := (1 : Matrix (Fin k) (Fin k) ℝ))
      Matrix.PosDef.one ht

end WeightedWishartTail

/-! ### 2. Deterministic Range-Finder SVD Reduction -/

section HMTDeterministic

private lemma complRangeProjector_orthogonal_left_mul {m m' n : Type*} [Fintype m] [DecidableEq m]
    [Fintype m'] [DecidableEq m'] [Fintype n] {U : Matrix m m' ℝ}
    (hUtU : Uᵀ * U = 1) (hUU : U * Uᵀ = 1) (B : Matrix m' n ℝ) :
    (U * B).complRangeProjector = U * B.complRangeProjector * Uᵀ := by
  have hpinv : (U * B).pinv = B.pinv * Uᵀ := by
    refine IsMoorePenroseInverse.eq_pinv ?_ |>.symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc (U * B) * (B.pinv * Uᵀ) * (U * B)
          = U * (B * B.pinv) * (Uᵀ * U) * B := by simp only [Matrix.mul_assoc]
        _ = U * (B * B.pinv * B) := by rw [hUtU, Matrix.mul_one, Matrix.mul_assoc]
        _ = U * B := by rw [mul_pinv_mul_self]
    · calc (B.pinv * Uᵀ) * (U * B) * (B.pinv * Uᵀ)
          = B.pinv * (Uᵀ * U) * (B * B.pinv) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = (B.pinv * B * B.pinv) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = B.pinv * Uᵀ := by rw [pinv_mul_self_mul_pinv]
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
        transpose_mul, transpose_transpose]
      have hbp : (B * B.pinv)ᵀ = B * B.pinv := by
        simpa [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv B).eq
      calc Uᵀᵀ * B.pinvᵀ * (Bᵀ * Uᵀ) = U * (B.pinvᵀ * Bᵀ) * Uᵀ := by
            rw [transpose_transpose]; simp only [Matrix.mul_assoc]
        _ = U * (B * B.pinv)ᵀ * Uᵀ := by rw [transpose_mul]
        _ = U * (B * B.pinv) * Uᵀ := by rw [hbp]
        _ = (U * B) * (B.pinv * Uᵀ) := by simp only [Matrix.mul_assoc]
    · have hpb : B.pinv * Uᵀ * (U * B) = B.pinv * B := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUtU, Matrix.one_mul]
      rw [hpb]; exact (isHermitian_pinv_mul B).eq
  rw [complRangeProjector_eq_one_sub, complRangeProjector_eq_one_sub, rangeProjector_def,
    rangeProjector_def, hpinv, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU]
  simp only [Matrix.mul_assoc]

private lemma complRangeProjector_orthogonal_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {U : Matrix m m ℝ} (hU : U ∈ Matrix.orthogonalGroup m ℝ) (B : Matrix m n ℝ) :
    (U * B).complRangeProjector = U * B.complRangeProjector * Uᵀ :=
  complRangeProjector_orthogonal_left_mul
    ((Matrix.mem_orthogonalGroup_iff' m ℝ).mp hU)
    ((Matrix.mem_orthogonalGroup_iff m ℝ).mp hU) B

private lemma complRangeProjector_mul_sigma_eq_zero_of_tail_zero {m r k l : ℕ}
    (S_mat : Matrix (Fin m) (Fin (k + r)) ℝ)
    (hzero : ∀ (j : Fin m) (i : Fin (k + r)), k ≤ (i : ℕ) → S_mat j i = 0)
    {Ω₁ : Matrix (Fin k) (Fin l) ℝ} (hΩ₁ : (Ω₁ * Ω₁ᵀ).PosDef)
    (Ω₂ : Matrix (Fin r) (Fin l) ℝ) :
    let Ω' : Matrix (Fin (k + r)) (Fin l) ℝ :=
      (fromRows Ω₁ Ω₂).submatrix finSumFinEquiv.symm id
    (S_mat * Ω').complRangeProjector * S_mat = 0 := by
  intro Ω'
  let S₁ : Matrix (Fin m) (Fin k) ℝ := S_mat.submatrix id (Fin.castAdd r)
  have hprod : S_mat * Ω' = S₁ * Ω₁ := by
    ext j c
    simp only [Matrix.mul_apply, S₁, Ω', Matrix.submatrix_apply, id_eq]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    have hR : ∑ i : Fin r, S_mat j (finSumFinEquiv (Sum.inr i)) *
        fromRows Ω₁ Ω₂ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) c = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hzero j _ (by simp [finSumFinEquiv]), zero_mul]
    rw [hR, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Equiv.symm_apply_apply, fromRows_apply_inl]
    rfl
  have hinj : Function.Injective Ω₁.vecMul :=
    (TauCeti.Probability.pinv_eq_of_posDef_mul_transpose hΩ₁).1
  have hproj : (S_mat * Ω').complRangeProjector = S₁.complRangeProjector := by
    rw [hprod, complRangeProjector_eq_one_sub, complRangeProjector_eq_one_sub,
      rangeProjector_mul_eq_of_vecMul_injective S₁ hinj]
  rw [hproj]
  ext j i
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < k
  · have hcol : (S₁.complRangeProjector * S₁) j ⟨i, hi⟩ = 0 := by
      rw [complRangeProjector_mul_eq_zero, Matrix.zero_apply]
    calc ∑ a, S₁.complRangeProjector j a * S_mat a i
        = ∑ a, S₁.complRangeProjector j a * S₁ a ⟨i, hi⟩ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          congr 2
      _ = (S₁.complRangeProjector * S₁) j ⟨i, hi⟩ :=
        (Matrix.mul_apply (M := S₁.complRangeProjector) (N := S₁)).symm
      _ = 0 := hcol
  · refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [hzero a i (not_lt.mp hi), mul_zero]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_complRangeProjector_mul_sigma_le {k s r l : ℕ}
    (D₁ : Matrix (Fin k) (Fin k) ℝ) (hD₁_symm : D₁ᵀ = D₁) (hD₁_unit : IsUnit D₁)
    (D₂ : Matrix (Fin s) (Fin r) ℝ)
    {Ω₁ : Matrix (Fin k) (Fin l) ℝ} (hΩ₁ : (Ω₁ * Ω₁ᵀ).PosDef)
    (Ω₂ : Matrix (Fin r) (Fin l) ℝ) :
    let S_mat : Matrix (Fin (k + s)) (Fin (k + r)) ℝ :=
      (fromBlocks D₁ 0 0 D₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    let Ω' : Matrix (Fin (k + r)) (Fin l) ℝ :=
      (fromRows Ω₁ Ω₂).submatrix finSumFinEquiv.symm id
    ‖(S_mat * Ω').complRangeProjector * S_mat‖ ^ 2 ≤ ‖D₂‖ ^ 2 + ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2 := by
  intro S_mat Ω'
  let S_blk : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin r) ℝ := fromBlocks D₁ 0 0 D₂
  let Ω_blk : Matrix (Fin k ⊕ Fin r) (Fin l) ℝ := fromRows Ω₁ Ω₂
  let F : Matrix (Fin s) (Fin k) ℝ := D₂ * Ω₂ * Ω₁.pinv * D₁⁻¹
  have hD₁_det : IsUnit D₁.det := (isUnit_iff_isUnit_det D₁).mp hD₁_unit
  have hΩ₁_pinv : Ω₁ * Ω₁.pinv = 1 :=
    (TauCeti.Probability.pinv_eq_of_posDef_mul_transpose hΩ₁).2.2.1
  have hprod : S_mat * Ω' = (S_blk * Ω_blk).submatrix finSumFinEquiv.symm id := by
    ext j c
    simp only [Matrix.mul_apply, S_mat, Ω', S_blk, Ω_blk, Matrix.submatrix_apply, id_eq]
    rw [← Equiv.sum_comp finSumFinEquiv]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Equiv.symm_apply_apply]
  have hZ : (S_blk * Ω_blk) * (Ω₁.pinv * D₁⁻¹) = fromRows (1 : Matrix (Fin k) (Fin k) ℝ) F := by
    calc (fromBlocks D₁ (0 : Matrix (Fin k) (Fin r) ℝ) 0 D₂ * fromRows Ω₁ Ω₂) *
          (Ω₁.pinv * D₁⁻¹)
        = fromRows (D₁ * Ω₁) (D₂ * Ω₂) * (Ω₁.pinv * D₁⁻¹) := by
          rw [fromBlocks_mul_fromRows]; simp
      _ = fromRows ((D₁ * Ω₁) * (Ω₁.pinv * D₁⁻¹)) ((D₂ * Ω₂) * (Ω₁.pinv * D₁⁻¹)) := by
          rw [fromRows_mul]
      _ = fromRows (1 : Matrix (Fin k) (Fin k) ℝ) F := by
          congr 1
          · rw [Matrix.mul_assoc D₁ Ω₁, ← Matrix.mul_assoc Ω₁, hΩ₁_pinv, Matrix.one_mul,
              mul_nonsing_inv D₁ hD₁_det]
          · simp only [F, Matrix.mul_assoc]
  have hP_le : (S_blk * Ω_blk).complRangeProjector ≤ fromBlocks (Fᵀ * F) (-Fᵀ) (-F) 1 :=
    (complRangeProjector_le_complRangeProjector_mul (S_blk * Ω_blk) (Ω₁.pinv * D₁⁻¹)).trans
      (hZ ▸ complRangeProjector_fromRows_one_le F)
  have hsub_tr : (S_blkᵀ * (S_blk * Ω_blk).complRangeProjector * S_blk).trace ≤
      (S_blkᵀ * fromBlocks (Fᵀ * F) (-Fᵀ) (-F) 1 * S_blk).trace := by
    have hpsd : (S_blkᵀ * (fromBlocks (Fᵀ * F) (-Fᵀ) (-F) 1 -
        (S_blk * Ω_blk).complRangeProjector) * S_blk).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        (Matrix.le_iff.mp hP_le).conjTranspose_mul_mul_same S_blk
    have hdiff : S_blkᵀ * fromBlocks (Fᵀ * F) (-Fᵀ) (-F) 1 * S_blk -
        S_blkᵀ * (S_blk * Ω_blk).complRangeProjector * S_blk =
        S_blkᵀ * (fromBlocks (Fᵀ * F) (-Fᵀ) (-F) 1 -
          (S_blk * Ω_blk).complRangeProjector) * S_blk := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    have htr := hpsd.trace_nonneg
    rw [← hdiff, Matrix.trace_sub, sub_nonneg] at htr
    exact htr
  have hrhs_tr : (S_blkᵀ * fromBlocks (Fᵀ * F) (-Fᵀ) (-F) 1 * S_blk).trace =
      ‖D₂‖ ^ 2 + ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2 := by
    have hFD : F * D₁ = D₂ * Ω₂ * Ω₁.pinv := by
      simp only [F, Matrix.mul_assoc, nonsing_inv_mul D₁ hD₁_det, Matrix.mul_one]
    have hST : S_blkᵀ = fromBlocks D₁ 0 0 D₂ᵀ := by
      simp only [S_blk, fromBlocks_transpose, transpose_zero, hD₁_symm]
    have htr_fb (A : Matrix (Fin k) (Fin k) ℝ) B C (D : Matrix (Fin r) (Fin r) ℝ) :
        (fromBlocks A B C D).trace = A.trace + D.trace := by
      simp [Matrix.trace, Matrix.diag]
    rw [hST, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]
    rw [htr_fb]
    have h1 : (D₁ * (Fᵀ * F) * D₁).trace = ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2 := by
      calc (D₁ * (Fᵀ * F) * D₁).trace
          = ((F * D₁)ᵀ * (F * D₁)).trace := by
            rw [transpose_mul (M := F) (N := D₁), hD₁_symm]
            simp only [Matrix.mul_assoc]
        _ = (D₂ * Ω₂ * Ω₁.pinv |> fun X ↦ Xᵀ * X).trace := by rw [hFD]
        _ = ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2 := (frobenius_norm_sq_eq_trace_transpose_mul_self _).symm
    have h2 : (D₂ᵀ * D₂).trace = ‖D₂‖ ^ 2 := (frobenius_norm_sq_eq_trace_transpose_mul_self D₂).symm
    rw [h1, h2, add_comm]
  have hlhs_eq : ‖(S_mat * Ω').complRangeProjector * S_mat‖ ^ 2 =
      (S_blkᵀ * (S_blk * Ω_blk).complRangeProjector * S_blk).trace := by
    let P := (S_mat * Ω').complRangeProjector
    have hP_symm : Pᵀ = P := transpose_complRangeProjector _
    have hP_idem : P * P = P := complRangeProjector_mul_self _
    have hP_sub : P = (S_blk * Ω_blk).complRangeProjector.submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
      let U : Matrix (Fin (k + s)) (Fin k ⊕ Fin s) ℝ :=
        Matrix.of fun i j ↦ if finSumFinEquiv.symm i = j then 1 else 0
      have hU_mul : U * (S_blk * Ω_blk) = (S_blk * Ω_blk).submatrix finSumFinEquiv.symm id := by
        ext i c
        rw [Matrix.mul_apply, Fintype.sum_eq_single (finSumFinEquiv.symm i)]
        · simp [U]
        · intro j hj; simp [U, hj.symm]
      have hUtU : Uᵀ * U = 1 := by
        ext a b
        rw [Matrix.mul_apply, Fintype.sum_eq_single (finSumFinEquiv a)]
        · by_cases hab : a = b <;> simp [U, hab, Matrix.one_apply]
        · intro i hi
          simp [U, show finSumFinEquiv.symm i ≠ a from fun h ↦ hi (by rw [← h]; simp)]
      have hUU : U * Uᵀ = 1 := by
        ext i j
        rw [Matrix.mul_apply, Fintype.sum_eq_single (finSumFinEquiv.symm i)]
        · by_cases hij : i = j
          · subst hij; simp [U]
          · simp [U, hij, show finSumFinEquiv.symm j ≠ finSumFinEquiv.symm i from
              fun h ↦ hij (finSumFinEquiv.symm.injective h.symm)]
        · intro a ha; simp [U, ha.symm]
      rw [show P = (U * (S_blk * Ω_blk)).complRangeProjector by simp [P, hprod, hU_mul],
        complRangeProjector_orthogonal_left_mul hUtU hUU]
      ext i j
      rw [Matrix.mul_apply, Fintype.sum_eq_single (finSumFinEquiv.symm j)]
      · rw [Matrix.mul_apply, Fintype.sum_eq_single (finSumFinEquiv.symm i)]
        · simp [U]
        · intro a ha; simp [U, ha.symm]
      · intro b hb; simp [U, hb.symm]
    have hreidx : (S_blkᵀ * (S_blk * Ω_blk).complRangeProjector * S_blk).trace =
        (S_matᵀ * P * S_mat).trace := by
      rw [hP_sub]
      have hM : (S_matᵀ * ((S_blk * Ω_blk).complRangeProjector.submatrix finSumFinEquiv.symm
          finSumFinEquiv.symm) * S_mat) =
          (S_blkᵀ * (S_blk * Ω_blk).complRangeProjector * S_blk).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm := by
        ext a b
        simp only [S_mat, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
        rw [← Equiv.sum_comp finSumFinEquiv]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Equiv.sum_comp finSumFinEquiv]; simp [S_blk]
      rw [hM, Matrix.trace]
      exact (Equiv.sum_comp finSumFinEquiv.symm
        (fun x ↦ (S_blkᵀ * (S_blk * Ω_blk).complRangeProjector * S_blk) x x)).symm
    rw [hreidx, frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_mul, hP_symm,
      Matrix.mul_assoc S_matᵀ, ← Matrix.mul_assoc P, hP_idem, Matrix.mul_assoc]
  exact hlhs_eq ▸ hsub_tr.trans_eq hrhs_tr

end HMTDeterministic

/-! ### 3. Gaussian Randomized Range Finder Frobenius and PSD Trace-Rate Bounds -/

section HMTFrobenius

open scoped Matrix.Norms.Frobenius in
private lemma measurable_frobeniusNorm_sq (m n : ℕ) :
    Measurable fun M : Matrix (Fin m) (Fin n) ℝ ↦ ‖M‖ ^ 2 := by
  have heq : (fun M : Matrix (Fin m) (Fin n) ℝ ↦ ‖M‖ ^ 2) =
      fun M ↦ ∑ j : Fin n, ∑ i : Fin m, M i j ^ 2 := funext fun M ↦ by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp [Matrix.trace, Matrix.mul_apply, sq]
  rw [heq]
  exact Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun i _ ↦
    (Matrix.measurable_apply (i := i) (j := j)).pow_const 2

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_orthogonal_mul_left_right {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {U : Matrix m m ℝ} (hU : U ∈ Matrix.orthogonalGroup m ℝ)
    {V : Matrix n n ℝ} (hV : V ∈ Matrix.orthogonalGroup n ℝ) (B : Matrix m n ℝ) :
    ‖U * B * Vᵀ‖ = ‖B‖ := by
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' m ℝ).mp hU
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hV
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self, frobenius_norm_sq_eq_trace_transpose_mul_self,
    transpose_mul, transpose_mul, transpose_transpose]
  calc (V * (Bᵀ * Uᵀ) * (U * B * Vᵀ)).trace
      = (V * (Bᵀ * (Uᵀ * U) * B) * Vᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = ((Vᵀ * V) * (Bᵀ * B)).trace := by
        rw [hUtU, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = (Bᵀ * B).trace := by rw [hVtV, Matrix.one_mul]

private lemma complRangeProjector_mul_eq_zero_of_ae_posDef {m n l : ℕ} (hnl : n ≤ l)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∀ᵐ Ω ∂stdGaussianMatrix n l, (A * Ω).complRangeProjector * A = 0 := by
  filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix hnl] with Ω hΩ
  rw [complRangeProjector_eq_one_sub,
    rangeProjector_mul_eq_of_vecMul_injective A (pinv_eq_of_posDef_mul_transpose hΩ).1,
     ← complRangeProjector_eq_one_sub, complRangeProjector_mul_eq_zero]

private lemma measurePreserving_svd_splitRows {k r l : ℕ}
    {V : Matrix (Fin (k + r)) (Fin (k + r)) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin (k + r)) ℝ) :
    MeasurePreserving
      (fun Ω : Matrix (Fin (k + r)) (Fin l) ℝ ↦
        ((Vᵀ * Ω).submatrix (Fin.castAdd r) id, (Vᵀ * Ω).submatrix (Fin.natAdd k) id))
      (stdGaussianMatrix (k + r) l)
      ((stdGaussianMatrix k l).prod (stdGaussianMatrix r l)) :=
  (measurePreserving_splitRows_stdGaussianMatrix k r l).comp
    (measurePreserving_transpose_mul_stdGaussianMatrix
      ((Matrix.mem_orthogonalGroup_iff' (Fin (k + r)) ℝ).mp hV))

private lemma finSumFinEquiv_symm_of_lt {k s : ℕ} {x : Fin (k + s)} (hx : (x : ℕ) < k) :
    finSumFinEquiv.symm x = Sum.inl ⟨x, hx⟩ :=
  finSumFinEquiv.symm_apply_eq.mpr (by ext; simp [finSumFinEquiv])

private lemma finSumFinEquiv_symm_of_not_lt {k s : ℕ} {x : Fin (k + s)} (hx : ¬ (x : ℕ) < k) :
    finSumFinEquiv.symm x = Sum.inr ⟨(x : ℕ) - k, by omega⟩ :=
  finSumFinEquiv.symm_apply_eq.mpr (by ext; simp [finSumFinEquiv]; omega)

open scoped Matrix.Norms.Frobenius in
private lemma svd_tail_block_decomp {k s r : ℕ} (A : Matrix (Fin (k + s)) (Fin (k + r)) ℝ)
    (D : FullSVD (k + s) (k + r)) (hD_svd : D.IsFullSVD A)
    {i₀ : Fin (min (k + s) (k + r))} (hi₀_ge : k ≤ (i₀ : ℕ)) (hi₀_ne : D.s i₀ ≠ 0) :
    ∃ (D₁ : Matrix (Fin k) (Fin k) ℝ) (D₂ : Matrix (Fin s) (Fin r) ℝ),
      D₁ᵀ = D₁ ∧ IsUnit D₁ ∧
      D.sigmaMatrix = (fromBlocks D₁ 0 0 D₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm ∧
      (∀ (i : Fin s) (j : Fin r), (i : ℕ) ≠ (j : ℕ) → D₂ i j = 0) ∧
      (‖D₂‖ ^ 2 = ‖A - A.truncatedSVD k‖ ^ 2) ∧
      (∀ i : Fin (min s r), D₂ ⟨i, lt_of_lt_of_le i.2 (min_le_left s r)⟩
        ⟨i, lt_of_lt_of_le i.2 (min_le_right s r)⟩ =
        (toEuclideanLin A).singularValues (k + i)) := by
  rcases hD_svd with ⟨hU, hV, hs_nn, hs_anti, hA_eq⟩
  have hD_full : D.IsFullSVD A := ⟨hU, hV, hs_nn, hs_anti, hA_eq⟩
  have hD₁_pos : ∀ a : Fin k, 0 < D.s ⟨a.1, Nat.lt_min.mpr ⟨by omega, by omega⟩⟩ := fun a ↦
    lt_of_lt_of_le (lt_of_le_of_ne (hs_nn i₀) (Ne.symm hi₀_ne))
      (hs_anti (show (⟨a.1, _⟩ : Fin (min (k + s) (k + r))) ≤ i₀ from
        Fin.le_def.mpr (le_trans a.2.le hi₀_ge)))
  let D₁ : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.diagonal fun a ↦ D.s ⟨a.1, Nat.lt_min.mpr ⟨by omega, by omega⟩⟩
  let D₂ : Matrix (Fin s) (Fin r) ℝ :=
    Matrix.of fun a b ↦ if hab : (a : ℕ) = (b : ℕ) then
      D.s ⟨k + a.1, Nat.lt_min.mpr ⟨by omega, by omega⟩⟩ else 0
  have hD₁_unit : IsUnit D₁ := by
    refine isUnit_iff_exists_inv.mpr ⟨Matrix.diagonal fun a ↦
      (D.s ⟨a.1, Nat.lt_min.mpr ⟨by omega, by omega⟩⟩)⁻¹, ?_⟩
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg Matrix.diagonal (funext fun a ↦ mul_inv_cancel₀ (hD₁_pos a).ne')
  have hS_eq : D.sigmaMatrix = (fromBlocks D₁ 0 0 D₂).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext x y; simp only [FullSVD.sigmaMatrix_apply, Matrix.submatrix_apply]
    by_cases hx : (x : ℕ) < k <;> by_cases hy : (y : ℕ) < k
    · rw [finSumFinEquiv_symm_of_lt hx, finSumFinEquiv_symm_of_lt hy]
      simp only [fromBlocks_apply₁₁, D₁, Matrix.diagonal_apply, Fin.ext_iff]
      by_cases hxy : (x : ℕ) = (y : ℕ) <;> simp [hxy]
    · rw [finSumFinEquiv_symm_of_lt hx, finSumFinEquiv_symm_of_not_lt hy]
      simp only [fromBlocks_apply₁₂, Matrix.zero_apply, dite_eq_right_iff]; omega
    · rw [finSumFinEquiv_symm_of_not_lt hx, finSumFinEquiv_symm_of_lt hy]
      simp only [fromBlocks_apply₂₁, Matrix.zero_apply, dite_eq_right_iff]; omega
    · rw [finSumFinEquiv_symm_of_not_lt hx, finSumFinEquiv_symm_of_not_lt hy]
      simp only [fromBlocks_apply₂₂, D₂, Matrix.of_apply]
      by_cases hxy : (x : ℕ) = (y : ℕ)
      · have hsub_eq : (x : ℕ) - k = (y : ℕ) - k := by omega
        rw [dite_eq_left hxy, dite_eq_left hsub_eq]; congr 1; ext; dsimp; omega
      · have hsub_ne : (x : ℕ) - k ≠ (y : ℕ) - k := by omega
        simp [hxy, hsub_ne]
  have hD₂_diag (i : Fin (min s r)) : D₂ ⟨i, lt_of_lt_of_le i.2 (min_le_left s r)⟩
      ⟨i, lt_of_lt_of_le i.2 (min_le_right s r)⟩ =
      (toEuclideanLin A).singularValues (k + i) := by
    have hlt : k + (i : ℕ) < min (k + s) (k + r) :=
      Nat.lt_min.mpr ⟨by have := lt_of_lt_of_le i.2 (min_le_left s r); omega,
        by have := lt_of_lt_of_le i.2 (min_le_right s r); omega⟩
    simp only [D₂, Matrix.of_apply, ↓reduceDIte]
    exact hD_full.singularValues_eq ⟨k + i, hlt⟩
  have hD₂_frob : ‖D₂‖ ^ 2 = ‖A - A.truncatedSVD k‖ ^ 2 := by
    rw [frobenius_norm_sub_truncatedSVD_sq,
      ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    have hcard : min (Fintype.card (Fin (k + r))) (Fintype.card (Fin (k + s))) =
        min (k + s) (k + r) := by
      rw [Fintype.card_fin, Fintype.card_fin, min_comm]
    have hrhs_reidx : (∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card (Fin (k + r))) (Fintype.card (Fin (k + s)))) ↦
            k ≤ (j : ℕ)),
          (toEuclideanLin A).singularValues j ^ 2) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (min (k + s) (k + r)) ↦ k ≤ (j : ℕ)),
          (toEuclideanLin A).singularValues j ^ 2 := by
      simpa only [Finset.sum_filter] using Fintype.sum_equiv (finCongr hcard)
        (fun j ↦ if k ≤ (j : ℕ) then (toEuclideanLin A).singularValues j ^ 2 else 0)
        (fun j ↦ if k ≤ (j : ℕ) then (toEuclideanLin A).singularValues j ^ 2 else 0)
        (fun j ↦ by simp)
    rw [hrhs_reidx]
    have hrow (a : Fin s) : ∑ b : Fin r, D₂ a b * D₂ a b =
        if (a : ℕ) < r then (toEuclideanLin A).singularValues (k + a.1) ^ 2 else 0 := by
      split_ifs with ha
      · rw [Finset.sum_eq_single ⟨a.1, ha⟩]
        · have hlt : k + (a : ℕ) < min (k + s) (k + r) := Nat.lt_min.mpr ⟨by omega, by omega⟩
          have hsv : D.s ⟨k + a.1, hlt⟩ = (toEuclideanLin A).singularValues (k + a.1) :=
            hD_full.singularValues_eq ⟨k + a.1, hlt⟩
          simp [D₂, sq, hsv]
        · intro b _ hb; have hne : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hb (Fin.ext h.symm)
          simp [D₂, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hne : (a : ℕ) ≠ (b : ℕ) := by omega
        simp [D₂, hne]
    simp_rw [hrow, ← Finset.sum_filter]
    refine Finset.sum_bij (fun a ha ↦ ⟨k + a.1, Nat.lt_min.mpr
        ⟨by omega, by have := (Finset.mem_filter.mp ha).2; omega⟩⟩)
      (fun a _ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun a₁ _ a₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j hj ↦ ⟨⟨j.1 - k, by
          have := lt_of_lt_of_le j.2 (min_le_left _ _)
          have := (Finset.mem_filter.mp hj).2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := lt_of_lt_of_le j.2 (min_le_right _ _)
          have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩,
        Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
      (fun _a _ ↦ rfl)
  exact ⟨D₁, D₂, diagonal_transpose _, hD₁_unit, hS_eq, fun i j hij ↦ by simp [D₂, hij],
    hD₂_frob, hD₂_diag⟩

open scoped Matrix.Norms.Frobenius in
private lemma measureReal_frobenius_complRangeProjector_mul_gt_le_of_fiber
    {m n k p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {E : Set (Matrix (Fin k) (Fin (k + p)) ℝ)} (hE_meas : MeasurableSet E)
    {c p₁ p₂ : ℝ} (hc : 0 ≤ c) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hEc : (stdGaussianMatrix k (k + p)).real Eᶜ ≤ p₁)
    (hfiber : ∀ {s r : ℕ} (D₂ : Matrix (Fin s) (Fin r) ℝ),
      (∀ (i : Fin s) (j : Fin r), (i : ℕ) ≠ (j : ℕ) → D₂ i j = 0) →
      (‖D₂‖ ^ 2 = ‖A - A.truncatedSVD k‖ ^ 2) →
      (∀ i : Fin (min s r), D₂ ⟨i, lt_of_lt_of_le i.2 (min_le_left s r)⟩
        ⟨i, lt_of_lt_of_le i.2 (min_le_right s r)⟩ = (toEuclideanLin A).singularValues (k + i)) →
      ∀ Ω₁ ∈ E,
        (stdGaussianMatrix r (k + p)).real
          {Ω₂ | c ^ 2 < ‖D₂‖ ^ 2 + ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2} ≤ p₂) :
    (stdGaussianMatrix n (k + p)).real
        {Ω : Matrix (Fin n) (Fin (k + p)) ℝ | c < ‖(A * Ω).complRangeProjector * A‖} ≤
      p₁ + p₂ := by
  by_cases hnk : n ≤ k
  · have hae := complRangeProjector_mul_eq_zero_of_ae_posDef (l := k + p) (by omega) A
    have hsub : {Ω : Matrix (Fin n) (Fin (k + p)) ℝ | c < ‖(A * Ω).complRangeProjector * A‖} ⊆
        {Ω | (A * Ω).complRangeProjector * A ≠ 0} := fun Ω (hΩ : c < _) h0 ↦ by
      rw [h0, norm_zero] at hΩ; linarith
    have h0 : (stdGaussianMatrix n (k + p)) {Ω | (A * Ω).complRangeProjector * A ≠ 0} = 0 :=
      ae_iff.mp hae
    exact (measureReal_mono hsub).trans (by rw [Measure.real, h0, ENNReal.toReal_zero]; positivity)
  · push Not at hnk
    obtain ⟨r, rfl⟩ : ∃ r, n = k + r := ⟨n - k, (Nat.add_sub_of_le hnk.le).symm⟩
    let D := canonicalFullSVD A
    have hD_full : D.IsFullSVD A := isFullSVD_canonicalFullSVD A
    rcases hD_full with ⟨hU, hV, hs_nn, hs_anti, hA_eq⟩
    let S_mat := D.sigmaMatrix
    have hnorm_eq (Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ) :
        ‖(A * Ω).complRangeProjector * A‖ = ‖(S_mat * (D.Vᵀ * Ω)).complRangeProjector * S_mat‖ := by
      have hAΩ : A * Ω = D.U * (S_mat * (D.Vᵀ * Ω)) := by
        rw [hA_eq, FullSVD.eval_def]; simp only [Matrix.mul_assoc, S_mat]
      have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
      rw [hAΩ, complRangeProjector_orthogonal_mul hU, hA_eq, FullSVD.eval_def]
      calc ‖(D.U * (S_mat * (D.Vᵀ * Ω)).complRangeProjector * D.Uᵀ) * (D.U * S_mat * D.Vᵀ)‖
          = ‖D.U * ((S_mat * (D.Vᵀ * Ω)).complRangeProjector * S_mat) * D.Vᵀ‖ := by
            congr 1; calc _ = D.U * (S_mat * (D.Vᵀ * Ω)).complRangeProjector * (D.Uᵀ * D.U) *
                  S_mat * D.Vᵀ := by simp only [Matrix.mul_assoc]
              _ = _ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = ‖(S_mat * (D.Vᵀ * Ω)).complRangeProjector * S_mat‖ :=
            frobenius_norm_orthogonal_mul_left_right hU hV _
    let μn := stdGaussianMatrix (k + r) (k + p)
    let μ₁ := stdGaussianMatrix k (k + p)
    let μ₂ := stdGaussianMatrix r (k + p)
    have hmp := measurePreserving_svd_splitRows (l := k + p) hV
    have hmp1 : MeasurePreserving (fun Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ ↦
        (D.Vᵀ * Ω).submatrix (Fin.castAdd r) id) μn μ₁ := by
      refine ⟨measurable_fst.comp hmp.measurable, ?_⟩
      have hcomp : (fun Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ ↦
          (D.Vᵀ * Ω).submatrix (Fin.castAdd r) id) = Prod.fst ∘
          (fun Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ ↦
            ((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id,
              (D.Vᵀ * Ω).submatrix (Fin.natAdd k) id)) := rfl
      rw [hcomp, ← Measure.map_map measurable_fst hmp.measurable, hmp.map_eq, Measure.map_fst_prod]
      simp [μ₁]
    have hae_pd : ∀ᵐ Ω ∂μn, (((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id) *
        ((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id)ᵀ).PosDef :=
      hmp1.quasiMeasurePreserving.ae
        (ae_posDef_mul_transpose_stdGaussianMatrix (Nat.le_add_right k p))
    have hfromRows_split (Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ) :
        D.Vᵀ * Ω = (fromRows ((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id)
          ((D.Vᵀ * Ω).submatrix (Fin.natAdd k) id)).submatrix finSumFinEquiv.symm id := by
      ext i j; simp only [Matrix.submatrix_apply, id_eq]
      by_cases hi : (i : ℕ) < k
      · rw [finSumFinEquiv_symm_of_lt hi]; rfl
      · rw [finSumFinEquiv_symm_of_not_lt hi, fromRows_apply_inr]
        simp only [Matrix.submatrix_apply, Fin.natAdd, id_eq]
        exact congrArg (fun idx ↦ (D.Vᵀ * Ω) idx j) (Fin.ext (by dsimp; omega))
    by_cases htail0 : ∀ i : Fin (min m (k + r)), k ≤ (i : ℕ) → D.s i = 0
    · have hS_zero (j : Fin m) (i : Fin (k + r)) (hi : k ≤ (i : ℕ)) : S_mat j i = 0 := by
        simp only [S_mat, FullSVD.sigmaMatrix_apply]
        split_ifs with hji
        · exact htail0 ⟨j.1, Nat.lt_min.mpr ⟨j.2, by omega⟩⟩ (by dsimp; omega)
        · rfl
      have hae_z : ∀ᵐ Ω ∂μn, ‖(A * Ω).complRangeProjector * A‖ = 0 := by
        filter_upwards [hae_pd] with Ω hΩ
        rw [hnorm_eq Ω, hfromRows_split Ω,
          complRangeProjector_mul_sigma_eq_zero_of_tail_zero S_mat hS_zero hΩ _, norm_zero]
      have hsub : {Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ | c < ‖(A * Ω).complRangeProjector * A‖}
          ⊆ {Ω | ‖(A * Ω).complRangeProjector * A‖ ≠ 0} := fun Ω (hΩ : c < _) h0 ↦ by
        rw [h0] at hΩ; linarith
      have h0 : μn {Ω | ‖(A * Ω).complRangeProjector * A‖ ≠ 0} = 0 := ae_iff.mp hae_z
      exact (measureReal_mono hsub).trans
        (by rw [Measure.real, h0, ENNReal.toReal_zero]; positivity)
    · push Not at htail0
      obtain ⟨i₀, hi₀_ge, hi₀_ne⟩ := htail0
      have hkm : k < m := lt_of_le_of_lt hi₀_ge (lt_of_lt_of_le i₀.2 (min_le_left m (k + r)))
      obtain ⟨s, rfl⟩ : ∃ s, m = k + s := ⟨m - k, (Nat.add_sub_of_le hkm.le).symm⟩
      obtain ⟨D₁, D₂, hD₁_symm, hD₁_unit, hS_eq, hD₂_off, hD₂_frob, hD₂_diag⟩ :=
        svd_tail_block_decomp A D ⟨hU, hV, hs_nn, hs_anti, hA_eq⟩ hi₀_ge hi₀_ne
      let B_prod : Set (Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ) :=
        {q | c ^ 2 < ‖D₂‖ ^ 2 + ‖D₂ * q.2 * q.1.pinv‖ ^ 2}
      have hB_meas : MeasurableSet B_prod := by
        refine measurableSet_lt measurable_const (measurable_const.add ?_)
        have hm1 : Measurable (fun q : Matrix (Fin k) (Fin (k + p)) ℝ ×
            Matrix (Fin r) (Fin (k + p)) ℝ ↦ D₂ * q.2) :=
          (continuous_const.matrix_mul continuous_id).measurable.comp measurable_snd
        have hm_mul : Measurable (fun q : Matrix (Fin k) (Fin (k + p)) ℝ ×
            Matrix (Fin r) (Fin (k + p)) ℝ ↦ D₂ * q.2 * q.1.pinv) :=
          TauCeti.measurable_matrix_mul.comp
            (hm1.prodMk (Matrix.measurable_pinv.comp measurable_fst))
        exact (measurable_frobeniusNorm_sq s k).comp hm_mul
      let splitFn := fun Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ ↦
        ((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id, (D.Vᵀ * Ω).submatrix (Fin.natAdd k) id)
      have hsub_ev : {Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ |
          c < ‖(A * Ω).complRangeProjector * A‖} ⊆
          {Ω | ¬ (((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id) *
            ((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id)ᵀ).PosDef} ∪ splitFn ⁻¹' B_prod := by
        intro Ω (hΩ : c < _)
        by_cases hpd : (((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id) *
            ((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id)ᵀ).PosDef
        · right
          have hsq : c ^ 2 < ‖(A * Ω).complRangeProjector * A‖ ^ 2 :=
            pow_lt_pow_left₀ hΩ hc two_ne_zero
          rw [hnorm_eq Ω, hfromRows_split Ω, show S_mat = _ from hS_eq] at hsq
          exact hsq.trans_le (frobenius_norm_sq_complRangeProjector_mul_sigma_le
            D₁ hD₁_symm hD₁_unit D₂ hpd _)
        · exact Or.inl hpd
      have hnull0 : μn.real {Ω | ¬ (((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id) *
          ((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id)ᵀ).PosDef} = 0 := by
        have h0 : μn {Ω | ¬ (((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id) *
            ((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id)ᵀ).PosDef} = 0 := ae_iff.mp hae_pd
        rw [Measure.real, h0, ENNReal.toReal_zero]
      have hmap_B : μn.real (splitFn ⁻¹' B_prod) = (μ₁.prod μ₂).real B_prod := by
        rw [Measure.real, Measure.real, ← Measure.map_apply hmp.measurable hB_meas, hmp.map_eq]
      have hsplit_B : B_prod ⊆ (Eᶜ ×ˢ Set.univ) ∪ (B_prod ∩ (E ×ˢ Set.univ)) := fun q hq ↦ by
        by_cases hq1 : q.1 ∈ E
        · exact Or.inr ⟨hq, hq1, trivial⟩
        · exact Or.inl ⟨hq1, trivial⟩
      have hEc_prod : (μ₁.prod μ₂).real (Eᶜ ×ˢ Set.univ) ≤ p₁ := by
        rw [Measure.real, Measure.prod_prod, measure_univ, mul_one]; exact hEc
      have hgood_le : (μ₁.prod μ₂).real (B_prod ∩ (E ×ˢ Set.univ)) ≤ p₂ := by
        have hBE_meas : MeasurableSet (B_prod ∩ (E ×ˢ Set.univ)) :=
          hB_meas.inter (hE_meas.prod MeasurableSet.univ)
        have hprod_le : (μ₁.prod μ₂) (B_prod ∩ (E ×ˢ Set.univ)) ≤ ENNReal.ofReal p₂ := by
          rw [Measure.prod_apply hBE_meas]
          calc ∫⁻ Ω₁, μ₂ (Prod.mk Ω₁ ⁻¹' (B_prod ∩ (E ×ˢ Set.univ))) ∂μ₁
              ≤ ∫⁻ _Ω₁, ENNReal.ofReal p₂ ∂μ₁ := lintegral_mono fun Ω₁ ↦ by
                by_cases hΩ₁ : Ω₁ ∈ E
                · rw [show Prod.mk Ω₁ ⁻¹' (B_prod ∩ (E ×ˢ Set.univ)) = Prod.mk Ω₁ ⁻¹' B_prod by
                    ext Ω₂; simp [hΩ₁], ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
                  exact ENNReal.ofReal_le_ofReal (hfiber D₂ hD₂_off hD₂_frob hD₂_diag Ω₁ hΩ₁)
                · rw [show Prod.mk Ω₁ ⁻¹' (B_prod ∩ (E ×ˢ Set.univ)) = ∅ by ext Ω₂; simp [hΩ₁],
                    measure_empty]; simp
            _ = ENNReal.ofReal p₂ := by rw [lintegral_const, measure_univ, mul_one]
        exact ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
          hprod_le).trans_eq (ENNReal.toReal_ofReal hp₂)
      have hB_le : (μ₁.prod μ₂).real B_prod ≤ p₁ + p₂ :=
        (measureReal_mono hsplit_B).trans
          ((measureReal_union_le _ _).trans (add_le_add hEc_prod hgood_le))
      calc μn.real {Ω | c < ‖(A * Ω).complRangeProjector * A‖}
          ≤ μn.real ({Ω | ¬ (((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id) *
              ((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id)ᵀ).PosDef} ∪ splitFn ⁻¹' B_prod) :=
            measureReal_mono hsub_ev
        _ ≤ μn.real {Ω | ¬ (((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id) *
              ((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id)ᵀ).PosDef} +
              μn.real (splitFn ⁻¹' B_prod) := measureReal_union_le _ _
        _ ≤ p₁ + p₂ := by rw [hnull0, zero_add, hmap_B]; exact hB_le

private lemma svd_tail_transpose_mul_self_eq_diagonal {s r : ℕ} (D₂ : Matrix (Fin s) (Fin r) ℝ)
    (hoff : ∀ (i : Fin s) (j : Fin r), (i : ℕ) ≠ (j : ℕ) → D₂ i j = 0) :
    D₂ᵀ * D₂ = Matrix.diagonal fun b : Fin r ↦
      if hb : (b : ℕ) < s then (D₂ ⟨b.1, hb⟩ b) ^ 2 else 0 := by
  ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    by_cases ha : (a : ℕ) < s
    · simp only [ha, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨a.1, ha⟩]
      · ring
      · intro i _ hi; rw [hoff i a (fun h ↦ hi (Fin.ext h)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [ha, ↓reduceDIte]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hoff i a (by omega), zero_mul]
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hia : (i : ℕ) = (a : ℕ)
    · rw [hoff i b (fun hib ↦ hab (Fin.ext (hia.symm.trans hib))), mul_zero]
    · rw [hoff i a hia, zero_mul]

open scoped Matrix.Norms.Frobenius in
private lemma measureReal_frobenius_mul_pinv_fiber_eq_kronecker {s' r' k p : ℕ}
    (D₂ : Matrix (Fin s') (Fin r') ℝ)
    (hD₂_off : ∀ (i : Fin s') (j : Fin r'), (i : ℕ) ≠ (j : ℕ) → D₂ i j = 0)
    {Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ} (hpd : (Ω₁ * Ω₁ᵀ).PosDef) (c : ℝ) :
    let d : Fin r' → ℝ := fun b ↦ if hb : (b : ℕ) < s' then (D₂ ⟨b.1, hb⟩ b) ^ 2 else 0
    (stdGaussianMatrix r' (k + p)).real {Ω₂ | c ^ 2 < ‖D₂‖ ^ 2 + ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2} =
      (stdGaussian (EuclideanSpace ℝ (Fin r' × Fin k))).real
        {x | c ^ 2 < ‖D₂‖ ^ 2 + ⟪x, (Matrix.diagonal d ⊗ₖ (Ω₁ * Ω₁ᵀ)⁻¹).toEuclideanLin x⟫} := by
  intro d
  let W : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹
  have hW_symm : Wᵀ = W := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Ω₁ * Ω₁ᵀ)⁻¹)).isHermitian.eq
  have hWW : W * Wᵀ = (Ω₁ * Ω₁ᵀ)⁻¹ := by
    rw [hW_symm]; exact CFC.sqrt_mul_sqrt_self _ hpd.inv.posSemidef.nonneg
  have hd_eq : D₂ᵀ * D₂ = Matrix.diagonal d := svd_tail_transpose_mul_self_eq_diagonal D₂ hD₂_off
  let U : Set (Matrix (Fin s') (Fin k) ℝ) := {B | c ^ 2 < ‖D₂‖ ^ 2 + ‖B‖ ^ 2}
  have hU_meas : MeasurableSet U := measurableSet_lt measurable_const
    (measurable_const.add (measurable_frobeniusNorm_sq s' k))
  have hm1 : Measurable (fun Ω₂ : Matrix (Fin r') (Fin (k + p)) ℝ ↦ D₂ * Ω₂ * Ω₁.pinv) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hm2 : Measurable (fun G : Matrix (Fin r') (Fin k) ℝ ↦ D₂ * G * W) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hmap_eq : (stdGaussianMatrix r' (k + p)).real
      {Ω₂ | c ^ 2 < ‖D₂‖ ^ 2 + ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2} =
      (stdGaussianMatrix r' k).real {G | c ^ 2 < ‖D₂‖ ^ 2 + ‖D₂ * G * W‖ ^ 2} := by
    change (stdGaussianMatrix r' (k + p)).real ((fun Ω₂ ↦ D₂ * Ω₂ * Ω₁.pinv) ⁻¹' U) =
      (stdGaussianMatrix r' k).real ((fun G ↦ D₂ * G * W) ⁻¹' U)
    rw [Measure.real, Measure.real, ← Measure.map_apply hm1 hU_meas,
      map_mul_mul_pinv_stdGaussianMatrix_eq_map_mul_mul_cfcSqrt D₂ hpd,
      Measure.map_apply hm2 hU_meas]
  rw [hmap_eq]
  let M : Matrix (Fin r' × Fin k) (Fin r' × Fin k) ℝ := Matrix.diagonal d ⊗ₖ (Ω₁ * Ω₁ᵀ)⁻¹
  have hmp_euc := measurePreserving_toEuclidean_stdGaussianMatrix r' k
  let Qset : Set (EuclideanSpace ℝ (Fin r' × Fin k)) :=
    {x | c ^ 2 < ‖D₂‖ ^ 2 + ⟪x, M.toEuclideanLin x⟫}
  have hQ_meas : MeasurableSet Qset := measurableSet_lt measurable_const
    (measurable_const.add
      (continuous_id.inner (M.toEuclideanLin.toContinuousLinearMap.continuous)).measurable)
  have hpre : {G : Matrix (Fin r') (Fin k) ℝ | c ^ 2 < ‖D₂‖ ^ 2 + ‖D₂ * G * W‖ ^ 2} =
      (fun G : Matrix (Fin r') (Fin k) ℝ ↦ WithLp.toLp 2 fun q : Fin r' × Fin k ↦ G q.1 q.2) ⁻¹'
        Qset := by
    ext G
    have hquad := frobenius_norm_sq_mul_mul_eq_kronecker_quadForm D₂ W G
    rw [hd_eq, hWW] at hquad
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Qset, M, hquad]
  rw [hpre, Measure.real, Measure.real, ← Measure.map_apply hmp_euc.measurable hQ_meas,
    hmp_euc.map_eq]

open scoped Matrix.Norms.Frobenius in
/-- **Halko–Martinsson–Tropp Gaussian randomized range-finder Frobenius tail bound**:
for any `A : Matrix (Fin m) (Fin n) ℝ`, `1 ≤ k`, `4 ≤ p`, `1 ≤ t`, and `1 ≤ s` (with no upper
restriction on `k + p` relative to `n`), under `Ω ~ stdGaussianMatrix n (k + p)`,
`P(‖(I - P_{A Ω}) A‖_F > √(1 + 15 k / (p + 1) * t² s²) * ‖A - A.truncatedSVD k‖_F)
  ≤ t^(-p) + exp(-s²)`. -/
theorem measureReal_frobenius_complRangeProjector_mul_gt_le_hmt
    {m n k p : ℕ} (hk : 1 ≤ k) (hp : 4 ≤ p) (A : Matrix (Fin m) (Fin n) ℝ)
    {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    (stdGaussianMatrix n (k + p)).real
        {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
          √(1 + 15 * (k : ℝ) / ((p : ℝ) + 1) * t ^ 2 * s ^ 2) * ‖A - A.truncatedSVD k‖ <
            ‖(A * Ω).complRangeProjector * A‖} ≤
      t ^ (-(p : ℝ)) + Real.exp (-s ^ 2) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨hE_meas, hEc_le⟩ := measureReal_wishart_trace_inv_gt_le hk hp ht
  set c : ℝ := √(1 + 15 * (k : ℝ) / ((p : ℝ) + 1) * t ^ 2 * s ^ 2) * ‖A - A.truncatedSVD k‖
  refine measureReal_frobenius_complRangeProjector_mul_gt_le_of_fiber A hE_meas
    (by positivity) (Real.rpow_nonneg ht0.le _) (Real.exp_nonneg _) hEc_le
    fun {s' r'} D₂ hD₂_off hD₂_frob _hD₂_diag Ω₁ hΩ₁ ↦ ?_
  rcases hΩ₁ with ⟨hpd, htr_le⟩
  rw [measureReal_frobenius_mul_pinv_fiber_eq_kronecker D₂ hD₂_off hpd c]
  let d : Fin r' → ℝ := fun b ↦ if hb : (b : ℕ) < s' then (D₂ ⟨b.1, hb⟩ b) ^ 2 else 0
  have hd_eq : D₂ᵀ * D₂ = Matrix.diagonal d := svd_tail_transpose_mul_self_eq_diagonal D₂ hD₂_off
  have hd_nn (b : Fin r') : 0 ≤ d b := by dsimp [d]; split_ifs <;> positivity
  have hd_sum : ∑ b : Fin r', d b = ‖D₂‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, hd_eq, Matrix.trace_diagonal]
  have htr_inv : (Ω₁ * Ω₁ᵀ)⁻¹.trace ≤ 3 * (k : ℝ) / ((p : ℝ) + 1) * t ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htr_le 2
    rw [Real.sq_sqrt hpd.inv.posSemidef.trace_nonneg, mul_pow,
      Real.sq_sqrt (by positivity)] at hsq
    linarith
  let M : Matrix (Fin r' × Fin k) (Fin r' × Fin k) ℝ := Matrix.diagonal d ⊗ₖ (Ω₁ * Ω₁ᵀ)⁻¹
  have hM_psd : M.PosSemidef := posSemidef_diagonal_kronecker hd_nn hpd.inv.posSemidef
  have hM_tr : M.trace = ‖D₂‖ ^ 2 * (Ω₁ * Ω₁ᵀ)⁻¹.trace := by
    dsimp [M]; rw [Matrix.trace_kronecker, Matrix.trace_diagonal, hd_sum]
  have hc_sq : c ^ 2 = (1 + 15 * (k : ℝ) / ((p : ℝ) + 1) * t ^ 2 * s ^ 2) * ‖D₂‖ ^ 2 := by
    dsimp [c]; rw [mul_pow, Real.sq_sqrt (by positivity), hD₂_frob]
  have hM_tr_le : 5 * s ^ 2 * M.trace ≤
      15 * (k : ℝ) / ((p : ℝ) + 1) * t ^ 2 * s ^ 2 * ‖D₂‖ ^ 2 := by
    calc 5 * s ^ 2 * M.trace
        = (5 * s ^ 2 * ‖D₂‖ ^ 2) * (Ω₁ * Ω₁ᵀ)⁻¹.trace := by rw [hM_tr]; ring
      _ ≤ (5 * s ^ 2 * ‖D₂‖ ^ 2) * (3 * (k : ℝ) / ((p : ℝ) + 1) * t ^ 2) :=
          mul_le_mul_of_nonneg_left htr_inv (by positivity)
      _ = 15 * (k : ℝ) / ((p : ℝ) + 1) * t ^ 2 * s ^ 2 * ‖D₂‖ ^ 2 := by ring
  have hsub : {x : EuclideanSpace ℝ (Fin r' × Fin k) |
      c ^ 2 < ‖D₂‖ ^ 2 + ⟪x, M.toEuclideanLin x⟫} ⊆
      {x | 5 * s ^ 2 * M.trace < ⟪x, M.toEuclideanLin x⟫} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    linarith [hc_sq, hM_tr_le]
  exact (measureReal_mono hsub).trans
    (measureReal_inner_toEuclideanLin_gt_five_sq_mul_trace_stdGaussian_le hM_psd hs)

open scoped Matrix.Norms.Frobenius in
/-- **Halko–Martinsson–Tropp Gaussian range-finder Frobenius tail bound (`3 e² (k + p) / (p + 1)`
root form)**:
`P(‖(I - P_{A Ω}) A‖_F > √(1 + 3 e² (k + p) / (p + 1) * t² s²) * ‖A - A.truncatedSVD k‖_F)
  ≤ t^(-p) + exp(-s²)`. -/
theorem measureReal_frobenius_complRangeProjector_mul_gt_le_hmt_exp
    {m n k p : ℕ} (hk : 1 ≤ k) (hp : 4 ≤ p) (A : Matrix (Fin m) (Fin n) ℝ)
    {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    (stdGaussianMatrix n (k + p)).real
        {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
          √(1 + 3 * Real.exp 1 ^ 2 * ((k : ℝ) + p) / ((p : ℝ) + 1) * t ^ 2 * s ^ 2) *
              ‖A - A.truncatedSVD k‖ <
            ‖(A * Ω).complRangeProjector * A‖} ≤
      t ^ (-(p : ℝ)) + Real.exp (-s ^ 2) := by
  have hexp : (15 : ℝ) ≤ 3 * Real.exp 1 ^ 2 := by
    have h1 : (271 / 100 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith
  have hle : √(1 + 15 * (k : ℝ) / ((p : ℝ) + 1) * t ^ 2 * s ^ 2) * ‖A - A.truncatedSVD k‖ ≤
      √(1 + 3 * Real.exp 1 ^ 2 * ((k : ℝ) + p) / ((p : ℝ) + 1) * t ^ 2 * s ^ 2) *
        ‖A - A.truncatedSVD k‖ := by
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg _)
    have hkp : (k : ℝ) ≤ (k : ℝ) + p := le_add_of_nonneg_right (Nat.cast_nonneg p)
    have hdiv : 15 * (k : ℝ) / ((p : ℝ) + 1) ≤
        3 * Real.exp 1 ^ 2 * ((k : ℝ) + p) / ((p : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdiv (sq_nonneg t)) (sq_nonneg s)) 1
  exact (measureReal_mono fun _ hΩ ↦ lt_of_le_of_lt hle hΩ).trans
    (measureReal_frobenius_complRangeProjector_mul_gt_le_hmt hk hp A ht hs)

open scoped Matrix.Norms.Frobenius in
/-- **Halko–Martinsson–Tropp Gaussian range-finder Frobenius tail bound (linear factor
`1 + √(3(k+p)/(p+1)) t (e s)`)**:
`P(‖(I - P_{A Ω}) A‖_F > (1 + √(3(k+p)/(p+1)) * t * (e * s)) * ‖A - A.truncatedSVD k‖_F)
  ≤ t^(-p) + exp(-s²)`. -/
theorem measureReal_frobenius_complRangeProjector_mul_gt_le_hmt_linear
    {m n k p : ℕ} (hk : 1 ≤ k) (hp : 4 ≤ p) (A : Matrix (Fin m) (Fin n) ℝ)
    {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    (stdGaussianMatrix n (k + p)).real
        {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
          (1 + √(3 * ((k : ℝ) + p) / ((p : ℝ) + 1)) * t * (Real.exp 1 * s)) *
              ‖A - A.truncatedSVD k‖ <
            ‖(A * Ω).complRangeProjector * A‖} ≤
      t ^ (-(p : ℝ)) + Real.exp (-s ^ 2) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hle : √(1 + 3 * Real.exp 1 ^ 2 * ((k : ℝ) + p) / ((p : ℝ) + 1) * t ^ 2 * s ^ 2) *
        ‖A - A.truncatedSVD k‖ ≤
      (1 + √(3 * ((k : ℝ) + p) / ((p : ℝ) + 1)) * t * (Real.exp 1 * s)) *
        ‖A - A.truncatedSVD k‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    set x : ℝ := √(3 * ((k : ℝ) + p) / ((p : ℝ) + 1)) * t * (Real.exp 1 * s)
    have hx : 0 ≤ x := by dsimp [x]; positivity
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hx2 : x ^ 2 = 3 * Real.exp 1 ^ 2 * ((k : ℝ) + p) / ((p : ℝ) + 1) * t ^ 2 * s ^ 2 := by
      dsimp [x]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    nlinarith
  exact (measureReal_mono fun _ hΩ ↦ lt_of_le_of_lt hle hΩ).trans
    (measureReal_frobenius_complRangeProjector_mul_gt_le_hmt_exp hk hp A ht hs)

/-- For a real positive semidefinite `n × n` matrix `A`, the sum of its operator singular values
equals its trace. -/
theorem PosSemidef.sum_singularValues_eq_trace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    ∑ i : Fin n, (toEuclideanLin A).singularValues i = A.trace := by
  let L := toEuclideanLin A
  have hL : L.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  let b := hL.eigenvectorBasis hdim
  let μ := hL.eigenvalues hdim
  have hμ_nn (i : Fin n) : 0 ≤ μ i := by
    have happ := hL.apply_eigenvectorBasis hdim i
    have h1 : ⟪b i, L (b i)⟫ = μ i := by
      rw [happ, RCLike.ofReal_real_eq_id, id_eq, real_inner_smul_right,
        OrthonormalBasis.inner_eq_one, mul_one]
    rw [← h1]
    have h2 := hA.dotProduct_mulVec_nonneg (fun c ↦ (b i).ofLp c)
    simpa only [L, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct, star_trivial, mul_comm] using h2
  have hμ_anti : Antitone (fun i : Fin n ↦ μ i ^ 2) :=
    fun i j hij ↦ pow_le_pow_left₀ (hμ_nn j) (hL.eigenvalues_antitone hdim hij) 2
  have heig_sq (i : Fin n) : (LinearMap.adjoint L ∘ₗ L) (b i) = ((μ i ^ 2 : ℝ) : ℝ) • b i := by
    rw [LinearMap.comp_apply, hL.adjoint_eq, hL.apply_eigenvectorBasis hdim i,
      RCLike.ofReal_real_eq_id, id_eq, map_smul, hL.apply_eigenvectorBasis hdim i,
      RCLike.ofReal_real_eq_id, id_eq, smul_smul, sq]
  have hsq_eq (i : Fin n) : (L.singularValues i) ^ 2 = μ i ^ 2 :=
    L.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hμ_anti heig_sq i
  have hsv_eq (i : Fin n) : L.singularValues i = μ i :=
    (sq_eq_sq₀ (L.singularValues_nonneg i) (hμ_nn i)).mp (hsq_eq i)
  have htr : A.trace = ∑ i : Fin n, μ i := by
    have htr_e : L.trace ℝ (EuclideanSpace ℝ (Fin n)) = A.trace := by
      rw [LinearMap.trace_eq_sum_inner L (EuclideanSpace.basisFun (Fin n) ℝ)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply]
      change (A *ᵥ (PiLp.single 2 i (1 : ℝ)).ofLp) i = A i i
      simp [Matrix.mulVec, dotProduct]
    rw [← htr_e, LinearMap.trace_eq_sum_inner L b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hL.apply_eigenvectorBasis hdim i, RCLike.ofReal_real_eq_id, id_eq,
      real_inner_smul_right, OrthonormalBasis.inner_eq_one, mul_one]
  rw [htr]; exact Finset.sum_congr rfl fun i _ ↦ hsv_eq i

open scoped Matrix.Norms.Frobenius in
/-- **PSD Eckart–Young tail-to-trace inequality**: for any real positive semidefinite `n × n`
matrix `A` and `1 ≤ k`, `(toEuclideanLin A).singularValues k ≤ A.trace / k` and
`‖A - A.truncatedSVD k‖_F ^ 2 ≤ A.trace ^ 2 / k`. -/
theorem PosSemidef.frobenius_norm_sub_truncatedSVD_sq_le_trace_sq_div
    {n k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    (toEuclideanLin A).singularValues k ≤ A.trace / (k : ℝ) ∧
      ‖A - A.truncatedSVD k‖ ^ 2 ≤ A.trace ^ 2 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let σ := (toEuclideanLin A).singularValues
  have hσ_le : σ k ≤ A.trace / (k : ℝ) := by
    by_cases hkn : k < n
    · have htop : (k : ℝ) * σ k ≤ ∑ i : Fin n, σ i := by
        calc (k : ℝ) * σ k
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), σ k := by
              rw [Finset.sum_const, Fin.card_filter_val_lt, min_eq_right hkn.le, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), σ i :=
              Finset.sum_le_sum fun i hi ↦ (toEuclideanLin A).singularValues_antitone
                (Finset.mem_filter.mp hi).2.le
          _ ≤ ∑ i : Fin n, σ i :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
                (toEuclideanLin A).singularValues_nonneg i
      rw [hA.sum_singularValues_eq_trace] at htop
      exact (le_div_iff₀' hk_pos).mpr htop
    · have hzero : σ k = 0 :=
        (toEuclideanLin A).singularValues_of_finrank_le_right (by simp; omega)
      rw [hzero]; exact div_nonneg hA.trace_nonneg hk_pos.le
  refine ⟨hσ_le, ?_⟩
  rw [frobenius_norm_sub_truncatedSVD_sq]
  have hcard : min (Fintype.card (Fin n)) (Fintype.card (Fin n)) = n := by
    rw [Fintype.card_fin, min_self]
  have hrew : (∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin n))) ↦ k ≤ (j : ℕ)),
        σ j ^ 2) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ (j : ℕ)), σ j ^ 2 := by
    simpa only [Finset.sum_filter] using Fintype.sum_equiv (finCongr hcard)
      (fun j ↦ if k ≤ (j : ℕ) then σ j ^ 2 else 0)
      (fun j ↦ if k ≤ (j : ℕ) then σ j ^ 2 else 0) (fun j ↦ by simp)
  rw [hrew]
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ (j : ℕ)), σ j ^ 2
      ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ (j : ℕ)), (A.trace / (k : ℝ)) * σ j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : σ j ≤ σ k := (toEuclideanLin A).singularValues_antitone
          (Finset.mem_filter.mp hj).2
        rw [sq]; exact mul_le_mul_of_nonneg_right (hjk.trans hσ_le)
          ((toEuclideanLin A).singularValues_nonneg j)
    _ ≤ (A.trace / (k : ℝ)) * ∑ j : Fin n, σ j := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
            (toEuclideanLin A).singularValues_nonneg j)
          (div_nonneg hA.trace_nonneg hk_pos.le)
    _ = A.trace ^ 2 / (k : ℝ) := by rw [hA.sum_singularValues_eq_trace]; ring

open scoped Matrix.Norms.Frobenius in
/-- **Sub-gamma Kronecker trace-rate bound for PSD randomized range finding**:
for any real positive semidefinite `A : Matrix (Fin n) (Fin n) ℝ`, `1 ≤ k`, `k ≤ p`, `4 ≤ p`,
`0 < δ < 1`, and `Real.log (4 / δ) ≤ k`, under `Ω ~ stdGaussianMatrix n (k + p)`,
`P(‖(I - P_{A Ω}) A‖_F > 11 * A.trace / √k) ≤ δ / 2`. -/
theorem PosSemidef.measureReal_frobenius_complRangeProjector_mul_gt_le_trace_div_sqrt
    {n k p : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) (hp : 4 ≤ p)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (huk : Real.log (4 / δ) ≤ (k : ℝ)) :
    (stdGaussianMatrix n (k + p)).real
        {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
          11 * A.trace / √(k : ℝ) < ‖(A * Ω).complRangeProjector * A‖} ≤
      δ / 2 := by
  set u : ℝ := Real.log (4 / δ)
  have hu_pos : 0 < u := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hexp_u : Real.exp (-u) = δ / 4 := by
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0), inv_div]
  obtain ⟨hσk_le, htail_le⟩ := hA.frobenius_norm_sub_truncatedSVD_sq_le_trace_sq_div hk
  set t : ℝ := Real.exp 1
  have ht1 : 1 ≤ t := Real.one_le_exp zero_le_one
  obtain ⟨hE_meas, hEc_le⟩ := measureReal_wishart_trace_inv_gt_le hk hp ht1
  have hEc_δ : (stdGaussianMatrix k (k + p)).real
      {Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ |
        (Ω₁ * Ω₁ᵀ).PosDef ∧ √((Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ t * √(3 * (k : ℝ) / ((p : ℝ) + 1))}ᶜ ≤
      δ / 4 := by
    refine hEc_le.trans ?_
    have htp : t ^ (-(p : ℝ)) = Real.exp (-(p : ℝ)) := by
      dsimp [t]; rw [← Real.exp_mul, one_mul]
    have hup : u ≤ (p : ℝ) := huk.trans (Nat.cast_le.mpr hkp)
    rw [htp, ← hexp_u]; exact Real.exp_le_exp.mpr (by linarith)
  set c : ℝ := 11 * A.trace / √(k : ℝ)
  have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg (by norm_num) hA.trace_nonneg) (Real.sqrt_nonneg _)
  refine (measureReal_frobenius_complRangeProjector_mul_gt_le_of_fiber A hE_meas
    hc_nn (p₁ := δ / 4) (p₂ := δ / 4) (by positivity) (by positivity) hEc_δ
    fun {s' r'} D₂ hD₂_off hD₂_frob hD₂_diag Ω₁ hΩ₁ ↦ ?_).trans_eq (by ring)
  rcases hΩ₁ with ⟨hpd, htr_le⟩
  rw [measureReal_frobenius_mul_pinv_fiber_eq_kronecker D₂ hD₂_off hpd c]
  have htr_inv : (Ω₁ * Ω₁ᵀ)⁻¹.trace ≤ 3 * Real.exp 1 ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htr_le 2
    rw [Real.sq_sqrt hpd.inv.posSemidef.trace_nonneg, mul_pow,
      Real.sq_sqrt (by positivity)] at hsq
    have hkp1 : (k : ℝ) / ((p : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast le_trans hkp (Nat.le_succ p)
    calc (Ω₁ * Ω₁ᵀ)⁻¹.trace ≤ t ^ 2 * (3 * (k : ℝ) / ((p : ℝ) + 1)) := hsq
      _ = 3 * Real.exp 1 ^ 2 * ((k : ℝ) / ((p : ℝ) + 1)) := by dsimp [t]; ring
      _ ≤ 3 * Real.exp 1 ^ 2 * 1 := mul_le_mul_of_nonneg_left hkp1 (by positivity)
      _ = 3 * Real.exp 1 ^ 2 := mul_one _
  let d : Fin r' → ℝ := fun b ↦ if hb : (b : ℕ) < s' then (D₂ ⟨b.1, hb⟩ b) ^ 2 else 0
  have hd_eq : D₂ᵀ * D₂ = Matrix.diagonal d := svd_tail_transpose_mul_self_eq_diagonal D₂ hD₂_off
  have hd_nn (b : Fin r') : 0 ≤ d b := by dsimp [d]; split_ifs <;> positivity
  have hd_sum : ∑ b : Fin r', d b = ‖D₂‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, hd_eq, Matrix.trace_diagonal]
  have hd_le_σk (b : Fin r') : d b ≤ (A.trace / (k : ℝ)) ^ 2 := by
    dsimp [d]
    split_ifs with hb
    · let imin : Fin (min s' r') := ⟨b.1, Nat.lt_min.mpr ⟨hb, b.2⟩⟩
      have hdiag : D₂ ⟨b.1, hb⟩ b = (toEuclideanLin A).singularValues (k + imin) := hD₂_diag imin
      have hanti : (toEuclideanLin A).singularValues (k + imin) ≤
          (toEuclideanLin A).singularValues k :=
        (toEuclideanLin A).singularValues_antitone (Nat.le_add_right k imin)
      exact pow_le_pow_left₀ (by rw [hdiag]; exact (toEuclideanLin A).singularValues_nonneg _)
        ((hdiag.trans_le hanti).trans hσk_le) 2
    · positivity
  exact measureReal_inner_diagonal_kronecker_gt_stdGaussian_le hd_nn hd_sum hk_pos hu_pos huk
    hexp_u hd_le_σk (hD₂_frob.trans_le htail_le) hpd.inv.posSemidef htr_inv

open scoped Matrix.Norms.Frobenius in
/-- **High-probability PSD randomized range-finder Frobenius trace-rate bound**:
under `1 ≤ k`, `k ≤ p`, `4 ≤ p`, `0 < δ < 1`, and `Real.log (4 / δ) ≤ k`,
`1 - δ / 2 ≤ P(‖(I - P_{A Ω}) A‖_F ≤ 11 * A.trace / √k)`. -/
theorem PosSemidef.measureReal_frobenius_complRangeProjector_mul_le_ge_trace_div_sqrt
    {n k p : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) (hp : 4 ≤ p)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (huk : Real.log (4 / δ) ≤ (k : ℝ)) :
    1 - δ / 2 ≤ (stdGaussianMatrix n (k + p)).real
        {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
          ‖(A * Ω).complRangeProjector * A‖ ≤ 11 * A.trace / √(k : ℝ)} := by
  set c : ℝ := 11 * A.trace / √(k : ℝ)
  have hm_proj : Measurable (fun Ω : Matrix (Fin n) (Fin (k + p)) ℝ ↦
      (A * Ω).complRangeProjector * A) :=
    TauCeti.measurable_matrix_mul.comp
      ((Matrix.measurable_complRangeProjector.comp
        (continuous_const.matrix_mul continuous_id).measurable).prodMk measurable_const)
  have hm_norm : Measurable (fun Ω : Matrix (Fin n) (Fin (k + p)) ℝ ↦
      ‖(A * Ω).complRangeProjector * A‖) := by
    have hfun : (fun Ω : Matrix (Fin n) (Fin (k + p)) ℝ ↦ ‖(A * Ω).complRangeProjector * A‖) =
        fun Ω ↦ √(‖(A * Ω).complRangeProjector * A‖ ^ 2) :=
      funext fun Ω ↦ (Real.sqrt_sq (norm_nonneg _)).symm
    rw [hfun]
    exact ((measurable_frobeniusNorm_sq n n).comp hm_proj).sqrt
  have hms : MeasurableSet {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
      c < ‖(A * Ω).complRangeProjector * A‖} :=
    measurableSet_lt measurable_const hm_norm
  have hcompl : {Ω : Matrix (Fin n) (Fin (k + p)) ℝ | ‖(A * Ω).complRangeProjector * A‖ ≤ c} =
      {Ω | c < ‖(A * Ω).complRangeProjector * A‖}ᶜ := by ext Ω; simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub hms]
  linarith [hA.measureReal_frobenius_complRangeProjector_mul_gt_le_trace_div_sqrt
    hk hkp hp hδ0 hδ1 huk]

end HMTFrobenius

end Matrix
