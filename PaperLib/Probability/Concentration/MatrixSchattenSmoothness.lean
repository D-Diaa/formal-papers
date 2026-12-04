module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Analysis.Matrix.SpectralFunction
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import PaperLib.Analysis.Matrix.SchattenDuhamel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Regularized Schatten-`p` Trace Potential and Martingale-Difference Smoothness

This module develops the regularized Jordan–Wielandt Schatten-`p` trace potential (`p ≥ 2`) and
martingale-difference Schatten-`p` smoothness inequalities for rectangular real matrices, proved in
standard Lean axioms:

1. **Lipschitz continuity and regularized Schatten-`p` trace potential**: Lipschitz continuity of
   `Matrix.schattenNorm` (`p ≥ 1`), `Matrix.schattenNorm_one_eq_card_rpow`, the regularized
   Jordan–Wielandt trace potential
   `Matrix.smoothedSchattenPotential p ε X = (1 / 2) * Tr(((S(X))^2 + ε^2 I)^(p / 2))`, its
   monotone lower bound and `ε → 0` convergence to `schattenNorm p X ^ p`, the universal scalar
   first divided-difference bound with smoothness constant `max (p - 1) 2` (`p - 1` for `p ≥ 3`),
   and directional first- and second-derivative bounds along `X + t • D` via Daleckii–Krein
   calculus and matrix Schatten–Hölder.
2. **Martingale-difference Schatten-`p` smoothness inequalities**: exact `p = 2` Frobenius
   Pythagoras identity, two-step conditional-mean-zero `(2 / p)`-power Schatten-`p` smoothness bound
   for `p ≥ 2` (with sharp constant `p - 1` for `p ≥ 3`), bounded-operator-norm specialization,
   finite martingale-difference sum bound on `Matrix m n ℝ`, and a sharpness counterexample on
   `Matrix (Fin 2) (Fin 2) ℝ` when `P[D | m] =ᵐ[P] 0` is omitted.

## Main declarations

- `Matrix.abs_schattenNorm_sub_le`, `Matrix.lipschitzWith_schattenNorm`,
  `Matrix.continuous_schattenNorm`, `Matrix.schattenNorm_one_eq_card_rpow`.
- `Matrix.blockDilationSA`, `Matrix.smoothedSchattenPotential`,
  `Matrix.smoothedSchattenPotential_def`, `Matrix.smoothedSchattenPotential_nonneg`,
  `Matrix.le_smoothedSchattenPotential`, `Matrix.tendsto_smoothedSchattenPotential`,
  `Matrix.continuous_smoothedSchattenPotential`.
- `Matrix.dslope_deriv_rpow_sq_add_sq_nonneg`, `Matrix.dslope_deriv_rpow_sq_add_sq_le`,
  `Matrix.smoothedSchattenGradCLM`, `Matrix.continuous_smoothedSchattenGradCLM`,
  `Matrix.hasDerivAt_smoothedSchattenPotential_line`,
  `Matrix.smoothedSchattenHessian_line_nonneg`, `Matrix.smoothedSchattenHessian_line_le`.
- `ProbabilityTheory.integral_schattenNorm_two_sq_add_eq_of_condExp_zero`,
  `ProbabilityTheory.rpow_integral_schattenNorm_add_rpow_le_of_condExp_zero`,
  `ProbabilityTheory.rpow_integral_schattenNorm_add_rpow_le_of_three_le`,
  `ProbabilityTheory.rpow_integral_schattenNorm_add_rpow_le_of_norm_le`,
  `ProbabilityTheory.rpow_integral_schattenNorm_sum_le_of_condExp_zero`,
  `ProbabilityTheory.exists_counterexample_schattenNorm_condExp_zero_dropped_fin_two`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Regularized Schatten-`p` Trace Potential and Divided-Difference Bounds -/

section SchattenBasic

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Reverse triangle and operator-norm comparison for `Matrix.schattenNorm` (`1 ≤ p`):
`|schattenNorm p X - schattenNorm p Y| ≤ (Fintype.card n : ℝ) ^ (1 / p) * ‖X - Y‖`. -/
theorem abs_schattenNorm_sub_le {p : ℝ} (hp : 1 ≤ p) (X Y : Matrix m n ℝ) :
    |schattenNorm p X - schattenNorm p Y| ≤ (Fintype.card n : ℝ) ^ (1 / p) * ‖X - Y‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1 : schattenNorm p X - schattenNorm p Y ≤ schattenNorm p (X - Y) := by
    have h := schattenNorm_add_le hp (X - Y) Y; rw [sub_add_cancel] at h; linarith
  have h2 : schattenNorm p Y - schattenNorm p X ≤ schattenNorm p (X - Y) := by
    have h := schattenNorm_add_le hp (Y - X) X; rw [sub_add_cancel] at h
    have hneg : schattenNorm p (Y - X) = schattenNorm p (X - Y) := by
      rw [show Y - X = (-1 : ℝ) • (X - Y) by ext; simp, schattenNorm_smul hp0]; simp
    linarith
  exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (schattenNorm_le_card_rpow_mul_l2_opNorm hp0 (X - Y))

/-- For `1 ≤ p`, `Matrix.schattenNorm p` is `(Fintype.card n) ^ (1 / p)`-Lipschitz with respect to
the Euclidean operator norm. -/
theorem lipschitzWith_schattenNorm {p : ℝ} (hp : 1 ≤ p) :
    LipschitzWith ⟨(Fintype.card n : ℝ) ^ (1 / p),
      Real.rpow_nonneg (Nat.cast_nonneg _) _⟩ (schattenNorm p : Matrix m n ℝ → ℝ) := by
  intro X Y
  let K : ℝ≥0 := ⟨(Fintype.card n : ℝ) ^ (1 / p), Real.rpow_nonneg (Nat.cast_nonneg _) _⟩
  change edist (schattenNorm p X) (schattenNorm p Y) ≤ (K : ℝ≥0∞) * edist X Y
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul K.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (abs_schattenNorm_sub_le hp X Y)

/-- For `1 ≤ p`, `Matrix.schattenNorm p` is continuous on `Matrix m n ℝ`. -/
theorem continuous_schattenNorm {p : ℝ} (hp : 1 ≤ p) :
    Continuous (schattenNorm p : Matrix m n ℝ → ℝ) :=
  (lipschitzWith_schattenNorm hp).continuous

/-- For `p > 0`, the Schatten `p`-norm of the `d × d` identity matrix is
`(Fintype.card d : ℝ) ^ (1 / p)`. -/
theorem schattenNorm_one_eq_card_rpow {d : Type*} [Fintype d] [DecidableEq d] {p : ℝ}
    (hp : 0 < p) :
    schattenNorm p (1 : Matrix d d ℝ) = (Fintype.card d : ℝ) ^ (1 / p) := by
  have _ := hp
  have h1 : PosSemidef (1 : Matrix d d ℝ) := PosSemidef.one
  have hone : (1 : Matrix d d ℝ) = algebraMap ℝ (Matrix d d ℝ) 1 := (map_one _).symm
  have hcfc : cfc (fun x : ℝ ↦ x ^ p) (1 : Matrix d d ℝ) = 1 := by
    conv_lhs => rw [hone]
    rw [cfc_algebraMap, Real.one_rpow, map_one]
  rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef h1, CFC.rpow_eq_cfc_real h1.nonneg,
    hcfc, trace_one, RCLike.re_to_real]

end SchattenBasic

section SmoothedPotential

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Continuous `ℝ`-linear Jordan–Wielandt symmetric block dilation into
`selfAdjoint (Matrix (m ⊕ n) (m ⊕ n) ℝ)`. -/
def blockDilationSA [DecidableEq m] [DecidableEq n] :
    Matrix m n ℝ →L[ℝ] selfAdjoint (Matrix (m ⊕ n) (m ⊕ n) ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ ⟨blockDilation X, (isHermitian_blockDilation X).isSelfAdjoint⟩
      map_add' := fun X Y ↦ Subtype.ext (blockDilation_add X Y)
      map_smul' := fun r X ↦ Subtype.ext (blockDilation_smul r X) }
    1 fun X ↦ by change ‖blockDilation X‖ ≤ 1 * ‖X‖; rw [l2_opNorm_blockDilation, one_mul]

@[simp, grind =]
theorem coe_blockDilationSA [DecidableEq m] [DecidableEq n] (X : Matrix m n ℝ) :
    (blockDilationSA X : Matrix (m ⊕ n) (m ⊕ n) ℝ) = blockDilation X := rfl

section WithDecidableEq

variable [DecidableEq m] [DecidableEq n]

/-- Regularized Schatten-`p` trace potential
`Ψ_{p,ε}(X) = (1 / 2) * Tr(((S(X))^2 + ε^2 I)^(p / 2))` defined via the continuous functional
calculus on the Jordan–Wielandt block dilation `blockDilation X`. -/
def smoothedSchattenPotential (p ε : ℝ) (X : Matrix m n ℝ) : ℝ :=
  (1 / 2 : ℝ) * (cfc (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2)) (blockDilation X)).trace

/-- Definitional unfolding of `Matrix.smoothedSchattenPotential`. -/
theorem smoothedSchattenPotential_def (p ε : ℝ) (X : Matrix m n ℝ) :
    smoothedSchattenPotential p ε X =
      (1 / 2 : ℝ) * (cfc (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2)) (blockDilation X)).trace := rfl

private lemma smoothedSchattenPotential_eq_traceSpectralFun (p ε : ℝ) (X : Matrix m n ℝ) :
    smoothedSchattenPotential p ε X =
      (1 / 2 : ℝ) *
        traceSpectralFun (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2)) (blockDilationSA X) := by
  rw [smoothedSchattenPotential_def, traceSpectralFun_def, coe_blockDilationSA]

private lemma smoothedSchattenPotential_eq_sum_eigenvalues (p ε : ℝ) (X : Matrix m n ℝ) :
    smoothedSchattenPotential p ε X =
      (1 / 2 : ℝ) * ∑ i : m ⊕ n,
        (((isHermitian_blockDilation X).eigenvalues i) ^ 2 + ε ^ 2) ^ (p / 2) := by
  rw [smoothedSchattenPotential_def, (isHermitian_blockDilation X).trace_cfc]; rfl

/-- The regularized Schatten-`p` trace potential is nonnegative for all `p, ε : ℝ`. -/
theorem smoothedSchattenPotential_nonneg (p ε : ℝ) (X : Matrix m n ℝ) :
    0 ≤ smoothedSchattenPotential p ε X := by
  rw [smoothedSchattenPotential_eq_sum_eigenvalues]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)

private lemma trace_abs_rpow_blockDilation {p : ℝ} (hp : 0 < p) (X : Matrix m n ℝ) :
    (1 / 2 : ℝ) * ∑ i : m ⊕ n, |(isHermitian_blockDilation X).eigenvalues i| ^ p =
      schattenNorm p X ^ p := by
  have hf0 : |(0 : ℝ)| ^ p = 0 := by rw [abs_zero, Real.zero_rpow hp.ne']
  have htr := trace_cfc_blockDilation_of_even X (f := fun x : ℝ ↦ |x| ^ p)
    (fun x ↦ by simp) hf0
  rw [(isHermitian_blockDilation X).trace_cfc] at htr
  have hsum : ((toEuclideanLin X).singularValues.sum fun _ s ↦ |s| ^ p) =
      ∑ i : Fin (Fintype.card n), (X.toEuclideanLin.singularValues i) ^ p := by
    rw [← (toEuclideanLin X).sum_fin_singularValues (fun s ↦ |s| ^ p) hf0]
    refine (Fintype.sum_equiv (finCongr finrank_euclideanSpace.symm) _ _ fun i ↦ ?_).symm
    simp [abs_of_nonneg (X.toEuclideanLin.singularValues_nonneg _)]
  have htr' : ∑ i : m ⊕ n, |(isHermitian_blockDilation X).eigenvalues i| ^ p =
      2 * ∑ i : Fin (Fintype.card n), (X.toEuclideanLin.singularValues i) ^ p := by
    simpa [hsum] using htr
  have hnn : 0 ≤ ∑ i : Fin (Fintype.card n), (X.toEuclideanLin.singularValues i) ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (X.toEuclideanLin.singularValues_nonneg i) p
  rw [htr', schattenNorm_def, ← Real.rpow_mul hnn, one_div_mul_cancel hp.ne', Real.rpow_one]
  ring

/-- Monotone lower bound: `schattenNorm p X ^ p ≤ smoothedSchattenPotential p ε X` for `p > 0`. -/
theorem le_smoothedSchattenPotential {p : ℝ} (hp : 0 < p) (ε : ℝ) (X : Matrix m n ℝ) :
    schattenNorm p X ^ p ≤ smoothedSchattenPotential p ε X := by
  rw [← trace_abs_rpow_blockDilation hp X, smoothedSchattenPotential_eq_sum_eigenvalues]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  set lam := (isHermitian_blockDilation X).eigenvalues i
  have hlam : |lam| ^ p = (lam ^ 2) ^ (p / 2) := by
    rw [← sq_abs, ← Real.rpow_natCast |lam| 2, ← Real.rpow_mul (abs_nonneg lam)]
    congr 1; push_cast; ring
  rw [hlam]
  exact Real.rpow_le_rpow (sq_nonneg lam) (by linarith [sq_nonneg ε]) (by positivity)

/-- As `ε → 0`, `smoothedSchattenPotential p ε X` converges to `schattenNorm p X ^ p` (`p > 0`). -/
theorem tendsto_smoothedSchattenPotential {p : ℝ} (hp : 0 < p) (X : Matrix m n ℝ) :
    Tendsto (fun ε : ℝ ↦ smoothedSchattenPotential p ε X) (𝓝 0) (𝓝 (schattenNorm p X ^ p)) := by
  rw [← trace_abs_rpow_blockDilation hp X]
  simp_rw [smoothedSchattenPotential_eq_sum_eigenvalues]
  have hp2 : 0 ≤ p / 2 := by positivity
  have hcont : Continuous (fun ε : ℝ ↦ (1 / 2 : ℝ) * ∑ i : m ⊕ n,
      (((isHermitian_blockDilation X).eigenvalues i) ^ 2 + ε ^ 2) ^ (p / 2)) := by fun_prop
  have hval : (1 / 2 : ℝ) * ∑ i : m ⊕ n,
      (((isHermitian_blockDilation X).eigenvalues i) ^ 2 + (0 : ℝ) ^ 2) ^ (p / 2) =
      (1 / 2 : ℝ) * ∑ i : m ⊕ n, |(isHermitian_blockDilation X).eigenvalues i| ^ p := by
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set lam := (isHermitian_blockDilation X).eigenvalues i
    simp only [zero_pow two_ne_zero, add_zero]
    rw [← sq_abs, ← Real.rpow_natCast |lam| 2, ← Real.rpow_mul (abs_nonneg lam)]
    congr 1; push_cast; ring
  exact hval ▸ hcont.tendsto 0

private lemma smoothedSchattenPotential_le_card_mul {p ε : ℝ} (hp : 0 < p) (hε0 : 0 ≤ ε)
    (X : Matrix m n ℝ) :
    smoothedSchattenPotential p ε X ≤
      (1 / 2 : ℝ) * (Fintype.card (m ⊕ n) : ℝ) * (‖X‖ + ε) ^ p := by
  rw [smoothedSchattenPotential_eq_sum_eigenvalues, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ i : m ⊕ n, (((isHermitian_blockDilation X).eigenvalues i) ^ 2 + ε ^ 2) ^ (p / 2)
      ≤ ∑ _i : m ⊕ n, (‖X‖ + ε) ^ p := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        set hS := isHermitian_blockDilation X
        have hle_norm : |hS.eigenvalues i| ≤ ‖X‖ := by
          rw [← l2_opNorm_blockDilation X, hS.l2_opNorm_eq_norm_eigenvalues]
          simpa [Real.norm_eq_abs] using norm_le_pi_norm hS.eigenvalues i
        have hsq : hS.eigenvalues i ^ 2 + ε ^ 2 ≤ (‖X‖ + ε) ^ 2 := by
          have h1 : hS.eigenvalues i ^ 2 ≤ ‖X‖ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle_norm 2
          nlinarith [norm_nonneg X]
        calc (hS.eigenvalues i ^ 2 + ε ^ 2) ^ (p / 2)
            ≤ ((‖X‖ + ε) ^ 2) ^ (p / 2) := Real.rpow_le_rpow (by positivity) hsq (by positivity)
          _ = (‖X‖ + ε) ^ p := by
              rw [← Real.rpow_natCast (‖X‖ + ε) 2,
                ← Real.rpow_mul (add_nonneg (norm_nonneg X) hε0)]
              congr 1; push_cast; ring
    _ = (Fintype.card (m ⊕ n) : ℝ) * (‖X‖ + ε) ^ p := by simp

end WithDecidableEq

end SmoothedPotential

section ScalarDividedDiff

private lemma hasDerivAt_rpow_sq_add_sq (q : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t ^ 2 + ε ^ 2) ^ (q / 2))
      (q * x * (x ^ 2 + ε ^ 2) ^ ((q - 2) / 2)) x := by
  have hpos : 0 < x ^ 2 + ε ^ 2 := by positivity
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ε ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (ε ^ 2)
  refine (hd.rpow_const (p := q / 2) (Or.inl hpos.ne')).congr_deriv ?_
  rw [show q / 2 - 1 = (q - 2) / 2 by ring]; ring

private lemma hasDerivAt_deriv_rpow_sq_add_sq (q : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ q * t * (t ^ 2 + ε ^ 2) ^ ((q - 2) / 2))
      (q * (x ^ 2 + ε ^ 2) ^ ((q - 4) / 2) * ((q - 1) * x ^ 2 + ε ^ 2)) x := by
  have hpos : 0 < x ^ 2 + ε ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ q * t) q x := by simpa using (hasDerivAt_id x).const_mul q
  have h2 := hasDerivAt_rpow_sq_add_sq (q - 2) hε x
  rw [show q - 2 - 2 = q - 4 by ring] at h2
  refine (h1.mul h2).congr_deriv ?_
  have hsplit : (x ^ 2 + ε ^ 2) ^ ((q - 2) / 2) =
      (x ^ 2 + ε ^ 2) * (x ^ 2 + ε ^ 2) ^ ((q - 4) / 2) := by
    rw [show (q - 2) / 2 = 1 + (q - 4) / 2 by ring, Real.rpow_add hpos, Real.rpow_one]
  rw [hsplit]; ring

private lemma contDiff_rpow_sq_add_sq (q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (q / 2)) :=
  ((contDiff_id.pow 2).add contDiff_const).rpow_const_of_ne fun _ ↦ by positivity

private lemma deriv_rpow_sq_add_sq_eq (q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    deriv (fun t : ℝ ↦ (t ^ 2 + ε ^ 2) ^ (q / 2)) =
      fun x : ℝ ↦ q * x * (x ^ 2 + ε ^ 2) ^ ((q - 2) / 2) :=
  funext fun x ↦ (hasDerivAt_rpow_sq_add_sq q hε x).deriv

private lemma deriv2_rpow_sq_add_sq_eq (q : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    deriv (deriv (fun t : ℝ ↦ (t ^ 2 + ε ^ 2) ^ (q / 2))) x =
      q * (x ^ 2 + ε ^ 2) ^ ((q - 4) / 2) * ((q - 1) * x ^ 2 + ε ^ 2) := by
  rw [deriv_rpow_sq_add_sq_eq q hε]; exact (hasDerivAt_deriv_rpow_sq_add_sq q hε x).deriv

private lemma continuous_deriv2_rpow_sq_add_sq (q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun x : ℝ ↦ q * (x ^ 2 + ε ^ 2) ^ ((q - 4) / 2) * ((q - 1) * x ^ 2 + ε ^ 2)) :=
  (continuous_const.mul ((contDiff_rpow_sq_add_sq (q - 4) hε).continuous)).mul
    ((continuous_const.mul (continuous_pow 2)).add continuous_const)

private lemma dslope_deriv_rpow_sq_add_sq_eq_integral (q : ℝ) {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    dslope (deriv (fun t : ℝ ↦ (t ^ 2 + ε ^ 2) ^ (q / 2))) a b =
      ∫ t in (0 : ℝ)..1,
        q * (((1 - t) * a + t * b) ^ 2 + ε ^ 2) ^ ((q - 4) / 2) *
          ((q - 1) * ((1 - t) * a + t * b) ^ 2 + ε ^ 2) := by
  rw [deriv_rpow_sq_add_sq_eq q hε]
  set f1 : ℝ → ℝ := fun x ↦ q * x * (x ^ 2 + ε ^ 2) ^ ((q - 2) / 2)
  set f2 : ℝ → ℝ := fun x ↦ q * (x ^ 2 + ε ^ 2) ^ ((q - 4) / 2) * ((q - 1) * x ^ 2 + ε ^ 2)
  have hf2_cont : Continuous f2 := continuous_deriv2_rpow_sq_add_sq q hε
  simp_rw [show ∀ t : ℝ, (1 - t) * a + t * b = a + t * (b - a) by intro; ring]
  have hftc := intervalIntegral.integral_unitInterval_deriv_eq_sub
    (hf2_cont.comp (by fun_prop)).continuousOn
    (fun t _ ↦ hasDerivAt_deriv_rpow_sq_add_sq q hε (a + t * (b - a)))
  simp only [smul_eq_mul, add_sub_cancel] at hftc
  rcases eq_or_ne b a with rfl | hne
  · simp [dslope_same, (hasDerivAt_deriv_rpow_sq_add_sq q hε b).deriv, f1]
  · rw [dslope_of_ne f1 hne, slope_def_field, div_eq_iff (sub_ne_zero.mpr hne)]
    simpa only [mul_comm, f1, f2] using hftc.symm

/-- Nonnegativity of the first divided difference of `deriv (x ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))` for
`p ≥ 2` and `ε > 0`. -/
theorem dslope_deriv_rpow_sq_add_sq_nonneg {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (a b : ℝ) :
    0 ≤ dslope (deriv (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))) a b := by
  rw [dslope_deriv_rpow_sq_add_sq_eq_integral p hε a b]
  refine intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ ?_
  have hp1 : 0 ≤ p - 1 := by linarith
  positivity

private lemma mul_rpow_sq_add_sq_le_of_lt {p ε a b : ℝ} (hp2 : 2 ≤ p) (hp3 : p ≤ 3)
    (hε : 0 < ε) (hab : b < a) :
    b * (a ^ 2 + ε ^ 2) ^ ((p - 2) / 2) ≤ a * (b ^ 2 + ε ^ 2) ^ ((p - 2) / 2) := by
  have _ := hp2
  have hga : 0 < (a ^ 2 + ε ^ 2) ^ ((p - 2) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hgb : 0 < (b ^ 2 + ε ^ 2) ^ ((p - 2) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hpos_case : ∀ {u v : ℝ}, 0 < u → u < v →
      u * (v ^ 2 + ε ^ 2) ^ ((p - 2) / 2) ≤ v * (u ^ 2 + ε ^ 2) ^ ((p - 2) / 2) := by
    intro u v hu huv
    have hv : 0 < v := hu.trans huv
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    have hsq_pow : ∀ z : ℝ, (((z ^ 2 + ε ^ 2) ^ ((p - 2) / 2)) ^ 2) =
        (z ^ 2 + ε ^ 2) ^ (p - 2) := fun z ↦ by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rw [mul_pow, mul_pow, hsq_pow v, hsq_pow u]
    have huv2 : u ^ 2 < v ^ 2 := pow_lt_pow_left₀ huv hu.le two_ne_zero
    have hrat_le : (u ^ 2 + ε ^ 2) / (v ^ 2 + ε ^ 2) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    have hrat_pos : 0 < (u ^ 2 + ε ^ 2) / (v ^ 2 + ε ^ 2) := by positivity
    have h1 : u ^ 2 / v ^ 2 ≤ (u ^ 2 + ε ^ 2) / (v ^ 2 + ε ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hε]
    have h2 : (u ^ 2 + ε ^ 2) / (v ^ 2 + ε ^ 2) ≤
        ((u ^ 2 + ε ^ 2) / (v ^ 2 + ε ^ 2)) ^ (p - 2) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hrat_pos hrat_le (by linarith : p - 2 ≤ 1)
    have h3 : u ^ 2 / v ^ 2 ≤ (u ^ 2 + ε ^ 2) ^ (p - 2) / (v ^ 2 + ε ^ 2) ^ (p - 2) :=
      (h1.trans h2).trans_eq (Real.div_rpow (by positivity) (by positivity) (p - 2))
    have h4 := (div_le_div_iff₀ (show 0 < v ^ 2 by positivity)
      (show 0 < (v ^ 2 + ε ^ 2) ^ (p - 2) by positivity)).mp h3
    linarith
  rcases le_or_gt b 0 with hb0 | hb_pos
  · rcases le_or_gt 0 a with ha0 | ha_neg
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hb0 hga.le) (mul_nonneg ha0 hgb.le)
    · have h := hpos_case (neg_pos.mpr ha_neg) (neg_lt_neg hab)
      simp only [even_two.neg_pow] at h; linarith
  · exact hpos_case hb_pos hab

/-- **Universal scalar first divided-difference bound** for `f_{p,ε}(x) = (x ^ 2 + ε ^ 2) ^ (p / 2)`
(`p ≥ 2`, `ε > 0`):
`dslope (deriv f_{p,ε}) a b ≤ (p * max (p - 1) 2 / 2) * (g a + g b)`
where `g(x) = (x ^ 2 + ε ^ 2) ^ ((p - 2) / 2)`. -/
theorem dslope_deriv_rpow_sq_add_sq_le {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (a b : ℝ) :
    dslope (deriv (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))) a b ≤
      p * max (p - 1) 2 *
        ((a ^ 2 + ε ^ 2) ^ ((p - 2) / 2) + (b ^ 2 + ε ^ 2) ^ ((p - 2) / 2)) / 2 := by
  set g : ℝ → ℝ := fun x ↦ (x ^ 2 + ε ^ 2) ^ ((p - 2) / 2)
  have hf2_le : ∀ x : ℝ,
      p * (x ^ 2 + ε ^ 2) ^ ((p - 4) / 2) * ((p - 1) * x ^ 2 + ε ^ 2) ≤
        p * (p - 1) * g x := fun x ↦ by
    have hpos : 0 < x ^ 2 + ε ^ 2 := by positivity
    have hle : (p - 1) * x ^ 2 + ε ^ 2 ≤ (p - 1) * (x ^ 2 + ε ^ 2) := by
      nlinarith [sq_nonneg ε]
    calc p * (x ^ 2 + ε ^ 2) ^ ((p - 4) / 2) * ((p - 1) * x ^ 2 + ε ^ 2)
        ≤ p * (x ^ 2 + ε ^ 2) ^ ((p - 4) / 2) * ((p - 1) * (x ^ 2 + ε ^ 2)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = p * (p - 1) * ((x ^ 2 + ε ^ 2) ^ ((p - 4) / 2) * (x ^ 2 + ε ^ 2) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = p * (p - 1) * g x := by
          rw [← Real.rpow_add hpos]; congr 2; ring
  rcases le_or_gt 3 p with hp3 | hp3
  · rw [max_eq_left (by linarith : 2 ≤ p - 1),
      dslope_deriv_rpow_sq_add_sq_eq_integral p hε a b]
    have hg_c2 : ContDiff ℝ 2 g := contDiff_rpow_sq_add_sq (p - 2) hε
    have hg_conv : ConvexOn ℝ Set.univ g := by
      refine convexOn_of_deriv2_nonneg convex_univ hg_c2.continuous.continuousOn
        (fun x _ ↦
          ((hasDerivAt_rpow_sq_add_sq (p - 2) hε x).differentiableAt).differentiableWithinAt)
        (fun x _ ↦ by
          rw [deriv_rpow_sq_add_sq_eq (p - 2) hε]
          exact ((hasDerivAt_deriv_rpow_sq_add_sq
            (p - 2) hε x).differentiableAt).differentiableWithinAt)
        fun x _ ↦ ?_
      rw [Function.iterate_succ_apply', Function.iterate_one,
        deriv2_rpow_sq_add_sq_eq (p - 2) hε x, show p - 2 - 1 = p - 3 by ring]
      have hp2' : 0 ≤ p - 2 := by linarith
      have hp3' : 0 ≤ p - 3 := by linarith
      positivity
    have hint1 : IntervalIntegrable
        (fun t : ℝ ↦ p * (((1 - t) * a + t * b) ^ 2 + ε ^ 2) ^ ((p - 4) / 2) *
          ((p - 1) * ((1 - t) * a + t * b) ^ 2 + ε ^ 2)) volume 0 1 :=
      ((continuous_deriv2_rpow_sq_add_sq p hε).comp (by fun_prop)).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable
        (fun t : ℝ ↦ p * (p - 1) * ((1 - t) * g a + t * g b)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    refine (intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun t ht ↦ ?_).trans_eq ?_
    · refine (hf2_le ((1 - t) * a + t * b)).trans (mul_le_mul_of_nonneg_left ?_ (by nlinarith))
      simpa only [smul_eq_mul] using hg_conv.2 (mem_univ a) (mem_univ b)
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
    · have hlin : (fun u : ℝ ↦ p * (p - 1) * ((1 - u) * g a + u * g b)) =
          fun u ↦ p * (p - 1) * g a + p * (p - 1) * (g b - g a) * u := by ext u; ring
      rw [hlin, intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
      simp only [sub_zero, smul_eq_mul]
      ring
  · rw [max_eq_right (by linarith : p - 1 ≤ 2),
      show p * 2 * (g a + g b) / 2 = p * (g a + g b) by ring]
    rcases lt_trichotomy b a with hlt | rfl | hgt
    · rw [deriv_rpow_sq_add_sq_eq p hε, dslope_of_ne _ hlt.ne, slope_comm, slope_def_field,
        div_le_iff₀ (sub_pos.mpr hlt)]
      have hmul := mul_rpow_sq_add_sq_le_of_lt hp hp3.le hε hlt
      dsimp only [g] at *; nlinarith
    · rw [dslope_same, deriv2_rpow_sq_add_sq_eq p hε b]
      have hp0 : 0 ≤ p := by linarith
      have hgb : 0 ≤ g b := Real.rpow_nonneg (by positivity) _
      calc p * (b ^ 2 + ε ^ 2) ^ ((p - 4) / 2) * ((p - 1) * b ^ 2 + ε ^ 2)
          ≤ p * (p - 1) * g b := hf2_le b
        _ ≤ p * 2 * g b :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hp0) hgb
        _ = p * (g b + g b) := by ring
    · rw [deriv_rpow_sq_add_sq_eq p hε, dslope_of_ne _ hgt.ne', slope_def_field,
        div_le_iff₀ (sub_pos.mpr hgt)]
      have hmul := mul_rpow_sq_add_sq_le_of_lt hp hp3.le hε hgt
      dsimp only [g] at *; nlinarith

end ScalarDividedDiff

section PotentialDerivatives

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Continuous linear gradient functional `D ↦ (1 / 2) * D Φ_{f_{p,ε}}(S(X))(S(D))` of
`Matrix.smoothedSchattenPotential p ε` at `X`. -/
def smoothedSchattenGradCLM [DecidableEq m] [DecidableEq n] (p ε : ℝ) (X : Matrix m n ℝ) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  (1 / 2 : ℝ) •
    (traceSpectralGradCLM (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))
      (blockDilationSA X)).comp blockDilationSA

/-- Evaluation of `Matrix.smoothedSchattenGradCLM`. -/
@[simp, grind =]
theorem smoothedSchattenGradCLM_apply [DecidableEq m] [DecidableEq n] (p ε : ℝ)
    (X D : Matrix m n ℝ) :
    smoothedSchattenGradCLM p ε X D =
      (1 / 2 : ℝ) *
        (cfc (deriv (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2)))
          (blockDilation X) * blockDilation D).trace := by
  change (1 / 2 : ℝ) * traceSpectralGradCLM _ (blockDilationSA X) (blockDilationSA D) = _
  rw [traceSpectralGradCLM_apply, coe_blockDilationSA, coe_blockDilationSA]

section WithDecidableEq

variable [DecidableEq m] [DecidableEq n]

/-- For `ε > 0`, `X ↦ smoothedSchattenGradCLM p ε X` is continuous into the operator-norm dual
`Matrix m n ℝ →L[ℝ] ℝ`. -/
theorem continuous_smoothedSchattenGradCLM (p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (smoothedSchattenGradCLM p ε : Matrix m n ℝ → Matrix m n ℝ →L[ℝ] ℝ) := by
  let : NormedAlgebra ℝ (Matrix (m ⊕ n) (m ⊕ n) ℝ) := Matrix.l2OpNormedAlgebraReal
  have hdiff : Differentiable ℝ
      (traceSpectralGradCLM (ι := m ⊕ n) (𝕜 := ℝ)
        (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))) :=
    fun A ↦ (hasFDerivAt_traceSpectralGradCLM (contDiff_rpow_sq_add_sq p hε) A).differentiableAt
  have hcomp : Continuous fun X : Matrix m n ℝ ↦
      (traceSpectralGradCLM (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))
        (blockDilationSA X)).comp (blockDilationSA (m := m) (n := n)) :=
    ((ContinuousLinearMap.compL ℝ (Matrix m n ℝ)
      (selfAdjoint (Matrix (m ⊕ n) (m ⊕ n) ℝ)) ℝ).flip blockDilationSA).continuous.comp
      (hdiff.continuous.comp blockDilationSA.continuous)
  exact (continuous_const (y := (1 / 2 : ℝ))).smul hcomp

/-- For `ε > 0`, `Matrix.smoothedSchattenPotential p ε` is continuous on `Matrix m n ℝ`. -/
theorem continuous_smoothedSchattenPotential (p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (smoothedSchattenPotential p ε : Matrix m n ℝ → ℝ) := by
  let : NormedAlgebra ℝ (Matrix (m ⊕ n) (m ⊕ n) ℝ) := Matrix.l2OpNormedAlgebraReal
  have hf : Differentiable ℝ (traceSpectralFun (ι := m ⊕ n) (𝕜 := ℝ)
      (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))) :=
    fun A ↦ (hasFDerivAt_traceSpectralFun
      ((contDiff_rpow_sq_add_sq p hε).of_le (by norm_num)) A).differentiableAt
  have hcont : Continuous (fun X : Matrix m n ℝ ↦
      (1 / 2 : ℝ) * traceSpectralFun (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))
        (blockDilationSA X)) :=
    (continuous_const (y := (1 / 2 : ℝ))).mul (hf.continuous.comp blockDilationSA.continuous)
  exact hcont.congr fun X ↦ (smoothedSchattenPotential_eq_traceSpectralFun p ε X).symm

/-- First and second directional derivatives of `t ↦ smoothedSchattenPotential p ε (X + t • D)` for
`ε > 0`. -/
theorem hasDerivAt_smoothedSchattenPotential_line (p : ℝ) {ε : ℝ} (hε : 0 < ε)
    (X D : Matrix m n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ smoothedSchattenPotential p ε (X + s • D))
      (smoothedSchattenGradCLM p ε (X + t • D) D) t ∧
    HasDerivAt (fun s : ℝ ↦ smoothedSchattenGradCLM p ε (X + s • D) D)
      ((1 / 2 : ℝ) * traceSpectralHessianCLM (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))
        (blockDilationSA (X + t • D)) (blockDilationSA D) (blockDilationSA D)) t := by
  let : NormedAlgebra ℝ (Matrix (m ⊕ n) (m ⊕ n) ℝ) := Matrix.l2OpNormedAlgebraReal
  have hline : HasDerivAt (fun s : ℝ ↦ X + s • D) D t := by
    simpa using ((hasDerivAt_id t).smul_const D).const_add X
  have hdil : HasDerivAt (fun s : ℝ ↦ blockDilationSA (X + s • D)) (blockDilationSA D) t :=
    blockDilationSA.hasFDerivAt.comp_hasDerivAt t hline
  have hf2 := contDiff_rpow_sq_add_sq p hε
  have hd1 := ((hasFDerivAt_traceSpectralFun (hf2.of_le (by norm_num))
    (blockDilationSA (X + t • D))).comp_hasDerivAt t hdil).const_mul (1 / 2 : ℝ)
  have hd1' : HasDerivAt (fun s : ℝ ↦ smoothedSchattenPotential p ε (X + s • D))
      (smoothedSchattenGradCLM p ε (X + t • D) D) t :=
    hd1.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ smoothedSchattenPotential_eq_traceSpectralFun p ε (X + s • D))
  have hd2 := (((hasFDerivAt_traceSpectralGradCLM hf2
    (blockDilationSA (X + t • D))).comp_hasDerivAt t hdil).clm_apply
    (hasDerivAt_const t (blockDilationSA D))).const_mul (1 / 2 : ℝ)
  have hd2' : HasDerivAt (fun s : ℝ ↦ smoothedSchattenGradCLM p ε (X + s • D) D)
      ((1 / 2 : ℝ) * traceSpectralHessianCLM (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))
        (blockDilationSA (X + t • D)) (blockDilationSA D) (blockDilationSA D)) t :=
    (hd2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp only [Function.comp_apply, map_zero, add_zero])
  exact ⟨hd1', hd2'⟩

/-- Nonnegativity of the second directional derivative of `smoothedSchattenPotential p ε` (`p ≥ 2`,
`ε > 0`). -/
theorem smoothedSchattenHessian_line_nonneg {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (X D : Matrix m n ℝ) :
    0 ≤ (1 / 2 : ℝ) * traceSpectralHessianCLM (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))
      (blockDilationSA X) (blockDilationSA D) (blockDilationSA D) := by
  refine mul_nonneg (by positivity) ?_
  simpa only [RCLike.re_to_real] using re_traceSpectralHessianCLM_self_nonneg
    (f := fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2)) (A := blockDilationSA X)
    (fun _ _ ↦ dslope_deriv_rpow_sq_add_sq_nonneg hp hε _ _) (blockDilationSA D)

private lemma abs_smoothedSchattenGradCLM_le {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (X D : Matrix m n ℝ) :
    |smoothedSchattenGradCLM p ε X D| ≤
      (1 / 2 : ℝ) * (Fintype.card (m ⊕ n) : ℝ) * p * (‖X‖ + ε) ^ (p - 1) * ‖D‖ := by
  let : NormedAlgebra ℝ (Matrix (m ⊕ n) (m ⊕ n) ℝ) := Matrix.l2OpNormedAlgebraReal
  have hp0 : 0 < p := by linarith
  have hp2 : 0 ≤ (p - 2) / 2 := by linarith
  rw [smoothedSchattenGradCLM_apply, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  set G := cfc (deriv (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))) (blockDilation X)
  have htr : |(G * blockDilation D).trace| ≤
      (Fintype.card (m ⊕ n) : ℝ) * ‖G‖ * ‖D‖ := by
    have h1 := norm_trace_le_card_mul_l2_opNorm (G * blockDilation D)
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_; rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact (norm_mul_le G (blockDilation D)).trans_eq (by rw [l2_opNorm_blockDilation])
  have hG : ‖G‖ ≤ p * (‖X‖ + ε) ^ (p - 1) := by
    refine norm_cfc_le (by positivity) fun lam hlam ↦ ?_
    set hS := isHermitian_blockDilation X
    rw [hS.spectrum_real_eq_range_eigenvalues] at hlam; obtain ⟨i, rfl⟩ := hlam
    have hle_norm : |hS.eigenvalues i| ≤ ‖X‖ := by
      rw [← l2_opNorm_blockDilation X, hS.l2_opNorm_eq_norm_eigenvalues]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm hS.eigenvalues i
    have hle_add : |hS.eigenvalues i| ≤ ‖X‖ + ε := by linarith
    have hsq : hS.eigenvalues i ^ 2 + ε ^ 2 ≤ (‖X‖ + ε) ^ 2 := by
      have h1 : hS.eigenvalues i ^ 2 ≤ ‖X‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle_norm 2
      nlinarith [norm_nonneg X]
    rw [Real.norm_eq_abs, deriv_rpow_sq_add_sq_eq p hε, abs_mul, abs_mul, abs_of_pos hp0,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have hterm_le : |hS.eigenvalues i| * (hS.eigenvalues i ^ 2 + ε ^ 2) ^ ((p - 2) / 2) ≤
        (‖X‖ + ε) * ((‖X‖ + ε) ^ 2) ^ ((p - 2) / 2) :=
      mul_le_mul hle_add (Real.rpow_le_rpow (by positivity) hsq hp2)
        (Real.rpow_nonneg (by positivity) _) (by positivity)
    have hpow_eq : (‖X‖ + ε) * ((‖X‖ + ε) ^ 2) ^ ((p - 2) / 2) = (‖X‖ + ε) ^ (p - 1) := by
      have hpos : 0 < ‖X‖ + ε := by positivity
      calc (‖X‖ + ε) * ((‖X‖ + ε) ^ 2) ^ ((p - 2) / 2)
          = (‖X‖ + ε) ^ (1 : ℝ) * (‖X‖ + ε) ^ (p - 2) := by
            rw [Real.rpow_one, ← Real.rpow_natCast (‖X‖ + ε) 2, ← Real.rpow_mul hpos.le]
            congr 2; push_cast; ring
        _ = (‖X‖ + ε) ^ (p - 1) := by rw [← Real.rpow_add hpos]; congr 1; ring
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hterm_le.trans_eq hpow_eq) hp0.le
  calc (1 / 2 : ℝ) * |(G * blockDilation D).trace|
      ≤ (1 / 2 : ℝ) * ((Fintype.card (m ⊕ n) : ℝ) * ‖G‖ * ‖D‖) := by gcongr
    _ ≤ (1 / 2 : ℝ) * ((Fintype.card (m ⊕ n) : ℝ) * (p * (‖X‖ + ε) ^ (p - 1)) * ‖D‖) := by gcongr
    _ = _ := by ring

private lemma smoothedSchattenHessian_line_le_card_mul {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (X D : Matrix m n ℝ) :
    (1 / 2 : ℝ) * traceSpectralHessianCLM (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))
        (blockDilationSA X) (blockDilationSA D) (blockDilationSA D) ≤
      (1 / 2 : ℝ) * (Fintype.card (m ⊕ n) : ℝ) * (p * max (p - 1) 2) *
        (‖X‖ + ε) ^ (p - 2) * ‖D‖ ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hcp : 0 ≤ p * max (p - 1) 2 := by positivity
  set g : ℝ → ℝ := fun x ↦ p * max (p - 1) 2 * (x ^ 2 + ε ^ 2) ^ ((p - 2) / 2)
  have hle := re_traceSpectralHessianCLM_self_le_l2_opNorm_sq_mul
    (f := fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2)) (g := g) (A := blockDilationSA X)
    (fun i j ↦ by simpa only [g, ← mul_add] using dslope_deriv_rpow_sq_add_sq_le hp hε _ _)
    (fun i ↦ by dsimp only [g]; positivity) (blockDilationSA D)
  simp only [RCLike.re_to_real, coe_blockDilationSA, l2_opNorm_blockDilation] at hle
  set hS := isHermitian_iff_isSelfAdjoint.mpr (blockDilationSA X).2
  have hsum_le : ∑ i : m ⊕ n, g (hS.eigenvalues i) ≤
      (Fintype.card (m ⊕ n) : ℝ) * (p * max (p - 1) 2) * (‖X‖ + ε) ^ (p - 2) := by
    calc ∑ i : m ⊕ n, g (hS.eigenvalues i)
        ≤ ∑ _i : m ⊕ n, (p * max (p - 1) 2) * (‖X‖ + ε) ^ (p - 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          dsimp only [g]; refine mul_le_mul_of_nonneg_left ?_ hcp
          have hle_norm : |hS.eigenvalues i| ≤ ‖X‖ := by
            have h1 : |hS.eigenvalues i| ≤ ‖(blockDilationSA X : Matrix (m ⊕ n) (m ⊕ n) ℝ)‖ := by
              rw [hS.l2_opNorm_eq_norm_eigenvalues]
              simpa [Real.norm_eq_abs] using norm_le_pi_norm hS.eigenvalues i
            simpa only [coe_blockDilationSA, l2_opNorm_blockDilation] using h1
          have hsq : hS.eigenvalues i ^ 2 + ε ^ 2 ≤ (‖X‖ + ε) ^ 2 := by
            have h1 : hS.eigenvalues i ^ 2 ≤ ‖X‖ ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle_norm 2
            nlinarith [norm_nonneg X]
          calc (hS.eigenvalues i ^ 2 + ε ^ 2) ^ ((p - 2) / 2)
              ≤ ((‖X‖ + ε) ^ 2) ^ ((p - 2) / 2) :=
                Real.rpow_le_rpow (by positivity) hsq (by linarith)
            _ = (‖X‖ + ε) ^ (p - 2) := by
                rw [← Real.rpow_natCast (‖X‖ + ε) 2, ← Real.rpow_mul (by positivity)]
                congr 1; push_cast; ring
      _ = _ := by simp [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans <|
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _))
      (by positivity)).trans_eq (by ring)

/-- **Schatten–Hölder second-derivative upper bound** for `Matrix.smoothedSchattenPotential`: for
`p > 2` and `ε > 0`, `(1 / 2) * D²Φ_{f_{p,ε}}(S(X))(S(D), S(D))` is bounded by
`p * max (p - 1) 2 * Ψ_{p,ε}(X)^((p - 2) / p) * ‖D‖_{S_p}^2`. -/
theorem smoothedSchattenHessian_line_le {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε)
    (X D : Matrix m n ℝ) :
    (1 / 2 : ℝ) * traceSpectralHessianCLM (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))
        (blockDilationSA X) (blockDilationSA D) (blockDilationSA D) ≤
      p * max (p - 1) 2 * smoothedSchattenPotential p ε X ^ ((p - 2) / p) *
        schattenNorm p D ^ 2 := by
  let _ : NormedAlgebra ℝ (Matrix (m ⊕ n) (m ⊕ n) ℝ) := Matrix.l2OpNormedAlgebraReal
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hcp : 0 ≤ p * max (p - 1) 2 := by positivity
  set g₀ : ℝ → ℝ := fun x ↦ (x ^ 2 + ε ^ 2) ^ ((p - 2) / 2)
  set A : Matrix (m ⊕ n) (m ⊕ n) ℝ := blockDilation X
  set H : Matrix (m ⊕ n) (m ⊕ n) ℝ := blockDilation D
  have hA_sa : IsSelfAdjoint A := (isHermitian_blockDilation X).isSelfAdjoint
  have hH_herm : H.IsHermitian := isHermitian_blockDilation D
  have hstep1 : traceSpectralHessianCLM (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))
      (blockDilationSA X) (blockDilationSA D) (blockDilationSA D) ≤
      p * max (p - 1) 2 * (cfc g₀ A * H ^ 2).trace := by
    have h := re_traceSpectralHessianCLM_self_le_trace_cfc_mul_sq
      (f := fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))
      (g := fun x ↦ p * max (p - 1) 2 * g₀ x) (A := blockDilationSA X)
      (fun i j ↦ by simpa only [← mul_add] using dslope_deriv_rpow_sq_add_sq_le hp.le hε _ _)
      (blockDilationSA D)
    simp only [RCLike.re_to_real] at h
    refine h.trans_eq ?_
    change (cfc (fun x ↦ p * max (p - 1) 2 * g₀ x) A * H ^ 2).trace = _
    rw [cfc_const_mul (p * max (p - 1) 2) g₀ A (A.finite_real_spectrum.continuousOn _),
      smul_mul_assoc, trace_smul, smul_eq_mul]
  set r : ℝ := p / (p - 2)
  set s : ℝ := p / 2
  have hr : 0 < r := by positivity
  have hs : 0 < s := by positivity
  have hrs : 1 / 1 = 1 / r + 1 / s := by simp only [r, s]; field_simp [hp0.ne', hp2.ne']; ring
  have htr_le : (cfc g₀ A * H ^ 2).trace ≤
      schattenNorm r (cfc g₀ A) * schattenNorm s (H ^ 2) :=
    (le_abs_self _).trans <| Real.norm_eq_abs _ ▸
      (norm_trace_le_schattenNorm_one _).trans (schattenNorm_mul_le hr hs one_pos hrs _ _)
  have hfac1 : schattenNorm r (cfc g₀ A) =
      (2 * smoothedSchattenPotential p ε X) ^ ((p - 2) / p) := by
    have hpsd : (cfc g₀ A).PosSemidef := posSemidef_cfc_of_nonneg fun x _ ↦ by
      dsimp only [g₀]; positivity
    rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hpsd,
      CFC.rpow_eq_cfc_real hpsd.nonneg,
      RCLike.re_to_real, ← cfc_comp' (fun y : ℝ ↦ y ^ r) g₀ A
        (((A.finite_real_spectrum.image _).continuousOn _))
        (A.finite_real_spectrum.continuousOn _) hA_sa]
    have hcongr : cfc (fun x : ℝ ↦ g₀ x ^ r) A =
        cfc (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2)) A :=
      cfc_congr fun x _ ↦ by
        dsimp only [g₀]
        rw [← Real.rpow_mul (by positivity)]; congr 1; simp only [r]; field_simp [hp2.ne']
    rw [hcongr, show 1 / r = (p - 2) / p by simp only [r]; field_simp [hp0.ne', hp2.ne']]
    congr 1; rw [smoothedSchattenPotential_def]; ring
  have hfac2 : schattenNorm s (H ^ 2) = (2 : ℝ) ^ (2 / p) * schattenNorm p D ^ 2 := by
    have hH2_eq : H ^ 2 = Hᴴ * H := by rw [sq, hH_herm.eq]
    have hpsd : (H ^ 2).PosSemidef := hH2_eq ▸ posSemidef_conjTranspose_mul_self H
    rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hpsd,
      CFC.rpow_eq_cfc_real hpsd.nonneg,
      RCLike.re_to_real,
      ← cfc_comp_pow (fun y : ℝ ↦ y ^ s) 2 H
        (((H.finite_real_spectrum.image _).continuousOn _)) hH_herm.isSelfAdjoint]
    have hcongr : cfc (fun x : ℝ ↦ (x ^ 2) ^ s) H = cfc (fun x : ℝ ↦ |x| ^ p) H :=
      cfc_congr fun x _ ↦ by
        rw [← sq_abs, ← Real.rpow_natCast |x| 2, ← Real.rpow_mul (abs_nonneg x)]
        congr 1; simp only [s]; push_cast; field_simp
    have htr_abs : (cfc (fun x : ℝ ↦ |x| ^ p) H).trace = 2 * schattenNorm p D ^ p := by
      dsimp only [H]
      rw [(isHermitian_blockDilation D).trace_cfc]
      have hsub := trace_abs_rpow_blockDilation hp0 D
      have hcast : ∀ x : ℝ, (algebraMap ℝ ℝ) x = x := fun _ ↦ rfl
      simp_rw [hcast]
      linarith
    rw [hcongr, htr_abs, show 1 / s = 2 / p by simp only [s]; field_simp [hp0.ne'],
      Real.mul_rpow two_pos.le (Real.rpow_nonneg (schattenNorm_nonneg p D) p),
      ← Real.rpow_mul (schattenNorm_nonneg p D),
      show p * (2 / p) = (2 : ℕ) by field_simp [hp0.ne']; norm_cast, Real.rpow_natCast]
  calc (1 / 2 : ℝ) * traceSpectralHessianCLM _ (blockDilationSA X)
          (blockDilationSA D) (blockDilationSA D)
      ≤ (1 / 2 : ℝ) * (p * max (p - 1) 2 *
          (schattenNorm r (cfc g₀ A) * schattenNorm s (H ^ 2))) := by
        gcongr; exact hstep1.trans (mul_le_mul_of_nonneg_left htr_le hcp)
    _ = (1 / 2 : ℝ) * p * max (p - 1) 2 *
          ((2 * smoothedSchattenPotential p ε X) ^ ((p - 2) / p) *
            ((2 : ℝ) ^ (2 / p) * schattenNorm p D ^ 2)) := by rw [hfac1, hfac2]; ring
    _ = p * max (p - 1) 2 *
          ((1 / 2 : ℝ) * ((2 : ℝ) ^ ((p - 2) / p) * (2 : ℝ) ^ (2 / p))) *
          smoothedSchattenPotential p ε X ^ ((p - 2) / p) * schattenNorm p D ^ 2 := by
        rw [Real.mul_rpow two_pos.le (smoothedSchattenPotential_nonneg p ε X)]; ring
    _ = p * max (p - 1) 2 * smoothedSchattenPotential p ε X ^ ((p - 2) / p) *
          schattenNorm p D ^ 2 := by
        rw [← Real.rpow_add two_pos,
          show (p - 2) / p + 2 / p = 1 by field_simp [hp0.ne']; ring, Real.rpow_one]; ring

end WithDecidableEq

end PotentialDerivatives

end Matrix

/-! ### 2. Martingale-Difference Schatten-`p` Smoothness Inequalities -/

namespace ProbabilityTheory

section SchattenSmoothness

private lemma integrable_rpow_of_memLp_real {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ |f ω| ^ p) P := by
  simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using
    hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

private lemma memLp_of_integrable_rpow_real {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hfm : AEStronglyMeasurable f P)
    (hf : Integrable (fun ω ↦ |f ω| ^ p) P) :
    MemLp f (ENNReal.ofReal p) P := by
  rw [← integrable_norm_rpow_iff hfm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
  simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using hf

private lemma integrable_schattenNorm_rpow {Ω m_idx n_idx : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype m_idx] [Fintype n_idx] [DecidableEq n_idx]
    {Y : Ω → Matrix m_idx n_idx ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hY : MemLp Y (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ Matrix.schattenNorm p (Y ω) ^ p) P := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmeas : AEStronglyMeasurable (fun ω ↦ Matrix.schattenNorm p (Y ω) ^ p) P :=
    (((Matrix.continuous_schattenNorm hp).rpow_const
      fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable hY.aestronglyMeasurable)
  have hdom : Integrable (fun ω ↦ (Fintype.card n_idx : ℝ) * ‖Y ω‖ ^ p) P :=
    ((integrable_rpow_of_memLp_real hp0 hY.norm).const_mul (Fintype.card n_idx : ℝ)).congr
      (ae_of_all P fun ω ↦ by simp [abs_of_nonneg (norm_nonneg (Y ω))])
  refine hdom.mono' hmeas (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Matrix.schattenNorm_nonneg p _) p)]
  calc Matrix.schattenNorm p (Y ω) ^ p
      ≤ ((Fintype.card n_idx : ℝ) ^ (1 / p) * ‖Y ω‖) ^ p :=
        Real.rpow_le_rpow (Matrix.schattenNorm_nonneg p _)
          (Matrix.schattenNorm_le_card_rpow_mul_l2_opNorm hp0 (Y ω)) hp0.le
    _ = (Fintype.card n_idx : ℝ) * ‖Y ω‖ ^ p := by
        rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (norm_nonneg _)]
        rcases eq_or_lt_of_le (Nat.cast_nonneg (Fintype.card n_idx) : (0 : ℝ) ≤ _) with h0 | hpos
        · rw [← h0, Real.zero_rpow (one_div_pos.mpr hp0).ne', Real.zero_rpow hp0.ne']
        · rw [← Real.rpow_mul hpos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]

private def matrixEntryCLM {m_idx n_idx : Type*} [Fintype m_idx] [Fintype n_idx]
    [DecidableEq n_idx] (i : m_idx) (j : n_idx) : Matrix m_idx n_idx ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      simpa only [one_mul] using Matrix.norm_apply_le_l2_opNorm M i j

/-- **Exact `p = 2` Frobenius Pythagoras identity** for a strongly `m`-measurable random matrix `X`
and a conditionally mean-zero increment `D` (`P[D | m] =ᵐ[P] 0`). -/
theorem integral_schattenNorm_two_sq_add_eq_of_condExp_zero
    {Ω m_idx n_idx : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype m_idx] [Fintype n_idx] [DecidableEq n_idx]
    (hm : m ≤ m₀) {X D : Ω → Matrix m_idx n_idx ℝ} (hX : MemLp X 2 P) (hD : MemLp D 2 P)
    (hXm : StronglyMeasurable[m] X) (hD0 : P[D | m] =ᵐ[P] 0) :
    ∫ ω, Matrix.schattenNorm 2 (X ω + D ω) ^ 2 ∂P =
      ∫ ω, Matrix.schattenNorm 2 (X ω) ^ 2 ∂P + ∫ ω, Matrix.schattenNorm 2 (D ω) ^ 2 ∂P := by
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have htr_eq : ∀ M : Matrix m_idx n_idx ℝ,
      Matrix.schattenNorm 2 M ^ 2 = ∑ i : m_idx, ∑ j : n_idx, M i j ^ 2 := fun M ↦ by
    rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
    simp only [RCLike.re_to_real, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, star_trivial, sq]
    exact Finset.sum_comm
  simp_rw [htr_eq]
  have hD_int : Integrable D P := hD.integrable one_le_two
  have hentry_Lp : ∀ (Y : Ω → Matrix m_idx n_idx ℝ), MemLp Y 2 P →
      ∀ (i : m_idx) (j : n_idx), MemLp (fun ω ↦ Y ω i j) 2 P := fun Y hY i j ↦
    (matrixEntryCLM i j).comp_memLp' hY
  have hentry_sq : ∀ (Y : Ω → Matrix m_idx n_idx ℝ), MemLp Y 2 P →
      ∀ (i : m_idx) (j : n_idx), Integrable (fun ω ↦ Y ω i j ^ 2) P := fun Y hY i j ↦ by
    have hmul := (hentry_Lp Y hY i j).integrable_mul (hentry_Lp Y hY i j)
    refine hmul.congr (ae_of_all P fun ω ↦ ?_)
    change Y ω i j * Y ω i j = Y ω i j ^ 2; ring
  have hint_sum_eq : ∀ (Y : Ω → Matrix m_idx n_idx ℝ), MemLp Y 2 P →
      ∫ ω, ∑ i : m_idx, ∑ j : n_idx, Y ω i j ^ 2 ∂P =
        ∑ i : m_idx, ∑ j : n_idx, ∫ ω, Y ω i j ^ 2 ∂P := fun Y hY ↦ by
    rw [integral_finsetSum Finset.univ (f := fun i ω ↦ ∑ j : n_idx, Y ω i j ^ 2)
      (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hentry_sq Y hY i j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact integral_finsetSum Finset.univ (f := fun j ω ↦ Y ω i j ^ 2)
      (fun j _ ↦ hentry_sq Y hY i j)
  rw [hint_sum_eq (fun ω ↦ X ω + D ω) (hX.add hD), hint_sum_eq X hX, hint_sum_eq D hD,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hXD : Integrable (fun ω ↦ X ω i j * D ω i j) P :=
    ((hentry_Lp X hX i j).integrable_mul (hentry_Lp D hD i j)).congr (ae_of_all P fun _ ↦ rfl)
  have hDij_int : Integrable (fun ω ↦ D ω i j) P := (matrixEntryCLM i j).integrable_comp hD_int
  have hD0_ij : P[fun ω ↦ D ω i j | m] =ᵐ[P] 0 := by
    filter_upwards [(matrixEntryCLM i j).comp_condExp_comm hD_int (m := m), hD0] with ω h1 h2
    exact h1.symm.trans (by simp [h2])
  have hXm_ij : StronglyMeasurable[m] (fun ω ↦ X ω i j) :=
    (matrixEntryCLM i j).continuous.comp_stronglyMeasurable hXm
  have hcross : ∫ ω, X ω i j * D ω i j ∂P = 0 := by
    have hce : P[(fun ω ↦ X ω i j) * (fun ω ↦ D ω i j) | m] =ᵐ[P] 0 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hXm_ij hXD hDij_int, hD0_ij]
        with ω h1 h2
      simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
      rw [h1, h2, mul_zero]
    simpa only [Pi.mul_apply, Pi.zero_apply, integral_zero] using
      (integral_condExp hm (f := (fun ω ↦ X ω i j) * (fun ω ↦ D ω i j))).symm.trans
        (integral_congr_ae hce)
  have hexpand : ∀ ω, (X ω + D ω) i j ^ 2 =
      (X ω i j ^ 2 + 2 * (X ω i j * D ω i j)) + D ω i j ^ 2 := fun ω ↦ by
    simp only [Matrix.add_apply]; ring
  simp_rw [hexpand]
  rw [integral_add (f := fun ω ↦ X ω i j ^ 2 + 2 * (X ω i j * D ω i j))
      (g := fun ω ↦ D ω i j ^ 2) ((hentry_sq X hX i j).add (hXD.const_mul 2))
      (hentry_sq D hD i j),
    integral_add (f := fun ω ↦ X ω i j ^ 2) (g := fun ω ↦ 2 * (X ω i j * D ω i j))
      (hentry_sq X hX i j) (hXD.const_mul 2),
    integral_const_mul, hcross]
  ring

private lemma hasDerivAt_integral_smoothedSchattenPotential
    {Ω m_idx n_idx : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [Fintype m_idx] [Fintype n_idx] [DecidableEq m_idx] [DecidableEq n_idx]
    {X D : Ω → Matrix m_idx n_idx ℝ} {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε)
    (hX : MemLp X (ENNReal.ofReal p) P) (hD : MemLp D (ENNReal.ofReal p) P)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    Integrable (fun ω ↦ Matrix.smoothedSchattenPotential p ε (X ω + t₀ • D ω)) P ∧
    Integrable (fun ω ↦ Matrix.smoothedSchattenGradCLM p ε (X ω + t₀ • D ω) (D ω)) P ∧
    HasDerivAt (fun t : ℝ ↦ ∫ ω, Matrix.smoothedSchattenPotential p ε (X ω + t • D ω) ∂P)
      (∫ ω, Matrix.smoothedSchattenGradCLM p ε (X ω + t₀ • D ω) (D ω) ∂P) t₀ ∧
    HasDerivAt (fun t : ℝ ↦ ∫ ω, Matrix.smoothedSchattenGradCLM p ε (X ω + t • D ω) (D ω) ∂P)
      (∫ ω, (1 / 2 : ℝ) * Matrix.traceSpectralHessianCLM
        (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))
        (Matrix.blockDilationSA (X ω + t₀ • D ω))
        (Matrix.blockDilationSA (D ω)) (Matrix.blockDilationSA (D ω)) ∂P) t₀ ∧
    Integrable (fun ω ↦ (1 / 2 : ℝ) * Matrix.traceSpectralHessianCLM
      (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))
      (Matrix.blockDilationSA (X ω + t₀ • D ω))
      (Matrix.blockDilationSA (D ω)) (Matrix.blockDilationSA (D ω))) P := by
  have hp0 : 0 < p := by linarith
  set W : Ω → ℝ := fun ω ↦ ‖X ω‖ + 2 * ‖D ω‖ + ε
  have hW_Lp : MemLp W (ENNReal.ofReal p) P :=
    (hX.norm.add (hD.norm.const_mul 2)).add (memLp_const ε)
  have hW_nn : ∀ ω, 0 ≤ W ω := fun ω ↦ by dsimp only [W]; positivity
  have hdom : Integrable (fun ω ↦ W ω ^ p) P :=
    (integrable_rpow_of_memLp_real hp0 hW_Lp).congr
      (ae_of_all P fun ω ↦ by dsimp only; rw [abs_of_nonneg (hW_nn ω)])
  have hlin_meas : ∀ t : ℝ, AEStronglyMeasurable (fun ω ↦ X ω + t • D ω) P :=
    fun t ↦ hX.aestronglyMeasurable.add (hD.aestronglyMeasurable.const_smul t)
  have hpot_cont := Matrix.continuous_smoothedSchattenPotential (m := m_idx) (n := n_idx) p hε
  have hF0_int : ∀ t : ℝ,
      Integrable (fun ω ↦ Matrix.smoothedSchattenPotential p ε (X ω + t • D ω)) P := fun t ↦ by
    set Wt : Ω → ℝ := fun ω ↦ ‖X ω‖ + |t| * ‖D ω‖ + ε
    have hWt_Lp : MemLp Wt (ENNReal.ofReal p) P :=
      (hX.norm.add (hD.norm.const_mul |t|)).add (memLp_const ε)
    have hWt_int : Integrable (fun ω ↦ (1 / 2 : ℝ) * (Fintype.card (m_idx ⊕ n_idx) : ℝ) *
        Wt ω ^ p) P :=
      ((integrable_rpow_of_memLp_real hp0 hWt_Lp).congr
        (ae_of_all P fun ω ↦ by dsimp only [Wt]; rw [abs_of_nonneg (by positivity)])).const_mul _
    refine hWt_int.mono' (hpot_cont.comp_aestronglyMeasurable (hlin_meas t))
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Matrix.smoothedSchattenPotential_nonneg p ε _)]
    refine (Matrix.smoothedSchattenPotential_le_card_mul hp0 hε.le _).trans ?_
    gcongr
    have h1 := norm_add_le (X ω) (t • D ω)
    rw [norm_smul, Real.norm_eq_abs] at h1; dsimp only [Wt]; linarith
  have hF1_meas : ∀ t : ℝ, AEStronglyMeasurable
      (fun ω ↦ Matrix.smoothedSchattenGradCLM p ε (X ω + t • D ω) (D ω)) P := fun t ↦
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (((Matrix.continuous_smoothedSchattenGradCLM p hε).comp_aestronglyMeasurable
        (hlin_meas t)).prodMk hD.aestronglyMeasurable)
  have hF2_meas : AEStronglyMeasurable
      (fun ω ↦ (1 / 2 : ℝ) * Matrix.traceSpectralHessianCLM
        (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))
        (Matrix.blockDilationSA (X ω + t₀ • D ω))
        (Matrix.blockDilationSA (D ω)) (Matrix.blockDilationSA (D ω))) P := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (k : ℕ) ω ↦ ((k : ℝ) + 1) *
        (Matrix.smoothedSchattenGradCLM p ε (X ω + (t₀ + ((k : ℝ) + 1)⁻¹) • D ω) (D ω) -
          Matrix.smoothedSchattenGradCLM p ε (X ω + t₀ • D ω) (D ω)))
      (fun k ↦ ((hF1_meas (t₀ + ((k : ℝ) + 1)⁻¹)).sub (hF1_meas t₀)).const_mul ((k : ℝ) + 1))
      (ae_of_all P fun ω ↦ ?_)
    have hd := (Matrix.hasDerivAt_smoothedSchattenPotential_line p hε (X ω) (D ω) t₀).2
    have hinv : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ by simp [one_div],
         Eventually.of_forall fun _ ↦ inv_ne_zero (by positivity)⟩
    have hcomp := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hinv
    refine hcomp.congr fun k ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul, inv_inv]
  have hWt_le : ∀ (ω : Ω) {t : ℝ}, t ∈ Metric.ball t₀ 1 → ‖X ω + t • D ω‖ + ε ≤ W ω :=
    fun ω {t} ht ↦ by
      have hdist : |t - t₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
      have ht_le : |t| ≤ 2 := by
        linarith [abs_sub_abs_le_abs_sub t t₀, abs_le.mpr ⟨by linarith [ht₀.1], ht₀.2⟩]
      have h1 := norm_add_le (X ω) (t • D ω); rw [norm_smul, Real.norm_eq_abs] at h1
      have h2 : |t| * ‖D ω‖ ≤ 2 * ‖D ω‖ := mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
      dsimp only [W]; linarith
  have hstep1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun t ω ↦ Matrix.smoothedSchattenGradCLM p ε (X ω + t • D ω) (D ω))
    (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Eventually.of_forall fun t ↦ (hF0_int t).aestronglyMeasurable)
    (hF0_int t₀) (hF1_meas t₀)
    (ae_of_all P fun ω t ht ↦ by
      rw [Real.norm_eq_abs]
      refine (Matrix.abs_smoothedSchattenGradCLM_le hp.le hε (X ω + t • D ω) (D ω)).trans ?_
      have hD_le : ‖D ω‖ ≤ W ω := by
        dsimp only [W]; linarith [norm_nonneg (X ω), norm_nonneg (D ω)]
      calc (1 / 2 : ℝ) * (Fintype.card (m_idx ⊕ n_idx) : ℝ) * p *
              (‖X ω + t • D ω‖ + ε) ^ (p - 1) * ‖D ω‖
          ≤ (1 / 2 : ℝ) * (Fintype.card (m_idx ⊕ n_idx) : ℝ) * p *
              (W ω ^ (p - 1) * W ω ^ (1 : ℝ)) := by
            rw [Real.rpow_one, ← mul_assoc]
            refine mul_le_mul ?_ hD_le (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (hWt_le ω ht) (by linarith)) (by positivity)
        _ = (1 / 2 : ℝ) * (Fintype.card (m_idx ⊕ n_idx) : ℝ) * p * W ω ^ p := by
            rw [← Real.rpow_add (by dsimp only [W]; positivity)]; congr 2; ring)
    (hdom.const_mul ((1 / 2 : ℝ) * (Fintype.card (m_idx ⊕ n_idx) : ℝ) * p))
    (ae_of_all P fun ω t _ ↦
      (Matrix.hasDerivAt_smoothedSchattenPotential_line p hε (X ω) (D ω) t).1)
  have hF2_bound : ∀ (ω : Ω) {t : ℝ}, t ∈ Metric.ball t₀ 1 →
      ‖(1 / 2 : ℝ) * Matrix.traceSpectralHessianCLM
        (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))
        (Matrix.blockDilationSA (X ω + t • D ω))
        (Matrix.blockDilationSA (D ω)) (Matrix.blockDilationSA (D ω))‖ ≤
        (1 / 2 : ℝ) * (Fintype.card (m_idx ⊕ n_idx) : ℝ) * (p * max (p - 1) 2) * W ω ^ p :=
    fun ω {t} ht ↦ by
      rw [Real.norm_of_nonneg (Matrix.smoothedSchattenHessian_line_nonneg hp.le hε _ _)]
      refine (Matrix.smoothedSchattenHessian_line_le_card_mul hp.le hε _ _).trans ?_
      have hD_le : ‖D ω‖ ^ 2 ≤ W ω ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (by dsimp only [W]; linarith [norm_nonneg (X ω), norm_nonneg (D ω)]) 2
      have h1 : (‖X ω + t • D ω‖ + ε) ^ (p - 2) * ‖D ω‖ ^ 2 ≤
          W ω ^ (p - 2) * W ω ^ (2 : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow (by positivity) (hWt_le ω ht) (by linarith))
          hD_le (sq_nonneg _) (Real.rpow_nonneg (hW_nn ω) _)
      have h2 : W ω ^ (p - 2) * W ω ^ (2 : ℝ) = W ω ^ p := by
        rw [← Real.rpow_add (by dsimp only [W]; positivity)]; congr 1; ring
      rw [mul_assoc ((1 / 2 : ℝ) * (Fintype.card (m_idx ⊕ n_idx) : ℝ) * (p * max (p - 1) 2))]
      exact mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by positivity)
  have hstep2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun t ω ↦ (1 / 2 : ℝ) * Matrix.traceSpectralHessianCLM
      (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))
      (Matrix.blockDilationSA (X ω + t • D ω))
      (Matrix.blockDilationSA (D ω)) (Matrix.blockDilationSA (D ω)))
    (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Eventually.of_forall hF1_meas)
    hstep1.1 hF2_meas
    (ae_of_all P fun ω t ht ↦ hF2_bound ω ht)
    (hdom.const_mul ((1 / 2 : ℝ) * (Fintype.card (m_idx ⊕ n_idx) : ℝ) * (p * max (p - 1) 2)))
    (ae_of_all P fun ω t _ ↦
      (Matrix.hasDerivAt_smoothedSchattenPotential_line p hε (X ω) (D ω) t).2)
  exact ⟨hF0_int t₀, hstep1.1, hstep1.2, hstep2.2, hstep2.1⟩

/-- **Two-step martingale-difference Schatten-`p` (`p ≥ 2`) smoothness inequality**: for a
sub-`σ`-algebra `m ≤ m₀` on a probability space `(Ω, m₀, P)` and random matrices
`X, D ∈ L^p(P; Matrix m_idx n_idx ℝ)` with `X` strongly `m`-measurable and `P[D | m] =ᵐ[P] 0`:
`(∫ ‖X + D‖_{S_p}^p)^(2/p) ≤ (∫ ‖X‖_{S_p}^p)^(2/p) + max (p - 1) 2 * (∫ ‖D‖_{S_p}^p)^(2/p)`. -/
theorem rpow_integral_schattenNorm_add_rpow_le_of_condExp_zero
    {Ω m_idx n_idx : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype m_idx] [Fintype n_idx] [DecidableEq n_idx]
    (hm : m ≤ m₀) {X D : Ω → Matrix m_idx n_idx ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hX : MemLp X (ENNReal.ofReal p) P) (hD : MemLp D (ENNReal.ofReal p) P)
    (hXm : StronglyMeasurable[m] X) (hD0 : P[D | m] =ᵐ[P] 0) :
    (∫ ω, Matrix.schattenNorm p (X ω + D ω) ^ p ∂P) ^ (2 / p) ≤
      (∫ ω, Matrix.schattenNorm p (X ω) ^ p ∂P) ^ (2 / p) +
        max (p - 1) 2 * (∫ ω, Matrix.schattenNorm p (D ω) ^ p ∂P) ^ (2 / p) := by
  classical
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  rcases hp.eq_or_lt with rfl | hp2
  · norm_num only [Real.rpow_two, Real.rpow_one]
    have hX2 : MemLp X 2 P := by simpa using hX
    have hD2 : MemLp D 2 P := by simpa using hD
    rw [integral_schattenNorm_two_sq_add_eq_of_condExp_zero hm hX2 hD2 hXm hD0]
    have hnn : 0 ≤ ∫ ω, Matrix.schattenNorm 2 (D ω) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hmax : (1 : ℝ) ≤ max (1 : ℝ) 2 := by norm_num
    nlinarith
  · have hp0 : 0 < p := by linarith
    have hp1_le : 1 ≤ p := by linarith
    have hD_int : Integrable D P :=
      hD.integrable (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1_le)
    set c : ℝ := (∫ ω, Matrix.schattenNorm p (D ω) ^ p ∂P) ^ (2 / p)
    set cp : ℝ := max (p - 1) 2
    have hcp_nn : 0 ≤ cp := by dsimp only [cp]; positivity
    have hc_nn : 0 ≤ c := Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (Matrix.schattenNorm_nonneg p _) p) _
    have hfor_eps : ∀ ε : ℝ, 0 < ε →
        (∫ ω, Matrix.smoothedSchattenPotential p ε (X ω + D ω) ∂P) ^ (2 / p) ≤
          (∫ ω, Matrix.smoothedSchattenPotential p ε (X ω) ∂P) ^ (2 / p) + cp * c := by
      intro ε hε
      set h : ℝ → ℝ := fun t ↦ ∫ ω, Matrix.smoothedSchattenPotential p ε (X ω + t • D ω) ∂P
      set h1 : ℝ → ℝ := fun t ↦ ∫ ω, Matrix.smoothedSchattenGradCLM p ε (X ω + t • D ω) (D ω) ∂P
      set h2 : ℝ → ℝ := fun t ↦ ∫ ω, (1 / 2 : ℝ) * Matrix.traceSpectralHessianCLM
        (fun x : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (p / 2))
        (Matrix.blockDilationSA (X ω + t • D ω))
        (Matrix.blockDilationSA (D ω)) (Matrix.blockDilationSA (D ω)) ∂P
      have hh_nn : ∀ t : ℝ, 0 ≤ h t :=
        fun _ ↦ integral_nonneg fun _ ↦ Matrix.smoothedSchattenPotential_nonneg p ε _
      have hh1_zero : h1 0 = 0 := by
        have hgD : Integrable (fun ω ↦ Matrix.smoothedSchattenGradCLM p ε (X ω) (D ω)) P := by
          simpa only [zero_smul, add_zero] using
            (hasDerivAt_integral_smoothedSchattenPotential hp2 hε hX hD ⟨le_rfl, zero_le_one⟩).2.1
        let B := ContinuousLinearMap.id ℝ (Matrix m_idx n_idx ℝ →L[ℝ] ℝ)
        have hLm : StronglyMeasurable[m] (fun ω ↦ Matrix.smoothedSchattenGradCLM p ε (X ω)) :=
          (Matrix.continuous_smoothedSchattenGradCLM p hε).comp_stronglyMeasurable hXm
        have hce : P[fun ω ↦ B (Matrix.smoothedSchattenGradCLM p ε (X ω)) (D ω) | m] =ᵐ[P] 0 := by
          filter_upwards [condExp_bilin_of_stronglyMeasurable_left B hLm hgD hD_int, hD0]
            with ω h1ω h2ω
          simp only [B, ContinuousLinearMap.id_apply, Pi.zero_apply] at h1ω h2ω ⊢
          rw [h1ω, h2ω, map_zero]
        have hint0 : ∫ ω, Matrix.smoothedSchattenGradCLM p ε (X ω) (D ω) ∂P = 0 := by
          simpa only [B, ContinuousLinearMap.id_apply, Pi.zero_apply, integral_zero] using
            (integral_condExp hm (f := fun ω ↦ B (Matrix.smoothedSchattenGradCLM p ε (X ω))
              (D ω))).symm.trans (integral_congr_ae hce)
        simpa only [h1, zero_smul, add_zero] using hint0
      have hh2_le : ∀ t ∈ Icc (0 : ℝ) 1, h2 t ≤ p * cp * h t ^ ((p - 2) / p) * c := by
        intro t ht
        have ⟨hF0_t, _, _, _, hF2_int⟩ :=
          hasDerivAt_integral_smoothedSchattenPotential hp2 hε hX hD ht
        set r : ℝ := p / (p - 2)
        set s : ℝ := p / 2
        have hp_sub : 0 < p - 2 := by linarith
        have hconj : r.HolderConjugate s := Real.holderConjugate_iff.mpr
          ⟨by rw [lt_div_iff₀ hp_sub]; linarith,
           by simp only [r, s]; field_simp [hp0.ne', hp_sub.ne']; ring⟩
        let u : Ω → ℝ := fun ω ↦ Matrix.smoothedSchattenPotential p ε (X ω + t • D ω) ^
          ((p - 2) / p)
        let w : Ω → ℝ := fun ω ↦ Matrix.schattenNorm p (D ω) ^ 2
        have hu_nn : ∀ ω, 0 ≤ u ω :=
          fun _ ↦ Real.rpow_nonneg (Matrix.smoothedSchattenPotential_nonneg p ε _) _
        have hw_nn : ∀ ω, 0 ≤ w ω := fun _ ↦ sq_nonneg _
        have hu_eq : ∀ ω, u ω ^ r = Matrix.smoothedSchattenPotential p ε (X ω + t • D ω) :=
          fun ω ↦ by
            dsimp only [u]
            rw [← Real.rpow_mul (Matrix.smoothedSchattenPotential_nonneg p ε _)]
            have hexp : (p - 2) / p * r = 1 := by simp only [r]; field_simp [hp0.ne', hp_sub.ne']
            rw [hexp, Real.rpow_one]
        have hw_eq : ∀ ω, w ω ^ s = Matrix.schattenNorm p (D ω) ^ p := fun ω ↦ by
          dsimp only [w]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Matrix.schattenNorm_nonneg p _)]
          congr 1; simp only [s]; push_cast; field_simp
        have hu_Lp : MemLp u (ENNReal.ofReal r) P :=
          memLp_of_integrable_rpow_real hconj.pos
            ((Continuous.rpow_const continuous_id
              fun _ ↦ Or.inr (by positivity)).comp_aestronglyMeasurable
              hF0_t.aestronglyMeasurable)
            (hF0_t.congr (ae_of_all P fun ω ↦ by
              change _ = |u ω| ^ r; rw [abs_of_nonneg (hu_nn ω), hu_eq ω]))
        have hw_Lp : MemLp w (ENNReal.ofReal s) P :=
          memLp_of_integrable_rpow_real hconj.symm.pos
            (((Matrix.continuous_schattenNorm hp1_le).comp_aestronglyMeasurable
              hD.aestronglyMeasurable).pow 2)
            ((integrable_schattenNorm_rpow hp1_le hD).congr (ae_of_all P fun ω ↦ by
              change _ = |w ω| ^ s; rw [abs_of_nonneg (hw_nn ω), hw_eq ω]))
        have huw_int : Integrable (fun ω ↦ u ω * w ω) P := by
          refine Integrable.mono'
            (hF0_t.add (integrable_schattenNorm_rpow hp1_le hD))
            (hu_Lp.aestronglyMeasurable.mul hw_Lp.aestronglyMeasurable)
            (ae_of_all P fun ω ↦ ?_)
          change ‖u ω * w ω‖ ≤
            Matrix.smoothedSchattenPotential p ε (X ω + t • D ω) +
              Matrix.schattenNorm p (D ω) ^ p
          rw [Real.norm_of_nonneg (mul_nonneg (hu_nn ω) (hw_nn ω)), ← hu_eq ω, ← hw_eq ω]
          have hyoung := Real.geom_mean_le_arith_mean2_weighted
            (inv_nonneg.mpr hconj.pos.le) (inv_nonneg.mpr hconj.symm.pos.le)
            (Real.rpow_nonneg (hu_nn ω) r) (Real.rpow_nonneg (hw_nn ω) s) hconj.inv_add_inv_eq_one
          rw [← Real.rpow_mul (hu_nn ω), mul_inv_cancel₀ hconj.pos.ne', Real.rpow_one,
            ← Real.rpow_mul (hw_nn ω), mul_inv_cancel₀ hconj.symm.pos.ne', Real.rpow_one]
            at hyoung
          refine hyoung.trans (add_le_add ?_ ?_)
          · exact mul_le_of_le_one_left (Real.rpow_nonneg (hu_nn ω) r)
              (inv_le_one_of_one_le₀ hconj.lt.le)
          · exact mul_le_of_le_one_left (Real.rpow_nonneg (hw_nn ω) s)
              (inv_le_one_of_one_le₀ hconj.symm.lt.le)
        have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
          (ae_of_all P hu_nn) (ae_of_all P hw_nn) hu_Lp hw_Lp
        have hhold' : ∫ ω, u ω * w ω ∂P ≤ h t ^ ((p - 2) / p) * c := by
          refine hhold.trans_eq ?_
          have h1_eq : ∫ ω, u ω ^ r ∂P = h t := integral_congr_ae (ae_of_all P hu_eq)
          have h2_eq : ∫ ω, w ω ^ s ∂P = ∫ ω, Matrix.schattenNorm p (D ω) ^ p ∂P :=
            integral_congr_ae (ae_of_all P hw_eq)
          rw [h1_eq, h2_eq,
            show 1 / r = (p - 2) / p by simp only [r]; field_simp [hp0.ne', hp_sub.ne'],
            show 1 / s = 2 / p by simp only [s]; field_simp [hp0.ne']]
        have hpt := integral_mono hF2_int (huw_int.const_mul (p * cp)) fun ω ↦ by
          simpa only [u, w, mul_assoc] using
            Matrix.smoothedSchattenHessian_line_le hp2 hε (X ω + t • D ω) (D ω)
        refine hpt.trans ?_
        rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left hhold' (mul_nonneg hp0.le hcp_nn)).trans_eq (by ring)
      have hstep_delta : ∀ δ : ℝ, 0 < δ →
          (h 1 + δ) ^ (2 / p) ≤ (h 0 + δ) ^ (2 / p) + cp * c := fun δ hδ ↦ by
        set v : ℝ → ℝ := fun t ↦ (h t + δ) ^ (2 / p) - cp * c * t ^ 2
        set v1 : ℝ → ℝ := fun t ↦ (2 / p) * (h t + δ) ^ (2 / p - 1) * h1 t - 2 * cp * c * t
        set v2 : ℝ → ℝ := fun t ↦
          (2 / p) * ((2 / p - 1) * (h t + δ) ^ (2 / p - 2) * h1 t * h1 t +
            (h t + δ) ^ (2 / p - 1) * h2 t) - 2 * cp * c
        have hanti : ∀ f f' : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t ∧ f' t ≤ 0) →
            AntitoneOn f (Icc 0 1) := fun f f' hf ↦ antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
          (fun t ht ↦ (hf t ht).1.continuousAt.continuousWithinAt)
          (fun t ht ↦ (hf t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by rw [(hf t (interior_subset ht)).1.deriv]
                         exact (hf t (interior_subset ht)).2)
        have hv1_anti : AntitoneOn v1 (Icc 0 1) := hanti v1 v2 fun t ht ↦ by
          have ⟨_, _, hd1, hd2, _⟩ := hasDerivAt_integral_smoothedSchattenPotential hp2 hε hX hD ht
          have hpos : 0 < h t + δ := by linarith [hh_nn t]
          have hrpow_d : HasDerivAt (fun s : ℝ ↦ (h s + δ) ^ (2 / p - 1))
              ((2 / p - 1) * (h t + δ) ^ (2 / p - 2) * h1 t) t :=
            (((hd1.add_const δ).rpow_const (p := 2 / p - 1) (Or.inl hpos.ne')).congr_deriv <| by
              change h1 t * (2 / p - 1) * (h t + δ) ^ (2 / p - 1 - 1) = _
              rw [show 2 / p - 1 - 1 = 2 / p - 2 by ring]; ring)
          have hu1_d : HasDerivAt (fun s : ℝ ↦ (2 / p) * (h s + δ) ^ (2 / p - 1) * h1 s)
              ((2 / p) * ((2 / p - 1) * (h t + δ) ^ (2 / p - 2) * h1 t * h1 t +
                (h t + δ) ^ (2 / p - 1) * h2 t)) t := by
            have hmul := (hrpow_d.fun_mul hd2).const_mul (2 / p)
            rw [show (fun s : ℝ ↦ (2 / p) * ((h s + δ) ^ (2 / p - 1) * h1 s)) =
              fun s ↦ (2 / p) * (h s + δ) ^ (2 / p - 1) * h1 s by ext s; ring] at hmul
            exact hmul.congr_deriv (by change (2 / p) * (_ * h1 t + _ * h2 t) = _; ring)
          refine ⟨hu1_d.sub (by simpa using (hasDerivAt_id t).const_mul (2 * cp * c)), ?_⟩
          have hterm1 : (2 / p) * ((2 / p - 1) * (h t + δ) ^ (2 / p - 2) * h1 t * h1 t) ≤ 0 := by
            have hsub0 : 2 / p - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hp0).mpr hp2.le)
            have hle := mul_nonpos_of_nonpos_of_nonneg hsub0
              (mul_nonneg (Real.rpow_nonneg hpos.le (2 / p - 2)) (mul_self_nonneg (h1 t)))
            nlinarith [div_pos two_pos hp0]
          have hh2_del : h2 t ≤ p * cp * (h t + δ) ^ ((p - 2) / p) * c :=
            (hh2_le t ht).trans <| mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (hh_nn t) (by linarith) (by positivity))
                (mul_nonneg hp0.le hcp_nn)) hc_nn
          have hterm2 : (2 / p) * ((h t + δ) ^ (2 / p - 1) * h2 t) ≤ 2 * cp * c :=
            calc (2 / p) * ((h t + δ) ^ (2 / p - 1) * h2 t)
                ≤ (2 / p) * ((h t + δ) ^ (2 / p - 1) *
                    (p * cp * (h t + δ) ^ ((p - 2) / p) * c)) := by gcongr
              _ = (2 / p) * (p * cp * c) *
                    ((h t + δ) ^ (2 / p - 1) * (h t + δ) ^ ((p - 2) / p)) := by ring
              _ = 2 * cp * c := by
                  rw [← Real.rpow_add hpos, show 2 / p - 1 + (p - 2) / p = 0 by
                    field_simp [hp0.ne']; ring, Real.rpow_zero, mul_one]; field_simp [hp0.ne']
          dsimp only [v2]; linarith
        have hv_anti : AntitoneOn v (Icc 0 1) := hanti v v1 fun t ht ↦ by
          have hd := (hasDerivAt_integral_smoothedSchattenPotential hp2 hε hX hD ht).2.2.1
          refine ⟨(((hd.add_const δ).rpow_const (p := 2 / p)
            (Or.inl (by linarith [hh_nn t]))).congr_deriv (by ring)).sub
            (((hasDerivAt_pow 2 t).const_mul (cp * c)).congr_deriv (by ring)), ?_⟩
          have h0 : v1 0 = 0 := by simp [v1, hh1_zero]
          linarith [hv1_anti ⟨le_rfl, zero_le_one⟩ ht ht.1]
        have hv10 : v 1 ≤ v 0 := hv_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
        simp only [v, one_pow, mul_one, zero_pow two_ne_zero, mul_zero, sub_zero] at hv10
        linarith
      have hlim_del : ∀ a : ℝ, Tendsto (fun δ : ℝ ↦ (a + δ) ^ (2 / p)) (𝓝[>] 0)
          (𝓝 (a ^ (2 / p))) := fun a ↦ by
        simpa using ((continuous_const.add continuous_id).rpow_const
          fun _ ↦ Or.inr (by positivity : 0 ≤ 2 / p)).tendsto 0 |>.mono_left nhdsWithin_le_nhds
      have hres := le_of_tendsto_of_tendsto (hlim_del (h 1))
        ((hlim_del (h 0)).add tendsto_const_nhds)
        (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ hstep_delta δ hδ)
      simpa only [h, one_smul, zero_smul, add_zero] using hres
    have hint_lim : ∀ (Y : Ω → Matrix m_idx n_idx ℝ), MemLp Y (ENNReal.ofReal p) P →
        Tendsto (fun k : ℕ ↦
          (∫ ω, Matrix.smoothedSchattenPotential p (1 / ((k : ℝ) + 1)) (Y ω) ∂P) ^ (2 / p))
          atTop (𝓝 ((∫ ω, Matrix.schattenNorm p (Y ω) ^ p ∂P) ^ (2 / p))) := by
      intro Y hY
      have hdomY : Integrable (fun ω ↦ (1 / 2 : ℝ) * (Fintype.card (m_idx ⊕ n_idx) : ℝ) *
          (‖Y ω‖ + 1) ^ p) P :=
        ((integrable_rpow_of_memLp_real hp0 (hY.norm.add (memLp_const 1))).congr
          (ae_of_all P fun ω ↦ by
            change |‖Y ω‖ + 1| ^ p = (‖Y ω‖ + 1) ^ p
            rw [abs_of_nonneg (by positivity)])).const_mul _
      have htend_int : Tendsto (fun k : ℕ ↦
          ∫ ω, Matrix.smoothedSchattenPotential p (1 / ((k : ℝ) + 1)) (Y ω) ∂P)
          atTop (𝓝 (∫ ω, Matrix.schattenNorm p (Y ω) ^ p ∂P)) := by
        refine tendsto_integral_of_dominated_convergence _ (fun k ↦
          (Matrix.continuous_smoothedSchattenPotential p (by positivity)).comp_aestronglyMeasurable
            hY.aestronglyMeasurable) hdomY (fun k ↦ ae_of_all P fun ω ↦ ?_)
          (ae_of_all P fun ω ↦ (Matrix.tendsto_smoothedSchattenPotential hp0 (Y ω)).comp
            tendsto_one_div_add_atTop_nhds_zero_nat)
        rw [Real.norm_of_nonneg (Matrix.smoothedSchattenPotential_nonneg p _ _)]
        refine (Matrix.smoothedSchattenPotential_le_card_mul hp0 (by positivity) (Y ω)).trans ?_
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hk1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by linarith) hp0.le) (by positivity)
      exact ((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).tendsto _).comp htend_int
    exact le_of_tendsto_of_tendsto (hint_lim (fun ω ↦ X ω + D ω) (hX.add hD))
      ((hint_lim X hX).add tendsto_const_nhds)
      (Eventually.of_forall fun k ↦ hfor_eps (1 / ((k : ℝ) + 1)) (by positivity))

/-- Sharp `p - 1` specialization of `rpow_integral_schattenNorm_add_rpow_le_of_condExp_zero` in the
regime `3 ≤ p`. -/
theorem rpow_integral_schattenNorm_add_rpow_le_of_three_le
    {Ω m_idx n_idx : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype m_idx] [Fintype n_idx] [DecidableEq n_idx]
    (hm : m ≤ m₀) {X D : Ω → Matrix m_idx n_idx ℝ} {p : ℝ} (hp : 3 ≤ p)
    (hX : MemLp X (ENNReal.ofReal p) P) (hD : MemLp D (ENNReal.ofReal p) P)
    (hXm : StronglyMeasurable[m] X) (hD0 : P[D | m] =ᵐ[P] 0) :
    (∫ ω, Matrix.schattenNorm p (X ω + D ω) ^ p ∂P) ^ (2 / p) ≤
      (∫ ω, Matrix.schattenNorm p (X ω) ^ p ∂P) ^ (2 / p) +
        (p - 1) * (∫ ω, Matrix.schattenNorm p (D ω) ^ p ∂P) ^ (2 / p) := by
  have h := rpow_integral_schattenNorm_add_rpow_le_of_condExp_zero hm (by linarith) hX hD hXm hD0
  rwa [max_eq_left (by linarith : 2 ≤ p - 1)] at h

/-- Specialization of `rpow_integral_schattenNorm_add_rpow_le_of_condExp_zero` to an almost surely
operator-norm-bounded increment `‖D ω‖ ≤ σ`. -/
theorem rpow_integral_schattenNorm_add_rpow_le_of_norm_le
    {Ω m_idx n_idx : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype m_idx] [Fintype n_idx] [DecidableEq n_idx]
    (hm : m ≤ m₀) {X D : Ω → Matrix m_idx n_idx ℝ} {p σ : ℝ} (hp : 2 ≤ p) (hσ : 0 ≤ σ)
    (hX : MemLp X (ENNReal.ofReal p) P) (hDm : AEStronglyMeasurable D P)
    (hXm : StronglyMeasurable[m] X) (hD0 : P[D | m] =ᵐ[P] 0)
    (hDbdd : ∀ᵐ ω ∂P, ‖D ω‖ ≤ σ) :
    (∫ ω, Matrix.schattenNorm p (X ω + D ω) ^ p ∂P) ^ (2 / p) ≤
      (∫ ω, Matrix.schattenNorm p (X ω) ^ p ∂P) ^ (2 / p) +
        max (p - 1) 2 * (Fintype.card n_idx : ℝ) ^ (2 / p) * σ ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hD_Lp : MemLp D (ENNReal.ofReal p) P := MemLp.of_bound hDm σ hDbdd
  refine (rpow_integral_schattenNorm_add_rpow_le_of_condExp_zero hm hp hX hD_Lp hXm hD0).trans ?_
  rw [mul_assoc]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
  have hint_le : ∫ ω, Matrix.schattenNorm p (D ω) ^ p ∂P ≤
      (Fintype.card n_idx : ℝ) * σ ^ p := by
    refine (integral_mono_ae (integrable_schattenNorm_rpow (by linarith) hD_Lp)
      (integrable_const ((Fintype.card n_idx : ℝ) * σ ^ p)) ?_).trans_eq (by simp)
    filter_upwards [hDbdd] with ω hω
    calc Matrix.schattenNorm p (D ω) ^ p
        ≤ ((Fintype.card n_idx : ℝ) ^ (1 / p) * ‖D ω‖) ^ p :=
          Real.rpow_le_rpow (Matrix.schattenNorm_nonneg p _)
            (Matrix.schattenNorm_le_card_rpow_mul_l2_opNorm hp0 _) hp0.le
      _ ≤ ((Fintype.card n_idx : ℝ) ^ (1 / p) * σ) ^ p :=
          Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_left hω (by positivity)) hp0.le
      _ = (Fintype.card n_idx : ℝ) * σ ^ p := by
          rw [Real.mul_rpow (by positivity) hσ]
          rcases eq_or_lt_of_le (Nat.cast_nonneg (Fintype.card n_idx) : (0 : ℝ) ≤ _) with h0 | hpos
          · rw [← h0, Real.zero_rpow (one_div_pos.mpr hp0).ne', Real.zero_rpow hp0.ne']
          · rw [← Real.rpow_mul hpos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  calc (∫ ω, Matrix.schattenNorm p (D ω) ^ p ∂P) ^ (2 / p)
      ≤ ((Fintype.card n_idx : ℝ) * σ ^ p) ^ (2 / p) :=
        Real.rpow_le_rpow
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (Matrix.schattenNorm_nonneg p _) p)
          hint_le (by positivity)
    _ = (Fintype.card n_idx : ℝ) ^ (2 / p) * σ ^ 2 := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hσ p), ← Real.rpow_mul hσ,
          show p * (2 / p) = (2 : ℕ) by field_simp [hp0.ne']; norm_cast, Real.rpow_natCast]

/-- **Finite martingale-difference sum Schatten-`p` (`p ≥ 2`) inequality** on
`Matrix m_idx n_idx ℝ`. -/
theorem rpow_integral_schattenNorm_sum_le_of_condExp_zero
    {Ω m_idx n_idx : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype m_idx] [Fintype n_idx] [DecidableEq n_idx]
    {K : ℕ} {g : Fin (K + 1) → MeasurableSpace Ω}
    (hg_le : ∀ k, g k ≤ m₀) (hg_mono : Monotone g)
    {X₀ : Ω → Matrix m_idx n_idx ℝ} {D : Fin K → Ω → Matrix m_idx n_idx ℝ}
    {p : ℝ} (hp : 2 ≤ p)
    (hX₀ : MemLp X₀ (ENNReal.ofReal p) P) (hD : ∀ k, MemLp (D k) (ENNReal.ofReal p) P)
    (hX₀m : StronglyMeasurable[g 0] X₀) (hDm : ∀ k, StronglyMeasurable[g k.succ] (D k))
    (hD0 : ∀ k, P[D k | g k.castSucc] =ᵐ[P] 0) :
    (∫ ω, Matrix.schattenNorm p (X₀ ω + ∑ k : Fin K, D k ω) ^ p ∂P) ^ (2 / p) ≤
      (∫ ω, Matrix.schattenNorm p (X₀ ω) ^ p ∂P) ^ (2 / p) +
        max (p - 1) 2 * ∑ k : Fin K, (∫ ω, Matrix.schattenNorm p (D k ω) ^ p ∂P) ^ (2 / p) := by
  induction K with
  | zero => simp
  | succ K ih =>
    let S : Ω → Matrix m_idx n_idx ℝ := fun ω ↦ X₀ ω + ∑ k : Fin K, D k.castSucc ω
    have hsum_eq : (∑ k : Fin K, D k.castSucc) = fun ω ↦ ∑ k : Fin K, D k.castSucc ω := by
      ext ω; simp
    have hS_Lp : MemLp S (ENNReal.ofReal p) P :=
      hX₀.add (hsum_eq ▸ memLp_finsetSum' (univ : Finset (Fin K)) fun k _ ↦ hD k.castSucc)
    have hS_sm : StronglyMeasurable[g (Fin.last K).castSucc] S :=
      (hX₀m.mono (hg_mono (Fin.zero_le _))).add (hsum_eq ▸
        Finset.stronglyMeasurable_sum (univ : Finset (Fin K)) fun k _ ↦
          (hDm k.castSucc).mono (hg_mono (show k.val + 1 ≤ K from Nat.succ_le_of_lt k.isLt)))
    have hsplit : ∀ ω, X₀ ω + ∑ k : Fin (K + 1), D k ω = S ω + D (Fin.last K) ω := fun ω ↦ by
      rw [Fin.sum_univ_castSucc, ← add_assoc]
    simp_rw [hsplit]
    have hstep := rpow_integral_schattenNorm_add_rpow_le_of_condExp_zero
      (hg_le (Fin.last K).castSucc) hp hS_Lp (hD (Fin.last K)) hS_sm (hD0 (Fin.last K))
    have hih := ih (g := fun k ↦ g k.castSucc) (fun k ↦ hg_le k.castSucc)
      (fun _ _ hij ↦ hg_mono (Fin.castSucc_le_castSucc_iff.mpr hij))
      (fun k ↦ hD k.castSucc) hX₀m
      (fun k ↦ by simpa only [Fin.castSucc_succ] using hDm k.castSucc)
      (fun k ↦ hD0 k.castSucc)
    rw [Fin.sum_univ_castSucc, mul_add]
    linarith

/-- Hypothesis-sharpness counterexample for
`rpow_integral_schattenNorm_add_rpow_le_of_condExp_zero`: dropping `P[D | m] =ᵐ[P] 0` fails on
`Matrix (Fin 2) (Fin 2) ℝ` at `p = 3` with `X = D = 1`. -/
theorem exists_counterexample_schattenNorm_condExp_zero_dropped_fin_two :
    let P : Measure Unit := Measure.dirac ()
    let X : Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let D : Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    IsProbabilityMeasure P ∧ MemLp X (ENNReal.ofReal 3) P ∧ MemLp D (ENNReal.ofReal 3) P ∧
      StronglyMeasurable X ∧
      ¬ ((∫ ω, Matrix.schattenNorm 3 (X ω + D ω) ^ (3 : ℝ) ∂P) ^ ((2 : ℝ) / 3) ≤
        (∫ ω, Matrix.schattenNorm 3 (X ω) ^ (3 : ℝ) ∂P) ^ ((2 : ℝ) / 3) +
          max ((3 : ℝ) - 1) 2 *
            (∫ ω, Matrix.schattenNorm 3 (D ω) ^ (3 : ℝ) ∂P) ^ ((2 : ℝ) / 3)) := by
  refine ⟨inferInstance, memLp_const 1, memLp_const 1, stronglyMeasurable_const, ?_⟩
  have h1 : Matrix.schattenNorm 3 (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ (3 : ℝ) = 2 := by
    rw [Matrix.schattenNorm_one_eq_card_rpow (by norm_num), Fintype.card_fin,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have h2 : Matrix.schattenNorm 3 ((1 : Matrix (Fin 2) (Fin 2) ℝ) + 1) ^ (3 : ℝ) = 16 := by
    have htwo : (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 = (2 : ℝ) • 1 := by
      ext r c; fin_cases r <;> fin_cases c <;> norm_num
    rw [htwo, Matrix.schattenNorm_smul (by norm_num),
      Real.mul_rpow (by norm_num) (Matrix.schattenNorm_nonneg _ _), h1]
    norm_num
  simp only [integral_const, probReal_univ, one_smul, h1, h2]
  have h16 : (16 : ℝ) ^ ((2 : ℝ) / 3) = 4 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (3 : ℝ) * 2 by norm_num,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num
  have hpos : 0 < (2 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  rw [h16]
  intro hle
  have hmax : max ((3 : ℝ) - 1) 2 = 2 := by norm_num
  rw [hmax] at hle
  linarith

end SchattenSmoothness

end ProbabilityTheory

end
