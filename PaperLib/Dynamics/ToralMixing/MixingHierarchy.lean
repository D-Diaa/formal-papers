module

public import PaperLib.Dynamics.ToralMixing.FourierEscape
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Fourier.Torus.Smooth

import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Mixing Hierarchy: Analytic Double-Exponential Mixing Implies $C^\infty$ Superexponential Mixing

This module builds on `PaperLib.Dynamics.ToralMixing.FourierEscape` to establish the mixing
hierarchy on `UnitAddTorus (Fin d)`:

1. **Sobolev spaces $H^m(\mathbb{T}^d)$ and Fourier truncation $P_N$**:
   the $H^m$ Sobolev norm `UnitAddTorus.sobolevNorm` and membership `UnitAddTorus.IsInSobolevSpace`,
   together with the Fourier truncation operator `UnitAddTorus.fourierTrunc`, its $L^2$ contraction
   (`UnitAddTorus.norm_fourierTrunc_le`), its analytic norm estimate
   `UnitAddTorus.analyticNorm_fourierTrunc_le`, and its Sobolev remainder bound
   `UnitAddTorus.norm_sub_fourierTrunc_le`.
2. **Sobolev superexponential mixing from analytic double-exponential mixing**:
   `UnitAddTorus.sobolev_superexpMixing_of_doubleExpMixing` shows that double-exponential mixing
   with exponent $\gamma > 0$ on $\mathcal{H}_\theta$ implies exponential decay at every rate
   $\alpha > 0$ on $H^m(\mathbb{T}^d)$ for any integer $m > \alpha / \gamma$.
3. **$C^\infty(\mathbb{T}^d)$ superexponential mixing**:
   smooth $\mathbb{Z}^d$-periodic functions (`UnitAddTorus.IsPeriodicSmooth`), canonical $C^m$
   norms (`UnitAddTorus.periodicCmNorm`), iterated coordinate integration by parts
   (`UnitAddTorus.mFourierCoeff_iteratedCoordDeriv`), the embedding
   `UnitAddTorus.sobolevNorm_le_const_mul_periodicCmNorm`, and the $C^\infty$ superexponential
   mixing theorem `UnitAddTorus.smooth_superexpMixing_of_doubleExpMixing`.
4. **Nontrivial witnesses**:
   `UnitAddTorus.not_isDoubleExpMixing_id_fin_one` (negative witness: the identity map on
   `UnitAddTorus (Fin 1)` is not double exponentially mixing) and
   `UnitAddTorus.exists_nontrivial_analytic_zeroMean_witness` (positive witness on
   `UnitAddTorus (Fin 1)`).

## Main declarations

- `UnitAddTorus.sobolevNormSq`, `UnitAddTorus.sobolevNorm`, `UnitAddTorus.IsInSobolevSpace`,
  `UnitAddTorus.norm_le_sobolevNorm`, `UnitAddTorus.intL1BallFinset`, `UnitAddTorus.fourierTrunc`,
  `UnitAddTorus.mFourierCoeff_fourierTrunc`, `UnitAddTorus.isInAnalyticSpace_fourierTrunc`,
  `UnitAddTorus.norm_fourierTrunc_le`, `UnitAddTorus.analyticNorm_fourierTrunc_le`,
  `UnitAddTorus.norm_sub_fourierTrunc_le`, `UnitAddTorus.sobolev_superexpMixing_of_doubleExpMixing`.
- `UnitAddTorus.IsPeriodicSmooth`, `UnitAddTorus.periodicCmNorm`, `UnitAddTorus.smoothToLp`,
  `UnitAddTorus.mFourierCoeff_iteratedCoordDeriv`, `UnitAddTorus.isInSobolevSpace_smoothToLp`,
  `UnitAddTorus.sobolevNorm_le_const_mul_periodicCmNorm`,
  `UnitAddTorus.smooth_superexpMixing_of_doubleExpMixing`.
- `UnitAddTorus.not_isDoubleExpMixing_id_fin_one`,
  `UnitAddTorus.exists_nontrivial_analytic_zeroMean_witness`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Real

namespace UnitAddTorus

/-! ### 1. Sobolev Spaces and Fourier Truncation -/

section SobolevTruncation

variable {d : ℕ}

/-- Squared Sobolev $H^m$ norm $\|h\|_{H^m}^2 = \sum_{k \in \mathbb{Z}^d}
(1 + |k|_1)^{2 m} |h_k|^2$. -/
def sobolevNormSq (m : ℕ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : ℝ :=
  ∑' k : Fin d → ℤ, ((1 + (intL1Norm k : ℝ)) ^ m) ^ 2 *
    ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2

/-- Definitional formula for `UnitAddTorus.sobolevNormSq`. -/
lemma sobolevNormSq_def (m : ℕ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    sobolevNormSq m f =
      ∑' k : Fin d → ℤ, ((1 + (intL1Norm k : ℝ)) ^ m) ^ 2 *
        ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 :=
  rfl

/-- Sobolev $H^m$ norm $\|h\|_{H^m} = \sqrt{\|h\|_{H^m}^2}$. -/
def sobolevNorm (m : ℕ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : ℝ :=
  Real.sqrt (sobolevNormSq m f)

/-- Definitional formula for `UnitAddTorus.sobolevNorm`. -/
lemma sobolevNorm_def (m : ℕ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    sobolevNorm m f = Real.sqrt (sobolevNormSq m f) :=
  rfl

/-- Membership predicate for the Sobolev space $H^m(\mathbb{T}^d)$. -/
def IsInSobolevSpace (m : ℕ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : Prop :=
  Summable (fun k : Fin d → ℤ ↦ ((1 + (intL1Norm k : ℝ)) ^ m) ^ 2 *
    ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2)

/-- Logical characterization of `UnitAddTorus.IsInSobolevSpace`. -/
@[simp, grind =]
lemma isInSobolevSpace_iff (m : ℕ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    IsInSobolevSpace m f ↔
      Summable (fun k : Fin d → ℤ ↦ ((1 + (intL1Norm k : ℝ)) ^ m) ^ 2 *
        ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2) :=
  Iff.rfl

/-- Nonnegativity of `UnitAddTorus.sobolevNormSq`. -/
lemma sobolevNormSq_nonneg (m : ℕ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    0 ≤ sobolevNormSq m f :=
  tsum_nonneg fun _ ↦ by positivity

/-- Nonnegativity of `UnitAddTorus.sobolevNorm`. -/
lemma sobolevNorm_nonneg (m : ℕ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    0 ≤ sobolevNorm m f :=
  Real.sqrt_nonneg _

/-- $L^2$ norm is bounded by the $H^m$ Sobolev norm: $\|f\|_{L^2} \le \|f\|_{H^m}$. -/
theorem norm_le_sobolevNorm {m : ℕ} {f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))}
    (hf : IsInSobolevSpace m f) : ‖f‖ ≤ sobolevNorm m f := by
  have hsq : ‖f‖ ^ 2 ≤ sobolevNormSq m f := by
    rw [← tsum_sq_mFourierCoeff_eq_norm_sq f, sobolevNormSq_def]
    refine (summable_sq_mFourierCoeff_vol f).tsum_le_tsum (fun k ↦ ?_) hf
    have h1 : (1 : ℝ) ≤ (1 + (intL1Norm k : ℝ)) ^ m :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (intL1Norm k)])
    have hsq1 : (1 : ℝ) ≤ ((1 + (intL1Norm k : ℝ)) ^ m) ^ 2 := by nlinarith
    exact le_mul_of_one_le_left (sq_nonneg _) hsq1
  calc
    ‖f‖ = Real.sqrt (‖f‖ ^ 2) := (Real.sqrt_sq (norm_nonneg f)).symm
    _ ≤ Real.sqrt (sobolevNormSq m f) := Real.sqrt_le_sqrt hsq
    _ = sobolevNorm m f := rfl

/-- The finite set of integer lattice vectors with $|k|_1 \le N$. -/
def intL1BallFinset (d N : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
    fun k ↦ intL1Norm k ≤ N

/-- Membership characterization of `UnitAddTorus.intL1BallFinset`. -/
@[simp, grind =]
lemma mem_intL1BallFinset {d N : ℕ} {k : Fin d → ℤ} :
    k ∈ intL1BallFinset d N ↔ intL1Norm k ≤ N := by
  simp only [intL1BallFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro hk i
  have hi : (k i).natAbs ≤ N := (natAbs_le_intL1Norm k i).trans hk
  have habs : |k i| ≤ (N : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hi
  exact abs_le.mp habs

/-- **Fourier truncation operator** $P_N f = \sum_{|k|_1 \le N} f_k e_k$ in $L^2(\mathbb{T}^d)$. -/
def fourierTrunc (N : ℕ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  ∑ k ∈ intL1BallFinset d N,
    mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k • mFourierLpVol k

/-- Definitional formula for `UnitAddTorus.fourierTrunc`. -/
lemma fourierTrunc_def (N : ℕ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    fourierTrunc N f =
      ∑ k ∈ intL1BallFinset d N,
        mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k • mFourierLpVol k :=
  rfl

/-- Fourier coefficients of the truncation $P_N f$. -/
lemma mFourierCoeff_fourierTrunc (N : ℕ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (k : Fin d → ℤ) :
    mFourierCoeff (fourierTrunc N f : UnitAddTorus (Fin d) → ℂ) k =
      if intL1Norm k ≤ N then mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k else 0 := by
  classical
  rw [fourierTrunc_def, ← mFourierReprVol_apply, map_sum, lp.coeFn_sum, Finset.sum_apply]
  have hterm (j : Fin d → ℤ) :
      mFourierReprVol (mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) j • mFourierLpVol j) k =
        if k = j then mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) j else 0 := by
    rw [mFourierReprVol_apply, mFourierCoeff_lp_smul, mFourierCoeff_mFourierLpVol]
    split_ifs <;> simp
  simp_rw [hterm]
  have hite : (∑ j ∈ intL1BallFinset d N,
      if k = j then mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) j else 0) =
      if k ∈ intL1BallFinset d N then mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k else 0 := by
    rw [Finset.sum_ite_eq]
  rw [hite]
  simp only [mem_intL1BallFinset]

/-- Every Fourier truncation $P_N f$ belongs to $\mathcal{H}_\theta(\mathbb{T}^d)$. -/
theorem isInAnalyticSpace_fourierTrunc (θ : ℝ) (N : ℕ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    IsInAnalyticSpace θ (fourierTrunc N f) := by
  rw [isInAnalyticSpace_iff]
  refine summable_of_ne_finset_zero (s := intL1BallFinset d N) fun k hk ↦ ?_
  rw [mem_intL1BallFinset] at hk
  simp [mFourierCoeff_fourierTrunc, hk]

/-- $L^2$ contraction of Fourier truncation: $\|P_N f\|_{L^2} \le \|f\|_{L^2}$. -/
theorem norm_fourierTrunc_le (N : ℕ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ‖fourierTrunc N f‖ ≤ ‖f‖ := by
  have hsq : ‖fourierTrunc N f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [← tsum_sq_mFourierCoeff_eq_norm_sq, ← tsum_sq_mFourierCoeff_eq_norm_sq]
    refine (summable_sq_mFourierCoeff_vol _).tsum_le_tsum (fun k ↦ ?_)
      (summable_sq_mFourierCoeff_vol f)
    rw [mFourierCoeff_fourierTrunc]
    split_ifs
    · exact le_rfl
    · simp
  nlinarith [norm_nonneg (fourierTrunc N f), norm_nonneg f]

/-- Analytic norm bound for Fourier truncation: for `0 < θ < 1`,
$\|P_N f\|_\theta \le \theta^{-N} \|f\|_{L^2}$. -/
theorem analyticNorm_fourierTrunc_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (N : ℕ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    analyticNorm θ (fourierTrunc N f) ≤ θ⁻¹ ^ N * ‖f‖ := by
  have hge1 : 1 ≤ θ⁻¹ := (one_le_inv₀ h0).mpr h1.le
  have hsq : analyticNormSq θ (fourierTrunc N f) ≤ (θ⁻¹ ^ N) ^ 2 * ‖f‖ ^ 2 := by
    rw [analyticNormSq_def, ← tsum_sq_mFourierCoeff_eq_norm_sq f, ← tsum_mul_left]
    refine (isInAnalyticSpace_fourierTrunc θ N f).tsum_le_tsum (fun k ↦ ?_)
      ((summable_sq_mFourierCoeff_vol f).mul_left _)
    rw [mFourierCoeff_fourierTrunc]
    split_ifs with hk
    · have hpow : θ⁻¹ ^ intL1Norm k ≤ θ⁻¹ ^ N := pow_le_pow_right₀ hge1 hk
      have hpow_sq : (θ⁻¹ ^ intL1Norm k) ^ 2 ≤ (θ⁻¹ ^ N) ^ 2 := by
        nlinarith [pow_nonneg (inv_nonneg.mpr h0.le) (intL1Norm k)]
      rw [mul_comm ((θ⁻¹ ^ N) ^ 2)]
      exact mul_le_mul_of_nonneg_left hpow_sq (sq_nonneg _)
    · rw [norm_zero, zero_pow two_ne_zero, zero_mul]
      positivity
  calc
    analyticNorm θ (fourierTrunc N f) = Real.sqrt (analyticNormSq θ (fourierTrunc N f)) := rfl
    _ ≤ Real.sqrt ((θ⁻¹ ^ N) ^ 2 * ‖f‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = θ⁻¹ ^ N * ‖f‖ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (inv_nonneg.mpr h0.le) _),
          Real.sqrt_sq (norm_nonneg f)]

/-- Sobolev tail estimate for Fourier truncation:
$\|(I - P_N) f\|_{L^2} \le (1 + N)^{-m} \|f\|_{H^m}$. -/
theorem norm_sub_fourierTrunc_le {m : ℕ} (N : ℕ)
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))} (hf : IsInSobolevSpace m f) :
    ‖f - fourierTrunc N f‖ ≤ ((1 + (N : ℝ)) ^ m)⁻¹ * sobolevNorm m f := by
  have hpos : (0 : ℝ) < (1 + (N : ℝ)) ^ m := by positivity
  have hsq : ‖f - fourierTrunc N f‖ ^ 2 ≤ (((1 + (N : ℝ)) ^ m)⁻¹) ^ 2 * sobolevNormSq m f := by
    rw [← tsum_sq_mFourierCoeff_eq_norm_sq, sobolevNormSq_def, ← tsum_mul_left]
    refine (summable_sq_mFourierCoeff_vol _).tsum_le_tsum (fun k ↦ ?_) (hf.mul_left _)
    rw [mFourierCoeff_lp_sub, mFourierCoeff_fourierTrunc]
    split_ifs with hk
    · rw [sub_self, norm_zero, zero_pow two_ne_zero]
      positivity
    · rw [sub_zero]
      have hgt : (N : ℝ) < (intL1Norm k : ℝ) := by exact_mod_cast lt_of_not_ge hk
      have hle_pow : (1 + (N : ℝ)) ^ m ≤ (1 + (intL1Norm k : ℝ)) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith) m
      have hle_sq : ((1 + (N : ℝ)) ^ m) ^ 2 ≤ ((1 + (intL1Norm k : ℝ)) ^ m) ^ 2 := by
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + (N : ℝ)) m]
      have h1 : 1 ≤ (((1 + (N : ℝ)) ^ m)⁻¹) ^ 2 * ((1 + (intL1Norm k : ℝ)) ^ m) ^ 2 := by
        rw [inv_pow, inv_mul_eq_div, one_le_div (sq_pos_of_pos hpos)]
        exact hle_sq
      calc
        ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2
            = 1 * ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 := (one_mul _).symm
        _ ≤ ((((1 + (N : ℝ)) ^ m)⁻¹) ^ 2 * ((1 + (intL1Norm k : ℝ)) ^ m) ^ 2) *
              ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = (((1 + (N : ℝ)) ^ m)⁻¹) ^ 2 *
              (((1 + (intL1Norm k : ℝ)) ^ m) ^ 2 *
                ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2) := by ring
  calc
    ‖f - fourierTrunc N f‖ = Real.sqrt (‖f - fourierTrunc N f‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((((1 + (N : ℝ)) ^ m)⁻¹) ^ 2 * sobolevNormSq m f) := Real.sqrt_le_sqrt hsq
    _ = ((1 + (N : ℝ)) ^ m)⁻¹ * sobolevNorm m f := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hpos.le), sobolevNorm_def]

/-- Subtracting the mean keeps a function in the Sobolev space $H^m$. -/
theorem isInSobolevSpace_center {m : ℕ} {f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))}
    (hf : IsInSobolevSpace m f) :
    IsInSobolevSpace m
      (f - mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) 0 • mFourierLpVol (d := Fin d) 0) := by
  rw [isInSobolevSpace_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hf
  have h1 := mFourierCoeff_lp_sub f
    (mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) 0 • mFourierLpVol (d := Fin d) 0) k
  rw [mFourierCoeff_lp_smul, mFourierCoeff_mFourierLpVol] at h1
  rw [h1]
  split_ifs with hk
  · subst hk; simp only [mul_one, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
  · simp

/-- Centering does not increase the Sobolev $H^m$ norm:
$\|f - f_0 \cdot 1\|_{H^m} \le \|f\|_{H^m}$. -/
theorem sobolevNorm_center_le {m : ℕ} {f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))}
    (hf : IsInSobolevSpace m f) :
    sobolevNorm m
      (f - mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) 0 • mFourierLpVol (d := Fin d) 0) ≤
      sobolevNorm m f := by
  have hsq : sobolevNormSq m
      (f - mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) 0 • mFourierLpVol (d := Fin d) 0) ≤
      sobolevNormSq m f := by
    rw [sobolevNormSq_def, sobolevNormSq_def]
    refine (isInSobolevSpace_center hf).tsum_le_tsum (fun k ↦ ?_) hf
    have h1 := mFourierCoeff_lp_sub f
      (mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) 0 • mFourierLpVol (d := Fin d) 0) k
    rw [mFourierCoeff_lp_smul, mFourierCoeff_mFourierLpVol] at h1
    rw [h1]
    split_ifs with hk
    · subst hk; simp only [mul_one, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
    · simp
  exact Real.sqrt_le_sqrt hsq

/-! ### 2. Sobolev Superexponential Mixing from Analytic Double-Exponential Mixing -/

/-- **Analytic double-exponential mixing implies quantitative superexponential mixing on Sobolev
spaces $H^m(\mathbb{T}^d)$.** For every `α > 0` and every `m : ℕ` with `α / γ < m`, there exists
`C_α > 0` such that
$\mathcal{C}_{f, g}(n) \le C_\alpha e^{-\alpha n} \|f\|_{H^m} \|g\|_{H^m}$
for all $f, g \in H^m(\mathbb{T}^d)$ and all $n \ge 0$. -/
theorem sobolev_superexpMixing_of_doubleExpMixing
    {T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)}
    (hT : MeasurePreserving T (volume : Measure (UnitAddTorus (Fin d))) volume)
    {θ C β γ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hC : 0 < C) (hβ : 0 < β) (hγ : 0 < γ)
    (hdem : ∀ (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))),
      IsInAnalyticSpace θ f → IsInAnalyticSpace θ g → ∀ n : ℕ,
        torusCorrelation T f g n ≤
          C * Real.exp (-β * Real.exp (γ * (n : ℝ))) * analyticNorm θ f * analyticNorm θ g)
    {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : α / γ < (m : ℝ)) :
    ∃ Cα > 0, ∀ (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))),
      IsInSobolevSpace m f → IsInSobolevSpace m g → ∀ n : ℕ,
        torusCorrelation T f g n ≤
          Cα * Real.exp (-α * (n : ℝ)) * sobolevNorm m f * sobolevNorm m g := by
  set ρ : ℝ := -Real.log θ
  have hρ : 0 < ρ := neg_pos.mpr (Real.log_neg hθ0 hθ1)
  set δ : ℝ := β / (4 * ρ)
  have hδ : 0 < δ := by positivity
  have hmγ : α < (m : ℝ) * γ := (div_lt_iff₀ hγ).mp hm
  have hlim_exp : Tendsto (fun n : ℕ ↦ δ * Real.exp (γ * (n : ℝ))) atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)).const_mul_atTop hδ
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp ((tendsto_atTop.mp hlim_exp) 2)
  have hlim_ratio : Tendsto (fun n : ℕ ↦ (β / 2) * Real.exp (γ * (n : ℝ)) - α * (n : ℝ))
      atTop atTop := by
    have hγn : Tendsto (fun n : ℕ ↦ γ * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hγ
    have hlo := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hγn
    have hbig : ∀ᶠ n : ℕ in atTop,
        (γ * (n : ℝ)) ^ 1 * Real.exp (-(γ * (n : ℝ))) < (β / 4) * (γ / α) :=
      hlo.eventually (gt_mem_nhds (by positivity))
    refine tendsto_atTop_mono' atTop ?_
      ((Real.tendsto_exp_atTop.comp hγn).const_mul_atTop (by positivity : 0 < β / 4))
    filter_upwards [hbig] with n hn
    have h1 : α * (n : ℝ) ≤ (β / 4) * Real.exp (γ * (n : ℝ)) := by
      rw [pow_one, Real.exp_neg] at hn
      have hpos_e : 0 < Real.exp (γ * (n : ℝ)) := Real.exp_pos _
      have hmul := (mul_lt_mul_of_pos_right hn hpos_e).le
      rw [mul_assoc, inv_mul_cancel₀ hpos_e.ne', mul_one] at hmul
      have h2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ α / γ)
      have hl : (α / γ) * (γ * (n : ℝ)) = α * (n : ℝ) := by field_simp [hγ.ne']
      have hr : (α / γ) * ((β / 4) * (γ / α) * Real.exp (γ * (n : ℝ))) =
          (β / 4) * Real.exp (γ * (n : ℝ)) := by field_simp [hγ.ne', hα.ne']
      linarith
    dsimp only [Function.comp_apply]
    linarith
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp ((tendsto_atTop.mp hlim_ratio) 0)
  let n₀ : ℕ := max n₁ n₂
  let C_tail : ℝ := C + 2 * (δ / 2)⁻¹ ^ m
  let C_init : ℝ := Real.exp (α * (n₀ : ℝ))
  let Cα : ℝ := max C_tail C_init
  have hCα_pos : 0 < Cα := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  refine ⟨Cα, hCα_pos, fun f g hf hg n ↦ ?_⟩
  let f₀ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    f - mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) 0 • mFourierLpVol (d := Fin d) 0
  let g₀ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    g - mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) 0 • mFourierLpVol (d := Fin d) 0
  have hf₀_sob : IsInSobolevSpace m f₀ := isInSobolevSpace_center hf
  have hg₀_sob : IsInSobolevSpace m g₀ := isInSobolevSpace_center hg
  have hf₀_zm : IsZeroMean f₀ := isZeroMean_center f
  have hg₀_zm : IsZeroMean g₀ := isZeroMean_center g
  have hf₀_le : sobolevNorm m f₀ ≤ sobolevNorm m f := sobolevNorm_center_le hf
  have hg₀_le : sobolevNorm m g₀ ≤ sobolevNorm m g := sobolevNorm_center_le hg
  have hcorr_eq : torusCorrelation T f g n = torusCorrelation T f₀ g₀ n :=
    torusSingleCorrelation_eq_zeroMean (hT.iterate n) f g
  rw [hcorr_eq]
  have hstep_le : torusCorrelation T f₀ g₀ n ≤
      Cα * Real.exp (-α * (n : ℝ)) * sobolevNorm m f₀ * sobolevNorm m g₀ := by
    by_cases hn : n < n₀
    · have hL2 : torusCorrelation T f₀ g₀ n ≤ ‖f₀‖ * ‖g₀‖ := by
        rw [torusCorrelation_def, torusSingleCorrelation_of_isZeroMean hf₀_zm]
        have hinner : (∫ z, f₀ (T^[n] z) * conj (g₀ z) ∂volume) =
            ⟪g₀, Lp.compMeasurePreserving (T^[n]) (hT.iterate n) f₀⟫_ℂ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_compMeasurePreserving f₀ (hT.iterate n)] with z hz
          simp only [RCLike.inner_apply, hz, Function.comp_apply]
        rw [hinner]
        have hcs := norm_inner_le_norm (𝕜 := ℂ) g₀
          (Lp.compMeasurePreserving (T^[n]) (hT.iterate n) f₀)
        rw [Lp.norm_compMeasurePreserving, mul_comm] at hcs
        exact hcs
      have h1_le : (1 : ℝ) ≤ Cα * Real.exp (-α * (n : ℝ)) := by
        have hle_C : C_init ≤ Cα := le_max_right _ _
        have hexp_ge : 1 ≤ C_init * Real.exp (-α * (n : ℝ)) := by
          dsimp [C_init]
          rw [← Real.exp_add]
          refine Real.one_le_exp ?_
          have hnn : (n : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn.le
          nlinarith
        exact hexp_ge.trans (mul_le_mul_of_nonneg_right hle_C (Real.exp_pos _).le)
      calc
        torusCorrelation T f₀ g₀ n ≤ ‖f₀‖ * ‖g₀‖ := hL2
        _ ≤ sobolevNorm m f₀ * sobolevNorm m g₀ :=
            mul_le_mul (norm_le_sobolevNorm hf₀_sob) (norm_le_sobolevNorm hg₀_sob)
              (norm_nonneg _) (sobolevNorm_nonneg _ _)
        _ = 1 * (sobolevNorm m f₀ * sobolevNorm m g₀) := (one_mul _).symm
        _ ≤ (Cα * Real.exp (-α * (n : ℝ))) * (sobolevNorm m f₀ * sobolevNorm m g₀) :=
            mul_le_mul_of_nonneg_right h1_le
              (mul_nonneg (sobolevNorm_nonneg _ _) (sobolevNorm_nonneg _ _))
        _ = Cα * Real.exp (-α * (n : ℝ)) * sobolevNorm m f₀ * sobolevNorm m g₀ := by ring
    · push Not at hn
      have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
      have hn2 : n₂ ≤ n := le_trans (le_max_right _ _) hn
      have hδe_ge2 : 2 ≤ δ * Real.exp (γ * (n : ℝ)) := hn₁ n hn1
      have hα_le_β2 : α * (n : ℝ) ≤ (β / 2) * Real.exp (γ * (n : ℝ)) := by
        linarith [hn₂ n hn2]
      let N : ℕ := Nat.floor (δ * Real.exp (γ * (n : ℝ)))
      have hN_le : (N : ℝ) ≤ δ * Real.exp (γ * (n : ℝ)) := Nat.floor_le (by positivity)
      have hN_ge : (δ / 2) * Real.exp (γ * (n : ℝ)) ≤ (N : ℝ) := by
        have hlt := Nat.lt_floor_add_one (δ * Real.exp (γ * (n : ℝ)))
        linarith
      let Pf := fourierTrunc N f₀
      let Pg := fourierTrunc N g₀
      have hPf_zm : IsZeroMean Pf := by
        rw [isZeroMean_iff, mFourierCoeff_fourierTrunc, intL1Norm_zero]
        simp [(isZeroMean_iff f₀).mp hf₀_zm]
      have hmain : torusCorrelation T Pf Pg n ≤
          C * Real.exp (-α * (n : ℝ)) * ‖f₀‖ * ‖g₀‖ := by
        have h1 := hdem Pf Pg (isInAnalyticSpace_fourierTrunc θ N f₀)
          (isInAnalyticSpace_fourierTrunc θ N g₀) n
        have h2 := analyticNorm_fourierTrunc_le hθ0 hθ1 N f₀
        have h3 := analyticNorm_fourierTrunc_le hθ0 hθ1 N g₀
        have hθN : θ⁻¹ ^ N = Real.exp (ρ * (N : ℝ)) := by
          dsimp [ρ]
          rw [mul_comm, ← Real.rpow_natCast, Real.rpow_def_of_pos (inv_pos.mpr hθ0),
            Real.log_inv]
          congr 1; ring
        have hexp_bd : Real.exp (-β * Real.exp (γ * (n : ℝ))) * θ⁻¹ ^ N * θ⁻¹ ^ N ≤
            Real.exp (-α * (n : ℝ)) := by
          rw [hθN, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h2ρ : 2 * ρ * (N : ℝ) ≤ (β / 2) * Real.exp (γ * (n : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hN_le (by positivity : 0 ≤ 2 * ρ)
            have hsimp : 2 * ρ * (δ * Real.exp (γ * (n : ℝ))) =
                (β / 2) * Real.exp (γ * (n : ℝ)) := by
              dsimp [δ]; field_simp [hρ.ne']; ring
            linarith
          linarith
        calc
          torusCorrelation T Pf Pg n
              ≤ C * Real.exp (-β * Real.exp (γ * (n : ℝ))) *
                  analyticNorm θ Pf * analyticNorm θ Pg := h1
          _ ≤ C * Real.exp (-β * Real.exp (γ * (n : ℝ))) *
                (θ⁻¹ ^ N * ‖f₀‖) * (θ⁻¹ ^ N * ‖g₀‖) := by
              have hnn1 : 0 ≤ C * Real.exp (-β * Real.exp (γ * (n : ℝ))) := by positivity
              have hnn2 : 0 ≤ analyticNorm θ Pf := analyticNorm_nonneg θ Pf
              have hnn3 : 0 ≤ θ⁻¹ ^ N * ‖f₀‖ := by positivity
              have hnn4 : 0 ≤ analyticNorm θ Pg := analyticNorm_nonneg θ Pg
              gcongr
          _ = C * (Real.exp (-β * Real.exp (γ * (n : ℝ))) * θ⁻¹ ^ N * θ⁻¹ ^ N) *
                ‖f₀‖ * ‖g₀‖ := by ring
          _ ≤ C * Real.exp (-α * (n : ℝ)) * ‖f₀‖ * ‖g₀‖ := by
              have := norm_nonneg f₀; have := norm_nonneg g₀
              gcongr
      let U := Lp.compMeasurePreserving (E := ℂ) (p := 2) (T^[n]) (hT.iterate n)
      have herr : torusCorrelation T f₀ g₀ n - torusCorrelation T Pf Pg n ≤
          ‖f₀ - Pf‖ * ‖g₀‖ + ‖Pf‖ * ‖g₀ - Pg‖ := by
        rw [torusCorrelation_def, torusCorrelation_def,
          torusSingleCorrelation_of_isZeroMean hf₀_zm,
          torusSingleCorrelation_of_isZeroMean hPf_zm]
        have hI (u v : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
            (∫ z, u (T^[n] z) * conj (v z) ∂volume) = ⟪v, U u⟫_ℂ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_compMeasurePreserving u (hT.iterate n)] with z hz
          dsimp only [U]
          simp only [RCLike.inner_apply, hz, Function.comp_apply]
        rw [hI f₀ g₀, hI Pf Pg]
        have hsub : ⟪g₀, U f₀⟫_ℂ - ⟪Pg, U Pf⟫_ℂ =
            ⟪g₀, U (f₀ - Pf)⟫_ℂ + ⟪g₀ - Pg, U Pf⟫_ℂ := by
          have hUsub : U (f₀ - Pf) = U f₀ - U Pf := map_sub U f₀ Pf
          rw [hUsub, inner_sub_right (𝕜 := ℂ) g₀ (U f₀) (U Pf),
            inner_sub_left (𝕜 := ℂ) g₀ Pg (U Pf)]
          ring
        calc
          ‖⟪g₀, U f₀⟫_ℂ‖ - ‖⟪Pg, U Pf⟫_ℂ‖
              ≤ ‖⟪g₀, U f₀⟫_ℂ - ⟪Pg, U Pf⟫_ℂ‖ := norm_sub_norm_le _ _
          _ = ‖⟪g₀, U (f₀ - Pf)⟫_ℂ + ⟪g₀ - Pg, U Pf⟫_ℂ‖ := by rw [hsub]
          _ ≤ ‖⟪g₀, U (f₀ - Pf)⟫_ℂ‖ + ‖⟪g₀ - Pg, U Pf⟫_ℂ‖ := norm_add_le _ _
          _ ≤ ‖g₀‖ * ‖U (f₀ - Pf)‖ + ‖g₀ - Pg‖ * ‖U Pf‖ :=
              add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
          _ = ‖f₀ - Pf‖ * ‖g₀‖ + ‖Pf‖ * ‖g₀ - Pg‖ := by
              rw [Lp.norm_compMeasurePreserving, Lp.norm_compMeasurePreserving]
              ring
      have hNm_le : ((1 + (N : ℝ)) ^ m)⁻¹ ≤ (δ / 2)⁻¹ ^ m * Real.exp (-α * (n : ℝ)) := by
        have hbase : (δ / 2) * Real.exp (γ * (n : ℝ)) ≤ 1 + (N : ℝ) := by linarith
        have hpow : ((δ / 2) * Real.exp (γ * (n : ℝ))) ^ m ≤ (1 + (N : ℝ)) ^ m :=
          pow_le_pow_left₀ (by positivity) hbase m
        have hinv : ((1 + (N : ℝ)) ^ m)⁻¹ ≤ (((δ / 2) * Real.exp (γ * (n : ℝ))) ^ m)⁻¹ :=
          inv_anti₀ (by positivity) hpow
        have heq_rhs : (((δ / 2) * Real.exp (γ * (n : ℝ))) ^ m)⁻¹ =
            (δ / 2)⁻¹ ^ m * Real.exp (-(m : ℝ) * γ * (n : ℝ)) := by
          rw [mul_pow, mul_inv, inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]
          congr 2; ring
        rw [heq_rhs] at hinv
        refine hinv.trans ?_
        have hexp : Real.exp (-(m : ℝ) * γ * (n : ℝ)) ≤ Real.exp (-α * (n : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
      have htail1 : ‖f₀ - Pf‖ * ‖g₀‖ ≤
          (δ / 2)⁻¹ ^ m * Real.exp (-α * (n : ℝ)) * sobolevNorm m f₀ * sobolevNorm m g₀ := by
        have h1 := norm_sub_fourierTrunc_le N hf₀_sob
        have h2 := norm_le_sobolevNorm hg₀_sob
        have hnn1 : 0 ≤ ((1 + (N : ℝ)) ^ m)⁻¹ * sobolevNorm m f₀ := by
          have := sobolevNorm_nonneg m f₀; positivity
        calc
          ‖f₀ - Pf‖ * ‖g₀‖
              ≤ (((1 + (N : ℝ)) ^ m)⁻¹ * sobolevNorm m f₀) * sobolevNorm m g₀ :=
              mul_le_mul h1 h2 (norm_nonneg _) hnn1
          _ ≤ (((δ / 2)⁻¹ ^ m * Real.exp (-α * (n : ℝ))) * sobolevNorm m f₀) *
                sobolevNorm m g₀ := by
              have := sobolevNorm_nonneg m f₀; have := sobolevNorm_nonneg m g₀
              gcongr
          _ = (δ / 2)⁻¹ ^ m * Real.exp (-α * (n : ℝ)) * sobolevNorm m f₀ * sobolevNorm m g₀ := by
              ring
      have htail2 : ‖Pf‖ * ‖g₀ - Pg‖ ≤
          (δ / 2)⁻¹ ^ m * Real.exp (-α * (n : ℝ)) * sobolevNorm m f₀ * sobolevNorm m g₀ := by
        have h1 := (norm_fourierTrunc_le N f₀).trans (norm_le_sobolevNorm hf₀_sob)
        have h2 := norm_sub_fourierTrunc_le N hg₀_sob
        calc
          ‖Pf‖ * ‖g₀ - Pg‖
              ≤ sobolevNorm m f₀ * (((1 + (N : ℝ)) ^ m)⁻¹ * sobolevNorm m g₀) :=
              mul_le_mul h1 h2 (norm_nonneg _) (sobolevNorm_nonneg _ _)
          _ ≤ sobolevNorm m f₀ *
                (((δ / 2)⁻¹ ^ m * Real.exp (-α * (n : ℝ))) * sobolevNorm m g₀) := by
              have := sobolevNorm_nonneg m f₀; have := sobolevNorm_nonneg m g₀
              gcongr
          _ = (δ / 2)⁻¹ ^ m * Real.exp (-α * (n : ℝ)) * sobolevNorm m f₀ * sobolevNorm m g₀ := by
              ring
      have hmain' : torusCorrelation T Pf Pg n ≤
          C * Real.exp (-α * (n : ℝ)) * sobolevNorm m f₀ * sobolevNorm m g₀ := by
        refine hmain.trans ?_
        have h1 := norm_le_sobolevNorm hf₀_sob
        have h2 := norm_le_sobolevNorm hg₀_sob
        have hnn : 0 ≤ C * Real.exp (-α * (n : ℝ)) := by positivity
        have hnn2 : 0 ≤ ‖g₀‖ := norm_nonneg g₀
        have hnn3 : 0 ≤ sobolevNorm m f₀ := sobolevNorm_nonneg m f₀
        calc
          C * Real.exp (-α * (n : ℝ)) * ‖f₀‖ * ‖g₀‖
              = (C * Real.exp (-α * (n : ℝ))) * (‖f₀‖ * ‖g₀‖) := by ring
          _ ≤ (C * Real.exp (-α * (n : ℝ))) * (sobolevNorm m f₀ * sobolevNorm m g₀) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hnn2 hnn3) hnn
          _ = C * Real.exp (-α * (n : ℝ)) * sobolevNorm m f₀ * sobolevNorm m g₀ := by ring
      have hC_le : C_tail ≤ Cα := le_max_left _ _
      have htot : torusCorrelation T f₀ g₀ n ≤
          C_tail * Real.exp (-α * (n : ℝ)) * sobolevNorm m f₀ * sobolevNorm m g₀ := by
        dsimp [C_tail]
        linarith
      refine htot.trans ?_
      have := Real.exp_pos (-α * (n : ℝ))
      have := sobolevNorm_nonneg m f₀
      have := sobolevNorm_nonneg m g₀
      gcongr
  refine hstep_le.trans ?_
  have := Real.exp_pos (-α * (n : ℝ))
  have := sobolevNorm_nonneg m f
  have := sobolevNorm_nonneg m f₀
  have := sobolevNorm_nonneg m g₀
  gcongr

end SobolevTruncation

/-! ### 3. Periodic Smooth Functions, $C^m$ Norms, and $C^\infty$ Superexponential Mixing -/

section SmoothHierarchy

variable {d : ℕ}

/-- Predicate asserting that `f : UnitAddTorus (Fin d) → ℂ` is smooth ($C^\infty$), i.e., its
`ℤ^d`-periodic lift to `Fin d → ℝ` is `ContDiff ℝ ∞`. -/
def IsPeriodicSmooth (f : UnitAddTorus (Fin d) → ℂ) : Prop :=
  ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle))

/-- Definitional formula for `UnitAddTorus.IsPeriodicSmooth`. -/
lemma isPeriodicSmooth_def (f : UnitAddTorus (Fin d) → ℂ) :
    IsPeriodicSmooth f =
      ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle)) :=
  rfl

/-- Logical characterization of `UnitAddTorus.IsPeriodicSmooth`. -/
@[simp, grind =]
lemma isPeriodicSmooth_iff (f : UnitAddTorus (Fin d) → ℂ) :
    IsPeriodicSmooth f ↔
      ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle)) :=
  Iff.rfl

private lemma mem_smoothFunctions_of_isPeriodicSmooth {f : UnitAddTorus (Fin d) → ℂ}
    (hf : IsPeriodicSmooth f) : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) :=
  TauCeti.UnitAddTorus.mem_smoothFunctions.mpr hf

/-- Canonical $C^m$ norm of a function on `UnitAddTorus (Fin d)`: the supremum over
$0 \le j \le m$ and $x \in \mathbb{R}^d$ of $\|D^j \tilde f(x)\|$, where $\tilde f$ is the
$\mathbb{Z}^d$-periodic lift of $f$. -/
def periodicCmNorm (m : ℕ) (f : UnitAddTorus (Fin d) → ℂ) : ℝ :=
  Finset.sup' (Finset.range (m + 1)) Finset.nonempty_range_add_one fun j ↦
    sSup (Set.range fun x : Fin d → ℝ ↦
      ‖iteratedFDeriv ℝ j (fun y : Fin d → ℝ ↦ f fun i ↦ (y i : UnitAddCircle)) x‖)

/-- Definitional formula for `UnitAddTorus.periodicCmNorm`. -/
lemma periodicCmNorm_def (m : ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    periodicCmNorm m f =
      Finset.sup' (Finset.range (m + 1)) Finset.nonempty_range_add_one fun j ↦
        sSup (Set.range fun x : Fin d → ℝ ↦
          ‖iteratedFDeriv ℝ j (fun y : Fin d → ℝ ↦ f fun i ↦ (y i : UnitAddCircle)) x‖) :=
  rfl

/-- Nonnegativity of `UnitAddTorus.periodicCmNorm` for smooth functions. -/
lemma periodicCmNorm_nonneg (m : ℕ) {f : UnitAddTorus (Fin d) → ℂ} (hf : IsPeriodicSmooth f) :
    0 ≤ periodicCmNorm m f := by
  have hmem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ m)
  refine le_trans ?_ (Finset.le_sup' (f := fun j ↦
    sSup (Set.range fun x : Fin d → ℝ ↦
      ‖iteratedFDeriv ℝ j (fun y : Fin d → ℝ ↦ f fun i ↦ (y i : UnitAddCircle)) x‖)) hmem)
  obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_forall_norm_iteratedFDeriv_le f
    (hf.continuous_iteratedFDeriv (mod_cast le_top))
  have hbdd : BddAbove (Set.range fun x : Fin d → ℝ ↦
      ‖iteratedFDeriv ℝ 0 (fun y : Fin d → ℝ ↦ f fun i ↦ (y i : UnitAddCircle)) x‖) :=
    ⟨M, by rintro _ ⟨x, rfl⟩; exact hM x⟩
  exact (norm_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩)

private lemma derivBound_periodicCmNorm (m : ℕ) {f : UnitAddTorus (Fin d) → ℂ}
    (hf : IsPeriodicSmooth f) :
    TauCeti.UnitAddTorus.DerivBound m (periodicCmNorm m f) f := by
  rw [TauCeti.UnitAddTorus.derivBound_iff]
  intro j hj x
  have hmem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_forall_norm_iteratedFDeriv_le f
    (hf.continuous_iteratedFDeriv (mod_cast le_top))
  have hbdd : BddAbove (Set.range fun y : Fin d → ℝ ↦
      ‖iteratedFDeriv ℝ j (fun y : Fin d → ℝ ↦ f fun i ↦ (y i : UnitAddCircle)) y‖) :=
    ⟨M, by rintro _ ⟨y, rfl⟩; exact hM y⟩
  exact (le_csSup hbdd ⟨x, rfl⟩).trans (Finset.le_sup' (f := fun l ↦
    sSup (Set.range fun y : Fin d → ℝ ↦
      ‖iteratedFDeriv ℝ l (fun y : Fin d → ℝ ↦ f fun i ↦ (y i : UnitAddCircle)) y‖)) hmem)

/-- **Integration by parts for iterated coordinate derivatives.** If `f` is smooth on
`UnitAddTorus (Fin d)` and `g` is the function on `UnitAddTorus (Fin d)` whose lift is the
$m$-th partial derivative of the lift of `f` in coordinate direction `i`, then
`(2 * π * I * k i) ^ m * mFourierCoeff f k = mFourierCoeff g k`. -/
theorem mFourierCoeff_iteratedCoordDeriv {f g : UnitAddTorus (Fin d) → ℂ}
    (hf : IsPeriodicSmooth f) (m : ℕ) (i : Fin d)
    (hg : ∀ x : Fin d → ℝ,
      g (fun l ↦ (x l : UnitAddCircle)) =
        iteratedFDeriv ℝ m (fun y : Fin d → ℝ ↦ f fun l ↦ (y l : UnitAddCircle)) x
          (fun _ ↦ Pi.single i (1 : ℝ)))
    (k : Fin d → ℤ) :
    (2 * Real.pi * Complex.I * (k i : ℂ)) ^ m * mFourierCoeff f k = mFourierCoeff g k := by
  have hprod := TauCeti.UnitAddTorus.mFourierCoeff_eq_prod_smul_of_iteratedFDeriv
    (hf.of_le (mod_cast le_top)) (fun _ : Fin m ↦ Pi.single i (1 : ℝ)) hg k
  have hsum : ∑ l : Fin d, (k l : ℂ) * (((Pi.single i (1 : ℝ) : Fin d → ℝ) l : ℝ) : ℂ) = k i := by
    rw [Finset.sum_eq_single i (fun l _ hl ↦ by simp [hl]) (by simp)]
    simp
  rw [hsum, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hprod
  exact hprod.symm

/-- Canonical $L^2$ class of a smooth function on `UnitAddTorus (Fin d)`. -/
def smoothToLp {f : UnitAddTorus (Fin d) → ℂ} (hf : IsPeriodicSmooth f) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) :=
    isProbabilityMeasure_volume
  ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
    ⟨f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
      (TauCeti.UnitAddTorus.mem_smoothFunctions.mpr hf)⟩

/-- Definitional formula for `UnitAddTorus.smoothToLp`. -/
lemma smoothToLp_def {f : UnitAddTorus (Fin d) → ℂ} (hf : IsPeriodicSmooth f) :
    smoothToLp hf =
      have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) :=
        isProbabilityMeasure_volume
      ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
        ⟨f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
          (TauCeti.UnitAddTorus.mem_smoothFunctions.mpr hf)⟩ :=
  rfl

/-- Fourier coefficients of `smoothToLp hf` agree with those of `f`. -/
@[simp, grind =]
lemma mFourierCoeff_smoothToLp {f : UnitAddTorus (Fin d) → ℂ} (hf : IsPeriodicSmooth f)
    (k : Fin d → ℤ) :
    mFourierCoeff (smoothToLp hf : UnitAddTorus (Fin d) → ℂ) k = mFourierCoeff f k := by
  have hprob : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) :=
    isProbabilityMeasure_volume
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (ae_eq_rfl.smul (ContinuousMap.coeFn_toLp volume
    ⟨f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
      (mem_smoothFunctions_of_isPeriodicSmooth hf)⟩))

/-- Every smooth function on `UnitAddTorus (Fin d)` belongs to the Sobolev space $H^m$
for all $m$. -/
theorem isInSobolevSpace_smoothToLp (m : ℕ) {f : UnitAddTorus (Fin d) → ℂ}
    (hf : IsPeriodicSmooth f) :
    IsInSobolevSpace m (smoothToLp hf) := by
  rw [isInSobolevSpace_iff]
  have hmem := mem_smoothFunctions_of_isPeriodicSmooth hf
  have hsum_norm : Summable (fun k : Fin d → ℤ ↦
      ‖mFourierCoeff f k‖ * (1 + (d : ℝ) * ‖k‖) ^ (2 * m)) :=
    TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow hmem (Nat.cast_nonneg d) (2 * m)
  obtain ⟨M0, hM0⟩ := TauCeti.UnitAddTorus.exists_derivBound hmem 0
  have hcoeff_bd (k : Fin d → ℤ) : ‖mFourierCoeff f k‖ ≤ M0 :=
    TauCeti.UnitAddTorus.norm_mFourierCoeff_le (fun z ↦ by
      obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
      simpa [norm_iteratedFDeriv_zero] using hM0.norm_iteratedFDeriv_le le_rfl x) k
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (hsum_norm.mul_left M0)
  rw [mFourierCoeff_smoothToLp]
  have hl1 : (intL1Norm k : ℝ) ≤ (d : ℝ) * ‖k‖ := by
    rw [intL1Norm_def, Nat.cast_sum]
    calc
      ∑ i : Fin d, ((k i).natAbs : ℝ) ≤ ∑ _i : Fin d, ‖k‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi : ((k i).natAbs : ℝ) = ‖k i‖ := by
          rw [Int.norm_eq_abs, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [hi]
        exact norm_le_pi_norm k i
      _ = (d : ℝ) * ‖k‖ := by simp
  have hpow : ((1 + (intL1Norm k : ℝ)) ^ m) ^ 2 ≤ (1 + (d : ℝ) * ‖k‖) ^ (2 * m) := by
    rw [← pow_mul, mul_comm m 2]
    exact pow_le_pow_left₀ (by positivity) (by linarith) (2 * m)
  calc
    ((1 + (intL1Norm k : ℝ)) ^ m) ^ 2 * ‖mFourierCoeff f k‖ ^ 2
        = ‖mFourierCoeff f k‖ * (‖mFourierCoeff f k‖ * ((1 + (intL1Norm k : ℝ)) ^ m) ^ 2) := by
          ring
    _ ≤ M0 * (‖mFourierCoeff f k‖ * (1 + (d : ℝ) * ‖k‖) ^ (2 * m)) := by
        have hM0_nn : 0 ≤ M0 := hM0.nonneg
        have hcb : ‖mFourierCoeff f k‖ ≤ M0 := hcoeff_bd k
        gcongr

private lemma norm_toLp_le_of_bound (g : C(UnitAddTorus (Fin d), ℂ)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z, ‖g z‖ ≤ M) :
    ‖(have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) :=
        isProbabilityMeasure_volume
      ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ g)‖ ≤ M := by
  have hprob : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) :=
    isProbabilityMeasure_volume
  let u : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ g
  have hsq : ‖u‖ ^ 2 ≤ M ^ 2 := by
    have hinner : ‖u‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 ∂volume := by
      have h1 : (‖u‖ ^ 2 : ℝ) = (⟪u, u⟫_ℂ).re := by
        rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
      rw [h1, L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner u u)]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume g] with z hz
      rw [hz, RCLike.inner_apply, Complex.mul_conj', ← Complex.ofReal_pow,
        RCLike.re_eq_complex_re, Complex.ofReal_re]
    rw [hinner]
    calc
      ∫ z, ‖g z‖ ^ 2 ∂volume ≤ ∫ _z : UnitAddTorus (Fin d), M ^ 2 ∂volume := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrable_const _) (Eventually.of_forall fun z ↦
            pow_le_pow_left₀ (norm_nonneg _) (hM z) 2)
      _ = M ^ 2 := by simp [probReal_univ]
  nlinarith [norm_nonneg u]

/-- **Sobolev norm bounded by $C^m$ norm.** For every `m : ℕ`, there exists a constant
$C_{m, d} > 0$ depending only on $m$ and $d$ such that
$$\|f\|_{H^m} \le C_{m, d} \|f\|_{C^m}$$
for every smooth function $f$ on $\mathbb{T}^d$. -/
theorem sobolevNorm_le_const_mul_periodicCmNorm (m : ℕ) :
    ∃ C > 0, ∀ {f : UnitAddTorus (Fin d) → ℂ} (hf : IsPeriodicSmooth f),
      sobolevNorm m (smoothToLp hf) ≤ C * periodicCmNorm m f := by
  let C : ℝ := (d + 1 : ℝ) ^ m * Real.sqrt (1 + (d : ℝ))
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun {f} hf ↦ ?_⟩
  have hprob : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) :=
    isProbabilityMeasure_volume
  have hdb := derivBound_periodicCmNorm m hf
  have hM_nn : 0 ≤ periodicCmNorm m f := periodicCmNorm_nonneg m hf
  have hex_g (i : Fin d) : ∃ g : UnitAddTorus (Fin d) → ℂ, Continuous g ∧
      (∀ x : Fin d → ℝ, g (fun l ↦ (x l : UnitAddCircle)) =
        iteratedFDeriv ℝ m (fun y : Fin d → ℝ ↦ f fun l ↦ (y l : UnitAddCircle)) x
          (fun _ ↦ Pi.single i (1 : ℝ))) :=
    TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq_iteratedFDeriv f
      (hf.continuous_iteratedFDeriv (mod_cast le_top)) (fun _ ↦ Pi.single i (1 : ℝ))
  choose g hg_cont hg_eq using hex_g
  have hg_bd (i : Fin d) (z : UnitAddTorus (Fin d)) : ‖g i z‖ ≤ periodicCmNorm m f := by
    obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    rw [hg_eq i x]
    refine ((iteratedFDeriv ℝ m (fun y : Fin d → ℝ ↦ f fun l ↦ (y l : UnitAddCircle)) x).le_opNorm
      (fun _ ↦ Pi.single i (1 : ℝ))).trans ?_
    simpa [Pi.norm_single] using hdb.norm_iteratedFDeriv_le le_rfl x
  let gLp (i : Fin d) : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ ⟨g i, hg_cont i⟩
  have hgLp_norm (i : Fin d) : ‖gLp i‖ ≤ periodicCmNorm m f :=
    norm_toLp_le_of_bound ⟨g i, hg_cont i⟩ hM_nn (hg_bd i)
  have hf_norm : ‖smoothToLp hf‖ ≤ periodicCmNorm m f :=
    norm_toLp_le_of_bound
      ⟨f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
        (mem_smoothFunctions_of_isPeriodicSmooth hf)⟩
      hM_nn fun z ↦ by
        obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
        simpa [norm_iteratedFDeriv_zero] using hdb.norm_iteratedFDeriv_le (Nat.zero_le m) x
  have hfreq (k : Fin d → ℤ) :
      ((1 + (intL1Norm k : ℝ)) ^ m) ^ 2 * ‖mFourierCoeff f k‖ ^ 2 ≤
        ((d + 1 : ℝ) ^ m) ^ 2 *
          (‖mFourierCoeff f k‖ ^ 2 +
            ∑ i : Fin d, ‖mFourierCoeff (gLp i : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2) := by
    have hcoeff_g (i : Fin d) :
        ((k i).natAbs : ℝ) ^ m * ‖mFourierCoeff f k‖ ≤
          ‖mFourierCoeff (gLp i : UnitAddTorus (Fin d) → ℂ) k‖ := by
      have hcoe : mFourierCoeff (gLp i : UnitAddTorus (Fin d) → ℂ) k = mFourierCoeff (g i) k := by
        rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
          TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
        exact integral_congr_ae (ae_eq_rfl.smul
          (ContinuousMap.coeFn_toLp volume ⟨g i, hg_cont i⟩))
      rw [hcoe, ← mFourierCoeff_iteratedCoordDeriv hf m i (hg_eq i) k, norm_mul, norm_pow]
      have hfac : ‖(2 * Real.pi * Complex.I * (k i : ℂ))‖ = 2 * Real.pi * ((k i).natAbs : ℝ) := by
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [hfac]
      have h1 : ((k i).natAbs : ℝ) ≤ 2 * Real.pi * ((k i).natAbs : ℝ) := by
        nlinarith [Real.two_le_pi, Nat.cast_nonneg (α := ℝ) (k i).natAbs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 m) (norm_nonneg _)
    have hmax_sq : ((1 + (intL1Norm k : ℝ)) ^ m) ^ 2 ≤
        ((d + 1 : ℝ) ^ m) ^ 2 * (1 + ∑ i : Fin d, (((k i).natAbs : ℝ) ^ m) ^ 2) := by
      by_cases h1 : ∀ i : Fin d, ((k i).natAbs : ℝ) ≤ 1
      · have hle : 1 + (intL1Norm k : ℝ) ≤ (d + 1 : ℝ) := by
          rw [intL1Norm_def, Nat.cast_sum]
          have hs : ∑ i : Fin d, ((k i).natAbs : ℝ) ≤ (d : ℝ) := by
            calc
              ∑ i : Fin d, ((k i).natAbs : ℝ) ≤ ∑ _i : Fin d, (1 : ℝ) :=
                Finset.sum_le_sum fun i _ ↦ h1 i
              _ = (d : ℝ) := by simp
          linarith
        have hpow : ((1 + (intL1Norm k : ℝ)) ^ m) ^ 2 ≤ ((d + 1 : ℝ) ^ m) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hle m
          nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + (intL1Norm k : ℝ)) m]
        exact hpow.trans (le_mul_of_one_le_right (sq_nonneg _)
          (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      · push Not at h1
        have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
          let ⟨i, _⟩ := h1; ⟨i, Finset.mem_univ i⟩
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
          (fun i : Fin d ↦ ((k i).natAbs : ℝ)) hne
        have hge1 : 1 ≤ ((k i₀).natAbs : ℝ) := by
          obtain ⟨j, hj⟩ := h1
          exact hj.le.trans (hi₀ j (Finset.mem_univ j))
        have hle : 1 + (intL1Norm k : ℝ) ≤ (d + 1 : ℝ) * ((k i₀).natAbs : ℝ) := by
          rw [intL1Norm_def, Nat.cast_sum]
          have hs : ∑ i : Fin d, ((k i).natAbs : ℝ) ≤ (d : ℝ) * ((k i₀).natAbs : ℝ) := by
            calc
              ∑ i : Fin d, ((k i).natAbs : ℝ) ≤ ∑ _i : Fin d, ((k i₀).natAbs : ℝ) :=
                Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)
              _ = (d : ℝ) * ((k i₀).natAbs : ℝ) := by simp
          linarith
        have hpow : ((1 + (intL1Norm k : ℝ)) ^ m) ^ 2 ≤
            ((d + 1 : ℝ) ^ m) ^ 2 * (((k i₀).natAbs : ℝ) ^ m) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hle m
          rw [mul_pow] at this
          have hsq := pow_le_pow_left₀ (by positivity) this 2
          rwa [mul_pow] at hsq
        have hsingle : (((k i₀).natAbs : ℝ) ^ m) ^ 2 ≤
            1 + ∑ i : Fin d, (((k i).natAbs : ℝ) ^ m) ^ 2 :=
          (Finset.single_le_sum (f := fun i : Fin d ↦ (((k i).natAbs : ℝ) ^ m) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)).trans (le_add_of_nonneg_left zero_le_one)
        exact hpow.trans (mul_le_mul_of_nonneg_left hsingle (sq_nonneg _))
    calc
      ((1 + (intL1Norm k : ℝ)) ^ m) ^ 2 * ‖mFourierCoeff f k‖ ^ 2
          ≤ (((d + 1 : ℝ) ^ m) ^ 2 * (1 + ∑ i : Fin d, (((k i).natAbs : ℝ) ^ m) ^ 2)) *
              ‖mFourierCoeff f k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmax_sq (sq_nonneg _)
      _ = ((d + 1 : ℝ) ^ m) ^ 2 *
            (‖mFourierCoeff f k‖ ^ 2 +
              ∑ i : Fin d, (((k i).natAbs : ℝ) ^ m * ‖mFourierCoeff f k‖) ^ 2) := by
          rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]
          congr 2; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ((d + 1 : ℝ) ^ m) ^ 2 *
            (‖mFourierCoeff f k‖ ^ 2 +
              ∑ i : Fin d, ‖mFourierCoeff (gLp i : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2) := by
          gcongr with i _
          exact hcoeff_g i
  have hsum_rhs : Summable (fun k : Fin d → ℤ ↦
      ((d + 1 : ℝ) ^ m) ^ 2 *
        (‖mFourierCoeff (smoothToLp hf : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 +
          ∑ i : Fin d, ‖mFourierCoeff (gLp i : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2)) :=
    ((summable_sq_mFourierCoeff_vol (smoothToLp hf)).add
      (summable_sum fun i _ ↦ summable_sq_mFourierCoeff_vol (gLp i))).mul_left _
  have hsq : sobolevNormSq m (smoothToLp hf) ≤ (C * periodicCmNorm m f) ^ 2 := by
    rw [sobolevNormSq_def]
    calc
      (∑' k : Fin d → ℤ, ((1 + (intL1Norm k : ℝ)) ^ m) ^ 2 *
            ‖mFourierCoeff (smoothToLp hf : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2)
          ≤ ∑' k : Fin d → ℤ, ((d + 1 : ℝ) ^ m) ^ 2 *
              (‖mFourierCoeff (smoothToLp hf : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 +
                ∑ i : Fin d, ‖mFourierCoeff (gLp i : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2) := by
          refine (isInSobolevSpace_smoothToLp m hf).tsum_le_tsum (fun k ↦ ?_) hsum_rhs
          simpa only [mFourierCoeff_smoothToLp] using hfreq k
      _ = ((d + 1 : ℝ) ^ m) ^ 2 *
            (‖smoothToLp hf‖ ^ 2 + ∑ i : Fin d, ‖gLp i‖ ^ 2) := by
          rw [tsum_mul_left,
            (summable_sq_mFourierCoeff_vol (smoothToLp hf)).tsum_add
              (summable_sum fun i _ ↦ summable_sq_mFourierCoeff_vol (gLp i)),
            tsum_sq_mFourierCoeff_eq_norm_sq,
            Summable.tsum_finsetSum fun i _ ↦ summable_sq_mFourierCoeff_vol (gLp i)]
          congr 2
          refine Finset.sum_congr rfl fun i _ ↦ tsum_sq_mFourierCoeff_eq_norm_sq (gLp i)
      _ ≤ ((d + 1 : ℝ) ^ m) ^ 2 *
            (periodicCmNorm m f ^ 2 + ∑ _i : Fin d, periodicCmNorm m f ^ 2) := by
          have hf_sq : ‖smoothToLp hf‖ ^ 2 ≤ periodicCmNorm m f ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hf_norm 2
          have hg_sq : ∑ i : Fin d, ‖gLp i‖ ^ 2 ≤ ∑ _i : Fin d, periodicCmNorm m f ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hgLp_norm i) 2
          exact mul_le_mul_of_nonneg_left (add_le_add hf_sq hg_sq) (sq_nonneg _)
      _ = (C * periodicCmNorm m f) ^ 2 := by
          dsimp [C]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          ring
  calc
    sobolevNorm m (smoothToLp hf) = Real.sqrt (sobolevNormSq m (smoothToLp hf)) := rfl
    _ ≤ Real.sqrt ((C * periodicCmNorm m f) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = C * periodicCmNorm m f := Real.sqrt_sq (mul_nonneg hC.le hM_nn)

/-- **Mixing hierarchy (Analytic double-exponential $\implies$ $C^\infty$ superexponential).**
If a measure-preserving map $T : \mathbb{T}^d \to \mathbb{T}^d$ is double exponentially mixing on
$\mathcal{H}_\theta$ with exponent $\gamma > 0$, then for every $\alpha > 0$ and every integer
$m > \alpha / \gamma$, there exists $C_\alpha > 0$ such that
$$\mathcal{C}_{f, g}(n) \le C_\alpha e^{-\alpha n} \|f\|_{C^m} \|g\|_{C^m}$$
for all smooth $f, g \in C^\infty(\mathbb{T}^d)$ and all $n \ge 0$. -/
theorem smooth_superexpMixing_of_doubleExpMixing
    {T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)}
    (hT : MeasurePreserving T (volume : Measure (UnitAddTorus (Fin d))) volume)
    {θ C β γ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hC : 0 < C) (hβ : 0 < β) (hγ : 0 < γ)
    (hdem : ∀ (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))),
      IsInAnalyticSpace θ f → IsInAnalyticSpace θ g → ∀ n : ℕ,
        torusCorrelation T f g n ≤
          C * Real.exp (-β * Real.exp (γ * (n : ℝ))) * analyticNorm θ f * analyticNorm θ g)
    {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : α / γ < (m : ℝ)) :
    ∃ Cα > 0, ∀ {f g : UnitAddTorus (Fin d) → ℂ}
      (hf : IsPeriodicSmooth f) (hg : IsPeriodicSmooth g) (n : ℕ),
        torusCorrelation T (smoothToLp hf) (smoothToLp hg) n ≤
          Cα * Real.exp (-α * (n : ℝ)) * periodicCmNorm m f * periodicCmNorm m g := by
  obtain ⟨C₁, hC₁, hsob⟩ :=
    sobolev_superexpMixing_of_doubleExpMixing hT hθ0 hθ1 hC hβ hγ hdem hα hm
  obtain ⟨C₂, hC₂, hcm⟩ := sobolevNorm_le_const_mul_periodicCmNorm (d := d) m
  refine ⟨C₁ * C₂ ^ 2, by positivity, fun {f g} hf hg n ↦ ?_⟩
  have h1 := hsob (smoothToLp hf) (smoothToLp hg) (isInSobolevSpace_smoothToLp m hf)
    (isInSobolevSpace_smoothToLp m hg) n
  have h2 := hcm hf
  have h3 := hcm hg
  have hnn1 : 0 ≤ C₁ * Real.exp (-α * (n : ℝ)) := by positivity
  have hnn2 : 0 ≤ sobolevNorm m (smoothToLp hf) := sobolevNorm_nonneg m _
  have hnn3 : 0 ≤ sobolevNorm m (smoothToLp hg) := sobolevNorm_nonneg m _
  have hnn4 : 0 ≤ C₂ * periodicCmNorm m f := mul_nonneg hC₂.le (periodicCmNorm_nonneg m hf)
  calc
    torusCorrelation T (smoothToLp hf) (smoothToLp hg) n
        ≤ C₁ * Real.exp (-α * (n : ℝ)) * sobolevNorm m (smoothToLp hf) *
            sobolevNorm m (smoothToLp hg) := h1
    _ ≤ C₁ * Real.exp (-α * (n : ℝ)) * (C₂ * periodicCmNorm m f) *
          (C₂ * periodicCmNorm m g) := by
        gcongr
    _ = (C₁ * C₂ ^ 2) * Real.exp (-α * (n : ℝ)) * periodicCmNorm m f * periodicCmNorm m g := by
        ring

end SmoothHierarchy

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- **Negative witness**: the identity map on the nontrivial 1-torus `UnitAddTorus (Fin 1)` is
not double exponentially mixing for any exponent `γ > 0`. -/
theorem not_isDoubleExpMixing_id_fin_one :
    ¬ IsDoubleExpMixing (id : UnitAddTorus (Fin 1) → UnitAddTorus (Fin 1)) := by
  have hprob : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 1))) :=
    isProbabilityMeasure_volume
  rintro ⟨γ, _, _, θ, ⟨_, _⟩, C, hC, β, hβ, hbound⟩
  let k₁ : Fin 1 → ℤ := fun _ ↦ 1
  let f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 1))) := mFourierLpVol k₁
  have hf : IsInAnalyticSpace θ f := isInAnalyticSpace_mFourierLp θ k₁
  have hf_zm : IsZeroMean f := by
    rw [isZeroMean_iff]
    have h := mFourierCoeff_mFourierLpVol k₁ 0
    have hne : (0 : Fin 1 → ℤ) ≠ k₁ := fun heq ↦ by
      have := congrFun heq 0; simp [k₁] at this
    simpa [f, hne] using h
  have hcorr (n : ℕ) :
      torusCorrelation (id : UnitAddTorus (Fin 1) → UnitAddTorus (Fin 1)) f f n = 1 := by
    rw [torusCorrelation_def, Function.iterate_id, torusSingleCorrelation_of_isZeroMean hf_zm]
    have hint : (∫ z, f z * conj (f z) ∂volume) = 1 := by
      have hae : (fun z ↦ f z * conj (f z)) =ᵐ[volume] fun _ ↦ (1 : ℂ) := by
        filter_upwards [coeFn_mFourierLpVol k₁] with z hz
        rw [hz, mul_comm, Complex.conj_mul', norm_mFourier_apply]
        simp
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    dsimp only [id_eq]
    rw [hint, norm_one]
  have hlim : Tendsto (fun n : ℕ ↦
      C * Real.exp (-β * Real.exp (γ * (n : ℝ))) * analyticNorm θ f * analyticNorm θ f)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ -β * Real.exp (γ * (n : ℝ))) atTop atBot :=
      (Real.tendsto_exp_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop ‹0 < γ›)).const_mul_atTop_of_neg
        (neg_lt_zero.mpr hβ)
    have h2 := ((Real.tendsto_exp_atBot.comp h1).const_mul C).mul_const
      (analyticNorm θ f) |>.mul_const (analyticNorm θ f)
    simpa using h2
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 2) (by norm_num)
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    have := analyticNorm_nonneg θ f; positivity)] at hlt
  have hle := hbound f f hf hf N
  rw [hcorr N] at hle
  linarith

/-- **Positive witness**: on the nontrivial torus `UnitAddTorus (Fin 1)`, the Fourier mode
`mFourierLpVol (fun _ ↦ 1)` is a nonzero zero-mean element of $\mathcal{H}_{1/2}$ with exact
analytic norm `2`. -/
theorem exists_nontrivial_analytic_zeroMean_witness :
    Nontrivial (UnitAddTorus (Fin 1)) ∧
      ∃ f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 1))),
        f ≠ 0 ∧ IsZeroMean f ∧ IsInAnalyticSpace (1 / 2) f ∧ analyticNorm (1 / 2) f = 2 := by
  have hnt : Nontrivial (UnitAddTorus (Fin 1)) := by
    refine ⟨0, fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle), fun h ↦ ?_⟩
    have h0 := congrFun h 0
    simp only [Pi.zero_apply] at h0
    have hmem := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp h0.symm
    rcases hmem with ⟨z, hz⟩
    simp only [zsmul_eq_mul, mul_one] at hz
    have h2 : (2 : ℝ) * (z : ℝ) = 1 := by linarith
    have hz_int : 2 * z = 1 := by exact_mod_cast h2
    omega
  let k₁ : Fin 1 → ℤ := fun _ ↦ 1
  let f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 1))) := mFourierLpVol k₁
  have hnorm : analyticNorm (1 / 2) f = 2 := by
    rw [analyticNorm_mFourierLp (by norm_num : (0 : ℝ) < 1 / 2) k₁]
    have hl1 : intL1Norm k₁ = 1 := by simp [intL1Norm_def, k₁]
    rw [hl1]
    norm_num
  have hne0 : f ≠ 0 := by
    intro h0
    rw [h0, analyticNorm_zero] at hnorm
    norm_num at hnorm
  have hzm : IsZeroMean f := by
    rw [isZeroMean_iff]
    have h := mFourierCoeff_mFourierLpVol k₁ 0
    have hne : (0 : Fin 1 → ℤ) ≠ k₁ := fun heq ↦ by
      have := congrFun heq 0; simp [k₁] at this
    simpa [f, hne] using h
  exact ⟨hnt, f, hne0, hzm, isInAnalyticSpace_mFourierLp (1 / 2) k₁, hnorm⟩

end Witnesses

end UnitAddTorus
