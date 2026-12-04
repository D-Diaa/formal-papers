module

public import PaperLib.Analysis.FractionalPrimitiveEquations.PeriodicMultiplier
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley

import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.MeasureTheory.Integral.MaximalFunction
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Periodic Littlewood–Paley Dyadic Operators and Maximal Bounds

Periodic Littlewood–Paley dyadic blocks and low-pass projections on the one-dimensional unit torus
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`), their Poisson-summation convolution
representation via inverse Fourier transforms of Schwartz symbols, Young's $L^p(\mathbb{T})$
convolution inequality, and the $L^p(\mathbb{T})$ dyadic maximal inequality for $1 < p \le \infty$.

## Main declarations

- `dyadicBump`, `dyadicLowPassSymbol`, `dyadicBlockSymbol`: concrete radial smooth bump on
  $\mathbb{R}$ supported in $[-3/4, 3/4]$ with plateau $[-1/2, 1/2]$, low-pass cutoffs
  $\Phi_N(\xi) = \varphi(2^{-N}\xi)$, and inhomogeneous Littlewood–Paley blocks $\psi_j$.
- `periodicSchwartzOp`: periodic Fourier multiplier $T_\sigma f(x) = \sum_{k \in \mathbb{Z}}
  \sigma(k)\widehat{f}(k) e^{2\pi i k x}$ for $\sigma \in \mathcal{S}(\mathbb{R}, \mathbb{C})$.
- `periodicSchwartzOp_eq_integral_fourierInv`, `periodicSchwartzOp_eq_integral_fourierInv_sub`:
  Poisson-summation convolution formulas on $\mathbb{T}$.
- `eLpNorm_periodicSchwartzOp_le`: Young's inequality $\|T_\sigma f\|_{L^p(\mathbb{T})} \le
  \|\mathcal{F}^{-1}\sigma\|_{L^1(\mathbb{R})}\|f\|_{L^p(\mathbb{T})}$ for $1 \le p \le \infty$.
- `exists_eLpNorm_iSup_dyadicLowPass_le`, `exists_eLpNorm_iSup_dyadicBlock_le`: dyadic maximal
  bounds for $\sup_N |S_N f|$ and $\sup_j |\Delta_j f|$ in $L^p(\mathbb{T})$ for all
  $1 < p \le \infty$.
-/

@[expose] public section

namespace FractionalPrimitiveEquations

open MeasureTheory AddCircle Filter Set Metric
open scoped ENNReal NNReal FourierTransform SchwartzMap Topology

private lemma volume_eq_haar_dyadic :
    (volume : Measure UnitAddCircle) = (haarAddCircle : Measure UnitAddCircle) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-! ### Concrete Smooth Bump and Inhomogeneous Littlewood–Paley Symbols -/

/-- Smooth bump function on $\mathbb{R}$ centered at $0$ with inner radius $1/2$ and outer radius
$3/4$. On $\mathbb{Z}$, $\varphi(0) = 1$ and $\varphi(k) = 0$ for every $k \ne 0$. -/
noncomputable def dyadicBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

/-- Inner radius of `dyadicBump`. -/
@[simp] lemma dyadicBump_rIn : dyadicBump.rIn = 1 / 2 := rfl

/-- Outer radius of `dyadicBump`. -/
@[simp] lemma dyadicBump_rOut : dyadicBump.rOut = 3 / 4 := rfl

/-- Compact support of the rescaled low-pass bump $\xi \mapsto \varphi(2^{-N}\xi)$. -/
lemma hasCompactSupport_dyadicLowPass (N : ℕ) :
    HasCompactSupport (fun ξ : ℝ ↦ (dyadicBump (((2 : ℝ) ^ N)⁻¹ * ξ) : ℂ)) := by
  have h1 : HasCompactSupport (fun ξ : ℝ ↦ dyadicBump (((2 : ℝ) ^ N)⁻¹ * ξ)) := by
    have hne : ((2 : ℝ) ^ N)⁻¹ ≠ 0 := by positivity
    simpa [Function.comp_def, smul_eq_mul] using
      dyadicBump.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ _ hne)
  exact h1.comp_left Complex.ofReal_zero

/-- Smooth low-pass symbol $\Phi_N(\xi) = \varphi(2^{-N}\xi)$ as a complex Schwartz function. -/
noncomputable def dyadicLowPassSymbol (N : ℕ) : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_dyadicLowPass N).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (dyadicBump.contDiff.comp (contDiff_const.mul contDiff_id)))

/-- Pointwise evaluation of `dyadicLowPassSymbol`. -/
@[simp] lemma dyadicLowPassSymbol_apply (N : ℕ) (ξ : ℝ) :
    dyadicLowPassSymbol N ξ = (dyadicBump (((2 : ℝ) ^ N)⁻¹ * ξ) : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

/-- Inhomogeneous Littlewood–Paley dyadic block symbol $\psi_j \in \mathcal{S}(\mathbb{R},
\mathbb{C})$ built from `dyadicBump`. -/
noncomputable def dyadicBlockSymbol (j : ℕ) : 𝓢(ℝ, ℂ) :=
  ((dyadicBump.hasCompactSupport_inhomogeneousLittlewoodPaley j).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (dyadicBump.contDiff_inhomogeneousLittlewoodPaley j))

/-- Pointwise evaluation of `dyadicBlockSymbol`. -/
@[simp] lemma dyadicBlockSymbol_apply (j : ℕ) (ξ : ℝ) :
    dyadicBlockSymbol j ξ = (dyadicBump.inhomogeneousLittlewoodPaley j ξ : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

/-- At frequency scale $N$, $\Phi_N(\xi) = 1$ for $|\xi| \le 2^N / 2$. -/
lemma dyadicLowPassSymbol_eq_one_of_abs_le {N : ℕ} {ξ : ℝ} (hξ : |ξ| ≤ (2 : ℝ) ^ N * (1 / 2)) :
    dyadicLowPassSymbol N ξ = 1 := by
  rw [dyadicLowPassSymbol_apply]
  have hmem : ((2 : ℝ) ^ N)⁻¹ * ξ ∈ closedBall (0 : ℝ) dyadicBump.rIn := by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by positivity),
      dyadicBump_rIn, inv_mul_le_iff₀ (by positivity)]
    exact hξ
  rw [dyadicBump.one_of_mem_closedBall hmem, Complex.ofReal_one]

/-- At frequency scale $N$, $\Phi_N(\xi) = 0$ for $|\xi| \ge 2^N \cdot (3/4)$. -/
lemma dyadicLowPassSymbol_eq_zero_of_le_abs {N : ℕ} {ξ : ℝ} (hξ : (2 : ℝ) ^ N * (3 / 4) ≤ |ξ|) :
    dyadicLowPassSymbol N ξ = 0 := by
  rw [dyadicLowPassSymbol_apply]
  have hge : dyadicBump.rOut ≤ dist (((2 : ℝ) ^ N)⁻¹ * ξ) 0 := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by positivity),
      dyadicBump_rOut, le_inv_mul_iff₀ (by positivity)]
    exact hξ
  rw [dyadicBump.zero_of_le_dist hge, Complex.ofReal_zero]

/-- Uniform bound $\|\Phi_N(\xi)\| \le 1$ on the low-pass symbol. -/
lemma norm_dyadicLowPassSymbol_le_one (N : ℕ) (ξ : ℝ) : ‖dyadicLowPassSymbol N ξ‖ ≤ 1 := by
  rw [dyadicLowPassSymbol_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (dyadicBump.nonneg' _)]
  exact dyadicBump.le_one

/-- For every $\xi \in \mathbb{R}$, $\Phi_N(\xi) = 1$ for all sufficiently large $N$. -/
lemma eventually_dyadicLowPassSymbol_eq_one (ξ : ℝ) :
    ∀ᶠ N : ℕ in atTop, dyadicLowPassSymbol N ξ = 1 := by
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (2 * |ξ|) (one_lt_two (α := ℝ))
  refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ dyadicLowPassSymbol_eq_one_of_abs_le ?_⟩
  have hpow : (2 : ℝ) ^ N₀ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ one_le_two hN
  linarith

/-- The zeroth dyadic block coincides with the zeroth low-pass symbol. -/
lemma dyadicBlockSymbol_zero : dyadicBlockSymbol 0 = dyadicLowPassSymbol 0 := by
  ext ξ
  simp [dyadicBlockSymbol_apply, dyadicLowPassSymbol_apply]

/-- Each higher dyadic block is the difference $\psi_{j+1} = \Phi_{j+1} - \Phi_j$. -/
lemma dyadicBlockSymbol_succ_apply (j : ℕ) (ξ : ℝ) :
    dyadicBlockSymbol (j + 1) ξ = dyadicLowPassSymbol (j + 1) ξ - dyadicLowPassSymbol j ξ := by
  simp [dyadicBlockSymbol_apply, dyadicLowPassSymbol_apply,
    ContDiffBump.inhomogeneousLittlewoodPaley_succ_apply]

/-- Rescaling identity $\psi_{j+1}(\xi) = \psi_1(2^{-j}\xi)$. -/
lemma dyadicBlockSymbol_succ_eq_rescale (j : ℕ) (ξ : ℝ) :
    dyadicBlockSymbol (j + 1) ξ = dyadicBlockSymbol 1 (((2 : ℝ) ^ j)⁻¹ * ξ) := by
  simp [dyadicBlockSymbol_apply, ContDiffBump.inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply]

/-- Telescoping partial sum $\sum_{j=0}^N \psi_j(\xi) = \Phi_N(\xi)$. -/
lemma sum_dyadicBlockSymbol_range (N : ℕ) (ξ : ℝ) :
    ∑ j ∈ Finset.range (N + 1), dyadicBlockSymbol j ξ = dyadicLowPassSymbol N ξ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, dyadicBlockSymbol_succ_apply]
    ring

/-- On integers, $\psi_0(k) = \delta_{k, 0}$. -/
lemma dyadicBlockSymbol_zero_int (k : ℤ) :
    dyadicBlockSymbol 0 (k : ℝ) = if k = 0 then 1 else 0 := by
  rw [dyadicBlockSymbol_zero]
  split_ifs with hk
  · subst hk
    exact dyadicLowPassSymbol_eq_one_of_abs_le (by norm_num)
  · apply dyadicLowPassSymbol_eq_zero_of_le_abs
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    linarith

/-- Vanishing of $\psi_{j+1}(\xi)$ for $|\xi| \le 2^j / 2$. -/
lemma dyadicBlockSymbol_succ_eq_zero_of_abs_le {j : ℕ} {ξ : ℝ}
    (hξ : |ξ| ≤ (2 : ℝ) ^ j * (1 / 2)) : dyadicBlockSymbol (j + 1) ξ = 0 := by
  rw [dyadicBlockSymbol_apply, dyadicBump.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le]
  · simp
  · simpa [Real.norm_eq_abs, dyadicBump_rIn] using hξ

/-- Vanishing of $\psi_j(\xi)$ for $|\xi| \ge 2^j \cdot (3/4)$. -/
lemma dyadicBlockSymbol_eq_zero_of_le_abs {j : ℕ} {ξ : ℝ}
    (hξ : (2 : ℝ) ^ j * (3 / 4) ≤ |ξ|) : dyadicBlockSymbol j ξ = 0 := by
  rw [dyadicBlockSymbol_apply, dyadicBump.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm]
  · simp
  · simpa [Real.norm_eq_abs, dyadicBump_rOut] using hξ

/-! ### Periodic Schwartz Fourier Multipliers -/

/-- Periodic Fourier multiplier associated to a Schwartz symbol $\sigma \in \mathcal{S}(\mathbb{R},
\mathbb{C})$ acting on complex-valued profiles on $\mathbb{T}$. -/
noncomputable def periodicSchwartzOp (σ : 𝓢(ℝ, ℂ)) (f : UnitAddCircle → ℂ)
    (x : UnitAddCircle) : ℂ :=
  ∑' k : ℤ, σ (k : ℝ) * fourierCoeff (T := 1) f k * fourier (T := 1) k x

/-- Pointwise evaluation formula for `periodicSchwartzOp`. -/
@[simp] lemma periodicSchwartzOp_apply (σ : 𝓢(ℝ, ℂ)) (f : UnitAddCircle → ℂ)
    (x : UnitAddCircle) :
    periodicSchwartzOp σ f x =
      ∑' k : ℤ, σ (k : ℝ) * fourierCoeff (T := 1) f k * fourier (T := 1) k x := rfl

/-- Every Schwartz function on $\mathbb{R}$ is $\ell^1$-summable along $\mathbb{Z}$. -/
lemma summable_norm_schwartz_int (σ : 𝓢(ℝ, ℂ)) : Summable (fun k : ℤ ↦ ‖σ (k : ℝ)‖) := by
  have hbig := (σ.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite
  exact (summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two) hbig).norm

/-- Uniform bound $\|\widehat{f}(k)\| \le \int_{\mathbb{T}} \|f\|$ on Fourier coefficients. -/
lemma norm_fourierCoeff_le_integral_norm {f : UnitAddCircle → ℂ} (k : ℤ) :
    ‖fourierCoeff (T := 1) f k‖ ≤ ∫ x : UnitAddCircle, ‖f x‖ := by
  rw [fourierCoeff, ← volume_eq_haar_dyadic]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp

/-- Absolute summability of the Fourier series defining `periodicSchwartzOp`. -/
lemma summable_norm_periodicSchwartzOp_term (σ : 𝓢(ℝ, ℂ)) (f : UnitAddCircle → ℂ)
    (x : UnitAddCircle) :
    Summable (fun k : ℤ ↦ ‖σ (k : ℝ) * fourierCoeff (T := 1) f k * fourier (T := 1) k x‖) := by
  have hbd : ∀ k : ℤ,
      ‖σ (k : ℝ) * fourierCoeff (T := 1) f k * fourier (T := 1) k x‖ ≤
        (∫ y : UnitAddCircle, ‖f y‖) * ‖σ (k : ℝ)‖ := fun k ↦ by
    rw [norm_mul, norm_mul, fourier_apply, Circle.norm_coe, mul_one, mul_comm ‖σ (k : ℝ)‖]
    exact mul_le_mul_of_nonneg_right (norm_fourierCoeff_le_integral_norm k) (norm_nonneg _)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
    ((summable_norm_schwartz_int σ).mul_left _)

/-- Every `periodicSchwartzOp σ f` is continuous on $\mathbb{T}$. -/
theorem continuous_periodicSchwartzOp (σ : 𝓢(ℝ, ℂ)) (f : UnitAddCircle → ℂ) :
    Continuous (periodicSchwartzOp σ f) := by
  have hsum : Summable (fun k : ℤ ↦ (∫ y : UnitAddCircle, ‖f y‖) * ‖σ (k : ℝ)‖) :=
    (summable_norm_schwartz_int σ).mul_left _
  refine continuous_tsum
    (fun k ↦ continuous_const.mul (fourier (T := 1) k).continuous) hsum fun k x ↦ ?_
  rw [norm_mul, norm_mul, fourier_apply, Circle.norm_coe, mul_one, mul_comm ‖σ (k : ℝ)‖]
  exact mul_le_mul_of_nonneg_right (norm_fourierCoeff_le_integral_norm k) (norm_nonneg _)

/-- Every `periodicSchwartzOp σ f` belongs to $L^p(\mathbb{T})$ for every $p \in [0, \infty]$. -/
theorem memLp_periodicSchwartzOp (σ : 𝓢(ℝ, ℂ)) (f : UnitAddCircle → ℂ) (p : ℝ≥0∞) :
    MemLp (periodicSchwartzOp σ f) p volume := by
  have hcont := continuous_periodicSchwartzOp σ f
  rcases isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn with ⟨M, hM⟩
  exact MemLp.of_bound hcont.aestronglyMeasurable M (Eventually.of_forall fun x ↦ hM x (mem_univ x))

/-- Fourier coefficients of `periodicSchwartzOp σ f`:
$\widehat{T_\sigma f}(k) = \sigma(k)\widehat{f}(k)$. -/
theorem fourierCoeff_periodicSchwartzOp (σ : 𝓢(ℝ, ℂ)) (f : UnitAddCircle → ℂ) (k : ℤ) :
    fourierCoeff (T := 1) (periodicSchwartzOp σ f) k = σ (k : ℝ) * fourierCoeff (T := 1) f k := by
  have hM : Summable (fun j : ℤ ↦ ‖σ (j : ℝ) * fourierCoeff (T := 1) f j‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_norm_schwartz_int σ).mul_left (∫ y : UnitAddCircle, ‖f y‖))
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_fourierCoeff_le_integral_norm j) (norm_nonneg _)
  change ∫ x : UnitAddCircle, fourier (T := 1) (-k) x *
    (∑' j : ℤ, σ (j : ℝ) * fourierCoeff (T := 1) f j * fourier (T := 1) j x) ∂haarAddCircle = _
  simp_rw [← tsum_mul_left]
  rw [integral_tsum]
  · have hterm (j : ℤ) :
        (∫ x : UnitAddCircle, fourier (T := 1) (-k) x *
          (σ (j : ℝ) * fourierCoeff (T := 1) f j * fourier (T := 1) j x) ∂haarAddCircle) =
          if j = k then σ (k : ℝ) * fourierCoeff (T := 1) f k else 0 := by
      have hre : (fun x : UnitAddCircle ↦ fourier (T := 1) (-k) x *
          (σ (j : ℝ) * fourierCoeff (T := 1) f j * fourier (T := 1) j x)) =
          fun x ↦ (σ (j : ℝ) * fourierCoeff (T := 1) f j) *
            (fourier (T := 1) (-k) x * fourier (T := 1) j x) := by
        ext x; ring
      rw [hre, integral_const_mul]
      change (σ (j : ℝ) * fourierCoeff (T := 1) f j) * fourierCoeff (T := 1) (fourier j) k = _
      rw [fourierCoeff_fourier]
      split_ifs with hjk
      · subst hjk; simp
      · simp [Pi.single_eq_of_ne (Ne.symm hjk)]
    simp_rw [hterm, tsum_ite_eq]
  · exact fun j ↦ ((fourier (-k)).continuous.mul
      (continuous_const.mul (fourier j).continuous)).aestronglyMeasurable
  · refine (lt_of_le_of_lt (tsum_le_tsum fun j ↦ ?_) hM.tsum_ofReal_lt_top).ne
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal ‖σ (j : ℝ) * fourierCoeff (T := 1) f j‖)
      fun x ↦ ?_).trans_eq (by simp)
    rw [← ofReal_norm, norm_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul,
      fourier_apply, Circle.norm_coe, mul_one]

/-- Almost-everywhere equal profiles yield identical `periodicSchwartzOp` outputs. -/
lemma periodicSchwartzOp_congr_ae (σ : 𝓢(ℝ, ℂ)) {f g : UnitAddCircle → ℂ}
    (hfg : f =ᵐ[volume] g) : periodicSchwartzOp σ f = periodicSchwartzOp σ g := by
  rw [volume_eq_haar_dyadic] at hfg
  ext x
  simp only [periodicSchwartzOp, fourierCoeff_congr_ae hfg]

/-- Symbol linearity of `periodicSchwartzOp` under addition. -/
lemma periodicSchwartzOp_add_symbol (σ₁ σ₂ : 𝓢(ℝ, ℂ)) (f : UnitAddCircle → ℂ)
    (x : UnitAddCircle) :
    periodicSchwartzOp (σ₁ + σ₂) f x =
      periodicSchwartzOp σ₁ f x + periodicSchwartzOp σ₂ f x := by
  simp only [periodicSchwartzOp, add_apply, add_mul]
  exact (summable_norm_periodicSchwartzOp_term σ₁ f x).of_norm.tsum_add
    (summable_norm_periodicSchwartzOp_term σ₂ f x).of_norm

/-- Symbol linearity of `periodicSchwartzOp` under subtraction. -/
lemma periodicSchwartzOp_sub_symbol (σ₁ σ₂ : 𝓢(ℝ, ℂ)) (f : UnitAddCircle → ℂ)
    (x : UnitAddCircle) :
    periodicSchwartzOp (σ₁ - σ₂) f x =
      periodicSchwartzOp σ₁ f x - periodicSchwartzOp σ₂ f x := by
  simp only [periodicSchwartzOp, sub_apply, sub_mul]
  exact (summable_norm_periodicSchwartzOp_term σ₁ f x).of_norm.tsum_sub
    (summable_norm_periodicSchwartzOp_term σ₂ f x).of_norm

/-- Symbol linearity of `periodicSchwartzOp` under finite sums. -/
lemma periodicSchwartzOp_sum_symbol {ι : Type*} (s : Finset ι) (σ : ι → 𝓢(ℝ, ℂ))
    (f : UnitAddCircle → ℂ) (x : UnitAddCircle) :
    periodicSchwartzOp (∑ i ∈ s, σ i) f x = ∑ i ∈ s, periodicSchwartzOp (σ i) f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [periodicSchwartzOp]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, periodicSchwartzOp_add_symbol, ih]

/-- Finite-sum evaluation of `periodicSchwartzOp` when $\sigma$ vanishes off a finite set. -/
lemma periodicSchwartzOp_eq_finset_sum (σ : 𝓢(ℝ, ℂ)) (f : UnitAddCircle → ℂ)
    {s : Finset ℤ} (hs : ∀ k ∉ s, σ (k : ℝ) = 0) (x : UnitAddCircle) :
    periodicSchwartzOp σ f x =
      ∑ k ∈ s, σ (k : ℝ) * fourierCoeff (T := 1) f k * fourier (T := 1) k x := by
  rw [periodicSchwartzOp, tsum_eq_sum]
  intro k hk
  simp [hs k hk]

/-! ### Periodization and Poisson Summation Convolution Formula -/

/-- The quotient map $\mathbb{R} \to \mathbb{T}$ is periodic with period $1$. -/
lemma coe_add_int_unitAddCircle (x : ℝ) (n : ℤ) :
    ((x + n : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  have h1 : ((n : ℝ) : UnitAddCircle) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    simp
  rw [QuotientAddGroup.mk_add, h1, add_zero]

/-- Unit-interval Lebesgue lower integral of a $1$-periodic lift equals the torus lower integral. -/
private lemma lintegral_periodic_Ioc (a : ℝ) (F : UnitAddCircle → ℝ≥0∞) :
    ∫⁻ x in Ioc a (a + 1), F (x : UnitAddCircle) = ∫⁻ x : UnitAddCircle, F x :=
  AddCircle.lintegral_preimage 1 a F

/-- Lower integral of a $1$-periodic lift over an integer-endpoint interval $(a, b]$. -/
lemma lintegral_periodic_Ioc_int {a b : ℤ} (hab : a ≤ b) (F : UnitAddCircle → ℝ≥0∞) :
    ∫⁻ x in Ioc (a : ℝ) (b : ℝ), F (x : UnitAddCircle) =
      ((b - a).toNat : ℝ≥0∞) * ∫⁻ x : UnitAddCircle, F x := by
  induction b, hab using Int.leInduction with
  | base => simp
  | succ b hab ih =>
    have hsplit : Ioc (a : ℝ) ((b + 1 : ℤ) : ℝ) =
        Ioc (a : ℝ) (b : ℝ) ∪ Ioc (b : ℝ) ((b : ℝ) + 1) := by
      push_cast
      exact (Ioc_union_Ioc_eq_Ioc (by exact_mod_cast hab) (by linarith)).symm
    have hdisj : Disjoint (Ioc (a : ℝ) (b : ℝ)) (Ioc (b : ℝ) ((b : ℝ) + 1)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1
    rw [hsplit, lintegral_union measurableSet_Ioc hdisj, ih, lintegral_periodic_Ioc (b : ℝ) F]
    have hnat : ((b + 1 - a).toNat : ℝ≥0∞) = ((b - a).toNat : ℝ≥0∞) + 1 := by
      have h1 : (b + 1 - a).toNat = (b - a).toNat + 1 := by omega
      rw [h1, Nat.cast_add, Nat.cast_one]
    rw [hnat, add_mul, one_mul]

/-- Lower integral of a $1$-periodic lift over a symmetric interval $[-R, R]$,
$R \in \mathbb{N}$. -/
lemma lintegral_periodic_Icc_nat (R : ℕ) (F : UnitAddCircle → ℝ≥0∞) :
    ∫⁻ x in Icc (-(R : ℝ)) (R : ℝ), F (x : UnitAddCircle) =
      (2 * R : ℝ≥0∞) * ∫⁻ x : UnitAddCircle, F x := by
  have hae : (Icc (-(R : ℝ)) (R : ℝ) : Set ℝ) =ᵐ[volume]
      Ioc ((-(R : ℤ) : ℤ) : ℝ) ((R : ℤ) : ℝ) := by
    push_cast
    exact Ioc_ae_eq_Icc.symm
  rw [Measure.restrict_congr_set hae, lintegral_periodic_Ioc_int (by omega : -(R : ℤ) ≤ (R : ℤ))]
  have h2 : ((R : ℤ) - -(R : ℤ)).toNat = 2 * R := by omega
  rw [h2, Nat.cast_mul, Nat.cast_ofNat]

/-- The covering projection $\mathbb{R} \to \mathbb{T}$ is quasi-measure-preserving. -/
lemma quasiMeasurePreserving_coe_unitAddCircle :
    QuasiMeasurePreserving (fun z : ℝ ↦ (z : UnitAddCircle)) volume volume := by
  refine ⟨AddCircle.measurable_mk'.aemeasurable, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  have hcover : (⋃ n : ℤ, Ioc (n : ℝ) ((n : ℝ) + 1)) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
    exact ⟨⌈x⌉ - 1, by push_cast; linarith [Int.ceil_lt_add_one x],
      by push_cast; linarith [Int.le_ceil x]⟩
  rw [Measure.map_apply AddCircle.measurable_mk' hs]
  have hsub : ((fun z : ℝ ↦ (z : UnitAddCircle)) ⁻¹' s) =
      ⋃ n : ℤ, ((fun z : ℝ ↦ (z : UnitAddCircle)) ⁻¹' s ∩ Ioc (n : ℝ) ((n : ℝ) + 1)) := by
    rw [← inter_iUnion, hcover, inter_univ]
  rw [hsub, measure_iUnion_null_iff]
  intro n
  have hmp := AddCircle.measurePreserving_mk 1 (n : ℝ)
  have hpre := hmp.measure_preimage hs.nullMeasurableSet
  rw [Measure.restrict_apply (AddCircle.measurable_mk' hs)] at hpre
  exact hpre.trans h0

/-- The subtraction-projection map $(y, t) \mapsto (y - t : \mathbb{T})$ is
quasi-measure-preserving from $(\mathrm{volume}|_s) \times \mathrm{volume}$ to $\mathrm{volume}$. -/
lemma quasiMeasurePreserving_sub_coe_unitAddCircle (s : Set ℝ) :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ ((p.1 - p.2 : ℝ) : UnitAddCircle))
      ((volume.restrict s).prod volume) volume := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ ((p.1 - p.2 : ℝ) : UnitAddCircle)) :=
    AddCircle.measurable_mk'.comp (measurable_fst.sub measurable_snd)
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun u hu hu0 ↦ ?_⟩
  rw [Measure.map_apply hmeas hu, Measure.prod_apply (hmeas hu)]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left (hmeas hu))).mpr ?_
  refine Eventually.of_forall fun y ↦ ?_
  dsimp only
  have hmp : MeasurePreserving (fun t : ℝ ↦ y - t) volume volume :=
    Measure.measurePreserving_sub_left volume y
  have hpre : Prod.mk y ⁻¹' ((fun p : ℝ × ℝ ↦ ((p.1 - p.2 : ℝ) : UnitAddCircle)) ⁻¹' u) =
      (fun t : ℝ ↦ y - t) ⁻¹' ((fun z : ℝ ↦ (z : UnitAddCircle)) ⁻¹' u) := rfl
  rw [hpre, hmp.measure_preimage (AddCircle.measurable_mk' hu).nullMeasurableSet]
  have hq := quasiMeasurePreserving_coe_unitAddCircle.absolutelyContinuous hu0
  rwa [Measure.map_apply AddCircle.measurable_mk' hu] at hq

/-- Every Schwartz function on $\mathbb{R}$ satisfies a quadratic decay bound
$\|K(t)\| \le A / (1 + t^2)$. -/
lemma exists_schwartz_norm_le_div_one_add_sq (K : 𝓢(ℝ, ℂ)) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, ‖K t‖ ≤ A / (1 + t ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := K.decay' 0 0
  obtain ⟨C₂, hC₂⟩ := K.decay' 2 0
  have h0 : ∀ t : ℝ, ‖K t‖ ≤ C₀ := fun t ↦ by
    have h := hC₀ t
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact h
  have h2 : ∀ t : ℝ, t ^ 2 * ‖K t‖ ≤ C₂ := fun t ↦ by
    have h := hC₂ t
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] at h
    exact h
  have hC₀_nn : 0 ≤ C₀ := (norm_nonneg (K 0)).trans (h0 0)
  have hC₂_nn : 0 ≤ C₂ := by
    have h1 := h2 1
    rw [one_pow, one_mul] at h1
    exact (norm_nonneg (K 1)).trans h1
  refine ⟨C₀ + C₂ + 1, by positivity, fun t ↦ ?_⟩
  rw [le_div_iff₀ (by positivity)]
  nlinarith [h0 t, h2 t, norm_nonneg (K t)]

/-- Uniform bound on the periodization $\sum_{n \in \mathbb{Z}} \|K(u + n)\|$ of a Schwartz
function $K \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
lemma exists_tsum_norm_schwartz_add_int_le (K : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ,
      Summable (fun n : ℤ ↦ ‖K (u + n)‖) ∧ ∑' n : ℤ, ‖K (u + n)‖ ≤ C := by
  obtain ⟨A, hA_pos, hquad⟩ := exists_schwartz_norm_le_div_one_add_sq K
  set w : ℤ → ℝ := fun m ↦
    if m = 0 ∨ m = -1 then A
    else if 0 < m then A / (1 + (m : ℝ) ^ 2)
    else A / (1 + ((m + 1 : ℤ) : ℝ) ^ 2)
  have hw_nonneg : ∀ m : ℤ, 0 ≤ w m := fun m ↦ by
    simp only [w]
    split_ifs <;> positivity
  have hw_summable : Summable w := by
    have hinv : Summable (fun m : ℤ ↦ A / (1 + (m : ℝ) ^ 2)) := by
      have hp := Real.summable_abs_int_rpow one_lt_two
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        ((hp.mul_left A).add (summable_of_ne_finset_zero (s := {0})
          (f := fun k : ℤ ↦ if k = 0 then A else 0) (fun k hk ↦ by simp at hk; simp [hk])))
      by_cases hm : m = 0
      · subst hm; simp
      · simp only [hm, ↓reduceIte, add_zero]
        have hpos : (0 : ℝ) < |(m : ℝ)| ^ (2 : ℝ) := by
          have hmne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
          positivity
        rw [show (|(m : ℝ)| : ℝ) ^ (-2 : ℝ) = (|(m : ℝ)| ^ (2 : ℝ))⁻¹ by
          rw [Real.rpow_neg (abs_nonneg _)], ← div_eq_mul_inv]
        gcongr
        rw [Real.rpow_two, sq_abs]
        linarith
    have hinv_shift : Summable (fun m : ℤ ↦ A / (1 + ((m + 1 : ℤ) : ℝ) ^ 2)) :=
      (Equiv.addRight (1 : ℤ)).summable_iff.mpr hinv
    have hfin : Summable (fun m : ℤ ↦ if m = 0 ∨ m = -1 then A else 0) :=
      summable_of_ne_finset_zero (s := {0, -1}) fun m hm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [hm.1, hm.2]
    refine Summable.of_nonneg_of_le hw_nonneg (fun m ↦ ?_) ((hfin.add hinv).add hinv_shift)
    simp only [w]
    split_ifs <;> linarith [show 0 ≤ A / (1 + (m : ℝ) ^ 2) by positivity,
      show 0 ≤ A / (1 + ((m + 1 : ℤ) : ℝ) ^ 2) by positivity]
  have hw_tsum_nn : 0 ≤ ∑' m : ℤ, w m := tsum_nonneg hw_nonneg
  refine ⟨∑' m : ℤ, w m + 1, by linarith, fun u ↦ ?_⟩
  let q : ℤ := ⌊u⌋
  let r : ℝ := u - q
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le u)
  have hr1 : r < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one u)
  have hshift : ∀ m : ℤ, ‖K (u + ((Equiv.addRight (-q)) m : ℤ))‖ = ‖K (r + m)‖ := fun m ↦ by
    simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_neg, r]
    ring_nf
  have hle : ∀ m : ℤ, ‖K (r + m)‖ ≤ w m := fun m ↦ by
    simp only [w]
    split_ifs with h1 h2
    · exact (hquad _).trans (div_le_self (by positivity) (by nlinarith))
    · refine (hquad _).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
      have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast h2.le
      nlinarith
    · refine (hquad _).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
      push Not at h1 h2
      have hm2 : m ≤ -2 := by omega
      have hmr : r + m ≤ ((m + 1 : ℤ) : ℝ) := by
        push_cast; linarith
      have hm1_le : ((m + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : m + 1 ≤ 0)
      nlinarith
  have hsum_r : Summable (fun m : ℤ ↦ ‖K (r + m)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hw_summable
  have hsum_u : Summable (fun n : ℤ ↦ ‖K (u + n)‖) := by
    refine (Equiv.addRight (-q)).summable_iff.mp ?_
    simpa only [Function.comp_def, hshift] using hsum_r
  refine ⟨hsum_u, ?_⟩
  rw [← (Equiv.addRight (-q)).tsum_eq]
  simp_rw [hshift]
  exact (hsum_r.tsum_le_tsum hle hw_summable).trans (by linarith)

/-- Splitting a real Lebesgue integral into unit integer translates $(n, n + 1]$. -/
private lemma integral_eq_tsum_Ioc_add_int {g : ℝ → ℂ} (hg : Integrable g volume) :
    ∫ x : ℝ, g x = ∑' n : ℤ, ∫ v in Ioc (0 : ℝ) 1, g (v + n) := by
  have hcover : (⋃ n : ℤ, Ioc (n : ℝ) ((n : ℝ) + 1)) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
    exact ⟨⌈x⌉ - 1, by push_cast; linarith [Int.ceil_lt_add_one x],
      by push_cast; linarith [Int.le_ceil x]⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℤ ↦ Ioc (n : ℝ) ((n : ℝ) + 1)) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro x hxm hxn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      linarith [hxm.2, hxn.1]
    · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
      linarith [hxm.1, hxn.2]
  have hsplit : ∫ x : ℝ, g x = ∑' n : ℤ, ∫ x in Ioc (n : ℝ) ((n : ℝ) + 1), g x := by
    rw [← setIntegral_univ, ← hcover]
    exact integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj hg.integrableOn
  rw [hsplit]
  refine tsum_congr fun n ↦ ?_
  have hshift := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun v : ℝ ↦ (Ioc (n : ℝ) ((n : ℝ) + 1)).indicator g v) (n : ℝ)
  rw [integral_indicator measurableSet_Ioc] at hshift
  rw [← hshift]
  have hind : (fun v : ℝ ↦ (Ioc (n : ℝ) ((n : ℝ) + 1)).indicator g (v + n)) =
      (Ioc (0 : ℝ) 1).indicator (fun v : ℝ ↦ g (v + n)) := by
    ext v
    by_cases hv : v ∈ Ioc (0 : ℝ) 1
    · have hvn : v + n ∈ Ioc (n : ℝ) ((n : ℝ) + 1) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      simp [hv, hvn]
    · have hvn : v + n ∉ Ioc (n : ℝ) ((n : ℝ) + 1) :=
        fun h ↦ hv ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [hv, hvn]
  rw [hind, integral_indicator measurableSet_Ioc]

/-- Splitting a real Lebesgue lower integral into unit integer translates $(n, n + 1]$. -/
private lemma lintegral_eq_tsum_Ioc_add_int (g : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, g x = ∑' n : ℤ, ∫⁻ v in Ioc (0 : ℝ) 1, g (v + n) := by
  have hcover : (⋃ n : ℤ, Ioc (n : ℝ) ((n : ℝ) + 1)) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
    exact ⟨⌈x⌉ - 1, by push_cast; linarith [Int.ceil_lt_add_one x],
      by push_cast; linarith [Int.le_ceil x]⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℤ ↦ Ioc (n : ℝ) ((n : ℝ) + 1)) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro x hxm hxn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      linarith [hxm.2, hxn.1]
    · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
      linarith [hxm.1, hxn.2]
  have hsplit : ∫⁻ x : ℝ, g x = ∑' n : ℤ, ∫⁻ x in Ioc (n : ℝ) ((n : ℝ) + 1), g x := by
    conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← hcover]
    exact lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj g
  rw [hsplit]
  refine tsum_congr fun n ↦ ?_
  have hshift := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun v : ℝ ↦ (Ioc (n : ℝ) ((n : ℝ) + 1)).indicator g v) (n : ℝ)
  rw [lintegral_indicator measurableSet_Ioc] at hshift
  rw [← hshift]
  have hind : (fun v : ℝ ↦ (Ioc (n : ℝ) ((n : ℝ) + 1)).indicator g (v + n)) =
      (Ioc (0 : ℝ) 1).indicator (fun v : ℝ ↦ g (v + n)) := by
    ext v
    by_cases hv : v ∈ Ioc (0 : ℝ) 1
    · have hvn : v + n ∈ Ioc (n : ℝ) ((n : ℝ) + 1) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      simp [hv, hvn]
    · have hvn : v + n ∉ Ioc (n : ℝ) ((n : ℝ) + 1) :=
        fun h ↦ hv ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [hv, hvn]
  rw [hind, lintegral_indicator measurableSet_Ioc]

/-- **Poisson summation convolution identity** on $\mathbb{T}$: for any
$\sigma \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ and $f \in L^1(\mathbb{T}, \mathbb{C})$,
$(T_\sigma f)(y) = \int_{\mathbb{R}} (\mathcal{F}^{-1}\sigma)(y - z)\, f(z)\,dz$. -/
theorem periodicSchwartzOp_eq_integral_fourierInv (σ : 𝓢(ℝ, ℂ)) {f : UnitAddCircle → ℂ}
    (hf : Integrable f volume) (y : ℝ) :
    periodicSchwartzOp σ f (y : UnitAddCircle) =
      ∫ z : ℝ, (𝓕⁻ σ) (y - z) * f (z : UnitAddCircle) := by
  set K : 𝓢(ℝ, ℂ) := 𝓕⁻ σ
  obtain ⟨C_K, hCK_pos, hCK⟩ := exists_tsum_norm_schwartz_add_int_le K
  have hmeas_f : AEStronglyMeasurable (fun z : ℝ ↦ f (z : UnitAddCircle)) volume :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_coe_unitAddCircle
  have hmeas_K : Continuous (fun z : ℝ ↦ K (y - z)) :=
    K.continuous.comp (continuous_const.sub continuous_id)
  have hmeas_prod : AEStronglyMeasurable (fun z : ℝ ↦ K (y - z) * f (z : UnitAddCircle)) volume :=
    hmeas_K.aestronglyMeasurable.mul hmeas_f
  have hsum_enorm : ∀ v : ℝ, ∑' n : ℤ, ‖K (y - (v + n))‖ₑ ≤ ENNReal.ofReal C_K := fun v ↦ by
    rw [← (Equiv.neg ℤ).tsum_eq]
    have hre : ∀ m : ℤ, ‖K (y - (v + ((Equiv.neg ℤ) m : ℤ)))‖ₑ = ‖K ((y - v) + m)‖ₑ := fun m ↦ by
      simp only [Equiv.neg_apply, Int.cast_neg]
      ring_nf
    simp_rw [hre]
    have hsum := (hCK (y - v)).1
    have hle := (hCK (y - v)).2
    have hconv : ∑' m : ℤ, ‖K ((y - v) + m)‖ₑ = ENNReal.ofReal (∑' m : ℤ, ‖K ((y - v) + m)‖) := by
      simp_rw [← ofReal_norm]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum).symm
    rw [hconv]
    exact ENNReal.ofReal_le_ofReal hle
  have hfin_tsum : ∑' n : ℤ, ∫⁻ v in Ioc (0 : ℝ) 1,
      ‖K (y - (v + n)) * f (v : UnitAddCircle)‖ₑ ≠ ∞ := by
    have hswap : ∑' n : ℤ, ∫⁻ v in Ioc (0 : ℝ) 1,
        ‖K (y - (v + n)) * f (v : UnitAddCircle)‖ₑ =
        ∫⁻ v in Ioc (0 : ℝ) 1, (∑' n : ℤ, ‖K (y - (v + n))‖ₑ) * ‖f (v : UnitAddCircle)‖ₑ := by
      rw [← lintegral_tsum]
      · refine lintegral_congr fun v ↦ ?_
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun n ↦ eNorm_mul _ _
      · intro n
        have hmn : AEStronglyMeasurable
            (fun v : ℝ ↦ K (y - (v + n)) * f (v : UnitAddCircle)) (volume.restrict (Ioc 0 1)) :=
          (K.continuous.comp
            (continuous_const.sub (continuous_id.add continuous_const))).aestronglyMeasurable.mul
            hmeas_f.restrict
        exact hmn.eNorm
    rw [hswap]
    have hbound : ∫⁻ v in Ioc (0 : ℝ) 1,
        (∑' n : ℤ, ‖K (y - (v + n))‖ₑ) * ‖f (v : UnitAddCircle)‖ₑ ≤
        ENNReal.ofReal C_K * ∫⁻ x : UnitAddCircle, ‖f x‖ₑ := by
      calc ∫⁻ v in Ioc (0 : ℝ) 1,
            (∑' n : ℤ, ‖K (y - (v + n))‖ₑ) * ‖f (v : UnitAddCircle)‖ₑ
          ≤ ∫⁻ v in Ioc (0 : ℝ) 1, ENNReal.ofReal C_K * ‖f (v : UnitAddCircle)‖ₑ :=
            lintegral_mono fun v ↦ by gcongr; exact hsum_enorm v
        _ = ENNReal.ofReal C_K * ∫⁻ v in Ioc (0 : ℝ) 1, ‖f (v : UnitAddCircle)‖ₑ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal C_K * ∫⁻ x : UnitAddCircle, ‖f x‖ₑ := by
            rw [← lintegral_periodic_Ioc 0 (fun x ↦ ‖f x‖ₑ), zero_add]
    exact (hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)).ne
  have hint_prod : Integrable (fun z : ℝ ↦ K (y - z) * f (z : UnitAddCircle)) volume := by
    refine ⟨hmeas_prod, ?_⟩
    rw [HasFiniteIntegral, lintegral_eq_tsum_Ioc_add_int]
    have hper : ∀ n : ℤ, ∫⁻ v in Ioc (0 : ℝ) 1,
        ‖K (y - (v + n)) * f ((v + n : ℝ) : UnitAddCircle)‖ₑ =
        ∫⁻ v in Ioc (0 : ℝ) 1, ‖K (y - (v + n)) * f (v : UnitAddCircle)‖ₑ := fun n ↦ by
      refine lintegral_congr fun v ↦ ?_
      rw [coe_add_int_unitAddCircle]
    simp_rw [hper]
    exact lt_top_iff_ne_top.mpr hfin_tsum
  -- Step 1: Split the integral over `ℝ` into unit translates and swap sum and integral.
  have hstep1 : ∫ z : ℝ, K (y - z) * f (z : UnitAddCircle) =
      ∫ v in Ioc (0 : ℝ) 1, (∑' n : ℤ, K (y - (v + n))) * f (v : UnitAddCircle) := by
    rw [integral_eq_tsum_Ioc_add_int hint_prod]
    have hper : ∀ n : ℤ, ∫ v in Ioc (0 : ℝ) 1,
        K (y - (v + n)) * f ((v + n : ℝ) : UnitAddCircle) =
        ∫ v in Ioc (0 : ℝ) 1, K (y - (v + n)) * f (v : UnitAddCircle) := fun n ↦
      integral_congr_ae (Eventually.of_forall fun v ↦ by
        dsimp only; rw [coe_add_int_unitAddCircle])
    simp_rw [hper]
    rw [← integral_tsum]
    · refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [tsum_mul_right]
    · intro n
      exact (K.continuous.comp
        (continuous_const.sub (continuous_id.add continuous_const))).aestronglyMeasurable.mul
        hmeas_f.restrict
    · exact hfin_tsum
  -- Step 2: Apply Poisson summation to `K = 𝓕⁻ σ` at `y - v`.
  have hpoisson : ∀ v : ℝ, ∑' n : ℤ, K (y - (v + n)) =
      ∑' k : ℤ, σ (k : ℝ) * fourier (T := 1) k (y : UnitAddCircle) *
        fourier (T := 1) (-k) (v : UnitAddCircle) := fun v ↦ by
    rw [← (Equiv.neg ℤ).tsum_eq]
    have hre : ∀ m : ℤ, K (y - (v + ((Equiv.neg ℤ) m : ℤ))) = K ((y - v) + m) := fun m ↦ by
      simp only [Equiv.neg_apply, Int.cast_neg]
      ring_nf
    simp_rw [hre]
    rw [SchwartzMap.tsum_eq_tsum_fourier K (y - v)]
    refine tsum_congr fun k ↦ ?_
    have hFF : (𝓕 K) (k : ℝ) = σ (k : ℝ) :=
      congr_arg (fun g : 𝓢(ℝ, ℂ) ↦ g (k : ℝ)) (FourierTransform.fourier_fourierInv_eq σ)
    rw [hFF]
    have hsub : ((y - v : ℝ) : UnitAddCircle) = (y : UnitAddCircle) + (-(v : UnitAddCircle)) := by
      rw [sub_eq_add_neg, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg]
    rw [hsub, fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add,
      Circle.coe_mul, smul_neg, ← neg_smul]
    ring
  -- Step 3: Lift from `Ioc 0 1` to `UnitAddCircle` and swap the Fourier sum with the integral.
  rw [hstep1]
  simp_rw [hpoisson]
  have htorus : ∫ v in Ioc (0 : ℝ) 1,
      (∑' k : ℤ, σ (k : ℝ) * fourier (T := 1) k (y : UnitAddCircle) *
        fourier (T := 1) (-k) (v : UnitAddCircle)) * f (v : UnitAddCircle) =
      ∫ v : UnitAddCircle,
        (∑' k : ℤ, σ (k : ℝ) * fourier (T := 1) k (y : UnitAddCircle) *
          fourier (T := 1) (-k) v) * f v ∂haarAddCircle := by
    rw [← volume_eq_haar_dyadic]
    simpa [zero_add] using AddCircle.integral_preimage 1 0
      (fun v : UnitAddCircle ↦
        (∑' k : ℤ, σ (k : ℝ) * fourier (T := 1) k (y : UnitAddCircle) *
          fourier (T := 1) (-k) v) * f v)
  rw [htorus]
  have hfin_k : ∑' k : ℤ, ∫⁻ v : UnitAddCircle,
      ‖σ (k : ℝ) * fourier (T := 1) k (y : UnitAddCircle) *
        fourier (T := 1) (-k) v * f v‖ₑ ∂haarAddCircle ≠ ∞ := by
    have hfn : ∀ (m : ℤ) (z : UnitAddCircle), ‖fourier (T := 1) m z‖ₑ = 1 := fun m z ↦ by
      rw [← ofReal_norm, fourier_apply, Circle.norm_coe, ENNReal.ofReal_one]
    have hterm : ∀ k : ℤ, ∫⁻ v : UnitAddCircle,
        ‖σ (k : ℝ) * fourier (T := 1) k (y : UnitAddCircle) *
          fourier (T := 1) (-k) v * f v‖ₑ ∂haarAddCircle =
        ‖σ (k : ℝ)‖ₑ * ∫⁻ v : UnitAddCircle, ‖f v‖ₑ := fun k ↦ by
      rw [← volume_eq_haar_dyadic, ← lintegral_const_mul' _ _ eNorm_ne_top]
      refine lintegral_congr fun v ↦ ?_
      rw [eNorm_mul, eNorm_mul, eNorm_mul, hfn, hfn, mul_one, mul_one]
    simp_rw [hterm, ENNReal.tsum_mul_right]
    have hσ_lt : (∑' k : ℤ, ‖σ (k : ℝ)‖ₑ) < ∞ := by
      simp_rw [← ofReal_norm]
      exact (summable_norm_schwartz_int σ).tsum_ofReal_lt_top
    exact (ENNReal.mul_lt_top hσ_lt hf.2).ne
  have hswap_k : ∫ v : UnitAddCircle,
      (∑' k : ℤ, σ (k : ℝ) * fourier (T := 1) k (y : UnitAddCircle) *
        fourier (T := 1) (-k) v) * f v ∂haarAddCircle =
      ∑' k : ℤ, ∫ v : UnitAddCircle,
        σ (k : ℝ) * fourier (T := 1) k (y : UnitAddCircle) *
          fourier (T := 1) (-k) v * f v ∂haarAddCircle := by
    simp_rw [← tsum_mul_right]
    refine integral_tsum (fun k ↦ ?_) hfin_k
    rw [← volume_eq_haar_dyadic]
    exact (continuous_const.mul (fourier (T := 1) (-k)).continuous).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  rw [hswap_k, periodicSchwartzOp]
  refine (tsum_congr fun k ↦ ?_).symm
  have hre : (fun v : UnitAddCircle ↦
      σ (k : ℝ) * fourier (T := 1) k (y : UnitAddCircle) * fourier (T := 1) (-k) v * f v) =
      fun v ↦ (σ (k : ℝ) * fourier (T := 1) k (y : UnitAddCircle)) *
        (fourier (T := 1) (-k) v * f v) := by
    ext v; ring
  rw [hre, integral_const_mul]
  change (σ (k : ℝ) * fourier (T := 1) k (y : UnitAddCircle)) * fourierCoeff (T := 1) f k = _
  ring

/-- Shifted Poisson summation convolution identity:
$(T_\sigma f)(y) = \int_{\mathbb{R}} (\mathcal{F}^{-1}\sigma)(t)\, f(y - t)\,dt$. -/
theorem periodicSchwartzOp_eq_integral_fourierInv_sub (σ : 𝓢(ℝ, ℂ)) {f : UnitAddCircle → ℂ}
    (hf : Integrable f volume) (y : ℝ) :
    periodicSchwartzOp σ f (y : UnitAddCircle) =
      ∫ t : ℝ, (𝓕⁻ σ) t * f ((y - t : ℝ) : UnitAddCircle) := by
  rw [periodicSchwartzOp_eq_integral_fourierInv σ hf y]
  have hsub := integral_sub_left_eq_self
    (fun t : ℝ ↦ (𝓕⁻ σ) t * f ((y - t : ℝ) : UnitAddCircle)) volume y
  simpa [sub_sub_cancel] using hsub

/-! ### Young's Inequality and Kernel Scaling -/

/-- Young's convolution inequality for `periodicSchwartzOp`: for $1 \le p \le \infty$,
$\|T_\sigma f\|_{L^p(\mathbb{T})} \le \|\mathcal{F}^{-1}\sigma\|_{L^1(\mathbb{R})}
\|f\|_{L^p(\mathbb{T})}$. -/
theorem eLpNorm_periodicSchwartzOp_le (σ : 𝓢(ℝ, ℂ)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : UnitAddCircle → ℂ} (hf : MemLp f p volume) :
    eLpNorm (periodicSchwartzOp σ f) p volume ≤
      (∫⁻ t : ℝ, ‖(𝓕⁻ σ) t‖ₑ) * eLpNorm f p volume := by
  have hf1 : Integrable f volume := (hf.mono_exponent hp).integrable le_rfl
  set K : 𝓢(ℝ, ℂ) := 𝓕⁻ σ
  have hpt : ∀ y : ℝ, ‖periodicSchwartzOp σ f (y : UnitAddCircle)‖ₑ ≤
      ∫⁻ t : ℝ, ‖K t‖ₑ * ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ := fun y ↦ by
    rw [periodicSchwartzOp_eq_integral_fourierInv_sub σ hf1 y]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    exact lintegral_congr fun t ↦ eNorm_mul _ _
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top (continuous_periodicSchwartzOp σ f).aestronglyMeasurable,
      eLpNorm_exponent_top hf.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ ?_)
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine (hpt y).trans ?_
    have hae : ∀ᵐ t : ℝ, ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ ≤ eLpNormEssSup f volume := by
      have hae_T : ∀ᵐ z : UnitAddCircle, ‖f z‖ₑ ≤ eLpNormEssSup f volume :=
        ae_le_eLpNormEssSup
      have hae_R : ∀ᵐ u : ℝ, ‖f (u : UnitAddCircle)‖ₑ ≤ eLpNormEssSup f volume :=
        QuasiMeasurePreserving.ae quasiMeasurePreserving_coe_unitAddCircle hae_T
      exact (Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving.ae hae_R
    calc ∫⁻ t : ℝ, ‖K t‖ₑ * ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ
        ≤ ∫⁻ t : ℝ, ‖K t‖ₑ * eLpNormEssSup f volume :=
          lintegral_mono_ae (hae.mono fun t ht ↦ by gcongr)
      _ = (∫⁻ t : ℝ, ‖K t‖ₑ) * eLpNormEssSup f volume :=
          lintegral_mul_const _ K.continuous.measurable.eNorm
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hpr : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp_top hp
    have hpr0 : 0 < p.toReal := zero_lt_one.trans_le hpr
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      (continuous_periodicSchwartzOp σ f).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable]
    rw [← lintegral_periodic_Ioc 0 (fun x ↦ ‖periodicSchwartzOp σ f x‖ₑ ^ p.toReal), zero_add]
    have hmeas_prod : AEMeasurable
        (Function.uncurry fun y t : ℝ ↦ ‖K t‖ₑ * ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ)
        ((volume.restrict (Ioc 0 1)).prod volume) := by
      have h1 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖K p.2‖ₑ)
          ((volume.restrict (Ioc 0 1)).prod volume) :=
        (K.continuous.measurable.eNorm.comp measurable_snd).aemeasurable
      have h2 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖f ((p.1 - p.2 : ℝ) : UnitAddCircle)‖ₑ)
          ((volume.restrict (Ioc 0 1)).prod volume) :=
        hf.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_coe_unitAddCircle (Ioc 0 1))
      exact h1.mul h2
    calc (∫⁻ y in Ioc (0 : ℝ) 1, ‖periodicSchwartzOp σ f (y : UnitAddCircle)‖ₑ ^ p.toReal) ^
          (1 / p.toReal)
        ≤ (∫⁻ y in Ioc (0 : ℝ) 1,
            (∫⁻ t : ℝ, ‖K t‖ₑ * ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ) ^ p.toReal) ^
            (1 / p.toReal) := by
          refine ENNReal.rpow_le_rpow (lintegral_mono fun y ↦ ?_) (by positivity)
          exact ENNReal.rpow_le_rpow (hpt y) hpr0.le
      _ ≤ ∫⁻ t : ℝ, (∫⁻ y in Ioc (0 : ℝ) 1,
            (‖K t‖ₑ * ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ) ^ p.toReal) ^ (1 / p.toReal) :=
          TauCeti.lintegral_Lp_lintegral_le hmeas_prod hpr
      _ = ∫⁻ t : ℝ, ‖K t‖ₑ * (∫⁻ x : UnitAddCircle, ‖f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
          refine lintegral_congr fun t ↦ ?_
          have hpow : ∀ y : ℝ, (‖K t‖ₑ * ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ) ^ p.toReal =
              ‖K t‖ₑ ^ p.toReal * ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ ^ p.toReal := fun y ↦
            ENNReal.mul_rpow_of_nonneg _ _ hpr0.le
          simp_rw [hpow]
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpr0.le eNorm_ne_top),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hpr0.ne', ENNReal.rpow_one]
          congr 2
          have hshift := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
            (fun u : ℝ ↦ (Ioc (-t) (-t + 1)).indicator
              (fun z : ℝ ↦ ‖f (z : UnitAddCircle)‖ₑ ^ p.toReal) u) (-t)
          have hsub_ind : (fun y : ℝ ↦ (Ioc (-t) (-t + 1)).indicator
              (fun z : ℝ ↦ ‖f (z : UnitAddCircle)‖ₑ ^ p.toReal) (y + -t)) =
              (Ioc (0 : ℝ) 1).indicator
                (fun y : ℝ ↦ ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ ^ p.toReal) := by
            ext y
            by_cases hy : y ∈ Ioc (0 : ℝ) 1
            · have hyt : y + -t ∈ Ioc (-t) (-t + 1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
              simp [hy, hyt, sub_eq_add_neg]
            · have hyt : y + -t ∉ Ioc (-t) (-t + 1) :=
                fun h ↦ hy ⟨by linarith [h.1], by linarith [h.2]⟩
              simp [hy, hyt]
          rw [lintegral_indicator measurableSet_Ioc, hsub_ind,
            lintegral_indicator measurableSet_Ioc] at hshift
          rw [hshift, lintegral_periodic_Ioc (-t) (fun x ↦ ‖f x‖ₑ ^ p.toReal)]
      _ = (∫⁻ t : ℝ, ‖K t‖ₑ) * (∫⁻ x : UnitAddCircle, ‖f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
          lintegral_mul_const _ K.continuous.measurable.eNorm

/-- Scaling formula for the inverse Fourier transform of the dyadic low-pass symbol:
$(\mathcal{F}^{-1}\Phi_N)(t) = 2^N (\mathcal{F}^{-1}\Phi_0)(2^N t)$. -/
lemma fourierInv_dyadicLowPassSymbol (N : ℕ) (t : ℝ) :
    (𝓕⁻ (dyadicLowPassSymbol N)) t =
      (((2 : ℝ) ^ N : ℝ) : ℂ) * (𝓕⁻ (dyadicLowPassSymbol 0)) ((2 : ℝ) ^ N * t) := by
  have ha : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
    Real.fourierInv_eq']
  have hfun : (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))) *
      dyadicLowPassSymbol N ξ) =
      fun ξ : ℝ ↦ (fun u : ℝ ↦ Complex.exp
        (2 * Real.pi * Complex.I * ((u : ℂ) * (((2 : ℝ) ^ N * t : ℝ) : ℂ))) *
        dyadicLowPassSymbol 0 u) (((2 : ℝ) ^ N)⁻¹ * ξ) := by
    ext ξ
    dsimp only
    have hmul : ((((2 : ℝ) ^ N)⁻¹ * ξ : ℝ) : ℂ) * (((2 : ℝ) ^ N * t : ℝ) : ℂ) =
        (ξ : ℂ) * (t : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      field_simp [ha.ne']
    rw [hmul, dyadicLowPassSymbol_apply, dyadicLowPassSymbol_apply]
    simp
  have hsmul : ∀ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (ξ * t)) * Complex.I) •
      dyadicLowPassSymbol N ξ =
      Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))) * dyadicLowPassSymbol N ξ :=
    fun ξ ↦ by
      rw [smul_eq_mul]
      congr 2
      push_cast
      ring
  have hsmul0 : ∀ u : ℝ, Complex.exp (↑(2 * Real.pi * (u * ((2 : ℝ) ^ N * t))) * Complex.I) •
      dyadicLowPassSymbol 0 u =
      Complex.exp (2 * Real.pi * Complex.I * ((u : ℂ) * (((2 : ℝ) ^ N * t : ℝ) : ℂ))) *
        dyadicLowPassSymbol 0 u := fun u ↦ by
    rw [smul_eq_mul]
    congr 2
    push_cast
    ring
  simp_rw [RCLike.inner_apply, conj_trivial, mul_comm t, mul_comm ((2 : ℝ) ^ N * t), hsmul, hsmul0]
  rw [hfun, Measure.integral_comp_mul_left
    (fun u : ℝ ↦ Complex.exp
      (2 * Real.pi * Complex.I * ((u : ℂ) * (((2 : ℝ) ^ N * t : ℝ) : ℂ))) *
      dyadicLowPassSymbol 0 u) (((2 : ℝ) ^ N)⁻¹)]
  rw [inv_inv, abs_of_pos ha, Complex.real_smul]

/-! ### Dyadic Maximal Inequality on $\mathbb{T}$ -/

/-- Dyadic-shell domination of the Poisson-type kernel $2^N / (1 + (2^N t)^2)$ by the centered
Hardy–Littlewood maximal function on $\mathbb{R}$. -/
private lemma lintegral_poissonKernel_mul_le_maximalFunction (F : ℝ → ℂ) (N : ℕ) (y : ℝ) :
    ∫⁻ t : ℝ, ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) * ‖F (y - t)‖ₑ ≤
      10 * TauCeti.maximalFunction volume F y := by
  set r : ℝ := ((2 : ℝ) ^ N)⁻¹
  have hr : 0 < r := by positivity
  set S₀ : Set ℝ := ball (0 : ℝ) r
  set S : ℕ → Set ℝ := fun m ↦ {t : ℝ | (2 : ℝ) ^ m * r ≤ |t| ∧ |t| < (2 : ℝ) ^ (m + 1) * r}
  have hcover : (Set.univ : Set ℝ) ⊆ S₀ ∪ ⋃ m : ℕ, S m := by
    intro t _
    by_cases ht : |t| < r
    · exact Or.inl (by simpa [S₀, Metric.mem_ball, Real.dist_eq] using ht)
    · right
      push Not at ht
      have hpos : 1 ≤ |t| / r := (one_le_div hr).mpr ht
      obtain ⟨m, hm1, hm2⟩ :
          ∃ m : ℕ, (2 : ℝ) ^ m ≤ |t| / r ∧ |t| / r < (2 : ℝ) ^ (m + 1) := by
        obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (|t| / r) (one_lt_two (α := ℝ))
        have hex : ∃ k : ℕ, |t| / r < (2 : ℝ) ^ k := ⟨k, hk⟩
        let k₀ := Nat.find hex
        have hk₀_spec : |t| / r < (2 : ℝ) ^ k₀ := Nat.find_spec hex
        have hk₀_pos : 0 < k₀ := by
          by_contra h0
          have hk0 : k₀ = 0 := Nat.eq_zero_of_not_pos h0
          rw [hk0, pow_zero] at hk₀_spec
          linarith
        refine ⟨k₀ - 1, ?_, ?_⟩
        · by_contra hlt
          push Not at hlt
          exact Nat.find_min hex (Nat.sub_lt hk₀_pos one_pos) hlt
        · rwa [Nat.sub_add_cancel hk₀_pos]
      refine mem_iUnion.mpr ⟨m, ?_, ?_⟩
      · exact (le_div_iff₀ hr).mp hm1
      · exact (div_lt_iff₀ hr).mp hm2
  have hball_bound : ∀ ρ : ℝ, 0 < ρ →
      ∫⁻ t in ball (0 : ℝ) ρ, ‖F (y - t)‖ₑ ≤
        ENNReal.ofReal (2 * ρ) * TauCeti.maximalFunction volume F y := fun ρ hρ ↦ by
    have hshift : ∫⁻ t in ball (0 : ℝ) ρ, ‖F (y - t)‖ₑ = ∫⁻ u in ball y ρ, ‖F u‖ₑ := by
      have hmp := Measure.measurePreserving_sub_left volume y
      have hpre : (fun t : ℝ ↦ y - t) ⁻¹' ball y ρ = ball (0 : ℝ) ρ := by
        ext t
        simp [Metric.mem_ball]
      rw [← hpre]
      exact MeasurePreserving.setLIntegral_comp_preimage_emb hmp
        (Homeomorph.subLeft y).measurableEmbedding (fun u ↦ ‖F u‖ₑ) (ball y ρ)
    rw [hshift]
    have hvol : volume (ball y ρ) = ENNReal.ofReal (2 * ρ) := by rw [Real.volume_ball]
    calc ∫⁻ u in ball y ρ, ‖F u‖ₑ
        ≤ volume (ball y ρ) * TauCeti.maximalFunction volume F y :=
          TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hρ measure_ball_lt_top.ne
      _ = ENNReal.ofReal (2 * ρ) * TauCeti.maximalFunction volume F y := by rw [hvol]
  have hS₀ : ∫⁻ t in S₀,
      ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) * ‖F (y - t)‖ₑ ≤
      2 * TauCeti.maximalFunction volume F y := by
    calc ∫⁻ t in S₀,
          ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) * ‖F (y - t)‖ₑ
        ≤ ∫⁻ t in S₀, ENNReal.ofReal ((2 : ℝ) ^ N) * ‖F (y - t)‖ₑ := by
          refine lintegral_mono fun t ↦ ?_
          gcongr
          exact div_le_self (by positivity) (by nlinarith)
      _ = ENNReal.ofReal ((2 : ℝ) ^ N) * ∫⁻ t in ball (0 : ℝ) r, ‖F (y - t)‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ N) *
            (ENNReal.ofReal (2 * r) * TauCeti.maximalFunction volume F y) := by
          gcongr
          exact hball_bound r hr
      _ = 2 * TauCeti.maximalFunction volume F y := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          have h2 : (2 : ℝ) ^ N * (2 * r) = 2 := by
            simp only [r]; field_simp
          rw [h2, ENNReal.ofReal_ofNat]
  have hSm : ∀ m : ℕ, ∫⁻ t in S m,
      ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) * ‖F (y - t)‖ₑ ≤
      ENNReal.ofReal (4 / (2 : ℝ) ^ m) * TauCeti.maximalFunction volume F y := fun m ↦ by
    have hsub : S m ⊆ ball (0 : ℝ) ((2 : ℝ) ^ (m + 1) * r) := fun t ht ↦ by
      simpa [Metric.mem_ball, Real.dist_eq] using ht.2
    have hker : ∀ t ∈ S m, (2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2) ≤
        (2 : ℝ) ^ N / ((2 : ℝ) ^ m) ^ 2 := fun t ht ↦ by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have habs : (2 : ℝ) ^ m ≤ |(2 : ℝ) ^ N * t| := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have h1 : (2 : ℝ) ^ m * ((2 : ℝ) ^ N)⁻¹ ≤ |t| := ht.1
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N)
        have hcancel : (2 : ℝ) ^ N * ((2 : ℝ) ^ m * ((2 : ℝ) ^ N)⁻¹) = (2 : ℝ) ^ m := by
          field_simp
        linarith
      have hsq : ((2 : ℝ) ^ m) ^ 2 ≤ ((2 : ℝ) ^ N * t) ^ 2 := by
        rw [← sq_abs ((2 : ℝ) ^ N * t)]
        exact sq_le_sq' (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]) habs
      linarith
    have hρ : 0 < (2 : ℝ) ^ (m + 1) * r := by positivity
    calc ∫⁻ t in S m,
          ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) * ‖F (y - t)‖ₑ
        ≤ ∫⁻ t in S m, ENNReal.ofReal ((2 : ℝ) ^ N / ((2 : ℝ) ^ m) ^ 2) * ‖F (y - t)‖ₑ := by
          refine setLIntegral_mono_ae' ?_ (Eventually.of_forall fun t ht ↦ ?_)
          · exact (measurableSet_le measurable_const continuous_abs.measurable).inter
              (measurableSet_lt continuous_abs.measurable measurable_const)
          · have hk := ENNReal.ofReal_le_ofReal (hker t ht)
            gcongr
      _ ≤ ∫⁻ t in ball (0 : ℝ) ((2 : ℝ) ^ (m + 1) * r),
            ENNReal.ofReal ((2 : ℝ) ^ N / ((2 : ℝ) ^ m) ^ 2) * ‖F (y - t)‖ₑ :=
          lintegral_mono_set hsub
      _ = ENNReal.ofReal ((2 : ℝ) ^ N / ((2 : ℝ) ^ m) ^ 2) *
            ∫⁻ t in ball (0 : ℝ) ((2 : ℝ) ^ (m + 1) * r), ‖F (y - t)‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ N / ((2 : ℝ) ^ m) ^ 2) *
            (ENNReal.ofReal (2 * ((2 : ℝ) ^ (m + 1) * r)) *
              TauCeti.maximalFunction volume F y) := by
          gcongr
          exact hball_bound _ hρ
      _ = ENNReal.ofReal (4 / (2 : ℝ) ^ m) * TauCeti.maximalFunction volume F y := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          simp only [r, pow_succ]
          field_simp
          ring
  have hgeom : ∑' m : ℕ, ENNReal.ofReal (4 / (2 : ℝ) ^ m) = 8 := by
    have hsum : HasSum (fun m : ℕ ↦ (4 : ℝ) * ((2 : ℝ)⁻¹) ^ m) 8 := by
      have hg := hasSum_geometric_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
      have hmul := hg.mul_left 4
      convert hmul using 1
      norm_num
    have hre : (fun m : ℕ ↦ ENNReal.ofReal (4 / (2 : ℝ) ^ m)) =
        fun m : ℕ ↦ ENNReal.ofReal ((4 : ℝ) * ((2 : ℝ)⁻¹) ^ m) := by
      ext m
      rw [div_eq_mul_inv, inv_pow]
    rw [hre, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable, hsum.tsum_eq]
    norm_num
  calc ∫⁻ t : ℝ, ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) * ‖F (y - t)‖ₑ
      = ∫⁻ t in (Set.univ : Set ℝ),
          ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) * ‖F (y - t)‖ₑ := by
        rw [Measure.restrict_univ]
    _ ≤ ∫⁻ t in S₀ ∪ ⋃ m : ℕ, S m,
          ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) * ‖F (y - t)‖ₑ :=
        lintegral_mono_set hcover
    _ ≤ (∫⁻ t in S₀,
          ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) * ‖F (y - t)‖ₑ) +
        ∑' m : ℕ, ∫⁻ t in S m,
          ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) * ‖F (y - t)‖ₑ := by
        refine (lintegral_union_le _ _ _).trans ?_
        gcongr
        exact lintegral_iUnion_le _ _
    _ ≤ 2 * TauCeti.maximalFunction volume F y +
        ∑' m : ℕ, ENNReal.ofReal (4 / (2 : ℝ) ^ m) * TauCeti.maximalFunction volume F y :=
        add_le_add hS₀ (tsum_le_tsum hSm)
    _ = 10 * TauCeti.maximalFunction volume F y := by
        rw [ENNReal.tsum_mul_right, hgeom, ← add_mul]
        norm_num

/-- Far-tail bound: for $|t| > 1/2$, the periodic kernel tail is dominated uniformly in $N$ and $y$
by a constant multiple of $\|f\|_{L^1(\mathbb{T})}$. -/
private lemma lintegral_poissonKernel_far_le (f : UnitAddCircle → ℂ) (N : ℕ) (y : ℝ) :
    ∫⁻ t in {t : ℝ | (1 / 2 : ℝ) < |t|},
      ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) *
        ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ ≤
      (∑' n : ℤ, ENNReal.ofReal (if n = 0 then 0 else 4 / (n : ℝ) ^ 2)) *
        ∫⁻ x : UnitAddCircle, ‖f x‖ₑ := by
  set U : ℤ → Set ℝ := fun n ↦ if n = 0 then ∅ else Ioc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)
  have hcover : {t : ℝ | (1 / 2 : ℝ) < |t|} ⊆ ⋃ n : ℤ, U n := by
    intro t ht
    let n : ℤ := ⌈t - 1 / 2⌉
    have hn1 : (n : ℝ) - 1 / 2 < t := by
      have hlt : (n : ℝ) - 1 < t - 1 / 2 := sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one (t - 1 / 2))
      linarith
    have hn2 : t ≤ (n : ℝ) + 1 / 2 := by
      have hceil : t - 1 / 2 ≤ (n : ℝ) := Int.le_ceil (t - 1 / 2)
      linarith
    have hn0 : n ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero] at hn1 hn2
      have habs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith [Set.mem_ofPred.mp ht]
    refine mem_iUnion.mpr ⟨n, ?_⟩
    simp only [U, hn0, ↓reduceIte, mem_Ioc]
    exact ⟨hn1, hn2⟩
  have hpiece : ∀ n : ℤ, ∫⁻ t in U n,
      ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) *
        ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ ≤
      ENNReal.ofReal (if n = 0 then 0 else 4 / (n : ℝ) ^ 2) *
        ∫⁻ x : UnitAddCircle, ‖f x‖ₑ := fun n ↦ by
    by_cases hn : n = 0
    · simp [U, hn]
    · simp only [U, hn, ↓reduceIte]
      have hker : ∀ t ∈ Ioc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
          (2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2) ≤ 4 / (n : ℝ) ^ 2 := fun t ht ↦ by
        have habs_n : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        have habs_t : |(n : ℝ)| / 2 ≤ |t| := by
          have hdist : |t - (n : ℝ)| ≤ 1 / 2 :=
            abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have htri : |(n : ℝ)| - |t| ≤ |t - (n : ℝ)| := by
            have h := abs_sub_abs_le_abs_sub (n : ℝ) t
            rwa [abs_sub_comm] at h
          linarith
        have ht_pos : 0 < |t| := by linarith
        have ht_sq_pos : 0 < t ^ 2 := by rw [← sq_abs]; positivity
        have hn_sq_pos : 0 < (n : ℝ) ^ 2 := by rw [← sq_abs]; positivity
        have ht_sq : (n : ℝ) ^ 2 / 4 ≤ t ^ 2 := by
          rw [← sq_abs t, ← sq_abs (n : ℝ)]
          nlinarith
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ one_le_two
        have h1 : (2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2) ≤ 1 / t ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) ht_sq_pos]
          have hsq2 : (2 : ℝ) ^ N ≤ ((2 : ℝ) ^ N) ^ 2 := by nlinarith
          nlinarith [sq_nonneg t]
        have h2 : 1 / t ^ 2 ≤ 4 / (n : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ ht_sq_pos hn_sq_pos]
          linarith
        exact h1.trans h2
      calc ∫⁻ t in Ioc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
            ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) *
              ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ
          ≤ ∫⁻ t in Ioc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
              ENNReal.ofReal (4 / (n : ℝ) ^ 2) * ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ := by
            refine setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun t ht ↦ ?_)
            have hk := ENNReal.ofReal_le_ofReal (hker t ht)
            gcongr
        _ = ENNReal.ofReal (4 / (n : ℝ) ^ 2) *
              ∫⁻ t in Ioc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
                ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (4 / (n : ℝ) ^ 2) * ∫⁻ x : UnitAddCircle, ‖f x‖ₑ := by
            congr 1
            have hmp := Measure.measurePreserving_sub_left volume y
            have hpre : (fun t : ℝ ↦ y - t) ⁻¹'
                Ico (y - ((n : ℝ) + 1 / 2)) (y - ((n : ℝ) - 1 / 2)) =
                Ioc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) := by
              ext t
              simp only [mem_preimage, mem_Ico, mem_Ioc]
              constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
            rw [← hpre, MeasurePreserving.setLIntegral_comp_preimage_emb hmp
              (Homeomorph.subLeft y).measurableEmbedding
              (fun z ↦ ‖f (z : UnitAddCircle)‖ₑ) _]
            have hae : (Ico (y - ((n : ℝ) + 1 / 2)) (y - ((n : ℝ) - 1 / 2)) : Set ℝ) =ᵐ[volume]
                Ioc (y - ((n : ℝ) + 1 / 2)) ((y - ((n : ℝ) + 1 / 2)) + 1) := by
              have hend : y - ((n : ℝ) - 1 / 2) = (y - ((n : ℝ) + 1 / 2)) + 1 := by ring
              rw [hend]
              exact Ico_ae_eq_Ioc
            rw [Measure.restrict_congr_set hae]
            exact lintegral_periodic_Ioc (y - ((n : ℝ) + 1 / 2)) (fun x ↦ ‖f x‖ₑ)
  calc ∫⁻ t in {t : ℝ | (1 / 2 : ℝ) < |t|},
        ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) *
          ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ
      ≤ ∫⁻ t in ⋃ n : ℤ, U n,
          ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) *
            ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ := lintegral_mono_set hcover
    _ ≤ ∑' n : ℤ, ∫⁻ t in U n,
          ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) *
            ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ := lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℤ, ENNReal.ofReal (if n = 0 then 0 else 4 / (n : ℝ) ^ 2) *
          ∫⁻ x : UnitAddCircle, ‖f x‖ₑ := tsum_le_tsum hpiece
    _ = (∑' n : ℤ, ENNReal.ofReal (if n = 0 then 0 else 4 / (n : ℝ) ^ 2)) *
          ∫⁻ x : UnitAddCircle, ‖f x‖ₑ := ENNReal.tsum_mul_right

/-- **Dyadic low-pass maximal inequality on $\mathbb{T}$**: for every $1 < p \le \infty$, there
exists $C \in \mathbb{R}_{\ge 0}$ such that for every $f \in L^p(\mathbb{T}, \mathbb{C})$,
$\|\sup_{N \in \mathbb{N}} |S_N f|\|_{L^p(\mathbb{T})} \le C \|f\|_{L^p(\mathbb{T})}$. -/
theorem exists_eLpNorm_iSup_dyadicLowPass_le {p : ℝ≥0∞} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ f : UnitAddCircle → ℂ, MemLp f p volume →
      eLpNorm (fun x : UnitAddCircle ↦
        ⨆ N : ℕ, ‖periodicSchwartzOp (dyadicLowPassSymbol N) f x‖ₑ) p volume ≤
        C * eLpNorm f p volume := by
  set K₀ : 𝓢(ℝ, ℂ) := 𝓕⁻ (dyadicLowPassSymbol 0)
  have hK₀_int : ∫⁻ t : ℝ, ‖K₀ t‖ₑ < ∞ := K₀.integrable.2
  rcases eq_or_ne p ∞ with rfl | hp_top
  · refine ⟨(∫⁻ t : ℝ, ‖K₀ t‖ₑ).toNNReal, fun f hf ↦ ?_⟩
    have hmeas_sup : AEStronglyMeasurable (fun x : UnitAddCircle ↦
        ⨆ N : ℕ, ‖periodicSchwartzOp (dyadicLowPassSymbol N) f x‖ₑ) volume :=
      (Measurable.iSup fun N ↦
        (continuous_periodicSchwartzOp _ f).measurable.eNorm).aestronglyMeasurable
    rw [eLpNorm_exponent_top hmeas_sup, ENNReal.coe_toNNReal hK₀_int.ne]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ ?_)
    rw [eNorm_eq_self]
    refine iSup_le fun N ↦ ?_
    have hbd := eLpNorm_periodicSchwartzOp_le (dyadicLowPassSymbol N) le_top hf
    have hK_eq : ∫⁻ t : ℝ, ‖(𝓕⁻ (dyadicLowPassSymbol N)) t‖ₑ = ∫⁻ u : ℝ, ‖K₀ u‖ₑ := by
      have ha : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      simp_rw [fourierInv_dyadicLowPassSymbol N, eNorm_mul]
      rw [lintegral_const_mul' _ _ eNorm_ne_top,
        ← ofReal_integral_norm_eq_lintegral_eNorm (K₀.integrable.comp_mul_left' ha.ne'),
        ← ofReal_integral_norm_eq_lintegral_eNorm K₀.integrable]
      rw [Measure.integral_comp_mul_left (fun u : ℝ ↦ ‖K₀ u‖) ((2 : ℝ) ^ N), smul_eq_mul,
        abs_of_pos (inv_pos.mpr ha), ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← ofReal_norm,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, ← ENNReal.ofReal_mul ha.le,
        mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]
    rw [hK_eq] at hbd
    have hle_ess : ‖periodicSchwartzOp (dyadicLowPassSymbol N) f x‖ₑ ≤
        eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) f) ∞ volume := by
      rw [eLpNorm_exponent_top (continuous_periodicSchwartzOp _ f).aestronglyMeasurable]
      by_contra hlt
      push Not at hlt
      set U : Set UnitAddCircle := {z |
        eLpNormEssSup (periodicSchwartzOp (dyadicLowPassSymbol N) f) volume <
          ‖periodicSchwartzOp (dyadicLowPassSymbol N) f z‖ₑ}
      have hopen : IsOpen U := isOpen_lt continuous_const
        (continuous_periodicSchwartzOp _ f).eNorm
      have hpos : 0 < volume U := by
        rw [volume_eq_haar_dyadic]
        exact hopen.measure_pos haarAddCircle ⟨x, hlt⟩
      have hzero : volume U = 0 := by
        have hae := ae_le_eLpNormEssSup
          (f := periodicSchwartzOp (dyadicLowPassSymbol N) f) (μ := volume)
        rw [ae_iff] at hae
        exact measure_mono_null (fun z hz ↦ not_le.mpr hz) hae
      exact hpos.ne' hzero
    exact hle_ess.trans hbd
  · obtain ⟨A, hA_pos, hA⟩ := exists_schwartz_norm_le_div_one_add_sq K₀
    have hfar_sum_lt : (∑' n : ℤ, ENNReal.ofReal (if n = 0 then 0 else 4 / (n : ℝ) ^ 2)) < ∞ := by
      have hsum : Summable (fun n : ℤ ↦ if n = 0 then (0 : ℝ) else 4 / (n : ℝ) ^ 2) := by
        have hp2 := Real.summable_abs_int_rpow one_lt_two
        refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
          (hp2.mul_left 4)
        split_ifs with hn
        · positivity
        · rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs, ← div_eq_mul_inv]
      exact hsum.tsum_ofReal_lt_top
    set C_far : ℝ≥0∞ := ENNReal.ofReal A *
      ∑' n : ℤ, ENNReal.ofReal (if n = 0 then 0 else 4 / (n : ℝ) ^ 2)
    have hCfar_lt : C_far < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfar_sum_lt
    set C_M : ℝ≥0∞ :=
      TauCeti.maximalFunctionConst (Module.finrank ℝ ℝ) p.toReal ^ (1 / p.toReal)
    have hCM_lt : C_M < ∞ := by finiteness
    set C_tot : ℝ≥0∞ := ENNReal.ofReal (10 * A) * C_M * 2 + C_far
    have hCtot_lt : C_tot < ∞ := ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCM_lt) (by norm_num), hCfar_lt⟩
    refine ⟨C_tot.toNNReal, fun f hf ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hCtot_lt.ne]
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
    have hpr : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
    have hpr0 : 0 < p.toReal := zero_lt_one.trans hpr
    have hf1 : Integrable f volume := (hf.mono_exponent hp.le).integrable le_rfl
    let F_loc : ℝ → ℂ := (Icc (-1 / 2 : ℝ) (3 / 2)).indicator (fun z : ℝ ↦ f (z : UnitAddCircle))
    have hFloc_meas : AEStronglyMeasurable F_loc volume :=
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        quasiMeasurePreserving_coe_unitAddCircle).indicator measurableSet_Icc
    have hpt : ∀ y ∈ Ioc (0 : ℝ) 1,
        (⨆ N : ℕ, ‖periodicSchwartzOp (dyadicLowPassSymbol N) f (y : UnitAddCircle)‖ₑ) ≤
          ENNReal.ofReal (10 * A) * TauCeti.maximalFunction volume F_loc y +
            C_far * eLpNorm f 1 volume := fun y hy ↦ by
      refine iSup_le fun N ↦ ?_
      rw [periodicSchwartzOp_eq_integral_fourierInv_sub (dyadicLowPassSymbol N) hf1 y]
      have hker_le : ∀ t : ℝ, ‖(𝓕⁻ (dyadicLowPassSymbol N)) t‖ₑ ≤
          ENNReal.ofReal A * ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) :=
        fun t ↦ by
          rw [fourierInv_dyadicLowPassSymbol N t, ← ENNReal.ofReal_mul hA_pos.le, ← ofReal_norm,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (2 : ℝ) ^ N * ‖K₀ ((2 : ℝ) ^ N * t)‖
              ≤ (2 : ℝ) ^ N * (A / (1 + ((2 : ℝ) ^ N * t) ^ 2)) :=
                mul_le_mul_of_nonneg_left (hA _) (by positivity)
            _ = A * ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) := by ring
      have hsplit : (Set.univ : Set ℝ) ⊆
          Icc (-1 / 2 : ℝ) (1 / 2) ∪ {t : ℝ | (1 / 2 : ℝ) < |t|} := by
        intro t _
        by_cases ht : |t| ≤ 1 / 2
        · left; exact ⟨by linarith [(abs_le.mp ht).1], (abs_le.mp ht).2⟩
        · right; exact lt_of_not_ge ht
      have hnear : ∫⁻ t in Icc (-1 / 2 : ℝ) (1 / 2),
          ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) *
            ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ ≤
          10 * TauCeti.maximalFunction volume F_loc y := by
        calc ∫⁻ t in Icc (-1 / 2 : ℝ) (1 / 2),
              ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) *
                ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ
            = ∫⁻ t in Icc (-1 / 2 : ℝ) (1 / 2),
                ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) *
                  ‖F_loc (y - t)‖ₑ := by
              refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
              have hyt : y - t ∈ Icc (-1 / 2 : ℝ) (3 / 2) :=
                ⟨by linarith [hy.1, ht.2], by linarith [hy.2, ht.1]⟩
              simp [F_loc, indicator_of_mem hyt]
          _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) *
                ‖F_loc (y - t)‖ₑ := setLIntegral_le_lintegral _ _
          _ ≤ 10 * TauCeti.maximalFunction volume F_loc y :=
              lintegral_poissonKernel_mul_le_maximalFunction F_loc N y
      have hfar := lintegral_poissonKernel_far_le f N y
      rw [← eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable] at hfar
      calc ‖∫ t : ℝ, (𝓕⁻ (dyadicLowPassSymbol N)) t * f ((y - t : ℝ) : UnitAddCircle)‖ₑ
          ≤ ∫⁻ t : ℝ, ‖(𝓕⁻ (dyadicLowPassSymbol N)) t * f ((y - t : ℝ) : UnitAddCircle)‖ₑ :=
            eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal A *
              (ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) *
                ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ) := by
            refine lintegral_mono fun t ↦ ?_
            rw [eNorm_mul, ← mul_assoc]
            gcongr; exact hker_le t
        _ = ENNReal.ofReal A * ∫⁻ t : ℝ,
              ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) *
                ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal A *
              ((∫⁻ t in Icc (-1 / 2 : ℝ) (1 / 2),
                  ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) *
                    ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ) +
                ∫⁻ t in {t : ℝ | (1 / 2 : ℝ) < |t|},
                  ENNReal.ofReal ((2 : ℝ) ^ N / (1 + ((2 : ℝ) ^ N * t) ^ 2)) *
                    ‖f ((y - t : ℝ) : UnitAddCircle)‖ₑ) := by
            gcongr
            conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
            exact (lintegral_mono_set hsplit).trans (lintegral_union_le _ _ _)
        _ ≤ ENNReal.ofReal A *
              (10 * TauCeti.maximalFunction volume F_loc y +
                (∑' n : ℤ, ENNReal.ofReal (if n = 0 then 0 else 4 / (n : ℝ) ^ 2)) *
                  eLpNorm f 1 volume) := by gcongr
        _ = ENNReal.ofReal (10 * A) * TauCeti.maximalFunction volume F_loc y +
              C_far * eLpNorm f 1 volume := by
            rw [mul_add, ← mul_assoc, ← mul_assoc,
              ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 10), ENNReal.ofReal_ofNat,
              mul_comm (ENNReal.ofReal A) 10]
    have hFloc_norm : eLpNorm F_loc p volume ≤ 2 * eLpNorm f p volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hFloc_meas,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable]
      have hind : ∫⁻ z : ℝ, ‖F_loc z‖ₑ ^ p.toReal =
          ∫⁻ z in Icc (-1 / 2 : ℝ) (3 / 2), ‖f (z : UnitAddCircle)‖ₑ ^ p.toReal := by
        rw [← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun z ↦ ?_
        by_cases hz : z ∈ Icc (-1 / 2 : ℝ) (3 / 2)
        · simp [F_loc, hz]
        · simp [F_loc, hz, ENNReal.zero_rpow_of_pos hpr0]
      have hcc : ∫⁻ z in Icc (-1 / 2 : ℝ) (3 / 2), ‖f (z : UnitAddCircle)‖ₑ ^ p.toReal =
          2 * ∫⁻ x : UnitAddCircle, ‖f x‖ₑ ^ p.toReal := by
        have hae : (Icc (-1 / 2 : ℝ) (3 / 2) : Set ℝ) =ᵐ[volume]
            Ioc (-1 / 2 : ℝ) (1 / 2) ∪ Ioc (1 / 2 : ℝ) (3 / 2) := by
          rw [Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]
          exact Ioc_ae_eq_Icc.symm
        have hdisj : Disjoint (Ioc (-1 / 2 : ℝ) (1 / 2)) (Ioc (1 / 2 : ℝ) (3 / 2)) :=
          Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1
        rw [Measure.restrict_congr_set hae, lintegral_union measurableSet_Ioc hdisj]
        have h1 : ∫⁻ z in Ioc (-1 / 2 : ℝ) (1 / 2), ‖f (z : UnitAddCircle)‖ₑ ^ p.toReal =
            ∫⁻ x : UnitAddCircle, ‖f x‖ₑ ^ p.toReal := by
          have h12 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
          rw [← h12]
          exact lintegral_periodic_Ioc (-1 / 2 : ℝ) (fun x ↦ ‖f x‖ₑ ^ p.toReal)
        have h2 : ∫⁻ z in Ioc (1 / 2 : ℝ) (3 / 2), ‖f (z : UnitAddCircle)‖ₑ ^ p.toReal =
            ∫⁻ x : UnitAddCircle, ‖f x‖ₑ ^ p.toReal := by
          have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
          rw [← h32]
          exact lintegral_periodic_Ioc (1 / 2 : ℝ) (fun x ↦ ‖f x‖ₑ ^ p.toReal)
        rw [h1, h2, two_mul]
      rw [hind, hcc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      gcongr
      exact (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        (div_le_one_of_le₀ hpr.le hpr0.le)).trans_eq (ENNReal.rpow_one 2)
    have hmeas_sup : Measurable (fun x : UnitAddCircle ↦
        ⨆ N : ℕ, ‖periodicSchwartzOp (dyadicLowPassSymbol N) f x‖ₑ) :=
      Measurable.iSup fun N ↦ (continuous_periodicSchwartzOp _ f).measurable.eNorm
    have hmeas_sup_R : AEStronglyMeasurable (fun y : ℝ ↦
        ⨆ N : ℕ, ‖periodicSchwartzOp (dyadicLowPassSymbol N) f (y : UnitAddCircle)‖ₑ)
        (volume.restrict (Ioc 0 1)) :=
      (hmeas_sup.comp AddCircle.measurable_mk').aestronglyMeasurable
    have hM_meas : Measurable (TauCeti.maximalFunction volume F_loc) :=
      TauCeti.measurable_maximalFunction volume F_loc
    have hlp_eq : eLpNorm (fun x : UnitAddCircle ↦
        ⨆ N : ℕ, ‖periodicSchwartzOp (dyadicLowPassSymbol N) f x‖ₑ) p volume =
        eLpNorm (fun y : ℝ ↦
          ⨆ N : ℕ, ‖periodicSchwartzOp (dyadicLowPassSymbol N) f (y : UnitAddCircle)‖ₑ)
          p (volume.restrict (Ioc 0 1)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas_sup.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas_sup_R]
      congr 1
      simpa [zero_add] using (lintegral_periodic_Ioc 0 (fun x ↦
        ‖⨆ N : ℕ, ‖periodicSchwartzOp (dyadicLowPassSymbol N) f x‖ₑ‖ₑ ^ p.toReal)).symm
    have h1_le_p : eLpNorm f 1 volume ≤ eLpNorm f p volume := by
      rw [volume_eq_haar_dyadic]
      exact eLpNorm_le_eLpNorm_of_exponent_le hp.le
    have hvol_Ioc : (volume.restrict (Ioc (0 : ℝ) 1)) Set.univ = 1 := by
      simp [Real.volume_Ioc]
    have hμ0 : volume.restrict (Ioc (0 : ℝ) 1) ≠ 0 := fun h ↦ by simp [h] at hvol_Ioc
    have hconst_lp : eLpNorm (fun _ : ℝ ↦ C_far * eLpNorm f 1 volume) p
        (volume.restrict (Ioc 0 1)) = C_far * eLpNorm f 1 volume := by
      rw [eLpNorm_const (C_far * eLpNorm f 1 volume) hp0 hμ0]
      simp [hvol_Ioc, ENNReal.one_rpow]
    have hM_lp : eLpNorm (TauCeti.maximalFunction volume F_loc) p (volume.restrict (Ioc 0 1)) ≤
        C_M * (2 * eLpNorm f p volume) := by
      calc eLpNorm (TauCeti.maximalFunction volume F_loc) p (volume.restrict (Ioc 0 1))
          ≤ eLpNorm (TauCeti.maximalFunction volume F_loc) p volume :=
            eLpNorm_mono_measure _ Measure.restrict_le_self
        _ ≤ C_M * eLpNorm F_loc p volume :=
            TauCeti.eLpNorm_maximalFunction_le volume hFloc_meas.eNorm hp hp_top
        _ ≤ C_M * (2 * eLpNorm f p volume) := by gcongr
    rw [hlp_eq]
    calc eLpNorm (fun y : ℝ ↦
          ⨆ N : ℕ, ‖periodicSchwartzOp (dyadicLowPassSymbol N) f (y : UnitAddCircle)‖ₑ)
          p (volume.restrict (Ioc 0 1))
        ≤ eLpNorm (fun y : ℝ ↦
            ENNReal.ofReal (10 * A) * TauCeti.maximalFunction volume F_loc y +
              C_far * eLpNorm f 1 volume) p (volume.restrict (Ioc 0 1)) := by
          refine eLpNorm_mono_eNorm_ae hmeas_sup_R ?_
          exact (ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ by
            simpa [eNorm_eq_self] using hpt y hy
      _ ≤ eLpNorm (fun y : ℝ ↦ ENNReal.ofReal (10 * A) * TauCeti.maximalFunction volume F_loc y)
            p (volume.restrict (Ioc 0 1)) +
          eLpNorm (fun _ : ℝ ↦ C_far * eLpNorm f 1 volume) p (volume.restrict (Ioc 0 1)) :=
          eLpNorm_add_le hp.le
      _ ≤ ENNReal.ofReal (10 * A) * (C_M * (2 * eLpNorm f p volume)) +
            C_far * eLpNorm f p volume := by
          refine add_le_add ?_ (hconst_lp.le.trans (by gcongr))
          rw [eLpNorm_const_mul_ennreal hM_meas.aestronglyMeasurable]
          gcongr
      _ = C_tot * eLpNorm f p volume := by
          simp only [C_tot]
          ring

/-- **Dyadic block maximal inequality on $\mathbb{T}$**: for every $1 < p \le \infty$, there exists
a constant $C \in \mathbb{R}_{\ge 0}$ such that for every $f \in L^p(\mathbb{T}, \mathbb{C})$,
$\|\sup_{j \in \mathbb{N}} |\Delta_j f|\|_{L^p(\mathbb{T})} \le C \|f\|_{L^p(\mathbb{T})}$. -/
theorem exists_eLpNorm_iSup_dyadicBlock_le {p : ℝ≥0∞} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ f : UnitAddCircle → ℂ, MemLp f p volume →
      eLpNorm (fun x : UnitAddCircle ↦
        ⨆ j : ℕ, ‖periodicSchwartzOp (dyadicBlockSymbol j) f x‖ₑ) p volume ≤
        C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_iSup_dyadicLowPass_le hp
  refine ⟨2 * C, fun f hf ↦ ?_⟩
  have hmeas_blk : Measurable (fun x : UnitAddCircle ↦
      ⨆ j : ℕ, ‖periodicSchwartzOp (dyadicBlockSymbol j) f x‖ₑ) :=
    Measurable.iSup fun j ↦ (continuous_periodicSchwartzOp _ f).measurable.eNorm
  have hmeas_lp : Measurable (fun x : UnitAddCircle ↦
      ⨆ N : ℕ, ‖periodicSchwartzOp (dyadicLowPassSymbol N) f x‖ₑ) :=
    Measurable.iSup fun N ↦ (continuous_periodicSchwartzOp _ f).measurable.eNorm
  have hpt : ∀ x : UnitAddCircle,
      (⨆ j : ℕ, ‖periodicSchwartzOp (dyadicBlockSymbol j) f x‖ₑ) ≤
        2 * (⨆ N : ℕ, ‖periodicSchwartzOp (dyadicLowPassSymbol N) f x‖ₑ) := fun x ↦ by
    refine iSup_le fun j ↦ ?_
    rcases j with _ | j
    · rw [dyadicBlockSymbol_zero]
      exact (le_iSup (fun N ↦ ‖periodicSchwartzOp (dyadicLowPassSymbol N) f x‖ₑ) 0).trans
        (le_mul_of_one_le_left zero_le one_le_two)
    · have hsub : dyadicBlockSymbol (j + 1) =
          dyadicLowPassSymbol (j + 1) - dyadicLowPassSymbol j := by
        ext ξ
        exact dyadicBlockSymbol_succ_apply j ξ
      rw [hsub, periodicSchwartzOp_sub_symbol]
      calc ‖periodicSchwartzOp (dyadicLowPassSymbol (j + 1)) f x -
            periodicSchwartzOp (dyadicLowPassSymbol j) f x‖ₑ
          ≤ ‖periodicSchwartzOp (dyadicLowPassSymbol (j + 1)) f x‖ₑ +
              ‖periodicSchwartzOp (dyadicLowPassSymbol j) f x‖ₑ := eNorm_sub_le
        _ ≤ (⨆ N : ℕ, ‖periodicSchwartzOp (dyadicLowPassSymbol N) f x‖ₑ) +
              (⨆ N : ℕ, ‖periodicSchwartzOp (dyadicLowPassSymbol N) f x‖ₑ) :=
            add_le_add
              (le_iSup (fun N ↦ ‖periodicSchwartzOp (dyadicLowPassSymbol N) f x‖ₑ) (j + 1))
              (le_iSup (fun N ↦ ‖periodicSchwartzOp (dyadicLowPassSymbol N) f x‖ₑ) j)
        _ = 2 * (⨆ N : ℕ, ‖periodicSchwartzOp (dyadicLowPassSymbol N) f x‖ₑ) := (two_mul _).symm
  have hle : eLpNorm (fun x : UnitAddCircle ↦
      ⨆ j : ℕ, ‖periodicSchwartzOp (dyadicBlockSymbol j) f x‖ₑ) p volume ≤
      eLpNorm (fun x : UnitAddCircle ↦
        2 * (⨆ N : ℕ, ‖periodicSchwartzOp (dyadicLowPassSymbol N) f x‖ₑ)) p volume :=
    eLpNorm_mono_eNorm hmeas_blk.aestronglyMeasurable fun x ↦ by
      simpa [eNorm_eq_self] using hpt x
  calc eLpNorm (fun x : UnitAddCircle ↦
        ⨆ j : ℕ, ‖periodicSchwartzOp (dyadicBlockSymbol j) f x‖ₑ) p volume
      ≤ eLpNorm (fun x : UnitAddCircle ↦
          2 * (⨆ N : ℕ, ‖periodicSchwartzOp (dyadicLowPassSymbol N) f x‖ₑ)) p volume := hle
    _ = 2 * eLpNorm (fun x : UnitAddCircle ↦
          ⨆ N : ℕ, ‖periodicSchwartzOp (dyadicLowPassSymbol N) f x‖ₑ) p volume :=
        eLpNorm_const_mul_ennreal hmeas_lp.aestronglyMeasurable
    _ ≤ 2 * (C * eLpNorm f p volume) := by gcongr; exact hC f hf
    _ = ((2 * C : ℝ≥0) : ℝ≥0∞) * eLpNorm f p volume := by push_cast; ring

end FractionalPrimitiveEquations
