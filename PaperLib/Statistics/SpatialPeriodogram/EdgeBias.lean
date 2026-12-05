module

public import PaperLib.Statistics.SpatialPeriodogram.Basic

import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.Asymptotics
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Spatial Edge-Effect Dichotomy and Dahlhaus–Künsch Data Tapering

Quantitative finite-sample and asymptotic edge-bias theory of spatial periodograms on
`UnitAddTorus.spatialBox N`:

1. **Linear and quadratic remainder bounds for multidimensional Bartlett weights**.
2. **Guyon's spatial edge-bias expansion and root-sample-size (`n^{|d|/2}`) dimensional dichotomy**.
3. **Dahlhaus–Künsch data tapering, symmetric tent taper, and moving-average separation witnesses**.

## Main declarations

* `UnitAddTorus.one_sub_mBartlettWeight_le_sum`,
  `UnitAddTorus.mBartlettWeight_sub_one_add_sum_le_sq`
* `UnitAddTorus.spectralDensitySeries`, `UnitAddTorus.anisotropicEdgeBias`,
  `UnitAddTorus.isotropicEdgeBiasCoeff`,
  `UnitAddTorus.norm_bartlettSpectralEstimator_sub_anisotropicEdgeBias_le`,
  `UnitAddTorus.tendstoUniformly_mul_bartlettSpectralEstimator_sub`,
  `UnitAddTorus.tendstoUniformly_rpow_card_div_two_bartlett_sub_zero`,
  `UnitAddTorus.tendstoUniformly_rpow_card_div_two_bartlett_sub_card_two`,
  `UnitAddTorus.tendsto_rpow_card_div_two_norm_bartlett_sub_atTop`
* `UnitAddTorus.one_sub_univariate_taper_autocorr_eq_dirichlet`, `UnitAddTorus.productProfileTaper`,
  `UnitAddTorus.norm_integral_spatialTaperedPeriodogram_productProfileTaper_sub_le`,
  `UnitAddTorus.tentTaperProfile`, `UnitAddTorus.sum_coordProfileTaper_tentTaperProfile_sq_ge`,
  `UnitAddTorus.tendstoUniformly_rpow_card_div_two_tentTaperProfile_bias_zero`,
  `UnitAddTorus.exists_movingAvg_edgeBias_dichotomy_fin_two`,
  `UnitAddTorus.exists_movingAvg_edgeBias_dichotomy_fin_three`
-/

public section
noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Finset

namespace UnitAddTorus

open PaperLib.UnitAddTorus

/-! ### Internal finite-product, summability, and Fourier helpers -/
private lemma prod_one_sub_bounds {ι : Type*} (A : Finset ι) {u : ι → ℝ}
    (hu₀ : ∀ i ∈ A, 0 ≤ u i) (hu₁ : ∀ i ∈ A, u i ≤ 1) :
    (0 ≤ 1 - ∏ i ∈ A, (1 - u i) ∧ 1 - ∏ i ∈ A, (1 - u i) ≤ ∑ i ∈ A, u i) ∧
      (0 ≤ ∏ i ∈ A, (1 - u i) - 1 + ∑ i ∈ A, u i ∧
        ∏ i ∈ A, (1 - u i) - 1 + ∑ i ∈ A, u i ≤ 2⁻¹ * (∑ i ∈ A, u i) ^ 2) := by
  classical induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have huA₀ : ∀ i ∈ A, 0 ≤ u i := fun i hi ↦ hu₀ i (Finset.mem_insert_of_mem hi)
    have huA₁ : ∀ i ∈ A, u i ≤ 1 := fun i hi ↦ hu₁ i (Finset.mem_insert_of_mem hi)
    obtain ⟨⟨hP_le1, h1P_leS⟩, ⟨hQ_nn, hQ_le⟩⟩ := ih huA₀ huA₁
    have hua₀ := hu₀ a (Finset.mem_insert_self a A); have hua₁ := hu₁ a (Finset.mem_insert_self a A)
    have hP_nn := Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (huA₁ i hi)
    have hS_nn := Finset.sum_nonneg huA₀; rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

private lemma summable_norm_of_summable_sum_sq {d : Type*} [Fintype d] {γ : (d → ℤ) → ℂ}
    (hγ₂ : Summable fun k : d → ℤ ↦ (∑ i : d, ((k i).natAbs : ℝ)) ^ 2 * ‖γ k‖) :
    Summable fun k : d → ℤ ↦ ‖γ k‖ := by
  refine Summable.of_norm_bounded_eventually (g := fun k : d → ℤ ↦
    (∑ i : d, ((k i).natAbs : ℝ)) ^ 2 * ‖γ k‖) hγ₂ ?_
  filter_upwards [(Set.finite_singleton (0 : d → ℤ)).compl_mem_cofinite] with k hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hsum1 := (show (1 : ℝ) ≤ (k i₀).natAbs by exact_mod_cast Int.natAbs_pos.mpr hi₀).trans
    (Finset.single_le_sum (f := fun i : d ↦ ((k i).natAbs : ℝ))
      (fun i _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i₀))
  have hsq1 : (1 : ℝ) ≤ (∑ i : d, ((k i).natAbs : ℝ)) ^ 2 := by nlinarith
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq1 (norm_nonneg (γ k))

private lemma summable_coord_natAbs_of_summable_sum_sq {d : Type*} [Fintype d] {γ : (d → ℤ) → ℂ}
    (hγ₂ : Summable fun k : d → ℤ ↦ (∑ i : d, ((k i).natAbs : ℝ)) ^ 2 * ‖γ k‖) (i : d) :
    Summable fun k : d → ℤ ↦ ((k i).natAbs : ℝ) * ‖γ k‖ := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hγ₂
  have hle := Finset.single_le_sum (f := fun j : d ↦ ((k j).natAbs : ℝ))
    (fun j _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
  rcases eq_or_lt_of_le (Nat.zero_le (k i).natAbs) with h0 | hpos
  · rw [← h0]; simp only [Nat.cast_zero, zero_mul]; positivity
  · have h1 := (show (1 : ℝ) ≤ (k i).natAbs by exact_mod_cast hpos).trans hle
    exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)

private lemma norm_tsum_fourier_le {d : Type*} [Fintype d] {c : (d → ℤ) → ℂ} {u : (d → ℤ) → ℝ}
    (hu : Summable u) (hcu : ∀ k, ‖c k‖ ≤ u k) (x : UnitAddTorus d) :
    ‖∑' k : d → ℤ, c k * mFourier (-k) x‖ ≤ ∑' k : d → ℤ, u k := by
  have hterm (k : d → ℤ) : ‖c k * mFourier (-k) x‖ ≤ u k := by
    rw [norm_mul, norm_mFourier_apply, mul_one]; exact hcu k
  have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hu
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hterm hu)

private lemma summable_fourier_of_le_one {d : Type*} [Fintype d] {w : (d → ℤ) → ℂ}
    (hw : ∀ k, ‖w k‖ ≤ 1) {γ : (d → ℤ) → ℂ} (hγ : Summable fun k ↦ ‖γ k‖) (x : UnitAddTorus d) :
    Summable fun k : d → ℤ ↦ w k * γ k * mFourier (-k) x :=
  Summable.of_norm_bounded hγ fun k ↦ by
    rw [norm_mul, norm_mul, norm_mFourier_apply, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw k)

/-! ### 1. Linear and quadratic remainder bounds for multidimensional Bartlett weights -/
section BartlettBounds
variable {d : Type*} [Fintype d]

/-- For every bandwidth tuple `N : d → ℕ` and lag `k : d → ℤ`, `0 ≤ 1 - mBartlettWeight N k`. -/
theorem one_sub_mBartlettWeight_nonneg (N : d → ℕ) (k : d → ℤ) :
    0 ≤ 1 - mBartlettWeight N k := sub_nonneg.mpr (mBartlettWeight_le_one N k)

/-- **Global first-order upper bound**: `1 - mBartlettWeight N k ≤ ∑ i, |k i| / N i`. -/
theorem one_sub_mBartlettWeight_le_sum {N : d → ℕ} (hN : ∀ i, 0 < N i) (k : d → ℤ) :
    1 - mBartlettWeight N k ≤ ∑ i : d, ((k i).natAbs : ℝ) / (N i : ℝ) := by
  by_cases hall : ∀ i : d, (k i).natAbs < N i
  · rw [mBartlettWeight_def,
      Finset.prod_congr rfl fun i _ ↦ PaperLib.AddCircle.bartlettWeight_of_lt (hall i)]
    exact (prod_one_sub_bounds Finset.univ (fun i _ ↦ by positivity)
      (fun i _ ↦ (div_le_one (Nat.cast_pos.mpr (hN i))).mpr (Nat.cast_le.mpr (hall i).le))).1.2
  · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    rw [mBartlettWeight_eq_zero_of_exists_le ⟨i₀, hi₀⟩, sub_zero]
    exact ((one_le_div (Nat.cast_pos.mpr (hN i₀))).mpr (Nat.cast_le.mpr hi₀)).trans
      (Finset.single_le_sum (f := fun i : d ↦ ((k i).natAbs : ℝ) / (N i : ℝ))
        (fun i _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ i₀))

/-- **Global second-order lower bound**: `0 ≤ (mBartlettWeight N k - 1) + ∑ i, |k i| / N i`. -/
theorem mBartlettWeight_sub_one_add_sum_nonneg {N : d → ℕ} (hN : ∀ i, 0 < N i) (k : d → ℤ) :
    0 ≤ (mBartlettWeight N k - 1) + ∑ i : d, ((k i).natAbs : ℝ) / (N i : ℝ) := by
  linarith [one_sub_mBartlettWeight_le_sum hN k]

/-- **Global quadratic remainder bound**:
`(mBartlettWeight N k - 1) + ∑ i, |k i| / N i ≤ (∑ i, |k i| / N i) ^ 2`. -/
theorem mBartlettWeight_sub_one_add_sum_le_sq {N : d → ℕ} (hN : ∀ i, 0 < N i) (k : d → ℤ) :
    (mBartlettWeight N k - 1) + ∑ i : d, ((k i).natAbs : ℝ) / (N i : ℝ) ≤
      (∑ i : d, ((k i).natAbs : ℝ) / (N i : ℝ)) ^ 2 := by
  set S := ∑ i : d, ((k i).natAbs : ℝ) / (N i : ℝ)
  by_cases hall : ∀ i : d, (k i).natAbs < N i
  · rw [mBartlettWeight_def,
      Finset.prod_congr rfl fun i _ ↦ PaperLib.AddCircle.bartlettWeight_of_lt (hall i)]
    have hq := (prod_one_sub_bounds Finset.univ (fun i _ ↦ by positivity)
      (fun i _ ↦ (div_le_one (Nat.cast_pos.mpr (hN i))).mpr (Nat.cast_le.mpr (hall i).le))).2.2
    nlinarith [sq_nonneg S]
  · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    rw [mBartlettWeight_eq_zero_of_exists_le ⟨i₀, hi₀⟩]
    have hS1 : 1 ≤ S := ((one_le_div (Nat.cast_pos.mpr (hN i₀))).mpr (Nat.cast_le.mpr hi₀)).trans
      (Finset.single_le_sum (f := fun i : d ↦ ((k i).natAbs : ℝ) / (N i : ℝ))
        (fun i _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ i₀))
    nlinarith
end BartlettBounds

/-! ### 2. Guyon's spatial edge-bias expansion and root-sample-size dimensional dichotomy -/
section GuyonEdgeBias
variable {d : Type*} [Fintype d]

/-- **Spectral density Fourier series** `f(x) = ∑' k, γ k * mFourier (-k) x` on `UnitAddTorus d`. -/
def spectralDensitySeries (γ : (d → ℤ) → ℂ) (x : UnitAddTorus d) : ℂ :=
  ∑' k : d → ℤ, γ k * mFourier (-k) x

/-- Definitional unfolding of `spectralDensitySeries`. -/
theorem spectralDensitySeries_def (γ : (d → ℤ) → ℂ) (x : UnitAddTorus d) :
    spectralDensitySeries γ x = ∑' k : d → ℤ, γ k * mFourier (-k) x := by rfl

/-- The zero covariance sequence has identically zero spectral density series. -/
@[simp, grind =] theorem spectralDensitySeries_zero_left (x : UnitAddTorus d) :
    spectralDensitySeries (0 : (d → ℤ) → ℂ) x = 0 := by simp [spectralDensitySeries_def]

/-- When `∑' k, ‖γ k‖ < ∞`, `spectralDensitySeries γ` is continuous on `UnitAddTorus d`. -/
theorem continuous_spectralDensitySeries {γ : (d → ℤ) → ℂ} (hγ : Summable fun k ↦ ‖γ k‖) :
    Continuous (spectralDensitySeries γ) :=
  continuous_tsum (fun k ↦ by fun_prop) hγ fun k x ↦ by rw [norm_mul, norm_mFourier_apply, mul_one]

/-- When `∑' k, ‖γ k‖ < ∞`, `γ k = ∫ y, mFourier k y * spectralDensitySeries γ y` for all `k`. -/
theorem integral_mFourier_mul_spectralDensitySeries {γ : (d → ℤ) → ℂ} (hγ : Summable fun k ↦ ‖γ k‖)
    (k : d → ℤ) : ∫ y : UnitAddTorus d, mFourier k y * spectralDensitySeries γ y = γ k := by
  have hc : Summable fun n : d → ℤ ↦ ‖γ (-n)‖ := (Equiv.neg (d → ℤ)).summable_iff.mpr hγ
  have hrew : spectralDensitySeries γ = fun z ↦ ∑' n : d → ℤ, γ (-n) • mFourier n z := by
    ext z; rw [spectralDensitySeries_def, ← (Equiv.neg (d → ℤ)).tsum_eq]; simp [smul_eq_mul]
  have hfour := TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hc (-k)
  rw [← hrew, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] at hfour
  simpa only [neg_neg, smul_eq_mul] using hfour

/-- Infinite-series representation of `bartlettSpectralEstimator N γ x` over all `k : d → ℤ`. -/
theorem bartlettSpectralEstimator_eq_tsum (N : d → ℕ) (γ : (d → ℤ) → ℂ) (x : UnitAddTorus d) :
    bartlettSpectralEstimator N γ x =
      ∑' k : d → ℤ, (mBartlettWeight N k : ℂ) * γ k * mFourier (-k) x := by
  classical rw [bartlettSpectralEstimator_def]; refine (tsum_eq_sum fun k hk ↦ ?_).symm
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hk; obtain ⟨i, hi⟩ := hk
  rw [mBartlettWeight_eq_zero_of_exists_le ⟨i, by omega⟩, Complex.ofReal_zero, zero_mul, zero_mul]

/-- **Anisotropic leading spatial edge-bias functional** `B_edge(N, γ; x)` on `UnitAddTorus d`. -/
def anisotropicEdgeBias (N : d → ℕ) (γ : (d → ℤ) → ℂ) (x : UnitAddTorus d) : ℂ :=
  -∑ i : d, ((N i : ℝ)⁻¹ : ℂ) * ∑' k : d → ℤ, ((k i).natAbs : ℂ) * γ k * mFourier (-k) x

/-- Definitional unfolding of `anisotropicEdgeBias`. -/
theorem anisotropicEdgeBias_def (N : d → ℕ) (γ : (d → ℤ) → ℂ) (x : UnitAddTorus d) :
    anisotropicEdgeBias N γ x = -∑ i : d, ((N i : ℝ)⁻¹ : ℂ) *
      ∑' k : d → ℤ, ((k i).natAbs : ℂ) * γ k * mFourier (-k) x := by rfl

/-- `anisotropicEdgeBias` vanishes identically for the zero covariance sequence. -/
@[simp, grind =] theorem anisotropicEdgeBias_zero_right (N : d → ℕ) (x : UnitAddTorus d) :
    anisotropicEdgeBias N 0 x = 0 := by simp [anisotropicEdgeBias_def]

/-- **Isotropic spatial edge-bias limit functional** `L_edge(γ; x)` on `UnitAddTorus d`. -/
def isotropicEdgeBiasCoeff (γ : (d → ℤ) → ℂ) (x : UnitAddTorus d) : ℂ :=
  -∑' k : d → ℤ, ((∑ i : d, (k i).natAbs : ℕ) : ℂ) * γ k * mFourier (-k) x

/-- Definitional unfolding of `isotropicEdgeBiasCoeff`. -/
theorem isotropicEdgeBiasCoeff_def (γ : (d → ℤ) → ℂ) (x : UnitAddTorus d) :
    isotropicEdgeBiasCoeff γ x =
      -∑' k : d → ℤ, ((∑ i : d, (k i).natAbs : ℕ) : ℂ) * γ k * mFourier (-k) x := by rfl

/-- `isotropicEdgeBiasCoeff` vanishes identically for the zero covariance sequence. -/
@[simp, grind =] theorem isotropicEdgeBiasCoeff_zero_left (x : UnitAddTorus d) :
    isotropicEdgeBiasCoeff (0 : (d → ℤ) → ℂ) x = 0 := by simp [isotropicEdgeBiasCoeff_def]

/-- Uniform sup-norm bound on `isotropicEdgeBiasCoeff γ`. -/
theorem norm_isotropicEdgeBiasCoeff_le {γ : (d → ℤ) → ℂ}
    (hγ₁ : Summable fun k : d → ℤ ↦ (∑ i : d, ((k i).natAbs : ℝ)) * ‖γ k‖) (x : UnitAddTorus d) :
    ‖isotropicEdgeBiasCoeff γ x‖ ≤ ∑' k : d → ℤ, (∑ i : d, ((k i).natAbs : ℝ)) * ‖γ k‖ := by
  rw [isotropicEdgeBiasCoeff_def, norm_neg]
  exact norm_tsum_fourier_le hγ₁ (fun k ↦ by rw [norm_mul, Complex.norm_natCast, Nat.cast_sum]) x

private lemma norm_weighted_sub_spectralDensitySeries_le {w : (d → ℤ) → ℂ} (hw : ∀ k, ‖w k‖ ≤ 1)
    {γ : (d → ℤ) → ℂ} (hγ : Summable fun k ↦ ‖γ k‖) {u : d → (d → ℤ) → ℝ}
    (hu : ∀ i, Summable (u i)) (hwu : ∀ k, ‖w k - 1‖ * ‖γ k‖ ≤ ∑ i : d, u i k)
    (x : UnitAddTorus d) :
    ‖(∑' k : d → ℤ, w k * γ k * mFourier (-k) x) - spectralDensitySeries γ x‖ ≤
      ∑ i : d, ∑' k : d → ℤ, u i k := by
  have hsw := summable_fourier_of_le_one hw hγ x
  have hss : Summable fun k : d → ℤ ↦ γ k * mFourier (-k) x := by
    simpa [one_mul] using summable_fourier_of_le_one (w := fun _ ↦ (1 : ℂ)) (by simp) hγ x
  rw [spectralDensitySeries_def, ← hsw.tsum_sub hss,
    show (∑' k : d → ℤ, (w k * γ k * mFourier (-k) x - γ k * mFourier (-k) x)) =
      ∑' k : d → ℤ, ((w k - 1) * γ k) * mFourier (-k) x from tsum_congr fun k ↦ by ring]
  exact (norm_tsum_fourier_le (summable_sum (s := Finset.univ) fun i _ ↦ hu i)
    (fun k ↦ by rw [norm_mul]; exact hwu k) x).trans_eq
    (Summable.tsum_finsetSum (s := Finset.univ) fun i _ ↦ hu i)

/-- **First-order nonasymptotic spatial edge-bias bound** for `bartlettSpectralEstimator`. -/
theorem norm_bartlettSpectralEstimator_sub_spectralDensitySeries_le {N : d → ℕ} (hN : ∀ i, 0 < N i)
    {γ : (d → ℤ) → ℂ} (hγ : Summable fun k ↦ ‖γ k‖)
    (hγ₁ : ∀ i : d, Summable fun k : d → ℤ ↦ ((k i).natAbs : ℝ) * ‖γ k‖) (x : UnitAddTorus d) :
    ‖bartlettSpectralEstimator N γ x - spectralDensitySeries γ x‖ ≤
      ∑ i : d, (N i : ℝ)⁻¹ * ∑' k : d → ℤ, ((k i).natAbs : ℝ) * ‖γ k‖ := by
  rw [bartlettSpectralEstimator_eq_tsum]
  refine (norm_weighted_sub_spectralDensitySeries_le
    (fun k ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (mBartlettWeight_nonneg N k)]
                exact mBartlettWeight_le_one N k) hγ
    (fun i ↦ (hγ₁ i).mul_left (N i : ℝ)⁻¹) (fun k ↦ ?_) x).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ tsum_mul_left)
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_sub_comm, abs_of_nonneg (one_sub_mBartlettWeight_nonneg N k)]
  refine (mul_le_mul_of_nonneg_right (one_sub_mBartlettWeight_le_sum hN k)
    (norm_nonneg _)).trans_eq ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [div_eq_inv_mul, mul_assoc]

/-- **First-order nonasymptotic bias bound** for the expected untapered spatial periodogram. -/
theorem norm_integral_mPeriodogram_sub_spectralDensitySeries_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N : d → ℕ} (hN : ∀ i, 0 < N i) {X : (d → ℤ) → Ω → ℂ} {γ : (d → ℤ) → ℂ}
    (hint : ∀ a b : d → ℤ, (∀ i, 0 ≤ a i ∧ a i < N i) → (∀ i, 0 ≤ b i ∧ b i < N i) →
      Integrable (fun ω ↦ X a ω * conj (X b ω)) P)
    (hcov : ∀ a b : d → ℤ, (∀ i, 0 ≤ a i ∧ a i < N i) → (∀ i, 0 ≤ b i ∧ b i < N i) →
      ∫ ω, X a ω * conj (X b ω) ∂P = γ (a - b)) (hγ : Summable fun k ↦ ‖γ k‖)
    (hγ₁ : ∀ i : d, Summable fun k : d → ℤ ↦ ((k i).natAbs : ℝ) * ‖γ k‖) (x : UnitAddTorus d) :
    ‖(∫ ω, (mPeriodogram N (fun s ↦ X s ω) x : ℂ) ∂P) - spectralDensitySeries γ x‖ ≤
      ∑ i : d, (N i : ℝ)⁻¹ * ∑' k : d → ℤ, ((k i).natAbs : ℝ) * ‖γ k‖ := by
  rw [integral_ofReal_mPeriodogram_eq_bartlettSpectralEstimator P N hint hcov x]
  exact norm_bartlettSpectralEstimator_sub_spectralDensitySeries_le hN hγ hγ₁ x

/-- **Second-order spatial edge-bias remainder bound** around `anisotropicEdgeBias N γ`. -/
theorem norm_bartlettSpectralEstimator_sub_anisotropicEdgeBias_le {N : d → ℕ} (hN : ∀ i, 0 < N i)
    {γ : (d → ℤ) → ℂ} (hγ₂ : Summable fun k : d → ℤ ↦ (∑ i : d, ((k i).natAbs : ℝ)) ^ 2 * ‖γ k‖)
    (x : UnitAddTorus d) :
    ‖(bartlettSpectralEstimator N γ x - spectralDensitySeries γ x) - anisotropicEdgeBias N γ x‖ ≤
      ∑' k : d → ℤ, (∑ i : d, ((k i).natAbs : ℝ) / (N i : ℝ)) ^ 2 * ‖γ k‖ := by
  have hγ := summable_norm_of_summable_sum_sq hγ₂
  have hγ₁ := summable_coord_natAbs_of_summable_sum_sq hγ₂
  have hs_bart := summable_fourier_of_le_one (w := fun k : d → ℤ ↦ (mBartlettWeight N k : ℂ))
    (fun k ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (mBartlettWeight_nonneg N k)]
                exact mBartlettWeight_le_one N k) hγ x
  have hs_spec : Summable fun k : d → ℤ ↦ γ k * mFourier (-k) x := by
    simpa [one_mul] using summable_fourier_of_le_one (w := fun _ ↦ (1 : ℂ)) (by simp) hγ x
  let g (i : d) (k : d → ℤ) : ℂ := ((N i : ℝ)⁻¹ : ℂ) * (((k i).natAbs : ℂ) * γ k * mFourier (-k) x)
  have hs_coord (i : d) : Summable (g i) := Summable.of_norm_bounded ((hγ₁ i).mul_left (N i : ℝ)⁻¹)
    fun k ↦ (by dsimp only [g]; rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Nat.cast_nonneg _), Complex.norm_natCast, norm_mFourier_apply,
      mul_one] : ‖g i k‖ = _).le
  let linSum (k : d → ℤ) : ℝ := ∑ i : d, ((k i).natAbs : ℝ) / (N i : ℝ)
  have hpt (k : d → ℤ) : ∑ i : d, g i k = (linSum k : ℂ) * γ k * mFourier (-k) x := by
    dsimp only [g, linSum]; rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  have hedge : -anisotropicEdgeBias N γ x = ∑' k, (linSum k : ℂ) * γ k * mFourier (-k) x := by
    rw [anisotropicEdgeBias_def, neg_neg]
    exact (Finset.sum_congr rfl fun i _ ↦ tsum_mul_left.symm).trans
      ((Summable.tsum_finsetSum (s := Finset.univ) fun i _ ↦ hs_coord i).symm.trans
        (tsum_congr hpt))
  have hs_edge := (summable_sum (s := Finset.univ) fun i _ ↦ hs_coord i).congr hpt
  have hs_sq : Summable fun k : d → ℤ ↦ linSum k ^ 2 * ‖γ k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (norm_nonneg _)) (fun k ↦
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Finset.sum_le_sum fun i _ ↦ div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hN i)) 2)
        (norm_nonneg _)) hγ₂
  rw [sub_eq_add_neg _ (anisotropicEdgeBias N γ x), hedge, bartlettSpectralEstimator_eq_tsum,
    spectralDensitySeries_def, ← hs_bart.tsum_sub hs_spec,
    ← (hs_bart.sub hs_spec).tsum_add hs_edge,
    show (∑' k : d → ℤ, (((mBartlettWeight N k : ℂ) * γ k * mFourier (-k) x -
        γ k * mFourier (-k) x) + (linSum k : ℂ) * γ k * mFourier (-k) x)) =
      ∑' k : d → ℤ, (((mBartlettWeight N k - 1 + linSum k : ℝ) : ℂ) * γ k) * mFourier (-k) x from
      tsum_congr fun k ↦ by rw [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]; ring]
  refine norm_tsum_fourier_le hs_sq (fun k ↦ ?_) x
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mBartlettWeight_sub_one_add_sum_nonneg hN k)]
  exact mul_le_mul_of_nonneg_right (mBartlettWeight_sub_one_add_sum_le_sq hN k) (norm_nonneg _)

/-- **Isotropic leading edge-bias convergence** along `N^{(n)} = fun _ ↦ n`. -/
theorem tendstoUniformly_mul_bartlettSpectralEstimator_sub {γ : (d → ℤ) → ℂ}
    (hγ₂ : Summable fun k : d → ℤ ↦ (∑ i : d, ((k i).natAbs : ℝ)) ^ 2 * ‖γ k‖) :
    TendstoUniformly (fun (n : ℕ) (x : UnitAddTorus d) ↦
      (n : ℂ) * (bartlettSpectralEstimator (fun _ ↦ n) γ x - spectralDensitySeries γ x))
      (isotropicEdgeBiasCoeff γ) atTop := by
  have hγ₁ := summable_coord_natAbs_of_summable_sum_sq hγ₂
  set M := ∑' k : d → ℤ, (∑ i : d, ((k i).natAbs : ℝ)) ^ 2 * ‖γ k‖
  have hlim : Tendsto (fun n : ℕ ↦ M / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds hε)] with n hn hMn x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs_c (i : d) : Summable fun k : d → ℤ ↦ ((k i).natAbs : ℂ) * γ k * mFourier (-k) x :=
    Summable.of_norm_bounded (hγ₁ i) fun k ↦ by
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_mFourier_apply, mul_one]
  have hconst : (n : ℂ) * anisotropicEdgeBias (fun _ ↦ n) γ x = isotropicEdgeBiasCoeff γ x := by
    rw [anisotropicEdgeBias_def, isotropicEdgeBiasCoeff_def, mul_neg, neg_inj, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ ↦ by
        push_cast; rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]).trans
      ((Summable.tsum_finsetSum (s := Finset.univ) fun i _ ↦ hs_c i).symm.trans
        (tsum_congr fun k ↦ by rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]))
  rw [dist_comm, dist_eq_norm, ← hconst, ← mul_sub, norm_mul, Complex.norm_natCast]
  have hrem : ‖(bartlettSpectralEstimator (fun _ ↦ n) γ x - spectralDensitySeries γ x) -
      anisotropicEdgeBias (fun _ ↦ n) γ x‖ ≤ (n : ℝ)⁻¹ ^ 2 * M :=
    (norm_bartlettSpectralEstimator_sub_anisotropicEdgeBias_le
      (N := fun _ : d ↦ n) (fun _ ↦ hn) hγ₂ x).trans_eq (by
        rw [show (fun k : d → ℤ ↦ (∑ i : d, ((k i).natAbs : ℝ) / (n : ℝ)) ^ 2 * ‖γ k‖) =
          fun k ↦ (n : ℝ)⁻¹ ^ 2 * ((∑ i : d, ((k i).natAbs : ℝ)) ^ 2 * ‖γ k‖) by
            ext k; rw [← Finset.sum_div]; ring, tsum_mul_left])
  exact ((mul_le_mul_of_nonneg_left hrem hn_pos.le).trans_eq
    (by field_simp [hn_pos.ne'])).trans_lt hMn

/-- **Guyon's dimensional dichotomy (`|d| = 1`)**: root-sample-size untapered bias vanishes. -/
theorem tendstoUniformly_rpow_card_div_two_bartlett_sub_zero (hd : Fintype.card d = 1)
    {γ : (d → ℤ) → ℂ} (hγ₂ : Summable fun k : d → ℤ ↦ (∑ i : d, ((k i).natAbs : ℝ)) ^ 2 * ‖γ k‖) :
    TendstoUniformly (fun (n : ℕ) (x : UnitAddTorus d) ↦
      (((n : ℝ) ^ ((Fintype.card d : ℝ) / 2) : ℝ) : ℂ) *
        (bartlettSpectralEstimator (fun _ ↦ n) γ x - spectralDensitySeries γ x)) 0 atTop := by
  have hγ₁ : Summable fun k : d → ℤ ↦ (∑ i : d, ((k i).natAbs : ℝ)) * ‖γ k‖ := by
    simpa only [Finset.sum_mul] using
      summable_sum (s := Finset.univ) fun i _ ↦ summable_coord_natAbs_of_summable_sum_sq hγ₂ i
  set B := ∑' k : d → ℤ, (∑ i : d, ((k i).natAbs : ℝ)) * ‖γ k‖
  have hr0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (B + 1)) atTop (nhds 0) := by
    simpa only [zero_mul] using hr0.mul_const (B + 1)
  have hunif := Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_mul_bartlettSpectralEstimator_sub hγ₂) 1 zero_lt_one
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  filter_upwards [eventually_gt_atTop 0, hunif, hrpow.eventually (gt_mem_nhds hε)] with n hn h1 h2 x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow_eq : (n : ℝ) ^ ((Fintype.card d : ℝ) / 2) = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) := by
    rw [hd, Nat.cast_one, ← Real.rpow_add_one hn_pos.ne']; congr 1; ring
  rw [Pi.zero_apply, dist_zero_left, hpow_eq, Complex.ofReal_mul, Complex.ofReal_natCast,
    mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  have hx := h1 x; rw [dist_comm, dist_eq_norm] at hx
  have htri := norm_sub_norm_le ((n : ℂ) *
    (bartlettSpectralEstimator (fun _ ↦ n) γ x - spectralDensitySeries γ x))
    (isotropicEdgeBiasCoeff γ x)
  exact (mul_le_mul_of_nonneg_left (by linarith [norm_isotropicEdgeBiasCoeff_le hγ₁ x])
    (Real.rpow_nonneg hn_pos.le _)).trans_lt h2

/-- **Guyon's dimensional dichotomy (`|d| = 2`)**: root-sample-size untapered bias converges
uniformly to `isotropicEdgeBiasCoeff γ`. -/
theorem tendstoUniformly_rpow_card_div_two_bartlett_sub_card_two (hd : Fintype.card d = 2)
    {γ : (d → ℤ) → ℂ} (hγ₂ : Summable fun k : d → ℤ ↦ (∑ i : d, ((k i).natAbs : ℝ)) ^ 2 * ‖γ k‖) :
    TendstoUniformly (fun (n : ℕ) (x : UnitAddTorus d) ↦
      (((n : ℝ) ^ ((Fintype.card d : ℝ) / 2) : ℝ) : ℂ) *
        (bartlettSpectralEstimator (fun _ ↦ n) γ x - spectralDensitySeries γ x))
      (isotropicEdgeBiasCoeff γ) atTop := by
  refine (tendstoUniformly_congr ?_).mp (tendstoUniformly_mul_bartlettSpectralEstimator_sub hγ₂)
  filter_upwards [eventually_gt_atTop 0] with n _
  ext x; rw [hd, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Complex.ofReal_natCast]

/-- **Guyon's dimensional dichotomy (`|d| ≥ 3`)**: root-sample-size untapered bias norm diverges to
`+∞` whenever `isotropicEdgeBiasCoeff γ x ≠ 0`. -/
theorem tendsto_rpow_card_div_two_norm_bartlett_sub_atTop (hd : 3 ≤ Fintype.card d)
    {γ : (d → ℤ) → ℂ} (hγ₂ : Summable fun k : d → ℤ ↦ (∑ i : d, ((k i).natAbs : ℝ)) ^ 2 * ‖γ k‖)
    {x : UnitAddTorus d} (hx : isotropicEdgeBiasCoeff γ x ≠ 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((Fintype.card d : ℝ) / 2) *
      ‖bartlettSpectralEstimator (fun _ ↦ n) γ x - spectralDensitySeries γ x‖) atTop atTop := by
  have hpt := ((tendstoUniformly_mul_bartlettSpectralEstimator_sub hγ₂).tendsto_at x).norm
  have hexp_pos : 0 < (Fintype.card d : ℝ) / 2 - 1 := by
    linarith [show (3 : ℝ) ≤ Fintype.card d from Nat.ofNat_le_cast.mpr hd]
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((Fintype.card d : ℝ) / 2 - 1)) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  refine (hrpow.atTop_mul_pos (norm_pos_iff.mpr hx) hpt).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [norm_mul, Complex.norm_natCast, ← mul_assoc, ← Real.rpow_add_one hn_pos.ne', sub_add_cancel]
end GuyonEdgeBias

/-! ### 3. Dahlhaus–Künsch data tapering and the universal symmetric tent taper -/
section DahlhausKunschTapering
/-- **Discrete Dirichlet-energy identity** for a finite-support real univariate taper `v : ℤ → ℝ`
supported in `{0, …, N - 1}` with positive energy `H_2 = ∑ m ∈ Finset.range N, v (m : ℤ) ^ 2`. -/
theorem one_sub_univariate_taper_autocorr_eq_dirichlet {N : ℕ} {v : ℤ → ℝ}
    (hv_supp : ∀ m : ℤ, m < 0 ∨ (N : ℤ) ≤ m → v m = 0)
    (hv_pos : 0 < ∑ m ∈ Finset.range N, v (m : ℤ) ^ 2) (k : ℤ) :
    1 - (∑ m ∈ Finset.range N, v (m : ℤ) ^ 2)⁻¹ *
        ∑ p ∈ Finset.range N ×ˢ Finset.range N with (p.1 : ℤ) - (p.2 : ℤ) = k,
          v (p.1 : ℤ) * v (p.2 : ℤ) =
      (2 * ∑ m ∈ Finset.range N, v (m : ℤ) ^ 2)⁻¹ * ∑' m : ℤ, (v (m + k) - v m) ^ 2 := by
  set H₂ := ∑ m ∈ Finset.range N, v (m : ℤ) ^ 2; set S₀ : Finset ℤ := Finset.Ico 0 (N : ℤ)
  have hS₀_zero {m : ℤ} (hm : m ∉ S₀) : v m = 0 := hv_supp m (by rw [Finset.mem_Ico] at hm; omega)
  have hs_v2 : Summable fun m : ℤ ↦ v m ^ 2 :=
    summable_of_ne_finset_zero (s := S₀) fun m hm ↦ by rw [hS₀_zero hm, sq, mul_zero]
  have htsum_v2 : ∑' m : ℤ, v m ^ 2 = H₂ := by
    rw [tsum_eq_sum (s := S₀) fun m hm ↦ by rw [hS₀_zero hm, sq, mul_zero]]
    simp [S₀, H₂, Int.Ico_eq_finset_map]
  have hs_shift : Summable fun m : ℤ ↦ v (m + k) ^ 2 := (Equiv.addRight k).summable_iff.mpr hs_v2
  have htsum_shift : ∑' m : ℤ, v (m + k) ^ 2 = H₂ := by
    have h := (Equiv.addRight k).tsum_eq (fun m ↦ v m ^ 2)
    simpa only [Equiv.coe_addRight] using h.trans htsum_v2
  have hs_prod : Summable fun m : ℤ ↦ v (m + k) * v m :=
    summable_of_ne_finset_zero (s := S₀) fun m hm ↦ by rw [hS₀_zero hm, mul_zero]
  have htsum_prod : ∑' m : ℤ, v (m + k) * v m = ∑ p ∈ Finset.range N ×ˢ Finset.range N with
      (p.1 : ℤ) - (p.2 : ℤ) = k, v (p.1 : ℤ) * v (p.2 : ℤ) := by
    rw [tsum_eq_sum (s := S₀) fun m hm ↦ by rw [hS₀_zero hm, mul_zero]]
    let T : Finset ℤ := S₀.filter fun m ↦ 0 ≤ m + k ∧ m + k < (N : ℤ)
    have hfilt : ∑ m ∈ S₀, v (m + k) * v m = ∑ m ∈ T, v (m + k) * v m := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hmk; · rfl
      · rw [hv_supp (m + k) (by omega), zero_mul]
    rw [hfilt]
    exact Finset.sum_nbij' (fun m : ℤ ↦ ((m + k).toNat, m.toNat)) (fun p : ℕ × ℕ ↦ (p.2 : ℤ))
      (fun m hm ↦ by simp only [T, S₀, Finset.mem_filter, Finset.mem_Ico] at hm
                     exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr
                       (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩)
      (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
                     exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.cast_nonneg _,
                       Nat.cast_lt.mpr hp.1.2⟩, by omega, by omega⟩)
      (fun m hm ↦ Int.toNat_of_nonneg (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1)
      (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
                     exact Prod.ext (by omega) (Int.toNat_natCast p.2))
      fun m hm ↦ by simp only [T, S₀, Finset.mem_filter, Finset.mem_Ico] at hm
                    rw [Int.toNat_of_nonneg hm.2.1, Int.toNat_of_nonneg hm.1.1]
  rw [show (fun m : ℤ ↦ (v (m + k) - v m) ^ 2) =
        fun m ↦ (v (m + k) ^ 2 + v m ^ 2) - 2 * (v (m + k) * v m) by ext m; ring,
    (hs_shift.add hs_v2).tsum_sub (hs_prod.mul_left 2), hs_shift.tsum_add hs_v2, tsum_mul_left,
    htsum_shift, htsum_v2, htsum_prod]
  field_simp [hv_pos.ne']; ring

/-- **Discretized coordinate taper** `v_N^φ(m) = φ ((m + 1) / (N + 1))` for `φ : ℝ → ℝ`. -/
def coordProfileTaper (φ : ℝ → ℝ) (N : ℕ) (m : ℤ) : ℝ := φ (((m : ℝ) + 1) / ((N : ℝ) + 1))

/-- Definitional unfolding of `coordProfileTaper`. -/
theorem coordProfileTaper_def (φ : ℝ → ℝ) (N : ℕ) (m : ℤ) :
    coordProfileTaper φ N m = φ (((m : ℝ) + 1) / ((N : ℝ) + 1)) := by rfl

/-- The zero profile induces the identically zero coordinate taper. -/
@[simp, grind =] theorem coordProfileTaper_zero_left (N : ℕ) (m : ℤ) :
    coordProfileTaper 0 N m = 0 := by simp [coordProfileTaper_def]

section ProductTaper
variable {d : Type*} [Fintype d]

/-- **Separable product spatial taper** `h_N^φ(s) = ∏ i, coordProfileTaper φ (N i) (s i)`. -/
def productProfileTaper (φ : ℝ → ℝ) (N : d → ℕ) (s : d → ℤ) : ℂ :=
  ∏ i : d, (coordProfileTaper φ (N i) (s i) : ℂ)

/-- Definitional unfolding of `productProfileTaper`. -/
theorem productProfileTaper_def (φ : ℝ → ℝ) (N : d → ℕ) (s : d → ℤ) :
    productProfileTaper φ N s = ∏ i : d, (coordProfileTaper φ (N i) (s i) : ℂ) := by rfl

/-- The unit constant profile induces the identically `1` product spatial taper. -/
@[simp, grind =] theorem productProfileTaper_const_one (N : d → ℕ) (s : d → ℤ) :
    productProfileTaper (fun _ ↦ 1) N s = 1 := by
  simp [productProfileTaper_def, coordProfileTaper_def]

private lemma taperAutocorr_productProfileTaper_eq_prod (φ : ℝ → ℝ) (N : d → ℕ) (k : d → ℤ) :
    taperAutocorr (spatialBox N) (productProfileTaper φ N) k =
      ((∏ i : d, (∑ m ∈ Finset.range (N i), coordProfileTaper φ (N i) (m : ℤ) ^ 2)⁻¹ *
        ∑ p ∈ Finset.range (N i) ×ˢ Finset.range (N i) with (p.1 : ℤ) - (p.2 : ℤ) = k i,
          coordProfileTaper φ (N i) (p.1 : ℤ) * coordProfileTaper φ (N i) (p.2 : ℤ) : ℝ) : ℂ) := by
  classical
  have henergy : taperEnergy (spatialBox N) (productProfileTaper φ N) =
      ∏ i : d, ∑ m ∈ Finset.range (N i), coordProfileTaper φ (N i) (m : ℤ) ^ 2 := by
    rw [taperEnergy_def, sum_spatialBox]
    simp_rw [show ∀ m : d → ℕ, ‖productProfileTaper φ N (fun i ↦ (m i : ℤ))‖ ^ 2 =
        ∏ i : d, coordProfileTaper φ (N i) (m i : ℤ) ^ 2 from fun m ↦ by
      rw [productProfileTaper_def, norm_prod, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]]
    exact (Finset.prod_univ_sum (t := fun i ↦ Finset.range (N i))
      (f := fun i (m : ℕ) ↦ coordProfileTaper φ (N i) (m : ℤ) ^ 2)).symm
  rw [taperAutocorr_def, spatialTaperedAutocov_def, henergy, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, Complex.ofReal_mul, Complex.ofReal_inv]; congr 1
  let S (i : d) := {p ∈ Finset.range (N i) ×ˢ Finset.range (N i) | (p.1 : ℤ) - (p.2 : ℤ) = k i}
  rw [Complex.ofReal_prod]; simp_rw [Complex.ofReal_sum]
  rw [Finset.prod_univ_sum (t := S) (f := fun i p ↦
    ((coordProfileTaper φ (N i) (p.1 : ℤ) * coordProfileTaper φ (N i) (p.2 : ℤ) : ℝ) : ℂ))]
  exact (Finset.sum_nbij'
    (fun (f : ∀ i, ℕ × ℕ) ↦ (fun i ↦ ((f i).1 : ℤ), fun i ↦ ((f i).2 : ℤ)))
    (fun (q : (d → ℤ) × (d → ℤ)) (i : d) ↦ ((q.1 i).toNat, (q.2 i).toNat))
    (fun f hf ↦ by
      rw [Fintype.mem_piFinset] at hf
      simp only [Finset.mem_filter, Finset.mem_product, mem_spatialBox]
      exact ⟨⟨fun i ↦ ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr
          (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp (hf i)).1).1)⟩,
        fun i ↦ ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr
          (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp (hf i)).1).2)⟩⟩,
        funext fun i ↦ (Finset.mem_filter.mp (hf i)).2⟩)
    (fun q hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, mem_spatialBox] at hq
      refine Fintype.mem_piFinset.mpr fun i ↦ ?_
      have h1 := hq.1.1 i; have h2 := hq.1.2 i; have hk := congr_fun hq.2 i
      simp only [Pi.sub_apply] at hk; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩)
    (fun f _ ↦ by ext i <;> simp)
    (fun q hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, mem_spatialBox] at hq
      exact Prod.ext (funext fun i ↦ Int.toNat_of_nonneg (hq.1.1 i).1)
        (funext fun i ↦ Int.toNat_of_nonneg (hq.1.2 i).1))
    fun f _ ↦ by
      rw [map_one, one_mul, mul_one, productProfileTaper_def, productProfileTaper_def, map_prod,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [Complex.conj_ofReal, Complex.ofReal_mul]).symm

private lemma coord_autocorr_bounds {φ : ℝ → ℝ} (hφ_nonneg : ∀ t, 0 ≤ φ t)
    (hφ_le_zero : ∀ t ≤ 0, φ t = 0) (hφ_one_le : ∀ t, 1 ≤ t → φ t = 0)
    {L : ℝ} (hφ_lip : ∀ t s, |φ t - φ s| ≤ L * |t - s|) {c₀ : ℝ} (hc₀ : 0 < c₀) {N : ℕ}
    (hE : c₀ * ((N : ℝ) + 1) ≤ ∑ m ∈ Finset.range N, coordProfileTaper φ N (m : ℤ) ^ 2) (q : ℤ) :
    let c := (∑ m ∈ Finset.range N, coordProfileTaper φ N (m : ℤ) ^ 2)⁻¹ *
      ∑ p ∈ Finset.range N ×ˢ Finset.range N with (p.1 : ℤ) - (p.2 : ℤ) = q,
        coordProfileTaper φ N (p.1 : ℤ) * coordProfileTaper φ N (p.2 : ℤ)
    0 ≤ c ∧ c ≤ 1 ∧ 1 - c ≤ (L ^ 2 / c₀) * ((q : ℝ) ^ 2 / ((N : ℝ) + 1) ^ 2) := by
  intro c; set H₂ := ∑ m ∈ Finset.range N, coordProfileTaper φ N (m : ℤ) ^ 2
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hH₂_pos : 0 < H₂ := (mul_pos hc₀ hN1_pos).trans_le hE
  have hv_supp (m : ℤ) (hm : m < 0 ∨ (N : ℤ) ≤ m) : coordProfileTaper φ N m = 0 := by
    rw [coordProfileTaper_def]; rcases hm with hlt | hge
    · exact hφ_le_zero _ (div_nonpos_of_nonpos_of_nonneg
        (by exact_mod_cast (show m + 1 ≤ 0 by omega)) hN1_pos.le)
    · exact hφ_one_le _ ((one_le_div hN1_pos).mpr
        (by linarith [show (N : ℝ) ≤ m by exact_mod_cast hge]))
  have hdir := one_sub_univariate_taper_autocorr_eq_dirichlet hv_supp hH₂_pos q
  change 1 - c = (2 * H₂)⁻¹ *
    ∑' m : ℤ, (coordProfileTaper φ N (m + q) - coordProfileTaper φ N m) ^ 2 at hdir
  let A : Finset ℤ := Finset.Ico 0 (N : ℤ) ∪ (Finset.Ico 0 (N : ℤ)).image (fun r ↦ r - q)
  have hcardA : (#A : ℝ) ≤ 2 * (N : ℝ) := by
    have hc1 : #(Finset.Ico (0 : ℤ) (N : ℤ)) = N := by simp
    have hc2 := Finset.card_image_le (f := fun r : ℤ ↦ r - q) (s := Finset.Ico 0 (N : ℤ))
    exact_mod_cast (Finset.card_union_le _ _).trans (by omega : _ ≤ 2 * N)
  have hzero_out (m : ℤ) (hm : m ∉ A) :
      (coordProfileTaper φ N (m + q) - coordProfileTaper φ N m) ^ 2 = 0 := by
    simp only [A, Finset.mem_union, Finset.mem_Ico, Finset.mem_image, not_or, not_and,
      not_exists] at hm
    rw [hv_supp _ (by by_contra hb; exact hm.2 (m + q) ⟨by omega, by omega⟩ (by omega)),
      hv_supp m (by omega), sub_self, sq, mul_zero]
  have hterm_le (m : ℤ) : (coordProfileTaper φ N (m + q) - coordProfileTaper φ N m) ^ 2 ≤
      L ^ 2 * (q : ℝ) ^ 2 / ((N : ℝ) + 1) ^ 2 := by
    have hlip := hφ_lip ((((m + q : ℤ) : ℝ) + 1) / ((N : ℝ) + 1)) (((m : ℝ) + 1) / ((N : ℝ) + 1))
    change |coordProfileTaper φ N (m + q) - coordProfileTaper φ N m| ≤ _ at hlip
    rw [show (((m + q : ℤ) : ℝ) + 1) / ((N : ℝ) + 1) - ((m : ℝ) + 1) / ((N : ℝ) + 1) =
      (q : ℝ) / ((N : ℝ) + 1) by push_cast; field_simp [hN1_pos.ne']; ring, abs_div,
      abs_of_pos hN1_pos] at hlip
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
    rw [sq_abs] at hsq; exact hsq.trans_eq (by rw [mul_pow, div_pow, sq_abs, mul_div_assoc])
  have htsum_nn : 0 ≤ ∑' m : ℤ, (coordProfileTaper φ N (m + q) - coordProfileTaper φ N m) ^ 2 :=
    tsum_nonneg fun m ↦ sq_nonneg _
  have htsum_le : ∑' m : ℤ, (coordProfileTaper φ N (m + q) - coordProfileTaper φ N m) ^ 2 ≤
      2 * (N : ℝ) * (L ^ 2 * (q : ℝ) ^ 2 / ((N : ℝ) + 1) ^ 2) := by
    rw [tsum_eq_sum (s := A) hzero_out]
    exact (Finset.sum_le_sum fun m _ ↦ hterm_le m).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcardA (by positivity))
  refine ⟨mul_nonneg (inv_nonneg.mpr hH₂_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hφ_nonneg _) (hφ_nonneg _)),
    by linarith [show 0 ≤ 1 - c by rw [hdir]; exact mul_nonneg (by positivity) htsum_nn], ?_⟩
  rw [hdir]
  have hinv : (2 * H₂)⁻¹ ≤ (2 * (c₀ * ((N : ℝ) + 1)))⁻¹ := inv_anti₀ (by positivity) (by linarith)
  have hnum : 2 * (N : ℝ) * (L ^ 2 * (q : ℝ) ^ 2 / ((N : ℝ) + 1) ^ 2) ≤
      2 * ((N : ℝ) + 1) * (L ^ 2 * (q : ℝ) ^ 2 / ((N : ℝ) + 1) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact (mul_le_mul hinv (htsum_le.trans hnum) htsum_nn (by positivity)).trans_eq
    (by field_simp [hc₀.ne', hN1_pos.ne'])

/-- The normalized autocorrelation of any real product taper has zero imaginary part. -/
theorem taperAutocorr_productProfileTaper_im_eq_zero (φ : ℝ → ℝ) (N : d → ℕ) (k : d → ℤ) :
    (taperAutocorr (spatialBox N) (productProfileTaper φ N) k).im = 0 := by
  rw [taperAutocorr_productProfileTaper_eq_prod, Complex.ofReal_im]

/-- For nonnegative `φ`, `taperAutocorr (spatialBox N) (productProfileTaper φ N) k` has
nonnegative real part. -/
theorem taperAutocorr_productProfileTaper_re_nonneg {φ : ℝ → ℝ} (hφ_nonneg : ∀ t, 0 ≤ φ t)
    (N : d → ℕ) (k : d → ℤ) :
    0 ≤ (taperAutocorr (spatialBox N) (productProfileTaper φ N) k).re := by
  rw [taperAutocorr_productProfileTaper_eq_prod, Complex.ofReal_re]
  exact Finset.prod_nonneg fun i _ ↦ mul_nonneg
    (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hφ_nonneg _) (hφ_nonneg _))

/-- `1 - (taperAutocorr (spatialBox N) (productProfileTaper φ N) k).re` is always nonnegative. -/
theorem one_sub_re_taperAutocorr_productProfileTaper_nonneg (φ : ℝ → ℝ) (N : d → ℕ) (k : d → ℤ) :
    0 ≤ 1 - (taperAutocorr (spatialBox N) (productProfileTaper φ N) k).re := by
  linarith [(Complex.re_le_norm _).trans (norm_taperAutocorr_le_one (spatialBox N)
    (productProfileTaper φ N) k)]

/-- **Dahlhaus–Künsch `O(∑ i, (N_i + 1)⁻²)` autocorrelation bound** for product tapers. -/
theorem one_sub_re_taperAutocorr_productProfileTaper_le_add_one {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ t, 0 ≤ φ t) (hφ_le_zero : ∀ t ≤ 0, φ t = 0) (hφ_one_le : ∀ t, 1 ≤ t → φ t = 0)
    {L : ℝ} (hφ_lip : ∀ t s, |φ t - φ s| ≤ L * |t - s|) {c₀ : ℝ} (hc₀ : 0 < c₀) {N : d → ℕ}
    (hE : ∀ i, c₀ * ((N i : ℝ) + 1) ≤ ∑ m ∈ Finset.range (N i), coordProfileTaper φ (N i) m ^ 2)
    (k : d → ℤ) : 1 - (taperAutocorr (spatialBox N) (productProfileTaper φ N) k).re ≤
      (L ^ 2 / c₀) * ∑ i : d, (k i : ℝ) ^ 2 / ((N i : ℝ) + 1) ^ 2 := by
  rw [taperAutocorr_productProfileTaper_eq_prod, Complex.ofReal_re]
  have hb := fun i : d ↦ coord_autocorr_bounds hφ_nonneg hφ_le_zero hφ_one_le hφ_lip hc₀
    (hE i) (k i)
  have hsub := (prod_one_sub_bounds Finset.univ
    (u := fun i ↦ 1 - (∑ m ∈ Finset.range (N i), coordProfileTaper φ (N i) (m : ℤ) ^ 2)⁻¹ *
      ∑ p ∈ Finset.range (N i) ×ˢ Finset.range (N i) with (p.1 : ℤ) - (p.2 : ℤ) = k i,
        coordProfileTaper φ (N i) (p.1 : ℤ) * coordProfileTaper φ (N i) (p.2 : ℤ))
    (fun i _ ↦ sub_nonneg.mpr (hb i).2.1) (fun i _ ↦ sub_le_self 1 (hb i).1)).1.2
  simp only [sub_sub_cancel] at hsub
  exact hsub.trans (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ (hb i).2.2)

/-- **Dahlhaus–Künsch `O(∑ i, N_i⁻²)` autocorrelation bound** for product tapers. -/
theorem one_sub_re_taperAutocorr_productProfileTaper_le {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ t, 0 ≤ φ t) (hφ_le_zero : ∀ t ≤ 0, φ t = 0) (hφ_one_le : ∀ t, 1 ≤ t → φ t = 0)
    {L : ℝ} (hφ_lip : ∀ t s, |φ t - φ s| ≤ L * |t - s|) {c₀ : ℝ} (hc₀ : 0 < c₀) {N : d → ℕ}
    (hE : ∀ i, c₀ * ((N i : ℝ) + 1) ≤ ∑ m ∈ Finset.range (N i), coordProfileTaper φ (N i) m ^ 2)
    (k : d → ℤ) : 1 - (taperAutocorr (spatialBox N) (productProfileTaper φ N) k).re ≤
      (L ^ 2 / c₀) * ∑ i : d, (k i : ℝ) ^ 2 / (N i : ℝ) ^ 2 := by
  have hN_pos (i : d) : 0 < N i := by
    by_contra h0; have hEi := hE i
    rw [Nat.eq_zero_of_not_pos h0, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add,
      mul_one] at hEi; linarith
  refine (one_sub_re_taperAutocorr_productProfileTaper_le_add_one hφ_nonneg hφ_le_zero hφ_one_le
    hφ_lip hc₀ hE k).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (div_nonneg (sq_nonneg L) hc₀.le))
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (Nat.cast_pos.mpr (hN_pos i)))
    (by nlinarith [show (0 : ℝ) ≤ N i by positivity])

/-- **Second-order `O(∑ i, N_i⁻²)` expected periodogram bias bound** on `spatialBox N`. -/
theorem norm_integral_spatialTaperedPeriodogram_productProfileTaper_sub_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ t, 0 ≤ φ t) (hφ_le_zero : ∀ t ≤ 0, φ t = 0) (hφ_one_le : ∀ t, 1 ≤ t → φ t = 0)
    {L : ℝ} (hφ_lip : ∀ t s, |φ t - φ s| ≤ L * |t - s|) {c₀ : ℝ} (hc₀ : 0 < c₀) {N : d → ℕ}
    (hE : ∀ i, c₀ * ((N i : ℝ) + 1) ≤ ∑ m ∈ Finset.range (N i), coordProfileTaper φ (N i) m ^ 2)
    {X : (d → ℤ) → Ω → ℂ} {γ : (d → ℤ) → ℂ}
    (hint : ∀ s ∈ spatialBox N, ∀ t ∈ spatialBox N, Integrable (fun ω ↦ X s ω * conj (X t ω)) P)
    (hcov : ∀ s ∈ spatialBox N, ∀ t ∈ spatialBox N, ∫ ω, X s ω * conj (X t ω) ∂P = γ (s - t))
    (hγ : Summable fun k ↦ ‖γ k‖)
    (hγ₂ : ∀ i : d, Summable fun k : d → ℤ ↦ (k i : ℝ) ^ 2 * ‖γ k‖) (x : UnitAddTorus d) :
    ‖(∫ ω, (spatialTaperedPeriodogram (spatialBox N) (productProfileTaper φ N)
        (fun s ↦ X s ω) x : ℂ) ∂P) - spectralDensitySeries γ x‖ ≤
      (L ^ 2 / c₀) * ∑ i : d, (N i : ℝ)⁻¹ ^ 2 * ∑' k : d → ℤ, (k i : ℝ) ^ 2 * ‖γ k‖ := by
  rw [integral_ofReal_spatialTaperedPeriodogram_eq_sum P (spatialBox N)
    (productProfileTaper φ N) hint hcov x,
    show (∑ k ∈ spatialLagSet (spatialBox N),
        taperAutocorr (spatialBox N) (productProfileTaper φ N) k * γ k * mFourier (-k) x) =
      ∑' k : d → ℤ, taperAutocorr (spatialBox N) (productProfileTaper φ N) k * γ k *
        mFourier (-k) x from (tsum_eq_sum fun k hk ↦ by
      rw [taperAutocorr_def, spatialTaperedAutocov_eq_zero_of_notMem_spatialLagSet hk, zero_mul,
        zero_mul]).symm]
  refine (norm_weighted_sub_spectralDensitySeries_le
    (fun k ↦ norm_taperAutocorr_le_one (spatialBox N) (productProfileTaper φ N) k) hγ
    (fun i ↦ ((hγ₂ i).mul_left ((N i : ℝ)⁻¹ ^ 2)).mul_left (L ^ 2 / c₀)) (fun k ↦ ?_) x).trans_eq ?_
  · have hc_re : taperAutocorr (spatialBox N) (productProfileTaper φ N) k - 1 =
        (((taperAutocorr (spatialBox N) (productProfileTaper φ N) k).re - 1 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [taperAutocorr_productProfileTaper_im_eq_zero]
    rw [hc_re, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (one_sub_re_taperAutocorr_productProfileTaper_nonneg φ N k)]
    refine (mul_le_mul_of_nonneg_right (one_sub_re_taperAutocorr_productProfileTaper_le hφ_nonneg
      hφ_le_zero hφ_one_le hφ_lip hc₀ hE k) (norm_nonneg _)).trans_eq ?_
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [div_eq_inv_mul, inv_pow]; ring
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [tsum_mul_left, tsum_mul_left]
end ProductTaper

/-- **Symmetric triangular tent taper** `φ_tent(t) = max 0 (1 - |2 t - 1|)` on `ℝ`. -/
def tentTaperProfile (t : ℝ) : ℝ := max 0 (1 - |2 * t - 1|)

/-- Definitional unfolding of `tentTaperProfile`. -/
theorem tentTaperProfile_def (t : ℝ) : tentTaperProfile t = max 0 (1 - |2 * t - 1|) := by rfl

/-- `tentTaperProfile` is everywhere nonnegative on `ℝ`. -/
theorem tentTaperProfile_nonneg (t : ℝ) : 0 ≤ tentTaperProfile t := le_max_left 0 _

/-- `tentTaperProfile t = 0` for all `t ≤ 0`. -/
theorem tentTaperProfile_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : tentTaperProfile t = 0 := by
  rw [tentTaperProfile_def]; exact max_eq_left (by rw [abs_of_nonpos (by linarith)]; linarith)

/-- `tentTaperProfile t = 0` for all `1 ≤ t`. -/
theorem tentTaperProfile_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : tentTaperProfile t = 0 := by
  rw [tentTaperProfile_def]; exact max_eq_left (by rw [abs_of_nonneg (by linarith)]; linarith)

/-- The symmetric tent taper vanishes at the left endpoint `0`. -/
@[simp, grind =] theorem tentTaperProfile_zero : tentTaperProfile 0 = 0 :=
  tentTaperProfile_eq_zero_of_nonpos le_rfl

/-- The symmetric tent taper vanishes at the right endpoint `1`. -/
@[simp, grind =] theorem tentTaperProfile_one : tentTaperProfile 1 = 0 :=
  tentTaperProfile_eq_zero_of_one_le le_rfl

/-- The symmetric tent taper attains its peak value `1` at the midpoint `2⁻¹`. -/
@[simp, grind =] theorem tentTaperProfile_inv_two : tentTaperProfile 2⁻¹ = 1 := by
  rw [tentTaperProfile_def]; norm_num

/-- `tentTaperProfile` is `2`-Lipschitz on all of `ℝ`. -/
theorem abs_tentTaperProfile_sub_le (t s : ℝ) :
    |tentTaperProfile t - tentTaperProfile s| ≤ 2 * |t - s| := by
  rw [tentTaperProfile_def, tentTaperProfile_def, max_comm 0, max_comm 0]
  exact (abs_max_sub_max_le_abs _ _ 0).trans ((congrArg abs (by ring)).trans_le
    ((abs_abs_sub_abs_le_abs_sub (2 * s - 1) (2 * t - 1)).trans_eq
      (by rw [show (2 * s - 1) - (2 * t - 1) = -(2 * (t - s)) by ring, abs_neg, abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])))

/-- **Linear energy lower bound for `tentTaperProfile`**: for every `1 ≤ N`,
`(N + 1) / 6 ≤ ∑ m ∈ Finset.range N, coordProfileTaper tentTaperProfile N m ^ 2`. -/
theorem sum_coordProfileTaper_tentTaperProfile_sq_ge {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) + 1) / 6 ≤ ∑ m ∈ Finset.range N, coordProfileTaper tentTaperProfile N (m : ℤ) ^ 2 := by
  have hsum_sq (q : ℕ) : 6 * ∑ r ∈ Finset.range q, ((r : ℝ) + 1) ^ 2 =
      (q : ℝ) * ((q : ℝ) + 1) * (2 * (q : ℝ) + 1) := by
    induction q with | zero => simp | succ q ih =>
      rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  let f (m : ℕ) : ℝ := coordProfileTaper tentTaperProfile N (m : ℤ) ^ 2
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hleft (r : ℕ) (hr : 2 * ((r : ℝ) + 1) ≤ (N : ℝ) + 1) :
      ((N : ℝ) + 1) ^ 2 * f r = 4 * ((r : ℝ) + 1) ^ 2 := by
    dsimp only [f]; rw [coordProfileTaper_def, tentTaperProfile_def, Int.cast_natCast]
    rw [abs_of_nonpos (by rw [mul_div_assoc', sub_nonpos, div_le_one hden]; exact hr),
      show 1 - -(2 * (((r : ℝ) + 1) / ((N : ℝ) + 1)) - 1) =
        2 * ((r : ℝ) + 1) / ((N : ℝ) + 1) by ring, max_eq_right (by positivity)]
    field_simp [hden.ne']; ring
  have hsymm (r : ℕ) (hr : r < N) : f (N - 1 - r) = f r := by
    dsimp only [f]; rw [coordProfileTaper_def, coordProfileTaper_def, tentTaperProfile_def,
      tentTaperProfile_def, Int.cast_natCast, Int.cast_natCast]
    have hcast : ((N - 1 - r : ℕ) : ℝ) + 1 = (N : ℝ) - r := by
      rw [show ((N - 1 - r : ℕ) : ℝ) + 1 = (((N - 1 - r) + 1 : ℕ) : ℝ) by push_cast; ring,
        show (N - 1 - r) + 1 = N - r by omega, Nat.cast_sub hr.le]
    rw [mul_div_assoc', mul_div_assoc', show 2 * (((N - 1 - r : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) - 1 =
      -(2 * ((r : ℝ) + 1) / ((N : ℝ) + 1) - 1) by rw [hcast]; field_simp [hden.ne']; ring, abs_neg]
  suffices hgoal : ((N : ℝ) + 1) ^ 3 ≤ 6 * ((N : ℝ) + 1) ^ 2 * ∑ m ∈ Finset.range N, f m by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
    exact le_of_mul_le_mul_left (by linarith : ((N : ℝ) + 1) ^ 2 * ((N : ℝ) + 1) ≤
      ((N : ℝ) + 1) ^ 2 * ((∑ m ∈ Finset.range N, f m) * 6)) (by positivity)
  let q := N / 2
  have hval : ((N : ℝ) + 1) ^ 2 * ∑ r ∈ Finset.range q, f r =
      4 * ∑ r ∈ Finset.range q, ((r : ℝ) + 1) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun r hr ↦ hleft r (by
      have hrq := Finset.mem_range.mp hr; exact_mod_cast (by omega : 2 * (r + 1) ≤ N + 1))
  rcases Nat.even_or_odd' N with ⟨k, hNk | hNk⟩ <;> (have hqk : q = k := by dsimp only [q]; omega)
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hsplit : ∑ m ∈ Finset.range N, f m = 2 * ∑ r ∈ Finset.range q, f r := by
      have hrefl : ∑ x ∈ Finset.range q, f (q + (q - 1 - x)) = ∑ r ∈ Finset.range q, f r :=
        Finset.sum_congr rfl fun r hr ↦ by
          rw [show q + (q - 1 - r) = N - 1 - r by rw [Finset.mem_range] at hr; omega]
          exact hsymm r (by rw [Finset.mem_range] at hr; omega)
      rw [show N = q + q by omega, Finset.sum_range_add,
        ← Finset.sum_range_reflect (fun x ↦ f (q + x)) q, hrefl, two_mul]
    rw [hsplit, show 6 * ((N : ℝ) + 1) ^ 2 * (2 * ∑ r ∈ Finset.range q, f r) =
        12 * (((N : ℝ) + 1) ^ 2 * ∑ r ∈ Finset.range q, f r) by ring, hval,
      show 12 * (4 * ∑ r ∈ Finset.range q, ((r : ℝ) + 1) ^ 2) =
        8 * (6 * ∑ r ∈ Finset.range q, ((r : ℝ) + 1) ^ 2) by ring, hsum_sq q, hqk, hNk]
    push_cast; linarith [show 0 ≤ (2 * (k : ℝ) + 1) *
        (4 * ((k : ℝ) - 1) ^ 2 + 12 * ((k : ℝ) - 1) + 7) from
      mul_nonneg (by positivity) (by nlinarith [sq_nonneg ((k : ℝ) - 1)]),
      show 8 * ((k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) - (2 * (k : ℝ) + 1) ^ 3 =
        (2 * (k : ℝ) + 1) * (4 * ((k : ℝ) - 1) ^ 2 + 12 * ((k : ℝ) - 1) + 7) by ring]
  · have hsplit : ∑ m ∈ Finset.range N, f m = f q + 2 * ∑ r ∈ Finset.range q, f r := by
      have hrefl : ∑ x ∈ Finset.range q, f (q + 1 + (q - 1 - x)) = ∑ r ∈ Finset.range q, f r :=
        Finset.sum_congr rfl fun r hr ↦ by
          rw [show q + 1 + (q - 1 - r) = N - 1 - r by rw [Finset.mem_range] at hr; omega]
          exact hsymm r (by rw [Finset.mem_range] at hr; omega)
      rw [show N = (q + 1) + q by omega, Finset.sum_range_add, Finset.sum_range_succ,
        ← Finset.sum_range_reflect (fun x ↦ f (q + 1 + x)) q, hrefl]; ring
    have hmid : f q = 1 := by
      dsimp only [f]; rw [coordProfileTaper_def, tentTaperProfile_def, Int.cast_natCast,
        show 2 * (((q : ℝ) + 1) / ((N : ℝ) + 1)) - 1 = 0 by
          rw [hqk, hNk]; push_cast; field_simp [hden.ne']; ring,
        abs_zero, sub_zero, max_eq_right zero_le_one, one_pow]
    rw [hsplit, hmid, show 6 * ((N : ℝ) + 1) ^ 2 * (1 + 2 * ∑ r ∈ Finset.range q, f r) =
        6 * ((N : ℝ) + 1) ^ 2 + 12 * (((N : ℝ) + 1) ^ 2 * ∑ r ∈ Finset.range q, f r) by ring, hval,
      show 12 * (4 * ∑ r ∈ Finset.range q, ((r : ℝ) + 1) ^ 2) =
        8 * (6 * ∑ r ∈ Finset.range q, ((r : ℝ) + 1) ^ 2) by ring, hsum_sq q, hqk, hNk]
    push_cast; linarith [show 0 ≤ 8 * ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 2 + 1) by positivity,
      show 6 * (2 * (k : ℝ) + 1 + 1) ^ 2 +
          8 * ((k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) - (2 * (k : ℝ) + 1 + 1) ^ 3 =
        8 * ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 2 + 1) by ring]

/-- **Root-sample-size bias elimination in dimensions `d ≤ 3` via `tentTaperProfile`**. -/
theorem tendstoUniformly_rpow_card_div_two_tentTaperProfile_bias_zero {d : Type*} [Fintype d]
    (hd : Fintype.card d ≤ 3) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : (d → ℤ) → Ω → ℂ} {γ : (d → ℤ) → ℂ}
    (hint : ∀ n : ℕ, ∀ s ∈ spatialBox (fun _ : d ↦ n), ∀ t ∈ spatialBox (fun _ : d ↦ n),
      Integrable (fun ω ↦ X s ω * conj (X t ω)) P)
    (hcov : ∀ n : ℕ, ∀ s ∈ spatialBox (fun _ : d ↦ n), ∀ t ∈ spatialBox (fun _ : d ↦ n),
      ∫ ω, X s ω * conj (X t ω) ∂P = γ (s - t))
    (hγ : Summable fun k ↦ ‖γ k‖)
    (hγ₂ : ∀ i : d, Summable fun k : d → ℤ ↦ (k i : ℝ) ^ 2 * ‖γ k‖) :
    TendstoUniformly (fun (n : ℕ) (x : UnitAddTorus d) ↦
      (((n : ℝ) ^ ((Fintype.card d : ℝ) / 2) : ℝ) : ℂ) *
        ((∫ ω, (spatialTaperedPeriodogram (spatialBox (fun _ ↦ n))
            (productProfileTaper tentTaperProfile (fun _ ↦ n)) (fun s ↦ X s ω) x : ℂ) ∂P) -
          spectralDensitySeries γ x)) 0 atTop := by
  set C := (2 ^ 2 / (1 / 6 : ℝ)) * ∑ i : d, ∑' k : d → ℤ, (k i : ℝ) ^ 2 * ‖γ k‖
  have hexp_pos : 0 < 2 - (Fintype.card d : ℝ) / 2 := by
    linarith [show (Fintype.card d : ℝ) ≤ 3 from Nat.cast_le.mpr hd]
  have hr0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 - (Fintype.card d : ℝ) / 2))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 - (Fintype.card d : ℝ) / 2)) * C)
      atTop (nhds 0) := by simpa only [zero_mul] using hr0.mul_const C
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds hε)] with n hn hCn x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Pi.zero_apply, dist_zero_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  have hb := norm_integral_spatialTaperedPeriodogram_productProfileTaper_sub_le P
    tentTaperProfile_nonneg (fun _ ht ↦ tentTaperProfile_eq_zero_of_nonpos ht)
    (fun _ ht ↦ tentTaperProfile_eq_zero_of_one_le ht) abs_tentTaperProfile_sub_le
    (by norm_num : (0 : ℝ) < 1 / 6) (N := fun _ : d ↦ n)
    (fun _ ↦ by simpa [div_eq_inv_mul] using sum_coordProfileTaper_tentTaperProfile_sq_ge hn)
    (hint n) (hcov n) hγ hγ₂ x
  have hpull : ((2 : ℝ) ^ 2 / (1 / 6)) * ∑ i, (n : ℝ)⁻¹ ^ 2 * ∑' k, (k i : ℝ) ^ 2 * ‖γ k‖ =
      (n : ℝ) ^ (-(2 : ℝ)) * C := by
    rw [Real.rpow_neg hn_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      inv_pow, ← Finset.mul_sum]; dsimp only [C]; ring
  exact ((mul_le_mul_of_nonneg_left (hb.trans_eq hpull) (Real.rpow_nonneg hn_pos.le _)).trans_eq
    (by rw [← mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring)).trans_lt hCn
end DahlhausKunschTapering

/-! ### 4. Stationary moving-average separation witnesses in dimensions `2` and `3` -/
section MovingAverageWitness
/-- **First-order coordinate moving-average stationary random field** on `UnitAddTorus (Fin m)`. -/
def movingAvgField {m : ℕ} [NeZero m] (s : Fin m → ℤ) (ω : UnitAddTorus (Fin m)) : ℂ :=
  mFourier (-s) ω + (2⁻¹ : ℂ) * mFourier (-(s - Pi.single 0 1)) ω

/-- Definitional unfolding of `movingAvgField`. -/
theorem movingAvgField_def {m : ℕ} [NeZero m] (s : Fin m → ℤ) (ω : UnitAddTorus (Fin m)) :
    movingAvgField s ω = mFourier (-s) ω + (2⁻¹ : ℂ) * mFourier (-(s - Pi.single 0 1)) ω := by rfl

/-- **Finitely supported moving-average covariance** `γ(0) = 5 / 4`, `γ(±e_0) = 1 / 2`, `0` else. -/
def movingAvgCov {m : ℕ} [NeZero m] (k : Fin m → ℤ) : ℂ :=
  if k = 0 then 5 / 4 else if k = Pi.single 0 1 ∨ k = -Pi.single 0 1 then 1 / 2 else 0

/-- Definitional unfolding of `movingAvgCov`. -/
theorem movingAvgCov_def {m : ℕ} [NeZero m] (k : Fin m → ℤ) : movingAvgCov k =
    if k = 0 then 5 / 4 else if k = Pi.single 0 1 ∨ k = -Pi.single 0 1 then 1 / 2 else 0 := by rfl

private lemma movingAvgField_properties {m : ℕ} [NeZero m] :
    Nontrivial (UnitAddTorus (Fin m)) ∧ isotropicEdgeBiasCoeff (movingAvgCov (m := m)) 0 = -1 ∧
      (∀ s t : Fin m → ℤ, Integrable (fun ω ↦ movingAvgField s ω * conj (movingAvgField t ω))
        volume) ∧
      (∀ s t : Fin m → ℤ, ∫ ω, movingAvgField s ω * conj (movingAvgField t ω) =
        movingAvgCov (s - t)) ∧
      (∀ g : (Fin m → ℤ) → ℝ, Summable fun k ↦ g k * ‖movingAvgCov k‖) := by
  let e : Fin m → ℤ := Pi.single 0 1
  have he_ne : e ≠ 0 := fun h ↦ by have := congr_fun h 0; simp [e] at this
  have hnp : e ≠ -e := fun h ↦ by have := congr_fun h 0; simp [e] at this
  have hsupp {k : Fin m → ℤ} (hk : k ∉ ({0, e, -e} : Finset (Fin m → ℤ))) : movingAvgCov k = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [movingAvgCov_def, e, hk.1, hk.2.1, hk.2.2]
  refine ⟨inferInstance, ?_, fun s t ↦
    Continuous.integrable_of_hasCompactSupport (by simp only [movingAvgField_def]; fun_prop)
      (.of_compactSpace _), fun s t ↦ ?_, fun g ↦
    summable_of_ne_finset_zero (s := {0, e, -e}) fun k hk ↦ by rw [hsupp hk, norm_zero, mul_zero]⟩
  · let S : Finset (Fin m → ℤ) := {0, e, -e}
    rw [isotropicEdgeBiasCoeff_def, tsum_eq_sum (s := S) fun k hk ↦ by
      rw [hsupp hk, mul_zero, zero_mul],
      Finset.sum_insert (by simp [he_ne.symm, (neg_ne_zero.mpr he_ne).symm]),
      Finset.sum_insert (by simp [hnp]), Finset.sum_singleton]
    have hsum_e : (∑ i : Fin m, (e i).natAbs) = 1 := by
      rw [Fintype.sum_eq_single 0 fun i hi ↦ by simp [e, Pi.single_eq_of_ne hi]]; simp [e]
    have hsum_ne : (∑ i : Fin m, ((-e) i).natAbs) = 1 := by
      simpa only [Pi.neg_apply, Int.natAbs_neg] using hsum_e
    have hmf (k : Fin m → ℤ) : mFourier k (0 : UnitAddTorus (Fin m)) = 1 := by simp [mFourier]
    simp only [Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero, Nat.cast_zero, zero_mul,
      zero_add, hsum_e, hsum_ne, Nat.cast_one, one_mul, hmf, mul_one]
    rw [show movingAvgCov e = 1 / 2 by simp [movingAvgCov_def, e, he_ne],
      show movingAvgCov (-e) = 1 / 2 by simp [movingAvgCov_def, e, neg_ne_zero.mpr he_ne]]; norm_num
  · let c : Fin 2 → ℂ := ![1, 2⁻¹]; let v (u : Fin m → ℤ) : Fin 2 → Fin m → ℤ := ![u, u - e]
    simp_rw [show ∀ ω : UnitAddTorus (Fin m), movingAvgField s ω * conj (movingAvgField t ω) =
        ∑ i : Fin 2, ∑ j : Fin 2, (c i * conj (c j)) *
          (mFourier (-(v s i)) ω * conj (mFourier (-(v t j)) ω)) from fun ω ↦ by
      simp only [Fin.sum_univ_two, c, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        movingAvgField_def, map_add, map_mul, map_one, map_inv₀, map_ofNat]; dsimp only [e]; ring]
    have hint_ij (i j : Fin 2) : Integrable (fun ω : UnitAddTorus (Fin m) ↦
        (c i * conj (c j)) * (mFourier (-(v s i)) ω * conj (mFourier (-(v t j)) ω))) :=
      (integrable_mFourier_neg_mul_conj (v s i) (v t j)).const_mul _
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      hint_ij i j]
    simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij _ j, integral_const_mul,
      integral_mFourier_neg_mul_conj]
    have h1 : (s = t - e) ↔ (s - t = -e) := by rw [sub_eq_iff_eq_add, neg_add_eq_sub]
    have h2 : (s - e = t) ↔ (s - t = e) := by rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_comm]
    simp only [Fin.sum_univ_two, c, v, Matrix.cons_val_zero, Matrix.cons_val_one, map_one,
      map_inv₀, map_ofNat, sub_left_inj, h1, h2, ← sub_eq_zero (a := s) (b := t), movingAvgCov_def]
    change (1 * 1) * (if s - t = 0 then (1 : ℂ) else 0) +
        (1 * 2⁻¹) * (if s - t = -e then 1 else 0) +
        ((2⁻¹ * 1) * (if s - t = e then 1 else 0) +
          (2⁻¹ * 2⁻¹) * (if s - t = 0 then 1 else 0)) =
      if s - t = 0 then 5 / 4 else if s - t = e ∨ s - t = -e then 1 / 2 else 0
    by_cases hz : s - t = 0
    · simp [hz, he_ne.symm, (neg_ne_zero.mpr he_ne).symm]; norm_num
    · by_cases hp : s - t = e
      · simp [hp, he_ne, hnp]
      · by_cases hn : s - t = -e <;> [simp [hn, he_ne, hnp.symm]; simp [hz, hp, hn]]

/-- **Two-dimensional separation witness (`d = Fin 2`)**: `movingAvgField` has root-sample-size
untapered periodogram bias converging at `0` to `-1 ≠ 0`, while `tentTaperProfile` bias vanishes. -/
theorem exists_movingAvg_edgeBias_dichotomy_fin_two :
    Nontrivial (UnitAddTorus (Fin 2)) ∧ isotropicEdgeBiasCoeff (movingAvgCov (m := 2)) 0 = -1 ∧
      Tendsto (fun n : ℕ ↦ (((n : ℝ) ^ ((Fintype.card (Fin 2) : ℝ) / 2) : ℝ) : ℂ) *
        ((∫ ω, (mPeriodogram (fun _ : Fin 2 ↦ n) (fun s ↦ movingAvgField s ω) 0 : ℂ)) -
          spectralDensitySeries (movingAvgCov (m := 2)) 0)) atTop (nhds (-1 : ℂ)) ∧
      TendstoUniformly (fun (n : ℕ) (x : UnitAddTorus (Fin 2)) ↦
        (((n : ℝ) ^ ((Fintype.card (Fin 2) : ℝ) / 2) : ℝ) : ℂ) *
          ((∫ ω, (spatialTaperedPeriodogram (spatialBox (fun _ ↦ n))
              (productProfileTaper tentTaperProfile (fun _ ↦ n))
              (fun s ↦ movingAvgField s ω) x : ℂ)) -
            spectralDensitySeries (movingAvgCov (m := 2)) x)) 0 atTop := by
  obtain ⟨hnt, hcoeff, hint, hcov, hsum⟩ := movingAvgField_properties (m := 2)
  refine ⟨hnt, hcoeff, ?_, tendstoUniformly_rpow_card_div_two_tentTaperProfile_bias_zero (by simp)
    volume (fun _ s _ t _ ↦ hint s t) (fun _ s _ t _ ↦ hcov s t)
    (by simpa only [one_mul] using hsum fun _ ↦ 1)
    fun i ↦ hsum fun k ↦ (k i : ℝ) ^ 2⟩
  have hunif := (tendstoUniformly_rpow_card_div_two_bartlett_sub_card_two
    (d := Fin 2) (by simp) (hsum _)).tendsto_at 0
  rw [hcoeff] at hunif; exact hunif.congr fun n ↦ by
    rw [integral_ofReal_mPeriodogram_eq_bartlettSpectralEstimator volume (fun _ ↦ n)
      (fun a b _ _ ↦ hint a b) (fun a b _ _ ↦ hcov a b) 0]

/-- **Three-dimensional separation witness (`d = Fin 3`)**: `movingAvgField` has root-sample-size
untapered periodogram bias norm diverging to `+∞` at `0`, while `tentTaperProfile` bias vanishes. -/
theorem exists_movingAvg_edgeBias_dichotomy_fin_three :
    Nontrivial (UnitAddTorus (Fin 3)) ∧ isotropicEdgeBiasCoeff (movingAvgCov (m := 3)) 0 = -1 ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((Fintype.card (Fin 3) : ℝ) / 2) *
        ‖(∫ ω, (mPeriodogram (fun _ : Fin 3 ↦ n) (fun s ↦ movingAvgField s ω) 0 : ℂ)) -
          spectralDensitySeries (movingAvgCov (m := 3)) 0‖) atTop atTop ∧
      TendstoUniformly (fun (n : ℕ) (x : UnitAddTorus (Fin 3)) ↦
        (((n : ℝ) ^ ((Fintype.card (Fin 3) : ℝ) / 2) : ℝ) : ℂ) *
          ((∫ ω, (spatialTaperedPeriodogram (spatialBox (fun _ ↦ n))
              (productProfileTaper tentTaperProfile (fun _ ↦ n))
              (fun s ↦ movingAvgField s ω) x : ℂ)) -
            spectralDensitySeries (movingAvgCov (m := 3)) x)) 0 atTop := by
  obtain ⟨hnt, hcoeff, hint, hcov, hsum⟩ := movingAvgField_properties (m := 3)
  refine ⟨hnt, hcoeff, ?_, tendstoUniformly_rpow_card_div_two_tentTaperProfile_bias_zero (by simp)
    volume (fun _ s _ t _ ↦ hint s t) (fun _ s _ t _ ↦ hcov s t)
    (by simpa only [one_mul] using hsum fun _ ↦ 1)
    fun i ↦ hsum fun k ↦ (k i : ℝ) ^ 2⟩
  exact (tendsto_rpow_card_div_two_norm_bartlett_sub_atTop (d := Fin 3) (by simp) (hsum _) (x := 0)
      (by rw [hcoeff]; norm_num)).congr fun n ↦ by
    rw [integral_ofReal_mPeriodogram_eq_bartlettSpectralEstimator volume (fun _ ↦ n)
      (fun a b _ _ ↦ hint a b) (fun a b _ _ ↦ hcov a b) 0]
end MovingAverageWitness
end UnitAddTorus
