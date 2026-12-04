module

public import PaperLib.Dynamics.NilfactorGowers.DiscreteFourier
public import PaperLib.Dynamics.NilfactorGowers.SmoothBump

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Discrete Shift-Difference and $\ell^p$ Multiplier Bounds for `smoothBump`

This module defines the discrete rescaled smooth bump kernel `smoothDiscKer d r` on
$\mathbb{Z}^d$ and establishes:
1. Scale-uniform $\ell^1(\mathbb{Z}^d)$ norm and shift-difference bounds
   (`exists_tsum_smoothDiscKer_le`, `exists_tsum_smoothDiscKer_shift_le`) for $0 < r \le 1/4$;
2. The discrete convolution representation `discMult_periodize_smoothBump_eq_conv` for the
   shifted $1$-periodized `smoothBump` multiplier;
3. Uniform $\ell^p(\mathbb{Z}^d)$ ($1 \le p < \infty$) multiplier bounds for weighted shift-average
   differences localized by a shifted $1$-periodized `smoothBump`
   (`exists_eLpNorm_discMult_weighted_smoothBump_sub_le`) and for the localized bump itself
   (`exists_eLpNorm_discMult_periodize_smoothBump_le`).
-/

open MeasureTheory Set Filter Real
open MeasureTheory.IonescuWainger
open scoped ENNReal NNReal BigOperators FourierTransform SchwartzMap Topology

namespace MeasureTheory.GaussSampling

@[expose] public section

/-- Discrete rescaled smooth bump kernel on $\mathbb{Z}^d$. -/
noncomputable def smoothDiscKer (d : ℕ) (r : ℝ) (m : Fin d → ℤ) : ℂ :=
  ∏ i : Fin d, ((4 * r : ℝ) : ℂ) * smoothKernel1D (4 * r * (m i : ℝ))

/-- Explicit product formula for `smoothDiscKer`. -/
theorem smoothDiscKer_def (d : ℕ) (r : ℝ) (m : Fin d → ℤ) :
    smoothDiscKer d r m =
      ∏ i : Fin d, ((4 * r : ℝ) : ℂ) * smoothKernel1D (4 * r * (m i : ℝ)) := rfl

@[simp]
theorem smoothDiscKer_zero (d : ℕ) (r : ℝ) :
    smoothDiscKer d r 0 = (((4 * r : ℝ) : ℂ) * smoothKernel1D 0) ^ d := by
  simp [smoothDiscKer]

end

/-! ### 1. Discrete $\ell^1(\mathbb{Z}^d)$ Bound and Reproducing Identity -/

private lemma summable_and_tsum_le_of_ennreal {α : Type*} {f : α → ℝ} {B : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hB : 0 ≤ B)
    (hle : ∑' x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal B) :
    Summable f ∧ ∑' x, f x ≤ B := by
  have hne : ∑' x, ENNReal.ofReal (f x) ≠ ⊤ :=
    (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hsumm : Summable f := by
    have hto := ENNReal.summable_toReal hne
    exact hto.congr fun x ↦ ENNReal.toReal_ofReal (hf x)
  refine ⟨hsumm, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB, ENNReal.ofReal_tsum_of_nonneg hf hsumm]
  exact hle

/-- Scale-uniform $\ell^1(\mathbb{Z}^d)$ bound for `smoothDiscKer d r` when $0 < r \le 1/4$. -/
public theorem exists_tsum_smoothDiscKer_le (d : ℕ) :
    ∃ C : ℝ≥0, ∀ {r : ℝ}, 0 < r → r ≤ 1 / 4 →
      Summable (fun m : Fin d → ℤ ↦ ‖smoothDiscKer d r m‖) ∧
      ∑' m : Fin d → ℤ, ‖smoothDiscKer d r m‖ ≤ C := by
  obtain ⟨C1, hC1_nn, hC1⟩ := exists_smoothKernel1D_riemann_bound
  let Cnn : ℝ≥0 := ⟨C1, hC1_nn⟩
  refine ⟨Cnn ^ d, fun {r} hr hr4 ↦ ?_⟩
  have hlam0 : 0 < 4 * r := by positivity
  have hlam1 : 4 * r ≤ 1 := by linarith
  refine summable_and_tsum_le_of_ennreal (fun _ ↦ norm_nonneg _) (by positivity) ?_
  have hprod : ∀ m : Fin d → ℤ,
      ENNReal.ofReal ‖smoothDiscKer d r m‖ =
        ∏ i : Fin d,
          ENNReal.ofReal ((4 * r) * ‖smoothKernel1D (4 * r * ((m i : ℝ) - 0))‖) :=
    fun m ↦ by
      rw [smoothDiscKer, norm_prod, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0.le, sub_zero]
  simp_rw [hprod]
  rw [tsum_prod_pi
    (fun _ n ↦ ENNReal.ofReal ((4 * r) * ‖smoothKernel1D (4 * r * ((n : ℝ) - 0))‖))]
  calc
    ∏ _i : Fin d,
        ∑' n : ℤ, ENNReal.ofReal ((4 * r) * ‖smoothKernel1D (4 * r * ((n : ℝ) - 0))‖)
      ≤ ∏ _i : Fin d, ENNReal.ofReal C1 := Finset.prod_le_prod fun _ _ ↦ hC1 hlam0 hlam1 0
    _ = ENNReal.ofReal ((Cnn ^ d : ℝ≥0) : ℝ) := by
        simp only [Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow hC1_nn,
          NNReal.coe_pow]
        rfl

private noncomputable def rawPhi0 : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def phi0Schwartz : 𝓢(ℝ, ℂ) :=
  (rawPhi0.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp rawPhi0.contDiff)

private noncomputable def psiSchwartz : 𝓢(ℝ, ℂ) :=
  𝓕⁻ phi0Schwartz

private lemma phi0Schwartz_eq_one {ξ : ℝ} (hξ : |ξ| ≤ 1 / 2) : phi0Schwartz ξ = 1 := by
  change ((rawPhi0 ξ : ℝ) : ℂ) = 1
  have hmem : ξ ∈ Metric.closedBall (0 : ℝ) rawPhi0.rIn := by
    simpa [Metric.mem_closedBall, Real.dist_eq, rawPhi0] using hξ
  rw [rawPhi0.one_of_mem_closedBall hmem, Complex.ofReal_one]

private lemma smoothBump1D_mul_phi0 (ξ : ℝ) :
    smoothBump1D ξ * phi0Schwartz ξ = smoothBump1D ξ := by
  by_cases h : |ξ| ≤ 1 / 2
  · rw [phi0Schwartz_eq_one h, mul_one]
  · rw [smoothBump1D_eq_zero (le_of_not_ge h), zero_mul]

private lemma continuous_smoothBump1D : Continuous smoothBump1D := by
  have heq : smoothBump1D = fun t : ℝ ↦ smoothBump 1 (1 / 4) (fun _ ↦ t) := by
    ext t
    rw [smoothBump_def, Fin.prod_univ_one]
    congr 1; ring
  rw [heq]
  exact (continuous_smoothBump 1 (1 / 4)).comp (continuous_pi fun _ ↦ continuous_id)

private lemma integrable_smoothBump1D : Integrable smoothBump1D volume := by
  have hcs : HasCompactSupport smoothBump1D := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)) fun t ht ↦ ?_
    rw [Set.mem_Icc]
    by_contra hnot
    have hge : 1 / 2 ≤ |t| := by
      rcases le_or_gt t 0 with hle | hgt
      · rw [abs_of_nonpos hle]; by_contra h; exact hnot ⟨by linarith, by linarith⟩
      · rw [abs_of_pos hgt]; by_contra h; exact hnot ⟨by linarith, by linarith⟩
    exact ht (smoothBump1D_eq_zero hge)
  exact continuous_smoothBump1D.integrable_of_hasCompactSupport hcs

private lemma fourier_smoothKernel1D_eq (ξ : ℝ) :
    𝓕 smoothKernel1D ξ = smoothBump1D ξ := by
  rw [Real.fourier_eq']
  have h1 := fourier_scaled_smoothKernel1D one_pos ξ
  simp only [Complex.ofReal_one, one_mul, div_one] at h1
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [mul_comm]; congr 2; push_cast; ring

private lemma smoothKernel1D_eq_fourierInv (x : ℝ) :
    smoothKernel1D x =
      ∫ ξ : ℝ, smoothBump1D ξ *
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
  have hF_eq : 𝓕 smoothKernel1D = smoothBump1D := funext fourier_smoothKernel1D_eq
  have hinv := congrArg (fun g : ℝ → ℂ ↦ g x)
    (continuous_smoothKernel1D.fourierInv_fourier_eq integrable_smoothKernel1D
      (hF_eq ▸ integrable_smoothBump1D))
  rw [hF_eq, Real.fourierInv_eq'] at hinv
  rw [← hinv]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [mul_comm]; congr 2; push_cast; ring

private lemma smoothKernel1D_reproduce (x : ℝ) :
    smoothKernel1D x = ∫ y : ℝ, smoothKernel1D y * psiSchwartz (x - y) := by
  have hpsi : ∀ u : ℝ, psiSchwartz u =
      ∫ ξ : ℝ, phi0Schwartz ξ *
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ)) :=
    fun u ↦ by
      have hcoe : psiSchwartz u = 𝓕⁻ (phi0Schwartz : ℝ → ℂ) u :=
        congrArg (fun g : ℝ → ℂ ↦ g u) (SchwartzMap.fourierInv_coe phi0Schwartz)
      rw [hcoe, Real.fourierInv_eq']
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
      rw [mul_comm]; congr 2; push_cast; ring
  have hprod_int : Integrable (Function.uncurry fun (y ξ : ℝ) ↦
      smoothKernel1D y * phi0Schwartz ξ *
        Complex.exp (2 * Real.pi * Complex.I * ((x - y : ℝ) : ℂ) * (ξ : ℂ)))
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun (y ξ : ℝ) ↦
        smoothKernel1D y * phi0Schwartz ξ *
          Complex.exp (2 * Real.pi * Complex.I * ((x - y : ℝ) : ℂ) * (ξ : ℂ)))
        (volume.prod volume) := by
      have h1 := continuous_smoothKernel1D
      have h2 := phi0Schwartz.continuous
      have hc : Continuous fun p : ℝ × ℝ ↦ smoothKernel1D p.1 * phi0Schwartz p.2 *
          Complex.exp (2 * Real.pi * Complex.I * ((x - p.1 : ℝ) : ℂ) * (p.2 : ℂ)) := by
        fun_prop
      exact hc.aestronglyMeasurable
    refine (integrable_smoothKernel1D.norm.mul_prod phi0Schwartz.integrable.norm).mono' hmeas
      (ae_of_all _ fun p ↦ ?_)
    rw [Function.uncurry_apply_pair, norm_mul, norm_mul,
      show 2 * Real.pi * Complex.I * ((x - p.1 : ℝ) : ℂ) * (p.2 : ℂ) =
        2 * Real.pi * Complex.I * (((x - p.1) * p.2 : ℝ) : ℂ) by push_cast; ring,
      norm_cexp_two_pi_I, mul_one]
  have hfub := MeasureTheory.integral_integral_swap hprod_int
  have hL : ∫ y : ℝ, smoothKernel1D y * psiSchwartz (x - y) =
      ∫ y : ℝ, ∫ ξ : ℝ, smoothKernel1D y * phi0Schwartz ξ *
        Complex.exp (2 * Real.pi * Complex.I * ((x - y : ℝ) : ℂ) * (ξ : ℂ)) := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [hpsi (x - y), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)
  have hR : ∫ ξ : ℝ, ∫ y : ℝ, smoothKernel1D y * phi0Schwartz ξ *
        Complex.exp (2 * Real.pi * Complex.I * ((x - y : ℝ) : ℂ) * (ξ : ℂ)) =
      smoothKernel1D x := by
    rw [smoothKernel1D_eq_fourierInv x]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    have hsplit : (fun y : ℝ ↦ smoothKernel1D y * phi0Schwartz ξ *
        Complex.exp (2 * Real.pi * Complex.I * ((x - y : ℝ) : ℂ) * (ξ : ℂ))) =
        fun y ↦ (smoothKernel1D y *
          Complex.exp (-2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ))) *
          (phi0Schwartz ξ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))) := by
      ext y
      have hexp : Complex.exp (-2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((x - y : ℝ) : ℂ) * (ξ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← hexp]; ring
    have hf1 := fourier_scaled_smoothKernel1D one_pos ξ
    simp only [Complex.ofReal_one, one_mul, div_one] at hf1
    rw [hsplit, integral_mul_const, hf1, ← mul_assoc, smoothBump1D_mul_phi0]
  rw [hL, hfub, hR]

/-! ### 2. 1D and $d$-Dimensional Shift-Difference Estimates -/

private lemma exists_deriv_psiSchwartz_decay :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ u : ℝ, (1 + u ^ 2) * ‖deriv (psiSchwartz : ℝ → ℂ) u‖ ≤ K := by
  let K : ℝ := SchwartzMap.seminorm ℝ 0 1 psiSchwartz + SchwartzMap.seminorm ℝ 2 1 psiSchwartz
  have hK0 : 0 ≤ K := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  refine ⟨K, hK0, fun u ↦ ?_⟩
  have h0 := SchwartzMap.le_seminorm ℝ 0 1 psiSchwartz u
  have h2 := SchwartzMap.le_seminorm ℝ 2 1 psiSchwartz u
  simp only [pow_zero, one_mul, Real.norm_eq_abs, sq_abs, norm_iteratedFDeriv_one,
    ← norm_deriv_eq_norm_fderiv] at h0 h2
  rw [add_mul, one_mul]
  exact add_le_add h0 h2

private lemma tsum_inv_one_add_sq_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (y : ℝ) :
    ∑' m : ℤ, ENNReal.ofReal (lam / (1 + (lam * ((m : ℝ) - y)) ^ 2)) ≤
      ENNReal.ofReal (3 * Real.pi) := by
  have hcell : ∀ m : ℤ, ENNReal.ofReal (lam / (1 + (lam * ((m : ℝ) - y)) ^ 2)) ≤
      3 * ∫⁻ u in Set.Ico (m : ℝ) ((m : ℝ) + 1),
        ENNReal.ofReal (lam / (1 + (lam * (u - y)) ^ 2)) := fun m ↦ by
    have hpt : ∀ u ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1),
        ENNReal.ofReal (lam / (1 + (lam * ((m : ℝ) - y)) ^ 2)) ≤
          3 * ENNReal.ofReal (lam / (1 + (lam * (u - y)) ^ 2)) := fun u hu ↦ by
      rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      set a : ℝ := lam * (u - y)
      set b : ℝ := lam * ((m : ℝ) - y)
      have hab : |a - b| ≤ 1 := by
        rw [show a - b = lam * (u - (m : ℝ)) by dsimp only [a, b]; ring,
          abs_mul, abs_of_pos h0, abs_of_nonneg (by linarith [hu.1])]
        nlinarith [hu.2]
      have hsq : 1 + a ^ 2 ≤ 3 * (1 + b ^ 2) := by
        have hdiff_sq : (a - b) ^ 2 ≤ 1 := by
          nlinarith [sq_abs (a - b), abs_nonneg (a - b)]
        nlinarith [sq_nonneg ((a - b) - b)]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hvol : volume (Set.Ico (m : ℝ) ((m : ℝ) + 1)) = 1 := by rw [Real.volume_Ico]; norm_num
    calc
      ENNReal.ofReal (lam / (1 + (lam * ((m : ℝ) - y)) ^ 2))
        = ∫⁻ _u in Set.Ico (m : ℝ) ((m : ℝ) + 1),
            ENNReal.ofReal (lam / (1 + (lam * ((m : ℝ) - y)) ^ 2)) := by
          rw [setLIntegral_const, hvol, mul_one]
      _ ≤ ∫⁻ u in Set.Ico (m : ℝ) ((m : ℝ) + 1),
            3 * ENNReal.ofReal (lam / (1 + (lam * (u - y)) ^ 2)) := setLIntegral_mono_ae
          (Measurable.const_mul (ENNReal.measurable_ofReal.comp (by fun_prop)) 3).aemeasurable
          (ae_of_all _ hpt)
      _ = 3 * ∫⁻ u in Set.Ico (m : ℝ) ((m : ℝ) + 1),
            ENNReal.ofReal (lam / (1 + (lam * (u - y)) ^ 2)) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (by fun_prop))
  have hdisj : Pairwise fun m₁ m₂ : ℤ ↦
      Disjoint (Set.Ico (m₁ : ℝ) ((m₁ : ℝ) + 1))
        (Set.Ico (m₂ : ℝ) ((m₂ : ℝ) + 1)) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    have h1 : m₁ ≤ ⌊x⌋ := Int.le_floor.mpr hx₁.1
    have h2 : ⌊x⌋ < m₁ + 1 := Int.floor_lt.mpr (by exact_mod_cast hx₁.2)
    have h3 : m₂ ≤ ⌊x⌋ := Int.le_floor.mpr hx₂.1
    have h4 : ⌊x⌋ < m₂ + 1 := Int.floor_lt.mpr (by exact_mod_cast hx₂.2)
    omega
  have hunion : (⋃ m : ℤ, Set.Ico (m : ℝ) ((m : ℝ) + 1)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
    exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
  have hchg : ∫⁻ u : ℝ, ENNReal.ofReal (lam / (1 + (lam * (u - y)) ^ 2)) =
      ENNReal.ofReal Real.pi := by
    rw [lintegral_sub_right_eq_self (fun u ↦ ENNReal.ofReal (lam / (1 + (lam * u) ^ 2))) y]
    have hint : Integrable (fun u : ℝ ↦ lam * (1 + (lam * u) ^ 2)⁻¹) volume :=
      (integrable_inv_one_add_mul_sq h0.ne').const_mul lam
    simp_rw [div_eq_mul_inv]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
      integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos h0]
    congr 1; field_simp [h0.ne']
  calc
    ∑' m : ℤ, ENNReal.ofReal (lam / (1 + (lam * ((m : ℝ) - y)) ^ 2))
      ≤ 3 * ∑' m : ℤ, ∫⁻ u in Set.Ico (m : ℝ) ((m : ℝ) + 1),
          ENNReal.ofReal (lam / (1 + (lam * (u - y)) ^ 2)) :=
        (tsum_le_tsum hcell).trans_eq ENNReal.tsum_mul_left
    _ = 3 * ∫⁻ u : ℝ, ENNReal.ofReal (lam / (1 + (lam * (u - y)) ^ 2)) := by
        rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj, hunion, Measure.restrict_univ]
    _ = ENNReal.ofReal (3 * Real.pi) := by
        rw [hchg, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]

private lemma exists_tsum_smoothKernel1D_shift_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {lam : ℝ}, 0 < lam → lam ≤ 1 → ∀ w : ℤ,
      ∑' m : ℤ, ‖(lam : ℂ) * smoothKernel1D (lam * ((m + w : ℤ) : ℝ)) -
          (lam : ℂ) * smoothKernel1D (lam * (m : ℝ))‖ₑ ≤
        ENNReal.ofReal (C * lam * |(w : ℝ)|) := by
  obtain ⟨K, hK0, hK⟩ := exists_deriv_psiSchwartz_decay
  let L0 : ℝ := ∫ y : ℝ, ‖smoothKernel1D y‖
  have hL0 : 0 ≤ L0 := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨3 * Real.pi * K * L0, by positivity, fun {lam} h0 h1 w ↦ ?_⟩
  have hpsi_diff : Differentiable ℝ (psiSchwartz : ℝ → ℂ) :=
    (psiSchwartz.smooth 1).differentiable one_ne_zero
  have hpsi_deriv_cont : Continuous (deriv (psiSchwartz : ℝ → ℂ)) :=
    (psiSchwartz.smooth 1).continuous_deriv le_rfl
  have hpsi_shift : ∀ y : ℝ,
      ∑' m : ℤ, ENNReal.ofReal lam *
          ‖psiSchwartz (lam * ((m + w : ℤ) : ℝ) - y) -
            psiSchwartz (lam * (m : ℝ) - y)‖ₑ ≤
        ENNReal.ofReal (3 * Real.pi * K * lam * |(w : ℝ)|) := fun y ↦ by
    have hpt : ∀ m : ℤ, ENNReal.ofReal lam *
        ‖psiSchwartz (lam * ((m + w : ℤ) : ℝ) - y) -
          psiSchwartz (lam * (m : ℝ) - y)‖ₑ ≤
        ENNReal.ofReal (K * lam * |(w : ℝ)|) * ∫⁻ τ in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (lam / (1 + (lam * ((m : ℝ) - (y / lam - τ * (w : ℝ)))) ^ 2)) :=
      fun m ↦ by
        have hdτ : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun t : ℝ ↦ psiSchwartz (lam * (m : ℝ) + t * (lam * (w : ℝ)) - y))
              ((lam * (w : ℝ)) • deriv (psiSchwartz : ℝ → ℂ)
                (lam * (m : ℝ) + τ * (lam * (w : ℝ)) - y)) τ :=
          fun τ _ ↦ by
            have hlin : HasDerivAt (fun t : ℝ ↦ lam * (m : ℝ) + t * (lam * (w : ℝ)) - y)
                (lam * (w : ℝ)) τ := by
              have h1' :=
                ((hasDerivAt_id τ).mul_const (lam * (w : ℝ))).const_add (lam * (m : ℝ))
              simpa using h1'.sub_const y
            exact (hpsi_diff _).hasDerivAt.scomp τ hlin
        have hcont : Continuous fun τ : ℝ ↦ (lam * (w : ℝ)) •
            deriv (psiSchwartz : ℝ → ℂ) (lam * (m : ℝ) + τ * (lam * (w : ℝ)) - y) := by
          have hlin_c : Continuous fun τ : ℝ ↦
              lam * (m : ℝ) + τ * (lam * (w : ℝ)) - y := by fun_prop
          exact (hpsi_deriv_cont.comp hlin_c).const_smul (lam * (w : ℝ))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdτ
          (hcont.intervalIntegrable 0 1)
        have h1_arg : lam * (m : ℝ) + 1 * (lam * (w : ℝ)) - y =
            lam * ((m + w : ℤ) : ℝ) - y := by push_cast; ring
        have h0_arg : lam * (m : ℝ) + 0 * (lam * (w : ℝ)) - y = lam * (m : ℝ) - y := by ring
        rw [h1_arg, h0_arg] at hftc
        rw [← hftc, intervalIntegral.integral_of_le zero_le_one]
        have hstep : ENNReal.ofReal lam *
            ‖∫ τ in Set.Ioc (0 : ℝ) 1, (lam * (w : ℝ)) •
              deriv (psiSchwartz : ℝ → ℂ)
                (lam * (m : ℝ) + τ * (lam * (w : ℝ)) - y)‖ₑ ≤
            ENNReal.ofReal lam * ∫⁻ τ in Set.Ioc (0 : ℝ) 1,
              ‖(lam * (w : ℝ)) • deriv (psiSchwartz : ℝ → ℂ)
                (lam * (m : ℝ) + τ * (lam * (w : ℝ)) - y)‖ₑ := by
          gcongr; exact eNorm_integral_le_lintegral_eNorm _
        refine hstep.trans ?_
        have hm : Measurable fun τ : ℝ ↦
            ENNReal.ofReal (lam / (1 + (lam * ((m : ℝ) - (y / lam - τ * (w : ℝ)))) ^ 2)) :=
          ENNReal.measurable_ofReal.comp (by fun_prop)
        rw [← lintegral_const_mul _ (hcont.measurable.eNorm), ← lintegral_const_mul _ hm]
        refine setLIntegral_mono_ae (hm.const_mul _).aemeasurable (ae_of_all _ fun τ _ ↦ ?_)
        rw [← ofReal_norm, ← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        set u : ℝ := lam * (m : ℝ) + τ * (lam * (w : ℝ)) - y
        have hu_eq : lam * ((m : ℝ) - (y / lam - τ * (w : ℝ))) = u := by
          dsimp only [u]; field_simp [h0.ne']; ring
        rw [hu_eq, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos h0]
        have hbd := mul_le_mul_of_nonneg_left (hK u)
          (by positivity : 0 ≤ lam * lam * |(w : ℝ)|)
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        linarith
    calc
      _ ≤ ENNReal.ofReal (K * lam * |(w : ℝ)|) * ∫⁻ τ in Set.Ioc (0 : ℝ) 1,
            ∑' m : ℤ, ENNReal.ofReal
              (lam / (1 + (lam * ((m : ℝ) - (y / lam - τ * (w : ℝ)))) ^ 2)) := by
          refine (tsum_le_tsum hpt).trans_eq ?_
          rw [ENNReal.tsum_mul_left]; congr 1
          exact (lintegral_tsum fun m ↦
            (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable).symm
      _ ≤ ENNReal.ofReal (K * lam * |(w : ℝ)|) *
            ∫⁻ _τ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (3 * Real.pi) := by
          gcongr with τ
          exact tsum_inv_one_add_sq_le h0 h1 (y / lam - τ * (w : ℝ))
      _ = ENNReal.ofReal (3 * Real.pi * K * lam * |(w : ℝ)|) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hpsi_bd : ∀ u : ℝ,
      ‖psiSchwartz u‖ ≤ SchwartzMap.seminorm ℝ 0 0 psiSchwartz := fun u ↦ by
    simpa using SchwartzMap.le_seminorm ℝ 0 0 psiSchwartz u
  have hint_prod : ∀ x : ℝ,
      Integrable (fun y : ℝ ↦ smoothKernel1D y * psiSchwartz (x - y)) volume :=
    fun x ↦ (integrable_smoothKernel1D.norm.mul_const
        (SchwartzMap.seminorm ℝ 0 0 psiSchwartz)).mono'
      (continuous_smoothKernel1D.mul (psiSchwartz.continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hpsi_bd _) (norm_nonneg _))
  have hpt_m : ∀ m : ℤ,
      ‖(lam : ℂ) * smoothKernel1D (lam * ((m + w : ℤ) : ℝ)) -
          (lam : ℂ) * smoothKernel1D (lam * (m : ℝ))‖ₑ ≤
        ∫⁻ y : ℝ, ‖smoothKernel1D y‖ₑ * (ENNReal.ofReal lam *
          ‖psiSchwartz (lam * ((m + w : ℤ) : ℝ) - y) -
            psiSchwartz (lam * (m : ℝ) - y)‖ₑ) :=
    fun m ↦ by
      have hsub : (lam : ℂ) * smoothKernel1D (lam * ((m + w : ℤ) : ℝ)) -
          (lam : ℂ) * smoothKernel1D (lam * (m : ℝ)) =
          ∫ y : ℝ, smoothKernel1D y * ((lam : ℂ) *
            (psiSchwartz (lam * ((m + w : ℤ) : ℝ) - y) -
              psiSchwartz (lam * (m : ℝ) - y))) := by
        rw [smoothKernel1D_reproduce, smoothKernel1D_reproduce,
          ← integral_const_mul, ← integral_const_mul,
          ← integral_sub ((hint_prod _).const_mul _) ((hint_prod _).const_mul _)]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      rw [hsub]
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y ↦ ?_)
      rw [eNorm_mul, eNorm_mul, ← ofReal_norm (lam : ℂ), Complex.norm_real,
        Real.norm_of_nonneg h0.le]
  calc
    ∑' m : ℤ, ‖(lam : ℂ) * smoothKernel1D (lam * ((m + w : ℤ) : ℝ)) -
        (lam : ℂ) * smoothKernel1D (lam * (m : ℝ))‖ₑ
      ≤ ∫⁻ y : ℝ, ‖smoothKernel1D y‖ₑ * ∑' m : ℤ, ENNReal.ofReal lam *
          ‖psiSchwartz (lam * ((m + w : ℤ) : ℝ) - y) -
            psiSchwartz (lam * (m : ℝ) - y)‖ₑ := by
        refine (tsum_le_tsum hpt_m).trans_eq ?_
        have hmeas_m : ∀ m : ℤ, Measurable fun y : ℝ ↦
            ‖smoothKernel1D y‖ₑ * (ENNReal.ofReal lam *
              ‖psiSchwartz (lam * ((m + w : ℤ) : ℝ) - y) -
                psiSchwartz (lam * (m : ℝ) - y)‖ₑ) :=
          fun m ↦ continuous_smoothKernel1D.measurable.eNorm.mul
            (measurable_const.mul ((psiSchwartz.continuous.comp
              (continuous_const.sub continuous_id)).sub (psiSchwartz.continuous.comp
              (continuous_const.sub continuous_id))).measurable.eNorm)
        rw [← lintegral_tsum fun m ↦ (hmeas_m m).aemeasurable]
        exact lintegral_congr fun y ↦ ENNReal.tsum_mul_left
    _ ≤ ∫⁻ y : ℝ, ‖smoothKernel1D y‖ₑ *
          ENNReal.ofReal (3 * Real.pi * K * lam * |(w : ℝ)|) :=
        lintegral_mono fun y ↦ by gcongr; exact hpsi_shift y
    _ = ENNReal.ofReal (3 * Real.pi * K * L0 * lam * |(w : ℝ)|) := by
        rw [lintegral_mul_const _ continuous_smoothKernel1D.measurable.eNorm,
          ← ofReal_integral_norm_eq_lintegral_eNorm integrable_smoothKernel1D,
          ← ENNReal.ofReal_mul hL0]
        congr 1; dsimp only [L0]; ring

private lemma tsum_prod_sub_enorm_le {d : ℕ} (A B : Fin d → ℤ → ℂ) (M : ℝ≥0∞)
    (δ : Fin d → ℝ≥0∞) (hM1 : 1 ≤ M) (hA : ∀ j, ∑' n : ℤ, ‖A j n‖ₑ ≤ M)
    (hB : ∀ j, ∑' n : ℤ, ‖B j n‖ₑ ≤ M)
    (hAB : ∀ j, ∑' n : ℤ, ‖A j n - B j n‖ₑ ≤ δ j) :
    ∑' m : Fin d → ℤ, ‖(∏ j : Fin d, A j (m j)) - ∏ j : Fin d, B j (m j)‖ₑ ≤
      M ^ d * ∑ j : Fin d, δ j := by
  induction d with
  | zero => simp
  | succ d ih =>
    let e : (Fin (d + 1) → ℤ) ≃ ℤ × (Fin d → ℤ) :=
      { toFun := fun v ↦ (v 0, fun j ↦ v j.succ)
        invFun := fun p ↦ Fin.cons (α := fun _ ↦ ℤ) p.1 p.2
        left_inv := fun v ↦ by ext i; cases i using Fin.cases <;> simp
        right_inv := fun ⟨a, u⟩ ↦ by ext <;> simp }
    rw [← e.symm.tsum_eq, tsum_prod']
    have hsplit : ∀ (n : ℤ) (u : Fin d → ℤ),
        ‖(∏ j : Fin (d + 1), A j (e.symm (n, u) j)) -
            ∏ j : Fin (d + 1), B j (e.symm (n, u) j)‖ₑ ≤
          ‖A 0 n - B 0 n‖ₑ * (∏ j : Fin d, ‖A j.succ (u j)‖ₑ) +
          ‖B 0 n‖ₑ *
            ‖(∏ j : Fin d, A j.succ (u j)) - ∏ j : Fin d, B j.succ (u j)‖ₑ :=
      fun n u ↦ by
        simp only [e, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [show A 0 n * (∏ j, A j.succ (u j)) - B 0 n * (∏ j, B j.succ (u j)) =
            (A 0 n - B 0 n) * (∏ j, A j.succ (u j)) +
            B 0 n * ((∏ j, A j.succ (u j)) - ∏ j, B j.succ (u j)) by ring]
        refine (eNorm_add_le _ _).trans_eq ?_
        rw [eNorm_mul, eNorm_mul, ← ofReal_norm (∏ j, A j.succ (u j)), norm_prod,
          ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
        simp_rw [ofReal_norm]
    have hih := ih (fun j ↦ A j.succ) (fun j ↦ B j.succ) (fun j ↦ δ j.succ)
      (fun j ↦ hA j.succ) (fun j ↦ hB j.succ) (fun j ↦ hAB j.succ)
    have hA_prod : ∑' u : Fin d → ℤ, ∏ j : Fin d, ‖A j.succ (u j)‖ₑ ≤ M ^ d := by
      rw [tsum_prod_pi (fun j n ↦ ‖A j.succ n‖ₑ)]
      exact (Finset.prod_le_prod fun j _ ↦ hA j.succ).trans_eq (by simp)
    calc
      _ ≤ ∑' n : ℤ, ∑' u : Fin d → ℤ,
            (‖A 0 n - B 0 n‖ₑ * (∏ j : Fin d, ‖A j.succ (u j)‖ₑ) +
             ‖B 0 n‖ₑ *
               ‖(∏ j : Fin d, A j.succ (u j)) - ∏ j : Fin d, B j.succ (u j)‖ₑ) :=
          tsum_le_tsum fun n ↦ tsum_le_tsum fun u ↦ hsplit n u
      _ = (∑' n : ℤ, ‖A 0 n - B 0 n‖ₑ) *
            (∑' u : Fin d → ℤ, ∏ j : Fin d, ‖A j.succ (u j)‖ₑ) +
          (∑' n : ℤ, ‖B 0 n‖ₑ) * (∑' u : Fin d → ℤ,
            ‖(∏ j : Fin d, A j.succ (u j)) - ∏ j : Fin d, B j.succ (u j)‖ₑ) := by
          simp_rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      _ ≤ δ 0 * M ^ d + M * (M ^ d * ∑ j : Fin d, δ j.succ) := by gcongr; exacts [hAB 0, hB 0]
      _ ≤ M ^ (d + 1) * δ 0 + M ^ (d + 1) * ∑ j : Fin d, δ j.succ := by
          refine add_le_add ?_ (by rw [← mul_assoc, ← pow_succ'])
          rw [mul_comm (δ 0)]; gcongr; exact Nat.le_succ d
      _ = M ^ (d + 1) * ∑ j : Fin (d + 1), δ j := by rw [Fin.sum_univ_succ, mul_add]

/-- Scale-uniform $\ell^1(\mathbb{Z}^d)$ shift-difference bound for `smoothDiscKer d r`
when $0 < r \le 1/4$. -/
public theorem exists_tsum_smoothDiscKer_shift_le (d : ℕ) :
    ∃ C : ℝ≥0, ∀ {r : ℝ}, 0 < r → r ≤ 1 / 4 → ∀ v : Fin d → ℤ,
      Summable (fun m : Fin d → ℤ ↦ ‖smoothDiscKer d r (m + v) - smoothDiscKer d r m‖) ∧
      ∑' m : Fin d → ℤ, ‖smoothDiscKer d r (m + v) - smoothDiscKer d r m‖ ≤
        (C : ℝ) * r * ∑ i : Fin d, |(v i : ℝ)| := by
  obtain ⟨C1, hC1_nn, hC1⟩ := exists_smoothKernel1D_riemann_bound
  obtain ⟨Cs, hCs_nn, hCs⟩ := exists_tsum_smoothKernel1D_shift_le
  let M1 : ℝ := max C1 1
  have hM1_ge1 : (1 : ℝ) ≤ M1 := le_max_right _ _
  have hM1_nn : 0 ≤ M1 := zero_le_one.trans hM1_ge1
  let Cval : ℝ := M1 ^ d * (4 * Cs)
  have hCval : 0 ≤ Cval := by positivity
  let Cnn : ℝ≥0 := ⟨Cval, hCval⟩
  have hCnn : (Cnn : ℝ) = Cval := rfl
  refine ⟨Cnn, fun {r} hr hr4 v ↦ ?_⟩
  have hlam0 : 0 < 4 * r := by positivity
  have hlam1 : 4 * r ≤ 1 := by linarith
  refine summable_and_tsum_le_of_ennreal (fun _ ↦ norm_nonneg _)
    (mul_nonneg (mul_nonneg hCval hr.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) ?_
  let A : Fin d → ℤ → ℂ := fun i n ↦
    ((4 * r : ℝ) : ℂ) * smoothKernel1D (4 * r * ((n + v i : ℤ) : ℝ))
  let B : Fin d → ℤ → ℂ := fun i n ↦
    ((4 * r : ℝ) : ℂ) * smoothKernel1D (4 * r * (n : ℝ))
  have hB : ∀ i : Fin d, ∑' n : ℤ, ‖B i n‖ₑ ≤ ENNReal.ofReal M1 := fun i ↦ by
    have hrew : ∀ n : ℤ, ‖B i n‖ₑ =
        ENNReal.ofReal ((4 * r) * ‖smoothKernel1D (4 * r * ((n : ℝ) - 0))‖) := fun n ↦ by
      dsimp only [B]
      rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0.le, sub_zero]
    simp_rw [hrew]
    exact (hC1 hlam0 hlam1 0).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hA : ∀ i : Fin d, ∑' n : ℤ, ‖A i n‖ₑ ≤ ENNReal.ofReal M1 := fun i ↦ by
    have hshift : ∑' n : ℤ, ‖A i n‖ₑ = ∑' n : ℤ, ‖B i n‖ₑ :=
      (Equiv.addRight (v i)).tsum_eq (fun n ↦ ‖B i n‖ₑ)
    rw [hshift]; exact hB i
  have hAB : ∀ i : Fin d, ∑' n : ℤ, ‖A i n - B i n‖ₑ ≤
      ENNReal.ofReal (4 * Cs * r * |(v i : ℝ)|) := fun i ↦ by
    simpa only [A, B, show Cs * (4 * r) * |(v i : ℝ)| = 4 * Cs * r * |(v i : ℝ)| by ring] using
      hCs hlam0 hlam1 (v i)
  have hM1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hM1_ge1
  have hmain := tsum_prod_sub_enorm_le A B (ENNReal.ofReal M1)
    (fun i ↦ ENNReal.ofReal (4 * Cs * r * |(v i : ℝ)|)) hM1_enn hA hB hAB
  have hEq : (fun m : Fin d → ℤ ↦
        ENNReal.ofReal ‖smoothDiscKer d r (m + v) - smoothDiscKer d r m‖) =
      fun m ↦ ‖(∏ i : Fin d, A i (m i)) - ∏ i : Fin d, B i (m i)‖ₑ := by
    ext m; rw [ofReal_norm]; rfl
  rw [hEq]
  refine hmain.trans_eq ?_
  rw [← ENNReal.ofReal_pow hM1_nn, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hCnn]; dsimp only [Cval]; ring

/-! ### 3. Discrete Convolution Formula and $\ell^p$ Multiplier Bounds -/

private lemma setIntegral_periodic_shift {d : ℕ} {g : (Fin d → ℝ) → ℂ}
    (hper : ∀ (ξ : Fin d → ℝ) (k : Fin d → ℤ), g (fun i ↦ ξ i + (k i : ℝ)) = g ξ)
    (a : Fin d → ℝ) :
    ∫ ξ in unitCube d, g ξ =
      ∫ ξ in Set.pi Set.univ (fun i : Fin d ↦ Set.Ico (a i) (a i + 1)), g ξ := by
  let S₀ : Set (Fin d → ℝ) :=
    {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin d → ℝ) i) ((0 : Fin d → ℝ) i + 1)}
  let Sa : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (a i) (a i + 1)}
  let G : UnitAddTorus (Fin d) → ℂ := fun z ↦ g (fun i ↦ Quotient.out (z i))
  have hG_coe : ∀ x : Fin d → ℝ, G (fun i ↦ (x i : UnitAddCircle)) = g x := fun x ↦ by
    have hcoord : ∀ i : Fin d,
        ∃ ki : ℤ, Quotient.out (x i : UnitAddCircle) = x i + (ki : ℝ) :=
      fun i ↦ by
        have hi : ((Quotient.out (x i : UnitAddCircle) : ℝ) : UnitAddCircle) =
            (x i : UnitAddCircle) := Quotient.out_eq (x i : UnitAddCircle)
        rw [QuotientAddGroup.eq_iff_sub_mem] at hi
        obtain ⟨ki, hki⟩ := AddSubgroup.mem_zmultiples_iff.mp hi
        exact ⟨ki, by simp only [zsmul_eq_mul, mul_one] at hki; linarith⟩
    choose k hk using hcoord
    change g (fun i ↦ Quotient.out (x i : UnitAddCircle)) = g x
    rw [show (fun i ↦ Quotient.out (x i : UnitAddCircle)) = fun i ↦ x i + (k i : ℝ) from
      funext hk, hper x k]
  have h0 := UnitAddTorus.integral_preimage G (0 : Fin d → ℝ)
  have ha := UnitAddTorus.integral_preimage G a
  simp only [hG_coe] at h0 ha
  have hae0 : (unitCube d : Set (Fin d → ℝ)) =ᵐ[volume] S₀ := by
    have h1 : (unitCube d : Set (Fin d → ℝ)) =ᵐ[volume]
        Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 1) := by
      change (Set.pi Set.univ fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) =ᵐ[volume]
        Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 1)
      rw [volume_pi]; exact Measure.univ_pi_Ico_ae_eq_Icc
    have hS0 : S₀ = Set.pi Set.univ fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1 := by
      ext x; simp [S₀, Set.mem_pi]
    have h2 : S₀ =ᵐ[volume] Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 1) := by
      rw [hS0, volume_pi]; exact Measure.univ_pi_Ioc_ae_eq_Icc
    exact h1.trans h2.symm
  have haea : (Set.pi Set.univ fun i : Fin d ↦ Set.Ico (a i) (a i + 1)) =ᵐ[volume] Sa := by
    have h1 : (Set.pi Set.univ fun i : Fin d ↦ Set.Ico (a i) (a i + 1)) =ᵐ[volume]
        Set.Icc a (fun i ↦ a i + 1) := by
      rw [volume_pi]; exact Measure.univ_pi_Ico_ae_eq_Icc
    have hSa : Sa = Set.pi Set.univ fun i : Fin d ↦ Set.Ioc (a i) (a i + 1) := by
      ext x; simp [Sa, Set.mem_pi]
    have h2 : Sa =ᵐ[volume] Set.Icc a (fun i ↦ a i + 1) := by
      rw [hSa, volume_pi]; exact Measure.univ_pi_Ioc_ae_eq_Icc
    exact h1.trans h2.symm
  rw [Measure.restrict_congr_set hae0, Measure.restrict_congr_set haea]
  exact h0.symm.trans ha

private lemma integral_smoothBump1D_scaled_exp {r : ℝ} (hr : 0 < r) (m : ℤ) :
    ∫ t : ℝ, smoothBump1D (t / (4 * r)) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) =
      ((4 * r : ℝ) : ℂ) * smoothKernel1D (4 * r * (m : ℝ)) := by
  have hlam : 0 < 4 * r := by positivity
  have hsub := Measure.integral_comp_div (fun u : ℝ ↦ smoothBump1D u *
    Complex.exp (2 * Real.pi * Complex.I * ((4 * r * (m : ℝ) : ℝ) : ℂ) * (u : ℂ))) (4 * r)
  rw [abs_of_pos hlam, ← smoothKernel1D_eq_fourierInv (4 * r * (m : ℝ)),
    Complex.real_smul] at hsub
  rw [← hsub]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only; congr 2; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr.ne']

/-- Explicit discrete convolution representation of the shifted $1$-periodized `smoothBump`
multiplier on finitely supported functions. -/
public theorem discMult_periodize_smoothBump_eq_conv {d : ℕ} {r : ℝ} (hr : 0 < r)
    (hr4 : r ≤ 1 / 4) (θ : Fin d → ℝ) {f : (Fin d → ℤ) → ℂ} (hf : f.support.Finite)
    (n : Fin d → ℤ) :
    discMult (fun ξ ↦ periodize 1 (smoothBump d r) (fun i ↦ ξ i - θ i)) f n =
      ∑' m : Fin d → ℤ,
        (Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (m i : ℂ) * (θ i : ℂ)) *
          smoothDiscKer d r m) * f (n - m) := by
  let Ψ : (Fin d → ℝ) → ℂ :=
    fun ξ ↦ periodize 1 (smoothBump d r) (fun i ↦ ξ i - θ i)
  have hΨ_per : ∀ (ξ : Fin d → ℝ) (k : Fin d → ℤ),
      Ψ (fun i ↦ ξ i + (k i : ℝ)) = Ψ ξ :=
    fun ξ k ↦ by
      change (∑' ℓ : Fin d → ℤ, smoothBump d r
          (fun i ↦ (ξ i + (k i : ℝ)) - θ i - (ℓ i : ℝ) / ((1 : ℕ) : ℝ))) =
        ∑' ℓ : Fin d → ℤ,
          smoothBump d r (fun i ↦ ξ i - θ i - (ℓ i : ℝ) / ((1 : ℕ) : ℝ))
      rw [← (Equiv.addRight k).tsum_eq]
      refine tsum_congr fun ℓ ↦ congrArg (smoothBump d r) (funext fun i ↦ ?_)
      change ξ i + (k i : ℝ) - θ i - ((ℓ i + k i : ℤ) : ℝ) / ((1 : ℕ) : ℝ) =
        ξ i - θ i - (ℓ i : ℝ) / ((1 : ℕ) : ℝ)
      push_cast; ring
  have hper : ∀ (ξ : Fin d → ℝ) (k : Fin d → ℤ),
      Ψ (fun i ↦ ξ i + (k i : ℝ)) * discFourier f (fun i ↦ ξ i + (k i : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (n i : ℂ) * ((ξ i + (k i : ℝ) : ℝ) : ℂ)) =
      Ψ ξ * discFourier f ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) :=
    fun ξ k ↦ by
      rw [hΨ_per ξ k, discFourier_periodic f ξ k]
      congr 1
      have harg : 2 * Real.pi * Complex.I *
          ∑ i : Fin d, (n i : ℂ) * ((ξ i + (k i : ℝ) : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ) +
          ((∑ i : Fin d, n i * k i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; simp only [mul_add, Finset.sum_add_distrib]
        congr 1; simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let C0 : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)
  have hC0_meas : MeasurableSet C0 := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hshift : discMult Ψ f n =
      ∫ η in C0, Ψ (θ + η) * discFourier f (θ + η) *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (n i : ℂ) * ((θ + η) i : ℂ)) := by
    have hs := setIntegral_periodic_shift
      (g := fun ξ ↦ Ψ ξ * discFourier f ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)))
      hper (fun i ↦ θ i - 1 / 2)
    have hdom : (Set.pi Set.univ fun i : Fin d ↦ Set.Ico (θ i - 1 / 2) (θ i - 1 / 2 + 1)) =
        (fun η : Fin d → ℝ ↦ θ + η) '' C0 := by
      ext ξ
      simp only [C0, Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
      constructor
      · intro hξ; refine ⟨fun i ↦ ξ i - θ i, fun i ↦ ?_, by ext i; simp⟩
        constructor <;> linarith [(hξ i).1, (hξ i).2]
      · rintro ⟨η, hη, rfl⟩ i; simp only [Pi.add_apply]
        constructor <;> linarith [(hη i).1, (hη i).2]
    change ∫ ξ in unitCube d, _ = _
    rw [hs, hdom, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hC0_meas
      (f := fun η : Fin d → ℝ ↦ θ + η)
      (f' := fun _ ↦ ContinuousLinearMap.id ℝ (Fin d → ℝ))
      (fun x _ ↦ ((hasFDerivAt_id x).const_add θ).hasFDerivWithinAt)
      (add_right_injective θ).injOn]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id, abs_one,
      one_smul]
  have hΨ_on : ∀ η ∈ C0, Ψ (θ + η) = smoothBump d r η := fun η hη ↦ by
    change (∑' ℓ : Fin d → ℤ, smoothBump d r
        (fun i ↦ (θ i + η i) - θ i - (ℓ i : ℝ) / ((1 : ℕ) : ℝ))) = smoothBump d r η
    rw [tsum_eq_single (0 : Fin d → ℤ)]
    · congr 1; ext i; simp
    · intro ℓ hℓ
      apply smoothBump_eq_zero hr
      have hex : ∃ i : Fin d, ℓ i ≠ 0 := by
        by_contra hall; push Not at hall; exact hℓ (funext hall)
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, ?_⟩
      have hηi := hη i (Set.mem_univ i)
      simp only [Set.mem_Ico] at hηi
      have hrew : θ i + η i - θ i - (ℓ i : ℝ) / ((1 : ℕ) : ℝ) =
          η i - (ℓ i : ℝ) := by simp
      rw [hrew]
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have hle : (ℓ i : ℝ) ≤ -1 := by exact_mod_cast (by omega : ℓ i ≤ -1)
        exact (by linarith : 2 * r ≤ η i - (ℓ i : ℝ)).trans (le_abs_self _)
      · have hge : (1 : ℝ) ≤ (ℓ i : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ i)
        exact (by linarith : 2 * r ≤ -(η i - (ℓ i : ℝ))).trans (neg_le_abs _)
  have hfull : discMult Ψ f n =
      ∫ η : Fin d → ℝ, smoothBump d r η * discFourier f (θ + η) *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (n i : ℂ) * ((θ + η) i : ℂ)) := by
    rw [hshift, setIntegral_congr_fun hC0_meas fun η hη ↦ by rw [hΨ_on η hη]]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun η hη ↦ ?_
    have hm0 : smoothBump d r η = 0 := by
      apply smoothBump_eq_zero hr
      have hex : ∃ i : Fin d, ¬(-(1 / 2 : ℝ) ≤ η i ∧ η i < 1 / 2) := by
        by_contra hall; push Not at hall; exact hη fun i _ ↦ hall i
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, ?_⟩
      rcases le_or_gt (η i) 0 with hle | hgt
      · rw [abs_of_nonpos hle]; by_contra h; exact hi ⟨by linarith, by linarith⟩
      · rw [abs_of_pos hgt]; by_contra h; exact hi ⟨by linarith, by linarith⟩
    simp [hm0]
  rw [hfull]
  have hS := fun ξ ↦ discFourier_eq_sum (fun x hx ↦ hf.mem_toFinset.mpr hx) ξ
  have hdist : ∀ η : Fin d → ℝ,
      smoothBump d r η * discFourier f (θ + η) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * ((θ + η) i : ℂ)) =
      ∑ k ∈ hf.toFinset, (f k *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((n - k) i : ℂ) * (θ i : ℂ))) *
        (smoothBump d r η *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((n - k) i : ℂ) * (η i : ℂ))) :=
    fun η ↦ by
      rw [hS (θ + η), Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin d, (k i : ℂ) * ((θ + η) i : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * ((θ + η) i : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((n - k) i : ℂ) * (θ i : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((n - k) i : ℂ) * (η i : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
        simp only [Pi.add_apply, Pi.sub_apply, Complex.ofReal_add, Int.cast_sub, mul_add, sub_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
      calc smoothBump d r η * (f k * Complex.exp (-2 * Real.pi * Complex.I *
              ∑ i : Fin d, (k i : ℂ) * ((θ + η) i : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * ((θ + η) i : ℂ))
          = smoothBump d r η * f k * (Complex.exp (-2 * Real.pi * Complex.I *
              ∑ i : Fin d, (k i : ℂ) * ((θ + η) i : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (n i : ℂ) * ((θ + η) i : ℂ))) := by ring
        _ = _ := by rw [hexp]; ring
  have hint_bump : Integrable (smoothBump d r) volume := by
    have h1 : Integrable (fun t : ℝ ↦ smoothBump1D (t / (4 * r))) volume :=
      integrable_smoothBump1D.comp_div (by positivity : (4 * r : ℝ) ≠ 0)
    have heq : smoothBump d r =
        fun η : Fin d → ℝ ↦ ∏ i : Fin d, smoothBump1D (η i / (4 * r)) :=
      funext fun η ↦ smoothBump_def d r η
    rw [heq, volume_pi]
    exact MeasureTheory.Integrable.fintype_prod fun _ ↦ h1
  have hint_k : ∀ k : Fin d → ℤ, Integrable (fun η : Fin d → ℝ ↦
      (f k * Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((n - k) i : ℂ) * (θ i : ℂ))) *
      (smoothBump d r η *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((n - k) i : ℂ) * (η i : ℂ))))
      volume := fun k ↦ by
    have hc : Continuous fun η : Fin d → ℝ ↦
        (f k * Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((n - k) i : ℂ) * (θ i : ℂ))) *
        (smoothBump d r η *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((n - k) i : ℂ) * (η i : ℂ))) := by
      have := continuous_smoothBump d r; fun_prop
    refine (hint_bump.norm.const_mul ‖f k‖).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun η ↦ ?_)
    have hn1 : ‖Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, ((n - k) i : ℂ) * (θ i : ℂ))‖ = 1 := by
      rw [show ∑ i : Fin d, ((n - k) i : ℂ) * (θ i : ℂ) =
          ((∑ i : Fin d, ((n - k) i : ℝ) * θ i : ℝ) : ℂ) by push_cast; rfl,
        norm_cexp_two_pi_I]
    have hn2 : ‖Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, ((n - k) i : ℂ) * (η i : ℂ))‖ = 1 := by
      rw [show ∑ i : Fin d, ((n - k) i : ℂ) * (η i : ℂ) =
          ((∑ i : Fin d, ((n - k) i : ℝ) * η i : ℝ) : ℂ) by push_cast; rfl,
        norm_cexp_two_pi_I]
    simp only [norm_mul, hn1, hn2, mul_one, le_rfl]
  simp_rw [hdist]
  rw [integral_finsetSum _ fun k _ ↦ hint_k k]
  have hker_int : ∀ m : Fin d → ℤ,
      ∫ η : Fin d → ℝ, smoothBump d r η *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (m i : ℂ) * (η i : ℂ)) =
      smoothDiscKer d r m := fun m ↦ by
    have hprod : (fun η : Fin d → ℝ ↦ smoothBump d r η *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (m i : ℂ) * (η i : ℂ))) =
        fun η ↦ ∏ i : Fin d, smoothBump1D (η i / (4 * r)) *
          Complex.exp (2 * Real.pi * Complex.I * (m i : ℂ) * (η i : ℂ)) := by
      ext η
      rw [smoothBump_def, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by congr 2; ring
    rw [hprod, MeasureTheory.integral_fintype_prod_volume_eq_prod
        (f := fun (i : Fin d) (t : ℝ) ↦ smoothBump1D (t / (4 * r)) *
          Complex.exp (2 * Real.pi * Complex.I * (m i : ℂ) * (t : ℂ))),
      smoothDiscKer]
    exact Finset.prod_congr rfl fun i _ ↦ integral_smoothBump1D_scaled_exp hr (m i)
  have htsum_eq : ∑' m : Fin d → ℤ,
        (Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (m i : ℂ) * (θ i : ℂ)) *
          smoothDiscKer d r m) * f (n - m) =
      ∑ k ∈ hf.toFinset,
        (Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((n - k) i : ℂ) * (θ i : ℂ)) *
          smoothDiscKer d r (n - k)) * f k := by
    rw [← (Equiv.subLeft n).tsum_eq]
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    exact tsum_eq_sum fun k hk ↦ by
      rw [Function.notMem_support.mp (mt hf.mem_toFinset.mpr hk), mul_zero]
  rw [htsum_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, hker_int (n - k)]; ring

private lemma eLpNorm_discConv_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (H : (Fin d → ℤ) → ℂ) {f : (Fin d → ℤ) → ℂ} (hf : f.support.Finite) :
    eLpNorm (fun n : Fin d → ℤ ↦ ∑' m : Fin d → ℤ, H m * f (n - m)) p Measure.count ≤
      (∑' m : Fin d → ℤ, ‖H m‖ₑ) * eLpNorm f p Measure.count := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hpr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hpr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr1
  have hptw : ∀ n : Fin d → ℤ,
      ‖∑' m : Fin d → ℤ, H m * f (n - m)‖ₑ ≤
        ∑' m : Fin d → ℤ, ‖H m‖ₑ * ‖f (n - m)‖ₑ := fun n ↦ by
    have hfin : (Function.support fun m : Fin d → ℤ ↦ H m * f (n - m)).Finite :=
      (hf.preimage (Equiv.subLeft n).injective.injOn).subset fun m hm ↦ by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hm; exact hm.2
    rw [tsum_eq_sum (s := hfin.toFinset) fun m hm ↦
      Function.notMem_support.mp (mt hfin.mem_toFinset.mpr hm)]
    refine (eNorm_sum_le _ _).trans ?_
    simp_rw [eNorm_mul]; exact sum_le_tsum _
  have hmink := TauCeti.lintegral_Lp_lintegral_le
    (μ := (Measure.count : Measure (Fin d → ℤ)))
    (ν := (Measure.count : Measure (Fin d → ℤ)))
    (f := fun n m ↦ ‖H m‖ₑ * ‖f (n - m)‖ₑ)
    (measurable_of_countable _).aemeasurable hpr1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_of_countable _).aestronglyMeasurable,
    eLpNorm_count_eq_tsum_rpow f hp0 hpt]
  calc
    (∫⁻ n, ‖∑' m : Fin d → ℤ, H m * f (n - m)‖ₑ ^ p.toReal ∂Measure.count) ^
        (1 / p.toReal)
      ≤ (∫⁻ n, (∫⁻ m, ‖H m‖ₑ * ‖f (n - m)‖ₑ ∂Measure.count) ^ p.toReal
          ∂Measure.count) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun n ↦ by
          rw [lintegral_count]; exact ENNReal.rpow_le_rpow (hptw n) hpr0.le) (by positivity)
    _ ≤ ∫⁻ m, (∫⁻ n, (‖H m‖ₑ * ‖f (n - m)‖ₑ) ^ p.toReal ∂Measure.count) ^
          (1 / p.toReal) ∂Measure.count := hmink
    _ = ∑' m : Fin d → ℤ,
          ‖H m‖ₑ * (∑' n : Fin d → ℤ, ‖f n‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
        rw [lintegral_count]
        refine tsum_congr fun m ↦ ?_
        rw [lintegral_count]
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpr0.le]
        have hshift_m : ∑' n : Fin d → ℤ, ‖f (n - m)‖ₑ ^ p.toReal =
            ∑' n : Fin d → ℤ, ‖f n‖ₑ ^ p.toReal :=
          (Equiv.subRight m).tsum_eq (fun n ↦ ‖f n‖ₑ ^ p.toReal)
        rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one, hshift_m]
    _ = (∑' m : Fin d → ℤ, ‖H m‖ₑ) *
          (∑' n : Fin d → ℤ, ‖f n‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.tsum_mul_right

private lemma summable_mul_shift_of_finite_support {d : ℕ} (F : (Fin d → ℤ) → ℂ)
    {f : (Fin d → ℤ) → ℂ} (hf : f.support.Finite) (u : Fin d → ℤ) :
    Summable fun m : Fin d → ℤ ↦ F m * f (u - m) := by
  refine summable_of_ne_finset_zero (s := hf.toFinset.image fun k ↦ u - k) fun m hm ↦ ?_
  have hnot : u - m ∉ f.support := fun hmem ↦ hm (Finset.mem_image.mpr
    ⟨u - m, hf.mem_toFinset.mpr hmem, sub_sub_cancel u m⟩)
  rw [Function.notMem_support.mp hnot, mul_zero]

/-- Scale-uniform $\ell^p(\mathbb{Z}^d)$ ($1 \le p < \infty$) bound for a weighted shift-average
difference `(Mw - c)` localized by a shifted $1$-periodized `smoothBump`. -/
public theorem exists_eLpNorm_discMult_weighted_smoothBump_sub_le (d : ℕ) :
    ∃ C : ℝ≥0, ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ →
      ∀ {r : ℝ}, 0 < r → r ≤ 1 / 4 →
      ∀ (θ : Fin d → ℝ) (c : ℂ) {ι : Type*} (S : Finset ι)
        (w : ι → ℂ) (v : ι → Fin d → ℤ)
        (f : (Fin d → ℤ) → ℂ), f.support.Finite →
      let Mw : (Fin d → ℝ) → ℂ := fun ξ ↦
        ∑ a ∈ S, w a * Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : Fin d, (v a i : ℂ) * (ξ i : ℂ))
      let Ψ : (Fin d → ℝ) → ℂ := fun ξ ↦
        periodize 1 (smoothBump d r) (fun i ↦ ξ i - θ i)
      eLpNorm (discMult (fun ξ ↦ (Mw ξ - c) * Ψ ξ) f) p Measure.count ≤
        ENNReal.ofReal ((C : ℝ) * (‖Mw θ - c‖ +
          r * ∑ a ∈ S, ‖w a‖ * ∑ i : Fin d, |(v a i : ℝ)|)) *
          eLpNorm f p Measure.count := by
  obtain ⟨C0, hC0⟩ := exists_tsum_smoothDiscKer_le d
  obtain ⟨C1, hC1⟩ := exists_tsum_smoothDiscKer_shift_le d
  refine ⟨max C0 C1, fun {p} hp hpt {r} hr hr4 θ c {ι} S w v f hf ↦ ?_⟩
  intro Mw Ψ
  let g : (Fin d → ℤ) → ℂ := fun k ↦ (∑ a ∈ S, w a * f (k - v a)) - c * f k
  have hg_fin : g.support.Finite := by
    have hfin_a : ∀ a : ι,
        (Function.support fun k : Fin d → ℤ ↦ w a * f (k - v a)).Finite :=
      fun a ↦ (hf.preimage (Equiv.subRight (v a)).injective.injOn).subset fun k hk ↦ by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hk; exact hk.2
    refine ((S.finite_toSet.biUnion fun a _ ↦ hfin_a a).union hf).subset fun k hk ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Function.mem_support, not_or, not_exists,
      not_not] at hnot
    apply hk
    dsimp only [g]
    rw [Finset.sum_eq_zero fun a ha ↦ hnot.1 a ha, hnot.2, mul_zero, sub_self]
  have hFg : ∀ ξ : Fin d → ℝ,
      discFourier g ξ = (Mw ξ - c) * discFourier f ξ := fun ξ ↦ by
    have hshift_F : ∀ a : ι, discFourier (fun k : Fin d → ℤ ↦ f (k - v a)) ξ =
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (v a i : ℂ) * (ξ i : ℂ)) *
          discFourier f ξ := fun a ↦ by
      change (∑' k : Fin d → ℤ, f (k - v a) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ))) = _
      rw [← (Equiv.addRight (v a)).tsum_eq]
      change (∑' k : Fin d → ℤ, f (k + v a - v a) *
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((k + v a) i : ℂ) * (ξ i : ℂ))) =
        _ * ∑' k : Fin d → ℤ, f k *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ))
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [add_sub_cancel_right]
      have hexp : Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((k + v a) i : ℂ) * (ξ i : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (v a i : ℂ) * (ξ i : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ)) := by
        rw [← Complex.exp_add]; congr 1
        simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]; ring
      rw [hexp]; ring
    have hsumm_a : ∀ a : ι, Summable fun k : Fin d → ℤ ↦
        (w a * f (k - v a)) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ)) :=
      fun a ↦ summable_of_ne_finset_zero (s := hf.toFinset.image fun j ↦ j + v a)
        fun k hk ↦ by
          have hnot : k - v a ∉ f.support := fun hmem ↦ hk (Finset.mem_image.mpr
            ⟨k - v a, hf.mem_toFinset.mpr hmem, sub_add_cancel k (v a)⟩)
          simp [Function.notMem_support.mp hnot]
    have hsumm_c : Summable fun k : Fin d → ℤ ↦
        (c * f k) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ)) :=
      summable_of_ne_finset_zero (s := hf.toFinset) fun k hk ↦ by
        simp [Function.notMem_support.mp (mt hf.mem_toFinset.mpr hk)]
    change (∑' k : Fin d → ℤ, ((∑ a ∈ S, w a * f (k - v a)) - c * f k) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ))) = _
    simp_rw [sub_mul, Finset.sum_mul]
    rw [Summable.tsum_sub (hasSum_sum fun a _ ↦ (hsumm_a a).hasSum).summable hsumm_c,
      Summable.tsum_finsetSum fun a _ ↦ hsumm_a a]
    have hterm_a : ∀ a ∈ S, (∑' k : Fin d → ℤ, w a * f (k - v a) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ))) =
        w a * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (v a i : ℂ) * (ξ i : ℂ)) *
          discFourier f ξ := fun a _ ↦ by
      calc (∑' k : Fin d → ℤ, w a * f (k - v a) *
              Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ)))
          = w a * ∑' k : Fin d → ℤ, f (k - v a) *
              Complex.exp (-2 * Real.pi * Complex.I *
                ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ)) := by
            rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
        _ = w a * discFourier (fun k ↦ f (k - v a)) ξ := rfl
        _ = _ := by rw [hshift_F a]; ring
    have hterm_c : (∑' k : Fin d → ℤ, c * f k *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ))) =
        c * discFourier f ξ := by
      change _ = c * ∑' k : Fin d → ℤ, f k *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ))
      rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
    rw [Finset.sum_congr rfl hterm_a, hterm_c, ← Finset.sum_mul, ← sub_mul]
  let K : (Fin d → ℤ) → ℂ := fun m ↦
    Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (m i : ℂ) * (θ i : ℂ)) *
      smoothDiscKer d r m
  let H : (Fin d → ℤ) → ℂ := fun m ↦ (∑ a ∈ S, w a * K (m - v a)) - c * K m
  have hop_eq : discMult (fun ξ ↦ (Mw ξ - c) * Ψ ξ) f =
      fun n : Fin d → ℤ ↦ ∑' m : Fin d → ℤ, H m * f (n - m) := by
    ext n
    have h1 : discMult (fun ξ ↦ (Mw ξ - c) * Ψ ξ) f n = discMult Ψ g n := by
      change ∫ ξ in unitCube d, (Mw ξ - c) * Ψ ξ * discFourier f ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) =
        ∫ ξ in unitCube d, Ψ ξ * discFourier g ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))
      exact integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only; rw [hFg ξ]; ring)
    rw [h1, discMult_periodize_smoothBump_eq_conv hr hr4 θ hg_fin n]
    change (∑' m : Fin d → ℤ, K m * ((∑ a ∈ S, w a * f (n - m - v a)) - c * f (n - m))) =
      ∑' m : Fin d → ℤ, ((∑ a ∈ S, w a * K (m - v a)) - c * K m) * f (n - m)
    have hdistL : ∀ m : Fin d → ℤ,
        K m * ((∑ a ∈ S, w a * f (n - m - v a)) - c * f (n - m)) =
        (∑ a ∈ S, (w a * K m) * f (n - v a - m)) - (c * K m) * f (n - m) := fun m ↦ by
      rw [mul_sub, Finset.mul_sum]; congr 1
      · exact Finset.sum_congr rfl fun a _ ↦ by
          rw [show n - m - v a = n - v a - m by abel]; ring
      · ring
    have hdistR : ∀ m : Fin d → ℤ,
        ((∑ a ∈ S, w a * K (m - v a)) - c * K m) * f (n - m) =
        (∑ a ∈ S, (w a * K (m - v a)) * f (n - m)) - (c * K m) * f (n - m) := fun m ↦ by
      rw [sub_mul, Finset.sum_mul]
    simp_rw [hdistL, hdistR]
    rw [Summable.tsum_sub
          (hasSum_sum fun a _ ↦ (summable_mul_shift_of_finite_support _ hf _).hasSum).summable
          (summable_mul_shift_of_finite_support _ hf _),
      Summable.tsum_sub
          (hasSum_sum fun a _ ↦ (summable_mul_shift_of_finite_support _ hf _).hasSum).summable
          (summable_mul_shift_of_finite_support _ hf _),
      Summable.tsum_finsetSum fun a _ ↦ summable_mul_shift_of_finite_support _ hf _,
      Summable.tsum_finsetSum fun a _ ↦ summable_mul_shift_of_finite_support _ hf _]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← (Equiv.subRight (v a)).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.subRight_apply, show n - v a - (m - v a) = n - m by abel]
  have hH_split : ∀ m : Fin d → ℤ,
      ‖H m‖ₑ ≤ ‖Mw θ - c‖ₑ * ‖smoothDiscKer d r m‖ₑ +
        ∑ a ∈ S, ‖w a‖ₑ *
          ‖smoothDiscKer d r (m + (-v a)) - smoothDiscKer d r m‖ₑ := fun m ↦ by
    have hrew : H m =
        (Mw θ - c) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (m i : ℂ) * (θ i : ℂ)) *
          smoothDiscKer d r m +
        ∑ a ∈ S, w a * Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((m - v a) i : ℂ) * (θ i : ℂ)) *
          (smoothDiscKer d r (m + (-v a)) - smoothDiscKer d r m) := by
      have hexp : ∀ a : ι,
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((m - v a) i : ℂ) * (θ i : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (v a i : ℂ) * (θ i : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (m i : ℂ) * (θ i : ℂ)) := fun a ↦ by
        rw [← Complex.exp_add]; congr 1
        simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]; ring
      dsimp only [H, K, Mw]
      rw [sub_mul, Finset.sum_mul, sub_mul, Finset.sum_mul, add_comm, ← add_sub_assoc]
      congr 1
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← sub_eq_add_neg, hexp a]; ring
      · ring
    rw [hrew]
    refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · have hn : ‖Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (m i : ℂ) * (θ i : ℂ))‖ₑ = 1 := by
        rw [← ofReal_norm, show ∑ i : Fin d, (m i : ℂ) * (θ i : ℂ) =
          ((∑ i : Fin d, (m i : ℝ) * θ i : ℝ) : ℂ) by push_cast; rfl,
          norm_cexp_two_pi_I, ENNReal.ofReal_one]
      rw [eNorm_mul, eNorm_mul, hn, mul_one]
    · refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      have hn : ‖Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((m - v a) i : ℂ) * (θ i : ℂ))‖ₑ = 1 := by
        rw [← ofReal_norm, show ∑ i : Fin d, ((m - v a) i : ℂ) * (θ i : ℂ) =
          ((∑ i : Fin d, ((m - v a) i : ℝ) * θ i : ℝ) : ℂ) by push_cast; rfl,
          norm_cexp_two_pi_I, ENNReal.ofReal_one]
      rw [eNorm_mul, eNorm_mul, hn, mul_one]
  have hH_l1 : ∑' m : Fin d → ℤ, ‖H m‖ₑ ≤
      ENNReal.ofReal (((max C0 C1 : ℝ≥0) : ℝ) * (‖Mw θ - c‖ +
        r * ∑ a ∈ S, ‖w a‖ * ∑ i : Fin d, |(v a i : ℝ)|)) := by
    obtain ⟨hs0, hle0⟩ := hC0 hr hr4
    have hK0_enn :
        ∑' m : Fin d → ℤ, ‖smoothDiscKer d r m‖ₑ ≤ ENNReal.ofReal (C0 : ℝ) := by
      have heq : ∑' m : Fin d → ℤ, ‖smoothDiscKer d r m‖ₑ =
          ENNReal.ofReal (∑' m : Fin d → ℤ, ‖smoothDiscKer d r m‖) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs0]
        exact tsum_congr fun m ↦ (ofReal_norm _).symm
      rw [heq]; exact ENNReal.ofReal_le_ofReal hle0
    have hK1_enn : ∀ a : ι,
        ∑' m : Fin d → ℤ, ‖smoothDiscKer d r (m + (-v a)) - smoothDiscKer d r m‖ₑ ≤
          ENNReal.ofReal ((C1 : ℝ) * r * ∑ i : Fin d, |(v a i : ℝ)|) := fun a ↦ by
      obtain ⟨hs1, hle1⟩ := hC1 hr hr4 (-v a)
      have heq :
          ∑' m : Fin d → ℤ, ‖smoothDiscKer d r (m + (-v a)) - smoothDiscKer d r m‖ₑ =
          ENNReal.ofReal (∑' m : Fin d → ℤ,
            ‖smoothDiscKer d r (m + (-v a)) - smoothDiscKer d r m‖) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs1]
        exact tsum_congr fun m ↦ (ofReal_norm _).symm
      rw [heq]
      refine ENNReal.ofReal_le_ofReal (hle1.trans_eq ?_)
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp
    calc
      ∑' m : Fin d → ℤ, ‖H m‖ₑ
        ≤ ∑' m : Fin d → ℤ, (‖Mw θ - c‖ₑ * ‖smoothDiscKer d r m‖ₑ +
            ∑ a ∈ S, ‖w a‖ₑ *
              ‖smoothDiscKer d r (m + (-v a)) - smoothDiscKer d r m‖ₑ) :=
          tsum_le_tsum hH_split
      _ = ‖Mw θ - c‖ₑ * (∑' m : Fin d → ℤ, ‖smoothDiscKer d r m‖ₑ) +
          ∑ a ∈ S, ‖w a‖ₑ * (∑' m : Fin d → ℤ,
            ‖smoothDiscKer d r (m + (-v a)) - smoothDiscKer d r m‖ₑ) := by
          rw [tsum_add, ENNReal.tsum_mul_left,
            Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.tsum_mul_left
      _ ≤ ‖Mw θ - c‖ₑ * ENNReal.ofReal (C0 : ℝ) +
          ∑ a ∈ S, ‖w a‖ₑ *
            ENNReal.ofReal ((C1 : ℝ) * r * ∑ i : Fin d, |(v a i : ℝ)|) := by
          gcongr; exact hK1_enn _
      _ ≤ ENNReal.ofReal (((max C0 C1 : ℝ≥0) : ℝ) * ‖Mw θ - c‖) +
          ∑ a ∈ S, ENNReal.ofReal (((max C0 C1 : ℝ≥0) : ℝ) * r *
            (‖w a‖ * ∑ i : Fin d, |(v a i : ℝ)|)) := by
          refine add_le_add ?_ (Finset.sum_le_sum fun a _ ↦ ?_)
          · rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hle : (C0 : ℝ) ≤ ((max C0 C1 : ℝ≥0) : ℝ) := by
              exact_mod_cast le_max_left C0 C1
            nlinarith [norm_nonneg (Mw θ - c)]
          · rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hle : (C1 : ℝ) ≤ ((max C0 C1 : ℝ≥0) : ℝ) := by
              exact_mod_cast le_max_right C0 C1
            have hnn : 0 ≤ r * (‖w a‖ * ∑ i : Fin d, |(v a i : ℝ)|) := by
              refine mul_nonneg hr.le (mul_nonneg (norm_nonneg _)
                (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
            nlinarith
      _ = ENNReal.ofReal (((max C0 C1 : ℝ≥0) : ℝ) * (‖Mw θ - c‖ +
            r * ∑ a ∈ S, ‖w a‖ * ∑ i : Fin d, |(v a i : ℝ)|)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ by
                exact mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) hr.le)
                  (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))),
            ← ENNReal.ofReal_add (by positivity)
              (Finset.sum_nonneg fun a _ ↦ mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) hr.le)
                (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))]
          congr 1; rw [← Finset.mul_sum]; ring
  rw [hop_eq]
  exact (eLpNorm_discConv_le hp hpt H hf).trans (by gcongr)

/-- Scale-uniform $\ell^p(\mathbb{Z}^d)$ ($1 \le p < \infty$) multiplier bound for the shifted
$1$-periodized `smoothBump`. -/
public theorem exists_eLpNorm_discMult_periodize_smoothBump_le (d : ℕ) :
    ∃ C : ℝ≥0, ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ →
      ∀ {r : ℝ}, 0 < r → r ≤ 1 / 4 →
      ∀ (θ : Fin d → ℝ) (f : (Fin d → ℤ) → ℂ), f.support.Finite →
      eLpNorm (discMult (fun ξ ↦ periodize 1 (smoothBump d r) (fun i ↦ ξ i - θ i)) f)
        p Measure.count ≤ (C : ℝ≥0∞) * eLpNorm f p Measure.count := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_discMult_weighted_smoothBump_sub_le d
  refine ⟨C, fun {p} hp hpt {r} hr hr4 θ f hf ↦ ?_⟩
  have h := hC hp hpt hr hr4 θ (-1 : ℂ) (∅ : Finset Unit) (fun _ ↦ 0) (fun _ ↦ 0) f hf
  simpa [ENNReal.ofReal_coe_nnreal] using h

end MeasureTheory.GaussSampling
