module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Integral.MaximalFunction

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Algebra.Group.AddChar
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.CalderonZygmund.InnerProductSpace
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Anisotropic Gaussian Convolutions and Littlewood–Paley Projections

Anisotropic Gaussian approximate identities $\Phi_k$, their convolution operators $\Phi_k * f$, and
the associated anisotropic Littlewood–Paley difference projections $P_j = \Phi_j * - \Phi_{j+1} *$
on $\mathbb{R}^d$ with positive scaling exponents $\alpha : \mathrm{Fin}\,d \to (0, \infty)$, proved
under standard Lean axioms.

## Main declarations

* `PaperLib.MeasureTheory.gaussian1D`: normalized 1D Gaussian kernel
  $g_t(u) = t^{-1} e^{-\pi (u/t)^2}$, its integral, Fourier transform, and 1D Hardy–Littlewood
  maximal domination.
* `PaperLib.MeasureTheory.anisotropicGaussian`: tensor-product anisotropic Gaussian kernel
  $\Phi_k(x) = \prod_i g_{2^{k\alpha_i}}(x_i)$, its symmetry, $L^1$ normalization, and exact
  Fourier transform.
* `PaperLib.MeasureTheory.anisotropicGaussianConv`: convolution $\Phi_k * f$ with $L^p$ contraction,
  Fourier multiplier identity, and $L^p$–$L^q$ self-adjointness.
* `PaperLib.MeasureTheory.anisotropicLP`: anisotropic Littlewood–Paley difference projection
  $P_j f = \Phi_j * f - \Phi_{j+1} * f$ with $L^p$ bound, Fourier multiplier identity, and
  self-adjointness.
* `PaperLib.MeasureTheory.prodGaussianConv`: tensor-product Gaussian convolution on `Fin d → ℝ` with
  arbitrary positive coordinate scales and its vector-valued $L^p(\ell^2)$ bound
  `PaperLib.MeasureTheory.exists_eLpNorm_sq_prodGaussianConv_le` ($1 < p < \infty$).
* `PaperLib.MeasureTheory.exists_eLpNorm_sup_anisotropicGaussianConv_le`: $L^p$ maximal bound for
  $\sup_{k \in \mathbb{Z}} |\Phi_k * f|$ ($1 < p < \infty$).
* `PaperLib.MeasureTheory.exists_eLpNorm_sq_anisotropicGaussianConv_le`: vector-valued $L^p(\ell^2)$
  bound for $(\sum_{k \in F} |\Phi_k * f_k|^2)^{1/2}$ ($1 < p < \infty$).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped Convolution ENNReal FourierTransform NNReal RealInnerProductSpace Topology

namespace PaperLib.MeasureTheory

/-! ### 1. One-Dimensional Normalized Gaussian Kernel -/

section Gaussian1D

/-- Normalized one-dimensional Gaussian kernel $g_t(u) = t^{-1} e^{-\pi (u/t)^2}$ for $t > 0$,
extended by $0$ for $t \le 0$. -/
def gaussian1D (t u : ℝ) : ℝ :=
  if 0 < t then t⁻¹ * Real.exp (-Real.pi * (u / t) ^ 2) else 0

theorem gaussian1D_def (t u : ℝ) :
    gaussian1D t u = if 0 < t then t⁻¹ * Real.exp (-Real.pi * (u / t) ^ 2) else 0 := by rfl

@[simp]
theorem gaussian1D_of_pos {t : ℝ} (ht : 0 < t) (u : ℝ) :
    gaussian1D t u = t⁻¹ * Real.exp (-Real.pi * (u / t) ^ 2) := by
  rw [gaussian1D_def, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]

theorem gaussian1D_nonneg (t u : ℝ) : 0 ≤ gaussian1D t u := by
  rw [gaussian1D_def]
  split_ifs with ht
  · exact mul_nonneg (inv_nonneg.mpr ht.le) (Real.exp_nonneg _)
  · exact le_rfl

private lemma continuous_gaussian1D (t : ℝ) : Continuous (gaussian1D t) := by
  rw [show gaussian1D t = fun u ↦ if 0 < t then t⁻¹ * Real.exp (-Real.pi * (u / t) ^ 2) else 0
    from funext (gaussian1D_def t)]
  by_cases ht : 0 < t <;> simp only [ht, ↓reduceIte]
  · fun_prop
  · exact continuous_const

theorem integrable_gaussian1D (t : ℝ) : Integrable (gaussian1D t) volume := by
  rw [show gaussian1D t = fun u ↦ if 0 < t then t⁻¹ * Real.exp (-Real.pi * (u / t) ^ 2) else 0
    from funext (gaussian1D_def t)]
  by_cases ht : 0 < t <;> simp only [ht, ↓reduceIte]
  · rw [show (fun u : ℝ ↦ t⁻¹ * Real.exp (-Real.pi * (u / t) ^ 2)) =
        fun u : ℝ ↦ t⁻¹ * Real.exp (-(Real.pi / t ^ 2) * u ^ 2) by ext u; congr 2; ring]
    exact (integrable_exp_neg_mul_sq (div_pos Real.pi_pos (sq_pos_of_pos ht))).const_mul t⁻¹
  · exact integrable_zero _ _ _

theorem integral_gaussian1D {t : ℝ} (ht : 0 < t) : ∫ u : ℝ, gaussian1D t u = 1 := by
  rw [show gaussian1D t = fun u : ℝ ↦ t⁻¹ * Real.exp (-(Real.pi / t ^ 2) * u ^ 2) from
      funext fun u ↦ by rw [gaussian1D_of_pos ht]; congr 2; ring,
    integral_const_mul, integral_gaussian (Real.pi / t ^ 2), div_div_eq_mul_div,
    mul_div_cancel_left₀ _ Real.pi_pos.ne', Real.sqrt_sq ht.le, inv_mul_cancel₀ ht.ne']

theorem fourier_gaussian1D {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    𝓕 (fun u : ℝ ↦ (gaussian1D t u : ℂ)) ξ =
      Complex.exp ((-Real.pi * (t * ξ) ^ 2 : ℝ) : ℂ) := by
  let b : ℂ := ((t ^ 2)⁻¹ : ℝ)
  have hb_re : 0 < b.re := by simp only [b, Complex.ofReal_re]; positivity
  rw [show (fun u : ℝ ↦ (gaussian1D t u : ℂ)) =
        fun u : ℝ ↦ (t⁻¹ : ℂ) * Complex.exp (-Real.pi * b * (u : ℂ) ^ 2) by
      ext u; rw [gaussian1D_of_pos ht]; push_cast [b]; congr 2; ring]
  have hsmul : 𝓕 (fun u : ℝ ↦ (t⁻¹ : ℂ) * Complex.exp (-Real.pi * b * (u : ℂ) ^ 2)) ξ =
      (t⁻¹ : ℂ) * 𝓕 (fun u : ℝ ↦ Complex.exp (-Real.pi * b * (u : ℂ) ^ 2)) ξ := by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by simp [Circle.smul_def]; ring)
  rw [hsmul, congrFun (fourier_gaussian_pi hb_re) ξ]
  have hb_rpow : b ^ (1 / 2 : ℂ) = (t⁻¹ : ℂ) := by
    rw [show b = (((t⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) by simp [b, inv_pow],
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (sq_nonneg t⁻¹),
      show ((t⁻¹ : ℝ) ^ 2) ^ (1 / 2 : ℝ) = t⁻¹ by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (inv_nonneg.mpr ht.le)]]
    simp
  rw [hb_rpow, one_div, inv_inv, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'),
    one_mul]
  congr 1; simp only [b]; push_cast
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp [ht']

private lemma lintegral_gaussian1D_le_ten_maximalFunction {t : ℝ} (ht : 0 < t)
    (g : ℝ → ℝ≥0∞) (x : ℝ) :
    ∫⁻ y : ℝ, ENNReal.ofReal (gaussian1D t (x - y)) * g y ≤
      (10 : ℝ≥0∞) * TauCeti.maximalFunction volume g x := by
  let S : ℕ → Set ℝ := fun n ↦ ball x ((2 : ℝ) ^ (n + 1) * t) \ ball x ((2 : ℝ) ^ n * t)
  have hcover : (univ : Set ℝ) = ball x t ∪ ⋃ n : ℕ, S n := by
    ext y; simp only [mem_univ, true_iff, mem_union, mem_ball, Real.dist_eq, mem_iUnion,
      Set.mem_sdiff, S]
    by_cases hy : |y - x| < t
    · exact Or.inl hy
    · classical
      have hex := pow_unbounded_of_one_lt (|y - x| / t) one_lt_two
      have hm0 : 0 < Nat.find hex := by
        by_contra h0; simp only [not_lt, Nat.le_zero] at h0
        exact hy (by simpa [h0, div_lt_one ht] using Nat.find_spec hex)
      refine Or.inr ⟨Nat.find hex - 1, ?_, ?_⟩
      · rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]
        exact (div_lt_iff₀ ht).mp (Nat.find_spec hex)
      · exact not_lt.mpr ((le_div_iff₀ ht).mp
          (not_lt.mp (Nat.find_min hex (Nat.sub_lt hm0 one_pos))))
  have hball : ∀ r : ℝ, 0 < r → ∫⁻ y in ball x r, g y ≤
      ENNReal.ofReal (2 * r) * TauCeti.maximalFunction volume g x := fun r hr ↦ by
    have hvol : (volume : Measure ℝ) (ball x r) = ENNReal.ofReal (2 * r) := by rw [Real.volume_ball]
    simpa [hvol] using TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction
      (μ := (volume : Measure ℝ)) (f := g) (x := x) hr (by rw [hvol]; exact ENNReal.ofReal_ne_top)
  have hinner : ∫⁻ y in ball x t, ENNReal.ofReal (gaussian1D t (x - y)) * g y ≤
      2 * TauCeti.maximalFunction volume g x := by
    calc ∫⁻ y in ball x t, ENNReal.ofReal (gaussian1D t (x - y)) * g y
        ≤ ∫⁻ y in ball x t, ENNReal.ofReal t⁻¹ * g y := lintegral_mono fun y ↦ by
          gcongr; rw [gaussian1D_of_pos ht]
          exact mul_le_of_le_one_right (inv_nonneg.mpr ht.le)
            (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ((x - y) / t)]))
      _ = ENNReal.ofReal t⁻¹ * ∫⁻ y in ball x t, g y :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal t⁻¹ * (ENNReal.ofReal (2 * t) * TauCeti.maximalFunction volume g x) :=
          mul_le_mul_of_nonneg_left (hball t ht) zero_le
      _ = 2 * TauCeti.maximalFunction volume g x := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le),
            show t⁻¹ * (2 * t) = 2 by field_simp [ht.ne']]; simp
  have hann : ∀ n : ℕ, ∫⁻ y in S n, ENNReal.ofReal (gaussian1D t (x - y)) * g y ≤
      ENNReal.ofReal (4 * ((2 : ℝ)⁻¹) ^ n) * TauCeti.maximalFunction volume g x := fun n ↦ by
    have hcoeff : ∀ y ∈ S n, gaussian1D t (x - y) ≤ t⁻¹ * ((4 : ℝ) ^ n)⁻¹ := fun y hy ↦ by
      rw [gaussian1D_of_pos ht]
      have hge : (2 : ℝ) ^ n * t ≤ |x - y| := by
        rw [abs_sub_comm]
        exact not_lt.mp (by simpa [S, Set.mem_sdiff, mem_ball, Real.dist_eq] using hy.2)
      have hsq : (4 : ℝ) ^ n ≤ ((x - y) / t) ^ 2 := by
        have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        calc (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          _ ≤ (|x - y| / t) ^ 2 := sq_le_sq'
              (by linarith [div_nonneg (abs_nonneg (x - y)) ht.le]) ((le_div_iff₀ ht).mpr hge)
          _ = ((x - y) / t) ^ 2 := by rw [div_pow, sq_abs, ← div_pow]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht.le)
      rw [neg_mul, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
      have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      linarith [Real.add_one_le_exp (Real.pi * ((x - y) / t) ^ 2),
        show (4 : ℝ) ^ n ≤ Real.pi * ((x - y) / t) ^ 2 by
          nlinarith [pow_pos (show (0 : ℝ) < 4 by norm_num) n]]
    calc ∫⁻ y in S n, ENNReal.ofReal (gaussian1D t (x - y)) * g y
        ≤ ∫⁻ y in ball x ((2 : ℝ) ^ (n + 1) * t), ENNReal.ofReal (t⁻¹ * ((4 : ℝ) ^ n)⁻¹) * g y :=
          (lintegral_mono_ae ((ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)).mono
            fun y hy ↦ mul_le_mul_of_nonneg_right
              (ENNReal.ofReal_le_ofReal (hcoeff y hy)) zero_le)).trans
            (lintegral_mono_set fun _ hy ↦ hy.1)
      _ = ENNReal.ofReal (t⁻¹ * ((4 : ℝ) ^ n)⁻¹) * ∫⁻ y in ball x ((2 : ℝ) ^ (n + 1) * t), g y :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (t⁻¹ * ((4 : ℝ) ^ n)⁻¹) *
            (ENNReal.ofReal (2 * ((2 : ℝ) ^ (n + 1) * t)) * TauCeti.maximalFunction volume g x) :=
          mul_le_mul_of_nonneg_left (hball _ (by positivity)) zero_le
      _ = ENNReal.ofReal (4 * ((2 : ℝ)⁻¹) ^ n) * TauCeti.maximalFunction volume g x := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2
          have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
            rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          rw [pow_succ, h4, inv_pow]; field_simp [ht.ne', h2n]; ring
  have hsum : (∑' n : ℕ, ENNReal.ofReal (4 * ((2 : ℝ)⁻¹) ^ n)) = 8 := by
    have hhalf : ENNReal.ofReal ((2 : ℝ)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [show (fun n : ℕ ↦ ENNReal.ofReal (4 * ((2 : ℝ)⁻¹) ^ n)) =
          fun n : ℕ ↦ (4 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n from funext fun n ↦ by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), hhalf,
          ENNReal.ofReal_ofNat], ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by
        rw [← ENNReal.ofReal_one, ← hhalf, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num,
      inv_inv]; norm_num
  rw [← setLIntegral_univ, hcover]
  calc ∫⁻ y in ball x t ∪ ⋃ n : ℕ, S n, ENNReal.ofReal (gaussian1D t (x - y)) * g y
      ≤ (∫⁻ y in ball x t, ENNReal.ofReal (gaussian1D t (x - y)) * g y) +
          ∑' n : ℕ, ∫⁻ y in S n, ENNReal.ofReal (gaussian1D t (x - y)) * g y :=
        (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_iUnion_le S _))
    _ ≤ 2 * TauCeti.maximalFunction volume g x +
          ∑' n : ℕ, ENNReal.ofReal (4 * ((2 : ℝ)⁻¹) ^ n) * TauCeti.maximalFunction volume g x :=
        add_le_add hinner (tsum_le_tsum hann)
    _ = (10 : ℝ≥0∞) * TauCeti.maximalFunction volume g x := by
        rw [ENNReal.tsum_mul_right, ← add_mul, hsum]; norm_num

/-- **1D Gaussian maximal domination**: convolution against `gaussian1D t` is pointwise dominated
by a universal constant multiple of the 1D Hardy–Littlewood maximal function. -/
theorem exists_lintegral_gaussian1D_le_maximalFunction :
    ∃ C : ℝ≥0, ∀ (t : ℝ), 0 < t → ∀ (h : ℝ → ℂ),
      AEMeasurable (fun y ↦ ‖h y‖ₑ) volume → ∀ x : ℝ,
        ∫⁻ y : ℝ, ENNReal.ofReal (gaussian1D t (x - y)) * ‖h y‖ₑ ≤
          (C : ℝ≥0∞) * TauCeti.maximalFunction volume h x :=
  ⟨10, fun _ ht h _ x ↦ by
    simpa [TauCeti.maximalFunction_enorm] using
      lintegral_gaussian1D_le_ten_maximalFunction ht (fun y ↦ ‖h y‖ₑ) x⟩

end Gaussian1D

/-! ### 2. Anisotropic Gaussian Kernel on $\mathbb{R}^d$ -/

section AnisotropicGaussian

/-- Tensor-product anisotropic Gaussian kernel
$\Phi_k(x) = \prod_{i=0}^{d-1} g_{(2^k)^{\alpha_i}}(x_i)$ on `EuclideanSpace ℝ (Fin d)`. -/
def anisotropicGaussian {d : ℕ} (α : Fin d → ℝ) (k : ℤ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, gaussian1D (((2 : ℝ) ^ k) ^ α i) (x i)

theorem anisotropicGaussian_def {d : ℕ} (α : Fin d → ℝ) (k : ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    anisotropicGaussian α k x = ∏ i : Fin d, gaussian1D (((2 : ℝ) ^ k) ^ α i) (x i) := by rfl

private lemma rpow_zpow_two_pos (k : ℤ) (a : ℝ) : 0 < ((2 : ℝ) ^ k) ^ a :=
  Real.rpow_pos_of_pos (zpow_pos two_pos k) a

theorem anisotropicGaussian_nonneg {d : ℕ} (α : Fin d → ℝ) (k : ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ anisotropicGaussian α k x := by
  rw [anisotropicGaussian_def]; exact Finset.prod_nonneg fun _ _ ↦ gaussian1D_nonneg _ _

theorem anisotropicGaussian_neg {d : ℕ} (α : Fin d → ℝ) (k : ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    anisotropicGaussian α k (-x) = anisotropicGaussian α k x := by
  simp only [anisotropicGaussian_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have ht := rpow_zpow_two_pos k (α i)
  rw [gaussian1D_of_pos ht, gaussian1D_of_pos ht]; simp [neg_div]

private lemma continuous_pi_prod_gaussian {d : ℕ} (t : Fin d → ℝ) :
    Continuous (fun x : Fin d → ℝ ↦ ∏ i : Fin d, gaussian1D (t i) (x i)) := by
  have h : ∀ i : Fin d, Continuous (fun x : Fin d → ℝ ↦ gaussian1D (t i) (x i)) := fun i ↦
    (continuous_gaussian1D (t i)).comp (continuous_apply i)
  fun_prop

private lemma continuous_anisotropicGaussian {d : ℕ} (α : Fin d → ℝ) (k : ℤ) :
    Continuous (anisotropicGaussian α k) := by
  rw [show anisotropicGaussian α k =
      fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, gaussian1D (((2 : ℝ) ^ k) ^ α i) (x i)
    from funext (anisotropicGaussian_def α k)]
  have h : ∀ i : Fin d, Continuous
      (fun x : EuclideanSpace ℝ (Fin d) ↦ gaussian1D (((2 : ℝ) ^ k) ^ α i) (x i)) := fun i ↦
    (continuous_gaussian1D _).comp (EuclideanSpace.proj i).continuous
  fun_prop

private lemma integrable_pi_prod_gaussian {d : ℕ} (t : Fin d → ℝ) :
    Integrable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, gaussian1D (t i) (x i)) volume := by
  refine ⟨(continuous_pi_prod_gaussian t).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, show (fun x : Fin d → ℝ ↦ ‖∏ i : Fin d, gaussian1D (t i) (x i)‖ₑ)
      = fun x : Fin d → ℝ ↦ ∏ i : Fin d, ENNReal.ofReal (gaussian1D (t i) (x i)) from funext fun x ↦
    by rw [Real.eNorm_eq_ofReal (Finset.prod_nonneg fun _ _ ↦ gaussian1D_nonneg _ _),
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ gaussian1D_nonneg _ _]]
  change ∫⁻ x : Fin d → ℝ, ∏ i : Fin d, ENNReal.ofReal (gaussian1D (t i) (x i))
      ∂Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) < ∞
  rw [TauCeti.lintegral_fintype_prod_eq_prod (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
    (f := fun i u ↦ ENNReal.ofReal (gaussian1D (t i) u))
    (fun i ↦ (continuous_gaussian1D (t i)).measurable.ennreal_ofReal)]
  refine ENNReal.prod_lt_top fun i _ ↦ ?_
  have hi := (integrable_gaussian1D (t i)).2
  rw [hasFiniteIntegral_iff_eNorm] at hi
  simpa [Real.eNorm_eq_ofReal (gaussian1D_nonneg (t i) _)] using hi

theorem integrable_anisotropicGaussian {d : ℕ} (α : Fin d → ℝ) (k : ℤ) :
    Integrable (anisotropicGaussian α k) volume := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  rw [show anisotropicGaussian α k =
      (fun y : Fin d → ℝ ↦ ∏ i : Fin d, gaussian1D (((2 : ℝ) ^ k) ^ α i) (y i)) ∘
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm from
    funext fun _ ↦ by simp [anisotropicGaussian_def]]
  exact (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr
    (integrable_pi_prod_gaussian (fun i ↦ ((2 : ℝ) ^ k) ^ α i))

theorem integral_anisotropicGaussian {d : ℕ} (α : Fin d → ℝ) (k : ℤ) :
    ∫ x : EuclideanSpace ℝ (Fin d), anisotropicGaussian α k x = 1 := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have h1 : ∫ x : EuclideanSpace ℝ (Fin d), anisotropicGaussian α k x =
      ∫ y : Fin d → ℝ, ∏ i : Fin d, gaussian1D (((2 : ℝ) ^ k) ^ α i) (y i) :=
    (integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [anisotropicGaussian_def])).trans
      (hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding _)
  rw [h1, MeasureTheory.integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_eq_one fun i _ ↦ integral_gaussian1D (rpow_zpow_two_pos k (α i))

private lemma circle_coe_finset_prod {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Circle.coe_mul, ih]

theorem fourier_anisotropicGaussian {d : ℕ} (α : Fin d → ℝ) (k : ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (anisotropicGaussian α k x : ℂ)) ξ =
      Complex.exp ((-Real.pi * ∑ i : Fin d, (((2 : ℝ) ^ k) ^ α i * ξ i) ^ 2 : ℝ) : ℂ) := by
  rw [Real.fourier_eq]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have h1 : ∫ x : EuclideanSpace ℝ (Fin d),
        Real.fourierChar (-(inner ℝ x ξ)) • (anisotropicGaussian α k x : ℂ) =
      ∫ y : Fin d → ℝ, ∏ i : Fin d, (Real.fourierChar (-(y i * ξ i)) •
        (gaussian1D (((2 : ℝ) ^ k) ^ α i) (y i) : ℂ)) := by
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans
      (hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding _)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      anisotropicGaussian_def, Complex.ofReal_prod, Circle.smul_def, smul_eq_mul,
      Finset.prod_mul_distrib, MeasurableEquiv.toLp_symm_apply]
    congr 1; rw [← Finset.sum_neg_distrib, AddChar.map_sum_eq_prod, circle_coe_finset_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm]
  rw [h1, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun i u ↦ Real.fourierChar (-(u * ξ i)) • (gaussian1D (((2 : ℝ) ^ k) ^ α i) u : ℂ))]
  have hprod : ∏ i : Fin d, ∫ u : ℝ,
        Real.fourierChar (-(u * ξ i)) • (gaussian1D (((2 : ℝ) ^ k) ^ α i) u : ℂ) =
      ∏ i : Fin d, Complex.exp ((-Real.pi * (((2 : ℝ) ^ k) ^ α i * ξ i) ^ 2 : ℝ) : ℂ) :=
    Finset.prod_congr rfl fun i _ ↦ by
      have h2 := fourier_gaussian1D (rpow_zpow_two_pos k (α i)) (ξ i)
      rw [Real.fourier_eq] at h2; simpa [mul_comm] using h2
  rw [hprod, ← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum]

end AnisotropicGaussian

/-! ### 3. Anisotropic Gaussian Convolution Operator -/

section AnisotropicGaussianConv

/-- Convolution of a complex-valued function on `EuclideanSpace ℝ (Fin d)` with the anisotropic
Gaussian kernel `anisotropicGaussian α k`. -/
def anisotropicGaussianConv {d : ℕ} (α : Fin d → ℝ) (k : ℤ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ y : EuclideanSpace ℝ (Fin d), (anisotropicGaussian α k (x - y) : ℂ) * f y

theorem anisotropicGaussianConv_def {d : ℕ} (α : Fin d → ℝ) (k : ℤ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) : anisotropicGaussianConv α k f =
      fun x ↦ ∫ y : EuclideanSpace ℝ (Fin d), (anisotropicGaussian α k (x - y) : ℂ) * f y := by
  rfl

@[simp]
theorem anisotropicGaussianConv_apply {d : ℕ} (α : Fin d → ℝ) (k : ℤ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    anisotropicGaussianConv α k f x =
      ∫ y : EuclideanSpace ℝ (Fin d), (anisotropicGaussian α k (x - y) : ℂ) * f y := by rfl

private lemma stronglyMeasurable_anisotropicGaussianConv {d : ℕ} (α : Fin d → ℝ) (k : ℤ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : AEStronglyMeasurable f volume) :
    StronglyMeasurable (anisotropicGaussianConv α k f) := by
  rw [show anisotropicGaussianConv α k f =
        fun x ↦ ∫ y, (anisotropicGaussian α k (x - y) : ℂ) * hf.mk f y from funext fun x ↦ by
      rw [anisotropicGaussianConv_apply]
      exact integral_congr_ae (hf.ae_eq_mk.mono fun y hy ↦ by dsimp only; rw [hy])]
  exact (((Complex.continuous_ofReal.comp
    ((continuous_anisotropicGaussian α k).comp continuous_sub)).stronglyMeasurable).mul
    (hf.stronglyMeasurable_mk.comp_measurable measurable_snd)).integral_prod_right'

theorem aestronglyMeasurable_anisotropicGaussianConv {d : ℕ} (α : Fin d → ℝ) (k : ℤ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (anisotropicGaussianConv α k f) volume :=
  (stronglyMeasurable_anisotropicGaussianConv α k hf).aestronglyMeasurable

private lemma lintegral_anisotropicGaussian {d : ℕ} (α : Fin d → ℝ) (k : ℤ) :
    ∫⁻ u : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (anisotropicGaussian α k u) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_anisotropicGaussian α k)
    (Eventually.of_forall (anisotropicGaussian_nonneg α k)), integral_anisotropicGaussian,
    ENNReal.ofReal_one]

private lemma eNorm_ofReal_complex {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  change (‖(r : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal r
  rw [Complex.nnNorm_real, ← Real.eNorm_eq_ofReal hr]; rfl

private lemma eLpNorm_lintegral_anisotropicGaussian_le {d : ℕ} (α : Fin d → ℝ) (k : ℤ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg : AEMeasurable g volume) :
    eLpNorm (fun x ↦ ∫⁻ y, ENNReal.ofReal (anisotropicGaussian α k (x - y)) * g y) p volume ≤
      eLpNorm g p volume := by
  let g₀ := hg.mk g; have hg₀ : Measurable g₀ := hg.measurable_mk
  rw [show (fun x ↦ ∫⁻ y, ENNReal.ofReal (anisotropicGaussian α k (x - y)) * g y) =
        fun x ↦ ∫⁻ y, ENNReal.ofReal (anisotropicGaussian α k (x - y)) * g₀ y from funext fun x ↦
      lintegral_congr_ae (hg.ae_eq_mk.mono fun y hy ↦ by dsimp only; rw [hy]),
    eLpNorm_congr_ae hg.ae_eq_mk]
  have hF_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫⁻ y, ENNReal.ofReal (anisotropicGaussian α k (x - y)) * g₀ y) :=
    (((continuous_anisotropicGaussian α k).measurable.ennreal_ofReal.comp
      measurable_sub).mul (hg₀.comp measurable_snd)).lintegral_prod_right'
  by_cases hp_top : p = ∞
  · subst hp_top
    rw [eLpNorm_exponent_top hF_meas.aestronglyMeasurable,
      eLpNorm_exponent_top hg₀.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ ?_)
    calc ∫⁻ y, ENNReal.ofReal (anisotropicGaussian α k (x - y)) * g₀ y
        ≤ ∫⁻ y, ENNReal.ofReal (anisotropicGaussian α k (x - y)) * eLpNormEssSup g₀ volume :=
          lintegral_mono_ae ((ae_le_eLpNormEssSup (f := g₀) (μ := volume)).mono fun _ hy ↦
            mul_le_mul_of_nonneg_left hy zero_le)
      _ = (∫⁻ y, ENNReal.ofReal (anisotropicGaussian α k (x - y))) * eLpNormEssSup g₀ volume :=
          lintegral_mul_const'' _ (((continuous_anisotropicGaussian α k).comp
            (continuous_const.sub continuous_id)).measurable.ennreal_ofReal.aemeasurable)
      _ = eLpNormEssSup g₀ volume := by
          rw [lintegral_sub_left_eq_self (fun u ↦ ENNReal.ofReal (anisotropicGaussian α k u)) x,
            lintegral_anisotropicGaussian, one_mul]
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hr1 : 1 ≤ p.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp_top hp
    have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr1
    rw [TauCeti.eLpNorm_eq_lintegral_rpow hp0 hp_top hF_meas.aemeasurable,
      TauCeti.eLpNorm_eq_lintegral_rpow hp0 hp_top hg₀.aemeasurable]
    have hshift : ∀ x : EuclideanSpace ℝ (Fin d),
        ∫⁻ y, ENNReal.ofReal (anisotropicGaussian α k (x - y)) * g₀ y =
          ∫⁻ u, ENNReal.ofReal (anisotropicGaussian α k u) * g₀ (x - u) := fun x ↦ by
      simpa [sub_sub_cancel] using lintegral_sub_left_eq_self
        (fun u ↦ ENNReal.ofReal (anisotropicGaussian α k u) * g₀ (x - u)) x
    simp_rw [hshift]
    have hmeas_prod : AEMeasurable (Function.uncurry fun x u : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (anisotropicGaussian α k u) * g₀ (x - u)) (volume.prod volume) :=
      (((continuous_anisotropicGaussian α k).measurable.ennreal_ofReal.comp
        measurable_snd).mul (hg₀.comp measurable_sub)).aemeasurable
    calc (∫⁻ x, (∫⁻ u, ENNReal.ofReal (anisotropicGaussian α k u) * g₀ (x - u)) ^ p.toReal) ^
            (1 / p.toReal)
        ≤ ∫⁻ u, (∫⁻ x, (ENNReal.ofReal (anisotropicGaussian α k u) * g₀ (x - u)) ^ p.toReal) ^
            (1 / p.toReal) := TauCeti.lintegral_Lp_lintegral_le hmeas_prod hr1
      _ = ∫⁻ u, ENNReal.ofReal (anisotropicGaussian α k u) *
            (∫⁻ x, g₀ x ^ p.toReal) ^ (1 / p.toReal) := lintegral_congr fun u ↦ by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hr0.ne', ENNReal.rpow_one,
            lintegral_sub_right_eq_self (fun x ↦ g₀ x ^ p.toReal) u]
      _ = (∫⁻ x, g₀ x ^ p.toReal) ^ (1 / p.toReal) := by
          rw [lintegral_mul_const'' _
              (continuous_anisotropicGaussian α k).measurable.ennreal_ofReal.aemeasurable,
            lintegral_anisotropicGaussian, one_mul]

private lemma eNorm_anisotropicGaussianConv_le {d : ℕ} (α : Fin d → ℝ) (k : ℤ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖anisotropicGaussianConv α k f x‖ₑ ≤
      ∫⁻ y, ENNReal.ofReal (anisotropicGaussian α k (x - y)) * ‖f y‖ₑ := by
  rw [anisotropicGaussianConv_apply]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y ↦ ?_)
  rw [eNorm_mul, eNorm_ofReal_complex (anisotropicGaussian_nonneg α k (x - y))]

theorem eLpNorm_anisotropicGaussianConv_le {d : ℕ} (α : Fin d → ℝ) (k : ℤ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (anisotropicGaussianConv α k f) p volume ≤ eLpNorm f p volume :=
  (eLpNorm_mono_eNorm (aestronglyMeasurable_anisotropicGaussianConv α k hf)
    (eNorm_anisotropicGaussianConv_le α k f)).trans
    ((eLpNorm_lintegral_anisotropicGaussian_le α k hp hf.eNorm).trans_eq (eLpNorm_eNorm f hf))

theorem fourier_anisotropicGaussianConv {d : ℕ} (α : Fin d → ℝ) (k : ℤ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (anisotropicGaussianConv α k f) ξ =
      Complex.exp ((-Real.pi * ∑ i : Fin d, (((2 : ℝ) ^ k) ^ α i * ξ i) ^ 2 : ℝ) : ℂ) *
        𝓕 f ξ := by
  have hconv : anisotropicGaussianConv α k f =
      (fun y ↦ (anisotropicGaussian α k y : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] f :=
    funext fun x ↦ by
    simp only [anisotropicGaussianConv_apply, convolution, ContinuousLinearMap.mul_apply']
    simpa [sub_sub_cancel] using
      integral_sub_left_eq_self (fun t ↦ (anisotropicGaussian α k t : ℂ) * f (x - t)) volume x
  have h1 := Real.fourier_mul_convolution_eq
    (Complex.ofRealCLM.integrable_comp (integrable_anisotropicGaussian α k)) hf ξ
  rw [hconv]
  exact h1.trans (by rw [show (fun x ↦ Complex.ofRealCLM (anisotropicGaussian α k x)) =
    fun x ↦ (anisotropicGaussian α k x : ℂ) from rfl, fourier_anisotropicGaussian])

private lemma lintegral_mul_le_eLpNorm_mul_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {F G : α → ℝ≥0∞}
    (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) :
    ∫⁻ x, F x * G x ∂μ ≤ eLpNorm F p μ * eLpNorm G q μ := by
  have hen : ∀ a : ℝ≥0∞, ‖a‖ₑ = a := fun _ ↦ rfl
  by_cases hp_top : p = ∞
  · subst hp_top
    obtain rfl : q = 1 := by
      have h := ENNReal.holderConjugate_iff.mp hpq; simp only [ENNReal.inv_top, zero_add] at h
      rw [← inv_inv q, h, inv_one]
    rw [eLpNorm_exponent_top hF.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hG.aestronglyMeasurable]
    simp_rw [hen]; rw [← lintegral_const_mul'' _ hG]
    exact lintegral_mono_ae ((ae_le_eLpNormEssSup (f := F) (μ := μ)).mono fun _ hx ↦
      mul_le_mul_of_nonneg_right hx zero_le)
  · by_cases hq_top : q = ∞
    · subst hq_top
      obtain rfl : p = 1 := by
        have h := ENNReal.holderConjugate_iff.mp hpq; simp only [ENNReal.inv_top, add_zero] at h
        rw [← inv_inv p, h, inv_one]
      rw [eLpNorm_exponent_top hG.aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_eNorm hF.aestronglyMeasurable]
      simp_rw [hen]; rw [← lintegral_mul_const'' _ hF]
      exact lintegral_mono_ae ((ae_le_eLpNormEssSup (f := G) (μ := μ)).mono fun _ hx ↦
        mul_le_mul_of_nonneg_left hx zero_le)
    · rw [TauCeti.eLpNorm_eq_lintegral_rpow hpq.ne_zero hp_top hF,
        TauCeti.eLpNorm_eq_lintegral_rpow hpq.symm.ne_zero hq_top hG]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ
        (ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top) hF hG

theorem integral_mul_anisotropicGaussianConv {d : ℕ} (α : Fin d → ℝ) (k : ℤ)
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemLp f p volume) (hg : MemLp g q volume) :
    ∫ x : EuclideanSpace ℝ (Fin d), anisotropicGaussianConv α k f x * g x =
      ∫ x : EuclideanSpace ℝ (Fin d), f x * anisotropicGaussianConv α k g x := by
  have hint : Integrable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦
      (anisotropicGaussian α k (x - y) : ℂ) * f y * g x) (volume.prod volume) := by
    have hsm : AEStronglyMeasurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦
        (anisotropicGaussian α k (x - y) : ℂ) * f y * g x) (volume.prod volume) :=
      (((Complex.continuous_ofReal.comp
        ((continuous_anisotropicGaussian α k).comp continuous_sub)).aestronglyMeasurable).mul
        hf.aestronglyMeasurable.comp_snd).mul hg.aestronglyMeasurable.comp_fst
    refine ⟨hsm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hsm.eNorm]
    let F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun x ↦ ∫⁻ y, ENNReal.ofReal (anisotropicGaussian α k (x - y)) * ‖f y‖ₑ
    have hF_meas : AEMeasurable F volume :=
      ((((continuous_anisotropicGaussian α k).measurable.ennreal_ofReal.comp
        measurable_sub).aemeasurable).mul
          hf.aestronglyMeasurable.eNorm.comp_snd).lintegral_prod_right'
    have heq : ∫⁻ x, ∫⁻ y, ‖(anisotropicGaussian α k (x - y) : ℂ) * f y * g x‖ₑ =
        ∫⁻ x, F x * ‖g x‖ₑ := lintegral_congr fun x ↦ by
      simp_rw [eNorm_mul, eNorm_ofReal_complex (anisotropicGaussian_nonneg α k _)]
      rw [lintegral_mul_const' _ _ (by simp)]
    rw [show (∫⁻ x, ∫⁻ y, ‖Function.uncurry (fun x y ↦ (anisotropicGaussian α k (x - y) : ℂ) *
        f y * g x) (x, y)‖ₑ) = ∫⁻ x, F x * ‖g x‖ₑ from heq]
    have hhold : ∫⁻ x, F x * ‖g x‖ₑ ≤ eLpNorm F p volume * eLpNorm g q volume := by
      simpa [eLpNorm_eNorm g hg.aestronglyMeasurable] using
        lintegral_mul_le_eLpNorm_mul_eLpNorm hpq hF_meas hg.aestronglyMeasurable.eNorm
    have hFp : eLpNorm F p volume ≤ eLpNorm f p volume :=
      (eLpNorm_lintegral_anisotropicGaussian_le α k hpq.one_le
        hf.aestronglyMeasurable.eNorm).trans_eq (eLpNorm_eNorm f hf.aestronglyMeasurable)
    exact (hhold.trans (mul_le_mul_of_nonneg_right hFp zero_le)).trans_lt
      (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top)
  rw [show ∫ x, anisotropicGaussianConv α k f x * g x =
        ∫ x, ∫ y, (anisotropicGaussian α k (x - y) : ℂ) * f y * g x from
      integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [anisotropicGaussianConv_apply, integral_mul_const]),
    integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [anisotropicGaussianConv_apply, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [show x - y = -(y - x) by abel, anisotropicGaussian_neg]; ring)

end AnisotropicGaussianConv

/-! ### 4. Anisotropic Littlewood–Paley Difference Projections -/

section AnisotropicLP

/-- Anisotropic Littlewood–Paley difference projection
$P_j f = \Phi_j * f - \Phi_{j+1} * f$. -/
def anisotropicLP {d : ℕ} (α : Fin d → ℝ) (j : ℤ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  anisotropicGaussianConv α j f x - anisotropicGaussianConv α (j + 1) f x

theorem anisotropicLP_def {d : ℕ} (α : Fin d → ℝ) (j : ℤ) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    anisotropicLP α j f =
      fun x ↦ anisotropicGaussianConv α j f x - anisotropicGaussianConv α (j + 1) f x := by rfl

@[simp]
theorem anisotropicLP_apply {d : ℕ} (α : Fin d → ℝ) (j : ℤ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : anisotropicLP α j f x =
      anisotropicGaussianConv α j f x - anisotropicGaussianConv α (j + 1) f x := by rfl

theorem eLpNorm_anisotropicLP_le {d : ℕ} (α : Fin d → ℝ) (j : ℤ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (anisotropicLP α j f) p volume ≤ 2 * eLpNorm f p volume := by
  rw [anisotropicLP_def]
  calc eLpNorm (anisotropicGaussianConv α j f - anisotropicGaussianConv α (j + 1) f) p volume
      ≤ eLpNorm (anisotropicGaussianConv α j f) p volume +
          eLpNorm (anisotropicGaussianConv α (j + 1) f) p volume := eLpNorm_sub_le hp
    _ ≤ eLpNorm f p volume + eLpNorm f p volume :=
        add_le_add (eLpNorm_anisotropicGaussianConv_le α j hp hf)
          (eLpNorm_anisotropicGaussianConv_le α (j + 1) hp hf)
    _ = 2 * eLpNorm f p volume := (two_mul _).symm

theorem fourier_anisotropicLP {d : ℕ} (α : Fin d → ℝ) (j : ℤ) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f volume) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (anisotropicLP α j f) ξ =
      (Complex.exp ((-Real.pi * ∑ i : Fin d, (((2 : ℝ) ^ j) ^ α i * ξ i) ^ 2 : ℝ) : ℂ) -
        Complex.exp ((-Real.pi * ∑ i : Fin d, (((2 : ℝ) ^ (j + 1)) ^ α i * ξ i) ^ 2 : ℝ) : ℂ)) *
        𝓕 f ξ := by
  have hint : ∀ k : ℤ, Integrable (anisotropicGaussianConv α k f) volume := fun k ↦ by
    have hf1 : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf
    rw [← memLp_one_iff_integrable]
    exact (eLpNorm_anisotropicGaussianConv_le α k le_rfl hf1.aestronglyMeasurable).trans_lt
      hf1.eLpNorm_lt_top
  have hsub : 𝓕 (anisotropicLP α j f) ξ =
      𝓕 (anisotropicGaussianConv α j f) ξ - 𝓕 (anisotropicGaussianConv α (j + 1) f) ξ := by
    rw [anisotropicLP_def, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
    have hch : ∀ k : ℤ, Integrable (fun x ↦ Real.fourierChar (-(inner ℝ x ξ)) •
        anisotropicGaussianConv α k f x) volume := fun k ↦ (hint k).norm.mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).smul (hint k).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by simp)
    simpa [smul_sub] using integral_sub (hch j) (hch (j + 1))
  rw [hsub, fourier_anisotropicGaussianConv α j hf ξ,
    fourier_anisotropicGaussianConv α (j + 1) hf ξ, sub_mul]

theorem integral_mul_anisotropicLP {d : ℕ} (α : Fin d → ℝ) (j : ℤ) {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemLp f p volume) (hg : MemLp g q volume) :
    ∫ x : EuclideanSpace ℝ (Fin d), anisotropicLP α j f x * g x =
      ∫ x : EuclideanSpace ℝ (Fin d), f x * anisotropicLP α j g x := by
  have : p.HolderConjugate q := hpq
  have hconv_mem : ∀ (k : ℤ) {r : ℝ≥0∞}, 1 ≤ r → ∀ {h : EuclideanSpace ℝ (Fin d) → ℂ},
      MemLp h r volume → MemLp (anisotropicGaussianConv α k h) r volume := fun k _ hr _ hh ↦
    (eLpNorm_anisotropicGaussianConv_le α k hr hh.aestronglyMeasurable).trans_lt hh.eLpNorm_lt_top
  have hint_l : ∀ k : ℤ, Integrable (fun x ↦ anisotropicGaussianConv α k f x * g x) volume :=
    fun k ↦ (hconv_mem k hpq.one_le hf).integrable_mul hg
  have hint_r : ∀ k : ℤ, Integrable (fun x ↦ f x * anisotropicGaussianConv α k g x) volume :=
    fun k ↦ hf.integrable_mul (hconv_mem k hpq.symm.one_le hg)
  rw [show ∫ x, anisotropicLP α j f x * g x =
        (∫ x, anisotropicGaussianConv α j f x * g x) -
          (∫ x, anisotropicGaussianConv α (j + 1) f x * g x) by
        simpa [anisotropicLP_apply, sub_mul] using integral_sub (hint_l j) (hint_l (j + 1)),
      show ∫ x, f x * anisotropicLP α j g x =
        (∫ x, f x * anisotropicGaussianConv α j g x) -
          (∫ x, f x * anisotropicGaussianConv α (j + 1) g x) by
        simpa [anisotropicLP_apply, mul_sub] using integral_sub (hint_r j) (hint_r (j + 1)),
      integral_mul_anisotropicGaussianConv α j hpq hf hg,
      integral_mul_anisotropicGaussianConv α (j + 1) hpq hf hg]

end AnisotropicLP

/-! ### 5. Iterated 1D Maximal and Vector-Valued Gaussian Convolution Bounds -/

section IteratedMaximal

private def prodGaussianLint {d : ℕ} (t : Fin d → ℝ) (g : (Fin d → ℝ) → ℝ≥0∞)
    (x : Fin d → ℝ) : ℝ≥0∞ :=
  ∫⁻ y : Fin d → ℝ, (∏ i : Fin d, ENNReal.ofReal (gaussian1D (t i) (x i - y i))) * g y

/-- Tensor-product Gaussian convolution on `Fin d → ℝ` with coordinate scales `t : Fin d → ℝ`. -/
def prodGaussianConv {d : ℕ} (t : Fin d → ℝ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∫ y : Fin d → ℝ, ((∏ i : Fin d, gaussian1D (t i) (x i - y i) : ℝ) : ℂ) * f y

theorem prodGaussianConv_def {d : ℕ} (t : Fin d → ℝ) (f : (Fin d → ℝ) → ℂ) :
    prodGaussianConv t f =
      fun x ↦ ∫ y : Fin d → ℝ, ((∏ i : Fin d, gaussian1D (t i) (x i - y i) : ℝ) : ℂ) * f y := by
  rfl

@[simp]
theorem prodGaussianConv_apply {d : ℕ} (t : Fin d → ℝ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    prodGaussianConv t f x =
      ∫ y : Fin d → ℝ, ((∏ i : Fin d, gaussian1D (t i) (x i - y i) : ℝ) : ℂ) * f y := by rfl

private def iterCoordMax : ∀ d : ℕ, ((Fin d → ℝ) → ℝ≥0∞) → (Fin d → ℝ) → ℝ≥0∞
  | 0, g, x => g x
  | d + 1, g, x =>
      TauCeti.maximalFunction volume
        (fun u : ℝ ↦ iterCoordMax d (fun y ↦ g (Fin.cons (α := fun _ ↦ ℝ) u y)) (Fin.tail x)) (x 0)

private lemma maximalFunction_real_eq_iSup_rat {h : ℝ → ℝ≥0∞} (hh : Measurable h) (u : ℝ) :
    TauCeti.maximalFunction volume h u =
      ⨆ (q : ℚ) (_ : (0 : ℚ) < q), ⨍⁻ v in ball u (q : ℝ), h v ∂volume := by
  have hen : ∀ a : ℝ≥0∞, ‖a‖ₑ = a := fun _ ↦ rfl
  rw [TauCeti.maximalFunction_def]; simp_rw [hen]
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) (iSup₂_le fun q hq ↦
    le_iSup₂_of_le (q : ℝ) (by exact_mod_cast hq) le_rfl)
  choose q hq_lo hq_hi using fun n : ℕ ↦ exists_rat_btwn (max_lt
    (mul_lt_of_lt_one_right hr (show 1 - 1 / ((n : ℝ) + 2) < 1 by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith)) hr)
  let M : ℕ → ℚ := fun n ↦ (Finset.range (n + 1)).sup' (by simp) q
  have hM_pos : ∀ n, (0 : ℚ) < M n := fun n ↦
    (show (0 : ℚ) < q 0 by exact_mod_cast (le_max_right _ _).trans_lt (hq_lo 0)).trans_le
      (Finset.le_sup' q (by simp))
  have hM_hi : ∀ n, (M n : ℝ) < r := fun n ↦ by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' (by simp : (Finset.range (n + 1)).Nonempty) q
    dsimp only [M]; rw [hk]; exact hq_hi k
  have hM_union : ball u r = ⋃ n : ℕ, ball u (M n : ℝ) := by
    ext v; simp only [mem_ball, Real.dist_eq, mem_iUnion]
    refine ⟨fun hv ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans (hM_hi n)⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - |v - u|))
    have h1 : |v - u| < (q n : ℝ) := lt_trans (by
      have hdiv : r / ((n : ℝ) + 2) < r - |v - u| := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 := (div_lt_iff₀ (sub_pos.mpr hv)).mp hn; nlinarith
      linarith [show r * (1 - 1 / ((n : ℝ) + 2)) = r - r / ((n : ℝ) + 2) by ring])
      ((le_max_left _ _).trans_lt (hq_lo n))
    exact ⟨n, h1.trans_le (by
      exact_mod_cast Finset.le_sup' q (Finset.mem_range.mpr (Nat.lt_succ_self n)))⟩
  have hmon : Monotone (fun n : ℕ ↦ ball u (M n : ℝ)) := fun m n hmn ↦
    ball_subset_ball (by
      exact_mod_cast Finset.sup'_mono q (Finset.range_mono (Nat.succ_le_succ hmn)) _)
  have hsup_int : ∫⁻ v in ball u r, h v ∂volume =
      ⨆ n : ℕ, ∫⁻ v in ball u (M n : ℝ), h v ∂volume := by
    rw [hM_union, ← lintegral_indicator (MeasurableSet.iUnion fun _ ↦ measurableSet_ball),
      show (⋃ n : ℕ, ball u (M n : ℝ)).indicator h =
          fun v ↦ ⨆ n : ℕ, (ball u (M n : ℝ)).indicator h v from funext fun v ↦ by
        by_cases hv : v ∈ ⋃ n, ball u (M n : ℝ)
        · rw [Set.indicator_of_mem hv]
          refine le_antisymm ?_ (iSup_le fun n ↦ by
            by_cases hvn : v ∈ ball u (M n : ℝ) <;> simp [hvn])
          obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
          exact le_iSup_of_le n (by simp [Set.indicator_of_mem hn])
        · rw [Set.indicator_of_notMem hv]; symm
          exact iSup_eq_bot.mpr fun n ↦
            Set.indicator_of_notMem (fun hvn ↦ hv (Set.mem_iUnion.mpr ⟨n, hvn⟩)) _,
      lintegral_iSup (fun n ↦ hh.indicator measurableSet_ball)
        (fun _ _ hmn v ↦ Set.indicator_le_indicator_of_subset (hmon hmn) (fun _ ↦ zero_le) v)]
    exact iSup_congr fun n ↦ lintegral_indicator measurableSet_ball _
  rw [setLAverage_eq, hsup_int, div_eq_mul_inv, mul_comm, ENNReal.mul_iSup]
  refine iSup_le fun n ↦ ?_
  have hvol_le : (volume : Measure ℝ) (ball u (M n : ℝ)) ≤ (volume : Measure ℝ) (ball u r) :=
    measure_mono (ball_subset_ball (hM_hi n).le)
  calc ((volume : Measure ℝ) (ball u r))⁻¹ * ∫⁻ v in ball u (M n : ℝ), h v ∂volume
      ≤ ((volume : Measure ℝ) (ball u (M n : ℝ)))⁻¹ * ∫⁻ v in ball u (M n : ℝ), h v ∂volume := by
          gcongr
    _ = ⨍⁻ v in ball u (M n : ℝ), h v ∂volume := by rw [setLAverage_eq, div_eq_mul_inv, mul_comm]
    _ ≤ ⨆ (q' : ℚ) (_ : (0 : ℚ) < q'), ⨍⁻ v in ball u (q' : ℝ), h v ∂volume :=
        le_iSup₂_of_le (M n) (hM_pos n) le_rfl

private lemma measurable_slice_maximalFunction {Y : Type*} [MeasurableSpace Y]
    {H : ℝ × Y → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun p : ℝ × Y ↦ TauCeti.maximalFunction volume (fun v ↦ H (v, p.2)) p.1) := by
  rw [show (fun p : ℝ × Y ↦ TauCeti.maximalFunction volume (fun v ↦ H (v, p.2)) p.1) =
        fun p : ℝ × Y ↦ ⨆ (q : ℚ) (_ : (0 : ℚ) < q), (ENNReal.ofReal (2 * (q : ℝ)))⁻¹ *
          ∫⁻ v : ℝ, ({x : (ℝ × Y) × ℝ | |x.2 - x.1.1| < (q : ℝ)}.indicator
            (fun x ↦ H (x.2, x.1.2))) (p, v) ∂volume by
      ext ⟨u, y⟩; dsimp only
      rw [maximalFunction_real_eq_iSup_rat (h := fun v ↦ H (v, y))
        (hH.comp (measurable_id.prodMk measurable_const))]
      refine iSup_congr fun q ↦ iSup_congr fun _ ↦ ?_
      rw [setLAverage_eq, div_eq_mul_inv, mul_comm, Real.volume_ball]; congr 1
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun v ↦ ?_
      by_cases hv : |v - u| < (q : ℝ) <;> simp [Set.indicator, mem_ball, Real.dist_eq, hv]]
  refine Measurable.iSup fun q ↦ Measurable.iSup fun _ ↦ Measurable.const_mul ?_ _
  have hset : MeasurableSet {x : (ℝ × Y) × ℝ | |x.2 - x.1.1| < (q : ℝ)} :=
    measurableSet_lt (continuous_abs.measurable.comp
      (measurable_snd.sub (measurable_fst.comp measurable_fst))) measurable_const
  exact ((hH.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator
    hset).lintegral_prod_right'

private lemma measurable_iterCoordMax_param : ∀ {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {g : Z × (Fin d → ℝ) → ℝ≥0∞}, Measurable g →
    Measurable (fun p : Z × (Fin d → ℝ) ↦ iterCoordMax d (fun y ↦ g (p.1, y)) p.2)
  | 0, _, _, _, hg => hg
  | d + 1, Z, _, g, hg => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
      have hg' : Measurable (fun p : (Z × ℝ) × (Fin d → ℝ) ↦
          g (p.1.1, Fin.cons (α := fun _ ↦ ℝ) p.1.2 p.2)) :=
        hg.comp ((measurable_fst.comp measurable_fst).prodMk (by
          rw [show (fun p : (Z × ℝ) × (Fin d → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1.2 p.2) =
              fun p ↦ e.symm (p.1.2, p.2) from funext fun p ↦
            (MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1.2 p.2).symm]
          exact e.symm.measurable.comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
      have hH : Measurable (fun p : ℝ × (Z × (Fin d → ℝ)) ↦
          iterCoordMax d (fun y ↦ g (p.2.1, Fin.cons (α := fun _ ↦ ℝ) p.1 y)) p.2.2) :=
        (measurable_iterCoordMax_param (d := d) (Z := Z × ℝ) hg').comp
          (((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
            (measurable_snd.comp measurable_snd))
      rw [show (fun p : Z × (Fin (d + 1) → ℝ) ↦ iterCoordMax (d + 1) (fun y ↦ g (p.1, y)) p.2) =
          (fun q : ℝ × (Z × (Fin d → ℝ)) ↦ TauCeti.maximalFunction volume (fun v ↦
              iterCoordMax d (fun y ↦ g (q.2.1, Fin.cons (α := fun _ ↦ ℝ) v y)) q.2.2) q.1) ∘
          (fun p : Z × (Fin (d + 1) → ℝ) ↦ ((e p.2).1, (p.1, (e p.2).2))) from
        funext fun ⟨_, _⟩ ↦ by simp [iterCoordMax, e, MeasurableEquiv.piFinSuccAbove]]
      exact (measurable_slice_maximalFunction hH).comp
        ((measurable_fst.comp (e.measurable.comp measurable_snd)).prodMk
          (measurable_fst.prodMk (measurable_snd.comp (e.measurable.comp measurable_snd))))

private lemma measurable_iterCoordMax {d : ℕ} {g : (Fin d → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    Measurable (iterCoordMax d g) :=
  (measurable_iterCoordMax_param (d := d) (Z := PUnit.{1}) (g := fun p ↦ g p.2)
    (hg.comp measurable_snd)).comp ((measurable_const (a := PUnit.unit)).prodMk measurable_id)

private lemma measurable_ennreal_tsum {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x ↦ ∑' i, f i x) := by
  classical
  rw [show (fun x ↦ ∑' i, f i x) = fun x ↦ ⨆ s : Finset ι, ∑ i ∈ s, f i x from
    funext fun _ ↦ tsum_eq_iSup_sum]
  exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun i _ ↦ hf i

private lemma prodGaussianLint_le_iterCoordMax : ∀ {d : ℕ} {t : Fin d → ℝ} (_ : ∀ i, 0 < t i)
    {g : (Fin d → ℝ) → ℝ≥0∞} (_ : Measurable g) (x : Fin d → ℝ),
    prodGaussianLint t g x ≤ (10 : ℝ≥0∞) ^ d * iterCoordMax d g x
  | 0, _, _, g, _, x => by
      simp only [prodGaussianLint, Finset.univ_eq_empty, Finset.prod_empty, one_mul, pow_zero,
        iterCoordMax]
      have hvol : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
        change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) univ = 1
        rw [Measure.pi_univ]; simp
      rw [show (fun y : Fin 0 → ℝ ↦ g y) = fun _ ↦ g x from
          funext fun y ↦ congrArg g (Subsingleton.elim y x), lintegral_const, hvol, mul_one]
  | d + 1, t, ht, g, hg, x => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
      have hmeas_y : Measurable (fun y : Fin (d + 1) → ℝ ↦
          (∏ i : Fin (d + 1), ENNReal.ofReal (gaussian1D (t i) (x i - y i))) * g y) := by
        rw [show (fun y : Fin (d + 1) → ℝ ↦
            (∏ i : Fin (d + 1), ENNReal.ofReal (gaussian1D (t i) (x i - y i))) * g y) =
            fun y ↦ ENNReal.ofReal (∏ i : Fin (d + 1), gaussian1D (t i) (x i - y i)) * g y from
          funext fun y ↦ by rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussian1D_nonneg _ _]]
        exact (((continuous_pi_prod_gaussian t).comp
          (continuous_const.sub continuous_id)).measurable.ennreal_ofReal).mul hg
      rw [show prodGaussianLint t g x = ∫⁻ u : ℝ, ENNReal.ofReal (gaussian1D (t 0) (x 0 - u)) *
            prodGaussianLint (fun j ↦ t j.succ) (fun w ↦ g (Fin.cons (α := fun _ ↦ ℝ) u w))
              (Fin.tail x) by
        rw [prodGaussianLint, ← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding,
          Measure.volume_eq_prod]
        have hmeas_z : Measurable (fun a : ℝ × (Fin d → ℝ) ↦
            (∏ i : Fin (d + 1), ENNReal.ofReal (gaussian1D (t i) (x i - e.symm a i))) *
              g (e.symm a)) := hmeas_y.comp e.symm.measurable
        rw [lintegral_prod _ hmeas_z.aemeasurable]
        refine lintegral_congr fun u ↦ ?_
        rw [prodGaussianLint, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun w ↦ ?_
        dsimp only [e]
        rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons u w,
          Fin.prod_univ_succ, mul_assoc]; rfl]
      have hinner : ∀ u : ℝ,
          prodGaussianLint (fun j ↦ t j.succ) (fun w ↦ g (Fin.cons (α := fun _ ↦ ℝ) u w))
              (Fin.tail x) ≤
            (10 : ℝ≥0∞) ^ d * iterCoordMax d (fun w ↦ g (Fin.cons (α := fun _ ↦ ℝ) u w))
              (Fin.tail x) := fun u ↦
        prodGaussianLint_le_iterCoordMax (fun j ↦ ht j.succ) (by
          rw [show (fun w : Fin d → ℝ ↦ g (Fin.cons (α := fun _ ↦ ℝ) u w)) =
              fun w ↦ g (e.symm (u, w)) from funext fun w ↦ by
                rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]]
          exact hg.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
          (Fin.tail x)
      calc ∫⁻ u : ℝ, ENNReal.ofReal (gaussian1D (t 0) (x 0 - u)) *
              prodGaussianLint (fun j ↦ t j.succ) (fun w ↦ g (Fin.cons (α := fun _ ↦ ℝ) u w))
                (Fin.tail x)
          ≤ ∫⁻ u : ℝ, ENNReal.ofReal (gaussian1D (t 0) (x 0 - u)) *
              ((10 : ℝ≥0∞) ^ d * iterCoordMax d (fun w ↦ g (Fin.cons (α := fun _ ↦ ℝ) u w))
                (Fin.tail x)) :=
            lintegral_mono fun u ↦ mul_le_mul_of_nonneg_left (hinner u) zero_le
        _ = (10 : ℝ≥0∞) ^ d * ∫⁻ u : ℝ, ENNReal.ofReal (gaussian1D (t 0) (x 0 - u)) *
              iterCoordMax d (fun w ↦ g (Fin.cons (α := fun _ ↦ ℝ) u w)) (Fin.tail x) := by
            rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by simp))]
            exact lintegral_congr fun _ ↦ by ring
        _ ≤ (10 : ℝ≥0∞) ^ d * ((10 : ℝ≥0∞) * iterCoordMax (d + 1) g x) :=
            mul_le_mul_of_nonneg_left (lintegral_gaussian1D_le_ten_maximalFunction (ht 0) _ (x 0))
              zero_le
        _ = (10 : ℝ≥0∞) ^ (d + 1) * iterCoordMax (d + 1) g x := by rw [pow_succ, mul_assoc]

private lemma exists_lintegral_rpow_iterCoordMax_le : ∀ (d : ℕ) {p : ℝ}, 1 < p →
    ∃ C : ℝ≥0, ∀ (g : (Fin d → ℝ) → ℝ≥0∞), Measurable g →
      ∫⁻ x : Fin d → ℝ, iterCoordMax d g x ^ p ≤ (C : ℝ≥0∞) ^ p * ∫⁻ x : Fin d → ℝ, g x ^ p
  | 0, _, _ => ⟨1, fun _ _ ↦ by simp [iterCoordMax]⟩
  | d + 1, p, hp => by
      have hp0 : 0 < p := zero_lt_one.trans hp
      obtain ⟨Cd, hCd⟩ := exists_lintegral_rpow_iterCoordMax_le d hp
      let K₁ : ℝ≥0∞ := TauCeti.maximalFunctionConst (finrank ℝ ℝ) p
      let C₁ : ℝ≥0 := (K₁ ^ (1 / p)).toNNReal
      have hC₁_pow : (C₁ : ℝ≥0∞) ^ p = K₁ := by
        rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity)
          (TauCeti.maximalFunctionConst_ne_top _ _)), ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      refine ⟨C₁ * Cd, fun g hg ↦ ?_⟩
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
      have hcons_meas : Measurable (fun q : ℝ × (Fin d → ℝ) ↦
          g (Fin.cons (α := fun _ ↦ ℝ) q.1 q.2)) := by
        rw [show (fun q : ℝ × (Fin d → ℝ) ↦ g (Fin.cons (α := fun _ ↦ ℝ) q.1 q.2)) =
            fun q ↦ g (e.symm q) from funext fun ⟨u, w⟩ ↦ by
              rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]]
        exact hg.comp e.symm.measurable
      have hiter_meas := measurable_iterCoordMax_param hcons_meas
      rw [show ∫⁻ x : Fin (d + 1) → ℝ, iterCoordMax (d + 1) g x ^ p =
            ∫⁻ w : Fin d → ℝ, ∫⁻ u : ℝ, TauCeti.maximalFunction volume
              (fun v : ℝ ↦ iterCoordMax d (fun y ↦ g (Fin.cons (α := fun _ ↦ ℝ) v y)) w) u ^ p by
          rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding, Measure.volume_eq_prod,
            lintegral_prod_symm
              (f := fun z : ℝ × (Fin d → ℝ) ↦ iterCoordMax (d + 1) g (e.symm z) ^ p)
              (((measurable_iterCoordMax hg).pow_const p).comp e.symm.measurable).aemeasurable]
          exact lintegral_congr fun w ↦ lintegral_congr fun u ↦ by
            dsimp only [e]; rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons u w]
            simp [iterCoordMax],
        show ∫⁻ x : Fin (d + 1) → ℝ, g x ^ p =
            ∫⁻ u : ℝ, ∫⁻ w : Fin d → ℝ, g (Fin.cons (α := fun _ ↦ ℝ) u w) ^ p by
          rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding, Measure.volume_eq_prod,
            lintegral_prod (f := fun z : ℝ × (Fin d → ℝ) ↦ g (e.symm z) ^ p)
              ((hg.pow_const p).comp e.symm.measurable).aemeasurable]
          exact lintegral_congr fun u ↦ lintegral_congr fun w ↦ by
            rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]]
      calc ∫⁻ w : Fin d → ℝ, ∫⁻ u : ℝ, TauCeti.maximalFunction volume
              (fun v : ℝ ↦ iterCoordMax d (fun y ↦ g (Fin.cons (α := fun _ ↦ ℝ) v y)) w) u ^ p
          ≤ ∫⁻ w : Fin d → ℝ, K₁ * ∫⁻ u : ℝ,
              iterCoordMax d (fun y ↦ g (Fin.cons (α := fun _ ↦ ℝ) u y)) w ^ p :=
            lintegral_mono fun w ↦ TauCeti.lintegral_rpow_maximalFunction_le (volume : Measure ℝ)
              (hiter_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable hp
        _ = K₁ * ∫⁻ u : ℝ, ∫⁻ w : Fin d → ℝ,
              iterCoordMax d (fun y ↦ g (Fin.cons (α := fun _ ↦ ℝ) u y)) w ^ p := by
            rw [lintegral_const_mul' _ _ (TauCeti.maximalFunctionConst_ne_top _ _)]; congr 1
            exact lintegral_lintegral_swap
              (f := fun (w : Fin d → ℝ) (u : ℝ) ↦
                iterCoordMax d (fun y ↦ g (Fin.cons (α := fun _ ↦ ℝ) u y)) w ^ p)
              ((hiter_meas.pow_const p).comp measurable_swap).aemeasurable
        _ ≤ K₁ * ∫⁻ u : ℝ, (Cd : ℝ≥0∞) ^ p *
              ∫⁻ w : Fin d → ℝ, g (Fin.cons (α := fun _ ↦ ℝ) u w) ^ p :=
            mul_le_mul_of_nonneg_left (lintegral_mono fun u ↦
              hCd _ (hcons_meas.comp (measurable_const.prodMk measurable_id))) zero_le
        _ = ((C₁ * Cd : ℝ≥0) : ℝ≥0∞) ^ p *
              ∫⁻ u : ℝ, ∫⁻ w : Fin d → ℝ, g (Fin.cons (α := fun _ ↦ ℝ) u w) ^ p := by
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top),
              ← mul_assoc, ENNReal.coe_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hC₁_pow]

/-- **Maximal $L^p$ bound for anisotropic Gaussian convolutions** ($1 < p < \infty$). -/
theorem exists_eLpNorm_sup_anisotropicGaussianConv_le {d : ℕ} {α : Fin d → ℝ}
    (_hα : ∀ i, 0 < α i) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, AEStronglyMeasurable f volume →
      eLpNorm (fun x ↦ ⨆ k : ℤ, ‖anisotropicGaussianConv α k f x‖ₑ) (ENNReal.ofReal p) volume ≤
        (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  obtain ⟨Cd, hCd⟩ := exists_lintegral_rpow_iterCoordMax_le d hp
  refine ⟨10 ^ d * Cd, fun f hf ↦ ?_⟩
  let f₀ := hf.mk f; let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let g : (Fin d → ℝ) → ℝ≥0∞ := fun y ↦ ‖f₀ (e.symm y)‖ₑ
  have hg : Measurable g := hf.stronglyMeasurable_mk.eNorm.comp e.symm.measurable
  have hsup_meas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ⨆ k : ℤ, ‖anisotropicGaussianConv α k f x‖ₑ) volume :=
    (Measurable.iSup fun k ↦ (stronglyMeasurable_anisotropicGaussianConv α k hf).eNorm).aemeasurable
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      (⨆ k : ℤ, ‖anisotropicGaussianConv α k f x‖ₑ) ≤ (10 : ℝ≥0∞) ^ d * iterCoordMax d g (e x) :=
    fun x ↦ iSup_le fun k ↦ by
      rw [show anisotropicGaussianConv α k f x = anisotropicGaussianConv α k f₀ x by
        rw [anisotropicGaussianConv_apply, anisotropicGaussianConv_apply]
        exact integral_congr_ae (hf.ae_eq_mk.mono fun _ hy ↦ by dsimp only; rw [hy])]
      refine (eNorm_anisotropicGaussianConv_le α k f₀ x).trans ?_
      rw [show ∫⁻ y : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (anisotropicGaussian α k (x - y)) * ‖f₀ y‖ₑ =
          prodGaussianLint (fun i ↦ ((2 : ℝ) ^ k) ^ α i) g (e x) by
        rw [prodGaussianLint, ← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
        refine lintegral_congr fun _ ↦ ?_
        simp only [anisotropicGaussian_def, g]
        rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ gaussian1D_nonneg _ _]; rfl]
      exact prodGaussianLint_le_iterCoordMax (fun i ↦ rpow_zpow_two_pos k (α i)) hg (e x)
  rw [TauCeti.eLpNorm_eq_lintegral_rpow hp_ne0 ENNReal.ofReal_ne_top hsup_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp0.le]
  have hint_le : ∫⁻ x : EuclideanSpace ℝ (Fin d),
        (⨆ k : ℤ, ‖anisotropicGaussianConv α k f x‖ₑ) ^ p ≤
      ((10 ^ d * Cd : ℝ≥0) : ℝ≥0∞) ^ p * ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖f x‖ₑ ^ p :=
    calc ∫⁻ x, (⨆ k : ℤ, ‖anisotropicGaussianConv α k f x‖ₑ) ^ p
        ≤ ∫⁻ x, ((10 : ℝ≥0∞) ^ d * iterCoordMax d g (e x)) ^ p :=
          lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hpt x) hp0.le
      _ = ((10 : ℝ≥0∞) ^ d) ^ p * ∫⁻ y : Fin d → ℝ, iterCoordMax d g y ^ p := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          rw [lintegral_const_mul' _ _
                (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.pow_ne_top (by simp))),
            hmp.lintegral_comp_emb e.measurableEmbedding (fun y ↦ iterCoordMax d g y ^ p)]
      _ ≤ ((10 : ℝ≥0∞) ^ d) ^ p * ((Cd : ℝ≥0∞) ^ p * ∫⁻ y : Fin d → ℝ, g y ^ p) :=
          mul_le_mul_of_nonneg_left (hCd g hg) zero_le
      _ = ((10 ^ d * Cd : ℝ≥0) : ℝ≥0∞) ^ p * ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖f x‖ₑ ^ p := by
          rw [← hmp.lintegral_comp_emb e.measurableEmbedding (fun y ↦ g y ^ p), ← mul_assoc,
            ENNReal.coe_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          simp only [ENNReal.coe_pow, ENNReal.coe_ofNat]; congr 1
          exact lintegral_congr_ae
            (hf.ae_eq_mk.mono fun _ hx ↦ by dsimp only [g, f₀, e]; rw [hx]; rfl)
  calc (∫⁻ x, (⨆ k : ℤ, ‖anisotropicGaussianConv α k f x‖ₑ) ^ p) ^ (1 / p)
      ≤ (((10 ^ d * Cd : ℝ≥0) : ℝ≥0∞) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint_le (by positivity)
    _ = ((10 ^ d * Cd : ℝ≥0) : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

private lemma exists_lintegral_rpow_tsum_iterCoordMax_le_of_lt {ι : Type*} [Countable ι] :
    ∀ (d : ℕ) {r p : ℝ}, 1 < r → r < p →
      ∃ C : ℝ≥0, ∀ (g : ι → (Fin d → ℝ) → ℝ≥0∞), (∀ i, Measurable (g i)) →
        ∫⁻ x : Fin d → ℝ, (∑' i, iterCoordMax d (g i) x ^ r) ^ (p / r) ≤
          (C : ℝ≥0∞) ^ p * ∫⁻ x : Fin d → ℝ, (∑' i, g i x ^ r) ^ (p / r)
  | 0, _, _, _, _ => ⟨1, fun _ _ ↦ by simp [iterCoordMax]⟩
  | d + 1, r, p, hr, hrp => by
      have hp0 : 0 < p := zero_lt_one.trans (hr.trans hrp)
      have hr0 : 0 < r := zero_lt_one.trans hr
      obtain ⟨Cd, hCd⟩ := exists_lintegral_rpow_tsum_iterCoordMax_le_of_lt (ι := ι) d hr hrp
      let K₁ : ℝ≥0∞ := (ENNReal.ofReal (2 * r * 2 ^ (r - 1) / (r - 1)) * 5 ^ finrank ℝ ℝ *
        (ENNReal.ofReal (2 * (p / (p - r)) * 2 ^ (p / (p - r) - 1) / (p / (p - r) - 1)) *
          4 ^ finrank ℝ ℝ) ^ ((p - r) / p)) ^ (p / r)
      have hK₁_ne : K₁ ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity)
          (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (by simp)))
            (ENNReal.rpow_ne_top_of_nonneg (div_nonneg (sub_nonneg.mpr hrp.le) hp0.le)
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (by simp)))))
      let C₁ : ℝ≥0 := (K₁ ^ (1 / p)).toNNReal
      have hC₁_pow : (C₁ : ℝ≥0∞) ^ p = K₁ := by
        rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₁_ne),
          ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      refine ⟨C₁ * Cd, fun g hg ↦ ?_⟩
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
      have hcons_meas : ∀ i, Measurable (fun q : ℝ × (Fin d → ℝ) ↦
          g i (Fin.cons (α := fun _ ↦ ℝ) q.1 q.2)) := fun i ↦ by
        rw [show (fun q : ℝ × (Fin d → ℝ) ↦ g i (Fin.cons (α := fun _ ↦ ℝ) q.1 q.2)) =
            fun q ↦ g i (e.symm q) from funext fun ⟨u, w⟩ ↦ by
              rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]]
        exact (hg i).comp e.symm.measurable
      have hiter_meas : ∀ i, Measurable (fun q : ℝ × (Fin d → ℝ) ↦
          iterCoordMax d (fun y ↦ g i (Fin.cons (α := fun _ ↦ ℝ) q.1 y)) q.2) :=
        fun i ↦ measurable_iterCoordMax_param (hcons_meas i)
      have hsum_iter_meas : Measurable (fun q : ℝ × (Fin d → ℝ) ↦
          (∑' i, iterCoordMax d (fun y ↦ g i (Fin.cons (α := fun _ ↦ ℝ) q.1 y)) q.2 ^ r) ^
            (p / r)) :=
        (measurable_ennreal_tsum fun i ↦ (hiter_meas i).pow_const r).pow_const (p / r)
      have hlhs : ∫⁻ x : Fin (d + 1) → ℝ, (∑' i, iterCoordMax (d + 1) (g i) x ^ r) ^ (p / r) =
          ∫⁻ w : Fin d → ℝ, ∫⁻ u : ℝ, (∑' i, TauCeti.maximalFunction volume
            (fun v : ℝ ↦ iterCoordMax d (fun y ↦ g i (Fin.cons (α := fun _ ↦ ℝ) v y)) w) u ^ r) ^
              (p / r) := by
        have hm : Measurable (fun x : Fin (d + 1) → ℝ ↦
            (∑' i, iterCoordMax (d + 1) (g i) x ^ r) ^ (p / r)) :=
          (measurable_ennreal_tsum fun i ↦ (measurable_iterCoordMax (hg i)).pow_const r).pow_const _
        rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding, Measure.volume_eq_prod,
          lintegral_prod_symm (f := fun z : ℝ × (Fin d → ℝ) ↦
            (∑' i, iterCoordMax (d + 1) (g i) (e.symm z) ^ r) ^ (p / r))
            (hm.comp e.symm.measurable).aemeasurable]
        exact lintegral_congr fun w ↦ lintegral_congr fun u ↦ by
          dsimp only [e]; rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons u w]
          simp [iterCoordMax]
      have hrhs : ∫⁻ x : Fin (d + 1) → ℝ, (∑' i, g i x ^ r) ^ (p / r) =
          ∫⁻ u : ℝ, ∫⁻ w : Fin d → ℝ,
            (∑' i, g i (Fin.cons (α := fun _ ↦ ℝ) u w) ^ r) ^ (p / r) := by
        have hm : Measurable (fun x : Fin (d + 1) → ℝ ↦ (∑' i, g i x ^ r) ^ (p / r)) :=
          (measurable_ennreal_tsum fun i ↦ (hg i).pow_const r).pow_const _
        rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding, Measure.volume_eq_prod,
          lintegral_prod (f := fun z : ℝ × (Fin d → ℝ) ↦ (∑' i, g i (e.symm z) ^ r) ^ (p / r))
            (hm.comp e.symm.measurable).aemeasurable]
        exact lintegral_congr fun u ↦ lintegral_congr fun w ↦ by
          rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
      rw [hlhs, hrhs]
      calc ∫⁻ w : Fin d → ℝ, ∫⁻ u : ℝ, (∑' i, TauCeti.maximalFunction volume
              (fun v : ℝ ↦ iterCoordMax d (fun y ↦ g i (Fin.cons (α := fun _ ↦ ℝ) v y)) w) u ^ r) ^
              (p / r)
          ≤ ∫⁻ w : Fin d → ℝ, K₁ * ∫⁻ u : ℝ,
              (∑' i, iterCoordMax d (fun y ↦ g i (Fin.cons (α := fun _ ↦ ℝ) u y)) w ^ r) ^
                (p / r) :=
            lintegral_mono fun w ↦ TauCeti.lintegral_rpow_tsum_maximalFunction_rpow_le
              (volume : Measure ℝ) (fun i ↦
                ((hiter_meas i).comp (measurable_id.prodMk measurable_const)).aemeasurable) hr hrp
        _ = K₁ * ∫⁻ u : ℝ, ∫⁻ w : Fin d → ℝ,
              (∑' i, iterCoordMax d (fun y ↦ g i (Fin.cons (α := fun _ ↦ ℝ) u y)) w ^ r) ^
                (p / r) := by
            rw [lintegral_const_mul' _ _ hK₁_ne]
            congr 1
            exact lintegral_lintegral_swap
              (f := fun (w : Fin d → ℝ) (u : ℝ) ↦
                (∑' i, iterCoordMax d (fun y ↦ g i (Fin.cons (α := fun _ ↦ ℝ) u y)) w ^ r) ^
                  (p / r))
              (hsum_iter_meas.comp measurable_swap).aemeasurable
        _ ≤ K₁ * ∫⁻ u : ℝ, (Cd : ℝ≥0∞) ^ p * ∫⁻ w : Fin d → ℝ,
              (∑' i, g i (Fin.cons (α := fun _ ↦ ℝ) u w) ^ r) ^ (p / r) :=
            mul_le_mul_of_nonneg_left (lintegral_mono fun u ↦
              hCd _ fun i ↦ (hcons_meas i).comp (measurable_const.prodMk measurable_id)) zero_le
        _ = ((C₁ * Cd : ℝ≥0) : ℝ≥0∞) ^ p * ∫⁻ u : ℝ, ∫⁻ w : Fin d → ℝ,
              (∑' i, g i (Fin.cons (α := fun _ ↦ ℝ) u w) ^ r) ^ (p / r) := by
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top),
              ← mul_assoc, ENNReal.coe_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hC₁_pow]

private lemma eNorm_rpow_half_sum_sq {ι : Type*} (F : Finset ι) (v : ι → ℂ) :
    ‖(∑ k ∈ F, ‖v k‖ ^ 2) ^ (1 / 2 : ℝ)‖ₑ = (∑ k ∈ F, ‖v k‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hnn : 0 ≤ ∑ k ∈ F, ‖v k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hnn _),
    ← ENNReal.ofReal_rpow_of_nonneg hnn (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
  congr 1; change ENNReal.ofReal (‖v k‖₊ : ℝ) = (‖v k‖₊ : ℝ≥0∞); exact ENNReal.ofReal_coe_nnreal

/-- Strong measurability of the tensor-product Gaussian convolution `prodGaussianConv t f`. -/
theorem stronglyMeasurable_prodGaussianConv {d : ℕ} (t : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℂ} (hf : AEStronglyMeasurable f volume) :
    StronglyMeasurable (prodGaussianConv t f) := by
  have heq : prodGaussianConv t f =
      fun x ↦ ∫ y, ((∏ i : Fin d, gaussian1D (t i) (x i - y i) : ℝ) : ℂ) * hf.mk f y :=
    funext fun x ↦ by
      rw [prodGaussianConv_apply]
      exact integral_congr_ae (hf.ae_eq_mk.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [heq]
  exact (((Complex.continuous_ofReal.comp
    ((continuous_pi_prod_gaussian t).comp continuous_sub)).stronglyMeasurable).mul
    (hf.stronglyMeasurable_mk.comp_measurable measurable_snd)).integral_prod_right'

private lemma anisotropicGaussianConv_log_eq_prodGaussianConv {d : ℕ} {t : Fin d → ℝ}
    (ht : ∀ i, 0 < t i) (h : (Fin d → ℝ) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    anisotropicGaussianConv (fun i ↦ Real.log (t i) / Real.log 2) 1
        (h ∘ (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) x =
      prodGaussianConv t h ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hscale : ∀ i, ((2 : ℝ) ^ (1 : ℤ)) ^ (Real.log (t i) / Real.log 2) = t i := fun i ↦ by
    rw [zpow_one, Real.rpow_def_of_pos two_pos,
      mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log (ht i)]
  rw [anisotropicGaussianConv_apply, prodGaussianConv_apply]
  refine (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)).trans
    (hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding _)
  simp only [anisotropicGaussian_def, hscale]; rfl

private lemma eLpNorm_prodGaussianConv_le {d : ℕ} {t : Fin d → ℝ} (ht : ∀ i, 0 < t i)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : (Fin d → ℝ) → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (prodGaussianConv t f) p volume ≤ eLpNorm f p volume := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have h1 := eLpNorm_anisotropicGaussianConv_le (fun i ↦ Real.log (t i) / Real.log 2) 1 hp
    (hf.comp_measurePreserving hmp)
  rw [show anisotropicGaussianConv (fun i ↦ Real.log (t i) / Real.log 2) 1
        (f ∘ (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) =
      prodGaussianConv t f ∘ (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm from
        funext (anisotropicGaussianConv_log_eq_prodGaussianConv ht f),
    eLpNorm_comp_measurePreserving (stronglyMeasurable_prodGaussianConv t hf).aestronglyMeasurable
      hmp, eLpNorm_comp_measurePreserving hf hmp] at h1
  exact h1

private lemma integral_inner_prodGaussianConv {d : ℕ} {t : Fin d → ℝ} (ht : ∀ i, 0 < t i)
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {f g : (Fin d → ℝ) → ℂ}
    (hf : MemLp f p volume) (hg : MemLp g q volume) :
    ∫ x : Fin d → ℝ, inner ℂ (prodGaussianConv t f x) (g x) =
      ∫ x : Fin d → ℝ, inner ℂ (f x) (prodGaussianConv t g x) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let α : Fin d → ℝ := fun i ↦ Real.log (t i) / Real.log 2
  have hstar_f : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ star (f (e x))) p volume :=
    (hf.comp_measurePreserving hmp).mono
      (continuous_star.comp_aestronglyMeasurable
        (hf.comp_measurePreserving hmp).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by dsimp only [e]; simp)
  have hmul := integral_mul_anisotropicGaussianConv α 1 hpq hstar_f (hg.comp_measurePreserving hmp)
  have hstar_conv : ∀ x : EuclideanSpace ℝ (Fin d),
      anisotropicGaussianConv α 1 (fun y ↦ star (f (e y))) x =
        star (prodGaussianConv t f (e x)) := fun x ↦ by
    rw [show (fun y ↦ star (f (e y))) = (fun y ↦ star (f y)) ∘ e from rfl,
      anisotropicGaussianConv_log_eq_prodGaussianConv ht, prodGaussianConv_apply,
      prodGaussianConv_apply, Complex.star_def, ← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [e]; simp)
  have hlhs : ∫ x : EuclideanSpace ℝ (Fin d),
        anisotropicGaussianConv α 1 (fun y ↦ star (f (e y))) x * (g ∘ e) x =
      ∫ y : Fin d → ℝ, inner ℂ (prodGaussianConv t f y) (g y) :=
    (integral_congr_ae (Eventually.of_forall fun x ↦ by
      rw [hstar_conv x]; dsimp only [e]; simp [mul_comm])).trans
      (hmp.integral_comp e.measurableEmbedding _)
  have hrhs : ∫ x : EuclideanSpace ℝ (Fin d),
        star (f (e x)) * anisotropicGaussianConv α 1 (g ∘ e) x =
      ∫ y : Fin d → ℝ, inner ℂ (f y) (prodGaussianConv t g y) :=
    (integral_congr_ae (Eventually.of_forall fun x ↦ by
      rw [anisotropicGaussianConv_log_eq_prodGaussianConv ht g x]
      dsimp only [e]; simp [mul_comm])).trans (hmp.integral_comp e.measurableEmbedding _)
  rw [← hlhs, ← hrhs]; exact hmul

private lemma aestronglyMeasurable_rpow_half_sum_sq {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (F : Finset ι) {f : ι → α → ℂ} (hf : ∀ k ∈ F, AEStronglyMeasurable (f k) μ) :
    AEStronglyMeasurable (fun x ↦ (∑ k ∈ F, ‖f k x‖ ^ 2) ^ (1 / 2 : ℝ)) μ :=
  ((Finset.aemeasurable_fun_sum F fun k hk ↦
    (hf k hk).norm.aemeasurable.pow_const 2).pow_const (1 / 2 : ℝ)).aestronglyMeasurable

private lemma lintegral_finset_sum_ae_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma exists_eLpNorm_sq_prodGaussianConv_le_of_two_lt (d : ℕ) {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ (F : Finset ℤ) (t : ℤ → Fin d → ℝ), (∀ k ∈ F, ∀ i, 0 < t k i) →
      ∀ (f : ℤ → (Fin d → ℝ) → ℂ), (∀ k ∈ F, AEStronglyMeasurable (f k) volume) →
        eLpNorm (fun x ↦ (∑ k ∈ F, ‖prodGaussianConv (t k) (f k) x‖ ^ 2) ^ (1 / 2 : ℝ))
          (ENNReal.ofReal p) volume ≤
          (C : ℝ≥0∞) * eLpNorm (fun x ↦ (∑ k ∈ F, ‖f k x‖ ^ 2) ^ (1 / 2 : ℝ))
            (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  obtain ⟨Cd, hCd⟩ := exists_lintegral_rpow_tsum_iterCoordMax_le_of_lt (ι := ℤ) d one_lt_two hp
  refine ⟨10 ^ d * Cd, fun F t ht f hf ↦ ?_⟩
  let g : ℤ → (Fin d → ℝ) → ℝ≥0∞ := fun k y ↦ if hk : k ∈ F then ‖(hf k hk).mk (f k) y‖ₑ else 0
  have hg : ∀ k, Measurable (g k) := fun k ↦ by
    dsimp [g]; split_ifs with hk; · exact (hf k hk).stronglyMeasurable_mk.eNorm
    · exact measurable_const
  have hpt : ∀ x : Fin d → ℝ,
      (∑ k ∈ F, ‖prodGaussianConv (t k) (f k) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        (10 : ℝ≥0∞) ^ d * (∑' k : ℤ, iterCoordMax d (g k) x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := fun x ↦ by
    have hterm : ∀ k ∈ F, ‖prodGaussianConv (t k) (f k) x‖ₑ ≤
        (10 : ℝ≥0∞) ^ d * iterCoordMax d (g k) x := fun k hk ↦ by
      rw [show prodGaussianConv (t k) (f k) x = prodGaussianConv (t k) ((hf k hk).mk (f k)) x by
        rw [prodGaussianConv_apply, prodGaussianConv_apply]
        exact integral_congr_ae ((hf k hk).ae_eq_mk.mono fun y hy ↦ by dsimp only; rw [hy]),
        prodGaussianConv_apply]
      refine ((eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y ↦ by
        simp only [g, hk, ↓reduceDIte]
        rw [eNorm_mul, eNorm_ofReal_complex (Finset.prod_nonneg fun i _ ↦ gaussian1D_nonneg _ _),
          ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussian1D_nonneg _ _])).trans
        (prodGaussianLint_le_iterCoordMax (ht k hk) (hg k) x)
    calc (∑ k ∈ F, ‖prodGaussianConv (t k) (f k) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (∑ k ∈ F, ((10 : ℝ≥0∞) ^ d * iterCoordMax d (g k) x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (Finset.sum_le_sum fun k hk ↦
            ENNReal.rpow_le_rpow (hterm k hk) (by norm_num)) (by positivity)
      _ = (10 : ℝ≥0∞) ^ d * (∑ k ∈ F, iterCoordMax d (g k) x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
          rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
      _ ≤ (10 : ℝ≥0∞) ^ d * (∑' k : ℤ, iterCoordMax d (g k) x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (ENNReal.rpow_le_rpow (sum_le_tsum F) (by positivity)) zero_le
  have hae_rhs : ∀ᵐ x : Fin d → ℝ, (∑' k : ℤ, g k x ^ (2 : ℝ)) = ∑ k ∈ F, ‖f k x‖ₑ ^ (2 : ℝ) := by
    filter_upwards [(ae_ball_iff (Set.to_countable (F : Set ℤ))).mpr
      fun k hk ↦ (hf k hk).ae_eq_mk] with x hx
    rw [tsum_eq_sum (s := F) fun k hk ↦ by simp [g, hk, ENNReal.zero_rpow_of_pos two_pos]]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [g, hk, hx k hk]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        (aestronglyMeasurable_rpow_half_sum_sq F (f := fun k ↦ prodGaussianConv (t k) (f k))
          fun k hk ↦ (stronglyMeasurable_prodGaussianConv (t k) (hf k hk)).aestronglyMeasurable),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        (aestronglyMeasurable_rpow_half_sum_sq F hf), ENNReal.toReal_ofReal hp0.le]
  simp_rw [eNorm_rpow_half_sum_sq]
  have hint_le : ∫⁻ x : Fin d → ℝ,
        ((∑ k ∈ F, ‖prodGaussianConv (t k) (f k) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p ≤
      ((10 ^ d * Cd : ℝ≥0) : ℝ≥0∞) ^ p *
        ∫⁻ x : Fin d → ℝ, ((∑ k ∈ F, ‖f k x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p :=
    calc ∫⁻ x, ((∑ k ∈ F, ‖prodGaussianConv (t k) (f k) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p
        ≤ ∫⁻ x, ((10 : ℝ≥0∞) ^ d *
            (∑' k : ℤ, iterCoordMax d (g k) x ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p :=
          lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hpt x) hp0.le
      _ = ((10 : ℝ≥0∞) ^ d) ^ p * ∫⁻ x, (∑' k : ℤ, iterCoordMax d (g k) x ^ (2 : ℝ)) ^ (p / 2) := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
            show (1 / 2 : ℝ) * p = p / 2 by ring]
          rw [lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.pow_ne_top (by simp)))]
      _ ≤ ((10 : ℝ≥0∞) ^ d) ^ p *
            ((Cd : ℝ≥0∞) ^ p * ∫⁻ x : Fin d → ℝ, (∑' k : ℤ, g k x ^ (2 : ℝ)) ^ (p / 2)) :=
          mul_le_mul_of_nonneg_left (hCd g hg) zero_le
      _ = ((10 ^ d * Cd : ℝ≥0) : ℝ≥0∞) ^ p *
            ∫⁻ x : Fin d → ℝ, ((∑ k ∈ F, ‖f k x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p := by
          rw [← mul_assoc, ENNReal.coe_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          simp only [ENNReal.coe_pow, ENNReal.coe_ofNat]; congr 1
          exact lintegral_congr_ae (hae_rhs.mono fun x hx ↦ by
            dsimp only; rw [hx, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * p = p / 2 by ring])
  calc (∫⁻ x, ((∑ k ∈ F, ‖prodGaussianConv (t k) (f k) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p) ^ (1 / p)
      ≤ (((10 ^ d * Cd : ℝ≥0) : ℝ≥0∞) ^ p *
          ∫⁻ x, ((∑ k ∈ F, ‖f k x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint_le (by positivity)
    _ = ((10 ^ d * Cd : ℝ≥0) : ℝ≥0∞) *
          (∫⁻ x, ((∑ k ∈ F, ‖f k x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- **Vector-valued $\ell^2$ $L^p$ bound for tensor-product Gaussian convolutions**
($1 < p < \infty$). -/
theorem exists_eLpNorm_sq_prodGaussianConv_le (d : ℕ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ (F : Finset ℤ) (t : ℤ → Fin d → ℝ), (∀ k ∈ F, ∀ i, 0 < t k i) →
      ∀ (f : ℤ → (Fin d → ℝ) → ℂ), (∀ k ∈ F, AEStronglyMeasurable (f k) volume) →
        eLpNorm (fun x ↦ (∑ k ∈ F, ‖prodGaussianConv (t k) (f k) x‖ ^ 2) ^ (1 / 2 : ℝ))
          (ENNReal.ofReal p) volume ≤
          (C : ℝ≥0∞) * eLpNorm (fun x ↦ (∑ k ∈ F, ‖f k x‖ ^ 2) ^ (1 / 2 : ℝ))
            (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  rcases lt_trichotomy p 2 with hp_lt | rfl | hp_gt
  · let q : ℝ := p / (p - 1)
    have hpq_r : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
    have hq_gt : 2 < q := by dsimp [q]; rw [lt_div_iff₀ (sub_pos.mpr hp)]; linarith
    have hpq : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := by
      rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hp0,
        ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_add (by positivity)
        (by positivity), hpq_r.inv_add_inv_eq_one, ENNReal.ofReal_one]
    have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := hpq
    obtain ⟨Cq, hCq⟩ := exists_eLpNorm_sq_prodGaussianConv_le_of_two_lt d hq_gt
    refine ⟨max Cq 1, fun F t ht f hf ↦ ?_⟩
    by_cases htop : eLpNorm (fun x ↦ (∑ k ∈ F, ‖f k x‖ ^ 2) ^ (1 / 2 : ℝ))
        (ENNReal.ofReal p) volume = ∞
    · rw [htop, ENNReal.mul_top
        (by exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_max_right Cq 1)).ne')]
      exact le_top
    · let H := EuclideanSpace ℂ F
      let h : (Fin d → ℝ) → H :=
        fun x ↦ ∑ k : F, prodGaussianConv (t k.1) (f k.1) x • EuclideanSpace.single k (1 : ℂ)
      let fvec : (Fin d → ℝ) → H := fun x ↦ ∑ k : F, f k.1 x • EuclideanSpace.single k (1 : ℂ)
      have hh_sm : AEStronglyMeasurable h volume :=
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun (k : F) _ ↦
          AEStronglyMeasurable.smul_const
            (stronglyMeasurable_prodGaussianConv (t k.1) (hf k.1 k.2)).aestronglyMeasurable _
      have hfvec_sm : AEStronglyMeasurable fvec volume :=
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun (k : F) _ ↦ (hf k.1 k.2).smul_const _
      have hcoord : ∀ (v : F → ℂ) (j : F),
          (∑ k : F, v k • EuclideanSpace.single k (1 : ℂ)) j = v j := fun _ _ ↦ by
        simp [Pi.single_apply]
      have hnorm_vec : ∀ (v : ℤ → ℂ),
          ‖∑ k : F, v k.1 • EuclideanSpace.single k (1 : ℂ)‖ = (∑ k ∈ F, ‖v k‖ ^ 2) ^ (1 / 2 : ℝ) :=
        fun v ↦ by
          rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
          simp_rw [hcoord (fun k : F ↦ v k.1)]
          congr 1; exact Finset.sum_attach F fun k ↦ ‖v k‖ ^ 2
      have hf_mem : ∀ k ∈ F, MemLp (f k) (ENNReal.ofReal p) volume := fun k hk ↦ by
        have hle : eLpNorm (f k) (ENNReal.ofReal p) volume ≤
            eLpNorm (fun x ↦ (∑ j ∈ F, ‖f j x‖ ^ 2) ^ (1 / 2 : ℝ)) (ENNReal.ofReal p) volume :=
          eLpNorm_mono_real (hf k hk) fun x ↦ by
            rw [← Real.sqrt_eq_rpow]
            exact Real.le_sqrt_of_sq_le
              (Finset.single_le_sum (f := fun j ↦ ‖f j x‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hk)
        exact hle.trans_lt (lt_top_iff_ne_top.mpr htop)
      rw [(eLpNorm_congr_ae (Eventually.of_forall fun x ↦
            (hnorm_vec (fun k ↦ prodGaussianConv (t k) (f k) x)).symm)).trans
              (eLpNorm_norm h hh_sm),
        (eLpNorm_congr_ae (Eventually.of_forall fun x ↦
            (hnorm_vec (fun k ↦ f k x)).symm)).trans (eLpNorm_norm fvec hfvec_sm)]
      refine hh_sm.eLpNorm_le_of_forall_enorm_integral_inner_simpleFunc_le (𝕜 := ℂ)
        (q' := ENNReal.ofReal q) ENNReal.ofReal_ne_top fun g hg_int ↦ ?_
      have hg_mem : MemLp g (ENNReal.ofReal q) volume :=
        (SimpleFunc.memLp_iff_integrable (ENNReal.ofReal_pos.mpr (by linarith)).ne'
          ENNReal.ofReal_ne_top).mpr hg_int
      have hgk_mem : ∀ k : F, MemLp (fun x ↦ g x k) (ENNReal.ofReal q) volume := fun k ↦
        hg_mem.mono ((EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable
          hg_mem.aestronglyMeasurable) (Eventually.of_forall fun x ↦ PiLp.norm_apply_le (g x) k)
      let gext : ℤ → (Fin d → ℝ) → ℂ := fun k x ↦ if hk : k ∈ F then g x ⟨k, hk⟩ else 0
      let Tg : (Fin d → ℝ) → H :=
        fun x ↦ ∑ k : F, prodGaussianConv (t k.1) (fun y ↦ g y k) x • EuclideanSpace.single k 1
      have hTg_sm : AEStronglyMeasurable Tg volume :=
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun (k : F) _ ↦
          (stronglyMeasurable_prodGaussianConv (t k.1)
            (hgk_mem k).aestronglyMeasurable).aestronglyMeasurable.smul_const _
      have hint_sum : ∀ {s : Finset F} {u : F → (Fin d → ℝ) → ℂ},
          (∀ k ∈ s, Integrable (u k) volume) →
          Integrable (fun x ↦ ∑ k ∈ s, u k x) volume ∧
            ∫ x, ∑ k ∈ s, u k x = ∑ k ∈ s, ∫ x, u k x := by
        intro s u; induction s using Finset.induction_on with
        | empty => intro _; exact ⟨by simp, by simp⟩
        | insert a s ha ih =>
          intro hu
          obtain ⟨hi, he⟩ := ih fun k hk ↦ hu k (Finset.mem_insert_of_mem hk)
          have ha' := hu a (Finset.mem_insert_self a s)
          refine ⟨by simpa [Finset.sum_insert ha, Pi.add_def] using ha'.add hi, ?_⟩
          simp_rw [Finset.sum_insert ha]; rw [integral_add ha' hi, he]
      have hinner_single : ∀ (k : F) (v : H), inner ℂ (EuclideanSpace.single k (1 : ℂ)) v = v k :=
        fun k v ↦ by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply]
      have hinner_int : ∀ {u v : (Fin d → ℝ) → ℂ},
          MemLp u (ENNReal.ofReal p) volume → MemLp v (ENNReal.ofReal q) volume →
          Integrable (fun x ↦ inner ℂ (u x) (v x)) volume := fun {u v} hu hv ↦ by
        simpa [RCLike.inner_apply, Pi.mul_def] using hv.integrable_mul (hu.mono
          (continuous_star.comp_aestronglyMeasurable hu.aestronglyMeasurable)
          (Eventually.of_forall fun _ ↦ by simp))
      have hinner_eq : ∫ x : Fin d → ℝ, inner ℂ (h x) (g x) =
          ∫ x : Fin d → ℝ, inner ℂ (fvec x) (Tg x) := by
        have h1 : ∀ k : F, Integrable (fun x ↦
            inner ℂ (prodGaussianConv (t k.1) (f k.1) x) (g x k)) volume := fun k ↦
          hinner_int ((eLpNorm_prodGaussianConv_le (ht k.1 k.2)
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le)
            (hf k.1 k.2)).trans_lt (hf_mem k.1 k.2).eLpNorm_lt_top) (hgk_mem k)
        have h2 : ∀ k : F, Integrable (fun x ↦ inner ℂ (f k.1 x)
            (prodGaussianConv (t k.1) (fun y ↦ g y k) x)) volume := fun k ↦
          hinner_int (hf_mem k.1 k.2) ((eLpNorm_prodGaussianConv_le (ht k.1 k.2)
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
            (hgk_mem k).aestronglyMeasurable).trans_lt (hgk_mem k).eLpNorm_lt_top)
        rw [show ∫ x : Fin d → ℝ, inner ℂ (h x) (g x) =
              ∑ k : F, ∫ x : Fin d → ℝ, inner ℂ (prodGaussianConv (t k.1) (f k.1) x) (g x k) by
            rw [← (hint_sum fun k _ ↦ h1 k).2]
            exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
              simp [h, sum_inner, inner_smul_left, hinner_single, mul_comm]),
          show ∫ x : Fin d → ℝ, inner ℂ (fvec x) (Tg x) = ∑ k : F, ∫ x : Fin d → ℝ,
              inner ℂ (f k.1 x) (prodGaussianConv (t k.1) (fun y ↦ g y k) x) by
            rw [← (hint_sum fun k _ ↦ h2 k).2]
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            simp only [fvec, sum_inner, inner_smul_left, hinner_single]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [show (Tg x).ofLp k = prodGaussianConv (t k.1) (fun y ↦ g y k) x from hcoord _ k,
              RCLike.inner_apply, mul_comm]]
        exact Finset.sum_congr rfl fun k _ ↦
          integral_inner_prodGaussianConv (ht k.1 k.2) hpq (hf_mem k.1 k.2) (hgk_mem k)
      rw [hinner_eq]
      have hTg_bd : eLpNorm Tg (ENNReal.ofReal q) volume ≤
          (Cq : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) volume := by
        have hnorm_Tg : ∀ x, ‖Tg x‖ =
            (∑ k ∈ F, ‖prodGaussianConv (t k) (gext k) x‖ ^ 2) ^ (1 / 2 : ℝ) := fun x ↦ by
          rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]; dsimp only [Tg]
          simp_rw [hcoord (fun k : F ↦ prodGaussianConv (t k.1) (fun y ↦ g y k) x)]
          congr 1; rw [← Finset.sum_attach F fun k ↦ ‖prodGaussianConv (t k) (gext k) x‖ ^ 2]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show gext k.1 = fun y ↦ g y k from funext fun y ↦ by simp [gext, k.2]]
        have hnorm_g : ∀ x, ‖g x‖ = (∑ k ∈ F, ‖gext k x‖ ^ 2) ^ (1 / 2 : ℝ) := fun x ↦ by
          rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
          congr 1; rw [← Finset.sum_attach F fun k ↦ ‖gext k x‖ ^ 2]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [gext, k.2]
        rw [← eLpNorm_norm Tg hTg_sm, eLpNorm_congr_ae (Eventually.of_forall hnorm_Tg),
          ← eLpNorm_norm g hg_mem.aestronglyMeasurable,
          eLpNorm_congr_ae (Eventually.of_forall hnorm_g)]
        exact hCq F t ht gext fun k hk ↦ by
          simpa [gext, hk] using (hgk_mem ⟨k, hk⟩).aestronglyMeasurable
      calc ‖∫ x : Fin d → ℝ, inner ℂ (fvec x) (Tg x)‖ₑ
          ≤ eLpNorm fvec (ENNReal.ofReal p) volume * eLpNorm Tg (ENNReal.ofReal q) volume :=
            TauCeti.enorm_integral_inner_le
        _ ≤ eLpNorm fvec (ENNReal.ofReal p) volume *
              (((max Cq 1 : ℝ≥0) : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) volume) :=
            mul_le_mul_of_nonneg_left (hTg_bd.trans (mul_le_mul_of_nonneg_right
              (ENNReal.coe_le_coe.mpr (le_max_left Cq 1)) zero_le)) zero_le
        _ = (((max Cq 1 : ℝ≥0) : ℝ≥0∞) * eLpNorm fvec (ENNReal.ofReal p) volume) *
              eLpNorm g (ENNReal.ofReal q) volume := by ring
  · refine ⟨1, fun F t ht f hf ↦ ?_⟩
    simp only [ENNReal.coe_one, one_mul]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
          (aestronglyMeasurable_rpow_half_sum_sq F (f := fun k ↦ prodGaussianConv (t k) (f k))
            fun k hk ↦ (stronglyMeasurable_prodGaussianConv (t k) (hf k hk)).aestronglyMeasurable),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
          (aestronglyMeasurable_rpow_half_sum_sq F hf), ENNReal.toReal_ofReal (by norm_num)]
    simp_rw [eNorm_rpow_half_sum_sq, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [lintegral_finset_sum_ae_aux F fun k hk ↦
          ((stronglyMeasurable_prodGaussianConv (t k) (hf k hk)).eNorm.pow_const _).aemeasurable,
        lintegral_finset_sum_ae_aux F fun k hk ↦ (hf k hk).eNorm.pow_const _]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have h2 := eLpNorm_prodGaussianConv_le (ht k hk) (p := ENNReal.ofReal 2)
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)) (hf k hk)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
          (stronglyMeasurable_prodGaussianConv (t k) (hf k hk)).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top (hf k hk),
        ENNReal.toReal_ofReal (by norm_num)] at h2
    have hpow := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  · exact exists_eLpNorm_sq_prodGaussianConv_le_of_two_lt d hp_gt

/-- **Vector-valued $\ell^2$ $L^p$ bound for anisotropic Gaussian convolutions**:
for $1 < p < \infty$,
$\|(\sum_{k \in F} |\Phi_k * f_k|^2)^{1/2}\|_{L^p} \le
  C \|(\sum_{k \in F} |f_k|^2)^{1/2}\|_{L^p}$. -/
theorem exists_eLpNorm_sq_anisotropicGaussianConv_le {d : ℕ} {α : Fin d → ℝ}
    (_hα : ∀ i, 0 < α i) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ (F : Finset ℤ) (f : ℤ → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ k ∈ F, AEStronglyMeasurable (f k) volume) →
      eLpNorm (fun x ↦ (∑ k ∈ F, ‖anisotropicGaussianConv α k (f k) x‖ ^ 2) ^ (1 / 2 : ℝ))
        (ENNReal.ofReal p) volume ≤
        (C : ℝ≥0∞) * eLpNorm (fun x ↦ (∑ k ∈ F, ‖f k x‖ ^ 2) ^ (1 / 2 : ℝ))
          (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_sq_prodGaussianConv_le d hp
  refine ⟨C, fun F f hf ↦ ?_⟩
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let t : ℤ → Fin d → ℝ := fun k i ↦ ((2 : ℝ) ^ k) ^ α i
  let f' : ℤ → (Fin d → ℝ) → ℂ := fun k y ↦ f k (e.symm y)
  have hf' : ∀ k ∈ F, AEStronglyMeasurable (f' k) volume := fun k hk ↦
    (hf k hk).comp_measurePreserving hmp.symm
  have hconv_eq : ∀ (k : ℤ) (x : EuclideanSpace ℝ (Fin d)),
      anisotropicGaussianConv α k (f k) x = prodGaussianConv (t k) (f' k) (e x) := fun k x ↦ by
    rw [anisotropicGaussianConv_apply, prodGaussianConv_apply]
    refine (integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)).trans
      (hmp.integral_comp e.measurableEmbedding _)
    simp only [anisotropicGaussian_def, t, f', e]; rfl
  rw [show (fun x ↦ (∑ k ∈ F, ‖anisotropicGaussianConv α k (f k) x‖ ^ 2) ^ (1 / 2 : ℝ)) =
        (fun y ↦ (∑ k ∈ F, ‖prodGaussianConv (t k) (f' k) y‖ ^ 2) ^ (1 / 2 : ℝ)) ∘ e from
      funext fun x ↦ by simp_rw [Function.comp_apply, hconv_eq],
    eLpNorm_comp_measurePreserving (aestronglyMeasurable_rpow_half_sum_sq F
      (f := fun k ↦ prodGaussianConv (t k) (f' k)) fun k hk ↦
        (stronglyMeasurable_prodGaussianConv (t k) (hf' k hk)).aestronglyMeasurable) hmp,
    show (fun x ↦ (∑ k ∈ F, ‖f k x‖ ^ 2) ^ (1 / 2 : ℝ)) =
        (fun y ↦ (∑ k ∈ F, ‖f' k y‖ ^ 2) ^ (1 / 2 : ℝ)) ∘ e from funext fun _ ↦ by simp [f'],
    eLpNorm_comp_measurePreserving (aestronglyMeasurable_rpow_half_sum_sq F hf') hmp]
  exact hC F t (fun k _ i ↦ rpow_zpow_two_pos k (α i)) f' hf'

end IteratedMaximal

end PaperLib.MeasureTheory

end
