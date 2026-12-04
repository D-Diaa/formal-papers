module

public import PaperLib.Analysis.PositiveDefinite.MercerInterpolation
public import PaperLib.Analysis.ReproducingKernel.ProductKernel
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
import PaperLib.Analysis.SpecialFunctions.Mehler
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Gaussian Mercer Spectral Expansions via Mehler's Formula

This module constructs explicit 1D and `d`-dimensional Mercer spectral expansions
(`RKHS.MercerExpansion`) for the Gaussian radial basis kernel `RKHS.gaussianKernel σ` with
respect to centered isotropic Gaussian measures via Mehler's bilinear Hermite formula.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace lp ENNReal NNReal Topology

namespace RKHS

/-- Canonical `Fact` instance witnessing positive semidefiniteness of `toOpKernel (gaussianKernel)`
on any real inner product space `E`. -/
instance instFactPosSemidefToOpKernelGaussianKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : ℝ) :
    Fact (toOpKernel (gaussianKernel (E := E) σ)).PosSemidef :=
  ⟨(isPsdKernel_gaussianKernel σ).posSemidef_toOpKernel⟩

/-! ### Section 1: Spectral parameters and 1D Mehler diagonalization -/

section SpectralParameters

/-- Gaussian measure precision parameter `a = 1 / (4 * τ ^ 2)`. -/
def gaussianMercerA (τ : ℝ) : ℝ := 1 / (4 * τ ^ 2)

@[simp] theorem gaussianMercerA_def (τ : ℝ) : gaussianMercerA τ = 1 / (4 * τ ^ 2) := by
  unfold gaussianMercerA; rfl

/-- Gaussian kernel exponent parameter `b = 1 / σ ^ 2`. -/
def gaussianMercerB (σ : ℝ) : ℝ := 1 / σ ^ 2

@[simp] theorem gaussianMercerB_def (σ : ℝ) : gaussianMercerB σ = 1 / σ ^ 2 := by
  unfold gaussianMercerB; rfl

/-- Mehler spectral scaling parameter `c = √(a ^ 2 + 2 * a * b)`. -/
def gaussianMercerC (σ τ : ℝ) : ℝ :=
  Real.sqrt (gaussianMercerA τ ^ 2 + 2 * gaussianMercerA τ * gaussianMercerB σ)

@[simp] theorem gaussianMercerC_def (σ τ : ℝ) : gaussianMercerC σ τ =
    Real.sqrt (gaussianMercerA τ ^ 2 + 2 * gaussianMercerA τ * gaussianMercerB σ) := by
  unfold gaussianMercerC; rfl

/-- Mehler contraction ratio `w = b / (a + b + c)`. -/
def gaussianMercerW (σ τ : ℝ) : ℝ :=
  gaussianMercerB σ / (gaussianMercerA τ + gaussianMercerB σ + gaussianMercerC σ τ)

@[simp] theorem gaussianMercerW_def (σ τ : ℝ) : gaussianMercerW σ τ =
    gaussianMercerB σ / (gaussianMercerA τ + gaussianMercerB σ + gaussianMercerC σ τ) := by
  unfold gaussianMercerW; rfl

theorem gaussianMercerA_pos {τ : ℝ} (hτ : 0 < τ) : 0 < gaussianMercerA τ := by
  rw [gaussianMercerA_def]; positivity

theorem gaussianMercerB_pos {σ : ℝ} (hσ : 0 < σ) : 0 < gaussianMercerB σ := by
  rw [gaussianMercerB_def]; positivity

theorem gaussianMercerC_pos {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) : 0 < gaussianMercerC σ τ := by
  have ha := gaussianMercerA_pos hτ; have hb := gaussianMercerB_pos hσ
  rw [gaussianMercerC_def]; exact Real.sqrt_pos.2 (by positivity)

theorem gaussianMercerC_sq {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) : gaussianMercerC σ τ ^ 2 =
    gaussianMercerA τ ^ 2 + 2 * gaussianMercerA τ * gaussianMercerB σ := by
  have ha := gaussianMercerA_pos hτ; have hb := gaussianMercerB_pos hσ
  rw [gaussianMercerC_def]; exact Real.sq_sqrt (by positivity)

theorem gaussianMercerW_pos {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) : 0 < gaussianMercerW σ τ := by
  have ha := gaussianMercerA_pos hτ; have hb := gaussianMercerB_pos hσ
  have hc := gaussianMercerC_pos hσ hτ; rw [gaussianMercerW_def]; positivity

theorem gaussianMercerW_lt_one {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) : gaussianMercerW σ τ < 1 := by
  have ha := gaussianMercerA_pos hτ; have hb := gaussianMercerB_pos hσ
  have hc := gaussianMercerC_pos hσ hτ; rw [gaussianMercerW_def, div_lt_one (by positivity)]
  linarith

private lemma gaussianMercer_sum_sq {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    (gaussianMercerA τ + gaussianMercerC σ τ) ^ 2 =
      2 * gaussianMercerA τ * (gaussianMercerA τ + gaussianMercerB σ + gaussianMercerC σ τ) := by
  linear_combination gaussianMercerC_sq hσ hτ

theorem gaussianMercerW_eq_sub_div_add {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    gaussianMercerW σ τ =
      (gaussianMercerC σ τ - gaussianMercerA τ) / (gaussianMercerC σ τ + gaussianMercerA τ) := by
  have ha := gaussianMercerA_pos hτ; have hb := gaussianMercerB_pos hσ
  have hc := gaussianMercerC_pos hσ hτ
  let a := gaussianMercerA τ; let b := gaussianMercerB σ; let c := gaussianMercerC σ τ
  have h0 : (c + a) * (b * (c + a) - (c - a) * (a + b + c)) = 0 := by
    calc _ = b * (a + c) ^ 2 - (c ^ 2 - a ^ 2) * (a + b + c) := by ring
      _ = b * (2 * a * (a + b + c)) - (2 * a * b) * (a + b + c) := by
          rw [gaussianMercer_sum_sq hσ hτ,
            show c ^ 2 - a ^ 2 = 2 * a * b by linear_combination gaussianMercerC_sq hσ hτ]
      _ = 0 := by ring
  rw [gaussianMercerW_def, div_eq_div_iff (by positivity) (by positivity)]
  linarith [(mul_eq_zero.1 h0).resolve_left (by positivity)]

theorem one_sub_div_one_add_mul_gaussianMercerC {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    (1 - gaussianMercerW σ τ) / (1 + gaussianMercerW σ τ) * gaussianMercerC σ τ =
      gaussianMercerA τ := by
  have ha := gaussianMercerA_pos hτ; have hc := gaussianMercerC_pos hσ hτ
  rw [gaussianMercerW_eq_sub_div_add hσ hτ,
    show 1 - (gaussianMercerC σ τ - gaussianMercerA τ) /
      (gaussianMercerC σ τ + gaussianMercerA τ) =
      2 * gaussianMercerA τ / (gaussianMercerC σ τ + gaussianMercerA τ) by field_simp; ring,
    show 1 + (gaussianMercerC σ τ - gaussianMercerA τ) /
      (gaussianMercerC σ τ + gaussianMercerA τ) =
      2 * gaussianMercerC σ τ / (gaussianMercerC σ τ + gaussianMercerA τ) by field_simp; ring]
  field_simp [(by positivity : gaussianMercerC σ τ + gaussianMercerA τ ≠ 0), hc.ne']

private lemma one_sub_gaussianMercerW_sq_aux {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    1 - gaussianMercerW σ τ ^ 2 = 4 * gaussianMercerA τ * gaussianMercerC σ τ /
      (gaussianMercerC σ τ + gaussianMercerA τ) ^ 2 := by
  have ha := gaussianMercerA_pos hτ; have hc := gaussianMercerC_pos hσ hτ
  rw [gaussianMercerW_eq_sub_div_add hσ hτ]; field_simp; ring

theorem gaussianMercerW_mul_two_mul_c_div_one_sub_sq {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    gaussianMercerW σ τ * (2 * gaussianMercerC σ τ) / (1 - gaussianMercerW σ τ ^ 2) =
      gaussianMercerB σ := by
  have ha := gaussianMercerA_pos hτ; have hc := gaussianMercerC_pos hσ hτ
  rw [one_sub_gaussianMercerW_sq_aux hσ hτ, gaussianMercerW_eq_sub_div_add hσ hτ]
  rw [show (gaussianMercerC σ τ - gaussianMercerA τ) / (gaussianMercerC σ τ + gaussianMercerA τ) *
      (2 * gaussianMercerC σ τ) / (4 * gaussianMercerA τ * gaussianMercerC σ τ /
        (gaussianMercerC σ τ + gaussianMercerA τ) ^ 2) =
      (gaussianMercerC σ τ ^ 2 - gaussianMercerA τ ^ 2) / (2 * gaussianMercerA τ) by
        field_simp [ha.ne', hc.ne']; ring, div_eq_iff (by positivity)]
  linear_combination gaussianMercerC_sq hσ hτ

theorem sqrt_two_mul_a_div_abc_eq {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    Real.sqrt (2 * gaussianMercerA τ /
        (gaussianMercerA τ + gaussianMercerB σ + gaussianMercerC σ τ)) =
      Real.sqrt (2 * gaussianMercerA τ / gaussianMercerC σ τ) *
        Real.sqrt ((1 - gaussianMercerW σ τ ^ 2) / 2) := by
  have ha := gaussianMercerA_pos hτ; have hb := gaussianMercerB_pos hσ
  have hc := gaussianMercerC_pos hσ hτ
  have h1w2 : 1 - gaussianMercerW σ τ ^ 2 = 2 * gaussianMercerC σ τ /
      (gaussianMercerA τ + gaussianMercerB σ + gaussianMercerC σ τ) := by
    rw [one_sub_gaussianMercerW_sq_aux hσ hτ, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -2 * gaussianMercerC σ τ * gaussianMercer_sum_sq hσ hτ
  rw [h1w2, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hc.ne']

theorem eigval_zero_mul_normalization_eq {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    Real.sqrt (2 * gaussianMercerA τ /
        (gaussianMercerA τ + gaussianMercerB σ + gaussianMercerC σ τ)) *
        (Real.pi / (2 * gaussianMercerA τ)) ^ (1 / 2 : ℝ) *
        (2 * gaussianMercerC σ τ) ^ (1 / 2 : ℝ) =
      Real.sqrt (Real.pi * (1 - gaussianMercerW σ τ ^ 2)) := by
  have ha := gaussianMercerA_pos hτ; have hc := gaussianMercerC_pos hσ hτ
  have hw0 := gaussianMercerW_pos hσ hτ; have hw1 := gaussianMercerW_lt_one hσ hτ
  have h1w2 : 0 ≤ 1 - gaussianMercerW σ τ ^ 2 := by nlinarith
  rw [sqrt_two_mul_a_div_abc_eq hσ hτ, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity)]
  congr 1; field_simp [ha.ne', hc.ne']

end SpectralParameters

section OneDimMercer

/-- 1D Gaussian Mercer eigenvalue `λ_n = √(2a / (a + b + c)) * w ^ n`. -/
def gaussianMercerEigval1D (σ τ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 * gaussianMercerA τ /
      (gaussianMercerA τ + gaussianMercerB σ + gaussianMercerC σ τ)) * gaussianMercerW σ τ ^ n

@[simp] theorem gaussianMercerEigval1D_def (σ τ : ℝ) (n : ℕ) : gaussianMercerEigval1D σ τ n =
    Real.sqrt (2 * gaussianMercerA τ /
      (gaussianMercerA τ + gaussianMercerB σ + gaussianMercerC σ τ)) * gaussianMercerW σ τ ^ n := by
  unfold gaussianMercerEigval1D; rfl

/-- 1D Gaussian Mercer eigenfunction
`φ_n(x) = (π / (2a))^(1/4) * (2c)^(1/4) * exp(a x²) * ψ_n(√(2c) x)`. -/
def gaussianMercerEigfun1D (σ τ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (Real.pi / (2 * gaussianMercerA τ)) ^ (1 / 4 : ℝ) * (2 * gaussianMercerC σ τ) ^ (1 / 4 : ℝ) *
    Real.exp (gaussianMercerA τ * x ^ 2) *
    TauCeti.hermiteFunction n (Real.sqrt (2 * gaussianMercerC σ τ) * x)

@[simp] theorem gaussianMercerEigfun1D_def (σ τ : ℝ) (n : ℕ) (x : ℝ) :
    gaussianMercerEigfun1D σ τ n x =
      (Real.pi / (2 * gaussianMercerA τ)) ^ (1 / 4 : ℝ) * (2 * gaussianMercerC σ τ) ^ (1 / 4 : ℝ) *
        Real.exp (gaussianMercerA τ * x ^ 2) *
        TauCeti.hermiteFunction n (Real.sqrt (2 * gaussianMercerC σ τ) * x) := by
  unfold gaussianMercerEigfun1D; rfl

theorem gaussianMercerEigval1D_pos {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (n : ℕ) :
    0 < gaussianMercerEigval1D σ τ n := by
  have ha := gaussianMercerA_pos hτ; have hb := gaussianMercerB_pos hσ
  have hc := gaussianMercerC_pos hσ hτ; have hw := gaussianMercerW_pos hσ hτ
  rw [gaussianMercerEigval1D_def]; positivity

theorem summable_gaussianMercerEigval1D {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    Summable (gaussianMercerEigval1D σ τ) := by
  have hw0 := gaussianMercerW_pos hσ hτ; have hw1 := gaussianMercerW_lt_one hσ hτ
  exact ((summable_geometric_of_lt_one hw0.le hw1).mul_left _).congr fun n ↦
    (gaussianMercerEigval1D_def σ τ n).symm

theorem tsum_gaussianMercerEigval1D_eq_one {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    ∑' n : ℕ, gaussianMercerEigval1D σ τ n = 1 := by
  have ha := gaussianMercerA_pos hτ; have hb := gaussianMercerB_pos hσ
  have hc := gaussianMercerC_pos hσ hτ; have hw0 := gaussianMercerW_pos hσ hτ
  have hw1 := gaussianMercerW_lt_one hσ hτ; simp_rw [gaussianMercerEigval1D_def]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hw0.le hw1, gaussianMercerW_eq_sub_div_add hσ hτ,
    show 1 - (gaussianMercerC σ τ - gaussianMercerA τ) /
      (gaussianMercerC σ τ + gaussianMercerA τ) =
      2 * gaussianMercerA τ / (gaussianMercerC σ τ + gaussianMercerA τ) by field_simp; ring,
    inv_div, Real.sqrt_div (by positivity)]
  have hnum : (gaussianMercerC σ τ + gaussianMercerA τ) * Real.sqrt (2 * gaussianMercerA τ) =
      Real.sqrt (gaussianMercerA τ + gaussianMercerB σ + gaussianMercerC σ τ) *
        (2 * gaussianMercerA τ) := (sq_eq_sq₀ (by positivity) (by positivity)).1 <| by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      show (gaussianMercerC σ τ + gaussianMercerA τ) ^ 2 =
        (gaussianMercerA τ + gaussianMercerC σ τ) ^ 2 by ring, gaussianMercer_sum_sq hσ hτ]; ring
  rw [div_mul_div_comm, mul_comm (Real.sqrt (2 * gaussianMercerA τ)), hnum]
  exact div_self (by positivity)

theorem continuous_gaussianMercerEigfun1D (σ τ : ℝ) (n : ℕ) :
    Continuous (gaussianMercerEigfun1D σ τ n) := by
  unfold gaussianMercerEigfun1D
  exact (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_id.pow 2)))).mul
    ((TauCeti.continuous_hermiteFunction n).comp (continuous_const.mul continuous_id))

theorem gaussianMercerEigfun1D_neg (σ τ : ℝ) (n : ℕ) (x : ℝ) :
    gaussianMercerEigfun1D σ τ n (-x) = (-1) ^ n * gaussianMercerEigfun1D σ τ n x := by
  rw [gaussianMercerEigfun1D_def, gaussianMercerEigfun1D_def, neg_sq, mul_neg,
    TauCeti.hermiteFunction_neg]; ring

theorem hasSum_gaussianMercer1D {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (x y : ℝ) :
    HasSum (fun n : ℕ ↦ gaussianMercerEigval1D σ τ n * gaussianMercerEigfun1D σ τ n x *
        gaussianMercerEigfun1D σ τ n y) (gaussianKernel (E := ℝ) σ x y) := by
  have ha := gaussianMercerA_pos hτ; have hc := gaussianMercerC_pos hσ hτ
  have hw0 := gaussianMercerW_pos hσ hτ; have hw1 := gaussianMercerW_lt_one hσ hτ
  let a := gaussianMercerA τ; let b := gaussianMercerB σ
  let c := gaussianMercerC σ τ; let w := gaussianMercerW σ τ; let s := Real.sqrt (2 * c)
  let pref : ℝ := Real.sqrt (2 * a / (a + b + c)) * (Real.pi / (2 * a)) ^ (1 / 2 : ℝ) *
    (2 * c) ^ (1 / 2 : ℝ) * Real.exp (a * (x ^ 2 + y ^ 2))
  have hr (t : ℝ) (ht : 0 ≤ t) : ((t ^ (1 / 4 : ℝ)) ^ 2) = t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
  have hterm (n : ℕ) : gaussianMercerEigval1D σ τ n * gaussianMercerEigfun1D σ τ n x *
      gaussianMercerEigfun1D σ τ n y =
      pref * (w ^ n * TauCeti.hermiteFunction n (s * x) * TauCeti.hermiteFunction n (s * y)) := by
    rw [gaussianMercerEigval1D_def, gaussianMercerEigfun1D_def, gaussianMercerEigfun1D_def]
    dsimp only [pref, a, b, c, w, s]
    rw [show gaussianMercerA τ * (x ^ 2 + y ^ 2) =
      gaussianMercerA τ * x ^ 2 + gaussianMercerA τ * y ^ 2 by ring, Real.exp_add,
      ← hr _ (by positivity), ← hr _ (by positivity)]; ring
  have hrhs : pref * Real.mehlerKernel w (s * x) (s * y) = gaussianKernel (E := ℝ) σ x y := by
    rw [Real.mehlerKernel_def, gaussianKernel_def]
    have h1w2 : 0 < 1 - w ^ 2 := by nlinarith
    have hnorm : Real.sqrt (2 * a / (a + b + c)) * (Real.pi / (2 * a)) ^ (1 / 2 : ℝ) *
        (2 * c) ^ (1 / 2 : ℝ) * (1 / Real.sqrt (Real.pi * (1 - w ^ 2))) = 1 := by
      rw [eigval_zero_mul_normalization_eq hσ hτ, one_div,
        mul_inv_cancel₀ (Real.sqrt_pos.2 (mul_pos Real.pi_pos h1w2)).ne']
    have hs2 : s ^ 2 = 2 * c := Real.sq_sqrt (by positivity)
    have ha_id : (1 - w) / (1 + w) * c = a := one_sub_div_one_add_mul_gaussianMercerC hσ hτ
    have hb_id : w * (2 * c) / (1 - w ^ 2) = b := gaussianMercerW_mul_two_mul_c_div_one_sub_sq hσ hτ
    have hexp : a * (x ^ 2 + y ^ 2) + -(((1 + w ^ 2) * ((s * x) ^ 2 + (s * y) ^ 2) -
        4 * w * (s * x) * (s * y)) / (2 * (1 - w ^ 2))) = -(1 / σ ^ 2) * ‖x - y‖ ^ 2 := by
      rw [mul_pow, mul_pow, hs2, show 4 * w * (s * x) * (s * y) = 4 * w * (s ^ 2 * (x * y)) by
        ring, hs2, ← ha_id, Real.norm_eq_abs, sq_abs]
      change _ = -b * (x - y) ^ 2; rw [← hb_id]
      field_simp [sub_ne_zero.2 hw1.ne', (by linarith : 1 + w ≠ 0), h1w2.ne']; ring
    calc pref * _ = (Real.sqrt (2 * a / (a + b + c)) * (Real.pi / (2 * a)) ^ (1 / 2 : ℝ) *
          (2 * c) ^ (1 / 2 : ℝ) * (1 / Real.sqrt (Real.pi * (1 - w ^ 2)))) *
          (Real.exp (a * (x ^ 2 + y ^ 2)) * Real.exp (-(((1 + w ^ 2) * ((s * x) ^ 2 +
            (s * y) ^ 2) - 4 * w * (s * x) * (s * y)) / (2 * (1 - w ^ 2))))) := by
            dsimp only [pref]; ring
      _ = Real.exp (-(1 / σ ^ 2) * ‖x - y‖ ^ 2) := by rw [hnorm, one_mul, ← Real.exp_add, hexp]
  exact (hrhs ▸ (Real.hasSum_hermiteFunction_bilinear (abs_lt.2 ⟨by linarith, hw1⟩) (s * x)
    (s * y)).mul_left pref).congr_fun hterm

private lemma gaussianPDFReal_eq_density {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    gaussianPDFReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)) x =
      Real.sqrt (2 * gaussianMercerA τ / Real.pi) * Real.exp (-2 * gaussianMercerA τ * x ^ 2) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_mk, sub_zero, gaussianMercerA_def, ← Real.sqrt_inv]
  rw [show (2 * Real.pi * τ ^ 2)⁻¹ = 2 * (1 / (4 * τ ^ 2)) / Real.pi by
      field_simp [hτ.ne', Real.pi_ne_zero]; ring,
    show -(x ^ 2) / (2 * τ ^ 2) = -2 * (1 / (4 * τ ^ 2)) * x ^ 2 by field_simp [hτ.ne']; ring]

private lemma prod_eigfun1D_mul_pdf {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (m n : ℕ) (x : ℝ) :
    gaussianMercerEigfun1D σ τ m x * gaussianMercerEigfun1D σ τ n x *
        gaussianPDFReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)) x =
      Real.sqrt (2 * gaussianMercerC σ τ) *
        (TauCeti.hermiteFunction m (Real.sqrt (2 * gaussianMercerC σ τ) * x) *
          TauCeti.hermiteFunction n (Real.sqrt (2 * gaussianMercerC σ τ) * x)) := by
  have ha := gaussianMercerA_pos hτ; have hc := gaussianMercerC_pos hσ hτ
  rw [gaussianPDFReal_eq_density hτ x, gaussianMercerEigfun1D_def, gaussianMercerEigfun1D_def]
  have hr (t : ℝ) (ht : 0 ≤ t) : ((t ^ (1 / 4 : ℝ)) ^ 2) = Real.sqrt t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht, Real.sqrt_eq_rpow]; norm_num
  have hpi : Real.sqrt (Real.pi / (2 * gaussianMercerA τ)) *
      Real.sqrt (2 * gaussianMercerA τ / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show Real.pi / (2 * gaussianMercerA τ) *
      (2 * gaussianMercerA τ / Real.pi) = 1 by field_simp [ha.ne', Real.pi_ne_zero], Real.sqrt_one]
  have hexp : Real.exp (gaussianMercerA τ * x ^ 2) * Real.exp (gaussianMercerA τ * x ^ 2) *
      Real.exp (-2 * gaussianMercerA τ * x ^ 2) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show gaussianMercerA τ * x ^ 2 +
      gaussianMercerA τ * x ^ 2 + -2 * gaussianMercerA τ * x ^ 2 = 0 by ring, Real.exp_zero]
  calc _ = (((Real.pi / (2 * gaussianMercerA τ)) ^ (1 / 4 : ℝ)) ^ 2 *
          Real.sqrt (2 * gaussianMercerA τ / Real.pi)) * ((2 * gaussianMercerC σ τ) ^
          (1 / 4 : ℝ)) ^ 2 * (Real.exp (gaussianMercerA τ * x ^ 2) * Real.exp (gaussianMercerA τ *
          x ^ 2) * Real.exp (-2 * gaussianMercerA τ * x ^ 2)) * (TauCeti.hermiteFunction m
          (Real.sqrt (2 * gaussianMercerC σ τ) * x) * TauCeti.hermiteFunction n
          (Real.sqrt (2 * gaussianMercerC σ τ) * x)) := by ring
    _ = _ := by rw [hr _ (by positivity), hr _ (by positivity), hpi, hexp, one_mul, mul_one]

private lemma nnreal_sq_ne_zero {τ : ℝ} (hτ : 0 < τ) : NNReal.mk (τ ^ 2) (sq_nonneg τ) ≠ 0 :=
  fun h ↦ pow_ne_zero 2 hτ.ne' (congrArg NNReal.toReal h)

private lemma integrable_gaussianMercerEigfun1D_mul {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (m n : ℕ) :
    Integrable (fun x : ℝ ↦ gaussianMercerEigfun1D σ τ m x * gaussianMercerEigfun1D σ τ n x)
      (gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ))) := by
  have hc := gaussianMercerC_pos hσ hτ; let v := NNReal.mk (τ ^ 2) (sq_nonneg τ)
  have hv : v ≠ 0 := nnreal_sq_ne_zero hτ; let s := Real.sqrt (2 * gaussianMercerC σ τ)
  have hs : s ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hint_vol : Integrable (fun u : ℝ ↦ TauCeti.hermiteFunction m u * TauCeti.hermiteFunction n u)
      volume := ((Lp.memLp (TauCeti.hermiteFunctionLp ℝ m)).integrable_mul
      (Lp.memLp (TauCeti.hermiteFunctionLp ℝ n))).congr <| by
    filter_upwards [TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℝ) m,
      TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℝ) n] with u hu₁ hu₂
    simp only [Pi.mul_apply, hu₁, hu₂, Algebra.algebraMap_self, RingHom.id_apply]
  change Integrable _ (gaussianReal 0 v)
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv]
  refine ((hint_vol.comp_mul_left' hs).const_mul s).congr (.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm (gaussianPDFReal 0 v x),
    (prod_eigfun1D_mul_pdf hσ hτ m n x).symm]

theorem memLp_gaussianMercerEigfun1D {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (n : ℕ) :
    MemLp (gaussianMercerEigfun1D σ τ n) 2 (gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ))) := by
  rw [memLp_two_iff_integrable_sq (continuous_gaussianMercerEigfun1D σ τ n).aestronglyMeasurable,
    show (fun x ↦ gaussianMercerEigfun1D σ τ n x ^ 2) =
      fun x ↦ gaussianMercerEigfun1D σ τ n x * gaussianMercerEigfun1D σ τ n x from
      funext fun _ ↦ sq _]
  exact integrable_gaussianMercerEigfun1D_mul hσ hτ n n

theorem integral_gaussianMercerEigfun1D_mul {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (m n : ℕ) :
    ∫ x : ℝ, gaussianMercerEigfun1D σ τ m x * gaussianMercerEigfun1D σ τ n x
        ∂(gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ))) = if m = n then 1 else 0 := by
  have hc := gaussianMercerC_pos hσ hτ; let v := NNReal.mk (τ ^ 2) (sq_nonneg τ)
  have hv : v ≠ 0 := nnreal_sq_ne_zero hτ; let s := Real.sqrt (2 * gaussianMercerC σ τ)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  change ∫ x : ℝ, _ ∂(gaussianReal 0 v) = _
  rw [integral_gaussianReal_eq_integral_smul hv,
    show (fun x : ℝ ↦ gaussianPDFReal 0 v x •
      (gaussianMercerEigfun1D σ τ m x * gaussianMercerEigfun1D σ τ n x)) =
      fun x ↦ s * (TauCeti.hermiteFunction m (s * x) * TauCeti.hermiteFunction n (s * x)) by
        ext x; rw [smul_eq_mul, mul_comm, prod_eigfun1D_mul_pdf hσ hτ m n x],
    integral_const_mul, Measure.integral_comp_mul_left
      (fun u ↦ TauCeti.hermiteFunction m u * TauCeti.hermiteFunction n u) s, smul_eq_mul,
    abs_inv, abs_of_pos hs_pos, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul,
    TauCeti.integral_hermiteFunction_mul_hermiteFunction m n]

theorem orthonormal_gaussianMercerEigfun1D {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    Orthonormal ℝ (fun n : ℕ ↦
      (memLp_gaussianMercerEigfun1D hσ hτ n).toLp (gaussianMercerEigfun1D σ τ n)) := by
  rw [orthonormal_iff_ite]; intro m n; rw [L2.inner_def]
  refine (integral_congr_ae ?_).trans (integral_gaussianMercerEigfun1D_mul hσ hτ m n)
  filter_upwards [(memLp_gaussianMercerEigfun1D hσ hτ m).coeFn_toLp,
    (memLp_gaussianMercerEigfun1D hσ hτ n).coeFn_toLp] with x hm hn
  rw [hm, hn, RCLike.inner_apply, conj_trivial, mul_comm]

end OneDimMercer

/-! ### Section 2: General Mercer basis builder, 1D and d-dimensional Mercer expansions -/

section MercerExpansionConstruction

/-- Absolute summability and factorization of multi-index sums of finite products of absolutely
summable real series. -/
theorem summable_norm_and_tsum_prod_fin {d : ℕ} (f : Fin d → ℕ → ℝ)
    (hf : ∀ i : Fin d, Summable fun n : ℕ ↦ ‖f i n‖) :
    Summable (fun α : Fin d → ℕ ↦ ‖∏ i : Fin d, f i (α i)‖) ∧
      ∑' α : Fin d → ℕ, (∏ i : Fin d, f i (α i)) = ∏ i : Fin d, ∑' n : ℕ, f i n := by
  induction d with
  | zero => exact ⟨(hasSum_unique _).summable, by simp⟩
  | succ d ih =>
    let eqv : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
      { toFun := fun α ↦ (α 0, fun i ↦ α i.succ), invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun α ↦ funext (Fin.cases rfl fun _ ↦ rfl), right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hih := ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have hnorm_prod : Summable fun p : ℕ × (Fin d → ℕ) ↦ ‖f 0 p.1 * ∏ i, f i.succ (p.2 i)‖ :=
      (summable_mul_of_summable_norm (hf 0).norm hih.1.norm).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun p ↦ by simpa only [norm_norm] using norm_mul_le _ _
    have hrew : (fun α : Fin (d + 1) → ℕ ↦ ‖∏ i, f i (α i)‖) =
        (fun p : ℕ × (Fin d → ℕ) ↦ ‖f 0 p.1 * ∏ i, f i.succ (p.2 i)‖) ∘ eqv := by
      ext α; simp only [Function.comp_apply, Fin.prod_univ_succ]; rfl
    refine ⟨hrew ▸ eqv.summable_iff.2 hnorm_prod, ?_⟩
    have htsum_eq : (∑' α : Fin (d + 1) → ℕ, ∏ i, f i (α i)) =
        ∑' p : ℕ × (Fin d → ℕ), f 0 p.1 * ∏ i, f i.succ (p.2 i) := by
      calc (∑' α : Fin (d + 1) → ℕ, ∏ i, f i (α i))
          = ∑' α : Fin (d + 1) → ℕ, f 0 (eqv α).1 * ∏ i, f i.succ ((eqv α).2 i) :=
              tsum_congr fun α ↦ by simp only [Fin.prod_univ_succ, eqv]; rfl
        _ = _ := eqv.tsum_eq fun p ↦ f 0 p.1 * ∏ i, f i.succ (p.2 i)
    rw [htsum_eq, ← tsum_mul_tsum_of_summable_norm (hf 0) hih.1, hih.2, Fin.prod_univ_succ]

/-- Product centered isotropic Gaussian measure on `EuclideanSpace ℝ (Fin d)`. -/
def gaussianMeasurePi (d : ℕ) (τ : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ))).map
    (WithLp.equiv 2 (Fin d → ℝ)).symm

@[simp] theorem gaussianMeasurePi_def (d : ℕ) (τ : ℝ) : gaussianMeasurePi d τ =
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ))).map
      (WithLp.equiv 2 (Fin d → ℝ)).symm := by
  unfold gaussianMeasurePi; rfl

instance instIsProbabilityMeasureGaussianMeasurePi (d : ℕ) (τ : ℝ) :
    IsProbabilityMeasure (gaussianMeasurePi d τ) := by
  refine ⟨?_⟩
  have hm : Measurable (WithLp.equiv 2 (Fin d → ℝ)).symm := WithLp.measurable_toLp 2 _
  rw [gaussianMeasurePi_def, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

/-- `d`-dimensional tensor Gaussian Mercer eigenvalue `∏ j, λ_{α j}`. -/
def gaussianMercerEigval (d : ℕ) (σ τ : ℝ) (α : Fin d → ℕ) : ℝ :=
  ∏ j : Fin d, gaussianMercerEigval1D σ τ (α j)

@[simp] theorem gaussianMercerEigval_def (d : ℕ) (σ τ : ℝ) (α : Fin d → ℕ) :
    gaussianMercerEigval d σ τ α = ∏ j : Fin d, gaussianMercerEigval1D σ τ (α j) := by
  unfold gaussianMercerEigval; rfl

/-- `d`-dimensional tensor Gaussian Mercer eigenfunction `x ↦ ∏ j, φ_{α j}(x j)`. -/
def gaussianMercerEigfun (d : ℕ) (σ τ : ℝ) (α : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin d, gaussianMercerEigfun1D σ τ (α j) (x j)

@[simp] theorem gaussianMercerEigfun_def (d : ℕ) (σ τ : ℝ) (α : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianMercerEigfun d σ τ α x = ∏ j : Fin d, gaussianMercerEigfun1D σ τ (α j) (x j) := by
  unfold gaussianMercerEigfun; rfl

theorem gaussianMercerEigval_pos {d : ℕ} {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (α : Fin d → ℕ) :
    0 < gaussianMercerEigval d σ τ α :=
  Finset.prod_pos fun j _ ↦ gaussianMercerEigval1D_pos hσ hτ (α j)

theorem summable_gaussianMercerEigval (d : ℕ) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    Summable (gaussianMercerEigval d σ τ) :=
  (summable_norm_and_tsum_prod_fin (fun _ : Fin d ↦ gaussianMercerEigval1D σ τ)
    fun _ ↦ (summable_gaussianMercerEigval1D hσ hτ).norm).1.of_norm

theorem tsum_gaussianMercerEigval_eq_one (d : ℕ) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    ∑' α : Fin d → ℕ, gaussianMercerEigval d σ τ α = 1 := by
  have hpair := summable_norm_and_tsum_prod_fin (fun _ : Fin d ↦ gaussianMercerEigval1D σ τ)
    fun _ ↦ (summable_gaussianMercerEigval1D hσ hτ).norm
  simp_rw [gaussianMercerEigval_def]
  rw [hpair.2, Finset.prod_eq_one fun _ _ ↦ tsum_gaussianMercerEigval1D_eq_one hσ hτ]

theorem hasSum_gaussianMercer {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) :
    HasSum (fun α : Fin d → ℕ ↦ gaussianMercerEigval d σ τ α * gaussianMercerEigfun d σ τ α x *
        gaussianMercerEigfun d σ τ α y)
      (gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ x y) := by
  let f : Fin d → ℕ → ℝ := fun j n ↦
    gaussianMercerEigval1D σ τ n * gaussianMercerEigfun1D σ τ n (x j) *
      gaussianMercerEigfun1D σ τ n (y j)
  have hf_diag (j : Fin d) (z : ℝ) :
      Summable fun n : ℕ ↦ gaussianMercerEigval1D σ τ n * gaussianMercerEigfun1D σ τ n z ^ 2 :=
    (hasSum_gaussianMercer1D hσ hτ z z).summable.congr fun _ ↦ by ring
  have hf_norm (j : Fin d) : Summable fun n : ℕ ↦ ‖f j n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (((hf_diag j (x j)).add (hf_diag j (y j))).div_const 2)
    have hlam := (gaussianMercerEigval1D_pos hσ hτ n).le
    dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hlam]
    nlinarith [sq_nonneg (|gaussianMercerEigfun1D σ τ n (x j)| -
      |gaussianMercerEigfun1D σ τ n (y j)|), sq_abs (gaussianMercerEigfun1D σ τ n (x j)),
      sq_abs (gaussianMercerEigfun1D σ τ n (y j))]
  have hpair := summable_norm_and_tsum_prod_fin f hf_norm
  have hprod_eq (α : Fin d → ℕ) : gaussianMercerEigval d σ τ α * gaussianMercerEigfun d σ τ α x *
      gaussianMercerEigfun d σ τ α y = ∏ j : Fin d, f j (α j) := by
    simp only [gaussianMercerEigval_def, gaussianMercerEigfun_def, f, ← Finset.prod_mul_distrib]
  have htsum_val : ∑' α : Fin d → ℕ, (∏ j : Fin d, f j (α j)) =
      gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ x y := by
    rw [hpair.2]
    have hcoord (j : Fin d) : ∑' n : ℕ, f j n = gaussianKernel (E := ℝ) σ (x j) (y j) :=
      (hasSum_gaussianMercer1D hσ hτ (x j) (y j)).tsum_eq
    simp_rw [hcoord, gaussianKernel_def, ← Real.exp_sum, ← Finset.mul_sum]
    congr 2; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  simp_rw [hprod_eq]; exact hpair.1.of_norm.hasSum_iff.2 htsum_val

/-- Continuity of the `d`-dimensional tensor Gaussian Mercer eigenfunction. -/
theorem continuous_gaussianMercerEigfun (d : ℕ) (σ τ : ℝ) (α : Fin d → ℕ) :
    Continuous (gaussianMercerEigfun d σ τ α) := by
  unfold gaussianMercerEigfun
  exact continuous_finsetProd Finset.univ fun j _ ↦
    (continuous_gaussianMercerEigfun1D σ τ (α j)).comp
      ((continuous_apply j).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous)

private lemma memLp_and_orthonormal_gaussianMercerEigfun (d : ℕ) {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) :
    (∀ α : Fin d → ℕ, MemLp (gaussianMercerEigfun d σ τ α) 2 (gaussianMeasurePi d τ)) ∧
      (∀ α β : Fin d → ℕ, ∫ x : EuclideanSpace ℝ (Fin d),
        gaussianMercerEigfun d σ τ α x * gaussianMercerEigfun d σ τ β x
          ∂(gaussianMeasurePi d τ) = if α = β then 1 else 0) := by
  have hm_toLp : Measurable (WithLp.equiv 2 (Fin d → ℝ)).symm := WithLp.measurable_toLp 2 _
  have hcont := continuous_gaussianMercerEigfun d σ τ
  have hprod_int (α β : Fin d → ℕ) : ∫ x : EuclideanSpace ℝ (Fin d),
      gaussianMercerEigfun d σ τ α x * gaussianMercerEigfun d σ τ β x
        ∂(gaussianMeasurePi d τ) = if α = β then 1 else 0 := by
    have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        gaussianMercerEigfun d σ τ α x * gaussianMercerEigfun d σ τ β x) (gaussianMeasurePi d τ) :=
      ((hcont α).mul (hcont β)).aestronglyMeasurable
    rw [gaussianMeasurePi_def] at hm ⊢
    rw [integral_map hm_toLp.aemeasurable hm,
      show (fun x : Fin d → ℝ ↦ gaussianMercerEigfun d σ τ α
          ((WithLp.equiv 2 (Fin d → ℝ)).symm x) *
          gaussianMercerEigfun d σ τ β ((WithLp.equiv 2 (Fin d → ℝ)).symm x)) =
          fun x ↦ ∏ j, gaussianMercerEigfun1D σ τ (α j) (x j) *
            gaussianMercerEigfun1D σ τ (β j) (x j) from
        funext fun x ↦ by simp only [gaussianMercerEigfun_def, ← Finset.prod_mul_distrib]; rfl,
      integral_fintype_prod_eq_prod (fun j u ↦ gaussianMercerEigfun1D σ τ (α j) u *
        gaussianMercerEigfun1D σ τ (β j) u)]
    simp_rw [integral_gaussianMercerEigfun1D_mul hσ hτ]
    by_cases h : α = β
    · simp [h]
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hmem (α : Fin d → ℕ) : MemLp (gaussianMercerEigfun d σ τ α) 2 (gaussianMeasurePi d τ) := by
    rw [memLp_two_iff_integrable_sq (hcont α).aestronglyMeasurable]
    have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        gaussianMercerEigfun d σ τ α x ^ 2) (gaussianMeasurePi d τ) :=
      ((hcont α).pow 2).aestronglyMeasurable
    rw [gaussianMeasurePi_def] at hm ⊢; rw [integrable_map_measure hm hm_toLp.aemeasurable]
    rw [show ((fun x : EuclideanSpace ℝ (Fin d) ↦ gaussianMercerEigfun d σ τ α x ^ 2) ∘
        (WithLp.equiv 2 (Fin d → ℝ)).symm) =
        fun x ↦ ∏ j, gaussianMercerEigfun1D σ τ (α j) (x j) ^ 2 from
      funext fun x ↦ by simp only [Function.comp_apply, gaussianMercerEigfun_def,
        Finset.prod_pow]; rfl]
    refine Integrable.fintype_prod_dep (μ := fun _ : Fin d ↦
      gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))
      (f := fun j u ↦ gaussianMercerEigfun1D σ τ (α j) u ^ 2) fun j ↦ ?_
    rw [show (fun x ↦ gaussianMercerEigfun1D σ τ (α j) x ^ 2) =
      fun x ↦ gaussianMercerEigfun1D σ τ (α j) x * gaussianMercerEigfun1D σ τ (α j) x from
      funext fun _ ↦ sq _]
    exact integrable_gaussianMercerEigfun1D_mul hσ hτ (α j) (α j)
  exact ⟨hmem, hprod_int⟩

private lemma integral_abs_eigfun_mul_le_one {X ι : Type*} [MeasurableSpace X]
    {ν : Measure X} {eigfun : ι → X → ℝ} (hmem : ∀ i, MemLp (eigfun i) 2 ν)
    (horth : Orthonormal ℝ (fun i ↦ (hmem i).toLp (eigfun i))) (i j : ι) :
    ∫ x, |eigfun i x * eigfun j x| ∂ν ≤ 1 := by
  classical
  have hsq_int (r : ι) : Integrable (fun x ↦ eigfun r x ^ 2) ν :=
    ((hmem r).integrable_mul (hmem r)).congr (.of_forall fun x ↦ (sq _).symm)
  have hsq_one (r : ι) : ∫ x, eigfun r x ^ 2 ∂ν = 1 := by
    have h := (orthonormal_iff_ite.1 horth) r r; simp only [↓reduceIte, L2.inner_def] at h; rw [← h]
    exact integral_congr_ae <| (hmem r).coeFn_toLp.mono fun x hx ↦ by
      simp only; rw [hx, RCLike.inner_apply, conj_trivial, sq]
  calc ∫ x, |eigfun i x * eigfun j x| ∂ν
      ≤ ∫ x, (eigfun i x ^ 2 + eigfun j x ^ 2) / 2 ∂ν := by
        refine integral_mono ((hmem i).integrable_mul (hmem j)).abs
          ((hsq_int i).add (hsq_int j) |>.div_const 2) fun x ↦ ?_
        rw [abs_mul, ← sq_abs (eigfun i x), ← sq_abs (eigfun j x)]
        nlinarith [sq_nonneg (|eigfun i x| - |eigfun j x|)]
    _ = (∫ x, eigfun i x ^ 2 ∂ν + ∫ x, eigfun j x ^ 2 ∂ν) / 2 := by
        rw [integral_div, integral_add (hsq_int i) (hsq_int j)]
    _ = 1 := by rw [hsq_one i, hsq_one j]; norm_num

/-- Termwise `L²` inner product extraction for a weighted orthonormal eigenfunction series
`∑' i, √(eigval i) * u i * eigfun i` with summable positive eigenvalues and square-summable
coefficients `u`. -/
theorem integral_tsum_weighted_eigfun_mul {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {ν : Measure X} {eigval : ι → ℝ} (hpos : ∀ i, 0 < eigval i) (hsum_ev : Summable eigval)
    {eigfun : ι → X → ℝ} (hmem : ∀ i, MemLp (eigfun i) 2 ν)
    (horth : Orthonormal ℝ (fun i ↦ (hmem i).toLp (eigfun i))) {u : ι → ℝ}
    (hu2 : Summable fun i ↦ u i ^ 2) (j : ι) :
    u j * Real.sqrt (eigval j) =
      ∫ x, (∑' i, (Real.sqrt (eigval i) * u i) * eigfun i x) * eigfun j x ∂ν := by
  classical
  have hcoef : Summable fun i ↦ |Real.sqrt (eigval i) * u i| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ ?_)
      ((hsum_ev.add hu2).div_const 2)
    rw [abs_mul, abs_of_pos (Real.sqrt_pos.2 (hpos i))]
    nlinarith [sq_nonneg (Real.sqrt (eigval i) - |u i|), Real.sq_sqrt (hpos i).le, sq_abs (u i)]
  let F : ι → X → ℝ := fun i x ↦ (Real.sqrt (eigval i) * u i) * (eigfun i x * eigfun j x)
  have hhas := hasSum_integral_of_summable_integral_norm
    (fun i ↦ ((hmem i).integrable_mul (hmem j)).const_mul _) <|
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun i ↦ by
      simp only [Real.norm_eq_abs, abs_mul, integral_const_mul]; rw [abs_mul]
      exact mul_le_of_le_one_right (by positivity)
        (integral_abs_eigfun_mul_le_one hmem horth i j)) hcoef
  have hF_sum (x : X) : ∑' i, F i x = (∑' i, (Real.sqrt (eigval i) * u i) * eigfun i x) *
      eigfun j x := by
    simp_rw [F, ← mul_assoc _ (eigfun _ x), tsum_mul_right]
  have hint_eq (i : ι) : ∫ x, F i x ∂ν = if i = j then u j * Real.sqrt (eigval j) else 0 := by
    dsimp only [F]; rw [integral_const_mul]
    have hij : ∫ x, eigfun i x * eigfun j x ∂ν = if i = j then 1 else 0 := by
      rw [← (orthonormal_iff_ite.1 horth) i j, L2.inner_def]
      exact integral_congr_ae <| ((hmem i).coeFn_toLp.and (hmem j).coeFn_toLp).mono
        fun x ⟨hxi, hxj⟩ ↦ by simp only; rw [hxi, hxj, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hij]; by_cases h : i = j <;> simp [h, mul_comm]
  change HasSum (fun i ↦ ∫ x, F i x ∂ν) (∫ x, ∑' i, F i x ∂ν) at hhas
  simp_rw [hF_sum] at hhas
  exact (hasSum_ite_eq j (u j * Real.sqrt (eigval j))).unique
    (hhas.congr_fun fun i ↦ by rw [hint_eq i, eq_comm])

private noncomputable def mkGaussianMercerBasis {X ι : Type*} [MeasurableSpace X] [Countable ι]
    [DecidableEq ι] (ν : Measure X) (k : X → X → ℝ) (hk : IsPsdKernel k)
    (eigval : ι → ℝ) (hpos : ∀ i, 0 < eigval i) (hsum_ev : Summable eigval)
    (eigfun : ι → X → ℝ) (hmem : ∀ i, MemLp (eigfun i) 2 ν)
    (horth : Orthonormal ℝ (fun i ↦ (hmem i).toLp (eigfun i)))
    (hkernel : ∀ x y, HasSum (fun i ↦ eigval i * eigfun i x * eigfun i y) (k x y)) :
    let _ : Fact (toOpKernel k).PosSemidef := ⟨hk.posSemidef_toOpKernel⟩
    Σ' b : HilbertBasis ι ℝ (OfKernel (toOpKernel k)),
      ∀ i x, b i x = Real.sqrt (eigval i) * eigfun i x := by
  let _ : Fact (toOpKernel k).PosSemidef := ⟨hk.posSemidef_toOpKernel⟩
  let Fock := lp (fun _ : ι ↦ ℝ) 2
  let featMem (x : X) : Memℓp (fun i : ι ↦ Real.sqrt (eigval i) * eigfun i x) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two]
    exact (hkernel x x).summable.congr fun i ↦ Eq.symm (by
      rw [sq_abs, mul_pow, Real.sq_sqrt (hpos i).le]; ring)
  let featVec (x : X) : Fock := ⟨_, featMem x⟩
  have hfeat_inner (x y : X) : ⟪featVec x, featVec y⟫_ℝ = k x y := by
    refine (lp.hasSum_inner (𝕜 := ℝ) (featVec x) (featVec y)).unique <|
      (hkernel x y).congr_fun fun i ↦ ?_
    simp only [featVec, RCLike.inner_apply, conj_trivial]
    calc (Real.sqrt (eigval i) * eigfun i y) * (Real.sqrt (eigval i) * eigfun i x)
        = (Real.sqrt (eigval i) * Real.sqrt (eigval i)) * eigfun i x * eigfun i y := by ring
      _ = eigval i * eigfun i x * eigfun i y := by rw [Real.mul_self_sqrt (hpos i).le]
  have hfeat_dense (u : Fock) (hu : ∀ x : X, ⟪featVec x, u⟫_ℝ = 0) : u = 0 := by
    ext j
    have hu2 : Summable (fun i : ι ↦ (u i) ^ 2) := by
      simpa only [RCLike.inner_apply, conj_trivial, sq] using lp.summable_inner (𝕜 := ℝ) u u
    have hpt (x : X) : (∑' i : ι, (Real.sqrt (eigval i) * u i) * eigfun i x) = 0 := by
      have h := hu x; rw [← (lp.hasSum_inner (𝕜 := ℝ) (featVec x) u).tsum_eq] at h
      refine Eq.trans (tsum_congr fun b ↦ ?_) h
      simp only [featVec, RCLike.inner_apply, conj_trivial]; ring
    have h0 := integral_tsum_weighted_eigfun_mul hpos hsum_ev hmem horth hu2 j
    simp_rw [hpt, zero_mul, integral_zero] at h0
    exact (mul_eq_zero.1 h0).resolve_right (Real.sqrt_pos.2 (hpos j)).ne'
  let instRKHS : RKHS ℝ Fock X ℝ :=
    { coeCLM := ContinuousLinearMap.pi fun x ↦ innerSL ℝ (featVec x)
      coeCLM_injective := fun u v huv ↦ sub_eq_zero.1 <| hfeat_dense (u - v) fun x ↦ by
        have hx : ⟪featVec x, u⟫_ℝ = ⟪featVec x, v⟫_ℝ := congrFun huv x
        rw [inner_sub_right, hx, sub_self] }
  have hfock_apply (u : Fock) (x : X) : (u : X → ℝ) x = ⟪featVec x, u⟫_ℝ := by
    rw [← RKHS.coeCLM_apply (𝕜 := ℝ)]; rfl
  have hker_fock (y : X) : RKHS.kerFun Fock y 1 = featVec y :=
    ext_inner_right ℝ fun u ↦ by
      rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one, hfock_apply u y]
  have hkern_eq : RKHS.kernel Fock = toOpKernel k := Matrix.ext fun x y ↦
    ContinuousLinearMap.ext fun r ↦ by
      have hr : RKHS.kerFun Fock y r = r • RKHS.kerFun Fock y 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [← RKHS.kerFun_apply, hr, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hker_fock y,
        hfock_apply, hfeat_inner x y, toOpKernel_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, mul_comm]
  let e : OfKernel (toOpKernel k) ≃ₗᵢ[ℝ] Fock :=
    RKHS.equiv (RKHS.OfKernel.kernel_ofKernel.trans hkern_eq.symm)
  let b : HilbertBasis ι ℝ (OfKernel (toOpKernel k)) := HilbertBasis.ofRepr e
  refine ⟨b, fun i x ↦ ?_⟩
  rw [← inner_kerFun_one (k := k) (b i) x, ← e.inner_map_map]
  have heb : e (b i) = lp.single 2 i (1 : ℝ) := b.repr_self i
  have heker : e (kerFun (OfKernel (toOpKernel k)) x 1) = featVec x := by
    simp only [e, RKHS.equiv_kerFun, hker_fock x]
  rw [heb, heker, lp.inner_single_left, RCLike.inner_apply, conj_trivial, mul_one]

/-- Genuine 1D Gaussian `RKHS.MercerExpansion` on `RKHS.OfKernel (toOpKernel (gaussianKernel σ))`
against `gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ))`. -/
def gaussianMercerExpansion1D (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) :
    MercerExpansion (OfKernel (toOpKernel (gaussianKernel (E := ℝ) σ)))
      (gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ))) ℕ :=
  let hb := mkGaussianMercerBasis (gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)))
    (gaussianKernel (E := ℝ) σ) (isPsdKernel_gaussianKernel σ)
    (gaussianMercerEigval1D σ τ) (gaussianMercerEigval1D_pos hσ hτ)
    (summable_gaussianMercerEigval1D hσ hτ) (gaussianMercerEigfun1D σ τ)
    (memLp_gaussianMercerEigfun1D hσ hτ) (orthonormal_gaussianMercerEigfun1D hσ hτ)
    (hasSum_gaussianMercer1D hσ hτ)
  { eigval := gaussianMercerEigval1D σ τ, eigval_pos := gaussianMercerEigval1D_pos hσ hτ
    eigval_summable := summable_gaussianMercerEigval1D hσ hτ
    eigfun := gaussianMercerEigfun1D σ τ, eigfun_memLp := memLp_gaussianMercerEigfun1D hσ hτ
    eigfun_orthonormal := orthonormal_gaussianMercerEigfun1D hσ hτ
    basis := hb.1, basis_apply := hb.2 }

@[simp] theorem gaussianMercerExpansion1D_eigval (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) :
    (gaussianMercerExpansion1D σ τ hσ hτ).eigval = gaussianMercerEigval1D σ τ := by
  unfold gaussianMercerExpansion1D; rfl

@[simp] theorem gaussianMercerExpansion1D_eigfun (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) :
    (gaussianMercerExpansion1D σ τ hσ hτ).eigfun = gaussianMercerEigfun1D σ τ := by
  unfold gaussianMercerExpansion1D; rfl

/-- Genuine `d`-dimensional Gaussian `RKHS.MercerExpansion` on
`RKHS.OfKernel (toOpKernel (gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ))` against
`gaussianMeasurePi d τ`. -/
def gaussianMercerExpansion (d : ℕ) (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) :
    MercerExpansion (OfKernel (toOpKernel (gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ)))
      (gaussianMeasurePi d τ) (Fin d → ℕ) :=
  let hm := memLp_and_orthonormal_gaussianMercerEigfun d hσ hτ
  let horth : Orthonormal ℝ
      (fun α : Fin d → ℕ ↦ (hm.1 α).toLp (gaussianMercerEigfun d σ τ α)) := by
    rw [orthonormal_iff_ite]; intro α β; rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (hm.2 α β)
    filter_upwards [(hm.1 α).coeFn_toLp, (hm.1 β).coeFn_toLp] with x hα hβ
    rw [hα, hβ, RCLike.inner_apply, conj_trivial, mul_comm]
  let hb := mkGaussianMercerBasis (gaussianMeasurePi d τ)
    (gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ) (isPsdKernel_gaussianKernel σ)
    (gaussianMercerEigval d σ τ) (gaussianMercerEigval_pos hσ hτ)
    (summable_gaussianMercerEigval d hσ hτ) (gaussianMercerEigfun d σ τ) hm.1 horth
    (hasSum_gaussianMercer hσ hτ)
  { eigval := gaussianMercerEigval d σ τ, eigval_pos := gaussianMercerEigval_pos hσ hτ
    eigval_summable := summable_gaussianMercerEigval d hσ hτ
    eigfun := gaussianMercerEigfun d σ τ, eigfun_memLp := hm.1
    eigfun_orthonormal := horth, basis := hb.1, basis_apply := hb.2 }

@[simp] theorem gaussianMercerExpansion_eigval (d : ℕ) (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) :
    (gaussianMercerExpansion d σ τ hσ hτ).eigval = gaussianMercerEigval d σ τ := by
  unfold gaussianMercerExpansion; rfl

@[simp] theorem gaussianMercerExpansion_eigfun (d : ℕ) (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) :
    (gaussianMercerExpansion d σ τ hσ hτ).eigfun = gaussianMercerEigfun d σ τ := by
  unfold gaussianMercerExpansion; rfl

end MercerExpansionConstruction

end RKHS
