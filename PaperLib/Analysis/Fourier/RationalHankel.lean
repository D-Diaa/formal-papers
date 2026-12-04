module

public import PaperLib.Analysis.Fourier.HankelTransform
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rational-Denominator Hankel Integrals and Angular Matrix Integrals

Explicit evaluations and integrability criteria on `(0, ∞)` for Hankel integrals of Gaussian and
rational kernels `(k ^ 2 + m ^ 2)⁻¹` against Bessel functions `J_0`, `J_1`, `J_2`, together with
order-`0` and order-`2` Hankel transforms and the symmetric traceless quadratic angular Fourier
integrals on `[0, 2π]`.

## Main declarations

* **Gaussian Hankel integrals** (`namespace Real`):
  `Real.integrableOn_besselJ_zero_mul_exp_neg_sq`,
  `Real.integral_besselJ_zero_mul_exp_neg_sq`.
* **Rational Hankel integrals** (`namespace Real`):
  `Real.integrableOn_besselJ_zero_mul_div_add_sq`,
  `Real.integral_besselJ_zero_mul_div_add_sq`,
  `Real.integrableOn_besselJ_one_div_add_sq`,
  `Real.integral_besselJ_one_div_add_sq`,
  `Real.integrableOn_besselJ_two_mul_div_add_sq`,
  `Real.integral_besselJ_two_mul_div_add_sq`.
* **Order-`0` and order-`2` Hankel transforms and angular matrix integrals**
  (`namespace MeasureTheory`):
  `MeasureTheory.hankelTransform_zero_inv_add_sq`,
  `MeasureTheory.hankelTransform_two_inv_add_sq`,
  `MeasureTheory.integral_cexp_cos_sq_sub_half`,
  `MeasureTheory.integral_cexp_cos_mul_sin`.
* **Sharpness and positivity witnesses** (`namespace Real`):
  `Real.not_integrableOn_besselJ_zero_mul_div_add_sq_zero_radius`,
  `Real.integral_besselJ_zero_mul_div_add_sq_pos`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real ENNReal InnerProductSpace

namespace Real

private lemma continuous_besselJ_zero : Continuous (besselJ 0) := by
  simpa using continuous_besselJ_natCast 0

private lemma continuous_besselJ_one : Continuous (besselJ 1) := by
  simpa using continuous_besselJ_natCast 1

private lemma abs_besselJ_zero_le_one (x : ℝ) : |besselJ 0 x| ≤ 1 := by
  simpa using abs_besselJ_natCast_le_one 0 x

private lemma abs_besselJ_one_le_one (x : ℝ) : |besselJ 1 x| ≤ 1 := by
  simpa using abs_besselJ_natCast_le_one 1 x

private lemma mul_rpow_neg_half {x : ℝ} (hx : 0 < x) :
    x * x ^ (-(1 / 2 : ℝ)) = x ^ ((1 : ℝ) / 2) := by
  calc x * x ^ (-(1 / 2 : ℝ))
      = x ^ (1 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by rw [rpow_one]
    _ = x ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (rpow_add hx _ _).symm
    _ = x ^ ((1 : ℝ) / 2) := by norm_num

private lemma setIntegral_prod_comm {f : ℝ × ℝ → ℝ} {s t : Set ℝ}
    (hf : IntegrableOn f (s ×ˢ t) volume) :
    ∫ x in s, ∫ y in t, f (x, y) = ∫ y in t, ∫ x in s, f (x, y) := by
  have hf' : IntegrableOn f (s ×ˢ t) (volume.prod volume) := by
    simpa [← Measure.volume_eq_prod] using hf
  have hswap : IntegrableOn (fun p : ℝ × ℝ ↦ f p.swap) (t ×ˢ s) (volume.prod volume) := by
    simpa [Function.comp_def] using hf'.swap
  rw [← setIntegral_prod f hf', ← setIntegral_prod_swap s t f,
    setIntegral_prod (fun p : ℝ × ℝ ↦ f p.swap) hswap]
  simp only [Prod.swap_prod_mk]

/-! ### Section 1: Gaussian Hankel integral -/

private lemma integrableOn_mul_exp_neg_sq {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun k : ℝ ↦ k * exp (-t * k ^ 2)) (Ioi 0) := by
  let F : ℝ → ℝ := fun k ↦ -(2 * t)⁻¹ * exp (-t * k ^ 2)
  have hderiv : ∀ k : ℝ, HasDerivAt F (k * exp (-t * k ^ 2)) k := fun k ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -t * x ^ 2) (-t * (2 * k)) k := by
      simpa using (hasDerivAt_pow 2 k).const_mul (-t)
    refine (h1.exp.const_mul (-(2 * t)⁻¹)).congr_deriv ?_
    field_simp [ht.ne']
  have htend : Tendsto F atTop (𝓝 0) := by
    have hsq : Tendsto (fun k : ℝ ↦ t * k ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop ht
    have hcomp : (fun k : ℝ ↦ exp (-t * k ^ 2)) = fun k : ℝ ↦ exp (-(t * k ^ 2)) := by
      ext k; rw [neg_mul]
    have hexp : Tendsto (fun k : ℝ ↦ exp (-t * k ^ 2)) atTop (𝓝 0) := by
      rw [hcomp]; exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)
    simpa [F] using hexp.const_mul (-(2 * t)⁻¹)
  exact integrableOn_Ioi_deriv_of_nonneg (hderiv 0).continuousAt.continuousWithinAt
    (fun k _ ↦ hderiv k) (fun k hk ↦ mul_nonneg hk.le (exp_pos _).le) htend

/-- Integrability on `(0, ∞)` of the Gaussian Bessel integrand
`k ↦ k * besselJ 0 (k * r) * exp (-t * k ^ 2)` for `0 < t`. -/
theorem integrableOn_besselJ_zero_mul_exp_neg_sq {t : ℝ} (ht : 0 < t) (r : ℝ) :
    IntegrableOn (fun k : ℝ ↦ k * besselJ 0 (k * r) * exp (-t * k ^ 2)) (Ioi 0) := by
  have hcont : Continuous (fun k : ℝ ↦ k * besselJ 0 (k * r) * exp (-t * k ^ 2)) :=
    (continuous_id.mul (continuous_besselJ_zero.comp (continuous_id.mul continuous_const))).mul
      (by fun_prop)
  refine Integrable.mono' (integrableOn_mul_exp_neg_sq ht) hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k (hk : 0 < k)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hk, abs_of_pos (exp_pos _)]
  calc k * |besselJ 0 (k * r)| * exp (-t * k ^ 2)
      ≤ k * 1 * exp (-t * k ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_besselJ_zero_le_one (k * r)) hk.le) (exp_pos _).le
    _ = k * exp (-t * k ^ 2) := by ring

/-- Exact Gaussian Hankel integral:
`∫ k in Ioi 0, k * J_0(k * r) * exp (-t * k ^ 2) = (2 * t)⁻¹ * exp (-r ^ 2 / (4 * t))`
for `0 < t` and all `r : ℝ`. -/
theorem integral_besselJ_zero_mul_exp_neg_sq {t : ℝ} (ht : 0 < t) (r : ℝ) :
    ∫ k in Ioi (0 : ℝ), k * besselJ 0 (k * r) * exp (-t * k ^ 2) =
      (2 * t)⁻¹ * exp (-(r ^ 2) / (4 * t)) := by
  let h : ℝ → ℂ := fun k ↦ Complex.exp (-(t : ℂ) * (k : ℂ) ^ 2)
  let H : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun ξ ↦ Complex.exp (-(t : ℂ) * (‖ξ‖ : ℂ) ^ 2)
  have hH_polar : ∀ k > 0, ∀ φ,
      H (polarVec2D k φ) = h k * Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * φ) := by
    intro k hk φ; simp [H, h, norm_polarVec2D_of_nonneg hk.le]
  have hH_int : Integrable H volume := by
    rw [integrable_angularMode_iff hH_polar]
    have heq : (fun k : ℝ ↦ h k * (k : ℂ)) =
        fun k : ℝ ↦ Complex.ofRealCLM (k * exp (-t * k ^ 2)) := by
      ext k
      simp only [h, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_exp]
      push_cast; rw [mul_comm (Complex.exp _)]
    rw [heq]
    exact Complex.ofRealCLM.integrable_comp (integrableOn_mul_exp_neg_sq ht)
  have hmode := fourierPhysInv2D_angularMode_raw hH_polar hH_int r 0
  have hlhs : fourierPhysInv2D H (polarVec2D r 0) =
      (2 * (π : ℂ))⁻¹ * (((2 * t)⁻¹ * exp (-(r ^ 2) / (4 * t)) : ℝ) : ℂ) := by
    rw [fourierPhysInv2D_def]
    have hg : (∫ η : EuclideanSpace ℝ (Fin 2),
          Complex.exp (Complex.I * (⟪polarVec2D r 0, η⟫_ℝ : ℂ)) * H η) =
        ∫ η : EuclideanSpace ℝ (Fin 2),
          Complex.exp (-(t : ℂ) * ‖η‖ ^ 2 + Complex.I * ⟪polarVec2D r 0, η⟫_ℝ) := by
      congr 1 with η; simp only [H, ← Complex.exp_add]; congr 1; ring
    rw [hg, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (b := (t : ℂ))
      (by simpa using ht) Complex.I (polarVec2D r 0)]
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    have hnorm : ((‖polarVec2D r 0‖ : ℂ) ^ 2) = (r : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, norm_polarVec2D, sq_abs, Complex.ofReal_pow]
    rw [hfin]
    simp only [Nat.cast_ofNat, div_self (two_ne_zero' ℂ), Complex.cpow_one,
      Complex.I_sq, neg_one_mul]
    rw [hnorm, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hexp : Complex.exp (-((r : ℂ) ^ 2) / (4 * (t : ℂ))) =
        Complex.exp ((-(r ^ 2) / (4 * t) : ℝ) : ℂ) := by congr 1; push_cast; ring
    rw [← hexp]
    push_cast; field_simp [hpi, ht_ne]
  have hrhs_cast : hankelTransform 0 h r =
      ((∫ k in Ioi (0 : ℝ), k * besselJ 0 (k * r) * exp (-t * k ^ 2) : ℝ) : ℂ) := by
    rw [hankelTransform_def, ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm
      (integrableOn_besselJ_zero_mul_exp_neg_sq ht r)]
    refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
    simp only [h, Complex.ofRealCLM_apply, Int.cast_zero, Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast; ring
  have h2pi_ne : ((2 * (π : ℂ))⁻¹) ≠ 0 :=
    inv_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hmode' : (2 * (π : ℂ))⁻¹ * (((2 * t)⁻¹ * exp (-(r ^ 2) / (4 * t)) : ℝ) : ℂ) =
      (2 * (π : ℂ))⁻¹ *
        ((∫ k in Ioi (0 : ℝ), k * besselJ 0 (k * r) * exp (-t * k ^ 2) : ℝ) : ℂ) := by
    simpa [hlhs, hrhs_cast] using hmode
  exact Complex.ofReal_injective (mul_left_cancel₀ h2pi_ne hmode').symm

/-! ### Section 2: Sonin–Pólya decay of `J_0` and rational Hankel integrals -/

private lemma exists_abs_besselJ_zero_le_rpow_neg_half :
    ∃ C ≥ 0, ∀ y > 0, |besselJ 0 y| ≤ C * y ^ (-(1 / 2 : ℝ)) := by
  let u : ℝ → ℝ := fun y ↦ √y * besselJ 0 y
  let q : ℝ → ℝ := fun y ↦ 1 + 1 / (4 * y ^ 2)
  let E : ℝ → ℝ := fun y ↦ q y * (u y) ^ 2 + (deriv u y) ^ 2
  have hu_diff : DifferentiableOn ℝ u (Ioi 0) :=
    contDiffOn_sqrt_mul_besselJ_zero.differentiableOn (by simp)
  have hdu_diff : DifferentiableOn ℝ (deriv u) (Ioi 0) :=
    (contDiffOn_sqrt_mul_besselJ_zero.deriv_of_isOpen isOpen_Ioi (m := 1)
      (by simp)).differentiableOn one_ne_zero
  have hE_deriv : ∀ y ∈ Ioi (0 : ℝ),
      HasDerivAt E (-(1 / (2 * y ^ 3)) * (u y) ^ 2) y := fun y (hy : 0 < y) ↦ by
    have hq_d : HasDerivAt q (-(1 / (2 * y ^ 3))) y := by
      have hp : HasDerivAt (fun z : ℝ ↦ 4 * z ^ 2) (4 * (2 * y)) y := by
        simpa using (hasDerivAt_pow 2 y).const_mul 4
      have hd : HasDerivAt (fun z : ℝ ↦ 1 / (4 * z ^ 2)) (-(4 * (2 * y)) / (4 * y ^ 2) ^ 2) y :=
        (hp.inv (by positivity : 4 * y ^ 2 ≠ 0)).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by simp [one_div])
      refine (hd.const_add 1).congr_deriv ?_
      field_simp [hy.ne']; ring
    have hu_d : HasDerivAt u (deriv u y) y :=
      ((hu_diff y hy).differentiableAt (Ioi_mem_nhds hy)).hasDerivAt
    have hdu_d : HasDerivAt (deriv u) (-q y * u y) y := by
      have hode := sqrt_mul_besselJ_zero_liouville_ode hy
      rw [iteratedDeriv_succ, iteratedDeriv_one] at hode
      exact ((hdu_diff y hy).differentiableAt (Ioi_mem_nhds hy)).hasDerivAt.congr_deriv
        (by dsimp [q, u]; linarith)
    refine ((hq_d.mul (hu_d.pow 2)).add (hdu_d.pow 2)).congr_deriv ?_
    dsimp only [Pi.pow_apply]; ring
  have hE_anti : AntitoneOn E (Ici 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun y ↦ -(1 / (2 * y ^ 3)) * (u y) ^ 2) (convex_Ici 1) ?_ ?_ ?_
    · exact fun y (hy : 1 ≤ y) ↦
        (hE_deriv y (zero_lt_one.trans_le hy)).continuousAt.continuousWithinAt
    · exact fun y hy ↦ (hE_deriv y (zero_lt_one.trans_le (interior_subset hy))).hasDerivWithinAt
    · intro y hy
      have hy0 : 0 < y := zero_lt_one.trans_le (interior_subset hy)
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity : 0 ≤ 1 / (2 * y ^ 3))) (sq_nonneg _)
  let C₀ : ℝ := √(max (E 1) 1)
  have hC₀_ge1 : 1 ≤ C₀ := by
    have : (1 : ℝ) ≤ max (E 1) 1 := le_max_right _ _
    have hsq := Real.sqrt_le_sqrt this
    simp only [Real.sqrt_one] at hsq
    exact hsq
  refine ⟨C₀, zero_le_one.trans hC₀_ge1, fun y hy ↦ ?_⟩
  by_cases hy1 : 1 ≤ y
  · have hq_ge : 1 ≤ q y := le_add_of_nonneg_right (by positivity)
    have hsq : (u y) ^ 2 ≤ C₀ ^ 2 := by
      calc (u y) ^ 2
          ≤ q y * (u y) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hq_ge
        _ ≤ E y := le_add_of_nonneg_right (sq_nonneg _)
        _ ≤ E 1 := hE_anti (mem_Ici.mpr le_rfl) hy1 hy1
        _ ≤ max (E 1) 1 := le_max_left _ _
        _ = C₀ ^ 2 := (sq_sqrt (le_trans zero_le_one (le_max_right _ _))).symm
    have hu_le : |u y| ≤ C₀ := abs_le.mpr (abs_le_of_sq_le_sq' hsq (zero_le_one.trans hC₀_ge1))
    rw [show |u y| = √y * |besselJ 0 y| by
        dsimp [u]; rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]] at hu_le
    rw [rpow_neg hy.le, ← sqrt_eq_rpow, ← div_eq_mul_inv]
    exact (le_div_iff₀' (sqrt_pos.mpr hy)).mpr hu_le
  · push Not at hy1
    have hy_neg : 1 ≤ y ^ (-(1 / 2 : ℝ)) := by
      rw [rpow_neg hy.le, one_le_inv₀ (Real.rpow_pos_of_pos hy _)]
      exact Real.rpow_le_one hy.le hy1.le (by positivity)
    calc |besselJ 0 y|
        ≤ 1 * 1 := by linarith [abs_besselJ_zero_le_one y]
      _ ≤ C₀ * y ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul hC₀_ge1 hy_neg zero_le_one (zero_le_one.trans hC₀_ge1)

private lemma integrableOn_rpow_half_div_add_sq {m : ℝ} (hm : m ≠ 0) :
    IntegrableOn (fun k : ℝ ↦ k ^ ((1 : ℝ) / 2) / (k ^ 2 + m ^ 2)) (Ioi 0) := by
  have hm_pos : ∀ k : ℝ, 0 < k ^ 2 + m ^ 2 := fun k ↦ by positivity
  have hc : Continuous (fun k : ℝ ↦ k ^ ((1 : ℝ) / 2) / (k ^ 2 + m ^ 2)) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).div (by fun_prop) fun k ↦
      (hm_pos k).ne'
  have h1 : IntegrableOn (fun k : ℝ ↦ k ^ ((1 : ℝ) / 2) / (k ^ 2 + m ^ 2)) (Ioc 0 1) :=
    hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun k : ℝ ↦ k ^ ((1 : ℝ) / 2) / (k ^ 2 + m ^ 2)) (Ioi 1) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1)
      zero_lt_one) hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k (hk : 1 < k)
    have hk0 : 0 < k := zero_lt_one.trans hk
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (rpow_nonneg hk0.le _) (hm_pos k).le)]
    calc k ^ ((1 : ℝ) / 2) / (k ^ 2 + m ^ 2)
        ≤ k ^ ((1 : ℝ) / 2) / k ^ 2 :=
          div_le_div_of_nonneg_left (rpow_nonneg hk0.le _) (by positivity)
            (le_add_of_nonneg_right (sq_nonneg m))
      _ = k ^ ((1 : ℝ) / 2) / k ^ (2 : ℝ) := by norm_cast
      _ = k ^ (-(3 / 2 : ℝ)) := by rw [← rpow_sub hk0]; congr 1; norm_num
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  exact h1.union h2

/-- Integrability on `(0, ∞)` of `k ↦ k * besselJ 0 (k * r) / (k ^ 2 + m ^ 2)` for `m ≠ 0` and
`0 < r`. -/
theorem integrableOn_besselJ_zero_mul_div_add_sq {m r : ℝ} (hm : m ≠ 0) (hr : 0 < r) :
    IntegrableOn (fun k : ℝ ↦ k * besselJ 0 (k * r) / (k ^ 2 + m ^ 2)) (Ioi 0) := by
  obtain ⟨C, _, hC⟩ := exists_abs_besselJ_zero_le_rpow_neg_half
  have hcont : Continuous (fun k : ℝ ↦ k * besselJ 0 (k * r) / (k ^ 2 + m ^ 2)) :=
    (continuous_id.mul (continuous_besselJ_zero.comp (continuous_id.mul continuous_const))).div
      (by fun_prop) fun k ↦ by positivity
  refine Integrable.mono' ((integrableOn_rpow_half_div_add_sq hm).const_mul
      (C * r ^ (-(1 / 2 : ℝ)))) hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k (hk : 0 < k)
  have hden : 0 < k ^ 2 + m ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hk, abs_of_pos hden]
  have hJ := hC (k * r) (mul_pos hk hr)
  rw [mul_rpow hk.le hr.le] at hJ
  calc k * |besselJ 0 (k * r)| / (k ^ 2 + m ^ 2)
      ≤ k * (C * (k ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)))) / (k ^ 2 + m ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJ hk.le) hden.le
    _ = C * r ^ (-(1 / 2 : ℝ)) * ((k * k ^ (-(1 / 2 : ℝ))) / (k ^ 2 + m ^ 2)) := by ring
    _ = C * r ^ (-(1 / 2 : ℝ)) * (k ^ ((1 : ℝ) / 2) / (k ^ 2 + m ^ 2)) := by
        rw [mul_rpow_neg_half hk]

private lemma hasDerivAt_neg_inv_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -a⁻¹ * exp (-x * a)) (exp (-t * a)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -x * a) (-a) t := by
    simpa using ((hasDerivAt_id' t).neg.mul_const a)
  refine (h1.exp.const_mul (-a⁻¹)).congr_deriv ?_
  field_simp [ha.ne']

private lemma tendsto_neg_inv_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ -a⁻¹ * exp (-x * a)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun x : ℝ ↦ x * a) atTop atTop := tendsto_id.atTop_mul_const ha
  have hcomp : (fun x : ℝ ↦ exp (-x * a)) = fun x : ℝ ↦ exp (-(x * a)) := by
    ext x; rw [neg_mul]
  have hexp : Tendsto (fun x : ℝ ↦ exp (-x * a)) atTop (𝓝 0) := by
    rw [hcomp]; exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)
  simpa using hexp.const_mul (-a⁻¹)

private lemma integrableOn_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ exp (-t * a)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg
    (hasDerivAt_neg_inv_mul_exp_neg_mul ha 0).continuousAt.continuousWithinAt
    (fun t _ ↦ hasDerivAt_neg_inv_mul_exp_neg_mul ha t)
    (fun _ _ ↦ (exp_pos _).le) (tendsto_neg_inv_mul_exp_neg_mul ha)

private lemma integral_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), exp (-t * a) = a⁻¹ := by
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto
    (hasDerivAt_neg_inv_mul_exp_neg_mul ha 0).continuousAt.continuousWithinAt
    (fun t _ ↦ hasDerivAt_neg_inv_mul_exp_neg_mul ha t)
    (integrableOn_exp_neg_mul ha) (tendsto_neg_inv_mul_exp_neg_mul ha)

/-- Exact zeroth-order rational Hankel integral:
`∫ k in Ioi 0, k * J_0(k * r) / (k ^ 2 + m ^ 2) = K_0(m * r)` for `0 < m` and `0 < r`. -/
theorem integral_besselJ_zero_mul_div_add_sq {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    ∫ k in Ioi (0 : ℝ), k * besselJ 0 (k * r) / (k ^ 2 + m ^ 2) = besselK 0 (m * r) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ p.2 * besselJ 0 (p.2 * r) * exp (-p.1 * (p.2 ^ 2 + m ^ 2))
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hf_meas : AEStronglyMeasurable f (μ.prod μ) :=
    ((continuous_snd.mul (continuous_besselJ_zero.comp (continuous_snd.mul continuous_const))).mul
      (by fun_prop)).aestronglyMeasurable
  have hf_prod : Integrable f (μ.prod μ) := by
    rw [integrable_prod_iff' hf_meas]
    refine ⟨Eventually.of_forall fun k ↦ ?_, ?_⟩
    · dsimp only [f]
      exact (integrableOn_exp_neg_mul (by positivity : 0 < k ^ 2 + m ^ 2)).const_mul _
    · have hnorm_eq : (fun k : ℝ ↦ ∫ t : ℝ, ‖f (t, k)‖ ∂μ) =
          fun k : ℝ ↦ |k * besselJ 0 (k * r)| / (k ^ 2 + m ^ 2) := by
        ext k
        simp only [f, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
        rw [integral_const_mul, integral_exp_neg_mul (by positivity), div_eq_mul_inv]
      rw [hnorm_eq]
      refine ((integrableOn_besselJ_zero_mul_div_add_sq hm.ne' hr).norm).congr
        (ae_of_all _ fun k ↦ ?_)
      dsimp only; rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < k ^ 2 + m ^ 2)]
  have hμ_prod : μ.prod μ = (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ Ioi 0) := by
    dsimp only [μ]; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hf_prod_set : IntegrableOn f (Ioi 0 ×ˢ Ioi 0) volume := by
    rw [IntegrableOn, ← hμ_prod]; exact hf_prod
  have hswap := setIntegral_prod_comm hf_prod_set
  have hk_inner : (∫ k in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), f (t, k)) =
      ∫ k in Ioi (0 : ℝ), k * besselJ 0 (k * r) / (k ^ 2 + m ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
    dsimp only [f]; rw [integral_const_mul, integral_exp_neg_mul (by positivity), div_eq_mul_inv]
  have ht_inner : (∫ t in Ioi (0 : ℝ), ∫ k in Ioi (0 : ℝ), f (t, k)) =
      ∫ t in Ioi (0 : ℝ), exp (-t * m ^ 2) * ((2 * t)⁻¹ * exp (-(r ^ 2) / (4 * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hsplit : (fun k : ℝ ↦ f (t, k)) =
        fun k : ℝ ↦ exp (-t * m ^ 2) * (k * besselJ 0 (k * r) * exp (-t * k ^ 2)) := by
      ext k; dsimp only [f]
      rw [show -t * (k ^ 2 + m ^ 2) = -t * m ^ 2 + -t * k ^ 2 by ring, exp_add]; ring
    rw [hsplit, integral_const_mul, integral_besselJ_zero_mul_exp_neg_sq ht r]
  have hc_pos : 0 < r / (2 * m) := by positivity
  let c : ℝ := r / (2 * m)
  have himg : (fun u : ℝ ↦ c * u) '' Ioi 0 = Ioi 0 := by
    ext t; constructor
    · rintro ⟨u, hu, rfl⟩; exact mul_pos hc_pos hu
    · intro ht; exact ⟨t / c, div_pos ht hc_pos, mul_div_cancel₀ t hc_pos.ne'⟩
  have hsub : (∫ t in Ioi (0 : ℝ),
        exp (-t * m ^ 2) * ((2 * t)⁻¹ * exp (-(r ^ 2) / (4 * t)))) =
      besselK 0 (m * r) := by
    conv_lhs =>
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun u _ ↦ ((hasDerivAt_id' u).const_mul c).hasDerivWithinAt)
        (mul_right_injective₀ hc_pos.ne').injOn]
    rw [besselK_eq_basset_integral 0 (mul_pos hm hr), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [smul_eq_mul, mul_one, abs_of_pos hc_pos, zero_sub, rpow_neg_one]
    have hcoeff : c * (2 * (c * u))⁻¹ = (1 / 2 : ℝ) * u⁻¹ := by
      rw [show c * (2 * (c * u))⁻¹ = (c * c⁻¹) * ((1 / 2 : ℝ) * u⁻¹) by ring,
        mul_inv_cancel₀ hc_pos.ne', one_mul]
    have hexp : exp (-(c * u) * m ^ 2) * exp (-(r ^ 2) / (4 * (c * u))) =
        exp (-(m * r / 2) * (u + u⁻¹)) := by
      rw [← exp_add]; congr 1; dsimp [c]; field_simp [hm.ne', hr.ne', hu.ne']; ring
    rw [show c * (exp (-(c * u) * m ^ 2) * ((2 * (c * u))⁻¹ * exp (-(r ^ 2) / (4 * (c * u))))) =
        (c * (2 * (c * u))⁻¹) * (exp (-(c * u) * m ^ 2) * exp (-(r ^ 2) / (4 * (c * u)))) by ring,
      hcoeff, hexp]; ring
  exact hk_inner.symm.trans (hswap.symm.trans (ht_inner.trans hsub))

private lemma integrableOn_inv_add_sq {m : ℝ} (hm : m ≠ 0) :
    IntegrableOn (fun k : ℝ ↦ (k ^ 2 + m ^ 2)⁻¹) (Ioi 0) := by
  have hm_pos : ∀ k : ℝ, 0 < k ^ 2 + m ^ 2 := fun k ↦ by positivity
  have hc : Continuous (fun k : ℝ ↦ (k ^ 2 + m ^ 2)⁻¹) :=
    (by fun_prop : Continuous fun k : ℝ ↦ k ^ 2 + m ^ 2).inv₀ fun k ↦ (hm_pos k).ne'
  have h1 : IntegrableOn (fun k : ℝ ↦ (k ^ 2 + m ^ 2)⁻¹) (Ioc 0 1) :=
    hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun k : ℝ ↦ (k ^ 2 + m ^ 2)⁻¹) (Ioi 1) := by
    refine Integrable.mono'
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one)
      hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k (hk : 1 < k)
    have hk0 : 0 < k := zero_lt_one.trans hk
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hm_pos k).le),
      rpow_neg hk0.le, show k ^ (2 : ℝ) = k ^ (2 : ℕ) by norm_cast]
    exact inv_anti₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg m))
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  exact h1.union h2

/-- Integrability on `(0, ∞)` of `k ↦ besselJ 1 (k * r) / (k ^ 2 + m ^ 2)` for `m ≠ 0` and all
`r : ℝ`. -/
theorem integrableOn_besselJ_one_div_add_sq (m r : ℝ) (hm : m ≠ 0) :
    IntegrableOn (fun k : ℝ ↦ besselJ 1 (k * r) / (k ^ 2 + m ^ 2)) (Ioi 0) := by
  have hcont : Continuous (fun k : ℝ ↦ besselJ 1 (k * r) / (k ^ 2 + m ^ 2)) :=
    (continuous_besselJ_one.comp (continuous_id.mul continuous_const)).div
      (by fun_prop) fun k ↦ by positivity
  refine Integrable.mono' (integrableOn_inv_add_sq hm) hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k _
  have hden : 0 < k ^ 2 + m ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr hden.le) (abs_besselJ_one_le_one (k * r))

/-- Exact first-order rational Hankel integral:
`∫ k in Ioi 0, J_1(k * r) / (k ^ 2 + m ^ 2) = 1 / (m ^ 2 * r) - K_1(m * r) / m`
for `0 < m` and `0 < r`. -/
theorem integral_besselJ_one_div_add_sq {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    ∫ k in Ioi (0 : ℝ), besselJ 1 (k * r) / (k ^ 2 + m ^ 2) =
      1 / (m ^ 2 * r) - besselK 1 (m * r) / m := by
  let F : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2 * besselJ 0 (p.2 * p.1) / (p.2 ^ 2 + m ^ 2)
  have hF_cont : Continuous F :=
    ((continuous_fst.mul continuous_snd).mul
      (continuous_besselJ_zero.comp (continuous_snd.mul continuous_fst))).div
      (by fun_prop) fun p ↦ by positivity
  obtain ⟨C, _, hC⟩ := exists_abs_besselJ_zero_le_rpow_neg_half
  have hbound_prod : IntegrableOn
      (fun p : ℝ × ℝ ↦ C * p.1 ^ ((1 : ℝ) / 2) * (p.2 ^ ((1 : ℝ) / 2) / (p.2 ^ 2 + m ^ 2)))
      (Ioc 0 r ×ˢ Ioi 0) volume := by
    have hs_int : IntegrableOn (fun s : ℝ ↦ C * s ^ ((1 : ℝ) / 2)) (Ioc 0 r) := by
      have hc : ContinuousOn (fun s : ℝ ↦ C * s ^ ((1 : ℝ) / 2)) (Icc 0 r) :=
        continuousOn_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).continuousOn
      exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hμ : (volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioi 0)) =
        (volume : Measure (ℝ × ℝ)).restrict (Ioc 0 r ×ˢ Ioi 0) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [IntegrableOn, ← hμ]
    exact hs_int.mul_prod (integrableOn_rpow_half_div_add_sq hm.ne')
  have hF_prod : IntegrableOn F (Ioc 0 r ×ˢ Ioi 0) volume := by
    refine Integrable.mono' hbound_prod hF_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
    have hs : 0 < p.1 := hp.1.1
    have hk : 0 < p.2 := hp.2
    have hden : 0 < p.2 ^ 2 + m ^ 2 := by positivity
    have hJ := hC (p.2 * p.1) (mul_pos hk hs)
    rw [mul_rpow hk.le hs.le] at hJ
    rw [Real.norm_eq_abs]; dsimp only [F]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hs, abs_of_pos hk, abs_of_pos hden]
    calc p.1 * p.2 * |besselJ 0 (p.2 * p.1)| / (p.2 ^ 2 + m ^ 2)
        ≤ p.1 * p.2 * (C * (p.2 ^ (-(1 / 2 : ℝ)) * p.1 ^ (-(1 / 2 : ℝ)))) /
            (p.2 ^ 2 + m ^ 2) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hJ (mul_pos hs hk).le) hden.le
      _ = C * (p.1 * p.1 ^ (-(1 / 2 : ℝ))) *
            ((p.2 * p.2 ^ (-(1 / 2 : ℝ))) / (p.2 ^ 2 + m ^ 2)) := by ring
      _ = C * p.1 ^ ((1 : ℝ) / 2) * (p.2 ^ ((1 : ℝ) / 2) / (p.2 ^ 2 + m ^ 2)) := by
          rw [mul_rpow_neg_half hs, mul_rpow_neg_half hk]
  have hswap := setIntegral_prod_comm hF_prod
  have hk_outer : (∫ k in Ioi (0 : ℝ), ∫ s in Ioc 0 r, F (s, k)) =
      r * ∫ k in Ioi (0 : ℝ), besselJ 1 (k * r) / (k ^ 2 + m ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun k (hk : 0 < k) ↦ ?_
    have hd : ∀ s ∈ uIcc 0 r,
        HasDerivAt (fun x : ℝ ↦ x * besselJ 1 (k * x) / (k ^ 2 + m ^ 2)) (F (s, k)) s := by
      intro s _
      have h1 : HasDerivAt (fun x : ℝ ↦ (k * x) * besselJ 1 (k * x))
          ((k * s * besselJ 0 (k * s)) * k) s :=
        (hasDerivAt_mul_besselJ_one (k * s)).comp s
          (by simpa using (hasDerivAt_id' s).const_mul k)
      have h2 : HasDerivAt (fun x : ℝ ↦ ((k * x) * besselJ 1 (k * x)) / (k * (k ^ 2 + m ^ 2)))
          (F (s, k)) s := by
        refine (h1.div_const (k * (k ^ 2 + m ^ 2))).congr_deriv ?_
        dsimp only [F]; field_simp [hk.ne']
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
      dsimp only; field_simp [hk.ne']
    have hint : IntervalIntegrable (fun s : ℝ ↦ F (s, k)) volume 0 r :=
      (hF_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 r
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    rw [intervalIntegral.integral_of_le hr.le] at heval
    simp only [zero_mul, zero_div, sub_zero] at heval
    rw [heval]; ring
  have hs_eval : ∀ s ∈ Ioc 0 r, ∫ k in Ioi (0 : ℝ), F (s, k) = s * besselK 0 (m * s) :=
    fun s hs ↦ by
      have hmul : (fun k : ℝ ↦ F (s, k)) =
          fun k : ℝ ↦ s * (k * besselJ 0 (k * s) / (k ^ 2 + m ^ 2)) := by
        ext k; dsimp only [F]; ring
      rw [hmul, integral_const_mul, integral_besselJ_zero_mul_div_add_sq hm hs.1]
  have hs_outer : (∫ s in Ioc 0 r, ∫ k in Ioi (0 : ℝ), F (s, k)) =
      ∫ s in Ioc 0 r, s * besselK 0 (m * s) :=
    setIntegral_congr_fun measurableSet_Ioc hs_eval
  have hs_int : IntervalIntegrable (fun s : ℝ ↦ s * besselK 0 (m * s)) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    have hμ : (volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioi 0)) =
        (volume : Measure (ℝ × ℝ)).restrict (Ioc 0 r ×ˢ Ioi 0) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hprod' : Integrable F ((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioi 0))) := by
      rw [hμ]; exact hF_prod
    exact hprod'.integral_prod_left.congr
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by dsimp only; exact hs_eval s hs)
  let G : ℝ → ℝ := fun s ↦ -s * besselK 1 (m * s) / m
  have hG_deriv : ∀ {s : ℝ}, 0 < s → HasDerivAt G (s * besselK 0 (m * s)) s := fun {s} hs ↦ by
    have hms : 0 < m * s := mul_pos hm hs
    have hrec := besselK_add_one_sub_besselK_sub_one 1 hms
    have h1 : (1 + 1 : ℝ) = 2 := by norm_num
    have h0 : (1 - 1 : ℝ) = 0 := by norm_num
    rw [h1, h0] at hrec
    have hk_d := (hasDerivAt_besselK 1 hms).comp s (by simpa using (hasDerivAt_id' s).const_mul m)
    refine (((hasDerivAt_id' s).neg.mul hk_d).div_const m).congr_deriv ?_
    rw [h1, h0]
    have hK2 : besselK 2 (m * s) = besselK 0 (m * s) + 2 / (m * s) * besselK 1 (m * s) := by
      linarith
    dsimp only [Function.comp_def, Pi.neg_apply, id_eq]
    rw [hK2]; field_simp [hm.ne', hs.ne']; ring
  have hG_zero : Tendsto G (𝓝[>] 0) (𝓝 (-1 / m ^ 2)) := by
    have ht1 : Tendsto (fun x : ℝ ↦ x ^ (1 : ℝ) * besselK 1 x) (𝓝[>] 0)
        (𝓝 ((2 : ℝ) ^ (1 - 1 : ℝ) * Gamma 1)) :=
      tendsto_rpow_mul_besselK_nhdsGT_zero one_pos
    rw [show ((2 : ℝ) ^ (1 - 1 : ℝ) * Gamma 1) = 1 by simp [Gamma_one]] at ht1
    have hms : Tendsto (fun s : ℝ ↦ m * s) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const_mul m).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans
          (by simp))
        (eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ mul_pos hm hs)
    have ht2 : Tendsto (fun s : ℝ ↦ (m * s) * besselK 1 (m * s)) (𝓝[>] 0) (𝓝 1) :=
      (ht1.comp hms).congr' (eventually_of_mem self_mem_nhdsWithin fun s _ ↦ by
        rw [Function.comp_apply, rpow_one])
    have hG_eq : G = fun s : ℝ ↦ -((m * s) * besselK 1 (m * s)) / m ^ 2 := funext fun s ↦ by
      dsimp only [G]; field_simp [hm.ne']
    rw [hG_eq]
    simpa using (ht2.neg.div_const (m ^ 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr
    (fun s hs ↦ hG_deriv hs.1) hs_int hG_zero (hG_deriv hr).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_of_le hr.le] at hftc
  have hcomb : r * ∫ k in Ioi (0 : ℝ), besselJ 1 (k * r) / (k ^ 2 + m ^ 2) = G r - -1 / m ^ 2 :=
    hk_outer.symm.trans (hswap.symm.trans (hs_outer.trans hftc))
  dsimp only [G] at hcomb
  field_simp [hr.ne', hm.ne'] at hcomb ⊢
  linarith

private lemma besselJ_two_mul_div_add_sq_eq (m : ℝ) {r : ℝ} (hr : 0 < r) :
    (fun k : ℝ ↦ k * besselJ 2 (k * r) / (k ^ 2 + m ^ 2)) =
      fun k : ℝ ↦ (2 / r) * (besselJ 1 (k * r) / (k ^ 2 + m ^ 2)) -
        k * besselJ 0 (k * r) / (k ^ 2 + m ^ 2) := by
  ext k
  have hrec := two_mul_self_mul_besselJ 1 (k * r)
  rw [show (1 - 1 : ℝ) = 0 by norm_num, show (1 + 1 : ℝ) = 2 by norm_num] at hrec
  have hmul : k * besselJ 2 (k * r) = (2 / r) * besselJ 1 (k * r) - k * besselJ 0 (k * r) := by
    field_simp [hr.ne']; linear_combination -hrec
  rw [hmul]; ring

/-- Integrability on `(0, ∞)` of `k ↦ k * besselJ 2 (k * r) / (k ^ 2 + m ^ 2)` for `m ≠ 0` and
`0 < r`. -/
theorem integrableOn_besselJ_two_mul_div_add_sq {m r : ℝ} (hm : m ≠ 0) (hr : 0 < r) :
    IntegrableOn (fun k : ℝ ↦ k * besselJ 2 (k * r) / (k ^ 2 + m ^ 2)) (Ioi 0) := by
  rw [besselJ_two_mul_div_add_sq_eq m hr]
  exact ((integrableOn_besselJ_one_div_add_sq m r hm).const_mul (2 / r)).sub
    (integrableOn_besselJ_zero_mul_div_add_sq hm hr)

/-- Exact second-order rational Hankel integral:
`∫ k in Ioi 0, k * J_2(k * r) / (k ^ 2 + m ^ 2) = 2 / (m ^ 2 * r ^ 2) - K_2(m * r)`
for `0 < m` and `0 < r`. -/
theorem integral_besselJ_two_mul_div_add_sq {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    ∫ k in Ioi (0 : ℝ), k * besselJ 2 (k * r) / (k ^ 2 + m ^ 2) =
      2 / (m ^ 2 * r ^ 2) - besselK 2 (m * r) := by
  rw [besselJ_two_mul_div_add_sq_eq m hr,
    integral_sub ((integrableOn_besselJ_one_div_add_sq m r hm.ne').const_mul (2 / r))
      (integrableOn_besselJ_zero_mul_div_add_sq hm.ne' hr),
    integral_const_mul, integral_besselJ_one_div_add_sq hm hr,
    integral_besselJ_zero_mul_div_add_sq hm hr]
  have hK := besselK_add_one_sub_besselK_sub_one 1 (mul_pos hm hr)
  rw [show (1 + 1 : ℝ) = 2 by norm_num, show (1 - 1 : ℝ) = 0 by norm_num] at hK
  have hK2 : besselK 2 (m * r) = besselK 0 (m * r) + 2 / (m * r) * besselK 1 (m * r) := by
    linarith
  rw [hK2]; field_simp [hr.ne', hm.ne']; ring

end Real

/-! ### Section 3: Order-`0` and order-`2` Hankel transforms and angular matrix integrals -/

namespace MeasureTheory

/-- Order-`0` Hankel transform of `k ↦ (k ^ 2 + m ^ 2)⁻¹`:
`K_0(m * r)` for `0 < m` and `0 < r`. -/
theorem hankelTransform_zero_inv_add_sq {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    hankelTransform 0 (fun k : ℝ ↦ ((k ^ 2 + m ^ 2)⁻¹ : ℂ)) r = (Real.besselK 0 (m * r) : ℂ) := by
  rw [hankelTransform_def, show (fun k : ℝ ↦ ((k ^ 2 + m ^ 2)⁻¹ : ℂ) *
        (Real.besselJ ((0 : ℤ) : ℝ) (k * r) : ℂ) * (k : ℂ)) =
      fun k : ℝ ↦ Complex.ofRealCLM (k * Real.besselJ 0 (k * r) / (k ^ 2 + m ^ 2)) from funext
      fun k ↦ by
        simp only [Int.cast_zero, Complex.ofRealCLM_apply, Complex.ofReal_mul, div_eq_mul_inv,
          Complex.ofReal_inv]
        push_cast; ring,
    Complex.ofRealCLM.integral_comp_comm
      (Real.integrableOn_besselJ_zero_mul_div_add_sq hm.ne' hr),
    Real.integral_besselJ_zero_mul_div_add_sq hm hr]
  rfl

/-- Order-`2` Hankel transform of `k ↦ (k ^ 2 + m ^ 2)⁻¹`:
`2 / (m ^ 2 * r ^ 2) - K_2(m * r)` for `0 < m` and `0 < r`. -/
theorem hankelTransform_two_inv_add_sq {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    hankelTransform 2 (fun k : ℝ ↦ ((k ^ 2 + m ^ 2)⁻¹ : ℂ)) r =
      ((2 / (m ^ 2 * r ^ 2) - Real.besselK 2 (m * r) : ℝ) : ℂ) := by
  rw [hankelTransform_def, show (fun k : ℝ ↦ ((k ^ 2 + m ^ 2)⁻¹ : ℂ) *
        (Real.besselJ ((2 : ℤ) : ℝ) (k * r) : ℂ) * (k : ℂ)) =
      fun k : ℝ ↦ Complex.ofRealCLM (k * Real.besselJ 2 (k * r) / (k ^ 2 + m ^ 2)) from funext
      fun k ↦ by
        simp only [Int.cast_ofNat, Complex.ofRealCLM_apply, Complex.ofReal_mul, div_eq_mul_inv,
          Complex.ofReal_inv]
        push_cast; ring,
    Complex.ofRealCLM.integral_comp_comm (Real.integrableOn_besselJ_two_mul_div_add_sq hm.ne' hr),
    Real.integral_besselJ_two_mul_div_add_sq hm hr]
  rfl

private lemma intervalIntegrable_exp_angular_add (n : ℤ) (k r φ : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦
      Complex.exp (Complex.I * ((n : ℂ) * θ + ((k * r : ℝ) : ℂ) * Real.cos (θ - φ))))
      volume 0 (2 * π) :=
  (by fun_prop : Continuous fun θ : ℝ ↦
    Complex.exp (Complex.I * ((n : ℂ) * θ + ((k * r : ℝ) : ℂ) * Real.cos (θ - φ))))
    |>.intervalIntegrable 0 (2 * π)

private lemma cexp_angular_mul (n : ℤ) (k r φ θ : ℝ) :
    Complex.exp (Complex.I * ((n : ℂ) * θ + ((k * r : ℝ) : ℂ) * Real.cos (θ - φ))) =
      Complex.exp (Complex.I * (k * r * Real.cos (θ - φ))) *
        Complex.exp (Complex.I * (n : ℂ) * θ) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma integral_exp_angular_two (n : ℤ) (hn : n = 2 ∨ n = -2) (k r φ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π),
        Complex.exp (Complex.I * ((n : ℂ) * θ + ((k * r : ℝ) : ℂ) * Real.cos (θ - φ))) =
      -2 * (π : ℂ) * Complex.exp (Complex.I * (n : ℂ) * φ) * (Real.besselJ 2 (k * r) : ℂ) := by
  rw [Complex.integral_exp_angular_add_besselJ_zero_two_pi n φ ((k * r : ℝ) : ℂ)]
  have hI : Complex.I ^ n = -1 := by
    rcases hn with rfl | rfl
    · simp [Complex.I_sq]
    · simp [zpow_neg, Complex.I_sq]
  have hJ : Complex.besselJ (n : ℂ) ((k * r : ℝ) : ℂ) = (Real.besselJ 2 (k * r) : ℂ) := by
    rw [← Real.ofReal_besselJ_intCast n (k * r)]
    rcases hn with rfl | rfl
    · rfl
    · rw [Real.besselJ_neg_int 2 (k * r)]; simp
  rw [hI, hJ]; ring

/-- Angular harmonic matrix integral for `cos θ ^ 2 - 1 / 2`:
`∫ θ in 0..2π, exp (i * k * r * cos (θ - φ)) * (cos θ ^ 2 - 1 / 2) =`
`-π * J_2(k * r) * cos (2 * φ)`. -/
theorem integral_cexp_cos_sq_sub_half (k r φ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π),
        Complex.exp (Complex.I * (k * r * Real.cos (θ - φ))) *
          ((Real.cos θ ^ 2 - 1 / 2 : ℝ) : ℂ) =
      -(Real.pi : ℂ) * (Real.besselJ 2 (k * r) : ℂ) * ((Real.cos (2 * φ) : ℝ) : ℂ) := by
  have heq : (fun θ : ℝ ↦ Complex.exp (Complex.I * (k * r * Real.cos (θ - φ))) *
        ((Real.cos θ ^ 2 - 1 / 2 : ℝ) : ℂ)) =
      fun θ : ℝ ↦ (4 : ℂ)⁻¹ *
        (Complex.exp (Complex.I * ((2 : ℤ) * θ + ((k * r : ℝ) : ℂ) * Real.cos (θ - φ))) +
         Complex.exp (Complex.I * ((-2 : ℤ) * θ + ((k * r : ℝ) : ℂ) * Real.cos (θ - φ)))) := by
    ext θ
    have hcos_sq : ((Real.cos θ ^ 2 - 1 / 2 : ℝ) : ℂ) =
        (4 : ℂ)⁻¹ * (Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * θ) +
          Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * θ)) := by
      have h1 : Real.cos θ ^ 2 - 1 / 2 = Real.cos (2 * θ) / 2 := by rw [Real.cos_two_mul]; ring
      rw [h1, Complex.ofReal_div, Complex.ofReal_cos, Complex.cos,
        show Complex.I * ((2 : ℤ) : ℂ) * θ = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show Complex.I * ((-2 : ℤ) : ℂ) * θ = -(((2 * θ : ℝ) : ℂ) * Complex.I) by
          push_cast; ring]
      push_cast; ring_nf
    rw [hcos_sq, cexp_angular_mul 2, cexp_angular_mul (-2)]; ring
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (intervalIntegrable_exp_angular_add 2 k r φ)
      (intervalIntegrable_exp_angular_add (-2) k r φ),
    integral_exp_angular_two 2 (Or.inl rfl),
    integral_exp_angular_two (-2) (Or.inr rfl),
    Complex.ofReal_cos, Complex.cos,
    show Complex.I * ((2 : ℤ) : ℂ) * φ = ((2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show Complex.I * ((-2 : ℤ) : ℂ) * φ = -(((2 * φ : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  push_cast; ring_nf

/-- Angular harmonic matrix integral for `cos θ * sin θ`:
`∫ θ in 0..2π, exp (i * k * r * cos (θ - φ)) * (cos θ * sin θ) = -π * J_2(k * r) * sin (2 * φ)`.
-/
theorem integral_cexp_cos_mul_sin (k r φ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π),
        Complex.exp (Complex.I * (k * r * Real.cos (θ - φ))) *
          ((Real.cos θ * Real.sin θ : ℝ) : ℂ) =
      -(Real.pi : ℂ) * (Real.besselJ 2 (k * r) : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ) := by
  have heq : (fun θ : ℝ ↦ Complex.exp (Complex.I * (k * r * Real.cos (θ - φ))) *
        ((Real.cos θ * Real.sin θ : ℝ) : ℂ)) =
      fun θ : ℝ ↦ (4 * Complex.I)⁻¹ *
        (Complex.exp (Complex.I * ((2 : ℤ) * θ + ((k * r : ℝ) : ℂ) * Real.cos (θ - φ))) -
         Complex.exp (Complex.I * ((-2 : ℤ) * θ + ((k * r : ℝ) : ℂ) * Real.cos (θ - φ)))) := by
    ext θ
    have hcs : ((Real.cos θ * Real.sin θ : ℝ) : ℂ) =
        (4 * Complex.I)⁻¹ * (Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * θ) -
          Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * θ)) := by
      have h1 : Real.cos θ * Real.sin θ = Real.sin (2 * θ) / 2 := by rw [Real.sin_two_mul]; ring
      rw [h1, Complex.ofReal_div, Complex.ofReal_sin, Complex.sin,
        show Complex.I * ((2 : ℤ) : ℂ) * θ = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show Complex.I * ((-2 : ℤ) : ℂ) * θ = -(((2 * θ : ℝ) : ℂ) * Complex.I) by
          push_cast; ring]
      push_cast; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    rw [hcs, cexp_angular_mul 2, cexp_angular_mul (-2)]; ring
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (intervalIntegrable_exp_angular_add 2 k r φ)
      (intervalIntegrable_exp_angular_add (-2) k r φ),
    integral_exp_angular_two 2 (Or.inl rfl),
    integral_exp_angular_two (-2) (Or.inr rfl),
    Complex.ofReal_sin, Complex.sin,
    show Complex.I * ((2 : ℤ) : ℂ) * φ = ((2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show Complex.I * ((-2 : ℤ) : ℂ) * φ = -(((2 * φ : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  push_cast; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring

end MeasureTheory

/-! ### Section 4: Sharpness and positivity witnesses -/

namespace Real

/-- Radius-positivity sharpness witness: at `r = 0`, `k ↦ k * J_0(0) / (k ^ 2 + m ^ 2)` behaves
like `k⁻¹` at infinity and fails to be integrable on `(0, ∞)`. -/
theorem not_integrableOn_besselJ_zero_mul_div_add_sq_zero_radius {m : ℝ} (hm : m ≠ 0) :
    ¬ IntegrableOn (fun k : ℝ ↦ k * besselJ 0 (k * 0) / (k ^ 2 + m ^ 2)) (Ioi 0) := by
  intro hint
  let a : ℝ := max 1 |m|
  have ha0 : 0 ≤ a := le_trans zero_le_one (le_max_left _ _)
  have hint_a : IntegrableOn (fun k : ℝ ↦ k * besselJ 0 (k * 0) / (k ^ 2 + m ^ 2)) (Ioi a) :=
    hint.mono_set (Ioi_subset_Ioi ha0)
  have hnot : ¬ IntegrableOn (fun k : ℝ ↦ k ^ (-1 : ℝ)) (Ioi a) :=
    not_integrableOn_Ioi_rpow_of_neg_one_le le_rfl
  apply hnot
  refine Integrable.mono' (hint_a.const_mul 2)
    (ContinuousOn.aestronglyMeasurable (fun k (hk : a < k) ↦ ?_) measurableSet_Ioi) ?_
  · exact (continuousAt_id.rpow_const (Or.inl (ha0.trans_lt hk).ne')).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k (hk : a < k)
    have hk0 : 0 < k := ha0.trans_lt hk
    have hkm : m ^ 2 ≤ k ^ 2 := by
      have : |m| ≤ k := (le_max_right 1 |m|).trans hk.le
      rw [← sq_abs m]
      exact pow_le_pow_left₀ (abs_nonneg m) this 2
    rw [mul_zero, besselJ_zero_zero, mul_one, Real.norm_eq_abs,
      abs_of_pos (rpow_pos_of_pos hk0 _), rpow_neg_one]
    calc k⁻¹
        = 2 * k / (2 * k ^ 2) := by field_simp [hk0.ne']
      _ ≤ 2 * k / (k ^ 2 + m ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 2 * (k / (k ^ 2 + m ^ 2)) := by ring

/-- Positivity witness: despite the oscillations of `J_0`, the zeroth-order rational Hankel
integral `∫ k in Ioi 0, k * J_0(k * r) / (k ^ 2 + m ^ 2)` is strictly positive for `0 < m, r`. -/
theorem integral_besselJ_zero_mul_div_add_sq_pos {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    0 < ∫ k in Ioi (0 : ℝ), k * besselJ 0 (k * r) / (k ^ 2 + m ^ 2) := by
  rw [integral_besselJ_zero_mul_div_add_sq hm hr]
  exact besselK_pos 0 (mul_pos hm hr)

end Real
