module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Conical Legendre Functions and Mehler–Dirichlet Integrals

This module develops the real and complex analytic foundations of conical Legendre functions and
Mehler–Dirichlet integrals:
1. **Conical Legendre functions** $P_{-1/2 + i\mu}(\cosh t)$ (`Real.conicalLegendre`): defined via
   the nonsingular Mehler–Dirichlet trigonometric integral on $(0, \pi/2)$, establishing parity,
   uniform bound $|P_{-1/2 + i\mu}(\cosh t)| \le 1$, logarithmic decay bound in $\sinh(t/2)$,
   joint continuity on $\mathbb{R} \times \mathbb{R}$, and the hyperbolic Mehler–Dirichlet
   representation on $(0, t)$.
2. **Second Mehler–Dirichlet and hyperbolic-sum integrals**: proved via Cauchy's rectangle
   theorem on the strip $0 < \mathrm{Im}\, z \le \pi$ for
   $e^{i\mu z} / (\sqrt{\sinh((z - r)/2)}\sqrt{\sinh((z + r)/2)})$, evaluating both
   $\int_r^\infty \sin(\mu s) (\cosh s - \cosh r)^{-1/2}\,ds$ and
   $\int_0^\infty \cos(\mu s) (\cosh s + \cosh r)^{-1/2}\,ds$ for $r \ge 0$, $\mu \in \mathbb{R}$.

The companion modules `PaperLib.Analysis.IntegralOperator.MehlerFockTransform` and
`PaperLib.Analysis.IntegralOperator.CarlemanDiagonalization` build on these identities to
establish the finite Carleman unit-interval eigenvalue identity, Mehler–Fock inversion, the
Plancherel unitary equivalence on $L^2(0, 1)$, and the bounded $L^2$ spectral diagonalization of
the finite Carleman operator.

## Main declarations

- `Real.conicalLegendre`, `Real.conicalLegendre_def`, `Real.conicalLegendre_zero_right`,
  `Real.conicalLegendre_zero_left`, `Real.conicalLegendre_neg_left`,
  `Real.conicalLegendre_neg_right`, `Real.abs_conicalLegendre_le_one`,
  `Real.abs_conicalLegendre_le_log_div`, `Real.continuous_conicalLegendre`,
  `Real.conicalLegendre_eq_integral_Ioo`, `Real.conicalLegendre_zero_zero`
- `Real.integral_Ioi_cos_div_sqrt_cosh_add`, `Real.integral_Ioi_sin_div_sqrt_cosh_sub`
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Real

/-! ### Section 1: Conical Legendre functions -/

/-- Conical Legendre function $P_{-1/2 + i\mu}(\cosh t)$ for $\mu, t \in \mathbb{R}$, defined via
the nonsingular Mehler–Dirichlet trigonometric integral on $(0, \pi/2)$. -/
@[expose]
def conicalLegendre (μ t : ℝ) : ℝ :=
  (2 / π) * ∫ φ in (0 : ℝ)..(π / 2),
    cos (2 * μ * arsinh (sinh (t / 2) * sin φ)) / √(1 + sinh (t / 2) ^ 2 * sin φ ^ 2)

/-- Defining formula for `Real.conicalLegendre`. -/
theorem conicalLegendre_def (μ t : ℝ) :
    conicalLegendre μ t = (2 / π) * ∫ φ in (0 : ℝ)..(π / 2),
      cos (2 * μ * arsinh (sinh (t / 2) * sin φ)) / √(1 + sinh (t / 2) ^ 2 * sin φ ^ 2) :=
  rfl

/-- At `t = 0`, the conical Legendre function equals `1`. -/
@[simp, grind =]
theorem conicalLegendre_zero_right (μ : ℝ) : conicalLegendre μ 0 = 1 := by
  simp only [conicalLegendre_def, zero_div, sinh_zero, zero_mul, arsinh_zero, mul_zero, cos_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sqrt_one, div_one,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

/-- Evaluation of `Real.conicalLegendre` at `μ = 0`. -/
theorem conicalLegendre_zero_left (t : ℝ) :
    conicalLegendre 0 t =
      (2 / π) * ∫ φ in (0 : ℝ)..(π / 2), (√(1 + sinh (t / 2) ^ 2 * sin φ ^ 2))⁻¹ := by
  simp [conicalLegendre_def]

/-- `Real.conicalLegendre` is even in its first argument `μ`. -/
@[simp, grind =]
theorem conicalLegendre_neg_left (μ t : ℝ) : conicalLegendre (-μ) t = conicalLegendre μ t := by
  simp [conicalLegendre_def]

/-- `Real.conicalLegendre` is even in its second argument `t`. -/
@[simp, grind =]
theorem conicalLegendre_neg_right (μ t : ℝ) : conicalLegendre μ (-t) = conicalLegendre μ t := by
  simp [conicalLegendre_def, neg_div]

private lemma continuous_conicalIntegrand (μ t : ℝ) :
    Continuous fun φ : ℝ ↦
      cos (2 * μ * arsinh (sinh (t / 2) * sin φ)) / √(1 + sinh (t / 2) ^ 2 * sin φ ^ 2) := by
  refine Continuous.div ?_ ?_ (fun φ ↦ by positivity)
  · exact continuous_cos.comp
      (continuous_const.mul (continuous_arsinh.comp (continuous_const.mul continuous_sin)))
  · exact Continuous.sqrt (continuous_const.add (continuous_const.mul (continuous_sin.pow 2)))

/-- Uniform bound `|conicalLegendre μ t| ≤ 1` for all `μ, t : ℝ`. -/
theorem abs_conicalLegendre_le_one (μ t : ℝ) : |conicalLegendre μ t| ≤ 1 := by
  rw [conicalLegendre_def, abs_mul, abs_of_pos (by positivity)]
  have hint1 := (continuous_conicalIntegrand μ t).abs.intervalIntegrable (μ := volume) 0 (π / 2)
  have hle : |∫ φ in (0 : ℝ)..(π / 2),
      cos (2 * μ * arsinh (sinh (t / 2) * sin φ)) / √(1 + sinh (t / 2) ^ 2 * sin φ ^ 2)| ≤
      π / 2 :=
    (intervalIntegral.abs_integral_le_integral_abs (by positivity)).trans <| by
      simpa using intervalIntegral.integral_mono (a := (0 : ℝ)) (b := π / 2) (by positivity)
        hint1 (intervalIntegrable_const (c := (1 : ℝ))) fun φ ↦ by
          rw [abs_div, abs_of_pos (sqrt_pos.mpr (by positivity))]
          exact div_le_one_of_le₀ ((abs_cos_le_one _).trans
            (one_le_sqrt.mpr (by linarith [sq_nonneg (sinh (t / 2) * sin φ)]))) (sqrt_nonneg _)
  calc (2 / π) * |∫ φ in (0 : ℝ)..(π / 2),
        cos (2 * μ * arsinh (sinh (t / 2) * sin φ)) / √(1 + sinh (t / 2) ^ 2 * sin φ ^ 2)|
      ≤ (2 / π) * (π / 2) := by gcongr
    _ = 1 := by field_simp

/-- Logarithmic decay bound `|conicalLegendre μ t| ≤ √2 * log (1 + sinh (t / 2)) / sinh (t / 2)`
for `t > 0`. -/
theorem abs_conicalLegendre_le_log_div (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    |conicalLegendre μ t| ≤ √2 * log (1 + sinh (t / 2)) / sinh (t / 2) := by
  set A : ℝ := sinh (t / 2)
  have hA : 0 < A := sinh_pos_iff.mpr (half_pos ht)
  let c : ℝ := (2 / π) * A
  have hc : 0 < c := by positivity
  rw [conicalLegendre_def, abs_mul, abs_of_pos (by positivity)]
  have hcont : ContinuousOn (fun φ : ℝ ↦ (1 + c * φ)⁻¹) (uIcc 0 (π / 2)) := by
    rw [uIcc_of_le (by positivity)]
    exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).inv₀
      fun φ hφ ↦ by have : 0 ≤ φ := hφ.1; change 1 + c * φ ≠ 0; positivity
  have hint1 := (continuous_conicalIntegrand μ t).abs.intervalIntegrable (μ := volume) 0 (π / 2)
  have hint2 := (hcont.intervalIntegrable (μ := volume)).const_mul √2
  have hmono : ∫ φ in (0 : ℝ)..(π / 2),
      |cos (2 * μ * arsinh (A * sin φ)) / √(1 + A ^ 2 * sin φ ^ 2)| ≤
      ∫ φ in (0 : ℝ)..(π / 2), √2 * (1 + c * φ)⁻¹ := by
    refine intervalIntegral.integral_mono_on (by positivity) hint1 hint2 fun φ hφ ↦ ?_
    rw [abs_div, abs_of_pos (sqrt_pos.mpr (by positivity))]
    have h1 : c * φ ≤ A * sin φ := by
      calc c * φ = A * ((2 / π) * φ) := by ring
        _ ≤ A * sin φ := mul_le_mul_of_nonneg_left (mul_le_sin hφ.1 hφ.2) hA.le
    have h2 : (1 + c * φ) ^ 2 ≤ 2 * (1 + A ^ 2 * sin φ ^ 2) := by
      have hsq : (c * φ) ^ 2 ≤ A ^ 2 * sin φ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hc.le hφ.1) h1 2
      nlinarith [sq_nonneg (1 - c * φ)]
    have hsqrt : (1 + c * φ) / √2 ≤ √(1 + A ^ 2 * sin φ ^ 2) := by
      rw [div_le_iff₀ (by positivity),
        ← sqrt_sq (show 0 ≤ 1 + c * φ by linarith [mul_nonneg hc.le hφ.1]),
        mul_comm √(1 + A ^ 2 * sin φ ^ 2) √2, ← sqrt_mul two_pos.le]
      exact sqrt_le_sqrt h2
    calc |cos (2 * μ * arsinh (A * sin φ))| / √(1 + A ^ 2 * sin φ ^ 2)
        ≤ 1 / ((1 + c * φ) / √2) :=
          div_le_div₀ zero_le_one (abs_cos_le_one _)
            (div_pos (by linarith [mul_nonneg hc.le hφ.1]) (by positivity)) hsqrt
      _ = √2 * (1 + c * φ)⁻¹ := by rw [one_div_div, div_eq_mul_inv, mul_comm]
  have hint_eval : ∫ φ in (0 : ℝ)..(π / 2), (1 + c * φ)⁻¹ = log (1 + A) / c := by
    have hc_ne : c ≠ 0 := hc.ne'
    have hderiv : ∀ φ ∈ uIcc (0 : ℝ) (π / 2),
        HasDerivAt (fun x ↦ log (1 + c * x) / c) (1 + c * φ)⁻¹ φ := fun φ hφ ↦ by
      rw [uIcc_of_le (by positivity)] at hφ
      have hpos : 0 < 1 + c * φ := by linarith [mul_nonneg hc.le hφ.1]
      convert ((((hasDerivAt_id' φ).const_mul c).const_add 1).log hpos.ne').div_const c using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have hcpi : c * (π / 2) = A := by dsimp only [c]; field_simp
    simp [hcpi]
  calc (2 / π) * |∫ φ in (0 : ℝ)..(π / 2),
        cos (2 * μ * arsinh (A * sin φ)) / √(1 + A ^ 2 * sin φ ^ 2)|
      ≤ (2 / π) * ∫ φ in (0 : ℝ)..(π / 2), √2 * (1 + c * φ)⁻¹ :=
        mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs
          (by positivity)).trans hmono) (by positivity)
    _ = (2 / π) * (√2 * (log (1 + A) / c)) := by
        rw [intervalIntegral.integral_const_mul, hint_eval]
    _ = √2 * log (1 + A) / A := by dsimp only [c]; field_simp

/-- Joint continuity of `Real.conicalLegendre` on `ℝ × ℝ`. -/
@[continuity, fun_prop]
theorem continuous_conicalLegendre : Continuous (Function.uncurry conicalLegendre) := by
  rw [continuous_iff_continuousAt]; rintro ⟨μ₀, t₀⟩
  let g : ℝ × ℝ → ℝ → ℝ := fun p φ ↦
    cos (2 * p.1 * arsinh (sinh (p.2 / 2) * sin φ)) / √(1 + sinh (p.2 / 2) ^ 2 * sin φ ^ 2)
  have hcont : Continuous (Function.uncurry g) := by
    refine Continuous.div ?_ ?_ (fun _ ↦ by positivity)
    · exact continuous_cos.comp ((continuous_const.mul continuous_fst.fst).mul
        (continuous_arsinh.comp (((continuous_sinh.comp (continuous_fst.snd.div_const 2)).mul
          (continuous_sin.comp continuous_snd)))))
    · exact Continuous.sqrt (continuous_const.add
        (((continuous_sinh.comp (continuous_fst.snd.div_const 2)).pow 2).mul
          ((continuous_sin.comp continuous_snd).pow 2)))
  have hlim := intervalIntegral.continuousAt_of_dominated_interval
    (μ := volume) (x₀ := (μ₀, t₀)) (F := g) (bound := fun _ ↦ (1 : ℝ)) (a := 0) (b := π / 2)
    (Eventually.of_forall fun p ↦
      (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ ae_of_all _ fun φ _ ↦ by
      dsimp only [g]; rw [Real.norm_eq_abs, abs_div, abs_of_pos (sqrt_pos.mpr (by positivity))]
      exact div_le_one_of_le₀ ((abs_cos_le_one _).trans
        (one_le_sqrt.mpr (by linarith [sq_nonneg (sinh (p.2 / 2) * sin φ)]))) (sqrt_nonneg _))
    intervalIntegrable_const
    (ae_of_all _ fun φ _ ↦ (hcont.comp (continuous_id.prodMk continuous_const)).continuousAt)
  exact (continuousAt_const.mul hlim).congr (Eventually.of_forall fun ⟨_, _⟩ ↦ rfl)

/-- **First Mehler–Dirichlet integral representation**: for `t > 0` and `μ ∈ ℝ`,
`conicalLegendre μ t = (√2 / π) * ∫ s in Ioo 0 t, cos (μ * s) / √(cosh t - cosh s)`. -/
theorem conicalLegendre_eq_integral_Ioo (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    conicalLegendre μ t =
      (√2 / π) * ∫ s in Ioo 0 t, cos (μ * s) / √(cosh t - cosh s) := by
  set A : ℝ := sinh (t / 2)
  have hA : 0 < A := sinh_pos_iff.mpr (half_pos ht)
  let u : ℝ → ℝ := fun φ ↦ 2 * arsinh (A * sin φ)
  let u' : ℝ → ℝ := fun φ ↦ 2 * A * cos φ / √(1 + A ^ 2 * sin φ ^ 2)
  have hu_deriv : ∀ φ ∈ Ioo (0 : ℝ) (π / 2), HasDerivWithinAt u (u' φ) (Ioo 0 (π / 2)) φ := by
    intro φ _
    have harsinh : HasDerivAt (fun x ↦ arsinh (A * sin x))
        (A * cos φ / √(1 + (A * sin φ) ^ 2)) φ := by
      convert ((hasDerivAt_sin φ).const_mul A).arsinh using 1; ring
    exact ((harsinh.const_mul 2).congr_deriv
      (by dsimp only [u']; rw [mul_pow]; ring)).hasDerivWithinAt
  have hu_mono : StrictMonoOn u (Ioo 0 (π / 2)) := fun φ₁ hφ₁ φ₂ hφ₂ hlt ↦
    mul_lt_mul_of_pos_left (arsinh_strictMono (mul_lt_mul_of_pos_left
      (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hφ₁.1, pi_pos]) hφ₂.2.le hlt) hA)) two_pos
  have hu_img : u '' Ioo (0 : ℝ) (π / 2) = Ioo 0 t := by
    ext s; refine ⟨?_, fun hs ↦ ?_⟩
    · rintro ⟨φ, hφ, rfl⟩
      have hsin_pos : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, pi_pos])
      have hsin_lt : sin φ < 1 := by
        simpa only [sin_pi_div_two] using
          sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hφ.1, pi_pos]) le_rfl hφ.2
      refine ⟨mul_pos two_pos (arsinh_pos_iff.mpr (mul_pos hA hsin_pos)), ?_⟩
      calc 2 * arsinh (A * sin φ) < 2 * arsinh A := by
            gcongr; exact arsinh_strictMono (mul_lt_of_lt_one_right hA hsin_lt)
        _ = t := by simp only [A, arsinh_sinh]; ring
    · set y : ℝ := sinh (s / 2) / A
      have hy_pos : 0 < y := div_pos (sinh_pos_iff.mpr (half_pos hs.1)) hA
      have hy_lt : y < 1 := (div_lt_one hA).mpr (sinh_strictMono (by linarith [hs.2]))
      refine ⟨arcsin y, ⟨arcsin_pos.mpr hy_pos, arcsin_lt_pi_div_two.mpr hy_lt⟩, ?_⟩
      dsimp only [u, y]
      rw [sin_arcsin (by linarith) hy_lt.le, mul_div_cancel₀ _ hA.ne', arsinh_sinh]; ring
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hu_deriv hu_mono.injOn
    (fun s ↦ cos (μ * s) / √(cosh t - cosh s))
  rw [hu_img] at hcov
  rw [conicalLegendre_def, intervalIntegral.integral_of_le (by positivity),
    integral_Ioc_eq_integral_Ioo, hcov, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
  have hcos_pos : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, pi_pos], hφ.2⟩
  have hcosh_half : ∀ x : ℝ, cosh x = 1 + 2 * sinh (x / 2) ^ 2 := fun x ↦ by
    have h2m := cosh_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h2m; linarith [cosh_sq_sub_sinh_sq (x / 2)]
  have hcosh_diff : cosh t - cosh (u φ) = 2 * A ^ 2 * cos φ ^ 2 := by
    rw [hcosh_half t, hcosh_half (u φ), show sinh (u φ / 2) = A * sin φ by simp [u]]
    linear_combination -2 * A ^ 2 * sin_sq_add_cos_sq φ
  have hsqrt_diff : √(cosh t - cosh (u φ)) = √2 * A * cos φ := by
    rw [hcosh_diff, show 2 * A ^ 2 * cos φ ^ 2 = 2 * (A * cos φ) ^ 2 by ring,
      sqrt_mul two_pos.le, sqrt_sq (by positivity), mul_assoc]
  rw [smul_eq_mul, abs_of_pos (by dsimp only [u']; positivity), hsqrt_diff]
  dsimp only [u', u]
  have hden1 : √(1 + sinh (t / 2) ^ 2 * sin φ ^ 2) ≠ 0 := by positivity
  have hden2 : √2 * A * cos φ ≠ 0 := by positivity
  have hpi : π ≠ 0 := pi_ne_zero
  have hsq2 : √2 * √2 = 2 := mul_self_sqrt two_pos.le
  dsimp only [A] at hden1 hden2 ⊢; field_simp

/-! ### Section 2: Second Mehler–Dirichlet and hyperbolic-sum integrals -/

open scoped Interval

private lemma cosh_sub_cosh_eq (x y : ℝ) :
    cosh x - cosh y = 2 * sinh ((x - y) / 2) * sinh ((x + y) / 2) := by
  have ha := cosh_add ((x + y) / 2) ((x - y) / 2)
  have hb := cosh_sub ((x + y) / 2) ((x - y) / 2)
  rw [show (x + y) / 2 + (x - y) / 2 = x by ring] at ha
  rw [show (x + y) / 2 - (x - y) / 2 = y by ring] at hb; linarith

private lemma cosh_add_cosh_eq (x y : ℝ) :
    cosh x + cosh y = 2 * cosh ((x - y) / 2) * cosh ((x + y) / 2) := by
  have ha := cosh_add ((x + y) / 2) ((x - y) / 2)
  have hb := cosh_sub ((x + y) / 2) ((x - y) / 2)
  rw [show (x + y) / 2 + (x - y) / 2 = x by ring] at ha
  rw [show (x + y) / 2 - (x - y) / 2 = y by ring] at hb; linarith

private lemma self_le_sinh_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u ≤ sinh u := by
  simpa using monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    (continuous_sinh.sub continuous_id).continuousOn
    (differentiable_sinh.sub differentiable_id).differentiableOn
    (fun t _ ↦ by
      rw [deriv_sub differentiableAt_sinh differentiableAt_id, Real.deriv_sinh, deriv_id]
      exact sub_nonneg.mpr (one_le_cosh t))
    (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu

private lemma abs_sinh_eq_sinh_abs (u : ℝ) : |sinh u| = sinh |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (sinh_nonneg_iff.mpr hu)]
  · rw [abs_of_nonpos hu, abs_of_nonpos (sinh_nonpos_iff.mpr hu), ← sinh_neg]

private lemma abs_le_abs_sinh (u : ℝ) : |u| ≤ |sinh u| := by
  rw [abs_sinh_eq_sinh_abs]; exact self_le_sinh_of_nonneg (abs_nonneg u)

private lemma exp_quarter_le_sinh {u : ℝ} (hu : 1 ≤ u) : exp u / 4 ≤ sinh u := by
  rw [sinh_eq]
  have h1 : exp (-u) ≤ 1 / 2 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith [add_one_le_exp u])
  linarith [add_one_le_exp u]

private lemma complex_sinh_ofReal_add_mul_I (u v : ℝ) :
    Complex.sinh ((u : ℂ) + (v : ℂ) * Complex.I) =
      ((sinh u * cos v : ℝ) : ℂ) + ((cosh u * sin v : ℝ) : ℂ) * Complex.I := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

private lemma abs_sinh_le_norm_complex_sinh (u v : ℝ) :
    |sinh u| ≤ ‖Complex.sinh ((u : ℂ) + (v : ℂ) * Complex.I)‖ := by
  rw [complex_sinh_ofReal_add_mul_I]
  have hnorm_sq : ‖((sinh u * cos v : ℝ) : ℂ) + ((cosh u * sin v : ℝ) : ℂ) * Complex.I‖ ^ 2 =
      sinh u ^ 2 + sin v ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    linear_combination sin v ^ 2 * cosh_sq_sub_sinh_sq u + sinh u ^ 2 * sin_sq_add_cos_sq v
  rw [← sqrt_sq_eq_abs, ← sqrt_sq (norm_nonneg _), hnorm_sq]
  exact sqrt_le_sqrt (by linarith [sq_nonneg (sin v)])

private lemma complex_sinh_mem_slitPlane {u v : ℝ} (hv0 : 0 < v) (hvpi : v ≤ π / 2) :
    Complex.sinh ((u : ℂ) + (v : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, complex_sinh_ofReal_add_mul_I]; right
  rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
    Complex.I_im]
  simpa using mul_ne_zero (cosh_pos u).ne' (sin_pos_of_pos_of_lt_pi hv0 (by linarith [pi_pos])).ne'

private lemma norm_complex_sqrt (a : ℂ) : ‖Complex.sqrt a‖ = √‖a‖ := by
  rw [← sqrt_sq (norm_nonneg _), ← norm_pow, Complex.sq_sqrt]

private lemma tendsto_complex_sqrt_ofReal_pos {w : ℕ → ℂ} {a : ℝ} (ha : 0 < a)
    (hw : Tendsto w atTop (𝓝 (a : ℂ))) :
    Tendsto (fun n ↦ Complex.sqrt (w n)) atTop (𝓝 (√a : ℂ)) := by
  have hslit : (a : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using ha))
  have hdiff : DifferentiableAt ℂ Complex.sqrt (a : ℂ) := differentiableAt_id.cpow_const hslit
  have heq : Complex.sqrt (a : ℂ) = (√a : ℂ) := by
    apply Complex.ext
    · simp [Complex.sqrt, Complex.cpow_inv_two_re, abs_of_pos ha]
    · simp [Complex.sqrt, Complex.cpow_inv_two_im_eq_sqrt (by simp : 0 ≤ (a : ℂ).im), abs_of_pos ha]
  exact heq ▸ hdiff.continuousAt.tendsto.comp hw

private lemma tendsto_complex_sqrt_ofReal_neg {w : ℕ → ℂ} {a : ℝ} (ha : a < 0)
    (hw : Tendsto w atTop (𝓝 (a : ℂ))) (him : ∀ᶠ n in atTop, 0 ≤ (w n).im) :
    Tendsto (fun n ↦ Complex.sqrt (w n)) atTop (𝓝 ((√(-a) : ℂ) * Complex.I)) := by
  have hnorm : Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 (-a)) := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_neg ha] using hw.norm
  have hre : Tendsto (fun n ↦ (w n).re) atTop (𝓝 a) :=
    (Complex.continuous_re.tendsto _).comp hw
  have hre_part : Tendsto (fun n ↦ √((‖w n‖ + (w n).re) / 2)) atTop (𝓝 0) := by
    have h0 := (hnorm.add hre).div_const 2
    rw [show (-a + a) / 2 = (0 : ℝ) by ring] at h0; simpa [sqrt_zero] using h0.sqrt
  have him_part : Tendsto (fun n ↦ √((‖w n‖ - (w n).re) / 2)) atTop (𝓝 (√(-a))) := by
    have h0 := (hnorm.sub hre).div_const 2
    rw [show (-a - a) / 2 = -a by ring] at h0; exact h0.sqrt
  have hcomb : Tendsto (fun n ↦ (√((‖w n‖ + (w n).re) / 2) : ℂ) +
        (√((‖w n‖ - (w n).re) / 2) : ℂ) * Complex.I)
      atTop (𝓝 ((0 : ℂ) + (√(-a) : ℂ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hre_part).add
      (((Complex.continuous_ofReal.tendsto _).comp him_part).mul_const Complex.I)
  rw [zero_add] at hcomb
  refine hcomb.congr' (him.mono fun n hn ↦ ?_)
  apply Complex.ext
  · simp [Complex.sqrt, Complex.cpow_inv_two_re]
  · simp [Complex.sqrt, Complex.cpow_inv_two_im_eq_sqrt hn]

private lemma complex_sqrt_ofReal_mul_I_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Complex.sqrt ((a : ℂ) * Complex.I) * Complex.sqrt ((b : ℂ) * Complex.I) =
      (√(a * b) : ℂ) * Complex.I := by
  have hformula : ∀ x : ℝ, 0 ≤ x →
      Complex.sqrt ((x : ℂ) * Complex.I) = (√(x / 2) : ℂ) * (1 + Complex.I) := fun x hx ↦ by
    have him : 0 ≤ ((x : ℂ) * Complex.I).im := by simpa using hx
    apply Complex.ext
    · simp [Complex.sqrt, Complex.cpow_inv_two_re, abs_of_nonneg hx]
    · simp [Complex.sqrt, Complex.cpow_inv_two_im_eq_sqrt him, abs_of_nonneg hx]
  rw [hformula a ha, hformula b hb]
  have h1I : (1 + Complex.I) * (1 + Complex.I) = 2 * Complex.I := by
    apply Complex.ext <;> simp; norm_num
  have hsq : √(a / 2) * √(b / 2) = √(a * b) / 2 := by
    rw [← sqrt_mul (div_nonneg ha zero_le_two), show (a / 2) * (b / 2) = (a * b) / 4 by ring,
      sqrt_div (mul_nonneg ha hb), show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, sqrt_sq two_pos.le]
  calc ((√(a / 2) : ℂ) * (1 + Complex.I)) * ((√(b / 2) : ℂ) * (1 + Complex.I))
      = ((√(a / 2) * √(b / 2) : ℝ) : ℂ) * ((1 + Complex.I) * (1 + Complex.I)) := by
          push_cast; ring
    _ = ((√(a * b) / 2 : ℝ) : ℂ) * (2 * Complex.I) := by rw [hsq, h1I]
    _ = (√(a * b) : ℂ) * Complex.I := by push_cast; ring

private def stripKernel (μ r : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((μ : ℂ) * z * Complex.I) /
    (Complex.sqrt (Complex.sinh ((z - (r : ℂ)) / 2)) *
      Complex.sqrt (Complex.sinh ((z + (r : ℂ)) / 2)))

private lemma differentiableOn_stripKernel (μ r : ℝ) {R ε : ℝ} (hε : 0 < ε) (hεpi : ε ≤ π) :
    DifferentiableOn ℂ (stripKernel μ r) ([[-R, R]] ×ℂ [[ε, π]]) := fun z hz ↦ by
  have hz_im : z.im ∈ Icc ε π := by simpa [uIcc_of_le hεpi] using hz.2
  have hz_pos : 0 < z.im := lt_of_lt_of_le hε hz_im.1
  have hshift_re_im : ∀ a : ℝ, (z + (a : ℂ)) / 2 =
      (((z.re + a) / 2 : ℝ) : ℂ) + ((z.im / 2 : ℝ) : ℂ) * Complex.I := fun a ↦ by
    apply Complex.ext <;> simp
  have hslit1 : Complex.sinh ((z - (r : ℂ)) / 2) ∈ Complex.slitPlane := by
    rw [sub_eq_add_neg, ← Complex.ofReal_neg, hshift_re_im]
    exact complex_sinh_mem_slitPlane (half_pos hz_pos) (by linarith [hz_im.2])
  have hslit2 : Complex.sinh ((z + (r : ℂ)) / 2) ∈ Complex.slitPlane := by
    rw [hshift_re_im]; exact complex_sinh_mem_slitPlane (half_pos hz_pos) (by linarith [hz_im.2])
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.sqrt (Complex.sinh ((w - (r : ℂ)) / 2))) z :=
    (Complex.differentiable_sinh.differentiableAt.comp z
      ((differentiableAt_id.sub_const (r : ℂ)).div_const (2 : ℂ))).cpow_const hslit1
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.sqrt (Complex.sinh ((w + (r : ℂ)) / 2))) z :=
    (Complex.differentiable_sinh.differentiableAt.comp z
      ((differentiableAt_id.add_const (r : ℂ)).div_const (2 : ℂ))).cpow_const hslit2
  have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp ((μ : ℂ) * w * Complex.I)) z :=
    Complex.differentiable_exp.differentiableAt.comp z
      ((differentiableAt_id.const_mul (μ : ℂ)).mul_const Complex.I)
  have hsq_ne : ∀ {w : ℂ}, w ∈ Complex.slitPlane → Complex.sqrt w ≠ 0 := fun {w} hw h0 ↦ by
    have hsq := Complex.sq_sqrt w; rw [h0, sq, mul_zero] at hsq
    exact Complex.slitPlane_ne_zero hw hsq.symm
  exact (hnum.div (h1.mul h2) (mul_ne_zero (hsq_ne hslit1) (hsq_ne hslit2))).differentiableWithinAt

private lemma norm_stripKernel_le (μ r x y : ℝ) (hy0 : 0 < y) (hypi : y ≤ π)
    (hxr : x ≠ r) (hxnr : x ≠ -r) :
    ‖stripKernel μ r ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      exp (π * |μ|) / √(|sinh ((x - r) / 2)| * |sinh ((x + r) / 2)|) := by
  dsimp only [stripKernel]
  rw [norm_div, Complex.norm_exp, norm_mul, norm_complex_sqrt, norm_complex_sqrt,
    show ((μ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) * Complex.I).re = -(μ * y) by simp [mul_assoc],
    ← sqrt_mul (norm_nonneg _)]
  have hexp_le : exp (-(μ * y)) ≤ exp (π * |μ|) := exp_le_exp.mpr <| (neg_le_abs _).trans <| by
    rw [abs_mul, abs_of_pos hy0, mul_comm]; exact mul_le_mul_of_nonneg_right hypi (abs_nonneg μ)
  have hs : ∀ a : ℝ, |sinh ((x + a) / 2)| ≤
      ‖Complex.sinh ((((x : ℂ) + (y : ℂ) * Complex.I) + (a : ℂ)) / 2)‖ := fun a ↦ by
    convert abs_sinh_le_norm_complex_sinh ((x + a) / 2) (y / 2) using 2
    apply Complex.ext <;> simp <;> ring_nf
  have hpos : 0 < √(|sinh ((x - r) / 2)| * |sinh ((x + r) / 2)|) := sqrt_pos.mpr <| mul_pos
    (abs_pos.mpr (sinh_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr hxr) two_ne_zero)))
    (abs_pos.mpr (sinh_ne_zero.mpr (div_ne_zero (fun h ↦ hxnr (by linarith)) two_ne_zero)))
  exact div_le_div₀ (exp_pos _).le hexp_le hpos
    (sqrt_le_sqrt (mul_le_mul (by simpa [sub_eq_add_neg] using hs (-r)) (hs r)
      (abs_nonneg _) (norm_nonneg _)))

private lemma norm_stripKernel_vertical_edge_le (μ r x : ℝ) (hr : 0 < r) (hx : r + 2 ≤ |x|)
    {ε : ℝ} (hε : 0 < ε) (hεpi : ε ≤ π) :
    ‖∫ y in ε..π, stripKernel μ r ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      4 * π * exp (π * |μ| + r / 2) * exp (-|x| / 2) := by
  have habs_ge : ∀ sgn : ℝ, |sgn| ≤ r → 1 ≤ |x + sgn| / 2 := fun sgn hsgn ↦ by
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx
      rw [abs_of_nonneg (by linarith [(abs_le.mp hsgn).1])]; linarith [(abs_le.mp hsgn).1]
    · rw [abs_of_neg hx0] at hx
      rw [abs_of_neg (by linarith [(abs_le.mp hsgn).2])]; linarith [(abs_le.mp hsgn).2]
  have hsum_abs : |x| - r ≤ (|x - r| + |x + r|) / 2 := by
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx ⊢
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg hx0] at hx ⊢
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  have hs1 : exp (|x - r| / 2) / 4 ≤ |sinh ((x - r) / 2)| := by
    rw [abs_sinh_eq_sinh_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact exp_quarter_le_sinh (habs_ge (-r) (by rw [abs_neg, abs_of_pos hr]))
  have hs2 : exp (|x + r| / 2) / 4 ≤ |sinh ((x + r) / 2)| := by
    rw [abs_sinh_eq_sinh_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact exp_quarter_le_sinh (habs_ge r (by rw [abs_of_pos hr]))
  have hprod : (exp ((|x| - r) / 2) / 4) ^ 2 ≤ |sinh ((x - r) / 2)| * |sinh ((x + r) / 2)| := by
    calc (exp ((|x| - r) / 2) / 4) ^ 2 = exp (|x| - r) / 16 := by
          rw [div_pow, ← exp_nat_mul]; ring_nf
      _ ≤ exp ((|x - r| + |x + r|) / 2) / 16 :=
          div_le_div_of_nonneg_right (exp_le_exp.mpr hsum_abs) (by norm_num)
      _ = (exp (|x - r| / 2) / 4) * (exp (|x + r| / 2) / 4) := by
          rw [show (|x - r| + |x + r|) / 2 = |x - r| / 2 + |x + r| / 2 by ring, exp_add]; ring
      _ ≤ |sinh ((x - r) / 2)| * |sinh ((x + r) / 2)| :=
          mul_le_mul hs1 hs2 (by positivity) (abs_nonneg _)
  have hsqrt_ge : exp ((|x| - r) / 2) / 4 ≤ √(|sinh ((x - r) / 2)| * |sinh ((x + r) / 2)|) := by
    simpa [sqrt_sq (by positivity : 0 ≤ exp ((|x| - r) / 2) / 4)] using sqrt_le_sqrt hprod
  have hxr : x ≠ r := fun h ↦ by subst h; rw [abs_of_pos hr] at hx; linarith
  have hxnr : x ≠ -r := fun h ↦ by subst h; rw [abs_neg, abs_of_pos hr] at hx; linarith
  have hpt : ∀ y ∈ Ioc ε π, ‖stripKernel μ r ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      4 * exp (π * |μ| + r / 2) * exp (-|x| / 2) := fun y hy ↦
    (norm_stripKernel_le μ r x y (lt_trans hε hy.1) hy.2 hxr hxnr).trans <| by
      calc exp (π * |μ|) / √(|sinh ((x - r) / 2)| * |sinh ((x + r) / 2)|)
          ≤ exp (π * |μ|) / (exp ((|x| - r) / 2) / 4) :=
            div_le_div_of_nonneg_left (exp_pos _).le (by positivity) hsqrt_ge
        _ = 4 * exp (π * |μ| + r / 2) * exp (-|x| / 2) := by
            rw [div_div_eq_mul_div, div_eq_mul_inv, ← exp_neg,
              show -((|x| - r) / 2) = r / 2 + (-|x| / 2) by ring, exp_add, exp_add]; ring
  calc ‖∫ y in ε..π, stripKernel μ r ((x : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ (4 * exp (π * |μ| + r / 2) * exp (-|x| / 2)) * |π - ε| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
          hpt y (by rwa [uIoc_of_le hεpi] at hy)
    _ ≤ 4 * π * exp (π * |μ| + r / 2) * exp (-|x| / 2) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hεpi)]
        nlinarith [mul_pos (exp_pos (π * |μ| + r / 2)) (exp_pos (-|x| / 2))]

private lemma norm_cos_div_sqrt_cosh_add_le (μ r s : ℝ) :
    ‖cos (μ * s) / √(cosh s + cosh r)‖ ≤ √2 * exp (-(1 / 2 : ℝ) * s) := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (sqrt_pos.mpr (add_pos (cosh_pos s) (cosh_pos r)))]
  have h1 : cosh s + cosh r ≥ 2 * cosh (s / 2) ^ 2 := by
    have h2m := cosh_two_mul (s / 2)
    rw [show 2 * (s / 2) = s by ring] at h2m
    linarith [one_le_cosh r, cosh_sq_sub_sinh_sq (s / 2)]
  have h2 : √(cosh s + cosh r) ≥ exp (s / 2) / √2 := by
    have h3 : √(2 * cosh (s / 2) ^ 2) = √2 * cosh (s / 2) := by
      rw [sqrt_mul two_pos.le, sqrt_sq (cosh_pos _).le]
    have hc : exp (s / 2) / 2 ≤ cosh (s / 2) := by rw [cosh_eq]; linarith [exp_pos (-(s / 2))]
    have h4 : √2 * cosh (s / 2) ≥ exp (s / 2) / √2 := by
      calc √2 * cosh (s / 2) ≥ √2 * (exp (s / 2) / 2) := by gcongr
        _ = exp (s / 2) / √2 := by
            rw [eq_div_iff (by positivity)]
            calc √2 * (exp (s / 2) / 2) * √2 = (√2 * √2) * (exp (s / 2) / 2) := by ring
              _ = exp (s / 2) := by rw [mul_self_sqrt two_pos.le]; ring
    linarith [sqrt_le_sqrt h1]
  calc |cos (μ * s)| / √(cosh s + cosh r)
      ≤ 1 / (exp (s / 2) / √2) := div_le_div₀ zero_le_one (abs_cos_le_one _) (by positivity) h2
    _ = √2 * exp (-(1 / 2 : ℝ) * s) := by
        rw [one_div_div, show -(1 / 2 : ℝ) * s = -(s / 2) by ring, exp_neg]; ring

private lemma integrand_cosh_sum_integrable (μ r : ℝ) :
    IntegrableOn (fun s ↦ cos (μ * s) / √(cosh s + cosh r)) (Ioi 0) :=
  ((integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0).const_mul √2).mono'
    (((continuous_cos.comp (continuous_const.mul continuous_id)).div
      (Continuous.sqrt (continuous_cosh.add continuous_const))
      fun s ↦ (sqrt_pos.mpr (add_pos (cosh_pos s) (cosh_pos r))).ne').aestronglyMeasurable)
    (ae_of_all _ (norm_cos_div_sqrt_cosh_add_le μ r))

private def sinSubDom (μ u : ℝ) : ℝ :=
  if u < 2 then √(2 * |μ|) * u ^ (-(1 / 2 : ℝ)) else (2 / √(sinh 1)) * exp (-(1 / 4 : ℝ) * u)

private lemma integrableOn_sinSubDom (μ : ℝ) : IntegrableOn (sinSubDom μ) (Ioi 0) := by
  rw [← Ioo_union_Ici_eq_Ioi zero_lt_two, integrableOn_union]; refine ⟨?_, ?_⟩
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_two).mp
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 2)
        (r := -(1 / 2 : ℝ)) (by norm_num)).const_mul _) |>.mono_set Ioo_subset_Ioc_self).congr_fun
      (fun u hu ↦ by dsimp only [sinSubDom]; rw [ite_eq_left hu.2]) measurableSet_Ioo
  · have h2 : IntegrableOn (fun u : ℝ ↦ (2 / √(sinh 1)) * exp (-(1 / 4 : ℝ) * u)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -(1 / 4 : ℝ)) (by norm_num) 0).const_mul _
    exact (h2.mono_set (Ici_subset_Ioi.mpr zero_lt_two)).congr_fun
      (fun u hu ↦ by dsimp only [sinSubDom]; rw [ite_eq_right (not_lt.mpr hu)]) measurableSet_Ici

private lemma norm_sin_sub_shift_le (μ : ℝ) {r u : ℝ} (hr : 0 ≤ r) (hu : 0 < u) :
    ‖sin (μ * (r + u)) / √(cosh (r + u) - cosh r)‖ ≤ sinSubDom μ u := by
  have hcosh_pos : 0 < cosh (r + u) - cosh r :=
    sub_pos.mpr (cosh_lt_cosh.mpr (by rw [abs_of_nonneg hr, abs_of_pos (by linarith)]; linarith))
  dsimp only [sinSubDom]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (sqrt_pos.mpr hcosh_pos)]
  split_ifs with hu2
  · have hcosh : cosh (r + u) - cosh r ≥ u * (r + u) / 2 := by
      rw [cosh_sub_cosh_eq]
      have h1 : u / 2 ≤ sinh ((r + u - r) / 2) := by
        simpa [add_sub_cancel_left] using self_le_sinh_of_nonneg (half_pos hu).le
      nlinarith [h1, (self_le_sinh_of_nonneg (by linarith : 0 ≤ (r + u) / 2)).trans
        (sinh_strictMono.monotone (by linarith : (r + u) / 2 ≤ (r + u + r) / 2))]
    have hsqrt_den : √(cosh (r + u) - cosh r) ≥ √u * √(r + u) / √2 := by
      simpa [sqrt_div (by positivity : 0 ≤ u * (r + u)), sqrt_mul hu.le] using sqrt_le_sqrt hcosh
    have hsin_num : |sin (μ * (r + u))| ≤ √|μ| * √(r + u) := by
      rw [← sqrt_sq (abs_nonneg _), ← sqrt_mul (abs_nonneg _)]
      refine sqrt_le_sqrt ?_
      calc |sin (μ * (r + u))| ^ 2 = |sin (μ * (r + u))| * |sin (μ * (r + u))| := sq _
        _ ≤ |μ * (r + u)| * 1 :=
            mul_le_mul abs_sin_le_abs (abs_sin_le_one _) (abs_nonneg _) (abs_nonneg _)
        _ = |μ| * (r + u) := by rw [mul_one, abs_mul, abs_of_pos (add_pos_of_nonneg_of_pos hr hu)]
    calc |sin (μ * (r + u))| / √(cosh (r + u) - cosh r)
        ≤ (√|μ| * √(r + u)) / (√u * √(r + u) / √2) :=
          div_le_div₀ (by positivity) hsin_num (by positivity) hsqrt_den
      _ = √(2 * |μ|) * u ^ (-(1 / 2 : ℝ)) := by
          rw [rpow_neg hu.le, ← sqrt_eq_rpow, sqrt_mul zero_le_two]
          have hne : √(r + u) ≠ 0 := by positivity
          field_simp
  · push Not at hu2
    have hsh1 : 0 < sinh 1 := sinh_pos_iff.mpr one_pos
    have hcosh : cosh (r + u) - cosh r ≥ (sinh 1 / 2) * exp (u / 2) := by
      rw [cosh_sub_cosh_eq, mul_assoc]
      have hs1 : sinh 1 ≤ sinh ((r + u - r) / 2) := sinh_strictMono.monotone (by linarith)
      have hexp2 : exp (u / 2) / 4 ≤ sinh ((r + u + r) / 2) :=
        (div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by norm_num)).trans
          (exp_quarter_le_sinh (by linarith))
      linarith [mul_le_mul hs1 hexp2 (by positivity) (by linarith)]
    have hsqrt : (√(sinh 1) / 2) * exp (u / 4) ≤ √(cosh (r + u) - cosh r) := by
      have hsq : √((sinh 1 / 2) * exp (u / 2)) = (√(sinh 1) / √2) * exp (u / 4) := by
        rw [sqrt_mul (by positivity), sqrt_div hsh1.le,
          show exp (u / 2) = exp (u / 4) ^ 2 by rw [← exp_nat_mul]; ring_nf, sqrt_sq (exp_pos _).le]
      have hle2 : √2 ≤ (2 : ℝ) := by
        rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact sqrt_le_sqrt (by norm_num)
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sqrt_nonneg _)
        (sqrt_pos.mpr two_pos) hle2) (exp_pos _).le).trans (hsq ▸ sqrt_le_sqrt hcosh)
    calc |sin (μ * (r + u))| / √(cosh (r + u) - cosh r)
        ≤ 1 / ((√(sinh 1) / 2) * exp (u / 4)) :=
          div_le_div₀ zero_le_one (abs_sin_le_one _) (by positivity) hsqrt
      _ = (2 / √(sinh 1)) * exp (-(1 / 4 : ℝ) * u) := by
          rw [show -(1 / 4 : ℝ) * u = -(u / 4) by ring, exp_neg]; field_simp

private lemma integrand_sin_sub_integrableOn_Ioi (μ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun s ↦ sin (μ * s) / √(cosh s - cosh r)) (Ioi r) := by
  have hm_u : AEStronglyMeasurable (fun u ↦ sin (μ * (r + u)) / √(cosh (r + u) - cosh r))
      (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦ by
      have hcs : cosh r < cosh (r + u) :=
        cosh_lt_cosh.mpr (by rw [abs_of_nonneg hr, abs_of_pos (by linarith)]; linarith)
      exact (ContinuousAt.div
        ((continuous_sin.comp (continuous_const.mul
          (continuous_const.add continuous_id))).continuousAt)
        ((Continuous.sqrt ((continuous_cosh.comp (continuous_const.add continuous_id)).sub
          continuous_const)).continuousAt)
        (sqrt_pos.mpr (sub_pos.mpr hcs)).ne').continuousWithinAt) measurableSet_Ioi
  have hint_u : IntegrableOn (fun u ↦ sin (μ * (r + u)) / √(cosh (r + u) - cosh r)) (Ioi 0) :=
    (integrableOn_sinSubDom μ).mono' hm_u
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact norm_sin_sub_shift_le μ hr hu)
  have himg : (fun u : ℝ ↦ r + u) '' Ioi 0 = Ioi r := by
    ext s; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, hsu⟩ ↦ by linarith, fun hs ↦ ⟨s - r, by linarith, by ring⟩⟩
  have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioi (0 : ℝ))
    measurableSet_Ioi (f := fun u ↦ r + u) (f' := fun _ ↦ (1 : ℝ))
    (fun u _ ↦ (hasDerivAt_id' u |>.const_add r).hasDerivWithinAt)
    (add_right_injective r).injOn (fun s ↦ sin (μ * s) / √(cosh s - cosh r))
  rw [himg] at hiff; exact hiff.mpr (by simpa using hint_u)

private def stripBotLim (μ r x : ℝ) : ℂ :=
  if r < x then
    Complex.exp (((μ * x : ℝ) : ℂ) * Complex.I) / ((√((cosh x - cosh r) / 2) : ℝ) : ℂ)
  else if -r < x then
    -Complex.I * Complex.exp (((μ * x : ℝ) : ℂ) * Complex.I) / ((√((cosh r - cosh x) / 2) : ℝ) : ℂ)
  else
    -Complex.exp (((μ * x : ℝ) : ℂ) * Complex.I) / ((√((cosh x - cosh r) / 2) : ℝ) : ℂ)

private lemma cosh_sub_cosh_half_pos {a b : ℝ} (hab : |b| < |a|) : 0 < (cosh a - cosh b) / 2 :=
  half_pos (sub_pos.mpr (cosh_lt_cosh.mpr hab))

private lemma stripKernel_bottom_tendsto (μ : ℝ) {r x : ℝ} (hr : 0 < r)
    (hx_gt : x ≠ r) (hx_lt : x ≠ -r) :
    Tendsto (fun n : ℕ ↦ stripKernel μ r ((x : ℂ) + (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 (stripBotLim μ r x)) := by
  dsimp only [stripKernel, stripBotLim]
  set ε : ℕ → ℝ := fun n ↦ (n + 2 : ℝ)⁻¹
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hnum : Tendsto
      (fun n ↦ Complex.exp ((μ : ℂ) * ((x : ℂ) + (ε n : ℂ) * Complex.I) * Complex.I))
      atTop (𝓝 (Complex.exp (((μ * x : ℝ) : ℂ) * Complex.I))) :=
    (by push_cast; ring : (μ : ℂ) * ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) * Complex.I =
      ((μ * x : ℝ) : ℂ) * Complex.I) ▸ ((Complex.continuous_exp.comp
      ((continuous_const.mul (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).mul continuous_const)).tendsto 0).comp
      hε0
  have hw_tendsto : ∀ a : ℝ, Tendsto
      (fun n ↦ Complex.sinh ((((x : ℂ) + (ε n : ℂ) * Complex.I) + (a : ℂ)) / 2))
      atTop (𝓝 (sinh ((x + a) / 2) : ℂ)) := fun a ↦ by
    have heq : Complex.sinh ((((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) + (a : ℂ)) / 2) =
        (sinh ((x + a) / 2) : ℂ) := by rw [Complex.ofReal_sinh]; congr 1; apply Complex.ext <;> simp
    exact heq ▸ ((Complex.continuous_sinh.comp (((continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).add continuous_const).div_const 2)).tendsto
      0).comp hε0
  have hw_im : ∀ a : ℝ, ∀ᶠ n in atTop,
      0 ≤ (Complex.sinh ((((x : ℂ) + (ε n : ℂ) * Complex.I) + (a : ℂ)) / 2)).im := fun a ↦
    Eventually.of_forall fun n ↦ by
      have hε_pos : 0 < ε n := by dsimp only [ε]; positivity
      have hε_pi : ε n ≤ π := (inv_le_one_of_one_le₀
        (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans (by linarith [two_le_pi])
      rw [show (((x : ℂ) + (ε n : ℂ) * Complex.I) + (a : ℂ)) / 2 =
          (((x + a) / 2 : ℝ) : ℂ) + ((ε n / 2 : ℝ) : ℂ) * Complex.I by apply Complex.ext <;> simp,
        complex_sinh_ofReal_add_mul_I, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.ofReal_re, Complex.I_im]
      simpa using mul_nonneg (cosh_pos ((x + a) / 2)).le
        (sin_pos_of_pos_of_lt_pi (half_pos hε_pos) (by linarith [two_le_pi])).le
  rcases lt_trichotomy x r with hxr | rfl | hxr
  · rw [ite_eq_right hxr.not_gt]
    rcases lt_trichotomy x (-r) with hxnr | rfl | hxnr
    · rw [ite_eq_right hxnr.not_gt]
      have h1 : Tendsto (fun n ↦ Complex.sqrt (Complex.sinh
          ((((x : ℂ) + (ε n : ℂ) * Complex.I) - (r : ℂ)) / 2))) atTop
          (𝓝 ((√(-sinh ((x - r) / 2)) : ℂ) * Complex.I)) := by
        simpa [sub_eq_add_neg] using tendsto_complex_sqrt_ofReal_neg
          (sinh_neg_iff.mpr (by linarith)) (hw_tendsto (-r)) (hw_im (-r))
      have h2 := tendsto_complex_sqrt_ofReal_neg
        (sinh_neg_iff.mpr (by linarith)) (hw_tendsto r) (hw_im r)
      have hprod : ((√(-sinh ((x - r) / 2)) : ℂ) * Complex.I) *
          ((√(-sinh ((x + r) / 2)) : ℂ) * Complex.I) =
          -((√((cosh x - cosh r) / 2) : ℝ) : ℂ) := by
        have hsq : √(-sinh ((x - r) / 2)) * √(-sinh ((x + r) / 2)) =
            √((cosh x - cosh r) / 2) := by
          rw [← sqrt_mul (by linarith [(sinh_neg_iff.mpr (by linarith : (x - r) / 2 < 0)).le]),
            cosh_sub_cosh_eq]; ring_nf
        calc ((√(-sinh ((x - r) / 2)) : ℂ) * Complex.I) *
              ((√(-sinh ((x + r) / 2)) : ℂ) * Complex.I)
            = ((√(-sinh ((x - r) / 2)) * √(-sinh ((x + r) / 2)) : ℝ) : ℂ) *
                (Complex.I * Complex.I) := by push_cast; ring
          _ = -((√((cosh x - cosh r) / 2) : ℝ) : ℂ) := by rw [hsq, Complex.I_mul_I]; ring
      have hpos := cosh_sub_cosh_half_pos (a := x) (b := r)
        (by rw [abs_of_pos hr, abs_of_neg (by linarith)]; linarith)
      have hlim := hnum.div (hprod ▸ h1.mul h2)
        (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr hpos).ne'))
      exact (by ring : Complex.exp (((μ * x : ℝ) : ℂ) * Complex.I) /
        -((√((cosh x - cosh r) / 2) : ℝ) : ℂ) =
        -Complex.exp (((μ * x : ℝ) : ℂ) * Complex.I) /
          ((√((cosh x - cosh r) / 2) : ℝ) : ℂ)) ▸ hlim
    · exact absurd rfl hx_lt
    · rw [ite_eq_left hxnr]
      have h1 : Tendsto (fun n ↦ Complex.sqrt (Complex.sinh
          ((((x : ℂ) + (ε n : ℂ) * Complex.I) - (r : ℂ)) / 2))) atTop
          (𝓝 ((√(-sinh ((x - r) / 2)) : ℂ) * Complex.I)) := by
        simpa [sub_eq_add_neg] using tendsto_complex_sqrt_ofReal_neg
          (sinh_neg_iff.mpr (by linarith)) (hw_tendsto (-r)) (hw_im (-r))
      have h2 := tendsto_complex_sqrt_ofReal_pos (sinh_pos_iff.mpr (by linarith)) (hw_tendsto r)
      have hprod : ((√(-sinh ((x - r) / 2)) : ℂ) * Complex.I) * (√(sinh ((x + r) / 2)) : ℂ) =
          Complex.I * ((√((cosh r - cosh x) / 2) : ℝ) : ℂ) := by
        have hsq : √(-sinh ((x - r) / 2)) * √(sinh ((x + r) / 2)) =
            √((cosh r - cosh x) / 2) := by
          rw [← sqrt_mul (by linarith [(sinh_neg_iff.mpr (by linarith : (x - r) / 2 < 0)).le]),
            cosh_sub_cosh_eq r x, show (r - x) / 2 = -((x - r) / 2) by ring, sinh_neg, add_comm r x]
          ring_nf
        calc ((√(-sinh ((x - r) / 2)) : ℂ) * Complex.I) * (√(sinh ((x + r) / 2)) : ℂ)
            = Complex.I * ((√(-sinh ((x - r) / 2)) * √(sinh ((x + r) / 2)) : ℝ) : ℂ) := by
                push_cast; ring
          _ = Complex.I * ((√((cosh r - cosh x) / 2) : ℝ) : ℂ) := by rw [hsq]
      have hpos := cosh_sub_cosh_half_pos (a := r) (b := x)
        (by rw [abs_of_pos hr]; exact abs_lt.mpr ⟨hxnr, hxr⟩)
      have hlim := hnum.div (hprod ▸ h1.mul h2)
        (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr hpos).ne'))
      exact (by rw [div_eq_mul_inv, mul_inv, Complex.inv_I]; ring :
        Complex.exp (((μ * x : ℝ) : ℂ) * Complex.I) /
          (Complex.I * ((√((cosh r - cosh x) / 2) : ℝ) : ℂ)) =
          -Complex.I * Complex.exp (((μ * x : ℝ) : ℂ) * Complex.I) /
            ((√((cosh r - cosh x) / 2) : ℝ) : ℂ)) ▸ hlim
  · exact absurd rfl hx_gt
  · rw [ite_eq_left hxr]
    have h1 : Tendsto (fun n ↦ Complex.sqrt (Complex.sinh
        ((((x : ℂ) + (ε n : ℂ) * Complex.I) - (r : ℂ)) / 2))) atTop
        (𝓝 (√(sinh ((x - r) / 2)) : ℂ)) := by
      simpa [sub_eq_add_neg] using tendsto_complex_sqrt_ofReal_pos
        (sinh_pos_iff.mpr (by linarith)) (hw_tendsto (-r))
    have h2 := tendsto_complex_sqrt_ofReal_pos (sinh_pos_iff.mpr (by linarith)) (hw_tendsto r)
    have hprod : (√(sinh ((x - r) / 2)) : ℂ) * (√(sinh ((x + r) / 2)) : ℂ) =
        ((√((cosh x - cosh r) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sqrt_mul (sinh_pos_iff.mpr (by linarith : 0 < (x - r) / 2)).le,
        cosh_sub_cosh_eq]; ring_nf
    have hpos := cosh_sub_cosh_half_pos (a := x) (b := r)
      (by rw [abs_of_pos hr, abs_of_pos (lt_trans hr hxr)]; exact hxr)
    exact hnum.div (hprod ▸ h1.mul h2) (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr hpos).ne')

private lemma stripKernel_top_eq (μ r x : ℝ) :
    stripKernel μ r ((x : ℂ) + (π : ℂ) * Complex.I) =
      -Complex.I * ((exp (-π * μ) : ℝ) : ℂ) * Complex.exp (((μ * x : ℝ) : ℂ) * Complex.I) /
        ((√((cosh x + cosh r) / 2) : ℝ) : ℂ) := by
  dsimp only [stripKernel]
  have hs : ∀ a : ℝ, Complex.sinh ((((x : ℂ) + (π : ℂ) * Complex.I) + (a : ℂ)) / 2) =
      ((cosh ((x + a) / 2) : ℝ) : ℂ) * Complex.I := fun a ↦ by
    rw [show (((x : ℂ) + (π : ℂ) * Complex.I) + (a : ℂ)) / 2 =
        (((x + a) / 2 : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I by apply Complex.ext <;> simp,
      complex_sinh_ofReal_add_mul_I]; simp
  rw [show (((x : ℂ) + (π : ℂ) * Complex.I) - (r : ℂ)) / 2 =
      (((x : ℂ) + (π : ℂ) * Complex.I) + ((-r : ℝ) : ℂ)) / 2 by push_cast; ring,
    hs (-r), hs r, complex_sqrt_ofReal_mul_I_mul (cosh_pos _).le (cosh_pos _).le,
    show cosh ((x + -r) / 2) * cosh ((x + r) / 2) = (cosh x + cosh r) / 2 by
      rw [← sub_eq_add_neg, cosh_add_cosh_eq]; ring]
  have hexp : Complex.exp ((μ : ℂ) * ((x : ℂ) + (π : ℂ) * Complex.I) * Complex.I) =
      ((exp (-π * μ) : ℝ) : ℂ) * Complex.exp (((μ * x : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; apply Complex.ext
    · simp; ring
    · simp
  rw [hexp, div_eq_mul_inv, mul_inv, Complex.inv_I]; ring

private lemma continuousOn_stripKernel_horiz (μ r y : ℝ) (hy0 : 0 < y) (hypi : y ≤ π) {R : ℝ}
    (hR : 0 ≤ R) :
    ContinuousOn (fun x : ℝ ↦ stripKernel μ r ((x : ℂ) + (y : ℂ) * Complex.I)) (Icc (-R) R) := by
  refine (differentiableOn_stripKernel μ r (R := R) hy0 hypi).continuousOn.comp
    (Complex.continuous_ofReal.add continuous_const).continuousOn fun x hx ↦ ?_
  rw [Complex.mem_reProdIm, uIcc_of_le (neg_le_self hR), uIcc_of_le hypi]
  exact ⟨by simpa using hx, ⟨by simp, by simpa using hypi⟩⟩

private lemma exp_mul_I_add_neg (a : ℝ) :
    Complex.exp ((a : ℂ) * Complex.I) + Complex.exp (((-a : ℝ) : ℂ) * Complex.I) =
      ((2 * cos a : ℝ) : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg]; push_cast; ring

private lemma exp_mul_I_sub_neg (a : ℝ) :
    Complex.exp ((a : ℂ) * Complex.I) - Complex.exp (((-a : ℝ) : ℂ) * Complex.I) =
      2 * Complex.I * ((sin a : ℝ) : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg]; push_cast; ring

private lemma intervalIntegral_neg_to_self_eq {f : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : IntervalIntegrable f volume (-R) R) :
    (∫ x in (-R)..R, f x) = ∫ s in (0 : ℝ)..R, (f s + f (-s)) := by
  have h1 : IntervalIntegrable f volume (-R) 0 := hf.mono_set
    (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right hR)
  have h2 : IntervalIntegrable f volume 0 R := hf.mono_set
    (by rw [uIcc_of_le hR, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left (by linarith))
  have hneg : IntervalIntegrable (fun s ↦ f (-s)) volume 0 R := by
    simpa using (IntervalIntegrable.iff_comp_neg (a := (0 : ℝ)) (b := -R)).mp h1.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_add h2 hneg, intervalIntegral.integral_comp_neg, neg_zero, add_comm]

private lemma stripBotLim_add_neg {μ r s : ℝ} (hr : 0 < r) (hs0 : 0 < s) (hsr : s ≠ r) :
    stripBotLim μ r s + stripBotLim μ r (-s) =
      if s < r then
        -(√2 : ℂ) * Complex.I * ((2 * (cos (μ * s) / √(cosh r - cosh s)) : ℝ) : ℂ)
      else
        (√2 : ℂ) * Complex.I * ((2 * (sin (μ * s) / √(cosh s - cosh r)) : ℝ) : ℂ) := by
  have hexp_pos : Complex.exp (((μ * s : ℝ) : ℂ) * Complex.I) +
      Complex.exp (((μ * (-s) : ℝ) : ℂ) * Complex.I) = ((2 * cos (μ * s) : ℝ) : ℂ) := by
    simpa [mul_neg] using exp_mul_I_add_neg (μ * s)
  have hexp_sub : Complex.exp (((μ * s : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((μ * (-s) : ℝ) : ℂ) * Complex.I) =
      2 * Complex.I * ((sin (μ * s) : ℝ) : ℂ) := by
    simpa [mul_neg] using exp_mul_I_sub_neg (μ * s)
  rcases lt_or_gt_of_ne hsr with hlt | hgt
  · rw [ite_eq_left hlt]; dsimp only [stripBotLim]
    rw [ite_eq_right hlt.not_gt, ite_eq_left (by linarith : -r < s),
      ite_eq_right (by linarith : ¬(r < -s)), ite_eq_left (by linarith : -r < -s), cosh_neg]
    have hpos : 0 < cosh r - cosh s :=
      sub_pos.mpr (cosh_lt_cosh.mpr (by rw [abs_of_pos hs0, abs_of_pos hr]; exact hlt))
    have hsq : √(cosh r - cosh s) ≠ 0 := (sqrt_pos.mpr hpos).ne'
    have hs2 : √2 ≠ 0 := by positivity
    rw [show -Complex.I * Complex.exp (((μ * s : ℝ) : ℂ) * Complex.I) /
          ((√((cosh r - cosh s) / 2) : ℝ) : ℂ) +
        -Complex.I * Complex.exp (((μ * (-s) : ℝ) : ℂ) * Complex.I) /
          ((√((cosh r - cosh s) / 2) : ℝ) : ℂ) =
        -Complex.I * (Complex.exp (((μ * s : ℝ) : ℂ) * Complex.I) +
          Complex.exp (((μ * (-s) : ℝ) : ℂ) * Complex.I)) /
          ((√((cosh r - cosh s) / 2) : ℝ) : ℂ) by ring, hexp_pos, sqrt_div hpos.le 2]
    push_cast; field_simp
  · rw [ite_eq_right hgt.not_gt]; dsimp only [stripBotLim]
    rw [ite_eq_left hgt, ite_eq_right (by linarith : ¬(r < -s)),
      ite_eq_right (by linarith : ¬(-r < -s)), cosh_neg]
    have hpos : 0 < cosh s - cosh r :=
      sub_pos.mpr (cosh_lt_cosh.mpr (by rw [abs_of_pos hr, abs_of_pos hs0]; exact hgt))
    have hsq : √(cosh s - cosh r) ≠ 0 := (sqrt_pos.mpr hpos).ne'
    have hs2 : √2 ≠ 0 := by positivity
    rw [show Complex.exp (((μ * s : ℝ) : ℂ) * Complex.I) /
          ((√((cosh s - cosh r) / 2) : ℝ) : ℂ) +
        -Complex.exp (((μ * (-s) : ℝ) : ℂ) * Complex.I) /
          ((√((cosh s - cosh r) / 2) : ℝ) : ℂ) =
        (Complex.exp (((μ * s : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((μ * (-s) : ℝ) : ℂ) * Complex.I)) /
          ((√((cosh s - cosh r) / 2) : ℝ) : ℂ) by ring, hexp_sub, sqrt_div hpos.le 2]
    push_cast; field_simp

private lemma intervalIntegrable_cos_div_sqrt_cosh_sub {r : ℝ} (hr : 0 < r) (μ : ℝ) :
    IntervalIntegrable (fun s ↦ cos (μ * s) / √(cosh r - cosh s)) volume 0 r := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
  have hm : AEStronglyMeasurable (fun s ↦ cos (μ * s) / √(cosh r - cosh s))
      (volume.restrict (Ioc 0 r)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) measurableSet_Ioo
    have hcs : cosh s < cosh r :=
      cosh_lt_cosh.mpr (by rw [abs_of_pos hs.1, abs_of_pos hr]; exact hs.2)
    exact (ContinuousAt.div
      ((continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt)
      ((Continuous.sqrt (continuous_const.sub continuous_cosh)).continuousAt)
      (sqrt_pos.mpr (sub_pos.mpr hcs)).ne').continuousWithinAt
  have hdom : IntegrableOn (fun s : ℝ ↦ (2 / √r) * (r - s) ^ (-(1 / 2 : ℝ))) (Ioc 0 r) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    simpa using (((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := r)
      (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left r).symm).const_mul (2 / √r)
  refine hdom.mono' hm ?_
  have hae : ∀ᵐ s ∂(volume.restrict (Ioc 0 r)), s ∈ Ioo 0 r := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton r)] with s hsr hsIoc
    exact ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hsr⟩
  filter_upwards [hae] with s hs
  have hcosh : cosh r - cosh s ≥ (r / 4) * (r - s) := by
    rw [cosh_sub_cosh_eq]
    nlinarith [self_le_sinh_of_nonneg (show 0 ≤ (r - s) / 2 by linarith [hs.2]),
      self_le_sinh_of_nonneg (show 0 ≤ (r + s) / 2 by linarith [hs.1, hr]), hs.1, hs.2, hr]
  have hsqrt : √(cosh r - cosh s) ≥ (√r / 2) * √(r - s) := by
    have hsq : √((r / 4) * (r - s)) = (√r / 2) * √(r - s) := by
      rw [sqrt_mul (by positivity), sqrt_div hr.le,
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, sqrt_sq two_pos.le]
    exact hsq ▸ sqrt_le_sqrt hcosh
  have hpos_d : 0 < (√r / 2) * √(r - s) :=
    mul_pos (half_pos (sqrt_pos.mpr hr)) (sqrt_pos.mpr (sub_pos.mpr hs.2))
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le hpos_d hsqrt)]
  calc |cos (μ * s)| / √(cosh r - cosh s)
      ≤ 1 / ((√r / 2) * √(r - s)) := div_le_div₀ zero_le_one (abs_cos_le_one _) hpos_d hsqrt
    _ = (2 / √r) * (r - s) ^ (-(1 / 2 : ℝ)) := by
        rw [rpow_neg (sub_pos.mpr hs.2).le, ← sqrt_eq_rpow]; ring

private lemma stripKernel_bottom_tendsto_integral (μ : ℝ) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    Tendsto (fun n : ℕ ↦
        ∫ x in (-R)..R, stripKernel μ r ((x : ℂ) + (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 ((√2 : ℂ) * Complex.I *
        (((2 * (∫ s in r..R, sin (μ * s) / √(cosh s - cosh r)) -
          √2 * π * conicalLegendre μ r : ℝ) : ℝ) : ℂ))) := by
  have hR0 : 0 ≤ R := by linarith
  have hε_pos : ∀ n : ℕ, 0 < ((n + 2 : ℝ)⁻¹ : ℝ) := fun n ↦ by positivity
  have hε_pi : ∀ n : ℕ, ((n + 2 : ℝ)⁻¹ : ℝ) ≤ π := fun n ↦
    (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
      (by linarith [two_le_pi])
  simp_rw [fun n ↦ intervalIntegral_neg_to_self_eq hR0
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      (continuousOn_stripKernel_horiz μ r _ (hε_pos n) (hε_pi n) hR0).integrableOn_Icc)]
  let gLim : ℝ → ℂ := fun s ↦
    if s < r then -(√2 : ℂ) * Complex.I * ((2 * (cos (μ * s) / √(cosh r - cosh s)) : ℝ) : ℂ)
    else (√2 : ℂ) * Complex.I * ((2 * (sin (μ * s) / √(cosh s - cosh r)) : ℝ) : ℂ)
  let dom : ℝ → ℝ := fun s ↦ (4 * exp (π * |μ|) / √r) * |s - r| ^ (-(1 / 2 : ℝ))
  have hdom : IntervalIntegrable dom volume 0 R := by
    have ha : IntegrableOn (fun s : ℝ ↦ (r - s) ^ (-(1 / 2 : ℝ))) (Ioc 0 r) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp
        (by simpa using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r)
          (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left r).symm)
    have hb : IntegrableOn (fun s : ℝ ↦ (s - r) ^ (-(1 / 2 : ℝ))) (Ioc r R) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
        (by simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R - r)
          (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_right r)
    have ha' : IntervalIntegrable (fun s : ℝ ↦ |s - r| ^ (-(1 / 2 : ℝ))) volume 0 r := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
      refine ha.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
      rcases eq_or_lt_of_le hs.2 with rfl | hslt
      · simp
      · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hslt)]
    have hb' : IntervalIntegrable (fun s : ℝ ↦ |s - r| ^ (-(1 / 2 : ℝ))) volume r R := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
      exact hb.congr_fun (fun s hs ↦ by rw [abs_of_pos (sub_pos.mpr hs.1)]) measurableSet_Ioc
    exact (ha'.trans hb').const_mul (4 * exp (π * |μ|) / √r)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun s : ℝ ↦ stripKernel μ r ((s : ℂ) + (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I) +
        stripKernel μ r (((-s : ℝ) : ℂ) + (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I))
      (volume.restrict (uIoc 0 R)) := fun n ↦ by
    rw [uIoc_of_le hR0]
    have hc := continuousOn_stripKernel_horiz μ r _ (hε_pos n) (hε_pi n) hR0
    exact ((hc.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by linarith)))).add
      (hc.comp continuous_neg.continuousOn fun s (hs : s ∈ Ioc 0 R) ↦
        ⟨by linarith [hs.2], by linarith [hs.1]⟩)).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ n : ℕ, ∀ᵐ s ∂volume, s ∈ uIoc 0 R →
      ‖stripKernel μ r ((s : ℂ) + (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I) +
       stripKernel μ r (((-s : ℝ) : ℂ) + (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I)‖ ≤ dom s := by
    intro n; filter_upwards [compl_mem_ae_iff.mpr (measure_singleton r)] with s (hsr : s ≠ r) hsR
    rw [uIoc_of_le hR0] at hsR
    have hsingle : ∀ t : ℝ, |t| ≠ r →
        ‖stripKernel μ r ((t : ℂ) + (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I)‖ ≤
          (2 * exp (π * |μ|) / √r) * abs (|t| - r) ^ (-(1 / 2 : ℝ)) := fun t htr_abs ↦ by
      have htr : t ≠ r := fun h ↦ htr_abs (by rw [h, abs_of_pos hr])
      have htnr : t ≠ -r := fun h ↦ htr_abs (by rw [h, abs_neg, abs_of_pos hr])
      have h1 : |t - r| / 2 ≤ |sinh ((t - r) / 2)| := by
        simpa [abs_div] using abs_le_abs_sinh ((t - r) / 2)
      have h2 : |t + r| / 2 ≤ |sinh ((t + r) / 2)| := by
        simpa [abs_div] using abs_le_abs_sinh ((t + r) / 2)
      have hprod_abs : (r / 4) * abs (|t| - r) ≤ (|t - r| / 2) * (|t + r| / 2) := by
        rcases le_total 0 t with ht0 | ht0
        · rw [abs_of_nonneg ht0]
          calc (r / 4) * |t - r| ≤ (|t + r| / 4) * |t - r| := by
                gcongr; rw [abs_of_pos (by linarith)]; linarith
            _ = (|t - r| / 2) * (|t + r| / 2) := by ring
        · rw [abs_of_nonpos ht0, show abs (-t - r) = |t + r| by rw [← abs_neg]; ring_nf,
            abs_of_neg (by linarith : t - r < 0)]
          nlinarith [abs_nonneg (t + r)]
      have hsqrt : (√r / 2) * √(abs (|t| - r)) ≤
          √(|sinh ((t - r) / 2)| * |sinh ((t + r) / 2)|) := by
        have hsq' : √((r / 4) * abs (|t| - r)) = (√r / 2) * √(abs (|t| - r)) := by
          rw [sqrt_mul (by positivity), sqrt_div hr.le,
            show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, sqrt_sq two_pos.le]
        exact hsq' ▸ sqrt_le_sqrt
          (hprod_abs.trans (mul_le_mul h1 h2 (by positivity) (abs_nonneg _)))
      have hden_pos : 0 < (√r / 2) * √(abs (|t| - r)) :=
        mul_pos (half_pos (sqrt_pos.mpr hr)) (sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr htr_abs)))
      refine (norm_stripKernel_le μ r t _ (hε_pos n) (hε_pi n) htr htnr).trans ?_
      calc exp (π * |μ|) / √(|sinh ((t - r) / 2)| * |sinh ((t + r) / 2)|)
          ≤ exp (π * |μ|) / ((√r / 2) * √(abs (|t| - r))) :=
            div_le_div_of_nonneg_left (exp_pos _).le hden_pos hsqrt
        _ = (2 * exp (π * |μ|) / √r) * abs (|t| - r) ^ (-(1 / 2 : ℝ)) := by
            rw [rpow_neg (abs_nonneg _), ← sqrt_eq_rpow]; ring
    have hs_abs : |s| = s := abs_of_pos hsR.1
    have hb1 := hsingle s (by rwa [hs_abs])
    have hb2 := hsingle (-s) (by rwa [abs_neg, hs_abs])
    rw [hs_abs] at hb1; rw [abs_neg, hs_abs] at hb2
    exact (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by dsimp only [dom]; ring))
  have hae_lim : ∀ᵐ s ∂volume, s ∈ uIoc 0 R →
      Tendsto (fun n : ℕ ↦ stripKernel μ r ((s : ℂ) + (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I) +
        stripKernel μ r (((-s : ℝ) : ℂ) + (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 (gLim s)) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton r)] with s (hsr : s ≠ r) hsR
    rw [uIoc_of_le hR0] at hsR
    have hsum := (stripKernel_bottom_tendsto μ (r := r) (x := s) hr hsr
      (by linarith [hr, hsR.1])).add (stripKernel_bottom_tendsto μ (r := r) (x := -s) hr
        (by linarith [hr, hsR.1]) (fun h ↦ hsr (by linarith)))
    rwa [stripBotLim_add_neg hr hsR.1 hsr] at hsum
  have htend := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    dom (Eventually.of_forall hmeas) (Eventually.of_forall hbound) hdom hae_lim
  have hint_mid : IntegrableOn (fun s ↦ cos (μ * s) / √(cosh r - cosh s)) (Ioc 0 r) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp
      (intervalIntegrable_cos_div_sqrt_cosh_sub hr μ)
  have hint_tail : IntegrableOn (fun s ↦ sin (μ * s) / √(cosh s - cosh r)) (Ioc r R) :=
    (integrand_sin_sub_integrableOn_Ioi μ hr.le).mono_set Ioc_subset_Ioi_self
  have h1 : IntervalIntegrable gLim volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    have h1_i : IntegrableOn
        (fun s ↦ (-(√2 : ℂ) * Complex.I * 2) * Complex.ofRealCLM (cos (μ * s) / √(cosh r - cosh s)))
        (Ioc 0 r) :=
      (Complex.ofRealCLM.integrable_comp hint_mid).const_mul (-(√2 : ℂ) * Complex.I * 2)
    refine ((h1_i.mono_set Ioo_subset_Ioc_self).congr_fun
      (fun s hs ↦ ?_) measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm
    dsimp only [gLim, Complex.ofRealCLM_apply]; rw [ite_eq_left hs.2]; push_cast; ring
  have h2 : IntervalIntegrable gLim volume r R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
    have h2_i : IntegrableOn
        (fun s ↦ ((√2 : ℂ) * Complex.I * 2) * Complex.ofRealCLM (sin (μ * s) / √(cosh s - cosh r)))
        (Ioc r R) :=
      (Complex.ofRealCLM.integrable_comp hint_tail).const_mul ((√2 : ℂ) * Complex.I * 2)
    refine h2_i.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    dsimp only [gLim, Complex.ofRealCLM_apply]; rw [ite_eq_right hs.1.not_gt]; push_cast; ring
  have hg_eval : ∫ s in (0 : ℝ)..R, gLim s = (√2 : ℂ) * Complex.I *
      (((2 * (∫ s in r..R, sin (μ * s) / √(cosh s - cosh r)) -
        √2 * π * conicalLegendre μ r : ℝ) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hi1 : ∫ s in (0 : ℝ)..r, gLim s = -(√2 : ℂ) * Complex.I *
        ((2 * ∫ s in (0 : ℝ)..r, cos (μ * s) / √(cosh r - cosh s) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ show gLim s =
          (-(√2 : ℂ) * Complex.I * 2) * Complex.ofRealCLM (cos (μ * s) / √(cosh r - cosh s)) by
            dsimp only [gLim, Complex.ofRealCLM_apply]; rw [ite_eq_left hs.2]; push_cast; ring,
        integral_const_mul,
        Complex.ofRealCLM.integral_comp_comm (hint_mid.mono_set Ioo_subset_Ioc_self)]
      simp only [Complex.ofRealCLM_apply]; push_cast; ring
    have hi2 : ∫ s in r..R, gLim s =
        (√2 : ℂ) * Complex.I * ((2 * ∫ s in r..R, sin (μ * s) / √(cosh s - cosh r) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le,
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ show gLim s =
          ((√2 : ℂ) * Complex.I * 2) * Complex.ofRealCLM (sin (μ * s) / √(cosh s - cosh r)) by
            dsimp only [gLim, Complex.ofRealCLM_apply]
            rw [ite_eq_right hs.1.not_gt]; push_cast; ring,
        integral_const_mul, Complex.ofRealCLM.integral_comp_comm hint_tail]
      simp only [Complex.ofRealCLM_apply]; push_cast; ring
    have hcon_eq : 2 * (∫ s in (0 : ℝ)..r, cos (μ * s) / √(cosh r - cosh s)) =
        √2 * π * conicalLegendre μ r := by
      rw [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo,
        conicalLegendre_eq_integral_Ioo μ hr]
      have hsq2 : √2 ^ 2 = 2 := sq_sqrt two_pos.le
      have hpi : π ≠ 0 := pi_ne_zero
      field_simp; linear_combination (∫ t in Ioo 0 r, cos (μ * t) / √(cosh r - cosh t)) * hsq2.symm
    rw [hi1, hi2, hcon_eq]; push_cast; ring
  exact hg_eval ▸ htend

private lemma stripKernel_rect_identity (μ : ℝ) {r : ℝ} (hr : 0 < r) :
    2 * (∫ s in Ioi r, sin (μ * s) / √(cosh s - cosh r)) -
      √2 * π * conicalLegendre μ r +
      2 * exp (-π * μ) * (∫ s in Ioi 0, cos (μ * s) / √(cosh s + cosh r)) = 0 := by
  have hint_pos := integrand_sin_sub_integrableOn_Ioi μ hr.le
  have hint_top_cos := integrand_cosh_sum_integrable μ r
  let botLim : ℝ → ℂ := fun R ↦ (√2 : ℂ) * Complex.I *
    (((2 * (∫ s in r..R, sin (μ * s) / √(cosh s - cosh r)) -
      √2 * π * conicalLegendre μ r : ℝ) : ℝ) : ℂ)
  let topLim : ℝ → ℂ := fun R ↦ -(√2 : ℂ) * Complex.I *
    (((2 * exp (-π * μ) * (∫ s in (0 : ℝ)..R, cos (μ * s) / √(cosh s + cosh r)) : ℝ) : ℝ) : ℂ)
  have hbound_R : ∀ R ≥ r + 2, ‖botLim R - topLim R‖ ≤
      8 * π * exp (π * |μ| + r / 2) * exp (-R / 2) := fun R hR ↦ by
    have hR0 : 0 ≤ R := by linarith
    have hrR : r < R := by linarith
    have htop_eq :
        (∫ x in (-R)..R, stripKernel μ r ((x : ℂ) + (π : ℂ) * Complex.I)) = topLim R := by
      rw [intervalIntegral_neg_to_self_eq hR0
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
          (continuousOn_stripKernel_horiz μ r π pi_pos le_rfl hR0).integrableOn_Icc)]
      have hcongr : EqOn
          (fun x : ℝ ↦ stripKernel μ r ((x : ℂ) + (π : ℂ) * Complex.I) +
            stripKernel μ r (((-x : ℝ) : ℂ) + (π : ℂ) * Complex.I))
          (fun x : ℝ ↦ (-(√2 : ℂ) * Complex.I * ((2 * exp (-π * μ) : ℝ) : ℂ)) *
            Complex.ofRealCLM (cos (μ * x) / √(cosh x + cosh r))) (uIcc (0 : ℝ) R) := fun x _ ↦ by
        dsimp only [Complex.ofRealCLM_apply]
        rw [stripKernel_top_eq μ r x, stripKernel_top_eq μ r (-x), cosh_neg]
        have hexp_sum : Complex.exp (((μ * x : ℝ) : ℂ) * Complex.I) +
            Complex.exp (((μ * (-x) : ℝ) : ℂ) * Complex.I) = ((2 * cos (μ * x) : ℝ) : ℂ) := by
          simpa [mul_neg] using exp_mul_I_add_neg (μ * x)
        have hsq : √(cosh x + cosh r) ≠ 0 := (sqrt_pos.mpr (add_pos (cosh_pos x) (cosh_pos r))).ne'
        have hs2 : √2 ≠ 0 := by positivity
        rw [show -Complex.I * ((exp (-π * μ) : ℝ) : ℂ) *
                Complex.exp (((μ * x : ℝ) : ℂ) * Complex.I) /
                ((√((cosh x + cosh r) / 2) : ℝ) : ℂ) +
              -Complex.I * ((exp (-π * μ) : ℝ) : ℂ) *
                Complex.exp (((μ * (-x) : ℝ) : ℂ) * Complex.I) /
                ((√((cosh x + cosh r) / 2) : ℝ) : ℂ) =
              -Complex.I * ((exp (-π * μ) : ℝ) : ℂ) * (Complex.exp (((μ * x : ℝ) : ℂ) * Complex.I) +
                Complex.exp (((μ * (-x) : ℝ) : ℂ) * Complex.I)) /
                ((√((cosh x + cosh r) / 2) : ℝ) : ℂ) by ring,
          hexp_sum, sqrt_div (add_pos (cosh_pos x) (cosh_pos r)).le 2]
        push_cast; field_simp
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
        Complex.ofRealCLM.intervalIntegral_comp_comm ((intervalIntegrable_iff_integrableOn_Ioc_of_le
          hR0).mpr (hint_top_cos.mono_set Ioc_subset_Ioi_self))]
      dsimp only [topLim, Complex.ofRealCLM_apply]; push_cast; ring
    have hrect_le : ∀ n : ℕ,
        ‖(∫ x in (-R)..R, stripKernel μ r ((x : ℂ) + (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I)) -
          (∫ x in (-R)..R, stripKernel μ r ((x : ℂ) + (π : ℂ) * Complex.I))‖ ≤
          8 * π * exp (π * |μ| + r / 2) * exp (-R / 2) := fun n ↦ by
      let y : ℝ := (n + 2 : ℝ)⁻¹
      have hε : 0 < y := by dsimp only [y]; positivity
      have hεpi : y ≤ π := (inv_le_one_of_one_le₀
        (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans (by linarith [two_le_pi])
      let z₀ : ℂ := ((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I
      let w₀ : ℂ := (R : ℂ) + (π : ℂ) * Complex.I
      have hdiff : DifferentiableOn ℂ (stripKernel μ r) ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]) := by
        simpa [z₀, w₀] using differentiableOn_stripKernel μ r hε hεpi
      have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (stripKernel μ r) z₀ w₀ hdiff
      simp only [z₀, w₀, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add, smul_eq_mul] at hcauchy
      rw [show (∫ x in (-R)..R, stripKernel μ r ((x : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ x in (-R)..R, stripKernel μ r ((x : ℂ) + (π : ℂ) * Complex.I)) =
          Complex.I • (∫ t in y..π, stripKernel μ r (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
          Complex.I • (∫ t in y..π, stripKernel μ r ((R : ℂ) + (t : ℂ) * Complex.I)) by
        simp only [smul_eq_mul]; linear_combination hcauchy]
      have hR_pos : 0 < R := lt_trans hr hrR
      have hright := norm_stripKernel_vertical_edge_le μ r R hr
        (by rw [abs_of_pos hR_pos]; linarith) hε hεpi
      have hleft := norm_stripKernel_vertical_edge_le μ r (-R) hr
        (by rw [abs_neg, abs_of_pos hR_pos]; linarith) hε hεpi
      rw [abs_of_pos hR_pos] at hright; rw [abs_neg, abs_of_pos hR_pos] at hleft
      calc ‖Complex.I • (∫ t in y..π, stripKernel μ r (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
            Complex.I • (∫ t in y..π, stripKernel μ r ((R : ℂ) + (t : ℂ) * Complex.I))‖
          ≤ ‖∫ t in y..π, stripKernel μ r (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ +
            ‖∫ t in y..π, stripKernel μ r ((R : ℂ) + (t : ℂ) * Complex.I)‖ := by
            simpa using norm_sub_le
              (Complex.I • ∫ t in y..π, stripKernel μ r (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I))
              (Complex.I • ∫ t in y..π, stripKernel μ r ((R : ℂ) + (t : ℂ) * Complex.I))
        _ ≤ 8 * π * exp (π * |μ| + r / 2) * exp (-R / 2) := by linarith
    exact le_of_tendsto ((stripKernel_bottom_tendsto_integral μ hr hrR).sub
      tendsto_const_nhds).norm (Eventually.of_forall fun n ↦ by simpa [htop_eq] using hrect_le n)
  let L_bot : ℂ := (√2 : ℂ) * Complex.I *
    (((2 * (∫ s in Ioi r, sin (μ * s) / √(cosh s - cosh r)) -
      √2 * π * conicalLegendre μ r : ℝ) : ℝ) : ℂ)
  let L_top : ℂ := -(√2 : ℂ) * Complex.I *
    (((2 * exp (-π * μ) * (∫ s in Ioi 0, cos (μ * s) / √(cosh s + cosh r)) : ℝ) : ℝ) : ℂ)
  have htend_bot : Tendsto botLim atTop (𝓝 L_bot) :=
    tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds.mul (intervalIntegral_tendsto_integral_Ioi r hint_pos tendsto_id)).sub
        tendsto_const_nhds))
  have htend_top : Tendsto topLim atTop (𝓝 L_top) :=
    tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_const_nhds.mul (intervalIntegral_tendsto_integral_Ioi 0 hint_top_cos tendsto_id)))
  have htend_rhs : Tendsto (fun R : ℝ ↦ 8 * π * exp (π * |μ| + r / 2) * exp (-R / 2))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp tendsto_id).atBot_div_const two_pos))
  let Rseq : ℕ → ℝ := fun n ↦ r + 2 + n
  have hRseq : Tendsto Rseq atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  have hL_eq : L_bot = L_top := sub_eq_zero.mp <| norm_le_zero_iff.mp <|
    le_of_tendsto_of_tendsto' ((htend_bot.sub htend_top).norm.comp hRseq)
      (htend_rhs.comp hRseq) fun n ↦
        hbound_R _ (by dsimp only [Rseq]; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hne : (√2 : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr two_pos).ne') Complex.I_ne_zero
  have hreal_eq :
      (((2 * (∫ s in Ioi r, sin (μ * s) / √(cosh s - cosh r)) -
        √2 * π * conicalLegendre μ r : ℝ) : ℝ) : ℂ) =
      -((2 * exp (-π * μ) * (∫ s in Ioi 0, cos (μ * s) / √(cosh s + cosh r)) : ℝ) : ℂ) := by
    dsimp only [L_bot, L_top] at hL_eq
    exact mul_left_cancel₀ hne (by linear_combination hL_eq)
  rw [← Complex.ofReal_neg] at hreal_eq; linarith [Complex.ofReal_inj.mp hreal_eq]

private lemma continuous_conicalLegendre_right (μ : ℝ) :
    Continuous (conicalLegendre μ) := by
  rw [show conicalLegendre μ = Function.uncurry conicalLegendre ∘ fun t ↦ (μ, t) from rfl]
  exact continuous_conicalLegendre.comp (continuous_const.prodMk continuous_id)

/-- **Hyperbolic-sum Fourier cosine integral**: for `μ ∈ ℝ` and `r ≥ 0`,
`∫ s in Ioi 0, cos (μ * s) / √(cosh s + cosh r) =
  (π / (√2 * cosh (π * μ))) * conicalLegendre μ r`. -/
theorem integral_Ioi_cos_div_sqrt_cosh_add (μ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ s in Ioi 0, cos (μ * s) / √(cosh s + cosh r) =
      (π / (√2 * cosh (π * μ))) * conicalLegendre μ r := by
  have hpos : ∀ {r' : ℝ}, 0 < r' →
      ∫ s in Ioi 0, cos (μ * s) / √(cosh s + cosh r') =
        (π / (√2 * cosh (π * μ))) * conicalLegendre μ r' := fun {r'} hr' ↦ by
    have hp := stripKernel_rect_identity μ hr'
    have hm := stripKernel_rect_identity (-μ) hr'
    simp only [neg_mul, sin_neg, neg_div, integral_neg, cos_neg, conicalLegendre_neg_left] at hm
    rw [show exp (-(π * -μ)) = exp (π * μ) by ring_nf] at hm
    rw [show exp (-π * μ) = exp (-(π * μ)) by ring_nf] at hp
    have hsum : 2 * (2 * cosh (π * μ)) *
        (∫ s in Ioi 0, cos (μ * s) / √(cosh s + cosh r')) =
        2 * √2 * π * conicalLegendre μ r' := by rw [cosh_eq]; linarith
    have hden1 : √2 ≠ 0 := by positivity
    have hden2 : cosh (π * μ) ≠ 0 := (cosh_pos _).ne'
    have hsq2 : √2 ^ 2 = 2 := sq_sqrt two_pos.le
    calc ∫ s in Ioi 0, cos (μ * s) / √(cosh s + cosh r')
        = (2 * (2 * cosh (π * μ)) * (∫ s in Ioi 0, cos (μ * s) / √(cosh s + cosh r'))) /
            (4 * cosh (π * μ)) := by field_simp; ring
      _ = (2 * √2 * π * conicalLegendre μ r') / (4 * cosh (π * μ)) := by rw [hsum]
      _ = (π / (√2 * cosh (π * μ))) * conicalLegendre μ r' := by
            rw [eq_comm, mul_comm, ← mul_div_assoc, div_eq_div_iff (mul_ne_zero hden1 hden2)
              (mul_ne_zero (by norm_num) hden2)]
            linear_combination -2 * π * conicalLegendre μ r' * cosh (π * μ) * hsq2
  rcases eq_or_lt_of_le hr with rfl | hr'
  · let rSeq : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
    have hr_pos : ∀ n : ℕ, 0 < rSeq n := fun n ↦ by positivity
    have hr_lim : Tendsto rSeq atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlhs := tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ √2 * exp (-(1 / 2 : ℝ) * s))
      (Eventually.of_forall fun n ↦ (integrand_cosh_sum_integrable μ (rSeq n)).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_of_all _ (norm_cos_div_sqrt_cosh_add_le μ (rSeq n)))
      ((integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0).const_mul √2)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
          exact tendsto_const_nhds.div
            (tendsto_const_nhds.add ((continuous_cosh.tendsto 0).comp hr_lim)).sqrt
            (sqrt_pos.mpr (add_pos (cosh_pos s) (cosh_pos 0))).ne')
    have hrhs := tendsto_const_nhds (x := π / (√2 * cosh (π * μ))).mul
      (((continuous_conicalLegendre_right μ).tendsto 0).comp hr_lim)
    exact tendsto_nhds_unique (hlhs.congr fun n ↦ hpos (hr_pos n)) hrhs
  · exact hpos hr'

/-- **Second Mehler–Dirichlet integral**: for `μ ∈ ℝ` and `r ≥ 0`,
`(√2 / π) * ∫ s in Ioi r, sin (μ * s) / √(cosh s - cosh r) = tanh (π * μ) * conicalLegendre μ r`. -/
theorem integral_Ioi_sin_div_sqrt_cosh_sub (μ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (√2 / π) * ∫ s in Ioi r, sin (μ * s) / √(cosh s - cosh r) =
      tanh (π * μ) * conicalLegendre μ r := by
  have hpos : ∀ {r' : ℝ}, 0 < r' →
      (√2 / π) * ∫ s in Ioi r', sin (μ * s) / √(cosh s - cosh r') =
        tanh (π * μ) * conicalLegendre μ r' := fun {r'} hr' ↦ by
    have hrect := stripKernel_rect_identity μ hr'
    rw [integral_Ioi_cos_div_sqrt_cosh_add μ hr'.le] at hrect
    have hsq2 : √2 ≠ 0 := by positivity
    have hpi : π ≠ 0 := pi_ne_zero
    have hcosh : cosh (π * μ) ≠ 0 := (cosh_pos _).ne'
    have h1_sub : 1 - exp (-π * μ) / cosh (π * μ) = tanh (π * μ) := by
      rw [show -π * μ = -(π * μ) by ring, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
      field_simp; ring
    calc (√2 / π) * ∫ s in Ioi r', sin (μ * s) / √(cosh s - cosh r')
        = (√2 / π) * ((√2 * π * conicalLegendre μ r' -
            2 * exp (-π * μ) * ((π / (√2 * cosh (π * μ))) * conicalLegendre μ r')) / 2) := by
            congr 1; linarith
      _ = conicalLegendre μ r' * (1 - exp (-π * μ) / cosh (π * μ)) := by
            have hs2 : √2 ^ 2 = 2 := sq_sqrt two_pos.le
            field_simp; linear_combination conicalLegendre μ r' * cosh (π * μ) * hs2
      _ = tanh (π * μ) * conicalLegendre μ r' := by rw [h1_sub, mul_comm]
  rcases eq_or_lt_of_le hr with rfl | hr'
  · let rSeq : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
    have hr_pos : ∀ n : ℕ, 0 < rSeq n := fun n ↦ by positivity
    have hr_lim : Tendsto rSeq atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let F : ℕ → ℝ → ℝ := fun n u ↦ sin (μ * (rSeq n + u)) / √(cosh (rSeq n + u) - cosh (rSeq n))
    have hmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioi 0)) := fun n ↦
      ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦ by
        have hpos_diff : 0 < cosh (rSeq n + u) - cosh (rSeq n) :=
          sub_pos.mpr (cosh_lt_cosh.mpr
            (by rw [abs_of_pos (hr_pos n), abs_of_pos (by linarith [hr_pos n])]; linarith))
        exact (ContinuousAt.div
          ((continuous_sin.comp (continuous_const.mul
            (continuous_const.add continuous_id))).continuousAt)
          ((Continuous.sqrt ((continuous_cosh.comp (continuous_const.add continuous_id)).sub
            continuous_const)).continuousAt)
          (sqrt_pos.mpr hpos_diff).ne').continuousWithinAt) measurableSet_Ioi
    have hlhs_u := tendsto_integral_filter_of_dominated_convergence (sinSubDom μ)
      (Eventually.of_forall hmeas)
      (Eventually.of_forall fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact norm_sin_sub_shift_le μ (hr_pos n).le hu)
      (integrableOn_sinSubDom μ)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
          dsimp only [F]
          have harg : Tendsto (fun n : ℕ ↦ rSeq n + u) atTop (𝓝 u) := by
            simpa using hr_lim.add tendsto_const_nhds
          have hcu : cosh 0 < cosh u := cosh_lt_cosh.mpr (by simpa [abs_of_pos hu] using hu)
          exact ((continuous_sin.tendsto (μ * u)).comp (tendsto_const_nhds.mul harg)).div
            ((((continuous_cosh.tendsto u).comp harg).sub
              ((continuous_cosh.tendsto 0).comp hr_lim)).sqrt)
            (sqrt_pos.mpr (sub_pos.mpr hcu)).ne')
    have hshift_eq : ∀ n : ℕ, ∫ u in Ioi 0, F n u =
        ∫ s in Ioi (rSeq n), sin (μ * s) / √(cosh s - cosh (rSeq n)) := fun n ↦ by
      have himg : (fun u : ℝ ↦ rSeq n + u) '' Ioi 0 = Ioi (rSeq n) := by
        ext s; simp only [mem_image, mem_Ioi]
        exact ⟨fun ⟨u, hu, hsu⟩ ↦ by linarith, fun hs ↦ ⟨s - rSeq n, by linarith, by ring⟩⟩
      have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
        measurableSet_Ioi (f := fun u ↦ rSeq n + u) (f' := fun _ ↦ (1 : ℝ))
        (fun u _ ↦ (hasDerivAt_id' u |>.const_add (rSeq n)).hasDerivWithinAt)
        (add_right_injective (rSeq n)).injOn
        (fun s ↦ sin (μ * s) / √(cosh s - cosh (rSeq n)))
      rw [himg] at hcov; simpa [F] using hcov.symm
    have hlhs : Tendsto
        (fun n : ℕ ↦ (√2 / π) * ∫ s in Ioi (rSeq n), sin (μ * s) / √(cosh s - cosh (rSeq n)))
        atTop (𝓝 ((√2 / π) * ∫ s in Ioi 0, sin (μ * s) / √(cosh s - cosh 0))) := by
      simpa [hshift_eq] using tendsto_const_nhds.mul hlhs_u
    have hrhs := tendsto_const_nhds (x := tanh (π * μ)).mul
      (((continuous_conicalLegendre_right μ).tendsto 0).comp hr_lim)
    exact tendsto_nhds_unique (hlhs.congr fun n ↦ hpos (hr_pos n)) hrhs
  · exact hpos hr'

/-- Concrete base evaluation `conicalLegendre 0 0 = 1`. -/
theorem conicalLegendre_zero_zero : conicalLegendre 0 0 = 1 :=
  conicalLegendre_zero_right 0

end Real

