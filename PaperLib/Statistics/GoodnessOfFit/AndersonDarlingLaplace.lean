module

public import PaperLib.Statistics.GoodnessOfFit.AndersonDarlingSeries
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Marsaglia–Marsaglia Anderson–Darling Laplace Transform

This module proves the Glasser–Schlömilch exponential substitution integral
`Statistics.integral_exp_neg_sq_sub_div_sq` and evaluates the Laplace transform
`Statistics.integral_adAsymptoticCdf_laplace` of `Statistics.andersonDarlingAsymptoticCdf`
for $s > 1/8$ (all under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Statistics

/-- Glasser–Schlömilch exponential substitution integral:
$\int_0^\infty e^{-v^2 - \alpha^2 / v^2}\,dv =
  \frac{\sqrt{\pi}}{2} e^{-2\alpha}$ for $\alpha > 0$. -/
theorem integral_exp_neg_sq_sub_div_sq {α : ℝ} (hα : 0 < α) :
    ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v ^ 2 - α ^ 2 / v ^ 2) =
      (Real.sqrt Real.pi / 2) * Real.exp (-2 * α) := by
  have hint_pos : ∀ {c : ℝ}, 0 < c →
      IntegrableOn (fun v : ℝ ↦ Real.exp (-v ^ 2 - c ^ 2 / v ^ 2)) (Set.Ioi 0) := by
    intro c hc
    have hgauss : IntegrableOn (fun v : ℝ ↦ Real.exp (-v ^ 2)) (Set.Ioi 0) := by
      simpa using (integrable_exp_neg_mul_sq one_pos).integrableOn (s := Set.Ioi (0 : ℝ))
    refine hgauss.mono' ?_ ?_
    · have hc0 : ContinuousOn (fun v : ℝ ↦ Real.exp (-v ^ 2 - c ^ 2 / v ^ 2)) (Set.Ioi 0) := by
        refine Real.continuous_exp.continuousOn.comp ?_ (fun _ _ ↦ Set.mem_univ _)
        exact (continuous_pow 2).neg.continuousOn.sub
          (continuousOn_const.div (continuous_pow 2).continuousOn fun v hv ↦ pow_ne_zero 2 hv.ne')
      exact hc0.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have hnn : 0 ≤ c ^ 2 / v ^ 2 := by positivity
      exact Real.exp_le_exp.mpr (by linarith)
  have hf_deriv : ∀ v ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ α / x) (-α / v ^ 2) (Set.Ioi 0) v := fun v hv ↦ by
    have hd := ((hasDerivAt_inv hv.ne').const_mul α).hasDerivWithinAt (s := Set.Ioi 0)
    convert hd using 1
    · ext x; simp [div_eq_mul_inv]
    · ring
  have hf_anti : AntitoneOn (fun x : ℝ ↦ α / x) (Set.Ioi 0) := fun x hx y _ hxy ↦
    div_le_div_of_nonneg_left hα.le hx hxy
  have hf_img : (fun x : ℝ ↦ α / x) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext w; constructor
    · rintro ⟨v, hv, rfl⟩; exact div_pos hα hv
    · intro hw; exact ⟨α / w, div_pos hα hw, by simp [hα.ne']⟩
  have h_inv : ∫ v in Set.Ioi (0 : ℝ),
      (α / v ^ 2) * Real.exp (-v ^ 2 - α ^ 2 / v ^ 2) =
      ∫ w in Set.Ioi (0 : ℝ), Real.exp (-w ^ 2 - α ^ 2 / w ^ 2) := by
    have hcov := integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi
      hf_deriv hf_anti (fun w ↦ Real.exp (-w ^ 2 - α ^ 2 / w ^ 2))
    rw [hf_img] at hcov
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hpow : -(α / v) ^ 2 - α ^ 2 / (α / v) ^ 2 = -v ^ 2 - α ^ 2 / v ^ 2 := by
      field_simp [hv.ne', hα.ne']; ring
    simp only [smul_eq_mul, hpow]; ring
  let g : ℝ → ℝ := fun v ↦ v - α / v
  have hg_strict : StrictMonoOn g (Set.Ioi 0) := fun x hx y _ hxy ↦ by
    have : α / y < α / x := div_lt_div_of_pos_left hα hx hxy
    dsimp [g]; linarith
  have hg_deriv : ∀ v ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt g (1 + α / v ^ 2) (Set.Ioi 0) v :=
    fun v hv ↦ by
      have hd := (hasDerivAt_id v).sub ((hasDerivAt_inv hv.ne').const_mul α)
      convert hd.hasDerivWithinAt (s := Set.Ioi 0) using 1
      · ext x; simp [g, div_eq_mul_inv]
      · ring
  have hg_img : g '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_univ, iff_true]
    let v : ℝ := (u + Real.sqrt (u ^ 2 + 4 * α)) / 2
    have hdisc : u ^ 2 < u ^ 2 + 4 * α := by linarith
    have hsqrt_gt : |u| < Real.sqrt (u ^ 2 + 4 * α) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg u) hdisc
    have hv_pos : 0 < v := by
      have h1 : -u ≤ |u| := neg_le_abs u
      dsimp [v]; linarith
    refine ⟨v, hv_pos, ?_⟩
    have hsq : Real.sqrt (u ^ 2 + 4 * α) ^ 2 = u ^ 2 + 4 * α := Real.sq_sqrt (by positivity)
    have hmul : v * (v - u) = α := by
      dsimp [v]
      calc ((u + Real.sqrt (u ^ 2 + 4 * α)) / 2) *
            ((u + Real.sqrt (u ^ 2 + 4 * α)) / 2 - u)
          = (Real.sqrt (u ^ 2 + 4 * α) ^ 2 - u ^ 2) / 4 := by ring
        _ = α := by rw [hsq]; ring
    dsimp [g]; field_simp [hv_pos.ne']; linarith
  have hcov2 := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    hg_deriv hg_strict.monotoneOn (fun u : ℝ ↦ Real.exp (-u ^ 2 - 2 * α))
  rw [hg_img, setIntegral_univ] at hcov2
  have hgauss_val : ∫ u : ℝ, Real.exp (-u ^ 2 - 2 * α) =
      Real.sqrt Real.pi * Real.exp (-2 * α) := by
    have heq : (fun u : ℝ ↦ Real.exp (-u ^ 2 - 2 * α)) =
        fun u ↦ Real.exp (-2 * α) * Real.exp (-1 * u ^ 2) := funext fun u ↦ by
      rw [← Real.exp_add]; congr 1; ring
    rw [heq, integral_const_mul, integral_gaussian 1, div_one, mul_comm]
  have hid_integrand : Set.EqOn
      (fun v : ℝ ↦ (1 + α / v ^ 2) • Real.exp (-g v ^ 2 - 2 * α))
      (fun v ↦ Real.exp (-v ^ 2 - α ^ 2 / v ^ 2) +
        (α / v ^ 2) * Real.exp (-v ^ 2 - α ^ 2 / v ^ 2)) (Set.Ioi 0) := fun v hv ↦ by
    have hpow : -g v ^ 2 - 2 * α = -v ^ 2 - α ^ 2 / v ^ 2 := by
      dsimp [g]; field_simp [hv.ne']; ring
    simp only [smul_eq_mul, hpow]; ring
  have hint_a := hint_pos hα
  have hint_b : IntegrableOn (fun v : ℝ ↦ (α / v ^ 2) * Real.exp (-v ^ 2 - α ^ 2 / v ^ 2))
      (Set.Ioi 0) := by
    have hiff := integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn measurableSet_Ioi
      hf_deriv hf_anti (fun w ↦ Real.exp (-w ^ 2 - α ^ 2 / w ^ 2))
    rw [hf_img] at hiff
    refine (hiff.mp hint_a).congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
    have hpow : -(α / v) ^ 2 - α ^ 2 / (α / v) ^ 2 = -v ^ 2 - α ^ 2 / v ^ 2 := by
      field_simp [hv.ne', hα.ne']; ring
    simp only [smul_eq_mul, hpow]; ring
  rw [hgauss_val, setIntegral_congr_fun measurableSet_Ioi hid_integrand,
    integral_add hint_a hint_b, h_inv, ← two_mul] at hcov2
  have hdiv : ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v ^ 2 - α ^ 2 / v ^ 2) =
      (Real.sqrt Real.pi * Real.exp (-2 * α)) / 2 := by
    linarith
  rw [hdiv]; ring

private lemma lintegral_adTermKernel_eq {s b : ℝ} (hs : 1 / 8 < s) (hb : 0 < b) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-s * x) * x ^ (-1 / 2 : ℝ) * Real.exp (-b / x) *
          andersonDarlingIntegrand x b y) =
      ENNReal.ofReal ((Real.pi / (2 * Real.sqrt s)) *
        Real.exp (-Real.sqrt (b * (8 * s - 1) / 2))) := by
  have hs0 : 0 < s := by linarith
  have hs8 : 0 < s - 1 / 8 := by linarith
  let f1 : ℝ → ℝ → ℝ := fun x v ↦
    Real.exp (-s * x + b / (8 * v ^ 2) - v ^ 2) * v / Real.sqrt (v ^ 2 * x - b)
  have hstep1 (x : ℝ) (hx : 0 < x) :
      ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal
          (Real.exp (-s * x) * x ^ (-1 / 2 : ℝ) * Real.exp (-b / x) *
            andersonDarlingIntegrand x b y) =
        ∫⁻ v in Set.Ioi (Real.sqrt (b / x)), ENNReal.ofReal (f1 x v) := by
    let φ : ℝ → ℝ := fun y ↦ Real.sqrt (y ^ 2 + b / x)
    let φ' : ℝ → ℝ := fun y ↦ y / Real.sqrt (y ^ 2 + b / x)
    have hφ_deriv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' y) (Set.Ioi 0) y := by
      intro y _
      have hpos : y ^ 2 + b / x ≠ 0 := (by positivity : 0 < y ^ 2 + b / x).ne'
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + b / x) (2 * y) y := by
        simpa using (hasDerivAt_pow 2 y).add_const (b / x)
      have hd : HasDerivAt φ (2 * y / (2 * Real.sqrt (y ^ 2 + b / x))) y := h1.sqrt hpos
      convert hd.hasDerivWithinAt (s := Set.Ioi 0) using 1
      dsimp [φ']; ring
    have hφ_mono : MonotoneOn φ (Set.Ioi 0) := fun y₁ hy₁ y₂ _ h12 ↦
      Real.sqrt_le_sqrt (by gcongr; exact hy₁.le)
    have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (Real.sqrt (b / x)) := by
      ext v; constructor
      · rintro ⟨y, hy, rfl⟩
        exact Real.sqrt_lt_sqrt (by positivity) (lt_add_of_pos_left _ (sq_pos_of_pos hy))
      · intro hv
        have hv_pos : 0 < v := (Real.sqrt_nonneg _).trans_lt hv
        have hsq_lt : b / x < v ^ 2 := by
          have hsq : Real.sqrt (b / x) ^ 2 < v ^ 2 :=
            sq_lt_sq' (by linarith [Real.sqrt_nonneg (b / x)]) hv
          rwa [Real.sq_sqrt (by positivity)] at hsq
        refine ⟨Real.sqrt (v ^ 2 - b / x), Real.sqrt_pos.mpr (sub_pos.mpr hsq_lt), ?_⟩
        dsimp [φ]
        rw [Real.sq_sqrt (sub_nonneg.mpr hsq_lt.le), sub_add_cancel, Real.sqrt_sq hv_pos.le]
    let g : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (f1 x v)
    have hcov := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
      hφ_deriv hφ_mono g
    rw [hφ_img] at hcov
    rw [hcov]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hden_pos : 0 < y ^ 2 + b / x := by positivity
    have hφ'_nn : 0 ≤ φ' y := by dsimp [φ']; exact div_nonneg hy.le (Real.sqrt_nonneg _)
    rw [← ENNReal.ofReal_mul hφ'_nn]
    congr 1
    have hsq_φ : φ y ^ 2 = y ^ 2 + b / x := Real.sq_sqrt hden_pos.le
    have hsub_eq : φ y ^ 2 * x - b = x * y ^ 2 := by
      rw [hsq_φ]; field_simp [hx.ne']; ring
    have hsqrt_sub : Real.sqrt (φ y ^ 2 * x - b) = Real.sqrt x * y := by
      rw [hsub_eq, Real.sqrt_mul hx.le, Real.sqrt_sq hy.le]
    have hexp_eq : -s * x + b / (8 * φ y ^ 2) - φ y ^ 2 =
        (-s * x) + (-b / x) + ((1 / 8 : ℝ) * (x * b) / (y ^ 2 * x + b)) + (-y ^ 2) := by
      rw [hsq_φ]
      have hne1 : y ^ 2 * x + b ≠ 0 := by positivity
      have hne2 : y ^ 2 + b / x ≠ 0 := by positivity
      field_simp [hx.ne', hne1, hne2]
      ring
    have hx_rpow : x ^ (-1 / 2 : ℝ) = (Real.sqrt x)⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
    dsimp [φ', g, f1]
    rw [andersonDarlingIntegrand_def, hx_rpow, hsqrt_sub, hexp_eq,
      Real.exp_add, Real.exp_add, Real.exp_add]
    have hφ_pos : 0 < φ y := Real.sqrt_pos.mpr hden_pos
    field_simp [hy.ne', (Real.sqrt_pos.mpr hx).ne', hφ_pos.ne']
    dsimp [φ]; congr 1; field_simp [hx.ne']
  have heq_lhs : ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-s * x) * x ^ (-1 / 2 : ℝ) * Real.exp (-b / x) *
          andersonDarlingIntegrand x b y) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ),
        (if b < v ^ 2 * x then ENNReal.ofReal (f1 x v) else 0) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [hstep1 x hx, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun v ↦ ?_
    simp only [Set.indicator_apply, Set.mem_Ioi]
    by_cases hv0 : 0 < v
    · have hiff : Real.sqrt (b / x) < v ↔ b < v ^ 2 * x := by
        constructor
        · intro hv
          have hsq : Real.sqrt (b / x) ^ 2 < v ^ 2 :=
            sq_lt_sq' (by linarith [Real.sqrt_nonneg (b / x)]) hv
          rw [Real.sq_sqrt (div_nonneg hb.le hx.le)] at hsq
          exact (div_lt_iff₀ hx).mp hsq
        · intro hvx
          rw [← Real.sqrt_sq hv0.le]
          exact Real.sqrt_lt_sqrt (div_nonneg hb.le hx.le) ((div_lt_iff₀ hx).mpr hvx)
      by_cases hlt : b < v ^ 2 * x
      · simp [hv0, hlt, hiff.mpr hlt]
      · simp [hv0, hlt, mt hiff.mp hlt]
    · have hnot : ¬Real.sqrt (b / x) < v :=
        not_lt_of_ge ((not_lt.mp hv0).trans (Real.sqrt_nonneg _))
      simp [hv0, hnot]
  have hf1_meas : Measurable (fun p : ℝ × ℝ ↦
      if b < p.2 ^ 2 * p.1 then ENNReal.ofReal (f1 p.1 p.2) else 0) := by
    refine Measurable.ite (measurableSet_lt measurable_const
      ((measurable_snd.pow_const 2).mul measurable_fst)) ?_ measurable_const
    refine ENNReal.measurable_ofReal.comp ?_
    refine (((((measurable_const.mul measurable_fst).add
      (measurable_const.div (measurable_const.mul (measurable_snd.pow_const 2)))).sub
      (measurable_snd.pow_const 2)).exp).mul measurable_snd).div ?_
    exact (((measurable_snd.pow_const 2).mul measurable_fst).sub measurable_const).sqrt
  have hswap : ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ),
        (if b < v ^ 2 * x then ENNReal.ofReal (f1 x v) else 0) =
      ∫⁻ v in Set.Ioi (0 : ℝ), ∫⁻ x in Set.Ioi (0 : ℝ),
        (if b < v ^ 2 * x then ENNReal.ofReal (f1 x v) else 0) :=
    lintegral_lintegral_swap hf1_meas.aemeasurable
  have hstep2 (v : ℝ) (hv : 0 < v) :
      ∫⁻ x in Set.Ioi (0 : ℝ), (if b < v ^ 2 * x then ENNReal.ofReal (f1 x v) else 0) =
        ENNReal.ofReal (Real.sqrt (Real.pi / s) *
          Real.exp (-v ^ 2 - ((s - 1 / 8) * b) / v ^ 2)) := by
    have hsplit_set : ∫⁻ x in Set.Ioi (0 : ℝ),
        (if b < v ^ 2 * x then ENNReal.ofReal (f1 x v) else 0) =
        ∫⁻ x in Set.Ioi (b / v ^ 2), ENNReal.ofReal (f1 x v) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun x ↦ ?_
      simp only [Set.indicator_apply, Set.mem_Ioi]
      by_cases hx0 : 0 < x
      · by_cases hlt : b < v ^ 2 * x
        · have hbx : b / v ^ 2 < x := (div_lt_iff₀' (pow_pos hv 2)).mpr hlt
          simp [hx0, hlt, hbx]
        · have hbx : ¬b / v ^ 2 < x := by rwa [div_lt_iff₀' (pow_pos hv 2)]
          simp [hx0, hlt, hbx]
      · have hbx : ¬b / v ^ 2 < x := not_lt_of_ge ((not_lt.mp hx0).trans (by positivity))
        simp [hx0, hbx]
    rw [hsplit_set]
    let ψ : ℝ → ℝ := fun u ↦ (b + u ^ 2) / v ^ 2
    let ψ' : ℝ → ℝ := fun u ↦ 2 * u / v ^ 2
    have hψ_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' u) (Set.Ioi 0) u :=
      fun u _ ↦ by
        have hd := ((hasDerivAt_const u b).add (hasDerivAt_pow 2 u)).div_const (v ^ 2)
        convert hd.hasDerivWithinAt (s := Set.Ioi 0) using 1
        dsimp [ψ']; ring
    have hψ_mono : MonotoneOn ψ (Set.Ioi 0) := fun u₁ hu₁ u₂ _ h12 ↦
      div_le_div_of_nonneg_right (add_le_add_right (sq_le_sq' (by linarith [hu₁.le]) h12) b)
        (sq_nonneg v)
    have hψ_img : ψ '' Set.Ioi (0 : ℝ) = Set.Ioi (b / v ^ 2) := by
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩
        dsimp [ψ]
        exact div_lt_div_of_pos_right (lt_add_of_pos_right b (sq_pos_of_pos hu)) (pow_pos hv 2)
      · intro hx
        have hsub : 0 < v ^ 2 * x - b := sub_pos.mpr ((div_lt_iff₀' (pow_pos hv 2)).mp hx)
        refine ⟨Real.sqrt (v ^ 2 * x - b), Real.sqrt_pos.mpr hsub, ?_⟩
        dsimp [ψ]; rw [Real.sq_sqrt hsub.le]; field_simp [hv.ne']; ring
    have hcov := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
      hψ_deriv hψ_mono (fun x ↦ ENNReal.ofReal (f1 x v))
    rw [hψ_img] at hcov
    rw [hcov]
    have hcongr_u : Set.EqOn
        (fun u : ℝ ↦ ENNReal.ofReal (ψ' u) * ENNReal.ofReal (f1 (ψ u) v))
        (fun u : ℝ ↦ ENNReal.ofReal ((2 / v) *
          Real.exp (-v ^ 2 - (s - 1 / 8) * b / v ^ 2) * Real.exp (-(s / v ^ 2) * u ^ 2)))
        (Set.Ioi 0) := fun u hu ↦ by
      have hψ'_nn : 0 ≤ ψ' u := div_nonneg (mul_nonneg zero_le_two hu.le) (sq_nonneg v)
      dsimp only
      rw [← ENNReal.ofReal_mul hψ'_nn]
      have hsub_u : v ^ 2 * ψ u - b = u ^ 2 := by dsimp [ψ]; field_simp [hv.ne']; ring
      have hexp_u : -s * ψ u + b / (8 * v ^ 2) - v ^ 2 =
          (-v ^ 2 - (s - 1 / 8) * b / v ^ 2) + -(s / v ^ 2) * u ^ 2 := by
        dsimp [ψ]; field_simp [hv.ne']; ring
      have hval_u : ψ' u * f1 (ψ u) v =
          (2 / v) * Real.exp (-v ^ 2 - (s - 1 / 8) * b / v ^ 2) *
            Real.exp (-(s / v ^ 2) * u ^ 2) := by
        dsimp [ψ', f1]
        rw [hsub_u, Real.sqrt_sq hu.le, hexp_u, Real.exp_add]
        field_simp [hv.ne', hu.ne']
      rw [hval_u]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_u]
    have hu_int : IntegrableOn (fun u : ℝ ↦ (2 / v) *
        Real.exp (-v ^ 2 - (s - 1 / 8) * b / v ^ 2) * Real.exp (-(s / v ^ 2) * u ^ 2))
        (Set.Ioi 0) := by
      have hi : Integrable (fun u : ℝ ↦ Real.exp (-(s / v ^ 2) * u ^ 2))
          (volume.restrict (Set.Ioi 0)) :=
        (integrable_exp_neg_mul_sq (div_pos hs0 (pow_pos hv 2))).integrableOn (s := Set.Ioi 0)
      exact (hi.const_mul ((2 / v) * Real.exp (-v ^ 2 - (s - 1 / 8) * b / v ^ 2))).congr
        (Eventually.of_forall fun u ↦ by ring)
    rw [← ofReal_integral_eq_lintegral_ofReal hu_int
        (Eventually.of_forall fun u ↦ by positivity),
      integral_const_mul, integral_gaussian_Ioi (s / v ^ 2),
      show Real.sqrt (Real.pi / (s / v ^ 2)) = v * Real.sqrt (Real.pi / s) by
        rw [div_div_eq_mul_div, mul_comm Real.pi (v ^ 2), mul_div_assoc,
          Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv.le]]
    congr 1; field_simp [hv.ne']
  rw [heq_lhs, hswap, setLIntegral_congr_fun measurableSet_Ioi hstep2]
  let α : ℝ := Real.sqrt ((s - 1 / 8) * b)
  have hα : 0 < α := Real.sqrt_pos.mpr (mul_pos hs8 hb)
  have hv_int : IntegrableOn (fun v : ℝ ↦ Real.sqrt (Real.pi / s) *
      Real.exp (-v ^ 2 - ((s - 1 / 8) * b) / v ^ 2)) (Set.Ioi 0) := by
    have hgauss : IntegrableOn (fun v : ℝ ↦ Real.exp (-v ^ 2)) (Set.Ioi 0) := by
      simpa using (integrable_exp_neg_mul_sq one_pos).integrableOn (s := Set.Ioi 0)
    refine (hgauss.const_mul (Real.sqrt (Real.pi / s))).mono' ?_ ?_
    · refine ((Real.continuous_exp.continuousOn.comp ?_ (fun _ _ ↦ Set.mem_univ _)).const_mul
        _).aestronglyMeasurable measurableSet_Ioi
      exact (continuous_pow 2).neg.continuousOn.sub
        (continuousOn_const.div (continuous_pow 2).continuousOn fun v hv ↦ pow_ne_zero 2 hv.ne')
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
      have : 0 ≤ (s - 1 / 8) * b / v ^ 2 := by positivity
      linarith
  have hcongr_v : Set.EqOn
      (fun v : ℝ ↦ Real.sqrt (Real.pi / s) * Real.exp (-v ^ 2 - ((s - 1 / 8) * b) / v ^ 2))
      (fun v : ℝ ↦ Real.sqrt (Real.pi / s) * Real.exp (-v ^ 2 - α ^ 2 / v ^ 2))
      (Set.Ioi 0) := fun v _ ↦ by dsimp [α]; rw [Real.sq_sqrt (by positivity)]
  rw [← ofReal_integral_eq_lintegral_ofReal hv_int (Eventually.of_forall fun v ↦ by positivity),
    setIntegral_congr_fun measurableSet_Ioi hcongr_v, integral_const_mul,
    integral_exp_neg_sq_sub_div_sq hα]
  congr 1
  have hα_eq : 2 * α = Real.sqrt (b * (8 * s - 1) / 2) := by
    rw [← Real.sqrt_sq (mul_nonneg zero_le_two hα.le)]
    congr 1; rw [mul_pow]; dsimp [α]; rw [Real.sq_sqrt (by positivity)]; ring
  rw [show (-2 * α : ℝ) = -(2 * α) by ring, hα_eq, Real.sqrt_div Real.pi_pos.le,
    show Real.sqrt Real.pi / Real.sqrt s *
        (Real.sqrt Real.pi / 2 * Real.exp (-Real.sqrt (b * (8 * s - 1) / 2))) =
      (Real.sqrt Real.pi * Real.sqrt Real.pi) / (2 * Real.sqrt s) *
        Real.exp (-Real.sqrt (b * (8 * s - 1) / 2)) by ring,
    Real.mul_self_sqrt Real.pi_pos.le]

private lemma adScale_rpow_neg_half (j : ℕ) :
    (andersonDarlingScale j) ^ (-1 / 2 : ℝ) =
      (2 * Real.sqrt 2) / ((4 * (j : ℝ) + 1) * Real.pi) := by
  have hb : 0 < andersonDarlingScale j := by rw [andersonDarlingScale_def]; positivity
  have h4j : 0 < 4 * (j : ℝ) + 1 := by positivity
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hb.le,
    ← Real.sqrt_eq_rpow, andersonDarlingScale_def]
  have h8 : Real.sqrt (1 / 8 : ℝ) = (2 * Real.sqrt 2)⁻¹ := by
    rw [one_div, Real.sqrt_inv, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  rw [mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq h4j.le, Real.sqrt_sq Real.pi_pos.le, h8]
  field_simp [h4j.ne', Real.pi_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']

private lemma integrableOn_adTerm_laplace {s : ℝ} (hs : 1 / 8 < s) (j : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-s * x) * andersonDarlingTerm x j) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * andersonDarlingTerm x j =
        (2 / Real.sqrt s) * ((-1 : ℝ) ^ j * Real.Gamma ((j : ℝ) + 1 / 2) /
          (Nat.factorial j : ℝ)) *
          Real.exp (-((4 * (j : ℝ) + 1) * Real.pi / 4) * Real.sqrt (8 * s - 1)) := by
  let b : ℝ := andersonDarlingScale j
  have hb : 0 < b := by dsimp [b]; rw [andersonDarlingScale_def]; positivity
  have hs0 : 0 < s := by linarith
  let K : ℝ → ℝ := fun x ↦
    Real.exp (-s * x) * (x * b) ^ (-1 / 2 : ℝ) * Real.exp (-b / x) *
      ∫ y in Set.Ioi (0 : ℝ), andersonDarlingIntegrand x b y
  have hK_meas : AEStronglyMeasurable K (volume.restrict (Set.Ioi 0)) := by
    let g_ext : ℝ × ℝ → ℝ := fun p ↦
      Real.exp ((1 / 8 : ℝ) * (max p.1 0 * b) / (p.2 ^ 2 * max p.1 0 + b)) *
        Real.exp (-p.2 ^ 2)
    have hg_cont : Continuous g_ext := by
      have hmax : Continuous (fun p : ℝ × ℝ ↦ max p.1 0) :=
        continuous_fst.max continuous_const
      refine (Real.continuous_exp.comp ?_).mul
        (Real.continuous_exp.comp (continuous_snd.pow 2 |>.neg))
      refine ((continuous_const.mul (hmax.mul continuous_const))).div
        (((continuous_snd.pow 2).mul hmax).add continuous_const) fun p ↦ ?_
      have : 0 < p.2 ^ 2 * max p.1 0 + b := by positivity
      exact this.ne'
    have hg_int_meas : StronglyMeasurable (fun x : ℝ ↦
        ∫ y in Set.Ioi (0 : ℝ), g_ext (x, y)) :=
      (hg_cont.stronglyMeasurable.integral_prod_right
        (ν := volume.restrict (Set.Ioi 0)) (f := fun x y ↦ g_ext (x, y)))
    have hK_eq_on : Set.EqOn K (fun x : ℝ ↦
        Real.exp (-s * x) * (x * b) ^ (-1 / 2 : ℝ) * Real.exp (-b / x) *
          ∫ y in Set.Ioi (0 : ℝ), g_ext (x, y)) (Set.Ioi 0) := fun x hx ↦ by
      dsimp [K]; congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [andersonDarlingIntegrand_def]; dsimp [g_ext]; rw [max_eq_left hx.le]
    have hpref : Measurable (fun x : ℝ ↦
        Real.exp (-s * x) * (x * b) ^ (-1 / 2 : ℝ) * Real.exp (-b / x)) :=
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
        ((measurable_id.mul measurable_const).pow_const _)).mul
        (Real.continuous_exp.measurable.comp (measurable_const.div measurable_id))
    exact (hpref.stronglyMeasurable.mul hg_int_meas).aestronglyMeasurable.congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦
        (hK_eq_on hx).symm))
  have hK_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ K x := fun x hx ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg (mul_nonneg hx.le hb.le) _)) (Real.exp_pos _).le)
      (setIntegral_nonneg measurableSet_Ioi fun y _ ↦ by
        rw [andersonDarlingIntegrand_def]; positivity)
  have hK_lint : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (K x) =
      ENNReal.ofReal (b ^ (-1 / 2 : ℝ) * (Real.pi / (2 * Real.sqrt s)) *
        Real.exp (-Real.sqrt (b * (8 * s - 1) / 2))) := by
    have heq_inner : Set.EqOn (fun x ↦ ENNReal.ofReal (K x))
        (fun x ↦ ENNReal.ofReal (b ^ (-1 / 2 : ℝ)) *
          ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal
            (Real.exp (-s * x) * x ^ (-1 / 2 : ℝ) * Real.exp (-b / x) *
              andersonDarlingIntegrand x b y)) (Set.Ioi 0) := fun x hx ↦ by
      have hxb_eq : (x * b) ^ (-1 / 2 : ℝ) = b ^ (-1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ) := by
        rw [Real.mul_rpow hx.le hb.le, mul_comm]
      have hinner_eq : ∫ y in Set.Ioi (0 : ℝ),
          Real.exp (-s * x) * x ^ (-1 / 2 : ℝ) * Real.exp (-b / x) *
            andersonDarlingIntegrand x b y =
          (Real.exp (-s * x) * x ^ (-1 / 2 : ℝ) * Real.exp (-b / x)) *
            ∫ y in Set.Ioi (0 : ℝ), andersonDarlingIntegrand x b y := integral_const_mul _ _
      have hint_slice : IntegrableOn (fun y ↦
          Real.exp (-s * x) * x ^ (-1 / 2 : ℝ) * Real.exp (-b / x) *
            andersonDarlingIntegrand x b y) (Set.Ioi 0) :=
        (integrableOn_andersonDarlingIntegrand hx hb).const_mul _
      have hof := ofReal_integral_eq_lintegral_ofReal hint_slice
        (Eventually.of_forall fun y ↦ mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (Real.rpow_nonneg hx.le _)) (Real.exp_pos _).le)
          (by rw [andersonDarlingIntegrand_def]; positivity))
      dsimp only
      rw [← hof, hinner_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)]
      congr 1; dsimp [K]; rw [hxb_eq]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi heq_inner, lintegral_const_mul' _ _
        ENNReal.ofReal_ne_top, lintegral_adTermKernel_eq hs hb,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _), mul_assoc]
  have hK_int : IntegrableOn K (Set.Ioi 0) := by
    refine ⟨hK_meas, ?_⟩
    rw [HasFiniteIntegral]
    have hae : (fun x ↦ ‖K x‖ₑ) =ᵐ[volume.restrict (Set.Ioi 0)] fun x ↦ ENNReal.ofReal (K x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.eNorm_eq_ofReal (hK_nn x hx)]
    rw [lintegral_congr_ae hae, hK_lint]
    exact ENNReal.ofReal_lt_top
  have hK_val : ∫ x in Set.Ioi (0 : ℝ), K x =
      b ^ (-1 / 2 : ℝ) * (Real.pi / (2 * Real.sqrt s)) *
        Real.exp (-Real.sqrt (b * (8 * s - 1) / 2)) := by
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] K :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hK_nn)
    rw [integral_eq_lintegral_of_nonneg_ae hnn hK_int.aestronglyMeasurable, hK_lint,
      ENNReal.toReal_ofReal (by positivity)]
  have hterm_eq : (fun x : ℝ ↦ Real.exp (-s * x) * andersonDarlingTerm x j) =
      fun x ↦ andersonDarlingCdfCoeff j * K x := funext fun x ↦ by
    rw [andersonDarlingTerm_def]; dsimp [K, b]; ring
  rw [hterm_eq]
  refine ⟨hK_int.const_mul _, ?_⟩
  rw [integral_const_mul, hK_val]
  have hexp_eq : Real.sqrt (b * (8 * s - 1) / 2) =
      ((4 * (j : ℝ) + 1) * Real.pi / 4) * Real.sqrt (8 * s - 1) := by
    dsimp [b]; rw [andersonDarlingScale_def]
    rw [show (1 / 8 : ℝ) * (4 * (j : ℝ) + 1) ^ 2 * Real.pi ^ 2 * (8 * s - 1) / 2 =
        (((4 * (j : ℝ) + 1) * Real.pi / 4) ^ 2) * (8 * s - 1) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [show b ^ (-1 / 2 : ℝ) = (2 * Real.sqrt 2) / ((4 * (j : ℝ) + 1) * Real.pi) from
      adScale_rpow_neg_half j, hexp_eq, andersonDarlingCdfCoeff_def]
  have h4j : 0 < 4 * (j : ℝ) + 1 := by positivity
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  field_simp [h4j.ne', Real.pi_pos.ne', (Real.sqrt_pos.mpr hs0).ne']
  nlinarith [hsq2]

private lemma ring_choose_neg_half (j : ℕ) :
    Ring.choose (-1 / 2 : ℝ) j =
      (-1 : ℝ) ^ j * Real.Gamma ((j : ℝ) + 1 / 2) /
        (Real.sqrt Real.pi * (Nat.factorial j : ℝ)) := by
  induction j with
  | zero =>
    simp only [Ring.choose_zero_right, pow_zero, one_mul, CharP.cast_eq_zero, zero_add,
      Real.Gamma_one_half_eq, Nat.factorial_zero, Nat.cast_one, mul_one]
    exact (div_self (Real.sqrt_pos.mpr Real.pi_pos).ne').symm
  | succ j ih =>
    have hcho : Ring.choose (-1 / 2 : ℝ) (j + 1) =
        (((-1 / 2 : ℝ) - j) / (j + 1)) * Ring.choose (-1 / 2 : ℝ) j := by
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
        Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast, pow_one, pow_zero, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, smul_eq_mul, smul_eq_mul]
      field_simp [show (j : ℝ) + 1 ≠ 0 by positivity,
        show (Nat.factorial j : ℝ) ≠ 0 by exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]
      ring
    rw [hcho, ih, Nat.cast_add, Nat.cast_one,
      show (j : ℝ) + 1 + 1 / 2 = ((j : ℝ) + 1 / 2) + 1 by ring,
      Real.Gamma_add_one (by positivity), Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    ring

private lemma hasSum_cosh_inv_sqrt {z : ℝ} (hz : 0 < z) :
    HasSum (fun j : ℕ ↦ ((-1 : ℝ) ^ j * Real.Gamma ((j : ℝ) + 1 / 2) /
        (Nat.factorial j : ℝ)) * Real.exp (-((4 * (j : ℝ) + 1) / 2) * z))
      (Real.sqrt (Real.pi / (2 * Real.cosh z))) := by
  let r : ℝ := Real.exp (-2 * z)
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_ball : r ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal hr_nn, ENNReal.ofReal_lt_one]
    exact hr_lt
  have hbinom := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (-1 / 2 : ℝ))).hasSum hr_ball
  simp only [zero_add, binomialSeries_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul] at hbinom
  have hbinom' : HasSum (fun j : ℕ ↦
      ((-1 : ℝ) ^ j * Real.Gamma ((j : ℝ) + 1 / 2) / (Real.sqrt Real.pi * (Nat.factorial j : ℝ))) *
        r ^ j) ((1 + r) ^ (-1 / 2 : ℝ)) :=
    hbinom.congr_fun fun j ↦ by rw [ring_choose_neg_half j]
  have hmul := hbinom'.mul_left (Real.sqrt Real.pi * Real.exp (-z / 2))
  have hterm_eq (j : ℕ) :
      ((-1 : ℝ) ^ j * Real.Gamma ((j : ℝ) + 1 / 2) / (Nat.factorial j : ℝ)) *
          Real.exp (-((4 * (j : ℝ) + 1) / 2) * z) =
        Real.sqrt Real.pi * Real.exp (-z / 2) *
          (((-1 : ℝ) ^ j * Real.Gamma ((j : ℝ) + 1 / 2) /
            (Real.sqrt Real.pi * (Nat.factorial j : ℝ))) * r ^ j) := by
    have hexp : Real.exp (-z / 2) * r ^ j = Real.exp (-((4 * (j : ℝ) + 1) / 2) * z) := by
      dsimp [r]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    calc ((-1 : ℝ) ^ j * Real.Gamma ((j : ℝ) + 1 / 2) / (Nat.factorial j : ℝ)) *
          Real.exp (-((4 * (j : ℝ) + 1) / 2) * z)
        = (Real.sqrt Real.pi / Real.sqrt Real.pi) *
            ((-1 : ℝ) ^ j * Real.Gamma ((j : ℝ) + 1 / 2) / (Nat.factorial j : ℝ)) *
            (Real.exp (-z / 2) * r ^ j) := by rw [div_self hsqrt_ne, one_mul, hexp]
      _ = _ := by ring
  have hval : Real.sqrt Real.pi * Real.exp (-z / 2) * (1 + r) ^ (-1 / 2 : ℝ) =
      Real.sqrt (Real.pi / (2 * Real.cosh z)) := by
    have hcosh : 2 * Real.cosh z = Real.exp z * (1 + r) := by
      rw [Real.cosh_eq]
      dsimp [r]
      have h1 : Real.exp z * Real.exp (-2 * z) = Real.exp (-z) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith [mul_add (Real.exp z) 1 (Real.exp (-2 * z))]
    rw [hcosh, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le,
      Real.sqrt_mul (Real.exp_pos z).le, div_mul_eq_div_div,
      show Real.exp (-z / 2) = (Real.sqrt (Real.exp z))⁻¹ by
        have hsq : Real.exp z = Real.exp (z / 2) * Real.exp (z / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsq, Real.sqrt_mul_self (Real.exp_pos _).le, ← Real.exp_neg]; congr 1; ring]
    ring
  rw [hval] at hmul
  exact hmul.congr_fun hterm_eq

/-- Laplace transform of `Statistics.andersonDarlingAsymptoticCdf` on $(0, \infty)$:
for every $s > 1/8$, $x \mapsto e^{-s x} G(x)$ is integrable on $(0, \infty)$ and
$\int_0^\infty e^{-s x} G(x)\,dx =
  \frac{1}{s}\sqrt{\frac{2\pi s}{\cosh\bigl(\frac{\pi}{2}\sqrt{8s - 1}\bigr)}}$. -/
theorem integral_adAsymptoticCdf_laplace {s : ℝ} (hs : 1 / 8 < s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-s * x) * andersonDarlingAsymptoticCdf x) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * andersonDarlingAsymptoticCdf x =
        (1 / s) * Real.sqrt (2 * Real.pi * s /
          Real.cosh ((Real.pi / 2) * Real.sqrt (8 * s - 1))) := by
  have hs0 : 0 < s := by linarith
  have hterm_lap (j : ℕ) := integrableOn_adTerm_laplace hs j
  have hnorm_sum : Summable fun j : ℕ ↦
      ∫ x in Set.Ioi (0 : ℝ), ‖Real.exp (-s * x) * andersonDarlingTerm x j‖ := by
    have hbd : ∀ j : ℕ,
        ∫ x in Set.Ioi (0 : ℝ), ‖Real.exp (-s * x) * andersonDarlingTerm x j‖ ≤
          (2 * Real.sqrt Real.pi / Real.sqrt s) *
            Real.exp (-((4 * (j : ℝ) + 1) * Real.pi / 4) * Real.sqrt (8 * s - 1)) := fun j ↦ by
      have hsc_pos : 0 < andersonDarlingScale j := by rw [andersonDarlingScale_def]; positivity
      have hK_eq : ∀ x ∈ Set.Ioi (0 : ℝ),
          ‖Real.exp (-s * x) * andersonDarlingTerm x j‖ =
            |andersonDarlingCdfCoeff j| *
              (Real.exp (-s * x) * (x * andersonDarlingScale j) ^ (-1 / 2 : ℝ) *
                Real.exp (-andersonDarlingScale j / x) *
                ∫ y in Set.Ioi (0 : ℝ), andersonDarlingIntegrand x (andersonDarlingScale j) y) := by
        intro x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), andersonDarlingTerm_def,
          abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (mul_nonneg hx.le hsc_pos.le) _),
          abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun y _ ↦ by
            rw [andersonDarlingIntegrand_def]; positivity)]
        ring
      have hcj_ne : andersonDarlingCdfCoeff j ≠ 0 := by
        rw [andersonDarlingCdfCoeff_def]
        exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero j (by norm_num))
          (Real.sqrt_pos.mpr zero_lt_two).ne') (by positivity))
          (Real.Gamma_pos_of_pos (by positivity)).ne')
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
      have hK_int : ∫ x in Set.Ioi (0 : ℝ),
          Real.exp (-s * x) * (x * andersonDarlingScale j) ^ (-1 / 2 : ℝ) *
            Real.exp (-andersonDarlingScale j / x) *
            ∫ y in Set.Ioi (0 : ℝ), andersonDarlingIntegrand x (andersonDarlingScale j) y =
          (andersonDarlingScale j) ^ (-1 / 2 : ℝ) * (Real.pi / (2 * Real.sqrt s)) *
            Real.exp (-((4 * (j : ℝ) + 1) * Real.pi / 4) * Real.sqrt (8 * s - 1)) := by
        have heq := (hterm_lap j).2
        have hlhs : (fun x : ℝ ↦ Real.exp (-s * x) * andersonDarlingTerm x j) =
            fun x ↦ andersonDarlingCdfCoeff j *
              (Real.exp (-s * x) * (x * andersonDarlingScale j) ^ (-1 / 2 : ℝ) *
                Real.exp (-andersonDarlingScale j / x) *
                ∫ y in Set.Ioi (0 : ℝ), andersonDarlingIntegrand x (andersonDarlingScale j) y) :=
          funext fun x ↦ by rw [andersonDarlingTerm_def]; ring
        rw [hlhs, integral_const_mul] at heq
        have h4j : 0 < 4 * (j : ℝ) + 1 := by positivity
        rw [adScale_rpow_neg_half j]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        apply mul_left_cancel₀ hcj_ne
        rw [heq]; nth_rw 1 [andersonDarlingCdfCoeff_def]
        field_simp [h4j.ne', Real.pi_pos.ne', (Real.sqrt_pos.mpr hs0).ne']
        nlinarith [hsq2]
      rw [setIntegral_congr_fun measurableSet_Ioi hK_eq, integral_const_mul, hK_int]
      have hcoeff_bd : |andersonDarlingCdfCoeff j| * (andersonDarlingScale j) ^ (-1 / 2 : ℝ) *
          (Real.pi / (2 * Real.sqrt s)) ≤ 2 * Real.sqrt Real.pi / Real.sqrt s := by
        have h4j : 0 < 4 * (j : ℝ) + 1 := by positivity
        rw [adScale_rpow_neg_half j, andersonDarlingCdfCoeff_def, abs_div, abs_mul, abs_mul,
          abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos h4j,
          abs_of_pos (Real.Gamma_pos_of_pos (by positivity)),
          abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial j : ℝ))]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        have hsimp : Real.sqrt 2 * (4 * (j : ℝ) + 1) * Real.Gamma ((j : ℝ) + 1 / 2) /
            (Nat.factorial j : ℝ) * ((2 * Real.sqrt 2) / ((4 * (j : ℝ) + 1) * Real.pi)) *
            (Real.pi / (2 * Real.sqrt s)) =
            (2 / Real.sqrt s) * (Real.Gamma ((j : ℝ) + 1 / 2) / (Nat.factorial j : ℝ)) := by
          field_simp [h4j.ne', Real.pi_pos.ne', (Real.sqrt_pos.mpr hs0).ne']
          nlinarith [hsq2]
        rw [hsimp]
        refine (mul_le_mul_of_nonneg_left (gamma_add_half_div_factorial_le j)
          (by positivity)).trans_eq (by ring)
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcoeff_bd (Real.exp_pos _).le
    let q : ℝ := Real.exp (-Real.pi * Real.sqrt (8 * s - 1))
    have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by
      have : 0 < Real.sqrt (8 * s - 1) := Real.sqrt_pos.mpr (by linarith)
      nlinarith [Real.pi_pos])
    have hgeom : Summable fun j : ℕ ↦ (2 * Real.sqrt Real.pi / Real.sqrt s *
        Real.exp (-(Real.pi / 4) * Real.sqrt (8 * s - 1))) * q ^ j :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun j ↦ (hbd j).trans_eq ?_) hgeom
    dsimp [q]; rw [← Real.exp_nat_mul, ← mul_assoc, mul_assoc (_ / _), ← Real.exp_add]
    congr 2; ring
  have hint_fn (j : ℕ) : Integrable (fun x : ℝ ↦ Real.exp (-s * x) * andersonDarlingTerm x j)
      (volume.restrict (Set.Ioi 0)) := (hterm_lap j).1
  have hsum_int_norm := hasSum_integral_of_summable_integral_norm hint_fn hnorm_sum
  have htsum_enn : ∑' j : ℕ, ∫⁻ x in Set.Ioi (0 : ℝ),
      ‖Real.exp (-s * x) * andersonDarlingTerm x j‖ₑ ≠ ∞ := by
    have hcongr (j : ℕ) : ∫⁻ x in Set.Ioi (0 : ℝ),
        ‖Real.exp (-s * x) * andersonDarlingTerm x j‖ₑ =
        ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), ‖Real.exp (-s * x) * andersonDarlingTerm x j‖) := by
      have hae : (fun x ↦ ‖Real.exp (-s * x) * andersonDarlingTerm x j‖ₑ) =
          fun x ↦ ENNReal.ofReal ‖Real.exp (-s * x) * andersonDarlingTerm x j‖ := funext fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
      rw [hae, ofReal_integral_eq_lintegral_ofReal (hint_fn j).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    simp_rw [hcongr]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_sum]
    exact ENNReal.ofReal_ne_top
  have htsum_int : Integrable (fun x : ℝ ↦ ∑' j : ℕ, Real.exp (-s * x) * andersonDarlingTerm x j)
      (volume.restrict (Set.Ioi 0)) := by
    have hsm : AEStronglyMeasurable
        (fun x : ℝ ↦ ∑' j : ℕ, Real.exp (-s * x) * andersonDarlingTerm x j)
        (volume.restrict (Set.Ioi 0)) :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun n ↦ Finset.aestronglyMeasurable_sum (Finset.range n) fun j _ ↦
          (hint_fn j).aestronglyMeasurable)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have ht := ((summable_andersonDarlingTerm hx).mul_left
            (Real.exp (-s * x))).hasSum.tendsto_sum_nat
          simpa only [Finset.sum_apply] using ht)
    refine ⟨hsm, ?_⟩
    rw [HasFiniteIntegral]
    have hle : (fun x : ℝ ↦ ‖∑' j : ℕ, Real.exp (-s * x) * andersonDarlingTerm x j‖ₑ) ≤ᵐ[
        volume.restrict (Set.Ioi 0)]
        fun x ↦ ∑' j : ℕ, ‖Real.exp (-s * x) * andersonDarlingTerm x j‖ₑ :=
      Eventually.of_forall fun _ ↦ eNorm_tsum_le_tsum_eNorm
    refine (lintegral_mono_ae hle).trans_lt ?_
    rw [lintegral_tsum fun j ↦ (hint_fn j).aestronglyMeasurable.eNorm]
    exact lt_top_iff_ne_top.mpr htsum_enn
  have hcongr_G : Set.EqOn
      (fun x : ℝ ↦ Real.exp (-s * x) * andersonDarlingAsymptoticCdf x)
      (fun x : ℝ ↦ ∑' j : ℕ, Real.exp (-s * x) * andersonDarlingTerm x j)
      (Set.Ioi 0) := fun x hx ↦ by
    dsimp only
    rw [andersonDarlingAsymptoticCdf_of_pos hx, ← (summable_andersonDarlingTerm hx).tsum_mul_left]
  refine ⟨htsum_int.congr (ae_restrict_iff' measurableSet_Ioi |>.mpr
      (Eventually.of_forall fun x hx ↦ (hcongr_G hx).symm)), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_G, ← hsum_int_norm.tsum_eq]
  simp_rw [fun j ↦ (hterm_lap j).2]
  have hz : 0 < (Real.pi / 2) * Real.sqrt (8 * s - 1) := by
    have : 0 < Real.sqrt (8 * s - 1) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hsum_val := (hasSum_cosh_inv_sqrt hz).mul_left (2 / Real.sqrt s)
  have hcongr_sum : (fun j : ℕ ↦ (2 / Real.sqrt s) *
      ((-1 : ℝ) ^ j * Real.Gamma ((j : ℝ) + 1 / 2) / (Nat.factorial j : ℝ)) *
      Real.exp (-((4 * (j : ℝ) + 1) * Real.pi / 4) * Real.sqrt (8 * s - 1))) =
      fun j : ℕ ↦ (2 / Real.sqrt s) *
        (((-1 : ℝ) ^ j * Real.Gamma ((j : ℝ) + 1 / 2) / (Nat.factorial j : ℝ)) *
          Real.exp (-((4 * (j : ℝ) + 1) / 2) * ((Real.pi / 2) * Real.sqrt (8 * s - 1)))) :=
    funext fun j ↦ by
      rw [mul_assoc (2 / Real.sqrt s)]
      congr 2
      ring_nf
  rw [hcongr_sum, hsum_val.tsum_eq]
  have hsq_eq : Real.sqrt (Real.pi / (2 * Real.cosh ((Real.pi / 2) * Real.sqrt (8 * s - 1)))) =
      Real.sqrt (2 * Real.pi * s / Real.cosh ((Real.pi / 2) * Real.sqrt (8 * s - 1))) /
        (2 * Real.sqrt s) := by
    rw [show 2 * Real.pi * s / Real.cosh ((Real.pi / 2) * Real.sqrt (8 * s - 1)) =
        (4 * s) * (Real.pi / (2 * Real.cosh ((Real.pi / 2) * Real.sqrt (8 * s - 1)))) by ring,
      Real.sqrt_mul (by positivity),
      show Real.sqrt (4 * s) = 2 * Real.sqrt s by
        rw [show (4 : ℝ) * s = 2 ^ 2 * s by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq zero_le_two]]
    field_simp [(Real.sqrt_pos.mpr hs0).ne']
  rw [hsq_eq]
  field_simp [(Real.sqrt_pos.mpr hs0).ne', hs0.ne']
  exact (Real.sq_sqrt hs0.le).symm

end Statistics
