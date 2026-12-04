module

public import PaperLib.Probability.ParabolicSPDE.BesselKernel
public import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Bessel Potential Calculus, Semigroup, and Resolvent Inversion

Develops the (under standard Lean axioms) analytical calculus of the Euclidean Bessel potential
kernel
`ProbabilityTheory.besselKernel` needed for Krylov's parabolic Sobolev–Hölder embedding:

1. Pointwise heat-kernel subordination integrability away from the origin and radiality.
2. Quantitative $L^1$ spatial-shift estimate $\|G_s(\cdot + h) - G_s(\cdot)\|_{L^1} \le C \|h\|^s$
   for $s \in (0, 1)$.
3. Exact Bessel semigroup identity $G_a \star G_b = G_{a+b}$ away from the origin via
   Chapman–Kolmogorov and the Beta–Gamma identity.
4. Resolvent inversion $G_2 \star (\varphi - \Delta\varphi) = \varphi$ for compactly supported
   $C^2$ tests $\varphi$, and fractional factorization
   $\psi_\beta(\varphi) := G_{2-\beta} \star (\varphi - \Delta\varphi)$ satisfying
   $G_\beta \star \psi_\beta(\varphi) = \varphi$ pointwise everywhere for $\beta \in (0, 2)$.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set TauCeti Topology
open scoped Convolution ENNReal InnerProductSpace Laplacian NNReal

namespace ProbabilityTheory

namespace KrylovBessel

section PointwiseSubordination

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Elementary bound `u ^ b * exp (-u) ≤ C` on `(0, ∞)` for `b ≥ 0`. -/
lemma exists_rpow_mul_exp_neg_le {b : ℝ} (hb : 0 ≤ b) :
    ∃ C ≥ 0, ∀ u : ℝ, 0 < u → u ^ b * exp (-u) ≤ C := by
  let n : ℕ := ⌈b⌉₊
  refine ⟨max 1 (n.factorial : ℝ), by positivity, fun u hu ↦ ?_⟩
  by_cases hu1 : u ≤ 1
  · have hpow : u ^ b ≤ 1 := rpow_le_one hu.le hu1 hb
    have hexp : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    calc u ^ b * exp (-u) ≤ 1 * 1 := mul_le_mul hpow hexp (exp_pos _).le zero_le_one
      _ ≤ max 1 (n.factorial : ℝ) := by linarith [le_max_left (1 : ℝ) (n.factorial : ℝ)]
  · push Not at hu1
    have hle : u ^ b ≤ u ^ n := by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le hu1.le (Nat.le_ceil b)
    have hfac : u ^ n / (n.factorial : ℝ) ≤ exp u := pow_div_factorial_le_exp u hu.le n
    have hmul : u ^ n * exp (-u) ≤ (n.factorial : ℝ) := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos u)]
      have := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp hfac
      linarith
    calc u ^ b * exp (-u) ≤ u ^ n * exp (-u) :=
          mul_le_mul_of_nonneg_right hle (exp_pos _).le
      _ ≤ (n.factorial : ℝ) := hmul
      _ ≤ max 1 (n.factorial : ℝ) := le_max_right _ _

/-- Exponential domination of `t ^ a * exp (-c / t - t)` by `C * exp (-t / 2)` for `c > 0`. -/
lemma exists_rpow_mul_exp_neg_div_sub_le (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C ≥ 0, ∀ t : ℝ, 0 < t → t ^ a * exp (-c / t) * exp (-t) ≤ C * exp (-t / 2) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_rpow_mul_exp_neg_le (b := max (-a) 0) (le_max_right _ _)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_rpow_mul_exp_neg_le (b := max a 0) (le_max_right _ _)
  let K : ℝ := max (C₁ * c ^ (-max (-a) 0) * exp (1 / 2)) (C₂ * 2 ^ max a 0)
  refine ⟨K, by positivity, fun t ht ↦ ?_⟩
  by_cases ht1 : t ≤ 1
  · have hta : t ^ a ≤ t ^ (-max (-a) 0) :=
      rpow_le_rpow_of_exponent_ge ht ht1 (by linarith [le_max_left (-a) 0])
    have hu : 0 < c / t := div_pos hc ht
    have h1 := hC₁ (c / t) hu
    rw [div_rpow hc.le ht.le, div_mul_eq_mul_div, div_le_iff₀ (rpow_pos_of_pos ht _)] at h1
    have hinv : t ^ (-max (-a) 0) * exp (-c / t) ≤ C₁ * c ^ (-max (-a) 0) := by
      have hct : c ^ max (-a) 0 * (t ^ (-max (-a) 0) * exp (-c / t)) =
          c ^ max (-a) 0 * exp (-(c / t)) / t ^ max (-a) 0 := by
        rw [rpow_neg ht.le, neg_div]
        ring
      have hdiv : c ^ max (-a) 0 * exp (-(c / t)) / t ^ max (-a) 0 ≤ C₁ := by
        rw [div_le_iff₀ (rpow_pos_of_pos ht _)]
        exact h1
      rw [← hct] at hdiv
      calc t ^ (-max (-a) 0) * exp (-c / t)
          = (c ^ max (-a) 0)⁻¹ * (c ^ max (-a) 0 * (t ^ (-max (-a) 0) * exp (-c / t))) := by
            field_simp [(rpow_pos_of_pos hc _).ne']
        _ ≤ (c ^ max (-a) 0)⁻¹ * C₁ :=
            mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr (rpow_pos_of_pos hc _).le)
        _ = C₁ * c ^ (-max (-a) 0) := by rw [rpow_neg hc.le]; ring
    have hexp_t : exp (-t) ≤ exp (1 / 2) * exp (-t / 2) := by
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)
    calc t ^ a * exp (-c / t) * exp (-t)
        ≤ (t ^ (-max (-a) 0) * exp (-c / t)) * exp (-t) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hta (exp_pos _).le) (exp_pos _).le
      _ ≤ (C₁ * c ^ (-max (-a) 0)) * (exp (1 / 2) * exp (-t / 2)) :=
          mul_le_mul hinv hexp_t (exp_pos _).le (by positivity)
      _ = (C₁ * c ^ (-max (-a) 0) * exp (1 / 2)) * exp (-t / 2) := by ring
      _ ≤ K * exp (-t / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
  · push Not at ht1
    have hta : t ^ a ≤ t ^ max a 0 :=
      rpow_le_rpow_of_exponent_le ht1.le (le_max_left a 0)
    have h2 := hC₂ (t / 2) (by linarith)
    rw [div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)] at h2
    have hexpc : exp (-c / t) ≤ 1 := exp_le_one_iff.mpr (by
      rw [neg_div]; exact neg_nonpos.mpr (div_nonneg hc.le ht.le))
    have hexps : exp (-t) = exp (-(t / 2)) * exp (-t / 2) := by
      rw [← exp_add]; congr 1; ring
    calc t ^ a * exp (-c / t) * exp (-t)
        ≤ t ^ max a 0 * 1 * (exp (-(t / 2)) * exp (-t / 2)) := by
          rw [← hexps]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hta hexpc (exp_pos _).le (rpow_pos_of_pos ht _).le) (exp_pos _).le
      _ = (t ^ max a 0 * exp (-(t / 2))) * exp (-t / 2) := by ring
      _ ≤ (C₂ * 2 ^ max a 0) * exp (-t / 2) :=
          mul_le_mul_of_nonneg_right h2 (exp_pos _).le
      _ ≤ K * exp (-t / 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le

/-- For any real exponent `a` and any `x ≠ 0`, `t ↦ t ^ a * exp (-t) * K_t(x)` is integrable on
`(0, ∞)`. -/
theorem integrableOn_rpow_mul_exp_mul_heatKernel_of_ne_zero (a : ℝ) {x : E} (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ t ^ a * exp (-t) * heatKernel t x) (Ioi 0) volume := by
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  let c : ℝ := ‖x‖ ^ 2 / 4
  have hc : 0 < c := by positivity
  obtain ⟨C, hC0, hC⟩ := exists_rpow_mul_exp_neg_div_sub_le (a - d / 2) hc
  let M : ℝ := (4 * π) ^ (-d / 2) * C
  have hdom : IntegrableOn (fun t : ℝ ↦ M * exp (-t / 2)) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ exp (-(1 / 2 : ℝ) * t)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0
    refine IntegrableOn.congr_fun (h1.const_mul M) (fun t _ ↦ ?_) measurableSet_Ioi
    congr 2; ring
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ a * exp (-t) * heatKernel t x)
      (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ a * exp (-t) * heatKernel t x) (Ioi 0) := by
      refine ((continuousOn_id.rpow_const fun t ht ↦ Or.inl (ne_of_gt ht)).mul
        (continuous_exp.comp continuous_neg).continuousOn).mul ?_
      have heq : (fun t : ℝ ↦ heatKernel t x) =
          fun t ↦ (4 * π * t) ^ (-d / 2) * exp (-‖x‖ ^ 2 / (4 * t)) := by
        ext t; exact heatKernel_apply t x
      rw [heq]
      refine ((continuousOn_const.mul continuousOn_id).rpow_const fun t ht ↦
        Or.inl (mul_pos (mul_pos (by norm_num) pi_pos) ht).ne').mul ?_
      exact continuous_exp.comp_continuousOn
        (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          fun t ht ↦ (mul_pos (by norm_num) ht).ne')
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have hK : 0 < heatKernel t x := heatKernel_pos ht' x
  rw [Real.norm_of_nonneg (by positivity), heatKernel_apply]
  have hpow : t ^ a * (4 * π * t) ^ (-d / 2) = (4 * π) ^ (-d / 2) * t ^ (a - d / 2) := by
    rw [mul_rpow (by positivity) ht'.le, ← mul_assoc, mul_comm (t ^ a), mul_assoc,
      ← rpow_add ht', sub_eq_add_neg, neg_div]
  have hexp : -‖x‖ ^ 2 / (4 * t) = -c / t := by simp only [c]; ring
  calc t ^ a * exp (-t) * ((4 * π * t) ^ (-d / 2) * exp (-‖x‖ ^ 2 / (4 * t)))
      = (t ^ a * (4 * π * t) ^ (-d / 2)) * (exp (-c / t) * exp (-t)) := by rw [hexp]; ring
    _ = (4 * π) ^ (-d / 2) * (t ^ (a - d / 2) * exp (-c / t) * exp (-t)) := by rw [hpow]; ring
    _ ≤ (4 * π) ^ (-d / 2) * (C * exp (-t / 2)) :=
        mul_le_mul_of_nonneg_left (hC t ht') (by positivity)
    _ = M * exp (-t / 2) := by ring

/-- The heat kernel is radial: it depends only on `‖x‖`. -/
theorem heatKernel_radial (t : ℝ) {x y : E} (h : ‖x‖ = ‖y‖) :
    heatKernel t x = heatKernel t y := by
  simp [heatKernel_apply, h]

/-- The Bessel potential kernel is radial: it depends only on `‖x‖`. -/
theorem besselKernel_radial (s : ℝ) {x y : E} (h : ‖x‖ = ‖y‖) :
    besselKernel s x = besselKernel s y := by
  simp only [besselKernel_def, heatKernel_radial _ h]

/-- For `s > 0` and `x ≠ 0`, `besselKernel s x > 0`. -/
theorem besselKernel_pos_of_ne_zero {s : ℝ} (hs : 0 < s) {x : E} (hx : x ≠ 0) :
    0 < besselKernel s x := by
  rw [besselKernel_def]
  have hγ : 0 < (Real.Gamma (s / 2))⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos (half_pos hs))
  refine mul_pos hγ ?_
  have hint := integrableOn_rpow_mul_exp_mul_heatKernel_of_ne_zero (E := E) (s / 2 - 1) hx
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < t ^ (s / 2 - 1) * exp (-t) * heatKernel t x := fun t ht ↦ by
    have ht' : 0 < t := ht
    have hK := heatKernel_pos ht' x
    positivity
  have h1 : 0 < ∫ t in Ioo (1 : ℝ) 2, t ^ (s / 2 - 1) * exp (-t) * heatKernel t x := by
    have hle : ∀ t ∈ Ioo (1 : ℝ) 2,
        2 ^ (-|s / 2 - 1|) * exp (-2) * (4 * π * 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          exp (-‖x‖ ^ 2 / 4) ≤ t ^ (s / 2 - 1) * exp (-t) * heatKernel t x := fun t ht ↦ by
      have ht1 : 1 ≤ t := ht.1.le
      have ht2 : t ≤ 2 := ht.2.le
      have ht0 : 0 < t := by linarith
      have hp : 2 ^ (-|s / 2 - 1|) ≤ t ^ (s / 2 - 1) := by
        calc 2 ^ (-|s / 2 - 1|) ≤ t ^ (-|s / 2 - 1|) :=
              rpow_le_rpow_of_nonpos ht0 ht2 (neg_nonpos.mpr (abs_nonneg _))
          _ ≤ t ^ (s / 2 - 1) :=
              rpow_le_rpow_of_exponent_le ht1 (neg_abs_le _)
      have he : exp (-2) ≤ exp (-t) := exp_le_exp.mpr (by linarith)
      have hK : (4 * π * 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / 4) ≤
          heatKernel t x := by
        rw [heatKernel_apply]
        refine mul_le_mul ?_ (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
        · exact rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos])
            (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)])
        · rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      calc _ = (2 ^ (-|s / 2 - 1|) * exp (-2)) *
              ((4 * π * 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / 4)) := by ring
        _ ≤ (t ^ (s / 2 - 1) * exp (-t)) * heatKernel t x :=
            mul_le_mul (mul_le_mul hp he (exp_pos _).le (by positivity)) hK (by positivity)
              (by positivity)
    let c₀ : ℝ := 2 ^ (-|s / 2 - 1|) * exp (-2) *
      (4 * π * 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / 4)
    have hc₀ : 0 < c₀ := by positivity
    have hmono : ∫ _ in Ioo (1 : ℝ) 2, c₀ ≤
        ∫ t in Ioo (1 : ℝ) 2, t ^ (s / 2 - 1) * exp (-t) * heatKernel t x :=
      setIntegral_mono_on (integrableOn_const (by simp))
        (hint.mono_set (fun t ht ↦ zero_lt_one.trans ht.1)) measurableSet_Ioo hle
    have hconst : ∫ _ in Ioo (1 : ℝ) 2, c₀ = c₀ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]
      norm_num
    linarith
  have hsub : ∫ t in Ioo (1 : ℝ) 2, t ^ (s / 2 - 1) * exp (-t) * heatKernel t x ≤
      ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * exp (-t) * heatKernel t x :=
    setIntegral_mono_set hint ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hpos t ht).le)
      (Eventually.of_forall fun t ht ↦ zero_lt_one.trans ht.1)
  linarith

end PointwiseSubordination

/-! ### Quantitative $L^1$ spatial shift bounds for heat and Bessel kernels -/

section SpatialShift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- $L^1$ spatial shift bound for the heat kernel:
`∫ x, |K_t(x + h) - K_t(x)| ≤ min 2 (C * ‖h‖ * t ^ (-1 / 2))`. -/
theorem exists_integral_abs_heatKernel_sub_le :
    ∃ C ≥ 0, ∀ t : ℝ, 0 < t → ∀ h : E,
      ∫ x : E, |heatKernel t (x + h) - heatKernel t x| ≤
        min 2 (C * ‖h‖ * t ^ (-(1 : ℝ) / 2)) := by
  obtain ⟨C₀, hC₀⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 1
  refine ⟨max C₀ 0, le_max_right _ _, fun t ht h ↦ le_min ?_ ?_⟩
  · have hint1 : Integrable (fun x : E ↦ heatKernel t (x + h)) volume :=
      (integrable_heatKernel ht).comp_add_right h
    have hint2 : Integrable (fun x : E ↦ heatKernel t x) volume := integrable_heatKernel ht
    have hle : ∀ x : E, |heatKernel t (x + h) - heatKernel t x| ≤
        heatKernel t (x + h) + heatKernel t x := fun x ↦ by
      calc |heatKernel t (x + h) - heatKernel t x|
          ≤ |heatKernel t (x + h)| + |heatKernel t x| := abs_sub _ _
        _ = heatKernel t (x + h) + heatKernel t x := by
            rw [abs_of_pos (heatKernel_pos ht _), abs_of_pos (heatKernel_pos ht _)]
    calc ∫ x : E, |heatKernel t (x + h) - heatKernel t x|
        ≤ ∫ x : E, (heatKernel t (x + h) + heatKernel t x) :=
          integral_mono (hint1.sub hint2).abs (hint1.add hint2) hle
      _ = (∫ x : E, heatKernel t (x + h)) + ∫ x : E, heatKernel t x :=
          integral_add hint1 hint2
      _ = 2 := by
          rw [integral_add_right_eq_self (heatKernel t) h, integral_heatKernel ht]; norm_num
  · have hint_sub : Integrable (fun x : E ↦ |heatKernel t (x + h) - heatKernel t x|) volume :=
      ((integrable_heatKernel ht).comp_add_right h |>.sub (integrable_heatKernel ht)).abs
    have hftc : ∀ x : E, |heatKernel t (x + h) - heatKernel t x| ≤
        ∫ u in Ioc (0 : ℝ) 1, ‖fderiv ℝ (heatKernel t) (x + u • h)‖ * ‖h‖ := fun x ↦ by
      have hdiff : ∀ u ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ heatKernel t (x + s • h))
            (fderiv ℝ (heatKernel t) (x + u • h) h) u := fun u _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ x + s • h) h u := by
          simpa using ((hasDerivAt_id u).smul_const h).const_add x
        have hdf := ((contDiff_heatKernel (E := E) (k := ⊤) t).differentiable
          (by simp) (x + u • h)).hasFDerivAt
        exact hdf.comp_hasDerivAt u h1
      have hcont : Continuous (fun u : ℝ ↦ fderiv ℝ (heatKernel t) (x + u • h) h) :=
        (((contDiff_heatKernel (k := ⊤) t).continuous_fderiv (by simp)).comp
          (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
      have heq :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff (hcont.intervalIntegrable 0 1)
      simp only [one_smul, zero_smul, add_zero] at heq
      rw [← heq, intervalIntegral.integral_of_le zero_le_one]
      have hnorm : ‖∫ u in Ioc (0 : ℝ) 1, fderiv ℝ (heatKernel t) (x + u • h) h‖ ≤
          ∫ u in Ioc (0 : ℝ) 1, ‖fderiv ℝ (heatKernel t) (x + u • h) h‖ :=
        norm_integral_le_integral_norm _
      refine hnorm.trans (setIntegral_mono_on hcont.norm.integrableOn_Ioc ?_ measurableSet_Ioc
        fun u _ ↦ ContinuousLinearMap.le_opNorm _ _)
      exact ((((contDiff_heatKernel (k := ⊤) t).continuous_fderiv (by simp)).comp
        (continuous_const.add (continuous_id.smul continuous_const))).norm.mul
        continuous_const).integrableOn_Ioc
    have hmeas_prod : Measurable (fun p : E × ℝ ↦
        ENNReal.ofReal (‖fderiv ℝ (heatKernel t) (p.1 + p.2 • h)‖ * ‖h‖)) := by
      have hc : Continuous (fun p : E × ℝ ↦ ‖fderiv ℝ (heatKernel t) (p.1 + p.2 • h)‖ * ‖h‖) :=
        (((contDiff_heatKernel (k := ⊤) t).continuous_fderiv (by simp)).comp
          (continuous_fst.add (continuous_snd.smul continuous_const))).norm.mul continuous_const
      exact ENNReal.measurable_ofReal.comp hc.measurable
    have hlt_en : ∫⁻ x : E, ENNReal.ofReal |heatKernel t (x + h) - heatKernel t x| ≤
        ENNReal.ofReal (max C₀ 0 * ‖h‖ * t ^ (-(1 : ℝ) / 2)) := by
      calc ∫⁻ x : E, ENNReal.ofReal |heatKernel t (x + h) - heatKernel t x|
          ≤ ∫⁻ x : E, ∫⁻ u in Ioc (0 : ℝ) 1,
              ENNReal.ofReal (‖fderiv ℝ (heatKernel t) (x + u • h)‖ * ‖h‖) := by
            refine lintegral_mono fun x ↦ ?_
            have hc' : Continuous (fun u : ℝ ↦ ‖fderiv ℝ (heatKernel t) (x + u • h)‖ * ‖h‖) :=
              (((contDiff_heatKernel (k := ⊤) t).continuous_fderiv (by simp)).comp
                (continuous_const.add (continuous_id.smul continuous_const))).norm.mul
                continuous_const
            rw [← ofReal_integral_eq_lintegral_ofReal hc'.integrableOn_Ioc
              (.of_forall fun _ ↦ by positivity)]
            exact ENNReal.ofReal_le_ofReal (hftc x)
        _ = ∫⁻ u in Ioc (0 : ℝ) 1, ∫⁻ x : E,
              ENNReal.ofReal (‖fderiv ℝ (heatKernel t) (x + u • h)‖ * ‖h‖) :=
            lintegral_lintegral_swap hmeas_prod.aemeasurable
        _ = ∫⁻ _ in Ioc (0 : ℝ) 1, ∫⁻ x : E,
              ENNReal.ofReal (‖fderiv ℝ (heatKernel t) x‖ * ‖h‖) := by
            refine setLIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
            exact lintegral_add_right_eq_self
              (fun x : E ↦ ENNReal.ofReal (‖fderiv ℝ (heatKernel t) x‖ * ‖h‖)) (u • h)
        _ = ∫⁻ x : E, ENNReal.ofReal (‖fderiv ℝ (heatKernel t) x‖ * ‖h‖) := by
            rw [setLIntegral_const, Real.volume_Ioc]; norm_num
        _ = ENNReal.ofReal ((∫ x : E, ‖iteratedFDeriv ℝ 1 (heatKernel t) x‖) * ‖h‖) := by
            have hintD : Integrable (fun x : E ↦ ‖fderiv ℝ (heatKernel t) x‖ * ‖h‖) volume := by
              have h1 := (integrable_iteratedFDeriv_heatKernel (E := E) ht 1).norm.mul_const ‖h‖
              exact h1.congr (.of_forall fun x ↦ by simp [norm_iteratedFDeriv_one])
            rw [← ofReal_integral_eq_lintegral_ofReal hintD (.of_forall fun _ ↦ by positivity),
              integral_mul_const]
            congr 2
            exact integral_congr_ae (.of_forall fun x ↦ by simp [norm_iteratedFDeriv_one])
        _ ≤ ENNReal.ofReal (max C₀ 0 * ‖h‖ * t ^ (-(1 : ℝ) / 2)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := hC₀ t ht
            rw [Nat.cast_one] at h1
            calc (∫ x : E, ‖iteratedFDeriv ℝ 1 (heatKernel t) x‖) * ‖h‖
                ≤ (C₀ * t ^ (-(1 : ℝ) / 2)) * ‖h‖ :=
                  mul_le_mul_of_nonneg_right h1 (norm_nonneg h)
              _ ≤ (max C₀ 0 * t ^ (-(1 : ℝ) / 2)) * ‖h‖ := by
                  gcongr; exact le_max_left _ _
              _ = max C₀ 0 * ‖h‖ * t ^ (-(1 : ℝ) / 2) := by ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sub (.of_forall fun _ ↦ abs_nonneg _)] at hlt_en
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlt_en

/-- **Bessel kernel $L^1$ spatial-shift estimate**: for `s ∈ (0, 1)`, there exists `C ≥ 0` such that
`∫ x, |besselKernel s (x + h) - besselKernel s x| ≤ C * ‖h‖ ^ s` for every `h : E`. -/
theorem exists_integral_abs_besselKernel_sub_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C ≥ 0, ∀ h : E,
      ∫ x : E, |besselKernel s (x + h) - besselKernel s x| ≤ C * ‖h‖ ^ s := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_integral_abs_heatKernel_sub_le (E := E)
  let C : ℝ := (Real.Gamma (s / 2))⁻¹ * (4 / s + 2 * C₁ / (1 - s))
  have hγ : 0 < (Real.Gamma (s / 2))⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos (half_pos hs₀))
  refine ⟨C, by positivity, fun h ↦ ?_⟩
  by_cases hh : h = 0
  · subst hh
    simp only [add_zero, sub_self, abs_zero, integral_zero, norm_zero, zero_rpow hs₀.ne', mul_zero,
      le_refl]
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have : Nontrivial E := ⟨⟨h, 0, hh⟩⟩
  have hnoatom : ∀ a : E, volume ({a} : Set E) = 0 := fun a ↦ measure_singleton a
  have hae_ne : ∀ᵐ x : E ∂volume, x ≠ 0 ∧ x + h ≠ 0 := by
    have h1 : ∀ᵐ x : E ∂volume, x ≠ 0 := by
      rw [ae_iff]; simp [hnoatom]
    have h2 : ∀ᵐ x : E ∂volume, x ≠ -h := by
      rw [ae_iff]; simp [hnoatom]
    filter_upwards [h1, h2] with x hx1 hx2
    exact ⟨hx1, fun h0 ↦ hx2 (eq_neg_of_add_eq_zero_left h0)⟩
  have hpt : ∀ᵐ x : E ∂volume,
      ENNReal.ofReal |besselKernel s (x + h) - besselKernel s x| ≤
        ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ *
          ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (s / 2 - 1) * exp (-t) *
              |heatKernel t (x + h) - heatKernel t x|) := by
    filter_upwards [hae_ne] with x ⟨hx0, hxh0⟩
    have hi1 := integrableOn_rpow_mul_exp_mul_heatKernel_of_ne_zero (E := E) (s / 2 - 1) hxh0
    have hi2 := integrableOn_rpow_mul_exp_mul_heatKernel_of_ne_zero (E := E) (s / 2 - 1) hx0
    have hdiff : besselKernel s (x + h) - besselKernel s x =
        (Real.Gamma (s / 2))⁻¹ *
          ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * exp (-t) *
            (heatKernel t (x + h) - heatKernel t x) := by
      rw [besselKernel_def, besselKernel_def, ← mul_sub, ← integral_sub hi1 hi2]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    have habs : |besselKernel s (x + h) - besselKernel s x| ≤
        (Real.Gamma (s / 2))⁻¹ *
          ∫ t in Ioi (0 : ℝ),
            t ^ (s / 2 - 1) * exp (-t) * |heatKernel t (x + h) - heatKernel t x| := by
      rw [hdiff, abs_mul, abs_of_pos hγ]
      refine mul_le_mul_of_nonneg_left ?_ hγ.le
      calc |∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * exp (-t) *
              (heatKernel t (x + h) - heatKernel t x)|
          ≤ ∫ t in Ioi (0 : ℝ), |t ^ (s / 2 - 1) * exp (-t) *
              (heatKernel t (x + h) - heatKernel t x)| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (f := fun t : ℝ ↦ t ^ (s / 2 - 1) * exp (-t) *
                (heatKernel t (x + h) - heatKernel t x))
        _ = ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * exp (-t) *
              |heatKernel t (x + h) - heatKernel t x| := by
            refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
            have ht' : 0 < t := ht
            rw [abs_mul, abs_of_nonneg (by positivity)]
    have hi_abs : IntegrableOn (fun t : ℝ ↦ t ^ (s / 2 - 1) * exp (-t) *
        |heatKernel t (x + h) - heatKernel t x|) (Ioi 0) volume := by
      refine IntegrableOn.congr_fun (hi1.sub hi2).abs (fun t ht ↦ ?_) measurableSet_Ioi
      have ht' : 0 < t := ht
      dsimp only [Pi.sub_apply]
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    rw [← ofReal_integral_eq_lintegral_ofReal hi_abs ((ae_restrict_mem measurableSet_Ioi).mono
      fun t ht ↦ by have ht' : 0 < t := ht; positivity), ← ENNReal.ofReal_mul hγ.le]
    exact ENNReal.ofReal_le_ofReal habs
  have hmeas_tx : Measurable (fun p : E × ℝ ↦
      ENNReal.ofReal (p.2 ^ (s / 2 - 1) * exp (-p.2) *
        |heatKernel p.2 (p.1 + h) - heatKernel p.2 p.1|)) := by
    have hK : Measurable (fun q : ℝ × E ↦ heatKernel q.1 q.2) := by
      have heq : (fun q : ℝ × E ↦ heatKernel q.1 q.2) =
          fun q ↦ (4 * π * q.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            exp (-‖q.2‖ ^ 2 / (4 * q.1)) := by ext q; exact heatKernel_apply q.1 q.2
      rw [heq]; fun_prop
    refine ENNReal.measurable_ofReal.comp ?_
    have h1 : Measurable (fun p : E × ℝ ↦ p.2 ^ (s / 2 - 1) * exp (-p.2)) :=
      (measurable_snd.pow_const _).mul (continuous_exp.measurable.comp measurable_snd.neg)
    have h2 : Measurable (fun p : E × ℝ ↦ |heatKernel p.2 (p.1 + h) - heatKernel p.2 p.1|) :=
      continuous_abs.measurable.comp
        ((hK.comp (measurable_snd.prodMk (measurable_fst.add measurable_const))).sub
          (hK.comp (measurable_snd.prodMk measurable_fst)))
    exact h1.mul h2
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ x : E, ENNReal.ofReal (t ^ (s / 2 - 1) * exp (-t) *
        |heatKernel t (x + h) - heatKernel t x|) ≤
      ENNReal.ofReal (t ^ (s / 2 - 1) * min 2 (C₁ * ‖h‖ * t ^ (-(1 : ℝ) / 2))) := by
    intro t ht
    have ht' : 0 < t := ht
    have hcoeff : 0 ≤ t ^ (s / 2 - 1) * exp (-t) := by positivity
    simp_rw [ENNReal.ofReal_mul hcoeff]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hi_sub : Integrable (fun x : E ↦ |heatKernel t (x + h) - heatKernel t x|) volume :=
      ((integrable_heatKernel ht').comp_add_right h |>.sub (integrable_heatKernel ht')).abs
    rw [← ofReal_integral_eq_lintegral_ofReal hi_sub (.of_forall fun _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_mul hcoeff]
    refine ENNReal.ofReal_le_ofReal ?_
    have he1 : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    calc t ^ (s / 2 - 1) * exp (-t) * ∫ x : E, |heatKernel t (x + h) - heatKernel t x|
        ≤ t ^ (s / 2 - 1) * 1 * min 2 (C₁ * ‖h‖ * t ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left he1 (by positivity))
            (hC₁ t ht' h) (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
      _ = t ^ (s / 2 - 1) * min 2 (C₁ * ‖h‖ * t ^ (-(1 : ℝ) / 2)) := by ring
  let R : ℝ := ‖h‖ ^ 2
  have hR : 0 < R := sq_pos_of_pos hh_pos
  have hsplit : Ioi (0 : ℝ) = Ioc 0 R ∪ Ioi R := (Ioc_union_Ioi_eq_Ioi hR.le).symm
  have hpart1 : ∫⁻ t in Ioc (0 : ℝ) R,
      ENNReal.ofReal (t ^ (s / 2 - 1) * min 2 (C₁ * ‖h‖ * t ^ (-(1 : ℝ) / 2))) ≤
      ENNReal.ofReal ((4 / s) * ‖h‖ ^ s) := by
    have hle1 : ∀ t ∈ Ioc (0 : ℝ) R,
        ENNReal.ofReal (t ^ (s / 2 - 1) * min 2 (C₁ * ‖h‖ * t ^ (-(1 : ℝ) / 2))) ≤
          ENNReal.ofReal (2 * t ^ (s / 2 - 1)) := fun t ht ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have ht' : 0 < t := ht.1
      calc t ^ (s / 2 - 1) * min 2 (C₁ * ‖h‖ * t ^ (-(1 : ℝ) / 2))
          ≤ t ^ (s / 2 - 1) * 2 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = 2 * t ^ (s / 2 - 1) := by ring
    refine (setLIntegral_mono' measurableSet_Ioc hle1).trans ?_
    have hi : IntegrableOn (fun t : ℝ ↦ 2 * t ^ (s / 2 - 1)) (Ioc 0 R) volume := by
      have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (s / 2 - 1)) volume 0 R :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at h1
      exact h1.const_mul 2
    rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_Ioc).mono
      fun t ht ↦ by have ht' : 0 < t := ht.1; positivity), integral_const_mul,
      ← intervalIntegral.integral_of_le hR.le,
      integral_rpow (Or.inl (by linarith))]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hsub : s / 2 - 1 + 1 = s / 2 := by ring
    rw [hsub, zero_rpow (half_pos hs₀).ne', sub_zero]
    have hRs : R ^ (s / 2) = ‖h‖ ^ s := by
      simp only [R]
      rw [← rpow_natCast, ← rpow_mul hh_pos.le]
      congr 1; push_cast; ring
    rw [hRs]; field_simp [hs₀.ne']; ring
  have hpart2 : ∫⁻ t in Ioi R,
      ENNReal.ofReal (t ^ (s / 2 - 1) * min 2 (C₁ * ‖h‖ * t ^ (-(1 : ℝ) / 2))) ≤
      ENNReal.ofReal ((2 * C₁ / (1 - s)) * ‖h‖ ^ s) := by
    have hle2 : ∀ t ∈ Ioi R,
        ENNReal.ofReal (t ^ (s / 2 - 1) * min 2 (C₁ * ‖h‖ * t ^ (-(1 : ℝ) / 2))) ≤
          ENNReal.ofReal (C₁ * ‖h‖ * t ^ ((s - 3) / 2)) := fun t ht ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have ht' : 0 < t := hR.trans ht
      calc t ^ (s / 2 - 1) * min 2 (C₁ * ‖h‖ * t ^ (-(1 : ℝ) / 2))
          ≤ t ^ (s / 2 - 1) * (C₁ * ‖h‖ * t ^ (-(1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = C₁ * ‖h‖ * (t ^ (s / 2 - 1) * t ^ (-(1 : ℝ) / 2)) := by ring
        _ = C₁ * ‖h‖ * t ^ ((s - 3) / 2) := by
            rw [← rpow_add ht']; congr 2; ring
    refine (setLIntegral_mono' measurableSet_Ioi hle2).trans ?_
    have hexp : (s - 3) / 2 < -1 := by linarith
    have hi : IntegrableOn (fun t : ℝ ↦ C₁ * ‖h‖ * t ^ ((s - 3) / 2)) (Ioi R) volume :=
      (integrableOn_Ioi_rpow_of_lt hexp hR).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_Ioi).mono
      fun t ht ↦ by have ht' : 0 < t := hR.trans ht; positivity), integral_const_mul,
      integral_Ioi_rpow_of_lt hexp hR]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h1 : (s - 3) / 2 + 1 = (s - 1) / 2 := by ring
    have hRs : R ^ ((s - 1) / 2) = ‖h‖ ^ (s - 1) := by
      simp only [R]
      rw [← rpow_natCast, ← rpow_mul hh_pos.le]
      congr 1; push_cast; ring
    rw [h1, hRs]
    have hmul : ‖h‖ * ‖h‖ ^ (s - 1) = ‖h‖ ^ s := by
      conv_lhs => arg 1; rw [← rpow_one ‖h‖]
      rw [← rpow_add hh_pos]; congr 1; ring
    have hs1' : 1 - s ≠ 0 := by linarith
    have hs1'' : s - 1 ≠ 0 := by linarith
    calc C₁ * ‖h‖ * (-‖h‖ ^ (s - 1) / ((s - 1) / 2))
        = (2 * C₁ / (1 - s)) * (‖h‖ * ‖h‖ ^ (s - 1)) := by field_simp [hs1', hs1'']; ring
      _ = (2 * C₁ / (1 - s)) * ‖h‖ ^ s := by rw [hmul]
  have htot : ∫⁻ x : E, ENNReal.ofReal |besselKernel s (x + h) - besselKernel s x| ≤
      ENNReal.ofReal (C * ‖h‖ ^ s) := by
    calc ∫⁻ x : E, ENNReal.ofReal |besselKernel s (x + h) - besselKernel s x|
        ≤ ∫⁻ x : E, ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ *
            ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s / 2 - 1) * exp (-t) *
              |heatKernel t (x + h) - heatKernel t x|) := lintegral_mono_ae hpt
      _ = ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ *
            ∫⁻ x : E, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s / 2 - 1) * exp (-t) *
              |heatKernel t (x + h) - heatKernel t x|) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ *
            ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : E, ENNReal.ofReal (t ^ (s / 2 - 1) * exp (-t) *
              |heatKernel t (x + h) - heatKernel t x|) := by
          rw [lintegral_lintegral_swap hmeas_tx.aemeasurable]
      _ ≤ ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ *
            ∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal (t ^ (s / 2 - 1) * min 2 (C₁ * ‖h‖ * t ^ (-(1 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioi hinner) zero_le
      _ ≤ ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ *
            (ENNReal.ofReal ((4 / s) * ‖h‖ ^ s) +
              ENNReal.ofReal ((2 * C₁ / (1 - s)) * ‖h‖ ^ s)) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [hsplit]
          exact (lintegral_union_le _ _ _).trans (add_le_add hpart1 hpart2)
      _ = ENNReal.ofReal (C * ‖h‖ ^ s) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hγ.le]
          congr 1; simp only [C]; ring
  have hint_b : Integrable (fun x : E ↦ |besselKernel s (x + h) - besselKernel s x|) volume :=
    ((integrable_besselKernel hs₀).comp_add_right h |>.sub (integrable_besselKernel hs₀)).abs
  rw [← ofReal_integral_eq_lintegral_ofReal hint_b (.of_forall fun _ ↦ abs_nonneg _)] at htot
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot

/-- Young's `L¹` convolution inequality `∫ |f ⋆ g| ≤ (∫ |f|) * (∫ |g|)` for real-valued
integrable functions on `E`. -/
theorem integral_abs_convolution_le {f g : E → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    ∫ x : E, |(f ⋆ g) x| ≤ (∫ x : E, |f x|) * ∫ x : E, |g x| := by
  have hconv : Integrable (f ⋆ g) volume :=
    hf.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg
  have hmeas : AEMeasurable (fun p : E × E ↦ ENNReal.ofReal |f p.2 * g (p.1 - p.2)|)
      (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : E × E ↦ f p.2) (volume.prod volume) :=
      hf.aestronglyMeasurable.comp_snd
    have h2 : AEStronglyMeasurable (fun p : E × E ↦ g (p.1 - p.2)) (volume.prod volume) :=
      hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact ENNReal.measurable_ofReal.comp_aemeasurable (h1.mul h2).norm.aemeasurable
  have hpt : ∀ x : E, ENNReal.ofReal |(f ⋆ g) x| ≤
      ∫⁻ y : E, ENNReal.ofReal |f y * g (x - y)| := fun x ↦ by
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    calc ENNReal.ofReal |∫ y : E, f y * g (x - y)|
        = ‖∫ y : E, f y * g (x - y)‖ₑ := (Real.eNorm_eq_ofReal_abs _).symm
      _ ≤ ∫⁻ y : E, ‖f y * g (x - y)‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y : E, ENNReal.ofReal |f y * g (x - y)| := by
          refine lintegral_congr fun y ↦ Real.eNorm_eq_ofReal_abs _
  have htot : ∫⁻ x : E, ENNReal.ofReal |(f ⋆ g) x| ≤
      ENNReal.ofReal ((∫ x : E, |f x|) * ∫ x : E, |g x|) := by
    calc ∫⁻ x : E, ENNReal.ofReal |(f ⋆ g) x|
        ≤ ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal |f y * g (x - y)| := lintegral_mono hpt
      _ = ∫⁻ y : E, ∫⁻ x : E, ENNReal.ofReal |f y * g (x - y)| :=
          lintegral_lintegral_swap hmeas
      _ = ∫⁻ y : E, ENNReal.ofReal |f y| * ∫⁻ x : E, ENNReal.ofReal |g x| := by
          refine lintegral_congr fun y ↦ ?_
          simp_rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_sub_right_eq_self (fun x ↦ ENNReal.ofReal |g x|) y]
      _ = (∫⁻ y : E, ENNReal.ofReal |f y|) * ∫⁻ x : E, ENNReal.ofReal |g x| := by
          rw [lintegral_mul_const' _ _ (by
            rw [← ofReal_integral_eq_lintegral_ofReal hg.abs (.of_forall fun _ ↦ abs_nonneg _)]
            exact ENNReal.ofReal_ne_top)]
      _ = ENNReal.ofReal ((∫ x : E, |f x|) * ∫ x : E, |g x|) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hf.abs (.of_forall fun _ ↦ abs_nonneg _),
            ← ofReal_integral_eq_lintegral_ofReal hg.abs (.of_forall fun _ ↦ abs_nonneg _),
            ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ abs_nonneg _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hconv.abs (.of_forall fun _ ↦ abs_nonneg _)] at htot
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
      (integral_nonneg fun _ ↦ abs_nonneg _))).mp htot

end SpatialShift

/-! ### Bessel semigroup identity, resolvent inversion, and fractional factorization -/

section SemigroupAndResolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Real Beta–Gamma integral identity on `(0, w)` for `a, b, w > 0`. -/
lemma integral_Ioo_rpow_mul_sub_rpow {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) :
    ∫ t in Ioo (0 : ℝ) w, t ^ (a - 1) * (w - t) ^ (b - 1) =
      w ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  have haC : 0 < (a : ℂ).re := by simpa using ha
  have hbC : 0 < (b : ℂ).re := by simpa using hb
  have hBG := Complex.Gamma_mul_Gamma_eq_betaIntegral haC hbC
  have hsc := Complex.betaIntegral_scaled (a : ℂ) (b : ℂ) hw
  have hGne : Complex.Gamma ((a : ℂ) + (b : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have hbeta : Complex.betaIntegral (a : ℂ) (b : ℂ) =
      Complex.Gamma (a : ℂ) * Complex.Gamma (b : ℂ) / Complex.Gamma ((a : ℂ) + (b : ℂ)) :=
    (eq_div_iff_mul_eq hGne).mpr (by rw [mul_comm]; exact hBG.symm)
  rw [hbeta] at hsc
  have hlhs : ∫ t in (0 : ℝ)..w, ((t : ℂ) ^ ((a : ℂ) - 1) * ((w : ℂ) - (t : ℂ)) ^ ((b : ℂ) - 1)) =
      ((∫ t in Ioo (0 : ℝ) w, t ^ (a - 1) * (w - t) ^ (b - 1) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hw.le, integral_Ioc_eq_integral_Ioo,
      ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.ofReal_cpow ht.1.le, Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
    push_cast; rfl
  have hrhs : (w : ℂ) ^ ((a : ℂ) + (b : ℂ) - 1) *
      (Complex.Gamma (a : ℂ) * Complex.Gamma (b : ℂ) / Complex.Gamma ((a : ℂ) + (b : ℂ))) =
      ((w ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_cpow hw.le]
    push_cast; rfl
  rw [hlhs, hrhs] at hsc
  exact Complex.ofReal_injective hsc

/-- A.e. `lintegral` representation of `besselKernel s`. -/
lemma ae_ofReal_besselKernel_eq_lintegral {s : ℝ} (hs : 0 < s) :
    ∀ᵐ x : E ∂volume, ENNReal.ofReal (besselKernel s x) =
      ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s / 2 - 1) * exp (-t) * heatKernel t x) := by
  have hmeas : Measurable (fun p : ℝ × E ↦
      ENNReal.ofReal (p.1 ^ (s / 2 - 1) * exp (-p.1) * heatKernel p.1 p.2)) := by
    have hK : Measurable (fun q : ℝ × E ↦ heatKernel q.1 q.2) := by
      have heq : (fun q : ℝ × E ↦ heatKernel q.1 q.2) =
          fun q ↦ (4 * π * q.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            exp (-‖q.2‖ ^ 2 / (4 * q.1)) := by ext q; exact heatKernel_apply q.1 q.2
      rw [heq]; fun_prop
    refine ENNReal.measurable_ofReal.comp ?_
    exact ((measurable_fst.pow_const _).mul (continuous_exp.measurable.comp measurable_fst.neg)).mul
      hK
  have hton : ∫⁻ x : E, ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (s / 2 - 1) * exp (-t) * heatKernel t x) =
      ENNReal.ofReal (Real.Gamma (s / 2)) := by
    rw [← lintegral_lintegral_swap hmeas.aemeasurable]
    have hinner : ∀ t ∈ Ioi (0 : ℝ),
        ∫⁻ x : E, ENNReal.ofReal (t ^ (s / 2 - 1) * exp (-t) * heatKernel t x) =
          ENNReal.ofReal (t ^ (s / 2 - 1) * exp (-t)) := fun t ht ↦ by
      have ht' : 0 < t := ht
      have hc : 0 ≤ t ^ (s / 2 - 1) * exp (-t) := by positivity
      simp_rw [ENNReal.ofReal_mul hc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel ht')
          (.of_forall fun _ ↦ (heatKernel_pos ht' _).le),
        integral_heatKernel ht', ENNReal.ofReal_one, mul_one]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hγi : IntegrableOn (fun t : ℝ ↦ t ^ (s / 2 - 1) * exp (-t)) (Ioi 0) volume :=
      (Real.GammaIntegral_convergent (half_pos hs)).congr_fun
        (fun t _ ↦ mul_comm _ _) measurableSet_Ioi
    rw [← ofReal_integral_eq_lintegral_ofReal hγi ((ae_restrict_mem measurableSet_Ioi).mono
      fun t ht ↦ by have ht' : 0 < t := ht; positivity), Real.Gamma_eq_integral (half_pos hs)]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
  have hfin : ∀ᵐ x : E ∂volume, ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (s / 2 - 1) * exp (-t) * heatKernel t x) < ⊤ :=
    ae_lt_top hmeas.lintegral_prod_left' (hton.symm ▸ ENNReal.ofReal_ne_top)
  have hγ : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (half_pos hs)
  filter_upwards [hfin] with x hx
  have hnn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ t ^ (s / 2 - 1) * exp (-t) * heatKernel t x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      have ht' : 0 < t := ht; have hK := heatKernel_pos ht' x; positivity
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (s / 2 - 1) * exp (-t) * heatKernel t x)
      (Ioi 0) volume := by
    have hm1 : Measurable (fun t : ℝ ↦ t ^ (s / 2 - 1) * exp (-t) * heatKernel t x) := by
      have hK : Measurable (fun t : ℝ ↦ heatKernel t x) := by
        have heq : (fun t : ℝ ↦ heatKernel t x) =
            fun t ↦ (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              exp (-‖x‖ ^ 2 / (4 * t)) := by ext t; exact heatKernel_apply t x
        rw [heq]; fun_prop
      exact ((measurable_id.pow_const _).mul (continuous_exp.measurable.comp measurable_neg)).mul hK
    refine ⟨hm1.stronglyMeasurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    rwa [lintegral_congr_ae (hnn.mono fun t ht ↦ Real.eNorm_eq_ofReal ht)]
  rw [besselKernel_def, ENNReal.ofReal_mul (inv_nonneg.mpr hγ.le),
    ofReal_integral_eq_lintegral_ofReal hint hnn]

/-- Extended-nonnegative Bessel semigroup identity for every `x : E`. -/
lemma lintegral_besselKernel_mul_besselKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : E) :
    ∫⁻ y : E, ENNReal.ofReal (besselKernel a (x - y) * besselKernel b y) =
      ENNReal.ofReal (Real.Gamma ((a + b) / 2))⁻¹ *
        ∫⁻ w in Ioi (0 : ℝ),
          ENNReal.ofReal (w ^ ((a + b) / 2 - 1) * exp (-w) * heatKernel w x) := by
  have hγa : 0 < Real.Gamma (a / 2) := Real.Gamma_pos_of_pos (half_pos ha)
  have hγb : 0 < Real.Gamma (b / 2) := Real.Gamma_pos_of_pos (half_pos hb)
  have hγab : 0 < Real.Gamma ((a + b) / 2) := Real.Gamma_pos_of_pos (half_pos (add_pos ha hb))
  have hae1 : ∀ᵐ y : E ∂volume, ENNReal.ofReal (besselKernel a (x - y)) =
      ENNReal.ofReal (Real.Gamma (a / 2))⁻¹ *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a / 2 - 1) * exp (-t) * heatKernel t (x - y)) :=
    (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure E) x).ae
      (ae_ofReal_besselKernel_eq_lintegral ha)
  have hae2 := ae_ofReal_besselKernel_eq_lintegral (E := E) hb
  have hstep1 : ∫⁻ y : E, ENNReal.ofReal (besselKernel a (x - y) * besselKernel b y) =
      ENNReal.ofReal ((Real.Gamma (a / 2))⁻¹ * (Real.Gamma (b / 2))⁻¹) *
        ∫⁻ y : E, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (a / 2 - 1) * u ^ (b / 2 - 1) * exp (-(t + u)) *
            (heatKernel t (x - y) * heatKernel u y)) := by
    have hcongr : ∀ᵐ y : E ∂volume,
        ENNReal.ofReal (besselKernel a (x - y) * besselKernel b y) =
          ENNReal.ofReal ((Real.Gamma (a / 2))⁻¹ * (Real.Gamma (b / 2))⁻¹) *
            ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
              ENNReal.ofReal (t ^ (a / 2 - 1) * u ^ (b / 2 - 1) * exp (-(t + u)) *
                (heatKernel t (x - y) * heatKernel u y)) := by
      filter_upwards [hae1, hae2] with y hy1 hy2
      rw [ENNReal.ofReal_mul (besselKernel_nonneg ha _), hy1, hy2,
        ENNReal.ofReal_mul (inv_nonneg.mpr hγa.le)]
      have hm_u : ∀ t ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (a / 2 - 1) * exp (-t) * heatKernel t (x - y)) *
            (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (b / 2 - 1) * exp (-u) * heatKernel u y)) =
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a / 2 - 1) * u ^ (b / 2 - 1) *
            exp (-(t + u)) * (heatKernel t (x - y) * heatKernel u y)) := fun t ht ↦ by
        have ht' : 0 < t := ht
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        have hu' : 0 < u := hu
        have hKt := (heatKernel_pos ht' (x - y)).le
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [neg_add, exp_add]; ring
      calc (ENNReal.ofReal (Real.Gamma (a / 2))⁻¹ *
              ∫⁻ t in Ioi (0 : ℝ),
                ENNReal.ofReal (t ^ (a / 2 - 1) * exp (-t) * heatKernel t (x - y))) *
            (ENNReal.ofReal (Real.Gamma (b / 2))⁻¹ *
              ∫⁻ u in Ioi (0 : ℝ),
                ENNReal.ofReal (u ^ (b / 2 - 1) * exp (-u) * heatKernel u y))
          = (ENNReal.ofReal (Real.Gamma (a / 2))⁻¹ * ENNReal.ofReal (Real.Gamma (b / 2))⁻¹) *
            ((∫⁻ t in Ioi (0 : ℝ),
                ENNReal.ofReal (t ^ (a / 2 - 1) * exp (-t) * heatKernel t (x - y))) *
              (∫⁻ u in Ioi (0 : ℝ),
                ENNReal.ofReal (u ^ (b / 2 - 1) * exp (-u) * heatKernel u y))) := by ring
        _ = (ENNReal.ofReal (Real.Gamma (a / 2))⁻¹ * ENNReal.ofReal (Real.Gamma (b / 2))⁻¹) *
            ∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal (t ^ (a / 2 - 1) * exp (-t) * heatKernel t (x - y)) *
                ∫⁻ u in Ioi (0 : ℝ),
                  ENNReal.ofReal (u ^ (b / 2 - 1) * exp (-u) * heatKernel u y) := by
            rw [← lintegral_mul_const' _ _ (by
              have := hy2.symm ▸ (ENNReal.ofReal_ne_top : ENNReal.ofReal (besselKernel b y) ≠ ⊤)
              intro htop
              rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hγb)).ne'] at hy2
              exact ENNReal.ofReal_ne_top hy2)]
        _ = _ := by rw [setLIntegral_congr_fun measurableSet_Ioi hm_u]
    rw [lintegral_congr_ae hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hstep1]
  have hKmeas : Measurable (fun q : ℝ × E ↦ heatKernel q.1 q.2) := by
    have heq : (fun q : ℝ × E ↦ heatKernel q.1 q.2) =
        fun q ↦ (4 * π * q.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          exp (-‖q.2‖ ^ 2 / (4 * q.1)) := by ext q; exact heatKernel_apply q.1 q.2
    rw [heq]; fun_prop
  have hm3 : Measurable (fun p : (E × ℝ) × ℝ ↦
      ENNReal.ofReal (p.1.2 ^ (a / 2 - 1) * p.2 ^ (b / 2 - 1) * exp (-(p.1.2 + p.2)) *
        (heatKernel p.1.2 (x - p.1.1) * heatKernel p.2 p.1.1))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have h1 : Measurable (fun p : (E × ℝ) × ℝ ↦
        p.1.2 ^ (a / 2 - 1) * p.2 ^ (b / 2 - 1) * exp (-(p.1.2 + p.2))) :=
      (((measurable_snd.comp measurable_fst).pow_const _).mul (measurable_snd.pow_const _)).mul
        (continuous_exp.measurable.comp
          ((measurable_snd.comp measurable_fst).add measurable_snd).neg)
    have h2 : Measurable (fun p : (E × ℝ) × ℝ ↦
        heatKernel p.1.2 (x - p.1.1) * heatKernel p.2 p.1.1) :=
      (hKmeas.comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_const.sub (measurable_fst.comp measurable_fst)))).mul
        (hKmeas.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
    exact h1.mul h2
  have hm_yt : Measurable (fun q : E × ℝ ↦
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (q.2 ^ (a / 2 - 1) * u ^ (b / 2 - 1) *
        exp (-(q.2 + u)) * (heatKernel q.2 (x - q.1) * heatKernel u q.1))) :=
    hm3.lintegral_prod_right'
  have hm_yu : ∀ t : ℝ, Measurable (fun p : E × ℝ ↦
      ENNReal.ofReal (t ^ (a / 2 - 1) * p.2 ^ (b / 2 - 1) * exp (-(t + p.2)) *
        (heatKernel t (x - p.1) * heatKernel p.2 p.1))) := fun t ↦
    hm3.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hswap : ∫⁻ y : E, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (a / 2 - 1) * u ^ (b / 2 - 1) * exp (-(t + u)) *
          (heatKernel t (x - y) * heatKernel u y)) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (a / 2 - 1) * u ^ (b / 2 - 1) * exp (-(t + u)) *
          heatKernel (t + u) x) := by
    rw [lintegral_lintegral_swap hm_yt.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [lintegral_lintegral_swap (hm_yu t).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have ht' : 0 < t := ht
    have hu' : 0 < u := hu
    have hc : 0 ≤ t ^ (a / 2 - 1) * u ^ (b / 2 - 1) * exp (-(t + u)) := by positivity
    simp_rw [ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hKconv : ∫ y : E, heatKernel t (x - y) * heatKernel u y = heatKernel (t + u) x := by
      have h := congrFun (heatKernel_convolution_heatKernel (E := E) ht' hu') x
      rw [convolution_lsmul_swap] at h
      simpa [smul_eq_mul] using h
    have hint_K : Integrable (fun y : E ↦ heatKernel t (x - y) * heatKernel u y) volume := by
      refine ((integrable_heatKernel hu').const_mul
        ((4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2))).mono' ?_ (.of_forall fun y ↦ ?_)
      · exact (((contDiff_heatKernel (k := 0) t).continuous.comp
          (continuous_const.sub continuous_id)).mul
          (contDiff_heatKernel (k := 0) u).continuous).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_pos ht' _).le (heatKernel_pos hu' _).le)]
        exact mul_le_mul_of_nonneg_right (heatKernel_le ht' _) (heatKernel_pos hu' _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint_K
      (.of_forall fun y ↦ mul_nonneg (heatKernel_pos ht' _).le (heatKernel_pos hu' _).le), hKconv]
  rw [hswap]
  have hshift : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (a / 2 - 1) * u ^ (b / 2 - 1) * exp (-(t + u)) *
          heatKernel (t + u) x) =
      ∫⁻ w in Ioi (0 : ℝ), ∫⁻ t in Ioo (0 : ℝ) w,
        ENNReal.ofReal (t ^ (a / 2 - 1) * (w - t) ^ (b / 2 - 1) * exp (-w) *
          heatKernel w x) := by
    let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦
      if p.1 < p.2 then
        ENNReal.ofReal (p.1 ^ (a / 2 - 1) * (p.2 - p.1) ^ (b / 2 - 1) * exp (-p.2) *
          heatKernel p.2 x)
      else 0
    have hF : Measurable F := by
      have hK1 : Measurable (fun w : ℝ ↦ heatKernel w x) := by
        have heq : (fun w : ℝ ↦ heatKernel w x) =
            fun w ↦ (4 * π * w) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              exp (-‖x‖ ^ 2 / (4 * w)) := by ext w; exact heatKernel_apply w x
        rw [heq]; fun_prop
      refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
      refine ENNReal.measurable_ofReal.comp ?_
      exact (((measurable_fst.pow_const _).mul
        ((measurable_snd.sub measurable_fst).pow_const _)).mul
        (continuous_exp.measurable.comp measurable_snd.neg)).mul (hK1.comp measurable_snd)
    have h1 : ∀ t ∈ Ioi (0 : ℝ),
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a / 2 - 1) * u ^ (b / 2 - 1) *
          exp (-(t + u)) * heatKernel (t + u) x) =
        ∫⁻ w in Ioi (0 : ℝ), F (t, w) := fun t ht ↦ by
      have ht' : 0 < t := ht
      have hsub : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a / 2 - 1) * u ^ (b / 2 - 1) *
          exp (-(t + u)) * heatKernel (t + u) x) =
        ∫⁻ w in Ioi t, ENNReal.ofReal (t ^ (a / 2 - 1) * (w - t) ^ (b / 2 - 1) *
          exp (-w) * heatKernel w x) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
        conv_rhs => rw [← lintegral_add_right_eq_self _ t]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : 0 < u
        · have hut : t < u + t := by linarith
          rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu),
            Set.indicator_of_mem (Set.mem_Ioi.mpr hut), add_sub_cancel_right, add_comm u t]
        · have hut : ¬ t < u + t := by linarith
          simp [hu, hut]
      rw [hsub, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun w ↦ ?_
      by_cases hw : t < w
      · have hw0 : 0 < w := ht'.trans hw
        simp [F, hw, hw0]
      · simp [F, hw, Set.indicator_apply]
    rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_lintegral_swap hF.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t ↦ ?_
    by_cases htw : 0 < t ∧ t < w
    · simp [F, htw.1, htw.2]
    · by_cases ht0 : 0 < t
      · have hnot : ¬ t < w := fun h ↦ htw ⟨ht0, h⟩
        simp [F, ht0, hnot]
      · simp [ht0]
  rw [hshift]
  have hbeta_inner : ∀ w ∈ Ioi (0 : ℝ),
      ∫⁻ t in Ioo (0 : ℝ) w,
        ENNReal.ofReal (t ^ (a / 2 - 1) * (w - t) ^ (b / 2 - 1) * exp (-w) * heatKernel w x) =
      ENNReal.ofReal (Real.Gamma (a / 2) * Real.Gamma (b / 2) / Real.Gamma ((a + b) / 2)) *
        ENNReal.ofReal (w ^ ((a + b) / 2 - 1) * exp (-w) * heatKernel w x) := fun w hw ↦ by
    have hw' : 0 < w := hw
    have hc : 0 ≤ exp (-w) * heatKernel w x := mul_nonneg (exp_pos _).le (heatKernel_pos hw' _).le
    have hfactor : ∀ t ∈ Ioo (0 : ℝ) w,
        ENNReal.ofReal (t ^ (a / 2 - 1) * (w - t) ^ (b / 2 - 1) * exp (-w) * heatKernel w x) =
        ENNReal.ofReal (exp (-w) * heatKernel w x) *
          ENNReal.ofReal (t ^ (a / 2 - 1) * (w - t) ^ (b / 2 - 1)) := fun t ht ↦ by
      rw [← ENNReal.ofReal_mul hc]; congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioo hfactor,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hi_beta : IntegrableOn (fun t : ℝ ↦ t ^ (a / 2 - 1) * (w - t) ^ (b / 2 - 1))
        (Ioo 0 w) volume := by
      have hC := Complex.betaIntegral_convergent (u := (a / 2 : ℂ)) (v := (b / 2 : ℂ))
        (by simpa using half_pos ha) (by simpa using half_pos hb)
      have hsc : IntervalIntegrable (fun t : ℝ ↦
          ((t : ℂ) ^ ((a / 2 : ℂ) - 1) * ((w : ℂ) - (t : ℂ)) ^ ((b / 2 : ℂ) - 1)))
          volume 0 w := by
        have hcomp := IntervalIntegrable.comp_mul_right hC (c := w⁻¹)
        rw [zero_div, one_div, inv_inv] at hcomp
        refine (hcomp.const_mul ((w : ℂ) ^ ((a / 2 : ℂ) - 1) * (w : ℂ) ^ ((b / 2 : ℂ) - 1))).congr
          fun t ht ↦ ?_
        rw [uIoc_of_le hw'.le] at ht
        have ht0 : 0 ≤ t := ht.1.le
        have htw : 0 ≤ 1 - t / w := sub_nonneg.mpr ((div_le_one hw').mpr ht.2)
        have h1 : (w : ℂ) ^ ((a / 2 : ℂ) - 1) * ((t / w : ℝ) : ℂ) ^ ((a / 2 : ℂ) - 1) =
            (t : ℂ) ^ ((a / 2 : ℂ) - 1) := by
          rw [← Complex.mul_cpow_ofReal_nonneg hw'.le (div_nonneg ht0 hw'.le),
            Complex.ofReal_div, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw'.ne')]
        have h2 : (w : ℂ) ^ ((b / 2 : ℂ) - 1) * ((1 - t / w : ℝ) : ℂ) ^ ((b / 2 : ℂ) - 1) =
            ((w : ℂ) - (t : ℂ)) ^ ((b / 2 : ℂ) - 1) := by
          rw [← Complex.mul_cpow_ofReal_nonneg hw'.le htw]
          push_cast; rw [mul_sub, mul_one, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw'.ne')]
        push_cast at h1 h2 ⊢
        simp only [← div_eq_mul_inv]
        calc (w : ℂ) ^ ((a : ℂ) / 2 - 1) * (w : ℂ) ^ ((b : ℂ) / 2 - 1) *
              (((t : ℂ) / (w : ℂ)) ^ ((a : ℂ) / 2 - 1) *
                (1 - (t : ℂ) / (w : ℂ)) ^ ((b : ℂ) / 2 - 1))
            = ((w : ℂ) ^ ((a : ℂ) / 2 - 1) * ((t : ℂ) / (w : ℂ)) ^ ((a : ℂ) / 2 - 1)) *
              ((w : ℂ) ^ ((b : ℂ) / 2 - 1) * (1 - (t : ℂ) / (w : ℂ)) ^ ((b : ℂ) / 2 - 1)) := by
              ring
          _ = (t : ℂ) ^ ((a : ℂ) / 2 - 1) * ((w : ℂ) - (t : ℂ)) ^ ((b : ℂ) / 2 - 1) := by
              rw [h1, h2]
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hw'.le] at hsc
      refine IntegrableOn.congr_fun hsc.re (fun t ht ↦ ?_) measurableSet_Ioo
      simp only [RCLike.re_to_complex]
      have hae : ((a : ℂ) / 2 - 1) = (((a / 2 - 1 : ℝ) : ℂ)) := by push_cast; ring
      have hbe : ((b : ℂ) / 2 - 1) = (((b / 2 - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hae, hbe, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht.1.le,
        ← Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le), ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [← ofReal_integral_eq_lintegral_ofReal hi_beta ((ae_restrict_mem measurableSet_Ioo).mono
      fun t ht ↦ mul_nonneg (rpow_nonneg ht.1.le _) (rpow_nonneg (sub_nonneg.mpr ht.2.le) _)),
      integral_Ioo_rpow_mul_sub_rpow (half_pos ha) (half_pos hb) hw',
      ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [← add_div]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hbeta_inner,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp [hγa.ne', hγb.ne', hγab.ne']

/-- **Bessel semigroup identity**: for `a, b > 0` and `x ≠ 0`, `y ↦ G_a(x - y) * G_b(y)` is
integrable and `∫ y, G_a(x - y) * G_b(y) = G_{a+b}(x)`. -/
theorem besselKernel_conv_besselKernel_of_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x : E} (hx : x ≠ 0) :
    Integrable (fun y : E ↦ besselKernel a (x - y) * besselKernel b y) volume ∧
      ∫ y : E, besselKernel a (x - y) * besselKernel b y = besselKernel (a + b) x := by
  have hγab : 0 < Real.Gamma ((a + b) / 2) := Real.Gamma_pos_of_pos (half_pos (add_pos ha hb))
  have hint_w := integrableOn_rpow_mul_exp_mul_heatKernel_of_ne_zero (E := E) ((a + b) / 2 - 1) hx
  have hlin := lintegral_besselKernel_mul_besselKernel (E := E) ha hb x
  rw [← ofReal_integral_eq_lintegral_ofReal hint_w ((ae_restrict_mem measurableSet_Ioi).mono
    fun w hw ↦ by have hw' : 0 < w := hw; have hK := heatKernel_pos hw' x; positivity),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hγab.le), ← besselKernel_def] at hlin
  have hmeas :
      AEStronglyMeasurable (fun y : E ↦ besselKernel a (x - y) * besselKernel b y) volume :=
    ((integrable_besselKernel ha).aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_left_of_right_invariant volume x)).mul
      (integrable_besselKernel hb).aestronglyMeasurable
  have hnn : ∀ y : E, 0 ≤ besselKernel a (x - y) * besselKernel b y := fun y ↦
    mul_nonneg (besselKernel_nonneg ha _) (besselKernel_nonneg hb _)
  have hint : Integrable (fun y : E ↦ besselKernel a (x - y) * besselKernel b y) volume := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr fun y ↦ Real.eNorm_eq_ofReal (hnn y), hlin]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn)] at hlin
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn)
    (besselKernel_nonneg (add_pos ha hb) x)).mp hlin

/-- A.e. Bessel semigroup identity for any `a, b > 0` (also covering `d = 0`). -/
theorem ae_besselKernel_conv_besselKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ x : E ∂volume,
      Integrable (fun y : E ↦ besselKernel a (x - y) * besselKernel b y) volume ∧
        ∫ y : E, besselKernel a (x - y) * besselKernel b y = besselKernel (a + b) x := by
  have hae := ae_ofReal_besselKernel_eq_lintegral (E := E) (add_pos ha hb)
  filter_upwards [hae] with x hx
  have hlin := (lintegral_besselKernel_mul_besselKernel (E := E) ha hb x).trans hx.symm
  have hmeas :
      AEStronglyMeasurable (fun y : E ↦ besselKernel a (x - y) * besselKernel b y) volume :=
    ((integrable_besselKernel ha).aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_left_of_right_invariant volume x)).mul
      (integrable_besselKernel hb).aestronglyMeasurable
  have hnn : ∀ y : E, 0 ≤ besselKernel a (x - y) * besselKernel b y := fun y ↦
    mul_nonneg (besselKernel_nonneg ha _) (besselKernel_nonneg hb _)
  have hint : Integrable (fun y : E ↦ besselKernel a (x - y) * besselKernel b y) volume := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr fun y ↦ Real.eNorm_eq_ofReal (hnn y), hlin]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn)] at hlin
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn)
    (besselKernel_nonneg (add_pos ha hb) x)).mp hlin

/-- **Subordination formula for `besselPotentialOp`**: for `s > 0` and any bounded measurable `f`,
`besselPotentialOp s f x = Γ(s / 2)⁻¹ * ∫ t in Ioi 0, t ^ (s / 2 - 1) * exp (-t) * (K_t ⋆ f) x`. -/
theorem besselPotentialOp_eq_subordination {s : ℝ} (hs : 0 < s) {f : E → ℝ}
    (hf : AEStronglyMeasurable f volume) {M : ℝ} (hM : ∀ y : E, |f y| ≤ M) (x : E) :
    besselPotentialOp s f x = (Real.Gamma (s / 2))⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * exp (-t) * (heatKernel t ⋆ f) x := by
  have hγ : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (half_pos hs)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hae := (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure E) x).ae
    (ae_ofReal_besselKernel_eq_lintegral (E := E) hs)
  have hF_meas : AEStronglyMeasurable (fun p : ℝ × E ↦
      p.1 ^ (s / 2 - 1) * exp (-p.1) * heatKernel p.1 (x - p.2) * f p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hK : Measurable (fun q : ℝ × E ↦ heatKernel q.1 (x - q.2)) := by
      have heq : (fun q : ℝ × E ↦ heatKernel q.1 (x - q.2)) =
          fun q ↦ (4 * π * q.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            exp (-‖x - q.2‖ ^ 2 / (4 * q.1)) := by ext q; exact heatKernel_apply q.1 (x - q.2)
      rw [heq]; fun_prop
    have h1 : Measurable (fun p : ℝ × E ↦
        p.1 ^ (s / 2 - 1) * exp (-p.1) * heatKernel p.1 (x - p.2)) :=
      ((measurable_fst.pow_const _).mul (continuous_exp.measurable.comp measurable_fst.neg)).mul hK
    exact h1.aestronglyMeasurable.mul hf.comp_snd
  have hF_int : Integrable (fun p : ℝ × E ↦
      p.1 ^ (s / 2 - 1) * exp (-p.1) * heatKernel p.1 (x - p.2) * f p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine ⟨hF_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hF_meas.eNorm]
    have hbd : ∀ t ∈ Ioi (0 : ℝ),
        ∫⁻ y : E, ‖t ^ (s / 2 - 1) * exp (-t) * heatKernel t (x - y) * f y‖ₑ ≤
          ENNReal.ofReal (M * (t ^ (s / 2 - 1) * exp (-t))) := fun t ht ↦ by
      have ht' : 0 < t := ht
      have hle : ∀ y : E, ‖t ^ (s / 2 - 1) * exp (-t) * heatKernel t (x - y) * f y‖ₑ ≤
          ENNReal.ofReal (M * (t ^ (s / 2 - 1) * exp (-t))) *
            ENNReal.ofReal (heatKernel t (x - y)) := fun y ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hK := (heatKernel_pos ht' (x - y)).le
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc t ^ (s / 2 - 1) * exp (-t) * heatKernel t (x - y) * |f y|
            ≤ t ^ (s / 2 - 1) * exp (-t) * heatKernel t (x - y) * M :=
              mul_le_mul_of_nonneg_left (hM y) (by positivity)
          _ = M * (t ^ (s / 2 - 1) * exp (-t)) * heatKernel t (x - y) := by ring
      refine (lintegral_mono hle).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hint_sub : Integrable (fun y : E ↦ heatKernel t (x - y)) volume :=
        (integrable_heatKernel ht').comp_sub_left x
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sub
        (.of_forall fun _ ↦ (heatKernel_pos ht' _).le),
        integral_sub_left_eq_self (heatKernel t) volume x, integral_heatKernel ht',
        ENNReal.ofReal_one, mul_one]
    refine (setLIntegral_mono' measurableSet_Ioi hbd).trans_lt ?_
    have hγi : IntegrableOn (fun t : ℝ ↦ M * (t ^ (s / 2 - 1) * exp (-t))) (Ioi 0) volume :=
      ((Real.GammaIntegral_convergent (half_pos hs)).congr_fun
        (fun t _ ↦ mul_comm _ _) measurableSet_Ioi).const_mul M
    rw [← ofReal_integral_eq_lintegral_ofReal hγi ((ae_restrict_mem measurableSet_Ioi).mono
      fun t ht ↦ by have ht' : 0 < t := ht; positivity)]
    exact ENNReal.ofReal_lt_top
  rw [besselPotentialOp_def]
  have hcongr : ∀ᵐ y : E ∂volume, besselKernel s (x - y) * f y =
      (Real.Gamma (s / 2))⁻¹ *
        ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * exp (-t) * heatKernel t (x - y) * f y := by
    filter_upwards [hae] with y _
    rw [besselKernel_def, mul_assoc, ← integral_mul_const]
  rw [integral_congr_ae hcongr, integral_const_mul, ← integral_integral_swap hF_int]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [convolution_lsmul_swap, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul]; ring

/-- **Resolvent identity**: for every `C²` function `φ` with compact support and every `x : E`,
`besselPotentialOp 2 (fun y ↦ φ y - Δ φ y) x = φ x`. -/
theorem besselPotentialOp_two_sub_laplacian {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (x : E) :
    besselPotentialOp 2 (fun y ↦ φ y - Δ φ y) x = φ x := by
  obtain ⟨M₁, hM₁⟩ := hφ.continuous.bounded_above_of_compact_support hc
  obtain ⟨M₂, hM₂⟩ := hφ.continuous_laplacian.bounded_above_of_compact_support hc.laplacian
  have hmeas : AEStronglyMeasurable (fun y ↦ φ y - Δ φ y) volume :=
    (hφ.continuous.sub hφ.continuous_laplacian).aestronglyMeasurable
  have hbd : ∀ y : E, |φ y - Δ φ y| ≤ M₁ + M₂ := fun y ↦ by
    calc |φ y - Δ φ y| ≤ |φ y| + |Δ φ y| := abs_sub _ _
      _ ≤ M₁ + M₂ := add_le_add (hM₁ y) (hM₂ y)
  rw [besselPotentialOp_eq_subordination (by norm_num : (0 : ℝ) < 2) hmeas hbd x]
  simp only [show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, inv_one, one_mul, sub_self,
    rpow_zero]
  have hlin : ∀ t ∈ Ioi (0 : ℝ),
      exp (-t) * (heatKernel t ⋆ (fun y ↦ φ y - Δ φ y)) x =
        exp (-t) * ((heatKernel t ⋆ φ) x - (heatKernel t ⋆ Δ φ) x) := fun t ht ↦ by
    have ht' : 0 < t := ht
    have hi1 : Integrable (fun y ↦ heatKernel t y * φ (x - y)) volume :=
      (integrable_heatKernel ht').smul_of_top_left (memLp_top_of_bound
        (hφ.continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume x))
        M₁ (.of_forall fun _ ↦ hM₁ _))
    have hi2 : Integrable (fun y ↦ heatKernel t y * Δ φ (x - y)) volume :=
      (integrable_heatKernel ht').smul_of_top_left (memLp_top_of_bound
        (hφ.continuous_laplacian.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume x))
        M₂ (.of_forall fun _ ↦ hM₂ _))
    congr 1
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_sub]
    exact integral_sub hi1 hi2
  rw [setIntegral_congr_fun measurableSet_Ioi hlin]
  let F : ℝ → ℝ := fun t ↦ if t = 0 then -φ x else -exp (-t) * (heatKernel t ⋆ φ) x
  have hF_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt F (exp (-t) * ((heatKernel t ⋆ φ) x - (heatKernel t ⋆ Δ φ) x)) t := fun t ht ↦ by
    have ht' : 0 < t := ht
    have h1 : HasDerivAt (fun s : ℝ ↦ -exp (-s)) (exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg.exp).const_mul (-1 : ℝ)
    have h2 := hasDerivAt_heatKernel_convolution_of_hasCompactSupport hφ hc ht' x
    have h3 : HasDerivAt (fun s : ℝ ↦ -exp (-s) * (heatKernel s ⋆ φ) x)
        (exp (-t) * ((heatKernel t ⋆ φ) x - (heatKernel t ⋆ Δ φ) x)) t := by
      refine (h1.mul h2).congr_deriv ?_; ring
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ht'] with s hs
    simp [F, hs.ne']
  have hF_cont0 : ContinuousWithinAt F (Ici 0) 0 := by
    have hlim : Tendsto (fun t : ℝ ↦ -exp (-t) * (heatKernel t ⋆ φ) x) (𝓝[>] 0) (𝓝 (-φ x)) := by
      have h1 : Tendsto (fun t : ℝ ↦ -exp (-t)) (𝓝[>] 0) (𝓝 (-1)) := by
        have hc0 : Continuous (fun t : ℝ ↦ -exp (-t)) := (continuous_exp.comp continuous_neg).neg
        simpa using (hc0.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun t : ℝ ↦ (heatKernel t ⋆ φ) x) (𝓝[>] 0) (𝓝 (φ x)) :=
        (tendsto_heatKernel_convolution hφ.continuous.aestronglyMeasurable
          (.of_forall hM₁) hφ.continuous.continuousAt).comp
          (tendsto_id.prodMk tendsto_const_nhds)
      simpa using h1.mul h2
    have hlim' : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := by
      simp only [F, ↓reduceIte]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [ht.ne']
    have hIci : Ici (0 : ℝ) = insert 0 (Ioi 0) := by
      ext y; simp [le_iff_eq_or_lt, eq_comm]
    rw [ContinuousWithinAt, hIci, nhdsWithin_insert]
    exact tendsto_sup.mpr ⟨tendsto_pure_left.mpr fun s hs ↦ mem_of_mem_nhds hs, hlim'⟩
  have hF_top : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa using (tendsto_exp_neg_atTop_nhds_zero.const_mul M₁))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [F, ht.ne', ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (exp_pos _)]
    calc exp (-t) * |(heatKernel t ⋆ φ) x| ≤ exp (-t) * M₁ :=
          mul_le_mul_of_nonneg_left (norm_heatKernel_convolution_le ht (.of_forall hM₁) x)
            (exp_pos _).le
      _ = M₁ * exp (-t) := mul_comm _ _
  have hint_rhs : IntegrableOn (fun t : ℝ ↦
      exp (-t) * ((heatKernel t ⋆ φ) x - (heatKernel t ⋆ Δ φ) x)) (Ioi 0) volume := by
    have hcont : ContinuousOn (fun t : ℝ ↦
        exp (-t) * ((heatKernel t ⋆ φ) x - (heatKernel t ⋆ Δ φ) x)) (Ioi 0) := by
      refine (continuous_exp.comp continuous_neg).continuousOn.mul ?_
      refine ContinuousOn.sub ?_ ?_
      · intro t ht
        exact (hasDerivAt_heatKernel_convolution_of_hasCompactSupport
          hφ hc ht x).continuousAt.continuousWithinAt
      · intro t ht
        exact (hasDerivAt_heatKernel_convolution ht (.of_forall hM₂)
          x).continuousAt.continuousWithinAt
    have hdom : IntegrableOn (fun t : ℝ ↦ (M₁ + M₂) * exp (-t)) (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0 |>.congr_fun
        (fun t _ ↦ by simp) measurableSet_Ioi).const_mul (M₁ + M₂)
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    calc exp (-t) * |(heatKernel t ⋆ φ) x - (heatKernel t ⋆ Δ φ) x|
        ≤ exp (-t) * (|(heatKernel t ⋆ φ) x| + |(heatKernel t ⋆ Δ φ) x|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (exp_pos _).le
      _ ≤ exp (-t) * (M₁ + M₂) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (norm_heatKernel_convolution_le ht (.of_forall hM₁) x)
            (norm_heatKernel_convolution_le ht (.of_forall hM₂) x)) (exp_pos _).le
      _ = (M₁ + M₂) * exp (-t) := mul_comm _ _
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont0 hF_deriv hint_rhs hF_top
  rw [hftc]
  simp [F]

/-- Fractional Bessel inversion operator `ψ_β(φ) := G_{2-β} ⋆ (φ - Δ φ)` for `β ∈ (0, 2)`. -/
noncomputable def besselInvTest (β : ℝ) (φ : E → ℝ) (x : E) : ℝ :=
  besselPotentialOp (2 - β) (fun y ↦ φ y - Δ φ y) x

/-- Definitional formula for `besselInvTest`. -/
theorem besselInvTest_def (β : ℝ) (φ : E → ℝ) (x : E) :
    besselInvTest β φ x = besselPotentialOp (2 - β) (fun y ↦ φ y - Δ φ y) x := rfl

@[simp]
theorem besselInvTest_zero (β : ℝ) (x : E) : besselInvTest β (0 : E → ℝ) x = 0 := by
  have h0 : Δ (0 : E → ℝ) = 0 := by
    change Δ (fun _ : E ↦ (0 : ℝ)) = 0
    exact InnerProductSpace.laplacian_const
  simp [besselInvTest_def, besselPotentialOp_def, h0]

/-- `besselInvTest β φ` is integrable for `β ∈ (0, 2)` and compactly supported `C²` test `φ`. -/
theorem integrable_besselInvTest {β : ℝ} (hβ₂ : β < 2) {φ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Integrable (besselInvTest β φ) volume := by
  have h2β : 0 < 2 - β := sub_pos.mpr hβ₂
  have hψ : Integrable (fun y : E ↦ φ y - Δ φ y) volume :=
    (hφ.continuous.integrable_of_hasCompactSupport hc).sub
      (hφ.continuous_laplacian.integrable_of_hasCompactSupport hc.laplacian)
  have hconv : Integrable (besselKernel (2 - β) ⋆ (fun y : E ↦ φ y - Δ φ y)) volume :=
    (integrable_besselKernel h2β).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hψ
  rwa [← besselPotentialOp_eq_convolution] at hconv

/-- Pointwise uniform bound on `besselInvTest β φ`. -/
theorem abs_besselInvTest_le {β : ℝ} (hβ₂ : β < 2) {φ : E → ℝ} {M : ℝ}
    (hM : ∀ y : E, |φ y - Δ φ y| ≤ M) (x : E) :
    |besselInvTest β φ x| ≤ M := by
  have h2β : 0 < 2 - β := sub_pos.mpr hβ₂
  rw [besselInvTest_def, besselPotentialOp_def]
  calc |∫ y : E, besselKernel (2 - β) (x - y) * (φ y - Δ φ y)|
      ≤ ∫ y : E, |besselKernel (2 - β) (x - y) * (φ y - Δ φ y)| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := fun y : E ↦ besselKernel (2 - β) (x - y) * (φ y - Δ φ y))
    _ ≤ ∫ y : E, besselKernel (2 - β) (x - y) * M := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
          (((integrable_besselKernel h2β).comp_sub_left x).mul_const M) (.of_forall fun y ↦ ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (besselKernel_nonneg h2β _)]
        exact mul_le_mul_of_nonneg_left (hM y) (besselKernel_nonneg h2β _)
    _ = M := by
        rw [integral_mul_const, integral_sub_left_eq_self (besselKernel (2 - β)) volume x,
          integral_besselKernel h2β, one_mul]

/-- Smoothness of `besselInvTest β φ` for smooth compactly supported `φ`. -/
theorem contDiff_besselInvTest {β : ℝ} (hβ₂ : β < 2) {φ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ (⊤ : ℕ∞) (besselInvTest β φ) := by
  have h2β : 0 < 2 - β := sub_pos.mpr hβ₂
  have hfun : besselInvTest β φ = besselKernel (2 - β) ⋆ (fun y ↦ φ y - Δ φ y) :=
    besselPotentialOp_eq_convolution (2 - β) (fun y ↦ φ y - Δ φ y)
  rw [hfun]
  have hΔ : ContDiff ℝ (⊤ : ℕ∞) (Δ φ) := hφ.laplacian (by simp)
  have hsub_c : HasCompactSupport (fun y ↦ φ y - Δ φ y) := hc.sub hc.laplacian
  exact hsub_c.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (integrable_besselKernel h2β).locallyIntegrable (hφ.sub hΔ)

/-- **Fractional factorization identity**: for `β ∈ (0, 2)`, compactly supported `C²` test `φ`,
and EVERY `x : E`, `besselPotentialOp β (besselInvTest β φ) x = φ x`. -/
theorem besselPotentialOp_besselInvTest {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2) {φ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (x : E) :
    besselPotentialOp β (besselInvTest β φ) x = φ x := by
  have h2β : 0 < 2 - β := sub_pos.mpr hβ₂
  obtain ⟨M₁, hM₁⟩ := hφ.continuous.bounded_above_of_compact_support hc
  obtain ⟨M₂, hM₂⟩ := hφ.continuous_laplacian.bounded_above_of_compact_support hc.laplacian
  let g : E → ℝ := fun y ↦ φ y - Δ φ y
  have hg_cont : Continuous g := hφ.continuous.sub hφ.continuous_laplacian
  have hg_bd : ∀ y : E, |g y| ≤ M₁ + M₂ := fun y ↦
    (abs_sub _ _).trans (add_le_add (hM₁ y) (hM₂ y))
  have hM0 : 0 ≤ M₁ + M₂ := (abs_nonneg _).trans (hg_bd 0)
  have hF_meas : AEStronglyMeasurable
      (fun p : E × E ↦ besselKernel β (x - p.1) * besselKernel (2 - β) (p.1 - p.2) * g p.2)
      (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : E × E ↦ besselKernel β (x - p.1))
        (volume.prod volume) :=
      ((integrable_besselKernel hβ₀).aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_left_of_right_invariant volume x)).comp_fst
    have h2 : AEStronglyMeasurable (fun p : E × E ↦ besselKernel (2 - β) (p.1 - p.2))
        (volume.prod volume) := by
      have hqmp : MeasurePreserving (fun p : E × E ↦ (p.1 - p.2, p.2))
          (volume.prod volume) (volume.prod volume) :=
        measurePreserving_sub_prod volume volume
      exact (integrable_besselKernel h2β).aestronglyMeasurable.comp_fst.comp_measurePreserving hqmp
    exact (h1.mul h2).mul hg_cont.aestronglyMeasurable.comp_snd
  have hF_int : Integrable
      (fun p : E × E ↦ besselKernel β (x - p.1) * besselKernel (2 - β) (p.1 - p.2) * g p.2)
      (volume.prod volume) := by
    refine ⟨hF_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hF_meas.eNorm]
    have hbd_z : ∀ z : E,
        ∫⁻ y : E, ‖besselKernel β (x - z) * besselKernel (2 - β) (z - y) * g y‖ₑ ≤
          ENNReal.ofReal (M₁ + M₂) * ENNReal.ofReal (besselKernel β (x - z)) := fun z ↦ by
      have hle : ∀ y : E, ‖besselKernel β (x - z) * besselKernel (2 - β) (z - y) * g y‖ₑ ≤
          ENNReal.ofReal ((M₁ + M₂) * besselKernel β (x - z)) *
            ENNReal.ofReal (besselKernel (2 - β) (z - y)) := fun y ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul
          (mul_nonneg hM0 (besselKernel_nonneg hβ₀ _))]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_mul, abs_of_nonneg
          (mul_nonneg (besselKernel_nonneg hβ₀ _) (besselKernel_nonneg h2β _))]
        calc besselKernel β (x - z) * besselKernel (2 - β) (z - y) * |g y|
            ≤ besselKernel β (x - z) * besselKernel (2 - β) (z - y) * (M₁ + M₂) :=
              mul_le_mul_of_nonneg_left (hg_bd y)
                (mul_nonneg (besselKernel_nonneg hβ₀ _) (besselKernel_nonneg h2β _))
          _ = (M₁ + M₂) * besselKernel β (x - z) * besselKernel (2 - β) (z - y) := by ring
      refine (lintegral_mono hle).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hint_z : Integrable (fun y : E ↦ besselKernel (2 - β) (z - y)) volume :=
        (integrable_besselKernel h2β).comp_sub_left z
      rw [← ofReal_integral_eq_lintegral_ofReal hint_z
        (.of_forall fun _ ↦ besselKernel_nonneg h2β _),
        integral_sub_left_eq_self (besselKernel (2 - β)) volume z,
        integral_besselKernel h2β, ENNReal.ofReal_one, mul_one, ENNReal.ofReal_mul hM0]
    refine (lintegral_mono hbd_z).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hint_x : Integrable (fun z : E ↦ besselKernel β (x - z)) volume :=
      (integrable_besselKernel hβ₀).comp_sub_left x
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x
      (.of_forall fun _ ↦ besselKernel_nonneg hβ₀ _),
      integral_sub_left_eq_self (besselKernel β) volume x, integral_besselKernel hβ₀,
      ENNReal.ofReal_one, mul_one]
    exact ENNReal.ofReal_lt_top
  calc besselPotentialOp β (besselInvTest β φ) x
      = ∫ z : E, ∫ y : E,
          besselKernel β (x - z) * besselKernel (2 - β) (z - y) * g y := by
        rw [besselPotentialOp_def]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only
        rw [besselInvTest_def, besselPotentialOp_def, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun y ↦ by ring)
    _ = ∫ y : E, ∫ z : E,
          besselKernel β (x - z) * besselKernel (2 - β) (z - y) * g y :=
        integral_integral_swap hF_int
    _ = ∫ y : E, besselKernel 2 (x - y) * g y := by
        have hae := (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure E) x).ae
          (ae_besselKernel_conv_besselKernel (E := E) hβ₀ h2β)
        refine integral_congr_ae (hae.mono fun y hy ↦ ?_)
        dsimp only
        rw [integral_mul_const]
        have hsub : ∫ z : E, besselKernel β (x - z) * besselKernel (2 - β) (z - y) =
            ∫ w : E, besselKernel β ((x - y) - w) * besselKernel (2 - β) w := by
          rw [← integral_add_right_eq_self
            (fun z : E ↦ besselKernel β (x - z) * besselKernel (2 - β) (z - y)) y]
          refine integral_congr_ae (.of_forall fun w ↦ ?_)
          dsimp only
          rw [add_sub_cancel_right, show x - (w + y) = x - y - w by abel]
        rw [hsub, hy.2, show β + (2 - β) = 2 by ring]
    _ = φ x := besselPotentialOp_two_sub_laplacian hφ hc x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Reflection linear isometry swapping two vectors of equal norm in a real inner product space. -/
theorem exists_linearIsometryEquiv_map_eq {a b : E} (h : ‖a‖ = ‖b‖) :
    ∃ U : E ≃ₗᵢ[ℝ] E, U a = b := by
  by_cases hab : a = b
  · exact ⟨LinearIsometryEquiv.refl ℝ E, hab⟩
  let w : E := a - b
  have hw : w ≠ 0 := sub_ne_zero.mpr hab
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  let c : ℝ := 2 / ‖w‖ ^ 2
  let f : E →ₗ[ℝ] E := LinearMap.id - (c • innerSL ℝ w).toLinearMap.smulRight w
  have hf_apply : ∀ z : E, f z = z - (c * ⟪w, z⟫_ℝ) • w := fun z ↦ by
    simp [f, LinearMap.smulRight_apply]
  have hf_invol : ∀ z : E, f (f z) = z := fun z ↦ by
    rw [hf_apply, hf_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hcw : c * ‖w‖ ^ 2 = 2 := by simp only [c]; field_simp [hw2]
    rw [show c * (⟪w, z⟫_ℝ - c * ⟪w, z⟫_ℝ * ‖w‖ ^ 2) = -(c * ⟪w, z⟫_ℝ) by
      calc c * (⟪w, z⟫_ℝ - c * ⟪w, z⟫_ℝ * ‖w‖ ^ 2)
          = c * ⟪w, z⟫_ℝ * (1 - c * ‖w‖ ^ 2) := by ring
        _ = c * ⟪w, z⟫_ℝ * (1 - 2) := by rw [hcw]
        _ = -(c * ⟪w, z⟫_ℝ) := by ring]
    rw [neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hf_norm : ∀ z : E, ‖f z‖ = ‖z‖ := fun z ↦ by
    have hsq : ‖f z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [hf_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right, real_inner_comm z w]
      have hcw : c * ‖w‖ ^ 2 = 2 := by simp only [c]; field_simp [hw2]
      calc ‖z‖ ^ 2 - 2 * (c * ⟪z, w⟫_ℝ * ⟪z, w⟫_ℝ) + (c * ⟪z, w⟫_ℝ) ^ 2 * ‖w‖ ^ 2
          = ‖z‖ ^ 2 + c * ⟪z, w⟫_ℝ ^ 2 * (c * ‖w‖ ^ 2 - 2) := by ring
        _ = ‖z‖ ^ 2 := by rw [hcw]; ring
    nlinarith [norm_nonneg (f z), norm_nonneg z]
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofInvolutive f hf_invol
  refine ⟨⟨e, hf_norm⟩, ?_⟩
  change f a = b
  rw [hf_apply]
  have hinner : 2 * ⟪w, a⟫_ℝ = ‖w‖ ^ 2 := by
    have hnorm_sub : ‖w‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := norm_sub_sq_real a b
    have hwa : ⟪w, a⟫_ℝ = ‖a‖ ^ 2 - ⟪a, b⟫_ℝ := by
      simp only [w, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm b a]
    have hsq : ‖a‖ ^ 2 = ‖b‖ ^ 2 := by rw [h]
    linarith
  have hca : c * ⟪w, a⟫_ℝ = 1 := by
    simp only [c]; field_simp [hw2]; linarith
  rw [hca, one_smul]; simp [w]

/-- Convolution of two radial functions is radial. -/
theorem radial_convolution_of_radial {K g : E → ℝ}
    (hK : ∀ a b : E, ‖a‖ = ‖b‖ → K a = K b)
    (hg : ∀ a b : E, ‖a‖ = ‖b‖ → g a = g b) :
    ∀ a b : E, ‖a‖ = ‖b‖ →
      (∫ y : E, K (a - y) * g y) = ∫ y : E, K (b - y) * g y := by
  intro a b hab
  obtain ⟨U, hUa⟩ := exists_linearIsometryEquiv_map_eq hab
  have hmp := U.measurePreserving
  rw [← hmp.integral_comp U.toMeasurableEquiv.measurableEmbedding
    (fun y : E ↦ K (b - y) * g y)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have h1 : ‖b - U y‖ = ‖a - y‖ := by
    rw [← hUa, ← map_sub, U.norm_map]
  have h2 : ‖U y‖ = ‖y‖ := U.norm_map y
  rw [hK _ _ h1, hg _ _ h2]

/-- If `η` is radial, then `besselInvTest β η` is radial (and hence even). -/
theorem besselInvTest_radial_of_radial {β : ℝ} {η : E → ℝ}
    (hη : ∀ a b : E, ‖a‖ = ‖b‖ → η a = η b) :
    ∀ a b : E, ‖a‖ = ‖b‖ → besselInvTest β η a = besselInvTest β η b := by
  have hΔ : ∀ a b : E, ‖a‖ = ‖b‖ → Δ η a = Δ η b := fun a b hab ↦ by
    obtain ⟨U, hUa⟩ := exists_linearIsometryEquiv_map_eq hab
    have hcomp : η ∘ U = η := funext fun y ↦ hη _ _ (U.norm_map y)
    have h := congrFun (laplacian_comp_linearIsometryEquiv_right U η) a
    rw [hcomp, Function.comp_apply, hUa] at h
    exact h
  exact radial_convolution_of_radial (fun _ _ h ↦ besselKernel_radial (2 - β) h)
    (fun a b hab ↦ by rw [hη a b hab, hΔ a b hab])

/-- Translation formula for `besselInvTest` on a reflected translate `y ↦ η (x - y)` of an even
function `η`. -/
theorem besselInvTest_translate {β : ℝ} {η : E → ℝ} (heven : ∀ w : E, η (-w) = η w) (x z : E) :
    besselInvTest β (fun y ↦ η (x - y)) z = besselInvTest β η (x - z) := by
  have hΔeven : ∀ u : E, Δ η (-u) = Δ η u := fun u ↦ by
    have hneg : (fun w : E ↦ η ((-1 : ℝ) • w)) = η := funext fun w ↦ by
      rw [neg_one_smul]; exact heven w
    have h := congrFun (laplacian_comp_smul_right (-1 : ℝ) η) u
    rw [hneg] at h
    simpa only [neg_one_sq, one_smul, neg_one_smul] using h.symm
  have hΔ : ∀ y : E, Δ (fun w : E ↦ η (x - w)) y = Δ η (x - y) := fun y ↦ by
    have hfun : (fun w : E ↦ η (x - w)) = fun w ↦ η (w + (-x)) := by
      ext w; rw [← heven (x - w)]; congr 1; abel
    rw [hfun, laplacian_comp_add_right η (-x)]
    dsimp only
    rw [show y + (-x) = -(x - y) by abel, hΔeven (x - y)]
  rw [besselInvTest_def, besselPotentialOp_def, besselInvTest_def, besselPotentialOp_def]
  rw [← integral_sub_left_eq_self
    (fun y : E ↦ besselKernel (2 - β) (z - y) * (η (x - y) - Δ (fun w ↦ η (x - w)) y)) volume x]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  rw [hΔ (x - w), sub_sub_cancel, show z - (x - w) = -((x - z) - w) by abel, besselKernel_neg]

end SemigroupAndResolvent

end KrylovBessel

end ProbabilityTheory
