module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannApproxSol
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannEntropyTools
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannTensorWeak
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannWeakTools

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Elementary Renormalization Inequalities, Weak-Strong Convergence, and Mild Calculus

Elementary renormalization inequalities for the DiPerna–Lions logarithmic renormalizer
`boltzmannGamma` and rational cutoff `dipernaLionsCutoff`, the pointwise gain domination
inequality, uniform $L \log L$ and $H$-functional lower bounds from Galilean second-moment
confinement, weak-strong $L^1$ product convergence lemmas, velocity-ball and tail estimates for
the Boltzmann angular cross-section, and 1D absolutely continuous product, integrating-factor,
and logarithmic chain-rule identities along mild characteristics.

## Main declarations

- Renormalizers & entropy bounds: `MeasureTheory.boltzmannGamma`,
  `MeasureTheory.boltzmannGamma_apply`, `MeasureTheory.boltzmannGamma_zero_right`,
  `MeasureTheory.boltzmannGamma_nonneg`, `MeasureTheory.boltzmannGamma_le_self`,
  `MeasureTheory.log_one_add_ge_sub_half_sq`, `MeasureTheory.sub_boltzmannGamma_le_half_mul_sq`,
  `MeasureTheory.sub_dipernaLionsCutoff_nonneg`, `MeasureTheory.sub_dipernaLionsCutoff_le_mul_sq`,
  `MeasureTheory.dipernaLionsCutoff_nonneg`, `MeasureTheory.dipernaLionsCutoff_le_inv`,
  `MeasureTheory.div_one_add_mul_le_min_add_dissip`,
  `MeasureTheory.integrable_mul_abs_log_and_bound`,
  `MeasureTheory.phaseBoltzmannHFunctional_ge_neg`.
- Weak-strong product convergence:
  `MeasureTheory.tendsto_integral_mul_of_tendstoWeakL1_of_ae_bdd`,
  `MeasureTheory.tendsto_integral_mul_of_tendstoWeakL1_of_strongL1`.
- Kernel ball and tail bounds: `MeasureTheory.boltzmann_angular_cobounded_ball`,
  `MeasureTheory.boltzmann_angular_global_ball_bound`,
  `MeasureTheory.tendsto_integral_angular_high_tail`,
  `MeasureTheory.tendsto_integral_angular_sub_trunc`.
- 1D mild calculus: `MeasureTheory.sq_sub_sq_of_eq_add_integral`,
  `MeasureTheory.integral_mul_of_eq_add_integral`, `MeasureTheory.exp_neg_integral_mild_eq`,
  `MeasureTheory.boltzmannGamma_mild_eq`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ContDiff

namespace MeasureTheory

/-! ### Section 1: Elementary Renormalization and Entropy Inequalities -/

section ElementaryInequalities

/-- DiPerna–Lions logarithmic renormalizer $\Gamma_\delta(s) = \delta^{-1} \log(1 + \delta s)$. -/
noncomputable def boltzmannGamma (δ s : ℝ) : ℝ := δ⁻¹ * Real.log (1 + δ * s)

/-- Unfolding identity $\Gamma_\delta(s) = \delta^{-1} \log(1 + \delta s)$. -/
lemma boltzmannGamma_apply (δ s : ℝ) :
    boltzmannGamma δ s = δ⁻¹ * Real.log (1 + δ * s) := rfl

/-- Vanishing $\Gamma_\delta(0) = 0$ of the logarithmic renormalizer at zero. -/
@[simp] lemma boltzmannGamma_zero_right (δ : ℝ) : boltzmannGamma δ 0 = 0 := by
  simp [boltzmannGamma_apply]

/-- Nonnegativity $\Gamma_\delta(s) \ge 0$ for $\delta > 0$ and $s \ge 0$. -/
lemma boltzmannGamma_nonneg {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) :
    0 ≤ boltzmannGamma δ s :=
  mul_nonneg (inv_nonneg.mpr hδ.le) (Real.log_nonneg (by nlinarith))

/-- Upper bound $\Gamma_\delta(s) \le s$ for $\delta > 0$ and $s \ge 0$. -/
lemma boltzmannGamma_le_self {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) :
    boltzmannGamma δ s ≤ s := by
  rw [boltzmannGamma_apply, inv_mul_le_iff₀ hδ]
  have h1 := Real.log_le_sub_one_of_pos (by nlinarith : 0 < 1 + δ * s)
  linarith

/-- Elementary lower bound $\log(1 + u) \ge u - u^2 / 2$ for $u \ge 0$. -/
lemma log_one_add_ge_sub_half_sq {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / 2
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ((ContinuousOn.log (continuousOn_const.add continuousOn_id)
        (fun t ht ↦ by dsimp only [Pi.add_apply, id_eq]; linarith [Set.mem_Ici.mp ht])).sub
        continuousOn_id).add ((continuousOn_id.pow 2).div_const 2)
    · intro t ht
      have ht0 : (0 : ℝ) < t := by simpa [interior_Ici] using ht
      have hpos : 0 < 1 + t := by linarith
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa [one_div] using ((hasDerivAt_id t).const_add 1).log hpos.ne'
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      exact ((h1.sub (hasDerivAt_id t)).add h2).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : (0 : ℝ) < t := by simpa [interior_Ici] using ht
      have hpos : 0 < 1 + t := by linarith
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa [one_div] using ((hasDerivAt_id t).const_add 1).log hpos.ne'
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have hder : HasDerivAt g (1 / (1 + t) - 1 + t) t := (h1.sub (hasDerivAt_id t)).add h2
      rw [hder.deriv]
      have hrew : 1 / (1 + t) - 1 + t = t ^ 2 / (1 + t) := by field_simp; ring
      rw [hrew]; positivity
  have hle := hg_mono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp only [g] at hle
  simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at hle
  linarith

/-- Quadratic approximation error $s - \Gamma_\delta(s) \le (\delta / 2) s^2$ for $\delta > 0$
and $s \ge 0$. -/
lemma sub_boltzmannGamma_le_half_mul_sq {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) :
    s - boltzmannGamma δ s ≤ (δ / 2) * s ^ 2 := by
  have h1 := log_one_add_ge_sub_half_sq (mul_nonneg hδ.le hs)
  rw [boltzmannGamma_apply]
  have h2 : δ⁻¹ * (δ * s - (δ * s) ^ 2 / 2) ≤ δ⁻¹ * Real.log (1 + δ * s) :=
    mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ.le)
  have h3 : δ⁻¹ * (δ * s - (δ * s) ^ 2 / 2) = s - (δ / 2) * s ^ 2 := by field_simp
  linarith

/-- Nonnegativity of the cutoff defect $s - \beta_\delta(s) \ge 0$ for $\delta > 0$ and
$s \ge 0$. -/
lemma sub_dipernaLionsCutoff_nonneg {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) :
    0 ≤ s - dipernaLionsCutoff δ s := by
  rw [dipernaLionsCutoff_apply]
  have hpos : 0 < 1 + δ * s := by nlinarith
  have hle : s / (1 + δ * s) ≤ s := by
    rw [div_le_iff₀ hpos]; nlinarith [mul_nonneg hδ.le hs]
  linarith

/-- Quadratic cutoff error $s - \beta_\delta(s) \le \delta s^2$ for $\delta > 0$ and $s \ge 0$. -/
lemma sub_dipernaLionsCutoff_le_mul_sq {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) :
    s - dipernaLionsCutoff δ s ≤ δ * s ^ 2 := by
  rw [dipernaLionsCutoff_apply]
  have hpos : 0 < 1 + δ * s := by nlinarith
  have hrew : s - s / (1 + δ * s) = δ * s ^ 2 / (1 + δ * s) := by field_simp; ring
  rw [hrew, div_le_iff₀ hpos]
  nlinarith [mul_nonneg hδ.le (sq_nonneg s), mul_nonneg hδ.le hs]

/-- Nonnegativity $\beta_\delta(s) \ge 0$ for $\delta > 0$ and $s \ge 0$. -/
lemma dipernaLionsCutoff_nonneg {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) :
    0 ≤ dipernaLionsCutoff δ s :=
  div_nonneg hs (by nlinarith)

/-- Uniform upper bound $\beta_\delta(s) \le \delta^{-1}$ for $\delta > 0$ and $s \ge 0$. -/
lemma dipernaLionsCutoff_le_inv {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) :
    dipernaLionsCutoff δ s ≤ δ⁻¹ := by
  rw [dipernaLionsCutoff_apply, div_le_iff₀ (by nlinarith : 0 < 1 + δ * s)]
  have h1 : δ⁻¹ * (1 + δ * s) = δ⁻¹ + s := by field_simp
  rw [h1]; linarith [inv_pos.mpr hδ]

/-- Pointwise DiPerna–Lions gain domination inequality:
$\frac{a}{1 + \delta b} \le \min\bigl(a, \frac{K}{\delta} c\bigr) +
\frac{1}{\log K} (a - b c) \log\frac{a}{b c}$ for $a, b, c > 0$, $K > 1$, $\delta > 0$. -/
lemma div_one_add_mul_le_min_add_dissip {a b c K δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hK : 1 < K) (hδ : 0 < δ) :
    a / (1 + δ * b) ≤
      min a ((K / δ) * c) + (Real.log K)⁻¹ * ((a - b * c) * Real.log (a / (b * c))) := by
  have hden : 0 < 1 + δ * b := by positivity
  have hlogK : 0 < Real.log K := Real.log_pos hK
  have hbc : 0 < b * c := mul_pos hb hc
  have hδb : 0 < δ * b := mul_pos hδ hb
  have hdiss_nn : 0 ≤ (a - b * c) * Real.log (a / (b * c)) := by
    rcases le_total a (b * c) with hle | hge
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (Real.log_nonpos (div_pos ha hbc).le ((div_le_one hbc).mpr hle))
    · exact mul_nonneg (sub_nonneg.mpr hge)
        (Real.log_nonneg ((one_le_div hbc).mpr hge))
  rcases le_or_gt a (K * (b * c)) with hle | hgt
  · have h1 : a / (1 + δ * b) ≤ a := by rw [div_le_iff₀ hden]; nlinarith
    have h2 : a / (1 + δ * b) ≤ (K / δ) * c := by
      rw [div_le_iff₀ hden]
      have h3 : (K / δ) * c * (1 + δ * b) = (K / δ) * c + K * (b * c) := by field_simp
      rw [h3]; linarith [show 0 < (K / δ) * c by positivity]
    have hmin : a / (1 + δ * b) ≤ min a ((K / δ) * c) := le_min h1 h2
    have h3 : 0 ≤ (Real.log K)⁻¹ * ((a - b * c) * Real.log (a / (b * c))) :=
      mul_nonneg (inv_nonneg.mpr hlogK.le) hdiss_nn
    linarith
  · have hbc_lt : b * c < a := lt_of_le_of_lt (by nlinarith) hgt
    have hsub_pos : 0 < a - b * c := sub_pos.mpr hbc_lt
    have hlog_ge : Real.log K ≤ Real.log (a / (b * c)) :=
      Real.log_le_log (by linarith) ((le_div_iff₀ hbc).mpr hgt.le)
    have hterm1 : (a - b * c) / (1 + δ * b) ≤
        (Real.log K)⁻¹ * ((a - b * c) * Real.log (a / (b * c))) := by
      have h1 : (a - b * c) / (1 + δ * b) ≤ a - b * c := by
        rw [div_le_iff₀ hden]; nlinarith
      have h2 : a - b * c ≤ (Real.log K)⁻¹ * ((a - b * c) * Real.log (a / (b * c))) := by
        rw [← mul_assoc, mul_comm (Real.log K)⁻¹, mul_assoc,
          le_mul_iff_one_le_right hsub_pos, inv_mul_eq_div, one_le_div hlogK]
        exact hlog_ge
      exact h1.trans h2
    have hterm2 : (b * c) / (1 + δ * b) ≤ min a ((K / δ) * c) := by
      refine le_min ?_ ?_
      · have : (b * c) / (1 + δ * b) ≤ b * c := by rw [div_le_iff₀ hden]; nlinarith
        linarith
      · rw [div_le_iff₀ hden]
        have h3 : (K / δ) * c * (1 + δ * b) = (K / δ) * c + K * (b * c) := by field_simp
        rw [h3]; nlinarith [show 0 < (K / δ) * c by positivity]
    have hsplit : a / (1 + δ * b) = (a - b * c) / (1 + δ * b) + (b * c) / (1 + δ * b) := by
      rw [← add_div, sub_add_cancel]
    linarith

/-- Uniform $L \log L$ bound from $H$-functional upper bound and Galilean second-moment bound. -/
theorem integrable_mul_abs_log_and_bound {d : ℕ} {t C₀ H₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ x v, 0 ≤ f x v)
    (hmom_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f p.1 p.2) volume)
    (hmom_le : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f p.1 p.2) ≤ C₀)
    (hH_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f p.1 p.2 * Real.log (f p.1 p.2)) volume)
    (hH_le : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      f p.1 p.2 * Real.log (f p.1 p.2)) ≤ H₀) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f p.1 p.2 * |Real.log (f p.1 p.2)|) volume ∧
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      f p.1 p.2 * |Real.log (f p.1 p.2)|) ≤
      H₀ + 2 * C₀ + 4 * Real.exp (-1) * (4 * Real.pi) ^ d := by
  let E := EuclideanSpace ℝ (Fin d)
  let r : E × E → ℝ := fun p ↦ ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2
  have hgauss_int : Integrable (fun p : E × E ↦ Real.exp (-(1 / 4 : ℝ) * r p)) volume ∧
      (∫ p : E × E, Real.exp (-(1 / 4 : ℝ) * r p)) = (4 * Real.pi) ^ d := by
    have h1d : Integrable (fun v : E ↦ Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)) volume :=
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := E) (b := ((1 / 4 : ℝ) : ℂ)) (by norm_num) 0 0).norm.congr
        (Eventually.of_forall fun v ↦ by
          dsimp only; rw [zero_mul, add_zero, Complex.norm_exp]; congr 1
          have hre : (-((1 / 4 : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2) =
              ((-(1 / 4 : ℝ) * ‖v‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [hre, Complex.ofReal_re])
    have hprod_int : Integrable (fun p : E × E ↦ Real.exp (-(1 / 4 : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))
        volume := by
      rw [Measure.volume_eq_prod]
      exact (h1d.mul_prod h1d).congr (Eventually.of_forall fun p ↦ by
        dsimp only; rw [← Real.exp_add]; congr 1; ring)
    have hprod_val : (∫ p : E × E, Real.exp (-(1 / 4 : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))) =
        (4 * Real.pi) ^ d := by
      rw [Measure.volume_eq_prod]
      have heq : (fun p : E × E ↦ Real.exp (-(1 / 4 : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))) =
          fun p : E × E ↦ Real.exp (-(1 / 4 : ℝ) * ‖p.1‖ ^ 2) *
            Real.exp (-(1 / 4 : ℝ) * ‖p.2‖ ^ 2) := by
        ext p; rw [← Real.exp_add]; congr 1; ring
      rw [heq, integral_prod_mul (f := fun v : E ↦ Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2))
          (g := fun v : E ↦ Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)),
        GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 4),
        finrank_euclideanSpace, Fintype.card_fin, ← Real.rpow_add (by positivity), add_halves,
        Real.rpow_natCast]
      congr 1; ring
    refine ⟨?_, ?_⟩
    · rw [← integrable_phaseShear_iff t (fun p : E × E ↦ Real.exp (-(1 / 4 : ℝ) * r p))]
      simpa [r] using hprod_int
    · rw [← integral_phaseShear_eq t (fun p : E × E ↦ Real.exp (-(1 / 4 : ℝ) * r p))]
      simpa [r] using hprod_val
  have hpt_neg : ∀ p : E × E,
      f p.1 p.2 * |Real.log (f p.1 p.2)| ≤
        f p.1 p.2 * Real.log (f p.1 p.2) +
          2 * ((1 + r p) * f p.1 p.2) +
          4 * Real.exp (-1) * Real.exp (-(1 / 4 : ℝ) * r p) := by
    intro p
    set s := f p.1 p.2
    have hs : 0 ≤ s := hf_nn p.1 p.2
    have hr : 0 ≤ r p := by dsimp only [r]; positivity
    rcases le_or_gt 1 s with hs1 | hs1
    · rw [abs_of_nonneg (Real.log_nonneg hs1)]
      have h1 : 0 ≤ 2 * ((1 + r p) * s) := by positivity
      have h2 : 0 ≤ 4 * Real.exp (-1) * Real.exp (-(1 / 4 : ℝ) * r p) := by positivity
      linarith
    · rcases eq_or_lt_of_le hs with hs0 | hs_pos
      · rw [← hs0]; simp only [zero_mul, mul_zero, add_zero]
        positivity
      · rw [abs_of_neg (Real.log_neg hs_pos hs1)]
        have hneg_le : -(s * Real.log s) ≤ (1 + r p) * s +
            2 * Real.exp (-1) * Real.exp (-(1 / 4 : ℝ) * r p) := by
          rcases le_or_gt (Real.exp (-(1 / 2 : ℝ) * r p)) s with hge | hlt
          · have hlog : -(1 / 2 : ℝ) * r p ≤ Real.log s := by
              rw [← Real.log_exp (-(1 / 2 : ℝ) * r p)]
              exact Real.log_le_log (Real.exp_pos _) hge
            have h1 : -(s * Real.log s) ≤ (1 / 2 : ℝ) * r p * s := by nlinarith
            have h2 : 0 ≤ 2 * Real.exp (-1) * Real.exp (-(1 / 4 : ℝ) * r p) := by positivity
            nlinarith
          · have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
            have hlog_sq : Real.log s = 2 * Real.log (Real.sqrt s) := by
              rw [Real.log_sqrt hs]; ring
            have hinv : Real.sqrt s * (-Real.log (Real.sqrt s)) ≤ Real.exp (-1) := by
              have h1 := Real.log_le_sub_one_of_pos
                (div_pos (Real.exp_pos (-1)) hsqrt_pos)
              rw [Real.log_div (Real.exp_pos (-1)).ne' hsqrt_pos.ne', Real.log_exp] at h1
              have h2 : -Real.log (Real.sqrt s) ≤ Real.exp (-1) / Real.sqrt s := by linarith
              exact (le_div_iff₀ hsqrt_pos).mp h2 |> fun h ↦ by linarith
            have hsqrt_le : Real.sqrt s ≤ Real.exp (-(1 / 4 : ℝ) * r p) := by
              calc Real.sqrt s ≤ Real.sqrt (Real.exp (-(1 / 2 : ℝ) * r p)) :=
                    Real.sqrt_le_sqrt hlt.le
                _ = Real.exp (-(1 / 4 : ℝ) * r p) := by
                    rw [← Real.exp_half]; congr 1; ring
            have hprod : -(s * Real.log s) =
                2 * Real.sqrt s * (Real.sqrt s * (-Real.log (Real.sqrt s))) := by
              have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs
              rw [hlog_sq]; linear_combination 2 * Real.log (Real.sqrt s) * hsq
            have h3 : -(s * Real.log s) ≤ 2 * Real.exp (-(1 / 4 : ℝ) * r p) * Real.exp (-1) := by
              rw [hprod]
              calc 2 * Real.sqrt s * (Real.sqrt s * (-Real.log (Real.sqrt s)))
                  ≤ 2 * Real.sqrt s * Real.exp (-1) :=
                    mul_le_mul_of_nonneg_left hinv (by positivity)
                _ ≤ 2 * Real.exp (-(1 / 4 : ℝ) * r p) * Real.exp (-1) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) (Real.exp_pos _).le
            have h4 : 0 ≤ (1 + r p) * s := by positivity
            linarith
        linarith
  have hmom_eq_fn : (fun p : E × E ↦ (1 + r p) * f p.1 p.2) =
      fun p : E × E ↦ (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f p.1 p.2 := by
    ext p; dsimp only [r]; ring
  have hdom_int : Integrable (fun p : E × E ↦
      f p.1 p.2 * Real.log (f p.1 p.2) + 2 * ((1 + r p) * f p.1 p.2) +
        4 * Real.exp (-1) * Real.exp (-(1 / 4 : ℝ) * r p)) volume :=
    (hH_int.add ((hmom_eq_fn.symm ▸ hmom_int).const_mul 2)).add
      (hgauss_int.1.const_mul (4 * Real.exp (-1)))
  have habs_int : Integrable (fun p : E × E ↦ f p.1 p.2 * |Real.log (f p.1 p.2)|) volume :=
    hdom_int.mono' (hf_meas.mul (continuous_abs.measurable.comp
      (Real.measurable_log.comp hf_meas))).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hf_nn p.1 p.2) (abs_nonneg _))]
        exact hpt_neg p)
  refine ⟨habs_int, ?_⟩
  calc (∫ p : E × E, f p.1 p.2 * |Real.log (f p.1 p.2)|)
      ≤ ∫ p : E × E, (f p.1 p.2 * Real.log (f p.1 p.2) + 2 * ((1 + r p) * f p.1 p.2) +
          4 * Real.exp (-1) * Real.exp (-(1 / 4 : ℝ) * r p)) :=
        integral_mono habs_int hdom_int hpt_neg
    _ = (∫ p : E × E, f p.1 p.2 * Real.log (f p.1 p.2)) +
          2 * (∫ p : E × E, (1 + r p) * f p.1 p.2) +
          4 * Real.exp (-1) * (∫ p : E × E, Real.exp (-(1 / 4 : ℝ) * r p)) := by
        have h12 : Integrable (fun p : E × E ↦
            f p.1 p.2 * Real.log (f p.1 p.2) + 2 * ((1 + r p) * f p.1 p.2)) volume :=
          hH_int.add ((hmom_eq_fn.symm ▸ hmom_int).const_mul 2)
        have h3 : Integrable (fun p : E × E ↦
            4 * Real.exp (-1) * Real.exp (-(1 / 4 : ℝ) * r p)) volume :=
          hgauss_int.1.const_mul (4 * Real.exp (-1))
        rw [integral_add h12 h3, integral_add hH_int ((hmom_eq_fn.symm ▸ hmom_int).const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ H₀ + 2 * C₀ + 4 * Real.exp (-1) * (4 * Real.pi) ^ d := by
        rw [hgauss_int.2, hmom_eq_fn]; linarith

/-- Uniform lower bound on the Boltzmann $H$-functional from Galilean second-moment confinement. -/
lemma phaseBoltzmannHFunctional_ge_neg {d : ℕ} {t C₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ x v, 0 ≤ f x v)
    (hmom_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f p.1 p.2) volume)
    (hmom_le : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f p.1 p.2) ≤ C₀)
    (hH_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f p.1 p.2 * Real.log (f p.1 p.2)) volume) :
    -(C₀ + 2 * Real.exp (-1) * (4 * Real.pi) ^ d) ≤ phaseBoltzmannHFunctional f := by
  have h := (integrable_mul_abs_log_and_bound hf_meas hf_nn hmom_int hmom_le hH_int le_rfl).2
  have hle : -(∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      f p.1 p.2 * Real.log (f p.1 p.2)) ≤
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        f p.1 p.2 * |Real.log (f p.1 p.2)| := by
    rw [← integral_neg]
    exact integral_mono hH_int.neg
      (integrable_mul_abs_log_and_bound hf_meas hf_nn hmom_int hmom_le hH_int le_rfl).1
      fun p ↦ by
        have h1 : -Real.log (f p.1 p.2) ≤ |Real.log (f p.1 p.2)| := neg_le_abs _
        have h2 := mul_le_mul_of_nonneg_left h1 (hf_nn p.1 p.2)
        linarith
  rw [phaseBoltzmannHFunctional_def]
  linarith

end ElementaryInequalities

/-! ### Section 2: Weak-Strong Product Convergence Lemmas -/

section WeakStrongConvergence

/-- On a finite measure space, a weakly-$L^1$-convergent uniformly equi-integrable sequence paired
with a uniformly bounded a.e.-convergent sequence converges in integral. -/
theorem tendsto_integral_mul_of_tendstoWeakL1_of_ae_bdd {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    {u : ℕ → α → ℝ} {f : α → ℝ} {g : ℕ → α → ℝ} {gLim : α → ℝ} {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hw : TendstoWeakL1 μ u f)
    (hu_L1 : ∀ n, ∫ x, |u n x| ∂μ ≤ C)
    (hu_equi : UnifEquiIntegrable μ u)
    (hg_meas : ∀ n, Measurable (g n)) (hgLim_meas : Measurable gLim)
    (hg_bdd : ∀ n x, |g n x| ≤ M) (hgLim_bdd : ∀ x, |gLim x| ≤ M)
    (hg_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (gLim x))) :
    Tendsto (fun n ↦ ∫ x, u n x * g n x ∂μ) atTop (𝓝 (∫ x, f x * gLim x ∂μ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M' : ℝ := M + 1
  let C' : ℝ := C + 1
  have hM' : 0 < M' := by linarith
  have hC' : 0 < C' := by linarith
  let η : ℝ := ε / (4 * C')
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδu⟩ := hu_equi (ε / (8 * M')) (by positivity)
  let A : ℕ → Set α := fun n ↦ {x | η < |g n x - gLim x|}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hg_meas n).sub hgLim_meas))
  have hμA_lim : Tendsto (fun n ↦ (μ (A n)).toReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ∫ x, (A n).indicator (fun _ ↦ (1 : ℝ)) x ∂μ) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : α, (0 : ℝ) ∂μ := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ aestronglyMeasurable_const.indicator (hA_meas n)) (integrable_const 1)
        (fun n ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ A n <;> simp [hx]) ?_
      refine hg_ae.mono fun x hx ↦ ?_
      have hev : ∀ᶠ n in atTop, |g n x - gLim x| < η := by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx η hη
        exact eventually_atTop.mpr ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩
      refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
      have hnot : x ∉ A n := not_lt.mpr hn.le
      simp [hnot]
    refine h1.congr fun n ↦ ?_
    rw [integral_indicator (hA_meas n), setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have hμA_ev : ∀ᶠ n in atTop, μ (A n) ≤ ENNReal.ofReal δ := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hμA_lim δ hδ
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (A n))]
    exact ENNReal.ofReal_le_ofReal h.le
  have hweak := hw.2.2 gLim hgLim_meas.aestronglyMeasurable
    ⟨M, Eventually.of_forall hgLim_bdd⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hμA_ev
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hweak (ε / 4) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hint_gn : Integrable (fun x ↦ u n x * g n x) μ :=
    ((hw.1 n).norm.const_mul M).mono' ((hw.1 n).aestronglyMeasurable.mul
      (hg_meas n).aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hg_bdd n x) (abs_nonneg _))
  have hint_gL : Integrable (fun x ↦ u n x * gLim x) μ :=
    ((hw.1 n).norm.const_mul M).mono' ((hw.1 n).aestronglyMeasurable.mul
      hgLim_meas.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hgLim_bdd x) (abs_nonneg _))
  have hdiff_int : Integrable (fun x ↦ u n x * (g n x - gLim x)) μ :=
    (hint_gn.sub hint_gL).congr (Eventually.of_forall fun x ↦ by
      dsimp only [Pi.sub_apply]; ring)
  have hsplit : (∫ x, u n x * g n x ∂μ) - ∫ x, f x * gLim x ∂μ =
      (∫ x, u n x * (g n x - gLim x) ∂μ) +
        ((∫ x, u n x * gLim x ∂μ) - ∫ x, f x * gLim x ∂μ) := by
    have h1 : (∫ x, u n x * (g n x - gLim x) ∂μ) =
        (∫ x, u n x * g n x ∂μ) - ∫ x, u n x * gLim x ∂μ := by
      rw [← integral_sub hint_gn hint_gL]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    linarith
  rw [Real.dist_eq, hsplit]
  have hterm1 : |∫ x, u n x * (g n x - gLim x) ∂μ| ≤ ε / 2 := by
    calc |∫ x, u n x * (g n x - gLim x) ∂μ|
        ≤ ∫ x, |u n x * (g n x - gLim x)| ∂μ := abs_integral_le_integral_abs
      _ = (∫ x in A n, |u n x * (g n x - gLim x)| ∂μ) +
            ∫ x in (A n)ᶜ, |u n x * (g n x - gLim x)| ∂μ :=
          (integral_add_compl (hA_meas n) hdiff_int.abs).symm
      _ ≤ (∫ x in A n, 2 * M' * |u n x| ∂μ) + ∫ x in (A n)ᶜ, η * |u n x| ∂μ := by
          refine add_le_add ?_ ?_
          · refine setIntegral_mono_on hdiff_int.abs.integrableOn
              ((hw.1 n).abs.const_mul (2 * M')).integrableOn (hA_meas n) fun x _ ↦ ?_
            rw [abs_mul, mul_comm (2 * M')]
            have hgb : |g n x - gLim x| ≤ 2 * M' := (abs_sub _ _).trans (by
              have h1 := hg_bdd n x; have h2 := hgLim_bdd x; have h3 : M ≤ M' := (lt_add_one M).le
              linarith)
            exact mul_le_mul_of_nonneg_left hgb (abs_nonneg _)
          · refine setIntegral_mono_on hdiff_int.abs.integrableOn
              ((hw.1 n).abs.const_mul η).integrableOn (hA_meas n).compl fun x hx ↦ ?_
            rw [abs_mul, mul_comm η]
            exact mul_le_mul_of_nonneg_left (not_lt.mp hx) (abs_nonneg _)
      _ = 2 * M' * (∫ x in A n, |u n x| ∂μ) + η * ∫ x in (A n)ᶜ, |u n x| ∂μ := by
          rw [integral_const_mul, integral_const_mul]
      _ ≤ 2 * M' * (ε / (8 * M')) + η * C' := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left (hδu n (A n) (hA_meas n) (hN₁ n hn1)) (by positivity))
            (mul_le_mul_of_nonneg_left ?_ hη.le)
          exact ((setIntegral_le_integral (hw.1 n).abs
            (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans (hu_L1 n)).trans (lt_add_one C).le
      _ = ε / 2 := by dsimp only [η]; field_simp; ring
  have hterm2 : |(∫ x, u n x * gLim x ∂μ) - ∫ x, f x * gLim x ∂μ| < ε / 4 := by
    simpa [Real.dist_eq] using hN₂ n hn2
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- A uniformly bounded weakly-$L^1$-convergent sequence paired with a strongly-$L^1$-convergent
sequence converges in integral (on any measure space). -/
theorem tendsto_integral_mul_of_tendstoWeakL1_of_strongL1 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : ℕ → α → ℝ} {f : α → ℝ} {L : ℕ → α → ℝ} {LLim : α → ℝ} {M : ℝ}
    (hM : 0 ≤ M)
    (hw : TendstoWeakL1 μ u f)
    (hu_bdd : ∀ n x, |u n x| ≤ M) (hf_bdd : ∀ᵐ x ∂μ, |f x| ≤ M)
    (hL_int : ∀ n, Integrable (L n) μ) (hLLim_int : Integrable LLim μ)
    (hL_strong : Tendsto (fun n ↦ ∫ x, |L n x - LLim x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, u n x * L n x ∂μ) atTop (𝓝 (∫ x, f x * LLim x ∂μ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M' : ℝ := M + 1
  have hM' : 0 < M' := by linarith
  -- Tail truncation of `LLim`
  have htail_lim : Tendsto (fun K : ℕ ↦
      ∫ x, (if (K : ℝ) < |LLim x| then |LLim x| else 0) ∂μ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : α, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |LLim x|) ?_ hLLim_int.abs ?_ ?_
    · intro K
      let mL := hLLim_int.aestronglyMeasurable.mk LLim
      have hm_meas : Measurable mL :=
        hLLim_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
      have hm_abs : Measurable (fun x ↦ |mL x|) := continuous_abs.measurable.comp hm_meas
      refine ((hm_abs.indicator (s := {x | (K : ℝ) < |mL x|})
        (measurableSet_lt measurable_const hm_abs))).aestronglyMeasurable.congr ?_
      filter_upwards [hLLim_int.aestronglyMeasurable.ae_eq_mk] with x hx
      change LLim x = mL x at hx
      simp [Set.indicator, hx]
    · intro K
      refine Eventually.of_forall fun x ↦ ?_
      by_cases h : (K : ℝ) < |LLim x| <;> simp [h, abs_nonneg]
    · refine Eventually.of_forall fun x ↦ ?_
      obtain ⟨K₀, hK₀⟩ := exists_nat_ge |LLim x|
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K₀, fun K hK ↦ ?_⟩)
      have hnot : ¬((K : ℝ) < |LLim x|) := not_lt.mpr (hK₀.trans (Nat.cast_le.mpr hK))
      simp [hnot]
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / (8 * M')) (by positivity)
  have hK_tail : ∫ x, (if (K : ℝ) < |LLim x| then |LLim x| else 0) ∂μ < ε / (8 * M') := by
    have h := hK K le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦ by
      by_cases hx : (K : ℝ) < |LLim x| <;> simp [hx, abs_nonneg])] at h
  let gK : α → ℝ := fun x ↦ if |LLim x| ≤ (K : ℝ) then LLim x else 0
  have hgK_meas : AEStronglyMeasurable gK μ := by
    let mL := hLLim_int.aestronglyMeasurable.mk LLim
    have hm_meas : Measurable mL := hLLim_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hm_abs : Measurable (fun x ↦ |mL x|) := continuous_abs.measurable.comp hm_meas
    refine ((hm_meas.indicator (s := {x | |mL x| ≤ (K : ℝ)})
      (measurableSet_le hm_abs measurable_const))).aestronglyMeasurable.congr ?_
    filter_upwards [hLLim_int.aestronglyMeasurable.ae_eq_mk] with x hx
    change LLim x = mL x at hx
    simp [Set.indicator, gK, hx]
  have hgK_bdd : ∀ x, |gK x| ≤ (K : ℝ) := fun x ↦ by
    dsimp only [gK]; split_ifs with h
    · exact h
    · rw [abs_zero]; exact Nat.cast_nonneg K
  have hweakK := hw.2.2 gK hgK_meas ⟨(K : ℝ), Eventually.of_forall hgK_bdd⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hweakK (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hL_strong (ε / (4 * M')) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hi_uL : Integrable (fun x ↦ u n x * L n x) μ :=
    ((hL_int n).norm.const_mul M).mono'
      ((hw.1 n).aestronglyMeasurable.mul (hL_int n).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hu_bdd n x) (abs_nonneg _))
  have hi_uLLim : Integrable (fun x ↦ u n x * LLim x) μ :=
    (hLLim_int.norm.const_mul M).mono'
      ((hw.1 n).aestronglyMeasurable.mul hLLim_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hu_bdd n x) (abs_nonneg _))
  have hi_ugK : Integrable (fun x ↦ u n x * gK x) μ :=
    ((hw.1 n).norm.const_mul (K : ℝ)).mono'
      ((hw.1 n).aestronglyMeasurable.mul hgK_meas)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (K : ℝ)]
        exact mul_le_mul_of_nonneg_left (hgK_bdd x) (abs_nonneg _))
  have hi_fLLim : Integrable (fun x ↦ f x * LLim x) μ :=
    (hLLim_int.norm.const_mul M).mono'
      (hw.2.1.aestronglyMeasurable.mul hLLim_int.aestronglyMeasurable)
      (hf_bdd.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  have hi_fgK : Integrable (fun x ↦ f x * gK x) μ :=
    (hw.2.1.norm.const_mul (K : ℝ)).mono'
      (hw.2.1.aestronglyMeasurable.mul hgK_meas)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (K : ℝ)]
        exact mul_le_mul_of_nonneg_left (hgK_bdd x) (abs_nonneg _))
  have htail_int : Integrable (fun x ↦ if (K : ℝ) < |LLim x| then |LLim x| else 0) μ :=
    hLLim_int.abs.mono' (by
      let mL := hLLim_int.aestronglyMeasurable.mk LLim
      have hm_meas : Measurable mL :=
        hLLim_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
      have hm_abs : Measurable (fun x ↦ |mL x|) := continuous_abs.measurable.comp hm_meas
      refine ((hm_abs.indicator (s := {x | (K : ℝ) < |mL x|})
        (measurableSet_lt measurable_const hm_abs))).aestronglyMeasurable.congr ?_
      filter_upwards [hLLim_int.aestronglyMeasurable.ae_eq_mk] with x hx
      change LLim x = mL x at hx
      simp [Set.indicator, hx])
      (Eventually.of_forall fun x ↦ by
        by_cases h : (K : ℝ) < |LLim x| <;> simp [h, abs_nonneg])
  have hterm1 : |(∫ x, u n x * L n x ∂μ) - ∫ x, u n x * LLim x ∂μ| < ε / 4 := by
    rw [← integral_sub hi_uL hi_uLLim]
    calc |∫ x, (u n x * L n x - u n x * LLim x) ∂μ|
        ≤ ∫ x, |u n x * L n x - u n x * LLim x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, M' * |L n x - LLim x| ∂μ := by
          refine integral_mono (hi_uL.sub hi_uLLim).abs
            (((hL_int n).sub hLLim_int).abs.const_mul M') fun x ↦ ?_
          rw [← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_right ((hu_bdd n x).trans (lt_add_one M).le) (abs_nonneg _)
      _ = M' * ∫ x, |L n x - LLim x| ∂μ := integral_const_mul M' _
      _ < M' * (ε / (4 * M')) := by
          refine mul_lt_mul_of_pos_left ?_ hM'
          have h := hN₂ n hn2
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
      _ = ε / 4 := by field_simp
  have hterm2 : |(∫ x, u n x * LLim x ∂μ) - ∫ x, u n x * gK x ∂μ| < ε / 8 := by
    rw [← integral_sub hi_uLLim hi_ugK]
    calc |∫ x, (u n x * LLim x - u n x * gK x) ∂μ|
        ≤ ∫ x, |u n x * LLim x - u n x * gK x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, M' * (if (K : ℝ) < |LLim x| then |LLim x| else 0) ∂μ := by
          refine integral_mono (hi_uLLim.sub hi_ugK).abs (htail_int.const_mul M') fun x ↦ ?_
          dsimp only [gK]
          split_ifs with h1 h2
          · exfalso; linarith
          · simp
          · rw [mul_zero, sub_zero, abs_mul]
            exact mul_le_mul_of_nonneg_right ((hu_bdd n x).trans (lt_add_one M).le) (abs_nonneg _)
          · exfalso; linarith
      _ = M' * ∫ x, (if (K : ℝ) < |LLim x| then |LLim x| else 0) ∂μ := integral_const_mul M' _
      _ < M' * (ε / (8 * M')) := mul_lt_mul_of_pos_left hK_tail hM'
      _ = ε / 8 := by field_simp
  have hterm3 : |(∫ x, u n x * gK x ∂μ) - ∫ x, f x * gK x ∂μ| < ε / 4 := by
    simpa [Real.dist_eq] using hN₁ n hn1
  have hterm4 : |(∫ x, f x * gK x ∂μ) - ∫ x, f x * LLim x ∂μ| < ε / 8 := by
    rw [← integral_sub hi_fgK hi_fLLim]
    calc |∫ x, (f x * gK x - f x * LLim x) ∂μ|
        ≤ ∫ x, |f x * gK x - f x * LLim x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, M' * (if (K : ℝ) < |LLim x| then |LLim x| else 0) ∂μ := by
          refine integral_mono_ae (hi_fgK.sub hi_fLLim).abs (htail_int.const_mul M')
            (hf_bdd.mono fun x hx ↦ ?_)
          dsimp only [gK]
          split_ifs with h1 h2
          · exfalso; linarith
          · simp
          · rw [mul_zero, zero_sub, abs_neg, abs_mul]
            exact mul_le_mul_of_nonneg_right (hx.trans (lt_add_one M).le) (abs_nonneg _)
          · exfalso; linarith
      _ = M' * ∫ x, (if (K : ℝ) < |LLim x| then |LLim x| else 0) ∂μ := integral_const_mul M' _
      _ < M' * (ε / (8 * M')) := mul_lt_mul_of_pos_left hK_tail hM'
      _ = ε / 8 := by field_simp
  rw [Real.dist_eq]
  have htri : (∫ x, u n x * L n x ∂μ) - ∫ x, f x * LLim x ∂μ =
      ((∫ x, u n x * L n x ∂μ) - ∫ x, u n x * LLim x ∂μ) +
      ((∫ x, u n x * LLim x ∂μ) - ∫ x, u n x * gK x ∂μ) +
      ((∫ x, u n x * gK x ∂μ) - ∫ x, f x * gK x ∂μ) +
      ((∫ x, f x * gK x ∂μ) - ∫ x, f x * LLim x ∂μ) := by ring
  rw [htri]
  have h1 := abs_add_le
    (((∫ x, u n x * L n x ∂μ) - ∫ x, u n x * LLim x ∂μ) +
      ((∫ x, u n x * LLim x ∂μ) - ∫ x, u n x * gK x ∂μ) +
      ((∫ x, u n x * gK x ∂μ) - ∫ x, f x * gK x ∂μ))
    ((∫ x, f x * gK x ∂μ) - ∫ x, f x * LLim x ∂μ)
  have h2 := abs_add_le
    (((∫ x, u n x * L n x ∂μ) - ∫ x, u n x * LLim x ∂μ) +
      ((∫ x, u n x * LLim x ∂μ) - ∫ x, u n x * gK x ∂μ))
    ((∫ x, u n x * gK x ∂μ) - ∫ x, f x * gK x ∂μ)
  have h3 := abs_add_le
    ((∫ x, u n x * L n x ∂μ) - ∫ x, u n x * LLim x ∂μ)
    ((∫ x, u n x * LLim x ∂μ) - ∫ x, u n x * gK x ∂μ)
  linarith

end WeakStrongConvergence

/-! ### Section 3: Collision Kernel Ball and Tail Bounds -/

section KernelTailBounds

/-- Cobounded smallness of the velocity-ball integral $\int_{B_R} A(v - v_*)\,dv$ relative to
$1 + \|v_*\|^2$. -/
lemma boltzmann_angular_cobounded_ball {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ RStar : ℝ, 0 ≤ RStar ∧ ∀ vStar : EuclideanSpace ℝ (Fin d), RStar < ‖vStar‖ →
      (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        boltzmannAngularIntegral B (v - vStar)) ≤ ε * (1 + ‖vStar‖ ^ 2) := by
  have hlim := hB.tendsto_angularIntegral_cobounded R hR
  have hmem : Metric.ball (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hε
  have hev := hlim.eventually hmem
  have hbd : Bornology.IsBounded ({z : EuclideanSpace ℝ (Fin d) |
      (1 + ‖z‖ ^ 2)⁻¹ * ∫ w in Metric.closedBall z R, boltzmannAngularIntegral B w ∈
        Metric.ball 0 ε})ᶜ := Bornology.isBounded_compl_iff.mpr hev
  obtain ⟨R₀, hR₀⟩ := hbd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  refine ⟨max R₀ 0, le_max_right _ _, fun vStar hvStar ↦ ?_⟩
  have hneg_mem : (-vStar) ∈ {z : EuclideanSpace ℝ (Fin d) |
      (1 + ‖z‖ ^ 2)⁻¹ * ∫ w in Metric.closedBall z R, boltzmannAngularIntegral B w ∈
        Metric.ball 0 ε} := by
    by_contra hnot
    have h1 := hR₀ hnot
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg] at h1
    linarith [le_max_left R₀ 0]
  have hball_eq : (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      boltzmannAngularIntegral B (v - vStar)) =
      ∫ w in Metric.closedBall (-vStar) R, boltzmannAngularIntegral B w := by
    have hmp := measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d))) vStar
    have hpre : (fun v ↦ v - vStar) ⁻¹' Metric.closedBall (-vStar) R =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      ext v; simp [Metric.mem_closedBall, dist_eq_norm]
    have hres := hmp.restrict_preimage_emb (measurableEmbedding_subRight vStar)
      (Metric.closedBall (-vStar) R)
    rw [hpre] at hres
    exact hres.integral_comp (measurableEmbedding_subRight vStar) (boltzmannAngularIntegral B)
  rw [hball_eq]
  change (1 + ‖-vStar‖ ^ 2)⁻¹ * ∫ w in Metric.closedBall (-vStar) R,
      boltzmannAngularIntegral B w ∈ Metric.ball 0 ε at hneg_mem
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero, norm_neg] at hneg_mem
  have hnn : 0 ≤ ∫ w in Metric.closedBall (-vStar) R, boltzmannAngularIntegral B w :=
    setIntegral_nonneg measurableSet_closedBall fun w _ ↦ hB.angularIntegral_nonneg w
  have hpos : 0 < 1 + ‖vStar‖ ^ 2 := by positivity
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le) hnn), inv_mul_lt_iff₀ hpos] at hneg_mem
  linarith

/-- Global subquadratic bound on the velocity-ball integral $\int_{B_R} A(v - v_*)\,dv$. -/
lemma boltzmann_angular_global_ball_bound {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ vStar : EuclideanSpace ℝ (Fin d),
      (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        boltzmannAngularIntegral B (v - vStar)) ≤ C * (1 + ‖vStar‖ ^ 2) := by
  obtain ⟨RStar, hRS_nn, hRS⟩ := boltzmann_angular_cobounded_ball hB hR zero_lt_one
  let C_loc : ℝ := ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + RStar),
    boltzmannAngularIntegral B z
  have hC_loc_nn : 0 ≤ C_loc :=
    setIntegral_nonneg measurableSet_closedBall fun z _ ↦ hB.angularIntegral_nonneg z
  refine ⟨max 1 C_loc, le_trans zero_le_one (le_max_left _ _), fun vStar ↦ ?_⟩
  rcases lt_or_ge RStar ‖vStar‖ with hgt | hle
  · calc (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            boltzmannAngularIntegral B (v - vStar))
        ≤ 1 * (1 + ‖vStar‖ ^ 2) := hRS vStar hgt
      _ ≤ max 1 C_loc * (1 + ‖vStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hball_eq : (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        boltzmannAngularIntegral B (v - vStar)) =
        ∫ w in Metric.closedBall (-vStar) R, boltzmannAngularIntegral B w := by
      have hmp := measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d))) vStar
      have hpre : (fun v ↦ v - vStar) ⁻¹' Metric.closedBall (-vStar) R =
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
        ext v; simp [Metric.mem_closedBall, dist_eq_norm]
      have hres := hmp.restrict_preimage_emb (measurableEmbedding_subRight vStar)
        (Metric.closedBall (-vStar) R)
      rw [hpre] at hres
      exact hres.integral_comp (measurableEmbedding_subRight vStar) (boltzmannAngularIntegral B)
    have hsub : Metric.closedBall (-vStar) R ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + RStar) := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
      have h1 : ‖w - 0‖ = ‖(w - (-vStar)) + (-vStar)‖ := by simp
      rw [h1]
      calc ‖(w - (-vStar)) + (-vStar)‖ ≤ ‖w - (-vStar)‖ + ‖-vStar‖ := norm_add_le _ _
        _ ≤ R + RStar := by rw [norm_neg]; linarith
    have hint : IntegrableOn (boltzmannAngularIntegral B)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + RStar)) volume :=
      hB.locallyIntegrable_angularIntegral.integrableOn_isCompact (isCompact_closedBall _ _)
    rw [hball_eq]
    calc (∫ w in Metric.closedBall (-vStar) R, boltzmannAngularIntegral B w)
        ≤ C_loc := setIntegral_mono_set hint
            (Eventually.of_forall fun z ↦ hB.angularIntegral_nonneg z) (Eventually.of_forall hsub)
      _ ≤ max 1 C_loc * 1 := by rw [mul_one]; exact le_max_right _ _
      _ ≤ max 1 C_loc * (1 + ‖vStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖vStar‖])
            (le_trans zero_le_one (le_max_left _ _))

/-- High-value truncation tail of the collision kernel vanishes in
$L^1(B_R \times \mathbb{S}^{d-1})$. -/
lemma tendsto_integral_angular_high_tail {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (R : ℝ) :
    Tendsto (fun Λ : ℕ ↦
      ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ∫ σ, (if (Λ : ℝ) < B z σ then B z σ else 0) ∂sphereSurfaceMeasure d) atTop (𝓝 0) := by
  have hA_int : IntegrableOn (boltzmannAngularIntegral B)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) volume :=
    hB.locallyIntegrable_angularIntegral.integrableOn_isCompact (isCompact_closedBall _ _)
  have hmain := tendsto_integral_of_dominated_convergence (boltzmannAngularIntegral B)
    (F := fun Λ : ℕ ↦ fun z : EuclideanSpace ℝ (Fin d) ↦
      ∫ σ, (if (Λ : ℝ) < B z σ then B z σ else 0) ∂sphereSurfaceMeasure d)
    (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))
    (μ := volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R))
    (fun Λ ↦ by
      have hm : Measurable (Function.uncurry fun z σ ↦ if (Λ : ℝ) < B z σ then B z σ else 0) :=
        Measurable.ite (measurableSet_lt measurable_const hB.measurable)
          hB.measurable measurable_const
      exact (hm.stronglyMeasurable.integral_prod_right
        (ν := sphereSurfaceMeasure d)).aestronglyMeasurable)
    hA_int
    (fun Λ ↦ (ae_restrict_of_ae hB.ae_integrable).mono fun z hz ↦ by
      have hnn : 0 ≤ ∫ σ, (if (Λ : ℝ) < B z σ then B z σ else 0) ∂sphereSurfaceMeasure d :=
        integral_nonneg fun σ ↦ by split_ifs <;> [exact hB.nonneg z σ; exact le_rfl]
      rw [Real.norm_of_nonneg hnn, boltzmannAngularIntegral_apply]
      refine integral_mono ?_ hz fun σ ↦ by split_ifs <;> [exact le_rfl; exact hB.nonneg z σ]
      have hmB : Measurable (B z) := hB.measurable.comp (measurable_const.prodMk measurable_id)
      exact hz.mono' (Measurable.ite
        (measurableSet_lt measurable_const hmB) hmB measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun σ ↦ by
          split_ifs
          · rw [Real.norm_of_nonneg (hB.nonneg z σ)]
          · rw [norm_zero]; exact hB.nonneg z σ))
    ((ae_restrict_of_ae hB.ae_integrable).mono fun z hz ↦ by
      have hmB : Measurable (B z) := hB.measurable.comp (measurable_const.prodMk measurable_id)
      have hsub := tendsto_integral_of_dominated_convergence (B z)
        (F := fun Λ : ℕ ↦ fun σ : EuclideanSpace ℝ (Fin d) ↦
          if (Λ : ℝ) < B z σ then B z σ else 0)
        (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))
        (μ := sphereSurfaceMeasure d)
        (fun Λ ↦ (Measurable.ite
          (measurableSet_lt measurable_const hmB) hmB measurable_const).aestronglyMeasurable)
        hz
        (fun Λ ↦ Eventually.of_forall fun σ ↦ by
          split_ifs
          · rw [Real.norm_of_nonneg (hB.nonneg z σ)]
          · rw [norm_zero]; exact hB.nonneg z σ)
        (Eventually.of_forall fun σ ↦ by
          obtain ⟨Λ₀, hΛ₀⟩ := exists_nat_ge (B z σ)
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨Λ₀, fun Λ hΛ ↦ ?_⟩)
          have hnot : ¬((Λ : ℝ) < B z σ) := not_lt.mpr (hΛ₀.trans (Nat.cast_le.mpr hΛ))
          simp [hnot])
      simpa only [integral_zero] using hsub)
  simpa only [integral_zero] using hmain

/-- Truncated angular cross-sections converge to $A(z)$ in $L^1(B_R)$. -/
lemma tendsto_integral_angular_sub_trunc {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (R : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        (boltzmannAngularIntegral B z - boltzmannAngularIntegral (truncBoltzmannKernel B n) z))
      atTop (𝓝 0) := by
  have hA_int : IntegrableOn (boltzmannAngularIntegral B)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) volume :=
    hB.locallyIntegrable_angularIntegral.integrableOn_isCompact (isCompact_closedBall _ _)
  have hmain := tendsto_integral_of_dominated_convergence (boltzmannAngularIntegral B)
    (F := fun n : ℕ ↦ fun z : EuclideanSpace ℝ (Fin d) ↦
      boltzmannAngularIntegral B z - boltzmannAngularIntegral (truncBoltzmannKernel B n) z)
    (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))
    (μ := volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R))
    (fun n ↦ by
      have hm1 : Measurable (boltzmannAngularIntegral B) :=
        hB.measurable.stronglyMeasurable.integral_prod_right.measurable
      have hm2 : Measurable (boltzmannAngularIntegral (truncBoltzmannKernel B n)) :=
        (measurable_truncBoltzmannKernel hB.measurable
          n).stronglyMeasurable.integral_prod_right.measurable
      exact (hm1.sub hm2).aestronglyMeasurable)
    hA_int
    (fun n ↦ (ae_restrict_of_ae hB.ae_integrable).mono fun z hz ↦ by
      have htr_le : boltzmannAngularIntegral (truncBoltzmannKernel B n) z ≤
          boltzmannAngularIntegral B z := by
        refine integral_mono ?_ hz fun σ ↦ truncBoltzmannKernel_le hB.nonneg n z σ
        exact hz.mono' ((measurable_truncBoltzmannKernel hB.measurable n).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Eventually.of_forall fun σ ↦ by
            rw [Real.norm_of_nonneg (truncBoltzmannKernel_nonneg hB.nonneg n z σ)]
            exact truncBoltzmannKernel_le hB.nonneg n z σ)
      have htr_nn : 0 ≤ boltzmannAngularIntegral (truncBoltzmannKernel B n) z :=
        integral_nonneg fun σ ↦ truncBoltzmannKernel_nonneg hB.nonneg n z σ
      rw [Real.norm_of_nonneg (sub_nonneg.mpr htr_le)]
      linarith)
    ((ae_restrict_of_ae (tendsto_boltzmannAngularIntegral_trunc hB)).mono fun z hz ↦ by
      simpa only [sub_self] using (tendsto_const_nhds (x := boltzmannAngularIntegral B z)).sub hz)
  simpa only [integral_zero] using hmain

end KernelTailBounds

/-! ### Section 4: 1D AC Product Rule and Exponential Integrating Factor -/

section OneDimMildCalculus

/-- 1D square chain rule for an indefinite integral. -/
lemma sq_sub_sq_of_eq_add_integral {a b : ℝ} (hab : a ≤ b) {u g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b)
    (hu : ∀ t ∈ Set.Icc a b, u t = u a + ∫ s in a..t, g s) :
    u b ^ 2 - u a ^ 2 = 2 * ∫ s in a..b, u s * g s := by
  have hu_cont : ContinuousOn u (Set.Icc a b) :=
    (continuousOn_const.add (Set.uIcc_of_le hab ▸
      intervalIntegral.continuousOn_primitive_interval' hg Set.left_mem_uIcc)).congr hu
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  let C : ℝ := max M 0 + 1
  have hC_pos : ∀ t ∈ Set.Icc a b, 0 < u t + C := fun t ht ↦ by
    have h1 : |u t| ≤ M := by simpa [Real.norm_eq_abs] using hM t ht
    have h2 : -M ≤ u t := (abs_le.mp h1).1
    have h3 : M ≤ max M 0 := le_max_left _ _
    dsimp only [C]; linarith
  have hsq := integral_deriv_comp_of_eq_add_integral_pos hab hg
    (u := fun t ↦ u t + C) (β := fun x : ℝ ↦ x ^ 2)
    (fun t ht ↦ by rw [hu t ht]; ring) hC_pos
    ((contDiff_id.pow 2).contDiffOn.of_le le_top)
  have hderiv : ∀ s : ℝ, deriv (fun x : ℝ ↦ x ^ 2) s = 2 * s := fun s ↦ by
    simp
  simp_rw [hderiv] at hsq
  have hug : IntervalIntegrable (fun s ↦ u s * g s) volume a b := by
    have huc : ContinuousOn u (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
    exact hg.continuousOn_mul huc
  have hcg : IntervalIntegrable (fun s ↦ (2 * C) * g s) volume a b := hg.const_mul (2 * C)
  have hrew : (∫ s in a..b, 2 * (u s + C) * g s) =
      2 * (∫ s in a..b, u s * g s) + 2 * C * (∫ s in a..b, g s) := by
    have h1 : (fun s ↦ 2 * (u s + C) * g s) = fun s ↦ 2 * (u s * g s) + (2 * C) * g s := by
      ext s; ring
    rw [h1, intervalIntegral.integral_add (hug.const_mul 2) hcg,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hub : u b - u a = ∫ s in a..b, g s := by linarith [hu b (Set.right_mem_Icc.mpr hab)]
  rw [hrew] at hsq
  have hexp : (u b + C) ^ 2 - (u a + C) ^ 2 = (u b ^ 2 - u a ^ 2) + 2 * C * (u b - u a) := by ring
  rw [hub] at hexp
  linarith

/-- General 1D product rule for two absolutely continuous functions given as indefinite
integrals. -/
theorem integral_mul_of_eq_add_integral {a b : ℝ} (hab : a ≤ b) {u v g h : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hh : IntervalIntegrable h volume a b)
    (hu : ∀ t ∈ Set.Icc a b, u t = u a + ∫ s in a..t, g s)
    (hv : ∀ t ∈ Set.Icc a b, v t = v a + ∫ s in a..t, h s) :
    u b * v b - u a * v a = ∫ s in a..b, (g s * v s + u s * h s) := by
  have hsum : ∀ t ∈ Set.Icc a b, (u t + v t) = (u a + v a) + ∫ s in a..t, (g s + h s) := by
    intro t ht
    have htu : t ∈ Set.uIcc a b := by rwa [Set.uIcc_of_le hab]
    have hgt : IntervalIntegrable g volume a t := hg.mono_set (Set.uIcc_subset_uIcc_left htu)
    have hht : IntervalIntegrable h volume a t := hh.mono_set (Set.uIcc_subset_uIcc_left htu)
    rw [intervalIntegral.integral_add hgt hht, hu t ht, hv t ht]; ring
  have h1 := sq_sub_sq_of_eq_add_integral hab (hg.add hh) hsum
  have h2 := sq_sub_sq_of_eq_add_integral hab hg hu
  have h3 := sq_sub_sq_of_eq_add_integral hab hh hv
  have hu_cont : ContinuousOn u (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (continuousOn_const.add (Set.uIcc_of_le hab ▸
      intervalIntegral.continuousOn_primitive_interval' hg Set.left_mem_uIcc)).congr hu
  have hv_cont : ContinuousOn v (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (continuousOn_const.add (Set.uIcc_of_le hab ▸
      intervalIntegral.continuousOn_primitive_interval' hh Set.left_mem_uIcc)).congr hv
  have hug : IntervalIntegrable (fun s ↦ u s * g s) volume a b := hg.continuousOn_mul hu_cont
  have hvh : IntervalIntegrable (fun s ↦ v s * h s) volume a b := hh.continuousOn_mul hv_cont
  have hgv : IntervalIntegrable (fun s ↦ g s * v s) volume a b := by
    have h0 : IntervalIntegrable (fun s ↦ v s * g s) volume a b := hg.continuousOn_mul hv_cont
    simpa only [mul_comm] using h0
  have huh : IntervalIntegrable (fun s ↦ u s * h s) volume a b := hh.continuousOn_mul hu_cont
  have hexp : (∫ s in a..b, (u s + v s) * (g s + h s)) =
      (∫ s in a..b, u s * g s) + (∫ s in a..b, v s * h s) +
        (∫ s in a..b, (g s * v s + u s * h s)) := by
    have hfun : (fun s ↦ (u s + v s) * (g s + h s)) =
        fun s ↦ (u s * g s + v s * h s) + (g s * v s + u s * h s) := by ext s; ring
    rw [hfun, intervalIntegral.integral_add (hug.add hvh) (hgv.add huh),
      intervalIntegral.integral_add hug hvh]
  rw [hexp] at h1
  linarith

/-- Exponential integrating-factor formula for 1D mild linear-loss ODEs
$u(t) = u(a) + \int_a^t (g(s) - u(s) \ell(s))\,ds$. -/
theorem exp_neg_integral_mild_eq {a b : ℝ} (hab : a ≤ b) {u g ℓ : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hℓ : IntervalIntegrable ℓ volume a b)
    (huℓ : IntervalIntegrable (fun s ↦ u s * ℓ s) volume a b)
    (hu : ∀ t ∈ Set.Icc a b, u t = u a + ∫ s in a..t, (g s - u s * ℓ s)) :
    u b = u a * Real.exp (-(∫ r in a..b, ℓ r)) +
      ∫ s in a..b, g s * Real.exp (-(∫ r in s..b, ℓ r)) := by
  let W : ℝ → ℝ := fun t ↦ ∫ r in a..t, ℓ r
  have hW_cont : ContinuousOn W (Set.Icc a b) :=
    Set.uIcc_of_le hab ▸ intervalIntegral.continuousOn_primitive_interval' hℓ Set.left_mem_uIcc
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hW_cont
  let C : ℝ := max M 0 + 1
  have hWC_pos : ∀ t ∈ Set.Icc a b, 0 < W t + C := fun t ht ↦ by
    have h1 : |W t| ≤ M := by simpa [Real.norm_eq_abs] using hM t ht
    have h2 : -M ≤ W t := (abs_le.mp h1).1
    have h3 : M ≤ max M 0 := le_max_left _ _
    dsimp only [C]; linarith
  let E : ℝ → ℝ := fun t ↦ Real.exp (-(∫ r in t..b, ℓ r))
  have hE_eq : ∀ t ∈ Set.Icc a b, E t = Real.exp ((W t + C) - (W b + C)) := fun t ht ↦ by
    have htu : t ∈ Set.uIcc a b := by rwa [Set.uIcc_of_le hab]
    dsimp only [E, W]; congr 1
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hℓ.mono_set (Set.uIcc_subset_uIcc_left htu))
      (hℓ.mono_set (Set.uIcc_subset_uIcc_right htu))
    linarith
  have hE_ac : ∀ t ∈ Set.Icc a b, E t = E a + ∫ s in a..t, E s * ℓ s := by
    intro t ht
    have htu : t ∈ Set.uIcc a b := by rwa [Set.uIcc_of_le hab]
    have hℓt : IntervalIntegrable ℓ volume a t := hℓ.mono_set (Set.uIcc_subset_uIcc_left htu)
    have hcomp := integral_deriv_comp_of_eq_add_integral_pos ht.1 hℓt
      (u := fun r ↦ W r + C) (β := fun x : ℝ ↦ Real.exp (x - (W b + C)))
      (fun r _ ↦ by dsimp only [W]; simp [add_comm])
      (fun r hr ↦ hWC_pos r ⟨hr.1, hr.2.trans ht.2⟩)
      ((Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)).contDiffOn.of_le le_top)
    have hder : ∀ x : ℝ, deriv (fun y : ℝ ↦ Real.exp (y - (W b + C))) x =
        Real.exp (x - (W b + C)) := fun x ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (y - (W b + C)))
          (Real.exp (x - (W b + C)) * 1) x :=
        ((hasDerivAt_id x).sub_const (W b + C)).exp
      rw [h1.deriv, mul_one]
    simp_rw [hder] at hcomp
    have hcongr : (∫ s in a..t, Real.exp (W s + C - (W b + C)) * ℓ s) =
        ∫ s in a..t, E s * ℓ s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hs
      rw [hE_eq s ⟨hs.1, hs.2.trans ht.2⟩]
    rw [hcongr, ← hE_eq t ht, ← hE_eq a (Set.left_mem_Icc.mpr hab)] at hcomp
    linarith
  have hE_cont : ContinuousOn E (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (Real.continuous_exp.comp_continuousOn
      ((hW_cont.add continuousOn_const).sub continuousOn_const)).congr hE_eq
  have hEℓ : IntervalIntegrable (fun s ↦ E s * ℓ s) volume a b := hℓ.continuousOn_mul hE_cont
  have hprod := integral_mul_of_eq_add_integral hab (hg.sub huℓ) hEℓ hu hE_ac
  have hEb : E b = 1 := by simp [E]
  have hcongr : (∫ s in a..b, ((g s - u s * ℓ s) * E s + u s * (E s * ℓ s))) =
      ∫ s in a..b, g s * E s :=
    intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hEb, mul_one, hcongr] at hprod
  linarith

/-- Logarithmic renormalization chain rule along a positive 1D mild characteristic. -/
theorem boltzmannGamma_mild_eq {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) {u q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume a b)
    (hu : ∀ t ∈ Set.Icc a b, u t = u a + ∫ s in a..t, q s)
    (hu_pos : ∀ t ∈ Set.Icc a b, 0 < u t) :
    boltzmannGamma δ (u b) - boltzmannGamma δ (u a) =
      ∫ s in a..b, (1 + δ * u s)⁻¹ * q s := by
  have hcd : ContDiffOn ℝ 1 (boltzmannGamma δ) (Set.Ioi 0) := by
    have h1 : ContDiffOn ℝ 1 (fun s : ℝ ↦ Real.log (1 + δ * s)) (Set.Ioi 0) :=
      ContDiffOn.log ((contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn)
        (fun s hs ↦ by linarith [mul_pos hδ (Set.mem_Ioi.mp hs)])
    exact contDiffOn_const.mul h1
  have hchain := integral_deriv_comp_of_eq_add_integral_pos hab hq hu hu_pos hcd
  rw [hchain]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hab] at hs
  have hpos : 0 < 1 + δ * u s := by linarith [mul_pos hδ (hu_pos s hs)]
  have hder : HasDerivAt (boltzmannGamma δ) (1 + δ * u s)⁻¹ (u s) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + δ * x) δ (u s) := by
      simpa using ((hasDerivAt_id (u s)).const_mul δ).const_add 1
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + δ * x)) (δ / (1 + δ * u s)) (u s) :=
      h1.log hpos.ne'
    have h3 : HasDerivAt (boltzmannGamma δ) (δ⁻¹ * (δ / (1 + δ * u s))) (u s) :=
      h2.const_mul δ⁻¹
    have hval : δ⁻¹ * (δ / (1 + δ * u s)) = (1 + δ * u s)⁻¹ := by field_simp
    rwa [hval] at h3
  rw [hder.deriv]

end OneDimMildCalculus

end MeasureTheory
