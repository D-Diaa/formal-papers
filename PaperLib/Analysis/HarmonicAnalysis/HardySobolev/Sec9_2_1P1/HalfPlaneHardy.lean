module

public import PaperLib.Analysis.Complex.HardySpace.PaleyWiener
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P1.HardySobolevSpace

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Left and Right Half-Plane Hardy–Sobolev Spaces $H^{2N, 2}(\mathbb{C}_{< b})$

This module develops the holomorphic half-plane Hardy–Sobolev spaces $H^{2N, 2}(\mathbb{C}_{< b})$
and $H^{2N, 2}(\mathbb{C}_{> b})$ built directly on PaperLib's canonical right half-plane Hardy
space `Complex.IsInHalfPlaneHardy` and unilateral Paley–Wiener Laplace isometry
`Complex.paleyWiener_converse` (`PaperLib.Analysis.Complex.HardySpace.PaleyWiener`):

* weighted $L^2$-moment extraction (`memLp_pow_mul_of_memLp_logPolyMeasure`);
* parametric differentiation (`hasDerivAt_halfPlaneLaplace_of_memLp`,
  `iteratedDeriv_halfPlaneLaplace`) and Laplace uniqueness for linear-moment products
  (`ae_eq_Ioi_of_halfPlaneLaplace_mul_eq`);
* bounded-holomorphic Hardy membership (`isInHalfPlaneHardy_of_bounded_of_integrable_sq_boundary`),
  unit-ball Cauchy derivative estimates (`norm_iteratedDeriv_le_factorial_mul_of_ball`), and
  boundary-trace identification for continuous functions (`hardy_boundary_eq_of_continuous`);
* unbundled holomorphic predicates `IsInLeftHalfPlaneHardySobolev` and
  `IsInRightHalfPlaneHardySobolev`, together with the bundled Hilbert space
  `LeftHalfPlaneHardySobolev b N` and isometric isomorphism `mellinLeftHalfPlaneEquiv`;
* forward and converse Paley–Wiener characterization of $H^{2N, 2}(\mathbb{C}_{< b})$:
  `isInLeftHalfPlaneHardySobolev_ext`, `leftHalfPlaneHardySobolevExt_boundary_ae`, and
  `exists_leftHalfPlaneHardySobolev_of_isIn`.

## Main declarations

* `HardySobolev.memLp_pow_mul_of_memLp_logPolyMeasure`,
  `HardySobolev.hasDerivAt_halfPlaneLaplace_of_memLp`,
  `HardySobolev.ae_eq_Ioi_of_halfPlaneLaplace_mul_eq`,
  `HardySobolev.iteratedDeriv_halfPlaneLaplace`.
* `HardySobolev.hardy_boundary_eq_of_continuous`,
  `HardySobolev.isInHalfPlaneHardy_of_bounded_of_integrable_sq_boundary`,
  `HardySobolev.norm_iteratedDeriv_le_factorial_mul_of_ball`.
* `HardySobolev.IsInLeftHalfPlaneHardySobolev`, `HardySobolev.IsInRightHalfPlaneHardySobolev`.
* `HardySobolev.LeftHalfPlaneHardySobolev`, `HardySobolev.mellinLeftHalfPlaneEquiv`,
  `HardySobolev.leftHalfPlaneHardySobolevExt`,
  `HardySobolev.leftHalfPlaneHardySobolevExt_boundary_ae`,
  `HardySobolev.isInLeftHalfPlaneHardySobolev_ext`,
  `HardySobolev.exists_leftHalfPlaneHardySobolev_of_isIn`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset MeasureTheory Set Topology
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real

open PaperLib.HardySobolev

namespace HardySobolev

/-! ### Auxiliary weighted $L^2$ and unilateral Laplace differentiation lemmas -/

section LaplaceHelpers

/-- Given $g \in L^2(\mathbb{R}, \mu_{\mathrm{log}, N})$, the $k$-th moment
$\xi \mapsto \xi^k g(\xi)$ lies in $L^2(\mathbb{R}, \mathrm{volume})$ for every $0 \le k \le N$. -/
theorem memLp_pow_mul_of_memLp_logPolyMeasure {N : ℕ} {g : ℝ → ℂ}
    (hg : MemLp g 2 (logPolyMeasure N)) {k : ℕ} (hk : k ≤ N) :
    MemLp (fun ξ : ℝ ↦ ((ξ : ℂ) ^ k) * g ξ) 2 volume := by
  have hg_meas_vol : AEStronglyMeasurable g volume :=
    hg.aestronglyMeasurable.mono_ac (volume_ac_logPolyMeasure N)
  have hL2 : Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) (logPolyMeasure N) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hmeas_lp : Measurable (fun ξ ↦ ENNReal.ofReal (logPolyWeight N ξ)) :=
    ENNReal.measurable_ofReal.comp (measurable_logPolyWeight N)
  rw [logPolyMeasure_def, integrable_withDensity_iff_integrable_smul₀' hmeas_lp.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hL2
  have hdom : Integrable (fun ξ ↦ logPolyWeight N ξ * ‖g ξ‖ ^ 2) volume :=
    hL2.congr (ae_of_all _ fun ξ ↦ by
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (logPolyWeight_nonneg N ξ)])
  have hmk : AEStronglyMeasurable (fun ξ : ℝ ↦ ((ξ : ℂ) ^ k) * g ξ) volume :=
    ((Complex.continuous_ofReal.pow k).aestronglyMeasurable).mul hg_meas_vol
  refine (memLp_two_iff_integrable_sq_norm hmk).mpr (hdom.mono' (hmk.norm.pow 2)
    (ae_of_all _ fun ξ ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_two_mul_le_logPolyWeight hk ξ) (sq_nonneg _)

/-- Differentiating `Complex.halfPlaneLaplace` on `openRightHalfPlane` without assuming
$t \sigma(t) \in L^2(0, \infty)$. -/
theorem hasDerivAt_halfPlaneLaplace_of_memLp {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))))
    {z : ℂ} (hz : z ∈ Complex.openRightHalfPlane) :
    HasDerivAt (Complex.halfPlaneLaplace σ)
      (Complex.halfPlaneLaplace (fun t : ℝ ↦ -(t : ℂ) * σ t) z) z := by
  have hz0 : 0 < z.re := Complex.mem_openRightHalfPlane_iff.mp hz
  set ε : ℝ := z.re / 2
  have hε_pos : 0 < ε := by positivity
  let bound : ℝ → ℝ := fun t ↦ (2 / ε) * (‖σ t‖ * Real.exp (-(ε / 2) * t))
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) volume := by
    have h1 := Complex.integrableOn_mul_exp_neg_of_memLp hσ (z := ((ε / 2 : ℝ) : ℂ))
      (by simpa [Complex.mem_openRightHalfPlane_iff] using half_pos hε_pos)
    refine (h1.norm.const_mul (2 / ε)).congr (ae_of_all _ fun t ↦ ?_)
    simp only [bound, norm_mul, Complex.norm_exp, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im,
      mul_zero, sub_zero]
  have hF_meas : ∀ᶠ w in 𝓝 z,
      AEStronglyMeasurable (fun t : ℝ ↦ σ t * Complex.exp (-w * (t : ℂ)))
        (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards with w
    exact hσ.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  have hF_int : Integrable (fun t : ℝ ↦ σ t * Complex.exp (-z * (t : ℂ)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    Complex.integrableOn_mul_exp_neg_of_memLp hσ hz
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ (-(t : ℂ) * σ t) * Complex.exp (-z * (t : ℂ)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (((Continuous.aestronglyMeasurable (by fun_prop)).mul hσ.aestronglyMeasurable).mul
      (Continuous.aestronglyMeasurable (by fun_prop)))
  have hderiv : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ Metric.ball z ε,
      HasDerivAt (fun w : ℂ ↦ σ t * Complex.exp (-w * (t : ℂ)))
        ((-(t : ℂ) * σ t) * Complex.exp (-w * (t : ℂ))) w := by
    refine ae_of_all _ fun t w _ ↦ ?_
    have h1 : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) w := by
      simpa using ((hasDerivAt_id w).neg).mul_const (t : ℂ)
    convert (h1.cexp).const_mul (σ t) using 1
    ring
  have hdom : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ Metric.ball z ε,
      ‖(-(t : ℂ) * σ t) * Complex.exp (-w * (t : ℂ))‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t (ht : 0 < t) w hw
    have hw_re : ε < w.re := by
      have hd : |w.re - z.re| < ε := by
        calc
          |w.re - z.re| = |(w - z).re| := by simp
          _ ≤ ‖w - z‖ := Complex.abs_re_le_norm (w - z)
          _ < ε := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hw
      have := (abs_lt.mp hd).1
      dsimp [ε] at this ⊢
      linarith
    have ht_exp : t * Real.exp (-(w.re) * t) ≤ (2 / ε) * Real.exp (-(ε / 2) * t) := by
      have h1 : (ε / 2) * t ≤ Real.exp ((ε / 2) * t) := by
        linarith [Real.add_one_le_exp ((ε / 2) * t)]
      have h2 : t ≤ (2 / ε) * Real.exp ((ε / 2) * t) := by
        have hε2 : (0 : ℝ) < ε / 2 := half_pos hε_pos
        have := (le_div_iff₀' hε2).mpr h1
        calc
          t ≤ Real.exp (ε / 2 * t) / (ε / 2) := this
          _ = 2 / ε * Real.exp (ε / 2 * t) := by ring
      calc
        t * Real.exp (-w.re * t)
            ≤ ((2 / ε) * Real.exp ((ε / 2) * t)) * Real.exp (-w.re * t) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = (2 / ε) * Real.exp (((ε / 2) - w.re) * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (2 / ε) * Real.exp (-(ε / 2) * t) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            nlinarith
    simp only [bound, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le,
      Complex.norm_exp, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    rw [show -(w.re * t) = -w.re * t by ring, show -(ε / 2 * t) = -(ε / 2) * t by ring]
    calc
      t * ‖σ t‖ * Real.exp (-w.re * t)
          = ‖σ t‖ * (t * Real.exp (-w.re * t)) := by ring
      _ ≤ ‖σ t‖ * ((2 / ε) * Real.exp (-(ε / 2) * t)) :=
          mul_le_mul_of_nonneg_left ht_exp (norm_nonneg _)
      _ = 2 / ε * (‖σ t‖ * Real.exp (-(ε / 2) * t)) := by ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hε_pos)
    hF_meas hF_int hF'_meas hdom hbound_int hderiv).2

/-- Uniqueness for `Complex.halfPlaneLaplace` when comparing $t \cdot \sigma$ with an
$L^2(0, \infty)$ function $\tau$. -/
theorem ae_eq_Ioi_of_halfPlaneLaplace_mul_eq {σ τ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))))
    (hτ : MemLp τ 2 (volume.restrict (Ioi (0 : ℝ))))
    (heq : ∀ z ∈ Complex.openRightHalfPlane,
      Complex.halfPlaneLaplace (fun t : ℝ ↦ (t : ℂ) * σ t) z = Complex.halfPlaneLaplace τ z) :
    (fun t : ℝ ↦ (t : ℂ) * σ t) =ᵐ[volume.restrict (Ioi (0 : ℝ))] τ := by
  let f₁ : ℝ → ℂ := fun t ↦ Complex.exp (-(t : ℂ)) * ((t : ℂ) * σ t)
  let f₂ : ℝ → ℂ := fun t ↦ Complex.exp (-(t : ℂ)) * τ t
  have hf₁ : MemLp f₁ 2 (volume.restrict (Ioi (0 : ℝ))) := by
    have hmeas : AEStronglyMeasurable f₁ (volume.restrict (Ioi (0 : ℝ))) :=
      (Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hσ.aestronglyMeasurable)
    have hsq := (memLp_two_iff_integrable_sq_norm hσ.aestronglyMeasurable).mp hσ
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr (hsq.mono' (hmeas.norm.pow 2) ?_)
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hte : t * Real.exp (-t) ≤ 1 := by
      have h1 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      calc
        t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hnorm : ‖f₁ t‖ = (t * Real.exp (-t)) * ‖σ t‖ := by
      simp only [f₁, norm_mul, Complex.norm_exp, neg_re, ofReal_re, Complex.norm_real,
        Real.norm_of_nonneg ht.le]
      ring
    rw [hnorm, mul_pow]
    have hsq1 : (t * Real.exp (-t)) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg ht.le (Real.exp_pos (-t)).le]
    nlinarith [sq_nonneg ‖σ t‖]
  have hf₂ : MemLp f₂ 2 (volume.restrict (Ioi (0 : ℝ))) := by
    have hmeas : AEStronglyMeasurable f₂ (volume.restrict (Ioi (0 : ℝ))) :=
      (Continuous.aestronglyMeasurable (by fun_prop)).mul hτ.aestronglyMeasurable
    have hsq := (memLp_two_iff_integrable_sq_norm hτ.aestronglyMeasurable).mp hτ
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr (hsq.mono' (hmeas.norm.pow 2) ?_)
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hnorm : ‖f₂ t‖ = Real.exp (-t) * ‖τ t‖ := by
      simp only [f₂, norm_mul, Complex.norm_exp, neg_re, ofReal_re]
    rw [hnorm, mul_pow]
    have hsq1 : Real.exp (-t) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-t)]
    nlinarith [sq_nonneg ‖τ t‖]
  have hlap_eq : ∀ z ∈ Complex.openRightHalfPlane,
      Complex.halfPlaneLaplace f₁ z = Complex.halfPlaneLaplace f₂ z := fun z hz ↦ by
    have hz1 : z + 1 ∈ Complex.openRightHalfPlane := by
      simp only [Complex.mem_openRightHalfPlane_iff, add_re, one_re] at hz ⊢
      linarith
    have h1 : Complex.halfPlaneLaplace f₁ z =
        Complex.halfPlaneLaplace (fun t : ℝ ↦ (t : ℂ) * σ t) (z + 1) := by
      rw [Complex.halfPlaneLaplace_def, Complex.halfPlaneLaplace_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [f₁]
      rw [mul_assoc, mul_comm (Complex.exp (-(t : ℂ))), mul_assoc, ← Complex.exp_add]
      congr 2; ring
    have h2 : Complex.halfPlaneLaplace f₂ z = Complex.halfPlaneLaplace τ (z + 1) := by
      rw [Complex.halfPlaneLaplace_def, Complex.halfPlaneLaplace_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [f₂]
      rw [mul_comm (Complex.exp (-(t : ℂ))), mul_assoc, ← Complex.exp_add]
      congr 2; ring
    rw [h1, h2, heq (z + 1) hz1]
  have hae := Complex.ae_eq_Ioi_of_halfPlaneLaplace_eq hf₁ hf₂ hlap_eq
  filter_upwards [hae] with t ht
  exact mul_left_cancel₀ (Complex.exp_ne_zero (-(t : ℂ))) ht

/-- Iterated differentiation of `Complex.halfPlaneLaplace` on `openRightHalfPlane`. -/
theorem iteratedDeriv_halfPlaneLaplace {N : ℕ} {g : ℝ → ℂ}
    (hg : MemLp g 2 (logPolyMeasure N)) {k : ℕ} (hk : k ≤ N)
    {z : ℂ} (hz : z ∈ Complex.openRightHalfPlane) :
    iteratedDeriv k (Complex.halfPlaneLaplace g) z =
      Complex.halfPlaneLaplace (fun t : ℝ ↦ ((-t : ℂ) ^ k) * g t) z := by
  induction k generalizing z with
  | zero =>
    simp [Complex.halfPlaneLaplace_def]
  | succ m ih =>
    have hm : m ≤ N := Nat.le_of_succ_le hk
    have hmem_m : MemLp (fun t : ℝ ↦ ((-t : ℂ) ^ m) * g t) 2 (volume.restrict (Ioi (0 : ℝ))) := by
      have h1 := (memLp_pow_mul_of_memLp_logPolyMeasure hg hm).restrict (Ioi (0 : ℝ))
      refine (h1.const_smul ((-1 : ℂ) ^ m)).ae_eq (ae_of_all _ fun t ↦ ?_)
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_pow, neg_one_mul]
    rw [iteratedDeriv_succ]
    have heq_nhds : iteratedDeriv m (Complex.halfPlaneLaplace g) =ᶠ[𝓝 z]
        Complex.halfPlaneLaplace (fun t : ℝ ↦ ((-t : ℂ) ^ m) * g t) := by
      filter_upwards [Complex.isOpen_openRightHalfPlane.mem_nhds hz] with w hw
      exact ih hm hw
    rw [heq_nhds.deriv_eq, (hasDerivAt_halfPlaneLaplace_of_memLp hmem_m hz).deriv]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only
    congr 1
    rw [pow_succ']
    ring

private lemma iteratedDeriv_comp_const_sub (k : ℕ) (Φ : ℂ → ℂ) (b z : ℂ) :
    iteratedDeriv k (fun w : ℂ ↦ Φ (b - w)) z = ((-1 : ℂ) ^ k) * iteratedDeriv k Φ (b - z) := by
  induction k generalizing z with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun w : ℂ ↦ Φ (b - w)) =
        fun w : ℂ ↦ ((-1 : ℂ) ^ m) * iteratedDeriv m Φ (b - w) := funext fun w ↦ ih w
    rw [hfun, deriv_const_mul_field]
    have hcomp : deriv (fun w : ℂ ↦ iteratedDeriv m Φ (b - w)) z =
        -deriv (iteratedDeriv m Φ) (b - z) := by
      have hsub : (fun w : ℂ ↦ iteratedDeriv m Φ (b - w)) =
          fun w : ℂ ↦ iteratedDeriv m Φ ((-w) + b) := by ext w; ring_nf
      rw [hsub, deriv_comp_neg (fun u : ℂ ↦ iteratedDeriv m Φ (u + b)) z, deriv_comp_add_const]
      congr 2; ring
    rw [hcomp, pow_succ]
    ring

/-- If a Hardy function $G \in H^2(\mathbb{C}_+)$ agrees on $\mathbb{C}_+$ with a continuous
function $H : \mathbb{C} \to \mathbb{C}$, then its $L^2$-boundary trace on $i\mathbb{R}$ agrees
almost everywhere with $y \mapsto H(iy)$. -/
theorem hardy_boundary_eq_of_continuous {G H : ℂ → ℂ} (hG : Complex.IsInHalfPlaneHardy G)
    (hH_cont : Continuous H) (hGH : ∀ z ∈ Complex.openRightHalfPlane, G z = H z) :
    ∀ᵐ y : ℝ, G (Complex.I * (y : ℂ)) = H (Complex.I * (y : ℂ)) := by
  have htend := hG.tendsto_boundary
  have hzero_Icc : ∀ R : ℝ, 0 < R →
      ∀ᵐ (y : ℝ) ∂(volume.restrict (Icc (-R) R)),
        G (Complex.I * (y : ℂ)) = H (Complex.I * (y : ℂ)) := fun R hR ↦ by
    have hInt_diff : IntegrableOn
        (fun y : ℝ ↦ ‖G (Complex.I * (y : ℂ)) - H (Complex.I * (y : ℂ))‖ ^ 2)
        (Icc (-R) R) volume := by
      have h1 : IntegrableOn (fun y : ℝ ↦ ‖G (Complex.I * (y : ℂ))‖ ^ 2) (Icc (-R) R) volume :=
        hG.integrable_sq_boundary.integrableOn
      have h2 : IntegrableOn (fun y : ℝ ↦ ‖H (Complex.I * (y : ℂ))‖ ^ 2) (Icc (-R) R) volume :=
        ((hH_cont.comp (continuous_const.mul Complex.continuous_ofReal)).norm.pow 2).continuousOn
          |>.integrableOn_Icc
      have hH_meas : AEStronglyMeasurable (fun y : ℝ ↦ H (Complex.I * (y : ℂ))) volume :=
        (hH_cont.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
      refine ((h1.const_mul 2).add (h2.const_mul 2)).mono'
        ((hG.aestronglyMeasurable_boundary.restrict.sub hH_meas.restrict).norm.pow 2)
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
      have htri := norm_sub_le (G (Complex.I * (y : ℂ))) (H (Complex.I * (y : ℂ)))
      nlinarith [sq_nonneg (‖G (Complex.I * (y : ℂ))‖ - ‖H (Complex.I * (y : ℂ))‖),
        norm_nonneg (G (Complex.I * (y : ℂ)) - H (Complex.I * (y : ℂ)))]
    have hzero_int : ∫ y in Icc (-R) R,
        ‖G (Complex.I * (y : ℂ)) - H (Complex.I * (y : ℂ))‖ ^ 2 = 0 := by
      refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let K : Set ℂ := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + Complex.I * (p.2 : ℂ)) ''
        (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R)
      have hK_comp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
      have huc := hK_comp.uniformContinuousOn_of_continuous hH_cont.continuousOn
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc
        (Real.sqrt (ε / (4 * (2 * R)))) (by positivity)
      have hev_t : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ),
          ∫ y : ℝ, ‖G ((η : ℂ) + Complex.I * (y : ℂ)) - G (Complex.I * (y : ℂ))‖ ^ 2 < ε / 4 :=
        (tendsto_order.mp htend).2 (ε / 4) (by positivity)
      have hev_pos : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
      have hev_min : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), η < min δ 1 :=
        eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (lt_min hδ one_pos))
      have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))
      obtain ⟨η, hη_pos, hη_lt_min, hη_int⟩ := (hev_pos.and (hev_min.and hev_t)).exists
      have hη_lt_δ : η < δ := lt_of_lt_of_le hη_lt_min (min_le_left _ _)
      have hη_le_1 : η ≤ 1 := (lt_of_lt_of_le hη_lt_min (min_le_right _ _)).le
      have heq_f : ∀ y : ℝ,
          ‖G (Complex.I * (y : ℂ)) - H ((η : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 =
            ‖G ((η : ℂ) + Complex.I * (y : ℂ)) - G (Complex.I * (y : ℂ))‖ ^ 2 := fun y ↦ by
        rw [← hGH ((η : ℂ) + Complex.I * (y : ℂ))
          (by simp [Complex.mem_openRightHalfPlane_iff, hη_pos]), norm_sub_rev]
      have h1_le : ∫ y in Icc (-R) R,
          ‖G (Complex.I * (y : ℂ)) - H ((η : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 ≤
          ∫ y : ℝ, ‖G ((η : ℂ) + Complex.I * (y : ℂ)) - G (Complex.I * (y : ℂ))‖ ^ 2 := by
        simp_rw [heq_f]
        exact setIntegral_le_integral (hG.integrable_sq_sub_boundary hη_pos)
          (ae_of_all _ fun _ ↦ sq_nonneg _)
      have hi2 : IntegrableOn
          (fun y : ℝ ↦ ‖H ((η : ℂ) + Complex.I * (y : ℂ)) - H (Complex.I * (y : ℂ))‖ ^ 2)
          (Icc (-R) R) volume :=
        (((hH_cont.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))).sub
          (hH_cont.comp (continuous_const.mul Complex.continuous_ofReal))).norm.pow 2).continuousOn
          |>.integrableOn_Icc
      have h2_le : ∫ y in Icc (-R) R,
          ‖H ((η : ℂ) + Complex.I * (y : ℂ)) - H (Complex.I * (y : ℂ))‖ ^ 2 ≤ ε / 4 := by
        have hpt : ∀ y ∈ Icc (-R) R,
            ‖H ((η : ℂ) + Complex.I * (y : ℂ)) - H (Complex.I * (y : ℂ))‖ ^ 2 ≤
              ε / (4 * (2 * R)) := fun y hy ↦ by
          have hp1 : ((η : ℂ) + Complex.I * (y : ℂ)) ∈ K :=
            ⟨(η, y), ⟨⟨hη_pos.le, hη_le_1⟩, hy⟩, rfl⟩
          have hp2 : (Complex.I * (y : ℂ)) ∈ K :=
            ⟨(0, y), ⟨⟨le_refl 0, zero_le_one⟩, hy⟩, by simp⟩
          have hdist : dist ((η : ℂ) + Complex.I * (y : ℂ)) (Complex.I * (y : ℂ)) < δ := by
            rw [Complex.dist_eq, add_sub_cancel_right, Complex.norm_real,
              Real.norm_of_nonneg hη_pos.le]
            exact hη_lt_δ
          have hbd := hδ_uc _ hp1 _ hp2 hdist
          rw [Complex.dist_eq] at hbd
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd.le 2
          rwa [Real.sq_sqrt (by positivity)] at hsq
        have hconst_int : IntegrableOn (fun _ : ℝ ↦ ε / (4 * (2 * R))) (Icc (-R) R) volume :=
          integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        calc
          ∫ y in Icc (-R) R,
              ‖H ((η : ℂ) + Complex.I * (y : ℂ)) - H (Complex.I * (y : ℂ))‖ ^ 2
              ≤ ∫ _ in Icc (-R) R, (ε / (4 * (2 * R))) :=
              setIntegral_mono_on hi2 hconst_int measurableSet_Icc hpt
          _ = (2 * R) * (ε / (4 * (2 * R))) := by
              rw [setIntegral_const, Measure.real, Real.volume_Icc,
                ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
          _ = ε / 4 := by field_simp [hR.ne']
      have hi1 : IntegrableOn
          (fun y : ℝ ↦ ‖G (Complex.I * (y : ℂ)) - H ((η : ℂ) + Complex.I * (y : ℂ))‖ ^ 2)
          (Icc (-R) R) volume := by
        simp_rw [heq_f]
        exact (hG.integrable_sq_sub_boundary hη_pos).integrableOn
      have hsum_int : IntegrableOn
          (fun y : ℝ ↦ 2 * ‖G (Complex.I * (y : ℂ)) - H ((η : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 +
            2 * ‖H ((η : ℂ) + Complex.I * (y : ℂ)) - H (Complex.I * (y : ℂ))‖ ^ 2)
          (Icc (-R) R) volume :=
        (hi1.const_mul 2).add (hi2.const_mul 2)
      have htri_int := setIntegral_mono_on hInt_diff hsum_int measurableSet_Icc fun y _ ↦ by
        have hsplit : G (Complex.I * (y : ℂ)) - H (Complex.I * (y : ℂ)) =
            (G (Complex.I * (y : ℂ)) - H ((η : ℂ) + Complex.I * (y : ℂ))) +
            (H ((η : ℂ) + Complex.I * (y : ℂ)) - H (Complex.I * (y : ℂ))) := by ring
        rw [hsplit]
        have ht := norm_add_le
          (G (Complex.I * (y : ℂ)) - H ((η : ℂ) + Complex.I * (y : ℂ)))
          (H ((η : ℂ) + Complex.I * (y : ℂ)) - H (Complex.I * (y : ℂ)))
        nlinarith [sq_nonneg (‖G (Complex.I * (y : ℂ)) - H ((η : ℂ) + Complex.I * (y : ℂ))‖ -
          ‖H ((η : ℂ) + Complex.I * (y : ℂ)) - H (Complex.I * (y : ℂ))‖),
          norm_nonneg ((G (Complex.I * (y : ℂ)) - H ((η : ℂ) + Complex.I * (y : ℂ))) +
            (H ((η : ℂ) + Complex.I * (y : ℂ)) - H (Complex.I * (y : ℂ))))]
      rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul,
        integral_const_mul] at htri_int
      linarith
    have h0 := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      hInt_diff).mp hzero_int
    filter_upwards [h0] with y hy
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hy))
  have hall : ∀ n : ℕ, ∀ᵐ y ∂volume, y ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) →
      G (Complex.I * (y : ℂ)) = H (Complex.I * (y : ℂ)) := fun n ↦
    (ae_restrict_iff' measurableSet_Icc).mp (hzero_Icc (n + 1) (by positivity))
  filter_upwards [ae_all_iff.mpr hall] with y hy
  obtain ⟨n, hn⟩ := exists_nat_gt |y|
  exact hy n (abs_le.mp (le_of_lt (hn.trans (by linarith))))

/-- Explicit $L^2$-Fourier formula for `Complex.halfPlaneLaplaceBoundary` when
$\sigma \in L^2(0, \infty)$. -/
theorem halfPlaneLaplaceBoundary_eq_fourier {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) (y : ℝ) :
    Complex.halfPlaneLaplaceBoundary σ y =
      (Lp.fourierTransformₗᵢ ℝ ℂ
        (((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hσ).toLp
          (Set.indicator (Ioi (0 : ℝ)) σ)) : ℝ → ℂ) (y / (2 * Real.pi)) := by
  have hdef : Complex.halfPlaneLaplaceBoundary σ y =
      (let _ := Classical.propDecidable
      if h : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))) then
        have hσ₀ := (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr h
        (𝓕 (hσ₀.toLp (Set.indicator (Ioi (0 : ℝ)) σ)) : Lp ℂ 2 volume) (y / (2 * Real.pi))
      else 0) := rfl
  rw [hdef]
  exact dite_eq_left_of_eq_true (eq_true hσ)

/-- Transfer `Complex.IsInHalfPlaneHardy` across functions that agree pointwise on
`openRightHalfPlane` and almost everywhere on the imaginary axis. -/
theorem isInHalfPlaneHardy_of_eq_open_of_ae_boundary {F G : ℂ → ℂ}
    (hF : Complex.IsInHalfPlaneHardy F)
    (hopen : ∀ z ∈ Complex.openRightHalfPlane, G z = F z)
    (hbdry : ∀ᵐ y : ℝ, G (Complex.I * (y : ℂ)) = F (Complex.I * (y : ℂ))) :
    Complex.IsInHalfPlaneHardy G := by
  rw [Complex.isInHalfPlaneHardy_def]
  obtain ⟨M, hM⟩ := hF.exists_uniform_bound
  have hbdry_eq : (fun y : ℝ ↦ F (Complex.I * (y : ℂ))) =ᵐ[volume]
      fun y : ℝ ↦ G (Complex.I * (y : ℂ)) :=
    hbdry.mono fun _ hy ↦ hy.symm
  refine ⟨hF.differentiableOn.congr hopen, ⟨M, fun η hη ↦ ?_⟩,
    ⟨hF.aestronglyMeasurable_boundary.congr hbdry_eq,
      hF.integrable_sq_boundary.congr
        (hbdry_eq.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])⟩, ?_⟩
  · have heq : (fun ω : ℝ ↦ ‖G ((η : ℂ) + Complex.I * (ω : ℂ))‖ ^ 2) =
        fun ω : ℝ ↦ ‖F ((η : ℂ) + Complex.I * (ω : ℂ))‖ ^ 2 :=
      funext fun ω ↦ by rw [hopen _ (by simp [Complex.mem_openRightHalfPlane_iff, hη])]
    rw [heq]
    exact hM η hη
  · refine hF.tendsto_boundary.congr' (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ ?_)
    refine integral_congr_ae (hbdry.mono fun ω hω ↦ ?_)
    dsimp only
    rw [hopen _ (by simp [Complex.mem_openRightHalfPlane_iff, hη]), hω]

private lemma isInHalfPlaneHardy_damped {G : ℂ → ℂ} {M ε : ℝ}
    (hcont : ContinuousOn G Complex.closedRightHalfPlane)
    (hdiff : DifferentiableOn ℂ G Complex.openRightHalfPlane)
    (hM : ∀ z ∈ Complex.closedRightHalfPlane, ‖G z‖ ≤ M)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Complex.IsInHalfPlaneHardy (fun z : ℂ ↦ G z / (1 + (ε : ℂ) * z)) := by
  have hM0 : 0 ≤ M := (norm_nonneg (G 0)).trans (hM 0 (by simp))
  have hden_ne : ∀ z ∈ Complex.closedRightHalfPlane, 1 + (ε : ℂ) * z ≠ 0 := fun z hz h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, zero_re] at hre
    linarith [mul_nonneg hε0.le (Complex.mem_closedRightHalfPlane_iff.mp hz)]
  refine Complex.isInHalfPlaneHardy_of_norm_le_div
    (hcont.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) hden_ne)
    (fun z hz ↦ ((hdiff.differentiableAt (Complex.isOpen_openRightHalfPlane.mem_nhds hz)).div
      ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
      (hden_ne z (Complex.openRightHalfPlane_subset_closedRightHalfPlane hz)))
      |>.differentiableWithinAt)
    ⟨M * Real.sqrt 2 / ε, fun z hz ↦ ?_⟩
  have hden_sq : (ε / Real.sqrt 2 * (1 + ‖z‖)) ^ 2 ≤ ‖1 + (ε : ℂ) * z‖ ^ 2 := by
    have hzre : 0 ≤ z.re := Complex.mem_closedRightHalfPlane_iff.mp hz
    have h1 : ‖1 + (ε : ℂ) * z‖ ^ 2 = (1 + ε * z.re) ^ 2 + (ε * z.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    have hz_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have h2 : 1 + ε ^ 2 * ‖z‖ ^ 2 ≤ ‖1 + (ε : ℂ) * z‖ ^ 2 := by
      rw [h1, hz_sq]; nlinarith [mul_nonneg hε0.le hzre]
    have h3 : (1 + ‖z‖) ^ 2 ≤ 2 * (1 + ‖z‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖z‖)]
    have h4 : ε ^ 2 * (1 + ‖z‖ ^ 2) ≤ 1 + ε ^ 2 * ‖z‖ ^ 2 := by
      have : ε ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have h5 : (ε / Real.sqrt 2 * (1 + ‖z‖)) ^ 2 = ε ^ 2 * (1 + ‖z‖) ^ 2 / 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two]; ring
    rw [h5]
    nlinarith [sq_nonneg ε]
  have hden_lb : ε / Real.sqrt 2 * (1 + ‖z‖) ≤ ‖1 + (ε : ℂ) * z‖ :=
    le_of_sq_le_sq hden_sq (norm_nonneg _)
  have hden_pos : 0 < ε / Real.sqrt 2 * (1 + ‖z‖) := by positivity
  rw [norm_div]
  calc
    ‖G z‖ / ‖1 + (ε : ℂ) * z‖ ≤ M / (ε / Real.sqrt 2 * (1 + ‖z‖)) :=
      div_le_div₀ hM0 (hM z hz) hden_pos hden_lb
    _ = M * Real.sqrt 2 / ε / (1 + ‖z‖) := by
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hε0.ne', hs2]

/-- **Bounded-holomorphic Hardy space criterion**: if $G : \mathbb{C} \to \mathbb{C}$ is
continuous and uniformly bounded on the closed right half-plane $\overline{\mathbb{C}_+}$,
holomorphic on $\mathbb{C}_+$, and square-integrable along the imaginary axis $i\mathbb{R}$,
then $G \in H^2(\mathbb{C}_+)$. -/
theorem isInHalfPlaneHardy_of_bounded_of_integrable_sq_boundary {G : ℂ → ℂ}
    (hcont : ContinuousOn G Complex.closedRightHalfPlane)
    (hdiff : DifferentiableOn ℂ G Complex.openRightHalfPlane)
    (hbdd : ∃ M : ℝ, ∀ z ∈ Complex.closedRightHalfPlane, ‖G z‖ ≤ M)
    (hL2 : Integrable (fun y : ℝ ↦ ‖G (Complex.I * (y : ℂ))‖ ^ 2) volume) :
    Complex.IsInHalfPlaneHardy G := by
  obtain ⟨M, hM⟩ := hbdd
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε0 : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
  have hε1 : ∀ n : ℕ, ε n ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let Gn : ℕ → ℂ → ℂ := fun n z ↦ G z / (1 + ((ε n : ℝ) : ℂ) * z)
  have hGn_hardy : ∀ n : ℕ, Complex.IsInHalfPlaneHardy (Gn n) := fun n ↦
    isInHalfPlaneHardy_damped hcont hdiff hM (hε0 n) (hε1 n)
  choose σ hσ_mem hσ_rep _ hσ_bdry _ using fun n ↦ Complex.paleyWiener_converse (hGn_hardy n)
  let H : ℝ → ℂ := fun η ↦ G (Complex.I * ((2 * Real.pi * η : ℝ) : ℂ))
  let Hn : ℕ → ℝ → ℂ := fun n η ↦ Gn n (Complex.I * ((2 * Real.pi * η : ℝ) : ℂ))
  have hH_cont : Continuous H :=
    hcont.comp_continuous (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id))) fun _ ↦ by simp
  have hH_sq : Integrable (fun η : ℝ ↦ ‖H η‖ ^ 2) volume :=
    hL2.comp_mul_left' Real.two_pi_pos.ne'
  have hH_mem : MemLp H 2 volume :=
    (memLp_two_iff_integrable_sq_norm hH_cont.aestronglyMeasurable).mpr hH_sq
  have hden_ge_one : ∀ (n : ℕ) (y : ℝ), 1 ≤ ‖1 + ((ε n : ℝ) : ℂ) * (Complex.I * (y : ℂ))‖ :=
    fun n y ↦ by
      have hre : (1 + ((ε n : ℝ) : ℂ) * (Complex.I * (y : ℂ))).re = 1 := by simp
      calc
        (1 : ℝ) = |(1 + ((ε n : ℝ) : ℂ) * (Complex.I * (y : ℂ))).re| := by rw [hre, abs_one]
        _ ≤ ‖1 + ((ε n : ℝ) : ℂ) * (Complex.I * (y : ℂ))‖ := Complex.abs_re_le_norm _
  have hHn_norm_le : ∀ (n : ℕ) (η : ℝ), ‖Hn n η‖ ≤ ‖H η‖ := fun n η ↦ by
    dsimp only [Hn, Gn, H]
    rw [norm_div]
    exact div_le_self (norm_nonneg _) (hden_ge_one n (2 * Real.pi * η))
  have hHn_mem : ∀ n : ℕ, MemLp (Hn n) 2 volume := fun n ↦ by
    have hden_cont : Continuous
        (fun η : ℝ ↦ (1 : ℂ) + ((ε n : ℝ) : ℂ) * (Complex.I * ((2 * Real.pi * η : ℝ) : ℂ))) := by
      fun_prop
    have hcont_n : Continuous (Hn n) :=
      hH_cont.div hden_cont fun η h0 ↦ by
        have h1 := hden_ge_one n (2 * Real.pi * η)
        rw [h0, norm_zero] at h1
        linarith
    refine (memLp_two_iff_integrable_sq_norm hcont_n.aestronglyMeasurable).mpr
      (hH_sq.mono' (hcont_n.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun η ↦ ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hHn_norm_le n η) 2
  let fn : ℕ → ℝ → ℂ := fun n ↦ Set.indicator (Ioi (0 : ℝ)) (σ n)
  have hfn_mem : ∀ n : ℕ, MemLp (fn n) 2 volume := fun n ↦
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr (hσ_mem n)
  have hqmp : QuasiMeasurePreserving (fun η : ℝ ↦ (2 * Real.pi) * η) volume volume :=
    ⟨by fun_prop, by
      have h1 : (fun η : ℝ ↦ (2 * Real.pi) * η) = (fun η : ℝ ↦ (2 * Real.pi) • η) := by
        ext η; simp [smul_eq_mul]
      rw [h1, Measure.map_addHaar_smul volume Real.two_pi_pos.ne']
      exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
  have hF_fn : ∀ n : ℕ,
      Lp.fourierTransformₗᵢ ℝ ℂ ((hfn_mem n).toLp (fn n)) = (hHn_mem n).toLp (Hn n) := fun n ↦ by
    apply Lp.ext
    filter_upwards [hqmp.ae_eq_comp (hσ_bdry n), (hHn_mem n).coeFn_toLp] with η h1 h2
    simp only [Function.comp_apply] at h1
    rw [Complex.halfPlaneLaplaceExt_imagAxisParam, halfPlaneLaplaceBoundary_eq_fourier (hσ_mem n),
      show (2 * Real.pi * η) / (2 * Real.pi) = η by field_simp [Real.two_pi_pos.ne']] at h1
    exact h1.symm.trans h2.symm
  have hε_tendsto : Tendsto ε atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hHn_tendsto_sq : Tendsto (fun n : ℕ ↦ ‖(hHn_mem n).toLp (Hn n) - hH_mem.toLp H‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    have heq : (fun n : ℕ ↦ ‖(hHn_mem n).toLp (Hn n) - hH_mem.toLp H‖ ^ 2) =
        fun n : ℕ ↦ ∫ η : ℝ, ‖Hn n η - H η‖ ^ 2 := by
      ext n
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hHn_mem n).toLp (Hn n)) (hH_mem.toLp H),
        (hHn_mem n).coeFn_toLp, hH_mem.coeFn_toLp] with η h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [heq]
    have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun η : ℝ ↦ 4 * ‖H η‖ ^ 2)
      (fun n ↦ (((hHn_mem n).aestronglyMeasurable.sub hH_mem.aestronglyMeasurable).norm.pow 2))
      (hH_sq.const_mul 4) (fun n ↦ ae_of_all _ fun η ↦ ?_) (ae_of_all _ fun η ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖Hn n η - H η‖ ≤ 2 * ‖H η‖ := by
        linarith [norm_sub_le (Hn n η) (H η), hHn_norm_le n η]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      linarith
    · have hden_t : Tendsto (fun n : ℕ ↦ (1 : ℂ) + ((ε n : ℝ) : ℂ) *
          (Complex.I * ((2 * Real.pi * η : ℝ) : ℂ))) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          ((Complex.continuous_ofReal.tendsto 0 |>.comp hε_tendsto).mul tendsto_const_nhds)
      have hdiv_t : Tendsto (fun n : ℕ ↦ Hn n η) atTop (𝓝 (H η)) := by
        have hd := (tendsto_const_nhds (x := H η)).div hden_t one_ne_zero
        rw [div_one] at hd
        exact hd.congr fun _ ↦ rfl
      have hsub_t : Tendsto (fun n : ℕ ↦ ‖Hn n η - H η‖ ^ 2) atTop (𝓝 (‖H η - H η‖ ^ 2)) :=
        ((hdiv_t.sub (tendsto_const_nhds (x := H η))).norm).pow 2
      simpa using hsub_t
  have hHn_tendsto : Tendsto (fun n : ℕ ↦ (hHn_mem n).toLp (Hn n)) atTop (𝓝 (hH_mem.toLp H)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hHn_tendsto_sq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  let FLp : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hH_mem.toLp H)
  have hfn_tendsto : Tendsto (fun n : ℕ ↦ (hfn_mem n).toLp (fn n)) atTop (𝓝 FLp) := by
    have h1 := ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous.tendsto _).comp hHn_tendsto
    refine h1.congr fun n ↦ ?_
    simp only [Function.comp_apply, ← hF_fn n, LinearIsometryEquiv.symm_apply_apply]
  have hFLp_zero_Iic : ∀ᵐ t ∂volume, t ≤ 0 → (FLp : ℝ → ℂ) t = 0 := by
    have hint_le : ∀ n : ℕ, ∫ t in Iic (0 : ℝ), ‖(FLp : ℝ → ℂ) t‖ ^ 2 ≤
        ‖FLp - (hfn_mem n).toLp (fn n)‖ ^ 2 := fun n ↦ by
      have hae : (fun t : ℝ ↦ ‖(FLp : ℝ → ℂ) t‖ ^ 2) =ᵐ[volume.restrict (Iic (0 : ℝ))]
          fun t : ℝ ↦ ‖((FLp - (hfn_mem n).toLp (fn n) : Lp ℂ 2 volume) : ℝ → ℂ) t‖ ^ 2 := by
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub FLp ((hfn_mem n).toLp (fn n))),
          ae_restrict_of_ae (hfn_mem n).coeFn_toLp, ae_restrict_mem measurableSet_Iic] with
          t h1 h2 (ht : t ≤ 0)
        have hfn0 : fn n t = 0 := indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from not_lt.mpr ht) _
        rw [h1, Pi.sub_apply, h2, hfn0, sub_zero]
      rw [setIntegral_congr_ae measurableSet_Iic (ae_restrict_iff' measurableSet_Iic |>.mp hae),
        ← Lp.integral_norm_sq_eq_norm_sq]
      exact setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm
        (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)) (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hlim0 : Tendsto (fun n : ℕ ↦ ‖FLp - (hfn_mem n).toLp (fn n)‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ ‖(hfn_mem n).toLp (fn n) - FLp‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hfn_tendsto
      simpa [norm_sub_rev] using h1.pow 2
    have hzero_int : ∫ t in Iic (0 : ℝ), ‖(FLp : ℝ → ℂ) t‖ ^ 2 = 0 :=
      le_antisymm (ge_of_tendsto' hlim0 hint_le)
        (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ sq_nonneg _)
    have hsq_int : IntegrableOn (fun t : ℝ ↦ ‖(FLp : ℝ → ℂ) t‖ ^ 2) (Iic (0 : ℝ)) volume :=
      ((memLp_two_iff_integrable_sq_norm
        (Lp.aestronglyMeasurable FLp)).mp (Lp.memLp FLp)).integrableOn
    have h0 := (ae_restrict_iff' measurableSet_Iic).mp
      ((setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ ↦ sq_nonneg _) hsq_int).mp hzero_int)
    filter_upwards [h0] with t ht hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (ht hle))
  let σ₀ : ℝ → ℂ := (FLp : ℝ → ℂ)
  have hσ₀_mem : MemLp σ₀ 2 (volume.restrict (Ioi (0 : ℝ))) := (Lp.memLp FLp).restrict (Ioi (0 : ℝ))
  have hopen : ∀ z ∈ Complex.openRightHalfPlane, G z = Complex.halfPlaneLaplaceExt σ₀ z := by
    intro z hz
    rw [Complex.halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hz]
    have hlim_G : Tendsto (fun n : ℕ ↦ Gn n z) atTop (𝓝 (G z)) := by
      have hden_t : Tendsto (fun n : ℕ ↦ (1 : ℂ) + ((ε n : ℝ) : ℂ) * z) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          ((Complex.continuous_ofReal.tendsto 0 |>.comp hε_tendsto).mul tendsto_const_nhds)
      have hd := (tendsto_const_nhds (x := G z)).div hden_t one_ne_zero
      rw [div_one] at hd
      exact hd.congr fun _ ↦ rfl
    have hlim_L : Tendsto (fun n : ℕ ↦ Complex.halfPlaneLaplace (σ n) z) atTop
        (𝓝 (Complex.halfPlaneLaplace σ₀ z)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim_bd : Tendsto (fun n : ℕ ↦ (2 * z.re) ^ (-(1 / 2 : ℝ)) *
          ‖(hfn_mem n).toLp (fn n) - FLp‖) atTop (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hfn_tendsto).const_mul
          ((2 * z.re) ^ (-(1 / 2 : ℝ)))
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim_bd
      rw [← Complex.halfPlaneLaplace_sub (hσ_mem n) hσ₀_mem hz]
      refine (Complex.norm_halfPlaneLaplace_le ((hσ_mem n).sub hσ₀_mem) hz).trans ?_
      have h2z : 0 ≤ 2 * z.re := by
        have := Complex.mem_openRightHalfPlane_iff.mp hz; linarith
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h2z (-(1 / 2 : ℝ)))
      have hsq_le : ∫ t in Ioi (0 : ℝ), ‖σ n t - σ₀ t‖ ^ 2 ≤
          ‖(hfn_mem n).toLp (fn n) - FLp‖ ^ 2 := by
        have hae : (fun t : ℝ ↦ ‖σ n t - σ₀ t‖ ^ 2) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
            fun t : ℝ ↦ ‖(((hfn_mem n).toLp (fn n) - FLp : Lp ℂ 2 volume) : ℝ → ℂ) t‖ ^ 2 := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub ((hfn_mem n).toLp (fn n)) FLp),
            ae_restrict_of_ae (hfn_mem n).coeFn_toLp, ae_restrict_mem measurableSet_Ioi] with
            t h1 h2 (ht : 0 < t)
          rw [h1, Pi.sub_apply, h2, show fn n t = σ n t from indicator_of_mem ht (σ n)]
        rw [setIntegral_congr_ae measurableSet_Ioi (ae_restrict_iff' measurableSet_Ioi |>.mp hae),
          ← Lp.integral_norm_sq_eq_norm_sq]
        exact setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm
          (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)) (ae_of_all _ fun _ ↦ sq_nonneg _)
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (norm_nonneg _))
    exact tendsto_nhds_unique hlim_G (hlim_L.congr fun n ↦ (hσ_rep n z hz).symm)
  have hbdry : ∀ᵐ y : ℝ, G (Complex.I * (y : ℂ)) =
      Complex.halfPlaneLaplaceExt σ₀ (Complex.I * (y : ℂ)) := by
    have hF_eq : Lp.fourierTransformₗᵢ ℝ ℂ
        (((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hσ₀_mem).toLp
          (Set.indicator (Ioi (0 : ℝ)) σ₀)) = hH_mem.toLp H := by
      have hind_eq : ((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
          hσ₀_mem).toLp (Set.indicator (Ioi (0 : ℝ)) σ₀) = FLp := by
        apply Lp.ext
        filter_upwards [((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
          hσ₀_mem).coeFn_toLp, hFLp_zero_Iic] with t h1 h2
        rw [h1]
        by_cases ht : 0 < t
        · exact indicator_of_mem ht σ₀
        · rw [indicator_of_notMem ht, h2 (not_lt.mp ht)]
      rw [hind_eq]
      exact (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _
    have hqmp_div : QuasiMeasurePreserving (fun y : ℝ ↦ y / (2 * Real.pi)) volume volume :=
      ⟨by fun_prop, by
        have h1 : (fun y : ℝ ↦ y / (2 * Real.pi)) = fun y : ℝ ↦ (2 * Real.pi)⁻¹ • y := by
          ext y; simp [div_eq_mul_inv, mul_comm]
        rw [h1, Measure.map_addHaar_smul volume (inv_ne_zero Real.two_pi_pos.ne')]
        exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
    filter_upwards [hqmp_div.ae_eq_comp hH_mem.coeFn_toLp] with y hy
    simp only [Function.comp_apply] at hy
    rw [Complex.halfPlaneLaplaceExt_imagAxisParam, halfPlaneLaplaceBoundary_eq_fourier hσ₀_mem,
      hF_eq, hy]
    simp only [H]
    congr 2
    field_simp [Real.two_pi_pos.ne']
  exact isInHalfPlaneHardy_of_eq_open_of_ae_boundary
    (Complex.isInHalfPlaneHardy_halfPlaneLaplaceExt hσ₀_mem) hopen hbdry

/-- **Cauchy derivative bound on a unit disk**: if $F : \mathbb{C} \to \mathbb{C}$ is entire and
bounded by $M$ on the closed unit disk $\overline{B(c, 1)}$, then
$\|F^{(k)}(c)\| \le k! \, M$ for every $k \in \mathbb{N}$. -/
theorem norm_iteratedDeriv_le_factorial_mul_of_ball {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {c : ℂ} {M : ℝ} (hM : ∀ z ∈ Metric.closedBall c 1, ‖F z‖ ≤ M) (k : ℕ) :
    ‖iteratedDeriv k F c‖ ≤ (k.factorial : ℝ) * M := by
  have hci := hF.differentiableOn.circleIntegral_one_div_sub_center_pow_smul (c := c) (R := 1)
    one_pos k
  have hbd : ‖∮ z in C(c, (1 : ℝ)), (1 / (z - c) ^ (k + 1)) • F z‖ ≤ 2 * Real.pi * 1 * M := by
    refine circleIntegral.norm_integral_le_of_norm_le_const zero_le_one fun z hz ↦ ?_
    have hzc : ‖z - c‖ = 1 := by simpa [Complex.dist_eq] using Metric.mem_sphere.mp hz
    have hmem : z ∈ Metric.closedBall c 1 := Metric.sphere_subset_closedBall hz
    simp only [smul_eq_mul, one_div, norm_mul, norm_inv, norm_pow, hzc, one_pow, inv_one, one_mul]
    exact hM z hmem
  rw [hci, smul_eq_mul, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
    Complex.norm_natCast] at hbd
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hfac] at hbd
  have hmul : 2 * Real.pi * ‖iteratedDeriv k F c‖ ≤ 2 * Real.pi * ((k.factorial : ℝ) * M) := by
    linarith
  exact le_of_mul_le_mul_left hmul h2pi

end LaplaceHelpers

/-! ### Left and right half-plane Hardy–Sobolev spaces $H^{2N, 2}(\mathbb{C}_{< b})$ -/

section HalfPlaneHardySobolev

/-- Membership in the left half-plane Hardy–Sobolev space $H^{2N, 2}(\mathbb{C}_{< b})$:
$\Phi : \mathbb{C} \to \mathbb{C}$ is holomorphic on
$\mathbb{C}_{< b} = \{s : \mathrm{Re}(s) < b\}$ and for every $0 \le k \le N$, the reflected
$k$-th derivative $z \mapsto (\partial_s^k \Phi)(b - z)$ agrees on $\mathbb{C}_+$ with a
Hardy function $G_k \in H^2(\mathbb{C}_+)$. -/
def IsInLeftHalfPlaneHardySobolev (b : ℝ) (N : ℕ) (Φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Φ {s : ℂ | s.re < b} ∧
    ∀ k : ℕ, k ≤ N → ∃ G : ℂ → ℂ, Complex.IsInHalfPlaneHardy G ∧
      ∀ z ∈ Complex.openRightHalfPlane, iteratedDeriv k Φ ((b : ℂ) - z) = G z

/-- Definitional unfolding of `IsInLeftHalfPlaneHardySobolev b N Φ`. -/
theorem isInLeftHalfPlaneHardySobolev_def (b : ℝ) (N : ℕ) (Φ : ℂ → ℂ) :
    IsInLeftHalfPlaneHardySobolev b N Φ ↔
      DifferentiableOn ℂ Φ {s : ℂ | s.re < b} ∧
        ∀ k : ℕ, k ≤ N → ∃ G : ℂ → ℂ, Complex.IsInHalfPlaneHardy G ∧
          ∀ z ∈ Complex.openRightHalfPlane, iteratedDeriv k Φ ((b : ℂ) - z) = G z :=
  Iff.rfl

/-- Membership in the right half-plane Hardy–Sobolev space $H^{2N, 2}(\mathbb{C}_{> b})$:
$\Phi : \mathbb{C} \to \mathbb{C}$ is holomorphic on
$\mathbb{C}_{> b} = \{s : \mathrm{Re}(s) > b\}$ and for every $0 \le k \le N$, the shifted
$k$-th derivative $z \mapsto (\partial_s^k \Phi)(b + z)$ agrees on $\mathbb{C}_+$ with a
Hardy function $G_k \in H^2(\mathbb{C}_+)$. -/
def IsInRightHalfPlaneHardySobolev (b : ℝ) (N : ℕ) (Φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Φ {s : ℂ | b < s.re} ∧
    ∀ k : ℕ, k ≤ N → ∃ G : ℂ → ℂ, Complex.IsInHalfPlaneHardy G ∧
      ∀ z ∈ Complex.openRightHalfPlane, iteratedDeriv k Φ ((b : ℂ) + z) = G z

/-- Definitional unfolding of `IsInRightHalfPlaneHardySobolev b N Φ`. -/
theorem isInRightHalfPlaneHardySobolev_def (b : ℝ) (N : ℕ) (Φ : ℂ → ℂ) :
    IsInRightHalfPlaneHardySobolev b N Φ ↔
      DifferentiableOn ℂ Φ {s : ℂ | b < s.re} ∧
        ∀ k : ℕ, k ≤ N → ∃ G : ℂ → ℂ, Complex.IsInHalfPlaneHardy G ∧
          ∀ z ∈ Complex.openRightHalfPlane, iteratedDeriv k Φ ((b : ℂ) + z) = G z :=
  Iff.rfl

/-- The bundled left half-plane Hardy–Sobolev Hilbert space $H^{2N, 2}(\mathbb{C}_{< b})$,
realized as the closed subspace `bLineHardySobolevUpperSubmodule b N 1` of
$\mathrm{HS}_b^{2N, 2}(\mathbb{C})$. -/
abbrev LeftHalfPlaneHardySobolev (b : ℝ) (N : ℕ) : Submodule ℂ (BLineHardySobolev b N) :=
  bLineHardySobolevUpperSubmodule b N 1

/-- Linear isometric isomorphism
$M_{\rho_{1,+}} W_b^{2N, 2}(\mathbb{R}_{>0}) \simeq_{\ell i} H^{2N, 2}(\mathbb{C}_{< b})$
induced by the Mellin transform. -/
def mellinLeftHalfPlaneEquiv (b : ℝ) (N : ℕ) :
    bLineSobolevUpperSubmodule b N 1 ≃ₗᵢ[ℂ] LeftHalfPlaneHardySobolev b N :=
  bLineMellinUpperEquiv b N 1

/-- Underlying `BLineHardySobolev b N` coercion of `mellinLeftHalfPlaneEquiv`. -/
@[simp]
theorem mellinLeftHalfPlaneEquiv_coe (b : ℝ) (N : ℕ) (f : bLineSobolevUpperSubmodule b N 1) :
    (mellinLeftHalfPlaneEquiv b N f : BLineHardySobolev b N) = bLineMellinEquiv b N f.1 := rfl

/-- Canonical holomorphic extension of $\Phi \in H^{2N, 2}(\mathbb{C}_{< b})$ to the left
half-plane $\overline{\mathbb{C}_{< b}}$ via the unilateral Laplace–Mellin transform. -/
def leftHalfPlaneHardySobolevExt {b : ℝ} {N : ℕ} (Φ : LeftHalfPlaneHardySobolev b N) (s : ℂ) : ℂ :=
  Complex.halfPlaneLaplaceExt (Φ.1.toLogPolyLp : ℝ → ℂ) ((b : ℂ) - s)

theorem leftHalfPlaneHardySobolevExt_def {b : ℝ} {N : ℕ} (Φ : LeftHalfPlaneHardySobolev b N)
    (s : ℂ) :
    leftHalfPlaneHardySobolevExt Φ s =
      Complex.halfPlaneLaplaceExt (Φ.1.toLogPolyLp : ℝ → ℂ) ((b : ℂ) - s) := rfl

/-- Inside the open left half-plane $\mathrm{Re}(s) < b$, `leftHalfPlaneHardySobolevExt Φ s`
equals the unilateral Laplace integral `Complex.halfPlaneLaplace`. -/
@[simp]
theorem leftHalfPlaneHardySobolevExt_of_re_lt {b : ℝ} {N : ℕ} (Φ : LeftHalfPlaneHardySobolev b N)
    {s : ℂ} (hs : s.re < b) :
    leftHalfPlaneHardySobolevExt Φ s =
      Complex.halfPlaneLaplace (Φ.1.toLogPolyLp : ℝ → ℂ) ((b : ℂ) - s) := by
  rw [leftHalfPlaneHardySobolevExt_def]
  exact Complex.halfPlaneLaplaceExt_of_mem_openRightHalfPlane _
    (by rw [Complex.mem_openRightHalfPlane_iff, sub_re, ofReal_re]; linarith)

/-- For $\Phi \in H^{2N, 2}(\mathbb{C}_{< b})$, its inverse $b$-line Fourier transform
$g = \Phi.\mathrm{toLogPolyLp}$ vanishes almost everywhere on $(-\infty, 0]$. -/
theorem leftHalfPlaneHardySobolev_toLogPoly_ae_zero_Iic {b : ℝ} {N : ℕ}
    (Φ : LeftHalfPlaneHardySobolev b N) :
    ∀ᵐ ξ ∂volume, ξ ≤ 0 → (Φ.1.toLogPolyLp : ℝ → ℂ) ξ = 0 := by
  rcases Φ.2 with ⟨f, hf, hfeq⟩
  have hf_zero := (mem_bLineSobolevSupportSubmodule_iff_ae_zero_compl _).mp hf
  have hlog_eq : Φ.1.toLogPolyLp = bLineSobolevLogEquiv b N f := by
    have hfeq' : bLineMellinEquiv b N f = Φ.1 := hfeq
    rw [← hfeq', toLogPolyLp_bLineMellinEquiv]
  have hpull := (volume_ac_logPolyMeasure N).ae_le (ae_comp_exp_of_ae_bLineSobolev hf_zero)
  have hcoe := (volume_ac_logPolyMeasure N).ae_eq (coeFn_bLineSobolevLogEquiv b N f)
  have hne0 : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hpull, hcoe, hne0] with ξ hξ1 hξ2 hξ0 hle
  rw [hlog_eq, hξ2]
  have hlt : ξ < 0 := lt_of_le_of_ne hle hξ0
  have hexp_lt : Real.exp ξ < 1 := Real.exp_lt_one_iff.mpr hlt
  have hnot : Real.exp ξ ∉ Ici ((1 : ℝ)⁻¹) := by simp [not_le.mpr hexp_lt]
  rw [hξ1 hnot, mul_zero]

/-- **Boundary-trace compatibility on the $b$-line**: for every
$\Phi \in H^{2N, 2}(\mathbb{C}_{< b})$, the boundary restriction
$y \mapsto \Phi(b + i y)$ of its holomorphic extension agrees almost everywhere with the
underlying $b$-line $L^2$ function `Φ.1.toLp`. -/
theorem leftHalfPlaneHardySobolevExt_boundary_ae {b : ℝ} {N : ℕ}
    (Φ : LeftHalfPlaneHardySobolev b N) :
    ∀ᵐ (y : ℝ) ∂mellinVerticalMeasure,
      leftHalfPlaneHardySobolevExt Φ ((b : ℂ) + (y : ℂ) * Complex.I) = (Φ.1.toLp : ℝ → ℂ) y := by
  let g : ℝ → ℂ := (Φ.1.toLogPolyLp : ℝ → ℂ)
  have hg_vol : MemLp g 2 volume :=
    (memLp_pow_mul_of_memLp_logPolyMeasure (Lp.memLp Φ.1.toLogPolyLp) (Nat.zero_le N)).ae_eq
      (ae_of_all _ fun ξ ↦ by simp [g])
  have hg_Ioi : MemLp g 2 (volume.restrict (Ioi (0 : ℝ))) := hg_vol.restrict (Ioi (0 : ℝ))
  have hind_eq : ((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
      hg_Ioi).toLp (Set.indicator (Ioi (0 : ℝ)) g) = bLineFourierEquiv.symm Φ.1.toLp := by
    apply Lp.ext
    have hcoe := (volume_ac_logPolyMeasure N).ae_eq Φ.1.memLp_fourierInv_logPolyMeasure.coeFn_toLp
    filter_upwards [((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
      hg_Ioi).coeFn_toLp, leftHalfPlaneHardySobolev_toLogPoly_ae_zero_Iic Φ, hcoe] with
      ξ h1 hzero h2
    rw [h1]
    by_cases hξ : 0 < ξ
    · rw [indicator_of_mem hξ]; exact h2
    · rw [indicator_of_notMem hξ, ← hzero (not_lt.mp hξ)]; exact h2
  have hF_eq : Lp.fourierTransformₗᵢ ℝ ℂ
      (((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hg_Ioi).toLp
        (Set.indicator (Ioi (0 : ℝ)) g)) = rescaleToBLineEquiv.symm Φ.1.toLp := by
    rw [hind_eq]
    have hsymm : bLineFourierEquiv.symm Φ.1.toLp =
        (Lp.fourierTransformₗᵢ ℝ ℂ).symm (rescaleToBLineEquiv.symm Φ.1.toLp) := rfl
    rw [hsymm, LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [measurePreserving_neg_div_two_pi.quasiMeasurePreserving.ae_eq_comp
    (coeFn_rescaleToBLineEquiv_symm Φ.1.toLp)] with y hy
  simp only [Function.comp_apply] at hy
  have hsub : (b : ℂ) - ((b : ℂ) + (y : ℂ) * Complex.I) = Complex.I * ((-y : ℝ) : ℂ) := by
    push_cast; ring
  rw [leftHalfPlaneHardySobolevExt_def, hsub, Complex.halfPlaneLaplaceExt_imagAxisParam,
    halfPlaneLaplaceBoundary_eq_fourier hg_Ioi, hF_eq, hy]
  congr 1
  field_simp [Real.two_pi_pos.ne']

/-- **Forward theorem for $H^{2N, 2}(\mathbb{C}_{< b})$**: for every
$\Phi \in H^{2N, 2}(\mathbb{C}_{< b})$, its holomorphic extension `leftHalfPlaneHardySobolevExt Φ`
belongs to `IsInLeftHalfPlaneHardySobolev b N`. -/
theorem isInLeftHalfPlaneHardySobolev_ext {b : ℝ} {N : ℕ} (Φ : LeftHalfPlaneHardySobolev b N) :
    IsInLeftHalfPlaneHardySobolev b N (leftHalfPlaneHardySobolevExt Φ) := by
  let g : ℝ → ℂ := (Φ.1.toLogPolyLp : ℝ → ℂ)
  have hg_lp : MemLp g 2 (logPolyMeasure N) := Lp.memLp Φ.1.toLogPolyLp
  have hg_Ioi : MemLp g 2 (volume.restrict (Ioi (0 : ℝ))) :=
    ((memLp_pow_mul_of_memLp_logPolyMeasure hg_lp (Nat.zero_le N)).ae_eq
      (ae_of_all _ fun ξ ↦ by simp)).restrict (Ioi (0 : ℝ))
  have hdiff : DifferentiableOn ℂ (leftHalfPlaneHardySobolevExt Φ) {s : ℂ | s.re < b} := by
    intro s hs
    have hs_lt : s.re < b := hs
    have hre : ((b : ℂ) - s) ∈ Complex.openRightHalfPlane := by
      rw [Complex.mem_openRightHalfPlane_iff, sub_re, ofReal_re]
      linarith
    have hlap_diff : DifferentiableAt ℂ (Complex.halfPlaneLaplace g) ((b : ℂ) - s) :=
      (Complex.differentiableOn_halfPlaneLaplace hg_Ioi).differentiableAt
        (Complex.isOpen_openRightHalfPlane.mem_nhds hre)
    have hcomp : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.halfPlaneLaplace g ((b : ℂ) - w)) s :=
      hlap_diff.comp s ((differentiableAt_const (b : ℂ)).sub differentiableAt_id)
    have hopen : IsOpen {w : ℂ | w.re < b} := isOpen_lt Complex.continuous_re continuous_const
    have heq : leftHalfPlaneHardySobolevExt Φ =ᶠ[𝓝 s]
        fun w : ℂ ↦ Complex.halfPlaneLaplace g ((b : ℂ) - w) := by
      filter_upwards [hopen.mem_nhds hs] with w (hw : w.re < b)
      have hw_re : ((b : ℂ) - w) ∈ Complex.openRightHalfPlane := by
        rw [Complex.mem_openRightHalfPlane_iff, sub_re, ofReal_re]; linarith
      exact halfPlaneLaplaceExt_of_mem_openRightHalfPlane g hw_re
    exact (hcomp.congr_of_eventuallyEq heq).differentiableWithinAt
  refine ⟨hdiff, fun k hk ↦ ?_⟩
  have hgk : MemLp (fun t : ℝ ↦ ((t : ℂ) ^ k) * g t) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    (memLp_pow_mul_of_memLp_logPolyMeasure hg_lp hk).restrict (Ioi (0 : ℝ))
  refine ⟨Complex.halfPlaneLaplaceExt (fun t : ℝ ↦ ((t : ℂ) ^ k) * g t),
    Complex.isInHalfPlaneHardy_halfPlaneLaplaceExt hgk, fun z hz ↦ ?_⟩
  rw [halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hz]
  have hcomp : ∀ w ∈ Complex.openRightHalfPlane,
      leftHalfPlaneHardySobolevExt Φ ((b : ℂ) - w) = Complex.halfPlaneLaplace g w := fun w hw ↦ by
    rw [leftHalfPlaneHardySobolevExt_def, sub_sub_cancel,
      halfPlaneLaplaceExt_of_mem_openRightHalfPlane g hw]
  have hshift := iteratedDeriv_comp_const_sub k (leftHalfPlaneHardySobolevExt Φ) (b : ℂ) z
  have hnhds : (fun w : ℂ ↦ leftHalfPlaneHardySobolevExt Φ ((b : ℂ) - w)) =ᶠ[𝓝 z]
      Complex.halfPlaneLaplace g := by
    filter_upwards [Complex.isOpen_openRightHalfPlane.mem_nhds hz] with w hw
    exact hcomp w hw
  rw [hnhds.iteratedDeriv_eq k, iteratedDeriv_halfPlaneLaplace hg_lp hk hz] at hshift
  have hmul := congrArg (fun c : ℂ ↦ ((-1 : ℂ) ^ k) * c) hshift.symm
  rw [← mul_assoc, ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, one_pow, one_mul] at hmul
  rw [hmul, ← Complex.halfPlaneLaplace_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  have hpow : (-1 : ℂ) ^ k * (-t : ℂ) ^ k = (t : ℂ) ^ k := by rw [← mul_pow]; ring_nf
  calc
    (-1 : ℂ) ^ k * ((-t : ℂ) ^ k * g t) * Complex.exp (-z * (t : ℂ))
        = ((-1 : ℂ) ^ k * (-t : ℂ) ^ k) * g t * Complex.exp (-z * (t : ℂ)) := by ring
    _ = (t : ℂ) ^ k * g t * Complex.exp (-z * (t : ℂ)) := by rw [hpow]

private lemma exists_laplace_moments_of_isInLeftHalfPlaneHardySobolev {b : ℝ} {N : ℕ} {Φ : ℂ → ℂ}
    (hΦ : IsInLeftHalfPlaneHardySobolev b N Φ) :
    ∃ σ₀ : ℝ → ℂ,
      (∀ k : ℕ, k ≤ N →
        MemLp (fun ξ : ℝ ↦ ((ξ : ℂ) ^ k) * σ₀ ξ) 2 (volume.restrict (Ioi (0 : ℝ))) ∧
        ∀ z ∈ Complex.openRightHalfPlane,
          iteratedDeriv k Φ ((b : ℂ) - z) =
            Complex.halfPlaneLaplace (fun ξ : ℝ ↦ ((ξ : ℂ) ^ k) * σ₀ ξ) z) := by
  have hG : ∀ k : ℕ, k ≤ N →
      ∃ σ : ℝ → ℂ, MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))) ∧
        (∀ z ∈ Complex.openRightHalfPlane,
          iteratedDeriv k Φ ((b : ℂ) - z) = Complex.halfPlaneLaplace σ z) := fun k hk ↦ by
    obtain ⟨G, hG_hardy, hG_eq⟩ := hΦ.2 k hk
    obtain ⟨σ, hσ_mem, hσ_rep, _, _, _⟩ := Complex.paleyWiener_converse hG_hardy
    exact ⟨σ, hσ_mem, fun z hz ↦ (hG_eq z hz).trans (hσ_rep z hz)⟩
  obtain ⟨σ₀, hσ₀_mem, hσ₀_rep⟩ := hG 0 (Nat.zero_le N)
  refine ⟨σ₀, fun k hk ↦ ?_⟩
  induction k with
  | zero =>
    refine ⟨hσ₀_mem.ae_eq (ae_of_all _ fun ξ ↦ by simp), fun z hz ↦ ?_⟩
    simpa [Complex.halfPlaneLaplace_def] using hσ₀_rep z hz
  | succ m ih =>
    obtain ⟨hmem_m, hrep_m⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨σm1, hσm1_mem, hσm1_rep⟩ := hG (m + 1) hk
    have hlap_eq : ∀ z ∈ Complex.openRightHalfPlane,
        Complex.halfPlaneLaplace (fun t : ℝ ↦ (t : ℂ) * (((t : ℂ) ^ m) * σ₀ t)) z =
          Complex.halfPlaneLaplace σm1 z := fun z hz ↦ by
      have hnhds : (fun w : ℂ ↦ iteratedDeriv m Φ ((b : ℂ) - w)) =ᶠ[𝓝 z]
          Complex.halfPlaneLaplace (fun t : ℝ ↦ ((t : ℂ) ^ m) * σ₀ t) := by
        filter_upwards [Complex.isOpen_openRightHalfPlane.mem_nhds hz] with w hw
        exact hrep_m w hw
      have h1 : deriv (fun w : ℂ ↦ iteratedDeriv m Φ ((b : ℂ) - w)) z =
          -iteratedDeriv (m + 1) Φ ((b : ℂ) - z) := by
        have hsub : (fun w : ℂ ↦ iteratedDeriv m Φ ((b : ℂ) - w)) =
            fun w : ℂ ↦ iteratedDeriv m Φ ((-w) + (b : ℂ)) := by ext w; ring_nf
        rw [hsub, deriv_comp_neg (fun u : ℂ ↦ iteratedDeriv m Φ (u + (b : ℂ))) z,
          deriv_comp_add_const, ← iteratedDeriv_succ]
        congr 2; ring
      have h2 := (hasDerivAt_halfPlaneLaplace_of_memLp hmem_m hz).deriv
      have heqd : -iteratedDeriv (m + 1) Φ ((b : ℂ) - z) =
          Complex.halfPlaneLaplace (fun t : ℝ ↦ -(t : ℂ) * (((t : ℂ) ^ m) * σ₀ t)) z := by
        rw [← h1, hnhds.deriv_eq, h2]
      have hneg : Complex.halfPlaneLaplace (fun t : ℝ ↦ -(t : ℂ) * (((t : ℂ) ^ m) * σ₀ t)) z =
          -Complex.halfPlaneLaplace (fun t : ℝ ↦ (t : ℂ) * (((t : ℂ) ^ m) * σ₀ t)) z := by
        rw [← Complex.halfPlaneLaplace_neg]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp [neg_mul]
      rw [hneg, hσm1_rep z hz] at heqd
      exact neg_injective heqd.symm
    have hae := ae_eq_Ioi_of_halfPlaneLaplace_mul_eq hmem_m hσm1_mem hlap_eq
    have hae' : (fun ξ : ℝ ↦ ((ξ : ℂ) ^ (m + 1)) * σ₀ ξ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] σm1 := by
      filter_upwards [hae] with ξ hξ
      simpa [pow_succ', mul_assoc] using hξ
    refine ⟨hσm1_mem.ae_eq hae'.symm, fun z hz ↦ ?_⟩
    rw [hσm1_rep z hz, Complex.halfPlaneLaplace_congr_ae hae'.symm]

/-- **Converse Paley–Wiener theorem for $H^{2N, 2}(\mathbb{C}_{< b})$**: every holomorphic function
$\Phi$ in `IsInLeftHalfPlaneHardySobolev b N` is represented on $\mathbb{C}_{< b}$ as the
holomorphic extension `leftHalfPlaneHardySobolevExt Ψ` of a unique element
$\Psi \in \mathrm{LeftHalfPlaneHardySobolev}\; b\; N$. -/
theorem exists_leftHalfPlaneHardySobolev_of_isIn {b : ℝ} {N : ℕ} {Φ : ℂ → ℂ}
    (hΦ : IsInLeftHalfPlaneHardySobolev b N Φ) :
    ∃! Ψ : LeftHalfPlaneHardySobolev b N,
      ∀ s : ℂ, s.re < b → Φ s = leftHalfPlaneHardySobolevExt Ψ s := by
  obtain ⟨σ₀, hσ₀⟩ := exists_laplace_moments_of_isInLeftHalfPlaneHardySobolev hΦ
  let g : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ)) σ₀
  have hg_mem_log : MemLp g 2 (logPolyMeasure N) := by
    have h0_mem : MemLp σ₀ 2 (volume.restrict (Ioi (0 : ℝ))) :=
      (hσ₀ 0 (Nat.zero_le N)).1.ae_eq (ae_of_all _ fun ξ ↦ by simp)
    have hmeas_vol : AEStronglyMeasurable g volume :=
      ((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
        h0_mem).aestronglyMeasurable
    have hac_lp_vol : logPolyMeasure N ≪ volume := by
      rw [logPolyMeasure_def]; exact withDensity_absolutelyContinuous volume _
    have hmeas_lp : AEStronglyMeasurable g (logPolyMeasure N) := hmeas_vol.mono_ac hac_lp_vol
    refine (memLp_two_iff_integrable_sq_norm hmeas_lp).mpr ?_
    have hmw : Measurable (fun ξ ↦ ENNReal.ofReal (logPolyWeight N ξ)) :=
      ENNReal.measurable_ofReal.comp (measurable_logPolyWeight N)
    rw [logPolyMeasure_def, integrable_withDensity_iff_integrable_smul₀' hmw.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hterm : ∀ k ∈ Finset.range (N + 1),
        Integrable (fun ξ : ℝ ↦ ξ ^ (2 * k) * ‖g ξ‖ ^ 2) volume := fun k hk ↦ by
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hmk := (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
        (hσ₀ k hkN).1
      have hsq := (memLp_two_iff_integrable_sq_norm hmk.aestronglyMeasurable).mp hmk
      refine hsq.congr (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      by_cases hξ : ξ ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hξ, show g ξ = σ₀ ξ by simp [g, hξ], norm_mul, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, ← pow_mul, mul_comm k 2, pow_mul,
          sq_abs, ← pow_mul]
      · simp [g, hξ]
    have hsum := integrable_finsetSum (Finset.range (N + 1)) hterm
    refine hsum.congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (logPolyWeight_nonneg N ξ), logPolyWeight_def,
      Finset.sum_mul]
  let gLp : Lp ℂ 2 (logPolyMeasure N) := hg_mem_log.toLp g
  let f : BLineSobolevSpace b N := (bLineSobolevLogEquiv b N).symm gLp
  have hf_mem : f ∈ bLineSobolevUpperSubmodule b N 1 := by
    rw [mem_bLineSobolevUpperSubmodule_iff_ae_zero_compl]
    have h1 := coeFn_bLineSobolevLogEquiv_symm b N gLp
    have h2 := ae_comp_log_of_ae_logPoly (b := b) (N := N) hg_mem_log.coeFn_toLp
    filter_upwards [h1, h2, ae_pos_bLinePolyMeasure b N] with t ht1 ht2 htpos hnot
    rw [ht1, ite_eq_left_iff.mpr (fun h ↦ (h htpos).elim), ht2]
    have ht_lt1 : t < 1 := by simpa using hnot
    have hlog_neg : Real.log t < 0 := Real.log_neg htpos ht_lt1
    have hnot_Ioi : Real.log t ∉ Ioi (0 : ℝ) := not_lt.mpr hlog_neg.le
    simp [g, indicator_of_notMem hnot_Ioi]
  let Ψ : LeftHalfPlaneHardySobolev b N := ⟨bLineMellinEquiv b N f, ⟨f, hf_mem, rfl⟩⟩
  have hΨ_log : Ψ.1.toLogPolyLp = gLp := by
    dsimp only [Ψ, f]
    rw [toLogPolyLp_bLineMellinEquiv, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨Ψ, fun s hs ↦ ?_, fun Ψ' hΨ' ↦ ?_⟩
  · have hre : ((b : ℂ) - s) ∈ Complex.openRightHalfPlane := by
      rw [Complex.mem_openRightHalfPlane_iff, sub_re, ofReal_re]; linarith
    have h0 := (hσ₀ 0 (Nat.zero_le N)).2 ((b : ℂ) - s) hre
    rw [iteratedDeriv_zero, sub_sub_cancel] at h0
    rw [h0, leftHalfPlaneHardySobolevExt_def, halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hre,
      hΨ_log]
    refine congrFun (Complex.halfPlaneLaplace_congr_ae ?_) ((b : ℂ) - s)
    have hcoe := ((volume_ac_logPolyMeasure N).ae_eq hg_mem_log.coeFn_toLp).restrict
      (s := Ioi (0 : ℝ))
    filter_upwards [hcoe, ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with ξ hξ hpos
    rw [hξ]; simp [g, hpos]
  · apply Subtype.ext
    apply BLineHardySobolev.toLogPolyLp_injective
    apply Lp.ext
    have h1 := leftHalfPlaneHardySobolev_toLogPoly_ae_zero_Iic Ψ'
    have h2 := leftHalfPlaneHardySobolev_toLogPoly_ae_zero_Iic Ψ
    have hlap_eq : ∀ z ∈ Complex.openRightHalfPlane,
        Complex.halfPlaneLaplace (Ψ'.1.toLogPolyLp : ℝ → ℂ) z =
          Complex.halfPlaneLaplace (Ψ.1.toLogPolyLp : ℝ → ℂ) z := fun z hz ↦ by
      have hz0 : 0 < z.re := Complex.mem_openRightHalfPlane_iff.mp hz
      have hs : ((b : ℂ) - z).re < b := by simp [hz0]
      have heq1 := hΨ' ((b : ℂ) - z) hs
      have heq2 : Φ ((b : ℂ) - z) = leftHalfPlaneHardySobolevExt Ψ ((b : ℂ) - z) := by
        have h0 := (hσ₀ 0 (Nat.zero_le N)).2 z hz
        rw [iteratedDeriv_zero] at h0
        rw [h0, leftHalfPlaneHardySobolevExt_def, sub_sub_cancel,
          halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hz, hΨ_log]
        refine congrFun (Complex.halfPlaneLaplace_congr_ae ?_) z
        have hcoe := ((volume_ac_logPolyMeasure N).ae_eq hg_mem_log.coeFn_toLp).restrict
          (s := Ioi (0 : ℝ))
        filter_upwards [hcoe, ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with ξ hξ hpos
        rw [hξ]; simp [g, hpos]
      have hcomb := heq1.symm.trans heq2
      rw [leftHalfPlaneHardySobolevExt_def, leftHalfPlaneHardySobolevExt_def, sub_sub_cancel,
        halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hz,
        halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hz] at hcomb
      exact hcomb
    have hmem1 : MemLp (Ψ'.1.toLogPolyLp : ℝ → ℂ) 2 (volume.restrict (Ioi (0 : ℝ))) :=
      ((memLp_pow_mul_of_memLp_logPolyMeasure (Lp.memLp Ψ'.1.toLogPolyLp) (Nat.zero_le N)).ae_eq
        (ae_of_all _ fun ξ ↦ by simp)).restrict (Ioi (0 : ℝ))
    have hmem2 : MemLp (Ψ.1.toLogPolyLp : ℝ → ℂ) 2 (volume.restrict (Ioi (0 : ℝ))) :=
      ((memLp_pow_mul_of_memLp_logPolyMeasure (Lp.memLp Ψ.1.toLogPolyLp) (Nat.zero_le N)).ae_eq
        (ae_of_all _ fun ξ ↦ by simp)).restrict (Ioi (0 : ℝ))
    have hae_pos := Complex.ae_eq_Ioi_of_halfPlaneLaplace_eq hmem1 hmem2 hlap_eq
    have hac_lp_vol : logPolyMeasure N ≪ volume := by
      rw [logPolyMeasure_def]; exact withDensity_absolutelyContinuous volume _
    refine hac_lp_vol.ae_eq ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hae_pos, h1, h2] with ξ hpos hz1 hz2
    by_cases hξ : 0 < ξ
    · exact hpos hξ
    · rw [hz1 (not_lt.mp hξ), hz2 (not_lt.mp hξ)]

end HalfPlaneHardySobolev

end HardySobolev
