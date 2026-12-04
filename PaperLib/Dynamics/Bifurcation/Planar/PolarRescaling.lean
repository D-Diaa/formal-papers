module

public import PaperLib.Dynamics.Bifurcation.Planar.NormalForm
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Polar Rescaling in Cubic Normal-Form Coordinates

Radial bifurcation rescaling $w = s R e^{i\theta}$ on the annulus $[3/4, 5/4] \times \mathbb{R}$
for a planar map $\widetilde{G}(w) = \lambda w + c_{21} w^2 \bar{w} + \widetilde{R}_4(w)$ in
cubic normal form with $|\lambda| = 1 + \delta$ ($\delta > 0$ small) and
$\mathrm{Re}(c_{21}/\lambda) \le -L_0 < 0$. Establishes uniform annular trapping, radial
contraction, angular monotonicity, cross-Lipschitz bounds, Graph Transform dominance inequalities
with $L = \sqrt{\sqrt{\delta}}$, and quantitative cubic normal-form inversion for subcritical
systems.

## Main declarations

- **Polar rescaling definitions & simp API**: `Dynamics.nsRadialScale`, `Dynamics.nsRescaledMap`,
  `Dynamics.nsPerturbationFactor`, `Dynamics.nsPolarRadius`, `Dynamics.nsPolarAngle`,
  `Dynamics.nsRescaledMap_zero`, `Dynamics.nsRescaledMap_one`,
  `Dynamics.nsPolarRadius_zero_radius`, `Dynamics.nsPolarAngle_zero_scale`.
- **Graph Transform dominance & normal-form inversion**:
  `Dynamics.nsPolar_graphTransform_hypotheses`, `Dynamics.isNonresonantNormalForm_inv`,
  `Dynamics.exists_inv_normalForm_estimates`.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set
open scoped NNReal Topology

section PolarRescaling

/-- Canonical radial rescaling factor
$s = \sqrt{(\|\lambda\| - 1) / (-\mathrm{Re}(c_{21}/\lambda))}$ balancing linear radial expansion
against cubic normal-form damping. -/
noncomputable def nsRadialScale (lam c₂₁ : ℂ) : ℝ :=
  Real.sqrt ((‖lam‖ - 1) / (-(c₂₁ / lam).re))

/-- Conjugated rescaled map $w \mapsto s^{-1} \widetilde{G}(s w)$ in polar-rescaled coordinates. -/
noncomputable def nsRescaledMap (G_tilde : ℂ → ℂ) (s : ℝ) (w : ℂ) : ℂ :=
  ((s⁻¹ : ℝ) : ℂ) * G_tilde ((s : ℂ) * w)

/-- Definitional expansion of `Dynamics.nsRescaledMap`. -/
theorem nsRescaledMap_def (G_tilde : ℂ → ℂ) (s : ℝ) (w : ℂ) :
    nsRescaledMap G_tilde s w = ((s⁻¹ : ℝ) : ℂ) * G_tilde ((s : ℂ) * w) := rfl

/-- Dimensionless complex perturbation factor
$Z(R, \theta) = 1 + (c_{21}/\lambda)(sR)^2 + (\widetilde{G}(w) - N(w))/(\lambda w)$
at $w = s R e^{i\theta}$. -/
noncomputable def nsPerturbationFactor (G_tilde : ℂ → ℂ) (lam c₂₁ : ℂ) (s R θ : ℝ) : ℂ :=
  let w : ℂ := ((s * R : ℝ) : ℂ) * Complex.exp (θ * Complex.I)
  1 + (c₂₁ / lam) * ((s * R : ℝ) : ℂ) ^ 2 +
    (G_tilde w - nfNormalForm lam c₂₁ w) / (lam * w)

/-- Lifted polar radial coordinate map $R'(R, \theta) = \|\lambda\| R \|Z(R, \theta)\|$. -/
noncomputable def nsPolarRadius (G_tilde : ℂ → ℂ) (lam c₂₁ : ℂ) (s R θ : ℝ) : ℝ :=
  ‖lam‖ * R * ‖nsPerturbationFactor G_tilde lam c₂₁ s R θ‖

/-- Lifted polar angular coordinate map
$\Phi'(R, \theta) = \theta + \arg(\lambda) + \arg(Z(R, \theta))$. -/
noncomputable def nsPolarAngle (G_tilde : ℂ → ℂ) (lam c₂₁ : ℂ) (s R θ : ℝ) : ℝ :=
  θ + Complex.arg lam + Complex.arg (nsPerturbationFactor G_tilde lam c₂₁ s R θ)

@[simp]
theorem nsRescaledMap_zero (G_tilde : ℂ → ℂ) (w : ℂ) :
    nsRescaledMap G_tilde 0 w = 0 := by
  simp [nsRescaledMap]

@[simp]
theorem nsRescaledMap_one (G_tilde : ℂ → ℂ) (w : ℂ) :
    nsRescaledMap G_tilde 1 w = G_tilde w := by
  simp [nsRescaledMap]

@[simp]
theorem nsPolarRadius_zero_radius (G_tilde : ℂ → ℂ) (lam c₂₁ : ℂ) (s θ : ℝ) :
    nsPolarRadius G_tilde lam c₂₁ s 0 θ = 0 := by
  simp [nsPolarRadius]

@[simp]
theorem nsPolarAngle_zero_scale (G_tilde : ℂ → ℂ) (lam c₂₁ : ℂ) (R θ : ℝ) :
    nsPolarAngle G_tilde lam c₂₁ 0 R θ = θ + Complex.arg lam := by
  simp [nsPolarAngle, nsPerturbationFactor]

private noncomputable def nsPolarPoint (s R θ : ℝ) : ℂ :=
  ((s * R : ℝ) : ℂ) * Complex.exp (θ * Complex.I)

private lemma nsPolarPoint_norm {s R : ℝ} (hs : 0 ≤ s) (hR : 0 ≤ R) (θ : ℝ) :
    ‖nsPolarPoint s R θ‖ = s * R := by
  rw [nsPolarPoint, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hs hR), Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma mvt_convex_1d {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {s : Set ℝ} {M : ℝ} (hs : Convex ℝ s) (hM : 0 ≤ M)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x (1 : ℝ)‖ ≤ M)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : ‖f x - f y‖ ≤ M * |x - y| := by
  simpa [Real.dist_eq] using hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u hu ↦ (hf u hu).1.hasFDerivAt.hasFDerivWithinAt)
    (fun u hu ↦ ContinuousLinearMap.opNorm_le_bound _ hM fun t ↦ by
      have ht : fderiv ℝ f u t = t • fderiv ℝ f u (1 : ℝ) := by rw [← map_smul]; simp
      rw [ht, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hf u hu).2 (abs_nonneg t)).trans_eq (mul_comm _ _)) hy hx

private lemma hasFDerivAt_arg_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℝ Complex.arg z ∧ ‖fderiv ℝ Complex.arg z‖ ≤ 2 / z.re := by
  have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le hz (Complex.re_le_norm z)
  have h_eq : Complex.arg =ᶠ[𝓝 z] fun u : ℂ ↦ Real.arctan (u.im / u.re) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with u hu
    have htan : Real.tan (Complex.arg u) = u.im / u.re := by
      rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg (by rintro rfl; simp at hu),
        div_div_div_cancel_right₀ (lt_of_lt_of_le hu (Complex.re_le_norm u)).ne']
    rw [← htan, Real.arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hu))
      (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hu))]
  have hdiv : HasFDerivAt (fun u : ℂ ↦ u.im / u.re)
      ((1 / z.re) • Complex.imCLM - (z.im / z.re ^ 2) • Complex.reCLM) z := by
    convert (Complex.imCLM.hasFDerivAt (x := z)).mul
      ((hasFDerivAt_inv (x := z.re) hz.ne').comp z (Complex.reCLM.hasFDerivAt (x := z))) using 1
    · ext u; exact div_eq_mul_inv u.im u.re
    · ext v; simp [div_eq_mul_inv]; ring
  have hrat := (Real.hasDerivAt_arctan (z.im / z.re)).comp_hasFDerivAt z hdiv
  refine ⟨hrat.differentiableAt.congr_of_eventuallyEq h_eq, ?_⟩
  rw [h_eq.fderiv_eq]; change ‖fderiv ℝ (Real.arctan ∘ fun u : ℂ ↦ u.im / u.re) z‖ ≤ _
  rw [hrat.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hns : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hval : ((1 / (1 + (z.im / z.re) ^ 2)) •
      ((1 / z.re) • Complex.imCLM - (z.im / z.re ^ 2) • Complex.reCLM)) v =
      (z.re * v.im - z.im * v.re) / ‖z‖ ^ 2 := by
    simp only [smul_apply, sub_apply, Complex.imCLM_apply, Complex.reCLM_apply, smul_eq_mul]
    field_simp [hz.ne', hnorm_pos.ne']; linear_combination -v.im * z.re * hns + v.re * z.im * hns
  rw [Real.norm_eq_abs, hval, abs_div, abs_of_pos (sq_pos_of_pos hnorm_pos)]
  have hnum : |z.re * v.im - z.im * v.re| ≤ 2 * ‖z‖ * ‖v‖ := by
    calc |z.re * v.im - z.im * v.re| ≤ |z.re| * |v.im| + |z.im| * |v.re| := by
          simpa [abs_mul] using abs_sub (z.re * v.im) (z.im * v.re)
      _ ≤ ‖z‖ * ‖v‖ + ‖z‖ * ‖v‖ := by
          gcongr; exacts [Complex.abs_re_le_norm z, Complex.abs_im_le_norm v,
            Complex.abs_im_le_norm z, Complex.abs_re_le_norm v]
      _ = 2 * ‖z‖ * ‖v‖ := by ring
  calc |z.re * v.im - z.im * v.re| / ‖z‖ ^ 2 ≤ (2 * ‖z‖ * ‖v‖) / ‖z‖ ^ 2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = (2 / ‖z‖) * ‖v‖ := by field_simp [hnorm_pos.ne']
    _ ≤ (2 / z.re) * ‖v‖ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) hz (Complex.re_le_norm z)) (norm_nonneg v)

private lemma hasFDerivAt_norm_of_re_ge {z : ℂ} (hz : 3 / 4 ≤ z.re) :
    DifferentiableAt ℝ (fun u : ℂ ↦ ‖u‖) z ∧
      ‖fderiv ℝ (fun u : ℂ ↦ ‖u‖) z - Complex.reCLM‖ ≤ 4 * ‖z - 1‖ := by
  have hz_pos : 0 < z.re := by linarith
  have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le hz_pos (Complex.re_le_norm z)
  have hns : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h_eq : (fun u : ℂ ↦ ‖u‖) = (fun x : ℝ ↦ Real.sqrt x) ∘ fun u : ℂ ↦ u.re ^ 2 + u.im ^ 2 := by
    ext u; dsimp; rw [Complex.norm_eq_sqrt_sq_add_sq]
  have hsq : HasFDerivAt (fun u : ℂ ↦ u.re ^ 2 + u.im ^ 2)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
    convert (Complex.reCLM.hasFDerivAt.pow 2).add (Complex.imCLM.hasFDerivAt.pow 2) using 1
    · ext u; simp
    · ext v; simp [two_mul, add_smul]
  have hrt := (Real.hasDerivAt_sqrt (by rw [hns]; positivity)).comp_hasFDerivAt z hsq
  rw [h_eq]; refine ⟨hrt.differentiableAt, ?_⟩; rw [hrt.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hrt_val : Real.sqrt (z.re ^ 2 + z.im ^ 2) = ‖z‖ := by rw [hns, Real.sqrt_sq hnorm_pos.le]
  have hval : (((1 / (2 * Real.sqrt (z.re ^ 2 + z.im ^ 2))) •
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM)) - Complex.reCLM) v =
      ((z.re - ‖z‖) * v.re + z.im * v.im) / ‖z‖ := by
    simp only [sub_apply, smul_apply, add_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      smul_eq_mul, hrt_val]; field_simp [hnorm_pos.ne']; ring
  rw [Real.norm_eq_abs, hval, abs_div, abs_of_pos hnorm_pos]
  have hre_diff : |z.re - ‖z‖| ≤ 2 * ‖z - 1‖ := by
    have h1 : |z.re - 1| ≤ ‖z - 1‖ := by simpa using Complex.abs_re_le_norm (z - 1)
    have h2 : |‖z‖ - 1| ≤ ‖z - 1‖ := by simpa using abs_norm_sub_norm_le z 1
    calc |z.re - ‖z‖| = |(z.re - 1) - (‖z‖ - 1)| := by ring_nf
      _ ≤ |z.re - 1| + |‖z‖ - 1| := abs_sub _ _
      _ ≤ 2 * ‖z - 1‖ := by linarith
  have him_diff : |z.im| ≤ ‖z - 1‖ := by simpa using Complex.abs_im_le_norm (z - 1)
  have hnum : |(z.re - ‖z‖) * v.re + z.im * v.im| ≤ (3 * ‖z - 1‖) * ‖v‖ := by
    calc |(z.re - ‖z‖) * v.re + z.im * v.im|
        ≤ |z.re - ‖z‖| * |v.re| + |z.im| * |v.im| := by
          simpa [abs_mul] using abs_add_le ((z.re - ‖z‖) * v.re) (z.im * v.im)
      _ ≤ (2 * ‖z - 1‖) * ‖v‖ + ‖z - 1‖ * ‖v‖ := by
          gcongr; exacts [Complex.abs_re_le_norm v, Complex.abs_im_le_norm v]
      _ = (3 * ‖z - 1‖) * ‖v‖ := by ring
  have hmul : 3 * (‖z - 1‖ * ‖v‖) ≤ 4 * (‖z - 1‖ * ‖v‖) * z.re := by
    nlinarith [hz, mul_nonneg (norm_nonneg (z - 1)) (norm_nonneg v)]
  calc |(z.re - ‖z‖) * v.re + z.im * v.im| / ‖z‖ ≤ ((3 * ‖z - 1‖) * ‖v‖) / ‖z‖ :=
        div_le_div_of_nonneg_right hnum hnorm_pos.le
    _ ≤ ((3 * ‖z - 1‖) * ‖v‖) / z.re :=
        div_le_div_of_nonneg_left (by positivity) hz_pos (Complex.re_le_norm z)
    _ ≤ (4 * ‖z - 1‖) * ‖v‖ := by rw [div_le_iff₀ hz_pos]; linarith

private lemma nsPerturbationFactor_reconstruct {G_tilde : ℂ → ℂ} {lam c₂₁ : ℂ} {s R θ : ℝ}
    (hlam : lam ≠ 0) (hs : 0 < s) (hR : 0 < R) :
    nsRescaledMap G_tilde s ((R : ℂ) * Complex.exp (θ * Complex.I)) =
      ((nsPolarRadius G_tilde lam c₂₁ s R θ : ℝ) : ℂ) *
        Complex.exp (nsPolarAngle G_tilde lam c₂₁ s R θ * Complex.I) := by
  set w : ℂ := nsPolarPoint s R θ; set Z : ℂ := nsPerturbationFactor G_tilde lam c₂₁ s R θ
  have hw_eq : (s : ℂ) * ((R : ℂ) * Complex.exp (θ * Complex.I)) = w := by
    dsimp [w, nsPolarPoint]; push_cast; ring
  have hlamw : lam * w ≠ 0 := mul_ne_zero hlam (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (mul_pos hs hR).ne') (Complex.exp_ne_zero _))
  have hcubic : nfNormalForm lam c₂₁ w = lam * w * (1 + (c₂₁ / lam) * ((s * R : ℝ) : ℂ) ^ 2) := by
    have hconj : starRingEnd ℂ w = ((s * R : ℝ) : ℂ) * Complex.exp (-(θ * Complex.I)) := by
      dsimp [w, nsPolarPoint]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_neg]
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [nfNormalForm_def, hconj]; dsimp [w, nsPolarPoint]
    calc lam * (((s * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
          c₂₁ * (((s * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 *
            (((s * R : ℝ) : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))
        = lam * (((s * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            c₂₁ * ((s * R : ℝ) : ℂ) ^ 3 * Complex.exp ((θ : ℂ) * Complex.I) *
              (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I))) := by ring
      _ = lam * (((s * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (1 + (c₂₁ / lam) * ((s * R : ℝ) : ℂ) ^ 2) := by rw [hexp, mul_one]; field_simp [hlam]
  have hGZ : G_tilde w = lam * w * Z := by
    have hZ_eq : Z = 1 + (c₂₁ / lam) * ((s * R : ℝ) : ℂ) ^ 2 +
        (G_tilde w - nfNormalForm lam c₂₁ w) / (lam * w) := rfl
    rw [hZ_eq, hcubic, mul_add, mul_div_cancel₀ _ hlamw]; ring
  dsimp [nsRescaledMap, nsPolarRadius, nsPolarAngle]; rw [hw_eq, hGZ]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I lam, ← Complex.norm_mul_exp_arg_mul_I Z]
  dsimp [w, nsPolarPoint]; push_cast
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  calc ((s : ℂ))⁻¹ * (((‖lam‖ : ℂ) * Complex.exp (Complex.arg lam * Complex.I)) *
        (((s : ℂ) * (R : ℂ)) * Complex.exp (θ * Complex.I)) *
        ((‖Z‖ : ℂ) * Complex.exp (Complex.arg Z * Complex.I)))
      = (((s : ℂ))⁻¹ * (s : ℂ)) * ((‖lam‖ : ℂ) * (R : ℂ) * (‖Z‖ : ℂ)) *
          (Complex.exp (Complex.arg lam * Complex.I) * Complex.exp (θ * Complex.I) *
            Complex.exp (Complex.arg Z * Complex.I)) := by ring
    _ = ((‖lam‖ : ℂ) * (R : ℂ) * (‖Z‖ : ℂ)) *
          Complex.exp ((θ + Complex.arg lam + Complex.arg Z) * Complex.I) := by
          rw [inv_mul_cancel₀ hs_ne, one_mul, ← Complex.exp_add, ← Complex.exp_add]; congr 2; ring

private lemma remQuot_fderiv_norm_le {G_tilde : ℂ → ℂ} {lam c₂₁ : ℂ} {r₁ C₄ : ℝ}
    (hlam : 1 ≤ ‖lam‖) (hC₄ : 0 ≤ C₄)
    (hG_diff : ∀ w ∈ Metric.ball (0 : ℂ) r₁, DifferentiableAt ℝ G_tilde w)
    (hG_rem : ∀ w ∈ Metric.ball (0 : ℂ) r₁,
      ‖G_tilde w - nfNormalForm lam c₂₁ w‖ ≤ C₄ * ‖w‖ ^ 4 ∧
      ‖fderiv ℝ (fun u ↦ G_tilde u - nfNormalForm lam c₂₁ u) w‖ ≤ C₄ * ‖w‖ ^ 3)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r₁) (hw0 : w ≠ 0) :
    DifferentiableAt ℝ (fun u ↦ (G_tilde u - nfNormalForm lam c₂₁ u) / (lam * u)) w ∧
      ‖fderiv ℝ (fun u ↦ (G_tilde u - nfNormalForm lam c₂₁ u) / (lam * u)) w‖ ≤
        2 * C₄ * ‖w‖ ^ 2 := by
  have hlam0 : lam ≠ 0 := by intro h0; rw [h0, norm_zero] at hlam; linarith
  set R₄ : ℂ → ℂ := fun u ↦ G_tilde u - nfNormalForm lam c₂₁ u
  have hquot_fd : HasFDerivAt (fun u ↦ R₄ u / (lam * u))
      ((lam⁻¹ * R₄ w) • ((ContinuousLinearMap.toSpanSingleton ℂ (-(w ^ 2)⁻¹)).restrictScalars ℝ) +
        w⁻¹ • (lam⁻¹ • fderiv ℝ R₄ w)) w := by
    convert (((hG_diff w hw).sub (differentiable_nfNormalForm lam c₂₁ w)).hasFDerivAt.const_mul
      lam⁻¹).mul ((hasFDerivAt_inv hw0).restrictScalars ℝ) using 1
    · ext u; dsimp [R₄]; rw [div_eq_mul_inv, mul_inv]; ring
  refine ⟨hquot_fd.differentiableAt, ?_⟩
  rw [hquot_fd.fderiv]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hval : ((lam⁻¹ * R₄ w) •
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(w ^ 2)⁻¹)).restrictScalars ℝ) +
      w⁻¹ • (lam⁻¹ • fderiv ℝ R₄ w)) v =
      (fderiv ℝ R₄ w v) / (lam * w) - (R₄ w * (lam * v)) / (lam * w) ^ 2 := by
    simp only [add_apply, smul_apply, smul_eq_mul]
    change (lam⁻¹ * R₄ w) * (v * -(w ^ 2)⁻¹) + w⁻¹ * (lam⁻¹ * fderiv ℝ R₄ w v) = _
    field_simp [hlam0, hw0]; ring
  rw [hval]; obtain ⟨hv_rem, hd_rem⟩ := hG_rem w hw
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0; have hlam_pos : 0 < ‖lam‖ := by linarith
  have h1 : ‖fderiv ℝ R₄ w v / (lam * w)‖ ≤ C₄ * ‖w‖ ^ 2 * ‖v‖ := by
    rw [norm_div, norm_mul]
    calc ‖fderiv ℝ R₄ w v‖ / (‖lam‖ * ‖w‖)
        ≤ (‖fderiv ℝ R₄ w‖ * ‖v‖) / (‖lam‖ * ‖w‖) :=
          div_le_div_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (by positivity)
      _ ≤ ((C₄ * ‖w‖ ^ 3) * ‖v‖) / (1 * ‖w‖) := by gcongr
      _ = C₄ * ‖w‖ ^ 2 * ‖v‖ := by field_simp [hw_pos.ne']
  have h2 : ‖(R₄ w * (lam * v)) / (lam * w) ^ 2‖ ≤ C₄ * ‖w‖ ^ 2 * ‖v‖ := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_mul]
    calc (‖R₄ w‖ * (‖lam‖ * ‖v‖)) / (‖lam‖ * ‖w‖) ^ 2
        ≤ ((C₄ * ‖w‖ ^ 4) * (‖lam‖ * ‖v‖)) / (‖lam‖ * ‖w‖) ^ 2 := by gcongr
      _ = (C₄ * ‖w‖ ^ 2 * ‖v‖) / ‖lam‖ := by field_simp [hlam_pos.ne', hw_pos.ne']
      _ ≤ (C₄ * ‖w‖ ^ 2 * ‖v‖) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hlam
      _ = C₄ * ‖w‖ ^ 2 * ‖v‖ := div_one _
  calc ‖fderiv ℝ R₄ w v / (lam * w) - (R₄ w * (lam * v)) / (lam * w) ^ 2‖
      ≤ ‖fderiv ℝ R₄ w v / (lam * w)‖ + ‖(R₄ w * (lam * v)) / (lam * w) ^ 2‖ := norm_sub_le _ _
    _ ≤ C₄ * ‖w‖ ^ 2 * ‖v‖ + C₄ * ‖w‖ ^ 2 * ‖v‖ := add_le_add h1 h2
    _ = 2 * C₄ * ‖w‖ ^ 2 * ‖v‖ := by ring

private lemma nsRadialScale_mul_re {lam c₂₁ : ℂ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hlam : ‖lam‖ = 1 + δ)
    (hα : 0 < -(c₂₁ / lam).re) : (c₂₁ / lam).re * (nsRadialScale lam c₂₁) ^ 2 = -δ := by
  have hne : (c₂₁ / lam).re ≠ 0 := by intro h0; apply hα.ne'; simp [h0]
  dsimp [nsRadialScale]; rw [hlam, add_sub_cancel_left, Real.sq_sqrt (div_nonneg hδ0 hα.le),
    div_neg, mul_neg, mul_div_cancel₀ _ hne]

private lemma nsPolar_scale_bounds
    {lam c₂₁ : ℂ} {r₁ C₄ L₀ A_c K δ : ℝ}
    (hr₁ : 0 < r₁) (hC₄ : 0 ≤ C₄) (hL₀ : 0 < L₀) (hc21_le : ‖c₂₁‖ ≤ A_c)
    (hK : 1 + r₁⁻¹ + C₄ + L₀⁻¹ + A_c ≤ K)
    (hlyap : L₀ ≤ -(c₂₁ / lam).re) (hlam_norm : ‖lam‖ = 1 + δ) (hδ0 : 0 < δ)
    (hδ_lt : δ < (1 / (1000 * K ^ 4)) ^ 4) :
    let s := nsRadialScale lam c₂₁; let L := Real.sqrt (Real.sqrt δ)
    0 < s ∧ 2 * s < r₁ ∧ s ^ 2 = δ / (-(c₂₁ / lam).re) ∧
    0 ≤ L ∧ L ≤ 1 ∧ L ^ 2 = Real.sqrt δ ∧ L ^ 4 = δ ∧
    K ^ 4 * L ≤ 1 / 1000 ∧ K ^ 4 * δ ≤ 1 / 1000 ∧ δ ≤ 1 / 1000 ∧
    A_c * s ^ 2 ≤ K ^ 2 * δ ∧ C₄ * s ^ 3 ≤ δ * L / 1000 ∧
    4 * A_c ^ 2 * s ^ 4 + 2 * C₄ * s ^ 3 ≤ δ / 100 := by
  dsimp only; have hAc0 : 0 ≤ A_c := (norm_nonneg c₂₁).trans hc21_le
  set s := nsRadialScale lam c₂₁; set L := Real.sqrt (Real.sqrt δ)
  have hKp1 : 1 ≤ K := by linarith [inv_nonneg.mpr hr₁.le, inv_nonneg.mpr hL₀.le]
  have hK0 : 0 < K := zero_lt_one.trans_le hKp1
  have hK14 : 1 ≤ K ^ 4 := one_le_pow₀ hKp1; have hK24 : K ^ 2 ≤ K ^ 4 := by nlinarith [sq_nonneg K]
  have hα_neg : 0 < -(c₂₁ / lam).re := by linarith
  have hs_sq : s ^ 2 = δ / (-(c₂₁ / lam).re) := by
    dsimp [s, nsRadialScale]; rw [hlam_norm, add_sub_cancel_left, Real.sq_sqrt (by positivity)]
  have hs_pos : 0 < s := by
    dsimp [s, nsRadialScale]; rw [hlam_norm, add_sub_cancel_left]
    exact Real.sqrt_pos.mpr (by positivity)
  have hL_nonneg : 0 ≤ L := Real.sqrt_nonneg _
  have hL_sq : L ^ 2 = Real.sqrt δ := Real.sq_sqrt (Real.sqrt_nonneg δ)
  have hL_fourth : L ^ 4 = δ := by
    calc L ^ 4 = (L ^ 2) ^ 2 := by ring
      _ = (Real.sqrt δ) ^ 2 := by rw [hL_sq]
      _ = δ := Real.sq_sqrt hδ0.le
  have hL_lt : L < 1 / (1000 * K ^ 4) := by
    have h1 : Real.sqrt δ < (1 / (1000 * K ^ 4)) ^ 2 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / (1000 * K ^ 4)) ^ 2)]
      exact Real.sqrt_lt_sqrt hδ0.le (by convert hδ_lt using 1; ring)
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (1000 * K ^ 4))]
    exact Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) h1
  clear_value s L
  have hL_le1 : L ≤ 1 := hL_lt.le.trans (by rw [div_le_one (by positivity)]; nlinarith)
  have hK4L : K ^ 4 * L ≤ 1 / 1000 :=
    (mul_le_mul_of_nonneg_left hL_lt.le (by positivity)).trans_eq
      (by field_simp [show K ≠ 0 by positivity])
  have hK4d : K ^ 4 * δ ≤ 1 / 1000 := by
    rw [← hL_fourth]; calc K ^ 4 * L ^ 4 = (K ^ 4 * L) * L ^ 3 := by ring
      _ ≤ (1 / 1000) * 1 := by gcongr; exact pow_le_one₀ hL_nonneg hL_le1
      _ = 1 / 1000 := mul_one _
  have hδ_1000 : δ ≤ 1 / 1000 := by nlinarith
  have hs_sq_bound : s ^ 2 ≤ K * δ := by
    have hL0_inv : L₀⁻¹ ≤ K := by linarith [inv_nonneg.mpr hr₁.le]
    calc s ^ 2 = δ / (-(c₂₁ / lam).re) := hs_sq
      _ ≤ δ / L₀ := div_le_div_of_nonneg_left hδ0.le hL₀ hlyap
      _ = L₀⁻¹ * δ := by ring
      _ ≤ K * δ := by gcongr
  have hs_le_L2 : s ≤ K * L ^ 2 := by
    have h1 : s ^ 2 ≤ (K * L ^ 2) ^ 2 := by
      calc s ^ 2 ≤ K * δ := hs_sq_bound
        _ = K * L ^ 4 := by rw [hL_fourth]
        _ ≤ K ^ 2 * L ^ 4 := by gcongr; nlinarith
        _ = (K * L ^ 2) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
  have h2s_lt : 2 * s < r₁ := by
    have hKinv_le : K⁻¹ ≤ r₁ := by rw [inv_le_comm₀ hK0 hr₁]; linarith [inv_nonneg.mpr hL₀.le]
    have hKL_lt : K * L < 1 / 1000 := by
      refine (mul_lt_mul_of_pos_left hL_lt hK0).trans_le ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hL2_le : L ^ 2 ≤ L := by nlinarith
    have h2s_K : 2 * s < K⁻¹ := by
      by_cases hK500 : K ≤ 500
      · calc 2 * s ≤ 2 * (K * L ^ 2) := by gcongr
          _ ≤ 2 * (K * L) := by gcongr
          _ < 2 * (1 / 1000) := by gcongr
          _ = 1 / 500 := by norm_num
          _ ≤ K⁻¹ := by rw [← one_div]; exact one_div_le_one_div_of_le hK0 hK500
      · push Not at hK500
        have hL_small : L ≤ 1 / (1000 * K) := hL_lt.le.trans
          (one_div_le_one_div_of_le (by positivity) (by nlinarith))
        calc 2 * s ≤ 2 * (K * L ^ 2) := by gcongr
          _ = 2 * (K * L) * L := by ring
          _ ≤ 2 * (1 / 1000) * (1 / (1000 * K)) := by gcongr
          _ < K⁻¹ := by field_simp [hK0.ne']; norm_num
    exact lt_of_lt_of_le h2s_K hKinv_le
  have hAs2 : A_c * s ^ 2 ≤ K ^ 2 * δ := by
    have : A_c ≤ K := by linarith [inv_nonneg.mpr hr₁.le, inv_nonneg.mpr hL₀.le]
    calc A_c * s ^ 2 ≤ K * (K * δ) := by gcongr
      _ = K ^ 2 * δ := by ring
  have hCs3 : C₄ * s ^ 3 ≤ δ * L / 1000 := by
    have hCK : C₄ ≤ K := by linarith [inv_nonneg.mpr hr₁.le, inv_nonneg.mpr hL₀.le]
    calc C₄ * s ^ 3 ≤ K * (K * L ^ 2) ^ 3 :=
          mul_le_mul hCK (pow_le_pow_left₀ hs_pos.le hs_le_L2 3) (by positivity) hK0.le
      _ = (K ^ 4 * L) * (L ^ 4 * L) := by ring
      _ ≤ (1 / 1000) * (δ * L) := by rw [hL_fourth]; gcongr
      _ = δ * L / 1000 := by ring
  have hAs4 : 4 * A_c ^ 2 * s ^ 4 + 2 * C₄ * s ^ 3 ≤ δ / 100 := by
    have h1 : A_c ^ 2 * s ^ 4 ≤ δ / 1000 := by
      calc A_c ^ 2 * s ^ 4 = (A_c * s ^ 2) ^ 2 := by ring
        _ ≤ (K ^ 2 * δ) ^ 2 := pow_le_pow_left₀ (by positivity) hAs2 2
        _ = (K ^ 4 * δ) * δ := by ring
        _ ≤ (1 / 1000) * δ := by gcongr
        _ = δ / 1000 := by ring
    have h2 : C₄ * s ^ 3 ≤ δ / 1000 :=
      hCs3.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hδ0.le hL_le1) (by norm_num))
    linarith
  exact ⟨hs_pos, h2s_lt, hs_sq, hL_nonneg, hL_le1, hL_sq, hL_fourth, hK4L, hK4d, hδ_1000,
    hAs2, hCs3, hAs4⟩

private lemma nsPolar_Z_estimates
    {G_tilde : ℂ → ℂ} {lam c₂₁ : ℂ} {r₁ C₄ L₀ A_c K δ : ℝ}
    (hr₁ : 0 < r₁) (hC₄ : 0 ≤ C₄) (hL₀ : 0 < L₀) (hc21_le : ‖c₂₁‖ ≤ A_c)
    (hK : 1 + r₁⁻¹ + C₄ + L₀⁻¹ + A_c ≤ K)
    (hlyap : L₀ ≤ -(c₂₁ / lam).re) (hlam_norm : ‖lam‖ = 1 + δ) (hδ0 : 0 < δ)
    (hδ_lt : δ < (1 / (1000 * K ^ 4)) ^ 4)
    (hG_diff : ∀ w ∈ Metric.ball (0 : ℂ) r₁, DifferentiableAt ℝ G_tilde w)
    (hG_rem : ∀ w ∈ Metric.ball (0 : ℂ) r₁,
      ‖G_tilde w - nfNormalForm lam c₂₁ w‖ ≤ C₄ * ‖w‖ ^ 4 ∧
      ‖fderiv ℝ (fun u ↦ G_tilde u - nfNormalForm lam c₂₁ u) w‖ ≤ C₄ * ‖w‖ ^ 3) :
    let s := nsRadialScale lam c₂₁; let Z := nsPerturbationFactor G_tilde lam c₂₁ s
    let α := c₂₁ / lam
    (∀ R ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), ∀ θ : ℝ,
      |‖Z R θ‖ - (1 - δ * R ^ 2)| ≤ δ / 100 ∧ (3 / 4 : ℝ) ≤ (Z R θ).re ∧
        ‖Z R θ - 1‖ ≤ 2 * A_c * s ^ 2 + 2 * C₄ * s ^ 3) ∧
    (∀ R ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), ∀ θ : ℝ,
      DifferentiableAt ℝ (fun r ↦ Z r θ) R ∧
        ‖fderiv ℝ (fun r ↦ Z r θ) R (1 : ℝ) - 2 * α * ((s ^ 2 * R : ℝ) : ℂ)‖ ≤ 4 * C₄ * s ^ 3) ∧
    (∀ R ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), ∀ θ : ℝ,
      DifferentiableAt ℝ (fun t ↦ Z R t) θ ∧
        ‖fderiv ℝ (fun t ↦ Z R t) θ (1 : ℝ)‖ ≤ 4 * C₄ * s ^ 3) ∧
    (∀ R θ, Z R (θ + 2 * Real.pi) = Z R θ) := by
  dsimp only; have hAc0 : 0 ≤ A_c := (norm_nonneg c₂₁).trans hc21_le
  set s := nsRadialScale lam c₂₁; set Z := nsPerturbationFactor G_tilde lam c₂₁ s
  set α := c₂₁ / lam
  obtain ⟨hs_pos, h2s_lt, _, _, _, _, _, _, _, hδ_1000, _, _, herr_Z⟩ :=
    nsPolar_scale_bounds hr₁ hC₄ hL₀ hc21_le hK hlyap hlam_norm hδ0 hδ_lt
  have hlam_ge1 : 1 ≤ ‖lam‖ := by linarith
  have hα_neg : 0 < -α.re := by dsimp [α]; linarith
  have hα_norm : ‖α‖ ≤ A_c := by
    dsimp [α]; rw [norm_div]
    exact (div_le_div_of_nonneg_right hc21_le (by linarith)).trans
      ((div_le_div_of_nonneg_left hAc0 zero_lt_one hlam_ge1).trans_eq (div_one _))
  have hw_ball : ∀ R ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), ∀ θ : ℝ,
      nsPolarPoint s R θ ∈ Metric.ball (0 : ℂ) r₁ ∧ nsPolarPoint s R θ ≠ 0 := fun R hR θ ↦ by
    have hR0 : 0 < R := by linarith [hR.1]
    exact ⟨by
        rw [Metric.mem_ball, dist_zero_right, nsPolarPoint_norm hs_pos.le hR0.le]; nlinarith [hR.2],
      by
        rw [← norm_ne_zero_iff, nsPolarPoint_norm hs_pos.le hR0.le]; exact (mul_pos hs_pos hR0).ne'⟩
  have hα_parts : ∀ R : ℝ, (α * ((s * R : ℝ) : ℂ) ^ 2).re = α.re * (s * R) ^ 2 ∧
      (α * ((s * R : ℝ) : ℂ) ^ 2).im = α.im * (s * R) ^ 2 := fun R ↦ by
    have hcast : α * ((s * R : ℝ) : ℂ) ^ 2 = (((s * R) ^ 2 : ℝ) : ℂ) * α := by push_cast; ring
    rw [hcast, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; exact ⟨mul_comm _ _, mul_comm _ _⟩
  have hZ0_re : ∀ R : ℝ, (1 + α * ((s * R : ℝ) : ℂ) ^ 2).re = 1 - δ * R ^ 2 := fun R ↦ by
    rw [Complex.add_re, Complex.one_re, (hα_parts R).1]
    have h1 : α.re * s ^ 2 = -δ := nsRadialScale_mul_re hδ0.le hlam_norm hα_neg
    calc 1 + α.re * (s * R) ^ 2 = 1 + (α.re * s ^ 2) * R ^ 2 := by ring
      _ = 1 - δ * R ^ 2 := by rw [h1]; ring
  have hZ_rem : ∀ R ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), ∀ θ : ℝ,
      ‖Z R θ - (1 + α * ((s * R : ℝ) : ℂ) ^ 2)‖ ≤ 2 * C₄ * s ^ 3 := fun R hR θ ↦ by
    have hR0 : 0 < R := by linarith [hR.1]
    have hR3 : R ^ 3 ≤ 2 := (pow_le_pow_left₀ hR0.le hR.2 3).trans (by norm_num)
    have hdiff : Z R θ - (1 + α * ((s * R : ℝ) : ℂ) ^ 2) =
        (G_tilde (nsPolarPoint s R θ) - nfNormalForm lam c₂₁ (nsPolarPoint s R θ)) /
          (lam * nsPolarPoint s R θ) := by dsimp [Z, nsPerturbationFactor, α, nsPolarPoint]; ring
    rw [hdiff, norm_div, norm_mul, nsPolarPoint_norm hs_pos.le hR0.le]
    calc ‖G_tilde (nsPolarPoint s R θ) - nfNormalForm lam c₂₁ (nsPolarPoint s R θ)‖ /
          (‖lam‖ * (s * R))
        ≤ (C₄ * (s * R) ^ 4) / (1 * (s * R)) := by
          gcongr; have hb := (hG_rem _ (hw_ball R hR θ).1).1
          rwa [nsPolarPoint_norm hs_pos.le hR0.le] at hb
      _ = C₄ * s ^ 3 * R ^ 3 := by field_simp [hs_pos.ne', hR0.ne']
      _ ≤ C₄ * s ^ 3 * 2 := by gcongr
      _ = 2 * C₄ * s ^ 3 := by ring
  refine ⟨fun R hR θ ↦ ?_, fun R hR θ ↦ ?_, fun R hR θ ↦ ?_, fun R θ ↦ ?_⟩
  · set Z₀ : ℂ := 1 + α * ((s * R : ℝ) : ℂ) ^ 2
    have hsR2 : (s * R) ^ 2 ≤ s ^ 2 * 2 := by
      have hR2 : R ^ 2 ≤ 2 := by nlinarith [hR.1, hR.2]
      calc (s * R) ^ 2 = s ^ 2 * R ^ 2 := by ring
        _ ≤ s ^ 2 * 2 := mul_le_mul_of_nonneg_left hR2 (sq_nonneg s)
    have hZ0_im : |Z₀.im| ≤ 2 * A_c * s ^ 2 := by
      have him_eq : Z₀.im = α.im * (s * R) ^ 2 := by dsimp [Z₀]; rw [zero_add, (hα_parts R).2]
      rw [him_eq, abs_mul, abs_of_nonneg (sq_nonneg (s * R))]
      calc |α.im| * (s * R) ^ 2 ≤ A_c * (s ^ 2 * 2) :=
            mul_le_mul ((Complex.abs_im_le_norm α).trans hα_norm) hsR2 (sq_nonneg (s * R)) hAc0
        _ = 2 * A_c * s ^ 2 := by ring
    have hZ0_re_ge : 1 / 2 ≤ Z₀.re := by rw [hZ0_re R]; nlinarith [hR.1, hR.2]
    have hZ0_d1 : 0 ≤ ‖Z₀‖ - Z₀.re := sub_nonneg.mpr (Complex.re_le_norm Z₀)
    have hZ0_d2 : ‖Z₀‖ - Z₀.re ≤ (2 * A_c * s ^ 2) ^ 2 := by
      have hsq : (‖Z₀‖ - Z₀.re) * (‖Z₀‖ + Z₀.re) = Z₀.im ^ 2 := by
        have h := Complex.normSq_eq_norm_sq Z₀; rw [Complex.normSq_apply] at h
        linear_combination -h
      have hsq_le : Z₀.im ^ 2 ≤ (2 * A_c * s ^ 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hZ0_im 2
      nlinarith [Complex.re_le_norm Z₀]
    rw [hZ0_re R] at hZ0_d1 hZ0_d2
    have hmod : |‖Z R θ‖ - (1 - δ * R ^ 2)| ≤ δ / 100 := by
      calc |‖Z R θ‖ - (1 - δ * R ^ 2)| ≤ |‖Z R θ‖ - ‖Z₀‖| + |‖Z₀‖ - (1 - δ * R ^ 2)| := by
            have h := abs_add_le (‖Z R θ‖ - ‖Z₀‖) (‖Z₀‖ - (1 - δ * R ^ 2))
            rwa [sub_add_sub_cancel] at h
        _ ≤ 2 * C₄ * s ^ 3 + 4 * A_c ^ 2 * s ^ 4 := by
            rw [abs_of_nonneg hZ0_d1]
            exact add_le_add ((abs_norm_sub_norm_le _ _).trans (hZ_rem R hR θ))
              (hZ0_d2.trans_eq (by ring))
        _ ≤ δ / 100 := by linarith
    have hre_diff : |(Z R θ).re - (1 - δ * R ^ 2)| ≤ 2 * C₄ * s ^ 3 := by
      rw [← hZ0_re R]; exact (Complex.abs_re_le_norm _).trans (hZ_rem R hR θ)
    have hZ1 : ‖Z R θ - 1‖ ≤ 2 * A_c * s ^ 2 + 2 * C₄ * s ^ 3 := by
      calc ‖Z R θ - 1‖ ≤ ‖Z R θ - Z₀‖ + ‖Z₀ - 1‖ := by
            simpa using norm_add_le (Z R θ - Z₀) (Z₀ - 1)
        _ ≤ 2 * C₄ * s ^ 3 + A_c * (s ^ 2 * 2) := by
            refine add_le_add (hZ_rem R hR θ) ?_
            have : Z₀ - 1 = (((s * R) ^ 2 : ℝ) : ℂ) * α := by dsimp [Z₀]; push_cast; ring
            rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (sq_nonneg (s * R)), mul_comm]
            exact mul_le_mul hα_norm hsR2 (sq_nonneg (s * R)) hAc0
        _ = 2 * A_c * s ^ 2 + 2 * C₄ * s ^ 3 := by ring
    have hre_lo := (abs_le.mp hre_diff).1
    have hR2' : R ^ 2 ≤ 2 := by nlinarith only [hR.1, hR.2]
    change 4 * A_c ^ 2 * s ^ 4 + 2 * C₄ * s ^ 3 ≤ δ / 100 at herr_Z
    have h4A : 0 ≤ 4 * A_c ^ 2 * s ^ 4 := by positivity
    exact ⟨hmod, by nlinarith only [hre_lo, hR2', herr_Z, h4A, hδ_1000, hδ0], hZ1⟩
  · obtain ⟨hw_b, hw_ne⟩ := hw_ball R hR θ
    have hR0 : 0 < R := by linarith [hR.1]
    have hR2 : R ^ 2 ≤ 2 := by nlinarith [hR.1, hR.2]
    obtain ⟨hg_diff, hg_fd⟩ := remQuot_fderiv_norm_le hlam_ge1 hC₄ hG_diff hG_rem hw_b hw_ne
    set vR : ℂ := ((s : ℝ) : ℂ) * Complex.exp (θ * Complex.I)
    have hd1 : HasDerivAt (fun r : ℝ ↦ ((s : ℝ) : ℂ) * (r : ℂ)) (((s : ℝ) : ℂ) * 1) R :=
      (hasDerivAt_id R).ofReal_comp.const_mul (s : ℂ)
    have hw_deriv : HasDerivAt (fun r : ℝ ↦ nsPolarPoint s r θ) vR R := by
      simpa [nsPolarPoint, vR, mul_assoc] using hd1.mul_const (Complex.exp ((θ : ℂ) * Complex.I))
    have hpoly_deriv : HasDerivAt (fun r : ℝ ↦ 1 + α * ((s * r : ℝ) : ℂ) ^ 2)
        (2 * α * ((s ^ 2 * R : ℝ) : ℂ)) R := by
      convert (hasDerivAt_const R (1 : ℂ)).add ((hd1.pow 2).const_mul α) using 1
      · ext r; dsimp; push_cast; ring
      · push_cast; ring
    have htot := hpoly_deriv.hasFDerivAt.add (hg_diff.hasFDerivAt.comp R hw_deriv.hasFDerivAt)
    have hZ_eq : (fun r ↦ Z r θ) = (fun r : ℝ ↦ 1 + α * ((s * r : ℝ) : ℂ) ^ 2) +
        ((fun u ↦ (G_tilde u - nfNormalForm lam c₂₁ u) / (lam * u)) ∘
          fun r ↦ nsPolarPoint s r θ) := rfl
    refine ⟨hZ_eq ▸ htot.differentiableAt, ?_⟩
    rw [hZ_eq, htot.fderiv]; simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, add_sub_cancel_left]
    have hvR_norm : ‖vR‖ = s := by
      dsimp [vR]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hb := hg_fd; rw [nsPolarPoint_norm hs_pos.le hR0.le] at hb
    calc ‖fderiv ℝ (fun u ↦ (G_tilde u - nfNormalForm lam c₂₁ u) / (lam * u))
            (nsPolarPoint s R θ) vR‖
        ≤ ‖fderiv ℝ (fun u ↦ (G_tilde u - nfNormalForm lam c₂₁ u) / (lam * u))
            (nsPolarPoint s R θ)‖ * ‖vR‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 * C₄ * (s * R) ^ 2) * s := by
          rw [hvR_norm]; exact mul_le_mul_of_nonneg_right hb hs_pos.le
      _ = (2 * C₄ * s ^ 3) * R ^ 2 := by ring
      _ ≤ (2 * C₄ * s ^ 3) * 2 := mul_le_mul_of_nonneg_left hR2 (by positivity)
      _ = 4 * C₄ * s ^ 3 := by ring
  · obtain ⟨hw_b, hw_ne⟩ := hw_ball R hR θ
    have hR0 : 0 < R := by linarith [hR.1]
    have hR3 : R ^ 3 ≤ 2 := (pow_le_pow_left₀ hR0.le hR.2 3).trans (by norm_num)
    obtain ⟨hg_diff, hg_fd⟩ := remQuot_fderiv_norm_le hlam_ge1 hC₄ hG_diff hG_rem hw_b hw_ne
    have hw_deriv : HasDerivAt (fun t : ℝ ↦ nsPolarPoint s R t)
        (nsPolarPoint s R θ * Complex.I) θ := by
      convert ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp.const_mul
        ((s * R : ℝ) : ℂ) using 1
      · dsimp [nsPolarPoint]
      · dsimp [nsPolarPoint]; push_cast; ring
    have htot := (hg_diff.hasFDerivAt.comp θ hw_deriv.hasFDerivAt).const_add
      (1 + α * ((s * R : ℝ) : ℂ) ^ 2)
    have hZ_eq : (fun t ↦ Z R t) = fun t ↦ (1 + α * ((s * R : ℝ) : ℂ) ^ 2) +
        ((fun u ↦ (G_tilde u - nfNormalForm lam c₂₁ u) / (lam * u)) ∘ nsPolarPoint s R) t := rfl
    refine ⟨hZ_eq ▸ htot.differentiableAt, ?_⟩
    rw [hZ_eq, htot.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    have hwI_norm : ‖nsPolarPoint s R θ * Complex.I‖ = s * R := by
      rw [norm_mul, Complex.norm_I, mul_one, nsPolarPoint_norm hs_pos.le hR0.le]
    have hb := hg_fd; rw [nsPolarPoint_norm hs_pos.le hR0.le] at hb
    calc _ ≤ ‖fderiv ℝ (fun u ↦ (G_tilde u - nfNormalForm lam c₂₁ u) / (lam * u))
            (nsPolarPoint s R θ)‖ * ‖nsPolarPoint s R θ * Complex.I‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 * C₄ * (s * R) ^ 2) * (s * R) := by rw [hwI_norm]; gcongr
      _ = (2 * C₄ * s ^ 3) * R ^ 3 := by ring
      _ ≤ (2 * C₄ * s ^ 3) * 2 := mul_le_mul_of_nonneg_left hR3 (by positivity)
      _ = 4 * C₄ * s ^ 3 := by ring
  · dsimp [Z, nsPerturbationFactor, nsPolarPoint]; push_cast
    rw [add_mul, Complex.exp_add,
      show (2 * (Real.pi : ℂ)) * Complex.I = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I, mul_one]

private lemma nsPolar_Z_dR_norm_le {dZ : ℂ} {lam c₂₁ : ℂ} {s C₄ A_c δ R : ℝ}
    (hAc0 : 0 ≤ A_c) (hc21_le : ‖c₂₁‖ ≤ A_c) (hlam_norm : ‖lam‖ = 1 + δ) (hδ0 : 0 < δ)
    (hR : R ∈ Set.Icc (3 / 4 : ℝ) (5 / 4))
    (hZfd : ‖dZ - 2 * (c₂₁ / lam) * ((s ^ 2 * R : ℝ) : ℂ)‖ ≤ 4 * C₄ * s ^ 3) :
    ‖dZ‖ ≤ 3 * A_c * s ^ 2 + 4 * C₄ * s ^ 3 := by
  have hR_pos : 0 < R := by linarith only [hR.1]
  have hα_n : ‖c₂₁ / lam‖ ≤ A_c := by
    rw [norm_div]; exact (div_le_div_of_nonneg_right hc21_le (by linarith)).trans
      ((div_le_div_of_nonneg_left hAc0 zero_lt_one (by linarith)).trans_eq (div_one _))
  have h0 : ‖2 * (c₂₁ / lam) * ((s ^ 2 * R : ℝ) : ℂ)‖ ≤ 3 * A_c * s ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg s) hR_pos.le)]
    have hsR : 2 * (s ^ 2 * R) ≤ 3 * s ^ 2 := by nlinarith only [hR.2, sq_nonneg s]
    calc 2 * ‖c₂₁ / lam‖ * (s ^ 2 * R) = ‖c₂₁ / lam‖ * (2 * (s ^ 2 * R)) := by ring
      _ ≤ A_c * (3 * s ^ 2) := mul_le_mul hα_n hsR (by positivity) hAc0
      _ = 3 * A_c * s ^ 2 := by ring
  have htri : ‖dZ‖ ≤ ‖dZ - 2 * (c₂₁ / lam) * ((s ^ 2 * R : ℝ) : ℂ)‖ +
      ‖2 * (c₂₁ / lam) * ((s ^ 2 * R : ℝ) : ℂ)‖ := by
    have h := norm_add_le (dZ - 2 * (c₂₁ / lam) * ((s ^ 2 * R : ℝ) : ℂ))
      (2 * (c₂₁ / lam) * ((s ^ 2 * R : ℝ) : ℂ))
    rwa [sub_add_cancel] at h
  linarith only [hZfd, h0, htri]

private lemma nsPolar_R'_dR
    {Z : ℝ → ℝ → ℂ} {lam c₂₁ : ℂ} {s C₄ A_c K δ : ℝ}
    (hs_sq : s ^ 2 = δ / (-(c₂₁ / lam).re))
    (hAc0 : 0 ≤ A_c) (hc21_le : ‖c₂₁‖ ≤ A_c) (hKp1 : 1 ≤ K)
    (hlam_norm : ‖lam‖ = 1 + δ) (hδ0 : 0 < δ) (hδ_1000 : δ ≤ 1 / 1000)
    (hK4d : K ^ 4 * δ ≤ 1 / 1000) (hAs2 : A_c * s ^ 2 ≤ K ^ 2 * δ)
    (hCs3_d : C₄ * s ^ 3 ≤ δ / 1000) (hα_neg : 0 < -(c₂₁ / lam).re)
    {R : ℝ} (hR : R ∈ Set.Icc (3 / 4 : ℝ) (5 / 4)) (θ : ℝ)
    (hZ_mod : |‖Z R θ‖ - (1 - δ * R ^ 2)| ≤ δ / 100)
    (hZ_re : (3 / 4 : ℝ) ≤ (Z R θ).re)
    (hZ_one : ‖Z R θ - 1‖ ≤ 2 * A_c * s ^ 2 + 2 * C₄ * s ^ 3)
    (hZd : DifferentiableAt ℝ (fun r ↦ Z r θ) R)
    (hZfd : ‖fderiv ℝ (fun r ↦ Z r θ) R (1 : ℝ) -
      2 * (c₂₁ / lam) * ((s ^ 2 * R : ℝ) : ℂ)‖ ≤ 4 * C₄ * s ^ 3) :
    DifferentiableAt ℝ (fun r ↦ ‖lam‖ * r * ‖Z r θ‖) R ∧
      0 ≤ fderiv ℝ (fun r ↦ ‖lam‖ * r * ‖Z r θ‖) R (1 : ℝ) ∧
      fderiv ℝ (fun r ↦ ‖lam‖ * r * ‖Z r θ‖) R (1 : ℝ) ≤ 1 - δ / 4 := by
  have hlam_le2 : ‖lam‖ ≤ 2 := by linarith
  obtain ⟨hnd, hnfd⟩ := hasFDerivAt_norm_of_re_ge hZ_re
  have hR_fd : HasFDerivAt (fun r : ℝ ↦ ‖lam‖ * r) (‖lam‖ • ContinuousLinearMap.id ℝ ℝ) R := by
    simpa using (hasFDerivAt_id R).const_mul (‖lam‖ : ℝ)
  have hprod := hR_fd.fun_mul (hnd.hasFDerivAt.comp R hZd.hasFDerivAt)
  refine ⟨hprod.differentiableAt, ?_⟩
  change 0 ≤ fderiv ℝ (fun i ↦ ‖lam‖ * i * ((fun u ↦ ‖u‖) ∘ fun r ↦ Z r θ) i) R (1 : ℝ) ∧
    fderiv ℝ (fun i ↦ ‖lam‖ * i * ((fun u ↦ ‖u‖) ∘ fun r ↦ Z r θ) i) R (1 : ℝ) ≤ 1 - δ / 4
  rw [hprod.fderiv]; simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]
  have hnfd_apply : |fderiv ℝ (fun u : ℂ ↦ ‖u‖) (Z R θ) (fderiv ℝ (fun r ↦ Z r θ) R 1) -
      (fderiv ℝ (fun r ↦ Z r θ) R 1).re| ≤
      4 * ‖Z R θ - 1‖ * ‖fderiv ℝ (fun r ↦ Z r θ) R 1‖ := by
    have h := ContinuousLinearMap.le_opNorm
      (fderiv ℝ (fun u : ℂ ↦ ‖u‖) (Z R θ) - Complex.reCLM) (fderiv ℝ (fun r ↦ Z r θ) R 1)
    simpa [Real.norm_eq_abs] using h.trans (mul_le_mul_of_nonneg_right hnfd (norm_nonneg _))
  have hZd_norm := nsPolar_Z_dR_norm_le hAc0 hc21_le hlam_norm hδ0 hR hZfd
  set α : ℂ := c₂₁ / lam
  dsimp only [Function.comp_apply]
  generalize Z R θ = Zval at hZ_mod hZ_one hnfd_apply ⊢
  generalize fderiv ℝ (fun r ↦ Z r θ) R 1 = dZ at hZfd hnfd_apply hZd_norm ⊢
  generalize fderiv ℝ (fun u : ℂ ↦ ‖u‖) Zval dZ = dN at hnfd_apply ⊢
  have hdZ_re : |dZ.re - (-2 * δ * R)| ≤ 4 * C₄ * s ^ 3 := by
    have hre : (2 * α * ((s ^ 2 * R : ℝ) : ℂ)).re = -2 * δ * R := by
      rw [show 2 * α * ((s ^ 2 * R : ℝ) : ℂ) = ((s ^ 2 * R : ℝ) : ℂ) * (α * 2) by ring,
        Complex.re_ofReal_mul, show (α * 2).re = 2 * α.re by simp [mul_comm]]
      have h2 : α.re * s ^ 2 = -δ := by
        dsimp [α]; rw [hs_sq, div_neg, mul_neg,
          mul_div_cancel₀ _ (by intro h0; apply hα_neg.ne'; dsimp [α]; exact neg_eq_zero.mpr h0)]
      calc s ^ 2 * R * (2 * α.re) = 2 * (α.re * s ^ 2) * R := by ring
        _ = -2 * δ * R := by rw [h2]; ring
    rw [← hre]; exact (Complex.abs_re_le_norm _).trans hZfd
  have h4Z : 4 * ‖Zval - 1‖ * ‖dZ‖ ≤ 112 * K ^ 4 * δ ^ 2 := by
    have hCs3_K2 : C₄ * s ^ 3 ≤ K ^ 2 * δ :=
      hCs3_d.trans ((by linarith only [hδ0] : δ / 1000 ≤ 1 * δ).trans
        (mul_le_mul_of_nonneg_right (one_le_pow₀ hKp1) hδ0.le))
    have hZ1' : ‖Zval - 1‖ ≤ 4 * K ^ 2 * δ := by
      calc ‖Zval - 1‖ ≤ 2 * (A_c * s ^ 2) + 2 * (C₄ * s ^ 3) := by linarith only [hZ_one]
        _ ≤ 2 * (K ^ 2 * δ) + 2 * (K ^ 2 * δ) := add_le_add (by gcongr) (by gcongr)
        _ = 4 * K ^ 2 * δ := by ring
    have hdZ' : ‖dZ‖ ≤ 7 * K ^ 2 * δ := by
      calc ‖dZ‖ ≤ 3 * (A_c * s ^ 2) + 4 * (C₄ * s ^ 3) := by linarith only [hZd_norm]
        _ ≤ 3 * (K ^ 2 * δ) + 4 * (K ^ 2 * δ) := add_le_add (by gcongr) (by gcongr)
        _ = 7 * K ^ 2 * δ := by ring
    calc 4 * ‖Zval - 1‖ * ‖dZ‖ ≤ 4 * (4 * K ^ 2 * δ) * (7 * K ^ 2 * δ) := by gcongr
      _ = 112 * K ^ 4 * δ ^ 2 := by ring
  have hK4d2 : K ^ 4 * δ ^ 2 ≤ (1 / 1000) * δ := by
    calc K ^ 4 * δ ^ 2 = (K ^ 4 * δ) * δ := by ring
      _ ≤ (1 / 1000) * δ := by gcongr
  have hnormZ_b := abs_le.mp hZ_mod; have hdN_b := abs_le.mp hnfd_apply
  have hdZ_b := abs_le.mp hdZ_re; have hR_pos : 0 < R := by linarith [hR.1]
  have hlamR_3 : ‖lam‖ * R ≤ 3 := by nlinarith [hR.1, hR.2]
  have hdN_lo : -2 * δ * R - (δ / 250 + 112 / 1000 * δ) ≤ dN := by linarith
  have hdN_hi : dN ≤ -2 * δ * R + (δ / 250 + 112 / 1000 * δ) := by linarith
  have ht1_lo : ‖lam‖ * (1 - δ * R ^ 2) - 2 * (δ / 100) ≤ ‖lam‖ * ‖Zval‖ := by
    have := mul_le_mul_of_nonneg_left
      (by linarith : (1 - δ * R ^ 2) - δ / 100 ≤ ‖Zval‖) (norm_nonneg lam)
    linarith [mul_le_mul_of_nonneg_right hlam_le2 (by linarith : 0 ≤ δ / 100)]
  have ht1_hi : ‖lam‖ * ‖Zval‖ ≤ ‖lam‖ * (1 - δ * R ^ 2) + 2 * (δ / 100) := by
    have := mul_le_mul_of_nonneg_left
      (by linarith : ‖Zval‖ ≤ (1 - δ * R ^ 2) + δ / 100) (norm_nonneg lam)
    linarith [mul_le_mul_of_nonneg_right hlam_le2 (by linarith : 0 ≤ δ / 100)]
  have ht2_lo : ‖lam‖ * R * (-2 * δ * R) - 3 * (δ / 250 + 112 / 1000 * δ) ≤ ‖lam‖ * R * dN := by
    have := mul_le_mul_of_nonneg_left hdN_lo (mul_nonneg (norm_nonneg lam) hR_pos.le)
    linarith [mul_le_mul_of_nonneg_right hlamR_3 (by linarith : 0 ≤ δ / 250 + 112 / 1000 * δ)]
  have ht2_hi : ‖lam‖ * R * dN ≤ ‖lam‖ * R * (-2 * δ * R) + 3 * (δ / 250 + 112 / 1000 * δ) := by
    have := mul_le_mul_of_nonneg_left hdN_hi (mul_nonneg (norm_nonneg lam) hR_pos.le)
    linarith [mul_le_mul_of_nonneg_right hlamR_3 (by linarith : 0 ≤ δ / 250 + 112 / 1000 * δ)]
  have hmain : ‖lam‖ * (1 - δ * R ^ 2) + ‖lam‖ * R * (-2 * δ * R) =
      1 + δ * (1 - 3 * R ^ 2) - 3 * δ ^ 2 * R ^ 2 := by rw [hlam_norm]; ring
  have hR2_lo : 9 / 16 ≤ R ^ 2 :=
    (by norm_num : (9 / 16 : ℝ) = (3 / 4) ^ 2).trans_le (pow_le_pow_left₀ (by norm_num) hR.1 2)
  have hR2_hi : R ^ 2 ≤ 25 / 16 := (pow_le_pow_left₀ hR_pos.le hR.2 2).trans (by norm_num)
  have hd2_small : 3 * δ ^ 2 * R ^ 2 ≤ δ / 10 := by
    have : δ ^ 2 ≤ δ * (1 / 1000) := by simpa [sq] using mul_le_mul_of_nonneg_left hδ_1000 hδ0.le
    calc 3 * δ ^ 2 * R ^ 2 ≤ 3 * (δ * (1 / 1000)) * (25 / 16) := by gcongr
      _ ≤ δ / 10 := by linarith
  have hδR_lo : -(59 / 16 : ℝ) * δ ≤ δ * (1 - 3 * R ^ 2) :=
    (by ring : -(59 / 16 : ℝ) * δ = δ * (1 - 3 * (25 / 16))).trans_le
      (mul_le_mul_of_nonneg_left (by linarith) hδ0.le)
  have hδR_hi : δ * (1 - 3 * R ^ 2) ≤ -(11 / 16 : ℝ) * δ :=
    (mul_le_mul_of_nonneg_left (by linarith only [hR2_lo] : 1 - 3 * R ^ 2 ≤ -(11 / 16 : ℝ))
      hδ0.le).trans_eq (by ring)
  have h0_d2 : 0 ≤ 3 * δ ^ 2 * R ^ 2 := by positivity
  change 0 ≤ ‖lam‖ * R * dN + ‖Zval‖ * (‖lam‖ * 1) ∧
    ‖lam‖ * R * dN + ‖Zval‖ * (‖lam‖ * 1) ≤ 1 - δ / 4
  simp only [mul_one, mul_comm ‖Zval‖ ‖lam‖]
  exact ⟨by linarith only [hδ0, hδ_1000, hδR_lo, hd2_small, hmain, ht1_lo, ht2_lo],
    by linarith only [hδ0, hδR_hi, h0_d2, hmain, ht1_hi, ht2_hi]⟩

/-- **Annular Contraction and Dominance Bounds for Polar Rescaling**: for a conjugated normal-form
map $\widetilde{G}(w) = \lambda w + c_{21} w^2 \bar{w} + \widetilde{R}_4(w)$ with
$\|\lambda\| = 1 + \delta$ ($0 < \delta < (1000 K^4)^{-4}$) and $\mathrm{Re}(c_{21}/\lambda) \le
-L_0 < 0$, the polar-rescaled map $(R', \Phi')$ on $[3/4, 5/4] \times \mathbb{R}$ satisfies all
annular trapping, radial contraction, angular monotonicity, cross-Lipschitz, and Graph Transform
dominance inequalities with slope bound $L = \sqrt{\sqrt{\delta}}$. -/
theorem nsPolar_graphTransform_hypotheses
    {G_tilde : ℂ → ℂ} {lam c₂₁ : ℂ} {r₁ C₄ L₀ A_c K : ℝ}
    (hr₁ : 0 < r₁) (hC₄ : 0 ≤ C₄) (hL₀ : 0 < L₀) (hc21_le : ‖c₂₁‖ ≤ A_c)
    (hK : 1 + r₁⁻¹ + C₄ + L₀⁻¹ + A_c ≤ K) (hlyap : L₀ ≤ -(c₂₁ / lam).re)
    (hG_diff : ∀ w ∈ Metric.ball (0 : ℂ) r₁, DifferentiableAt ℝ G_tilde w)
    (hG_rem : ∀ w ∈ Metric.ball (0 : ℂ) r₁,
      ‖G_tilde w - nfNormalForm lam c₂₁ w‖ ≤ C₄ * ‖w‖ ^ 4 ∧
      ‖fderiv ℝ (fun u ↦ G_tilde u - nfNormalForm lam c₂₁ u) w‖ ≤ C₄ * ‖w‖ ^ 3) :
    ∀ {δ : ℝ}, 0 < δ → δ < (1 / (1000 * K ^ 4)) ^ 4 → ‖lam‖ = 1 + δ →
      let s := nsRadialScale lam c₂₁
      let R' := nsPolarRadius G_tilde lam c₂₁ s
      let Φ' := nsPolarAngle G_tilde lam c₂₁ s
      let L := Real.sqrt (Real.sqrt δ)
      let κ := 1 - δ / 4
      let c_rθ := 10 * C₄ * s ^ 3
      let c_θr := 9 * A_c * s ^ 2 + 12 * C₄ * s ^ 3
      let m_θ := 1 - 12 * C₄ * s ^ 3
      0 < s ∧ 2 * s < r₁ ∧ 0 ≤ L ∧ 0 ≤ κ ∧ 0 ≤ c_rθ ∧ 0 ≤ c_θr ∧
      (∀ r ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), Function.Periodic (R' r) (2 * Real.pi)) ∧
      (∀ r ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), ∀ θ, Φ' r (θ + 2 * Real.pi) = Φ' r θ + 2 * Real.pi) ∧
      (∀ r ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), Continuous (Φ' r)) ∧
      (∀ r ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), ∀ θ, R' r θ ∈ Set.Icc (3 / 4 + δ / 8) (5 / 4 - δ / 4)) ∧
      (∀ r₁' ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), ∀ r₂' ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), ∀ θ₁ θ₂,
        |R' r₁' θ₁ - R' r₂' θ₂| ≤ κ * |r₁' - r₂'| + c_rθ * |θ₁ - θ₂|) ∧
      (∀ r ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), ∀ θ₁ θ₂, θ₁ ≤ θ₂ →
        m_θ * (θ₂ - θ₁) ≤ Φ' r θ₂ - Φ' r θ₁) ∧
      (∀ r₁' ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), ∀ r₂' ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), ∀ θ,
        |Φ' r₁' θ - Φ' r₂' θ| ≤ c_θr * |r₁' - r₂'|) ∧
      0 < m_θ - c_θr * L ∧ κ * L + c_rθ ≤ L * (m_θ - c_θr * L) ∧
      κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L)) < 1 ∧
      ∀ r ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), ∀ θ : ℝ,
        nsRescaledMap G_tilde s ((r : ℂ) * Complex.exp (θ * Complex.I)) =
          (R' r θ : ℂ) * Complex.exp (Φ' r θ * Complex.I) := by
  intro δ hδ0 hδ_lt hlam_norm; dsimp only
  have hAc0 : 0 ≤ A_c := (norm_nonneg c₂₁).trans hc21_le
  have hKp1 : 1 ≤ K := by linarith [inv_nonneg.mpr hr₁.le, inv_nonneg.mpr hL₀.le]
  set s := nsRadialScale lam c₂₁; set R' := nsPolarRadius G_tilde lam c₂₁ s
  set Φ' := nsPolarAngle G_tilde lam c₂₁ s; set L := Real.sqrt (Real.sqrt δ)
  set κ := 1 - δ / 4; set c_rθ := 10 * C₄ * s ^ 3
  set c_θr := 9 * A_c * s ^ 2 + 12 * C₄ * s ^ 3; set m_θ := 1 - 12 * C₄ * s ^ 3
  set Z := nsPerturbationFactor G_tilde lam c₂₁ s
  obtain ⟨hs_pos, h2s_lt, hs_sq, hL_nonneg, hL_le1, _, _, hK4L, hK4d, hδ_1000,
    hAs2, hCs3, _⟩ := nsPolar_scale_bounds hr₁ hC₄ hL₀ hc21_le hK hlyap hlam_norm hδ0 hδ_lt
  obtain ⟨hZ_est, hZ_dR, hZ_dθ, hZ_per⟩ :=
    nsPolar_Z_estimates hr₁ hC₄ hL₀ hc21_le hK hlyap hlam_norm hδ0 hδ_lt hG_diff hG_rem
  have hlam0 : lam ≠ 0 := by intro h0; rw [h0, norm_zero] at hlam_norm; linarith
  have hα_neg : 0 < -(c₂₁ / lam).re := by linarith
  have hCs3_d : C₄ * s ^ 3 ≤ δ / 1000 :=
    hCs3.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hδ0.le hL_le1) (by norm_num))
  have hK24 : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hKp1 (by norm_num)
  have harg_b : ∀ R ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), ∀ θ : ℝ,
      DifferentiableAt ℝ Complex.arg (Z R θ) ∧ ‖fderiv ℝ Complex.arg (Z R θ)‖ ≤ 3 := fun R hR θ ↦ by
    obtain ⟨_, hre, _⟩ := hZ_est R hR θ
    obtain ⟨had, hafd⟩ := hasFDerivAt_arg_of_re_pos (by linarith only [hre])
    exact ⟨had, hafd.trans (by rw [div_le_iff₀ (by linarith only [hre])]; linarith only [hre])⟩
  have hR'_dR : ∀ R ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), ∀ θ : ℝ,
      DifferentiableAt ℝ (fun r ↦ R' r θ) R ∧
        0 ≤ fderiv ℝ (fun r ↦ R' r θ) R (1 : ℝ) ∧
        fderiv ℝ (fun r ↦ R' r θ) R (1 : ℝ) ≤ κ := fun R hR θ ↦
    nsPolar_R'_dR hs_sq hAc0 hc21_le hKp1 hlam_norm hδ0 hδ_1000 hK4d hAs2 hCs3_d
      hα_neg hR θ (hZ_est R hR θ).1 (hZ_est R hR θ).2.1 (hZ_est R hR θ).2.2
      (hZ_dR R hR θ).1 (hZ_dR R hR θ).2
  have hΦ'_dθ : ∀ R ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), ∀ θ : ℝ,
      DifferentiableAt ℝ (fun t ↦ Φ' R t) θ ∧ m_θ ≤ fderiv ℝ (fun t ↦ Φ' R t) θ (1 : ℝ) ∧
        ‖fderiv ℝ (fun t ↦ Φ' R t) θ (1 : ℝ) - 1‖ ≤ 12 * C₄ * s ^ 3 := fun R hR θ ↦ by
    obtain ⟨hZd, hZfd⟩ := hZ_dθ R hR θ; obtain ⟨had, hafd⟩ := harg_b R hR θ
    have htot : HasFDerivAt (fun t ↦ Φ' R t)
        (ContinuousLinearMap.id ℝ ℝ +
          (fderiv ℝ Complex.arg (Z R θ)).comp (fderiv ℝ (fun t ↦ Z R t) θ)) θ := by
      convert ((hasFDerivAt_id θ).add_const (Complex.arg lam)).fun_add
        (had.hasFDerivAt.comp θ hZd.hasFDerivAt) using 1
      ext t; dsimp [Φ', nsPolarAngle, Z]
    have hb : |fderiv ℝ Complex.arg (Z R θ) (fderiv ℝ (fun t ↦ Z R t) θ (1 : ℝ))| ≤
        12 * C₄ * s ^ 3 :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul hafd hZfd (norm_nonneg _) (by norm_num)).trans_eq (by ring))
    refine ⟨htot.differentiableAt, ?_, ?_⟩ <;>
      rw [htot.fderiv] <;>
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        add_sub_cancel_left]
    · dsimp [m_θ]; linarith only [(abs_le.mp hb).1]
    · exact hb
  have hΦ'_dR : ∀ R ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), ∀ θ : ℝ,
      DifferentiableAt ℝ (fun r ↦ Φ' r θ) R ∧ ‖fderiv ℝ (fun r ↦ Φ' r θ) R (1 : ℝ)‖ ≤ c_θr :=
    fun R hR θ ↦ by
    obtain ⟨hZd, hZfd⟩ := hZ_dR R hR θ; obtain ⟨had, hafd⟩ := harg_b R hR θ
    have htot : HasFDerivAt (fun r ↦ Φ' r θ)
        ((fderiv ℝ Complex.arg (Z R θ)).comp (fderiv ℝ (fun r ↦ Z r θ) R)) R := by
      convert (had.hasFDerivAt.comp R hZd.hasFDerivAt).const_add (θ + Complex.arg lam) using 1
      ext r; dsimp [Φ', nsPolarAngle, Z]
    refine ⟨htot.differentiableAt, ?_⟩
    rw [htot.fderiv]; simp only [ContinuousLinearMap.comp_apply]
    have hZfd' : ‖fderiv ℝ (fun r ↦ Z r θ) R (1 : ℝ) -
        2 * (c₂₁ / lam) * ((s ^ 2 * R : ℝ) : ℂ)‖ ≤ 4 * C₄ * s ^ 3 := by
      dsimp [Z, s]; convert hZfd using 3
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hafd (nsPolar_Z_dR_norm_le hAc0 hc21_le hlam_norm hδ0 hR hZfd')
        (norm_nonneg _) (by norm_num)).trans_eq (by dsimp [c_θr]; ring))
  have hcθr_L : c_θr * L ≤ δ / 32 := by
    have h1 : 9 * A_c * s ^ 2 + 12 * C₄ * s ^ 3 ≤ 9 * (K ^ 2 * δ) + 12 * (δ / 1000) := by
      calc 9 * A_c * s ^ 2 + 12 * C₄ * s ^ 3 = 9 * (A_c * s ^ 2) + 12 * (C₄ * s ^ 3) := by ring
        _ ≤ 9 * (K ^ 2 * δ) + 12 * (δ / 1000) := by gcongr
    have h2 : K ^ 2 * L ≤ K ^ 4 * L := mul_le_mul_of_nonneg_right hK24 hL_nonneg
    dsimp [c_θr]
    calc (9 * A_c * s ^ 2 + 12 * C₄ * s ^ 3) * L
        ≤ (9 * (K ^ 2 * δ) + 12 * (δ / 1000)) * L := mul_le_mul_of_nonneg_right h1 hL_nonneg
      _ = 9 * (K ^ 2 * L) * δ + (12 / 1000) * δ * L := by ring
      _ ≤ 9 * (K ^ 4 * L) * δ + (12 / 1000) * δ * 1 := by gcongr
      _ ≤ 9 * (1 / 1000) * δ + (12 / 1000) * δ * 1 := by gcongr
      _ ≤ δ / 32 := by linarith only [hδ0]
  have hμ_pos : 0 < m_θ - c_θr * L := by dsimp [m_θ]; linarith only [hcθr_L, hCs3_d, hδ_1000]
  have hL_inv : κ * L + c_rθ ≤ L * (m_θ - c_θr * L) := by
    have h2 : L * (1 - δ / 16) ≤ L * (m_θ - c_θr * L) :=
      mul_le_mul_of_nonneg_left (by dsimp [m_θ]; linarith only [hcθr_L, hCs3_d, hδ0]) hL_nonneg
    have h3 : (1 - δ / 4) * L + 10 * (δ * L / 1000) ≤ L * (1 - δ / 16) := by
      nlinarith only [hδ0, hL_nonneg]
    dsimp [κ, c_rθ]; linarith only [h2, h3, hCs3]
  have hq_lt : κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L)) < 1 := by
    have hm1 : m_θ - c_θr * L ≤ 1 := by
      dsimp [m_θ]; have : 0 ≤ C₄ * s ^ 3 := by positivity
      have : 0 ≤ c_θr * L := by positivity
      linarith only [‹0 ≤ C₄ * s ^ 3›, ‹0 ≤ c_θr * L›]
    have h1 : κ * L + c_rθ ≤ L := hL_inv.trans (mul_le_of_le_one_right hL_nonneg hm1)
    have h2 : c_θr / (m_θ - c_θr * L) ≤ 2 * c_θr := by
      rw [div_le_iff₀ hμ_pos]
      have : 1 / 2 ≤ m_θ - c_θr * L := by dsimp [m_θ]; linarith only [hcθr_L, hCs3_d, hδ_1000]
      nlinarith [show 0 ≤ c_θr by dsimp [c_θr]; positivity]
    have h3 : (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L)) ≤ 2 * (c_θr * L) :=
      (mul_le_mul h1 h2 (by positivity) hL_nonneg).trans_eq (by ring)
    dsimp [κ] at h3 ⊢; linarith only [h3, hcθr_L, hδ0]
  refine ⟨hs_pos, h2s_lt, hL_nonneg, by dsimp [κ]; linarith only [hδ_1000],
    by dsimp [c_rθ]; positivity, by dsimp [c_θr]; positivity,
    fun r _ θ ↦ by dsimp [R', nsPolarRadius]; rw [hZ_per],
    fun r _ θ ↦ by dsimp [Φ', nsPolarAngle]; rw [hZ_per]; ring,
    fun r hr ↦ Continuous.add (continuous_id.add continuous_const)
      (Complex.continuousOn_arg.comp_continuous
        (continuous_iff_continuousAt.mpr fun θ ↦ (hZ_dθ r hr θ).1.continuousAt)
        fun θ ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith only [(hZ_est r hr θ).2.1]))),
    fun r hr θ ↦ ?_, fun r₁' hr₁' r₂' hr₂' θ₁ θ₂ ↦ ?_, fun r hr θ₁ θ₂ hle ↦ ?_,
    fun r₁' hr₁' r₂' hr₂' θ ↦ by
      simpa [Real.norm_eq_abs] using mvt_convex_1d (convex_Icc (3 / 4) (5 / 4))
        (by positivity : 0 ≤ c_θr) (fun r hr ↦ hΦ'_dR r hr θ) hr₁' hr₂',
    hμ_pos, hL_inv, hq_lt,
    fun r hr θ ↦ nsPerturbationFactor_reconstruct hlam0 hs_pos (lt_of_lt_of_le (by norm_num) hr.1)⟩
  · have hnormZ_b := abs_le.mp (hZ_est r hr θ).1
    have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
    have hlam_r : ‖lam‖ * r ≤ 5 / 2 := by nlinarith only [hr.1, hr.2, hlam_norm, hδ_1000]
    have hprod_id : ‖lam‖ * r * (1 - δ * r ^ 2) = r + δ * r * (1 - r ^ 2) - δ ^ 2 * r ^ 3 := by
      rw [hlam_norm]; ring
    have hd2_b : δ ^ 2 * r ^ 3 ≤ δ / 100 := by
      have hd2 : δ ^ 2 ≤ δ * (1 / 1000) := by
        simpa [sq] using mul_le_mul_of_nonneg_left hδ_1000 hδ0.le
      have hr3 : r ^ 3 ≤ 2 := (pow_le_pow_left₀ hr_pos.le hr.2 3).trans (by norm_num)
      calc δ ^ 2 * r ^ 3 ≤ (δ * (1 / 1000)) * 2 := by gcongr
        _ ≤ δ / 100 := by linarith only [hδ0]
    have h1_lo : ‖lam‖ * r * (1 - δ * r ^ 2) - (5 / 2) * (δ / 100) ≤ ‖lam‖ * r * ‖Z r θ‖ := by
      have := mul_le_mul_of_nonneg_left (by linarith : (1 - δ * r ^ 2) - δ / 100 ≤ ‖Z r θ‖)
        (mul_nonneg (norm_nonneg lam) hr_pos.le)
      linarith [mul_le_mul_of_nonneg_right hlam_r (by linarith : 0 ≤ δ / 100)]
    have h1_hi : ‖lam‖ * r * ‖Z r θ‖ ≤ ‖lam‖ * r * (1 - δ * r ^ 2) + (5 / 2) * (δ / 100) := by
      have := mul_le_mul_of_nonneg_left (by linarith : ‖Z r θ‖ ≤ (1 - δ * r ^ 2) + δ / 100)
        (mul_nonneg (norm_nonneg lam) hr_pos.le)
      linarith [mul_le_mul_of_nonneg_right hlam_r (by linarith : 0 ≤ δ / 100)]
    have h0_d2 : 0 ≤ δ ^ 2 * r ^ 3 := by positivity
    change ‖lam‖ * r * ‖Z r θ‖ ∈ Set.Icc (3 / 4 + δ / 8) (5 / 4 - δ / 4)
    refine ⟨?_, ?_⟩
    · have h4 : 3 / 4 + (11 / 64 : ℝ) * δ ≤ r + δ * r * (1 - r ^ 2) := by
        rcases le_or_gt r (7 / 8) with hle7 | hgt7
        · have hr2 : r ^ 2 ≤ 49 / 64 := (pow_le_pow_left₀ hr_pos.le hle7 2).trans (by norm_num)
          have h3 : (11 / 64 : ℝ) ≤ r * (1 - r ^ 2) := by nlinarith only [hr.1, hle7, hr2]
          nlinarith only [hr.1, hδ0, h3]
        · have hr2 : r ^ 2 ≤ 25 / 16 := (pow_le_pow_left₀ hr_pos.le hr.2 2).trans (by norm_num)
          have h3 : -(45 / 64 : ℝ) ≤ r * (1 - r ^ 2) := by nlinarith only [hr.1, hr.2, hr2]
          nlinarith only [hgt7, hδ_1000, hδ0, h3]
      linarith only [hδ0, h4, hd2_b, hprod_id, h1_lo]
    · have h4 : r + δ * r * (1 - r ^ 2) ≤ 5 / 4 - (19 / 64 : ℝ) * δ := by
        rcases le_or_gt r (9 / 8) with hle9 | hgt9
        · have hr2_lo : 9 / 16 ≤ r ^ 2 :=
            (by norm_num : (9 / 16 : ℝ) = (3 / 4) ^ 2).trans_le
              (pow_le_pow_left₀ (by norm_num) hr.1 2)
          have h3 : r * (1 - r ^ 2) ≤ 1 := by nlinarith only [hr.1, hr.2, hr2_lo]
          nlinarith only [hle9, hδ_1000, hδ0, h3]
        · have hr2_lo : 81 / 64 ≤ r ^ 2 :=
            (by norm_num : (81 / 64 : ℝ) = (9 / 8) ^ 2).trans_le
              (pow_le_pow_left₀ (by norm_num) hgt9.le 2)
          have h3 : r * (1 - r ^ 2) ≤ -(19 / 64 : ℝ) := by nlinarith only [hgt9, hr.2, hr2_lo]
          nlinarith only [hr.2, hδ0, h3]
      linarith only [hδ0, h4, h0_d2, hprod_id, h1_hi]
  · have hR_lip : |R' r₁' θ₁ - R' r₂' θ₁| ≤ κ * |r₁' - r₂'| := by
      simpa [Real.norm_eq_abs] using mvt_convex_1d (convex_Icc (3 / 4) (5 / 4))
        (by dsimp [κ]; linarith) (fun r hr ↦ ⟨(hR'_dR r hr θ₁).1, by
          rw [Real.norm_eq_abs, abs_of_nonneg (hR'_dR r hr θ₁).2.1]; exact (hR'_dR r hr θ₁).2.2⟩)
        hr₁' hr₂'
    have hZ_diff : ‖Z r₂' θ₁ - Z r₂' θ₂‖ ≤ 4 * C₄ * s ^ 3 * |θ₁ - θ₂| :=
      mvt_convex_1d convex_univ (by positivity) (fun t _ ↦ hZ_dθ r₂' hr₂' t)
        (Set.mem_univ θ₁) (Set.mem_univ θ₂)
    have hlam_r2 : ‖lam‖ * r₂' ≤ 5 / 2 := by nlinarith only [hr₂'.1, hr₂'.2, hlam_norm, hδ_1000]
    have hθ_lip : |R' r₂' θ₁ - R' r₂' θ₂| ≤ c_rθ * |θ₁ - θ₂| := by
      change |‖lam‖ * r₂' * ‖Z r₂' θ₁‖ - ‖lam‖ * r₂' * ‖Z r₂' θ₂‖| ≤ c_rθ * |θ₁ - θ₂|
      calc |‖lam‖ * r₂' * ‖Z r₂' θ₁‖ - ‖lam‖ * r₂' * ‖Z r₂' θ₂‖|
          = (‖lam‖ * r₂') * |‖Z r₂' θ₁‖ - ‖Z r₂' θ₂‖| := by
            rw [← mul_sub, abs_mul,
              abs_of_nonneg (mul_nonneg (norm_nonneg lam) (by linarith only [hr₂'.1]))]
        _ ≤ (5 / 2 : ℝ) * ‖Z r₂' θ₁ - Z r₂' θ₂‖ :=
            mul_le_mul hlam_r2 (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by norm_num)
        _ ≤ (5 / 2 : ℝ) * (4 * C₄ * s ^ 3 * |θ₁ - θ₂|) := by gcongr
        _ = c_rθ * |θ₁ - θ₂| := by dsimp [c_rθ]; ring
    exact (abs_sub_le (R' r₁' θ₁) (R' r₂' θ₁) (R' r₂' θ₂)).trans (add_le_add hR_lip hθ_lip)
  · have hdiff_sub : |(Φ' r θ₂ - θ₂) - (Φ' r θ₁ - θ₁)| ≤ 12 * C₄ * s ^ 3 * |θ₂ - θ₁| := by
      simpa [Real.norm_eq_abs] using mvt_convex_1d (f := fun u ↦ Φ' r u - u) convex_univ
        (by positivity) (fun t _ ↦ ⟨(hΦ'_dθ r hr t).1.sub differentiableAt_id, by
          have hsub_fd : fderiv ℝ (fun u ↦ Φ' r u - u) t =
              fderiv ℝ (fun u ↦ Φ' r u) t - ContinuousLinearMap.id ℝ ℝ :=
            ((hΦ'_dθ r hr t).1.hasFDerivAt.fun_sub (hasFDerivAt_id (x := t))).fderiv
          rw [hsub_fd, sub_apply, ContinuousLinearMap.id_apply, Real.norm_eq_abs]
          exact (hΦ'_dθ r hr t).2.2⟩) (Set.mem_univ θ₂) (Set.mem_univ θ₁)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdiff_sub
    have h1 := (abs_le.mp hdiff_sub).1
    change m_θ * (θ₂ - θ₁) ≤ Φ' r θ₂ - Φ' r θ₁; dsimp [m_θ]; linarith

/-- Non-resonance of a cubic normal-form multiplier $\lambda$ is preserved under inversion
$\lambda \mapsto \lambda^{-1}$. -/
theorem isNonresonantNormalForm_inv {lam : ℂ} (hres : IsNonresonantNormalForm lam) :
    IsNonresonantNormalForm lam⁻¹ := by
  rw [isNonresonantNormalForm_iff] at hres ⊢
  obtain ⟨h2, h11, h02, h3, h12, h03⟩ := hres
  have hlam0 : lam ≠ 0 := by intro h0; apply h2; simp [h0]
  have hconj0 : starRingEnd ℂ lam ≠ 0 := star_ne_zero.mpr hlam0
  have hns : (‖lam‖ ^ 2 : ℂ) = lam * starRingEnd ℂ lam := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hns_inv : (‖lam⁻¹‖ ^ 2 : ℂ) = lam⁻¹ * (starRingEnd ℂ lam)⁻¹ := by
    rw [← Complex.ofReal_pow, norm_inv, inv_pow, Complex.ofReal_inv, Complex.ofReal_pow,
      hns, mul_inv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; field_simp [hlam0] at heq; apply h2; linear_combination -lam * heq
  · intro heq; rw [hns_inv] at heq; field_simp [hlam0, hconj0] at heq
    have hconj1 : starRingEnd ℂ lam = 1 := by linear_combination -heq
    have hlam1 : lam = 1 := by simpa using congrArg (starRingEnd ℂ) hconj1
    apply h11; simp [hlam1]
  · intro heq; rw [map_inv₀] at heq; field_simp [hlam0, hconj0] at heq
    apply h02; linear_combination -heq
  · intro heq; field_simp [hlam0] at heq; apply h3; linear_combination -lam * heq
  · intro heq; rw [hns_inv, map_inv₀] at heq; field_simp [hlam0, hconj0] at heq
    apply h12; rw [hns]; linear_combination -lam * heq
  · intro heq; rw [map_inv₀] at heq; field_simp [hlam0, hconj0] at heq
    apply h03; linear_combination -heq

private noncomputable def conjCLM : ℂ →L[ℝ] ℂ := Complex.conjLIE.toContinuousLinearEquiv

private lemma hasFDerivAt_star (u : ℂ) : HasFDerivAt (starRingEnd ℂ) conjCLM u :=
  conjCLM.hasFDerivAt

private lemma nfNormalForm_fderiv_eq (lam c₂₁ u : ℂ) :
    fderiv ℝ (nfNormalForm lam c₂₁) u =
      lam • ContinuousLinearMap.id ℝ ℂ +
        c₂₁ • (u ^ 2 • conjCLM + starRingEnd ℂ u • ((2 * u) • ContinuousLinearMap.id ℝ ℂ)) := by
  have hd1 : HasFDerivAt (fun x : ℂ ↦ lam * x) (lam • ContinuousLinearMap.id ℝ ℂ) u := by
    simpa using (hasFDerivAt_id u).const_mul lam
  have hd2 : HasFDerivAt (fun x : ℂ ↦ c₂₁ * x ^ 2 * starRingEnd ℂ x)
      (c₂₁ • (u ^ 2 • conjCLM + starRingEnd ℂ u • ((2 * u) • ContinuousLinearMap.id ℝ ℂ))) u := by
    have hpow := (hasDerivAt_pow 2 u).hasFDerivAt.restrictScalars ℝ
    have hmul := (hpow.fun_mul (hasFDerivAt_star u)).const_mul c₂₁
    have hfn2 : (fun x : ℂ ↦ c₂₁ * x ^ 2 * starRingEnd ℂ x) =
        fun x ↦ c₂₁ * (x ^ 2 * starRingEnd ℂ x) := by ext x; ring
    rw [hfn2]; convert hmul using 1
    ext y; simp only [smul_apply, add_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
  have hfn : nfNormalForm lam c₂₁ = fun x ↦ lam * x + c₂₁ * x ^ 2 * starRingEnd ℂ x :=
    funext (nfNormalForm_def lam c₂₁)
  rw [hfn, (hd1.fun_add hd2).fderiv]

private lemma norm_nfNormalForm_cubic_op (u : ℂ) :
    ‖u ^ 2 • conjCLM + starRingEnd ℂ u • ((2 * u) • ContinuousLinearMap.id ℝ ℂ)‖ ≤
      3 * ‖u‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  have hcv : ‖conjCLM v‖ = ‖v‖ := Complex.norm_conj v
  calc ‖u ^ 2 * conjCLM v + starRingEnd ℂ u * (2 * u * v)‖
      ≤ ‖u ^ 2 * conjCLM v‖ + ‖starRingEnd ℂ u * (2 * u * v)‖ := norm_add_le _ _
    _ = ‖u‖ ^ 2 * ‖v‖ + ‖u‖ * (2 * ‖u‖ * ‖v‖) := by
        simp only [norm_mul, norm_pow, Complex.norm_conj, Complex.norm_ofNat, hcv]
    _ = 3 * ‖u‖ ^ 2 * ‖v‖ := by ring

private lemma monomial_pq_O4 {k : ℂ} {p q : ℕ} (hpq : 5 ≤ p + q) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖k * w ^ p * (starRingEnd ℂ w) ^ q‖ ≤ ‖k‖ * ‖w‖ ^ 4 ∧
      ‖fderiv ℝ (fun u ↦ k * u ^ p * (starRingEnd ℂ u) ^ q) w‖ ≤ (p + q : ℝ) * ‖k‖ * ‖w‖ ^ 3 := by
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hpow_le : ∀ {a b : ℕ}, b ≤ a → ‖w‖ ^ a ≤ ‖w‖ ^ b := fun hba ↦
    pow_le_pow_of_le_one hw0 hw hba
  have hval : ‖k * w ^ p * (starRingEnd ℂ w) ^ q‖ ≤ ‖k‖ * ‖w‖ ^ 4 := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (hpow_le (by omega)) (norm_nonneg k)
  refine ⟨hval, ?_⟩
  have hd1 := (hasDerivAt_pow p w).hasFDerivAt.restrictScalars ℝ
  have hd2 : HasFDerivAt (fun u : ℂ ↦ (starRingEnd ℂ u) ^ q)
      (((q : ℂ) * (starRingEnd ℂ w) ^ (q - 1)) • conjCLM) w := by
    have hpowq := (hasDerivAt_pow q (starRingEnd ℂ w)).hasFDerivAt.restrictScalars ℝ
    have hcomp := hpowq.comp w (hasFDerivAt_star w)
    convert hcomp using 1
    · rfl
    · ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul]; ring
  have hprod : HasFDerivAt (fun u ↦ k * u ^ p * (starRingEnd ℂ u) ^ q)
      (k • (w ^ p • (((q : ℂ) * (starRingEnd ℂ w) ^ (q - 1)) • conjCLM) +
        (starRingEnd ℂ w) ^ q • (((p : ℂ) * w ^ (p - 1)) • ContinuousLinearMap.id ℝ ℂ))) w := by
    have hmul := (hd1.const_mul k).fun_mul hd2
    have hfn3 : (fun u : ℂ ↦ k * u ^ p * (starRingEnd ℂ u) ^ q) =
        fun u ↦ (k * u ^ p) * (starRingEnd ℂ u) ^ q := by ext u; ring
    rw [hfn3]; convert hmul using 1
    ext v; simp only [smul_apply, add_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
  rw [hprod.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [smul_apply, add_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  have ht1 : ‖w ^ p * ((q : ℂ) * (starRingEnd ℂ w) ^ (q - 1) * conjCLM v)‖ ≤
      (q : ℝ) * ‖w‖ ^ 3 * ‖v‖ := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
        Complex.norm_conj, show conjCLM v = starRingEnd ℂ v from rfl, Complex.norm_conj]
      have hexp : p + (q - 1) = p + q - 1 := by omega
      calc ‖w‖ ^ p * ((q : ℝ) * ‖w‖ ^ (q - 1) * ‖v‖)
          = (q : ℝ) * ‖w‖ ^ (p + (q - 1)) * ‖v‖ := by rw [pow_add]; ring
        _ ≤ (q : ℝ) * ‖w‖ ^ 3 * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hexp ▸ hpow_le (by omega)) (Nat.cast_nonneg _))
              (norm_nonneg v)
  have ht2 : ‖(starRingEnd ℂ w) ^ q * ((p : ℂ) * w ^ (p - 1) * v)‖ ≤
      (p : ℝ) * ‖w‖ ^ 3 * ‖v‖ := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_conj]
      have hexp : q + (p - 1) = p + q - 1 := by omega
      calc ‖w‖ ^ q * ((p : ℝ) * ‖w‖ ^ (p - 1) * ‖v‖)
          = (p : ℝ) * ‖w‖ ^ (q + (p - 1)) * ‖v‖ := by rw [pow_add]; ring
        _ ≤ (p : ℝ) * ‖w‖ ^ 3 * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hexp ▸ hpow_le (by omega)) (Nat.cast_nonneg _))
              (norm_nonneg v)
  calc ‖k * (w ^ p * ((q : ℂ) * (starRingEnd ℂ w) ^ (q - 1) * conjCLM v) +
        (starRingEnd ℂ w) ^ q * ((p : ℂ) * w ^ (p - 1) * v))‖
      = ‖k‖ * ‖w ^ p * ((q : ℂ) * (starRingEnd ℂ w) ^ (q - 1) * conjCLM v) +
          (starRingEnd ℂ w) ^ q * ((p : ℂ) * w ^ (p - 1) * v)‖ := norm_mul _ _
    _ ≤ ‖k‖ * ((q : ℝ) * ‖w‖ ^ 3 * ‖v‖ + (p : ℝ) * ‖w‖ ^ 3 * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ht1 ht2)) (norm_nonneg k)
    _ = (p + q : ℝ) * ‖k‖ * ‖w‖ ^ 3 * ‖v‖ := by ring

private lemma exists_inv_normalForm_linear
    {G_tilde Ginv_tilde : ℂ → ℂ} {lam c₂₁ : ℂ} {r₁ C₄ : ℝ}
    (hlam_pos : 0 < ‖lam‖) (hr₁ : 0 < r₁) (hC₄ : 0 ≤ C₄)
    (hG_diff : ∀ u ∈ Metric.ball (0 : ℂ) r₁, DifferentiableAt ℝ G_tilde u)
    (hG_rem : ∀ u ∈ Metric.ball (0 : ℂ) r₁,
      ‖G_tilde u - nfNormalForm lam c₂₁ u‖ ≤ C₄ * ‖u‖ ^ 4 ∧
      ‖fderiv ℝ (fun x ↦ G_tilde x - nfNormalForm lam c₂₁ x) u‖ ≤ C₄ * ‖u‖ ^ 3)
    (hGinv_diff : ∀ w ∈ Metric.ball (0 : ℂ) r₁, DifferentiableAt ℝ Ginv_tilde w)
    (hGinv0 : Ginv_tilde 0 = 0)
    (hGinv_left : ∀ w ∈ Metric.ball (0 : ℂ) r₁, G_tilde (Ginv_tilde w) = w) :
    ∃ r_a : ℝ, 0 < r_a ∧ r_a ≤ r₁ ∧
      ∀ w ∈ Metric.ball (0 : ℂ) r_a,
        Ginv_tilde w ∈ Metric.ball (0 : ℂ) r₁ ∧
        ‖Ginv_tilde w‖ ≤ (2 * ‖lam⁻¹‖) * ‖w‖ ∧
        ‖fderiv ℝ Ginv_tilde w‖ ≤ 2 * ‖lam⁻¹‖ := by
  set N := nfNormalForm lam c₂₁
  set r_b := min (r₁ / 2) (min 1 (‖lam‖ / (2 * (3 * ‖c₂₁‖ + C₄ + 1))))
  have hrb_pos : 0 < r_b :=
    lt_min (by linarith) (lt_min zero_lt_one (div_pos hlam_pos (by positivity)))
  have hrb_r1 : r_b < r₁ := (min_le_left _ _).trans_lt (by linarith)
  have hrb_1 : r_b ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrb_lam : (3 * ‖c₂₁‖ + C₄) * r_b ≤ ‖lam‖ / 2 := by
    have h1 : r_b ≤ ‖lam‖ / (2 * (3 * ‖c₂₁‖ + C₄ + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc (3 * ‖c₂₁‖ + C₄) * r_b ≤ (3 * ‖c₂₁‖ + C₄ + 1) * (‖lam‖ / (2 * (3 * ‖c₂₁‖ + C₄ + 1))) :=
          mul_le_mul (by linarith) h1 hrb_pos.le (by positivity)
      _ = ‖lam‖ / 2 := by field_simp [show 3 * ‖c₂₁‖ + C₄ + 1 ≠ 0 by positivity]
  have hG_lower : ∀ u : ℂ, ‖u‖ ≤ r_b →
      (‖lam‖ / 2) * ‖u‖ ≤ ‖G_tilde u‖ ∧
        ∀ v : ℂ, (‖lam‖ / 2) * ‖v‖ ≤ ‖fderiv ℝ G_tilde u v‖ := fun u hu ↦ by
    have hu_r1 : u ∈ Metric.ball (0 : ℂ) r₁ :=
      Metric.mem_ball.mpr (by simpa [dist_zero_right] using hu.trans_lt hrb_r1)
    have hu1 : ‖u‖ ≤ 1 := hu.trans hrb_1
    have hcoeff : (3 * ‖c₂₁‖ + C₄) * ‖u‖ ^ 2 ≤ ‖lam‖ / 2 :=
      (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg u]) (by positivity)).trans hrb_lam
    refine ⟨?_, fun v ↦ ?_⟩
    · have heq : lam * u = G_tilde u - (c₂₁ * u ^ 2 * starRingEnd ℂ u + (G_tilde u - N u)) := by
        dsimp [N]; rw [nfNormalForm_def]; ring
      have htri : ‖lam * u‖ ≤ ‖G_tilde u‖ + (‖c₂₁‖ * ‖u‖ ^ 3 + C₄ * ‖u‖ ^ 4) := by
        rw [heq]; grw [norm_sub_le, norm_add_le]; gcongr
        · rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj]
          linarith [show ‖u‖ ^ 2 * ‖u‖ = ‖u‖ ^ 3 by ring]
        · exact (hG_rem u hu_r1).1
      rw [norm_mul] at htri
      have h1 : C₄ * ‖u‖ ^ 4 ≤ C₄ * ‖u‖ ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg u) hu1 (by omega)) hC₄
      have h2 : ‖c₂₁‖ * ‖u‖ ^ 3 ≤ 3 * ‖c₂₁‖ * ‖u‖ ^ 3 := by
        nlinarith [norm_nonneg c₂₁, pow_nonneg (norm_nonneg u) 3]
      have hcoeff3 : (3 * ‖c₂₁‖ + C₄) * ‖u‖ ^ 3 ≤ (‖lam‖ / 2) * ‖u‖ :=
        (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg u)).trans_eq' (by ring)
      linarith [htri, h1, h2, hcoeff3]
    · have hN_fd : fderiv ℝ N u v =
          lam * v + c₂₁ * (2 * u * starRingEnd ℂ u * v + u ^ 2 * starRingEnd ℂ v) := by
        dsimp [N]; rw [nfNormalForm_fderiv_eq]; simp [conjCLM, smul_eq_mul]; ring
      have hR_v : ‖fderiv ℝ G_tilde u v - fderiv ℝ N u v‖ ≤ C₄ * ‖u‖ ^ 3 * ‖v‖ := by
        have hsub : fderiv ℝ G_tilde u - fderiv ℝ N u = fderiv ℝ (fun x ↦ G_tilde x - N x) u :=
          (fderiv_fun_sub (hG_diff u hu_r1) (differentiable_nfNormalForm lam c₂₁ u)).symm
        rw [← sub_apply, hsub]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hG_rem u hu_r1).2 (norm_nonneg v))
      have hN_v : ‖fderiv ℝ N u v - lam * v‖ ≤ 3 * ‖c₂₁‖ * ‖u‖ ^ 2 * ‖v‖ := by
        rw [hN_fd, add_sub_cancel_left, norm_mul]
        have hinner : ‖2 * u * starRingEnd ℂ u * v + u ^ 2 * starRingEnd ℂ v‖ ≤
            3 * ‖u‖ ^ 2 * ‖v‖ :=
          (norm_add_le _ _).trans_eq
            (by simp only [norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_conj]; ring)
        exact (mul_le_mul_of_nonneg_left hinner (norm_nonneg c₂₁)).trans_eq (by ring)
      have hlamv : ‖lam * v‖ ≤ ‖fderiv ℝ G_tilde u v‖ +
          (‖fderiv ℝ G_tilde u v - fderiv ℝ N u v‖ + ‖fderiv ℝ N u v - lam * v‖) := by
        have heq : lam * v = fderiv ℝ G_tilde u v -
            ((fderiv ℝ G_tilde u v - fderiv ℝ N u v) + (fderiv ℝ N u v - lam * v)) := by ring
        conv_lhs => rw [heq]
        grw [norm_sub_le, norm_add_le]
      rw [norm_mul] at hlamv
      have h1 : C₄ * ‖u‖ ^ 3 * ‖v‖ ≤ C₄ * ‖u‖ ^ 2 * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (norm_nonneg u) hu1 (by omega)) hC₄) (norm_nonneg v)
      have hcoeffv : (3 * ‖c₂₁‖ + C₄) * ‖u‖ ^ 2 * ‖v‖ ≤ (‖lam‖ / 2) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hcoeff (norm_nonneg v)
      linarith [hlamv, hR_v, hN_v, h1, hcoeffv]
  obtain ⟨r_a0, hra0_pos, hra0⟩ := Metric.tendsto_nhds_nhds.mp
    (hGinv_diff 0 (Metric.mem_ball_self hr₁)).continuousAt r_b hrb_pos
  refine ⟨min r_a0 r₁, lt_min hra0_pos hr₁, min_le_right _ _, fun w hw ↦ ?_⟩
  have hw_r1 : w ∈ Metric.ball (0 : ℂ) r₁ := Metric.ball_subset_ball (min_le_right _ _) hw
  have hGb_lt : ‖Ginv_tilde w‖ < r_b := by
    have h := hra0 ((Metric.mem_ball.mp hw).trans_le (min_le_left _ _))
    rwa [hGinv0, dist_zero_right] at h
  have hGu_r1 : Ginv_tilde w ∈ Metric.ball (0 : ℂ) r₁ :=
    Metric.mem_ball.mpr (by simpa [dist_zero_right] using hGb_lt.trans hrb_r1)
  obtain ⟨hlow_v, hlow_d⟩ := hG_lower (Ginv_tilde w) hGb_lt.le
  rw [hGinv_left w hw_r1] at hlow_v
  have hval : ‖Ginv_tilde w‖ ≤ (2 * ‖lam⁻¹‖) * ‖w‖ := by
    rw [norm_inv]
    calc ‖Ginv_tilde w‖ = (2 / ‖lam‖) * ((‖lam‖ / 2) * ‖Ginv_tilde w‖) := by
          field_simp [hlam_pos.ne']
      _ ≤ (2 / ‖lam‖) * ‖w‖ := mul_le_mul_of_nonneg_left hlow_v (by positivity)
      _ = 2 * ‖lam‖⁻¹ * ‖w‖ := by ring
  refine ⟨hGu_r1, hval, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e ↦ ?_⟩
  have hcomp_eq : (G_tilde ∘ Ginv_tilde) =ᶠ[𝓝 w] id := by
    filter_upwards [isOpen_ball.mem_nhds hw_r1] with x hx; exact hGinv_left x hx
  have hchain := ((hG_diff (Ginv_tilde w) hGu_r1).hasFDerivAt.comp w
    (hGinv_diff w hw_r1).hasFDerivAt).fderiv
  have hid_eq : fderiv ℝ G_tilde (Ginv_tilde w) (fderiv ℝ Ginv_tilde w e) = e := by
    have h1 : fderiv ℝ (G_tilde ∘ Ginv_tilde) w = ContinuousLinearMap.id ℝ ℂ := by
      rw [hcomp_eq.fderiv_eq, fderiv_id]
    exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L e) (hchain.symm.trans h1)
  have hd := hlow_d (fderiv ℝ Ginv_tilde w e); rw [hid_eq] at hd
  rw [norm_inv]
  calc ‖fderiv ℝ Ginv_tilde w e‖ = (2 / ‖lam‖) * ((‖lam‖ / 2) * ‖fderiv ℝ Ginv_tilde w e‖) := by
        field_simp [hlam_pos.ne']
    _ ≤ (2 / ‖lam‖) * ‖e‖ := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = 2 * ‖lam‖⁻¹ * ‖e‖ := by ring

private lemma norm_N_inv_residual {lam c₂₁ : ℂ} (hlam0 : lam ≠ 0) :
    let c₂₁_inv := -lam⁻¹ * c₂₁ * (lam⁻¹) ^ 2 * starRingEnd ℂ (lam⁻¹)
    ∃ C_poly C_poly_d : ℝ, 0 ≤ C_poly ∧ 0 ≤ C_poly_d ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 →
        ‖nfNormalForm lam c₂₁ (nfNormalForm lam⁻¹ c₂₁_inv w) - w‖ ≤ C_poly * ‖w‖ ^ 4 ∧
        ‖fderiv ℝ (fun x ↦ nfNormalForm lam c₂₁ (nfNormalForm lam⁻¹ c₂₁_inv x) - x) w‖ ≤
          C_poly_d * ‖w‖ ^ 3 := by
  dsimp only
  set c₂₁_inv := -lam⁻¹ * c₂₁ * (lam⁻¹) ^ 2 * starRingEnd ℂ (lam⁻¹)
  set k₁ := c₂₁ * (2 * lam⁻¹ * c₂₁_inv * starRingEnd ℂ lam⁻¹)
  set k₂ := c₂₁ * (lam⁻¹ ^ 2 * starRingEnd ℂ c₂₁_inv)
  set k₃ := c₂₁ * (c₂₁_inv ^ 2 * starRingEnd ℂ lam⁻¹)
  set k₄ := c₂₁ * (2 * lam⁻¹ * c₂₁_inv * starRingEnd ℂ c₂₁_inv)
  set k₅ := c₂₁ * (c₂₁_inv ^ 2 * starRingEnd ℂ c₂₁_inv)
  set C_poly := ‖k₁‖ + ‖k₂‖ + ‖k₃‖ + ‖k₄‖ + ‖k₅‖
  set C_poly_d := 5 * ‖k₁‖ + 5 * ‖k₂‖ + 7 * ‖k₃‖ + 7 * ‖k₄‖ + 9 * ‖k₅‖
  refine ⟨C_poly, C_poly_d, by dsimp [C_poly]; positivity, by dsimp [C_poly_d]; positivity, ?_⟩
  have hNNinv_eq : (fun w ↦ nfNormalForm lam c₂₁ (nfNormalForm lam⁻¹ c₂₁_inv w) - w) =
      fun w ↦ (k₁ * w ^ 3 * (starRingEnd ℂ w) ^ 2 + k₂ * w ^ 3 * (starRingEnd ℂ w) ^ 2) +
        (k₃ * w ^ 4 * (starRingEnd ℂ w) ^ 3 + k₄ * w ^ 4 * (starRingEnd ℂ w) ^ 3) +
        k₅ * w ^ 5 * (starRingEnd ℂ w) ^ 4 := by
    ext w; dsimp [k₁, k₂, k₃, k₄, k₅, c₂₁_inv]
    rw [nfNormalForm_def, nfNormalForm_def]
    simp only [map_add, map_mul, map_pow, map_neg, starRingEnd_self_apply]
    have hlam_inv : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam0
    have hlam_cancel : lam * (lam⁻¹ * w) = w := by field_simp [hlam0]
    linear_combination hlam_cancel -
      (lam⁻¹ ^ 2 * w ^ 2 * c₂₁ * starRingEnd ℂ lam⁻¹ * starRingEnd ℂ w) * hlam_inv
  intro w hw
  have b1 := monomial_pq_O4 (k := k₁) (p := 3) (q := 2) (by omega) hw
  have b2 := monomial_pq_O4 (k := k₂) (p := 3) (q := 2) (by omega) hw
  have b3 := monomial_pq_O4 (k := k₃) (p := 4) (q := 3) (by omega) hw
  have b4 := monomial_pq_O4 (k := k₄) (p := 4) (q := 3) (by omega) hw
  have b5 := monomial_pq_O4 (k := k₅) (p := 5) (q := 4) (by omega) hw
  refine ⟨?_, ?_⟩
  · rw [congrFun hNNinv_eq w]
    calc ‖(k₁ * w ^ 3 * (starRingEnd ℂ w) ^ 2 + k₂ * w ^ 3 * (starRingEnd ℂ w) ^ 2) +
          (k₃ * w ^ 4 * (starRingEnd ℂ w) ^ 3 + k₄ * w ^ 4 * (starRingEnd ℂ w) ^ 3) +
          k₅ * w ^ 5 * (starRingEnd ℂ w) ^ 4‖
        ≤ (‖k₁ * w ^ 3 * (starRingEnd ℂ w) ^ 2‖ + ‖k₂ * w ^ 3 * (starRingEnd ℂ w) ^ 2‖) +
          (‖k₃ * w ^ 4 * (starRingEnd ℂ w) ^ 3‖ + ‖k₄ * w ^ 4 * (starRingEnd ℂ w) ^ 3‖) +
          ‖k₅ * w ^ 5 * (starRingEnd ℂ w) ^ 4‖ := by
            grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le]
      _ ≤ C_poly * ‖w‖ ^ 4 := by dsimp [C_poly]; linarith [b1.1, b2.1, b3.1, b4.1, b5.1]
  · have hconj_d : Differentiable ℝ (starRingEnd ℂ) := conjCLM.differentiable
    rw [congrArg (fun f ↦ fderiv ℝ f w) hNNinv_eq]
    repeat rw [fderiv_fun_add (by fun_prop) (by fun_prop)]
    calc ‖fderiv ℝ (fun u ↦ k₁ * u ^ 3 * (starRingEnd ℂ u) ^ 2) w +
          fderiv ℝ (fun u ↦ k₂ * u ^ 3 * (starRingEnd ℂ u) ^ 2) w +
          (fderiv ℝ (fun u ↦ k₃ * u ^ 4 * (starRingEnd ℂ u) ^ 3) w +
            fderiv ℝ (fun u ↦ k₄ * u ^ 4 * (starRingEnd ℂ u) ^ 3) w) +
          fderiv ℝ (fun u ↦ k₅ * u ^ 5 * (starRingEnd ℂ u) ^ 4) w‖
        ≤ (‖fderiv ℝ (fun u ↦ k₁ * u ^ 3 * (starRingEnd ℂ u) ^ 2) w‖ +
            ‖fderiv ℝ (fun u ↦ k₂ * u ^ 3 * (starRingEnd ℂ u) ^ 2) w‖) +
          (‖fderiv ℝ (fun u ↦ k₃ * u ^ 4 * (starRingEnd ℂ u) ^ 3) w‖ +
            ‖fderiv ℝ (fun u ↦ k₄ * u ^ 4 * (starRingEnd ℂ u) ^ 3) w‖) +
          ‖fderiv ℝ (fun u ↦ k₅ * u ^ 5 * (starRingEnd ℂ u) ^ 4) w‖ := by
            grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le]
      _ ≤ C_poly_d * ‖w‖ ^ 3 := by
          dsimp [C_poly_d]; norm_num at b1 b2 b3 b4 b5; linarith [b1.2, b2.2, b3.2, b4.2, b5.2]

/-- Quantitative cubic normal-form inversion: if $\widetilde{G}(u) = \lambda u + c_{21} u^2 \bar{u}
+ O(\|u\|^4)$ on $B(0, r_1)$ with $0 < \|\lambda\|$ and $\widetilde{G}_{\mathrm{inv}}$ is a
differentiable right inverse near $0$, then $\widetilde{G}_{\mathrm{inv}}(w) = \lambda^{-1} w +
c_{21,\mathrm{inv}} w^2 \bar{w} + O(\|w\|^4)$ on an explicit ball $B(0, r_2)$. -/
theorem exists_inv_normalForm_estimates
    {G_tilde Ginv_tilde : ℂ → ℂ} {lam c₂₁ : ℂ} {r₁ C₄ : ℝ}
    (hlam_pos : 0 < ‖lam‖) (hr₁ : 0 < r₁) (hC₄ : 0 ≤ C₄)
    (hG_diff : ∀ u ∈ Metric.ball (0 : ℂ) r₁, DifferentiableAt ℝ G_tilde u)
    (hG_rem : ∀ u ∈ Metric.ball (0 : ℂ) r₁,
      ‖G_tilde u - nfNormalForm lam c₂₁ u‖ ≤ C₄ * ‖u‖ ^ 4 ∧
      ‖fderiv ℝ (fun x ↦ G_tilde x - nfNormalForm lam c₂₁ x) u‖ ≤ C₄ * ‖u‖ ^ 3)
    (hGinv_diff : ∀ w ∈ Metric.ball (0 : ℂ) r₁, DifferentiableAt ℝ Ginv_tilde w)
    (hGinv0 : Ginv_tilde 0 = 0)
    (hGinv_left : ∀ w ∈ Metric.ball (0 : ℂ) r₁, G_tilde (Ginv_tilde w) = w) :
    let c₂₁_inv := -lam⁻¹ * c₂₁ * (lam⁻¹) ^ 2 * starRingEnd ℂ (lam⁻¹)
    ∃ r₂ C₄_inv : ℝ, 0 < r₂ ∧ r₂ ≤ r₁ ∧ 0 ≤ C₄_inv ∧
      ∀ w ∈ Metric.ball (0 : ℂ) r₂,
        ‖Ginv_tilde w - nfNormalForm lam⁻¹ c₂₁_inv w‖ ≤ C₄_inv * ‖w‖ ^ 4 ∧
        ‖fderiv ℝ (fun x ↦ Ginv_tilde x - nfNormalForm lam⁻¹ c₂₁_inv x) w‖ ≤ C₄_inv * ‖w‖ ^ 3 := by
  dsimp only; have hlam0 : lam ≠ 0 := norm_pos_iff.mp hlam_pos
  set c₂₁_inv := -lam⁻¹ * c₂₁ * (lam⁻¹) ^ 2 * starRingEnd ℂ (lam⁻¹)
  set N := nfNormalForm lam c₂₁; set N_inv := nfNormalForm lam⁻¹ c₂₁_inv
  obtain ⟨r_a, hra_pos, hra_r1, hGinv_lin⟩ := exists_inv_normalForm_linear
    hlam_pos hr₁ hC₄ hG_diff hG_rem hGinv_diff hGinv0 hGinv_left
  obtain ⟨C_poly, C_poly_d, hCp0, hCpd0, hNNinv_b⟩ := norm_N_inv_residual (c₂₁ := c₂₁) hlam0
  set M_1 := 2 * ‖lam⁻¹‖ + ‖c₂₁_inv‖; have hM1_0 : 0 ≤ M_1 := by dsimp [M_1]; positivity
  set r₂ := min r_a (min 1 (‖lam‖ / (2 * (3 * ‖c₂₁‖ * M_1 ^ 2 + 1))))
  have hr₂_pos : 0 < r₂ := lt_min hra_pos (lt_min zero_lt_one (div_pos hlam_pos (by positivity)))
  have hr₂_ra : r₂ ≤ r_a := min_le_left _ _
  have hr₂_r1 : r₂ ≤ r₁ := hr₂_ra.trans hra_r1
  have hr₂_1 : r₂ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₂_lam : 3 * ‖c₂₁‖ * M_1 ^ 2 * r₂ ≤ ‖lam‖ / 2 := by
    have h1 : r₂ ≤ ‖lam‖ / (2 * (3 * ‖c₂₁‖ * M_1 ^ 2 + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc 3 * ‖c₂₁‖ * M_1 ^ 2 * r₂ ≤
          (3 * ‖c₂₁‖ * M_1 ^ 2 + 1) * (‖lam‖ / (2 * (3 * ‖c₂₁‖ * M_1 ^ 2 + 1))) :=
          mul_le_mul (by linarith) h1 hr₂_pos.le (by positivity)
      _ = ‖lam‖ / 2 := by field_simp [show 3 * ‖c₂₁‖ * M_1 ^ 2 + 1 ≠ 0 by positivity]
  set C_val := (2 / ‖lam‖) * (C_poly + C₄ * (2 * ‖lam⁻¹‖) ^ 4)
  set C_der := (2 / ‖lam‖) * (C_poly_d + C₄ * (2 * ‖lam⁻¹‖) ^ 3 * (2 * ‖lam⁻¹‖) +
    6 * ‖c₂₁‖ * M_1 * (3 * ‖lam⁻¹‖ + 3 * ‖c₂₁_inv‖) * C_val)
  refine ⟨r₂, max C_val C_der, hr₂_pos, hr₂_r1, le_max_of_le_left (by positivity), fun w hw ↦ ?_⟩
  have hw_ra : w ∈ Metric.ball (0 : ℂ) r_a := Metric.ball_subset_ball hr₂_ra hw
  have hw_r1 : w ∈ Metric.ball (0 : ℂ) r₁ := Metric.ball_subset_ball hr₂_r1 hw
  have hw_lt_r2 : ‖w‖ < r₂ := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hw1 : ‖w‖ ≤ 1 := hw_lt_r2.le.trans hr₂_1
  obtain ⟨hGi_r1, hGi_v, hGi_d⟩ := hGinv_lin w hw_ra
  have hNi_v : ‖N_inv w‖ ≤ (‖lam⁻¹‖ + ‖c₂₁_inv‖) * ‖w‖ := by
    dsimp [N_inv]; rw [nfNormalForm_def]
    calc ‖lam⁻¹ * w + c₂₁_inv * w ^ 2 * starRingEnd ℂ w‖
        ≤ ‖lam⁻¹‖ * ‖w‖ + ‖c₂₁_inv‖ * ‖w‖ ^ 2 * ‖w‖ := (norm_add_le _ _).trans (by simp [norm_pow])
      _ ≤ ‖lam⁻¹‖ * ‖w‖ + ‖c₂₁_inv‖ * 1 * ‖w‖ := by gcongr; exact pow_le_one₀ (norm_nonneg w) hw1
      _ = (‖lam⁻¹‖ + ‖c₂₁_inv‖) * ‖w‖ := by ring
  have hGi_M1 : ‖Ginv_tilde w‖ ≤ M_1 * ‖w‖ := hGi_v.trans
    (mul_le_mul_of_nonneg_right (by dsimp [M_1]; linarith [norm_nonneg c₂₁_inv]) (norm_nonneg w))
  have hNi_M1 : ‖N_inv w‖ ≤ M_1 * ‖w‖ := hNi_v.trans
    (mul_le_mul_of_nonneg_right (by dsimp [M_1]; linarith [norm_nonneg lam⁻¹]) (norm_nonneg w))
  have hcubic_diff : ∀ u₁ u₂ : ℂ, ‖u₁‖ ≤ M_1 * ‖w‖ → ‖u₂‖ ≤ M_1 * ‖w‖ →
      ‖u₁ ^ 2 * starRingEnd ℂ u₁ - u₂ ^ 2 * starRingEnd ℂ u₂‖ ≤
        3 * M_1 ^ 2 * ‖w‖ ^ 2 * ‖u₁ - u₂‖ := fun u₁ u₂ hu₁ hu₂ ↦ by
    rw [show u₁ ^ 2 * starRingEnd ℂ u₁ - u₂ ^ 2 * starRingEnd ℂ u₂ =
        (u₁ - u₂) * (u₁ * starRingEnd ℂ u₁ + u₂ * starRingEnd ℂ u₁) +
          u₂ ^ 2 * starRingEnd ℂ (u₁ - u₂) by rw [map_sub]; ring]
    calc ‖(u₁ - u₂) * (u₁ * starRingEnd ℂ u₁ + u₂ * starRingEnd ℂ u₁) +
          u₂ ^ 2 * starRingEnd ℂ (u₁ - u₂)‖
        ≤ ‖u₁ - u₂‖ * (‖u₁‖ * ‖u₁‖ + ‖u₂‖ * ‖u₁‖) + ‖u₂‖ ^ 2 * ‖u₁ - u₂‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · have h1 := norm_add_le (u₁ * starRingEnd ℂ u₁) (u₂ * starRingEnd ℂ u₁)
            simp only [norm_mul, Complex.norm_conj] at h1 ⊢
            exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
          · simp only [norm_mul, norm_pow, Complex.norm_conj]; rfl
      _ ≤ ‖u₁ - u₂‖ * ((M_1 * ‖w‖) * (M_1 * ‖w‖) + (M_1 * ‖w‖) * (M_1 * ‖w‖)) +
            (M_1 * ‖w‖) ^ 2 * ‖u₁ - u₂‖ := by gcongr
      _ = 3 * M_1 ^ 2 * ‖w‖ ^ 2 * ‖u₁ - u₂‖ := by ring
  have hw2_lam : 3 * ‖c₂₁‖ * M_1 ^ 2 * ‖w‖ ^ 2 ≤ ‖lam‖ / 2 := (mul_le_mul_of_nonneg_left
    (by nlinarith [norm_nonneg w, hw_lt_r2]) (by positivity)).trans hr₂_lam
  have hval_res : ‖Ginv_tilde w - N_inv w‖ ≤ C_val * ‖w‖ ^ 4 := by
    have heq : lam * (Ginv_tilde w - N_inv w) =
        -(N (N_inv w) - w) - (G_tilde (Ginv_tilde w) - N (Ginv_tilde w)) -
          c₂₁ * ((Ginv_tilde w) ^ 2 * starRingEnd ℂ (Ginv_tilde w) -
            (N_inv w) ^ 2 * starRingEnd ℂ (N_inv w)) := by
      have hg0 : G_tilde (Ginv_tilde w) = w := hGinv_left w hw_r1
      dsimp [N]; rw [nfNormalForm_def, nfNormalForm_def]; linear_combination hg0
    have htri : ‖lam‖ * ‖Ginv_tilde w - N_inv w‖ ≤
        ‖N (N_inv w) - w‖ + ‖G_tilde (Ginv_tilde w) - N (Ginv_tilde w)‖ +
          ‖c₂₁‖ * (3 * M_1 ^ 2 * ‖w‖ ^ 2 * ‖Ginv_tilde w - N_inv w‖) := by
      rw [← norm_mul, heq]; grw [norm_sub_le, norm_sub_le]
      rw [norm_neg, norm_mul]; gcongr; exact hcubic_diff _ _ hGi_M1 hNi_M1
    have hGR : ‖G_tilde (Ginv_tilde w) - N (Ginv_tilde w)‖ ≤ C₄ * (2 * ‖lam⁻¹‖) ^ 4 * ‖w‖ ^ 4 :=
      ((hG_rem (Ginv_tilde w) hGi_r1).1.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hGi_v 4) hC₄)).trans_eq
        (by ring)
    have hhalf : (‖lam‖ / 2) * ‖Ginv_tilde w - N_inv w‖ ≤
        (C_poly + C₄ * (2 * ‖lam⁻¹‖) ^ 4) * ‖w‖ ^ 4 := by
      have hp1 := (hNNinv_b w hw1).1; nlinarith [norm_nonneg (Ginv_tilde w - N_inv w)]
    calc ‖Ginv_tilde w - N_inv w‖
        = (2 / ‖lam‖) * ((‖lam‖ / 2) * ‖Ginv_tilde w - N_inv w‖) := by field_simp [hlam_pos.ne']
      _ ≤ (2 / ‖lam‖) * ((C_poly + C₄ * (2 * ‖lam⁻¹‖) ^ 4) * ‖w‖ ^ 4) :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = C_val * ‖w‖ ^ 4 := by dsimp [C_val]; ring
  refine ⟨hval_res.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg w) 4)), ?_⟩
  have hdiff_id :
      (fun x ↦ G_tilde (Ginv_tilde x) - N (N_inv x)) =ᶠ[𝓝 w] fun x ↦ -(N (N_inv x) - x) := by
    filter_upwards [isOpen_ball.mem_nhds hw_r1] with x hx; rw [hGinv_left x hx]; ring
  have hN_diff := differentiable_nfNormalForm lam c₂₁
  have hNinv_diff := differentiable_nfNormalForm lam⁻¹ c₂₁_inv
  have hfd_lhs : fderiv ℝ (fun x ↦ G_tilde (Ginv_tilde x) - N (N_inv x)) w =
      (fderiv ℝ (fun x ↦ G_tilde x - N x) (Ginv_tilde w)).comp (fderiv ℝ Ginv_tilde w) +
        (fderiv ℝ N (Ginv_tilde w) - fderiv ℝ N (N_inv w)).comp (fderiv ℝ Ginv_tilde w) +
        (fderiv ℝ N (N_inv w)).comp (fderiv ℝ Ginv_tilde w - fderiv ℝ N_inv w) := by
    have h1 := ((hG_diff (Ginv_tilde w) hGi_r1).hasFDerivAt.comp w
      (hGinv_diff w hw_r1).hasFDerivAt).fderiv
    have h2 := ((hN_diff (N_inv w)).hasFDerivAt.comp w (hNinv_diff w).hasFDerivAt).fderiv
    have h3 : fderiv ℝ (fun x ↦ G_tilde x - N x) (Ginv_tilde w) =
        fderiv ℝ G_tilde (Ginv_tilde w) - fderiv ℝ N (Ginv_tilde w) :=
      fderiv_fun_sub (hG_diff (Ginv_tilde w) hGi_r1) (hN_diff (Ginv_tilde w))
    have hsub_fn : (fun x ↦ G_tilde (Ginv_tilde x) - N (N_inv x)) =
        fun x ↦ (G_tilde ∘ Ginv_tilde) x - (N ∘ N_inv) x := rfl
    rw [hsub_fn, fderiv_fun_sub ((hG_diff (Ginv_tilde w) hGi_r1).comp w (hGinv_diff w hw_r1))
      ((hN_diff.comp hNinv_diff).differentiableAt (x := w))]
    dsimp [N, N_inv] at h2 ⊢; rw [h1, h2, h3]
    ext v; simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]; ring
  have hfd_rhs : fderiv ℝ (fun x ↦ G_tilde (Ginv_tilde x) - N (N_inv x)) w =
      -fderiv ℝ (fun x ↦ N (N_inv x) - x) w := by rw [hdiff_id.fderiv_eq, fderiv_fun_neg]
  have hDN_lip : ‖fderiv ℝ N (Ginv_tilde w) - fderiv ℝ N (N_inv w)‖ ≤
      6 * ‖c₂₁‖ * M_1 * ‖w‖ * ‖Ginv_tilde w - N_inv w‖ := by
    dsimp [N]
    rw [nfNormalForm_fderiv_eq, nfNormalForm_fderiv_eq, add_sub_add_left_eq_sub, ← smul_sub]
    refine (norm_smul_le c₂₁ _).trans ?_
    have hdiff_op : ‖((Ginv_tilde w) ^ 2 • conjCLM +
          starRingEnd ℂ (Ginv_tilde w) • ((2 * Ginv_tilde w) • ContinuousLinearMap.id ℝ ℂ)) -
        ((N_inv w) ^ 2 • conjCLM +
          starRingEnd ℂ (N_inv w) • ((2 * N_inv w) • ContinuousLinearMap.id ℝ ℂ))‖ ≤
        6 * M_1 * ‖w‖ * ‖Ginv_tilde w - N_inv w‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [show ((Ginv_tilde w) ^ 2 * conjCLM v +
            starRingEnd ℂ (Ginv_tilde w) * (2 * Ginv_tilde w * v)) -
          ((N_inv w) ^ 2 * conjCLM v + starRingEnd ℂ (N_inv w) * (2 * N_inv w * v)) =
          (Ginv_tilde w - N_inv w) * (Ginv_tilde w + N_inv w) * conjCLM v +
            2 * ((starRingEnd ℂ (Ginv_tilde w - N_inv w)) * Ginv_tilde w +
              starRingEnd ℂ (N_inv w) * (Ginv_tilde w - N_inv w)) * v by rw [map_sub]; ring]
      calc ‖(Ginv_tilde w - N_inv w) * (Ginv_tilde w + N_inv w) * conjCLM v +
            2 * ((starRingEnd ℂ (Ginv_tilde w - N_inv w)) * Ginv_tilde w +
              starRingEnd ℂ (N_inv w) * (Ginv_tilde w - N_inv w)) * v‖
          ≤ ‖Ginv_tilde w - N_inv w‖ * (‖Ginv_tilde w‖ + ‖N_inv w‖) * ‖v‖ +
              2 * (‖Ginv_tilde w - N_inv w‖ * ‖Ginv_tilde w‖ +
                ‖N_inv w‖ * ‖Ginv_tilde w - N_inv w‖) * ‖v‖ := by
              have hcv : ‖conjCLM v‖ = ‖v‖ := Complex.norm_conj v
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · simp only [norm_mul, hcv]; gcongr; exact norm_add_le _ _
              · have h1 := norm_add_le (starRingEnd ℂ (Ginv_tilde w - N_inv w) * Ginv_tilde w)
                  (starRingEnd ℂ (N_inv w) * (Ginv_tilde w - N_inv w))
                simp only [norm_mul, Complex.norm_ofNat, Complex.norm_conj] at h1 ⊢
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)) (norm_nonneg v)
        _ ≤ ‖Ginv_tilde w - N_inv w‖ * (M_1 * ‖w‖ + M_1 * ‖w‖) * ‖v‖ +
              2 * (‖Ginv_tilde w - N_inv w‖ * (M_1 * ‖w‖) +
                (M_1 * ‖w‖) * ‖Ginv_tilde w - N_inv w‖) * ‖v‖ := by gcongr
        _ = 6 * M_1 * ‖w‖ * ‖Ginv_tilde w - N_inv w‖ * ‖v‖ := by ring
    exact (mul_le_mul_of_nonneg_left hdiff_op (norm_nonneg c₂₁)).trans_eq (by ring)
  have hDN_tail : ‖fderiv ℝ N (N_inv w) - lam • ContinuousLinearMap.id ℝ ℂ‖ ≤
      3 * ‖c₂₁‖ * M_1 ^ 2 * ‖w‖ ^ 2 := by
    dsimp [N]; rw [nfNormalForm_fderiv_eq, add_sub_cancel_left]
    calc ‖c₂₁ • ((N_inv w) ^ 2 • conjCLM +
            starRingEnd ℂ (N_inv w) • ((2 * N_inv w) • ContinuousLinearMap.id ℝ ℂ))‖
        ≤ ‖c₂₁‖ * (3 * ‖N_inv w‖ ^ 2) := (norm_smul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_nfNormalForm_cubic_op _) (norm_nonneg c₂₁))
      _ ≤ ‖c₂₁‖ * (3 * (M_1 * ‖w‖) ^ 2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hNi_M1 2) (by norm_num))
          (norm_nonneg c₂₁)
      _ = 3 * ‖c₂₁‖ * M_1 ^ 2 * ‖w‖ ^ 2 := by ring
  set D_diff := fderiv ℝ Ginv_tilde w - fderiv ℝ N_inv w
  have hD_eq : lam • D_diff = -fderiv ℝ (fun x ↦ N (N_inv x) - x) w -
      (fderiv ℝ (fun x ↦ G_tilde x - N x) (Ginv_tilde w)).comp (fderiv ℝ Ginv_tilde w) -
      (fderiv ℝ N (Ginv_tilde w) - fderiv ℝ N (N_inv w)).comp (fderiv ℝ Ginv_tilde w) -
      (fderiv ℝ N (N_inv w) - lam • ContinuousLinearMap.id ℝ ℂ).comp D_diff := by
    have h1 := hfd_rhs.symm.trans hfd_lhs
    ext v; have h1v := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) h1
    simp only [neg_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at h1v ⊢
    linear_combination -h1v
  have hterm_R : ‖(fderiv ℝ (fun x ↦ G_tilde x - N x) (Ginv_tilde w)).comp
      (fderiv ℝ Ginv_tilde w)‖ ≤ C₄ * (2 * ‖lam⁻¹‖) ^ 3 * (2 * ‖lam⁻¹‖) * ‖w‖ ^ 3 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hG_rem (Ginv_tilde w) hGi_r1).2 hGi_d (norm_nonneg _) (by positivity)).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hGi_v 3) hC₄) (by positivity)).trans_eq (by ring)))
  have hterm_Nlip : ‖(fderiv ℝ N (Ginv_tilde w) - fderiv ℝ N (N_inv w)).comp
      (fderiv ℝ Ginv_tilde w)‖ ≤
      6 * ‖c₂₁‖ * M_1 * (3 * ‖lam⁻¹‖ + 3 * ‖c₂₁_inv‖) * C_val * ‖w‖ ^ 3 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hw53 : ‖w‖ ^ 5 ≤ ‖w‖ ^ 3 := pow_le_pow_of_le_one (norm_nonneg w) hw1 (by omega)
    calc ‖fderiv ℝ N (Ginv_tilde w) - fderiv ℝ N (N_inv w)‖ * ‖fderiv ℝ Ginv_tilde w‖
        ≤ (6 * ‖c₂₁‖ * M_1 * ‖w‖ * (C_val * ‖w‖ ^ 4)) * (2 * ‖lam⁻¹‖) := mul_le_mul
          (hDN_lip.trans (mul_le_mul_of_nonneg_left hval_res (by positivity)))
          hGi_d (norm_nonneg _) (by positivity)
      _ = (6 * ‖c₂₁‖ * M_1 * C_val) * (2 * ‖lam⁻¹‖) * ‖w‖ ^ 5 := by ring
      _ ≤ (6 * ‖c₂₁‖ * M_1 * C_val) * (3 * ‖lam⁻¹‖ + 3 * ‖c₂₁_inv‖) * ‖w‖ ^ 3 := mul_le_mul
          (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg lam⁻¹, norm_nonneg c₂₁_inv])
            (by positivity)) hw53 (by positivity) (by positivity)
      _ = 6 * ‖c₂₁‖ * M_1 * (3 * ‖lam⁻¹‖ + 3 * ‖c₂₁_inv‖) * C_val * ‖w‖ ^ 3 := by ring
  have hterm_tail : ‖(fderiv ℝ N (N_inv w) - lam • ContinuousLinearMap.id ℝ ℂ).comp D_diff‖ ≤
      (‖lam‖ / 2) * ‖D_diff‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hDN_tail.trans hw2_lam) (norm_nonneg D_diff))
  have hhalf_d : (‖lam‖ / 2) * ‖D_diff‖ ≤ (C_poly_d + C₄ * (2 * ‖lam⁻¹‖) ^ 3 * (2 * ‖lam⁻¹‖) +
      6 * ‖c₂₁‖ * M_1 * (3 * ‖lam⁻¹‖ + 3 * ‖c₂₁_inv‖) * C_val) * ‖w‖ ^ 3 := by
    have htri : ‖lam‖ * ‖D_diff‖ ≤ ‖fderiv ℝ (fun x ↦ N (N_inv x) - x) w‖ +
        ‖(fderiv ℝ (fun x ↦ G_tilde x - N x) (Ginv_tilde w)).comp (fderiv ℝ Ginv_tilde w)‖ +
        ‖(fderiv ℝ N (Ginv_tilde w) - fderiv ℝ N (N_inv w)).comp (fderiv ℝ Ginv_tilde w)‖ +
        ‖(fderiv ℝ N (N_inv w) - lam • ContinuousLinearMap.id ℝ ℂ).comp D_diff‖ := by
      rw [← norm_smul, hD_eq]; grw [norm_sub_le, norm_sub_le, norm_sub_le, norm_neg]
    linarith [(hNNinv_b w hw1).2, hterm_R, hterm_Nlip, hterm_tail]
  have hder_le : ‖D_diff‖ ≤ C_der * ‖w‖ ^ 3 :=
    ((mul_le_mul_of_nonneg_left hhalf_d (by positivity : 0 ≤ 2 / ‖lam‖)).trans_eq'
      (by field_simp [hlam_pos.ne'])).trans_eq (by dsimp [C_der]; ring)
  rw [fderiv_fun_sub (hGinv_diff w hw_r1) (hNinv_diff w)]
  exact hder_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg w) 3))

end PolarRescaling
end Dynamics
