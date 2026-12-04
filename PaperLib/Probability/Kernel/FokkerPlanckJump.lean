module

public import PaperLib.Probability.Kernel.RescaledJump
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fokker–Planck and Kolmogorov Backward Jump-Diffusion Asymptotics

This module establishes global $C^2(\mathbb{R})$ linear and $C^3(\mathbb{R})$ quadratic Lagrange
Taylor remainder bounds, proves fiber integrability and finite-$\varepsilon$ Kramers–Moyal
backward observable and forward Fokker–Planck remainder estimates for
`ProbabilityTheory.rescaledTranslationKernel`, derives $\varepsilon^{-2}$ and $\varepsilon^{-1}$
divided-difference error rates in terms of raw, centered, and standardized third absolute moments,
and proves the diffusive $\varepsilon \to 0^+$ limit theorems to
`ProbabilityTheory.kolmogorovBackwardGen` and `ProbabilityTheory.fokkerPlanckSpatialOp`.

## Main declarations

- `ProbabilityTheory.abs_taylor_deg1_add_le`, `ProbabilityTheory.abs_taylor_deg1_sub_le`,
  `ProbabilityTheory.abs_taylor_deg2_add_le`, `ProbabilityTheory.abs_taylor_deg2_sub_le`:
  global $C^2(\mathbb{R})$ linear and $C^3(\mathbb{R})$ quadratic Taylor remainder bounds.
- `ProbabilityTheory.integrable_mul_rescaledTranslationKernel_of_contDiff`,
  `ProbabilityTheory.integrable_rescaledTranslationKernel_mul_of_contDiff`:
  fiber integrability against `rescaledTranslationKernel` for $C^3$ observables and densities with
  bounded third derivative.
- `ProbabilityTheory.abs_integral_mul_rescaledTranslationKernel_sub_kolmogorovBackwardGen_le`,
  `ProbabilityTheory.abs_markovDensityOp_rescaledTranslationKernel_sub_fokkerPlanckSpatialOp_le`,
  `ProbabilityTheory.abs_inv_mul_backward_sub_le_of_contDiff_two`,
  `ProbabilityTheory.abs_inv_mul_markovDensityOp_sub_le_of_contDiff_two`:
  backward observable and forward Fokker–Planck finite-$\varepsilon$ jump-operator remainder bounds.
- `ProbabilityTheory.tendsto_kolmogorovBackwardGen_of_shifted_density`,
  `ProbabilityTheory.tendsto_fokkerPlanckSpatialOp_of_shifted_density`:
  diffusive $\varepsilon \to 0^+$ convergence to `kolmogorovBackwardGen` and
  `fokkerPlanckSpatialOp`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set Filter

section GlobalTaylorRemainder

/-- **Global $C^2(\mathbb{R})$ linear Taylor remainder bound** (forward increment $x + h$):
if $g : \mathbb{R} \to \mathbb{R}$ is $C^2$ on $\mathbb{R}$ with
$|g''(x)| \le C_2$ everywhere, then for all $x, h \in \mathbb{R}$,
$\left|g(x + h) - (g(x) + g'(x) h)\right| \le \frac{C_2}{2} h^2$. -/
theorem abs_taylor_deg1_add_le {g : ℝ → ℝ} {C₂ : ℝ} (hg : ContDiff ℝ 2 g)
    (hC₂ : ∀ x, |iteratedDeriv 2 g x| ≤ C₂) (x h : ℝ) :
    |g (x + h) - (g x + deriv g x * h)| ≤ (C₂ / 2) * h ^ 2 := by
  by_cases hh : h = 0
  · subst hh; simp
  · have hne : x ≠ x + h := fun heq ↦ hh (by linarith)
    have hu : UniqueDiffOn ℝ (uIcc x (x + h)) := uniqueDiffOn_uIcc hne
    have hcont : ContDiffOn ℝ (((1 : ℕ) + 1 : ℕ)) g (uIcc x (x + h)) := hg.contDiffOn
    obtain ⟨ξ, _, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne hcont
    have hx_mem : x ∈ uIcc x (x + h) := left_mem_uIcc
    have hd1 : iteratedDerivWithin 1 g (uIcc x (x + h)) x = deriv g x := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, ← iteratedDeriv_one,
        iteratedDeriv_eq_iteratedFDeriv,
        iteratedFDerivWithin_eq_iteratedFDeriv hu (hg.of_le (by norm_num)).contDiffAt hx_mem]
    have hpoly : taylorWithinEval g 1 (uIcc x (x + h)) x (x + h) =
        g x + deriv g x * h := by
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial, smul_eq_mul,
        hd1, add_sub_cancel_left]
      ring
    rw [hpoly, add_sub_cancel_left] at hrem
    rw [hrem]
    have hfac : (((1 + 1).factorial : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hfac, abs_div, abs_mul, abs_pow, sq_abs, show |(2 : ℝ)| = 2 by norm_num]
    linarith [mul_le_mul_of_nonneg_right (hC₂ ξ) (sq_nonneg h)]

/-- **Global $C^2(\mathbb{R})$ linear Taylor remainder bound** (backward increment $x - \delta$):
if $g : \mathbb{R} \to \mathbb{R}$ is $C^2$ on $\mathbb{R}$ with
$|g''(x)| \le C_2$ everywhere, then for all $x, \delta \in \mathbb{R}$,
$\left|g(x - \delta) - (g(x) - g'(x) \delta)\right| \le \frac{C_2}{2} \delta^2$. -/
theorem abs_taylor_deg1_sub_le {g : ℝ → ℝ} {C₂ : ℝ} (hg : ContDiff ℝ 2 g)
    (hC₂ : ∀ x, |iteratedDeriv 2 g x| ≤ C₂) (x δ : ℝ) :
    |g (x - δ) - (g x - deriv g x * δ)| ≤ (C₂ / 2) * δ ^ 2 := by
  have h := abs_taylor_deg1_add_le hg hC₂ x (-δ)
  have heq : x + -δ = x - δ := by ring
  have hpoly : g x + deriv g x * -δ = g x - deriv g x * δ := by ring
  have hsq : (-δ) ^ 2 = δ ^ 2 := by ring
  rwa [heq, hpoly, hsq] at h

/-- **Global $C^3(\mathbb{R})$ quadratic Taylor remainder bound** (forward increment $x + h$):
if $g : \mathbb{R} \to \mathbb{R}$ is $C^3$ on $\mathbb{R}$ with
$|g^{(3)}(x)| \le C_3$ everywhere, then for all $x, h \in \mathbb{R}$,
$\left|g(x + h) - \left(g(x) + g'(x) h + \frac{1}{2} g''(x) h^2\right)\right|
  \le \frac{C_3}{6} |h|^3.$ -/
theorem abs_taylor_deg2_add_le {g : ℝ → ℝ} {C₃ : ℝ} (hg : ContDiff ℝ 3 g)
    (hC₃ : ∀ x, |iteratedDeriv 3 g x| ≤ C₃) (x h : ℝ) :
    |g (x + h) - (g x + deriv g x * h + (1 / 2) * iteratedDeriv 2 g x * h ^ 2)| ≤
      (C₃ / 6) * |h| ^ 3 := by
  by_cases hh : h = 0
  · subst hh; simp
  · have hne : x ≠ x + h := fun heq ↦ hh (by linarith)
    have hu : UniqueDiffOn ℝ (uIcc x (x + h)) := uniqueDiffOn_uIcc hne
    have hcont : ContDiffOn ℝ (((2 : ℕ) + 1 : ℕ)) g (uIcc x (x + h)) := hg.contDiffOn
    obtain ⟨ξ, _, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne hcont
    have hx_mem : x ∈ uIcc x (x + h) := left_mem_uIcc
    have hd1 : iteratedDerivWithin 1 g (uIcc x (x + h)) x = deriv g x := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, ← iteratedDeriv_one,
        iteratedDeriv_eq_iteratedFDeriv,
        iteratedFDerivWithin_eq_iteratedFDeriv hu (hg.of_le (by norm_num)).contDiffAt hx_mem]
    have hd2 : iteratedDerivWithin 2 g (uIcc x (x + h)) x = iteratedDeriv 2 g x := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
        iteratedFDerivWithin_eq_iteratedFDeriv hu (hg.of_le (by norm_num)).contDiffAt hx_mem]
    have hpoly : taylorWithinEval g 2 (uIcc x (x + h)) x (x + h) =
        g x + deriv g x * h + (1 / 2) * iteratedDeriv 2 g x * h ^ 2 := by
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial, smul_eq_mul,
        hd1, hd2, add_sub_cancel_left]
      ring
    rw [hpoly, add_sub_cancel_left] at hrem
    rw [hrem]
    have hfac : (((2 + 1).factorial : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac, abs_div, abs_mul, abs_pow, show |(6 : ℝ)| = 6 by norm_num]
    linarith [mul_le_mul_of_nonneg_right (hC₃ ξ) (pow_nonneg (abs_nonneg h) 3)]

/-- **Global $C^3(\mathbb{R})$ quadratic Taylor remainder bound** (backward increment $x - \delta$):
if $g : \mathbb{R} \to \mathbb{R}$ is $C^3$ on $\mathbb{R}$ with
$|g^{(3)}(x)| \le C_3$ everywhere, then for all $x, \delta \in \mathbb{R}$,
$\left|g(x - \delta) - \left(g(x) - g'(x) \delta + \frac{1}{2} g''(x) \delta^2\right)\right|
  \le \frac{C_3}{6} |\delta|^3.$ -/
theorem abs_taylor_deg2_sub_le {g : ℝ → ℝ} {C₃ : ℝ} (hg : ContDiff ℝ 3 g)
    (hC₃ : ∀ x, |iteratedDeriv 3 g x| ≤ C₃) (x δ : ℝ) :
    |g (x - δ) - (g x - deriv g x * δ + (1 / 2) * iteratedDeriv 2 g x * δ ^ 2)| ≤
      (C₃ / 6) * |δ| ^ 3 := by
  have h := abs_taylor_deg2_add_le hg hC₃ x (-δ)
  have heq : x + -δ = x - δ := by ring
  have hpoly : g x + deriv g x * -δ + 1 / 2 * iteratedDeriv 2 g x * (-δ) ^ 2 =
      g x - deriv g x * δ + (1 / 2) * iteratedDeriv 2 g x * δ ^ 2 := by ring
  rwa [heq, hpoly, abs_neg] at h

end GlobalTaylorRemainder

section JumpOperatorRemainders

private lemma integrable_shift_mul {M φ : ℝ → ℝ} {C₃ : ℝ} (hM_nonneg : ∀ z, 0 ≤ M z)
    (hM_int : Integrable M) (hM3 : Integrable (fun z ↦ |z| ^ 3 * M z))
    (hφ : ContDiff ℝ 3 φ) (hC₃ : ∀ x, |iteratedDeriv 3 φ x| ≤ C₃) (w c : ℝ) :
    Integrable (fun z ↦ φ (w + c * z) * M z) := by
  have h1_abs : Integrable (fun z ↦ |z| * M z) :=
    (integrable_first_moment_of_abs_cube hM_nonneg hM_int hM3).norm.congr (ae_of_all _ fun z ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM_nonneg z)])
  have h2 : Integrable (fun z ↦ z ^ 2 * M z) :=
    integrable_second_moment_of_abs_cube hM_nonneg hM_int hM3
  let dom : ℝ → ℝ := fun z ↦
    |φ w| * M z + (|deriv φ w| * |c|) * (|z| * M z) +
      ((1 / 2) * |iteratedDeriv 2 φ w| * c ^ 2) * (z ^ 2 * M z) +
      ((C₃ / 6) * |c| ^ 3) * (|z| ^ 3 * M z)
  have hdom : Integrable dom :=
    (((hM_int.const_mul _).add (h1_abs.const_mul _)).add (h2.const_mul _)).add (hM3.const_mul _)
  have hmeas : AEStronglyMeasurable (fun z ↦ φ (w + c * z) * M z) volume :=
    (hφ.continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable.mul
      hM_int.aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun z ↦ ?_)
  dsimp only [dom]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM_nonneg z)]
  have htaylor := abs_taylor_deg2_add_le hφ hC₃ w (c * z)
  let P := φ w + deriv φ w * (c * z) + (1 / 2) * iteratedDeriv 2 φ w * (c * z) ^ 2
  have htri : |φ (w + c * z)| ≤ |P| + (C₃ / 6) * |c * z| ^ 3 := by
    have h1 : |φ (w + c * z)| ≤ |φ (w + c * z) - P| + |P| := by
      simpa only [sub_add_cancel] using abs_add_le (φ (w + c * z) - P) P
    linarith
  have hP : |P| ≤ |φ w| + |deriv φ w| * |c| * |z| +
      (1 / 2) * |iteratedDeriv 2 φ w| * c ^ 2 * z ^ 2 := by
    have h1 := abs_add_le (φ w + deriv φ w * (c * z))
      ((1 / 2) * iteratedDeriv 2 φ w * (c * z) ^ 2)
    have h2 := abs_add_le (φ w) (deriv φ w * (c * z))
    have h3 : |deriv φ w * (c * z)| = |deriv φ w| * |c| * |z| := by
      rw [abs_mul, abs_mul, mul_assoc]
    have h4 : |(1 / 2) * iteratedDeriv 2 φ w * (c * z) ^ 2| =
        (1 / 2) * |iteratedDeriv 2 φ w| * c ^ 2 * z ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_sq, mul_pow]
      ring
    linarith
  have hcz3 : |c * z| ^ 3 = |c| ^ 3 * |z| ^ 3 := by rw [abs_mul, mul_pow]
  have htot : |φ (w + c * z)| ≤ |φ w| + |deriv φ w| * |c| * |z| +
      (1 / 2) * |iteratedDeriv 2 φ w| * c ^ 2 * z ^ 2 + (C₃ / 6) * |c| ^ 3 * |z| ^ 3 := by
    rw [hcz3] at htri
    linarith
  linarith [mul_le_mul_of_nonneg_right htot (hM_nonneg z)]

/-- Outgoing fiber integrability $v \mapsto \varphi(v) K_\varepsilon(v, w) \in L^1(\mathbb{R})$ for
any $C^3(\mathbb{R})$ observable $\varphi$ with bounded third derivative and jump profile
$\mathcal{M} \ge 0$ satisfying $\mathcal{M}, |z|^3 \mathcal{M} \in L^1(\mathbb{R})$. -/
theorem integrable_mul_rescaledTranslationKernel_of_contDiff {M φ : ℝ → ℝ} {C₃ ε : ℝ}
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M)
    (hM3 : Integrable (fun z ↦ |z| ^ 3 * M z)) (hε : 0 < ε)
    (hφ : ContDiff ℝ 3 φ) (hC₃ : ∀ x, |iteratedDeriv 3 φ x| ≤ C₃) (w : ℝ) :
    Integrable (fun v ↦ φ v * rescaledTranslationKernel M ε v w) := by
  have hg := integrable_shift_mul hM_nonneg hM_int hM3 hφ hC₃ w ε
  refine (((hg.comp_div hε.ne').comp_sub_right w).const_mul ε⁻¹).congr (ae_of_all _ fun v ↦ ?_)
  dsimp only [rescaledTranslationKernel_apply]
  have hvw : w + ε * ((v - w) / ε) = v := by rw [mul_div_cancel₀ _ hε.ne']; ring
  rw [hvw]; ring

/-- Incoming fiber integrability $w \mapsto K_\varepsilon(v, w) f(w) \in L^1(\mathbb{R})$ for any
$C^3(\mathbb{R})$ function $f$ with bounded third derivative and jump profile $\mathcal{M} \ge 0$
satisfying $\mathcal{M}, |z|^3 \mathcal{M} \in L^1(\mathbb{R})$. -/
theorem integrable_rescaledTranslationKernel_mul_of_contDiff {M f : ℝ → ℝ} {C₃ ε : ℝ}
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M)
    (hM3 : Integrable (fun z ↦ |z| ^ 3 * M z)) (hε : 0 < ε)
    (hf : ContDiff ℝ 3 f) (hC₃ : ∀ x, |iteratedDeriv 3 f x| ≤ C₃) (v : ℝ) :
    Integrable (fun w ↦ rescaledTranslationKernel M ε v w * f w) := by
  have hg := integrable_shift_mul hM_nonneg hM_int hM3 hf hC₃ v (-ε)
  refine (((hg.comp_div (neg_ne_zero.mpr hε.ne')).comp_sub_right v).const_mul ε⁻¹).congr
    (ae_of_all _ fun w ↦ ?_)
  dsimp only [rescaledTranslationKernel_apply]
  have h1 : (w - v) / -ε = (v - w) / ε := by field_simp; ring
  have hvw : v + -ε * ((v - w) / ε) = w := by
    have : ε * ((v - w) / ε) = v - w := mul_div_cancel₀ _ hε.ne'
    linarith
  rw [h1, hvw]; ring

/-- **Backward observable asymptotic expansion** for `rescaledTranslationKernel`:
for $\varepsilon > 0$, unit-mass nonnegative jump profile $\mathcal{M}$ with
$\int z \mathcal{M}(z)\,\mathrm{d}z = \alpha \varepsilon$,
$\int (z - \alpha \varepsilon)^2 \mathcal{M}(z)\,\mathrm{d}z = \beta$, and
$|z|^3 \mathcal{M} \in L^1(\mathbb{R})$, every $C^3(\mathbb{R})$ observable $\varphi$ with
$|\varphi^{(3)}| \le C_3$ satisfies
$\left|\int_{\mathbb{R}} \varphi(v) K_\varepsilon(v, w)\,\mathrm{d}v
  - \bigl(\varphi(w) + \varepsilon^2 (\mathcal{L}^*_{\alpha, \beta} \varphi)(w)\bigr)\right|
  \le \frac{|\varphi''(w)|}{2} \alpha^2 \varepsilon^4
    + \frac{C_3}{6} \varepsilon^3 \int_{\mathbb{R}} |z|^3 \mathcal{M}(z)\,\mathrm{d}z.$ -/
theorem abs_integral_mul_rescaledTranslationKernel_sub_kolmogorovBackwardGen_le
    {M φ : ℝ → ℝ} {α β ε C₃ : ℝ}
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1)
    (hM3 : Integrable (fun z ↦ |z| ^ 3 * M z))
    (hM_mean : ∫ z, z * M z = α * ε) (hM_var : ∫ z, (z - α * ε) ^ 2 * M z = β)
    (hε : 0 < ε) (hφ : ContDiff ℝ 3 φ) (hC₃ : ∀ x, |iteratedDeriv 3 φ x| ≤ C₃) (w : ℝ) :
    |(∫ v, φ v * rescaledTranslationKernel M ε v w) -
        (φ w + ε ^ 2 * kolmogorovBackwardGen α β φ w)| ≤
      (|iteratedDeriv 2 φ w| / 2) * α ^ 2 * ε ^ 4 +
        (C₃ / 6) * ε ^ 3 * ∫ z, |z| ^ 3 * M z := by
  rw [integral_mul_rescaledTranslationKernel M hε φ w]
  have hM1 := integrable_first_moment_of_abs_cube hM_nonneg hM_int hM3
  have hM2 := integrable_second_moment_of_abs_cube hM_nonneg hM_int hM3
  have hM2_val : ∫ z, z ^ 2 * M z = β + (α * ε) ^ 2 := by
    rw [integral_sq_eq_centered_sq_add hM_nonneg hM_int hM_mass hM_mean hM2, hM_var]
  let P₀ : ℝ → ℝ := fun z ↦ φ w * M z
  let P₁ : ℝ → ℝ := fun z ↦ (deriv φ w * ε) * (z * M z)
  let P₂ : ℝ → ℝ := fun z ↦ ((1 / 2) * iteratedDeriv 2 φ w * ε ^ 2) * (z ^ 2 * M z)
  let P : ℝ → ℝ := fun z ↦
    (φ w + deriv φ w * (ε * z) + (1 / 2) * iteratedDeriv 2 φ w * (ε * z) ^ 2) * M z
  have hP₀ : Integrable P₀ := hM_int.const_mul _
  have hP₁ : Integrable P₁ := hM1.const_mul _
  have hP₂ : Integrable P₂ := hM2.const_mul _
  have hP_eq : P = fun z ↦ (P₀ z + P₁ z) + P₂ z := by
    ext z; dsimp only [P, P₀, P₁, P₂]; ring
  have hP₀₁ : Integrable (fun z ↦ P₀ z + P₁ z) := hP₀.add hP₁
  have hP_int : Integrable P := by
    rw [hP_eq]
    exact hP₀₁.add hP₂
  have hP_integral : ∫ z, P z = φ w + ε ^ 2 * kolmogorovBackwardGen α β φ w +
      ((1 / 2) * iteratedDeriv 2 φ w) * α ^ 2 * ε ^ 4 := by
    rw [hP_eq]; dsimp only
    rw [integral_add hP₀₁ hP₂, integral_add hP₀ hP₁]
    dsimp only [P₀, P₁, P₂]
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      hM_mass, hM_mean, hM2_val, kolmogorovBackwardGen_apply]
    ring
  have hφM_int : Integrable (fun z ↦ φ (w + ε * z) * M z) :=
    integrable_shift_mul hM_nonneg hM_int hM3 hφ hC₃ w ε
  let R : ℝ → ℝ := fun z ↦ φ (w + ε * z) * M z - P z
  have hR_int : Integrable R := hφM_int.sub hP_int
  have hR_abs_le : |∫ z, R z| ≤ (C₃ / 6) * ε ^ 3 * ∫ z, |z| ^ 3 * M z := by
    calc
      |∫ z, R z| ≤ ∫ z, |R z| := abs_integral_le_integral_abs
      _ ≤ ∫ z, ((C₃ / 6) * ε ^ 3) * (|z| ^ 3 * M z) :=
          integral_mono hR_int.abs (hM3.const_mul _) fun z ↦ by
            dsimp only [R, P]
            rw [← sub_mul, abs_mul, abs_of_nonneg (hM_nonneg z)]
            have ht := abs_taylor_deg2_add_le hφ hC₃ w (ε * z)
            have hrhs : (C₃ / 6) * |ε * z| ^ 3 = (C₃ / 6) * ε ^ 3 * |z| ^ 3 := by
              rw [abs_mul, abs_of_pos hε, mul_pow]; ring
            rw [hrhs] at ht
            linarith [mul_le_mul_of_nonneg_right ht (hM_nonneg z)]
      _ = (C₃ / 6) * ε ^ 3 * ∫ z, |z| ^ 3 * M z := by rw [integral_const_mul]
  have hsplit : (∫ z, φ (w + ε * z) * M z) - (φ w + ε ^ 2 * kolmogorovBackwardGen α β φ w) =
      (∫ z, R z) + ((1 / 2) * iteratedDeriv 2 φ w) * α ^ 2 * ε ^ 4 := by
    rw [integral_sub hφM_int hP_int, hP_integral]; ring
  have hquad_abs : |((1 / 2) * iteratedDeriv 2 φ w) * α ^ 2 * ε ^ 4| =
      (|iteratedDeriv 2 φ w| / 2) * α ^ 2 * ε ^ 4 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (sq_nonneg α), abs_of_nonneg (by positivity : 0 ≤ ε ^ 4)]
    ring
  rw [hsplit]
  linarith [abs_add_le (∫ z, R z) (((1 / 2) * iteratedDeriv 2 φ w) * α ^ 2 * ε ^ 4)]

/-- **Forward Fokker–Planck jump-operator asymptotic expansion** for `markovDensityOp` and
`rescaledTranslationKernel`: for $\varepsilon > 0$, unit-mass nonnegative jump profile
$\mathcal{M}$ with $\int z \mathcal{M}(z)\,\mathrm{d}z = \alpha \varepsilon$,
$\int (z - \alpha \varepsilon)^2 \mathcal{M}(z)\,\mathrm{d}z = \beta$, and
$|z|^3 \mathcal{M} \in L^1(\mathbb{R})$, every $C^3(\mathbb{R})$ function $f$ with
$|f^{(3)}| \le C_3$ satisfies
$\left|(\mathcal{T}_{\mathrm{Leb}, K_\varepsilon} f)(v)
  - \bigl(f(v) + \varepsilon^2 (\mathcal{L}_{\alpha, \beta} f)(v)\bigr)\right|
  \le \frac{|f''(v)|}{2} \alpha^2 \varepsilon^4
    + \frac{C_3}{6} \varepsilon^3 \int_{\mathbb{R}} |z|^3 \mathcal{M}(z)\,\mathrm{d}z.$ -/
theorem abs_markovDensityOp_rescaledTranslationKernel_sub_fokkerPlanckSpatialOp_le
    {M f : ℝ → ℝ} {α β ε C₃ : ℝ}
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1)
    (hM3 : Integrable (fun z ↦ |z| ^ 3 * M z))
    (hM_mean : ∫ z, z * M z = α * ε) (hM_var : ∫ z, (z - α * ε) ^ 2 * M z = β)
    (hε : 0 < ε) (hf : ContDiff ℝ 3 f) (hC₃ : ∀ x, |iteratedDeriv 3 f x| ≤ C₃) (v : ℝ) :
    |markovDensityOp volume (rescaledTranslationKernel M ε) f v -
        (f v + ε ^ 2 * fokkerPlanckSpatialOp α β f v)| ≤
      (|iteratedDeriv 2 f v| / 2) * α ^ 2 * ε ^ 4 +
        (C₃ / 6) * ε ^ 3 * ∫ z, |z| ^ 3 * M z := by
  rw [markovDensityOp_rescaledTranslationKernel M hε f v]
  have hM1 := integrable_first_moment_of_abs_cube hM_nonneg hM_int hM3
  have hM2 := integrable_second_moment_of_abs_cube hM_nonneg hM_int hM3
  have hM2_val : ∫ z, z ^ 2 * M z = β + (α * ε) ^ 2 := by
    rw [integral_sq_eq_centered_sq_add hM_nonneg hM_int hM_mass hM_mean hM2, hM_var]
  let P₀ : ℝ → ℝ := fun z ↦ f v * M z
  let P₁ : ℝ → ℝ := fun z ↦ -(deriv f v * ε) * (z * M z)
  let P₂ : ℝ → ℝ := fun z ↦ ((1 / 2) * iteratedDeriv 2 f v * ε ^ 2) * (z ^ 2 * M z)
  let P : ℝ → ℝ := fun z ↦
    (f v - deriv f v * (ε * z) + (1 / 2) * iteratedDeriv 2 f v * (ε * z) ^ 2) * M z
  have hP₀ : Integrable P₀ := hM_int.const_mul _
  have hP₁ : Integrable P₁ := hM1.const_mul _
  have hP₂ : Integrable P₂ := hM2.const_mul _
  have hP_eq : P = fun z ↦ (P₀ z + P₁ z) + P₂ z := by
    ext z; dsimp only [P, P₀, P₁, P₂]; ring
  have hP₀₁ : Integrable (fun z ↦ P₀ z + P₁ z) := hP₀.add hP₁
  have hP_int : Integrable P := by
    rw [hP_eq]
    exact hP₀₁.add hP₂
  have hP_integral : ∫ z, P z = f v + ε ^ 2 * fokkerPlanckSpatialOp α β f v +
      ((1 / 2) * iteratedDeriv 2 f v) * α ^ 2 * ε ^ 4 := by
    rw [hP_eq]; dsimp only
    rw [integral_add hP₀₁ hP₂, integral_add hP₀ hP₁]
    dsimp only [P₀, P₁, P₂]
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      hM_mass, hM_mean, hM2_val, fokkerPlanckSpatialOp_apply]
    ring
  have hfM_int : Integrable (fun z ↦ M z * f (v - ε * z)) := by
    refine (integrable_shift_mul hM_nonneg hM_int hM3 hf hC₃ v (-ε)).congr
      (ae_of_all _ fun z ↦ ?_)
    dsimp only
    have hsub : v + -ε * z = v - ε * z := by ring
    rw [hsub, mul_comm]
  let R : ℝ → ℝ := fun z ↦ M z * f (v - ε * z) - P z
  have hR_int : Integrable R := hfM_int.sub hP_int
  have hR_abs_le : |∫ z, R z| ≤ (C₃ / 6) * ε ^ 3 * ∫ z, |z| ^ 3 * M z := by
    calc
      |∫ z, R z| ≤ ∫ z, |R z| := abs_integral_le_integral_abs
      _ ≤ ∫ z, ((C₃ / 6) * ε ^ 3) * (|z| ^ 3 * M z) :=
          integral_mono hR_int.abs (hM3.const_mul _) fun z ↦ by
            dsimp only [R, P]
            have hsub : M z * f (v - ε * z) -
                (f v - deriv f v * (ε * z) + 1 / 2 * iteratedDeriv 2 f v * (ε * z) ^ 2) * M z =
                (f (v - ε * z) -
                  (f v - deriv f v * (ε * z) +
                    1 / 2 * iteratedDeriv 2 f v * (ε * z) ^ 2)) * M z := by
              ring
            rw [hsub, abs_mul, abs_of_nonneg (hM_nonneg z)]
            have ht := abs_taylor_deg2_sub_le hf hC₃ v (ε * z)
            have hrhs : (C₃ / 6) * |ε * z| ^ 3 = (C₃ / 6) * ε ^ 3 * |z| ^ 3 := by
              rw [abs_mul, abs_of_pos hε, mul_pow]; ring
            rw [hrhs] at ht
            linarith [mul_le_mul_of_nonneg_right ht (hM_nonneg z)]
      _ = (C₃ / 6) * ε ^ 3 * ∫ z, |z| ^ 3 * M z := by rw [integral_const_mul]
  have hsplit : (∫ z, M z * f (v - ε * z)) - (f v + ε ^ 2 * fokkerPlanckSpatialOp α β f v) =
       (∫ z, R z) + ((1 / 2) * iteratedDeriv 2 f v) * α ^ 2 * ε ^ 4 := by
    rw [integral_sub hfM_int hP_int, hP_integral]; ring
  have hquad_abs : |((1 / 2) * iteratedDeriv 2 f v) * α ^ 2 * ε ^ 4| =
      (|iteratedDeriv 2 f v| / 2) * α ^ 2 * ε ^ 4 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (sq_nonneg α), abs_of_nonneg (by positivity : 0 ≤ ε ^ 4)]
    ring
  rw [hsplit]
  linarith [abs_add_le (∫ z, R z) (((1 / 2) * iteratedDeriv 2 f v) * α ^ 2 * ε ^ 4)]

private lemma abs_inv_sq_mul_sub_le_of_remainder {A B G ε C₂ C₃ I₃ α : ℝ} (hε : 0 < ε)
    (hrem : |A - (B + ε ^ 2 * G)| ≤ (C₂ / 2) * α ^ 2 * ε ^ 4 + (C₃ / 6) * ε ^ 3 * I₃) :
    |(ε ^ 2)⁻¹ * (A - B) - G| ≤ (C₂ / 2) * α ^ 2 * ε ^ 2 + (C₃ / 6) * ε * I₃ := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hε2_ne : ε ^ 2 ≠ 0 := hε2_pos.ne'
  have hlhs : (ε ^ 2)⁻¹ * (A - B) - G = (ε ^ 2)⁻¹ * (A - (B + ε ^ 2 * G)) := by
    field_simp
    ring
  rw [hlhs, abs_mul, abs_of_pos (inv_pos.mpr hε2_pos)]
  calc
    (ε ^ 2)⁻¹ * |A - (B + ε ^ 2 * G)|
      ≤ (ε ^ 2)⁻¹ * ((C₂ / 2) * α ^ 2 * ε ^ 4 + (C₃ / 6) * ε ^ 3 * I₃) :=
        mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr hε2_pos.le)
    _ = (C₂ / 2) * α ^ 2 * ε ^ 2 + (C₃ / 6) * ε * I₃ := by
        field_simp

/-- Pointwise divided-difference $\varepsilon^{-2}$ backward generator error bound (requiring
only bounded third derivative $|\varphi^{(3)}| \le C_3$). -/
theorem abs_inv_sq_mul_backward_sub_kolmogorovBackwardGen_pointwise_le
    {M φ : ℝ → ℝ} {α β ε C₃ : ℝ}
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1)
    (hM3 : Integrable (fun z ↦ |z| ^ 3 * M z))
    (hM_mean : ∫ z, z * M z = α * ε) (hM_var : ∫ z, (z - α * ε) ^ 2 * M z = β)
    (hε : 0 < ε) (hφ : ContDiff ℝ 3 φ) (hC₃ : ∀ x, |iteratedDeriv 3 φ x| ≤ C₃) (w : ℝ) :
    |(ε ^ 2)⁻¹ * ((∫ v, φ v * rescaledTranslationKernel M ε v w) - φ w) -
        kolmogorovBackwardGen α β φ w| ≤
      (|iteratedDeriv 2 φ w| / 2) * α ^ 2 * ε ^ 2 + (C₃ / 6) * ε * ∫ z, |z| ^ 3 * M z :=
  abs_inv_sq_mul_sub_le_of_remainder hε
    (abs_integral_mul_rescaledTranslationKernel_sub_kolmogorovBackwardGen_le
      hM_nonneg hM_int hM_mass hM3 hM_mean hM_var hε hφ hC₃ w)

/-- Pointwise divided-difference $\varepsilon^{-2}$ forward Fokker–Planck operator error bound
(requiring only bounded third derivative $|f^{(3)}| \le C_3$). -/
theorem abs_inv_sq_mul_markovDensityOp_sub_fokkerPlanckSpatialOp_pointwise_le
    {M f : ℝ → ℝ} {α β ε C₃ : ℝ}
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1)
    (hM3 : Integrable (fun z ↦ |z| ^ 3 * M z))
    (hM_mean : ∫ z, z * M z = α * ε) (hM_var : ∫ z, (z - α * ε) ^ 2 * M z = β)
    (hε : 0 < ε) (hf : ContDiff ℝ 3 f) (hC₃ : ∀ x, |iteratedDeriv 3 f x| ≤ C₃) (v : ℝ) :
    |(ε ^ 2)⁻¹ * (markovDensityOp volume (rescaledTranslationKernel M ε) f v - f v) -
        fokkerPlanckSpatialOp α β f v| ≤
      (|iteratedDeriv 2 f v| / 2) * α ^ 2 * ε ^ 2 + (C₃ / 6) * ε * ∫ z, |z| ^ 3 * M z :=
  abs_inv_sq_mul_sub_le_of_remainder hε
    (abs_markovDensityOp_rescaledTranslationKernel_sub_fokkerPlanckSpatialOp_le
      hM_nonneg hM_int hM_mass hM3 hM_mean hM_var hε hf hC₃ v)

private lemma integrable_shift_mul_deg1 {M φ : ℝ → ℝ} {C₂ : ℝ} (hM_nonneg : ∀ z, 0 ≤ M z)
    (hM_int : Integrable M) (hM2 : Integrable (fun z ↦ z ^ 2 * M z))
    (hφ : ContDiff ℝ 2 φ) (hC₂ : ∀ x, |iteratedDeriv 2 φ x| ≤ C₂) (w c : ℝ) :
    Integrable (fun z ↦ φ (w + c * z) * M z) := by
  have h1_abs : Integrable (fun z ↦ |z| * M z) :=
    (integrable_first_moment_of_second_moment hM_nonneg hM_int hM2).norm.congr
      (ae_of_all _ fun z ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM_nonneg z)])
  let dom : ℝ → ℝ := fun z ↦
    |φ w| * M z + (|deriv φ w| * |c|) * (|z| * M z) + ((C₂ / 2) * c ^ 2) * (z ^ 2 * M z)
  have hdom : Integrable dom :=
    ((hM_int.const_mul _).add (h1_abs.const_mul _)).add (hM2.const_mul _)
  have hmeas : AEStronglyMeasurable (fun z ↦ φ (w + c * z) * M z) volume :=
    (hφ.continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable.mul
      hM_int.aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun z ↦ ?_)
  dsimp only [dom]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM_nonneg z)]
  have htaylor := abs_taylor_deg1_add_le hφ hC₂ w (c * z)
  let P₁ := φ w + deriv φ w * (c * z)
  have htri : |φ (w + c * z)| ≤ |P₁| + (C₂ / 2) * (c * z) ^ 2 := by
    have h1 : |φ (w + c * z)| ≤ |φ (w + c * z) - P₁| + |P₁| := by
      simpa only [sub_add_cancel] using abs_add_le (φ (w + c * z) - P₁) P₁
    linarith
  have hP₁ : |P₁| ≤ |φ w| + |deriv φ w| * |c| * |z| := by
    have h1 := abs_add_le (φ w) (deriv φ w * (c * z))
    have h2 : |deriv φ w * (c * z)| = |deriv φ w| * |c| * |z| := by
      rw [abs_mul, abs_mul, mul_assoc]
    linarith
  have hcz2 : (c * z) ^ 2 = c ^ 2 * z ^ 2 := by ring
  have htot : |φ (w + c * z)| ≤ |φ w| + |deriv φ w| * |c| * |z| + (C₂ / 2) * c ^ 2 * z ^ 2 := by
    rw [hcz2] at htri
    linarith
  linarith [mul_le_mul_of_nonneg_right htot (hM_nonneg z)]

/-- First-order $\varepsilon^{-1}$ divided-difference backward jump bound for $C^2(\mathbb{R})$
observables with $|\varphi''| \le C_2$ under finite second jump moment
$z^2 \mathcal{M} \in L^1(\mathbb{R})$. -/
theorem abs_inv_mul_backward_sub_le_of_contDiff_two
    {M φ : ℝ → ℝ} {α β ε C₂ : ℝ}
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1)
    (hM2 : Integrable (fun z ↦ z ^ 2 * M z))
    (hM_mean : ∫ z, z * M z = α * ε) (hM_var : ∫ z, (z - α * ε) ^ 2 * M z = β)
    (hε : 0 < ε) (hφ : ContDiff ℝ 2 φ) (hC₂ : ∀ x, |iteratedDeriv 2 φ x| ≤ C₂) (w : ℝ) :
    |ε⁻¹ * ((∫ v, φ v * rescaledTranslationKernel M ε v w) - φ w)| ≤
      |α| * |deriv φ w| * ε + (C₂ / 2) * (β + α ^ 2 * ε ^ 2) * ε := by
  rw [integral_mul_rescaledTranslationKernel M hε φ w]
  have hM1 := integrable_first_moment_of_second_moment hM_nonneg hM_int hM2
  have hM2_val : ∫ z, z ^ 2 * M z = β + α ^ 2 * ε ^ 2 := by
    rw [integral_sq_eq_centered_sq_add hM_nonneg hM_int hM_mass hM_mean hM2, hM_var]
    ring
  let P₀ : ℝ → ℝ := fun z ↦ φ w * M z
  let P₁ : ℝ → ℝ := fun z ↦ (deriv φ w * ε) * (z * M z)
  let P : ℝ → ℝ := fun z ↦ (φ w + deriv φ w * (ε * z)) * M z
  have hP₀ : Integrable P₀ := hM_int.const_mul _
  have hP₁ : Integrable P₁ := hM1.const_mul _
  have hP_eq : P = fun z ↦ P₀ z + P₁ z := by ext z; dsimp only [P, P₀, P₁]; ring
  have hP_int : Integrable P := by rw [hP_eq]; exact hP₀.add hP₁
  have hP_integral : ∫ z, P z = φ w + α * deriv φ w * ε ^ 2 := by
    rw [hP_eq]; dsimp only
    rw [integral_add hP₀ hP₁]
    dsimp only [P₀, P₁]
    rw [integral_const_mul, integral_const_mul, hM_mass, hM_mean]
    ring
  have hφM_int : Integrable (fun z ↦ φ (w + ε * z) * M z) :=
    integrable_shift_mul_deg1 hM_nonneg hM_int hM2 hφ hC₂ w ε
  let R : ℝ → ℝ := fun z ↦ φ (w + ε * z) * M z - P z
  have hR_int : Integrable R := hφM_int.sub hP_int
  have hR_abs_le : |∫ z, R z| ≤ (C₂ / 2) * (β + α ^ 2 * ε ^ 2) * ε ^ 2 := by
    calc
      |∫ z, R z| ≤ ∫ z, |R z| := abs_integral_le_integral_abs
      _ ≤ ∫ z, ((C₂ / 2) * ε ^ 2) * (z ^ 2 * M z) :=
          integral_mono hR_int.abs (hM2.const_mul _) fun z ↦ by
            dsimp only [R, P]
            rw [← sub_mul, abs_mul, abs_of_nonneg (hM_nonneg z)]
            have ht := abs_taylor_deg1_add_le hφ hC₂ w (ε * z)
            have hrhs : (C₂ / 2) * (ε * z) ^ 2 = (C₂ / 2) * ε ^ 2 * z ^ 2 := by ring
            rw [hrhs] at ht
            linarith [mul_le_mul_of_nonneg_right ht (hM_nonneg z)]
      _ = (C₂ / 2) * (β + α ^ 2 * ε ^ 2) * ε ^ 2 := by
          rw [integral_const_mul, hM2_val]; ring
  have hsplit : (∫ z, φ (w + ε * z) * M z) - φ w = (∫ z, R z) + α * deriv φ w * ε ^ 2 := by
    rw [integral_sub hφM_int hP_int, hP_integral]; ring
  have hlin_abs : |α * deriv φ w * ε ^ 2| = |α| * |deriv φ w| * ε ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]
  have htot : |(∫ z, φ (w + ε * z) * M z) - φ w| ≤
      |α| * |deriv φ w| * ε ^ 2 + (C₂ / 2) * (β + α ^ 2 * ε ^ 2) * ε ^ 2 := by
    rw [hsplit]
    linarith [abs_add_le (∫ z, R z) (α * deriv φ w * ε ^ 2)]
  have hε_ne : ε ≠ 0 := hε.ne'
  rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
  calc
    ε⁻¹ * |(∫ z, φ (w + ε * z) * M z) - φ w|
      ≤ ε⁻¹ * (|α| * |deriv φ w| * ε ^ 2 + (C₂ / 2) * (β + α ^ 2 * ε ^ 2) * ε ^ 2) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hε.le)
    _ = |α| * |deriv φ w| * ε + (C₂ / 2) * (β + α ^ 2 * ε ^ 2) * ε := by field_simp

/-- First-order $\varepsilon^{-1}$ divided-difference forward Fokker–Planck jump bound for
$C^2(\mathbb{R})$ functions with $|f''| \le C_2$ under finite second jump moment
$z^2 \mathcal{M} \in L^1(\mathbb{R})$. -/
theorem abs_inv_mul_markovDensityOp_sub_le_of_contDiff_two
    {M f : ℝ → ℝ} {α β ε C₂ : ℝ}
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1)
    (hM2 : Integrable (fun z ↦ z ^ 2 * M z))
    (hM_mean : ∫ z, z * M z = α * ε) (hM_var : ∫ z, (z - α * ε) ^ 2 * M z = β)
    (hε : 0 < ε) (hf : ContDiff ℝ 2 f) (hC₂ : ∀ x, |iteratedDeriv 2 f x| ≤ C₂) (v : ℝ) :
    |ε⁻¹ * (markovDensityOp volume (rescaledTranslationKernel M ε) f v - f v)| ≤
      |α| * |deriv f v| * ε + (C₂ / 2) * (β + α ^ 2 * ε ^ 2) * ε := by
  rw [markovDensityOp_rescaledTranslationKernel M hε f v]
  have hM1 := integrable_first_moment_of_second_moment hM_nonneg hM_int hM2
  have hM2_val : ∫ z, z ^ 2 * M z = β + α ^ 2 * ε ^ 2 := by
    rw [integral_sq_eq_centered_sq_add hM_nonneg hM_int hM_mass hM_mean hM2, hM_var]
    ring
  let P₀ : ℝ → ℝ := fun z ↦ f v * M z
  let P₁ : ℝ → ℝ := fun z ↦ -(deriv f v * ε) * (z * M z)
  let P : ℝ → ℝ := fun z ↦ (f v - deriv f v * (ε * z)) * M z
  have hP₀ : Integrable P₀ := hM_int.const_mul _
  have hP₁ : Integrable P₁ := hM1.const_mul _
  have hP_eq : P = fun z ↦ P₀ z + P₁ z := by ext z; dsimp only [P, P₀, P₁]; ring
  have hP_int : Integrable P := by rw [hP_eq]; exact hP₀.add hP₁
  have hP_integral : ∫ z, P z = f v - α * deriv f v * ε ^ 2 := by
    rw [hP_eq]; dsimp only
    rw [integral_add hP₀ hP₁]
    dsimp only [P₀, P₁]
    rw [integral_const_mul, integral_const_mul, hM_mass, hM_mean]
    ring
  have hfM_int : Integrable (fun z ↦ M z * f (v - ε * z)) := by
    refine (integrable_shift_mul_deg1 hM_nonneg hM_int hM2 hf hC₂ v (-ε)).congr
      (ae_of_all _ fun z ↦ ?_)
    dsimp only
    have hsub : v + -ε * z = v - ε * z := by ring
    rw [hsub, mul_comm]
  let R : ℝ → ℝ := fun z ↦ M z * f (v - ε * z) - P z
  have hR_int : Integrable R := hfM_int.sub hP_int
  have hR_abs_le : |∫ z, R z| ≤ (C₂ / 2) * (β + α ^ 2 * ε ^ 2) * ε ^ 2 := by
    calc
      |∫ z, R z| ≤ ∫ z, |R z| := abs_integral_le_integral_abs
      _ ≤ ∫ z, ((C₂ / 2) * ε ^ 2) * (z ^ 2 * M z) :=
          integral_mono hR_int.abs (hM2.const_mul _) fun z ↦ by
            dsimp only [R, P]
            have hsub : M z * f (v - ε * z) - (f v - deriv f v * (ε * z)) * M z =
                (f (v - ε * z) - (f v - deriv f v * (ε * z))) * M z := by ring
            rw [hsub, abs_mul, abs_of_nonneg (hM_nonneg z)]
            have ht := abs_taylor_deg1_sub_le hf hC₂ v (ε * z)
            have hrhs : (C₂ / 2) * (ε * z) ^ 2 = (C₂ / 2) * ε ^ 2 * z ^ 2 := by ring
            rw [hrhs] at ht
            linarith [mul_le_mul_of_nonneg_right ht (hM_nonneg z)]
      _ = (C₂ / 2) * (β + α ^ 2 * ε ^ 2) * ε ^ 2 := by
          rw [integral_const_mul, hM2_val]; ring
  have hsplit : (∫ z, M z * f (v - ε * z)) - f v = (∫ z, R z) + -(α * deriv f v * ε ^ 2) := by
    rw [integral_sub hfM_int hP_int, hP_integral]; ring
  have hlin_abs : |-(α * deriv f v * ε ^ 2)| = |α| * |deriv f v| * ε ^ 2 := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]
  have htot : |(∫ z, M z * f (v - ε * z)) - f v| ≤
      |α| * |deriv f v| * ε ^ 2 + (C₂ / 2) * (β + α ^ 2 * ε ^ 2) * ε ^ 2 := by
    rw [hsplit]
    linarith [abs_add_le (∫ z, R z) (-(α * deriv f v * ε ^ 2))]
  have hε_ne : ε ≠ 0 := hε.ne'
  rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
  calc
    ε⁻¹ * |(∫ z, M z * f (v - ε * z)) - f v|
      ≤ ε⁻¹ * (|α| * |deriv f v| * ε ^ 2 + (C₂ / 2) * (β + α ^ 2 * ε ^ 2) * ε ^ 2) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hε.le)
    _ = |α| * |deriv f v| * ε + (C₂ / 2) * (β + α ^ 2 * ε ^ 2) * ε := by field_simp

/-- Divided-difference $\varepsilon^{-2}$ backward generator error bound under uniform bounds
$|\varphi''| \le C_2$ and $|\varphi^{(3)}| \le C_3$. -/
theorem abs_inv_sq_mul_backward_sub_kolmogorovBackwardGen_le
    {M φ : ℝ → ℝ} {α β ε C₂ C₃ : ℝ}
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1)
    (hM3 : Integrable (fun z ↦ |z| ^ 3 * M z))
    (hM_mean : ∫ z, z * M z = α * ε) (hM_var : ∫ z, (z - α * ε) ^ 2 * M z = β)
    (hε : 0 < ε) (hφ : ContDiff ℝ 3 φ)
    (hC₂ : ∀ x, |iteratedDeriv 2 φ x| ≤ C₂) (hC₃ : ∀ x, |iteratedDeriv 3 φ x| ≤ C₃) (w : ℝ) :
    |(ε ^ 2)⁻¹ * ((∫ v, φ v * rescaledTranslationKernel M ε v w) - φ w) -
        kolmogorovBackwardGen α β φ w| ≤
      (C₂ / 2) * α ^ 2 * ε ^ 2 + (C₃ / 6) * ε * ∫ z, |z| ^ 3 * M z := by
  have hbase := abs_integral_mul_rescaledTranslationKernel_sub_kolmogorovBackwardGen_le
    hM_nonneg hM_int hM_mass hM3 hM_mean hM_var hε hφ hC₃ w
  have hstep : (|iteratedDeriv 2 φ w| / 2) * α ^ 2 * ε ^ 4 ≤ (C₂ / 2) * α ^ 2 * ε ^ 4 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [hC₂ w]) (sq_nonneg α)) (by positivity)
  exact abs_inv_sq_mul_sub_le_of_remainder hε (hbase.trans (add_le_add_left hstep _))

/-- Divided-difference $\varepsilon^{-2}$ forward Fokker–Planck operator error bound under uniform
bounds $|f''| \le C_2$ and $|f^{(3)}| \le C_3$. -/
theorem abs_inv_sq_mul_markovDensityOp_sub_fokkerPlanckSpatialOp_le
    {M f : ℝ → ℝ} {α β ε C₂ C₃ : ℝ}
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1)
    (hM3 : Integrable (fun z ↦ |z| ^ 3 * M z))
    (hM_mean : ∫ z, z * M z = α * ε) (hM_var : ∫ z, (z - α * ε) ^ 2 * M z = β)
    (hε : 0 < ε) (hf : ContDiff ℝ 3 f)
    (hC₂ : ∀ x, |iteratedDeriv 2 f x| ≤ C₂) (hC₃ : ∀ x, |iteratedDeriv 3 f x| ≤ C₃) (v : ℝ) :
    |(ε ^ 2)⁻¹ * (markovDensityOp volume (rescaledTranslationKernel M ε) f v - f v) -
        fokkerPlanckSpatialOp α β f v| ≤
      (C₂ / 2) * α ^ 2 * ε ^ 2 + (C₃ / 6) * ε * ∫ z, |z| ^ 3 * M z := by
  have hbase := abs_markovDensityOp_rescaledTranslationKernel_sub_fokkerPlanckSpatialOp_le
    hM_nonneg hM_int hM_mass hM3 hM_mean hM_var hε hf hC₃ v
  have hstep : (|iteratedDeriv 2 f v| / 2) * α ^ 2 * ε ^ 4 ≤ (C₂ / 2) * α ^ 2 * ε ^ 4 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [hC₂ v]) (sq_nonneg α)) (by positivity)
  exact abs_inv_sq_mul_sub_le_of_remainder hε (hbase.trans (add_le_add_left hstep _))

/-- Divided-difference $\varepsilon^{-2}$ backward generator error bound expressed via
`ProbabilityTheory.centeredAbsMoment3`. -/
theorem abs_inv_sq_mul_backward_sub_le_centeredAbsMoment3
    {M φ : ℝ → ℝ} {α β ε C₂ C₃ : ℝ}
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1)
    (hM3 : Integrable (fun z ↦ |z| ^ 3 * M z))
    (hM_mean : ∫ z, z * M z = α * ε) (hM_var : ∫ z, (z - α * ε) ^ 2 * M z = β)
    (hε : 0 < ε) (hφ : ContDiff ℝ 3 φ)
    (hC₂ : ∀ x, |iteratedDeriv 2 φ x| ≤ C₂) (hC₃ : ∀ x, |iteratedDeriv 3 φ x| ≤ C₃) (w : ℝ) :
    |(ε ^ 2)⁻¹ * ((∫ v, φ v * rescaledTranslationKernel M ε v w) - φ w) -
        kolmogorovBackwardGen α β φ w| ≤
      (C₂ / 2) * α ^ 2 * ε ^ 2 + (C₃ / 6) * ε *
        (centeredAbsMoment3 M (α * ε) + 3 * |α| * β * ε +
          3 * α ^ 2 * Real.sqrt β * ε ^ 2 + |α| ^ 3 * ε ^ 3) := by
  have hbase := abs_inv_sq_mul_backward_sub_kolmogorovBackwardGen_le
    hM_nonneg hM_int hM_mass hM3 hM_mean hM_var hε hφ hC₂ hC₃ w
  have hm3 := integral_abs_pow_three_le_centeredAbsMoment3 hM_nonneg hM_int hM_mass hM3 hε hM_var
  have hC₃_nn : 0 ≤ (C₃ / 6) * ε := by
    have : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
    positivity
  linarith [mul_le_mul_of_nonneg_left hm3 hC₃_nn]

/-- Divided-difference $\varepsilon^{-2}$ forward Fokker–Planck error bound expressed via
`ProbabilityTheory.centeredAbsMoment3`. -/
theorem abs_inv_sq_mul_markovDensityOp_sub_le_centeredAbsMoment3
    {M f : ℝ → ℝ} {α β ε C₂ C₃ : ℝ}
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1)
    (hM3 : Integrable (fun z ↦ |z| ^ 3 * M z))
    (hM_mean : ∫ z, z * M z = α * ε) (hM_var : ∫ z, (z - α * ε) ^ 2 * M z = β)
    (hε : 0 < ε) (hf : ContDiff ℝ 3 f)
    (hC₂ : ∀ x, |iteratedDeriv 2 f x| ≤ C₂) (hC₃ : ∀ x, |iteratedDeriv 3 f x| ≤ C₃) (v : ℝ) :
    |(ε ^ 2)⁻¹ * (markovDensityOp volume (rescaledTranslationKernel M ε) f v - f v) -
        fokkerPlanckSpatialOp α β f v| ≤
      (C₂ / 2) * α ^ 2 * ε ^ 2 + (C₃ / 6) * ε *
        (centeredAbsMoment3 M (α * ε) + 3 * |α| * β * ε +
          3 * α ^ 2 * Real.sqrt β * ε ^ 2 + |α| ^ 3 * ε ^ 3) := by
  have hbase := abs_inv_sq_mul_markovDensityOp_sub_fokkerPlanckSpatialOp_le
    hM_nonneg hM_int hM_mass hM3 hM_mean hM_var hε hf hC₂ hC₃ v
  have hm3 := integral_abs_pow_three_le_centeredAbsMoment3 hM_nonneg hM_int hM_mass hM3 hε hM_var
  have hC₃_nn : 0 ≤ (C₃ / 6) * ε := by
    have : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
    positivity
  linarith [mul_le_mul_of_nonneg_left hm3 hC₃_nn]

/-- Divided-difference $\varepsilon^{-2}$ backward generator error bound expressed via
`ProbabilityTheory.standardizedAbsMoment3` when $\beta > 0$ and the location-scale drift term is
at most $1$. -/
theorem abs_inv_sq_mul_backward_sub_le_standardizedAbsMoment3
    {M φ : ℝ → ℝ} {α β ε C₂ C₃ : ℝ}
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1)
    (hM3 : Integrable (fun z ↦ |z| ^ 3 * M z))
    (hM_mean : ∫ z, z * M z = α * ε) (hM_var : ∫ z, (z - α * ε) ^ 2 * M z = β)
    (hε : 0 < ε) (hβ : 0 < β)
    (hsmall : 3 * |α| * β * ε + 3 * α ^ 2 * Real.sqrt β * ε ^ 2 + |α| ^ 3 * ε ^ 3 ≤ 1)
    (hφ : ContDiff ℝ 3 φ)
    (hC₂ : ∀ x, |iteratedDeriv 2 φ x| ≤ C₂) (hC₃ : ∀ x, |iteratedDeriv 3 φ x| ≤ C₃) (w : ℝ) :
    |(ε ^ 2)⁻¹ * ((∫ v, φ v * rescaledTranslationKernel M ε v w) - φ w) -
        kolmogorovBackwardGen α β φ w| ≤
      (C₂ / 2) * α ^ 2 * ε ^ 2 +
        (C₃ / 6) * ε * (β ^ ((3 : ℝ) / 2) * standardizedAbsMoment3 M (α * ε) β + 1) := by
  have hbase := abs_inv_sq_mul_backward_sub_kolmogorovBackwardGen_le
    hM_nonneg hM_int hM_mass hM3 hM_mean hM_var hε hφ hC₂ hC₃ w
  have hm3 := integral_abs_pow_three_le_standardizedAbsMoment3_add_one
    hM_nonneg hM_int hM_mass hM3 hε hβ hM_var hsmall
  have hC₃_nn : 0 ≤ (C₃ / 6) * ε := by
    have : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
    positivity
  linarith [mul_le_mul_of_nonneg_left hm3 hC₃_nn]

/-- Divided-difference $\varepsilon^{-2}$ forward Fokker–Planck error bound expressed via
`ProbabilityTheory.standardizedAbsMoment3` when $\beta > 0$ and the location-scale drift term is
at most $1$. -/
theorem abs_inv_sq_mul_markovDensityOp_sub_le_standardizedAbsMoment3
    {M f : ℝ → ℝ} {α β ε C₂ C₃ : ℝ}
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1)
    (hM3 : Integrable (fun z ↦ |z| ^ 3 * M z))
    (hM_mean : ∫ z, z * M z = α * ε) (hM_var : ∫ z, (z - α * ε) ^ 2 * M z = β)
    (hε : 0 < ε) (hβ : 0 < β)
    (hsmall : 3 * |α| * β * ε + 3 * α ^ 2 * Real.sqrt β * ε ^ 2 + |α| ^ 3 * ε ^ 3 ≤ 1)
    (hf : ContDiff ℝ 3 f)
    (hC₂ : ∀ x, |iteratedDeriv 2 f x| ≤ C₂) (hC₃ : ∀ x, |iteratedDeriv 3 f x| ≤ C₃) (v : ℝ) :
    |(ε ^ 2)⁻¹ * (markovDensityOp volume (rescaledTranslationKernel M ε) f v - f v) -
        fokkerPlanckSpatialOp α β f v| ≤
      (C₂ / 2) * α ^ 2 * ε ^ 2 +
        (C₃ / 6) * ε * (β ^ ((3 : ℝ) / 2) * standardizedAbsMoment3 M (α * ε) β + 1) := by
  have hbase := abs_inv_sq_mul_markovDensityOp_sub_fokkerPlanckSpatialOp_le
    hM_nonneg hM_int hM_mass hM3 hM_mean hM_var hε hf hC₂ hC₃ v
  have hm3 := integral_abs_pow_three_le_standardizedAbsMoment3_add_one
    hM_nonneg hM_int hM_mass hM3 hε hβ hM_var hsmall
  have hC₃_nn : 0 ≤ (C₃ / 6) * ε := by
    have : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
    positivity
  linarith [mul_le_mul_of_nonneg_left hm3 hC₃_nn]

end JumpOperatorRemainders

section DiffusiveLimit

private lemma tendsto_zero_of_abs_le_quartic {g : ℝ → ℝ} {L c₁ c₂ c₃ c₄ : ℝ}
    (hbound : ∀ ε : ℝ, 0 < ε → |g ε - L| ≤ c₁ * ε + c₂ * ε ^ 2 + c₃ * ε ^ 3 + c₄ * ε ^ 4) :
    Tendsto g (nhdsWithin 0 (Ioi 0)) (nhds L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := tendsto_const_nhds
  have hpoly : Tendsto (fun ε : ℝ ↦ c₁ * ε + c₂ * ε ^ 2 + c₃ * ε ^ 3 + c₄ * ε ^ 4)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun ε : ℝ ↦ c₁ * ε + c₂ * ε ^ 2 + c₃ * ε ^ 3 + c₄ * ε ^ 4) := by
      fun_prop
    have heval : c₁ * (0 : ℝ) + c₂ * 0 ^ 2 + c₃ * 0 ^ 3 + c₄ * 0 ^ 4 = 0 := by ring
    simpa only [heval] using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 hpoly
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simpa only [Real.norm_eq_abs] using hbound ε hε

/-- Quantitative pointwise $\varepsilon^{-2}$ backward generator rate for the shifted jump family
$\mathcal{M}_\varepsilon(z) = \mathcal{M}_0(z - \alpha \varepsilon)$ at fixed $w \in \mathbb{R}$
(requiring only bounded third derivative $|\varphi^{(3)}| \le C_3$, with $\varepsilon$-independent
constants). -/
theorem abs_inv_sq_mul_backward_shifted_sub_kolmogorovBackwardGen_le
    {M₀ φ : ℝ → ℝ} {α β ε C₃ : ℝ}
    (hM₀_nonneg : ∀ z, 0 ≤ M₀ z) (hM₀_int : Integrable M₀) (hM₀_mass : ∫ z, M₀ z = 1)
    (hM₀3 : Integrable (fun z ↦ |z| ^ 3 * M₀ z))
    (hM₀_mean : ∫ z, z * M₀ z = 0) (hM₀_var : ∫ z, z ^ 2 * M₀ z = β)
    (hε : 0 < ε) (hφ : ContDiff ℝ 3 φ) (hC₃ : ∀ x, |iteratedDeriv 3 φ x| ≤ C₃) (w : ℝ) :
    |(ε ^ 2)⁻¹ * ((∫ v, φ v * rescaledTranslationKernel (fun z ↦ M₀ (z - α * ε)) ε v w) - φ w) -
        kolmogorovBackwardGen α β φ w| ≤
      (|iteratedDeriv 2 φ w| / 2) * α ^ 2 * ε ^ 2 +
        (C₃ / 6) * ε * ((∫ u, |u| ^ 3 * M₀ u) + 3 * |α| * β * ε +
          3 * α ^ 2 * Real.sqrt β * ε ^ 2 + |α| ^ 3 * ε ^ 3) := by
  have hbase := abs_integral_mul_rescaledTranslationKernel_sub_kolmogorovBackwardGen_le
    (fun z ↦ hM₀_nonneg (z - α * ε))
    (integrable_shifted_density hM₀_int (α * ε))
    (integral_shifted_density_eq_one hM₀_mass (α * ε))
    (integrable_abs_cube_shifted_density hM₀_nonneg hM₀_int hM₀3 (α * ε))
    (integral_mul_shifted_density_eq hM₀_nonneg hM₀_int hM₀_mass hM₀3 hM₀_mean (α * ε))
    (integral_centered_sq_shifted_density_eq hM₀_var (α * ε))
    hε hφ hC₃ w
  have hm3 := integral_abs_pow_three_le_centeredAbsMoment3
    (fun z ↦ hM₀_nonneg (z - α * ε))
    (integrable_shifted_density hM₀_int (α * ε))
    (integral_shifted_density_eq_one hM₀_mass (α * ε))
    (integrable_abs_cube_shifted_density hM₀_nonneg hM₀_int hM₀3 (α * ε))
    hε (integral_centered_sq_shifted_density_eq hM₀_var (α * ε))
  rw [centeredAbsMoment3_shifted_density_eq] at hm3
  have hC₃_nn : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
  have hmul := mul_le_mul_of_nonneg_left hm3 (show 0 ≤ (C₃ / 6) * ε ^ 3 by positivity)
  exact abs_inv_sq_mul_sub_le_of_remainder hε (by linarith)

/-- Quantitative pointwise $\varepsilon^{-2}$ forward Fokker–Planck rate for the shifted jump family
$\mathcal{M}_\varepsilon(z) = \mathcal{M}_0(z - \alpha \varepsilon)$ at fixed $v \in \mathbb{R}$
(requiring only bounded third derivative $|f^{(3)}| \le C_3$, with $\varepsilon$-independent
constants). -/
theorem abs_inv_sq_mul_markovDensityOp_shifted_sub_fokkerPlanckSpatialOp_le
    {M₀ f : ℝ → ℝ} {α β ε C₃ : ℝ}
    (hM₀_nonneg : ∀ z, 0 ≤ M₀ z) (hM₀_int : Integrable M₀) (hM₀_mass : ∫ z, M₀ z = 1)
    (hM₀3 : Integrable (fun z ↦ |z| ^ 3 * M₀ z))
    (hM₀_mean : ∫ z, z * M₀ z = 0) (hM₀_var : ∫ z, z ^ 2 * M₀ z = β)
    (hε : 0 < ε) (hf : ContDiff ℝ 3 f) (hC₃ : ∀ x, |iteratedDeriv 3 f x| ≤ C₃) (v : ℝ) :
    |(ε ^ 2)⁻¹ *
          (markovDensityOp volume
            (rescaledTranslationKernel (fun z ↦ M₀ (z - α * ε)) ε) f v - f v) -
        fokkerPlanckSpatialOp α β f v| ≤
      (|iteratedDeriv 2 f v| / 2) * α ^ 2 * ε ^ 2 +
        (C₃ / 6) * ε * ((∫ u, |u| ^ 3 * M₀ u) + 3 * |α| * β * ε +
          3 * α ^ 2 * Real.sqrt β * ε ^ 2 + |α| ^ 3 * ε ^ 3) := by
  have hbase := abs_markovDensityOp_rescaledTranslationKernel_sub_fokkerPlanckSpatialOp_le
    (fun z ↦ hM₀_nonneg (z - α * ε))
    (integrable_shifted_density hM₀_int (α * ε))
    (integral_shifted_density_eq_one hM₀_mass (α * ε))
    (integrable_abs_cube_shifted_density hM₀_nonneg hM₀_int hM₀3 (α * ε))
    (integral_mul_shifted_density_eq hM₀_nonneg hM₀_int hM₀_mass hM₀3 hM₀_mean (α * ε))
    (integral_centered_sq_shifted_density_eq hM₀_var (α * ε))
    hε hf hC₃ v
  have hm3 := integral_abs_pow_three_le_centeredAbsMoment3
    (fun z ↦ hM₀_nonneg (z - α * ε))
    (integrable_shifted_density hM₀_int (α * ε))
    (integral_shifted_density_eq_one hM₀_mass (α * ε))
    (integrable_abs_cube_shifted_density hM₀_nonneg hM₀_int hM₀3 (α * ε))
    hε (integral_centered_sq_shifted_density_eq hM₀_var (α * ε))
  rw [centeredAbsMoment3_shifted_density_eq] at hm3
  have hC₃_nn : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
  have hmul := mul_le_mul_of_nonneg_left hm3 (show 0 ≤ (C₃ / 6) * ε ^ 3 by positivity)
  exact abs_inv_sq_mul_sub_le_of_remainder hε (by linarith)

/-- **Diffusive backward generator limit as $\varepsilon \to 0^+$**:
for any centered unit density $\mathcal{M}_0 \ge 0$ with variance $\beta$ and finite third absolute
moment, and any $C^3(\mathbb{R})$ observable $\varphi$ with bounded third derivative
$|\varphi^{(3)}| \le C_3$,
$\lim_{\varepsilon \to 0^+} \frac{1}{\varepsilon^2}\!\left(
  \int_{\mathbb{R}} \varphi(v) K_{\mathcal{M}_\varepsilon, \varepsilon}(v, w)\,\mathrm{d}v
  - \varphi(w)\right) = (\mathcal{L}^*_{\alpha, \beta} \varphi)(w)$
where $\mathcal{M}_\varepsilon(z) = \mathcal{M}_0(z - \alpha \varepsilon)$. -/
theorem tendsto_kolmogorovBackwardGen_of_shifted_density
    {M₀ φ : ℝ → ℝ} {α β C₃ : ℝ}
    (hM₀_nonneg : ∀ z, 0 ≤ M₀ z) (hM₀_int : Integrable M₀) (hM₀_mass : ∫ z, M₀ z = 1)
    (hM₀3 : Integrable (fun z ↦ |z| ^ 3 * M₀ z))
    (hM₀_mean : ∫ z, z * M₀ z = 0) (hM₀_var : ∫ z, z ^ 2 * M₀ z = β)
    (hφ : ContDiff ℝ 3 φ) (hC₃ : ∀ x, |iteratedDeriv 3 φ x| ≤ C₃) (w : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ (ε ^ 2)⁻¹ *
        ((∫ v, φ v * rescaledTranslationKernel (fun z ↦ M₀ (z - α * ε)) ε v w) - φ w))
      (nhdsWithin 0 (Ioi 0))
      (nhds (kolmogorovBackwardGen α β φ w)) := by
  let μ₃ : ℝ := ∫ u, |u| ^ 3 * M₀ u
  refine tendsto_zero_of_abs_le_quartic
    (c₁ := (C₃ / 6) * μ₃)
    (c₂ := (|iteratedDeriv 2 φ w| / 2) * α ^ 2 + (C₃ / 6) * (3 * |α| * β))
    (c₃ := (C₃ / 6) * (3 * α ^ 2 * Real.sqrt β))
    (c₄ := (C₃ / 6) * |α| ^ 3)
    fun ε hε ↦ ?_
  have h := abs_inv_sq_mul_backward_shifted_sub_kolmogorovBackwardGen_le (α := α)
    hM₀_nonneg hM₀_int hM₀_mass hM₀3 hM₀_mean hM₀_var hε hφ hC₃ w
  dsimp only [μ₃]
  linarith

/-- **Diffusive Fokker–Planck limit as $\varepsilon \to 0^+$**:
for any centered unit density $\mathcal{M}_0 \ge 0$ with variance $\beta$ and finite third absolute
moment, and any $C^3(\mathbb{R})$ function $f$ with bounded third derivative $|f^{(3)}| \le C_3$,
$\lim_{\varepsilon \to 0^+} \frac{1}{\varepsilon^2}\!\left(
  (\mathcal{T}_{\mathrm{Leb}, K_{\mathcal{M}_\varepsilon, \varepsilon}} f)(v) - f(v)\right)
  = (\mathcal{L}_{\alpha, \beta} f)(v)$
where $\mathcal{M}_\varepsilon(z) = \mathcal{M}_0(z - \alpha \varepsilon)$. -/
theorem tendsto_fokkerPlanckSpatialOp_of_shifted_density
    {M₀ f : ℝ → ℝ} {α β C₃ : ℝ}
    (hM₀_nonneg : ∀ z, 0 ≤ M₀ z) (hM₀_int : Integrable M₀) (hM₀_mass : ∫ z, M₀ z = 1)
    (hM₀3 : Integrable (fun z ↦ |z| ^ 3 * M₀ z))
    (hM₀_mean : ∫ z, z * M₀ z = 0) (hM₀_var : ∫ z, z ^ 2 * M₀ z = β)
    (hf : ContDiff ℝ 3 f) (hC₃ : ∀ x, |iteratedDeriv 3 f x| ≤ C₃) (v : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ (ε ^ 2)⁻¹ *
        (markovDensityOp volume
          (rescaledTranslationKernel (fun z ↦ M₀ (z - α * ε)) ε) f v - f v))
      (nhdsWithin 0 (Ioi 0))
      (nhds (fokkerPlanckSpatialOp α β f v)) := by
  let μ₃ : ℝ := ∫ u, |u| ^ 3 * M₀ u
  refine tendsto_zero_of_abs_le_quartic
    (c₁ := (C₃ / 6) * μ₃)
    (c₂ := (|iteratedDeriv 2 f v| / 2) * α ^ 2 + (C₃ / 6) * (3 * |α| * β))
    (c₃ := (C₃ / 6) * (3 * α ^ 2 * Real.sqrt β))
    (c₄ := (C₃ / 6) * |α| ^ 3)
    fun ε hε ↦ ?_
  have h := abs_inv_sq_mul_markovDensityOp_shifted_sub_fokkerPlanckSpatialOp_le (α := α)
    hM₀_nonneg hM₀_int hM₀_mass hM₀3 hM₀_mean hM₀_var hε hf hC₃ v
  dsimp only [μ₃]
  linarith

end DiffusiveLimit

end ProbabilityTheory
