module

public import PaperLib.Probability.MetricGraphSkewDiffusion.SkewHeatKernel.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Kolmogorov Backward Heat Equations and Vertex Transmission Laws

Raywise $C^\infty$ smoothness, Kolmogorov backward heat PDEs, outward $p$-weighted Kirchhoff vertex
laws, and two-sided skew Brownian transmission at the junction for `walshSpiderSemigroup` and
`skewBrownianSemigroup`.

## Main declarations

- `ProbabilityTheory.hasDerivAt_heatKernel1D_spatial`,
  `ProbabilityTheory.hasDerivAt_deriv_heatKernel1D_spatial`,
  `ProbabilityTheory.hasDerivAt_heatKernel1D_time`,
  `ProbabilityTheory.heatKernel1D_heat_eq`, `ProbabilityTheory.walshSpiderDensity_heat_eq`
- `ProbabilityTheory.contDiffOn_walshSpiderSemigroup_rayMap`,
  `ProbabilityTheory.walshSpiderSemigroup_heat_eq_within`,
  `ProbabilityTheory.walshSpiderSemigroup_heat_eq`,
  `ProbabilityTheory.walshSpiderSemigroup_kirchhoff_zero`,
  `ProbabilityTheory.skewBrownianSemigroup_transmission_zero`
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter PaperLib.ProbabilityTheory Set Real Polynomial
open scoped Topology ContDiff

/-- First spatial derivative $\partial_z \phi_t(z) = -(z / t)\,\phi_t(z)$ for $t > 0$. -/
lemma hasDerivAt_heatKernel1D_spatial {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (heatKernel1D t) (-(z / t) * heatKernel1D t z) z := by
  have hd : HasDerivAt (fun u ↦ (√(2 * π * t))⁻¹ * rexp (-u ^ 2 / (2 * t)))
      ((√(2 * π * t))⁻¹ * (rexp (-z ^ 2 / (2 * t)) * (-(2 * z) / (2 * t)))) z :=
    ((by simpa using ((hasDerivAt_pow 2 z).neg).div_const (2 * t) :
      HasDerivAt (fun u ↦ -u ^ 2 / (2 * t)) _ z).exp).const_mul _
  rw [← funext (heatKernel1D_of_pos ht)] at hd
  exact hd.congr_deriv (by rw [heatKernel1D_of_pos ht z]; field_simp)

/-- Second spatial derivative $\partial_z^2 \phi_t(z) = ((z^2 - t) / t^2)\,\phi_t(z)$ for
$t > 0$. -/
lemma hasDerivAt_deriv_heatKernel1D_spatial {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (deriv (heatKernel1D t)) (((z ^ 2 - t) / t ^ 2) * heatKernel1D t z) z := by
  rw [show deriv (heatKernel1D t) = fun u ↦ (-t⁻¹ * u) * heatKernel1D t u from funext fun u ↦ by
    rw [(hasDerivAt_heatKernel1D_spatial ht u).deriv]; ring]
  exact ((by simpa using (hasDerivAt_id z).const_mul (-t⁻¹) :
    HasDerivAt (fun u ↦ -t⁻¹ * u) (-t⁻¹) z).mul
    (hasDerivAt_heatKernel1D_spatial ht z)).congr_deriv (by field_simp; ring)

/-- Time derivative $\partial_t \phi_t(z) = \frac{1}{2}((z^2 - t) / t^2)\,\phi_t(z)$ for
$t > 0$. -/
lemma hasDerivAt_heatKernel1D_time {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun τ ↦ heatKernel1D τ z)
      ((1 / 2) * (((z ^ 2 - t) / t ^ 2) * heatKernel1D t z)) t := by
  have h2t : 0 < 2 * π * t := by positivity
  have hd1 := (by simpa using HasDerivAt.sqrt ((hasDerivAt_id t).const_mul (2 * π)) h2t.ne' :
    HasDerivAt (fun τ ↦ √(2 * π * τ)) ((2 * π) / (2 * √(2 * π * t))) t).inv (by positivity)
  have hd2 := (((hasDerivAt_inv ht.ne').const_mul (-z ^ 2)).div_const 2).exp
  refine ((hd1.mul hd2).congr_deriv ?_).congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    simp only [Pi.mul_apply, Pi.inv_apply, heatKernel1D_of_pos hτ z]; congr 2; ring)
  rw [heatKernel1D_of_pos ht z, show -z ^ 2 / (2 * t) = -z ^ 2 * t⁻¹ / 2 by ring]
  change -(2 * π / (2 * √(2 * π * t))) / √(2 * π * t) ^ 2 * rexp (-z ^ 2 * t⁻¹ / 2) +
      (√(2 * π * t))⁻¹ * (rexp (-z ^ 2 * t⁻¹ / 2) * (-z ^ 2 * -(t ^ 2)⁻¹ / 2)) = _
  rw [sq_sqrt h2t.le]; field_simp; ring

/-- One-dimensional heat equation $\partial_t \phi_t(z) = \frac{1}{2}\,\partial_z^2 \phi_t(z)$. -/
theorem heatKernel1D_heat_eq {t : ℝ} (ht : 0 < t) (z : ℝ) :
    deriv (fun τ ↦ heatKernel1D τ z) t = (1 / 2) * deriv (deriv (heatKernel1D t)) z := by
  rw [(hasDerivAt_heatKernel1D_time ht z).deriv, (hasDerivAt_deriv_heatKernel1D_spatial ht z).deriv]

private lemma hasDerivAt_shift_heatKernel1D {t : ℝ} (ht : 0 < t) (c s r : ℝ) :
    HasDerivAt (fun x ↦ heatKernel1D t (x + c * s))
      (-(r + c * s) / t * heatKernel1D t (r + c * s)) r := by
  have hc := (hasDerivAt_heatKernel1D_spatial ht (r + c * s)).comp r
    ((hasDerivAt_id r).add_const (c * s))
  exact hc.congr_deriv (by ring)

private lemma hasDerivAt_deriv_shift_heatKernel1D {t : ℝ} (ht : 0 < t) (c s r : ℝ) :
    HasDerivAt (deriv fun x ↦ heatKernel1D t (x + c * s))
      ((((r + c * s) ^ 2 - t) / t ^ 2) * heatKernel1D t (r + c * s)) r := by
  rw [show (deriv fun x ↦ heatKernel1D t (x + c * s)) = fun x ↦ deriv (heatKernel1D t) (x + c * s)
    from funext fun x ↦ by
      rw [(hasDerivAt_shift_heatKernel1D ht c s x).deriv,
        (hasDerivAt_heatKernel1D_spatial ht (x + c * s)).deriv]; ring]
  have hc := (hasDerivAt_deriv_heatKernel1D_spatial ht (r + c * s)).comp r
    ((hasDerivAt_id r).add_const (c * s))
  exact hc.congr_deriv (by ring)

/-- Kolmogorov backward heat equation for `walshSpiderDensity` ($t > 0$). -/
theorem walshSpiderDensity_heat_eq {ι' : Type*} (p : ι' → ℝ) {t : ℝ} (ht : 0 < t)
    (i : ι') (r : ℝ) (j : ι') (s : ℝ) :
    deriv (fun τ ↦ walshSpiderDensity p τ i r j s) t =
      (1 / 2) * deriv (deriv (fun x ↦ walshSpiderDensity p t i x j s)) r := by
  classical
  have hlin : ∀ a b : ℝ,
      deriv (fun τ ↦ a * heatKernel1D τ (r + -1 * s) + b * heatKernel1D τ (r + 1 * s)) t =
        (1 / 2) * deriv (deriv fun x ↦
          a * heatKernel1D t (x + -1 * s) + b * heatKernel1D t (x + 1 * s)) r := fun a b ↦ by
    have hdt := ((hasDerivAt_heatKernel1D_time ht (r + -1 * s)).const_mul a).add
      ((hasDerivAt_heatKernel1D_time ht (r + 1 * s)).const_mul b)
    have hdx1 : (deriv fun y ↦ a * heatKernel1D t (y + -1 * s) + b * heatKernel1D t (y + 1 * s)) =
        fun x ↦ a * deriv (fun y ↦ heatKernel1D t (y + -1 * s)) x +
          b * deriv (fun y ↦ heatKernel1D t (y + 1 * s)) x := funext fun x ↦ by
      have h1 := hasDerivAt_shift_heatKernel1D ht (-1) s x
      have h2 := hasDerivAt_shift_heatKernel1D ht 1 s x
      exact (((h1.const_mul a).add (h2.const_mul b)).deriv).trans (by rw [h1.deriv, h2.deriv])
    have hdx2 := ((hasDerivAt_deriv_shift_heatKernel1D ht (-1) s r).const_mul a).add
      ((hasDerivAt_deriv_shift_heatKernel1D ht 1 s r).const_mul b)
    change deriv ((fun τ ↦ a * heatKernel1D τ (r + -1 * s)) +
      fun τ ↦ b * heatKernel1D τ (r + 1 * s)) t = _
    rw [hdt.deriv, hdx1]
    change _ = (1 / 2) * deriv ((fun x ↦ a * deriv (fun y ↦ heatKernel1D t (y + -1 * s)) x) +
      fun x ↦ b * deriv (fun y ↦ heatKernel1D t (y + 1 * s)) x) r
    rw [hdx2.deriv]; ring
  rw [show (fun τ ↦ walshSpiderDensity p τ i r j s) = fun τ ↦
      (if i = j then 1 else 0) * heatKernel1D τ (r + -1 * s) +
        (2 * p j - if i = j then 1 else 0) * heatKernel1D τ (r + 1 * s) from funext fun τ ↦ by
      rw [walshSpiderDensity_def, dirichletHalfLineKernel_def]; split_ifs <;> ring_nf,
    show (fun x ↦ walshSpiderDensity p t i x j s) = fun x ↦
      (if i = j then 1 else 0) * heatKernel1D t (x + -1 * s) +
        (2 * p j - if i = j then 1 else 0) * heatKernel1D t (x + 1 * s) from funext fun x ↦ by
      rw [walshSpiderDensity_def, dirichletHalfLineKernel_def]; split_ifs <;> ring_nf]
  exact hlin _ _

private lemma poly_mul_exp_le (P : ℝ[X]) {t : ℝ} (ht : 0 < t) :
    ∃ C ≥ 0, ∀ w : ℝ, |P.eval w| * rexp (-w ^ 2 / (4 * t)) ≤ C := by
  have hpow : ∀ (k : ℕ) (w : ℝ),
      |w| ^ k * rexp (-w ^ 2 / (4 * t)) ≤ (k.factorial : ℝ) * (1 + 4 * t) ^ k := fun k w ↦ by
    by_cases hw : |w| ≤ 1
    · have hf : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
      have hp : (1 : ℝ) ≤ (1 + 4 * t) ^ k := one_le_pow₀ (by linarith)
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg w) hw)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg w))
          (by positivity))) (Real.exp_pos _).le zero_le_one).trans (by nlinarith)
    · push Not at hw
      have hw2 : |w| ^ k ≤ (w ^ 2) ^ k := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) k
      have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      have h2 := (div_le_iff₀ hfac).mp
        (Real.pow_div_factorial_le_exp (w ^ 2 / (4 * t)) (by positivity) k)
      have hmul : (w ^ 2) ^ k * rexp (-w ^ 2 / (4 * t)) ≤ (k.factorial : ℝ) * (4 * t) ^ k := calc
        (w ^ 2) ^ k * rexp (-w ^ 2 / (4 * t))
          = (4 * t) ^ k * (w ^ 2 / (4 * t)) ^ k * rexp (-w ^ 2 / (4 * t)) := by
            rw [div_pow]; field_simp
        _ ≤ (4 * t) ^ k * ((k.factorial : ℝ) * rexp (w ^ 2 / (4 * t))) *
              rexp (-w ^ 2 / (4 * t)) := by
            rw [mul_comm (k.factorial : ℝ)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity))
              (Real.exp_pos _).le
        _ = (k.factorial : ℝ) * (4 * t) ^ k := by
            rw [show (4 * t) ^ k * ((k.factorial : ℝ) * rexp (w ^ 2 / (4 * t))) *
                rexp (-w ^ 2 / (4 * t)) = (k.factorial : ℝ) * (4 * t) ^ k *
                (rexp (w ^ 2 / (4 * t)) * rexp (-w ^ 2 / (4 * t))) by ring, ← Real.exp_add,
              show w ^ 2 / (4 * t) + -w ^ 2 / (4 * t) = 0 by ring, Real.exp_zero, mul_one]
      exact (mul_le_mul_of_nonneg_right hw2 (by positivity)).trans
        (hmul.trans (by gcongr; linarith))
  refine ⟨∑ i ∈ P.support, |P.coeff i| * ((i.factorial : ℝ) * (1 + 4 * t) ^ i),
    Finset.sum_nonneg fun _ _ ↦ by positivity, fun w ↦ ?_⟩
  rw [Polynomial.eval_eq_sum]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans ?_
  rw [Finset.sum_mul]; exact Finset.sum_le_sum fun e _ ↦ by
    rw [abs_mul, abs_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpow e w) (abs_nonneg _)

private lemma integrable_gaussian_shift {t c : ℝ} (ht : 0 < t) (hc : c ≠ 0) (r₀ : ℝ) :
    Integrable (fun u : ℝ ↦ rexp (-(r₀ + c * u) ^ 2 / (8 * t))) volume :=
  ((integrable_exp_neg_mul_sq (by positivity : 0 < c ^ 2 / (8 * t))).comp_add_left (r₀ / c)).congr
    (ae_of_all _ fun u ↦ by dsimp only [Function.comp_apply]; congr 1; field_simp)

private lemma hasDerivAt_poly_gaussian_integral (P : ℝ[X]) {t c M : ℝ} (ht : 0 < t)
    (hc : c ≠ 0) {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_bdd : ∀ u ∈ Ioi (0 : ℝ), |g u| ≤ M) (r₀ : ℝ) :
    let Q : ℝ[X] := Polynomial.derivative P - Polynomial.C (1 / t) * Polynomial.X * P
    HasDerivAt
      (fun r ↦ ∫ u in Ioi (0 : ℝ), P.eval (r + c * u) * rexp (-(r + c * u) ^ 2 / (2 * t)) * g u)
      (∫ u in Ioi (0 : ℝ), Q.eval (r₀ + c * u) * rexp (-(r₀ + c * u) ^ 2 / (2 * t)) * g u) r₀ := by
  intro Q; obtain ⟨CP, hCP0, hCP⟩ := poly_mul_exp_le P ht
  obtain ⟨CQ, hCQ0, hCQ⟩ := poly_mul_exp_le Q ht; let M' := max M 0
  have hg_ae : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), |g u| ≤ M' :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ (hg_bdd u hu).trans (le_max_left M 0)
  have hdom : ∀ (R : ℝ[X]) {CR : ℝ}, 0 ≤ CR →
      (∀ w, |R.eval w| * rexp (-w ^ 2 / (4 * t)) ≤ CR) → ∀ r ∈ Metric.ball r₀ 1, ∀ u, |g u| ≤ M' →
        ‖R.eval (r + c * u) * rexp (-(r + c * u) ^ 2 / (2 * t)) * g u‖ ≤
          (CR * M' * rexp (1 / (4 * t))) * rexp (-(r₀ + c * u) ^ 2 / (8 * t)) :=
    fun R {CR} hCR0 hCR r hr u hu ↦ by
      have hd : |r - r₀| < 1 := by simpa [Real.dist_eq] using hr
      have hsq : (r₀ + c * u) ^ 2 ≤ 2 * (r + c * u) ^ 2 + 2 := by
        rw [show r₀ + c * u = (r + c * u) - (r - r₀) by ring]
        nlinarith [sq_nonneg ((r + c * u) + (r - r₀)), abs_lt.mp hd]
      have hsh : rexp (-(r + c * u) ^ 2 / (4 * t)) ≤
          rexp (1 / (4 * t)) * rexp (-(r₀ + c * u) ^ 2 / (8 * t)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        calc -(r + c * u) ^ 2 / (4 * t) = (-2 * (r + c * u) ^ 2) / (8 * t) := by ring
          _ ≤ (2 - (r₀ + c * u) ^ 2) / (8 * t) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = 1 / (4 * t) + -(r₀ + c * u) ^ 2 / (8 * t) := by ring
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        show -(r + c * u) ^ 2 / (2 * t) =
          -(r + c * u) ^ 2 / (4 * t) + -(r + c * u) ^ 2 / (4 * t) by ring, Real.exp_add,
        show |R.eval (r + c * u)| * (rexp (-(r + c * u) ^ 2 / (4 * t)) *
          rexp (-(r + c * u) ^ 2 / (4 * t))) * |g u| =
          (|R.eval (r + c * u)| * rexp (-(r + c * u) ^ 2 / (4 * t))) * |g u| *
            rexp (-(r + c * u) ^ 2 / (4 * t)) by ring]
      exact (mul_le_mul (mul_le_mul (hCR _) hu (abs_nonneg _) hCR0) hsh (Real.exp_pos _).le
        (mul_nonneg hCR0 (le_max_right M 0))).trans_eq (by ring)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r u ↦ P.eval (r + c * u) * rexp (-(r + c * u) ^ 2 / (2 * t)) * g u)
    (F' := fun r u ↦ Q.eval (r + c * u) * rexp (-(r + c * u) ^ 2 / (2 * t)) * g u)
    (Metric.ball_mem_nhds r₀ zero_lt_one)
    (Eventually.of_forall fun r ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul hg_meas)
    ((((integrable_gaussian_shift ht hc r₀).const_mul _).integrableOn).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg_meas)
      (hg_ae.mono fun u hu ↦ hdom P hCP0 hCP r₀ (Metric.mem_ball_self zero_lt_one) u hu))
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg_meas)
    (hg_ae.mono fun u hu r hr ↦ hdom Q hCQ0 hCQ r hr u hu)
    (((integrable_gaussian_shift ht hc r₀).const_mul _).integrableOn)
    (ae_of_all _ fun u r _ ↦ ?_)).2
  have hd_aff : HasDerivAt (fun x ↦ x + c * u) 1 r := (hasDerivAt_id r).add_const (c * u)
  have hd_P : HasDerivAt (fun x ↦ P.eval (x + c * u))
      ((Polynomial.derivative P).eval (r + c * u)) r := by
    have hc_p := (P.hasDerivAt (r + c * u)).comp r hd_aff
    exact hc_p.congr_deriv (mul_one _)
  have hd_exp : HasDerivAt (fun x ↦ rexp (-(x + c * u) ^ 2 / (2 * t)))
      (rexp (-(r + c * u) ^ 2 / (2 * t)) * (-(2 * (r + c * u)) / (2 * t))) r :=
    (by simpa using (((hd_aff.pow 2).neg).div_const (2 * t)) :
      HasDerivAt (fun x ↦ -(x + c * u) ^ 2 / (2 * t)) _ r).exp
  refine ((hd_P.mul hd_exp).mul_const (g u)).congr_deriv ?_
  simp only [Q, eval_sub, eval_mul, eval_C, eval_X]; field_simp; ring

private lemma contDiff_nat_poly_gaussian_integral {t c M : ℝ} (ht : 0 < t) (hc : c ≠ 0)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_bdd : ∀ u ∈ Ioi (0 : ℝ), |g u| ≤ M) :
    ∀ (m : ℕ) (P : ℝ[X]), ContDiff ℝ m (fun r ↦ ∫ u in Ioi (0 : ℝ),
      P.eval (r + c * u) * rexp (-(r + c * u) ^ 2 / (2 * t)) * g u)
  | 0, P => contDiff_zero.mpr <| Differentiable.continuous fun r ↦
      (hasDerivAt_poly_gaussian_integral P ht hc hg_meas hg_bdd r).differentiableAt
  | m + 1, P => by
      have hd := fun r ↦ hasDerivAt_poly_gaussian_integral P ht hc hg_meas hg_bdd r
      refine (contDiff_succ_iff_deriv (n := (m : ℕ∞))).mpr
        ⟨fun r ↦ (hd r).differentiableAt, by simp, ?_⟩
      rw [funext fun r ↦ (hd r).deriv]
      exact contDiff_nat_poly_gaussian_integral ht hc hg_meas hg_bdd m _

private lemma contDiff_infty_gaussian_shift {t c M : ℝ} (ht : 0 < t) (hc : c ≠ 0)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_bdd : ∀ u ∈ Ioi (0 : ℝ), |g u| ≤ M) :
    ContDiff ℝ ∞ (fun r ↦ ∫ u in Ioi (0 : ℝ), heatKernel1D t (r + c * u) * g u) := by
  rw [show (fun r ↦ ∫ u in Ioi (0 : ℝ), heatKernel1D t (r + c * u) * g u) =
      fun r ↦ (√(2 * π * t))⁻¹ * ∫ u in Ioi (0 : ℝ),
        (1 : ℝ[X]).eval (r + c * u) * rexp (-(r + c * u) ^ 2 / (2 * t)) * g u from funext fun r ↦ by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      simp only [heatKernel1D_of_pos ht, eval_one]; ring]
  exact contDiff_const.mul (contDiff_infty.mpr fun m ↦
    contDiff_nat_poly_gaussian_integral ht hc hg_meas hg_bdd m 1)

private lemma hasDerivAt_spatial_gaussian_shift {t c M : ℝ} (ht : 0 < t) (hc : c ≠ 0)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_bdd : ∀ u ∈ Ioi (0 : ℝ), |g u| ≤ M) (r : ℝ) :
    HasDerivAt (fun x ↦ ∫ u in Ioi (0 : ℝ), heatKernel1D t (x + c * u) * g u)
      (∫ u in Ioi (0 : ℝ), (-(r + c * u) / t) * heatKernel1D t (r + c * u) * g u) r := by
  rw [show (fun x ↦ ∫ u in Ioi (0 : ℝ), heatKernel1D t (x + c * u) * g u) =
      fun x ↦ (√(2 * π * t))⁻¹ * ∫ u in Ioi (0 : ℝ),
        (1 : ℝ[X]).eval (x + c * u) * rexp (-(x + c * u) ^ 2 / (2 * t)) * g u from funext fun x ↦ by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      simp only [heatKernel1D_of_pos ht, eval_one]; ring]
  refine ((hasDerivAt_poly_gaussian_integral 1 ht hc hg_meas hg_bdd r).const_mul
    (√(2 * π * t))⁻¹).congr_deriv ?_
  rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
    simp only [derivative_one, zero_sub, mul_one, eval_neg, eval_mul, eval_C, eval_X,
      heatKernel1D_of_pos ht]; ring

private lemma hasDerivAt_second_spatial_gaussian_shift {t c M : ℝ} (ht : 0 < t) (hc : c ≠ 0)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_bdd : ∀ u ∈ Ioi (0 : ℝ), |g u| ≤ M) (r : ℝ) :
    HasDerivAt (deriv fun x ↦ ∫ u in Ioi (0 : ℝ), heatKernel1D t (x + c * u) * g u)
      (∫ u in Ioi (0 : ℝ), (((r + c * u) ^ 2 - t) / t ^ 2) *
        heatKernel1D t (r + c * u) * g u) r := by
  let P₁ : ℝ[X] := -Polynomial.C (1 / t) * Polynomial.X
  rw [show (deriv fun x ↦ ∫ u in Ioi (0 : ℝ), heatKernel1D t (x + c * u) * g u) =
      fun x ↦ (√(2 * π * t))⁻¹ * ∫ u in Ioi (0 : ℝ),
        P₁.eval (x + c * u) * rexp (-(x + c * u) ^ 2 / (2 * t)) * g u from funext fun x ↦ by
    rw [(hasDerivAt_spatial_gaussian_shift ht hc hg_meas hg_bdd x).deriv, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      simp only [P₁, eval_mul, eval_neg, eval_C, eval_X, heatKernel1D_of_pos ht]; ring]
  refine ((hasDerivAt_poly_gaussian_integral P₁ ht hc hg_meas hg_bdd r).const_mul
    (√(2 * π * t))⁻¹).congr_deriv ?_
  rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
    simp only [P₁, derivative_mul, derivative_neg, derivative_C, neg_zero, zero_mul, derivative_X,
      mul_one, zero_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, heatKernel1D_of_pos ht]
    field_simp; ring

private lemma integrableOn_heatKernel1D_shift_obs {t c M : ℝ} (ht : 0 < t) (hc : c ≠ 0) (r : ℝ)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_bdd : ∀ s ∈ Ioi (0 : ℝ), |g s| ≤ M) :
    IntegrableOn (fun s ↦ heatKernel1D t (r + c * s) * g s) (Ioi 0) := by
  let M' := max M 0
  refine (((integrable_gaussian_shift ht hc r).const_mul
    ((√(2 * π * t))⁻¹ * M')).integrableOn).mono'
    (((measurable_heatKernel1D t).comp (by fun_prop)).aestronglyMeasurable.mul hg_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel1D_nonneg _ _), heatKernel1D_of_pos ht]
  have hexp : rexp (-(r + c * s) ^ 2 / (2 * t)) ≤ rexp (-(r + c * s) ^ 2 / (8 * t)) :=
    Real.exp_le_exp.mpr (by
      rw [show -(r + c * s) ^ 2 / (2 * t) = (-4 * (r + c * s) ^ 2) / (8 * t) by ring]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (r + c * s)]) (by positivity))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
    ((hg_bdd s hs).trans (le_max_left M 0)) (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma hasDerivAt_time_gaussian_shift {t c M : ℝ} (ht : 0 < t) (hc : c ≠ 0)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_bdd : ∀ u ∈ Ioi (0 : ℝ), |g u| ≤ M) (r : ℝ) :
    HasDerivAt (fun τ ↦ ∫ u in Ioi (0 : ℝ), heatKernel1D τ (r + c * u) * g u)
      (∫ u in Ioi (0 : ℝ), (1 / 2) * (((r + c * u) ^ 2 - t) / t ^ 2) *
        heatKernel1D t (r + c * u) * g u) t := by
  have hs_mem : Ioo (t / 2) (2 * t) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  let P2 : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C (2 * t)
  obtain ⟨C2, hC20, hC2⟩ := poly_mul_exp_le P2 (show 0 < 2 * t by positivity)
  let M' := max M 0; have hM' : 0 ≤ M' := le_max_right M 0
  have hg_ae : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), |g u| ≤ M' :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ (hg_bdd u hu).trans (le_max_left M 0)
  let K_const := (2 / t ^ 2) * (√(π * t))⁻¹ * C2 * M'
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ u ↦ heatKernel1D τ (r + c * u) * g u)
    (F' := fun τ u ↦ (1 / 2) * (((r + c * u) ^ 2 - τ) / τ ^ 2) * heatKernel1D τ (r + c * u) * g u)
    hs_mem (by filter_upwards [hs_mem] with τ _; exact
      (((measurable_heatKernel1D τ).comp (by fun_prop)).aestronglyMeasurable.mul hg_meas))
    (integrableOn_heatKernel1D_shift_obs ht hc r hg_meas hg_bdd)
    (((Continuous.aestronglyMeasurable (by fun_prop :
        Continuous fun u : ℝ ↦ (1 / 2) * (((r + c * u) ^ 2 - t) / t ^ 2))).mul
      (((measurable_heatKernel1D t).comp (by fun_prop)).aestronglyMeasurable)).mul hg_meas)
    ?_ (((integrable_gaussian_shift ht hc r).const_mul K_const).integrableOn)
    (ae_of_all _ fun u τ hτ ↦
      ((hasDerivAt_heatKernel1D_time (by linarith [hτ.1]) (r + c * u)).mul_const (g u)).congr_deriv
        (by ring))).2
  filter_upwards [hg_ae] with u hu τ hτ
  have hτ0 : 0 < τ := by linarith [hτ.1]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_of_nonneg (heatKernel1D_nonneg _ _), abs_div, abs_of_pos (sq_pos_of_pos hτ0),
    heatKernel1D_of_pos hτ0]
  set w := r + c * u
  have hpol : |w ^ 2 - τ| / τ ^ 2 ≤ (4 / t ^ 2) * P2.eval w := by
    have h1 : |w ^ 2 - τ| ≤ w ^ 2 + 2 * t := (abs_sub_le _ 0 _).trans (by
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg w), abs_of_pos hτ0]
      linarith [hτ.2])
    have h3 : (τ ^ 2)⁻¹ ≤ ((t / 2) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hτ.1.le 2)
    simp only [P2, eval_add, eval_pow, eval_X, eval_C]
    exact (div_eq_mul_inv _ _).trans_le
      ((mul_le_mul h1 h3 (by positivity) (by positivity)).trans_eq (by ring))
  have hsq_inv : (√(2 * π * τ))⁻¹ ≤ (√(π * t))⁻¹ :=
    inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by nlinarith [pi_pos, hτ.1]))
  have hexp_le : rexp (-w ^ 2 / (2 * τ)) ≤ rexp (-w ^ 2 / (8 * t)) * rexp (-w ^ 2 / (8 * t)) := by
    rw [← Real.exp_add, show -w ^ 2 / (8 * t) + -w ^ 2 / (8 * t) = -w ^ 2 / (4 * t) by ring]
    apply Real.exp_le_exp.mpr; rw [neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg w) (by positivity) (by linarith [hτ.2]))
  have hP2_pos : 0 ≤ P2.eval w := by simp only [P2, eval_add, eval_pow, eval_X, eval_C]; positivity
  have hC2_w : P2.eval w * rexp (-w ^ 2 / (8 * t)) ≤ C2 := by
    have := hC2 w; rwa [abs_of_nonneg hP2_pos, show (4 : ℝ) * (2 * t) = 8 * t by ring] at this
  have ha : |w ^ 2 - τ| / τ ^ 2 * ((√(2 * π * τ))⁻¹ * rexp (-w ^ 2 / (2 * τ))) ≤
      ((4 / t ^ 2) * P2.eval w) *
        ((√(π * t))⁻¹ * (rexp (-w ^ 2 / (8 * t)) * rexp (-w ^ 2 / (8 * t)))) :=
    mul_le_mul hpol (mul_le_mul hsq_inv hexp_le (Real.exp_pos _).le (by positivity))
      (by positivity) (by positivity)
  have hb : (1 / 2) * (|w ^ 2 - τ| / τ ^ 2) * ((√(2 * π * τ))⁻¹ * rexp (-w ^ 2 / (2 * τ))) ≤
      (1 / 2) * ((4 / t ^ 2) * P2.eval w) *
        ((√(π * t))⁻¹ * (rexp (-w ^ 2 / (8 * t)) * rexp (-w ^ 2 / (8 * t)))) := by
    rw [mul_assoc (1 / 2), mul_assoc (1 / 2)]; exact mul_le_mul_of_nonneg_left ha (by norm_num)
  exact (mul_le_mul hb hu (abs_nonneg _) (by positivity)).trans
    ((show (1 / 2) * ((4 / t ^ 2) * P2.eval w) *
        ((√(π * t))⁻¹ * (rexp (-w ^ 2 / (8 * t)) * rexp (-w ^ 2 / (8 * t)))) * M' =
      (2 / t ^ 2) * (√(π * t))⁻¹ * (P2.eval w * rexp (-w ^ 2 / (8 * t))) * M' *
        rexp (-w ^ 2 / (8 * t)) by ring).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hC2_w (by positivity)) hM') (Real.exp_pos _).le))

section StarGraphPDE

variable {V BEdge ι : Type*}

private noncomputable def walshSemigroupRayExt [Fintype ι] (G : MetricGraph V BEdge ι)
    (p : ι → ℝ) (t : ℝ) (f : G.Point → ℝ) (i : ι) (r : ℝ) : ℝ :=
  (∫ s in Ioi (0 : ℝ), heatKernel1D t (r + -1 * s) * f (G.rayMap i s)) -
  (∫ s in Ioi (0 : ℝ), heatKernel1D t (r + 1 * s) * f (G.rayMap i s)) +
  ∑ j : ι, (2 * p j) * ∫ s in Ioi (0 : ℝ), heatKernel1D t (r + 1 * s) * f (G.rayMap j s)

private lemma hasDerivAt_walshSemigroupRayExt [Fintype ι] (G : MetricGraph V BEdge ι)
    (p : ι → ℝ) {t : ℝ} (ht : 0 < t) {f : G.Point → ℝ} {M : ℝ}
    (hf_meas : ∀ j : ι, AEStronglyMeasurable (fun s ↦ f (G.rayMap j s)) (volume.restrict (Ioi 0)))
    (hf_bdd : ∀ j : ι, ∀ s ∈ Ioi (0 : ℝ), |f (G.rayMap j s)| ≤ M) (i : ι) (r : ℝ) :
    HasDerivAt (walshSemigroupRayExt G p t f i)
      ((∫ s in Ioi (0 : ℝ), (-(r + -1 * s) / t) * heatKernel1D t (r + -1 * s) * f (G.rayMap i s)) -
       (∫ s in Ioi (0 : ℝ), (-(r + 1 * s) / t) * heatKernel1D t (r + 1 * s) * f (G.rayMap i s)) +
       ∑ j : ι, (2 * p j) * ∫ s in Ioi (0 : ℝ), (-(r + 1 * s) / t) *
          heatKernel1D t (r + 1 * s) * f (G.rayMap j s)) r :=
  ((hasDerivAt_spatial_gaussian_shift ht (by norm_num : (-1 : ℝ) ≠ 0)
    (hf_meas i) (hf_bdd i) r).sub
    (hasDerivAt_spatial_gaussian_shift ht one_ne_zero (hf_meas i) (hf_bdd i) r)).add
    (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hasDerivAt_spatial_gaussian_shift ht one_ne_zero (hf_meas j) (hf_bdd j) r).const_mul
        (2 * p j))

private lemma hasDerivAt_deriv_walshSemigroupRayExt [Fintype ι] (G : MetricGraph V BEdge ι)
    (p : ι → ℝ) {t : ℝ} (ht : 0 < t) {f : G.Point → ℝ} {M : ℝ}
    (hf_meas : ∀ j : ι, AEStronglyMeasurable (fun s ↦ f (G.rayMap j s)) (volume.restrict (Ioi 0)))
    (hf_bdd : ∀ j : ι, ∀ s ∈ Ioi (0 : ℝ), |f (G.rayMap j s)| ≤ M) (i : ι) (r : ℝ) :
    HasDerivAt (deriv (walshSemigroupRayExt G p t f i))
      ((∫ s in Ioi (0 : ℝ), (((r + -1 * s) ^ 2 - t) / t ^ 2) *
          heatKernel1D t (r + -1 * s) * f (G.rayMap i s)) -
       (∫ s in Ioi (0 : ℝ), (((r + 1 * s) ^ 2 - t) / t ^ 2) *
          heatKernel1D t (r + 1 * s) * f (G.rayMap i s)) +
       ∑ j : ι, (2 * p j) * ∫ s in Ioi (0 : ℝ), (((r + 1 * s) ^ 2 - t) / t ^ 2) *
          heatKernel1D t (r + 1 * s) * f (G.rayMap j s)) r := by
  let A_sub := fun x ↦ ∫ s in Ioi (0 : ℝ), heatKernel1D t (x + -1 * s) * f (G.rayMap i s)
  let A_add := fun j x ↦ ∫ s in Ioi (0 : ℝ), heatKernel1D t (x + 1 * s) * f (G.rayMap j s)
  rw [show deriv (walshSemigroupRayExt G p t f i) =
      fun x ↦ deriv A_sub x - deriv (A_add i) x + ∑ j : ι, (2 * p j) * deriv (A_add j) x from
    funext fun x ↦ by
      rw [(hasDerivAt_walshSemigroupRayExt G p ht hf_meas hf_bdd i x).deriv,
        (hasDerivAt_spatial_gaussian_shift ht (by norm_num : (-1 : ℝ) ≠ 0)
          (hf_meas i) (hf_bdd i) x).deriv]
      congr 1
      · congr 1; exact ((hasDerivAt_spatial_gaussian_shift ht one_ne_zero
          (hf_meas i) (hf_bdd i) x).deriv).symm
      · exact Finset.sum_congr rfl fun j _ ↦ by
          rw [(hasDerivAt_spatial_gaussian_shift ht one_ne_zero (hf_meas j) (hf_bdd j) x).deriv]]
  exact ((hasDerivAt_second_spatial_gaussian_shift ht (by norm_num : (-1 : ℝ) ≠ 0)
    (hf_meas i) (hf_bdd i) r).sub
    (hasDerivAt_second_spatial_gaussian_shift ht one_ne_zero (hf_meas i) (hf_bdd i) r)).add
    (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hasDerivAt_second_spatial_gaussian_shift ht one_ne_zero
        (hf_meas j) (hf_bdd j) r).const_mul (2 * p j))

variable [IsEmpty BEdge]

private lemma walshSpiderSemigroup_eq_rayExt [DecidableEq V] [Fintype ι]
    (G : MetricGraph V BEdge ι) (p : ι → ℝ) {t : ℝ} (ht : 0 < t) {f : G.Point → ℝ} {M : ℝ}
    (hf_meas : ∀ j : ι, AEStronglyMeasurable (fun s ↦ f (G.rayMap j s)) (volume.restrict (Ioi 0)))
    (hf_bdd : ∀ j : ι, ∀ s ∈ Ioi (0 : ℝ), |f (G.rayMap j s)| ≤ M)
    (i : ι) {r : ℝ} (hr : 0 ≤ r) :
    walshSpiderSemigroup G p t f (G.rayMap i r) =
      walshSemigroupRayExt G (fun j ↦ if G.rayOrigin i = G.rayOrigin j then p j else 0)
        t f i r := by
  classical
  simp only [walshSpiderSemigroup_def, ht, ↓reduceIte]
  have hsub_i := integrableOn_heatKernel1D_shift_obs ht (by norm_num : (-1 : ℝ) ≠ 0) r
    (hf_meas i) (hf_bdd i)
  have hadd_j := fun j ↦
    integrableOn_heatKernel1D_shift_obs ht one_ne_zero r (hf_meas j) (hf_bdd j)
  have hj_eq : ∀ j : ι,
      ∫ s in Ioi (0 : ℝ),
          walshGraphDensity G p t (G.rayMap i r) (G.rayMap j s) * f (G.rayMap j s) =
        (if i = j then (∫ s in Ioi (0 : ℝ), heatKernel1D t (r + -1 * s) * f (G.rayMap i s)) -
          (∫ s in Ioi (0 : ℝ), heatKernel1D t (r + 1 * s) * f (G.rayMap i s)) else 0) +
        (2 * (if G.rayOrigin i = G.rayOrigin j then p j else 0)) *
          ∫ s in Ioi (0 : ℝ), heatKernel1D t (r + 1 * s) * f (G.rayMap j s) := fun j ↦ by
    by_cases horg : G.rayOrigin i = G.rayOrigin j
    · have hdens : ∫ s in Ioi (0 : ℝ),
          walshGraphDensity G p t (G.rayMap i r) (G.rayMap j s) * f (G.rayMap j s) =
          ∫ s in Ioi (0 : ℝ), walshSpiderDensity p t i r j s * f (G.rayMap j s) :=
        setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
          rw [walshGraphDensity_rayMap_of_pos_of_rayOrigin_eq G p t horg hr hs]
      rw [hdens]; simp only [horg, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        have hsame : ∀ s, walshSpiderDensity p t i r i s * f (G.rayMap i s) =
            (heatKernel1D t (r + -1 * s) * f (G.rayMap i s) -
              heatKernel1D t (r + 1 * s) * f (G.rayMap i s)) +
            (2 * p i) * (heatKernel1D t (r + 1 * s) * f (G.rayMap i s)) := fun s ↦ by
          rw [walshSpiderDensity_same]; ring_nf
        simp_rw [hsame]
        simp only [↓reduceIte]
        have hd : IntegrableOn (fun s ↦ heatKernel1D t (r + -1 * s) * f (G.rayMap i s) -
            heatKernel1D t (r + 1 * s) * f (G.rayMap i s)) (Ioi 0) := hsub_i.sub (hadd_j i)
        rw [integral_add hd ((hadd_j i).const_mul (2 * p i)),
          integral_sub hsub_i (hadd_j i), integral_const_mul]
      · have hne : ∀ s, walshSpiderDensity p t i r j s * f (G.rayMap j s) =
            (2 * p j) * (heatKernel1D t (r + 1 * s) * f (G.rayMap j s)) := fun s ↦ by
          rw [walshSpiderDensity_of_ne p t hij]; ring_nf
        simp_rw [hne]
        simp only [hij, ↓reduceIte, zero_add]; exact integral_const_mul _ _
    · have hij : i ≠ j := fun h ↦ horg (congrArg G.rayOrigin h)
      have hzero : ∫ s in Ioi (0 : ℝ),
          walshGraphDensity G p t (G.rayMap i r) (G.rayMap j s) * f (G.rayMap j s) = 0 := by
        rw [setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
            rw [walshGraphDensity_rayMap_of_rayOrigin_ne G p t horg hr hs, zero_mul],
          integral_zero]
      rw [hzero]; simp only [hij, horg, ↓reduceIte, mul_zero, zero_mul, add_zero]
  simp_rw [hj_eq]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl

/-- Raywise $C^\infty$ smoothness on $[0, +\infty)$ of `walshSpiderSemigroup` at time $t > 0$. -/
theorem contDiffOn_walshSpiderSemigroup_rayMap [Fintype ι] (G : MetricGraph V BEdge ι)
    (p : ι → ℝ) {t : ℝ} (ht : 0 < t) {f : G.Point → ℝ} {M : ℝ}
    (hf_meas : ∀ j : ι, AEStronglyMeasurable (fun s ↦ f (G.rayMap j s)) (volume.restrict (Ioi 0)))
    (hf_bdd : ∀ j : ι, ∀ s ∈ Ioi (0 : ℝ), |f (G.rayMap j s)| ≤ M) (i : ι) :
    ContDiffOn ℝ ∞ (fun r ↦ walshSpiderSemigroup G p t f (G.rayMap i r)) (Ici 0) := by
  classical
  exact (((contDiff_infty_gaussian_shift ht (by norm_num : (-1 : ℝ) ≠ 0)
    (hf_meas i) (hf_bdd i)).sub
    (contDiff_infty_gaussian_shift ht one_ne_zero (hf_meas i) (hf_bdd i))).add
    (ContDiff.sum fun j _ ↦ contDiff_const.mul
      (contDiff_infty_gaussian_shift ht one_ne_zero (hf_meas j) (hf_bdd j)))).contDiffOn.congr
    fun _ hr ↦ walshSpiderSemigroup_eq_rayExt G p ht hf_meas hf_bdd i hr

/-- Kolmogorov backward heat equation on $[0, +\infty)$ for `walshSpiderSemigroup` ($t > 0$). -/
theorem walshSpiderSemigroup_heat_eq_within [Fintype ι] (G : MetricGraph V BEdge ι)
    (p : ι → ℝ) {t : ℝ} (ht : 0 < t) {f : G.Point → ℝ} {M : ℝ}
    (hf_meas : ∀ j : ι, AEStronglyMeasurable (fun s ↦ f (G.rayMap j s)) (volume.restrict (Ioi 0)))
    (hf_bdd : ∀ j : ι, ∀ s ∈ Ioi (0 : ℝ), |f (G.rayMap j s)| ≤ M) (i : ι) {r : ℝ} (hr : 0 ≤ r) :
    deriv (fun τ ↦ walshSpiderSemigroup G p τ f (G.rayMap i r)) t =
      (1 / 2) * derivWithin
        (fun y ↦ derivWithin (fun x ↦ walshSpiderSemigroup G p t f (G.rayMap i x)) (Ici 0) y)
        (Ici 0) r := by
  classical
  let p' : ι → ℝ := fun j ↦ if G.rayOrigin i = G.rayOrigin j then p j else 0
  have heq_t : (fun τ ↦ walshSpiderSemigroup G p τ f (G.rayMap i r)) =ᶠ[𝓝 t]
      fun τ ↦ walshSemigroupRayExt G p' τ f i r := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact walshSpiderSemigroup_eq_rayExt G p hτ hf_meas hf_bdd i hr
  have hdt := ((hasDerivAt_time_gaussian_shift ht (by norm_num : (-1 : ℝ) ≠ 0)
    (hf_meas i) (hf_bdd i) r).sub
    (hasDerivAt_time_gaussian_shift ht one_ne_zero (hf_meas i) (hf_bdd i) r)).add
    (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hasDerivAt_time_gaussian_shift ht one_ne_zero (hf_meas j) (hf_bdd j) r).const_mul (2 * p' j))
  have heq_r : EqOn (fun x ↦ walshSpiderSemigroup G p t f (G.rayMap i x))
      (walshSemigroupRayExt G p' t f i) (Ici 0) :=
    fun _ hx ↦ walshSpiderSemigroup_eq_rayExt G p ht hf_meas hf_bdd i hx
  have hd1_eq : EqOn
      (fun y ↦ derivWithin (fun x ↦ walshSpiderSemigroup G p t f (G.rayMap i x)) (Ici 0) y)
      (deriv (walshSemigroupRayExt G p' t f i)) (Ici 0) := fun y hy ↦ by
    have hdw := ((hasDerivAt_walshSemigroupRayExt G p' ht hf_meas hf_bdd i y).hasDerivWithinAt
      (s := Ici 0)).congr heq_r (heq_r hy)
    dsimp only; rw [hdw.derivWithin (uniqueDiffOn_Ici 0 y hy),
      (hasDerivAt_walshSemigroupRayExt G p' ht hf_meas hf_bdd i y).deriv]
  have hdw2 := ((hasDerivAt_deriv_walshSemigroupRayExt G p' ht hf_meas hf_bdd i r).hasDerivWithinAt
    (s := Ici 0)).congr hd1_eq (hd1_eq hr)
  rw [(hdt.congr_of_eventuallyEq heq_t).deriv, hdw2.derivWithin (uniqueDiffOn_Ici 0 r hr)]
  have hfac : ∀ (c : ℝ) (j : ι),
      ∫ s in Ioi (0 : ℝ), (1 / 2) * (((r + c * s) ^ 2 - t) / t ^ 2) *
        heatKernel1D t (r + c * s) * f (G.rayMap j s) =
      (1 / 2) * ∫ s in Ioi (0 : ℝ), (((r + c * s) ^ 2 - t) / t ^ 2) *
        heatKernel1D t (r + c * s) * f (G.rayMap j s) := fun c j ↦ by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hfac (-1) i, hfac 1 i, show (∑ j : ι, (2 * p' j) * ∫ s in Ioi (0 : ℝ), (1 / 2) *
      (((r + 1 * s) ^ 2 - t) / t ^ 2) * heatKernel1D t (r + 1 * s) * f (G.rayMap j s)) =
    (1 / 2) * ∑ j : ι, (2 * p' j) * ∫ s in Ioi (0 : ℝ),
      (((r + 1 * s) ^ 2 - t) / t ^ 2) * heatKernel1D t (r + 1 * s) * f (G.rayMap j s) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hfac 1 j]; ring]; ring

/-- Interior Kolmogorov backward heat equation $\partial_t (Q_t^{(p)} f)(\iota_i(r)) =
\frac{1}{2}\,\partial_r^2 (Q_t^{(p)} f)(\iota_i(r))$ at every open-ray point $r > 0$ ($t > 0$). -/
theorem walshSpiderSemigroup_heat_eq [Fintype ι] (G : MetricGraph V BEdge ι)
    (p : ι → ℝ) {t : ℝ} (ht : 0 < t) {f : G.Point → ℝ} {M : ℝ}
    (hf_meas : ∀ j : ι, AEStronglyMeasurable (fun s ↦ f (G.rayMap j s)) (volume.restrict (Ioi 0)))
    (hf_bdd : ∀ j : ι, ∀ s ∈ Ioi (0 : ℝ), |f (G.rayMap j s)| ≤ M) (i : ι) {r : ℝ} (hr : 0 < r) :
    deriv (fun τ ↦ walshSpiderSemigroup G p τ f (G.rayMap i r)) t =
      (1 / 2) * deriv (deriv (fun x ↦ walshSpiderSemigroup G p t f (G.rayMap i x))) r := by
  rw [walshSpiderSemigroup_heat_eq_within G p ht hf_meas hf_bdd i hr.le]; congr 1
  have hev : (fun y ↦ derivWithin (fun x ↦ walshSpiderSemigroup G p t f (G.rayMap i x))
      (Ici 0) y) =ᶠ[𝓝 r] fun y ↦ deriv (fun x ↦ walshSpiderSemigroup G p t f (G.rayMap i x)) y := by
    filter_upwards [Ioi_mem_nhds hr] with y hy; exact derivWithin_of_mem_nhds (Ici_mem_nhds hy)
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hr)]; exact hev.deriv_eq

/-- Outward $p$-weighted Kirchhoff vertex condition $\sum_{i \in \iota} p_i\,\partial_r|_{r = 0^+}
(Q_t^{(p)} f)(\iota_i(r)) = 0$ when $\sum_{i \in \iota} p_i = 1$ and $t > 0$. -/
theorem walshSpiderSemigroup_kirchhoff_zero [Unique V] [Fintype ι] (G : MetricGraph V BEdge ι)
    {p : ι → ℝ} (hp_sum : ∑ i : ι, p i = 1) {t : ℝ} (ht : 0 < t) {f : G.Point → ℝ} {M : ℝ}
    (hf_meas : ∀ j : ι, AEStronglyMeasurable (fun s ↦ f (G.rayMap j s)) (volume.restrict (Ioi 0)))
    (hf_bdd : ∀ j : ι, ∀ s ∈ Ioi (0 : ℝ), |f (G.rayMap j s)| ≤ M) :
    ∑ i : ι, p i * derivWithin
      (fun r ↦ walshSpiderSemigroup G p t f (G.rayMap i r)) (Ici 0) 0 = 0 := by
  classical
  let J : ι → ℝ := fun j ↦ ∫ s in Ioi (0 : ℝ), (-(s / t)) * heatKernel1D t s * f (G.rayMap j s)
  have hi_deriv : ∀ i : ι,
      derivWithin (fun r ↦ walshSpiderSemigroup G p t f (G.rayMap i r)) (Ici 0) 0 =
        -2 * J i + 2 * ∑ j : ι, p j * J j := fun i ↦ by
    have hp_eq : (fun j ↦ if G.rayOrigin i = G.rayOrigin j then p j else 0) = p :=
      funext fun j ↦ by simp only [Subsingleton.elim (G.rayOrigin i) (G.rayOrigin j), ↓reduceIte]
    have heq_r : EqOn (fun x ↦ walshSpiderSemigroup G p t f (G.rayMap i x))
        (walshSemigroupRayExt G p t f i) (Ici 0) := fun _ hx ↦
      (walshSpiderSemigroup_eq_rayExt G p ht hf_meas hf_bdd i hx).trans (by rw [hp_eq])
    have h0 : (0 : ℝ) ∈ Ici 0 := le_rfl
    rw [(((hasDerivAt_walshSemigroupRayExt G p ht hf_meas hf_bdd i 0).hasDerivWithinAt
      (s := Ici 0)).congr heq_r (heq_r h0)).derivWithin (uniqueDiffOn_Ici 0 0 h0)]
    have h1 : (∫ s in Ioi (0 : ℝ), (-(0 + -1 * s) / t) * heatKernel1D t (0 + -1 * s) *
        f (G.rayMap i s)) = -J i := by
      dsimp only [J]; rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        simp only [zero_add, neg_mul, one_mul, heatKernel1D_neg]; ring
    have h2 : ∀ j : ι, (∫ s in Ioi (0 : ℝ), (-(0 + 1 * s) / t) * heatKernel1D t (0 + 1 * s) *
        f (G.rayMap j s)) = J j := fun j ↦
      setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp only [zero_add, one_mul]; ring
    rw [h1, h2 i, Finset.mul_sum, show (∑ j : ι, (2 * p j) * ∫ s in Ioi (0 : ℝ),
        (-(0 + 1 * s) / t) * heatKernel1D t (0 + 1 * s) * f (G.rayMap j s)) =
      ∑ j : ι, 2 * (p j * J j) from Finset.sum_congr rfl fun j _ ↦ by rw [h2 j]; ring]; ring
  simp_rw [hi_deriv, show ∀ i : ι, p i * (-2 * J i + 2 * ∑ j : ι, p j * J j) =
    -2 * (p i * J i) + p i * (2 * ∑ j : ι, p j * J j) from fun _ ↦ by ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp_sum, one_mul]; ring

end StarGraphPDE

/-- Two-sided skew Brownian transmission law at the origin: for $t > 0$ and bounded measurable $f$,
$(1 + \beta)\,\partial_x|_{x = 0^+} (P_t^{(\beta)} f)(x) =
(1 - \beta)\,\partial_x|_{x = 0^-} (P_t^{(\beta)} f)(x)$. -/
theorem skewBrownianSemigroup_transmission_zero (β : ℝ) {t : ℝ} (ht : 0 < t)
    {f : ℝ → ℝ} {M : ℝ} (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ y, |f y| ≤ M) :
    (1 + β) * derivWithin (skewBrownianSemigroup β t f) (Ici 0) 0 =
      (1 - β) * derivWithin (skewBrownianSemigroup β t f) (Iic 0) 0 := by
  let G0 : MetricGraph Unit Empty Bool :=
    MetricGraph.ofEdgeLen Empty.elim Empty.elim Empty.elim (fun e ↦ Empty.elim e) (fun _ ↦ ())
  let p : Bool → ℝ := fun b ↦ if b then (1 + β) / 2 else (1 - β) / 2
  have hp_sum : ∑ b : Bool, p b = 1 := by simp [p]; ring
  let F : G0.Point → ℝ := fun pt ↦ match pt with
    | .vertex _ => f 0 | .edge e _ => Empty.elim e | .ray b s => f (if b then s.1 else -s.1)
  have hF_ray : ∀ (b : Bool), ∀ s > 0, F (G0.rayMap b s) = f (if b then s else -s) :=
    fun b s hs ↦ by rw [G0.rayMap_of_pos b hs]
  have hF_meas : ∀ b : Bool, AEStronglyMeasurable (fun s ↦ F (G0.rayMap b s))
      (volume.restrict (Ioi 0)) := fun b ↦
    (by cases b
        · exact hf_meas.comp_quasiMeasurePreserving
            (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
        · exact hf_meas : AEStronglyMeasurable (fun s : ℝ ↦ f (if b then s else -s))
      volume).restrict.congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ (hF_ray b s hs).symm)
  have hF_bdd : ∀ b : Bool, ∀ s ∈ Ioi (0 : ℝ), |F (G0.rayMap b s)| ≤ M := fun b s hs ↦ by
    rw [hF_ray b s hs]; exact hf_bdd _
  have hbridge : ∀ (b : Bool), ∀ r ≥ 0,
      skewBrownianSemigroup β t f (if b then r else -r) =
        walshSpiderSemigroup G0 p t F (G0.rayMap b r) := fun b r hr ↦ by
    rw [skewBrownianSemigroup_of_pos ht, walshSpiderSemigroup_rayMap_of_pos G0 p ht F b hr]
    have hint_f : Integrable (fun y ↦ skewHeatKernel β t (if b then r else -r) y * f y) volume :=
      ((integrable_skewHeatKernel_right β t _).norm.const_mul (max M 0)).mono'
        ((measurable_skewHeatKernel_right β t _).aestronglyMeasurable.mul hf_meas)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hf_bdd y).trans (le_max_left M 0)) (abs_nonneg _))
    rw [← integral_add_compl measurableSet_Ioi hint_f, compl_Ioi,
      ← integral_comp_neg_Ioi 0 (fun y ↦ skewHeatKernel β t (if b then r else -r) y * f y),
      neg_zero, Fintype.sum_bool]
    have hmatch : ∀ c : Bool, ∀ s > 0,
        walshSpiderDensity p t (decide (0 ≤ if b then r else -r)) |if b then r else -r| c s =
          walshSpiderDensity p t b r c s := fun c s _ ↦ by
      cases b
      · rcases eq_or_lt_of_le hr with rfl | hr_pos
        · simp
        · simp [not_le.mpr (neg_neg_of_pos hr_pos), abs_of_neg (neg_neg_of_pos hr_pos)]
      · simp [hr, abs_of_nonneg hr]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      rw [hF_ray true s hs, skewHeatKernel_eq_bool_walshSpiderDensity β t _ s,
        decide_eq_true hs.le, abs_of_pos hs,
        hmatch true s hs]; rfl
    · refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      have hns := neg_neg_of_pos hs
      rw [hF_ray false s hs, skewHeatKernel_eq_bool_walshSpiderDensity β t _ (-s),
        decide_eq_false (not_le.mpr hns),
        abs_of_neg hns, neg_neg, hmatch false s hs]; rfl
  have hkirch := walshSpiderSemigroup_kirchhoff_zero G0 hp_sum ht hF_meas hF_bdd
  rw [Fintype.sum_bool] at hkirch; have h0 : (0 : ℝ) ∈ Ici 0 := le_rfl
  have hd_pos : derivWithin (fun r ↦ walshSpiderSemigroup G0 p t F (G0.rayMap true r)) (Ici 0) 0 =
      derivWithin (skewBrownianSemigroup β t f) (Ici 0) 0 :=
    derivWithin_congr (fun r hr ↦ (hbridge true r hr).symm) ((hbridge true 0 h0).symm)
  have hd_neg : derivWithin (fun r ↦ walshSpiderSemigroup G0 p t F (G0.rayMap false r)) (Ici 0) 0 =
      -derivWithin (skewBrownianSemigroup β t f) (Iic 0) 0 := by
    have heq_f : EqOn (fun r ↦ walshSpiderSemigroup G0 p t F (G0.rayMap false r))
        (fun r ↦ skewBrownianSemigroup β t f (-r)) (Ici 0) := fun r hr ↦ (hbridge false r hr).symm
    have hp_eq : (fun j ↦ if G0.rayOrigin false = G0.rayOrigin j then p j else 0) = p :=
      funext fun j ↦ by
        simp only [Subsingleton.elim (G0.rayOrigin false) (G0.rayOrigin j), ↓reduceIte]
    have h_eq_ext : EqOn (fun r ↦ skewBrownianSemigroup β t f (-r))
        (walshSemigroupRayExt G0 p t F false) (Ici 0) := fun r hr ↦
      (hbridge false r hr).trans <|
        (walshSpiderSemigroup_eq_rayExt G0 p ht hF_meas hF_bdd false hr).trans (by rw [hp_eq])
    have hdw_ext : HasDerivWithinAt (fun r ↦ skewBrownianSemigroup β t f (-r))
        (deriv (walshSemigroupRayExt G0 p t F false) 0) (Ici 0) 0 :=
      (((hasDerivAt_walshSemigroupRayExt G0 p ht hF_meas hF_bdd false 0).hasDerivWithinAt
        (s := Ici 0)).congr h_eq_ext (h_eq_ext h0)).congr_deriv
        (hasDerivAt_walshSemigroupRayExt G0 p ht hF_meas hF_bdd false 0).deriv.symm
    have hdw_ext0 : HasDerivWithinAt (fun r ↦ skewBrownianSemigroup β t f (-r))
        (deriv (walshSemigroupRayExt G0 p t F false) 0) (Ici 0) (-(0 : ℝ)) := by simpa using hdw_ext
    have hmaps : MapsTo (fun x : ℝ ↦ -x) (Iic 0) (Ici 0) := fun x (hx : x ≤ 0) ↦ neg_nonneg.mpr hx
    have hneg0 : HasDerivWithinAt (fun x : ℝ ↦ -x) (-1) (Iic 0) 0 :=
      (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
    have hcomp := (hdw_ext0.comp (0 : ℝ) hneg0 hmaps).congr_deriv
      (show deriv (walshSemigroupRayExt G0 p t F false) 0 * -1 =
        -deriv (walshSemigroupRayExt G0 p t F false) 0 by ring)
    rw [show ((fun r ↦ skewBrownianSemigroup β t f (-r)) ∘ fun x : ℝ ↦ -x) =
      skewBrownianSemigroup β t f by ext x; simp] at hcomp
    rw [hcomp.derivWithin (uniqueDiffWithinAt_Iic 0), derivWithin_congr heq_f (heq_f h0),
      hdw_ext.derivWithin (uniqueDiffWithinAt_Ici 0)]; ring
  rw [hd_pos, hd_neg] at hkirch; simp only [p, ↓reduceIte, Bool.false_eq_true] at hkirch; linarith

end ProbabilityTheory
