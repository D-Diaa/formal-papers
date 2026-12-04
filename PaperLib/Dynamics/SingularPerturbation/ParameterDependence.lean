module

public import PaperLib.Dynamics.SingularPerturbation.SlowManifold

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Parameter-Lipschitz Sensitivity for Normally Hyperbolic Slow Manifolds

This module proves uniform $O(\varepsilon)$ parameter-Lipschitz sensitivity for the invariant slow
manifold `Dynamics.slowManifoldGraph` and uniform $O(\varepsilon^2)$ parameter-Lipschitz
sensitivity for the first-order asymptotic remainder `Dynamics.slowManifoldRemainder` across
systems $(\lambda_1, F_1, G_1)$ and $(\lambda_2, F_2, G_2)$ with uniform contraction rate lower
bound $\lambda_0 \le \lambda_1, \lambda_2$ and uniform smallness
$4\varepsilon (L_F + L_G) \le \lambda_0$.

## Main declarations

* `Dynamics.abs_slowManifoldGraph_sub_slowManifoldGraph_le`: uniform $O(\varepsilon)$ sensitivity
  bound $|h_1(u) - h_2(u)| \le (2(M_G + \lambda_0)/\lambda_0^2)\,\varepsilon\,(d_\lambda +
  d_F + d_G)$.
* `Dynamics.abs_slowManifoldRemainder_sub_slowManifoldRemainder_le`: uniform $O(\varepsilon^2)$
  sensitivity bound $|r_1(u) - r_2(u)| \le C'_{\mathrm{par}}\,\varepsilon^2\,(d_\lambda + d_F +
  d_G + d_{GL})$ assuming `LipschitzWith d_GL (fun p ↦ G₁ p - G₂ p)`.

## References

* N. Fenichel, *Geometric singular perturbation theory for ordinary differential equations*,
  J. Differential Equations **31** (1979), 53–98.
* C. K. R. T. Jones, *Geometric singular perturbation theory*, in *Dynamical Systems*
  (Montecatini Terme, 1994), Lecture Notes in Math. **1609**, Springer, 1995, pp. 44–118.
-/

namespace Dynamics

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction NNReal

section Helpers

private lemma integrableOn_exp_neg_mul_Ioi_pd {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Ioi 0) :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0

private lemma integral_exp_neg_mul_Ioi_pd {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) = a⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0, mul_zero, Real.exp_zero, neg_div_neg_eq,
    one_div]

private lemma integrableOn_mul_exp_neg_mul_Ioi_pd {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-a * t)) (Ioi 0) := by
  have ha2 : 0 < a / 2 := half_pos ha
  refine ((integrableOn_exp_neg_mul_Ioi_pd ha2).const_mul (2 / a)).mono'
    (by fun_prop : Continuous fun t : ℝ ↦ t * Real.exp (-a * t)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  have hexp : (a / 2) * t ≤ Real.exp ((a / 2) * t) := by
    linarith [Real.add_one_le_exp ((a / 2) * t)]
  have h1 : t ≤ (2 / a) * Real.exp ((a / 2) * t) := by
    have hm := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 2 / a)
    rwa [← mul_assoc, show (2 / a) * (a / 2) = 1 by field_simp [ha.ne'], one_mul] at hm
  have hbound : t * Real.exp (-a * t) ≤ (2 / a) * Real.exp (-(a / 2) * t) := by
    calc t * Real.exp (-a * t)
      _ ≤ (2 / a) * Real.exp ((a / 2) * t) * Real.exp (-a * t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (2 / a) * Real.exp (-(a / 2) * t) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  rw [Real.norm_of_nonneg (mul_nonneg ht0 (Real.exp_pos _).le)]
  exact hbound

private lemma integral_mul_exp_neg_mul_Ioi_pd {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-a * t) = a⁻¹ ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ -(1 + a * t) / a ^ 2 * Real.exp (-a * t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (t * Real.exp (-a * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(1 + a * x) / a ^ 2) (-a / a ^ 2) t := by
      have hd : HasDerivAt (fun x : ℝ ↦ 1 + a * x) a t := by
        simpa using ((hasDerivAt_id t).const_mul a).const_add 1
      simpa using hd.neg.div_const (a ^ 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x)) (-a * Real.exp (-a * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-a)).exp
    convert h1.mul h2 using 1
    field_simp [ha.ne']
    ring
  have h_tend : Tendsto F atTop (𝓝 0) := by
    have hF : F = fun t ↦ (-1 / a ^ 2) * Real.exp (-a * t) +
        (-1 / a ^ 2) * ((a * t) ^ 1 * Real.exp (-(a * t))) := by
      ext t
      dsimp only [F]
      rw [neg_mul]
      field_simp [ha.ne']
      ring
    rw [hF]
    have h_exp : Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
    have h_pow : Tendsto (fun t : ℝ ↦ (a * t) ^ 1 * Real.exp (-(a * t))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop ha)
    simpa using (h_exp.const_mul (-1 / a ^ 2)).add (h_pow.const_mul (-1 / a ^ 2))
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_mul_exp_neg_mul_Ioi_pd ha) h_tend
  have hF0 : F 0 = -(a ^ 2)⁻¹ := by
    simp [F, neg_div]
  rw [hF0, zero_sub, neg_neg, ← inv_pow] at hint
  exact hint

private lemma integrableOn_sq_mul_exp_neg_mul_Ioi_pd {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-a * t)) (Ioi 0) := by
  have ha2 : 0 < a / 2 := half_pos ha
  refine ((integrableOn_exp_neg_mul_Ioi_pd ha2).const_mul (16 / a ^ 2)).mono'
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 * Real.exp (-a * t)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  have hexp1 : (a / 4) * t ≤ Real.exp ((a / 4) * t) := by
    linarith [Real.add_one_le_exp ((a / 4) * t)]
  have hexp2 : ((a / 4) * t) ^ 2 ≤ Real.exp ((a / 2) * t) := by
    have hsq := pow_le_pow_left₀ (by positivity) hexp1 2
    rwa [← Real.exp_nat_mul, show (2 : ℕ) * ((a / 4) * t) = (a / 2) * t by push_cast; ring] at hsq
  have ht2 : t ^ 2 ≤ (16 / a ^ 2) * Real.exp ((a / 2) * t) := by
    have hm := mul_le_mul_of_nonneg_left hexp2 (by positivity : 0 ≤ 16 / a ^ 2)
    rwa [show 16 / a ^ 2 * ((a / 4) * t) ^ 2 = t ^ 2 by field_simp [ha.ne']; ring] at hm
  have hbound : t ^ 2 * Real.exp (-a * t) ≤ (16 / a ^ 2) * Real.exp (-(a / 2) * t) := by
    calc t ^ 2 * Real.exp (-a * t)
      _ ≤ (16 / a ^ 2) * Real.exp ((a / 2) * t) * Real.exp (-a * t) :=
          mul_le_mul_of_nonneg_right ht2 (Real.exp_pos _).le
      _ = (16 / a ^ 2) * Real.exp (-(a / 2) * t) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)]
  exact hbound

private lemma integral_sq_mul_exp_neg_mul_Ioi_pd {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-a * t) = 2 / a ^ 3 := by
  let F : ℝ → ℝ := fun t ↦ -(2 + 2 * a * t + a ^ 2 * t ^ 2) / a ^ 3 * Real.exp (-a * t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (t ^ 2 * Real.exp (-a * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(2 + 2 * a * x + a ^ 2 * x ^ 2) / a ^ 3)
        (-(2 * a + a ^ 2 * (2 * t)) / a ^ 3) t := by
      have hd1 : HasDerivAt (fun x : ℝ ↦ 2 * a * x) (2 * a) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * a)
      have hd2 : HasDerivAt (fun x : ℝ ↦ a ^ 2 * x ^ 2) (a ^ 2 * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (a ^ 2)
      exact ((hd1.const_add 2).add hd2).neg.div_const (a ^ 3)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x)) (-a * Real.exp (-a * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-a)).exp
    convert h1.mul h2 using 1
    field_simp [ha.ne']
    ring
  have h_tend : Tendsto F atTop (𝓝 0) := by
    have hF : F = fun t ↦ (-2 / a ^ 3) * Real.exp (-a * t) +
        (-2 / a ^ 3) * ((a * t) ^ 1 * Real.exp (-(a * t))) +
        (-1 / a ^ 3) * ((a * t) ^ 2 * Real.exp (-(a * t))) := by
      ext t
      dsimp only [F]
      rw [neg_mul]
      field_simp [ha.ne']
      ring
    rw [hF]
    have h_exp : Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
    have h_p1 : Tendsto (fun t : ℝ ↦ (a * t) ^ 1 * Real.exp (-(a * t))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop ha)
    have h_p2 : Tendsto (fun t : ℝ ↦ (a * t) ^ 2 * Real.exp (-(a * t))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_id.const_mul_atTop ha)
    simpa using ((h_exp.const_mul (-2 / a ^ 3)).add (h_p1.const_mul (-2 / a ^ 3))).add
      (h_p2.const_mul (-1 / a ^ 3))
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_sq_mul_exp_neg_mul_Ioi_pd ha) h_tend
  have hF0 : F 0 = -(2 / a ^ 3) := by
    simp [F, neg_div]
  rw [hF0, zero_sub, neg_neg] at hint
  exact hint

private lemma abs_exp_neg_mul_sub_exp_neg_mul_le {lam₀ lam₁ lam₂ t : ℝ}
    (hlam₁ : lam₀ ≤ lam₁) (hlam₂ : lam₀ ≤ lam₂) (ht : 0 ≤ t) :
    |Real.exp (-lam₁ * t) - Real.exp (-lam₂ * t)| ≤ t * Real.exp (-lam₀ * t) * |lam₁ - lam₂| := by
  let a := min lam₁ lam₂
  let b := max lam₁ lam₂
  have ha0 : lam₀ ≤ a := le_min hlam₁ hlam₂
  have hderiv : ∀ x ∈ Icc a b,
      HasDerivWithinAt (fun y : ℝ ↦ Real.exp (-y * t)) (-t * Real.exp (-x * t)) (Icc a b) x := by
    intro x _
    have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (-y * t)) (-t * Real.exp (-x * t)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ -y * t) (-t) x := by
        simpa using (hasDerivAt_id x).neg.mul_const t
      simpa [mul_comm] using hlin.exp
    exact hd.hasDerivWithinAt
  have hbound : ∀ x ∈ Icc a b, ‖-t * Real.exp (-x * t)‖ ≤ t * Real.exp (-lam₀ * t) := by
    intro x hx
    rw [norm_mul, norm_neg, Real.norm_of_nonneg ht, Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
    exact ha0.trans hx.1
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc a b)
    (show lam₂ ∈ Icc a b from ⟨min_le_right _ _, le_max_right _ _⟩)
    (show lam₁ ∈ Icc a b from ⟨min_le_left _ _, le_max_left _ _⟩)
  simpa only [Real.norm_eq_abs] using hmvt

private lemma integrableOn_exp_neg_mul_gronwallBound {lam₀ K c : ℝ}
    (hK0 : 0 ≤ K) (hKlam : K < lam₀) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam₀ * t) * gronwallBound 0 K c t) (Ioi 0) := by
  by_cases hK : K = 0
  · subst hK
    simp only [gronwallBound_K0, zero_add]
    have ha : 0 < lam₀ := by linarith
    have heq : (fun t : ℝ ↦ Real.exp (-lam₀ * t) * (c * t)) =
        fun t ↦ c * (t * Real.exp (-lam₀ * t)) := by
      ext t; ring
    rw [heq]
    exact (integrableOn_mul_exp_neg_mul_Ioi_pd ha).const_mul c
  · rw [gronwallBound_of_K_ne_0 hK]
    have hKpos : 0 < K := lt_of_le_of_ne hK0 (Ne.symm hK)
    have hlamK : 0 < lam₀ - K := sub_pos.mpr hKlam
    have hlampos : 0 < lam₀ := hKpos.trans hKlam
    have heq : (fun t : ℝ ↦ Real.exp (-lam₀ * t) * (0 * Real.exp (K * t) + c / K *
        (Real.exp (K * t) - 1))) =
        fun t ↦ (c / K) * Real.exp (-(lam₀ - K) * t) - (c / K) * Real.exp (-lam₀ * t) := by
      ext t
      have hexp : Real.exp (-lam₀ * t) * Real.exp (K * t) = Real.exp (-(lam₀ - K) * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      linear_combination (c / K) * hexp
    rw [heq]
    exact ((integrableOn_exp_neg_mul_Ioi_pd hlamK).const_mul (c / K)).sub
      ((integrableOn_exp_neg_mul_Ioi_pd hlampos).const_mul (c / K))

private lemma integral_exp_neg_mul_gronwallBound_le {lam₀ K ε A : ℝ}
    (hlam₀ : 0 < lam₀) (hK0 : 0 ≤ K) (hK_half : K ≤ lam₀ / 2) (hε : 0 ≤ ε) (hA : 0 ≤ A) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam₀ * t) * gronwallBound 0 K (ε * A) t ≤
      2 * ε * A / lam₀ ^ 2 := by
  by_cases hK : K = 0
  · subst hK
    simp only [gronwallBound_K0, zero_add]
    have heq : (fun t : ℝ ↦ Real.exp (-lam₀ * t) * (ε * A * t)) =
        fun t ↦ (ε * A) * (t * Real.exp (-lam₀ * t)) := by
      ext t; ring
    rw [heq, integral_const_mul, integral_mul_exp_neg_mul_Ioi_pd hlam₀, inv_pow, ← div_eq_mul_inv]
    have hnum : 0 ≤ ε * A / lam₀ ^ 2 := by positivity
    have h2 : ε * A / lam₀ ^ 2 + ε * A / lam₀ ^ 2 = 2 * ε * A / lam₀ ^ 2 := by ring
    linarith
  · have hKpos : 0 < K := lt_of_le_of_ne hK0 (Ne.symm hK)
    have hlamK : lam₀ / 2 ≤ lam₀ - K := by linarith
    have hlamKpos : 0 < lam₀ - K := by linarith
    have hint1 : IntegrableOn (fun t : ℝ ↦ (ε * A / K) * Real.exp (-(lam₀ - K) * t)) (Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi_pd hlamKpos).const_mul _
    have hint2 : IntegrableOn (fun t : ℝ ↦ (ε * A / K) * Real.exp (-lam₀ * t)) (Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi_pd hlam₀).const_mul _
    have heq : (fun t : ℝ ↦ Real.exp (-lam₀ * t) * gronwallBound 0 K (ε * A) t) =
        fun t ↦ (ε * A / K) * Real.exp (-(lam₀ - K) * t) - (ε * A / K) * Real.exp (-lam₀ * t) := by
      ext t
      rw [gronwallBound_of_K_ne_0 hK]
      dsimp only
      have hexp : Real.exp (-lam₀ * t) * Real.exp (K * t) = Real.exp (-(lam₀ - K) * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      linear_combination (ε * A / K) * hexp
    rw [heq, integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
      integral_exp_neg_mul_Ioi_pd hlamKpos, integral_exp_neg_mul_Ioi_pd hlam₀]
    have hdiff : (ε * A / K) * (lam₀ - K)⁻¹ - (ε * A / K) * lam₀⁻¹ =
        ε * A / (lam₀ * (lam₀ - K)) := by
      field_simp [hKpos.ne', hlamKpos.ne', hlam₀.ne']
      ring
    rw [hdiff]
    refine (div_le_div_of_nonneg_left (mul_nonneg hε hA) (by positivity)
      (mul_le_mul_of_nonneg_left hlamK hlam₀.le)).trans_eq ?_
    ring

/-- If `0 < lam₀ ≤ lam₁`, `0 ≤ ε`, and `4 * ε * (L_F + L_G) ≤ lam₀`, then
`2 * ε * (L_F + L_G) < lam₁`. -/
public lemma two_mul_lt_of_four_mul_le {lam₀ lam₁ ε : ℝ} {L_F L_G : ℝ≥0}
    (hlam₀ : 0 < lam₀) (hlam₁ : lam₀ ≤ lam₁) (hε : 0 ≤ ε)
    (h4 : 4 * ε * ((L_F : ℝ) + (L_G : ℝ)) ≤ lam₀) :
    2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam₁ := by
  by_cases h0 : ε * ((L_F : ℝ) + (L_G : ℝ)) = 0
  · linarith
  · have hpos : 0 < ε * ((L_F : ℝ) + (L_G : ℝ)) :=
      lt_of_le_of_ne (mul_nonneg hε (add_nonneg L_F.coe_nonneg L_G.coe_nonneg)) (Ne.symm h0)
    linarith

private lemma dist_slowGraphFlow_sys_le {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [CompleteSpace U] {F₁ F₂ : U × ℝ → U} {ε d_F : ℝ} {L_F : ℝ≥0}
    (hε : 0 ≤ ε) (hLF₁ : LipschitzWith L_F F₁) (hLF₂ : LipschitzWith L_F F₂)
    (hFdiff : ∀ p, ‖F₁ p - F₂ p‖ ≤ d_F) {h₁ h₂ : U →ᵇ ℝ}
    (hh₁ : LipschitzWith (1 : ℝ≥0) h₁) (hh₂ : LipschitzWith (1 : ℝ≥0) h₂) (u₀ : U)
    {t : ℝ} (ht : 0 ≤ t) :
    let Φ₁ := ODE.globalSolution (fun u ↦ ε • F₁ (u, h₁ u))
      (lipschitzWith_slowGraphField hε hLF₁ hh₁)
    let Φ₂ := ODE.globalSolution (fun u ↦ ε • F₂ (u, h₂ u))
      (lipschitzWith_slowGraphField hε hLF₂ hh₂)
    ‖Φ₁ u₀ (-t) - Φ₂ u₀ (-t)‖ ≤
      gronwallBound 0 (ε * (L_F : ℝ)) (ε * ((L_F : ℝ) * dist h₁ h₂ + d_F)) t := by
  intro Φ₁ Φ₂
  let γ₁ : ℝ → U := fun τ ↦ Φ₁ u₀ (-τ)
  let γ₂ : ℝ → U := fun τ ↦ Φ₂ u₀ (-τ)
  have hcont : ContinuousOn (fun τ ↦ γ₁ τ - γ₂ τ) (Icc 0 t) :=
    ((ODE.continuous_globalSolution_apply _ _ u₀).comp continuous_neg).continuousOn.sub
      ((ODE.continuous_globalSolution_apply _ _ u₀).comp continuous_neg).continuousOn
  have hderiv : ∀ τ ∈ Ico 0 t, HasDerivWithinAt (fun τ ↦ γ₁ τ - γ₂ τ)
      (-(ε • F₁ (γ₁ τ, h₁ (γ₁ τ))) + ε • F₂ (γ₂ τ, h₂ (γ₂ τ))) (Ici τ) τ := by
    intro τ _
    have hmul : HasDerivAt (fun r : ℝ ↦ -r) (-1) τ := (hasDerivAt_id τ).neg
    have hd1 := (ODE.hasDerivAt_globalSolution _ (lipschitzWith_slowGraphField hε hLF₁ hh₁)
      u₀ (-τ)).scomp τ hmul
    have hd2 := (ODE.hasDerivAt_globalSolution _ (lipschitzWith_slowGraphField hε hLF₂ hh₂)
      u₀ (-τ)).scomp τ hmul
    simp only [Function.comp_def, neg_one_smul] at hd1 hd2
    convert (hd1.sub hd2).hasDerivWithinAt using 1
    simp only [γ₁, γ₂, Φ₁, Φ₂, sub_eq_add_neg, neg_neg]
  have hinit : ‖γ₁ 0 - γ₂ 0‖ ≤ 0 := by
    simp [γ₁, γ₂, Φ₁, Φ₂]
  have hbound : ∀ τ ∈ Ico 0 t,
      ‖-(ε • F₁ (γ₁ τ, h₁ (γ₁ τ))) + ε • F₂ (γ₂ τ, h₂ (γ₂ τ))‖ ≤
        (ε * (L_F : ℝ)) * ‖γ₁ τ - γ₂ τ‖ + ε * ((L_F : ℝ) * dist h₁ h₂ + d_F) := by
    intro τ _
    have heq : -(ε • F₁ (γ₁ τ, h₁ (γ₁ τ))) + ε • F₂ (γ₂ τ, h₂ (γ₂ τ)) =
        ε • (F₂ (γ₂ τ, h₂ (γ₂ τ)) - F₁ (γ₁ τ, h₁ (γ₁ τ))) := by
      rw [smul_sub]; abel
    rw [heq, norm_smul, Real.norm_of_nonneg hε]
    have htri : ‖F₂ (γ₂ τ, h₂ (γ₂ τ)) - F₁ (γ₁ τ, h₁ (γ₁ τ))‖ ≤
        ‖F₁ (γ₂ τ, h₂ (γ₂ τ)) - F₁ (γ₁ τ, h₁ (γ₁ τ))‖ + d_F := by
      calc ‖F₂ (γ₂ τ, h₂ (γ₂ τ)) - F₁ (γ₁ τ, h₁ (γ₁ τ))‖
        _ ≤ ‖F₂ (γ₂ τ, h₂ (γ₂ τ)) - F₁ (γ₂ τ, h₂ (γ₂ τ))‖ +
              ‖F₁ (γ₂ τ, h₂ (γ₂ τ)) - F₁ (γ₁ τ, h₁ (γ₁ τ))‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ d_F + ‖F₁ (γ₂ τ, h₂ (γ₂ τ)) - F₁ (γ₁ τ, h₁ (γ₁ τ))‖ := by
            gcongr
            rw [norm_sub_rev]
            exact hFdiff _
        _ = ‖F₁ (γ₂ τ, h₂ (γ₂ τ)) - F₁ (γ₁ τ, h₁ (γ₁ τ))‖ + d_F := add_comm _ _
    have h2 : dist (h₂ (γ₂ τ)) (h₁ (γ₁ τ)) ≤ ‖γ₁ τ - γ₂ τ‖ + dist h₁ h₂ := by
      calc dist (h₂ (γ₂ τ)) (h₁ (γ₁ τ))
        _ ≤ dist (h₂ (γ₂ τ)) (h₁ (γ₂ τ)) + dist (h₁ (γ₂ τ)) (h₁ (γ₁ τ)) :=
            dist_triangle _ _ _
        _ ≤ dist h₁ h₂ + ‖γ₁ τ - γ₂ τ‖ := by
            rw [dist_comm (h₂ (γ₂ τ))]
            gcongr
            · exact BoundedContinuousFunction.dist_coe_le_dist (γ₂ τ)
            · simpa [dist_eq_norm, norm_sub_rev] using hh₁.dist_le_mul (γ₂ τ) (γ₁ τ)
        _ = ‖γ₁ τ - γ₂ τ‖ + dist h₁ h₂ := add_comm _ _
    have h1 : dist (γ₂ τ) (γ₁ τ) ≤ ‖γ₁ τ - γ₂ τ‖ + dist h₁ h₂ := by
      rw [dist_comm, dist_eq_norm]
      exact le_add_of_nonneg_right dist_nonneg
    have hmax := max_le h1 h2
    have hlip : ‖F₁ (γ₂ τ, h₂ (γ₂ τ)) - F₁ (γ₁ τ, h₁ (γ₁ τ))‖ ≤
        (L_F : ℝ) * (‖γ₁ τ - γ₂ τ‖ + dist h₁ h₂) := by
      have h0 := hLF₁.dist_le_mul (γ₂ τ, h₂ (γ₂ τ)) (γ₁ τ, h₁ (γ₁ τ))
      rw [dist_eq_norm, Prod.dist_eq] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left hmax L_F.coe_nonneg)
    calc ε * ‖F₂ (γ₂ τ, h₂ (γ₂ τ)) - F₁ (γ₁ τ, h₁ (γ₁ τ))‖
      _ ≤ ε * ((L_F : ℝ) * (‖γ₁ τ - γ₂ τ‖ + dist h₁ h₂) + d_F) :=
          mul_le_mul_of_nonneg_left (htri.trans (add_le_add hlip le_rfl)) hε
      _ = (ε * (L_F : ℝ)) * ‖γ₁ τ - γ₂ τ‖ + ε * ((L_F : ℝ) * dist h₁ h₂ + d_F) := by ring
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv hinit hbound t ⟨ht, le_rfl⟩
  simpa only [sub_zero] using hgr

end Helpers

/-! ### Parameter-Lipschitz sensitivity theorems -/

section ParameterSensitivity

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

/-- **Uniform $O(\varepsilon)$ parameter-Lipschitz sensitivity** of `Dynamics.slowManifoldGraph`:
for two systems `(lam₁, F₁, G₁)` and `(lam₂, F₂, G₂)` satisfying `lam₀ ≤ lam₁, lam₂`, uniform bounds
`M_G, L_F, L_G`, and uniform smallness `4 * ε * (L_F + L_G) ≤ lam₀`,
`|h₁ u - h₂ u| ≤ (2 * (M_G + lam₀) / lam₀ ^ 2) * ε * (d_lam + d_F + d_G)`. -/
public theorem abs_slowManifoldGraph_sub_slowManifoldGraph_le
    {lam₀ lam₁ lam₂ ε M_G d_lam d_F d_G : ℝ} {L_F L_G : ℝ≥0}
    {F₁ F₂ : U × ℝ → U} {G₁ G₂ : U × ℝ → ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : lam₀ ≤ lam₁) (hlam₂ : lam₀ ≤ lam₂) (hε : 0 ≤ ε)
    (hLF₁ : LipschitzWith L_F F₁) (hLF₂ : LipschitzWith L_F F₂)
    (hMG₁ : ∀ p, |G₁ p| ≤ M_G) (hMG₂ : ∀ p, |G₂ p| ≤ M_G)
    (hLG₁ : LipschitzWith L_G G₁) (hLG₂ : LipschitzWith L_G G₂)
    (h4 : 4 * ε * ((L_F : ℝ) + (L_G : ℝ)) ≤ lam₀)
    (hdlam : |lam₁ - lam₂| ≤ d_lam) (hdF : 0 ≤ d_F) (hFdiff : ∀ p, ‖F₁ p - F₂ p‖ ≤ d_F)
    (hdG : 0 ≤ d_G) (hGdiff : ∀ p, |G₁ p - G₂ p| ≤ d_G) (u : U) :
    let h₁ := slowManifoldGraph F₁ G₁ (hlam₀.trans_le hlam₁) hε hLF₁ hMG₁ hLG₁
      (two_mul_lt_of_four_mul_le hlam₀ hlam₁ hε h4)
    let h₂ := slowManifoldGraph F₂ G₂ (hlam₀.trans_le hlam₂) hε hLF₂ hMG₂ hLG₂
      (two_mul_lt_of_four_mul_le hlam₀ hlam₂ hε h4)
    |h₁ u - h₂ u| ≤ (2 * (M_G + lam₀) / lam₀ ^ 2) * ε * (d_lam + d_F + d_G) := by
  intro h₁ h₂
  have hlam₁_pos : 0 < lam₁ := hlam₀.trans_le hlam₁
  have hlam₂_pos : 0 < lam₂ := hlam₀.trans_le hlam₂
  have hsm₁ := two_mul_lt_of_four_mul_le hlam₀ hlam₁ hε h4
  have hsm₂ := two_mul_lt_of_four_mul_le hlam₀ hlam₂ hε h4
  have hh₁ := lipschitzWith_one_slowManifoldGraph F₁ G₁ hlam₁_pos hε hLF₁ hMG₁ hLG₁ hsm₁
  have hh₂ := lipschitzWith_one_slowManifoldGraph F₂ G₂ hlam₂_pos hε hLF₂ hMG₂ hLG₂ hsm₂
  have hMG0 : 0 ≤ M_G := (abs_nonneg (G₁ (0, 0))).trans (hMG₁ (0, 0))
  have hdlam0 : 0 ≤ d_lam := (abs_nonneg _).trans hdlam
  let Φ₁ := ODE.globalSolution (fun x ↦ ε • F₁ (x, h₁ x))
    (lipschitzWith_slowGraphField hε hLF₁ hh₁)
  let Φ₂ := ODE.globalSolution (fun x ↦ ε • F₂ (x, h₂ x))
    (lipschitzWith_slowGraphField hε hLF₂ hh₂)
  have hK_half : ε * (L_F : ℝ) ≤ lam₀ / 2 := by
    nlinarith [hε, L_F.coe_nonneg, L_G.coe_nonneg]
  have hK_lt : ε * (L_F : ℝ) < lam₀ := hK_half.trans_lt (half_lt_self hlam₀)
  have hG_half : 4 * ε * (L_G : ℝ) ≤ lam₀ := by nlinarith [hε, L_F.coe_nonneg, L_G.coe_nonneg]
  let D : ℝ := dist h₁ h₂
  have hD_nonneg : 0 ≤ D := dist_nonneg
  have hA_nonneg : 0 ≤ (L_F : ℝ) * D + d_F := by positivity
  have h_pt : ∀ u₀ : U, |h₁ u₀ - h₂ u₀| ≤
      (1 / 2 : ℝ) * D + ε * (M_G / lam₀ ^ 2 * d_lam + 1 / lam₀ * d_G + 1 / lam₀ * d_F) := by
    intro u₀
    have hint1 := slowManifoldGraph_eq_integral F₁ G₁ hlam₁_pos hε hLF₁ hMG₁ hLG₁ hsm₁ u₀
    have hint2 := slowManifoldGraph_eq_integral F₂ G₂ hlam₂_pos hε hLF₂ hMG₂ hLG₂ hsm₂ u₀
    dsimp only at hint1 hint2
    have hi1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam₁ * t) *
        (ε * G₁ (Φ₁ u₀ (-t), h₁ (Φ₁ u₀ (-t))))) (Ioi 0) := by
      refine ((integrableOn_exp_neg_mul_Ioi_pd hlam₁_pos).const_mul (ε * M_G)).mono' ?_ ?_
      · have hcont : Continuous (fun t : ℝ ↦ Real.exp (-lam₁ * t) *
            (ε * G₁ (Φ₁ u₀ (-t), h₁ (Φ₁ u₀ (-t))))) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (continuous_const.mul (hLG₁.continuous.comp
              (((ODE.continuous_globalSolution_apply _ _ u₀).comp continuous_neg).prodMk
                (h₁.continuous.comp
                  ((ODE.continuous_globalSolution_apply _ _ u₀).comp continuous_neg)))))
        exact hcont.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hε]
        calc Real.exp (-lam₁ * t) * (ε * |G₁ (Φ₁ u₀ (-t), h₁ (Φ₁ u₀ (-t)))|)
          _ ≤ Real.exp (-lam₁ * t) * (ε * M_G) := by gcongr; exact hMG₁ _
          _ = ε * M_G * Real.exp (-lam₁ * t) := by ring
    have hi2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam₂ * t) *
        (ε * G₂ (Φ₂ u₀ (-t), h₂ (Φ₂ u₀ (-t))))) (Ioi 0) := by
      refine ((integrableOn_exp_neg_mul_Ioi_pd hlam₂_pos).const_mul (ε * M_G)).mono' ?_ ?_
      · have hcont : Continuous (fun t : ℝ ↦ Real.exp (-lam₂ * t) *
            (ε * G₂ (Φ₂ u₀ (-t), h₂ (Φ₂ u₀ (-t))))) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (continuous_const.mul (hLG₂.continuous.comp
              (((ODE.continuous_globalSolution_apply _ _ u₀).comp continuous_neg).prodMk
                (h₂.continuous.comp
                  ((ODE.continuous_globalSolution_apply _ _ u₀).comp continuous_neg)))))
        exact hcont.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hε]
        calc Real.exp (-lam₂ * t) * (ε * |G₂ (Φ₂ u₀ (-t), h₂ (Φ₂ u₀ (-t)))|)
          _ ≤ Real.exp (-lam₂ * t) * (ε * M_G) := by gcongr; exact hMG₂ _
          _ = ε * M_G * Real.exp (-lam₂ * t) := by ring
    have hbd1 : IntegrableOn (fun t : ℝ ↦ (ε * M_G * d_lam) * (t * Real.exp (-lam₀ * t))) (Ioi 0) :=
      (integrableOn_mul_exp_neg_mul_Ioi_pd hlam₀).const_mul _
    have hbd2 : IntegrableOn (fun t : ℝ ↦ (ε * d_G) * Real.exp (-lam₀ * t)) (Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi_pd hlam₀).const_mul _
    have hbd3 : IntegrableOn (fun t : ℝ ↦ (ε * (L_G : ℝ)) * (Real.exp (-lam₀ * t) *
        gronwallBound 0 (ε * (L_F : ℝ)) (ε * ((L_F : ℝ) * D + d_F)) t)) (Ioi 0) :=
      (integrableOn_exp_neg_mul_gronwallBound (mul_nonneg hε L_F.coe_nonneg) hK_lt).const_mul _
    have hbd4 : IntegrableOn (fun t : ℝ ↦ (ε * (L_G : ℝ) * D) * Real.exp (-lam₀ * t)) (Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi_pd hlam₀).const_mul _
    have hbd := ((hbd1.add hbd2).add hbd3).add hbd4
    have hint : ‖∫ t in Ioi (0 : ℝ),
        Real.exp (-lam₁ * t) * (ε * G₁ (Φ₁ u₀ (-t), h₁ (Φ₁ u₀ (-t)))) -
        Real.exp (-lam₂ * t) * (ε * G₂ (Φ₂ u₀ (-t), h₂ (Φ₂ u₀ (-t))))‖ ≤
        ((ε * M_G * d_lam) * lam₀⁻¹ ^ 2 + (ε * d_G) * lam₀⁻¹) +
          (ε * (L_G : ℝ)) * (∫ t in Ioi (0 : ℝ), Real.exp (-lam₀ * t) *
            gronwallBound 0 (ε * (L_F : ℝ)) (ε * ((L_F : ℝ) * D + d_F)) t) +
          (ε * (L_G : ℝ) * D) * lam₀⁻¹ := by
      calc ‖∫ t in Ioi (0 : ℝ),
            (Real.exp (-lam₁ * t) * (ε * G₁ (Φ₁ u₀ (-t), h₁ (Φ₁ u₀ (-t)))) -
            Real.exp (-lam₂ * t) * (ε * G₂ (Φ₂ u₀ (-t), h₂ (Φ₂ u₀ (-t)))))‖
        _ ≤ ∫ t in Ioi (0 : ℝ),
              ((((ε * M_G * d_lam) * (t * Real.exp (-lam₀ * t)) +
                  (ε * d_G) * Real.exp (-lam₀ * t)) +
                (ε * (L_G : ℝ)) * (Real.exp (-lam₀ * t) *
                  gronwallBound 0 (ε * (L_F : ℝ)) (ε * ((L_F : ℝ) * D + d_F)) t)) +
              (ε * (L_G : ℝ) * D) * Real.exp (-lam₀ * t)) := by
            refine norm_integral_le_of_norm_le hbd ((ae_restrict_mem measurableSet_Ioi).mono
              fun t ht ↦ ?_)
            have ht0 : 0 ≤ t := le_of_lt ht
            rw [Real.norm_eq_abs]
            let p₁ := Φ₁ u₀ (-t)
            let p₂ := Φ₂ u₀ (-t)
            have hsplit : Real.exp (-lam₁ * t) * (ε * G₁ (p₁, h₁ p₁)) -
                Real.exp (-lam₂ * t) * (ε * G₂ (p₂, h₂ p₂)) =
                (Real.exp (-lam₁ * t) - Real.exp (-lam₂ * t)) * (ε * G₂ (p₂, h₂ p₂)) +
                Real.exp (-lam₁ * t) * (ε * (G₁ (p₁, h₁ p₁) - G₂ (p₁, h₁ p₁))) +
                Real.exp (-lam₁ * t) * (ε * (G₂ (p₁, h₁ p₁) - G₂ (p₂, h₂ p₂))) := by ring
            rw [hsplit]
            have h1 : |(Real.exp (-lam₁ * t) - Real.exp (-lam₂ * t)) * (ε * G₂ (p₂, h₂ p₂))| ≤
                (ε * M_G * d_lam) * (t * Real.exp (-lam₀ * t)) := by
              rw [abs_mul, abs_mul, abs_of_nonneg hε]
              calc |Real.exp (-lam₁ * t) - Real.exp (-lam₂ * t)| * (ε * |G₂ (p₂, h₂ p₂)|)
                _ ≤ (t * Real.exp (-lam₀ * t) * |lam₁ - lam₂|) * (ε * M_G) :=
                    mul_le_mul (abs_exp_neg_mul_sub_exp_neg_mul_le hlam₁ hlam₂ ht0)
                      (mul_le_mul_of_nonneg_left (hMG₂ _) hε) (by positivity) (by positivity)
                _ ≤ (t * Real.exp (-lam₀ * t) * d_lam) * (ε * M_G) := by gcongr
                _ = (ε * M_G * d_lam) * (t * Real.exp (-lam₀ * t)) := by ring
            have h2 : |Real.exp (-lam₁ * t) * (ε * (G₁ (p₁, h₁ p₁) - G₂ (p₁, h₁ p₁)))| ≤
                (ε * d_G) * Real.exp (-lam₀ * t) := by
              rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hε]
              have hexp : Real.exp (-lam₁ * t) ≤ Real.exp (-lam₀ * t) :=
                Real.exp_le_exp.mpr (by nlinarith)
              calc Real.exp (-lam₁ * t) * (ε * |G₁ (p₁, h₁ p₁) - G₂ (p₁, h₁ p₁)|)
                _ ≤ Real.exp (-lam₀ * t) * (ε * d_G) :=
                    mul_le_mul hexp (mul_le_mul_of_nonneg_left (hGdiff _) hε) (by positivity)
                      (Real.exp_pos _).le
                _ = (ε * d_G) * Real.exp (-lam₀ * t) := by ring
            have hp_drift : ‖p₁ - p₂‖ ≤
                gronwallBound 0 (ε * (L_F : ℝ)) (ε * ((L_F : ℝ) * D + d_F)) t :=
              dist_slowGraphFlow_sys_le hε hLF₁ hLF₂ hFdiff hh₁ hh₂ u₀ ht0
            have hp_max : dist (p₁, h₁ p₁) (p₂, h₂ p₂) ≤
                gronwallBound 0 (ε * (L_F : ℝ)) (ε * ((L_F : ℝ) * D + d_F)) t + D := by
              rw [Prod.dist_eq, max_le_iff]
              refine ⟨(dist_eq_norm p₁ p₂).symm ▸ le_add_of_le_of_nonneg hp_drift hD_nonneg, ?_⟩
              calc dist (h₁ p₁) (h₂ p₂)
                _ ≤ dist (h₁ p₁) (h₁ p₂) + dist (h₁ p₂) (h₂ p₂) := dist_triangle _ _ _
                _ ≤ ‖p₁ - p₂‖ + D := by
                    gcongr
                    · simpa [dist_eq_norm] using hh₁.dist_le_mul p₁ p₂
                    · exact BoundedContinuousFunction.dist_coe_le_dist p₂
                _ ≤ gronwallBound 0 (ε * (L_F : ℝ)) (ε * ((L_F : ℝ) * D + d_F)) t + D := by gcongr
            have h3 : |Real.exp (-lam₁ * t) * (ε * (G₂ (p₁, h₁ p₁) - G₂ (p₂, h₂ p₂)))| ≤
                (ε * (L_G : ℝ)) * (Real.exp (-lam₀ * t) *
                  gronwallBound 0 (ε * (L_F : ℝ)) (ε * ((L_F : ℝ) * D + d_F)) t) +
                (ε * (L_G : ℝ) * D) * Real.exp (-lam₀ * t) := by
              rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hε]
              have hexp : Real.exp (-lam₁ * t) ≤ Real.exp (-lam₀ * t) :=
                Real.exp_le_exp.mpr (by nlinarith)
              have hG2 : |G₂ (p₁, h₁ p₁) - G₂ (p₂, h₂ p₂)| ≤
                  (L_G : ℝ) * (gronwallBound 0 (ε * (L_F : ℝ)) (ε * ((L_F : ℝ) * D + d_F)) t + D) :=
                (hLG₂.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hp_max L_G.coe_nonneg)
              calc Real.exp (-lam₁ * t) * (ε * |G₂ (p₁, h₁ p₁) - G₂ (p₂, h₂ p₂)|)
                _ ≤ Real.exp (-lam₀ * t) * (ε * ((L_G : ℝ) *
                      (gronwallBound 0 (ε * (L_F : ℝ)) (ε * ((L_F : ℝ) * D + d_F)) t + D))) :=
                    mul_le_mul hexp (mul_le_mul_of_nonneg_left hG2 hε) (by positivity)
                      (Real.exp_pos _).le
                _ = _ := by ring
            exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) h3)).trans
              (by linarith)
        _ = ((ε * M_G * d_lam) * lam₀⁻¹ ^ 2 + (ε * d_G) * lam₀⁻¹) +
              (ε * (L_G : ℝ)) * (∫ t in Ioi (0 : ℝ), Real.exp (-lam₀ * t) *
                gronwallBound 0 (ε * (L_F : ℝ)) (ε * ((L_F : ℝ) * D + d_F)) t) +
              (ε * (L_G : ℝ) * D) * lam₀⁻¹ := by
            have hs1 := integral_add (hbd1.add hbd2 |>.add hbd3) hbd4
            have hs2 := integral_add (hbd1.add hbd2) hbd3
            have hs3 := integral_add hbd1 hbd2
            dsimp only [Pi.add_apply] at hs1 hs2 hs3
            rw [hs1, hs2, hs3,
              integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
              integral_mul_exp_neg_mul_Ioi_pd hlam₀, integral_exp_neg_mul_Ioi_pd hlam₀]
    have hgr_bd := integral_exp_neg_mul_gronwallBound_le hlam₀ (mul_nonneg hε L_F.coe_nonneg)
      hK_half hε hA_nonneg
    have hterm3 : (ε * (L_G : ℝ)) * (2 * ε * ((L_F : ℝ) * D + d_F) / lam₀ ^ 2) ≤
        (1 / 8 : ℝ) * D + ε * (1 / lam₀ * d_F) := by
      have h_lf : (ε * (L_G : ℝ)) * (2 * ε * ((L_F : ℝ) * D) / lam₀ ^ 2) ≤ (1 / 8 : ℝ) * D := by
        have h1a : 2 * ε * (L_G : ℝ) / lam₀ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hlam₀ (by positivity)]
          linarith
        have h1b : ε * (L_F : ℝ) / lam₀ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ hlam₀ (by positivity)]
          nlinarith [hε, L_F.coe_nonneg, L_G.coe_nonneg]
        have h1 : (2 * ε * (L_G : ℝ) / lam₀) * (ε * (L_F : ℝ) / lam₀) ≤
            (1 / 2 : ℝ) * (1 / 4 : ℝ) :=
          mul_le_mul h1a h1b (by positivity) (by positivity)
        calc (ε * (L_G : ℝ)) * (2 * ε * ((L_F : ℝ) * D) / lam₀ ^ 2)
          _ = ((2 * ε * (L_G : ℝ) / lam₀) * (ε * (L_F : ℝ) / lam₀)) * D := by ring
          _ ≤ ((1 / 2 : ℝ) * (1 / 4 : ℝ)) * D := mul_le_mul_of_nonneg_right h1 hD_nonneg
          _ = (1 / 8 : ℝ) * D := by ring
      have h_df : (ε * (L_G : ℝ)) * (2 * ε * d_F / lam₀ ^ 2) ≤ ε * (1 / lam₀ * d_F) := by
        have h1 : 2 * ε * (L_G : ℝ) / lam₀ ≤ 1 := by rw [div_le_one hlam₀]; linarith
        calc (ε * (L_G : ℝ)) * (2 * ε * d_F / lam₀ ^ 2)
          _ = (2 * ε * (L_G : ℝ) / lam₀) * (ε * (1 / lam₀ * d_F)) := by ring
          _ ≤ 1 * (ε * (1 / lam₀ * d_F)) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = ε * (1 / lam₀ * d_F) := one_mul _
      calc (ε * (L_G : ℝ)) * (2 * ε * ((L_F : ℝ) * D + d_F) / lam₀ ^ 2)
        _ = (ε * (L_G : ℝ)) * (2 * ε * ((L_F : ℝ) * D) / lam₀ ^ 2) +
              (ε * (L_G : ℝ)) * (2 * ε * d_F / lam₀ ^ 2) := by ring
        _ ≤ (1 / 8 : ℝ) * D + ε * (1 / lam₀ * d_F) := add_le_add h_lf h_df
    have hterm4 : (ε * (L_G : ℝ) * D) * lam₀⁻¹ ≤ (1 / 4 : ℝ) * D := by
      have h1 : ε * (L_G : ℝ) / lam₀ ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hlam₀ (by positivity)]
        linarith
      calc (ε * (L_G : ℝ) * D) * lam₀⁻¹
        _ = (ε * (L_G : ℝ) / lam₀) * D := by ring
        _ ≤ (1 / 4 : ℝ) * D := mul_le_mul_of_nonneg_right h1 hD_nonneg
    have hm := mul_le_mul_of_nonneg_left hgr_bd (mul_nonneg hε L_G.coe_nonneg)
    have hcomb : ‖∫ t in Ioi (0 : ℝ),
        Real.exp (-lam₁ * t) * (ε * G₁ (Φ₁ u₀ (-t), h₁ (Φ₁ u₀ (-t)))) -
        Real.exp (-lam₂ * t) * (ε * G₂ (Φ₂ u₀ (-t), h₂ (Φ₂ u₀ (-t))))‖ ≤
        (1 / 2 : ℝ) * D + ε * (M_G / lam₀ ^ 2 * d_lam + 1 / lam₀ * d_G + 1 / lam₀ * d_F) := by
      calc ‖∫ t in Ioi (0 : ℝ),
            Real.exp (-lam₁ * t) * (ε * G₁ (Φ₁ u₀ (-t), h₁ (Φ₁ u₀ (-t)))) -
            Real.exp (-lam₂ * t) * (ε * G₂ (Φ₂ u₀ (-t), h₂ (Φ₂ u₀ (-t))))‖
        _ ≤ ((ε * M_G * d_lam) * lam₀⁻¹ ^ 2 + (ε * d_G) * lam₀⁻¹) +
              ((1 / 8 : ℝ) * D + ε * (1 / lam₀ * d_F)) + (1 / 4 : ℝ) * D :=
            hint.trans (add_le_add (add_le_add le_rfl (hm.trans hterm3)) hterm4)
        _ = (3 / 8 : ℝ) * D +
              ε * (M_G / lam₀ ^ 2 * d_lam + 1 / lam₀ * d_G + 1 / lam₀ * d_F) := by ring
        _ ≤ (1 / 2 : ℝ) * D +
              ε * (M_G / lam₀ ^ 2 * d_lam + 1 / lam₀ * d_G + 1 / lam₀ * d_F) := by
            linarith
    rw [hint1, hint2, ← integral_sub hi1 hi2, ← Real.norm_eq_abs]
    exact hcomb
  have hD_le :
      D ≤ (1 / 2 : ℝ) * D + ε * (M_G / lam₀ ^ 2 * d_lam + 1 / lam₀ * d_G + 1 / lam₀ * d_F) := by
    rw [show D = dist h₁ h₂ from rfl, BoundedContinuousFunction.dist_le (by positivity)]
    exact fun u₀ ↦ by simpa [Real.dist_eq] using h_pt u₀
  have hD_final : D ≤ (2 * (M_G + lam₀) / lam₀ ^ 2) * ε * (d_lam + d_F + d_G) := by
    have hD_half : D ≤ 2 * ε * (M_G / lam₀ ^ 2 * d_lam + 1 / lam₀ * d_G + 1 / lam₀ * d_F) := by
      linarith
    have hc1 : M_G / lam₀ ^ 2 ≤ (M_G + lam₀) / lam₀ ^ 2 := by
      gcongr; linarith
    have hc2 : 1 / lam₀ ≤ (M_G + lam₀) / lam₀ ^ 2 := by
      rw [div_le_div_iff₀ hlam₀ (sq_pos_of_pos hlam₀)]
      nlinarith
    have hsum : M_G / lam₀ ^ 2 * d_lam + 1 / lam₀ * d_G + 1 / lam₀ * d_F ≤
        ((M_G + lam₀) / lam₀ ^ 2) * (d_lam + d_F + d_G) := by
      nlinarith
    calc D ≤ 2 * ε * (M_G / lam₀ ^ 2 * d_lam + 1 / lam₀ * d_G + 1 / lam₀ * d_F) := hD_half
      _ ≤ 2 * ε * (((M_G + lam₀) / lam₀ ^ 2) * (d_lam + d_F + d_G)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2 * (M_G + lam₀) / lam₀ ^ 2) * ε * (d_lam + d_F + d_G) := by ring
  have h_eval : |h₁ u - h₂ u| ≤ D := by
    simpa only [Real.dist_eq] using
      (BoundedContinuousFunction.dist_coe_le_dist (f := h₁) (g := h₂) u)
  exact h_eval.trans hD_final

/-- **Uniform $O(\varepsilon^2)$ parameter-Lipschitz sensitivity** of
`Dynamics.slowManifoldRemainder`: under the same hypotheses plus uniform slow-field bounds
`‖Fᵢ p‖ ≤ M_F` and difference Lipschitz bound `LipschitzWith d_GL (fun p ↦ G₁ p - G₂ p)`,
`|r₁ u - r₂ u| ≤ C'_par * ε ^ 2 * (d_lam + d_F + d_G + d_GL)` with
`C'_par = (L_G * (2 * M_F + 4 * M_G + 5 * lam₀) + lam₀ * (M_F + M_G)) / lam₀ ^ 3`. -/
public theorem abs_slowManifoldRemainder_sub_slowManifoldRemainder_le
    {lam₀ lam₁ lam₂ ε M_F M_G d_lam d_F d_G : ℝ} {L_F L_G d_GL : ℝ≥0}
    {F₁ F₂ : U × ℝ → U} {G₁ G₂ : U × ℝ → ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : lam₀ ≤ lam₁) (hlam₂ : lam₀ ≤ lam₂) (hε : 0 ≤ ε)
    (hMF₁ : ∀ p, ‖F₁ p‖ ≤ M_F) (hLF₁ : LipschitzWith L_F F₁) (hLF₂ : LipschitzWith L_F F₂)
    (hMG₁ : ∀ p, |G₁ p| ≤ M_G) (hMG₂ : ∀ p, |G₂ p| ≤ M_G)
    (hLG₁ : LipschitzWith L_G G₁) (hLG₂ : LipschitzWith L_G G₂)
    (h4 : 4 * ε * ((L_F : ℝ) + (L_G : ℝ)) ≤ lam₀)
    (hdlam : |lam₁ - lam₂| ≤ d_lam) (hdF : 0 ≤ d_F) (hFdiff : ∀ p, ‖F₁ p - F₂ p‖ ≤ d_F)
    (hdG : 0 ≤ d_G) (hGdiff : ∀ p, |G₁ p - G₂ p| ≤ d_G)
    (hG_lipdiff : LipschitzWith d_GL (fun p ↦ G₁ p - G₂ p)) (u : U) :
    let r₁ := slowManifoldRemainder F₁ G₁ (hlam₀.trans_le hlam₁) hε hLF₁ hMG₁ hLG₁
      (two_mul_lt_of_four_mul_le hlam₀ hlam₁ hε h4)
    let r₂ := slowManifoldRemainder F₂ G₂ (hlam₀.trans_le hlam₂) hε hLF₂ hMG₂ hLG₂
      (two_mul_lt_of_four_mul_le hlam₀ hlam₂ hε h4)
    |r₁ u - r₂ u| ≤
      (((L_G : ℝ) * (2 * M_F + 4 * M_G + 5 * lam₀) + lam₀ * (M_F + M_G)) / lam₀ ^ 3) *
        ε ^ 2 * (d_lam + d_F + d_G + (d_GL : ℝ)) := by
  intro r₁ r₂
  have hlam₁_pos : 0 < lam₁ := hlam₀.trans_le hlam₁
  have hlam₂_pos : 0 < lam₂ := hlam₀.trans_le hlam₂
  have hsm₁ := two_mul_lt_of_four_mul_le hlam₀ hlam₁ hε h4
  have hsm₂ := two_mul_lt_of_four_mul_le hlam₀ hlam₂ hε h4
  let h₁ := slowManifoldGraph F₁ G₁ hlam₁_pos hε hLF₁ hMG₁ hLG₁ hsm₁
  let h₂ := slowManifoldGraph F₂ G₂ hlam₂_pos hε hLF₂ hMG₂ hLG₂ hsm₂
  have hh₁ := lipschitzWith_one_slowManifoldGraph F₁ G₁ hlam₁_pos hε hLF₁ hMG₁ hLG₁ hsm₁
  have hh₂ := lipschitzWith_one_slowManifoldGraph F₂ G₂ hlam₂_pos hε hLF₂ hMG₂ hLG₂ hsm₂
  have hMF0 : 0 ≤ M_F := (norm_nonneg (F₁ (0, 0))).trans (hMF₁ (0, 0))
  have hMG0 : 0 ≤ M_G := (abs_nonneg (G₁ (0, 0))).trans (hMG₁ (0, 0))
  have hdlam0 : 0 ≤ d_lam := (abs_nonneg _).trans hdlam
  let Φ₁ := ODE.globalSolution (fun x ↦ ε • F₁ (x, h₁ x))
    (lipschitzWith_slowGraphField hε hLF₁ hh₁)
  let Φ₂ := ODE.globalSolution (fun x ↦ ε • F₂ (x, h₂ x))
    (lipschitzWith_slowGraphField hε hLF₂ hh₂)
  have hΦ₁_drift : ∀ t ≥ (0 : ℝ), ‖Φ₁ u (-t) - u‖ ≤ ε * M_F * t := by
    intro t ht
    have hint := ODE.globalSolution_eq_integral (fun x ↦ ε • F₁ (x, h₁ x))
      (lipschitzWith_slowGraphField hε hLF₁ hh₁) u (-t)
    change Φ₁ u (-t) = u + ∫ s in (0 : ℝ)..(-t), ε • F₁ (Φ₁ u s, h₁ (Φ₁ u s)) at hint
    rw [hint, add_sub_cancel_left]
    have hle : ‖∫ s in (0 : ℝ)..(-t), ε • F₁ (Φ₁ u s, h₁ (Φ₁ u s))‖ ≤
        ∫ s in (-t)..(0 : ℝ), ε * M_F := by
      rw [intervalIntegral.integral_symm (-t) 0, norm_neg]
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) (ae_of_all _ fun s _ ↦ ?_)
        intervalIntegrable_const
      rw [norm_smul, Real.norm_of_nonneg hε]
      exact mul_le_mul_of_nonneg_left (hMF₁ _) hε
    have hconst : ∫ s in (-t)..(0 : ℝ), ε * M_F = ε * M_F * t := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
      ring
    exact hle.trans_eq hconst
  have hD_le : dist h₁ h₂ ≤ (2 * (M_G + lam₀) / lam₀ ^ 2) * ε * (d_lam + d_F + d_G) := by
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro u₀
    simpa [Real.dist_eq] using abs_slowManifoldGraph_sub_slowManifoldGraph_le hlam₀ hlam₁ hlam₂ hε
      hLF₁ hLF₂ hMG₁ hMG₂ hLG₁ hLG₂ h4 hdlam hdF hFdiff hdG hGdiff u₀
  let D : ℝ := dist h₁ h₂
  let A : ℝ := (L_F : ℝ) * D + d_F
  have hD_nn : 0 ≤ D := dist_nonneg
  have hA_nn : 0 ≤ A := by positivity
  have hK_half : ε * (L_F : ℝ) ≤ lam₀ / 2 := by
    nlinarith [hε, L_F.coe_nonneg, L_G.coe_nonneg]
  have hK_lt : ε * (L_F : ℝ) < lam₀ := hK_half.trans_lt (half_lt_self hlam₀)
  have hint_r1 := slowManifoldRemainder_eq_integral F₁ G₁ hlam₁_pos hε hLF₁ hMG₁ hLG₁ hsm₁ u
  have hint_r2 := slowManifoldRemainder_eq_integral F₂ G₂ hlam₂_pos hε hLF₂ hMG₂ hLG₂ hsm₂ u
  dsimp only at hint_r1 hint_r2
  have hi1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam₁ * t) *
      (ε * (G₁ (Φ₁ u (-t), h₁ (Φ₁ u (-t))) - G₁ (u, 0)))) (Ioi 0) := by
    refine ((integrableOn_exp_neg_mul_Ioi_pd hlam₁_pos).const_mul (ε * (2 * M_G))).mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.mul ((hLG₁.continuous.comp (((ODE.continuous_globalSolution_apply _ _
          u).comp continuous_neg).prodMk (h₁.continuous.comp
            ((ODE.continuous_globalSolution_apply _ _ u).comp continuous_neg)))).sub
          continuous_const))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hε]
      have hsub : |G₁ (Φ₁ u (-t), h₁ (Φ₁ u (-t))) - G₁ (u, 0)| ≤ 2 * M_G := by
        have htri := abs_sub (G₁ (Φ₁ u (-t), h₁ (Φ₁ u (-t)))) (G₁ (u, 0))
        linarith [hMG₁ (Φ₁ u (-t), h₁ (Φ₁ u (-t))), hMG₁ (u, 0)]
      calc Real.exp (-lam₁ * t) * (ε * |G₁ (Φ₁ u (-t), h₁ (Φ₁ u (-t))) - G₁ (u, 0)|)
        _ ≤ Real.exp (-lam₁ * t) * (ε * (2 * M_G)) := by gcongr
        _ = ε * (2 * M_G) * Real.exp (-lam₁ * t) := by ring
  have hi2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam₂ * t) *
      (ε * (G₂ (Φ₂ u (-t), h₂ (Φ₂ u (-t))) - G₂ (u, 0)))) (Ioi 0) := by
    refine ((integrableOn_exp_neg_mul_Ioi_pd hlam₂_pos).const_mul (ε * (2 * M_G))).mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.mul ((hLG₂.continuous.comp (((ODE.continuous_globalSolution_apply _ _
          u).comp continuous_neg).prodMk (h₂.continuous.comp
            ((ODE.continuous_globalSolution_apply _ _ u).comp continuous_neg)))).sub
          continuous_const))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hε]
      have hsub : |G₂ (Φ₂ u (-t), h₂ (Φ₂ u (-t))) - G₂ (u, 0)| ≤ 2 * M_G := by
        have htri := abs_sub (G₂ (Φ₂ u (-t), h₂ (Φ₂ u (-t)))) (G₂ (u, 0))
        linarith [hMG₂ (Φ₂ u (-t), h₂ (Φ₂ u (-t))), hMG₂ (u, 0)]
      calc Real.exp (-lam₂ * t) * (ε * |G₂ (Φ₂ u (-t), h₂ (Φ₂ u (-t))) - G₂ (u, 0)|)
        _ ≤ Real.exp (-lam₂ * t) * (ε * (2 * M_G)) := by gcongr
        _ = ε * (2 * M_G) * Real.exp (-lam₂ * t) := by ring
  have hbd_A1 : IntegrableOn (fun t : ℝ ↦
      (ε ^ 2 * d_lam * (L_G : ℝ) * M_F) * (t ^ 2 * Real.exp (-lam₀ * t))) (Ioi 0) :=
    (integrableOn_sq_mul_exp_neg_mul_Ioi_pd hlam₀).const_mul _
  have hbd_A2 : IntegrableOn (fun t : ℝ ↦
      (ε ^ 2 * d_lam * (L_G : ℝ) * M_G / lam₀) * (t * Real.exp (-lam₀ * t))) (Ioi 0) :=
    (integrableOn_mul_exp_neg_mul_Ioi_pd hlam₀).const_mul _
  have hbd_B1a : IntegrableOn (fun t : ℝ ↦
      (ε ^ 2 * (d_GL : ℝ) * M_F) * (t * Real.exp (-lam₀ * t))) (Ioi 0) :=
    (integrableOn_mul_exp_neg_mul_Ioi_pd hlam₀).const_mul _
  have hbd_B1b : IntegrableOn (fun t : ℝ ↦
      (ε ^ 2 * (d_GL : ℝ) * M_G / lam₀) * Real.exp (-lam₀ * t)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi_pd hlam₀).const_mul _
  have hbd_B2a : IntegrableOn (fun t : ℝ ↦ (ε * (L_G : ℝ)) *
      (Real.exp (-lam₀ * t) * gronwallBound 0 (ε * (L_F : ℝ)) (ε * A) t)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_gronwallBound (mul_nonneg hε L_F.coe_nonneg) hK_lt).const_mul _
  have hbd_B2b : IntegrableOn (fun t : ℝ ↦ (ε * (L_G : ℝ) * D) * Real.exp (-lam₀ * t)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi_pd hlam₀).const_mul _
  have hbd := ((((hbd_A1.add hbd_A2).add hbd_B1a).add hbd_B1b).add hbd_B2a).add hbd_B2b
  have hint : ‖∫ t in Ioi (0 : ℝ),
      Real.exp (-lam₁ * t) * (ε * (G₁ (Φ₁ u (-t), h₁ (Φ₁ u (-t))) - G₁ (u, 0))) -
      Real.exp (-lam₂ * t) * (ε * (G₂ (Φ₂ u (-t), h₂ (Φ₂ u (-t))) - G₂ (u, 0)))‖ ≤
      ((((ε ^ 2 * d_lam * (L_G : ℝ) * M_F) * (2 / lam₀ ^ 3) +
          (ε ^ 2 * d_lam * (L_G : ℝ) * M_G / lam₀) * lam₀⁻¹ ^ 2 +
          (ε ^ 2 * (d_GL : ℝ) * M_F) * lam₀⁻¹ ^ 2 +
          (ε ^ 2 * (d_GL : ℝ) * M_G / lam₀) * lam₀⁻¹) +
        (ε * (L_G : ℝ)) * (∫ t in Ioi (0 : ℝ), Real.exp (-lam₀ * t) *
          gronwallBound 0 (ε * (L_F : ℝ)) (ε * A) t)) +
        (ε * (L_G : ℝ) * D) * lam₀⁻¹) := by
    calc ‖∫ t in Ioi (0 : ℝ),
          (Real.exp (-lam₁ * t) * (ε * (G₁ (Φ₁ u (-t), h₁ (Φ₁ u (-t))) - G₁ (u, 0))) -
          Real.exp (-lam₂ * t) * (ε * (G₂ (Φ₂ u (-t), h₂ (Φ₂ u (-t))) - G₂ (u, 0))))‖
      _ ≤ ∫ t in Ioi (0 : ℝ),
            ((((((ε ^ 2 * d_lam * (L_G : ℝ) * M_F) * (t ^ 2 * Real.exp (-lam₀ * t)) +
                (ε ^ 2 * d_lam * (L_G : ℝ) * M_G / lam₀) * (t * Real.exp (-lam₀ * t))) +
                (ε ^ 2 * (d_GL : ℝ) * M_F) * (t * Real.exp (-lam₀ * t))) +
                (ε ^ 2 * (d_GL : ℝ) * M_G / lam₀) * Real.exp (-lam₀ * t)) +
                (ε * (L_G : ℝ)) * (Real.exp (-lam₀ * t) *
                  gronwallBound 0 (ε * (L_F : ℝ)) (ε * A) t)) +
              (ε * (L_G : ℝ) * D) * Real.exp (-lam₀ * t)) := by
          refine norm_integral_le_of_norm_le hbd ((ae_restrict_mem measurableSet_Ioi).mono
            fun t ht ↦ ?_)
          have ht0 : 0 ≤ t := le_of_lt ht
          rw [Real.norm_eq_abs]
          let p₁ := Φ₁ u (-t)
          let p₂ := Φ₂ u (-t)
          let D₁ : ℝ := G₁ (p₁, h₁ p₁) - G₁ (u, 0)
          let D₂ : ℝ := G₂ (p₂, h₂ p₂) - G₂ (u, 0)
          have hsplit : Real.exp (-lam₁ * t) * (ε * D₁) - Real.exp (-lam₂ * t) * (ε * D₂) =
              (Real.exp (-lam₁ * t) - Real.exp (-lam₂ * t)) * (ε * D₁) +
              Real.exp (-lam₂ * t) * (ε * ((G₁ (p₁, h₁ p₁) - G₂ (p₁, h₁ p₁)) -
                (G₁ (u, 0) - G₂ (u, 0)))) +
              Real.exp (-lam₂ * t) * (ε * (G₂ (p₁, h₁ p₁) - G₂ (p₂, h₂ p₂))) := by
            dsimp only [D₁, D₂]
            ring
          rw [hsplit]
          have hp1_drift : ‖p₁ - u‖ ≤ ε * M_F * t := hΦ₁_drift t ht0
          have hq1_bd : |h₁ p₁| ≤ ε * M_G / lam₀ :=
            (abs_slowManifoldGraph_le F₁ G₁ hlam₁_pos hε hLF₁ hMG₁ hLG₁ hsm₁ p₁).trans
              (div_le_div_of_nonneg_left (mul_nonneg hε hMG0) hlam₀ hlam₁)
          have hD1_bd : |D₁| ≤ (L_G : ℝ) * (ε * M_F * t + ε * M_G / lam₀) := by
            have hmax : dist (p₁, h₁ p₁) (u, (0 : ℝ)) ≤ ε * M_F * t + ε * M_G / lam₀ := by
              rw [Prod.dist_eq, max_le_iff]
              refine ⟨?_, ?_⟩
              · rw [dist_eq_norm]
                exact le_add_of_le_of_nonneg hp1_drift (by positivity)
              · rw [dist_zero_right, Real.norm_eq_abs]
                exact le_add_of_nonneg_of_le (by positivity) hq1_bd
            exact (hLG₁.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hmax L_G.coe_nonneg)
          have hA_bd : |(Real.exp (-lam₁ * t) - Real.exp (-lam₂ * t)) * (ε * D₁)| ≤
              (ε ^ 2 * d_lam * (L_G : ℝ) * M_F) * (t ^ 2 * Real.exp (-lam₀ * t)) +
              (ε ^ 2 * d_lam * (L_G : ℝ) * M_G / lam₀) * (t * Real.exp (-lam₀ * t)) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hε]
            calc |Real.exp (-lam₁ * t) - Real.exp (-lam₂ * t)| * (ε * |D₁|)
              _ ≤ (t * Real.exp (-lam₀ * t) * d_lam) *
                    (ε * ((L_G : ℝ) * (ε * M_F * t + ε * M_G / lam₀))) :=
                  mul_le_mul ((abs_exp_neg_mul_sub_exp_neg_mul_le hlam₁ hlam₂ ht0).trans
                    (mul_le_mul_of_nonneg_left hdlam (mul_nonneg ht0 (Real.exp_pos _).le)))
                    (mul_le_mul_of_nonneg_left hD1_bd hε) (by positivity) (by positivity)
              _ = _ := by ring
          have hexp2 : Real.exp (-lam₂ * t) ≤ Real.exp (-lam₀ * t) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hB1_bd : |Real.exp (-lam₂ * t) * (ε * ((G₁ (p₁, h₁ p₁) - G₂ (p₁, h₁ p₁)) -
              (G₁ (u, 0) - G₂ (u, 0))))| ≤
              (ε ^ 2 * (d_GL : ℝ) * M_F) * (t * Real.exp (-lam₀ * t)) +
              (ε ^ 2 * (d_GL : ℝ) * M_G / lam₀) * Real.exp (-lam₀ * t) := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hε]
            have hmax : dist (p₁, h₁ p₁) (u, (0 : ℝ)) ≤ ε * M_F * t + ε * M_G / lam₀ := by
              rw [Prod.dist_eq, max_le_iff]
              refine ⟨?_, ?_⟩
              · rw [dist_eq_norm]
                exact le_add_of_le_of_nonneg hp1_drift (by positivity)
              · rw [dist_zero_right, Real.norm_eq_abs]
                exact le_add_of_nonneg_of_le (by positivity) hq1_bd
            have hlip : |(G₁ (p₁, h₁ p₁) - G₂ (p₁, h₁ p₁)) - (G₁ (u, 0) - G₂ (u, 0))| ≤
                (d_GL : ℝ) * (ε * M_F * t + ε * M_G / lam₀) :=
              (hG_lipdiff.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hmax d_GL.coe_nonneg)
            calc Real.exp (-lam₂ * t) *
                  (ε * |(G₁ (p₁, h₁ p₁) - G₂ (p₁, h₁ p₁)) - (G₁ (u, 0) - G₂ (u, 0))|)
              _ ≤ Real.exp (-lam₀ * t) * (ε * ((d_GL : ℝ) * (ε * M_F * t + ε * M_G / lam₀))) :=
                  mul_le_mul hexp2 (mul_le_mul_of_nonneg_left hlip hε) (by positivity)
                    (Real.exp_pos _).le
              _ = _ := by ring
          have hp_drift : ‖p₁ - p₂‖ ≤ gronwallBound 0 (ε * (L_F : ℝ)) (ε * A) t :=
            dist_slowGraphFlow_sys_le hε hLF₁ hLF₂ hFdiff hh₁ hh₂ u ht0
          have hp_max : dist (p₁, h₁ p₁) (p₂, h₂ p₂) ≤
              gronwallBound 0 (ε * (L_F : ℝ)) (ε * A) t + D := by
            rw [Prod.dist_eq, max_le_iff]
            refine ⟨(dist_eq_norm p₁ p₂).symm ▸ le_add_of_le_of_nonneg hp_drift hD_nn, ?_⟩
            calc dist (h₁ p₁) (h₂ p₂)
              _ ≤ dist (h₁ p₁) (h₁ p₂) + dist (h₁ p₂) (h₂ p₂) := dist_triangle _ _ _
              _ ≤ ‖p₁ - p₂‖ + D := by
                  gcongr
                  · simpa [dist_eq_norm] using hh₁.dist_le_mul p₁ p₂
                  · exact BoundedContinuousFunction.dist_coe_le_dist p₂
              _ ≤ gronwallBound 0 (ε * (L_F : ℝ)) (ε * A) t + D := by gcongr
          have hB2_bd : |Real.exp (-lam₂ * t) * (ε * (G₂ (p₁, h₁ p₁) - G₂ (p₂, h₂ p₂)))| ≤
              (ε * (L_G : ℝ)) *
                (Real.exp (-lam₀ * t) * gronwallBound 0 (ε * (L_F : ℝ)) (ε * A) t) +
              (ε * (L_G : ℝ) * D) * Real.exp (-lam₀ * t) := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hε]
            have hG2 : |G₂ (p₁, h₁ p₁) - G₂ (p₂, h₂ p₂)| ≤
                (L_G : ℝ) * (gronwallBound 0 (ε * (L_F : ℝ)) (ε * A) t + D) :=
              (hLG₂.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hp_max L_G.coe_nonneg)
            calc Real.exp (-lam₂ * t) * (ε * |G₂ (p₁, h₁ p₁) - G₂ (p₂, h₂ p₂)|)
              _ ≤ Real.exp (-lam₀ * t) * (ε * ((L_G : ℝ) *
                    (gronwallBound 0 (ε * (L_F : ℝ)) (ε * A) t + D))) :=
                  mul_le_mul hexp2 (mul_le_mul_of_nonneg_left hG2 hε) (by positivity)
                    (Real.exp_pos _).le
              _ = _ := by ring
          exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hB2_bd)).trans
            (by linarith)
      _ = ((((ε ^ 2 * d_lam * (L_G : ℝ) * M_F) * (2 / lam₀ ^ 3) +
              (ε ^ 2 * d_lam * (L_G : ℝ) * M_G / lam₀) * lam₀⁻¹ ^ 2 +
              (ε ^ 2 * (d_GL : ℝ) * M_F) * lam₀⁻¹ ^ 2 +
              (ε ^ 2 * (d_GL : ℝ) * M_G / lam₀) * lam₀⁻¹) +
            (ε * (L_G : ℝ)) * (∫ t in Ioi (0 : ℝ), Real.exp (-lam₀ * t) *
              gronwallBound 0 (ε * (L_F : ℝ)) (ε * A) t)) +
            (ε * (L_G : ℝ) * D) * lam₀⁻¹) := by
          have hs1 := integral_add
            ((((hbd_A1.add hbd_A2).add hbd_B1a).add hbd_B1b).add hbd_B2a) hbd_B2b
          have hs2 := integral_add
            (((hbd_A1.add hbd_A2).add hbd_B1a).add hbd_B1b) hbd_B2a
          have hs3 := integral_add ((hbd_A1.add hbd_A2).add hbd_B1a) hbd_B1b
          have hs4 := integral_add (hbd_A1.add hbd_A2) hbd_B1a
          have hs5 := integral_add hbd_A1 hbd_A2
          dsimp only [Pi.add_apply] at hs1 hs2 hs3 hs4 hs5
          rw [hs1, hs2, hs3, hs4, hs5,
            integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
            integral_const_mul, integral_const_mul,
            integral_sq_mul_exp_neg_mul_Ioi_pd hlam₀, integral_mul_exp_neg_mul_Ioi_pd hlam₀,
            integral_exp_neg_mul_Ioi_pd hlam₀]
  have hgr_bd := integral_exp_neg_mul_gronwallBound_le hlam₀ (mul_nonneg hε L_F.coe_nonneg)
    hK_half hε hA_nn
  have hA_bd : A ≤ ((M_G + 3 * lam₀) / (2 * lam₀)) * (d_lam + d_F + d_G) := by
    have hLF_eps : (L_F : ℝ) * ε ≤ lam₀ / 4 := by
      nlinarith [hε, L_F.coe_nonneg, L_G.coe_nonneg]
    have h1 : (L_F : ℝ) * D ≤ ((M_G + lam₀) / (2 * lam₀)) * (d_lam + d_F + d_G) := by
      calc (L_F : ℝ) * D
        _ ≤ (L_F : ℝ) * ((2 * (M_G + lam₀) / lam₀ ^ 2) * ε * (d_lam + d_F + d_G)) :=
            mul_le_mul_of_nonneg_left hD_le L_F.coe_nonneg
        _ = ((L_F : ℝ) * ε) * (2 * (M_G + lam₀) / lam₀ ^ 2) * (d_lam + d_F + d_G) := by ring
        _ ≤ (lam₀ / 4) * (2 * (M_G + lam₀) / lam₀ ^ 2) * (d_lam + d_F + d_G) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hLF_eps (by positivity)) (by positivity)
        _ = ((M_G + lam₀) / (2 * lam₀)) * (d_lam + d_F + d_G) := by
            field_simp [hlam₀.ne']; ring
    have h2 : d_F ≤ 1 * (d_lam + d_F + d_G) := by linarith
    calc A = (L_F : ℝ) * D + d_F := rfl
      _ ≤ ((M_G + lam₀) / (2 * lam₀)) * (d_lam + d_F + d_G) + 1 * (d_lam + d_F + d_G) :=
          add_le_add h1 h2
      _ = ((M_G + 3 * lam₀) / (2 * lam₀)) * (d_lam + d_F + d_G) := by
          field_simp [hlam₀.ne']; ring
  have hB2 : (ε * (L_G : ℝ)) * (2 * ε * A / lam₀ ^ 2) + (ε * (L_G : ℝ) * D) * lam₀⁻¹ ≤
      ((L_G : ℝ) * (3 * M_G + 5 * lam₀) / lam₀ ^ 3) * ε ^ 2 * (d_lam + d_F + d_G) := by
    have hp1 : (ε * (L_G : ℝ)) * (2 * ε * A / lam₀ ^ 2) ≤
        ((L_G : ℝ) * (M_G + 3 * lam₀) / lam₀ ^ 3) * ε ^ 2 * (d_lam + d_F + d_G) := by
      calc (ε * (L_G : ℝ)) * (2 * ε * A / lam₀ ^ 2)
        _ = 2 * (L_G : ℝ) / lam₀ ^ 2 * ε ^ 2 * A := by ring
        _ ≤ 2 * (L_G : ℝ) / lam₀ ^ 2 * ε ^ 2 *
              (((M_G + 3 * lam₀) / (2 * lam₀)) * (d_lam + d_F + d_G)) :=
            mul_le_mul_of_nonneg_left hA_bd (by positivity)
        _ = ((L_G : ℝ) * (M_G + 3 * lam₀) / lam₀ ^ 3) * ε ^ 2 * (d_lam + d_F + d_G) := by
            field_simp [hlam₀.ne']
    have hp2 : (ε * (L_G : ℝ) * D) * lam₀⁻¹ ≤
        ((L_G : ℝ) * (2 * M_G + 2 * lam₀) / lam₀ ^ 3) * ε ^ 2 * (d_lam + d_F + d_G) := by
      calc (ε * (L_G : ℝ) * D) * lam₀⁻¹
        _ = (ε * (L_G : ℝ) * lam₀⁻¹) * D := by ring
        _ ≤ (ε * (L_G : ℝ) * lam₀⁻¹) *
              ((2 * (M_G + lam₀) / lam₀ ^ 2) * ε * (d_lam + d_F + d_G)) :=
            mul_le_mul_of_nonneg_left hD_le (by positivity)
        _ = ((L_G : ℝ) * (2 * M_G + 2 * lam₀) / lam₀ ^ 3) * ε ^ 2 * (d_lam + d_F + d_G) := by
            field_simp [hlam₀.ne']
    exact (add_le_add hp1 hp2).trans_eq (by ring)
  have hm := mul_le_mul_of_nonneg_left hgr_bd (mul_nonneg hε L_G.coe_nonneg)
  let C_par : ℝ := ((L_G : ℝ) * (2 * M_F + 4 * M_G + 5 * lam₀) + lam₀ * (M_F + M_G)) / lam₀ ^ 3
  have hcomb : ‖∫ t in Ioi (0 : ℝ),
      Real.exp (-lam₁ * t) * (ε * (G₁ (Φ₁ u (-t), h₁ (Φ₁ u (-t))) - G₁ (u, 0))) -
      Real.exp (-lam₂ * t) * (ε * (G₂ (Φ₂ u (-t), h₂ (Φ₂ u (-t))) - G₂ (u, 0)))‖ ≤
      ((L_G : ℝ) * (2 * M_F + M_G) / lam₀ ^ 3) * ε ^ 2 * d_lam +
      (lam₀ * (M_F + M_G) / lam₀ ^ 3) * ε ^ 2 * (d_GL : ℝ) +
      ((L_G : ℝ) * (3 * M_G + 5 * lam₀) / lam₀ ^ 3) * ε ^ 2 * (d_lam + d_F + d_G) := by
    calc ‖∫ t in Ioi (0 : ℝ),
          Real.exp (-lam₁ * t) * (ε * (G₁ (Φ₁ u (-t), h₁ (Φ₁ u (-t))) - G₁ (u, 0))) -
          Real.exp (-lam₂ * t) * (ε * (G₂ (Φ₂ u (-t), h₂ (Φ₂ u (-t))) - G₂ (u, 0)))‖
      _ ≤ ((((ε ^ 2 * d_lam * (L_G : ℝ) * M_F) * (2 / lam₀ ^ 3) +
              (ε ^ 2 * d_lam * (L_G : ℝ) * M_G / lam₀) * lam₀⁻¹ ^ 2 +
              (ε ^ 2 * (d_GL : ℝ) * M_F) * lam₀⁻¹ ^ 2 +
              (ε ^ 2 * (d_GL : ℝ) * M_G / lam₀) * lam₀⁻¹) +
              (ε * (L_G : ℝ)) * (2 * ε * A / lam₀ ^ 2)) +
              (ε * (L_G : ℝ) * D) * lam₀⁻¹) :=
          hint.trans (add_le_add (add_le_add le_rfl hm) le_rfl)
      _ = ((ε ^ 2 * d_lam * (L_G : ℝ) * M_F) * (2 / lam₀ ^ 3) +
            (ε ^ 2 * d_lam * (L_G : ℝ) * M_G / lam₀) * lam₀⁻¹ ^ 2 +
            (ε ^ 2 * (d_GL : ℝ) * M_F) * lam₀⁻¹ ^ 2 +
            (ε ^ 2 * (d_GL : ℝ) * M_G / lam₀) * lam₀⁻¹) +
            ((ε * (L_G : ℝ)) * (2 * ε * A / lam₀ ^ 2) + (ε * (L_G : ℝ) * D) * lam₀⁻¹) := by
          ring
      _ ≤ ((ε ^ 2 * d_lam * (L_G : ℝ) * M_F) * (2 / lam₀ ^ 3) +
            (ε ^ 2 * d_lam * (L_G : ℝ) * M_G / lam₀) * lam₀⁻¹ ^ 2 +
            (ε ^ 2 * (d_GL : ℝ) * M_F) * lam₀⁻¹ ^ 2 +
            (ε ^ 2 * (d_GL : ℝ) * M_G / lam₀) * lam₀⁻¹) +
            ((L_G : ℝ) * (3 * M_G + 5 * lam₀) / lam₀ ^ 3) * ε ^ 2 * (d_lam + d_F + d_G) :=
          add_le_add le_rfl hB2
      _ = ((L_G : ℝ) * (2 * M_F + M_G) / lam₀ ^ 3) * ε ^ 2 * d_lam +
            (lam₀ * (M_F + M_G) / lam₀ ^ 3) * ε ^ 2 * (d_GL : ℝ) +
            ((L_G : ℝ) * (3 * M_G + 5 * lam₀) / lam₀ ^ 3) * ε ^ 2 * (d_lam + d_F + d_G) := by
          field_simp [hlam₀.ne']
          ring
  have hc_sum :
      ((L_G : ℝ) * (2 * M_F + M_G) / lam₀ ^ 3) * ε ^ 2 * d_lam +
      (lam₀ * (M_F + M_G) / lam₀ ^ 3) * ε ^ 2 * (d_GL : ℝ) +
      ((L_G : ℝ) * (3 * M_G + 5 * lam₀) / lam₀ ^ 3) * ε ^ 2 * (d_lam + d_F + d_G) ≤
      C_par * ε ^ 2 * (d_lam + d_F + d_G + (d_GL : ℝ)) := by
    have h1 : ((L_G : ℝ) * (2 * M_F + 4 * M_G + 5 * lam₀) / lam₀ ^ 3) * (ε ^ 2 * d_lam) ≤
        C_par * (ε ^ 2 * d_lam) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      dsimp only [C_par]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith [mul_nonneg hlam₀.le (add_nonneg hMF0 hMG0)]
    have h2 : ((L_G : ℝ) * (3 * M_G + 5 * lam₀) / lam₀ ^ 3) * (ε ^ 2 * (d_F + d_G)) ≤
        C_par * (ε ^ 2 * (d_F + d_G)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      dsimp only [C_par]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith [mul_nonneg L_G.coe_nonneg hMF0, mul_nonneg L_G.coe_nonneg hMG0,
        mul_nonneg hlam₀.le (add_nonneg hMF0 hMG0)]
    have h3 : (lam₀ * (M_F + M_G) / lam₀ ^ 3) * (ε ^ 2 * (d_GL : ℝ)) ≤
        C_par * (ε ^ 2 * (d_GL : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      dsimp only [C_par]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith [mul_nonneg L_G.coe_nonneg hMF0, mul_nonneg L_G.coe_nonneg hMG0,
        mul_nonneg L_G.coe_nonneg hlam₀.le]
    calc ((L_G : ℝ) * (2 * M_F + M_G) / lam₀ ^ 3) * ε ^ 2 * d_lam +
          (lam₀ * (M_F + M_G) / lam₀ ^ 3) * ε ^ 2 * (d_GL : ℝ) +
          ((L_G : ℝ) * (3 * M_G + 5 * lam₀) / lam₀ ^ 3) * ε ^ 2 * (d_lam + d_F + d_G)
      _ = ((L_G : ℝ) * (2 * M_F + 4 * M_G + 5 * lam₀) / lam₀ ^ 3) * (ε ^ 2 * d_lam) +
            ((L_G : ℝ) * (3 * M_G + 5 * lam₀) / lam₀ ^ 3) * (ε ^ 2 * (d_F + d_G)) +
            (lam₀ * (M_F + M_G) / lam₀ ^ 3) * (ε ^ 2 * (d_GL : ℝ)) := by ring
      _ ≤ C_par * (ε ^ 2 * d_lam) + C_par * (ε ^ 2 * (d_F + d_G)) +
            C_par * (ε ^ 2 * (d_GL : ℝ)) := add_le_add (add_le_add h1 h2) h3
      _ = C_par * ε ^ 2 * (d_lam + d_F + d_G + (d_GL : ℝ)) := by ring
  dsimp only [r₁, r₂]
  rw [hint_r1, hint_r2, ← integral_sub hi1 hi2, ← Real.norm_eq_abs]
  exact hcomb.trans hc_sum

end ParameterSensitivity

end Dynamics
