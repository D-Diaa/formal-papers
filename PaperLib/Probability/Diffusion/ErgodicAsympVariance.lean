module

public import PaperLib.Probability.Diffusion.PoincareSpectralGap

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Asymptotic Variance for Stationary Additive Functionals of Ergodic 1D Diffusions

Connects the Green–Kubo integral of the reversible $L^2(\pi)$ diffusion semigroup
`ergodicDiffusionL2Op` to the limiting scaled variance of additive functionals
$t \mapsto \int_0^t g(\omega_r)\,\mathrm{d}r$ under the stationary path law
`stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) (ergodicDiffusionPathLaw b σ)`:

1. **Green–Kubo asymptotic variance (`ergodicAsympVarSqLp`)**:
   $$\sigma^2(u) := 2 \int_0^\infty \langle u, P_r u \rangle_\pi\,\mathrm{d}r.$$
   Using `norm_ergodicDiffusionL2Op_le_exp_of_inner_constOne_eq_zero`, the integrand
   $r \mapsto \langle u, P_r u \rangle_\pi = \|P_{r/2} u\|^2$ is nonnegative, antitone on
   $[0, \infty)$, and bounded by $e^{-r / C_P} \|u\|^2$ for $u \in \mathbf{1}^\perp$.
   This yields the Poincaré variance upper bound $\sigma^2(u) \le 2 C_P \|u\|^2$ and the
   local Lipschitz continuity estimate
   $|\sigma^2(u) - \sigma^2(v)| \le 2 C_P (\|u\| + \|v\|) \|u - v\|$.
2. **Stationary two-point covariance**: for bounded measurable $g$ and $0 \le r \le q$,
   $$\mathbb{E}_\pi[g(\omega_r) g(\omega_q)] = \langle g, P_{q - r} g \rangle_\pi.$$
3. **Scaled additive-functional variance limit**: for bounded measurable mean-zero $g$,
   $$s^{-1}\,\mathrm{Var}_{\mathbb{P}_\pi}\!\left(\int_0^s g(\omega_r)\,\mathrm{d}r\right)
     = 2 \int_0^\infty \max(1 - u / s, 0)\,\langle g, P_u g \rangle_\pi\,\mathrm{d}u
     \xrightarrow[s \to \infty]{} \sigma^2(g).$$

## Main declarations

* `PaperLib.ProbabilityTheory.ergodicAsympVarSqLp`
* `PaperLib.ProbabilityTheory.inner_ergodicDiffusionL2Op_self_eq_norm_sq`
* `PaperLib.ProbabilityTheory.antitoneOn_inner_ergodicDiffusionL2Op`
* `PaperLib.ProbabilityTheory.inner_ergodicDiffusionL2Op_le_exp`
* `PaperLib.ProbabilityTheory.integrableOn_inner_ergodicDiffusionL2Op`
* `PaperLib.ProbabilityTheory.ergodicAsympVarSqLp_nonneg`
* `PaperLib.ProbabilityTheory.ergodicAsympVarSqLp_le_poincare`
* `PaperLib.ProbabilityTheory.abs_ergodicAsympVarSqLp_sub_le`
* `PaperLib.ProbabilityTheory.integral_eval_mul_eval_stationary_ergodic`
* `PaperLib.ProbabilityTheory.tendsto_inv_mul_variance_integral_ergodic`

## References

* C. Kipnis and S. R. S. Varadhan, *Central limit theorem for additive functionals of reversible
  Markov processes and applications to simple exclusions*, Comm. Math. Phys. 104 (1986), 1–19.
* F. Gao, A. Guillin, and L. Wu, *Bernstein-type concentration inequalities for symmetric Markov
  processes*, Theory Probab. Appl. 58 (2014), no. 3, 358–382.
* C. Aeckerle-Willems and C. Strauch, *Concentration of scalar ergodic diffusions and some
  statistical implications*, Ann. Inst. Henri Poincaré Probab. Stat. 57 (2021), no. 4, 1857–1887.

* `\label{sec:ergodic-asymp-variance}`: module overview.
* `\label{def:ergodic-asymp-var-sq}`: `ergodicAsympVarSqLp` and regularity/Poincaré bounds.
* `\label{thm:ergodic-asymp-var-limit}`:
  `integral_eval_mul_eval_stationary_ergodic`, `tendsto_inv_mul_variance_integral_ergodic`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section GreenKubo

private lemma integrableOn_exp_neg_mul_Ioi' {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-(lam * r))) (Ioi (0 : ℝ)) volume := by
  have h1 := integrableOn_exp_mul_Ioi (a := -lam) (by linarith) (0 : ℝ)
  exact IntegrableOn.congr_fun h1 (fun r _ ↦ by ring_nf) measurableSet_Ioi

private lemma integral_exp_neg_mul_Ioi' {lam : ℝ} (hlam : 0 < lam) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) = lam⁻¹ := by
  have hd (r : ℝ) (_ : r ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun x : ℝ ↦ -lam⁻¹ * Real.exp (-(lam * x))) (Real.exp (-(lam * r))) r := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(lam * x)) (-lam) r := by
      simpa [neg_mul] using (hasDerivAt_id r).const_mul (-lam)
    refine (h1.exp.const_mul (-lam⁻¹)).congr_deriv ?_
    have hne : lam ≠ 0 := hlam.ne'
    field_simp [hne]
  have hlim : Tendsto (fun x : ℝ ↦ -lam⁻¹ * Real.exp (-(lam * x))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ -(lam * x)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hlam)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-lam⁻¹)
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrableOn_exp_neg_mul_Ioi' hlam) hlim

/-- Reversible semigroup quadratic form identity: `⟪u, P_r u⟫ = ‖P_{r / 2} u‖ ^ 2` for `r ≥ 0`. -/
theorem inner_ergodicDiffusionL2Op_self_eq_norm_sq {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) {r : ℝ} (hr : 0 ≤ r)
    (u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    ⟪u, ergodicDiffusionL2Op h r u⟫_ℝ = ‖ergodicDiffusionL2Op h (r / 2) u‖ ^ 2 := by
  have hr2 : 0 ≤ r / 2 := div_nonneg hr zero_le_two
  conv_lhs => rw [show r = r / 2 + r / 2 by ring, ergodicDiffusionL2Op_add h hr2 hr2]
  rw [← inner_ergodicDiffusionL2Op_symm h (r / 2), real_inner_self_eq_norm_sq]

/-- For every `u ∈ Lp ℝ 2 π`, the autocovariance `r ↦ ⟪u, P_r u⟫` is antitone on `[0, ∞)`. -/
theorem antitoneOn_inner_ergodicDiffusionL2Op {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    (u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    AntitoneOn (fun r : ℝ ↦ ⟪u, ergodicDiffusionL2Op h r u⟫_ℝ) (Ici (0 : ℝ)) := by
  intro r₁ hr₁ r₂ hr₂ hle
  dsimp only
  rw [inner_ergodicDiffusionL2Op_self_eq_norm_sq h hr₁,
    inner_ergodicDiffusionL2Op_self_eq_norm_sq h hr₂]
  have hd : 0 ≤ (r₂ - r₁) / 2 := by linarith
  have h1 : 0 ≤ r₁ / 2 := div_nonneg hr₁ zero_le_two
  have hnorm : ‖ergodicDiffusionL2Op h (r₂ / 2) u‖ ≤ ‖ergodicDiffusionL2Op h (r₁ / 2) u‖ := by
    rw [show r₂ / 2 = (r₂ - r₁) / 2 + r₁ / 2 by ring, ergodicDiffusionL2Op_add h hd h1]
    exact norm_ergodicDiffusionL2Op_le h _ _
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Exponential decay of the autocovariance `⟪u, P_r u⟫` for `u ⊥ 1`. -/
theorem inner_ergodicDiffusionL2Op_le_exp {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {r : ℝ} (hr : 0 ≤ r)
    {u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))}
    (hu : ⟪u, ergodicConstOne h⟫_ℝ = 0) :
    ⟪u, ergodicDiffusionL2Op h r u⟫_ℝ ≤
      Real.exp (-r / diffusionPoincareConst b (fun y ↦ σ y ^ 2)) * ‖u‖ ^ 2 := by
  let C_P := diffusionPoincareConst b (fun y ↦ σ y ^ 2)
  rw [inner_ergodicDiffusionL2Op_self_eq_norm_sq h hr]
  have hdec := norm_ergodicDiffusionL2Op_le_exp_of_inner_constOne_eq_zero h
    (div_nonneg hr zero_le_two) hu
  have hsq : ‖ergodicDiffusionL2Op h (r / 2) u‖ ^ 2 ≤ (Real.exp (-(r / 2) / C_P) * ‖u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdec 2
  have hexp : (Real.exp (-(r / 2) / C_P)) ^ 2 = Real.exp (-r / C_P) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [mul_pow, hexp] at hsq
  exact hsq

/-- Integrability of `r ↦ ⟪u, P_r u⟫` on `(0, ∞)` for `u ⊥ 1`. -/
theorem integrableOn_inner_ergodicDiffusionL2Op {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))}
    (hu : ⟪u, ergodicConstOne h⟫_ℝ = 0) :
    IntegrableOn (fun r : ℝ ↦ ⟪u, ergodicDiffusionL2Op h r u⟫_ℝ) (Ioi (0 : ℝ)) volume := by
  let C_P := diffusionPoincareConst b (fun y ↦ σ y ^ 2)
  have hCP_pos : 0 < C_P := diffusionPoincareConst_pos h
  have hcont : ContinuousOn (fun r : ℝ ↦ ⟪u, ergodicDiffusionL2Op h r u⟫_ℝ) (Ici (0 : ℝ)) :=
    continuousOn_const.inner (continuousOn_ergodicDiffusionL2Op h u)
  have haesm : AEStronglyMeasurable (fun r : ℝ ↦ ⟪u, ergodicDiffusionL2Op h r u⟫_ℝ)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  refine ((integrableOn_exp_neg_mul_Ioi' (inv_pos.mpr hCP_pos)).mul_const (‖u‖ ^ 2)).mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (inner_ergodicDiffusionL2Op_self_nonneg h hr.le u)]
  have h1 := inner_ergodicDiffusionL2Op_le_exp h hr.le hu
  rwa [show -r / diffusionPoincareConst b (fun y ↦ σ y ^ 2) = -(C_P⁻¹ * r) by
    dsimp only [C_P]; ring] at h1

/-- Green–Kubo asymptotic variance `σ²(u) = 2 ∫₀^∞ ⟪u, P_r u⟫ dr` on `Lp ℝ 2 π`. -/
def ergodicAsympVarSqLp {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    (u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) : ℝ :=
  2 * ∫ r in Ioi (0 : ℝ), ⟪u, ergodicDiffusionL2Op h r u⟫_ℝ

/-- Definitional formula for `ergodicAsympVarSqLp`. -/
theorem ergodicAsympVarSqLp_eq {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    (u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    ergodicAsympVarSqLp h u = 2 * ∫ r in Ioi (0 : ℝ), ⟪u, ergodicDiffusionL2Op h r u⟫_ℝ := by
  unfold ergodicAsympVarSqLp
  rfl

/-- Nonnegativity of `ergodicAsympVarSqLp h u`. -/
theorem ergodicAsympVarSqLp_nonneg {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    (u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    0 ≤ ergodicAsympVarSqLp h u :=
  mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi fun _ hr ↦
    inner_ergodicDiffusionL2Op_self_nonneg h hr.le u)

/-- Poincaré upper bound `σ²(u) ≤ 2 * C_P * ‖u‖ ^ 2` for `u ⊥ 1`. -/
theorem ergodicAsympVarSqLp_le_poincare {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))}
    (hu : ⟪u, ergodicConstOne h⟫_ℝ = 0) :
    ergodicAsympVarSqLp h u ≤
      2 * diffusionPoincareConst b (fun y ↦ σ y ^ 2) * ‖u‖ ^ 2 := by
  let C_P := diffusionPoincareConst b (fun y ↦ σ y ^ 2)
  have hCP_pos : 0 < C_P := diffusionPoincareConst_pos h
  have hint := integrableOn_inner_ergodicDiffusionL2Op h hu
  have hdom := (integrableOn_exp_neg_mul_Ioi' (inv_pos.mpr hCP_pos)).mul_const (‖u‖ ^ 2)
  have hle : ∫ r in Ioi (0 : ℝ), ⟪u, ergodicDiffusionL2Op h r u⟫_ℝ ≤
      ∫ r in Ioi (0 : ℝ), Real.exp (-(C_P⁻¹ * r)) * ‖u‖ ^ 2 := by
    refine setIntegral_mono_on hint hdom measurableSet_Ioi fun r hr ↦ ?_
    have h1 := inner_ergodicDiffusionL2Op_le_exp h hr.le hu
    rwa [show -r / diffusionPoincareConst b (fun y ↦ σ y ^ 2) = -(C_P⁻¹ * r) by
      dsimp only [C_P]; ring] at h1
  rw [integral_mul_const, integral_exp_neg_mul_Ioi' (inv_pos.mpr hCP_pos), inv_inv] at hle
  dsimp only [ergodicAsympVarSqLp]
  linarith

/-- Local Lipschitz bound for `ergodicAsympVarSqLp` on `1^⊥`. -/
theorem abs_ergodicAsympVarSqLp_sub_le {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {u v : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))}
    (hu : ⟪u, ergodicConstOne h⟫_ℝ = 0) (hv : ⟪v, ergodicConstOne h⟫_ℝ = 0) :
    |ergodicAsympVarSqLp h u - ergodicAsympVarSqLp h v| ≤
      2 * diffusionPoincareConst b (fun y ↦ σ y ^ 2) * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  let C_P := diffusionPoincareConst b (fun y ↦ σ y ^ 2)
  have hCP_pos : 0 < C_P := diffusionPoincareConst_pos h
  have hsub_orth : ⟪u - v, ergodicConstOne h⟫_ℝ = 0 := by
    rw [inner_sub_left, hu, hv, sub_self]
  have hadd_orth : ⟪u + v, ergodicConstOne h⟫_ℝ = 0 := by
    rw [inner_add_left, hu, hv, add_zero]
  have hdiff_eq (r : ℝ) :
      ⟪u, ergodicDiffusionL2Op h r u⟫_ℝ - ⟪v, ergodicDiffusionL2Op h r v⟫_ℝ =
        ⟪u - v, ergodicDiffusionL2Op h r (u + v)⟫_ℝ := by
    rw [inner_sub_left, map_add, inner_add_right, inner_add_right,
      ← inner_ergodicDiffusionL2Op_symm h r u v, real_inner_comm (ergodicDiffusionL2Op h r u) v]
    ring
  have hpt (r : ℝ) (hr : 0 ≤ r) :
      |⟪u, ergodicDiffusionL2Op h r u⟫_ℝ - ⟪v, ergodicDiffusionL2Op h r v⟫_ℝ| ≤
        Real.exp (-(C_P⁻¹ * r)) * ((‖u‖ + ‖v‖) * ‖u - v‖) := by
    have hr2 : 0 ≤ r / 2 := div_nonneg hr zero_le_two
    rw [hdiff_eq r]
    conv_lhs => rw [show r = r / 2 + r / 2 by ring, ergodicDiffusionL2Op_add h hr2 hr2,
      ← inner_ergodicDiffusionL2Op_symm h (r / 2)]
    have h1 := norm_ergodicDiffusionL2Op_le_exp_of_inner_constOne_eq_zero h hr2 hsub_orth
    have h2 := norm_ergodicDiffusionL2Op_le_exp_of_inner_constOne_eq_zero h hr2 hadd_orth
    have hexp : Real.exp (-(r / 2) / C_P) * Real.exp (-(r / 2) / C_P) =
        Real.exp (-(C_P⁻¹ * r)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← Real.norm_eq_abs]
    calc ‖⟪ergodicDiffusionL2Op h (r / 2) (u - v), ergodicDiffusionL2Op h (r / 2) (u + v)⟫_ℝ‖
        ≤ ‖ergodicDiffusionL2Op h (r / 2) (u - v)‖ *
            ‖ergodicDiffusionL2Op h (r / 2) (u + v)‖ := norm_inner_le_norm _ _
      _ ≤ (Real.exp (-(r / 2) / C_P) * ‖u - v‖) *
            (Real.exp (-(r / 2) / C_P) * ‖u + v‖) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      _ = Real.exp (-(C_P⁻¹ * r)) * (‖u + v‖ * ‖u - v‖) := by
          rw [← hexp]; ring
      _ ≤ Real.exp (-(C_P⁻¹ * r)) * ((‖u‖ + ‖v‖) * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_add_le u v) (norm_nonneg _))
            (Real.exp_pos _).le
  have hint_u := integrableOn_inner_ergodicDiffusionL2Op h hu
  have hint_v := integrableOn_inner_ergodicDiffusionL2Op h hv
  have hdom := (integrableOn_exp_neg_mul_Ioi' (inv_pos.mpr hCP_pos)).mul_const
    ((‖u‖ + ‖v‖) * ‖u - v‖)
  dsimp only [ergodicAsympVarSqLp]
  rw [← mul_sub, abs_mul, abs_of_pos zero_lt_two, ← integral_sub hint_u hint_v]
  have hle : |∫ r in Ioi (0 : ℝ),
      (⟪u, ergodicDiffusionL2Op h r u⟫_ℝ - ⟪v, ergodicDiffusionL2Op h r v⟫_ℝ)| ≤
      ∫ r in Ioi (0 : ℝ), Real.exp (-(C_P⁻¹ * r)) * ((‖u‖ + ‖v‖) * ‖u - v‖) := by
    calc |∫ r in Ioi (0 : ℝ),
          (⟪u, ergodicDiffusionL2Op h r u⟫_ℝ - ⟪v, ergodicDiffusionL2Op h r v⟫_ℝ)|
        ≤ ∫ r in Ioi (0 : ℝ),
            |⟪u, ergodicDiffusionL2Op h r u⟫_ℝ - ⟪v, ergodicDiffusionL2Op h r v⟫_ℝ| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun r ↦ ⟪u, ergodicDiffusionL2Op h r u⟫_ℝ - ⟪v, ergodicDiffusionL2Op h r v⟫_ℝ)
      _ ≤ ∫ r in Ioi (0 : ℝ), Real.exp (-(C_P⁻¹ * r)) * ((‖u‖ + ‖v‖) * ‖u - v‖) :=
          setIntegral_mono_on (hint_u.sub hint_v).abs hdom measurableSet_Ioi fun r hr ↦ hpt r hr.le
  rw [integral_mul_const, integral_exp_neg_mul_Ioi' (inv_pos.mpr hCP_pos), inv_inv] at hle
  nlinarith

end GreenKubo

section VarianceLimit

/-- Two-point stationary covariance identity for bounded measurable observables. -/
theorem integral_eval_mul_eval_stationary_ergodic {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) {g : ℝ → ℝ} {M : ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ M)
    (hg_lp : MemLp g 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)))
    {r q : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q) :
    ∫ ω, g (ω r.toNNReal) * g (ω q.toNNReal)
        ∂stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) (ergodicDiffusionPathLaw b σ) =
      ⟪hg_lp.toLp g, ergodicDiffusionL2Op h (q - r) (hg_lp.toLp g)⟫_ℝ := by
  let P := ergodicDiffusionPathLaw b σ
  let π := diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)
  let P_π := stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P
  have hP := isFellerDiffusion_ergodicDiffusionPathLaw h
  have hrev := isReversibleDiffusionPathFamily_ergodicDiffusionPathLaw h
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  have := hrev.isProbabilityMeasure_stationaryDiffusionPathLaw h
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hg_bdd' (x : ℝ) : |g x| ≤ max M 0 := (hg_bdd x).trans (le_max_left M 0)
  let F : ℝ → ℝ := fun y ↦ ∫ ω', g (ω' (q - r).toNNReal) ∂P y
  have hF_meas : Measurable F := by
    have hm := measurable_integral_pathLaw hP.isMarkovPathLawFamily
      (α := Unit) (F := fun p ↦ g (p.2.2 (q - r).toNNReal))
      (hg_meas.comp ((continuous_eval_const (q - r).toNNReal).measurable.comp measurable_snd.snd))
    exact hm.comp ((measurable_const (a := ())).prodMk measurable_id)
  have hF_bdd (y : ℝ) : |F y| ≤ max M 0 := by
    have := hP.isProbabilityMeasure y
    simpa [F, Real.norm_eq_abs, probReal_univ, one_mul] using
      norm_integral_le_of_norm_le_const (μ := P y)
        (f := fun ω' : C(ℝ≥0, ℝ) ↦ g (ω' (q - r).toNNReal)) (C := max M 0)
        (.of_forall fun ω' ↦ (Real.norm_eq_abs _).trans_le (hg_bdd' _))
  have hprod_meas : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ g (ω r.toNNReal) * g (ω q.toNNReal)) :=
    (hg_meas.comp (continuous_eval_const _).measurable).mul
      (hg_meas.comp (continuous_eval_const _).measurable)
  have hprod_int : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ g (ω r.toNNReal) * g (ω q.toNNReal)) P_π :=
    Integrable.of_bound hprod_meas.aestronglyMeasurable (max M 0 * max M 0)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hg_bdd' _) (hg_bdd' _) (abs_nonneg _) hM0)
  have hgF_meas : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ g (ω r.toNNReal) * F (ω r.toNNReal)) :=
    (hg_meas.comp (continuous_eval_const _).measurable).mul
      (hF_meas.comp (continuous_eval_const _).measurable)
  have hgF_int : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ g (ω r.toNNReal) * F (ω r.toNNReal)) P_π :=
    Integrable.of_bound hgF_meas.aestronglyMeasurable (max M 0 * max M 0)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hg_bdd' _) (hF_bdd _) (abs_nonneg _) hM0)
  have hmarkov (x : ℝ) :
      ∫ ω, g (ω r.toNNReal) * g (ω q.toNNReal) ∂P x =
        ∫ ω, g (ω r.toNNReal) * F (ω r.toNNReal) ∂P x := by
    have hm := hP.isMarkovPathLawFamily.markov_integral r.toNNReal x
      (G := fun γ ↦ g (γ r.toNNReal)) (H := fun γ ↦ g (γ (q - r).toNNReal))
      (hg_meas.comp (continuous_eval_const _).measurable)
      (hg_meas.comp (continuous_eval_const _).measurable)
      (fun γ ↦ hg_bdd' _) (fun γ ↦ hg_bdd' _)
    have hstop (ω : C(ℝ≥0, ℝ)) : pathStop r.toNNReal ω r.toNNReal = ω r.toNNReal := by
      simp [pathStop_apply]
    have hshift (ω : C(ℝ≥0, ℝ)) :
        pathShift r.toNNReal ω (q - r).toNNReal = ω q.toNNReal := by
      rw [pathShift_apply]
      congr 1
      ext
      simp only [NNReal.coe_add, Real.coe_toNNReal _ hr, Real.coe_toNNReal _ (sub_nonneg.mpr hrq),
        Real.coe_toNNReal _ (hr.trans hrq)]
      ring
    simpa only [hstop, hshift, F] using hm
  have hbind1 : ∫ ω, g (ω r.toNNReal) * g (ω q.toNNReal) ∂P_π =
      ∫ x, ∫ ω, g (ω r.toNNReal) * g (ω q.toNNReal) ∂P x ∂π :=
    Measure.integral_bind hP.isMarkovPathLawFamily.measurable.aemeasurable hprod_int
  have hbind2 : ∫ ω, g (ω r.toNNReal) * F (ω r.toNNReal) ∂P_π =
      ∫ x, ∫ ω, g (ω r.toNNReal) * F (ω r.toNNReal) ∂P x ∂π :=
    Measure.integral_bind hP.isMarkovPathLawFamily.measurable.aemeasurable hgF_int
  have hmarg : ∫ ω, g (ω r.toNNReal) * F (ω r.toNNReal) ∂P_π = ∫ y, g y * F y ∂π := by
    have heval := hrev.stationaryDiffusionPathLaw_eval_eq_diffusionInvariantMeasure r.toNNReal
    dsimp only [π, P_π, P]
    rw [← heval, integral_map (continuous_eval_const r.toNNReal).measurable.aemeasurable
      (f := fun y ↦ g y * F y) (hg_meas.mul hF_meas).aestronglyMeasurable]
  rw [hbind1, show (∫ x, ∫ ω, g (ω r.toNNReal) * g (ω q.toNNReal) ∂P x ∂π) =
      ∫ x, ∫ ω, g (ω r.toNNReal) * F (ω r.toNNReal) ∂P x ∂π from
      integral_congr_ae (.of_forall hmarkov),
    ← hbind2, hmarg]
  have hin := inner_ergodicDiffusionL2Op_toLp h (sub_nonneg.mpr hrq) hg_meas hg_meas
    hg_bdd hg_bdd hg_lp hg_lp
  rw [real_inner_comm, hin]

/-- Elementary symmetric-kernel 2D integral identity on `(0, s] × (0, s]`:
`∫ r in Ioc 0 s, ∫ q in Ioc 0 s, φ |q - r| = 2 * ∫ u in Ioc 0 s, (s - u) * φ u`. -/
private lemma integral_Ioc_Ioc_abs_sub {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ici (0 : ℝ)))
    {s : ℝ} (hs : 0 < s) :
    ∫ r in Ioc (0 : ℝ) s, ∫ q in Ioc (0 : ℝ) s, φ |q - r| =
      2 * ∫ u in Ioc (0 : ℝ) s, (s - u) * φ u := by
  have hφ_int (a b : ℝ) (ha : 0 ≤ a) (_hab : a ≤ b) :
      IntegrableOn φ (Ioc a b) volume :=
    (hφ.mono (fun x (hx : x ∈ Icc a b) ↦ ha.trans hx.1)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hinner_split (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) s) :
      ∫ q in Ioc (0 : ℝ) s, φ |q - r| =
        (∫ u in Ioc (0 : ℝ) r, φ u) + ∫ u in Ioc (0 : ℝ) (s - r), φ u := by
    have hdisj : Disjoint (Ioc (0 : ℝ) r) (Ioc r s) :=
      Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr h1.2 h2.1
    have hφ_abs_int (a b : ℝ) : IntegrableOn (fun q ↦ φ |q - r|) (Ioc a b) volume := by
      have hc : ContinuousOn (fun q ↦ φ |q - r|) (Icc a b) :=
        hφ.comp (continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn
          fun _ _ ↦ abs_nonneg _
      exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← Ioc_union_Ioc_eq_Ioc hr.1.le hr.2,
      setIntegral_union hdisj measurableSet_Ioc (hφ_abs_int 0 r) (hφ_abs_int r s)]
    congr 1
    · calc ∫ q in Ioc (0 : ℝ) r, φ |q - r|
          = ∫ q in Ioc (0 : ℝ) r, φ (r - q) :=
            setIntegral_congr_fun measurableSet_Ioc fun q hq ↦ by
              rw [abs_of_nonpos (sub_nonpos.mpr hq.2), neg_sub]
        _ = ∫ q in (0 : ℝ)..r, φ (r - q) := (intervalIntegral.integral_of_le hr.1.le).symm
        _ = ∫ u in (0 : ℝ)..r, φ u := by
            simpa only [sub_zero, sub_self] using
              intervalIntegral.integral_comp_sub_left φ r (a := 0) (b := r)
        _ = ∫ u in Ioc (0 : ℝ) r, φ u := intervalIntegral.integral_of_le hr.1.le
    · calc ∫ q in Ioc r s, φ |q - r|
          = ∫ q in Ioc r s, φ (q - r) :=
            setIntegral_congr_fun measurableSet_Ioc fun q hq ↦ by
              rw [abs_of_pos (sub_pos.mpr hq.1)]
        _ = ∫ q in r..s, φ (q - r) := (intervalIntegral.integral_of_le hr.2).symm
        _ = ∫ u in (0 : ℝ)..(s - r), φ u := by
            simpa only [sub_self] using
              intervalIntegral.integral_comp_sub_right φ r (a := r) (b := s)
        _ = ∫ u in Ioc (0 : ℝ) (s - r), φ u :=
            intervalIntegral.integral_of_le (sub_nonneg.mpr hr.2)
  have hcont_F : ContinuousOn (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, φ u) (Icc (0 : ℝ) s) :=
    (intervalIntegral.continuousOn_primitive_Icc (μ := volume)
      (hφ.mono fun x (hx : x ∈ Icc (0 : ℝ) s) ↦ hx.1).integrableOn_Icc).congr fun r hr ↦ by
        rw [intervalIntegral.integral_of_le hr.1, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hF_eq (r : ℝ) (hr : 0 ≤ r) : ∫ u in Ioc (0 : ℝ) r, φ u = ∫ u in (0 : ℝ)..r, φ u :=
    (intervalIntegral.integral_of_le hr).symm
  have hint_F1 : IntegrableOn (fun r ↦ ∫ u in Ioc (0 : ℝ) r, φ u) (Ioc (0 : ℝ) s) volume :=
    (hcont_F.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun r hr ↦ (hF_eq r hr.1.le).symm) measurableSet_Ioc
  have hint_F2 : IntegrableOn (fun r ↦ ∫ u in Ioc (0 : ℝ) (s - r), φ u) (Ioc (0 : ℝ) s) volume := by
    have hcont2 : ContinuousOn (fun r : ℝ ↦ ∫ u in (0 : ℝ)..(s - r), φ u) (Icc (0 : ℝ) s) :=
      hcont_F.comp (continuous_const.sub continuous_id).continuousOn fun r hr ↦
        ⟨sub_nonneg.mpr hr.2, by linarith [hr.1]⟩
    exact (hcont2.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun r hr ↦ (hF_eq (s - r) (sub_nonneg.mpr hr.2)).symm) measurableSet_Ioc
  have hsymm : ∫ r in Ioc (0 : ℝ) s, ∫ u in Ioc (0 : ℝ) (s - r), φ u =
      ∫ r in Ioc (0 : ℝ) s, ∫ u in Ioc (0 : ℝ) r, φ u := by
    calc ∫ r in Ioc (0 : ℝ) s, ∫ u in Ioc (0 : ℝ) (s - r), φ u
        = ∫ r in (0 : ℝ)..s, ∫ u in (0 : ℝ)..(s - r), φ u := by
          rw [intervalIntegral.integral_of_le hs.le]
          exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ hF_eq _ (sub_nonneg.mpr hr.2)
      _ = ∫ r in (0 : ℝ)..s, ∫ u in (0 : ℝ)..r, φ u := by
          simpa only [sub_zero, sub_self] using
            intervalIntegral.integral_comp_sub_left (fun y ↦ ∫ u in (0 : ℝ)..y, φ u) s
              (a := 0) (b := s)
      _ = ∫ r in Ioc (0 : ℝ) s, ∫ u in Ioc (0 : ℝ) r, φ u := by
          rw [intervalIntegral.integral_of_le hs.le]
          exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ (hF_eq _ hr.1.le).symm
  have htri : ∫ r in Ioc (0 : ℝ) s, ∫ u in Ioc (0 : ℝ) r, φ u =
      ∫ u in Ioc (0 : ℝ) s, (s - u) * φ u := by
    let μ := volume.restrict (Ioc (0 : ℝ) s)
    let T : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
    have hT_meas : MeasurableSet T := measurableSet_le measurable_snd measurable_fst
    have hφ_int_s : Integrable φ μ := hφ_int 0 s le_rfl hs.le
    have hprod_int : Integrable (Function.uncurry fun r u : ℝ ↦ T.indicator (fun p ↦ φ p.2) (r, u))
        (μ.prod μ) := by
      have hbase : Integrable (fun p : ℝ × ℝ ↦ φ p.2) (μ.prod μ) := by
        simpa only [one_mul] using (integrable_const (1 : ℝ) (μ := μ)).mul_prod hφ_int_s
      exact hbase.indicator hT_meas
    have hlhs : ∫ r in Ioc (0 : ℝ) s, ∫ u in Ioc (0 : ℝ) r, φ u =
        ∫ r, ∫ u, T.indicator (fun p : ℝ × ℝ ↦ φ p.2) (r, u) ∂μ ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hset : Ioc (0 : ℝ) r = Ioc (0 : ℝ) s ∩ Iic r := by
        ext u; simp only [mem_Ioc, mem_inter_iff, mem_Iic]
        exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans hr.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
      rw [hset, ← setIntegral_indicator measurableSet_Iic]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      by_cases hu : u ≤ r
      · simp [T, hu]
      · simp [T, hu]
    have hrhs : ∫ u, ∫ r, T.indicator (fun p : ℝ × ℝ ↦ φ p.2) (r, u) ∂μ ∂μ =
        ∫ u in Ioc (0 : ℝ) s, (s - u) * φ u := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hset : Ioc u s = Ioc (0 : ℝ) s ∩ Ioi u := by
        ext r; simp only [mem_Ioc, mem_inter_iff, mem_Ioi]
        exact ⟨fun h ↦ ⟨⟨hu.1.trans h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩
      have hconst : ∫ r in Ioc (0 : ℝ) s, T.indicator (fun p : ℝ × ℝ ↦ φ p.2) (r, u) =
          ∫ r in Ioc (0 : ℝ) s, (Ici u).indicator (fun _ ↦ φ u) r := by
        refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
        by_cases hru : u ≤ r
        · simp [T, hru]
        · simp [T, hru]
      rw [hconst, setIntegral_indicator measurableSet_Ici]
      have hmeas_eq : volume.restrict (Ioc (0 : ℝ) s ∩ Ici u) = volume.restrict (Ioc u s) := by
        have h1 : Ioc (0 : ℝ) s ∩ Ici u = Icc u s := by
          ext r; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
          exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hu.1.trans_le h.1, h.2⟩, h.1⟩⟩
        rw [h1, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      rw [hmeas_eq, setIntegral_const, Real.volume_real_Ioc_of_le hu.2, smul_eq_mul]
    rw [hlhs, integral_integral_swap hprod_int, hrhs]
  rw [setIntegral_congr_fun measurableSet_Ioc hinner_split,
    integral_add hint_F1 hint_F2, hsymm, htri, two_mul]

/-- The scaled variance `s⁻¹ * Var(∫₀^s g(ω_r) dr)` under the stationary path law of
`ergodicDiffusionPathLaw b σ` converges to `ergodicAsympVarSqLp h (hg_lp.toLp g)` as `s → ∞`. -/
theorem tendsto_inv_mul_variance_integral_ergodic {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) {g : ℝ → ℝ} {M : ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ M)
    (hg_lp : MemLp g 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)))
    (hmean : ∫ x, g x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0) :
    Tendsto (fun s : ℝ ↦ s⁻¹ *
      variance (fun ω : C(ℝ≥0, ℝ) ↦ ∫ r in (0 : ℝ)..s, g (ω r.toNNReal))
        (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) (ergodicDiffusionPathLaw b σ)))
      atTop (𝓝 (ergodicAsympVarSqLp h (hg_lp.toLp g))) := by
  let P := ergodicDiffusionPathLaw b σ
  let π := diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)
  let P_π := stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P
  let u : Lp ℝ 2 π := hg_lp.toLp g
  let φ : ℝ → ℝ := fun r ↦ ⟪u, ergodicDiffusionL2Op h r u⟫_ℝ
  have hP := isFellerDiffusion_ergodicDiffusionPathLaw h
  have hrev := isReversibleDiffusionPathFamily_ergodicDiffusionPathLaw h
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  have := hrev.isProbabilityMeasure_stationaryDiffusionPathLaw h
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hg_bdd' (x : ℝ) : |g x| ≤ max M 0 := (hg_bdd x).trans (le_max_left M 0)
  have hu_orth : ⟪u, ergodicConstOne h⟫_ℝ = 0 := by
    rw [L2.inner_def]
    calc ∫ x, ⟪(u : ℝ → ℝ) x, (ergodicConstOne h : ℝ → ℝ) x⟫_ℝ ∂π
        = ∫ x, g x ∂π := by
          refine integral_congr_ae ?_
          filter_upwards [hg_lp.coeFn_toLp, coeFn_ergodicConstOne h] with x hxg hx1
          rw [hxg, hx1, RCLike.inner_apply, conj_trivial, one_mul]
      _ = 0 := hmean
  have hφ_cont : ContinuousOn φ (Ici (0 : ℝ)) :=
    continuousOn_const.inner (continuousOn_ergodicDiffusionL2Op h u)
  have hφ_int : IntegrableOn φ (Ioi (0 : ℝ)) volume :=
    integrableOn_inner_ergodicDiffusionL2Op h hu_orth
  have hjoint_meas : Measurable (fun p : ℝ × C(ℝ≥0, ℝ) ↦ g (p.2 p.1.toNNReal)) :=
    hg_meas.comp ((continuous_eval.comp (continuous_snd.prodMk
      (continuous_real_toNNReal.comp continuous_fst))).measurable)
  have hvar_eq (s : ℝ) (hs : 0 < s) :
      s⁻¹ * variance (fun ω : C(ℝ≥0, ℝ) ↦ ∫ r in (0 : ℝ)..s, g (ω r.toNNReal)) P_π =
        2 * ∫ r in Ioi (0 : ℝ), max (1 - r / s) 0 * φ r := by
    let μs := volume.restrict (Ioc (0 : ℝ) s)
    let X : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ ∫ r in (0 : ℝ)..s, g (ω r.toNNReal)
    have hX_meas : Measurable X := by
      have h1 : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ ∫ r, g (ω r.toNNReal) ∂μs) :=
        hjoint_meas.stronglyMeasurable.integral_prod_left.measurable
      have hEq : X = fun ω : C(ℝ≥0, ℝ) ↦ ∫ r, g (ω r.toNNReal) ∂μs :=
        funext fun ω ↦ intervalIntegral.integral_of_le hs.le
      rwa [hEq]
    have hX_bdd (ω : C(ℝ≥0, ℝ)) : |X ω| ≤ s * max M 0 := by
      rw [show X ω = ∫ r, g (ω r.toNNReal) ∂μs from
        intervalIntegral.integral_of_le hs.le, ← Real.norm_eq_abs]
      have hμs : μs.real univ = s := by
        simp [μs, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal hs.le]
      simpa only [hμs, mul_comm] using
        norm_integral_le_of_norm_le_const (μ := μs) (f := fun r ↦ g (ω r.toNNReal))
          (C := max M 0) (.of_forall fun r ↦ (Real.norm_eq_abs _).trans_le (hg_bdd' _))
    have hX_mean : ∫ ω, X ω ∂P_π = 0 := by
      have hprod_int : Integrable (Function.uncurry fun (r : ℝ) (ω : C(ℝ≥0, ℝ)) ↦
          g (ω r.toNNReal)) (μs.prod P_π) :=
        Integrable.of_bound hjoint_meas.aestronglyMeasurable (max M 0)
          (.of_forall fun p ↦ (Real.norm_eq_abs _).trans_le (hg_bdd' _))
      have hX_eq : ∫ ω, X ω ∂P_π = ∫ ω, ∫ r, g (ω r.toNNReal) ∂μs ∂P_π :=
        integral_congr_ae (.of_forall fun ω ↦ intervalIntegral.integral_of_le hs.le)
      rw [hX_eq, ← integral_integral_swap hprod_int]
      have hzero (r : ℝ) : ∫ ω, g (ω r.toNNReal) ∂P_π = 0 := by
        have heval := hrev.stationaryDiffusionPathLaw_eval_eq_diffusionInvariantMeasure r.toNNReal
        rw [← hmean, ← heval, integral_map (continuous_eval_const _).measurable.aemeasurable
          hg_meas.aestronglyMeasurable]
      simp_rw [hzero, integral_zero]
    have hX_sq : variance X P_π = ∫ ω, (X ω) ^ 2 ∂P_π := by
      rw [variance_eq_integral hX_meas.aemeasurable, hX_mean]
      simp only [sub_zero]
    have hprod2_int : Integrable (fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
        g (p.2 p.1.1.toNNReal) * g (p.2 p.1.2.toNNReal)) ((μs.prod μs).prod P_π) := by
      have hm1 : Measurable (fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦ g (p.2 p.1.1.toNNReal)) :=
        hjoint_meas.comp (measurable_fst.fst.prodMk measurable_snd)
      have hm2 : Measurable (fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦ g (p.2 p.1.2.toNNReal)) :=
        hjoint_meas.comp (measurable_fst.snd.prodMk measurable_snd)
      exact Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable (max M 0 * max M 0)
        (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hg_bdd' _) (hg_bdd' _) (abs_nonneg _) hM0)
    have hsq_eq : ∫ ω, (X ω) ^ 2 ∂P_π =
        ∫ r in Ioc (0 : ℝ) s, ∫ q in Ioc (0 : ℝ) s, φ |q - r| := by
      have hω_sq (ω : C(ℝ≥0, ℝ)) : (X ω) ^ 2 =
          ∫ p : ℝ × ℝ, g (ω p.1.toNNReal) * g (ω p.2.toNNReal) ∂(μs.prod μs) := by
        rw [show X ω = ∫ r, g (ω r.toNNReal) ∂μs from intervalIntegral.integral_of_le hs.le, sq]
        exact (integral_prod_mul (μ := μs) (ν := μs)
          (f := fun r : ℝ ↦ g (ω r.toNNReal)) (g := fun q : ℝ ↦ g (ω q.toNNReal))).symm
      rw [integral_congr_ae (.of_forall hω_sq), ← integral_integral_swap hprod2_int]
      have hint_pair : Integrable (fun p : ℝ × ℝ ↦
          ∫ ω, g (ω p.1.toNNReal) * g (ω p.2.toNNReal) ∂P_π) (μs.prod μs) :=
        hprod2_int.integral_prod_left
      rw [integral_prod _ hint_pair]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
        setIntegral_congr_fun measurableSet_Ioc fun q hq ↦ ?_
      rcases le_total r q with hrq | hqr
      · rw [abs_of_nonneg (sub_nonneg.mpr hrq)]
        exact integral_eval_mul_eval_stationary_ergodic h hg_meas hg_bdd hg_lp hr.1.le hrq
      · rw [abs_of_nonpos (sub_nonpos.mpr hqr), neg_sub]
        have hswap :=
          integral_eval_mul_eval_stationary_ergodic h hg_meas hg_bdd hg_lp hq.1.le hqr
        dsimp only [φ, u, P_π, P]
        rw [← hswap]
        exact integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
    rw [hX_sq, hsq_eq, integral_Ioc_Ioc_abs_sub hφ_cont hs]
    have hsplit : ∫ r in Ioi (0 : ℝ), max (1 - r / s) 0 * φ r =
        ∫ r in Ioc (0 : ℝ) s, (1 - r / s) * φ r := by
      have hdisj : Disjoint (Ioc (0 : ℝ) s) (Ioi s) :=
        Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr h1.2 h2
      have hdom : IntegrableOn (fun r ↦ max (1 - r / s) 0 * φ r) (Ioi (0 : ℝ)) volume := by
        have haesm : AEStronglyMeasurable (fun r ↦ max (1 - r / s) 0 * φ r)
            (volume.restrict (Ioi (0 : ℝ))) :=
          ((continuous_const.sub (continuous_id.div_const s)).max continuous_const
            |>.aestronglyMeasurable).mul hφ_int.aestronglyMeasurable
        refine hφ_int.mono' haesm ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _),
          abs_of_nonneg (inner_ergodicDiffusionL2Op_self_nonneg h hr.le u)]
        have hle1 : max (1 - r / s) 0 ≤ 1 :=
          max_le (by linarith [div_pos hr hs]) zero_le_one
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1
          (inner_ergodicDiffusionL2Op_self_nonneg h hr.le u)
      rw [← Ioc_union_Ioi_eq_Ioi hs.le,
        setIntegral_union hdisj measurableSet_Ioi (hdom.mono_set Ioc_subset_Ioi_self)
          (hdom.mono_set (Ioi_subset_Ioi hs.le))]
      have hzero : ∫ r in Ioi s, max (1 - r / s) 0 * φ r = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
        have hle0 : 1 - r / s ≤ 0 := by
          have : 1 ≤ r / s := (one_le_div hs).mpr hr.le
          linarith
        rw [max_eq_right hle0, zero_mul]
      rw [hzero, add_zero]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hnn : 0 ≤ 1 - r / s := by
        have : r / s ≤ 1 := (div_le_one hs).mpr hr.2
        linarith
      rw [max_eq_left hnn]
    rw [hsplit]
    have hmul : s⁻¹ * (2 * ∫ r in Ioc (0 : ℝ) s, (s - r) * φ r) =
        2 * ∫ r in Ioc (0 : ℝ) s, s⁻¹ * ((s - r) * φ r) := by
      rw [integral_const_mul]; ring
    rw [hmul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    have hs_ne : s ≠ 0 := hs.ne'
    field_simp [hs_ne]
  have hlim : Tendsto (fun s : ℝ ↦ 2 * ∫ r in Ioi (0 : ℝ), max (1 - r / s) 0 * φ r) atTop
      (𝓝 (ergodicAsympVarSqLp h u)) := by
    refine Tendsto.const_mul 2 ?_
    refine tendsto_integral_filter_of_dominated_convergence φ
      (Eventually.of_forall fun s ↦
        ((continuous_const.sub (continuous_id.div_const s)).max continuous_const
          |>.aestronglyMeasurable).mul hφ_int.aestronglyMeasurable)
      (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _),
          abs_of_nonneg (inner_ergodicDiffusionL2Op_self_nonneg h hr.le u)]
        have hle1 : max (1 - r / s) 0 ≤ 1 := max_le (by linarith [div_pos hr hs]) zero_le_one
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1
          (inner_ergodicDiffusionL2Op_self_nonneg h hr.le u))
      hφ_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
    have h1 : Tendsto (fun s : ℝ ↦ max (1 - r / s) 0) atTop (𝓝 (max (1 - 0) 0)) :=
      ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).max tendsto_const_nhds)
    simpa only [sub_zero, max_eq_left zero_le_one, one_mul] using h1.mul_const (φ r)
  exact hlim.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (hvar_eq s hs).symm)

end VarianceLimit

end PaperLib.ProbabilityTheory
