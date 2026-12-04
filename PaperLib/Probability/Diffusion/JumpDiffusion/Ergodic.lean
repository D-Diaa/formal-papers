module

public import PaperLib.Probability.Diffusion.JumpDiffusion.Defs
public import PaperLib.Probability.Diffusion.JumpDiffusion.NonlocalCalculus

/-!
# Fubini Integral Gronwall Inequalities and Jump-Diffusion Generator Bounds

Foundational real-analysis decay estimates and Lyapunov/coupling generator bounds for jump-diffusion
equations driven by isotropic $\alpha$-stable Lévy noise:

1. **Fubini integral Gronwall inequalities and double-exponential kernel bound**: pure real-analysis
   integral decay estimates `PaperLib.ProbabilityTheory.le_exp_neg_of_sub_le_neg_integral` and
   `PaperLib.ProbabilityTheory.le_exp_neg_add_of_sub_le_integral_linear_decay` for integrable
   functions on $[0, t]$ without continuity or sign assumptions, together with the exponential
   convolution slice bound `PaperLib.ProbabilityTheory.setIntegral_Icc_exp_neg_abs_le`.
2. **Fractional Japanese-bracket generator measurability and growth**:
   `PaperLib.ProbabilityTheory.measurable_jumpDiffusionGenerator_japaneseBracketPow` and
   `PaperLib.ProbabilityTheory.abs_jumpDiffusionGenerator_japaneseBracketPow_le` (`1 ≤ m < α < 2`).
3. **Synchronous-coupling difference generator contractivity**:
   `PaperLib.ProbabilityTheory.jumpSDEDiffGenerator_smoothedNorm_le` for the regularized radial
   norm `smoothedNorm η` (`1 < α < 2`, `η > 0`).

## Main declarations

* `PaperLib.ProbabilityTheory.le_exp_neg_of_sub_le_neg_integral`,
  `PaperLib.ProbabilityTheory.le_exp_neg_add_of_sub_le_integral_linear_decay`,
  `PaperLib.ProbabilityTheory.setIntegral_Icc_exp_neg_abs_le`.
* `PaperLib.ProbabilityTheory.measurable_jumpDiffusionGenerator_japaneseBracketPow`,
  `PaperLib.ProbabilityTheory.abs_jumpDiffusionGenerator_japaneseBracketPow_le`,
  `PaperLib.ProbabilityTheory.jumpSDEDiffGenerator_smoothedNorm_le`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Pure real-analysis Fubini integral Gronwall inequalities -/

section FubiniGronwall

private lemma setIntegral_Icc_exp_mul {κ a : ℝ} (hκ : 0 < κ) (ha : 0 ≤ a) :
    ∫ s in Set.Icc (0 : ℝ) a, Real.exp (κ * s) = (Real.exp (κ * a) - 1) / κ := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt (fun x ↦ Real.exp (κ * x) / κ) (Real.exp (κ * u)) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ κ * x) κ u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul κ
    exact (hlin.exp.div_const κ).congr_deriv (mul_div_cancel_right₀ _ hκ.ne')
  have hint : IntervalIntegrable (fun s ↦ Real.exp (κ * s)) volume 0 a :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, Real.exp_zero, sub_div]

private lemma setIntegral_Icc_mul_exp_mul {κ a : ℝ} (hκ : 0 < κ) (ha : 0 ≤ a) :
    ∫ s in Set.Icc (0 : ℝ) a, κ * Real.exp (κ * s) = Real.exp (κ * a) - 1 := by
  rw [integral_const_mul, setIntegral_Icc_exp_mul hκ ha, mul_div_cancel₀ _ hκ.ne']

/-- **Fubini integral Gronwall inequality (homogeneous linear decay)**: if `g : ℝ → ℝ` is Lebesgue
integrable on `[0, t]` (`t ≥ 0`) and satisfies `g s₂ - g s₁ ≤ -κ * ∫ r in [s₁, s₂], g r` for all
`0 ≤ s₁ ≤ s₂ ≤ t` with `κ > 0`, then `g t ≤ Real.exp (-κ * t) * g 0` without any continuity or
sign assumption on `g`. -/
theorem le_exp_neg_of_sub_le_neg_integral {κ t : ℝ} {g : ℝ → ℝ}
    (hκ : 0 < κ) (ht : 0 ≤ t) (hg : IntegrableOn g (Set.Icc 0 t) volume)
    (hsub : ∀ ⦃s₁ s₂ : ℝ⦄, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t →
      g s₂ - g s₁ ≤ -κ * ∫ r in Set.Icc s₁ s₂, g r) :
    g t ≤ Real.exp (-κ * t) * g 0 := by
  set μI : Measure ℝ := volume.restrict (Set.Icc 0 t)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  let F : ℝ × ℝ → ℝ := S.indicator (fun p ↦ (κ * Real.exp (κ * p.1)) * g p.2)
  have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (κ * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hexp_int : Integrable (fun s : ℝ ↦ Real.exp (κ * s)) μI := hexp_cont.integrableOn_Icc
  have hF_int : Integrable F (μI.prod μI) :=
    ((hexp_int.const_mul κ).mul_prod hg).indicator (measurableSet_le measurable_fst measurable_snd)
  have h_left_ae : (fun s : ℝ ↦ ∫ r, F (s, r) ∂μI) =ᵐ[μI]
      fun s ↦ κ * Real.exp (κ * s) * ∫ r in Set.Icc s t, g r := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hinter : Set.Icc 0 t ∩ Set.Ici s = Set.Icc s t := by
      ext r; simp only [mem_inter_iff, mem_Icc, mem_Ici]
      exact ⟨fun ⟨⟨_, hrt⟩, hsr⟩ ↦ ⟨hsr, hrt⟩, fun ⟨hsr, hrt⟩ ↦ ⟨⟨hs.1.trans hsr, hrt⟩, hsr⟩⟩
    rw [show (fun r : ℝ ↦ F (s, r)) = (Set.Ici s).indicator fun r ↦ (κ * Real.exp (κ * s)) * g r
      by ext r; by_cases hsr : s ≤ r <;> simp [F, S, hsr]]
    change ∫ r in Set.Icc 0 t, (Set.Ici s).indicator (fun r ↦ (κ * Real.exp (κ * s)) * g r) r = _
    rw [setIntegral_indicator measurableSet_Ici, hinter, integral_const_mul]
  have h_right_ae : (fun r : ℝ ↦ ∫ s, F (s, r) ∂μI) =ᵐ[μI]
      fun r ↦ (Real.exp (κ * r) - 1) * g r := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hinter : Set.Icc 0 t ∩ Set.Iic r = Set.Icc 0 r := by
      ext s; simp only [mem_inter_iff, mem_Icc, mem_Iic]
      exact ⟨fun ⟨⟨hs0, _⟩, hsr⟩ ↦ ⟨hs0, hsr⟩, fun ⟨hs0, hsr⟩ ↦ ⟨⟨hs0, hsr.trans hr.2⟩, hsr⟩⟩
    rw [show (fun s : ℝ ↦ F (s, r)) = (Set.Iic r).indicator fun s ↦ (κ * Real.exp (κ * s)) * g r
      by ext s; by_cases hsr : s ≤ r <;> simp [F, S, hsr]]
    change ∫ s in Set.Icc 0 t, (Set.Iic r).indicator (fun s ↦ (κ * Real.exp (κ * s)) * g r) s = _
    rw [setIntegral_indicator measurableSet_Iic, hinter, integral_mul_const,
      setIntegral_Icc_mul_exp_mul hκ hr.1]
  have hfubini : ∫ s, (κ * Real.exp (κ * s) * ∫ r in Set.Icc s t, g r) ∂μI =
      ∫ r, ((Real.exp (κ * r) - 1) * g r) ∂μI := by
    rw [← integral_congr_ae h_left_ae, ← integral_prod F hF_int, integral_prod_symm F hF_int,
      integral_congr_ae h_right_ae]
  have hiter_int := hF_int.integral_prod_left.congr h_left_ae
  have hexpg_int : Integrable (fun s ↦ Real.exp (κ * s) * g s) μI :=
    (hg.norm.const_mul (Real.exp (κ * t))).mono'
      (hexp_cont.aestronglyMeasurable.mul hg.aestronglyMeasurable) <| by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hκ.le)) (norm_nonneg _)
  have hint_le : ∫ s, (Real.exp (κ * s) * g t +
        κ * Real.exp (κ * s) * ∫ r in Set.Icc s t, g r) ∂μI ≤
      ∫ s, Real.exp (κ * s) * g s ∂μI :=
    setIntegral_mono_on ((hexp_int.mul_const (g t)).add hiter_int) hexpg_int
      measurableSet_Icc fun s hs ↦
        (by ring : Real.exp (κ * s) * g t + κ * Real.exp (κ * s) * ∫ r in Set.Icc s t, g r =
          Real.exp (κ * s) * (g t + κ * ∫ r in Set.Icc s t, g r)).trans_le
          (mul_le_mul_of_nonneg_left (by linarith [hsub hs.1 hs.2 le_rfl]) (Real.exp_pos _).le)
  rw [integral_add (hexp_int.mul_const (g t)) hiter_int, integral_mul_const,
    setIntegral_Icc_exp_mul hκ ht, hfubini,
    show (fun r : ℝ ↦ (Real.exp (κ * r) - 1) * g r) = fun r ↦ Real.exp (κ * r) * g r - g r
      by ext r; ring, integral_sub hexpg_int hg] at hint_le
  have hmul : (Real.exp (κ * t) - 1) * g t ≤ κ * ∫ r in Set.Icc 0 t, g r := by
    have h := mul_le_mul_of_nonneg_left
      (by linarith : (Real.exp (κ * t) - 1) / κ * g t ≤ ∫ r in Set.Icc 0 t, g r) hκ.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hκ.ne'] at h
  calc g t = Real.exp (-κ * t) * (Real.exp (κ * t) * g t) := by
        rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-κ * t) * g 0 :=
        mul_le_mul_of_nonneg_left (by linarith [hsub le_rfl ht le_rfl]) (Real.exp_pos _).le

/-- **Fubini integral Gronwall inequality (affine linear decay)**: if `g : ℝ → ℝ` is Lebesgue
integrable on `[0, t]` (`t ≥ 0`) and satisfies `g s₂ - g s₁ ≤ ∫ r in [s₁, s₂], (A - κ * g r)` for
all `0 ≤ s₁ ≤ s₂ ≤ t` with `κ > 0`, then
`g t ≤ Real.exp (-κ * t) * g 0 + (A / κ) * (1 - Real.exp (-κ * t))`. -/
theorem le_exp_neg_add_of_sub_le_integral_linear_decay {A κ t : ℝ} {g : ℝ → ℝ}
    (hκ : 0 < κ) (ht : 0 ≤ t) (hg : IntegrableOn g (Set.Icc 0 t) volume)
    (hsub : ∀ ⦃s₁ s₂ : ℝ⦄, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t →
      g s₂ - g s₁ ≤ ∫ r in Set.Icc s₁ s₂, (A - κ * g r)) :
    g t ≤ Real.exp (-κ * t) * g 0 + (A / κ) * (1 - Real.exp (-κ * t)) := by
  let g_shift : ℝ → ℝ := fun r ↦ g r - A / κ
  have hg_shift : IntegrableOn g_shift (Set.Icc 0 t) volume :=
    hg.sub (integrableOn_const measure_Icc_lt_top.ne)
  have hbound := le_exp_neg_of_sub_le_neg_integral hκ ht hg_shift fun s₁ s₂ hs₁ hs₁₂ hs₂ ↦ by
    rw [show g_shift s₂ - g_shift s₁ = g s₂ - g s₁ by dsimp only [g_shift]; ring]
    exact (hsub hs₁ hs₁₂ hs₂).trans_eq <| by
      rw [show (fun r : ℝ ↦ A - κ * g r) = fun r ↦ -κ * g_shift r
        by ext r; dsimp only [g_shift]; field_simp [hκ.ne']; ring, integral_const_mul]
  dsimp only [g_shift] at hbound; linarith

/-- **Double-exponential kernel slice bound**: for any `β > 0` and `0 ≤ u ≤ T`,
`∫ v in Set.Icc 0 T, Real.exp (-β * |v - u|) ≤ 2 / β`. -/
theorem setIntegral_Icc_exp_neg_abs_le {β T u : ℝ} (hβ : 0 < β)
    (hu0 : 0 ≤ u) (huT : u ≤ T) :
    ∫ v in Set.Icc (0 : ℝ) T, Real.exp (-β * |v - u|) ≤ 2 / β := by
  have hT : 0 ≤ T := hu0.trans huT
  have hcont : Continuous fun v : ℝ ↦ Real.exp (-β * |v - u|) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const).abs)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 u) (hcont.intervalIntegrable u T)]
  have h1 : ∫ v in (0 : ℝ)..u, Real.exp (-β * |v - u|) ≤ 1 / β := by
    have hcongr : ∫ v in (0 : ℝ)..u, Real.exp (-β * |v - u|) =
        ∫ v in (0 : ℝ)..u, Real.exp (β * (v - u)) :=
      intervalIntegral.integral_congr fun v hv ↦ by
        rw [Set.uIcc_of_le hu0] at hv; rw [abs_of_nonpos (sub_nonpos.mpr hv.2)]; congr 1; ring
    rw [hcongr]
    have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) u,
        HasDerivAt (fun x ↦ Real.exp (β * (x - u)) / β) (Real.exp (β * (v - u))) v := fun v _ ↦
      ((((hasDerivAt_id' v).sub_const u).const_mul β).congr_deriv (mul_one β)).exp.div_const β
        |>.congr_deriv (mul_div_cancel_right₀ _ hβ.ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.sub continuous_const))).intervalIntegrable 0 u),
      sub_self, mul_zero, Real.exp_zero, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (β * (0 - u))]) hβ.le
  have h2 : ∫ v in u..T, Real.exp (-β * |v - u|) ≤ 1 / β := by
    have hcongr : ∫ v in u..T, Real.exp (-β * |v - u|) =
        ∫ v in u..T, Real.exp (-β * (v - u)) :=
      intervalIntegral.integral_congr fun v hv ↦ by
        rw [Set.uIcc_of_le huT] at hv; rw [abs_of_nonneg (sub_nonneg.mpr hv.1)]
    rw [hcongr]
    have hderiv : ∀ v ∈ Set.uIcc u T,
        HasDerivAt (fun x ↦ -Real.exp (-β * (x - u)) / β) (Real.exp (-β * (v - u))) v := fun v _ ↦
      (((((hasDerivAt_id' v).sub_const u).const_mul (-β)).congr_deriv
        (mul_one (-β))).exp.neg.div_const β).congr_deriv (by field_simp [hβ.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.sub continuous_const))).intervalIntegrable u T),
      sub_self, mul_zero, Real.exp_zero, neg_div, neg_div, sub_neg_eq_add, add_comm,
      ← sub_eq_add_neg, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-β * (T - u))]) hβ.le
  linarith [show 1 / β + 1 / β = 2 / β by ring]

end FubiniGronwall

/-! ### 2. Jump-diffusion generator measurability, growth, and coupling bounds -/

section GeneratorBounds

variable {d : ℕ} {m α c lam L_f L_δ C_δ : ℝ}
  {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}

/-- **Borel measurability of the Japanese-bracket generator**: for Lipschitz coefficients
`(f, δ)`, the image `jumpDiffusionGenerator f δ (isotropicStableLevyMeasure d α c)
(japaneseBracketPow m)` is Borel measurable on `ℝ^d`. -/
theorem measurable_jumpDiffusionGenerator_japaneseBracketPow
    (hlip : IsLipschitzJumpSDECoeff L_f L_δ f δ) :
    Measurable (jumpDiffusionGenerator f δ (isotropicStableLevyMeasure d α c)
      (japaneseBracketPow m)) := by
  let U := japaneseBracketPow (d := d) m
  let ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    U (p.1 + δ p.1 p.2) - U p.1 -
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℝ)) p.2) *
        (m * (‖p.1‖ ^ 2 + 1) ^ (m / 2 - 1) * ⟪p.1, δ p.1 p.2⟫_ℝ)
  have hU_cont : Continuous U := (contDiff_japaneseBracketPow m).continuous
  have hδz_cont := (hlip.continuous_dispersion.comp continuous_fst).clm_apply continuous_snd
  have hscal_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      m * (‖x‖ ^ 2 + 1) ^ (m / 2 - 1)) :=
    continuous_const.mul (((continuous_norm.pow 2).add continuous_const).rpow_const
      (by intro _; left; exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one)))
  have hψ_meas : Measurable ψ :=
    ((hU_cont.comp (continuous_fst.add hδz_cont)).sub (hU_cont.comp continuous_fst)).measurable.sub
      (((measurable_const.indicator isClosed_closedBall.measurableSet).comp measurable_snd).mul
        ((hscal_cont.comp continuous_fst).mul (continuous_fst.inner hδz_cont)).measurable)
  have heq : jumpDiffusionGenerator f δ (isotropicStableLevyMeasure d α c) U =
      fun y ↦ (∫ z, ψ (y, z) ∂(isotropicStableLevyMeasure d α c).restrict {0}ᶜ) +
        m * (‖y‖ ^ 2 + 1) ^ (m / 2 - 1) * ⟪y, f y⟫_ℝ := by
    ext y; rw [jumpDiffusionGenerator_def, fderiv_japaneseBracketPow_apply]; congr 1
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 <;>
      simp [ψ, U, hz, fderiv_japaneseBracketPow_apply]
  rw [heq]
  exact hψ_meas.stronglyMeasurable.integral_prod_right'.measurable.add
    (hscal_cont.mul (continuous_id.inner hlip.continuous_drift)).measurable

/-- **Fractional growth bound for the Japanese-bracket generator**: for `1 ≤ m < α < 2`, `c ≥ 0`,
Lipschitz coefficients `(f, δ)` with bounded dispersion `C_δ`, there exists `K ≥ 0` such that
`|jumpDiffusionGenerator f δ (isotropicStableLevyMeasure d α c) (japaneseBracketPow m) y| ≤
K * (1 + ‖y‖ ^ m)` for all `y : ℝ^d`. -/
theorem abs_jumpDiffusionGenerator_japaneseBracketPow_le
    (hm1 : 1 ≤ m) (hmα : m < α) (hα2 : α < 2) (hc : 0 ≤ c)
    (hlip : IsLipschitzJumpSDECoeff L_f L_δ f δ) (hδ : IsBoundedDispersion C_δ δ) :
    ∃ K ≥ 0, ∀ y : EuclideanSpace ℝ (Fin d),
      |jumpDiffusionGenerator f δ (isotropicStableLevyMeasure d α c)
        (japaneseBracketPow m) y| ≤ K * (1 + ‖y‖ ^ m) := by
  have hm0 := zero_le_one.trans hm1; have hm2 := (hmα.trans hα2).le; have hα1 := hm1.trans_lt hmα
  have hCδ := hδ.nonneg; have hsurf := sphereSurfaceArea_nonneg d
  have _hsub2 := sub_pos.mpr hα2; have _hsub1 := sub_pos.mpr hα1; have _hsubm := sub_pos.mpr hmα
  set K₁ : ℝ := m * (1 + |m - 2|) * C_δ ^ 2 * (c * sphereSurfaceArea d * 1 ^ (2 - α) / (2 - α))
  set A : ℝ := m * C_δ * (c * sphereSurfaceArea d * 1 ^ (1 - α) / (α - 1))
  set K₂ : ℝ := m * C_δ ^ m * (c * sphereSurfaceArea d * 1 ^ (m - α) / (α - m))
  set D : ℝ := m * (‖f 0‖ + L_f)
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  have hD : 0 ≤ D := mul_nonneg hm0 (add_nonneg (norm_nonneg _) hlip.drift_lip_nonneg)
  refine ⟨K₁ + K₂ + A + 2 * D, by positivity, fun y ↦ ?_⟩
  have hrpow_le : ‖y‖ ^ (m - 1) ≤ 1 + ‖y‖ ^ m := by
    rcases le_or_gt ‖y‖ 1 with hy | hy
    · linarith [Real.rpow_le_one (norm_nonneg y) hy (sub_nonneg.mpr hm1),
        Real.rpow_nonneg (norm_nonneg y) m]
    · linarith [Real.rpow_le_rpow_of_exponent_le hy.le (by linarith : m - 1 ≤ m)]
  rw [jumpDiffusionGenerator_def, isotropicStableLevyMeasure_restrict_compl_zero]
  set ν := isotropicStableLevyMeasure d α c
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    japaneseBracketPow m (y + δ y z) - japaneseBracketPow m y -
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
        (fun z' ↦ fderiv ℝ (japaneseBracketPow m) y (δ y z')) z
  have hψ_int : Integrable ψ ν := by
    have hm_int := integrableOn_japaneseBracketPow_jumpDiff (c := c) hm1 hmα hα2 hδ y
    rwa [IntegrableOn, isotropicStableLevyMeasure_restrict_compl_zero] at hm_int
  have h_jump : |∫ z, ψ z ∂ν| ≤ K₁ + A * ‖y‖ ^ (m - 1) + K₂ := by
    rw [← integral_add_compl isClosed_closedBall.measurableSet hψ_int (s := Metric.closedBall 0 1)]
    have h_small : |∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ψ z ∂ν| ≤ K₁ := by
      have hdom := (integrableOn_norm_rpow_closedBall_isotropicStableLevyMeasure d c hα2
        1).const_mul (m * (1 + |m - 2|) * C_δ ^ 2)
      refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on hψ_int.integrableOn.abs hdom
        isClosed_closedBall.measurableSet fun z hz ↦ ?_).trans_eq ?_)
      · dsimp only [ψ]; rw [indicator_of_mem hz, Real.rpow_two]
        have hsq : ‖δ y z‖ ^ 2 ≤ C_δ ^ 2 * ‖z‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) (hδ.norm_apply_le y z) 2).trans_eq (mul_pow _ _ 2)
        exact (abs_japaneseBracketPow_taylor_le hm1 hm2 y (δ y z)).trans
          (by nlinarith [mul_nonneg hm0 (add_nonneg zero_le_one (abs_nonneg (m - 2)))])
      · rw [integral_const_mul,
          integral_norm_rpow_closedBall_isotropicStableLevyMeasure d hc hα2 zero_le_one]
    have h_large : |∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ, ψ z ∂ν| ≤
        A * ‖y‖ ^ (m - 1) + K₂ := by
      have hint1 := (integrableOn_norm_rpow_compl_closedBall_isotropicStableLevyMeasure d c hα1
        zero_lt_one).const_mul (m * C_δ * ‖y‖ ^ (m - 1))
      have hintm := (integrableOn_norm_rpow_compl_closedBall_isotropicStableLevyMeasure d c hmα
        zero_lt_one).const_mul (m * C_δ ^ m)
      have hsum_int : IntegrableOn
          (fun z : EuclideanSpace ℝ (Fin d) ↦
            (m * C_δ * ‖y‖ ^ (m - 1)) * ‖z‖ ^ (1 : ℝ) + (m * C_δ ^ m) * ‖z‖ ^ m)
          (Metric.closedBall 0 1)ᶜ ν := hint1.add hintm
      refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on hψ_int.integrableOn.abs
        hsum_int isClosed_closedBall.measurableSet.compl fun z hz ↦ ?_).trans_eq ?_)
      · have hnot : z ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := hz
        dsimp only [ψ]; rw [indicator_of_notMem hnot, sub_zero, Real.rpow_one]
        have hb1 : ‖y‖ ^ (m - 1) * ‖δ y z‖ ≤ C_δ * ‖y‖ ^ (m - 1) * ‖z‖ :=
          (mul_le_mul_of_nonneg_left (hδ.norm_apply_le y z)
            (Real.rpow_nonneg (norm_nonneg y) _)).trans_eq (by ring)
        have hb2 : ‖δ y z‖ ^ m ≤ C_δ ^ m * ‖z‖ ^ m := by
          rw [← Real.mul_rpow hCδ (norm_nonneg z)]
          exact Real.rpow_le_rpow (norm_nonneg _) (hδ.norm_apply_le y z) hm0
        exact (abs_japaneseBracketPow_add_sub_le hm1 hm2 y (δ y z)).trans (by nlinarith)
      · rw [show (∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
              ((m * C_δ * ‖y‖ ^ (m - 1)) * ‖z‖ ^ (1 : ℝ) + (m * C_δ ^ m) * ‖z‖ ^ m) ∂ν) =
            (∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
              (m * C_δ * ‖y‖ ^ (m - 1)) * ‖z‖ ^ (1 : ℝ) ∂ν) +
            (∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
              (m * C_δ ^ m) * ‖z‖ ^ m ∂ν) from integral_add hint1 hintm,
          integral_const_mul, integral_const_mul,
          integral_norm_rpow_compl_closedBall_isotropicStableLevyMeasure d hc hα1 zero_lt_one,
          integral_norm_rpow_compl_closedBall_isotropicStableLevyMeasure d hc hmα zero_lt_one]
        dsimp only [A, K₂]; ring
    exact (abs_add_le _ _).trans (by linarith)
  have h_drift : |fderiv ℝ (japaneseBracketPow m) y (f y)| ≤ D * (1 + 2 * ‖y‖ ^ m) := by
    have h1 : |fderiv ℝ (japaneseBracketPow m) y (f y)| ≤
        (m * ‖y‖ ^ (m - 1)) * ((‖f 0‖ + L_f) * (1 + ‖y‖)) := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (japaneseBracketPow m) y).le_opNorm (f y)).trans
        (mul_le_mul (norm_fderiv_japaneseBracketPow_le hm1 hm2 y) (hlip.linear_growth_drift y)
          (norm_nonneg _) (mul_nonneg hm0 (Real.rpow_nonneg (norm_nonneg y) _)))
    have hmul_pow : ‖y‖ ^ (m - 1) * ‖y‖ = ‖y‖ ^ m := by
      conv_rhs => rw [show m = (m - 1) + 1 by ring]
      rw [Real.rpow_add_of_nonneg (norm_nonneg y) (sub_nonneg.mpr hm1) zero_le_one, Real.rpow_one]
    calc |fderiv ℝ (japaneseBracketPow m) y (f y)|
        ≤ D * (‖y‖ ^ (m - 1) + ‖y‖ ^ (m - 1) * ‖y‖) := by dsimp only [D]; linarith [h1]
      _ = D * (‖y‖ ^ (m - 1) + ‖y‖ ^ m) := by rw [hmul_pow]
      _ ≤ D * (1 + 2 * ‖y‖ ^ m) := mul_le_mul_of_nonneg_left (by linarith) hD
  have hnonneg_m : 0 ≤ ‖y‖ ^ m := Real.rpow_nonneg (norm_nonneg y) m
  exact (abs_add_le _ _).trans (by nlinarith)

/-- **Synchronous-coupling difference generator Lyapunov bound**: for `1 < α < 2`, `c ≥ 0`,
`η > 0`, `lam`-dissipative drift `f`, and `(L_f, L_δ)`-Lipschitz `(f, δ)`,
`jumpSDEDiffGenerator f δ (isotropicStableLevyMeasure d α c) (smoothedNorm η) x₁ x₂ ≤
lam * η - (lam - stableNonlocalConst d α c * L_δ ^ α) * smoothedNorm η (x₁ - x₂)`. -/
theorem jumpSDEDiffGenerator_smoothedNorm_le {η : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 ≤ c) (hη : 0 < η)
    (hdiss : IsDissipativeDrift lam f) (hlip : IsLipschitzJumpSDECoeff L_f L_δ f δ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    jumpSDEDiffGenerator f δ (isotropicStableLevyMeasure d α c) (smoothedNorm η) x₁ x₂ ≤
      lam * η - (lam - stableNonlocalConst d α c * L_δ ^ α) * smoothedNorm η (x₁ - x₂) := by
  set z : EuclideanSpace ℝ (Fin d) := x₁ - x₂
  have hη_ne : η ≠ 0 := hη.ne'
  rw [jumpSDEDiffGenerator_def]
  have h_drift : fderiv ℝ (smoothedNorm η) z (f x₁ - f x₂) ≤
      lam * η - lam * smoothedNorm η z := by
    rw [fderiv_smoothedNorm_apply hη_ne z (f x₁ - f x₂), smoothedNormGrad_def,
      real_inner_smul_left, real_inner_comm]
    have hpos : 0 < smoothedNorm η z := smoothedNorm_pos hη_ne z
    have h1 : (smoothedNorm η z)⁻¹ * ⟪f x₁ - f x₂, z⟫_ℝ ≤
        -lam * (‖z‖ ^ 2 / smoothedNorm η z) :=
      (mul_le_mul_of_nonneg_left (hdiss.inner_sub_le x₁ x₂) (inv_nonneg.mpr hpos.le)).trans_eq
        (by ring)
    have h2 := div_smoothedNorm_ge hη_ne z
    rw [abs_of_pos hη] at h2
    nlinarith [hdiss.pos]
  have h_jump := (integral_smoothedNorm_jumpDiff_lipschitz_le hα1 hα2 hc hη_ne
    hlip.dispersion_lip_nonneg z (hlip.norm_dispersion_sub_le x₁ x₂)).trans
    (mul_le_mul_of_nonneg_left (norm_le_smoothedNorm η z)
      (mul_nonneg (stableNonlocalConst_nonneg hα1 hα2 hc)
        (Real.rpow_nonneg hlip.dispersion_lip_nonneg α)))
  linarith

end GeneratorBounds

end PaperLib.ProbabilityTheory
