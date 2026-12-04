module

public import PaperLib.Probability.RandomMatrixUniversality.AiryFredholmCore
public import PaperLib.Probability.RandomMatrixUniversality.AiryGoeDet

/-!
# GOE Airy Differential and Integral Kernel Identities

This module proves the differential and integral operator identities for the GOE Airy kernel
components (`goeAiryS`, `goeAiryD`, `goeAiryISmooth`) needed for the `2 × 2` Tracy–Widom /
Ferrari–Spohn factorization:
- `ProbabilityTheory.hasDerivAt_airyPsi`, `ProbabilityTheory.tendsto_airyPsi_atTop`
- `ProbabilityTheory.hasDerivAt_goeAiryS_snd`, `ProbabilityTheory.hasDerivAt_goeAiryISmooth_fst`
- `ProbabilityTheory.integral_skewSign_goeAiryD`, `ProbabilityTheory.integral_skewSign_goeAiryS`
- `ProbabilityTheory.integral_goeAiryD_one`, `ProbabilityTheory.integral_airyPsi_mul_airyAi`
- `ProbabilityTheory.integral_goeAiryH`, `ProbabilityTheory.goeAiryG_eq_Bv_sub_cv`
-/

open scoped BigOperators Topology
open MeasureTheory Set Filter

public section

noncomputable section

namespace ProbabilityTheory

private lemma differentiable_airyAi_real : Differentiable ℝ Real.airyAi := by
  intro x
  have hre : Real.airyAi = fun t : ℝ ↦ Complex.reCLM (TauCeti.airyAi (t : ℂ)) :=
    funext fun t ↦ by rw [Complex.reCLM_apply, ← Real.ofReal_airyAi, Complex.ofReal_re]
  rw [hre]
  exact (Complex.reCLM.hasFDerivAt.comp x
    (TauCeti.differentiable_airyAi (x : ℂ)).hasDerivAt.comp_ofReal).differentiableAt

private lemma continuous_deriv_airyAi_real : Continuous (deriv Real.airyAi) := by
  have hre : deriv Real.airyAi = fun t : ℝ ↦ (deriv TauCeti.airyAi (t : ℂ)).re :=
    funext fun t ↦ by
      have hc := congrArg Complex.re (TauCeti.deriv_airyAi_ofReal t)
      rw [Complex.ofReal_re] at hc; exact hc.symm
  rw [hre]
  have hd : Differentiable ℂ (deriv TauCeti.airyAi) := fun z ↦
    ((TauCeti.differentiable_airyAi.differentiableOn.analyticOnNhd isOpen_univ).deriv z
      (Set.mem_univ z)).differentiableAt
  exact Complex.continuous_re.comp (hd.continuous.comp Complex.continuous_ofReal)

private lemma integral_Ioi_exp_neg {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ u in Ioi x, Real.exp (-a * u) = Real.exp (-a * x) / a := by
  simpa [div_eq_mul_inv, mul_comm] using integral_exp_mul_Ioi (a := -a) (by linarith) x

private lemma integrableOn_Ioi_of_exp {f : ℝ → ℝ} {C a : ℝ} (ha : 0 < a) (x : ℝ)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi x)))
    (hbd : ∀ u, x < u → |f u| ≤ C * Real.exp (-a * u)) : IntegrableOn f (Ioi x) :=
  ((integrableOn_exp_mul_Ioi (a := -a) (by linarith) x).const_mul C).mono' hm
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by
      rw [Real.norm_eq_abs]; exact hbd u hu.out)

private lemma abs_integral_Ioi_le_of_exp {f : ℝ → ℝ} {C a : ℝ} (ha : 0 < a) (x : ℝ)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi x)))
    (hbd : ∀ u, x < u → |f u| ≤ C * Real.exp (-a * u)) :
    |∫ u in Ioi x, f u| ≤ (C / a) * Real.exp (-a * x) := by
  have hint := integrableOn_Ioi_of_exp ha x hm hbd
  have hnorm : |∫ u in Ioi x, f u| ≤ ∫ u in Ioi x, |f u| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Ioi x)) f
  have hmono : ∫ u in Ioi x, |f u| ≤ ∫ u in Ioi x, C * Real.exp (-a * u) :=
    setIntegral_mono_on hint.abs ((integrableOn_exp_mul_Ioi (a := -a) (by linarith) x).const_mul C)
      measurableSet_Ioi fun u hu ↦ hbd u hu.out
  calc |∫ u in Ioi x, f u| ≤ ∫ u in Ioi x, C * Real.exp (-a * u) := hnorm.trans hmono
    _ = (C / a) * Real.exp (-a * x) := by
        rw [integral_const_mul, integral_Ioi_exp_neg ha x]; ring

private lemma real_airy_bounds (σ : ℝ) (hσ : 0 < σ) :
    ∃ C > 0, ∀ t : ℝ, |Real.airyAi t| ≤ C * Real.exp (-σ * t) ∧
      |deriv Real.airyAi t| ≤ C * Real.exp (-σ * t) := by
  obtain ⟨C₁, hC₁, h1⟩ := abs_airyAi_le_exp_mul hσ
  obtain ⟨C₂, hC₂, h2⟩ := abs_deriv_airyAi_le_exp_mul hσ
  exact ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun t ↦
    ⟨(h1 t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
     (h2 t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩⟩

private lemma abs_airyPsi_le {C : ℝ} (hbd : ∀ t : ℝ, |Real.airyAi t| ≤ C * Real.exp (-t))
    (a : ℝ) : |∫ u in Ioi a, Real.airyAi u| ≤ C * Real.exp (-a) := by
  simpa using abs_integral_Ioi_le_of_exp zero_lt_one a Real.continuous_airyAi.aestronglyMeasurable
    fun u _ ↦ by simpa using hbd u

private lemma abs_prod_airy_shift {f g : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hf : ∀ t, |f t| ≤ C * Real.exp (-t)) (hg : ∀ t, |g t| ≤ C * Real.exp (-t))
    (x y w : ℝ) : |f (x + w) * g (y + w)| ≤ C ^ 2 * Real.exp (-x - y) * Real.exp (-2 * w) := by
  rw [abs_mul]
  have hex : Real.exp (-(x + w)) * Real.exp (-(y + w)) = Real.exp (-x - y) * Real.exp (-2 * w) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc |f (x + w)| * |g (y + w)|
      ≤ (C * Real.exp (-(x + w))) * (C * Real.exp (-(y + w))) :=
        mul_le_mul (hf _) (hg _) (abs_nonneg _) (by positivity)
    _ = _ := by linear_combination C ^ 2 * hex

private lemma measurable_skewSign_sub (x : ℝ) : Measurable fun t : ℝ ↦ skewSign (x - t) := by
  have hdef : (fun u : ℝ ↦ skewSign u) = fun u ↦
      if 0 < u then (1 / 2 : ℝ) else if u < 0 then -(1 / 2 : ℝ) else 0 :=
    funext fun u ↦ by rw [skewSign_def]
  exact (hdef ▸ Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)).comp (measurable_const.sub measurable_id)

private lemma integral_skewSign_deriv {f f' : ℝ → ℝ} {m : ℝ}
    (hd : ∀ t ≥ 0, HasDerivAt f (f' t) t) (hcont' : Continuous f')
    (hint : IntegrableOn f' (Ioi (0 : ℝ))) (hlim : Tendsto f atTop (𝓝 m))
    {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), skewSign (x - t) * f' t = f x - (f 0 + m) / 2 := by
  have hdom : ∀ s : Set ℝ, s ⊆ Ioi 0 → IntegrableOn (fun t ↦ skewSign (x - t) * f' t) s :=
    fun s hs ↦ ((hint.mono_set hs).norm.const_mul (1 / 2)).mono'
      ((measurable_skewSign_sub x).aestronglyMeasurable.mul hcont'.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        have hsk : |skewSign (x - t)| ≤ 1 / 2 := by rw [skewSign_def]; split_ifs <;> norm_num
        exact mul_le_mul_of_nonneg_right hsk (abs_nonneg _))
  rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hdom _ Ioc_subset_Ioi_self) (hdom _ (Ioi_subset_Ioi hx))]
  have hIoc : ∫ t in Ioc 0 x, skewSign (x - t) * f' t = (1 / 2 : ℝ) * (f x - f 0) := by
    rw [integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo
        (fun t ht ↦ by rw [skewSign_def, ite_eq_left (sub_pos.mpr ht.2)]),
      ← integral_Ioc_eq_integral_Ioo, integral_const_mul, ← intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hd t (by rw [Set.uIcc_of_le hx] at ht; exact ht.1))
        (hcont'.intervalIntegrable 0 x)]
  have hIoi : ∫ t in Ioi x, skewSign (x - t) * f' t = -(1 / 2 : ℝ) * (m - f x) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ by
        rw [skewSign_def, ite_eq_right (by linarith [ht.out]), ite_eq_left (by linarith [ht.out])]),
      integral_const_mul, integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun t ht ↦ hd t (hx.trans ht)) (hint.mono_set (Ioi_subset_Ioi hx)) hlim]
  rw [hIoc, hIoi]; ring

/-- Derivative of the Airy tail integral `u ↦ ∫_u^∞ Ai(v) dv`. -/
theorem hasDerivAt_airyPsi (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ v in Ioi u, Real.airyAi v) (-Real.airyAi t) t := by
  obtain ⟨C, _, hbd⟩ := abs_airyAi_le_exp_mul (σ := 1) zero_lt_one
  have hint_all : ∀ a : ℝ, IntegrableOn Real.airyAi (Ioi a) := fun a ↦
    integrableOn_Ioi_of_exp zero_lt_one a Real.continuous_airyAi.aestronglyMeasurable
      fun v _ ↦ by simpa using hbd v
  have hfun : (fun u : ℝ ↦ ∫ v in Ioi u, Real.airyAi v) =
      fun u ↦ (∫ v in Ioi (t - 1), Real.airyAi v) - ∫ v in (t - 1)..u, Real.airyAi v :=
    funext fun u ↦ by
      by_cases hu : t - 1 ≤ u
      · rw [intervalIntegral.integral_of_le hu]
        have h := setIntegral_union (μ := volume) Ioc_disjoint_Ioi_same measurableSet_Ioi
          ((hint_all (t - 1)).mono_set Ioc_subset_Ioi_self) (hint_all u)
        rw [Ioc_union_Ioi_eq_Ioi hu] at h; linarith
      · push Not at hu
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hu.le]
        have h := setIntegral_union (μ := volume) Ioc_disjoint_Ioi_same measurableSet_Ioi
          ((hint_all u).mono_set Ioc_subset_Ioi_self) (hint_all (t - 1))
        rw [Ioc_union_Ioi_eq_Ioi hu.le] at h; linarith
  rw [hfun]
  simpa using (intervalIntegral.integral_hasDerivAt_right
    (Real.continuous_airyAi.intervalIntegrable (t - 1) t)
    (Real.continuous_airyAi.stronglyMeasurableAtFilter _ _) Real.continuous_airyAi.continuousAt
    ).const_sub (∫ v in Ioi (t - 1), Real.airyAi v)

/-- Tail integral `∫_t^∞ Ai(u) du → 0` as `t → +∞`. -/
theorem tendsto_airyPsi_atTop :
    Tendsto (fun t : ℝ ↦ ∫ u in Ioi t, Real.airyAi u) atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := abs_airyAi_le_exp_mul (σ := 1) zero_lt_one
  refine squeeze_zero_norm (a := fun t ↦ C * Real.exp (-t))
    (fun t ↦ by simpa [Real.norm_eq_abs] using abs_airyPsi_le (fun u ↦ by simpa using hbd u) t) ?_
  simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C

private lemma hasDerivAt_airyKernel_snd (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (airyKernel (x : ℂ) (t : ℂ)).re)
      (∫ w in Ioi (0 : ℝ), Real.airyAi (x + w) * deriv Real.airyAi (y + w)) y := by
  have hfun : (fun t : ℝ ↦ (airyKernel (x : ℂ) (t : ℂ)).re) =
      fun t ↦ ∫ w in Ioi (0 : ℝ), Real.airyAi (x + w) * Real.airyAi (t + w) :=
    funext fun t ↦ tw_re_aiKer_eq_int_Ioi₁ x t
  rw [hfun]
  obtain ⟨C, hC, hbd⟩ := real_airy_bounds 1 zero_lt_one
  have hf1 : ∀ u, |Real.airyAi u| ≤ C * Real.exp (-u) := fun u ↦ by simpa using (hbd u).1
  have hf2 : ∀ u, |deriv Real.airyAi u| ≤ C * Real.exp (-u) := fun u ↦ by simpa using (hbd u).2
  have hcont : ∀ t : ℝ, Continuous fun w : ℝ ↦ Real.airyAi (x + w) * Real.airyAi (t + w) :=
    fun t ↦ (Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
      (Real.continuous_airyAi.comp (continuous_const.add continuous_id))
  have hint0 := integrableOn_Ioi_of_exp (f := fun w ↦ Real.airyAi (x + w) * Real.airyAi (y + w))
    (by norm_num : (0 : ℝ) < 2) 0 (hcont y).aestronglyMeasurable
    fun w _ ↦ abs_prod_airy_shift hC hf1 hf1 x y w
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun t w ↦ Real.airyAi (x + w) * deriv Real.airyAi (t + w))
    (Metric.ball_mem_nhds y zero_lt_one)
    (Eventually.of_forall fun t ↦ (hcont t).aestronglyMeasurable) hint0
    (show Continuous fun w : ℝ ↦ Real.airyAi (x + w) * deriv Real.airyAi (y + w) from
      (Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
        (continuous_deriv_airyAi_real.comp (continuous_const.add continuous_id))
      ).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun w _ t ht ↦ by
      have hty : y - 1 ≤ t := by
        have := Metric.mem_ball.mp ht; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
      rw [Real.norm_eq_abs]
      refine (abs_prod_airy_shift hC hf1 hf2 x t w).trans ?_
      have he : Real.exp (-x - t) ≤ Real.exp (-x - (y - 1)) := Real.exp_le_exp.mpr (by linarith)
      gcongr)
    ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul
      (C ^ 2 * Real.exp (-x - (y - 1))))
    (Eventually.of_forall fun w t _ ↦ by
      have h := ((differentiable_airyAi_real (t + w)).hasDerivAt.comp t
        ((hasDerivAt_id t).add_const w)).const_mul (Real.airyAi (x + w))
      simpa [Function.comp_def] using h)).2

/-- Partial derivative identity `∂_y S_GOE(x, y) = -D_GOE(x, y)`. -/
theorem hasDerivAt_goeAiryS_snd (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ goeAiryS x t) (-goeAiryD x y) y := by
  have hfun : (fun t : ℝ ↦ goeAiryS x t) =
      fun t : ℝ ↦ (airyKernel (x : ℂ) (t : ℂ)).re +
        (1 / 2 : ℝ) * Real.airyAi x * (1 - ∫ u in Ioi t, Real.airyAi u) :=
    funext fun t ↦ goeAiryS_def x t
  rw [hfun]
  have hd := (hasDerivAt_airyKernel_snd x y).add
    (((hasDerivAt_airyPsi y).const_sub (1 : ℝ)).const_mul ((1 / 2 : ℝ) * Real.airyAi x))
  refine hd.congr_deriv ?_
  obtain ⟨C, hC, hbd⟩ := real_airy_bounds 1 zero_lt_one
  have hf1 : ∀ u, |Real.airyAi u| ≤ C * Real.exp (-u) := fun u ↦ by simpa using (hbd u).1
  have hf2 : ∀ u, |deriv Real.airyAi u| ≤ C * Real.exp (-u) := fun u ↦ by simpa using (hbd u).2
  have hint1 := integrableOn_Ioi_of_exp
    (f := fun w ↦ deriv Real.airyAi (x + w) * Real.airyAi (y + w)) (by norm_num : (0 : ℝ) < 2) 0
    (show Continuous fun w ↦ deriv Real.airyAi (x + w) * Real.airyAi (y + w) from
      (continuous_deriv_airyAi_real.comp (continuous_const.add continuous_id)).mul
        (Real.continuous_airyAi.comp (continuous_const.add continuous_id))).aestronglyMeasurable
    fun w _ ↦ abs_prod_airy_shift hC hf2 hf1 x y w
  have hint2 := integrableOn_Ioi_of_exp
    (f := fun w ↦ Real.airyAi (x + w) * deriv Real.airyAi (y + w)) (by norm_num : (0 : ℝ) < 2) 0
    (show Continuous fun w ↦ Real.airyAi (x + w) * deriv Real.airyAi (y + w) from
      (Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
        (continuous_deriv_airyAi_real.comp
          (continuous_const.add continuous_id))).aestronglyMeasurable
    fun w _ ↦ abs_prod_airy_shift hC hf1 hf2 x y w
  have hlim : Tendsto (fun w : ℝ ↦ Real.airyAi (x + w) * Real.airyAi (y + w)) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun w ↦ C ^ 2 * Real.exp (-x - y) * Real.exp (-2 * w))
      (fun w ↦ by rw [Real.norm_eq_abs]; exact abs_prod_airy_shift hC hf1 hf1 x y w)
      (by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).const_mul
          (C ^ 2 * Real.exp (-x - y)))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun w ↦ Real.airyAi (x + w) * Real.airyAi (y + w))
    (f' := fun w ↦ deriv Real.airyAi (x + w) * Real.airyAi (y + w) +
      Real.airyAi (x + w) * deriv Real.airyAi (y + w))
    (fun w _ ↦ by
      have d1 : HasDerivAt (fun u ↦ Real.airyAi (x + u)) (deriv Real.airyAi (x + w)) w := by
        simpa [Function.comp_def] using
          (differentiable_airyAi_real (x + w)).hasDerivAt.comp w ((hasDerivAt_id w).const_add x)
      have d2 : HasDerivAt (fun u ↦ Real.airyAi (y + u)) (deriv Real.airyAi (y + w)) w := by
        simpa [Function.comp_def] using
          (differentiable_airyAi_real (y + w)).hasDerivAt.comp w ((hasDerivAt_id w).const_add y)
      exact d1.mul d2)
    (hint1.add hint2) hlim
  rw [integral_add hint1 hint2, add_zero, add_zero, zero_sub] at hftc
  rw [goeAiryD_def, integral_sub hint1 hint2]; linarith

private lemma tendsto_goeAiryS_snd_atTop (x : ℝ) :
    Tendsto (fun y : ℝ ↦ goeAiryS x y) atTop (𝓝 ((1 / 2 : ℝ) * Real.airyAi x)) := by
  have hfun : (fun y : ℝ ↦ goeAiryS x y) = fun y : ℝ ↦
      (airyKernel (x : ℂ) (y : ℂ)).re +
        (1 / 2 : ℝ) * Real.airyAi x * (1 - ∫ u in Ioi y, Real.airyAi u) :=
    funext fun y ↦ goeAiryS_def x y
  rw [hfun]
  obtain ⟨C, hC, hbd⟩ := abs_airyAi_le_exp_mul (σ := 1) zero_lt_one
  have hf1 : ∀ u, |Real.airyAi u| ≤ C * Real.exp (-u) := fun u ↦ by simpa using hbd u
  have hK0 : Tendsto (fun y : ℝ ↦ (airyKernel (x : ℂ) (y : ℂ)).re) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun y ↦ (C ^ 2 / 2) * Real.exp (-x) * Real.exp (-y))
      (fun y ↦ by
        rw [Real.norm_eq_abs, tw_re_aiKer_eq_int_Ioi₁]
        have h := abs_integral_Ioi_le_of_exp
          (f := fun w ↦ Real.airyAi (x + w) * Real.airyAi (y + w)) (by norm_num : (0 : ℝ) < 2) 0
          (show Continuous fun w ↦ Real.airyAi (x + w) * Real.airyAi (y + w) from
            (Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
              (Real.continuous_airyAi.comp
                (continuous_const.add continuous_id))).aestronglyMeasurable
          fun w _ ↦ abs_prod_airy_shift hC hf1 hf1 x y w
        simp only [mul_zero, Real.exp_zero, mul_one] at h
        have hex : Real.exp (-x - y) = Real.exp (-x) * Real.exp (-y) := by
          rw [← Real.exp_add, sub_eq_add_neg]
        rw [hex] at h; linarith)
      (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul _)
  simpa using hK0.add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_airyPsi_atTop).const_mul
      ((1 / 2 : ℝ) * Real.airyAi x))

private lemma abs_airy_mul_one_sub_psi {f : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hf : ∀ t, |f t| ≤ C * Real.exp (-t))
    (hpsi : ∀ t, |∫ u in Ioi t, Real.airyAi u| ≤ C * Real.exp (-t))
    {a b w : ℝ} (hw : 0 < w) :
    |f (a + w) * (1 - ∫ u in Ioi (b + w), Real.airyAi u)| ≤
      C * (1 + C * Real.exp (-b)) * Real.exp (-a) * Real.exp (-w) := by
  rw [abs_mul]
  have ha : |f (a + w)| ≤ C * Real.exp (-a) * Real.exp (-w) :=
    (hf _).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hp : |1 - ∫ u in Ioi (b + w), Real.airyAi u| ≤ 1 + C * Real.exp (-b) :=
    (abs_sub _ _).trans (by
      rw [abs_one]
      have he : Real.exp (-(b + w)) ≤ Real.exp (-b) := Real.exp_le_exp.mpr (by linarith)
      nlinarith [hpsi (b + w)])
  calc _ ≤ (C * Real.exp (-a) * Real.exp (-w)) * (1 + C * Real.exp (-b)) :=
        mul_le_mul ha hp (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Partial derivative identity `∂_x I_smooth(x, y) = S_GOE(x, y)`. -/
theorem hasDerivAt_goeAiryISmooth_fst (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ goeAiryISmooth t y) (goeAiryS x y) x := by
  have hfun : (fun t : ℝ ↦ goeAiryISmooth t y) = fun t ↦
      -(1 / 2 : ℝ) * ∫ w in Ioi (0 : ℝ),
        (Real.airyAi (t + w) * (1 - ∫ u in Ioi (y + w), Real.airyAi u) -
          Real.airyAi (y + w) * (1 - ∫ u in Ioi (t + w), Real.airyAi u)) :=
    funext fun t ↦ goeAiryISmooth_def t y
  rw [hfun]
  obtain ⟨C, hC, hbd⟩ := real_airy_bounds 1 zero_lt_one
  have hf1 : ∀ u, |Real.airyAi u| ≤ C * Real.exp (-u) := fun u ↦ by simpa using (hbd u).1
  have hf2 : ∀ u, |deriv Real.airyAi u| ≤ C * Real.exp (-u) := fun u ↦ by simpa using (hbd u).2
  have hpsi := abs_airyPsi_le hf1
  have hcont_psi : Continuous fun a : ℝ ↦ ∫ u in Ioi a, Real.airyAi u :=
    continuous_iff_continuousAt.mpr fun a ↦ (hasDerivAt_airyPsi a).continuousAt
  have hcont : ∀ t : ℝ, Continuous fun w : ℝ ↦
      Real.airyAi (t + w) * (1 - ∫ u in Ioi (y + w), Real.airyAi u) -
        Real.airyAi (y + w) * (1 - ∫ u in Ioi (t + w), Real.airyAi u) := fun t ↦
    ((Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
      (continuous_const.sub (hcont_psi.comp (continuous_const.add continuous_id)))).sub
    ((Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
      (continuous_const.sub (hcont_psi.comp (continuous_const.add continuous_id))))
  let M : ℝ := C * (1 + C * Real.exp (-y)) * Real.exp (-(x - 1)) +
    C * (1 + C * Real.exp (-(x - 1))) * Real.exp (-y)
  have hint0 := integrableOn_Ioi_of_exp zero_lt_one 0 (hcont x).aestronglyMeasurable
    (C := M) fun w hw ↦ (abs_sub _ _).trans (by
      have he : Real.exp (-x) ≤ Real.exp (-(x - 1)) := Real.exp_le_exp.mpr (by linarith)
      have h1 : |Real.airyAi (x + w) * (1 - ∫ u in Ioi (y + w), Real.airyAi u)| ≤
          C * (1 + C * Real.exp (-y)) * Real.exp (-(x - 1)) * Real.exp (-w) :=
        (abs_airy_mul_one_sub_psi hC hf1 hpsi (a := x) (b := y) hw).trans (by gcongr)
      have h2 : |Real.airyAi (y + w) * (1 - ∫ u in Ioi (x + w), Real.airyAi u)| ≤
          C * (1 + C * Real.exp (-(x - 1))) * Real.exp (-y) * Real.exp (-w) :=
        (abs_airy_mul_one_sub_psi hC hf1 hpsi (a := y) (b := x) hw).trans (by gcongr)
      have hm : M * Real.exp (-1 * w) =
          C * (1 + C * Real.exp (-y)) * Real.exp (-(x - 1)) * Real.exp (-w) +
          C * (1 + C * Real.exp (-(x - 1))) * Real.exp (-y) * Real.exp (-w) := by
        dsimp only [M]; rw [show (-1 : ℝ) * w = -w by ring]; ring
      linarith)
  have hcont' : Continuous fun w : ℝ ↦
      deriv Real.airyAi (x + w) * (1 - ∫ u in Ioi (y + w), Real.airyAi u) -
        Real.airyAi (y + w) * Real.airyAi (x + w) :=
    ((continuous_deriv_airyAi_real.comp (continuous_const.add continuous_id)).mul
      (continuous_const.sub (hcont_psi.comp (continuous_const.add continuous_id)))).sub
    ((Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
      (Real.continuous_airyAi.comp (continuous_const.add continuous_id)))
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun t w ↦ deriv Real.airyAi (t + w) * (1 - ∫ u in Ioi (y + w), Real.airyAi u) -
      Real.airyAi (y + w) * Real.airyAi (t + w))
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun t ↦ (hcont t).aestronglyMeasurable) hint0
    hcont'.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun w hw t ht ↦ by
      have htx : x - 1 ≤ t := by
        have := Metric.mem_ball.mp ht; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
      rw [Real.norm_eq_abs]
      have he : Real.exp (-t) ≤ Real.exp (-(x - 1)) := Real.exp_le_exp.mpr (by linarith)
      have h1 : |deriv Real.airyAi (t + w) * (1 - ∫ u in Ioi (y + w), Real.airyAi u)| ≤
          C * (1 + C * Real.exp (-y)) * Real.exp (-(x - 1)) * Real.exp (-w) :=
        (abs_airy_mul_one_sub_psi hC hf2 hpsi (a := t) (b := y) hw).trans (by gcongr)
      have h2 : |Real.airyAi (y + w) * Real.airyAi (t + w)| ≤
          C * (1 + C * Real.exp (-(x - 1))) * Real.exp (-y) * Real.exp (-w) := by
        have he1 : Real.exp (-y - t) ≤ Real.exp (-y) * Real.exp (-(x - 1)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have he2 : Real.exp (-2 * w) ≤ Real.exp (-w) := Real.exp_le_exp.mpr (by linarith [hw.out])
        calc |Real.airyAi (y + w) * Real.airyAi (t + w)|
            ≤ C ^ 2 * Real.exp (-y - t) * Real.exp (-2 * w) := abs_prod_airy_shift hC hf1 hf1 y t w
          _ ≤ C ^ 2 * (Real.exp (-y) * Real.exp (-(x - 1))) * Real.exp (-w) := by gcongr
          _ = C * (C * Real.exp (-(x - 1))) * Real.exp (-y) * Real.exp (-w) := by ring
          _ ≤ C * (1 + C * Real.exp (-(x - 1))) * Real.exp (-y) * Real.exp (-w) := by
                gcongr; linarith
      have hm : M * Real.exp (-1 * w) =
          C * (1 + C * Real.exp (-y)) * Real.exp (-(x - 1)) * Real.exp (-w) +
          C * (1 + C * Real.exp (-(x - 1))) * Real.exp (-y) * Real.exp (-w) := by
        dsimp only [M]; rw [show (-1 : ℝ) * w = -w by ring]; ring
      exact (abs_sub _ _).trans (by linarith))
    ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul M)
    (Eventually.of_forall fun w t _ ↦ by
      have d1 : HasDerivAt (fun u ↦ Real.airyAi (u + w) * (1 - ∫ v in Ioi (y + w), Real.airyAi v))
          (deriv Real.airyAi (t + w) * (1 - ∫ v in Ioi (y + w), Real.airyAi v)) t := by
        simpa [Function.comp_def] using ((differentiable_airyAi_real (t + w)).hasDerivAt.comp t
          ((hasDerivAt_id t).add_const w)).mul_const (1 - ∫ v in Ioi (y + w), Real.airyAi v)
      have d2 : HasDerivAt (fun u ↦ Real.airyAi (y + w) * (1 - ∫ v in Ioi (u + w), Real.airyAi v))
          (Real.airyAi (y + w) * Real.airyAi (t + w)) t := by
        simpa [Function.comp_def] using (((hasDerivAt_airyPsi (t + w)).comp t
          ((hasDerivAt_id t).add_const w)).const_sub (1 : ℝ)).const_mul (Real.airyAi (y + w))
      exact d1.sub d2)).2
  refine (hd_int.const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
  have hint1 := integrableOn_Ioi_of_exp
    (f := fun w ↦ deriv Real.airyAi (x + w) * (1 - ∫ u in Ioi (y + w), Real.airyAi u))
    zero_lt_one 0
    (show Continuous fun w ↦ deriv Real.airyAi (x + w) * (1 - ∫ u in Ioi (y + w), Real.airyAi u)
      from (continuous_deriv_airyAi_real.comp (continuous_const.add continuous_id)).mul
        (continuous_const.sub (hcont_psi.comp (continuous_const.add continuous_id)))
      ).aestronglyMeasurable
    (C := C * (1 + C * Real.exp (-y)) * Real.exp (-x)) fun w hw ↦ by
      rw [show (-1 : ℝ) * w = -w by ring]
      exact abs_airy_mul_one_sub_psi hC hf2 hpsi (a := x) (b := y) hw
  have hint2 := integrableOn_Ioi_of_exp
    (f := fun w ↦ Real.airyAi (x + w) * Real.airyAi (y + w)) (by norm_num : (0 : ℝ) < 2) 0
    (show Continuous fun w ↦ Real.airyAi (x + w) * Real.airyAi (y + w) from
      (Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
        (Real.continuous_airyAi.comp (continuous_const.add continuous_id))).aestronglyMeasurable
    fun w _ ↦ abs_prod_airy_shift hC hf1 hf1 x y w
  have hlim1 : Tendsto (fun w : ℝ ↦ Real.airyAi (x + w)) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun w ↦ C * Real.exp (-x) * Real.exp (-w))
      (fun w ↦ by
        rw [Real.norm_eq_abs]
        exact (hf1 _).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring))
      (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul _)
  have hlim2 : Tendsto (fun w : ℝ ↦ 1 - ∫ u in Ioi (y + w), Real.airyAi u) atTop (𝓝 1) := by
    have hadd : Tendsto (fun w : ℝ ↦ y + w) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).congr fun w ↦ add_comm w y
    simpa using tendsto_const_nhds.sub (tendsto_airyPsi_atTop.comp hadd)
  have hlim0 : Tendsto (fun w : ℝ ↦
      Real.airyAi (x + w) * (1 - ∫ u in Ioi (y + w), Real.airyAi u)) atTop (𝓝 0) := by
    simpa using hlim1.mul hlim2
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun w ↦ Real.airyAi (x + w) * (1 - ∫ u in Ioi (y + w), Real.airyAi u))
    (f' := fun w ↦ deriv Real.airyAi (x + w) * (1 - ∫ u in Ioi (y + w), Real.airyAi u) +
      Real.airyAi (x + w) * Real.airyAi (y + w))
    (fun w _ ↦ by
      have d1 : HasDerivAt (fun u ↦ Real.airyAi (x + u)) (deriv Real.airyAi (x + w)) w := by
        simpa [Function.comp_def] using
          (differentiable_airyAi_real (x + w)).hasDerivAt.comp w ((hasDerivAt_id w).const_add x)
      have d2 : HasDerivAt (fun u ↦ 1 - ∫ v in Ioi (y + u), Real.airyAi v) (Real.airyAi (y + w))
          w := by
        simpa [Function.comp_def] using
          ((hasDerivAt_airyPsi (y + w)).comp w ((hasDerivAt_id w).const_add y)).const_sub 1
      exact d1.mul d2)
    (hint1.add hint2) hlim0
  rw [integral_add hint1 hint2, add_zero, add_zero, zero_sub] at hftc
  have hcomm : (fun w : ℝ ↦ Real.airyAi (y + w) * Real.airyAi (x + w)) =
      fun w ↦ Real.airyAi (x + w) * Real.airyAi (y + w) := funext fun w ↦ mul_comm _ _
  rw [integral_sub hint1 (hcomm ▸ hint2), hcomm, goeAiryS_def, tw_re_aiKer_eq_int_Ioi₁]
  linarith

private lemma tendsto_goeAiryISmooth_fst_atTop (y : ℝ) :
    Tendsto (fun x : ℝ ↦ goeAiryISmooth x y) atTop
      (𝓝 ((1 / 2 : ℝ) * ∫ u in Ioi y, Real.airyAi u)) := by
  have hfun : (fun x : ℝ ↦ goeAiryISmooth x y) = fun x ↦
      -(1 / 2 : ℝ) * ∫ w in Ioi (0 : ℝ),
        (Real.airyAi (x + w) * (1 - ∫ u in Ioi (y + w), Real.airyAi u) -
          Real.airyAi (y + w) * (1 - ∫ u in Ioi (x + w), Real.airyAi u)) :=
    funext fun x ↦ goeAiryISmooth_def x y
  rw [hfun]
  obtain ⟨C, hC, hbd⟩ := abs_airyAi_le_exp_mul (σ := 1) zero_lt_one
  have hf1 : ∀ u, |Real.airyAi u| ≤ C * Real.exp (-u) := fun u ↦ by simpa using hbd u
  have hpsi := abs_airyPsi_le hf1
  have hcont_psi : Continuous fun a : ℝ ↦ ∫ u in Ioi a, Real.airyAi u :=
    continuous_iff_continuousAt.mpr fun a ↦ (hasDerivAt_airyPsi a).continuousAt
  let B : ℝ := C * (1 + C * Real.exp (-y)) + C * (1 + C) * Real.exp (-y)
  have hlim_int : Tendsto (fun x : ℝ ↦ ∫ w in Ioi (0 : ℝ),
      (Real.airyAi (x + w) * (1 - ∫ u in Ioi (y + w), Real.airyAi u) -
        Real.airyAi (y + w) * (1 - ∫ u in Ioi (x + w), Real.airyAi u)))
      atTop (𝓝 (∫ w in Ioi (0 : ℝ), -Real.airyAi (y + w))) :=
    tendsto_integral_filter_of_dominated_convergence (fun w ↦ B * Real.exp (-w))
      (Eventually.of_forall fun x ↦
        (((Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
          (continuous_const.sub (hcont_psi.comp (continuous_const.add continuous_id)))).sub
        ((Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
          (continuous_const.sub (hcont_psi.comp (continuous_const.add continuous_id))))
          ).aestronglyMeasurable)
      (eventually_atTop.mpr ⟨(0 : ℝ), fun x hx ↦
        (ae_restrict_mem measurableSet_Ioi).mono fun w hw ↦ by
          rw [Real.norm_eq_abs]
          have hex : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have h1 : |Real.airyAi (x + w) * (1 - ∫ u in Ioi (y + w), Real.airyAi u)| ≤
              C * (1 + C * Real.exp (-y)) * Real.exp (-w) :=
            (abs_airy_mul_one_sub_psi hC hf1 hpsi (a := x) (b := y) hw).trans
              (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hex)
                (Real.exp_pos _).le)
          have h2 : |Real.airyAi (y + w) * (1 - ∫ u in Ioi (x + w), Real.airyAi u)| ≤
              C * (1 + C) * Real.exp (-y) * Real.exp (-w) :=
            (abs_airy_mul_one_sub_psi hC hf1 hpsi (a := y) (b := x) hw).trans (by
              have hC1 : 1 + C * Real.exp (-x) ≤ 1 + C := by nlinarith
              gcongr)
          exact (abs_sub _ _).trans (by dsimp only [B]; linarith)⟩)
      (by
        simpa [neg_one_mul] using (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul B)
      (Eventually.of_forall fun w ↦ by
        have h1 : Tendsto (fun x : ℝ ↦ Real.airyAi (x + w)) atTop (𝓝 0) :=
          squeeze_zero_norm (a := fun x ↦ C * Real.exp (-w) * Real.exp (-x))
            (fun x ↦ by
              rw [Real.norm_eq_abs]
              exact (hf1 _).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring))
            (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul _)
        have h2 : Tendsto (fun x : ℝ ↦ 1 - ∫ u in Ioi (x + w), Real.airyAi u) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub
            (tendsto_airyPsi_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds))
        simpa using (h1.mul_const _).sub (h2.const_mul _))
  have hshift : ∫ w in Ioi (0 : ℝ), -Real.airyAi (y + w) = -(∫ u in Ioi y, Real.airyAi u) := by
    rw [integral_neg]; congr 1
    have h := (measurePreserving_add_right (volume : Measure ℝ) y).setIntegral_preimage_emb
      (measurableEmbedding_addRight y) Real.airyAi (Ioi y)
    have hpre : (fun w : ℝ ↦ w + y) ⁻¹' Ioi y = Ioi (0 : ℝ) := by ext w; simp
    rw [hpre] at h; rw [← h]
    exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by rw [add_comm]
  rw [hshift] at hlim_int; simpa using hlim_int.const_mul (-(1 / 2 : ℝ))

private lemma continuous_and_exp_goeAiryD (y : ℝ) :
    Continuous (fun t : ℝ ↦ goeAiryD t y) ∧
    ∃ C > 0, ∀ t : ℝ, |goeAiryD t y| ≤ C * Real.exp (-t) := by
  obtain ⟨C, hC, hbd⟩ := real_airy_bounds 1 zero_lt_one
  have hf1 : ∀ u, |Real.airyAi u| ≤ C * Real.exp (-u) := fun u ↦ by simpa using (hbd u).1
  have hf2 : ∀ u, |deriv Real.airyAi u| ≤ C * Real.exp (-u) := fun u ↦ by simpa using (hbd u).2
  have hfun : (fun t : ℝ ↦ goeAiryD t y) = fun t ↦ (1 / 2 : ℝ) *
      ∫ w in Ioi (0 : ℝ), (deriv Real.airyAi (t + w) * Real.airyAi (y + w) -
        Real.airyAi (t + w) * deriv Real.airyAi (y + w)) := funext fun t ↦ goeAiryD_def t y
  have hcont_w : ∀ u : ℝ, Continuous fun w : ℝ ↦
      deriv Real.airyAi (u + w) * Real.airyAi (y + w) -
        Real.airyAi (u + w) * deriv Real.airyAi (y + w) := fun u ↦
    ((continuous_deriv_airyAi_real.comp (continuous_const.add continuous_id)).mul
      (Real.continuous_airyAi.comp (continuous_const.add continuous_id))).sub
    ((Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
      (continuous_deriv_airyAi_real.comp (continuous_const.add continuous_id)))
  refine ⟨continuous_iff_continuousAt.mpr fun t ↦ ?_,
    (C ^ 2 / 2) * Real.exp (-y), by positivity, fun t ↦ ?_⟩
  · rw [hfun]
    refine ContinuousAt.const_mul (continuousAt_of_dominated
      (bound := fun w ↦ 2 * C ^ 2 * Real.exp (-(t - 1) - y) * Real.exp (-2 * w))
      (Eventually.of_forall fun u ↦ (hcont_w u).aestronglyMeasurable)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds t zero_lt_one) fun u hu ↦
        Eventually.of_forall fun w ↦ by
          have hut : t - 1 ≤ u := by
            have := Metric.mem_ball.mp hu; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
          rw [Real.norm_eq_abs]
          have h1 := abs_prod_airy_shift hC hf2 hf1 u y w
          have h2 := abs_prod_airy_shift hC hf1 hf2 u y w
          have he : Real.exp (-u - y) ≤ Real.exp (-(t - 1) - y) := Real.exp_le_exp.mpr (by linarith)
          exact (abs_sub _ _).trans (by
            calc _ ≤ 2 * C ^ 2 * Real.exp (-u - y) * Real.exp (-2 * w) := by linarith
              _ ≤ _ := by gcongr))
      ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _)
      (Eventually.of_forall fun w ↦
        (((continuous_deriv_airyAi_real.comp (continuous_id.add continuous_const)).mul
          continuous_const).sub
        ((Real.continuous_airyAi.comp (continuous_id.add continuous_const)).mul
          continuous_const)).continuousAt)) _
  · rw [goeAiryD_def, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h := abs_integral_Ioi_le_of_exp
      (f := fun w ↦ deriv Real.airyAi (t + w) * Real.airyAi (y + w) -
        Real.airyAi (t + w) * deriv Real.airyAi (y + w)) (by norm_num : (0 : ℝ) < 2) 0
      (hcont_w t).aestronglyMeasurable (C := 2 * C ^ 2 * Real.exp (-t - y)) fun w _ ↦
        (abs_sub _ _).trans (by
          linarith [abs_prod_airy_shift hC hf2 hf1 t y w, abs_prod_airy_shift hC hf1 hf2 t y w])
    simp only [mul_zero, Real.exp_zero, mul_one] at h
    have hex : Real.exp (-t - y) = Real.exp (-y) * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hex] at h; linarith

/-- Operator identity `(ε D)(x, y) = S(y, x) - (1/2) (S(y, 0) + (1/2) Ai(y))` (shifted by `s`). -/
theorem integral_skewSign_goeAiryD (s : ℝ) {x y : ℝ} (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), skewSign (x - t) * goeAiryD (t + s) (y + s) =
      goeAiryS (y + s) (x + s) - (goeAiryS (y + s) s + (1 / 2 : ℝ) * Real.airyAi (y + s)) / 2 := by
  obtain ⟨hcontD, CD, _, hbdD⟩ := continuous_and_exp_goeAiryD (y + s)
  have hd : ∀ t ≥ 0, HasDerivAt (fun u : ℝ ↦ goeAiryS (y + s) (u + s))
      (goeAiryD (t + s) (y + s)) t := fun t _ ↦ by
    have h1 := (hasDerivAt_goeAiryS_snd (y + s) (t + s)).comp t ((hasDerivAt_id t).add_const s)
    refine h1.congr_deriv ?_; rw [mul_one, goeAiryD_swap]; ring
  have hintD := integrableOn_Ioi_of_exp (f := fun t ↦ goeAiryD (t + s) (y + s)) zero_lt_one 0
    (hcontD.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    (C := CD * Real.exp (-s)) fun t _ ↦ (hbdD (t + s)).trans_eq (by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  simpa using integral_skewSign_deriv hd (hcontD.comp (continuous_id.add continuous_const)) hintD
    ((tendsto_goeAiryS_snd_atTop (y + s)).comp (tendsto_id.atTop_add tendsto_const_nhds)) hx

/-- Operator identity `(ε S)(x, y) = I_smooth(x, y) - (1/2) (I_smooth(0, y) + (1/2) ψ(y))`
(shifted by `s`). -/
theorem integral_skewSign_goeAiryS (s : ℝ) {x y : ℝ} (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), skewSign (x - t) * goeAiryS (t + s) (y + s) =
      goeAiryISmooth (x + s) (y + s) -
        (goeAiryISmooth s (y + s) + (1 / 2 : ℝ) * ∫ u in Ioi (y + s), Real.airyAi u) / 2 := by
  obtain ⟨C, hC, hbd⟩ := abs_airyAi_le_exp_mul (σ := 1) zero_lt_one
  have hf1 : ∀ u, |Real.airyAi u| ≤ C * Real.exp (-u) := fun u ↦ by simpa using hbd u
  have hd : ∀ t ≥ 0, HasDerivAt (fun u : ℝ ↦ goeAiryISmooth (u + s) (y + s))
      (goeAiryS (t + s) (y + s)) t := fun t _ ↦ by
    simpa [Function.comp_def] using
      (hasDerivAt_goeAiryISmooth_fst (t + s) (y + s)).comp t ((hasDerivAt_id t).add_const s)
  have hcontS : Continuous fun t : ℝ ↦ goeAiryS (t + s) (y + s) := by
    have hfun : (fun t : ℝ ↦ goeAiryS (t + s) (y + s)) = fun t ↦
        (airyKernel ((y + s : ℝ) : ℂ) ((t + s : ℝ) : ℂ)).re +
          (1 / 2 : ℝ) * Real.airyAi (t + s) * (1 - ∫ u in Ioi (y + s), Real.airyAi u) :=
      funext fun t ↦ by
        rw [goeAiryS_def, tw_re_aiKer_eq_int_Ioi₁, tw_re_aiKer_eq_int_Ioi₁]
        congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ mul_comm _ _
    rw [hfun]
    exact (continuous_iff_continuousAt.mpr fun t ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ (airyKernel ((y + s : ℝ) : ℂ) ((u + s : ℝ) : ℂ)).re)
          (∫ w in Ioi (0 : ℝ), Real.airyAi (y + s + w) * deriv Real.airyAi (t + s + w)) t := by
        simpa [Function.comp_def] using
          (hasDerivAt_airyKernel_snd (y + s) (t + s)).comp t ((hasDerivAt_id t).add_const s)
      exact h1.continuousAt).add
      ((continuous_const.mul (Real.continuous_airyAi.comp (continuous_id.add continuous_const))).mul
        continuous_const)
  have hintS := integrableOn_Ioi_of_exp (f := fun t ↦ goeAiryS (t + s) (y + s)) zero_lt_one 0
    hcontS.aestronglyMeasurable
    (C := (C ^ 2 / 2) * Real.exp (-s - (y + s)) +
      (1 / 2 : ℝ) * C * Real.exp (-s) * |1 - ∫ u in Ioi (y + s), Real.airyAi u|) fun t _ ↦ by
      rw [goeAiryS_def, tw_re_aiKer_eq_int_Ioi₁, show (-1 : ℝ) * t = -t by ring]
      have h1 := abs_integral_Ioi_le_of_exp
        (f := fun w ↦ Real.airyAi (t + s + w) * Real.airyAi (y + s + w)) (by norm_num : (0 : ℝ) < 2)
        0 (show Continuous fun w ↦ Real.airyAi (t + s + w) * Real.airyAi (y + s + w) from
          (Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
            (Real.continuous_airyAi.comp (continuous_const.add continuous_id))).aestronglyMeasurable
        fun w _ ↦ abs_prod_airy_shift hC hf1 hf1 (t + s) (y + s) w
      simp only [mul_zero, Real.exp_zero, mul_one] at h1
      have hex1 : Real.exp (-(t + s) - (y + s)) = Real.exp (-s - (y + s)) * Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : |(1 / 2 : ℝ) * Real.airyAi (t + s) * (1 - ∫ u in Ioi (y + s), Real.airyAi u)| ≤
          (1 / 2 : ℝ) * C * Real.exp (-s) * |1 - ∫ u in Ioi (y + s), Real.airyAi u| *
            Real.exp (-t) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have ha : |Real.airyAi (t + s)| ≤ C * Real.exp (-s) * Real.exp (-t) :=
          (hf1 _).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
        calc _ ≤ (1 / 2 : ℝ) * (C * Real.exp (-s) * Real.exp (-t)) *
              |1 - ∫ u in Ioi (y + s), Real.airyAi u| := by gcongr
          _ = _ := by ring
      rw [hex1] at h1; exact (abs_add_le _ _).trans (by linarith)
  simpa using integral_skewSign_deriv hd hcontS hintS
    ((tendsto_goeAiryISmooth_fst_atTop (y + s)).comp (tendsto_id.atTop_add tendsto_const_nhds)) hx

/-- Operator identity `(D 1)(x) = K(x, 0) - (1/2) ψ(0) Ai(x)` (shifted by `s`). -/
theorem integral_goeAiryD_one (s x : ℝ) :
    ∫ y in Ioi (0 : ℝ), goeAiryD (x + s) (y + s) =
      (airyKernel ((x + s : ℝ) : ℂ) (s : ℂ)).re -
        ((1 / 2 : ℝ) * ∫ u in Ioi s, Real.airyAi u) * Real.airyAi (x + s) := by
  obtain ⟨hcontD, CD, _, hbdD⟩ := continuous_and_exp_goeAiryD (x + s)
  have hd : ∀ y ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ -goeAiryS (x + s) (t + s))
      (goeAiryD (x + s) (y + s)) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ goeAiryS (x + s) (t + s)) (-goeAiryD (x + s) (y + s)) y := by
      simpa [Function.comp_def] using
        (hasDerivAt_goeAiryS_snd (x + s) (y + s)).comp y ((hasDerivAt_id y).add_const s)
    exact ((hasDerivAt_neg (goeAiryS (x + s) (y + s))).comp y h1).congr_deriv (by ring)
  have hswap : (fun y : ℝ ↦ goeAiryD (x + s) (y + s)) = fun y ↦ -goeAiryD (y + s) (x + s) :=
    funext fun y ↦ by rw [goeAiryD_swap]
  have hintD : IntegrableOn (fun y : ℝ ↦ goeAiryD (x + s) (y + s)) (Ioi 0) := by
    rw [hswap]
    exact (integrableOn_Ioi_of_exp (f := fun t ↦ goeAiryD (t + s) (x + s)) zero_lt_one 0
      (hcontD.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (C := CD * Real.exp (-s)) fun t _ ↦ (hbdD (t + s)).trans_eq (by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring)).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hintD
    (((tendsto_goeAiryS_snd_atTop (x + s)).comp (tendsto_id.atTop_add tendsto_const_nhds)).neg)
  rw [hftc, zero_add, goeAiryS_def]; ring

/-- Quadratic Airy tail identity `∫_0^∞ Ai(w + s) ψ(w + s) dw = (1/2) ψ(s)²`. -/
theorem integral_airyPsi_mul_airyAi (s : ℝ) :
    ∫ w in Ioi (0 : ℝ), Real.airyAi (w + s) * (∫ u in Ioi (w + s), Real.airyAi u) =
      (1 / 2 : ℝ) * (∫ u in Ioi s, Real.airyAi u) ^ 2 := by
  let ψ : ℝ → ℝ := fun w ↦ ∫ u in Ioi (w + s), Real.airyAi u
  obtain ⟨C, hC, hbd⟩ := abs_airyAi_le_exp_mul (σ := 1) zero_lt_one
  have hf1 : ∀ u, |Real.airyAi u| ≤ C * Real.exp (-u) := fun u ↦ by simpa using hbd u
  have hψ_d : ∀ w : ℝ, HasDerivAt ψ (-Real.airyAi (w + s)) w := fun w ↦ by
    simpa [Function.comp_def, ψ] using
      (hasDerivAt_airyPsi (w + s)).comp w ((hasDerivAt_id w).add_const s)
  have hd : ∀ w ∈ Ici (0 : ℝ), HasDerivAt (fun t ↦ -(1 / 2 : ℝ) * (ψ t) ^ 2)
      (Real.airyAi (w + s) * ψ w) w := fun w _ ↦
    (((hψ_d w).pow 2).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
  have hcont : Continuous fun w : ℝ ↦ Real.airyAi (w + s) * ψ w :=
    (Real.continuous_airyAi.comp (continuous_id.add continuous_const)).mul
      (continuous_iff_continuousAt.mpr fun w ↦ (hψ_d w).continuousAt)
  have hint := integrableOn_Ioi_of_exp (f := fun w ↦ Real.airyAi (w + s) * ψ w)
    (by norm_num : (0 : ℝ) < 2) 0 hcont.aestronglyMeasurable
    (C := C ^ 2 * Real.exp (-2 * s)) fun w _ ↦ by
      rw [abs_mul]
      have hex : Real.exp (-(w + s)) * Real.exp (-(w + s)) =
          Real.exp (-2 * s) * Real.exp (-2 * w) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc _ ≤ (C * Real.exp (-(w + s))) * (C * Real.exp (-(w + s))) :=
            mul_le_mul (hf1 _) (abs_airyPsi_le hf1 _) (abs_nonneg _) (by positivity)
        _ = _ := by linear_combination C ^ 2 * hex
  have hlim : Tendsto (fun t ↦ -(1 / 2 : ℝ) * (ψ t) ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_airyPsi_atTop.comp
      (tendsto_id.atTop_add tendsto_const_nhds)).pow 2).const_mul (-(1 / 2 : ℝ))
  simpa [ψ] using integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim

/-- Integral normalization `∫_0^∞ (S(y + s, s) + (1/2) Ai(y + s)) dy = ∫_s^∞ Ai(u) du`. -/
theorem integral_goeAiryH (s : ℝ) :
    ∫ y in Ioi (0 : ℝ), (goeAiryS (y + s) s + (1 / 2 : ℝ) * Real.airyAi (y + s)) =
      ∫ u in Ioi s, Real.airyAi u := by
  let ψ0 : ℝ := ∫ u in Ioi s, Real.airyAi u
  have hfun : (fun y : ℝ ↦ goeAiryS (y + s) s + (1 / 2 : ℝ) * Real.airyAi (y + s)) =
      fun y ↦ (airyKernel ((y + s : ℝ) : ℂ) (s : ℂ)).re + (1 - ψ0 / 2) * Real.airyAi (y + s) :=
    funext fun y ↦ by rw [goeAiryS_def]; dsimp only [ψ0]; ring
  rw [hfun]
  obtain ⟨C, hC, hbd⟩ := abs_airyAi_le_exp_mul (σ := 1) zero_lt_one
  have hf1 : ∀ u, |Real.airyAi u| ≤ C * Real.exp (-u) := fun u ↦ by simpa using hbd u
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ Real.airyAi (p.1 + s + p.2) * Real.airyAi (s + p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul (C * Real.exp (-s))).mul_prod
      ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul (C * Real.exp (-s)))).mono'
      (show Continuous fun p : ℝ × ℝ ↦ Real.airyAi (p.1 + s + p.2) * Real.airyAi (s + p.2) from
        (Real.continuous_airyAi.comp ((continuous_fst.add continuous_const).add continuous_snd)).mul
          (Real.continuous_airyAi.comp (continuous_const.add continuous_snd))).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_prod_airy_shift hC hf1 hf1 (p.1 + s) s p.2).trans_eq ?_
        have hex : Real.exp (-(p.1 + s) - s) =
            (Real.exp (-s) * Real.exp (-1 * p.1)) * Real.exp (-s) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [hex]; ring)
  have hK_int : ∫ y in Ioi (0 : ℝ), (airyKernel ((y + s : ℝ) : ℂ) (s : ℂ)).re =
      (1 / 2 : ℝ) * ψ0 ^ 2 := by
    have hrw : (fun y : ℝ ↦ (airyKernel ((y + s : ℝ) : ℂ) (s : ℂ)).re) =
        fun y ↦ ∫ w in Ioi (0 : ℝ), Real.airyAi (y + s + w) * Real.airyAi (s + w) :=
      funext fun y ↦ tw_re_aiKer_eq_int_Ioi₁ (y + s) s
    rw [hrw, integral_integral_swap hint_prod]
    have hinner : ∀ w : ℝ, ∫ y in Ioi (0 : ℝ), Real.airyAi (y + s + w) * Real.airyAi (s + w) =
        Real.airyAi (w + s) * ∫ u in Ioi (w + s), Real.airyAi u := fun w ↦ by
      rw [integral_mul_const, show s + w = w + s by ring, mul_comm]; congr 1
      have h := (measurePreserving_add_right (volume : Measure ℝ) (w + s)).setIntegral_preimage_emb
        (measurableEmbedding_addRight (w + s)) Real.airyAi (Ioi (w + s))
      have hpre : (fun y : ℝ ↦ y + (w + s)) ⁻¹' Ioi (w + s) = Ioi (0 : ℝ) := by ext y; simp
      rw [hpre] at h; rw [← h]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by congr 1; ring
    simp_rw [hinner]; exact integral_airyPsi_mul_airyAi s
  have hA_int : ∫ y in Ioi (0 : ℝ), Real.airyAi (y + s) = ψ0 := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) s).setIntegral_preimage_emb
      (measurableEmbedding_addRight s) Real.airyAi (Ioi s)
    have hpre : (fun y : ℝ ↦ y + s) ⁻¹' Ioi s = Ioi (0 : ℝ) := by ext y; simp
    rw [hpre] at h; exact h
  have hint1 : IntegrableOn (fun y : ℝ ↦ (airyKernel ((y + s : ℝ) : ℂ) (s : ℂ)).re) (Ioi 0) := by
    have hrw : (fun y : ℝ ↦ (airyKernel ((y + s : ℝ) : ℂ) (s : ℂ)).re) =
        fun y ↦ ∫ w in Ioi (0 : ℝ), Real.airyAi (y + s + w) * Real.airyAi (s + w) :=
      funext fun y ↦ tw_re_aiKer_eq_int_Ioi₁ (y + s) s
    rw [hrw]; exact hint_prod.integral_prod_left
  have hint2 := (integrableOn_Ioi_of_exp (f := fun y ↦ Real.airyAi (y + s)) zero_lt_one 0
    (Real.continuous_airyAi.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    (C := C * Real.exp (-s)) fun y _ ↦ (hf1 _).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)).const_mul (1 - ψ0 / 2)
  rw [integral_add hint1 hint2, hK_int, integral_const_mul, hA_int]; ring

/-- Identity `g_s(y) = (B_s (1 - ψ_s))(y) - c_s (1 - ψ_s(y))` connecting the reduced `(1, 0)`
row vector to the Hankel operator `B_s`. -/
theorem goeAiryG_eq_Bv_sub_cv (s y : ℝ) :
    goeAiryISmooth s (y + s) + (1 / 2 : ℝ) * (∫ u in Ioi (y + s), Real.airyAi u) =
      (∫ w in Ioi (0 : ℝ), Real.airyAi (y + w + s) * (1 - ∫ u in Ioi (w + s), Real.airyAi u)) -
        ((1 / 2 : ℝ) * ∫ u in Ioi s, Real.airyAi u) * (1 - ∫ u in Ioi (y + s), Real.airyAi u) := by
  let ψ : ℝ → ℝ := fun t ↦ ∫ u in Ioi (t + s), Real.airyAi u
  let c : ℝ := (1 / 2 : ℝ) * ∫ u in Ioi s, Real.airyAi u
  let LHS : ℝ → ℝ := fun t ↦ goeAiryISmooth s (t + s) + (1 / 2 : ℝ) * ψ t
  let RHS : ℝ → ℝ := fun t ↦
    (∫ w in Ioi (0 : ℝ), Real.airyAi (t + w + s) * (1 - ψ w)) - c * (1 - ψ t)
  change LHS y = RHS y
  obtain ⟨C, hC, hbd⟩ := real_airy_bounds 1 zero_lt_one
  have hf1 : ∀ u, |Real.airyAi u| ≤ C * Real.exp (-u) := fun u ↦ by simpa using (hbd u).1
  have hf2 : ∀ u, |deriv Real.airyAi u| ≤ C * Real.exp (-u) := fun u ↦ by simpa using (hbd u).2
  have hpsi := abs_airyPsi_le hf1
  have hψ_d : ∀ t : ℝ, HasDerivAt ψ (-Real.airyAi (t + s)) t := fun t ↦ by
    simpa [Function.comp_def, ψ] using
      (hasDerivAt_airyPsi (t + s)).comp t ((hasDerivAt_id t).add_const s)
  have hcont_psi : Continuous ψ := continuous_iff_continuousAt.mpr fun t ↦ (hψ_d t).continuousAt
  have hd_LHS : ∀ t : ℝ, HasDerivAt LHS (-(goeAiryS (t + s) s + (1 / 2 : ℝ) * Real.airyAi (t + s)))
      t := fun t ↦ by
    have hswap : LHS = fun u ↦ -goeAiryISmooth (u + s) s + (1 / 2 : ℝ) * ψ u :=
      funext fun u ↦ by dsimp only [LHS]; rw [goeAiryISmooth_swap]
    rw [hswap]
    have d1 : HasDerivAt (fun u ↦ -goeAiryISmooth (u + s) s) (-goeAiryS (t + s) s) t := by
      have h : HasDerivAt (fun u ↦ goeAiryISmooth (u + s) s) (goeAiryS (t + s) s) t := by
        simpa [Function.comp_def] using
          (hasDerivAt_goeAiryISmooth_fst (t + s) s).comp t ((hasDerivAt_id t).add_const s)
      exact ((hasDerivAt_neg (goeAiryISmooth (t + s) s)).comp t h).congr_deriv (by ring)
    exact (d1.add ((hψ_d t).const_mul (1 / 2))).congr_deriv (by ring)
  have hd_RHS : ∀ t : ℝ, HasDerivAt RHS (-(goeAiryS (t + s) s + (1 / 2 : ℝ) * Real.airyAi (t + s)))
      t := fun t ↦ by
    have hcont : ∀ u : ℝ, Continuous fun w : ℝ ↦ Real.airyAi (u + w + s) * (1 - ψ w) := fun u ↦
      (Real.continuous_airyAi.comp ((continuous_const.add continuous_id).add continuous_const)).mul
        (continuous_const.sub hcont_psi)
    have hcont' : Continuous fun w : ℝ ↦ deriv Real.airyAi (t + w + s) * (1 - ψ w) :=
      (continuous_deriv_airyAi_real.comp
        ((continuous_const.add continuous_id).add continuous_const)).mul
        (continuous_const.sub hcont_psi)
    have hshift_bd : ∀ (f : ℝ → ℝ), (∀ u, |f u| ≤ C * Real.exp (-u)) →
        ∀ {u w : ℝ}, 0 < w → |f (u + w + s) * (1 - ψ w)| ≤
          C * (1 + C * Real.exp (-s)) * Real.exp (-(u + s)) * Real.exp (-w) :=
      fun f hf u w hw ↦ by
        have h := abs_airy_mul_one_sub_psi hC hf hpsi (a := u + s) (b := s) hw
        simpa [ψ, show u + s + w = u + w + s by ring, show s + w = w + s by ring] using h
    have hint0 := integrableOn_Ioi_of_exp zero_lt_one 0 (hcont t).aestronglyMeasurable
      (C := C * (1 + C * Real.exp (-s)) * Real.exp (-(t + s))) fun w hw ↦ by
        rw [show (-1 : ℝ) * w = -w by ring]; exact hshift_bd _ hf1 hw
    have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun u w ↦ deriv Real.airyAi (u + w + s) * (1 - ψ w))
      (Metric.ball_mem_nhds t zero_lt_one)
      (Eventually.of_forall fun u ↦ (hcont u).aestronglyMeasurable) hint0
      hcont'.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun w hw u hu ↦ by
        have hut : t - 1 ≤ u := by
          have := Metric.mem_ball.mp hu; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
        rw [Real.norm_eq_abs, show (-1 : ℝ) * w = -w by ring]
        exact (hshift_bd _ hf2 hw).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
          (Real.exp_pos _).le))
      ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul
        (C * (1 + C * Real.exp (-s)) * Real.exp (-(t - 1 + s))))
      (Eventually.of_forall fun w u _ ↦ by
        simpa [Function.comp_def] using ((differentiable_airyAi_real (u + w + s)).hasDerivAt.comp u
          (((hasDerivAt_id u).add_const w).add_const s)).mul_const (1 - ψ w))).2
    refine (hd_int.sub (((hψ_d t).const_sub (1 : ℝ)).const_mul c)).congr_deriv ?_
    have hint1 := integrableOn_Ioi_of_exp zero_lt_one 0 hcont'.aestronglyMeasurable
      (C := C * (1 + C * Real.exp (-s)) * Real.exp (-(t + s))) fun w hw ↦ by
        rw [show (-1 : ℝ) * w = -w by ring]; exact hshift_bd _ hf2 hw
    have hint2 := integrableOn_Ioi_of_exp
      (f := fun w ↦ Real.airyAi (t + w + s) * Real.airyAi (w + s)) (by norm_num : (0 : ℝ) < 2) 0
      (show Continuous fun w ↦ Real.airyAi (t + w + s) * Real.airyAi (w + s) from
        (Real.continuous_airyAi.comp
          ((continuous_const.add continuous_id).add continuous_const)).mul
          (Real.continuous_airyAi.comp (continuous_id.add continuous_const))).aestronglyMeasurable
      (C := C ^ 2 * Real.exp (-(t + s) - s)) fun w _ ↦ by
        simpa [show t + s + w = t + w + s by ring, show s + w = w + s by ring] using
          abs_prod_airy_shift hC hf1 hf1 (t + s) s w
    have hlim1 : Tendsto (fun w : ℝ ↦ Real.airyAi (t + w + s)) atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun w ↦ C * Real.exp (-(t + s)) * Real.exp (-w))
        (fun w ↦ by
          rw [Real.norm_eq_abs]
          exact (hf1 _).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring))
        (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul _)
    have hlim2 : Tendsto (fun w : ℝ ↦ 1 - ψ w) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_airyPsi_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds))
    have hlim0 : Tendsto (fun w : ℝ ↦ Real.airyAi (t + w + s) * (1 - ψ w)) atTop (𝓝 0) := by
      simpa using hlim1.mul hlim2
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := fun w ↦ Real.airyAi (t + w + s) * (1 - ψ w))
      (f' := fun w ↦ deriv Real.airyAi (t + w + s) * (1 - ψ w) +
        Real.airyAi (t + w + s) * Real.airyAi (w + s))
      (fun w _ ↦ by
        have d1 : HasDerivAt (fun u ↦ Real.airyAi (t + u + s))
            (deriv Real.airyAi (t + w + s)) w := by
          simpa [Function.comp_def] using (differentiable_airyAi_real (t + w + s)).hasDerivAt.comp w
            (((hasDerivAt_id w).const_add t).add_const s)
        exact (d1.mul ((hψ_d w).const_sub 1)).congr_deriv (by ring))
      (hint1.add hint2) hlim0
    rw [integral_add hint1 hint2, add_zero, zero_sub] at hftc
    have hK_eq : ∫ w in Ioi (0 : ℝ), Real.airyAi (t + w + s) * Real.airyAi (w + s) =
        (airyKernel ((t + s : ℝ) : ℂ) (s : ℂ)).re := by
      rw [tw_re_aiKer_eq_int_Ioi₁]
      exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
        rw [show t + w + s = t + s + w by ring, show w + s = s + w by ring]
    rw [hK_eq] at hftc; rw [goeAiryS_def]; dsimp only [c, ψ] at hftc ⊢
    rw [zero_add] at hftc; linarith
  have hconst : ∀ t : ℝ, LHS t - RHS t = LHS y - RHS y := fun t ↦
    is_const_of_deriv_eq_zero (fun u ↦ ((hd_LHS u).sub (hd_RHS u)).differentiableAt)
      (fun u ↦ by rw [((hd_LHS u).sub (hd_RHS u)).deriv]; ring) t y
  have hlim_LHS : Tendsto LHS atTop (𝓝 (-c)) := by
    have hswap : LHS = fun u ↦ -goeAiryISmooth (u + s) s + (1 / 2 : ℝ) * ψ u :=
      funext fun u ↦ by dsimp only [LHS]; rw [goeAiryISmooth_swap]
    rw [hswap]
    simpa [c, ψ] using (((tendsto_goeAiryISmooth_fst_atTop s).comp
      (tendsto_id.atTop_add tendsto_const_nhds)).neg).add
      ((tendsto_airyPsi_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)).const_mul (1 / 2 : ℝ))
  have hlim_RHS : Tendsto RHS atTop (𝓝 (-c)) := by
    have h1 : Tendsto (fun t : ℝ ↦ ∫ w in Ioi (0 : ℝ), Real.airyAi (t + w + s) * (1 - ψ w))
        atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun t ↦ C * (1 + C * Real.exp (-s)) * Real.exp (-s) * Real.exp (-t))
        (fun t ↦ by
          rw [Real.norm_eq_abs]
          have h := abs_integral_Ioi_le_of_exp
            (f := fun w ↦ Real.airyAi (t + w + s) * (1 - ψ w)) zero_lt_one 0
            (show Continuous fun w ↦ Real.airyAi (t + w + s) * (1 - ψ w) from
              (Real.continuous_airyAi.comp
                ((continuous_const.add continuous_id).add continuous_const)).mul
                (continuous_const.sub hcont_psi)).aestronglyMeasurable
            (C := C * (1 + C * Real.exp (-s)) * Real.exp (-(t + s))) fun w hw ↦ by
              rw [show (-1 : ℝ) * w = -w by ring]
              simpa [ψ, show t + s + w = t + w + s by ring, show s + w = w + s by ring] using
                abs_airy_mul_one_sub_psi hC hf1 hpsi (a := t + s) (b := s) hw
          simp only [mul_zero, Real.exp_zero, div_one, mul_one] at h
          have hex : Real.exp (-(t + s)) = Real.exp (-s) * Real.exp (-t) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hex] at h; linarith)
        (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul _)
    have hψ_lim : Tendsto ψ atTop (𝓝 0) :=
      tendsto_airyPsi_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
    simpa [RHS] using h1.sub (((tendsto_const_nhds (x := (1 : ℝ))).sub hψ_lim).const_mul c)
  have hzero : LHS y - RHS y = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ (hconst t).symm)
      (by simpa using hlim_LHS.sub hlim_RHS)
  linarith

end ProbabilityTheory

end
