module

public import PaperLib.Probability.Diffusion.FeynmanKacBound

/-!
# Bernstein Concentration for Stationary Reversible 1D Ergodic Diffusions

Proves under standard Lean axioms the finite-time additive-functional Bernstein deviation
inequalities (both asymptotic-variance and Poincaré-variance forms) for the canonical reversible
Feller diffusion `ergodicDiffusionPathLaw b σ` associated with any ergodic one-dimensional
diffusion coefficient pair `(b, σ)` (`IsErgodicDiffusionCoeff b σ`), by optimizing the Chernoff
parameter in the sub-gamma exponential moment bound `ergodicDiffusionPathLaw_mgf_le`.

## Main declarations

* `PaperLib.ProbabilityTheory.ergodicDiffusionPathLaw_bernstein_asympVar`
* `PaperLib.ProbabilityTheory.ergodicDiffusionPathLaw_bernstein_poincare`
* `PaperLib.ProbabilityTheory.ergodicDiffusionPathLaw_bernstein`

## References

* C. Aeckerle-Willems and C. Strauch, *Concentration of scalar ergodic diffusions and some
  statistical implications*, Ann. Inst. Henri Poincaré Probab. Stat. 57 (2021), no. 4, 1857–1887.
* F. Gao, A. Guillin, and L. Wu, *Bernstein-type concentration inequalities for symmetric Markov
  processes*, Theory Probab. Appl. 58 (2014), no. 3, 358–382, Theorem 1.1.
* O. Loukianov, D. Loukianova, and S. Song, *Spectral gaps and exponential integrability of
  hitting times for diffusions*, Ann. Inst. Henri Poincaré Probab. Stat. 47 (2011), no. 3,
  679–698.

* `\label{sec:reversible-bernstein}`: module overview.
* `\label{thm:ergodic-reversible-bernstein}`:
  `ergodicDiffusionPathLaw_bernstein_asympVar`, `ergodicDiffusionPathLaw_bernstein_poincare`,
  `ergodicDiffusionPathLaw_bernstein`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 4. Chernoff Optimization and Bernstein Inequalities -/

section BernsteinInequalities

/-- One-sided Chernoff tail bound from the sub-gamma MGF bound. -/
private lemma ergodicDiffusionPathLaw_one_sided_bernstein {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) {g : ℝ → ℝ} {M : ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ M)
    (hg_lp : MemLp g 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)))
    (hmean : ∫ x, g x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) (ergodicDiffusionPathLaw b σ)).real
      {ω : C(ℝ≥0, ℝ) |
        Real.sqrt (ergodicAsympVarSqLp h (hg_lp.toLp g)) * Real.sqrt (2 * u) +
          diffusionPoincareConst b (fun y ↦ σ y ^ 2) * M * u / Real.sqrt t <
        (Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)} ≤
      Real.exp (-u) := by
  let P := ergodicDiffusionPathLaw b σ
  let P_π := stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P
  let C_P := diffusionPoincareConst b (fun y ↦ σ y ^ 2)
  let σ_sq := ergodicAsympVarSqLp h (hg_lp.toLp g)
  let a : ℝ := t * σ_sq
  let c : ℝ := C_P * M
  let S : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)
  have hrev := isReversibleDiffusionPathFamily_ergodicDiffusionPathLaw h
  have := hrev.isProbabilityMeasure_stationaryDiffusionPathLaw h
  have hCP_pos : 0 < C_P := diffusionPoincareConst_pos h
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hg_bdd 0)
  have hσ_nn : 0 ≤ σ_sq := ergodicAsympVarSqLp_nonneg h _
  have ha_nn : 0 ≤ a := mul_nonneg ht.le hσ_nn
  have hc_nn : 0 ≤ c := mul_nonneg hCP_pos.le hM0
  have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hset_eq : {ω : C(ℝ≥0, ℝ) |
      Real.sqrt σ_sq * Real.sqrt (2 * u) + C_P * M * u / Real.sqrt t <
        (Real.sqrt t)⁻¹ * S ω} =
      {ω : C(ℝ≥0, ℝ) | Real.sqrt (2 * a * u) + c * u < S ω} := by
    ext ω
    simp only [mem_ofPred_eq]
    have hmul : Real.sqrt t * (Real.sqrt σ_sq * Real.sqrt (2 * u) + C_P * M * u / Real.sqrt t) =
        Real.sqrt (2 * a * u) + c * u := by
      rw [mul_add, mul_div_cancel₀ _ hrt_pos.ne']
      congr 1
      rw [← mul_assoc, ← Real.sqrt_mul ht.le, ← Real.sqrt_mul ha_nn]
      congr 1; dsimp [a]; ring
    have hmul2 : Real.sqrt t * ((Real.sqrt t)⁻¹ * S ω) = S ω := by
      rw [← mul_assoc, mul_inv_cancel₀ hrt_pos.ne', one_mul]
    rw [← mul_lt_mul_iff_right₀ hrt_pos, hmul, hmul2]
  rw [hset_eq]
  have hjoint : Measurable (Function.uncurry fun (s : ℝ) (ω : C(ℝ≥0, ℝ)) ↦ g (ω s.toNNReal)) :=
    hg_meas.comp ((continuous_eval.comp (continuous_snd.prodMk
      (continuous_real_toNNReal.comp continuous_fst))).measurable)
  have hS_meas : Measurable S := by
    have hEq : S = fun ω ↦ ∫ s, (Function.uncurry fun (s : ℝ) (ω : C(ℝ≥0, ℝ)) ↦
        g (ω s.toNNReal)) (s, ω) ∂volume.restrict (Ioc (0 : ℝ) t) := by
      funext ω; exact intervalIntegral.integral_of_le ht.le
    rw [hEq]
    exact hjoint.stronglyMeasurable.integral_prod_left.measurable
  have hS_bdd (ω : C(ℝ≥0, ℝ)) : |S ω| ≤ t * M := by
    rw [show S ω = ∫ s in Ioc (0 : ℝ) t, g (ω s.toNNReal) from
      intervalIntegral.integral_of_le ht.le, ← Real.norm_eq_abs]
    simpa only [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le ht.le,
      sub_zero, mul_comm] using
      norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioc (0 : ℝ) t))
        (f := fun s ↦ g (ω s.toNNReal)) (C := M)
        (.of_forall fun s ↦ (Real.norm_eq_abs _).trans_le (hg_bdd _))
  have hmarkov (θ : ℝ) (hθ : 0 < θ) (hcθ : c * θ < 1) :
      P_π.real {ω : C(ℝ≥0, ℝ) | Real.sqrt (2 * a * u) + c * u < S ω} ≤
        Real.exp (a * θ ^ 2 / (2 * (1 - c * θ)) - θ * (Real.sqrt (2 * a * u) + c * u)) := by
    let r := Real.sqrt (2 * a * u) + c * u
    have hmgf := ergodicDiffusionPathLaw_mgf_le h hg_meas hg_bdd hg_lp hmean ht hθ.le hcθ
    have hexp_int : Integrable (fun ω ↦ Real.exp (θ * S ω)) P_π :=
      Integrable.of_bound
        (Real.continuous_exp.measurable.comp (hS_meas.const_mul θ) |>.aestronglyMeasurable)
        (Real.exp (θ * t * M))
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (by
            have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hS_bdd ω)) hθ.le; linarith))
    have hsub : {ω : C(ℝ≥0, ℝ) | r < S ω} ⊆
        {ω : C(ℝ≥0, ℝ) | Real.exp (θ * r) ≤ Real.exp (θ * S ω)} :=
      fun ω hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hω) hθ.le)
    have hcheb := mul_meas_ge_le_integral_of_nonneg (μ := P_π)
      (.of_forall fun ω ↦ (Real.exp_pos (θ * S ω)).le) hexp_int (Real.exp (θ * r))
    have hle : P_π.real {ω | r < S ω} ≤ Real.exp (-(θ * r)) * ∫ ω, Real.exp (θ * S ω) ∂P_π := by
      have h1 : P_π.real {ω | r < S ω} ≤ P_π.real {ω | Real.exp (θ * r) ≤ Real.exp (θ * S ω)} :=
        measureReal_mono hsub
      have h2 : Real.exp (θ * r) * P_π.real {ω | Real.exp (θ * r) ≤ Real.exp (θ * S ω)} ≤
          ∫ ω, Real.exp (θ * S ω) ∂P_π := hcheb
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(θ * r))).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h3
      exact h1.trans h3
    calc P_π.real {ω | r < S ω}
        ≤ Real.exp (-(θ * r)) * ∫ ω, Real.exp (θ * S ω) ∂P_π := hle
      _ ≤ Real.exp (-(θ * r)) * Real.exp (a * θ ^ 2 / (2 * (1 - c * θ))) :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = Real.exp (a * θ ^ 2 / (2 * (1 - c * θ)) - θ * r) := by
          rw [← Real.exp_add]; congr 1; ring
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
    · have hM_zero : M = 0 := by
        rcases mul_eq_zero.mp hc0.symm with h1 | h2
        · exact absurd h1 hCP_pos.ne'
        · exact h2
      have hS_zero (ω : C(ℝ≥0, ℝ)) : S ω = 0 := by
        have h1 := hS_bdd ω
        rw [hM_zero, mul_zero] at h1
        exact abs_nonpos_iff.mp h1
      have hempty : {ω : C(ℝ≥0, ℝ) | Real.sqrt (2 * a * u) + c * u < S ω} = ∅ := by
        ext ω; simp [← ha0, ← hc0, hS_zero ω]
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
    · have hlim : Tendsto (fun n : ℕ ↦
          Real.exp (-(c⁻¹ * (1 - ((n + 2 : ℕ) : ℝ)⁻¹) * (c * u)))) atTop (𝓝 (Real.exp (-u))) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
          simpa only [sub_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
              (tendsto_add_atTop_nat 2)))
        have h2 : Tendsto (fun n : ℕ ↦ -(c⁻¹ * (1 - ((n + 2 : ℕ) : ℝ)⁻¹) * (c * u)))
            atTop (𝓝 (-u)) := by
          have h3 := (h1.const_mul c⁻¹).mul_const (c * u)
          have h4 : c⁻¹ * 1 * (c * u) = u := by field_simp [hc_pos.ne']
          simpa only [h4] using h3.neg
        exact (Real.continuous_exp.tendsto _).comp h2
      refine ge_of_tendsto hlim (.of_forall fun n ↦ ?_)
      let θn : ℝ := c⁻¹ * (1 - ((n + 2 : ℕ) : ℝ)⁻¹)
      have hn_gt : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
      have hinv_lt : ((n + 2 : ℕ) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hn_gt
      have hinv_pos : 0 < ((n + 2 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by linarith)
      have hθn_pos : 0 < θn := mul_pos (inv_pos.mpr hc_pos) (sub_pos.mpr hinv_lt)
      have hcθn : c * θn < 1 := by
        dsimp only [θn]
        rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]; linarith
      have hm := hmarkov θn hθn_pos hcθn
      simp only [← ha0, mul_zero, zero_mul, Real.sqrt_zero, zero_add, zero_div, zero_sub] at hm ⊢
      exact hm
  · let θ : ℝ := Real.sqrt (2 * u) / (Real.sqrt a + c * Real.sqrt (2 * u))
    have hra_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
    have hr2u_pos : 0 < Real.sqrt (2 * u) := Real.sqrt_pos.mpr (by positivity)
    have hden_pos : 0 < Real.sqrt a + c * Real.sqrt (2 * u) := by positivity
    have hθ_pos : 0 < θ := div_pos hr2u_pos hden_pos
    have h1mcθ : 1 - c * θ = Real.sqrt a / (Real.sqrt a + c * Real.sqrt (2 * u)) := by
      dsimp only [θ]; field_simp [hden_pos.ne']; ring
    have hcθ_lt : c * θ < 1 := by linarith [div_pos hra_pos hden_pos]
    have hm := hmarkov θ hθ_pos hcθ_lt
    have hexp_eq : a * θ ^ 2 / (2 * (1 - c * θ)) - θ * (Real.sqrt (2 * a * u) + c * u) = -u := by
      have hsq_a : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha_pos.le
      have hsq_2u : (Real.sqrt (2 * u)) ^ 2 = 2 * u := Real.sq_sqrt (by positivity)
      have hprod_rt : Real.sqrt (2 * a * u) = Real.sqrt a * Real.sqrt (2 * u) := by
        rw [← Real.sqrt_mul ha_pos.le]; congr 1; ring
      rw [h1mcθ, hprod_rt]
      dsimp only [θ]
      field_simp [hden_pos.ne', hra_pos.ne']
      nlinarith [hsq_a, hsq_2u]
    rwa [hexp_eq] at hm

/-- Two-sided asymptotic-variance Bernstein deviation inequality under the stationary path law
of `ergodicDiffusionPathLaw b σ`. -/
theorem ergodicDiffusionPathLaw_bernstein_asympVar {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) {g : ℝ → ℝ} {M : ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ M)
    (hg_lp : MemLp g 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)))
    (hmean : ∫ x, g x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) (ergodicDiffusionPathLaw b σ)).real
      {ω : C(ℝ≥0, ℝ) |
        Real.sqrt (ergodicAsympVarSqLp h (hg_lp.toLp g)) * Real.sqrt (2 * u) +
          diffusionPoincareConst b (fun y ↦ σ y ^ 2) * M * u / Real.sqrt t <
        |(Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)|} ≤
      2 * Real.exp (-u) := by
  let P_π := stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) (ergodicDiffusionPathLaw b σ)
  let r := Real.sqrt (ergodicAsympVarSqLp h (hg_lp.toLp g)) * Real.sqrt (2 * u) +
    diffusionPoincareConst b (fun y ↦ σ y ^ 2) * M * u / Real.sqrt t
  have hpos := ergodicDiffusionPathLaw_one_sided_bernstein h hg_meas hg_bdd hg_lp hmean ht hu
  have hng_lp : MemLp (-g) 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) := hg_lp.neg
  have hng_bdd (x : ℝ) : |(-g) x| ≤ M := by simp [hg_bdd x]
  have hng_mean : ∫ x, (-g) x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0 := by
    simp [integral_neg, hmean]
  have hng_var : ergodicAsympVarSqLp h (hng_lp.toLp (-g)) =
      ergodicAsympVarSqLp h (hg_lp.toLp g) := by
    have hto : hng_lp.toLp (-g) = -(hg_lp.toLp g) := by
      apply Lp.ext
      filter_upwards [hng_lp.coeFn_toLp, Lp.coeFn_neg (hg_lp.toLp g), hg_lp.coeFn_toLp]
        with x h1 h2 h3
      rw [h1, h2, Pi.neg_apply, Pi.neg_apply, h3]
    rw [ergodicAsympVarSqLp_eq, ergodicAsympVarSqLp_eq]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [hto, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hneg := ergodicDiffusionPathLaw_one_sided_bernstein h hg_meas.neg hng_bdd hng_lp hng_mean
    ht hu
  rw [hng_var] at hneg
  have hneg_eq : {ω : C(ℝ≥0, ℝ) | r < (Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, (-g) (ω s.toNNReal)} =
      {ω : C(ℝ≥0, ℝ) | r < -((Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal))} := by
    ext ω; simp [intervalIntegral.integral_neg]
  rw [hneg_eq] at hneg
  have hsub : {ω : C(ℝ≥0, ℝ) | r < |(Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)|} ⊆
      {ω : C(ℝ≥0, ℝ) | r < (Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)} ∪
      {ω : C(ℝ≥0, ℝ) | r < -((Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal))} := by
    intro ω hω
    rw [mem_ofPred_eq] at hω
    rcases lt_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have := (isReversibleDiffusionPathFamily_ergodicDiffusionPathLaw h)
    |>.isProbabilityMeasure_stationaryDiffusionPathLaw h
  calc P_π.real {ω | r < |(Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)|}
      ≤ P_π.real ({ω | r < (Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)} ∪
          {ω | r < -((Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal))}) :=
        measureReal_mono hsub
    _ ≤ P_π.real {ω | r < (Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)} +
          P_π.real {ω | r < -((Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal))} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-u) + Real.exp (-u) := add_le_add hpos hneg
    _ = 2 * Real.exp (-u) := by ring

/-- Two-sided Poincaré-variance Bernstein deviation inequality under the stationary path law
of `ergodicDiffusionPathLaw b σ`. -/
theorem ergodicDiffusionPathLaw_bernstein_poincare {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) {g : ℝ → ℝ} {M : ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ M)
    (hg_lp : MemLp g 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)))
    (hmean : ∫ x, g x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) (ergodicDiffusionPathLaw b σ)).real
      {ω : C(ℝ≥0, ℝ) |
        2 * Real.sqrt (diffusionPoincareConst b (fun y ↦ σ y ^ 2)) *
            Real.sqrt (∫ x, g x ^ 2 ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) *
            Real.sqrt u +
          diffusionPoincareConst b (fun y ↦ σ y ^ 2) * M * u / Real.sqrt t <
        |(Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)|} ≤
      2 * Real.exp (-u) := by
  let π := diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)
  let C_P := diffusionPoincareConst b (fun y ↦ σ y ^ 2)
  have := (isReversibleDiffusionPathFamily_ergodicDiffusionPathLaw h)
    |>.isProbabilityMeasure_stationaryDiffusionPathLaw h
  have hu_orth : ⟪hg_lp.toLp g, ergodicConstOne h⟫_ℝ = 0 := by
    rw [L2.inner_def]
    calc ∫ x, ⟪(hg_lp.toLp g : ℝ → ℝ) x, (ergodicConstOne h : ℝ → ℝ) x⟫_ℝ ∂π
        = ∫ x, g x ∂π := by
          refine integral_congr_ae ?_
          filter_upwards [hg_lp.coeFn_toLp, coeFn_ergodicConstOne h] with x hxg hx1
          rw [hxg, hx1, RCLike.inner_apply, conj_trivial, one_mul]
      _ = 0 := hmean
  have hnorm_sq : ‖hg_lp.toLp g‖ ^ 2 = ∫ x, g x ^ 2 ∂π := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg_lp.coeFn_toLp] with x hxg
    rw [hxg, RCLike.inner_apply, conj_trivial, sq]
  have hσ_le : ergodicAsympVarSqLp h (hg_lp.toLp g) ≤ 2 * C_P * ∫ x, g x ^ 2 ∂π := by
    rw [← hnorm_sq]; exact ergodicAsympVarSqLp_le_poincare h hu_orth
  have hrt_le : Real.sqrt (ergodicAsympVarSqLp h (hg_lp.toLp g)) * Real.sqrt (2 * u) ≤
      2 * Real.sqrt C_P * Real.sqrt (∫ x, g x ^ 2 ∂π) * Real.sqrt u := by
    have h1 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hσ_le) (Real.sqrt_nonneg (2 * u))
    have h2 : Real.sqrt (2 * C_P * ∫ x, g x ^ 2 ∂π) * Real.sqrt (2 * u) =
        2 * Real.sqrt C_P * Real.sqrt (∫ x, g x ^ 2 ∂π) * Real.sqrt u := by
      have hCP_nn : 0 ≤ C_P := diffusionPoincareConst_nonneg b _
      have hg2_nn : 0 ≤ ∫ x, g x ^ 2 ∂π := integral_nonneg fun x ↦ sq_nonneg (g x)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
      have hrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      calc Real.sqrt 2 * Real.sqrt C_P * Real.sqrt (∫ x, g x ^ 2 ∂π) * (Real.sqrt 2 * Real.sqrt u)
          = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt C_P *
              Real.sqrt (∫ x, g x ^ 2 ∂π) * Real.sqrt u := by ring
        _ = 2 * Real.sqrt C_P * Real.sqrt (∫ x, g x ^ 2 ∂π) * Real.sqrt u := by rw [hrt2]
    linarith
  have hsub :
      {ω : C(ℝ≥0, ℝ) |
        2 * Real.sqrt C_P * Real.sqrt (∫ x, g x ^ 2 ∂π) * Real.sqrt u +
          C_P * M * u / Real.sqrt t <
        |(Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)|} ⊆
      {ω : C(ℝ≥0, ℝ) |
        Real.sqrt (ergodicAsympVarSqLp h (hg_lp.toLp g)) * Real.sqrt (2 * u) +
          C_P * M * u / Real.sqrt t <
        |(Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)|} :=
    fun ω hω ↦ by simp only [mem_ofPred_eq] at hω ⊢; linarith
  exact (measureReal_mono hsub).trans
    (ergodicDiffusionPathLaw_bernstein_asympVar h hg_meas hg_bdd hg_lp hmean ht hu)

/-- Combined reversible realization and finite-time Bernstein deviation inequalities (Poincaré and
asymptotic-variance forms) for `ergodicDiffusionPathLaw b σ`. -/
theorem ergodicDiffusionPathLaw_bernstein {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    IsReversibleDiffusionPathFamily b σ (ergodicDiffusionPathLaw b σ) ∧
      (∀ (g : ℝ → ℝ) (M : ℝ), Measurable g → (∀ x, |g x| ≤ M) →
        (∫ x, g x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0) →
        ∀ t u : ℝ, 0 < t → 0 < u →
          (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) (ergodicDiffusionPathLaw b σ)).real
            {ω : C(ℝ≥0, ℝ) |
              2 * Real.sqrt (diffusionPoincareConst b (fun y ↦ σ y ^ 2)) *
                  Real.sqrt
                    (∫ x, g x ^ 2 ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) *
                  Real.sqrt u +
                diffusionPoincareConst b (fun y ↦ σ y ^ 2) * M * u / Real.sqrt t <
              |(Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)|} ≤
            2 * Real.exp (-u)) ∧
      (∀ (g : ℝ → ℝ) (M σ_sq : ℝ), Measurable g → (∀ x, |g x| ≤ M) →
        (∫ x, g x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0) → 0 ≤ σ_sq →
        Tendsto (fun s : ℝ ↦ s⁻¹ *
          variance (fun ω : C(ℝ≥0, ℝ) ↦ ∫ r in (0 : ℝ)..s, g (ω r.toNNReal))
            (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) (ergodicDiffusionPathLaw b σ)))
          atTop (𝓝 σ_sq) →
        ∀ t u : ℝ, 0 < t → 0 < u →
          (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) (ergodicDiffusionPathLaw b σ)).real
            {ω : C(ℝ≥0, ℝ) |
              Real.sqrt σ_sq * Real.sqrt (2 * u) +
                diffusionPoincareConst b (fun y ↦ σ y ^ 2) * M * u / Real.sqrt t <
              |(Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)|} ≤
            2 * Real.exp (-u)) := by
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  refine ⟨isReversibleDiffusionPathFamily_ergodicDiffusionPathLaw h, ?_, ?_⟩
  · intro g M hg_meas hg_bdd hmean t u ht hu
    have hg_lp : MemLp g 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) :=
      MemLp.of_bound hg_meas.aestronglyMeasurable (max M 0)
        (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le ((hg_bdd x).trans (le_max_left _ _)))
    exact ergodicDiffusionPathLaw_bernstein_poincare h hg_meas hg_bdd hg_lp hmean ht hu
  · intro g M σ_sq hg_meas hg_bdd hmean _ hlim t u ht hu
    have hg_lp : MemLp g 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) :=
      MemLp.of_bound hg_meas.aestronglyMeasurable (max M 0)
        (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le ((hg_bdd x).trans (le_max_left _ _)))
    have hσ_eq : σ_sq = ergodicAsympVarSqLp h (hg_lp.toLp g) :=
      tendsto_nhds_unique hlim
        (tendsto_inv_mul_variance_integral_ergodic h hg_meas hg_bdd hg_lp hmean)
    rw [hσ_eq]
    exact ergodicDiffusionPathLaw_bernstein_asympVar h hg_meas hg_bdd hg_lp hmean ht hu

end BernsteinInequalities

end PaperLib.ProbabilityTheory
