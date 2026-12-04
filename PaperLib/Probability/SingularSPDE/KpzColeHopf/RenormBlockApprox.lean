module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.RenormBlocks

/-!
# Block Stripping and Factorization for the Renormalized Weight

This module proves the weak convergence of the renormalized path weight `renormFactor` on
Brownian motion (`gluedWienerPath` / `torusBM`) to the periodic heat semigroup `torusHeatFlow1D`:
1. `abs_integral_renormFactor_sub_scaled_le`: strips torus wraparound and boundary remainders and
   applies Brownian scaling $B_t = \varepsilon \tilde{B}_{t/\varepsilon^2}$.
2. `abs_integral_scaled_sub_blocks_le`: strips the $N$ gap blocks and final tail block from the
   scaled path integral.
3. `integral_cos_blocks_eq_pow`: exact $N$-th power factorization via independent block increments
   and odd-symmetry vanishing.
4. `tendsto_integral_cos_mul_renormFactor`: Fourier-mode limit
   $\mathbb{E}[\cos(\theta B_t)\,\Phi_\varepsilon(t, B)] \to e^{-\theta^2 t / 2}$.
5. `tendsto_integral_continuous_mul_renormFactor`: full weak convergence
   $\mathbb{E}[f(\mathrm{torusBM}\,x\,t)\,\Phi_\varepsilon(t, B)] \to (P_t f)(x)$ for every
   continuous $f \in C(\mathbb{T}^1, \mathbb{R})$.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real ComplexConjugate

namespace ProbabilityTheory.KpzColeHopf

section StrippingAndFactorization

/-- Strip torus wraparound and boundary remainder, then apply Brownian scaling
$B_t = \varepsilon \tilde{B}_{t/\varepsilon^2}$. -/
public theorem abs_integral_renormFactor_sub_scaled_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {R₀ M_K : ℝ} (hR₀ : 1 ≤ R₀) (hM : 0 ≤ M_K)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, (R₀ ≤ |τ| ∨ R₀ ≤ |y 0|) → mollCov ρ (τ, y) = 0)
    (hbd : ∀ z, |mollCov ρ z| ≤ M_K)
    (hper_bd : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ : ℝ, ∀ x : UnitAddTorus (Fin 1),
      (R₀ * ε ^ 2 ≤ |τ| → torusPeriodizedKernel 1 (mollCov ρ) ε (τ, x) = 0) ∧
      |torusPeriodizedKernel 1 (mollCov ρ) ε (τ, x)| ≤ (2 * R₀ + 3) * M_K / ε ^ 3)
    {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ ε ∈ Ioc (0 : ℝ) (min 1 (1 / (4 * R₀))),
      |(∫ om, Real.cos (θ * gluedWienerProcess t.toNNReal om) *
          renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi) -
        Real.exp (-(kpzC1 ρ * t)) *
          ∫ om, Real.cos (θ * ε * gluedWienerProcess (t / ε ^ 2).toNNReal om) *
            Real.exp (ε * kpzBlock ρ (t / ε ^ 2) (gluedWienerPath om)) ∂stdWienerInfinitePi| ≤
        C₁ * ε := by
  have hsupp_t : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| → mollCov ρ (τ, y) = 0 :=
    fun τ y h ↦ hsupp τ y (Or.inl h)
  obtain ⟨C_r4, hC_r4, hreal4⟩ := exists_uniform_Lp_renormFactorReal hρ ht 4
  let Kw1 : ℝ := Real.exp (6144 * Real.exp (1 / 2) * R₀ ^ 3 * (2 * R₀ + 4) * M_K *
    Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K) * (t + R₀))
  let Kw4 : ℝ := Real.exp (6144 * Real.exp (1 / 2) * R₀ ^ 3 * (2 * R₀ + 4) * M_K * 4 *
    Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * 4) * (t + R₀))
  let K_sc : ℝ := Real.exp (-(kpzC1 ρ * t)) * Real.exp (8 * R₀ ^ 3 * M_K ^ 2 * t)
  let C₁ : ℝ := Kw1 + (1 / 4 : ℝ) * (C_r4 + Kw4) +
    R₀ ^ 2 * M_K * Real.exp (R₀ ^ 2 * M_K) * K_sc
  refine ⟨C₁, by dsimp only [C₁, Kw1, Kw4, K_sc]; positivity, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε1 : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε_pos, hε.2.trans (min_le_left _ _)⟩
  let A (om : ℕ → C(unitInterval, ℝ)) : ℝ :=
    |pathQuad ρ ε t (gluedWienerPath om) - pathQuadReal ρ ε t (gluedWienerPath om)|
  let Ψ (om : ℕ → C(unitInterval, ℝ)) : ℝ :=
    Real.exp (-(kpzC1 ρ * t)) *
      Real.exp (ε * kpzBlock ρ (t / ε ^ 2) (scalePath (ε ^ 2).toNNReal (gluedWienerPath om)))
  -- Part A: Wraparound difference `E[|Φ_ε - Φ_ε^ℝ|] ≤ (Kw1 + (C_r4 + Kw4)/4) * ε`
  obtain ⟨hi_r4, hbd_r4⟩ := hreal4 ε hε1 t ⟨ht, le_rfl⟩
  obtain ⟨hi_w1, hbd_w1⟩ := wraparound_exp_moment_le hρ hR₀ hM
    hsupp hbd hper_bd hε ht (inv_nonneg.mpr hε_pos.le)
  obtain ⟨hi_w4, hbd_w4⟩ := wraparound_exp_moment_le hρ hR₀ hM
    hsupp hbd hper_bd hε ht (by norm_num : (0 : ℝ) ≤ 4)
  have hA_m : Measurable A :=
    (((continuous_pathQuad hρ ε ht).sub (continuous_pathQuadReal hρ hε_pos ht)).abs).measurable.comp
      measurable_gluedWienerPath
  have hbd_w1' : ∫ om, Real.exp (ε⁻¹ * A om) ∂stdWienerInfinitePi ≤ Kw1 := by
    refine hbd_w1.trans (Real.exp_le_exp.mpr ?_)
    have hinv_cancel : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε_pos.ne'
    have hinv_e3 : ε⁻¹ * ε ^ 3 = ε ^ 2 := by
      rw [pow_succ', ← mul_assoc, hinv_cancel, one_mul]
    have he2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le hε1.2
    have hrearr1 : 4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * ε⁻¹ * ε =
        4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K := by
      rw [mul_assoc (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K), hinv_cancel, mul_one]
    rw [hrearr1]
    have hrearr2 : 6144 * Real.exp (1 / 2) * R₀ ^ 3 * (2 * R₀ + 4) * M_K * ε⁻¹ *
        Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K) * (t + R₀ * ε ^ 2) * ε ^ 3 =
        (6144 * Real.exp (1 / 2) * R₀ ^ 3 * (2 * R₀ + 4) * M_K *
          Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K)) * (t + R₀ * ε ^ 2) * (ε⁻¹ * ε ^ 3) := by
      ring
    rw [hrearr2, hinv_e3]
    calc _ ≤ (6144 * Real.exp (1 / 2) * R₀ ^ 3 * (2 * R₀ + 4) * M_K *
            Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K)) * (t + R₀) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
            he2 (sq_nonneg ε) (by positivity)
      _ = _ := mul_one _
  have hbd_w4' : ∫ om, Real.exp (4 * A om) ∂stdWienerInfinitePi ≤ Kw4 := by
    refine hbd_w4.trans (Real.exp_le_exp.mpr ?_)
    have he2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le hε1.2
    have he3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε_pos.le hε1.2
    have hexp : Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * 4 * ε) ≤
        Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * 4) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hε1.2)
    calc _ ≤ 6144 * Real.exp (1 / 2) * R₀ ^ 3 * (2 * R₀ + 4) * M_K * 4 *
            Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * 4) * (t + R₀) * 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
            (by nlinarith) (add_nonneg ht (by positivity)) (by positivity))
            he3 (by positivity) (by positivity)
      _ = _ := mul_one _
  have hA_abs : ∀ om, |A om| = A om := fun om ↦ abs_of_nonneg (abs_nonneg _)
  have hi_w1_abs : Integrable (fun om ↦ Real.exp (ε⁻¹ * |A om|)) stdWienerInfinitePi := by
    simpa only [hA_abs] using hi_w1
  have hbd_w1_abs : ∫ om, Real.exp (ε⁻¹ * |A om|) ∂stdWienerInfinitePi ≤ Kw1 := by
    simpa only [hA_abs] using hbd_w1'
  obtain ⟨hi_A2, hbd_A2⟩ := integral_pow_abs_le_of_exp_bound (inv_pos.mpr hε_pos)
    hA_m.aestronglyMeasurable hi_w1_abs hbd_w1_abs 2
  have hbd_A2' : ∫ om, A om ^ 2 ∂stdWienerInfinitePi ≤ 2 * Kw1 * ε ^ 2 := by
    have heq : (fun om ↦ |A om| ^ 2) = fun om ↦ A om ^ 2 := funext fun om ↦ sq_abs _
    rw [heq] at hbd_A2
    refine hbd_A2.trans_eq ?_
    norm_num [Nat.factorial, inv_pow, div_inv_eq_mul]
    ring
  have hi_A2' : Integrable (fun om ↦ A om ^ 2) stdWienerInfinitePi := by
    simpa only [sq_abs] using hi_A2
  have hwrap_pt : ∀ om, |renormFactor ρ ε t (gluedWienerPath om) -
        renormFactorReal ρ ε t (gluedWienerPath om)| ≤
      (1 / 2 : ℝ) * ε⁻¹ * A om ^ 2 +
      (1 / 4 : ℝ) * ε * (renormFactorReal ρ ε t (gluedWienerPath om) ^ 4 +
        Real.exp (4 * A om)) := fun om ↦ by
    have hfac : renormFactor ρ ε t (gluedWienerPath om) -
          renormFactorReal ρ ε t (gluedWienerPath om) =
        renormFactorReal ρ ε t (gluedWienerPath om) *
          (Real.exp (pathQuad ρ ε t (gluedWienerPath om) -
            pathQuadReal ρ ε t (gluedWienerPath om)) - 1) := by
      simp only [renormFactor_apply, renormFactorReal_apply]
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hrr_pos : 0 < renormFactorReal ρ ε t (gluedWienerPath om) := by
      rw [renormFactorReal_apply]; exact Real.exp_pos _
    rw [hfac, abs_mul, abs_of_pos hrr_pos]
    have h1 := abs_exp_sub_one_le
      (pathQuad ρ ε t (gluedWienerPath om) - pathQuadReal ρ ε t (gluedWienerPath om))
    have h2 : renormFactorReal ρ ε t (gluedWienerPath om) * (A om * Real.exp (A om)) ≤
        (1 / 2 : ℝ) * (ε⁻¹ * A om ^ 2 +
          ε * (renormFactorReal ρ ε t (gluedWienerPath om) * Real.exp (A om)) ^ 2) := by
      have hamgm := mul_le_half_weighted_sq (inv_pos.mpr hε_pos) (A om)
        (renormFactorReal ρ ε t (gluedWienerPath om) * Real.exp (A om))
      rw [inv_inv] at hamgm
      linarith
    have h3 : (renormFactorReal ρ ε t (gluedWienerPath om) * Real.exp (A om)) ^ 2 ≤
        (1 / 2 : ℝ) * (renormFactorReal ρ ε t (gluedWienerPath om) ^ 4 + Real.exp (4 * A om)) := by
      rw [mul_pow]
      have h4e : (Real.exp (A om) ^ 2) ^ 2 = Real.exp (4 * A om) := by
        rw [← pow_mul, ← Real.exp_nat_mul]; push_cast; rfl
      have h4r : (renormFactorReal ρ ε t (gluedWienerPath om) ^ 2) ^ 2 =
          renormFactorReal ρ ε t (gluedWienerPath om) ^ 4 := by ring
      nlinarith [sq_nonneg (renormFactorReal ρ ε t (gluedWienerPath om) ^ 2 - Real.exp (A om) ^ 2),
        h4e, h4r]
    have hstep1 := mul_le_mul_of_nonneg_left h1 hrr_pos.le
    have hstep3 := mul_le_mul_of_nonneg_left h3 hε_pos.le
    linarith
  -- Part B: Boundary difference `|Φ_ε^ℝ - Ψ| ≤ R₀^2 M_K ε e^{R₀^2 M_K} * Ψ`
  obtain ⟨hi_sc, hbd_sc⟩ := integral_exp_scaled_kpzZ_sub_c0_le hρ hR₀ hM hsupp_t hbd hε_pos ht 1
  have hΨ_int : Integrable Ψ stdWienerInfinitePi := by
    simpa only [Ψ, one_mul, kpzBlock_apply] using hi_sc.const_mul (Real.exp (-(kpzC1 ρ * t)))
  have hΨ_bd : ∫ om, Ψ om ∂stdWienerInfinitePi ≤ K_sc := by
    have heq : ∫ om, Ψ om ∂stdWienerInfinitePi = Real.exp (-(kpzC1 ρ * t)) *
        ∫ om, Real.exp (1 * (ε * ∫ s in Ioc (0 : ℝ) (t / ε ^ 2),
          (kpzZ ρ s (scalePath (ε ^ 2).toNNReal (gluedWienerPath om)) - kpzC0 ρ)))
          ∂stdWienerInfinitePi := by
      dsimp only [Ψ]; simp_rw [kpzBlock_apply, one_mul]; exact integral_const_mul _ _
    rw [heq]
    refine mul_le_mul_of_nonneg_left
      (hbd_sc.trans_eq (congrArg Real.exp (by ring))) (Real.exp_nonneg _)
  have hbdry_pt : ∀ om, |renormFactorReal ρ ε t (gluedWienerPath om) - Ψ om| ≤
      (R₀ ^ 2 * M_K * Real.exp (R₀ ^ 2 * M_K) * ε) * Ψ om := fun om ↦ by
    let B_rem : ℝ := pathQuadReal ρ ε t (gluedWienerPath om) -
      ε * ∫ s in Ioc (0 : ℝ) (t / ε ^ 2),
        kpzZ ρ s (scalePath (ε ^ 2).toNNReal (gluedWienerPath om))
    have hfac : renormFactorReal ρ ε t (gluedWienerPath om) - Ψ om =
        (Real.exp B_rem - 1) * Ψ om := by
      rw [sub_mul, one_mul]
      congr 1
      simp only [renormFactorReal_apply, Ψ, kpzBlock_apply]
      rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [pathQuadReal_sub_counterterm_eq hρ hε_pos ht (gluedWienerPath om)]
      dsimp only [B_rem]; ring
    have hB_le : |B_rem| ≤ R₀ ^ 2 * M_K * ε := by
      have h1 := abs_pathQuadReal_sub_scaled_kpzZ_le hρ (by linarith) hM hsupp_t hbd hε_pos ht
        (gluedWienerPath om)
      have hmin : min (t / ε ^ 2) R₀ ≤ R₀ := min_le_right _ _
      calc |B_rem| ≤ ε * min (t / ε ^ 2) R₀ * (R₀ * M_K) := h1
        _ ≤ ε * R₀ * (R₀ * M_K) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hε_pos.le) (by positivity)
        _ = R₀ ^ 2 * M_K * ε := by ring
    have hB_le1 : |B_rem| ≤ R₀ ^ 2 * M_K := by
      calc |B_rem| ≤ R₀ ^ 2 * M_K * ε := hB_le
        _ ≤ R₀ ^ 2 * M_K * 1 := mul_le_mul_of_nonneg_left hε1.2 (by positivity)
        _ = R₀ ^ 2 * M_K := mul_one _
    rw [hfac, abs_mul, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    calc |Real.exp B_rem - 1| ≤ |B_rem| * Real.exp |B_rem| := abs_exp_sub_one_le B_rem
      _ ≤ (R₀ ^ 2 * M_K * ε) * Real.exp (R₀ ^ 2 * M_K) :=
          mul_le_mul hB_le (Real.exp_le_exp.mpr hB_le1) (Real.exp_nonneg _) (by positivity)
      _ = R₀ ^ 2 * M_K * Real.exp (R₀ ^ 2 * M_K) * ε := by ring
  -- Part C: Brownian scaling identity for the `Ψ` integral
  have hscale : ∫ om, Real.cos (θ * gluedWienerProcess t.toNNReal om) * Ψ om ∂stdWienerInfinitePi =
      Real.exp (-(kpzC1 ρ * t)) *
        ∫ om, Real.cos (θ * ε * gluedWienerProcess (t / ε ^ 2).toNNReal om) *
          Real.exp (ε * kpzBlock ρ (t / ε ^ 2) (gluedWienerPath om)) ∂stdWienerInfinitePi := by
    let F : C(ℝ≥0, ℝ) → ℝ := fun γ ↦
      Real.cos (θ * ε * γ (t / ε ^ 2).toNNReal) * Real.exp (ε * kpzBlock ρ (t / ε ^ 2) γ)
    have hF_m : Measurable F :=
      (Real.continuous_cos.comp (continuous_const.mul
        (continuous_eval_const (t / ε ^ 2).toNNReal))).measurable.mul
        (Real.continuous_exp.comp (continuous_const.mul (kpzBlock_continuous hρ _))).measurable
    have hpt_sc : ∀ om, Real.cos (θ * gluedWienerProcess t.toNNReal om) * Ψ om =
        Real.exp (-(kpzC1 ρ * t)) * F (scalePath (ε ^ 2).toNNReal (gluedWienerPath om)) :=
      fun om ↦ by
        dsimp only [Ψ, F]
        have hsc_B : ε * scalePath (ε ^ 2).toNNReal (gluedWienerPath om) (t / ε ^ 2).toNNReal =
            gluedWienerProcess t.toNNReal om := by
          rw [scalePath_apply, Real.coe_toNNReal _ (sq_nonneg ε), Real.sqrt_sq hε_pos.le,
            ← mul_assoc, mul_inv_cancel₀ hε_pos.ne', one_mul, gluedWienerPath_apply]
          congr 1
          rw [← Real.toNNReal_mul (sq_nonneg ε), mul_div_cancel₀ t (pow_ne_zero 2 hε_pos.ne')]
        rw [mul_assoc θ ε, hsc_B]; ring
    simp_rw [hpt_sc]
    rw [integral_const_mul]
    congr 1
    have hc_ne : (ε ^ 2).toNNReal ≠ 0 :=
      (Real.toNNReal_pos.mpr (sq_pos_of_pos hε_pos)).ne'
    exact (integral_gluedWienerPath_scale hc_ne hF_m).trans (by
      simp only [F, gluedWienerPath_apply])
  -- Combine via triangle inequality
  rw [← hscale]
  have hi_phi : Integrable (fun om ↦ Real.cos (θ * gluedWienerProcess t.toNNReal om) *
      renormFactor ρ ε t (gluedWienerPath om)) stdWienerInfinitePi := by
    obtain ⟨_, _, hall⟩ := exists_uniform_Lp_renormFactor hρ ht 1
    obtain ⟨hi1, _⟩ := hall ε hε1 t ⟨ht, le_rfl⟩
    have h1 : Integrable (fun om ↦ renormFactor ρ ε t (gluedWienerPath om))
        stdWienerInfinitePi := by simpa only [pow_one] using hi1
    refine h1.mono'
      ((Real.continuous_cos.measurable.comp (measurable_const.mul
        (measurable_gluedWienerProcess t.toNNReal))).mul
        ((continuous_renormFactor hρ ε ht).measurable.comp
          measurable_gluedWienerPath)).aestronglyMeasurable
      (.of_forall fun om ↦ by
        have hp : 0 < renormFactor ρ ε t (gluedWienerPath om) := by
          rw [renormFactor_apply]; exact Real.exp_pos _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
        exact mul_le_of_le_one_left hp.le (Real.abs_cos_le_one _))
  have hi_psi_cos : Integrable (fun om ↦ Real.cos (θ * gluedWienerProcess t.toNNReal om) * Ψ om)
      stdWienerInfinitePi :=
    hΨ_int.mono' ((Real.continuous_cos.measurable.comp (measurable_const.mul
      (measurable_gluedWienerProcess t.toNNReal))).mul
      (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul
        ((kpzBlock_continuous hρ _).measurable.comp
          ((measurable_scalePath _).comp measurable_gluedWienerPath)))))).aestronglyMeasurable
      (.of_forall fun om ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
        exact mul_le_of_le_one_left (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
          (Real.abs_cos_le_one _))
  rw [← integral_sub hi_phi hi_psi_cos, ← Real.norm_eq_abs]
  have hi_d1 : Integrable (fun om ↦ (1 / 2 : ℝ) * ε⁻¹ * A om ^ 2) stdWienerInfinitePi :=
    hi_A2'.const_mul _
  have hi_d2 : Integrable (fun om ↦ (1 / 4 : ℝ) * ε *
      (renormFactorReal ρ ε t (gluedWienerPath om) ^ 4 + Real.exp (4 * A om)))
      stdWienerInfinitePi := (hi_r4.add hi_w4).const_mul _
  have hi_d12 : Integrable (fun om ↦ (1 / 2 : ℝ) * ε⁻¹ * A om ^ 2 +
      (1 / 4 : ℝ) * ε * (renormFactorReal ρ ε t (gluedWienerPath om) ^ 4 +
        Real.exp (4 * A om))) stdWienerInfinitePi := hi_d1.add hi_d2
  have hi_d3 : Integrable (fun om ↦ (R₀ ^ 2 * M_K * Real.exp (R₀ ^ 2 * M_K) * ε) * Ψ om)
      stdWienerInfinitePi := hΨ_int.const_mul _
  have hdom_i : Integrable (fun om ↦
      ((1 / 2 : ℝ) * ε⁻¹ * A om ^ 2 +
        (1 / 4 : ℝ) * ε * (renormFactorReal ρ ε t (gluedWienerPath om) ^ 4 +
          Real.exp (4 * A om))) +
      (R₀ ^ 2 * M_K * Real.exp (R₀ ^ 2 * M_K) * ε) * Ψ om) stdWienerInfinitePi :=
    hi_d12.add hi_d3
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (hi_phi.sub hi_psi_cos).norm hdom_i fun om ↦ ?_).trans ?_
  · dsimp only [Pi.sub_apply]
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    calc |Real.cos (θ * gluedWienerProcess t.toNNReal om)| *
            |renormFactor ρ ε t (gluedWienerPath om) - Ψ om|
        ≤ 1 * |renormFactor ρ ε t (gluedWienerPath om) - Ψ om| :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |renormFactor ρ ε t (gluedWienerPath om) - Ψ om| := one_mul _
      _ ≤ |renormFactor ρ ε t (gluedWienerPath om) -
              renormFactorReal ρ ε t (gluedWienerPath om)| +
            |renormFactorReal ρ ε t (gluedWienerPath om) - Ψ om| :=
          abs_sub_le _ _ _
      _ ≤ _ := add_le_add (hwrap_pt om) (hbdry_pt om)
  · rw [integral_add hi_d12 hi_d3, integral_add hi_d1 hi_d2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_add hi_r4 hi_w4]
    have hp1 : (1 / 2 : ℝ) * ε⁻¹ * ∫ om, A om ^ 2 ∂stdWienerInfinitePi ≤ Kw1 * ε := by
      have h1 := mul_le_mul_of_nonneg_left hbd_A2' (by positivity : 0 ≤ (1 / 2 : ℝ) * ε⁻¹)
      have heq : (1 / 2 : ℝ) * ε⁻¹ * (2 * Kw1 * ε ^ 2) = Kw1 * ε := by
        field_simp [hε_pos.ne']
      linarith
    have hp2 : (1 / 4 : ℝ) * ε * ((∫ om, renormFactorReal ρ ε t (gluedWienerPath om) ^ 4
          ∂stdWienerInfinitePi) + ∫ om, Real.exp (4 * A om) ∂stdWienerInfinitePi) ≤
        (1 / 4 : ℝ) * (C_r4 + Kw4) * ε := by
      have h1 := mul_le_mul_of_nonneg_left (add_le_add hbd_r4 hbd_w4')
        (by positivity : 0 ≤ (1 / 4 : ℝ) * ε)
      linarith
    have hp3 : (R₀ ^ 2 * M_K * Real.exp (R₀ ^ 2 * M_K) * ε) *
        ∫ om, Ψ om ∂stdWienerInfinitePi ≤
        (R₀ ^ 2 * M_K * Real.exp (R₀ ^ 2 * M_K) * K_sc) * ε := by
      have h1 := mul_le_mul_of_nonneg_left hΨ_bd
        (by positivity : 0 ≤ R₀ ^ 2 * M_K * Real.exp (R₀ ^ 2 * M_K) * ε)
      linarith
    dsimp only [C₁]; linarith

private lemma exp_sub_le_half_sum_alg (u g t : ℝ) :
    Real.exp (u - (g + t)) ≤
      (1 / 2 : ℝ) * (Real.exp (2 * u) +
        (1 / 2 : ℝ) * (Real.exp (8 * |g|) + Real.exp (8 * |t|))) := by
  have h1 : Real.exp (u - (g + t)) = Real.exp u * Real.exp (-(g + t)) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  have ha : Real.exp (-(g + t)) ≤ Real.exp |g + t| :=
    Real.exp_le_exp.mpr (neg_le_abs (g + t))
  have hsq1 : Real.exp u * Real.exp |g + t| ≤
      (1 / 2 : ℝ) * (Real.exp u ^ 2 + Real.exp |g + t| ^ 2) := by
    nlinarith [sq_nonneg (Real.exp u - Real.exp |g + t|)]
  have he1 : Real.exp u ^ 2 = Real.exp (2 * u) := by
    rw [← Real.exp_nat_mul]; push_cast; rfl
  have he2 : Real.exp |g + t| ^ 2 = Real.exp (2 * |g + t|) := by
    rw [← Real.exp_nat_mul]; push_cast; rfl
  have h2 : Real.exp (2 * |g + t|) ≤
      (1 / 2 : ℝ) * (Real.exp (8 * |g|) + Real.exp (8 * |t|)) := by
    have hab : 2 * |g + t| ≤ 4 * |g| + 4 * |t| := by
      linarith [abs_add_le g t, abs_nonneg g, abs_nonneg t]
    calc Real.exp (2 * |g + t|) ≤ Real.exp (4 * |g| + 4 * |t|) := Real.exp_le_exp.mpr hab
      _ = Real.exp (4 * |g|) * Real.exp (4 * |t|) := Real.exp_add _ _
      _ ≤ (1 / 2 : ℝ) * (Real.exp (4 * |g|) ^ 2 + Real.exp (4 * |t|) ^ 2) := by
          nlinarith [sq_nonneg (Real.exp (4 * |g|) - Real.exp (4 * |t|))]
      _ = (1 / 2 : ℝ) * (Real.exp (8 * |g|) + Real.exp (8 * |t|)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hmul := mul_le_mul_of_nonneg_left ha (Real.exp_nonneg u)
  rw [h1]
  linarith [hmul, hsq1, he1, he2, h2]

private lemma abs_cos_exp_sub_le_alg {θ ε rL δ : ℝ} (hε : 0 < ε) (hrL : 0 < rL) (hδ : 0 < δ)
    (b1 b2 u g t : ℝ) :
    |Real.cos (θ * ε * b1) * Real.exp u - Real.cos (θ * ε * b2) * Real.exp (u - (g + t))| ≤
      (1 / 2 : ℝ) * |θ| * (ε * rL⁻¹ * (b1 - b2) ^ 2) +
      (1 / 2 : ℝ) * |θ| * (ε * rL * Real.exp (2 * u)) +
      δ⁻¹ * (g ^ 2 + t ^ 2) +
      (1 / 4 : ℝ) * δ * (Real.exp (4 * u) +
        (1 / 2 : ℝ) * (Real.exp (8 * |g|) + Real.exp (8 * |t|))) := by
  have hdec : Real.cos (θ * ε * b1) * Real.exp u -
        Real.cos (θ * ε * b2) * Real.exp (u - (g + t)) =
      (Real.cos (θ * ε * b1) - Real.cos (θ * ε * b2)) * Real.exp u +
      Real.cos (θ * ε * b2) * (Real.exp u - Real.exp (u - (g + t))) := by ring
  rw [hdec]
  have htri := abs_add_le
    ((Real.cos (θ * ε * b1) - Real.cos (θ * ε * b2)) * Real.exp u)
    (Real.cos (θ * ε * b2) * (Real.exp u - Real.exp (u - (g + t))))
  have hp1 : |(Real.cos (θ * ε * b1) - Real.cos (θ * ε * b2)) * Real.exp u| ≤
      (1 / 2 : ℝ) * |θ| * (ε * rL⁻¹ * (b1 - b2) ^ 2) +
      (1 / 2 : ℝ) * |θ| * (ε * rL * Real.exp (2 * u)) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcos : |Real.cos (θ * ε * b1) - Real.cos (θ * ε * b2)| ≤ |θ| * (ε * |b1 - b2|) := by
      refine (Real.abs_cos_sub_cos_le _ _).trans_eq ?_
      have hsub : θ * ε * b1 - θ * ε * b2 = θ * (ε * (b1 - b2)) := by ring
      rw [hsub, abs_mul, abs_mul, abs_of_pos hε]
    have hamgm := mul_le_half_weighted_sq (inv_pos.mpr (mul_pos hε hrL))
      (ε * |b1 - b2|) (Real.exp u)
    rw [inv_inv, mul_pow, sq_abs, ← Real.exp_nat_mul] at hamgm
    have he1 : (ε * rL)⁻¹ * (ε ^ 2 * (b1 - b2) ^ 2) = ε * rL⁻¹ * (b1 - b2) ^ 2 := by
      field_simp [hε.ne', hrL.ne']
    have he2 : Real.exp ((2 : ℕ) * u) = Real.exp (2 * u) := by push_cast; rfl
    rw [he1, he2] at hamgm
    have hstep : |Real.cos (θ * ε * b1) - Real.cos (θ * ε * b2)| * Real.exp u ≤
        |θ| * ((1 / 2 : ℝ) * (ε * rL⁻¹ * (b1 - b2) ^ 2 + ε * rL * Real.exp (2 * u))) :=
      calc |Real.cos (θ * ε * b1) - Real.cos (θ * ε * b2)| * Real.exp u
          ≤ |θ| * (ε * |b1 - b2|) * Real.exp u :=
            mul_le_mul_of_nonneg_right hcos (Real.exp_nonneg u)
        _ = |θ| * (ε * |b1 - b2| * Real.exp u) := mul_assoc _ _ _
        _ ≤ |θ| * ((1 / 2 : ℝ) * (ε * rL⁻¹ * (b1 - b2) ^ 2 + ε * rL * Real.exp (2 * u))) :=
            mul_le_mul_of_nonneg_left hamgm (abs_nonneg θ)
    linarith only [hstep]
  have hp2 : |Real.cos (θ * ε * b2) * (Real.exp u - Real.exp (u - (g + t)))| ≤
      δ⁻¹ * (g ^ 2 + t ^ 2) +
      (1 / 4 : ℝ) * δ * (Real.exp (4 * u) +
        (1 / 2 : ℝ) * (Real.exp (8 * |g|) + Real.exp (8 * |t|))) := by
    have hfac : Real.exp u - Real.exp (u - (g + t)) =
        Real.exp u * (1 - Real.exp (-(g + t))) := by
      rw [mul_sub, mul_one, ← Real.exp_add, ← sub_eq_add_neg]
    rw [abs_mul, hfac, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
    have h0 : |Real.cos (θ * ε * b2)| * (Real.exp u * |Real.exp (-(g + t)) - 1|) ≤
        |g + t| * (Real.exp u * Real.exp |g + t|) := by
      have hc := mul_le_of_le_one_left
        (mul_nonneg (Real.exp_nonneg u) (abs_nonneg (Real.exp (-(g + t)) - 1)))
        (Real.abs_cos_le_one (θ * ε * b2))
      have hexp := abs_exp_sub_one_le (-(g + t))
      rw [abs_neg] at hexp
      have hm := mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg u)
      linarith only [hc, hm]
    have h1 := mul_le_half_weighted_sq (inv_pos.mpr hδ) |g + t| (Real.exp u * Real.exp |g + t|)
    rw [inv_inv, sq_abs] at h1
    have hR2 : (g + t) ^ 2 ≤ 2 * (g ^ 2 + t ^ 2) := by nlinarith [sq_nonneg (g - t)]
    have hE4 : (Real.exp u * Real.exp |g + t|) ^ 2 ≤
        (1 / 2 : ℝ) * (Real.exp (4 * u) + Real.exp (4 * |g + t|)) := by
      rw [mul_pow]
      have hsq : Real.exp u ^ 2 * Real.exp |g + t| ^ 2 ≤
          (1 / 2 : ℝ) * ((Real.exp u ^ 2) ^ 2 + (Real.exp |g + t| ^ 2) ^ 2) := by
        nlinarith [sq_nonneg (Real.exp u ^ 2 - Real.exp |g + t| ^ 2)]
      have ha : (Real.exp u ^ 2) ^ 2 = Real.exp (4 * u) := by
        rw [← pow_mul, ← Real.exp_nat_mul]; push_cast; rfl
      have hb : (Real.exp |g + t| ^ 2) ^ 2 = Real.exp (4 * |g + t|) := by
        rw [← pow_mul, ← Real.exp_nat_mul]; push_cast; rfl
      rw [ha, hb] at hsq; exact hsq
    have hR4 : Real.exp (4 * |g + t|) ≤
        (1 / 2 : ℝ) * (Real.exp (8 * |g|) + Real.exp (8 * |t|)) := by
      have hab : 4 * |g + t| ≤ 4 * |g| + 4 * |t| := by linarith [abs_add_le g t]
      calc Real.exp (4 * |g + t|) ≤ Real.exp (4 * |g| + 4 * |t|) := Real.exp_le_exp.mpr hab
        _ = Real.exp (4 * |g|) * Real.exp (4 * |t|) := Real.exp_add _ _
        _ ≤ (1 / 2 : ℝ) * (Real.exp (4 * |g|) ^ 2 + Real.exp (4 * |t|) ^ 2) := by
            nlinarith [sq_nonneg (Real.exp (4 * |g|) - Real.exp (4 * |t|))]
        _ = (1 / 2 : ℝ) * (Real.exp (8 * |g|) + Real.exp (8 * |t|)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; push_cast; ring_nf
    have hE4' : (Real.exp u * Real.exp |g + t|) ^ 2 ≤
        (1 / 2 : ℝ) * (Real.exp (4 * u) +
          (1 / 2 : ℝ) * (Real.exp (8 * |g|) + Real.exp (8 * |t|))) := by
      linarith only [hE4, hR4]
    have hs1 := mul_le_mul_of_nonneg_left hR2 (inv_nonneg.mpr hδ.le)
    have hs2 := mul_le_mul_of_nonneg_left hE4' hδ.le
    linarith only [h0, h1, hs1, hs2]
  linarith only [htri, hp1, hp2]

/-- Strip the $N$ gap blocks and final tail block from the scaled integral
$\mathbb{E}[\cos(\theta\varepsilon B_{t/\varepsilon^2})\,e^{\varepsilon U_{t/\varepsilon^2}(B)}]$,
retaining only the $N$ separated main blocks of length $M$. -/
public theorem abs_integral_scaled_sub_blocks_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {R₀ M_K : ℝ} (hR₀ : 1 ≤ R₀) (hM : 0 ≤ M_K)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| → mollCov ρ (τ, y) = 0)
    (hbd : ∀ z, |mollCov ρ z| ≤ M_K) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {ε M : ℝ} {N : ℕ}, 0 < ε → R₀ ≤ M →
      let L : ℝ := M + R₀
      (N : ℝ) * L ≤ t / ε ^ 2 → t / ε ^ 2 - (N : ℝ) * L ≤ L → ε ^ 2 * L ≤ 1 →
      |(∫ om, Real.cos (θ * ε * gluedWienerProcess (t / ε ^ 2).toNNReal om) *
          Real.exp (ε * kpzBlock ρ (t / ε ^ 2) (gluedWienerPath om)) ∂stdWienerInfinitePi) -
        ∫ om, Real.cos (θ * ε * gluedWienerProcess ((N : ℝ) * L).toNNReal om) *
          Real.exp (∑ j : Fin N, ε * kpzBlock ρ M
            (shiftPath ((j : ℝ) * L).toNNReal (gluedWienerPath om))) ∂stdWienerInfinitePi| ≤
        C₂ * (ε * Real.sqrt L + Real.sqrt (L⁻¹ + ε ^ 2 * L)) := by
  let K_u2 : ℝ := Real.exp (32 * R₀ ^ 3 * M_K ^ 2 * t)
  let K_u4 : ℝ := Real.exp (128 * R₀ ^ 3 * M_K ^ 2 * t)
  let K_g8 : ℝ := 2 * Real.exp (128 * R₀ ^ 4 * M_K ^ 2 * t)
  let K_t8 : ℝ := 2 * Real.exp (512 * R₀ ^ 3 * M_K ^ 2)
  let K_r2 : ℝ := 8 * (Real.exp (2 * R₀ ^ 4 * M_K ^ 2 * t) + Real.exp (8 * R₀ ^ 3 * M_K ^ 2))
  let C₂_a : ℝ := (1 / 2 : ℝ) * |θ| * (1 + K_u2)
  let C₂_b : ℝ := (1 / 2 : ℝ) * K_r2 + (1 / 4 : ℝ) * (K_u4 + (1 / 2 : ℝ) * (K_g8 + K_t8))
  let C₂ : ℝ := C₂_a + C₂_b
  refine ⟨C₂, by dsimp only [C₂, C₂_a, C₂_b, K_u2, K_u4, K_g8, K_t8, K_r2]; positivity,
    fun {ε M N} hε hMR hNL htail hε2L ↦ ?_⟩
  let L : ℝ := M + R₀
  have hM0 : 0 ≤ M := by linarith
  have hR₀0 : 0 ≤ R₀ := by linarith
  have hL_ge2 : 2 ≤ L := by dsimp only [L]; linarith
  have hL_pos : 0 < L := by linarith
  let S : ℝ := t / ε ^ 2
  let SN : ℝ := (N : ℝ) * L
  let D : ℝ := S - SN
  have hS0 : 0 ≤ S := div_nonneg ht (sq_nonneg ε)
  have hSN0 : 0 ≤ SN := mul_nonneg (Nat.cast_nonneg N) hL_pos.le
  have hD0 : 0 ≤ D := sub_nonneg.mpr hNL
  have hD_le : D ≤ L := htail
  have hε2S : ε ^ 2 * S = t := mul_div_cancel₀ t (pow_ne_zero 2 hε.ne')
  have hε2NL : ε ^ 2 * ((N : ℝ) * L) ≤ t := by
    calc ε ^ 2 * ((N : ℝ) * L) ≤ ε ^ 2 * S := mul_le_mul_of_nonneg_left hNL (sq_nonneg ε)
      _ = t := hε2S
  have hε2N : ε ^ 2 * (N : ℝ) ≤ t := by
    have h1 : ε ^ 2 * (N : ℝ) * 1 ≤ ε ^ 2 * (N : ℝ) * L :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hε2D : ε ^ 2 * D ≤ 1 :=
    (mul_le_mul_of_nonneg_left hD_le (sq_nonneg ε)).trans hε2L
  let US (om : ℕ → C(unitInterval, ℝ)) : ℝ := kpzBlock ρ S (gluedWienerPath om)
  let Imain (om : ℕ → C(unitInterval, ℝ)) : ℝ :=
    ∑ j : Fin N, ε * kpzBlock ρ M (shiftPath ((j : ℝ) * L).toNNReal (gluedWienerPath om))
  let Igap (om : ℕ → C(unitInterval, ℝ)) : ℝ :=
    ∑ j : Fin N, ε * kpzBlock ρ R₀ (shiftPath ((j : ℝ) * L + M).toNNReal (gluedWienerPath om))
  let Itail (om : ℕ → C(unitInterval, ℝ)) : ℝ :=
    ε * kpzBlock ρ D (shiftPath SN.toNNReal (gluedWienerPath om))
  let R (om : ℕ → C(unitInterval, ℝ)) : ℝ := Igap om + Itail om
  let dB (om : ℕ → C(unitInterval, ℝ)) : ℝ :=
    gluedWienerProcess S.toNNReal om - gluedWienerProcess SN.toNNReal om
  have hsplit : ∀ om, ε * US om = Imain om + R om := fun om ↦ by
    dsimp only [US, Imain, R, Igap, Itail, D, SN]
    have h := kpzBlock_split_blocks hρ hM0 hR₀0 N hNL (gluedWienerPath om)
    dsimp only at h
    rw [h, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    ring
  -- Measurability
  have hUS_m : Measurable US :=
    (kpzBlock_continuous hρ S).measurable.comp measurable_gluedWienerPath
  have hImain_m : Measurable Imain := Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul ((kpzBlock_continuous hρ M).measurable.comp
      ((measurable_shiftPath _).comp measurable_gluedWienerPath))
  have hIgap_m : Measurable Igap := Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul ((kpzBlock_continuous hρ R₀).measurable.comp
      ((measurable_shiftPath _).comp measurable_gluedWienerPath))
  have hItail_m : Measurable Itail := measurable_const.mul
    ((kpzBlock_continuous hρ D).measurable.comp
      ((measurable_shiftPath _).comp measurable_gluedWienerPath))
  -- Exponential moment bounds for `US`
  obtain ⟨hi_u1, _⟩ := integral_exp_kpzZ_sub_c0_le hρ hR₀ hM hsupp hbd hS0 ε
  obtain ⟨hi_u2, hbd_u2⟩ := integral_exp_kpzZ_sub_c0_le hρ hR₀ hM hsupp hbd hS0 (2 * ε)
  obtain ⟨hi_u4, hbd_u4⟩ := integral_exp_kpzZ_sub_c0_le hρ hR₀ hM hsupp hbd hS0 (4 * ε)
  simp_rw [← kpzBlock_apply] at hi_u1 hi_u2 hi_u4 hbd_u2 hbd_u4
  change Integrable (fun om ↦ Real.exp (ε * US om)) stdWienerInfinitePi at hi_u1
  change Integrable (fun om ↦ Real.exp (2 * ε * US om)) stdWienerInfinitePi at hi_u2
  change Integrable (fun om ↦ Real.exp (4 * ε * US om)) stdWienerInfinitePi at hi_u4
  change ∫ om, Real.exp (2 * ε * US om) ∂stdWienerInfinitePi ≤ _ at hbd_u2
  change ∫ om, Real.exp (4 * ε * US om) ∂stdWienerInfinitePi ≤ _ at hbd_u4
  have hbd_u2' : ∫ om, Real.exp (2 * ε * US om) ∂stdWienerInfinitePi ≤ K_u2 :=
    hbd_u2.trans_eq (congrArg Real.exp (by
      calc 8 * R₀ ^ 3 * M_K ^ 2 * (2 * ε) ^ 2 * S = 32 * R₀ ^ 3 * M_K ^ 2 * (ε ^ 2 * S) := by ring
        _ = 32 * R₀ ^ 3 * M_K ^ 2 * t := by rw [hε2S]))
  have hbd_u4' : ∫ om, Real.exp (4 * ε * US om) ∂stdWienerInfinitePi ≤ K_u4 :=
    hbd_u4.trans_eq (congrArg Real.exp (by
      calc 8 * R₀ ^ 3 * M_K ^ 2 * (4 * ε) ^ 2 * S = 128 * R₀ ^ 3 * M_K ^ 2 * (ε ^ 2 * S) := by ring
        _ = 128 * R₀ ^ 3 * M_K ^ 2 * t := by rw [hε2S]))
  -- Gap MGF bounds (`λ = ±8` and `λ = ±√L`)
  obtain ⟨hi_gp8, hbd_gp8⟩ := integral_exp_gap_sum_le hρ hR₀ hM hsupp hbd hMR hε N 8
  obtain ⟨hi_gn8, hbd_gn8⟩ := integral_exp_gap_sum_le hρ hR₀ hM hsupp hbd hMR hε N (-8)
  change Integrable (fun om ↦ Real.exp (8 * Igap om)) stdWienerInfinitePi at hi_gp8
  change Integrable (fun om ↦ Real.exp ((-8) * Igap om)) stdWienerInfinitePi at hi_gn8
  have hdom_abs : ∀ (c : ℝ) (x : ℝ), Real.exp (c * |x|) ≤ Real.exp (c * x) + Real.exp ((-c) * x) :=
    fun c x ↦ by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]; linarith [Real.exp_pos ((-c) * x)]
      · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos (c * x)]
  have hi_g8 : Integrable (fun om ↦ Real.exp (8 * |Igap om|)) stdWienerInfinitePi :=
    (hi_gp8.add hi_gn8).mono'
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (continuous_abs.measurable.comp hIgap_m))).aestronglyMeasurable
      (.of_forall fun om ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hdom_abs 8 _)
  have hbd_g8 : ∫ om, Real.exp (8 * |Igap om|) ∂stdWienerInfinitePi ≤ K_g8 := by
    have hsum_i : Integrable (fun om ↦ Real.exp (8 * Igap om) + Real.exp ((-8) * Igap om))
        stdWienerInfinitePi := hi_gp8.add hi_gn8
    refine (integral_mono hi_g8 hsum_i fun om ↦ hdom_abs 8 _).trans ?_
    rw [integral_add hi_gp8 hi_gn8]
    have he1 : 2 * R₀ ^ 4 * M_K ^ 2 * 8 ^ 2 * ε ^ 2 * (N : ℝ) ≤ 128 * R₀ ^ 4 * M_K ^ 2 * t := by
      have h1 : 2 * R₀ ^ 4 * M_K ^ 2 * 8 ^ 2 * ε ^ 2 * (N : ℝ) =
          128 * R₀ ^ 4 * M_K ^ 2 * (ε ^ 2 * (N : ℝ)) := by ring
      rw [h1]; exact mul_le_mul_of_nonneg_left hε2N (by positivity)
    have he1n : 2 * R₀ ^ 4 * M_K ^ 2 * (-8 : ℝ) ^ 2 * ε ^ 2 * (N : ℝ) ≤
        128 * R₀ ^ 4 * M_K ^ 2 * t := by rw [neg_sq]; exact he1
    have hp := hbd_gp8.trans (Real.exp_le_exp.mpr he1)
    have hn := hbd_gn8.trans (Real.exp_le_exp.mpr he1n)
    dsimp only [K_g8]; linarith only [hp, hn]
  obtain ⟨hi_gpL, hbd_gpL⟩ := integral_exp_gap_sum_le hρ hR₀ hM hsupp hbd hMR hε N (Real.sqrt L)
  obtain ⟨hi_gnL, hbd_gnL⟩ := integral_exp_gap_sum_le hρ hR₀ hM hsupp hbd hMR hε N (-Real.sqrt L)
  change Integrable (fun om ↦ Real.exp (Real.sqrt L * Igap om)) stdWienerInfinitePi at hi_gpL
  change Integrable (fun om ↦ Real.exp ((-Real.sqrt L) * Igap om)) stdWienerInfinitePi at hi_gnL
  have hi_gL : Integrable (fun om ↦ Real.exp (Real.sqrt L * |Igap om|)) stdWienerInfinitePi :=
    (hi_gpL.add hi_gnL).mono'
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (continuous_abs.measurable.comp hIgap_m))).aestronglyMeasurable
      (.of_forall fun om ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hdom_abs _ _)
  have hbd_gL : ∫ om, Real.exp (Real.sqrt L * |Igap om|) ∂stdWienerInfinitePi ≤
      2 * Real.exp (2 * R₀ ^ 4 * M_K ^ 2 * t) := by
    have hsum_i : Integrable (fun om ↦ Real.exp (Real.sqrt L * Igap om) +
        Real.exp ((-Real.sqrt L) * Igap om)) stdWienerInfinitePi := hi_gpL.add hi_gnL
    refine (integral_mono hi_gL hsum_i fun om ↦ hdom_abs _ _).trans ?_
    rw [integral_add hi_gpL hi_gnL]
    have he1 : 2 * R₀ ^ 4 * M_K ^ 2 * (Real.sqrt L) ^ 2 * ε ^ 2 * (N : ℝ) ≤
        2 * R₀ ^ 4 * M_K ^ 2 * t := by
      rw [Real.sq_sqrt hL_pos.le]
      have h1 : 2 * R₀ ^ 4 * M_K ^ 2 * L * ε ^ 2 * (N : ℝ) =
          2 * R₀ ^ 4 * M_K ^ 2 * (ε ^ 2 * ((N : ℝ) * L)) := by ring
      rw [h1]; exact mul_le_mul_of_nonneg_left hε2NL (by positivity)
    have he1n : 2 * R₀ ^ 4 * M_K ^ 2 * (-Real.sqrt L) ^ 2 * ε ^ 2 * (N : ℝ) ≤
        2 * R₀ ^ 4 * M_K ^ 2 * t := by rw [neg_sq]; exact he1
    have hp := hbd_gpL.trans (Real.exp_le_exp.mpr he1)
    have hn := hbd_gnL.trans (Real.exp_le_exp.mpr he1n)
    linarith only [hp, hn]
  obtain ⟨hi_gap2, hbd_gap2⟩ := integral_pow_abs_le_of_exp_bound (Real.sqrt_pos.mpr hL_pos)
    hIgap_m.aestronglyMeasurable hi_gL hbd_gL 2
  have hi_gap2' : Integrable (fun om ↦ Igap om ^ 2) stdWienerInfinitePi := by
    simpa only [sq_abs] using hi_gap2
  have hbd_gap2' : ∫ om, Igap om ^ 2 ∂stdWienerInfinitePi ≤
      4 * Real.exp (2 * R₀ ^ 4 * M_K ^ 2 * t) * L⁻¹ := by
    have heq : (fun om ↦ |Igap om| ^ 2) = fun om ↦ Igap om ^ 2 := funext fun om ↦ sq_abs _
    rw [heq] at hbd_gap2
    refine hbd_gap2.trans_eq ?_
    rw [Real.sq_sqrt hL_pos.le, Nat.factorial_two]; push_cast; ring
  -- Tail MGF bounds via shift invariance
  have htail_mgf : ∀ c : ℝ,
      Integrable (fun om ↦ Real.exp (c * Itail om)) stdWienerInfinitePi ∧
      ∫ om, Real.exp (c * Itail om) ∂stdWienerInfinitePi ≤
        Real.exp (8 * R₀ ^ 3 * M_K ^ 2 * (c * ε) ^ 2 * D) := fun c ↦ by
    obtain ⟨hi, hbd_c⟩ := integral_exp_kpzZ_sub_c0_le hρ hR₀ hM hsupp hbd hD0 (c * ε)
    have hF_m : Measurable fun γ : C(ℝ≥0, ℝ) ↦ Real.exp (c * (ε * kpzBlock ρ D γ)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul
        (measurable_const.mul (kpzBlock_continuous hρ D).measurable))
    have hsh_eq : (fun om ↦ Real.exp (c * Itail om)) =
        fun om ↦ (fun γ ↦ Real.exp (c * (ε * kpzBlock ρ D γ)))
          (shiftPath SN.toNNReal (gluedWienerPath om)) := rfl
    have hhi : Integrable (fun om ↦ (fun γ ↦ Real.exp (c * (ε * kpzBlock ρ D γ)))
        (gluedWienerPath om)) stdWienerInfinitePi := by
      simpa only [kpzBlock_apply, mul_assoc] using hi
    have hmeas_sh : Measurable fun om ↦ (fun γ ↦ Real.exp (c * (ε * kpzBlock ρ D γ)))
        (shiftPath SN.toNNReal (gluedWienerPath om)) :=
      hF_m.comp ((measurable_shiftPath _).comp measurable_gluedWienerPath)
    have h_int_sh : Integrable (fun om ↦ Real.exp (c * Itail om)) stdWienerInfinitePi := by
      have hmap : Measure.map (fun om ↦ shiftPath SN.toNNReal (gluedWienerPath om))
          stdWienerInfinitePi = Measure.map gluedWienerPath stdWienerInfinitePi :=
        map_shiftPath_gluedWienerPath SN.toNNReal
      have h1 : Integrable (fun γ ↦ Real.exp (c * (ε * kpzBlock ρ D γ)))
          (Measure.map gluedWienerPath stdWienerInfinitePi) :=
        (integrable_map_measure hF_m.aestronglyMeasurable
          measurable_gluedWienerPath.aemeasurable).mpr hhi
      rw [← hmap] at h1
      exact (integrable_map_measure hF_m.aestronglyMeasurable
        ((measurable_shiftPath _).comp measurable_gluedWienerPath).aemeasurable).mp h1
    refine ⟨h_int_sh, ?_⟩
    rw [hsh_eq, integral_gluedWienerPath_shift SN.toNNReal hF_m]
    simpa only [kpzBlock_apply, mul_assoc] using hbd_c
  obtain ⟨hi_tp8, hbd_tp8⟩ := htail_mgf 8
  obtain ⟨hi_tn8, hbd_tn8⟩ := htail_mgf (-8)
  have hi_t8 : Integrable (fun om ↦ Real.exp (8 * |Itail om|)) stdWienerInfinitePi :=
    (hi_tp8.add hi_tn8).mono'
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (continuous_abs.measurable.comp hItail_m))).aestronglyMeasurable
      (.of_forall fun om ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hdom_abs 8 _)
  have hbd_t8 : ∫ om, Real.exp (8 * |Itail om|) ∂stdWienerInfinitePi ≤ K_t8 := by
    have hsum_i : Integrable (fun om ↦ Real.exp (8 * Itail om) + Real.exp ((-8) * Itail om))
        stdWienerInfinitePi := hi_tp8.add hi_tn8
    refine (integral_mono hi_t8 hsum_i fun om ↦ hdom_abs 8 _).trans ?_
    rw [integral_add hi_tp8 hi_tn8]
    have he1 : 8 * R₀ ^ 3 * M_K ^ 2 * (8 * ε) ^ 2 * D ≤ 512 * R₀ ^ 3 * M_K ^ 2 := by
      calc 8 * R₀ ^ 3 * M_K ^ 2 * (8 * ε) ^ 2 * D = 512 * R₀ ^ 3 * M_K ^ 2 * (ε ^ 2 * D) := by ring
        _ ≤ 512 * R₀ ^ 3 * M_K ^ 2 * 1 := mul_le_mul_of_nonneg_left hε2D (by positivity)
        _ = 512 * R₀ ^ 3 * M_K ^ 2 := mul_one _
    have he1n : 8 * R₀ ^ 3 * M_K ^ 2 * (-8 * ε) ^ 2 * D ≤ 512 * R₀ ^ 3 * M_K ^ 2 := by
      have hsq : (-8 * ε) ^ 2 = (8 * ε) ^ 2 := by ring
      rw [hsq]; exact he1
    have hp := hbd_tp8.trans (Real.exp_le_exp.mpr he1)
    have hn := hbd_tn8.trans (Real.exp_le_exp.mpr he1n)
    dsimp only [K_t8]; linarith only [hp, hn]
  let lam_t : ℝ := (ε * Real.sqrt L)⁻¹
  have hlam_t_pos : 0 < lam_t := by dsimp only [lam_t]; positivity
  obtain ⟨hi_tpL, hbd_tpL⟩ := htail_mgf lam_t
  obtain ⟨hi_tnL, hbd_tnL⟩ := htail_mgf (-lam_t)
  have hi_tL : Integrable (fun om ↦ Real.exp (lam_t * |Itail om|)) stdWienerInfinitePi :=
    (hi_tpL.add hi_tnL).mono'
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (continuous_abs.measurable.comp hItail_m))).aestronglyMeasurable
      (.of_forall fun om ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hdom_abs _ _)
  have hbd_tL : ∫ om, Real.exp (lam_t * |Itail om|) ∂stdWienerInfinitePi ≤
      2 * Real.exp (8 * R₀ ^ 3 * M_K ^ 2) := by
    have hsum_i : Integrable (fun om ↦ Real.exp (lam_t * Itail om) +
        Real.exp ((-lam_t) * Itail om)) stdWienerInfinitePi := hi_tpL.add hi_tnL
    refine (integral_mono hi_tL hsum_i fun om ↦ hdom_abs _ _).trans ?_
    rw [integral_add hi_tpL hi_tnL]
    have hprod : (lam_t * ε) ^ 2 * D ≤ 1 := by
      have h1 : lam_t * ε = (Real.sqrt L)⁻¹ := by
        dsimp only [lam_t]
        field_simp [hε.ne', (Real.sqrt_pos.mpr hL_pos).ne']
      rw [h1, inv_pow, Real.sq_sqrt hL_pos.le]
      exact (mul_le_mul_of_nonneg_left hD_le (inv_nonneg.mpr hL_pos.le)).trans_eq
        (inv_mul_cancel₀ hL_pos.ne')
    have he1 : 8 * R₀ ^ 3 * M_K ^ 2 * (lam_t * ε) ^ 2 * D ≤ 8 * R₀ ^ 3 * M_K ^ 2 := by
      rw [mul_assoc (8 * R₀ ^ 3 * M_K ^ 2)]
      exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (mul_one _)
    have he1n : 8 * R₀ ^ 3 * M_K ^ 2 * (-lam_t * ε) ^ 2 * D ≤ 8 * R₀ ^ 3 * M_K ^ 2 := by
      have hsq : (-lam_t * ε) ^ 2 = (lam_t * ε) ^ 2 := by ring
      rw [hsq]; exact he1
    have hp := hbd_tpL.trans (Real.exp_le_exp.mpr he1)
    have hn := hbd_tnL.trans (Real.exp_le_exp.mpr he1n)
    linarith only [hp, hn]
  obtain ⟨hi_tail2, hbd_tail2⟩ := integral_pow_abs_le_of_exp_bound hlam_t_pos
    hItail_m.aestronglyMeasurable hi_tL hbd_tL 2
  have hi_tail2' : Integrable (fun om ↦ Itail om ^ 2) stdWienerInfinitePi := by
    simpa only [sq_abs] using hi_tail2
  have hbd_tail2' : ∫ om, Itail om ^ 2 ∂stdWienerInfinitePi ≤
      4 * Real.exp (8 * R₀ ^ 3 * M_K ^ 2) * (ε ^ 2 * L) := by
    have heq : (fun om ↦ |Itail om| ^ 2) = fun om ↦ Itail om ^ 2 := funext fun om ↦ sq_abs _
    rw [heq] at hbd_tail2
    refine hbd_tail2.trans_eq ?_
    dsimp only [lam_t]
    rw [inv_pow, div_inv_eq_mul, mul_pow, Real.sq_sqrt hL_pos.le, Nat.factorial_two]
    push_cast; ring
  -- Phase tail `E[dB^2] = D ≤ L`
  obtain ⟨hi_dB2, hdB2_eq⟩ := integral_gluedWienerProcess_sub_sq hSN0 hNL
  have hdB2_le : ∫ om, dB om ^ 2 ∂stdWienerInfinitePi ≤ L := by
    refine hdB2_eq.le.trans hD_le
  -- Integrability of both main integrals
  have hi_lhs : Integrable (fun om ↦ Real.cos (θ * ε * gluedWienerProcess S.toNNReal om) *
      Real.exp (ε * US om)) stdWienerInfinitePi :=
    hi_u1.mono'
      ((Real.continuous_cos.measurable.comp (measurable_const.mul
        (measurable_gluedWienerProcess S.toNNReal))).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul hUS_m))).aestronglyMeasurable
      (.of_forall fun om ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (Real.exp_nonneg _) (Real.abs_cos_le_one _))
  have hi_Imain : Integrable (fun om ↦ Real.exp (Imain om)) stdWienerInfinitePi := by
    have hdom_m : Integrable (fun om ↦ (1 / 2 : ℝ) * (Real.exp (2 * ε * US om) +
        (1 / 2 : ℝ) * (Real.exp (8 * |Igap om|) + Real.exp (8 * |Itail om|))))
        stdWienerInfinitePi :=
      (hi_u2.add ((hi_g8.add hi_t8).const_mul _)).const_mul _
    refine hdom_m.mono'
      (Real.continuous_exp.measurable.comp hImain_m).aestronglyMeasurable (.of_forall fun om ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have him : Imain om = ε * US om - (Igap om + Itail om) := by
      have hs := hsplit om; dsimp only [R] at hs; linarith only [hs]
    rw [him]
    simpa only [mul_assoc] using exp_sub_le_half_sum_alg (ε * US om) (Igap om) (Itail om)
  have hi_rhs : Integrable (fun om ↦ Real.cos (θ * ε * gluedWienerProcess SN.toNNReal om) *
      Real.exp (Imain om)) stdWienerInfinitePi :=
    hi_Imain.mono'
      ((Real.continuous_cos.measurable.comp (measurable_const.mul
        (measurable_gluedWienerProcess SN.toNNReal))).mul
        (Real.continuous_exp.measurable.comp hImain_m)).aestronglyMeasurable
      (.of_forall fun om ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (Real.exp_nonneg _) (Real.abs_cos_le_one _))
  -- Pointwise bound and integration
  let δ : ℝ := Real.sqrt (L⁻¹ + ε ^ 2 * L)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq : δ ^ 2 = L⁻¹ + ε ^ 2 * L := Real.sq_sqrt (by positivity)
  rw [← integral_sub hi_lhs hi_rhs, ← Real.norm_eq_abs]
  have hi_e1 : Integrable (fun om ↦ (1 / 2 : ℝ) * |θ| * (ε * (Real.sqrt L)⁻¹ * dB om ^ 2))
      stdWienerInfinitePi := (hi_dB2.const_mul _).const_mul _
  have hi_e2 : Integrable (fun om ↦
      (1 / 2 : ℝ) * |θ| * (ε * Real.sqrt L * Real.exp (2 * ε * US om)))
      stdWienerInfinitePi := (hi_u2.const_mul _).const_mul _
  have hi_e3 : Integrable (fun om ↦ δ⁻¹ * (Igap om ^ 2 + Itail om ^ 2)) stdWienerInfinitePi :=
    (hi_gap2'.add hi_tail2').const_mul _
  have hi_e4 : Integrable (fun om ↦ (1 / 4 : ℝ) * δ *
      (Real.exp (4 * ε * US om) +
        (1 / 2 : ℝ) * (Real.exp (8 * |Igap om|) + Real.exp (8 * |Itail om|))))
      stdWienerInfinitePi := (hi_u4.add ((hi_g8.add hi_t8).const_mul _)).const_mul _
  have hi_12 : Integrable (fun om ↦
      (1 / 2 : ℝ) * |θ| * (ε * (Real.sqrt L)⁻¹ * dB om ^ 2) +
      (1 / 2 : ℝ) * |θ| * (ε * Real.sqrt L * Real.exp (2 * ε * US om))) stdWienerInfinitePi :=
    hi_e1.add hi_e2
  have hi_123 : Integrable (fun om ↦
      (1 / 2 : ℝ) * |θ| * (ε * (Real.sqrt L)⁻¹ * dB om ^ 2) +
      (1 / 2 : ℝ) * |θ| * (ε * Real.sqrt L * Real.exp (2 * ε * US om)) +
      δ⁻¹ * (Igap om ^ 2 + Itail om ^ 2)) stdWienerInfinitePi := hi_12.add hi_e3
  have hdom_i : Integrable (fun om ↦
      (1 / 2 : ℝ) * |θ| * (ε * (Real.sqrt L)⁻¹ * dB om ^ 2) +
      (1 / 2 : ℝ) * |θ| * (ε * Real.sqrt L * Real.exp (2 * ε * US om)) +
      δ⁻¹ * (Igap om ^ 2 + Itail om ^ 2) +
      (1 / 4 : ℝ) * δ * (Real.exp (4 * ε * US om) +
        (1 / 2 : ℝ) * (Real.exp (8 * |Igap om|) + Real.exp (8 * |Itail om|))))
      stdWienerInfinitePi := hi_123.add hi_e4
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (hi_lhs.sub hi_rhs).norm hdom_i fun om ↦ ?_).trans ?_
  · dsimp only [Pi.sub_apply]
    rw [Real.norm_eq_abs]
    have him : Imain om = ε * US om - (Igap om + Itail om) := by
      have hs := hsplit om; dsimp only [R] at hs; linarith only [hs]
    rw [him]
    simpa only [dB, mul_assoc] using
      abs_cos_exp_sub_le_alg hε (Real.sqrt_pos.mpr hL_pos) hδ_pos
        (gluedWienerProcess S.toNNReal om) (gluedWienerProcess SN.toNNReal om)
        (ε * US om) (Igap om) (Itail om)
  · have hi_gt8 : Integrable (fun om ↦
        (1 / 2 : ℝ) * (Real.exp (8 * |Igap om|) + Real.exp (8 * |Itail om|)))
        stdWienerInfinitePi := (hi_g8.add hi_t8).const_mul (1 / 2 : ℝ)
    rw [integral_add hi_123 hi_e4, integral_add hi_12 hi_e3, integral_add hi_e1 hi_e2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_add hi_gap2' hi_tail2',
      integral_add hi_u4 hi_gt8, integral_const_mul, integral_add hi_g8 hi_t8]
    have hq1 : (1 / 2 : ℝ) * |θ| * (ε * (Real.sqrt L)⁻¹ * ∫ om, dB om ^ 2 ∂stdWienerInfinitePi) ≤
        (1 / 2 : ℝ) * |θ| * (ε * Real.sqrt L) := by
      have h1 : (Real.sqrt L)⁻¹ * L = Real.sqrt L :=
        calc (Real.sqrt L)⁻¹ * L
            = (Real.sqrt L)⁻¹ * (Real.sqrt L * Real.sqrt L) := by rw [Real.mul_self_sqrt hL_pos.le]
          _ = ((Real.sqrt L)⁻¹ * Real.sqrt L) * Real.sqrt L := (mul_assoc _ _ _).symm
          _ = Real.sqrt L := by rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hL_pos).ne', one_mul]
      calc _ ≤ (1 / 2 : ℝ) * |θ| * (ε * (Real.sqrt L)⁻¹ * L) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdB2_le (by positivity))
              (by positivity)
        _ = (1 / 2 : ℝ) * |θ| * (ε * ((Real.sqrt L)⁻¹ * L)) := by ring
        _ = (1 / 2 : ℝ) * |θ| * (ε * Real.sqrt L) := by rw [h1]
    have hq2 : (1 / 2 : ℝ) * |θ| * (ε * Real.sqrt L *
          ∫ om, Real.exp (2 * ε * US om) ∂stdWienerInfinitePi) ≤
        (1 / 2 : ℝ) * |θ| * K_u2 * (ε * Real.sqrt L) := by
      have h1 := mul_le_mul_of_nonneg_left hbd_u2'
        (by positivity : 0 ≤ (1 / 2 : ℝ) * |θ| * (ε * Real.sqrt L))
      linarith only [h1]
    have hq3 : δ⁻¹ * ((∫ om, Igap om ^ 2 ∂stdWienerInfinitePi) +
          ∫ om, Itail om ^ 2 ∂stdWienerInfinitePi) ≤ (1 / 2 : ℝ) * K_r2 * δ := by
      have hsum : (∫ om, Igap om ^ 2 ∂stdWienerInfinitePi) +
            ∫ om, Itail om ^ 2 ∂stdWienerInfinitePi ≤ (1 / 2 : ℝ) * K_r2 * δ ^ 2 := by
        rw [hδ_sq]
        have ha : 4 * Real.exp (2 * R₀ ^ 4 * M_K ^ 2 * t) * L⁻¹ ≤
            4 * (Real.exp (2 * R₀ ^ 4 * M_K ^ 2 * t) + Real.exp (8 * R₀ ^ 3 * M_K ^ 2)) * L⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (8 * R₀ ^ 3 * M_K ^ 2)])
            (inv_nonneg.mpr hL_pos.le)
        have hb : 4 * Real.exp (8 * R₀ ^ 3 * M_K ^ 2) * (ε ^ 2 * L) ≤
            4 * (Real.exp (2 * R₀ ^ 4 * M_K ^ 2 * t) + Real.exp (8 * R₀ ^ 3 * M_K ^ 2)) *
              (ε ^ 2 * L) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (2 * R₀ ^ 4 * M_K ^ 2 * t)])
            (by positivity)
        have h1 : (1 / 2 : ℝ) * K_r2 * (L⁻¹ + ε ^ 2 * L) =
            4 * (Real.exp (2 * R₀ ^ 4 * M_K ^ 2 * t) + Real.exp (8 * R₀ ^ 3 * M_K ^ 2)) * L⁻¹ +
            4 * (Real.exp (2 * R₀ ^ 4 * M_K ^ 2 * t) + Real.exp (8 * R₀ ^ 3 * M_K ^ 2)) *
              (ε ^ 2 * L) := by dsimp only [K_r2]; ring
        linarith only [hbd_gap2', hbd_tail2', ha, hb, h1]
      calc δ⁻¹ * ((∫ om, Igap om ^ 2 ∂stdWienerInfinitePi) +
              ∫ om, Itail om ^ 2 ∂stdWienerInfinitePi)
          ≤ δ⁻¹ * ((1 / 2 : ℝ) * K_r2 * δ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hδ_pos.le)
        _ = (1 / 2 : ℝ) * K_r2 * δ := by field_simp [hδ_pos.ne']
    have hq4 : (1 / 4 : ℝ) * δ * ((∫ om, Real.exp (4 * ε * US om) ∂stdWienerInfinitePi) +
          (1 / 2 : ℝ) * ((∫ om, Real.exp (8 * |Igap om|) ∂stdWienerInfinitePi) +
            ∫ om, Real.exp (8 * |Itail om|) ∂stdWienerInfinitePi)) ≤
        (1 / 4 : ℝ) * (K_u4 + (1 / 2 : ℝ) * (K_g8 + K_t8)) * δ := by
      have hgt : (1 / 2 : ℝ) * ((∫ om, Real.exp (8 * |Igap om|) ∂stdWienerInfinitePi) +
            ∫ om, Real.exp (8 * |Itail om|) ∂stdWienerInfinitePi) ≤
          (1 / 2 : ℝ) * (K_g8 + K_t8) :=
        mul_le_mul_of_nonneg_left (add_le_add hbd_g8 hbd_t8) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h1 := mul_le_mul_of_nonneg_left (add_le_add hbd_u4' hgt)
        (by positivity : 0 ≤ (1 / 4 : ℝ) * δ)
      linarith only [h1]
    have hC2a_nn : 0 ≤ C₂_a := by dsimp only [C₂_a, K_u2]; positivity
    have hC2b_nn : 0 ≤ C₂_b := by dsimp only [C₂_b, K_r2, K_u4, K_g8, K_t8]; positivity
    have ha_le : C₂_a * (ε * Real.sqrt L) ≤ C₂ * (ε * Real.sqrt L) :=
      mul_le_mul_of_nonneg_right (by dsimp only [C₂]; linarith only [hC2b_nn]) (by positivity)
    have hb_le : C₂_b * δ ≤ C₂ * δ :=
      mul_le_mul_of_nonneg_right (by dsimp only [C₂]; linarith only [hC2a_nn]) hδ_pos.le
    have hs1 : (1 / 2 : ℝ) * |θ| * (ε * Real.sqrt L) +
          (1 / 2 : ℝ) * |θ| * K_u2 * (ε * Real.sqrt L) =
        C₂_a * (ε * Real.sqrt L) := by dsimp only [C₂_a]; ring
    have hs2 : (1 / 2 : ℝ) * K_r2 * δ + (1 / 4 : ℝ) * (K_u4 + (1 / 2 : ℝ) * (K_g8 + K_t8)) * δ =
        C₂_b * δ := by dsimp only [C₂_b]; ring
    dsimp only [δ] at ha_le hb_le hs2 hq3 hq4 ⊢
    linarith only [hq1, hq2, hq3, hq4, ha_le, hb_le, hs1, hs2]

/-- Exact $N$-th power factorization of the separated $N$-block expectation using complex phase
multiplication, independent disjoint blocks, and odd-symmetry vanishing. -/
public theorem integral_cos_blocks_eq_pow {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) {R₀ M ε : ℝ} (hR₀ : 1 ≤ R₀) (hMR : R₀ ≤ M)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| → mollCov ρ (τ, y) = 0)
    (θ : ℝ) (N : ℕ) :
    let L : ℝ := M + R₀
    ∫ om, Real.cos (θ * ε * gluedWienerProcess ((N : ℝ) * L).toNNReal om) *
        Real.exp (∑ j : Fin N, ε * kpzBlock ρ M
          (shiftPath ((j : ℝ) * L).toNNReal (gluedWienerPath om))) ∂stdWienerInfinitePi =
      (∫ om, Real.cos (θ * ε * gluedWienerProcess L.toNNReal om) *
        Real.exp (ε * kpzBlock ρ M (gluedWienerPath om)) ∂stdWienerInfinitePi) ^ N := by
  intro L
  have hM0 : 0 ≤ M := by linarith
  have hR₀0 : 0 ≤ R₀ := by linarith
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  obtain ⟨R₁, M₁, hR₁, hM₁, hsupp₁, hbd₁, _⟩ := exists_mollCov_support_bound hρ.1
  have hsupp₁_t : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₁ ≤ |τ| → mollCov ρ (τ, y) = 0 :=
    fun τ y h ↦ (hsupp₁ τ y (Or.inl h)).2
  let a : Fin N → ℝ≥0 := fun j ↦ ((j : ℝ) * L).toNNReal
  let b : Fin N → ℝ≥0 := fun j ↦ (((j : ℝ) + 1) * L).toNNReal
  have hab : ∀ j : Fin N, a j ≤ b j := fun j ↦
    Real.toNNReal_le_toNNReal (by nlinarith)
  have hsep : ∀ i j : Fin N, i < j → b i ≤ a j := fun i j hij ↦ by
    refine Real.toNNReal_le_toNNReal ?_
    have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    exact mul_le_mul_of_nonneg_right h1 hL_pos.le
  have hba : ∀ j : Fin N, b j - a j = L.toNNReal := fun j ↦ by
    have h1 : 0 ≤ (j : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL_pos.le
    have h2 : (((j : ℝ) + 1) * L) = (j : ℝ) * L + L := by ring
    dsimp only [a, b]
    rw [h2, Real.toNNReal_add h1 hL_pos.le, add_tsub_cancel_left]
  let F : Fin N → C(ℝ≥0, ℝ) → ℂ := fun _ γ ↦
    Complex.exp (Complex.I * ((θ * ε * γ L.toNNReal : ℝ) : ℂ)) *
      (Real.exp (ε * kpzBlock ρ M γ) : ℂ)
  have hF_m : ∀ j, Measurable (F j) := fun _ ↦
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_eval_const L.toNNReal))))).measurable.mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (kpzBlock_continuous hρ.1 M)))).measurable
  have hblock_exp_int : Integrable (fun om ↦ Real.exp (ε * kpzBlock ρ M (gluedWienerPath om)))
      stdWienerInfinitePi := by
    obtain ⟨hi, _⟩ := integral_exp_kpzZ_sub_c0_le hρ.1 hR₁ hM₁ hsupp₁_t hbd₁ hM0 ε
    simpa only [← kpzBlock_apply] using hi
  have hF_int : ∀ j : Fin N, Integrable (fun om ↦
      F j (truncPath (b j - a j) (gluedWienerPath om))) stdWienerInfinitePi := fun j ↦ by
    have heq : (fun om ↦ F j (truncPath (b j - a j) (gluedWienerPath om))) =
        fun om ↦ F j (gluedWienerPath om) := funext fun om ↦ by
      dsimp only [F]; rw [hba j, truncPath_apply, min_self]
      congr 4; exact kpzBlock_trunc hR₀0 hM0 hsupp (gluedWienerPath om)
    rw [heq]
    refine hblock_exp_int.mono' ((hF_m j).comp measurable_gluedWienerPath).aestronglyMeasurable
      (.of_forall fun om ↦ ?_)
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  -- Telescoping product identity
  have htele : ∀ (k : ℕ) (γ : C(ℝ≥0, ℝ)), γ 0 = 0 →
      ∑ j : Fin k, (γ (((j : ℝ) + 1) * L).toNNReal - γ ((j : ℝ) * L).toNNReal) =
        γ ((k : ℝ) * L).toNNReal := by
    intro k γ hγ0
    induction k with
    | zero => simp [hγ0]
    | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        have hcast : ((k + 1 : ℕ) : ℝ) * L = ((k : ℝ) + 1) * L := by push_cast; ring
        rw [hcast]; ring
  have hprod_eq : (fun om ↦ ∏ j : Fin N,
        F j (truncPath (b j - a j) (shiftPath (a j) (gluedWienerPath om)))) =
      fun om ↦ Complex.exp (Complex.I *
          ((θ * ε * gluedWienerProcess ((N : ℝ) * L).toNNReal om : ℝ) : ℂ)) *
        (Real.exp (∑ j : Fin N, ε * kpzBlock ρ M
          (shiftPath ((j : ℝ) * L).toNNReal (gluedWienerPath om))) : ℂ) := funext fun om ↦ by
    have hfac_j : ∀ j : Fin N,
        F j (truncPath (b j - a j) (shiftPath (a j) (gluedWienerPath om))) =
          Complex.exp (Complex.I * ((θ * ε * (gluedWienerPath om (b j) -
            gluedWienerPath om (a j)) : ℝ) : ℂ)) *
          (Real.exp (ε * kpzBlock ρ M (shiftPath (a j) (gluedWienerPath om))) : ℂ) := fun j ↦ by
      dsimp only [F]
      have hB : truncPath (b j - a j) (shiftPath (a j) (gluedWienerPath om)) L.toNNReal =
          gluedWienerPath om (b j) - gluedWienerPath om (a j) := by
        rw [truncPath_apply, hba j, min_self, shiftPath_apply, ← hba j,
          add_tsub_cancel_of_le (hab j)]
      have hU : kpzBlock ρ M (truncPath (b j - a j) (shiftPath (a j) (gluedWienerPath om))) =
          kpzBlock ρ M (shiftPath (a j) (gluedWienerPath om)) := by
        rw [hba j]; exact kpzBlock_trunc hR₀0 hM0 hsupp _
      rw [hB, hU]
    simp_rw [hfac_j, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.ofReal_prod,
      ← Real.exp_sum]
    congr 1
    · congr 1
      have hsum_c : ∑ j : Fin N, Complex.I *
            ((θ * ε * (gluedWienerPath om (b j) - gluedWienerPath om (a j)) : ℝ) : ℂ) =
          Complex.I * ((θ * ε * ∑ j : Fin N,
            (gluedWienerPath om (b j) - gluedWienerPath om (a j)) : ℝ) : ℂ) := by
        rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← Finset.mul_sum]
      rw [hsum_c]
      have h0 : gluedWienerPath om 0 = 0 := by
        rw [gluedWienerPath_apply, gluedWienerProcess_zero]
      rw [htele N (gluedWienerPath om) h0, gluedWienerPath_apply]
  -- Evaluate each single-block complex integral using odd-symmetry vanishing
  let x₀ : ℝ := ∫ om, Real.cos (θ * ε * gluedWienerProcess L.toNNReal om) *
    Real.exp (ε * kpzBlock ρ M (gluedWienerPath om)) ∂stdWienerInfinitePi
  have hsingle_c : ∀ j : Fin N,
      ∫ om, F j (truncPath (b j - a j) (gluedWienerPath om)) ∂stdWienerInfinitePi = (x₀ : ℂ) :=
    fun j ↦ by
      have heq : (fun om ↦ F j (truncPath (b j - a j) (gluedWienerPath om))) =
          fun om ↦ F j (gluedWienerPath om) := funext fun om ↦ by
        dsimp only [F]; rw [hba j, truncPath_apply, min_self]
        congr 4; exact kpzBlock_trunc hR₀0 hM0 hsupp (gluedWienerPath om)
      have hF0_int : Integrable (fun om ↦ F j (gluedWienerPath om)) stdWienerInfinitePi := by
        rw [← heq]; exact hF_int j
      rw [heq]
      have hre_pt : ∀ om, (F j (gluedWienerPath om)).re =
          Real.cos (θ * ε * gluedWienerProcess L.toNNReal om) *
            Real.exp (ε * kpzBlock ρ M (gluedWienerPath om)) := fun om ↦ by
        dsimp only [F]
        rw [gluedWienerPath_apply, mul_comm Complex.I, Complex.exp_mul_I, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.add_re,
          Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
          Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      have him_pt : ∀ om, (F j (gluedWienerPath om)).im =
          Real.sin (θ * ε * gluedWienerProcess L.toNNReal om) *
            Real.exp (ε * kpzBlock ρ M (gluedWienerPath om)) := fun om ↦ by
        dsimp only [F]
        rw [gluedWienerPath_apply, mul_comm Complex.I, Complex.exp_mul_I, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.add_im,
          Complex.cos_ofReal_im, zero_add, Complex.mul_im, Complex.sin_ofReal_re, Complex.I_im,
          mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero]
      apply Complex.ext
      · rw [Complex.ofReal_re]
        have hcomm := Complex.reCLM.integral_comp_comm hF0_int
        simpa only [Complex.reCLM_apply, hre_pt] using hcomm.symm
      · rw [Complex.ofReal_im]
        have hcomm := Complex.imCLM.integral_comp_comm hF0_int
        have him_eq : (∫ om, F j (gluedWienerPath om) ∂stdWienerInfinitePi).im =
            ∫ om, Real.sin (θ * ε * gluedWienerProcess L.toNNReal om) *
              Real.exp (ε * kpzBlock ρ M (gluedWienerPath om)) ∂stdWienerInfinitePi := by
          simpa only [Complex.imCLM_apply, him_pt] using hcomm.symm
        rw [him_eq]
        exact integral_sin_mul_exp_kpzBlock_eq_zero hρ ε M L θ
  -- Apply disjoint block factorization and take the real part
  have hprod_int : Integrable (fun om ↦ Complex.exp (Complex.I *
        ((θ * ε * gluedWienerProcess ((N : ℝ) * L).toNNReal om : ℝ) : ℂ)) *
      (Real.exp (∑ j : Fin N, ε * kpzBlock ρ M
        (shiftPath ((j : ℝ) * L).toNNReal (gluedWienerPath om))) : ℂ)) stdWienerInfinitePi := by
    rw [← hprod_eq]
    have hbd_int : ∀ j : Fin N, Integrable (fun om ↦
        ‖F j (truncPath (b j - a j) (gluedWienerPath om))‖) stdWienerInfinitePi := fun j ↦
      (hF_int j).norm
    have hprod_norm : Integrable (fun om ↦ ∏ j : Fin N,
        ‖F j (truncPath (b j - a j) (shiftPath (a j) (gluedWienerPath om)))‖)
        stdWienerInfinitePi :=
      integrable_prod_disjoint_blocks hab hsep (fun j ↦ (hF_m j).norm) hbd_int
    refine hprod_norm.mono'
      (Finset.measurable_prod _ fun j _ ↦ (hF_m j).comp ((measurable_truncPath _).comp
        ((measurable_shiftPath _).comp measurable_gluedWienerPath))).aestronglyMeasurable
      (.of_forall fun om ↦ by rw [norm_prod])
  have hc_eq : ∫ om, Complex.exp (Complex.I *
        ((θ * ε * gluedWienerProcess ((N : ℝ) * L).toNNReal om : ℝ) : ℂ)) *
      (Real.exp (∑ j : Fin N, ε * kpzBlock ρ M
        (shiftPath ((j : ℝ) * L).toNNReal (gluedWienerPath om))) : ℂ) ∂stdWienerInfinitePi =
      ((x₀ ^ N : ℝ) : ℂ) := by
    rw [← hprod_eq, integral_prod_disjoint_blocks_complex hab hsep hF_m]
    simp_rw [hsingle_c, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_pow]
  have hre_comm := Complex.reCLM.integral_comp_comm hprod_int
  have hre_lhs : ∀ om, (Complex.exp (Complex.I *
        ((θ * ε * gluedWienerProcess ((N : ℝ) * L).toNNReal om : ℝ) : ℂ)) *
      (Real.exp (∑ j : Fin N, ε * kpzBlock ρ M
        (shiftPath ((j : ℝ) * L).toNNReal (gluedWienerPath om))) : ℂ)).re =
      Real.cos (θ * ε * gluedWienerProcess ((N : ℝ) * L).toNNReal om) *
        Real.exp (∑ j : Fin N, ε * kpzBlock ρ M
          (shiftPath ((j : ℝ) * L).toNNReal (gluedWienerPath om))) := fun om ↦ by
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im,
      Complex.I_im, mul_one, sub_self, add_zero]
  have hfinal := congrArg Complex.re hc_eq
  rw [Complex.ofReal_re] at hfinal
  simpa only [Complex.reCLM_apply, hre_lhs] using hre_comm.trans hfinal

end StrippingAndFactorization

end ProbabilityTheory.KpzColeHopf
