module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.RenormScaling

/-!
# Torus-Wraparound, Uniform Moment, and Small-Interval Bounds for KPZ Renormalization

This module establishes the torus-wraparound exponential moment bound,
uniform $L^p$ bounds on `renormFactor` and `renormFactorReal`, and the small-interval
fourth-moment estimate $\mathbb{E}[(\Phi_\varepsilon(\delta, B) - 1)^4] \le C_T \delta^2$.
-/

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory.KpzColeHopf

section WraparoundBound

private lemma torusPeriodizedKernel_torusQuotient_eq_tsum (K : ℝ × (Fin 1 → ℝ) → ℝ)
    (ε τ y : ℝ) :
    torusPeriodizedKernel 1 K ε (τ, torusQuotient 1 fun _ ↦ y) =
      ∑' k : ℤ, parabolicRescale 1 K ε (τ, fun _ ↦ y + (k : ℝ)) := by
  rw [torusPeriodizedKernel_apply, ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
  have hlift : torusLift (torusQuotient 1 fun _ ↦ y) 0 = y - (⌊y⌋ : ℝ) := by
    have hq : ((y : UnitAddCircle) : UnitAddCircle) = ((y - (⌊y⌋ : ℝ) : ℝ) : UnitAddCircle) := by
      rw [QuotientAddGroup.eq]
      have hmem : -y + (y - (⌊y⌋ : ℝ)) = ((-⌊y⌋ : ℤ) : ℝ) := by push_cast; ring
      rw [hmem]
      exact ⟨-⌊y⌋, by simp⟩
    have hmem : y - (⌊y⌋ : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by
      rw [zero_add]
      exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    rw [torusLift_apply, torusQuotient_apply, hq, AddCircle.equivIco_coe_eq hmem]
  have hcongr : (fun k : ℤ ↦ parabolicRescale 1 K ε
        (τ, torusLift (torusQuotient 1 fun _ ↦ y) +
          fun i ↦ ((Equiv.funUnique (Fin 1) ℤ).symm k i : ℝ))) =
      fun k : ℤ ↦ parabolicRescale 1 K ε (τ, fun _ ↦ y + ((k - ⌊y⌋ : ℤ) : ℝ)) := funext fun k ↦ by
    congr 2; ext i
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rw [Pi.add_apply, hlift, Equiv.funUnique_symm_apply, uniqueElim_const, Int.cast_sub]; ring
  rw [hcongr]
  exact (Equiv.subRight ⌊y⌋).tsum_eq fun k : ℤ ↦ parabolicRescale 1 K ε (τ, fun _ ↦ y + (k : ℝ))

private lemma abs_torusPeriodizedKernel_sub_parabolicRescale_le
    {ρ : ℝ × (Fin 1 → ℝ) → ℝ} {R₀ M_K : ℝ} (hR₀ : 1 ≤ R₀) (hM : 0 ≤ M_K)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, (R₀ ≤ |τ| ∨ R₀ ≤ |y 0|) → mollCov ρ (τ, y) = 0)
    (hbd : ∀ z, |mollCov ρ z| ≤ M_K)
    (hper_bd : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ : ℝ, ∀ x : UnitAddTorus (Fin 1),
      (R₀ * ε ^ 2 ≤ |τ| → torusPeriodizedKernel 1 (mollCov ρ) ε (τ, x) = 0) ∧
      |torusPeriodizedKernel 1 (mollCov ρ) ε (τ, x)| ≤ (2 * R₀ + 3) * M_K / ε ^ 3)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (min 1 (1 / (4 * R₀)))) (τ y : ℝ) :
    (R₀ * ε ^ 2 ≤ |τ| →
      torusPeriodizedKernel 1 (mollCov ρ) ε (τ, torusQuotient 1 fun _ ↦ y) -
        parabolicRescale 1 (mollCov ρ) ε (τ, fun _ ↦ y) = 0) ∧
    |torusPeriodizedKernel 1 (mollCov ρ) ε (τ, torusQuotient 1 fun _ ↦ y) -
        parabolicRescale 1 (mollCov ρ) ε (τ, fun _ ↦ y)| ≤
      ((2 * R₀ + 4) * M_K / ε ^ 3) * (2 * |y|) ^ 4 := by
  have hε_pos : 0 < ε := hε.1
  have hε1 : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε_pos, hε.2.trans (min_le_left _ _)⟩
  have hRε : R₀ * ε ≤ 1 / 4 := by
    have hle : ε ≤ 1 / (4 * R₀) := hε.2.trans (min_le_right _ _)
    calc R₀ * ε ≤ R₀ * (1 / (4 * R₀)) := mul_le_mul_of_nonneg_left hle (by linarith)
      _ = 1 / 4 := by field_simp [(by linarith : R₀ ≠ 0)]
  constructor
  · intro hτ
    have h1 := (hper_bd ε hε1 τ (torusQuotient 1 fun _ ↦ y)).1 hτ
    have h2 : parabolicRescale 1 (mollCov ρ) ε (τ, fun _ ↦ y) = 0 := by
      rw [parabolicRescale_of_pos _ hε_pos]
      have hdiv : R₀ ≤ |τ / ε ^ 2| := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos hε_pos), le_div_iff₀ (sq_pos_of_pos hε_pos)]
        exact hτ
      rw [hsupp _ _ (Or.inl hdiv), mul_zero]
    rw [h1, h2, sub_self]
  · by_cases hy : |y| < 1 / 2
    · rw [torusPeriodizedKernel_torusQuotient_eq_tsum]
      have hzero : ∀ k : ℤ, k ≠ 0 →
          parabolicRescale 1 (mollCov ρ) ε (τ, fun _ ↦ y + (k : ℝ)) = 0 := fun k hk ↦ by
        rw [parabolicRescale_of_pos _ hε_pos]
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
        have htri := abs_sub_abs_le_abs_add (k : ℝ) y; rw [add_comm] at htri
        have hyk : R₀ * ε ≤ |y + (k : ℝ)| := by linarith
        have hdiv : R₀ ≤ |(ε⁻¹ • fun _ : Fin 1 ↦ y + (k : ℝ)) 0| := by
          simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hε_pos]
          rw [← div_eq_inv_mul, le_div_iff₀ hε_pos]; exact hyk
        rw [hsupp _ _ (Or.inr hdiv), mul_zero]
      have htsum : (∑' k : ℤ, parabolicRescale 1 (mollCov ρ) ε (τ, fun _ ↦ y + (k : ℝ))) =
          parabolicRescale 1 (mollCov ρ) ε (τ, fun _ ↦ y) := by
        rw [tsum_eq_single (0 : ℤ) hzero]; simp
      rw [htsum, sub_self, abs_zero]
      positivity
    · push Not at hy
      have h1 : 1 ≤ (2 * |y|) ^ 4 := one_le_pow₀ (by linarith)
      have h2 := (hper_bd ε hε1 τ (torusQuotient 1 fun _ ↦ y)).2
      have h3 : |parabolicRescale 1 (mollCov ρ) ε (τ, fun _ ↦ y)| ≤ M_K / ε ^ 3 := by
        rw [parabolicRescale_of_pos _ hε_pos, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hε_pos 3))]
        calc (ε ^ 3)⁻¹ * |mollCov ρ _| ≤ (ε ^ 3)⁻¹ * M_K :=
              mul_le_mul_of_nonneg_left (hbd _) (by positivity)
          _ = M_K / ε ^ 3 := by ring
      have hsum : |torusPeriodizedKernel 1 (mollCov ρ) ε (τ, torusQuotient 1 fun _ ↦ y) -
            parabolicRescale 1 (mollCov ρ) ε (τ, fun _ ↦ y)| ≤ (2 * R₀ + 4) * M_K / ε ^ 3 := by
        calc |torusPeriodizedKernel 1 (mollCov ρ) ε (τ, torusQuotient 1 fun _ ↦ y) -
                parabolicRescale 1 (mollCov ρ) ε (τ, fun _ ↦ y)|
            ≤ |torusPeriodizedKernel 1 (mollCov ρ) ε (τ, torusQuotient 1 fun _ ↦ y)| +
                |parabolicRescale 1 (mollCov ρ) ε (τ, fun _ ↦ y)| := abs_sub _ _
          _ ≤ (2 * R₀ + 3) * M_K / ε ^ 3 + M_K / ε ^ 3 := add_le_add h2 h3
          _ = (2 * R₀ + 4) * M_K / ε ^ 3 := by ring
      calc _ ≤ ((2 * R₀ + 4) * M_K / ε ^ 3) * 1 := by rw [mul_one]; exact hsum
        _ ≤ ((2 * R₀ + 4) * M_K / ε ^ 3) * (2 * |y|) ^ 4 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)

private noncomputable def wrapDiff (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε : ℝ) (γ : C(ℝ≥0, ℝ))
    (uv : ℝ × ℝ) : ℝ :=
  |torusPeriodizedKernel 1 (mollCov ρ) ε
      (uv.1 - uv.2, torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ uv.1.toNNReal - γ uv.2.toNNReal)) -
    parabolicRescale 1 (mollCov ρ) ε
      (uv.1 - uv.2, fun _ ↦ Real.sqrt 2 * (γ uv.1.toNNReal - γ uv.2.toNNReal))|

private lemma wrapDiff_nonneg (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε : ℝ) (γ : C(ℝ≥0, ℝ))
    (uv : ℝ × ℝ) : 0 ≤ wrapDiff ρ ε γ uv := abs_nonneg _

private lemma continuous_wrapDiff_joint {ρ : ℝ × (Fin 1 → ℝ) → ℝ} {ε : ℝ}
    (hper_c : Continuous (torusPeriodizedKernel 1 (mollCov ρ) ε))
    (hres_c : Continuous (parabolicRescale 1 (mollCov ρ) ε)) :
    Continuous fun q : C(ℝ≥0, ℝ) × (ℝ × ℝ) ↦ wrapDiff ρ ε q.1 q.2 := by
  have ht : Continuous fun q : C(ℝ≥0, ℝ) × (ℝ × ℝ) ↦ q.2.1 - q.2.2 :=
    (continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)
  have hy : Continuous fun q : C(ℝ≥0, ℝ) × (ℝ × ℝ) ↦
      fun _ : Fin 1 ↦ Real.sqrt 2 * (q.1 q.2.1.toNNReal - q.1 q.2.2.toNNReal) :=
    continuous_pi fun _ ↦ continuous_const.mul
      ((continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp
        (continuous_fst.comp continuous_snd)))).sub
        (continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp
          (continuous_snd.comp continuous_snd)))))
  exact ((hper_c.comp (ht.prodMk ((isOpenQuotientMap_torusQuotient 1).continuous.comp hy))).sub
    (hres_c.comp (ht.prodMk hy))).abs

private lemma integral_wrapDiff_slice_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    {R₀ M_K : ℝ} (hR₀ : 1 ≤ R₀) (hM : 0 ≤ M_K)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, (R₀ ≤ |τ| ∨ R₀ ≤ |y 0|) → mollCov ρ (τ, y) = 0)
    (hbd : ∀ z, |mollCov ρ z| ≤ M_K)
    (hper_bd : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ : ℝ, ∀ x : UnitAddTorus (Fin 1),
      (R₀ * ε ^ 2 ≤ |τ| → torusPeriodizedKernel 1 (mollCov ρ) ε (τ, x) = 0) ∧
      |torusPeriodizedKernel 1 (mollCov ρ) ε (τ, x)| ≤ (2 * R₀ + 3) * M_K / ε ^ 3)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (min 1 (1 / (4 * R₀))))
    (hF_m : Measurable fun p : (ℕ → C(unitInterval, ℝ)) × (ℝ × ℝ) ↦
      wrapDiff ρ ε (gluedWienerPath p.1) p.2)
    (hD_sup : ∀ γ uv, wrapDiff ρ ε γ uv ≤ (2 * R₀ + 4) * M_K / ε ^ 3)
    {uv : ℝ × ℝ} (hu : uv.1 ∈ Ioc (0 : ℝ) (2 * (R₀ * ε ^ 2)))
    (hv : uv.2 ∈ Ioc (0 : ℝ) (2 * (R₀ * ε ^ 2))) :
    ∫ om, wrapDiff ρ ε (gluedWienerPath om) uv ∂stdWienerInfinitePi ≤
      ((2 * R₀ + 4) * M_K / ε ^ 3) * 64 * (48 * Real.exp (1 / 2) * (R₀ * ε ^ 2) ^ 2) := by
  have hε_pos : 0 < ε := hε.1
  have hC₁_nn : 0 ≤ (2 * R₀ + 4) * M_K / ε ^ 3 := by positivity
  by_cases hτ : R₀ * ε ^ 2 ≤ |uv.1 - uv.2|
  · have hzero : ∀ om, wrapDiff ρ ε (gluedWienerPath om) uv = 0 := fun om ↦ by
      dsimp only [wrapDiff]
      rw [(abs_torusPeriodizedKernel_sub_parabolicRescale_le hR₀ hM hsupp hbd hper_bd
        hε (uv.1 - uv.2) _).1 hτ, abs_zero]
    simp_rw [hzero, integral_zero]; positivity
  · push Not at hτ
    obtain ⟨h4_int, h4_bd⟩ := gluedWienerProcess_sub_fourth_moment_le hu.1.le hv.1.le
    have hD_int : Integrable (fun om ↦ wrapDiff ρ ε (gluedWienerPath om) uv)
        stdWienerInfinitePi :=
      Integrable.of_bound
        (hF_m.comp (measurable_id.prodMk
          (measurable_const : Measurable fun _ ↦ uv))).aestronglyMeasurable
        ((2 * R₀ + 4) * M_K / ε ^ 3) (.of_forall fun om ↦ by
          rw [Real.norm_of_nonneg (wrapDiff_nonneg _ _ _ _)]; exact hD_sup _ _)
    have hsq4 : (2 * Real.sqrt 2) ^ 4 = 64 := by
      rw [mul_pow]; have h4' : (4 : ℕ) = 2 * 2 := rfl
      rw [h4', pow_mul, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hpt : ∀ om, wrapDiff ρ ε (gluedWienerPath om) uv ≤
        ((2 * R₀ + 4) * M_K / ε ^ 3) * (64 *
          |gluedWienerProcess uv.1.toNNReal om -
            gluedWienerProcess uv.2.toNNReal om| ^ 4) := fun om ↦ by
      have h1 := (abs_torusPeriodizedKernel_sub_parabolicRescale_le hR₀ hM hsupp hbd hper_bd
        hε (uv.1 - uv.2) (Real.sqrt 2 * (gluedWienerProcess uv.1.toNNReal om -
          gluedWienerProcess uv.2.toNNReal om))).2
      dsimp only [wrapDiff]; simp only [gluedWienerPath_apply]
      refine h1.trans_eq ?_
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), ← mul_assoc, mul_pow, hsq4]
    refine (integral_mono hD_int ((h4_int.const_mul 64).const_mul _) hpt).trans ?_
    rw [integral_const_mul, integral_const_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (h4_bd.trans ?_) (mul_nonneg hC₁_nn (by norm_num))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hτ.le 2) (by positivity)

private lemma integral_wraparound_block_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    {R₀ M_K : ℝ} (hR₀ : 1 ≤ R₀) (hM : 0 ≤ M_K)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, (R₀ ≤ |τ| ∨ R₀ ≤ |y 0|) → mollCov ρ (τ, y) = 0)
    (hbd : ∀ z, |mollCov ρ z| ≤ M_K)
    (hper_bd : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ : ℝ, ∀ x : UnitAddTorus (Fin 1),
      (R₀ * ε ^ 2 ≤ |τ| → torusPeriodizedKernel 1 (mollCov ρ) ε (τ, x) = 0) ∧
      |torusPeriodizedKernel 1 (mollCov ρ) ε (τ, x)| ≤ (2 * R₀ + 3) * M_K / ε ^ 3)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (min 1 (1 / (4 * R₀))))
    (hper_c : Continuous (torusPeriodizedKernel 1 (mollCov ρ) ε))
    (hres_c : Continuous (parabolicRescale 1 (mollCov ρ) ε))
    (hD_c : ∀ γ : C(ℝ≥0, ℝ), Continuous (wrapDiff ρ ε γ))
    (hD_sup : ∀ γ uv, wrapDiff ρ ε γ uv ≤ (2 * R₀ + 4) * M_K / ε ^ 3) :
    ∫ om, ((1 / 2 : ℝ) * ∫ u in Ioc (0 : ℝ) (2 * (R₀ * ε ^ 2)),
        ∫ v in Ioc (0 : ℝ) (2 * (R₀ * ε ^ 2)), wrapDiff ρ ε (gluedWienerPath om) (u, v))
        ∂stdWienerInfinitePi ≤
      6144 * Real.exp (1 / 2) * R₀ ^ 4 * (2 * R₀ + 4) * M_K * ε ^ 5 := by
  have hε_pos : 0 < ε := hε.1
  let h : ℝ := R₀ * ε ^ 2
  let s : Set ℝ := Ioc (0 : ℝ) (2 * h)
  let ν2h : Measure (ℝ × ℝ) := (volume.restrict s).prod (volume.restrict s)
  have hν_eq : ν2h = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (s ×ˢ s) :=
    Measure.prod_restrict s s
  have hF_m : Measurable fun p : (ℕ → C(unitInterval, ℝ)) × (ℝ × ℝ) ↦
      wrapDiff ρ ε (gluedWienerPath p.1) p.2 :=
    (continuous_wrapDiff_joint hper_c hres_c).measurable.comp
      (measurable_gluedWienerPath.prodMap measurable_id)
  have hF_int : Integrable (fun p : (ℕ → C(unitInterval, ℝ)) × (ℝ × ℝ) ↦
      wrapDiff ρ ε (gluedWienerPath p.1) p.2) (stdWienerInfinitePi.prod ν2h) :=
    Integrable.of_bound hF_m.aestronglyMeasurable ((2 * R₀ + 4) * M_K / ε ^ 3)
      (.of_forall fun p ↦ by rw [Real.norm_of_nonneg (wrapDiff_nonneg _ _ _ _)]; exact hD_sup _ _)
  have hW₀_eq : ∀ om, (1 / 2 : ℝ) * ∫ u in s, ∫ v in s, wrapDiff ρ ε (gluedWienerPath om) (u, v) =
      (1 / 2 : ℝ) * ∫ uv, wrapDiff ρ ε (gluedWienerPath om) uv ∂ν2h := fun om ↦ by
    congr 1
    have hle : ν2h ≤ ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
        (Icc (0 : ℝ) (2 * h) ×ˢ Icc (0 : ℝ) (2 * h)) :=
      hν_eq ▸ Measure.restrict_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) le_rfl
    exact (integral_prod (wrapDiff ρ ε (gluedWienerPath om))
      (Integrable.mono_measure ((hD_c (gluedWienerPath om)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)) hle)).symm
  change ∫ om, ((1 / 2 : ℝ) * ∫ u in s, ∫ v in s, wrapDiff ρ ε (gluedWienerPath om) (u, v))
      ∂stdWienerInfinitePi ≤ _
  simp_rw [hW₀_eq]
  rw [integral_const_mul, ← integral_prod _ hF_int, integral_prod_symm _ hF_int]
  have hν_ae : ∀ᵐ uv ∂ν2h, uv ∈ s ×ˢ s :=
    hν_eq ▸ ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have houter : ∫ uv, (∫ om, wrapDiff ρ ε (gluedWienerPath om) uv ∂stdWienerInfinitePi) ∂ν2h ≤
      (2 * h) ^ 2 * (((2 * R₀ + 4) * M_K / ε ^ 3) * 64 * (48 * Real.exp (1 / 2) * h ^ 2)) := by
    refine (integral_mono_ae hF_int.integral_prod_right (integrable_const _)
      (hν_ae.mono fun uv huv ↦
        integral_wrapDiff_slice_le hR₀ hM hsupp hbd hper_bd hε hF_m hD_sup huv.1 huv.2)).trans_eq ?_
    rw [integral_const, smul_eq_mul, Measure.real_def]
    dsimp only [ν2h, s]
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  calc (1 / 2 : ℝ) * ∫ uv, (∫ om, wrapDiff ρ ε (gluedWienerPath om) uv ∂stdWienerInfinitePi) ∂ν2h
      ≤ (1 / 2 : ℝ) * ((2 * h) ^ 2 *
          (((2 * R₀ + 4) * M_K / ε ^ 3) * 64 * (48 * Real.exp (1 / 2) * h ^ 2))) :=
        mul_le_mul_of_nonneg_left houter (by positivity)
    _ = 6144 * Real.exp (1 / 2) * R₀ ^ 4 * (2 * R₀ + 4) * M_K * ε ^ 5 := by
        dsimp only [h]
        have hdiv : ((2 * R₀ + 4) * M_K / ε ^ 3) * (R₀ * ε ^ 2) ^ 4 =
            R₀ ^ 4 * (2 * R₀ + 4) * M_K * ε ^ 5 := by
          rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 3 hε_pos.ne')]; ring
        linear_combination (6144 * Real.exp (1 / 2)) * hdiv

/-- **Unified all-$\lambda$ torus-wraparound exponential moment bound**: for
$\varepsilon \in (0, \min(1, 1/(4 R_0))]$, $t \ge 0$, and $\lambda \ge 0$, the periodization
remainder $|Q_\varepsilon(t, B) - Q_\varepsilon^{\mathbb{R}}(t, B)|$ has exponential moments
bounded by $\exp(C_2 \lambda e^{C_1 \lambda \varepsilon} (t + R_0 \varepsilon^2) \varepsilon^3)$. -/
public theorem wraparound_exp_moment_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ)
    {R₀ M_K : ℝ} (hR₀ : 1 ≤ R₀) (hM : 0 ≤ M_K)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, (R₀ ≤ |τ| ∨ R₀ ≤ |y 0|) → mollCov ρ (τ, y) = 0)
    (hbd : ∀ z, |mollCov ρ z| ≤ M_K)
    (hper_bd : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ : ℝ, ∀ x : UnitAddTorus (Fin 1),
      (R₀ * ε ^ 2 ≤ |τ| → torusPeriodizedKernel 1 (mollCov ρ) ε (τ, x) = 0) ∧
      |torusPeriodizedKernel 1 (mollCov ρ) ε (τ, x)| ≤ (2 * R₀ + 3) * M_K / ε ^ 3)
    {ε t lam : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (min 1 (1 / (4 * R₀)))) (ht : 0 ≤ t) (hlam : 0 ≤ lam) :
    Integrable (fun om ↦ Real.exp (lam *
        |pathQuad ρ ε t (gluedWienerPath om) - pathQuadReal ρ ε t (gluedWienerPath om)|))
      stdWienerInfinitePi ∧
    ∫ om, Real.exp (lam *
        |pathQuad ρ ε t (gluedWienerPath om) - pathQuadReal ρ ε t (gluedWienerPath om)|)
        ∂stdWienerInfinitePi ≤
      Real.exp (6144 * Real.exp (1 / 2) * R₀ ^ 3 * (2 * R₀ + 4) * M_K * lam *
        Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * lam * ε) *
        (t + R₀ * ε ^ 2) * ε ^ 3) := by
  have hε_pos : 0 < ε := hε.1
  have hε1 : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε_pos, hε.2.trans (min_le_left _ _)⟩
  let h : ℝ := R₀ * ε ^ 2
  have hh_pos : 0 < h := by positivity
  let N : ℕ := Nat.floor (t / h) + 1
  have ht_le_Nh : t ≤ (N : ℝ) * h := by
    have hlt : t / h < (N : ℝ) := by
      have : t / h < (Nat.floor (t / h) : ℝ) + 1 := Nat.lt_floor_add_one _
      simpa [N] using this
    exact ((div_lt_iff₀ hh_pos).mp hlt).le
  have hNh_le : (N : ℝ) * h ≤ t + h := by
    have hfl : (Nat.floor (t / h) : ℝ) ≤ t / h := Nat.floor_le (by positivity)
    have hmul : (Nat.floor (t / h) : ℝ) * h ≤ t := (le_div_iff₀ hh_pos).mp hfl
    have hcast : (N : ℝ) = (Nat.floor (t / h) : ℝ) + 1 := by simp [N]
    rw [hcast]; linarith
  let D : C(ℝ≥0, ℝ) → ℝ × ℝ → ℝ := wrapDiff ρ ε
  have hper_c := continuous_torusPeriodizedKernel_of_continuous (mollCov_continuous hρ)
    (mollCov_hasCompactSupport hρ) ε
  have hres_c : Continuous (parabolicRescale 1 (mollCov ρ) ε) := by
    have heq : parabolicRescale 1 (mollCov ρ) ε =
        fun tx ↦ (ε ^ 3)⁻¹ * mollCov ρ (tx.1 / ε ^ 2, ε⁻¹ • tx.2) :=
      funext fun tx ↦ by simp [parabolicRescale_of_pos _ hε_pos]
    rw [heq]
    exact continuous_const.mul ((mollCov_continuous hρ).comp
      ((continuous_fst.div_const _).prodMk (continuous_snd.const_smul ε⁻¹)))
  have hD_c : ∀ γ : C(ℝ≥0, ℝ), Continuous (D γ) := fun γ ↦
    (continuous_wrapDiff_joint hper_c hres_c).comp (continuous_const.prodMk continuous_id)
  have hD_sup : ∀ γ uv, D γ uv ≤ (2 * R₀ + 4) * M_K / ε ^ 3 := fun γ uv ↦ by
    have h1 := (hper_bd ε hε1 (uv.1 - uv.2)
      (torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ uv.1.toNNReal - γ uv.2.toNNReal))).2
    have h2 : |parabolicRescale 1 (mollCov ρ) ε
        (uv.1 - uv.2, fun _ ↦ Real.sqrt 2 * (γ uv.1.toNNReal - γ uv.2.toNNReal))| ≤
        M_K / ε ^ 3 := by
      rw [parabolicRescale_of_pos _ hε_pos, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hε_pos 3))]
      calc (ε ^ 3)⁻¹ * |mollCov ρ _| ≤ (ε ^ 3)⁻¹ * M_K :=
            mul_le_mul_of_nonneg_left (hbd _) (by positivity)
        _ = M_K / ε ^ 3 := by ring
    dsimp only [D, wrapDiff]
    calc _ ≤ |torusPeriodizedKernel 1 (mollCov ρ) ε _| + |parabolicRescale 1 (mollCov ρ) ε _| :=
          abs_sub _ _
      _ ≤ (2 * R₀ + 3) * M_K / ε ^ 3 + M_K / ε ^ 3 := add_le_add h1 h2
      _ = (2 * R₀ + 4) * M_K / ε ^ 3 := by ring
  let W₀ : C(ℝ≥0, ℝ) → ℝ := fun γ ↦
    (1 / 2 : ℝ) * ∫ u in Ioc (0 : ℝ) (2 * h), ∫ v in Ioc (0 : ℝ) (2 * h), D γ (u, v)
  have hW₀_c : Continuous W₀ := by
    let C₀ : ℝ := (2 * R₀ + 4) * M_K / ε ^ 3
    refine continuous_const.mul (continuous_of_dominated (bound := fun _ ↦ (2 * h) * C₀)
      (fun γ ↦ (continuous_of_dominated (bound := fun _ ↦ C₀)
        (fun u ↦ ((hD_c γ).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun _ ↦ .of_forall fun _ ↦ by
          dsimp only [Function.comp_apply, id_eq]
          rw [Real.norm_of_nonneg (wrapDiff_nonneg _ _ _ _)]; exact hD_sup γ _)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (.of_forall fun _ ↦ (hD_c γ).comp
          (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
      (fun γ ↦ .of_forall fun u ↦ (norm_integral_le_integral_norm _).trans (by
        calc ∫ v in Ioc (0 : ℝ) (2 * h), ‖D γ (u, v)‖
            ≤ ∫ _ in Ioc (0 : ℝ) (2 * h), C₀ := setIntegral_mono_on
                ((hD_c γ).comp (continuous_const.prodMk continuous_id)).norm.integrableOn_Ioc
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                fun _ _ ↦ by rw [Real.norm_of_nonneg (wrapDiff_nonneg _ _ _ _)]; exact hD_sup γ _
          _ = (2 * h) * C₀ := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
                ENNReal.toReal_ofReal (by positivity)]))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (.of_forall fun u ↦ continuous_of_dominated (bound := fun _ ↦ C₀)
        (fun γ ↦ ((hD_c γ).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun γ ↦ .of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg (wrapDiff_nonneg _ _ _ _)]; exact hD_sup γ _)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (.of_forall fun v ↦ (continuous_wrapDiff_joint hper_c hres_c).comp
          (continuous_id.prodMk (continuous_const : Continuous fun _ ↦ (u, v))))))
  have hW₀_trunc : ∀ γ : C(ℝ≥0, ℝ), W₀ (truncPath (2 * h).toNNReal γ) = W₀ γ := fun γ ↦ by
    dsimp only [W₀]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
      setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    dsimp only [D, wrapDiff]; simp only [truncPath_apply]
    rw [min_eq_left (Real.toNNReal_le_toNNReal hu.2), min_eq_left (Real.toNNReal_le_toNNReal hv.2)]
  have hW₀_nn : ∀ γ, 0 ≤ W₀ γ := fun γ ↦
    mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ wrapDiff_nonneg _ _ _ _)
  have hW₀_bd : ∀ γ, W₀ γ ≤ 2 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * ε := fun γ ↦ by
    let C₀ : ℝ := (2 * R₀ + 4) * M_K / ε ^ 3
    have hinner : ∀ u, ∫ v in Ioc (0 : ℝ) (2 * h), D γ (u, v) ≤ (2 * h) * C₀ := fun u ↦ by
      calc ∫ v in Ioc (0 : ℝ) (2 * h), D γ (u, v)
          ≤ ∫ _ in Ioc (0 : ℝ) (2 * h), C₀ := setIntegral_mono_on
              ((hD_c γ).comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
              fun _ _ ↦ hD_sup γ _
        _ = (2 * h) * C₀ := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal (by positivity)]
    have houter : ∫ u in Ioc (0 : ℝ) (2 * h), ∫ v in Ioc (0 : ℝ) (2 * h), D γ (u, v) ≤
        (2 * h) * ((2 * h) * C₀) := by
      have hc_u : Continuous fun u ↦ ∫ v in Ioc (0 : ℝ) (2 * h), D γ (u, v) :=
        continuous_of_dominated (bound := fun _ ↦ C₀)
          (fun u ↦ ((hD_c γ).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (fun _ ↦ .of_forall fun _ ↦ by
            rw [Real.norm_of_nonneg (wrapDiff_nonneg _ _ _ _)]; exact hD_sup γ _)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (.of_forall fun _ ↦ (hD_c γ).comp (continuous_id.prodMk continuous_const))
      calc _ ≤ ∫ _ in Ioc (0 : ℝ) (2 * h), (2 * h) * C₀ := setIntegral_mono_on hc_u.integrableOn_Ioc
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u _ ↦ hinner u
        _ = (2 * h) * ((2 * h) * C₀) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal (by positivity)]
    calc W₀ γ ≤ (1 / 2 : ℝ) * ((2 * h) * ((2 * h) * C₀)) :=
          mul_le_mul_of_nonneg_left houter (by positivity)
      _ = 2 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * ε := by
          dsimp only [h, C₀]; field_simp [hε_pos.ne']
  -- Pointwise domination by the sum of shifted `W₀` blocks
  have hdiff_le_sum : ∀ γ : C(ℝ≥0, ℝ),
      |pathQuad ρ ε t γ - pathQuadReal ρ ε t γ| ≤
        ∑ j : Fin N, W₀ (truncPath (2 * h).toNNReal (shiftPath ((j : ℝ) * h).toNNReal γ)) :=
    fun γ ↦ by
      rw [pathQuad_apply, pathQuadReal_apply, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
      let Tmax : ℝ := ((N : ℝ) + 1) * h
      have hTmax_nn : 0 ≤ Tmax := by positivity
      let νT : Measure (ℝ × ℝ) :=
        (volume.restrict (Ioc (0 : ℝ) Tmax)).prod (volume.restrict (Ioc (0 : ℝ) Tmax))
      have hD_int_ν : Integrable (D γ) νT := by
        have hle : νT ≤ ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
            (Icc (0 : ℝ) Tmax ×ˢ Icc (0 : ℝ) Tmax) := by
          rw [← Measure.prod_restrict]
          exact Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
            (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        exact Integrable.mono_measure
          ((hD_c γ).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)) hle
      have hsub_le_D : |(∫ u in Ioc (0 : ℝ) t, ∫ v in Ioc (0 : ℝ) t,
            torusPeriodizedKernel 1 (mollCov ρ) ε
              (u - v, torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal))) -
          (∫ u in Ioc (0 : ℝ) t, ∫ v in Ioc (0 : ℝ) t,
            parabolicRescale 1 (mollCov ρ) ε
              (u - v, fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal)))| ≤
          ∫ u in Ioc (0 : ℝ) t, ∫ v in Ioc (0 : ℝ) t, D γ (u, v) := by
        let νt : Measure (ℝ × ℝ) :=
          (volume.restrict (Ioc (0 : ℝ) t)).prod (volume.restrict (Ioc (0 : ℝ) t))
        have hle_t : νt ≤ ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
            (Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) t) := by
          rw [← Measure.prod_restrict]
          exact Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
            (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        let f₁ : ℝ × ℝ → ℝ := fun uv ↦ torusPeriodizedKernel 1 (mollCov ρ) ε
          (uv.1 - uv.2, torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ uv.1.toNNReal - γ uv.2.toNNReal))
        let f₂ : ℝ × ℝ → ℝ := fun uv ↦ parabolicRescale 1 (mollCov ρ) ε
          (uv.1 - uv.2, fun _ ↦ Real.sqrt 2 * (γ uv.1.toNNReal - γ uv.2.toNNReal))
        have hf₁_c : Continuous f₁ := hper_c.comp ((continuous_fst.sub continuous_snd).prodMk
          ((isOpenQuotientMap_torusQuotient 1).continuous.comp (continuous_pi fun _ ↦
            continuous_const.mul
              ((γ.continuous.comp (continuous_real_toNNReal.comp continuous_fst)).sub
              (γ.continuous.comp (continuous_real_toNNReal.comp continuous_snd))))))
        have hf₂_c : Continuous f₂ := hres_c.comp ((continuous_fst.sub continuous_snd).prodMk
          (continuous_pi fun _ ↦ continuous_const.mul
            ((γ.continuous.comp (continuous_real_toNNReal.comp continuous_fst)).sub
              (γ.continuous.comp (continuous_real_toNNReal.comp continuous_snd)))))
        have hi₁ : Integrable f₁ νt := Integrable.mono_measure
          (hf₁_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)) hle_t
        have hi₂ : Integrable f₂ νt := Integrable.mono_measure
          (hf₂_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)) hle_t
        have hiD : Integrable (D γ) νt := Integrable.mono_measure
          ((hD_c γ).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)) hle_t
        rw [← integral_prod f₁ hi₁, ← integral_prod f₂ hi₂, ← integral_prod (D γ) hiD,
          ← integral_sub hi₁ hi₂, ← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
      let S_t : Set (ℝ × ℝ) := Ioc (0 : ℝ) t ×ˢ Ioc (0 : ℝ) t
      let S_j (j : Fin N) : Set (ℝ × ℝ) :=
        Ioc ((j : ℝ) * h) (((j : ℝ) + 2) * h) ×ˢ Ioc ((j : ℝ) * h) (((j : ℝ) + 2) * h)
      have hSt_eq : (∫ u in Ioc (0 : ℝ) t, ∫ v in Ioc (0 : ℝ) t, D γ (u, v)) =
          ∫ p, S_t.indicator (D γ) p ∂νT := by
        rw [integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
        have hres : νT.restrict S_t =
            (volume.restrict (Ioc (0 : ℝ) t)).prod (volume.restrict (Ioc (0 : ℝ) t)) := by
          dsimp only [νT, S_t]
          rw [← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_left.mpr (Ioc_subset_Ioc_right (by nlinarith [ht_le_Nh]))]
        rw [hres]
        have hiD : Integrable (D γ) ((volume.restrict (Ioc (0 : ℝ) t)).prod
            (volume.restrict (Ioc (0 : ℝ) t))) := by
          have hle : (volume.restrict (Ioc (0 : ℝ) t)).prod (volume.restrict (Ioc (0 : ℝ) t)) ≤
              ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
                (Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) t) := by
            rw [← Measure.prod_restrict]
            exact Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
              (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
          exact Integrable.mono_measure
            ((hD_c γ).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)) hle
        exact (integral_prod (D γ) hiD).symm
      have hSj_eq : ∀ j : Fin N,
          W₀ (truncPath (2 * h).toNNReal (shiftPath ((j : ℝ) * h).toNNReal γ)) =
          (1 / 2 : ℝ) * ∫ p, (S_j j).indicator (D γ) p ∂νT := fun j ↦ by
        rw [hW₀_trunc]
        dsimp only [W₀]; congr 1
        have hj_nn : 0 ≤ (j : ℝ) * h := by positivity
        have hj2 : ((j : ℝ) + 2) * h ≤ Tmax := by
          have hj1 : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.isLt
          dsimp only [Tmax]; nlinarith
        rw [integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
        have hres : νT.restrict (S_j j) =
            (volume.restrict (Ioc ((j : ℝ) * h) (((j : ℝ) + 2) * h))).prod
              (volume.restrict (Ioc ((j : ℝ) * h) (((j : ℝ) + 2) * h))) := by
          dsimp only [νT, S_j]
          rw [← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_left.mpr (Ioc_subset_Ioc hj_nn hj2)]
        rw [hres]
        have hiDj : Integrable (D γ) ((volume.restrict (Ioc ((j : ℝ) * h) (((j : ℝ) + 2) * h))).prod
            (volume.restrict (Ioc ((j : ℝ) * h) (((j : ℝ) + 2) * h)))) := by
          have hle : (volume.restrict (Ioc ((j : ℝ) * h) (((j : ℝ) + 2) * h))).prod
              (volume.restrict (Ioc ((j : ℝ) * h) (((j : ℝ) + 2) * h))) ≤
              ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
                (Icc ((j : ℝ) * h) (((j : ℝ) + 2) * h) ×ˢ
                  Icc ((j : ℝ) * h) (((j : ℝ) + 2) * h)) := by
            rw [← Measure.prod_restrict]
            exact Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
              (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
          exact Integrable.mono_measure
            ((hD_c γ).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)) hle
        rw [integral_prod (D γ) hiDj]
        have hshift_in : ∀ u ∈ Ioc (0 : ℝ) (2 * h),
            (∫ v in Ioc (0 : ℝ) (2 * h), D (shiftPath ((j : ℝ) * h).toNNReal γ) (u, v)) =
            ∫ v in Ioc ((j : ℝ) * h) (((j : ℝ) + 2) * h), D γ ((j : ℝ) * h + u, v) := fun u hu ↦ by
          rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * h),
            ← intervalIntegral.integral_of_le (by nlinarith : (j : ℝ) * h ≤ ((j : ℝ) + 2) * h)]
          have hch := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := 2 * h)
            (fun v ↦ D γ ((j : ℝ) * h + u, v)) ((j : ℝ) * h)
          have hadd : (j : ℝ) * h + 2 * h = ((j : ℝ) + 2) * h := by ring
          rw [add_zero, hadd] at hch
          rw [← hch]
          refine intervalIntegral.integral_congr fun v hv ↦ ?_
          rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * h)] at hv
          dsimp only [D, wrapDiff]; simp only [shiftPath_apply]
          have h1 : ((j : ℝ) * h + u).toNNReal = ((j : ℝ) * h).toNNReal + u.toNNReal :=
            Real.toNNReal_add hj_nn hu.1.le
          have h2 : ((j : ℝ) * h + v).toNNReal = ((j : ℝ) * h).toNNReal + v.toNNReal :=
            Real.toNNReal_add hj_nn hv.1
          have h3 : (j : ℝ) * h + u - ((j : ℝ) * h + v) = u - v := by ring
          rw [h1, h2, h3]
          have h4 : γ (((j : ℝ) * h).toNNReal + u.toNNReal) - γ ((j : ℝ) * h).toNNReal -
              (γ (((j : ℝ) * h).toNNReal + v.toNNReal) - γ ((j : ℝ) * h).toNNReal) =
              γ (((j : ℝ) * h).toNNReal + u.toNNReal) -
                γ (((j : ℝ) * h).toNNReal + v.toNNReal) := by ring
          rw [h4]
        rw [setIntegral_congr_fun measurableSet_Ioc hshift_in,
          ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * h),
          ← intervalIntegral.integral_of_le (by nlinarith : (j : ℝ) * h ≤ ((j : ℝ) + 2) * h)]
        have hch := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := 2 * h)
          (fun u ↦ ∫ v in Ioc ((j : ℝ) * h) (((j : ℝ) + 2) * h), D γ (u, v)) ((j : ℝ) * h)
        have hadd : (j : ℝ) * h + 2 * h = ((j : ℝ) + 2) * h := by ring
        rw [add_zero, hadd] at hch
        exact hch
      have hpt_ind : ∀ p : ℝ × ℝ, S_t.indicator (D γ) p ≤
          ∑ j : Fin N, (S_j j).indicator (D γ) p := fun p ↦ by
        by_cases hp : p ∈ S_t
        · rw [Set.indicator_of_mem hp]
          by_cases hbig : R₀ * ε ^ 2 ≤ |p.1 - p.2|
          · have hD0 : D γ p = 0 := by
              dsimp only [D, wrapDiff]
              rw [(abs_torusPeriodizedKernel_sub_parabolicRescale_le hR₀ hM hsupp hbd hper_bd
                hε (p.1 - p.2) _).1 hbig, abs_zero]
            rw [hD0]
            exact Finset.sum_nonneg fun j _ ↦
              Set.indicator_nonneg (fun _ _ ↦ wrapDiff_nonneg _ _ _ _) p
          · push Not at hbig
            let m : ℝ := min p.1 p.2
            have hm_pos : 0 < m := lt_min hp.1.1 hp.2.1
            have hm_le : m ≤ (N : ℝ) * h := (min_le_left _ _).trans (hp.1.2.trans ht_le_Nh)
            let k : ℕ := Nat.ceil (m / h)
            have hk_ge1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr
              (Nat.ceil_pos.mpr (div_pos hm_pos hh_pos)).ne'
            have hk_leN : k ≤ N := Nat.ceil_le.mpr ((div_le_iff₀ hh_pos).mpr hm_le)
            let j : Fin N := ⟨k - 1, by omega⟩
            have hj_cast : (j : ℝ) = (k : ℝ) - 1 := by
              simp only [j, Nat.cast_sub hk_ge1, Nat.cast_one]
            have hlt_m : (j : ℝ) * h < m := by
              have h1 : (k : ℝ) - 1 < m / h := by
                have := Nat.ceil_lt_add_one (div_nonneg hm_pos.le hh_pos.le)
                dsimp only [k]; linarith
              rw [hj_cast]
              exact (lt_div_iff₀ hh_pos).mp h1
            have hm_le_j1 : m ≤ ((j : ℝ) + 1) * h := by
              have h1 : m / h ≤ (k : ℝ) := Nat.le_ceil _
              have h2 : (j : ℝ) + 1 = (k : ℝ) := by linarith
              rw [h2]; exact (div_le_iff₀ hh_pos).mp h1
            have hp_in : p ∈ S_j j := by
              have hu1 : (j : ℝ) * h < p.1 := hlt_m.trans_le (min_le_left _ _)
              have hv1 : (j : ℝ) * h < p.2 := hlt_m.trans_le (min_le_right _ _)
              have hmax_lt : max p.1 p.2 < m + h := by
                rcases le_total p.1 p.2 with h12 | h21
                · rw [max_eq_right h12]; dsimp only [m]; rw [min_eq_left h12]
                  rw [abs_of_nonpos (sub_nonpos.mpr h12), neg_sub] at hbig; linarith
                · rw [max_eq_left h21]; dsimp only [m]; rw [min_eq_right h21]
                  rw [abs_of_nonneg (sub_nonneg.mpr h21)] at hbig; linarith
              have hu2 : p.1 ≤ ((j : ℝ) + 2) * h := by
                have := (le_max_left p.1 p.2).trans_lt hmax_lt; linarith
              have hv2 : p.2 ≤ ((j : ℝ) + 2) * h := by
                have := (le_max_right p.1 p.2).trans_lt hmax_lt; linarith
              exact ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
            have hterm : D γ p = (S_j j).indicator (D γ) p := (Set.indicator_of_mem hp_in _).symm
            rw [hterm]
            exact Finset.single_le_sum (f := fun i : Fin N ↦ (S_j i).indicator (D γ) p)
              (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ wrapDiff_nonneg _ _ _ _) p)
              (Finset.mem_univ j)
        · rw [Set.indicator_of_notMem hp]
          exact Finset.sum_nonneg fun j _ ↦
            Set.indicator_nonneg (fun _ _ ↦ wrapDiff_nonneg _ _ _ _) p
      refine (mul_le_mul_of_nonneg_left hsub_le_D (by positivity)).trans ?_
      simp_rw [hSj_eq]
      rw [← Finset.mul_sum, hSt_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← integral_finsetSum _ fun j _ ↦ hD_int_ν.indicator
        (measurableSet_Ioc.prod measurableSet_Ioc)]
      exact integral_mono (hD_int_ν.indicator (measurableSet_Ioc.prod measurableSet_Ioc))
        (integrable_finsetSum _ fun j _ ↦ hD_int_ν.indicator
          (measurableSet_Ioc.prod measurableSet_Ioc)) hpt_ind
  -- Expectation bound on single block `W₀`
  have hEW₀_le : ∫ om, W₀ (gluedWienerPath om) ∂stdWienerInfinitePi ≤
      6144 * Real.exp (1 / 2) * R₀ ^ 4 * (2 * R₀ + 4) * M_K * ε ^ 5 :=
    integral_wraparound_block_le hR₀ hM hsupp hbd hper_bd hε hper_c hres_c hD_c hD_sup
  -- Apply even/odd block MGF lemma to `G = lam * W₀`
  let Cw : ℝ := 2 * R₀ ^ 2 * (2 * R₀ + 4) * M_K
  let M₀ : ℝ := 6144 * Real.exp (1 / 2) * R₀ ^ 4 * (2 * R₀ + 4) * M_K * lam *
    Real.exp (2 * Cw * lam * ε) * ε ^ 5
  let G : C(ℝ≥0, ℝ) → ℝ := fun γ ↦ lam * W₀ γ
  have hG_m : Measurable G := measurable_const.mul hW₀_c.measurable
  have hG_int : Integrable (fun om ↦
      Real.exp (2 * G (truncPath (2 * h).toNNReal (gluedWienerPath om))))
      stdWienerInfinitePi := by
    refine Integrable.of_bound
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        (hG_m.comp ((measurable_truncPath _).comp
          measurable_gluedWienerPath)))).aestronglyMeasurable
      (Real.exp (2 * Cw * lam * ε)) (.of_forall fun om ↦ by
        dsimp only [G]; rw [Real.norm_of_nonneg (Real.exp_nonneg _), hW₀_trunc]
        refine Real.exp_le_exp.mpr ?_
        have h1 := hW₀_bd (gluedWienerPath om)
        have h2 : 2 * (lam * W₀ (gluedWienerPath om)) ≤ 2 * (lam * (Cw * ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hlam) zero_le_two
        linarith)
  have hG_bd : ∫ om, Real.exp (2 * G (truncPath (2 * h).toNNReal (gluedWienerPath om)))
      ∂stdWienerInfinitePi ≤ Real.exp (2 * M₀) := by
    simp_rw [G, hW₀_trunc]
    have hpt : ∀ om, Real.exp (2 * (lam * W₀ (gluedWienerPath om))) ≤
        1 + (2 * lam * Real.exp (2 * Cw * lam * ε)) * W₀ (gluedWienerPath om) := fun om ↦ by
      have hx0 : 0 ≤ 2 * (lam * W₀ (gluedWienerPath om)) :=
        mul_nonneg zero_le_two (mul_nonneg hlam (hW₀_nn _))
      have hxM : 2 * (lam * W₀ (gluedWienerPath om)) ≤ 2 * Cw * lam * ε := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hW₀_bd (gluedWienerPath om))
          hlam) zero_le_two
        linarith
      have h1 := exp_sub_one_le_mul_exp hx0 hxM
      linarith
    have hW₀_int : Integrable (fun om ↦ W₀ (gluedWienerPath om)) stdWienerInfinitePi :=
      Integrable.of_bound (hW₀_c.measurable.comp measurable_gluedWienerPath).aestronglyMeasurable
        (Cw * ε) (.of_forall fun om ↦ by
          rw [Real.norm_of_nonneg (hW₀_nn _)]; exact hW₀_bd _)
    have hint_lin : Integrable (fun om ↦
        1 + (2 * lam * Real.exp (2 * Cw * lam * ε)) * W₀ (gluedWienerPath om))
        stdWienerInfinitePi :=
      (integrable_const 1).add (hW₀_int.const_mul _)
    refine (integral_mono (by simpa [G, hW₀_trunc] using hG_int) hint_lin hpt).trans ?_
    rw [integral_add (integrable_const 1) (hW₀_int.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul]
    have hlin : 1 + 2 * lam * Real.exp (2 * Cw * lam * ε) *
        ∫ om, W₀ (gluedWienerPath om) ∂stdWienerInfinitePi ≤ 1 + 2 * M₀ := by
      have := mul_le_mul_of_nonneg_left hEW₀_le (by positivity : 0 ≤ 2 * lam *
        Real.exp (2 * Cw * lam * ε))
      have heq : 2 * lam * Real.exp (2 * Cw * lam * ε) *
          (6144 * Real.exp (1 / 2) * R₀ ^ 4 * (2 * R₀ + 4) * M_K * ε ^ 5) = 2 * M₀ := by
        dsimp only [M₀]; ring
      linarith
    exact hlin.trans (by linarith [Real.add_one_le_exp (2 * M₀)])
  obtain ⟨hblk_int, hblk_bd⟩ :=
    integral_exp_sum_shift_blocks_le (N := N) hh_pos.le hG_m hG_int hG_bd
  have hmeas_lhs : Measurable fun om ↦ Real.exp (lam *
      |pathQuad ρ ε t (gluedWienerPath om) - pathQuadReal ρ ε t (gluedWienerPath om)|) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul
      ((((continuous_pathQuad hρ ε ht).sub
        (continuous_pathQuadReal hρ hε_pos ht)).abs).measurable.comp
        measurable_gluedWienerPath))
  have hdom : ∀ om, Real.exp (lam *
      |pathQuad ρ ε t (gluedWienerPath om) - pathQuadReal ρ ε t (gluedWienerPath om)|) ≤
      Real.exp (∑ j : Fin N,
        G (truncPath (2 * h).toNNReal (shiftPath ((j : ℝ) * h).toNNReal (gluedWienerPath om)))) :=
    fun om ↦ Real.exp_le_exp.mpr (by
      dsimp only [G]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hdiff_le_sum (gluedWienerPath om)) hlam)
  have hint_lhs : Integrable (fun om ↦ Real.exp (lam *
      |pathQuad ρ ε t (gluedWienerPath om) - pathQuadReal ρ ε t (gluedWienerPath om)|))
      stdWienerInfinitePi :=
    hblk_int.mono' hmeas_lhs.aestronglyMeasurable (.of_forall fun om ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hdom om)
  refine ⟨hint_lhs, (integral_mono hint_lhs hblk_int hdom).trans (hblk_bd.trans ?_)⟩
  refine Real.exp_le_exp.mpr ?_
  have hN_le : (N : ℝ) ≤ (t + R₀ * ε ^ 2) / (R₀ * ε ^ 2) := (le_div_iff₀ hh_pos).mpr hNh_le
  have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  calc (N : ℝ) * M₀ ≤ ((t + R₀ * ε ^ 2) / (R₀ * ε ^ 2)) * M₀ :=
        mul_le_mul_of_nonneg_right hN_le hM₀_nn
    _ = 6144 * Real.exp (1 / 2) * R₀ ^ 3 * (2 * R₀ + 4) * M_K * lam *
        Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * lam * ε) *
        (t + R₀ * ε ^ 2) * ε ^ 3 := by
        dsimp only [M₀, Cw]
        have hce : 2 * (2 * R₀ ^ 2 * (2 * R₀ + 4) * M_K) * lam * ε =
            4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * lam * ε := by ring
        rw [hce]
        have hRne : R₀ ≠ 0 := by linarith
        have hdiv : (t + R₀ * ε ^ 2) / (R₀ * ε ^ 2) * (R₀ ^ 4 * ε ^ 5) =
            R₀ ^ 3 * (t + R₀ * ε ^ 2) * ε ^ 3 := by
          rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hRne (pow_ne_zero 2 hε_pos.ne'))]; ring
        linear_combination
          (6144 * Real.exp (1 / 2) * (2 * R₀ + 4) * M_K * lam *
            Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * lam * ε)) * hdiv

end WraparoundBound

section UniformMomentsAndSmallInterval

public lemma pathQuadReal_sub_counterterm_eq {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (γ : C(ℝ≥0, ℝ)) :
    pathQuadReal ρ ε t γ - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t =
      (pathQuadReal ρ ε t γ -
        ε * ∫ s in Ioc (0 : ℝ) (t / ε ^ 2), kpzZ ρ s (scalePath (ε ^ 2).toNNReal γ)) +
      (ε * ∫ s in Ioc (0 : ℝ) (t / ε ^ 2),
        (kpzZ ρ s (scalePath (ε ^ 2).toNNReal γ) - kpzC0 ρ)) -
      kpzC1 ρ * t := by
  have hct : kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε = kpzC0 ρ * ε⁻¹ + kpzC1 ρ := rfl
  have hint_z : IntegrableOn (fun s ↦ kpzZ ρ s (scalePath (ε ^ 2).toNNReal γ))
      (Ioc (0 : ℝ) (t / ε ^ 2)) volume :=
    (continuous_kpzZ_time hρ (scalePath (ε ^ 2).toNNReal γ)).integrableOn_Ioc
  rw [integral_sub hint_z (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
    setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (div_nonneg ht (sq_nonneg ε)), hct]
  field_simp [hε.ne']; ring

private lemma abs_pathQuad_le_det {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ)
    {R₀ M_K : ℝ} (hR₀ : 1 ≤ R₀) (hM : 0 ≤ M_K)
    (hper_bd : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ : ℝ, ∀ x : UnitAddTorus (Fin 1),
      (R₀ * ε ^ 2 ≤ |τ| → torusPeriodizedKernel 1 (mollCov ρ) ε (τ, x) = 0) ∧
      |torusPeriodizedKernel 1 (mollCov ρ) ε (τ, x)| ≤ (2 * R₀ + 3) * M_K / ε ^ 3)
    {ε t : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (ht : 0 ≤ t) (γ : C(ℝ≥0, ℝ)) :
    |pathQuad ρ ε t γ| ≤ (1 / 2 : ℝ) * t ^ 2 * ((2 * R₀ + 3) * M_K / ε ^ 3) := by
  have hper_c := continuous_torusPeriodizedKernel_of_continuous (mollCov_continuous hρ)
    (mollCov_hasCompactSupport hρ) ε
  let C : ℝ := (2 * R₀ + 3) * M_K / ε ^ 3
  have hC_nn : 0 ≤ C := by dsimp only [C]; have := hε.1; positivity
  rw [pathQuad_apply, abs_mul, abs_of_pos (by positivity), mul_assoc (1 / 2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hin : ∀ u : ℝ, ‖∫ v in Ioc (0 : ℝ) t, torusPeriodizedKernel 1 (mollCov ρ) ε
      (u - v, torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal))‖ ≤ t * C :=
    fun u ↦ (norm_integral_le_integral_norm _).trans (by
      calc ∫ v in Ioc (0 : ℝ) t, ‖torusPeriodizedKernel 1 (mollCov ρ) ε
              (u - v, torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal))‖
          ≤ ∫ _ in Ioc (0 : ℝ) t, C := setIntegral_mono_on
              ((hper_c.comp ((continuous_const.sub continuous_id).prodMk
                ((isOpenQuotientMap_torusQuotient 1).continuous.comp (continuous_pi fun _ ↦
                  continuous_const.mul (continuous_const.sub
                    (γ.continuous.comp continuous_real_toNNReal)))))).norm.integrableOn_Ioc)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
              fun v _ ↦ (Real.norm_eq_abs _).trans_le (hper_bd ε hε (u - v) _).2
        _ = t * C := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal ht])
  have hc_u : Continuous fun u : ℝ ↦ ∫ v in Ioc (0 : ℝ) t, torusPeriodizedKernel 1 (mollCov ρ) ε
      (u - v, torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal)) :=
    continuous_of_dominated (bound := fun _ ↦ C)
      (fun u ↦ (hper_c.comp ((continuous_const.sub continuous_id).prodMk
        ((isOpenQuotientMap_torusQuotient 1).continuous.comp (continuous_pi fun _ ↦
          continuous_const.mul (continuous_const.sub
            (γ.continuous.comp continuous_real_toNNReal)))))).aestronglyMeasurable)
      (fun u ↦ .of_forall fun v ↦ (Real.norm_eq_abs _).trans_le (hper_bd ε hε (u - v) _).2)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (.of_forall fun v ↦ hper_c.comp ((continuous_id.sub continuous_const).prodMk
        ((isOpenQuotientMap_torusQuotient 1).continuous.comp (continuous_pi fun _ ↦
          continuous_const.mul ((γ.continuous.comp continuous_real_toNNReal).sub
            continuous_const)))))
  calc ∫ u in Ioc (0 : ℝ) t, ‖∫ v in Ioc (0 : ℝ) t, torusPeriodizedKernel 1 (mollCov ρ) ε
          (u - v, torusQuotient 1 fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal))‖
      ≤ ∫ _ in Ioc (0 : ℝ) t, t * C := setIntegral_mono_on hc_u.norm.integrableOn_Ioc
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u _ ↦ hin u
    _ = t ^ 2 * C := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal ht, ← mul_assoc, sq]

private lemma abs_pathQuadReal_le_det {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ)
    {M_K : ℝ} (_hM : 0 ≤ M_K) (hbd : ∀ z, |mollCov ρ z| ≤ M_K)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (γ : C(ℝ≥0, ℝ)) :
    |pathQuadReal ρ ε t γ| ≤ (1 / 2 : ℝ) * t ^ 2 * (M_K / ε ^ 3) := by
  have hres_c : Continuous (parabolicRescale 1 (mollCov ρ) ε) := by
    have heq : parabolicRescale 1 (mollCov ρ) ε =
        fun tx ↦ (ε ^ 3)⁻¹ * mollCov ρ (tx.1 / ε ^ 2, ε⁻¹ • tx.2) :=
      funext fun tx ↦ by simp [parabolicRescale_of_pos _ hε]
    rw [heq]
    exact continuous_const.mul ((mollCov_continuous hρ).comp
      ((continuous_fst.div_const _).prodMk (continuous_snd.const_smul ε⁻¹)))
  have hres_bd : ∀ z, ‖parabolicRescale 1 (mollCov ρ) ε z‖ ≤ M_K / ε ^ 3 := fun z ↦ by
    rw [parabolicRescale_of_pos _ hε, norm_mul, Real.norm_of_nonneg (by positivity),
      Real.norm_eq_abs]
    have h3 : (1 + 2 : ℕ) = 3 := rfl
    rw [h3, div_eq_inv_mul M_K]
    exact mul_le_mul_of_nonneg_left (hbd _) (by positivity)
  rw [pathQuadReal_apply, abs_mul, abs_of_pos (by positivity), mul_assoc (1 / 2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hin : ∀ u : ℝ, ‖∫ v in Ioc (0 : ℝ) t, parabolicRescale 1 (mollCov ρ) ε
      (u - v, fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal))‖ ≤ t * (M_K / ε ^ 3) :=
    fun u ↦ (norm_integral_le_integral_norm _).trans (by
      calc ∫ v in Ioc (0 : ℝ) t, ‖parabolicRescale 1 (mollCov ρ) ε
              (u - v, fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal))‖
          ≤ ∫ _ in Ioc (0 : ℝ) t, M_K / ε ^ 3 := setIntegral_mono_on
              ((hres_c.comp ((continuous_const.sub continuous_id).prodMk (continuous_pi fun _ ↦
                continuous_const.mul (continuous_const.sub
                  (γ.continuous.comp continuous_real_toNNReal))))).norm.integrableOn_Ioc)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
              fun _ _ ↦ hres_bd _
        _ = t * (M_K / ε ^ 3) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal ht])
  have hc_u : Continuous fun u : ℝ ↦ ∫ v in Ioc (0 : ℝ) t, parabolicRescale 1 (mollCov ρ) ε
      (u - v, fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal)) :=
    continuous_of_dominated (bound := fun _ ↦ M_K / ε ^ 3)
      (fun u ↦ (hres_c.comp ((continuous_const.sub continuous_id).prodMk (continuous_pi fun _ ↦
        continuous_const.mul (continuous_const.sub
          (γ.continuous.comp continuous_real_toNNReal))))).aestronglyMeasurable)
      (fun _ ↦ .of_forall fun _ ↦ hres_bd _)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (.of_forall fun _ ↦ hres_c.comp ((continuous_id.sub continuous_const).prodMk
        (continuous_pi fun _ ↦ continuous_const.mul
          ((γ.continuous.comp continuous_real_toNNReal).sub continuous_const))))
  calc ∫ u in Ioc (0 : ℝ) t, ‖∫ v in Ioc (0 : ℝ) t, parabolicRescale 1 (mollCov ρ) ε
          (u - v, fun _ ↦ Real.sqrt 2 * (γ u.toNNReal - γ v.toNNReal))‖
      ≤ ∫ _ in Ioc (0 : ℝ) t, t * (M_K / ε ^ 3) := setIntegral_mono_on hc_u.norm.integrableOn_Ioc
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u _ ↦ hin u
    _ = t ^ 2 * (M_K / ε ^ 3) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal ht, ← mul_assoc, sq]

private lemma exp_abs_renormLog_real_bound {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ)
    {R₀ M_K : ℝ} (hR₀ : 1 ≤ R₀) (hM : 0 ≤ M_K)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| → mollCov ρ (τ, y) = 0)
    (hbd : ∀ z, |mollCov ρ z| ≤ M_K) {ε t lam : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (hlam : 0 ≤ lam) :
    Integrable (fun om ↦ Real.exp (lam *
        |pathQuadReal ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|))
      stdWienerInfinitePi ∧
    ∫ om, Real.exp (lam *
        |pathQuadReal ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|)
        ∂stdWienerInfinitePi ≤
      2 * Real.exp (lam * (ε * min (t / ε ^ 2) R₀ * (R₀ * M_K) + |kpzC1 ρ| * t) +
        8 * R₀ ^ 3 * M_K ^ 2 * lam ^ 2 * t) := by
  let E_cent (om : ℕ → C(unitInterval, ℝ)) : ℝ :=
    ε * ∫ s in Ioc (0 : ℝ) (t / ε ^ 2),
      (kpzZ ρ s (scalePath (ε ^ 2).toNNReal (gluedWienerPath om)) - kpzC0 ρ)
  let B₀ : ℝ := ε * min (t / ε ^ 2) R₀ * (R₀ * M_K) + |kpzC1 ρ| * t
  have hdom : ∀ om, Real.exp (lam *
      |pathQuadReal ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|) ≤
      Real.exp (lam * B₀) * (Real.exp (lam * E_cent om) + Real.exp ((-lam) * E_cent om)) :=
    fun om ↦ by
      have hsp := pathQuadReal_sub_counterterm_eq hρ hε ht (gluedWienerPath om)
      have hbdry := abs_pathQuadReal_sub_scaled_kpzZ_le hρ (by linarith) hM hsupp hbd hε ht
        (gluedWienerPath om)
      have htri : |pathQuadReal ρ ε t (gluedWienerPath om) -
            kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t| ≤ B₀ + |E_cent om| := by
        rw [hsp]
        have h1 := abs_sub ((pathQuadReal ρ ε t (gluedWienerPath om) -
          ε * ∫ s in Ioc (0 : ℝ) (t / ε ^ 2),
            kpzZ ρ s (scalePath (ε ^ 2).toNNReal (gluedWienerPath om))) + E_cent om)
          (kpzC1 ρ * t)
        have h2 := abs_add_le (pathQuadReal ρ ε t (gluedWienerPath om) -
          ε * ∫ s in Ioc (0 : ℝ) (t / ε ^ 2),
            kpzZ ρ s (scalePath (ε ^ 2).toNNReal (gluedWienerPath om))) (E_cent om)
        rw [abs_mul, abs_of_nonneg ht] at h1
        dsimp only [B₀]; linarith
      calc Real.exp (lam *
              |pathQuadReal ρ ε t (gluedWienerPath om) -
                kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|)
          ≤ Real.exp (lam * (B₀ + |E_cent om|)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htri hlam)
        _ = Real.exp (lam * B₀) * Real.exp (lam * |E_cent om|) := by rw [mul_add, Real.exp_add]
        _ ≤ Real.exp (lam * B₀) * (Real.exp (lam * E_cent om) + Real.exp ((-lam) * E_cent om)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
            rcases le_total 0 (E_cent om) with hx | hx
            · rw [abs_of_nonneg hx]; linarith [Real.exp_pos ((-lam) * E_cent om)]
            · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos (lam * E_cent om)]
  obtain ⟨hip, hbp⟩ := integral_exp_scaled_kpzZ_sub_c0_le hρ hR₀ hM hsupp hbd hε ht lam
  obtain ⟨hin, hbn⟩ := integral_exp_scaled_kpzZ_sub_c0_le hρ hR₀ hM hsupp hbd hε ht (-lam)
  have hmeas : Measurable fun om ↦ Real.exp (lam *
      |pathQuadReal ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul
      (((continuous_pathQuadReal hρ hε ht).sub continuous_const).abs.measurable.comp
        measurable_gluedWienerPath))
  have hint_rhs : Integrable (fun om ↦
      Real.exp (lam * B₀) * (Real.exp (lam * E_cent om) + Real.exp ((-lam) * E_cent om)))
      stdWienerInfinitePi := (hip.add hin).const_mul _
  have hint_lhs : Integrable (fun om ↦ Real.exp (lam *
      |pathQuadReal ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|))
      stdWienerInfinitePi :=
    hint_rhs.mono' hmeas.aestronglyMeasurable (.of_forall fun om ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hdom om)
  refine ⟨hint_lhs, (integral_mono hint_lhs hint_rhs hdom).trans ?_⟩
  rw [integral_const_mul, integral_add hip hin]
  rw [neg_sq] at hbn
  calc Real.exp (lam * B₀) * ((∫ om, Real.exp (lam * E_cent om) ∂stdWienerInfinitePi) +
          (∫ om, Real.exp ((-lam) * E_cent om) ∂stdWienerInfinitePi))
      ≤ Real.exp (lam * B₀) * (Real.exp (8 * R₀ ^ 3 * M_K ^ 2 * lam ^ 2 * t) +
          Real.exp (8 * R₀ ^ 3 * M_K ^ 2 * lam ^ 2 * t)) :=
        mul_le_mul_of_nonneg_left (add_le_add hbp hbn) (Real.exp_nonneg _)
    _ = 2 * Real.exp (lam * B₀ + 8 * R₀ ^ 3 * M_K ^ 2 * lam ^ 2 * t) := by
        rw [Real.exp_add]; ring

/-- **Uniform exponential moment bound** for the renormalized exponents
$|Q_\varepsilon(t, B) - c_\varepsilon t|$ and $|Q_\varepsilon^{\mathbb{R}}(t, B) - c_\varepsilon t|$
over all $\varepsilon \in (0, 1]$ and $t \in [0, T]$. -/
public theorem exists_uniform_exp_abs_renormLog {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {T p : ℝ} (hT : 0 ≤ T) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
      Integrable (fun om ↦ Real.exp (p *
        |pathQuad ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|))
        stdWienerInfinitePi ∧
      (∫ om, Real.exp (p *
        |pathQuad ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|)
        ∂stdWienerInfinitePi ≤ C) ∧
      Integrable (fun om ↦ Real.exp (p *
        |pathQuadReal ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|))
        stdWienerInfinitePi ∧
      (∫ om, Real.exp (p *
        |pathQuadReal ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|)
        ∂stdWienerInfinitePi ≤ C) := by
  obtain ⟨R₀, M_K, hR₀, hM, hsupp, hbd, hper_bd⟩ := exists_mollCov_support_bound hρ
  let ε₀ : ℝ := min 1 (1 / (4 * R₀))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  let C_det : ℝ := Real.exp (p * ((1 / 2 : ℝ) * T ^ 2 * ((2 * R₀ + 3) * M_K / ε₀ ^ 3) +
    (|kpzC0 ρ| / ε₀ + |kpzC1 ρ|) * T))
  let C_real2 : ℝ := 2 * Real.exp ((2 * p) * (R₀ ^ 2 * M_K + |kpzC1 ρ| * T) +
    8 * R₀ ^ 3 * M_K ^ 2 * (2 * p) ^ 2 * T)
  let C_wrap2 : ℝ := Real.exp (6144 * Real.exp (1 / 2) * R₀ ^ 3 * (2 * R₀ + 4) * M_K * (2 * p) *
    Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * (2 * p)) * (T + R₀))
  let C : ℝ := max C_det (max C_real2 C_wrap2)
  refine ⟨C, le_trans (Real.exp_nonneg _) (le_max_left _ _), fun ε hε t ht ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hct : kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε = kpzC0 ρ * ε⁻¹ + kpzC1 ρ := rfl
  obtain ⟨hireal, hbreal⟩ := exp_abs_renormLog_real_bound hρ hR₀ hM
    (fun τ y h ↦ (hsupp τ y (Or.inl h)).2) hbd hε_pos ht.1 hp
  have hbreal_C : ∫ om, Real.exp (p *
      |pathQuadReal ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|)
      ∂stdWienerInfinitePi ≤ C := by
    refine hbreal.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two).trans
      ((le_max_left C_real2 C_wrap2).trans (le_max_right _ _)))
    have hmin : ε * min (t / ε ^ 2) R₀ * (R₀ * M_K) ≤ R₀ ^ 2 * M_K := by
      calc ε * min (t / ε ^ 2) R₀ * (R₀ * M_K)
          ≤ 1 * R₀ * (R₀ * M_K) := mul_le_mul_of_nonneg_right
            (mul_le_mul hε.2 (min_le_right _ _) (le_min (div_nonneg ht.1 (sq_nonneg ε))
              (by linarith)) zero_le_one) (by positivity)
        _ = R₀ ^ 2 * M_K := by ring
    have h1 : p * (ε * min (t / ε ^ 2) R₀ * (R₀ * M_K) + |kpzC1 ρ| * t) ≤
        (2 * p) * (R₀ ^ 2 * M_K + |kpzC1 ρ| * T) := by
      have htT : |kpzC1 ρ| * t ≤ |kpzC1 ρ| * T := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
      have hp2 : p ≤ 2 * p := by linarith
      have hmin_nn : 0 ≤ ε * min (t / ε ^ 2) R₀ * (R₀ * M_K) :=
        mul_nonneg (mul_nonneg hε_pos.le (le_min (div_nonneg ht.1 (sq_nonneg ε)) (by linarith)))
          (by positivity)
      exact mul_le_mul hp2 (add_le_add hmin htT)
        (add_nonneg hmin_nn (mul_nonneg (abs_nonneg _) ht.1)) (by positivity)
    have h2 : 8 * R₀ ^ 3 * M_K ^ 2 * p ^ 2 * t ≤ 8 * R₀ ^ 3 * M_K ^ 2 * (2 * p) ^ 2 * T := by
      have hp2 : p ^ 2 ≤ (2 * p) ^ 2 := by nlinarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp2 (by positivity)) ht.2 ht.1 (by positivity)
    linarith
  by_cases hε_sm : ε ≤ ε₀
  · obtain ⟨hireal2, hbreal2⟩ := exp_abs_renormLog_real_bound hρ hR₀ hM
      (fun τ y h ↦ (hsupp τ y (Or.inl h)).2) hbd hε_pos ht.1 (by positivity : 0 ≤ 2 * p)
    obtain ⟨hiwrap2, hbwrap2⟩ := wraparound_exp_moment_le hρ hR₀ hM
      (fun τ y h ↦ (hsupp τ y h).2) hbd hper_bd ⟨hε_pos, hε_sm⟩ ht.1 (by positivity : 0 ≤ 2 * p)
    have hdom : ∀ om, Real.exp (p *
        |pathQuad ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|) ≤
        (1 / 2 : ℝ) * (Real.exp ((2 * p) *
          |pathQuad ρ ε t (gluedWienerPath om) - pathQuadReal ρ ε t (gluedWienerPath om)|) +
          Real.exp ((2 * p) *
            |pathQuadReal ρ ε t (gluedWienerPath om) -
              kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|)) := fun om ↦ by
      have htri : |pathQuad ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t| ≤
          |pathQuad ρ ε t (gluedWienerPath om) - pathQuadReal ρ ε t (gluedWienerPath om)| +
          |pathQuadReal ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t| := by
        simpa using abs_sub_le (pathQuad ρ ε t (gluedWienerPath om))
          (pathQuadReal ρ ε t (gluedWienerPath om)) (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t)
      let u := Real.exp (p *
        |pathQuad ρ ε t (gluedWienerPath om) - pathQuadReal ρ ε t (gluedWienerPath om)|)
      let v := Real.exp (p *
        |pathQuadReal ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|)
      have hu2 : u ^ 2 = Real.exp ((2 * p) *
          |pathQuad ρ ε t (gluedWienerPath om) - pathQuadReal ρ ε t (gluedWienerPath om)|) := by
        dsimp only [u]; rw [sq, ← Real.exp_add]; congr 1; ring
      have hv2 : v ^ 2 = Real.exp ((2 * p) *
          |pathQuadReal ρ ε t (gluedWienerPath om) -
            kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|) := by
        dsimp only [v]; rw [sq, ← Real.exp_add]; congr 1; ring
      calc Real.exp (p * |pathQuad ρ ε t (gluedWienerPath om) -
              kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|)
          ≤ u * v := by
            dsimp only [u, v]; rw [← Real.exp_add, ← mul_add]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htri hp)
        _ ≤ (1 / 2 : ℝ) * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
        _ = _ := by rw [hu2, hv2]
    have hmeas : Measurable fun om ↦ Real.exp (p *
        |pathQuad ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul
        (((continuous_pathQuad hρ ε ht.1).sub continuous_const).abs.measurable.comp
          measurable_gluedWienerPath))
    have hint_rhs : Integrable (fun om ↦ (1 / 2 : ℝ) * (Real.exp ((2 * p) *
        |pathQuad ρ ε t (gluedWienerPath om) - pathQuadReal ρ ε t (gluedWienerPath om)|) +
        Real.exp ((2 * p) * |pathQuadReal ρ ε t (gluedWienerPath om) -
          kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|))) stdWienerInfinitePi :=
      (hiwrap2.add hireal2).const_mul (1 / 2 : ℝ)
    have hipq : Integrable (fun om ↦ Real.exp (p *
        |pathQuad ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|))
        stdWienerInfinitePi :=
      hint_rhs.mono' hmeas.aestronglyMeasurable (.of_forall fun om ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hdom om)
    refine ⟨hipq, ?_, hireal, hbreal_C⟩
    refine (integral_mono hipq hint_rhs hdom).trans ?_
    rw [integral_const_mul, integral_add hiwrap2 hireal2]
    have h1 : ∫ om, Real.exp ((2 * p) *
        |pathQuad ρ ε t (gluedWienerPath om) - pathQuadReal ρ ε t (gluedWienerPath om)|)
        ∂stdWienerInfinitePi ≤ C_wrap2 := by
      refine hbwrap2.trans (Real.exp_le_exp.mpr ?_)
      have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε_pos.le hε.2
      have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le hε.2
      have hexp : Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * (2 * p) * ε) ≤
          Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * (2 * p)) :=
        Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hε.2)
      have htR : t + R₀ * ε ^ 2 ≤ T + R₀ := by nlinarith [ht.2, hε2]
      calc 6144 * Real.exp (1 / 2) * R₀ ^ 3 * (2 * R₀ + 4) * M_K * (2 * p) *
              Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * (2 * p) * ε) *
              (t + R₀ * ε ^ 2) * ε ^ 3
          ≤ 6144 * Real.exp (1 / 2) * R₀ ^ 3 * (2 * R₀ + 4) * M_K * (2 * p) *
              Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * (2 * p)) * (T + R₀) * 1 := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
              htR (add_nonneg ht.1 (by positivity)) (by positivity)) hε3 (by positivity)
              (by positivity)
        _ = _ := mul_one _
    have h2 : ∫ om, Real.exp ((2 * p) *
        |pathQuadReal ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|)
        ∂stdWienerInfinitePi ≤ C_real2 := by
      refine hbreal2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
      have hmin : ε * min (t / ε ^ 2) R₀ * (R₀ * M_K) ≤ R₀ ^ 2 * M_K := by
        calc ε * min (t / ε ^ 2) R₀ * (R₀ * M_K)
            ≤ 1 * R₀ * (R₀ * M_K) := mul_le_mul_of_nonneg_right
              (mul_le_mul hε.2 (min_le_right _ _) (le_min (div_nonneg ht.1 (sq_nonneg ε))
                (by linarith)) zero_le_one) (by positivity)
          _ = R₀ ^ 2 * M_K := by ring
      have htT : |kpzC1 ρ| * t ≤ |kpzC1 ρ| * T := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
      have hq : 8 * R₀ ^ 3 * M_K ^ 2 * (2 * p) ^ 2 * t ≤
          8 * R₀ ^ 3 * M_K ^ 2 * (2 * p) ^ 2 * T :=
        mul_le_mul_of_nonneg_left ht.2 (by positivity)
      nlinarith
    have hC1 : C_wrap2 ≤ C := (le_max_right C_real2 C_wrap2).trans (le_max_right _ _)
    have hC2 : C_real2 ≤ C := (le_max_left C_real2 C_wrap2).trans (le_max_right _ _)
    linarith
  · push Not at hε_sm
    have hpt : ∀ om, Real.exp (p *
        |pathQuad ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|) ≤
        C_det := fun om ↦ by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hp)
      have h1 := abs_pathQuad_le_det hρ hR₀ hM hper_bd hε ht.1 (gluedWienerPath om)
      have hinv : ε⁻¹ ≤ ε₀⁻¹ := inv_anti₀ hε₀_pos hε_sm.le
      have hinv3 : (ε ^ 3)⁻¹ ≤ (ε₀ ^ 3)⁻¹ := inv_anti₀ (pow_pos hε₀_pos 3)
        (pow_le_pow_left₀ hε₀_pos.le hε_sm.le 3)
      have hq : (1 / 2 : ℝ) * t ^ 2 * ((2 * R₀ + 3) * M_K / ε ^ 3) ≤
          (1 / 2 : ℝ) * T ^ 2 * ((2 * R₀ + 3) * M_K / ε₀ ^ 3) := by
        have ht2 : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
        have hdiv : (2 * R₀ + 3) * M_K / ε ^ 3 ≤ (2 * R₀ + 3) * M_K / ε₀ ^ 3 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hinv3 (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left ht2 (by positivity)) hdiv
          (by positivity) (by positivity)
      have hct_bd : |kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t| ≤
          (|kpzC0 ρ| / ε₀ + |kpzC1 ρ|) * T := by
        rw [hct, abs_mul, abs_of_nonneg ht.1]
        have h1' : |kpzC0 ρ * ε⁻¹ + kpzC1 ρ| ≤ |kpzC0 ρ| / ε₀ + |kpzC1 ρ| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [abs_mul, abs_inv, abs_of_pos hε_pos, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
        exact mul_le_mul h1' ht.2 ht.1 (by positivity)
      exact (abs_sub _ _).trans (add_le_add (h1.trans hq) hct_bd)
    have hmeas : Measurable fun om ↦ Real.exp (p *
        |pathQuad ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul
        (((continuous_pathQuad hρ ε ht.1).sub continuous_const).abs.measurable.comp
          measurable_gluedWienerPath))
    have hipq : Integrable (fun om ↦ Real.exp (p *
        |pathQuad ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|))
        stdWienerInfinitePi :=
      Integrable.of_bound hmeas.aestronglyMeasurable C_det (.of_forall fun om ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hpt om)
    refine ⟨hipq, ?_, hireal, hbreal_C⟩
    refine (integral_mono hipq (integrable_const C_det) hpt).trans ?_
    rw [integral_const, probReal_univ, one_smul]
    exact le_max_left _ _

/-- Uniform $L^p$ moment bound on `renormFactor` over $\varepsilon \in (0, 1]$ and
$t \in [0, T]$. -/
public theorem exists_uniform_Lp_renormFactor {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {T : ℝ} (hT : 0 ≤ T) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
      Integrable (fun om ↦ renormFactor ρ ε t (gluedWienerPath om) ^ p) stdWienerInfinitePi ∧
      ∫ om, renormFactor ρ ε t (gluedWienerPath om) ^ p ∂stdWienerInfinitePi ≤ C := by
  obtain ⟨C, hC, hall⟩ := exists_uniform_exp_abs_renormLog hρ hT (Nat.cast_nonneg (α := ℝ) p)
  refine ⟨C, hC, fun ε hε t ht ↦ ?_⟩
  obtain ⟨hint, hbd, _, _⟩ := hall ε hε t ht
  have hle : ∀ om, renormFactor ρ ε t (gluedWienerPath om) ^ p ≤
      Real.exp ((p : ℝ) *
        |pathQuad ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|) :=
    fun om ↦ by
      rw [renormFactor_apply, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _))
  have hmeas : Measurable fun om ↦ renormFactor ρ ε t (gluedWienerPath om) ^ p :=
    ((continuous_renormFactor hρ ε ht.1).pow p).measurable.comp measurable_gluedWienerPath
  have hi : Integrable (fun om ↦ renormFactor ρ ε t (gluedWienerPath om) ^ p) stdWienerInfinitePi :=
    hint.mono' hmeas.aestronglyMeasurable (.of_forall fun om ↦ by
      rw [renormFactor_apply, Real.norm_of_nonneg (pow_nonneg (Real.exp_nonneg _) p)]
      exact (renormFactor_apply ρ ε t (gluedWienerPath om) ▸ hle om))
  exact ⟨hi, (integral_mono hi hint hle).trans hbd⟩

/-- Uniform $L^p$ moment bound on `renormFactorReal` over $\varepsilon \in (0, 1]$ and
$t \in [0, T]$. -/
public theorem exists_uniform_Lp_renormFactorReal {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {T : ℝ} (hT : 0 ≤ T) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
      Integrable (fun om ↦ renormFactorReal ρ ε t (gluedWienerPath om) ^ p) stdWienerInfinitePi ∧
      ∫ om, renormFactorReal ρ ε t (gluedWienerPath om) ^ p ∂stdWienerInfinitePi ≤ C := by
  obtain ⟨C, hC, hall⟩ := exists_uniform_exp_abs_renormLog hρ hT (Nat.cast_nonneg (α := ℝ) p)
  refine ⟨C, hC, fun ε hε t ht ↦ ?_⟩
  obtain ⟨_, _, hint, hbd⟩ := hall ε hε t ht
  have hle : ∀ om, renormFactorReal ρ ε t (gluedWienerPath om) ^ p ≤
      Real.exp ((p : ℝ) *
        |pathQuadReal ρ ε t (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t|) :=
    fun om ↦ by
      rw [renormFactorReal_apply, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _))
  have hmeas : Measurable fun om ↦ renormFactorReal ρ ε t (gluedWienerPath om) ^ p :=
    ((continuous_renormFactorReal hρ hε.1 ht.1).pow p).measurable.comp measurable_gluedWienerPath
  have hi : Integrable (fun om ↦ renormFactorReal ρ ε t (gluedWienerPath om) ^ p)
      stdWienerInfinitePi :=
    hint.mono' hmeas.aestronglyMeasurable (.of_forall fun om ↦ by
      rw [renormFactorReal_apply, Real.norm_of_nonneg (pow_nonneg (Real.exp_nonneg _) p)]
      exact (renormFactorReal_apply ρ ε t (gluedWienerPath om) ▸ hle om))
  exact ⟨hi, (integral_mono hi hint hle).trans hbd⟩

/-- **Small-interval fourth-moment bound**: for every horizon $T \ge 0$, there exists $C \ge 0$
such that for all $\varepsilon \in (0, 1]$ and $\delta \in [0, T]$,
$\mathbb{E}[(\Phi_\varepsilon(\delta, B) - 1)^4] \le C\,\delta^2$. -/
public theorem exists_small_interval_renormFactor_fourth {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ δ ∈ Icc (0 : ℝ) T,
      Integrable (fun om ↦ (renormFactor ρ ε δ (gluedWienerPath om) - 1) ^ 4)
        stdWienerInfinitePi ∧
      ∫ om, (renormFactor ρ ε δ (gluedWienerPath om) - 1) ^ 4 ∂stdWienerInfinitePi ≤
        C * δ ^ 2 := by
  obtain ⟨R₀, M_K, hR₀, hM, hsupp, hbd, hper_bd⟩ := exists_mollCov_support_bound hρ
  obtain ⟨C_exp, hC_exp, hexp8⟩ :=
    exists_uniform_exp_abs_renormLog hρ hT (by norm_num : (0 : ℝ) ≤ 8)
  let ε₀ : ℝ := min 1 (1 / (4 * R₀))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  let K_hi : ℝ := Real.exp (((1 / 2 : ℝ) * T * ((2 * R₀ + 3) * M_K / ε₀ ^ 3) +
    (|kpzC0 ρ| / ε₀ + |kpzC1 ρ|)) * Real.sqrt T)
  let K_sm : ℝ := Real.exp ((1 / 2 : ℝ) * (2 * R₀ + 4) * M_K * R₀ ^ 2) *
    (2 * Real.exp (R₀ ^ 2 * M_K + |kpzC1 ρ| * Real.sqrt T + 8 * R₀ ^ 3 * M_K ^ 2))
  let K_lg_w : ℝ := Real.exp (6144 * Real.exp (1 / 2) * R₀ ^ 3 * (2 * R₀ + 4) * M_K * 2 *
    Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * 2) * (2 * T ^ 2))
  let K_lg_r : ℝ := 2 * Real.exp (2 * (R₀ ^ 2 * M_K + |kpzC1 ρ| * Real.sqrt T) +
    32 * R₀ ^ 3 * M_K ^ 2)
  let K_lam : ℝ := max K_hi (max K_sm (max K_lg_w K_lg_r))
  have hK_lam_nn : 0 ≤ K_lam := le_trans (Real.exp_nonneg _) (le_max_left _ _)
  let C_8 : ℝ := ((Nat.factorial 8 : ℕ) : ℝ) * K_lam
  let C : ℝ := (C_8 + C_exp) / 2
  refine ⟨C, by positivity, fun ε hε δ hδ ↦ ?_⟩
  rcases eq_or_lt_of_le hδ.1 with rfl | hδ_pos
  · have hzero : (fun om ↦ (renormFactor ρ ε 0 (gluedWienerPath om) - 1) ^ 4) = 0 :=
      funext fun om ↦ by
      simp [renormFactor_apply, pathQuad_apply]
    rw [hzero]; simp
  have hε_pos : 0 < ε := hε.1
  have hct : kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε = kpzC0 ρ * ε⁻¹ + kpzC1 ρ := rfl
  let A (om : ℕ → C(unitInterval, ℝ)) : ℝ :=
    pathQuad ρ ε δ (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * δ
  have hA_m : Measurable A :=
    ((continuous_pathQuad hρ ε hδ.1).sub continuous_const).measurable.comp
      measurable_gluedWienerPath
  let lam : ℝ := (Real.sqrt δ)⁻¹
  have hlam_pos : 0 < lam := by positivity
  have hlam_sq : lam ^ 2 * δ = 1 := by
    dsimp only [lam]; rw [inv_pow, Real.sq_sqrt hδ.1, inv_mul_cancel₀ hδ_pos.ne']
  have hlam_δ : lam * δ = Real.sqrt δ := by
    dsimp only [lam]
    calc (Real.sqrt δ)⁻¹ * δ = (Real.sqrt δ)⁻¹ * (Real.sqrt δ * Real.sqrt δ) := by
          rw [Real.mul_self_sqrt hδ.1]
      _ = Real.sqrt δ := by
          rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hδ_pos).ne', one_mul]
  -- Step 1: Show `∫ exp (lam * |A|) ≤ K_lam` in all three regimes
  have hmgf_A : Integrable (fun om ↦ Real.exp (lam * |A om|)) stdWienerInfinitePi ∧
      ∫ om, Real.exp (lam * |A om|) ∂stdWienerInfinitePi ≤ K_lam := by
    by_cases hε_sm : ε ≤ ε₀
    · by_cases hδ_sm : δ ≤ R₀ * ε ^ 2
      · -- Regime 2: `ε ≤ ε₀` and `δ ≤ R₀ * ε^2`
        have hwrap_det : ∀ om, lam * |pathQuad ρ ε δ (gluedWienerPath om) -
            pathQuadReal ρ ε δ (gluedWienerPath om)| ≤
            (1 / 2 : ℝ) * (2 * R₀ + 4) * M_K * R₀ ^ 2 := fun om ↦ by
          have h1 := abs_pathQuad_le_det hρ hR₀ hM hper_bd hε hδ.1 (gluedWienerPath om)
          have h2 := abs_pathQuadReal_le_det hρ hM hbd hε_pos hδ.1 (gluedWienerPath om)
          have hsub : |pathQuad ρ ε δ (gluedWienerPath om) -
              pathQuadReal ρ ε δ (gluedWienerPath om)| ≤
              (1 / 2 : ℝ) * δ ^ 2 * ((2 * R₀ + 4) * M_K / ε ^ 3) := by
            calc _ ≤ |pathQuad ρ ε δ (gluedWienerPath om)| +
                    |pathQuadReal ρ ε δ (gluedWienerPath om)| := abs_sub _ _
              _ ≤ (1 / 2 : ℝ) * δ ^ 2 * ((2 * R₀ + 3) * M_K / ε ^ 3) +
                    (1 / 2 : ℝ) * δ ^ 2 * (M_K / ε ^ 3) := add_le_add h1 h2
              _ = (1 / 2 : ℝ) * δ ^ 2 * ((2 * R₀ + 4) * M_K / ε ^ 3) := by ring
          have hratio : Real.sqrt δ / ε ≤ R₀ := by
            have hsq : Real.sqrt δ ≤ Real.sqrt R₀ * ε := by
              calc Real.sqrt δ ≤ Real.sqrt (R₀ * ε ^ 2) := Real.sqrt_le_sqrt hδ_sm
                _ = Real.sqrt R₀ * Real.sqrt (ε ^ 2) := Real.sqrt_mul (by linarith) _
                _ = Real.sqrt R₀ * ε := by rw [Real.sqrt_sq hε_pos.le]
            have hsqR : Real.sqrt R₀ ≤ R₀ := by
              calc Real.sqrt R₀ ≤ Real.sqrt (R₀ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
                _ = R₀ := Real.sqrt_sq (by linarith)
            exact (div_le_iff₀ hε_pos).mpr (hsq.trans (mul_le_mul_of_nonneg_right hsqR hε_pos.le))
          have h3 : (lam * δ ^ 2) / ε ^ 3 ≤ R₀ ^ 2 := by
            have heq : (lam * δ ^ 2) / ε ^ 3 = (Real.sqrt δ / ε) * (δ / ε ^ 2) := by
              have h1' : lam * δ ^ 2 = Real.sqrt δ * δ := by
                rw [sq, ← mul_assoc, hlam_δ]
              rw [h1']; ring
            rw [heq]
            have h2' : δ / ε ^ 2 ≤ R₀ := (div_le_iff₀ (sq_pos_of_pos hε_pos)).mpr (by linarith)
            calc (Real.sqrt δ / ε) * (δ / ε ^ 2) ≤ R₀ * R₀ :=
                  mul_le_mul hratio h2' (by positivity) (by linarith)
              _ = R₀ ^ 2 := (sq R₀).symm
          calc lam * |pathQuad ρ ε δ (gluedWienerPath om) -
                  pathQuadReal ρ ε δ (gluedWienerPath om)|
              ≤ lam * ((1 / 2 : ℝ) * δ ^ 2 * ((2 * R₀ + 4) * M_K / ε ^ 3)) :=
                mul_le_mul_of_nonneg_left hsub hlam_pos.le
            _ = (1 / 2 : ℝ) * (2 * R₀ + 4) * M_K * ((lam * δ ^ 2) / ε ^ 3) := by ring
            _ ≤ (1 / 2 : ℝ) * (2 * R₀ + 4) * M_K * R₀ ^ 2 :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
        obtain ⟨hireal, hbreal⟩ := exp_abs_renormLog_real_bound hρ hR₀ hM
          (fun τ y h ↦ (hsupp τ y (Or.inl h)).2) hbd hε_pos hδ.1 hlam_pos.le
        have hdom : ∀ om, Real.exp (lam * |A om|) ≤
            Real.exp ((1 / 2 : ℝ) * (2 * R₀ + 4) * M_K * R₀ ^ 2) *
              Real.exp (lam * |pathQuadReal ρ ε δ (gluedWienerPath om) -
                kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * δ|) := fun om ↦ by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have htri : |A om| ≤ |pathQuad ρ ε δ (gluedWienerPath om) -
              pathQuadReal ρ ε δ (gluedWienerPath om)| +
              |pathQuadReal ρ ε δ (gluedWienerPath om) -
                kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * δ| := by
            simpa only [A] using abs_sub_le (pathQuad ρ ε δ (gluedWienerPath om))
              (pathQuadReal ρ ε δ (gluedWienerPath om)) (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * δ)
          have hm := mul_le_mul_of_nonneg_left htri hlam_pos.le
          linarith [hwrap_det om]
        have hi : Integrable (fun om ↦ Real.exp (lam * |A om|)) stdWienerInfinitePi :=
          (hireal.const_mul _).mono'
            (Real.continuous_exp.measurable.comp
              (measurable_const.mul (continuous_abs.measurable.comp hA_m))).aestronglyMeasurable
            (.of_forall fun om ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hdom om)
        refine ⟨hi, (integral_mono hi (hireal.const_mul _) hdom).trans ?_⟩
        rw [integral_const_mul]
        refine (mul_le_mul_of_nonneg_left hbreal (Real.exp_nonneg _)).trans ?_
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          zero_le_two) (Real.exp_nonneg _)).trans ((le_max_left _ _).trans (le_max_right _ _))
        have hbdry_sm : lam * (ε * min (δ / ε ^ 2) R₀ * (R₀ * M_K)) ≤ R₀ ^ 2 * M_K := by
          have hratio : Real.sqrt δ / ε ≤ R₀ := by
            have hsq : Real.sqrt δ ≤ Real.sqrt R₀ * ε := by
              calc Real.sqrt δ ≤ Real.sqrt (R₀ * ε ^ 2) := Real.sqrt_le_sqrt hδ_sm
                _ = Real.sqrt R₀ * Real.sqrt (ε ^ 2) := Real.sqrt_mul (by linarith) _
                _ = Real.sqrt R₀ * ε := by rw [Real.sqrt_sq hε_pos.le]
            have hsqR : Real.sqrt R₀ ≤ R₀ := by
              calc Real.sqrt R₀ ≤ Real.sqrt (R₀ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
                _ = R₀ := Real.sqrt_sq (by linarith)
            exact (div_le_iff₀ hε_pos).mpr (hsq.trans (mul_le_mul_of_nonneg_right hsqR hε_pos.le))
          calc lam * (ε * min (δ / ε ^ 2) R₀ * (R₀ * M_K))
              ≤ lam * (ε * (δ / ε ^ 2) * (R₀ * M_K)) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hε_pos.le)
                  (by positivity)) hlam_pos.le
            _ = (lam * δ) / ε * (R₀ * M_K) := by field_simp [hε_pos.ne']
            _ = (Real.sqrt δ / ε) * (R₀ * M_K) := by rw [hlam_δ]
            _ ≤ R₀ * (R₀ * M_K) := mul_le_mul_of_nonneg_right hratio (by positivity)
            _ = R₀ ^ 2 * M_K := by ring
        have hlin : lam * (|kpzC1 ρ| * δ) ≤ |kpzC1 ρ| * Real.sqrt T := by
          rw [← mul_assoc, mul_comm lam, mul_assoc, hlam_δ]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ.2) (abs_nonneg _)
        have hquad : 8 * R₀ ^ 3 * M_K ^ 2 * lam ^ 2 * δ = 8 * R₀ ^ 3 * M_K ^ 2 := by
          rw [mul_assoc (8 * R₀ ^ 3 * M_K ^ 2), hlam_sq, mul_one]
        linarith
      · -- Regime 3: `ε ≤ ε₀` and `R₀ * ε^2 < δ`
        push Not at hδ_sm
        have hε_lt_sqδ : ε ≤ Real.sqrt δ := by
          have h1 : ε ^ 2 ≤ δ := by nlinarith
          calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε_pos.le).symm
            _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt h1
        have hlam_ε : lam * ε ≤ 1 := by
          dsimp only [lam]
          exact (inv_mul_le_one₀ (Real.sqrt_pos.mpr hδ_pos)).mpr hε_lt_sqδ
        obtain ⟨hiwrap2, hbwrap2⟩ := wraparound_exp_moment_le hρ hR₀ hM
          (fun τ y h ↦ (hsupp τ y h).2) hbd hper_bd ⟨hε_pos, hε_sm⟩ hδ.1
          (by positivity : 0 ≤ 2 * lam)
        obtain ⟨hireal2, hbreal2⟩ := exp_abs_renormLog_real_bound hρ hR₀ hM
          (fun τ y h ↦ (hsupp τ y (Or.inl h)).2) hbd hε_pos hδ.1 (by positivity : 0 ≤ 2 * lam)
        have hdom : ∀ om, Real.exp (lam * |A om|) ≤
            (1 / 2 : ℝ) * (Real.exp ((2 * lam) *
              |pathQuad ρ ε δ (gluedWienerPath om) - pathQuadReal ρ ε δ (gluedWienerPath om)|) +
              Real.exp ((2 * lam) *
                |pathQuadReal ρ ε δ (gluedWienerPath om) -
                  kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * δ|)) := fun om ↦ by
          have htri : |A om| ≤ |pathQuad ρ ε δ (gluedWienerPath om) -
              pathQuadReal ρ ε δ (gluedWienerPath om)| +
              |pathQuadReal ρ ε δ (gluedWienerPath om) -
                kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * δ| := by
            simpa only [A] using abs_sub_le (pathQuad ρ ε δ (gluedWienerPath om))
              (pathQuadReal ρ ε δ (gluedWienerPath om)) (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * δ)
          let u := Real.exp (lam *
            |pathQuad ρ ε δ (gluedWienerPath om) - pathQuadReal ρ ε δ (gluedWienerPath om)|)
          let v := Real.exp (lam *
            |pathQuadReal ρ ε δ (gluedWienerPath om) - kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * δ|)
          have hu2 : u ^ 2 = Real.exp ((2 * lam) *
              |pathQuad ρ ε δ (gluedWienerPath om) - pathQuadReal ρ ε δ (gluedWienerPath om)|) := by
            dsimp only [u]; rw [sq, ← Real.exp_add]; congr 1; ring
          have hv2 : v ^ 2 = Real.exp ((2 * lam) *
              |pathQuadReal ρ ε δ (gluedWienerPath om) -
                kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * δ|) := by
            dsimp only [v]; rw [sq, ← Real.exp_add]; congr 1; ring
          calc Real.exp (lam * |A om|) ≤ u * v := by
                dsimp only [u, v]; rw [← Real.exp_add, ← mul_add]
                exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htri hlam_pos.le)
            _ ≤ (1 / 2 : ℝ) * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
            _ = _ := by rw [hu2, hv2]
        have hint_rhs : Integrable (fun om ↦ (1 / 2 : ℝ) * (Real.exp ((2 * lam) *
            |pathQuad ρ ε δ (gluedWienerPath om) - pathQuadReal ρ ε δ (gluedWienerPath om)|) +
            Real.exp ((2 * lam) * |pathQuadReal ρ ε δ (gluedWienerPath om) -
              kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * δ|))) stdWienerInfinitePi :=
          (hiwrap2.add hireal2).const_mul (1 / 2 : ℝ)
        have hi : Integrable (fun om ↦ Real.exp (lam * |A om|)) stdWienerInfinitePi :=
          hint_rhs.mono'
            (Real.continuous_exp.measurable.comp
              (measurable_const.mul (continuous_abs.measurable.comp hA_m))).aestronglyMeasurable
            (.of_forall fun om ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hdom om)
        refine ⟨hi, (integral_mono hi hint_rhs hdom).trans ?_⟩
        rw [integral_const_mul, integral_add hiwrap2 hireal2]
        have hw_le : ∫ om, Real.exp ((2 * lam) *
            |pathQuad ρ ε δ (gluedWienerPath om) - pathQuadReal ρ ε δ (gluedWienerPath om)|)
            ∂stdWienerInfinitePi ≤ K_lg_w := by
          refine hbwrap2.trans (Real.exp_le_exp.mpr ?_)
          have hexp : Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * (2 * lam) * ε) ≤
              Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * 2) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : 4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * (2 * lam) * ε =
                (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * 2) * (lam * ε) := by ring
            rw [h1]; exact mul_le_of_le_one_right (by positivity) hlam_ε
          have hpow : lam * (δ + R₀ * ε ^ 2) * ε ^ 3 ≤ 2 * T ^ 2 := by
            have hε3 : lam * ε ^ 3 ≤ δ := by
              have hε2 : ε ^ 2 ≤ δ := by nlinarith
              calc lam * ε ^ 3 = (lam * ε) * ε ^ 2 := by ring
                _ ≤ 1 * δ := mul_le_mul hlam_ε hε2 (sq_nonneg ε) zero_le_one
                _ = δ := one_mul δ
            calc lam * (δ + R₀ * ε ^ 2) * ε ^ 3 = (δ + R₀ * ε ^ 2) * (lam * ε ^ 3) := by ring
              _ ≤ (2 * δ) * δ := mul_le_mul (by linarith) hε3 (by positivity) (by positivity)
              _ = 2 * δ ^ 2 := by ring
              _ ≤ 2 * T ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.1 hδ.2 2) zero_le_two
          have hrearr : 6144 * Real.exp (1 / 2) * R₀ ^ 3 * (2 * R₀ + 4) * M_K * (2 * lam) *
              Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * (2 * lam) * ε) *
              (δ + R₀ * ε ^ 2) * ε ^ 3 =
              (6144 * Real.exp (1 / 2) * R₀ ^ 3 * (2 * R₀ + 4) * M_K * 2) *
              Real.exp (4 * R₀ ^ 2 * (2 * R₀ + 4) * M_K * (2 * lam) * ε) *
              (lam * (δ + R₀ * ε ^ 2) * ε ^ 3) := by ring
          rw [hrearr]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hpow
            (by positivity) (by positivity)
        have hr_le : ∫ om, Real.exp ((2 * lam) *
            |pathQuadReal ρ ε δ (gluedWienerPath om) -
              kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * δ|)
            ∂stdWienerInfinitePi ≤ K_lg_r := by
          refine hbreal2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
          have hbdry_lg : (2 * lam) * (ε * min (δ / ε ^ 2) R₀ * (R₀ * M_K)) ≤
              2 * (R₀ ^ 2 * M_K) := by
            calc (2 * lam) * (ε * min (δ / ε ^ 2) R₀ * (R₀ * M_K))
                ≤ (2 * lam) * (ε * R₀ * (R₀ * M_K)) := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _)
                    hε_pos.le) (by positivity)) (by positivity)
              _ = 2 * (R₀ ^ 2 * M_K) * (lam * ε) := by ring
              _ ≤ 2 * (R₀ ^ 2 * M_K) := mul_le_of_le_one_right (by positivity) hlam_ε
          have hlin : (2 * lam) * (|kpzC1 ρ| * δ) ≤ 2 * (|kpzC1 ρ| * Real.sqrt T) := by
            have h1 : (2 * lam) * (|kpzC1 ρ| * δ) = 2 * (|kpzC1 ρ| * (lam * δ)) := by ring
            rw [h1, hlam_δ]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ.2)
              (abs_nonneg _)) zero_le_two
          have hquad : 8 * R₀ ^ 3 * M_K ^ 2 * (2 * lam) ^ 2 * δ = 32 * R₀ ^ 3 * M_K ^ 2 := by
            have h1 : 8 * R₀ ^ 3 * M_K ^ 2 * (2 * lam) ^ 2 * δ =
                32 * R₀ ^ 3 * M_K ^ 2 * (lam ^ 2 * δ) := by ring
            rw [h1, hlam_sq, mul_one]
          linarith
        have h1 : K_lg_w ≤ K_lam :=
          (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        have h2 : K_lg_r ≤ K_lam :=
          (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        linarith
    · -- Regime 1: `ε₀ < ε ≤ 1`
      push Not at hε_sm
      have hpt : ∀ om, Real.exp (lam * |A om|) ≤ K_hi := fun om ↦ by
        refine Real.exp_le_exp.mpr ?_
        have h1 := abs_pathQuad_le_det hρ hR₀ hM hper_bd hε hδ.1 (gluedWienerPath om)
        have hinv : ε⁻¹ ≤ ε₀⁻¹ := inv_anti₀ hε₀_pos hε_sm.le
        have hinv3 : (ε ^ 3)⁻¹ ≤ (ε₀ ^ 3)⁻¹ := inv_anti₀ (pow_pos hε₀_pos 3)
          (pow_le_pow_left₀ hε₀_pos.le hε_sm.le 3)
        have hq : |pathQuad ρ ε δ (gluedWienerPath om)| ≤
            ((1 / 2 : ℝ) * T * ((2 * R₀ + 3) * M_K / ε₀ ^ 3)) * δ := by
          have hdiv : (2 * R₀ + 3) * M_K / ε ^ 3 ≤ (2 * R₀ + 3) * M_K / ε₀ ^ 3 := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left hinv3 (by positivity)
          calc |pathQuad ρ ε δ (gluedWienerPath om)|
              ≤ (1 / 2 : ℝ) * δ ^ 2 * ((2 * R₀ + 3) * M_K / ε ^ 3) := h1
            _ = (1 / 2 : ℝ) * δ * ((2 * R₀ + 3) * M_K / ε ^ 3) * δ := by ring
            _ ≤ (1 / 2 : ℝ) * T * ((2 * R₀ + 3) * M_K / ε₀ ^ 3) * δ :=
                mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hδ.2
                  (by positivity)) hdiv (by positivity) (by positivity)) hδ.1
        have hct_bd : |kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * δ| ≤
            (|kpzC0 ρ| / ε₀ + |kpzC1 ρ|) * δ := by
          rw [hct, abs_mul, abs_of_nonneg hδ.1]
          refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) hδ.1
          rw [abs_mul, abs_inv, abs_of_pos hε_pos, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
        have hA_le : |A om| ≤ ((1 / 2 : ℝ) * T * ((2 * R₀ + 3) * M_K / ε₀ ^ 3) +
            (|kpzC0 ρ| / ε₀ + |kpzC1 ρ|)) * δ := by
          have htri := abs_sub (pathQuad ρ ε δ (gluedWienerPath om))
            (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * δ)
          dsimp only [A]; linarith
        calc lam * |A om|
            ≤ lam * (((1 / 2 : ℝ) * T * ((2 * R₀ + 3) * M_K / ε₀ ^ 3) +
                (|kpzC0 ρ| / ε₀ + |kpzC1 ρ|)) * δ) :=
              mul_le_mul_of_nonneg_left hA_le hlam_pos.le
          _ = ((1 / 2 : ℝ) * T * ((2 * R₀ + 3) * M_K / ε₀ ^ 3) +
                (|kpzC0 ρ| / ε₀ + |kpzC1 ρ|)) * (lam * δ) := by ring
          _ = ((1 / 2 : ℝ) * T * ((2 * R₀ + 3) * M_K / ε₀ ^ 3) +
                (|kpzC0 ρ| / ε₀ + |kpzC1 ρ|)) * Real.sqrt δ := by rw [hlam_δ]
          _ ≤ ((1 / 2 : ℝ) * T * ((2 * R₀ + 3) * M_K / ε₀ ^ 3) +
                (|kpzC0 ρ| / ε₀ + |kpzC1 ρ|)) * Real.sqrt T :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ.2) (by positivity)
      have hi : Integrable (fun om ↦ Real.exp (lam * |A om|)) stdWienerInfinitePi :=
        Integrable.of_bound
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul (continuous_abs.measurable.comp hA_m))).aestronglyMeasurable
          K_hi (.of_forall fun om ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hpt om)
      refine ⟨hi, (integral_mono hi (integrable_const K_hi) hpt).trans ?_⟩
      rw [integral_const, probReal_univ, one_smul]
      exact le_max_left _ _
  -- Step 2: Deduce `∫ |A|^8 ≤ C_8 * δ^4` and combine with `∫ exp (8 * |A|) ≤ C_exp`
  obtain ⟨hiA8, hbdA8⟩ := integral_pow_abs_le_of_exp_bound hlam_pos hA_m.aestronglyMeasurable
    hmgf_A.1 hmgf_A.2 8
  have hlam8 : lam ^ 8 = (δ ^ 4)⁻¹ := by
    dsimp only [lam]
    have h8 : (8 : ℕ) = 2 * 4 := rfl
    rw [inv_pow, h8, pow_mul, Real.sq_sqrt hδ.1]
  have hA8_le : ∫ om, |A om| ^ 8 ∂stdWienerInfinitePi ≤ C_8 * δ ^ 4 := by
    refine hbdA8.trans_eq ?_
    rw [hlam8, div_inv_eq_mul]; dsimp only [C_8]; ring
  obtain ⟨hiexp8, hbdexp8, _, _⟩ := hexp8 ε hε δ hδ
  have hdom4 : ∀ om, (renormFactor ρ ε δ (gluedWienerPath om) - 1) ^ 4 ≤
      (1 / (2 * δ ^ 2)) * |A om| ^ 8 + (δ ^ 2 / 2) * Real.exp (8 * |A om|) := fun om ↦ by
    have h1 : |renormFactor ρ ε δ (gluedWienerPath om) - 1| ≤ |A om| * Real.exp |A om| := by
      rw [renormFactor_apply]; exact abs_exp_sub_one_le (A om)
    have h4 : (renormFactor ρ ε δ (gluedWienerPath om) - 1) ^ 4 ≤
        |A om| ^ 4 * Real.exp (4 * |A om|) := by
      have h4_eq : (renormFactor ρ ε δ (gluedWienerPath om) - 1) ^ 4 =
          |renormFactor ρ ε δ (gluedWienerPath om) - 1| ^ 4 := by
        have h4' : (4 : ℕ) = 2 * 2 := rfl
        rw [h4', pow_mul, pow_mul, sq_abs]
      rw [h4_eq]
      refine (pow_le_pow_left₀ (abs_nonneg _) h1 4).trans_eq ?_
      rw [mul_pow, ← Real.exp_nat_mul]; push_cast; rfl
    let u := |A om| ^ 4
    let v := Real.exp (4 * |A om|)
    have hu2 : u ^ 2 = |A om| ^ 8 := by dsimp only [u]; rw [← pow_mul]
    have hv2 : v ^ 2 = Real.exp (8 * |A om|) := by
      dsimp only [v]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hamgm : u * v ≤ (1 / (2 * δ ^ 2)) * u ^ 2 + (δ ^ 2 / 2) * v ^ 2 := by
      have hsq : 0 ≤ (u - δ ^ 2 * v) ^ 2 := sq_nonneg _
      have h2 : 2 * δ ^ 2 * (u * v) ≤ u ^ 2 + (δ ^ 2) ^ 2 * v ^ 2 := by nlinarith
      have hdiv := div_le_div_of_nonneg_right h2 (by positivity : 0 ≤ 2 * δ ^ 2)
      calc u * v = 2 * δ ^ 2 * (u * v) / (2 * δ ^ 2) := by field_simp [hδ_pos.ne']
        _ ≤ (u ^ 2 + (δ ^ 2) ^ 2 * v ^ 2) / (2 * δ ^ 2) := hdiv
        _ = (1 / (2 * δ ^ 2)) * u ^ 2 + (δ ^ 2 / 2) * v ^ 2 := by field_simp [hδ_pos.ne']
    exact h4.trans (hamgm.trans_eq (by rw [hu2, hv2]))
  have hmeas4 : Measurable fun om ↦ (renormFactor ρ ε δ (gluedWienerPath om) - 1) ^ 4 :=
    (((continuous_renormFactor hρ ε hδ.1).sub continuous_const).pow 4).measurable.comp
      measurable_gluedWienerPath
  have hint_rhs : Integrable (fun om ↦
      (1 / (2 * δ ^ 2)) * |A om| ^ 8 + (δ ^ 2 / 2) * Real.exp (8 * |A om|)) stdWienerInfinitePi :=
    (hiA8.const_mul _).add (hiexp8.const_mul _)
  have hi4 : Integrable (fun om ↦ (renormFactor ρ ε δ (gluedWienerPath om) - 1) ^ 4)
      stdWienerInfinitePi :=
    hint_rhs.mono' hmeas4.aestronglyMeasurable (.of_forall fun om ↦ by
      have hnn : 0 ≤ (renormFactor ρ ε δ (gluedWienerPath om) - 1) ^ 4 := by
        have h4' : (4 : ℕ) = 2 * 2 := rfl
        rw [h4', pow_mul]; exact sq_nonneg _
      rw [Real.norm_of_nonneg hnn]; exact hdom4 om)
  refine ⟨hi4, (integral_mono hi4 hint_rhs hdom4).trans ?_⟩
  rw [integral_add (hiA8.const_mul _) (hiexp8.const_mul _), integral_const_mul, integral_const_mul]
  calc (1 / (2 * δ ^ 2)) * (∫ om, |A om| ^ 8 ∂stdWienerInfinitePi) +
          (δ ^ 2 / 2) * (∫ om, Real.exp (8 * |A om|) ∂stdWienerInfinitePi)
      ≤ (1 / (2 * δ ^ 2)) * (C_8 * δ ^ 4) + (δ ^ 2 / 2) * C_exp :=
        add_le_add (mul_le_mul_of_nonneg_left hA8_le (by positivity))
          (mul_le_mul_of_nonneg_left hbdexp8 (by positivity))
    _ = C * δ ^ 2 := by
        dsimp only [C]
        have h1 : 1 / (2 * δ ^ 2) * (C_8 * δ ^ 4) = C_8 / 2 * δ ^ 2 := by
          rw [div_mul_eq_mul_div, div_eq_iff (by positivity : 2 * δ ^ 2 ≠ 0)]; ring
        linear_combination h1

end UniformMomentsAndSmallInterval

end ProbabilityTheory.KpzColeHopf
