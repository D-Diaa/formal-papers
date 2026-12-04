module

public import PaperLib.InformationTheory.Renyi.EntropyPower

/-!
# Isotropic Gaussian Evaluation and Shannon Order Comparisons for Rényi Entropy Power

Exact evaluation of variance-homogeneous Euclidean Rényi entropy power $N_\alpha$ on centered
isotropic Gaussian densities across all $\alpha \in [0, \infty]$, together with supercritical
($\beta \ge 1$) and subcritical ($\alpha \le 1$) order comparisons against Shannon entropy power
$N_1$ on any finite-dimensional real inner product space `E`.

## Main declarations

- `InformationTheory.varianceRenyiEntropyPower_isotropicGaussianPDF`: exact evaluation of $N_\alpha$
  on `isotropicGaussianPDF v` ($v > 0$, $\dim_{\mathbb{R}} E \ne 0$) across all
  $\alpha \in [0, \infty]$.
- `InformationTheory.diffRenyiEntropyPowerMeasure_le_one_of_one_le`,
  `InformationTheory.one_le_diffRenyiEntropyPowerMeasure_of_le_one`: measure-level order comparisons
  $N_\beta(\mu) \le N_1(\mu)$ ($\beta \ge 1$) and $N_1(\mu) \le N_\alpha(\mu)$ ($\alpha \le 1$) for
  any Borel probability measure $\mu$ on `E`.
- `InformationTheory.varianceRenyiEntropyPower_le_one_of_one_le`,
  `InformationTheory.one_le_varianceRenyiEntropyPower_of_le_one`: density-level order comparisons
  for probability densities `IsProbabilityDensity f`.
-/

@[expose] public section
open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology
noncomputable section
namespace InformationTheory

section OrderComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma ereal_coe_mul_mono {c : ℝ} (hc : 0 ≤ c) {x y : EReal} (h : x ≤ y) :
    (c : EReal) * x ≤ (c : EReal) * y := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · induction x with
    | bot => rw [EReal.coe_mul_bot_of_pos hpos]; exact bot_le
    | coe rx =>
      induction y with
      | bot => exact absurd h (by simp)
      | coe ry =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp h) hc
      | top => rw [EReal.coe_mul_top_of_pos hpos]; exact le_top
    | top =>
      have hy : y = ⊤ := top_unique h
      rw [hy]

/-! ### Exact Evaluation on Isotropic Gaussian Densities -/

/-- Exact evaluation of `varianceRenyiEntropyPower` on the centered isotropic Gaussian density
`isotropicGaussianPDF v` ($v > 0$, positive dimension):
- $\alpha = 0$: $\infty$;
- $\alpha = 1$: $2 \pi e v$;
- $\alpha = \infty$: $2 \pi v$;
- $\alpha \in (0, 1) \cup (1, \infty)$: $2 \pi \alpha^{1 / (\alpha - 1)} v$. -/
theorem varianceRenyiEntropyPower_isotropicGaussianPDF (hd : Module.finrank ℝ E ≠ 0) {v : ℝ}
    (hv : 0 < v) (α : ℝ≥0∞) :
    varianceRenyiEntropyPower α (isotropicGaussianPDF v : E → ℝ) =
      if α = 0 then ⊤
      else if α = 1 then ENNReal.ofReal (2 * π * Real.exp 1 * v)
      else if α = ⊤ then ENNReal.ofReal (2 * π * v)
      else ENNReal.ofReal (2 * π * α.toReal ^ (1 / (α.toReal - 1)) * v) := by
  have hd_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hd
  have hd_rpos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hd_pos
  have h2piv : 0 < 2 * π * v := by positivity
  split_ifs with h0 h1 htop
  · subst h0
    rw [varianceRenyiEntropyPower_zero_eq hd]
    have hset : {x : E | 0 < isotropicGaussianPDF v x} = univ :=
      eq_univ_of_forall fun x ↦ isotropicGaussianPDF_pos hv x
    have huniv : volume (univ : Set E) = ⊤ := by
      by_contra hne_top
      have hne_zero : volume (univ : Set E) ≠ 0 :=
        ((Metric.isOpen_ball.measure_pos volume
          ⟨(0 : E), Metric.mem_ball_self zero_lt_one⟩).trans_le
          (measure_mono (subset_univ _))).ne'
      have hsmul := Measure.addHaar_smul volume (2 : ℝ) (univ : Set E)
      rw [smul_set_univ₀ two_ne_zero, abs_of_pos (pow_pos two_pos _)] at hsmul
      have hone := (ENNReal.mul_eq_right hne_zero hne_top).mp hsmul.symm
      have hgt : (1 : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos two_pos _)).mpr
          (one_lt_pow₀ one_lt_two hd)
      exact hgt.ne' hone
    rw [hset, huniv, ENNReal.top_rpow_of_pos (div_pos two_pos hd_rpos)]
  · subst h1
    have hint : Integrable (fun x : E ↦ isotropicGaussianPDF v x *
        Real.log (isotropicGaussianPDF v x)) volume := by
      have hfun : (fun x : E ↦ isotropicGaussianPDF v x * Real.log (isotropicGaussianPDF v x)) =
          fun x ↦ (-(Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * π * v)) *
            isotropicGaussianPDF v x - (2 * v)⁻¹ * (‖x‖ ^ 2 * isotropicGaussianPDF v x) :=
        funext fun x ↦ by
          rw [isotropicGaussianPDF_apply hv, Real.log_mul (by positivity) (Real.exp_pos _).ne',
            Real.log_rpow (by positivity), Real.log_exp]; ring
      rw [hfun]
      exact ((integrable_isotropicGaussianPDF v).const_mul _).sub
        ((integrable_norm_sq_mul_isotropicGaussianPDF v).const_mul _)
    rw [varianceRenyiEntropyPower_one_of_integrable hd
      (Eventually.of_forall (isotropicGaussianPDF_nonneg v))
      (integrable_isotropicGaussianPDF v).aemeasurable hint,
      shannonEntropyPower_isotropicGaussianPDF hv hd_pos]
  · subst htop
    rw [varianceRenyiEntropyPower_top_eq hd]
    set M : ℝ := (2 * π * v) ^ (-(Module.finrank ℝ E : ℝ) / 2)
    have hM_pos : 0 < M := Real.rpow_pos_of_pos h2piv _
    have hess : essSup (fun x : E ↦ ENNReal.ofReal (isotropicGaussianPDF v x)) volume =
        ENNReal.ofReal M := by
      refine le_antisymm ?_ ?_
      · refine essSup_le_of_ae_le _ (Eventually.of_forall fun x ↦ ENNReal.ofReal_le_ofReal ?_)
        rw [isotropicGaussianPDF_apply hv]
        exact mul_le_of_le_one_right hM_pos.le (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ‖x‖)) (by positivity)))
      · refine le_of_forall_lt fun r hr ↦ ?_
        have hr_top : r ≠ ⊤ := ne_top_of_lt hr
        have hr_real : r.toReal < M := ENNReal.toReal_lt_of_lt_ofReal hr
        have hcont : Continuous (isotropicGaussianPDF v : E → ℝ) :=
          (contDiff_isotropicGaussianPDF v (k := 1)).continuous
        have h0_eq : isotropicGaussianPDF v (0 : E) = M := by
          simp [isotropicGaussianPDF_apply hv, M]
        have hopen : IsOpen {x : E | r.toReal < isotropicGaussianPDF v x} :=
          isOpen_lt continuous_const hcont
        have h0_mem : (0 : E) ∈ {x : E | r.toReal < isotropicGaussianPDF v x} := by
          simp [h0_eq, hr_real]
        have hpos_vol : 0 < volume {x : E | r.toReal < isotropicGaussianPDF v x} :=
          hopen.measure_pos volume ⟨0, h0_mem⟩
        by_contra hnot
        have hae : ∀ᵐ x : E ∂volume, ENNReal.ofReal (isotropicGaussianPDF v x) ≤ r :=
          (ae_le_essSup (f := fun x : E ↦ ENNReal.ofReal (isotropicGaussianPDF v x))).mono
            fun x hx ↦ hx.trans (not_lt.mp hnot)
        have hnull : volume {x : E | r.toReal < isotropicGaussianPDF v x} = 0 := by
          refine measure_mono_null (fun x (hx : r.toReal < isotropicGaussianPDF v x) ↦ ?_)
            (ae_iff.mp hae)
          change ¬ ENNReal.ofReal (isotropicGaussianPDF v x) ≤ r
          rw [not_le, ← ENNReal.ofReal_toReal hr_top]
          exact (ENNReal.ofReal_lt_ofReal_iff (isotropicGaussianPDF_pos hv x)).mpr hx
        exact hpos_vol.ne' hnull
    rw [hess, ENNReal.ofReal_rpow_of_pos hM_pos]
    congr 1
    dsimp only [M]
    rw [← Real.rpow_mul h2piv.le]
    have hexp : -(Module.finrank ℝ E : ℝ) / 2 * (-2 / (Module.finrank ℝ E : ℝ)) = 1 := by
      field_simp [hd_rpos.ne']
    rw [hexp, Real.rpow_one]
  · have ha_pos : 0 < α.toReal := ENNReal.toReal_pos h0 htop
    have ha_ne1 : α.toReal ≠ 1 := fun h ↦
      h1 ((ENNReal.ofReal_toReal htop).symm.trans (by simp [h]))
    have hint := integrable_rpow_isotropicGaussianPDF (E := E) hv ha_pos
    have hint_val := integral_rpow_isotropicGaussianPDF (E := E) hv ha_pos
    have hpos_int : 0 < ∫ x : E, (isotropicGaussianPDF v x) ^ α.toReal := by
      rw [hint_val]
      exact mul_pos (Real.rpow_pos_of_pos h2piv _) (Real.rpow_pos_of_pos ha_pos _)
    have hlint : (∫⁻ x : E, ENNReal.ofReal (isotropicGaussianPDF v x) ^ α.toReal) =
        ENNReal.ofReal (∫ x : E, (isotropicGaussianPDF v x) ^ α.toReal) := by
      have hfun : (fun x : E ↦ ENNReal.ofReal (isotropicGaussianPDF v x) ^ α.toReal) =
          fun x ↦ ENNReal.ofReal ((isotropicGaussianPDF v x) ^ α.toReal) :=
        funext fun x ↦
          ENNReal.ofReal_rpow_of_nonneg (isotropicGaussianPDF_nonneg v x) ha_pos.le
      rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (isotropicGaussianPDF_nonneg v x) _)]
    rw [varianceRenyiEntropyPower_of_ne hd h0 h1 htop, hlint,
      ENNReal.ofReal_rpow_of_pos hpos_int, hint_val,
      Real.mul_rpow (Real.rpow_nonneg h2piv.le _) (Real.rpow_nonneg ha_pos.le _),
      ← Real.rpow_mul h2piv.le, ← Real.rpow_mul ha_pos.le]
    congr 1
    have hsub : 1 - α.toReal ≠ 0 := sub_ne_zero.mpr ha_ne1.symm
    have hsub' : α.toReal - 1 ≠ 0 := sub_ne_zero.mpr ha_ne1
    have hexp1 : -(Module.finrank ℝ E : ℝ) * (α.toReal - 1) / 2 *
        (2 / ((Module.finrank ℝ E : ℝ) * (1 - α.toReal))) = 1 := by
      field_simp [hd_rpos.ne', hsub, hsub']
      ring
    have hexp2 : -(Module.finrank ℝ E : ℝ) / 2 *
        (2 / ((Module.finrank ℝ E : ℝ) * (1 - α.toReal))) = 1 / (α.toReal - 1) := by
      field_simp [hd_rpos.ne', hsub, hsub']
      ring
    rw [hexp1, hexp2, Real.rpow_one]
    ring

/-! ### Order Comparisons with Shannon Entropy Power ($\alpha \ge 1$ and $\alpha \le 1$) -/

private lemma integral_rpow_pos_of_integral_eq_one {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf_one : ∫ x, f x = 1) {p : ℝ} (hfp_int : Integrable (fun x ↦ (f x) ^ p) volume) :
    0 < ∫ x, (f x) ^ p := by
  have hnonneg : 0 ≤ ∫ x, (f x) ^ p :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (hf0 x) p
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · exfalso
    have hae_rpow : (fun x ↦ (f x) ^ p) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ Real.rpow_nonneg (hf0 x) p) hfp_int).mp hzero.symm
    have hae_f : f =ᵐ[volume] 0 := hae_rpow.mono fun x hx ↦ by
      dsimp only [Pi.zero_apply] at hx ⊢
      exact le_antisymm (not_lt.mp fun hpos_x ↦ (Real.rpow_pos_of_pos hpos_x p).ne' hx) (hf0 x)
    exact zero_ne_one ((integral_eq_zero_of_ae hae_f).symm.trans hf_one)
  · exact hpos

private lemma rnDeriv_prob_props {μ : Measure E} [IsProbabilityMeasure μ] (hac : μ ≪ volume) :
    (∀ x, 0 ≤ (μ.rnDeriv volume x).toReal) ∧
      Measurable (fun x ↦ (μ.rnDeriv volume x).toReal) ∧
      (∫⁻ x : E, ENNReal.ofReal (μ.rnDeriv volume x).toReal = 1) ∧
      Integrable (fun x ↦ (μ.rnDeriv volume x).toReal) volume ∧
      (∫ x : E, (μ.rnDeriv volume x).toReal = 1) ∧
      volume.withDensity (fun x ↦ ENNReal.ofReal (μ.rnDeriv volume x).toReal) = μ := by
  have hf0 : ∀ x, 0 ≤ (μ.rnDeriv volume x).toReal := fun _ ↦ ENNReal.toReal_nonneg
  have hfm : Measurable (fun x ↦ (μ.rnDeriv volume x).toReal) :=
    (Measure.measurable_rnDeriv μ volume).ennreal_toReal
  have hof_f : (fun x ↦ ENNReal.ofReal (μ.rnDeriv volume x).toReal) =ᵐ[volume] μ.rnDeriv volume :=
    (Measure.rnDeriv_lt_top μ volume).mono fun x hx ↦ ENNReal.ofReal_toReal hx.ne
  have hf_lint : ∫⁻ x : E, ENNReal.ofReal (μ.rnDeriv volume x).toReal = 1 := by
    rw [lintegral_congr_ae hof_f, Measure.lintegral_rnDeriv hac, measure_univ]
  have hf_int : Integrable (fun x ↦ (μ.rnDeriv volume x).toReal) volume := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    simp [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf0), hf_lint]
  have hf_one : ∫ x : E, (μ.rnDeriv volume x).toReal = 1 :=
    ENNReal.ofReal_eq_one.mp
      ((ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf0)).trans hf_lint)
  have hμf : volume.withDensity (fun x ↦ ENNReal.ofReal (μ.rnDeriv volume x).toReal) = μ := by
    rw [withDensity_congr_ae hof_f, Measure.withDensity_rnDeriv_eq μ volume hac]
  exact ⟨hf0, hfm, hf_lint, hf_int, hf_one, hμf⟩

private lemma extendedDiffRenyiEntropy_top_le_one {μ : Measure E} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hb_ne_bot : TauCeti.boltzmannEntropy volume μ ≠ ⊥)
    (hβ_bot : extendedDiffRenyiEntropy ⊤ (fun x ↦ (μ.rnDeriv volume x).toReal) ≠ ⊥) :
    extendedDiffRenyiEntropy ⊤ (fun x ↦ (μ.rnDeriv volume x).toReal) ≤
      extendedDiffRenyiEntropy 1 (fun x ↦ (μ.rnDeriv volume x).toReal) := by
  obtain ⟨_, hfm, hf_lint, hf_int, hf_one, _⟩ := rnDeriv_prob_props hac
  set f : E → ℝ := fun x ↦ (μ.rnDeriv volume x).toReal
  have hf0 : ∀ x, 0 ≤ f x := fun _ ↦ ENNReal.toReal_nonneg
  rw [extendedDiffRenyiEntropy_top] at hβ_bot ⊢
  set M := essSup (fun x : E ↦ ENNReal.ofReal (f x)) volume
  have hM_top : M ≠ ⊤ := fun hM ↦ hβ_bot (by simp [hM])
  have hM_zero : M ≠ 0 := by
    intro hM0
    have hae0 : ∀ᵐ x : E ∂volume, ENNReal.ofReal (f x) = 0 := by
      filter_upwards [ae_le_essSup (f := fun x : E ↦ ENNReal.ofReal (f x))] with x hx
      exact le_antisymm (hx.trans_eq hM0) bot_le
    have h0_lint : (∫⁻ x : E, ENNReal.ofReal (f x)) = 0 :=
      (lintegral_eq_zero_iff hfm.ennreal_ofReal).mpr hae0
    exact zero_ne_one (h0_lint.symm.trans hf_lint)
  have hf_le_M : ∀ᵐ x : E ∂volume, f x ≤ M.toReal := by
    filter_upwards [ae_le_essSup (f := fun x : E ↦ ENNReal.ofReal (f x))] with x hx
    exact (ENNReal.ofReal_le_iff_le_toReal hM_top).mp hx
  have hpos_ne_top : (∫⁻ x : E, ENNReal.ofReal (f x * Real.log (f x))) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt
      (b := ENNReal.ofReal (max (Real.log M.toReal) 0) * ∫⁻ x, ENNReal.ofReal (f x)) ?_ ?_)
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (hf_le_M.mono fun x hx ↦ ?_)
      rw [← ENNReal.ofReal_mul (le_max_right _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases eq_or_lt_of_le (hf0 x) with hx0 | hxpos
      · simp [← hx0]
      · rw [mul_comm _ (f x)]
        exact mul_le_mul_of_nonneg_left
          ((Real.log_le_log hxpos hx).trans (le_max_left _ _)) hxpos.le
    · rw [hf_lint, mul_one]; exact ENNReal.ofReal_lt_top
  have hb_ne_top : TauCeti.boltzmannEntropy volume μ ≠ ⊤ := fun hbt ↦
    hpos_ne_top ((TauCeti.boltzmannEntropy_eq_top_iff.mp hbt) hac)
  have hint_flog : Integrable (fun x : E ↦ f x * Real.log (f x)) volume :=
    (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hac).mpr
      ⟨hb_ne_top, hb_ne_bot⟩
  rw [extendedDiffRenyiEntropy_one_of_integrable (Eventually.of_forall hf0) hfm.aemeasurable
    hint_flog, ENNReal.log_pos_real hM_zero hM_top, ← EReal.coe_neg, EReal.coe_le_coe_iff,
    shannonDiffEntropy_def, neg_le_neg_iff]
  have hle : (∫ x : E, f x * Real.log (f x)) ≤ ∫ x : E, Real.log M.toReal * f x := by
    refine integral_mono_ae hint_flog (hf_int.const_mul _) (hf_le_M.mono fun x hx ↦ ?_)
    dsimp only
    rcases eq_or_lt_of_le (hf0 x) with hx0 | hxpos
    · simp [← hx0]
    · rw [mul_comm (Real.log M.toReal)]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hxpos hx) hxpos.le
  simpa [integral_const_mul, hf_one] using hle

private lemma extendedDiffRenyiEntropy_le_one_of_lt_top {β : ℝ≥0∞} (hβ1 : 1 < β) (htop : β ≠ ⊤)
    {μ : Measure E} [IsProbabilityMeasure μ] (hac : μ ≪ volume)
    (hb_ne_bot : TauCeti.boltzmannEntropy volume μ ≠ ⊥)
    (hβ_bot : extendedDiffRenyiEntropy β (fun x ↦ (μ.rnDeriv volume x).toReal) ≠ ⊥) :
    extendedDiffRenyiEntropy β (fun x ↦ (μ.rnDeriv volume x).toReal) ≤
      extendedDiffRenyiEntropy 1 (fun x ↦ (μ.rnDeriv volume x).toReal) := by
  obtain ⟨_, hfm, _, hf_int, hf_one, _⟩ := rnDeriv_prob_props hac
  set f : E → ℝ := fun x ↦ (μ.rnDeriv volume x).toReal
  have hf0 : ∀ x, 0 ≤ f x := fun _ ↦ ENNReal.toReal_nonneg
  have hb_gt1 : 1 < β.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr hβ1
  have h0 : β ≠ 0 := (zero_lt_one.trans hβ1).ne'
  have h1 : β ≠ 1 := hβ1.ne'
  rw [extendedDiffRenyiEntropy_of_ne h0 h1 htop] at hβ_bot ⊢
  set b := β.toReal
  have hb_pos : 0 < b := zero_lt_one.trans hb_gt1
  set Z_enn := ∫⁻ x : E, ENNReal.ofReal (f x) ^ b
  have hZ_top : Z_enn ≠ ⊤ := by
    intro hZt
    apply hβ_bot
    have hneg : (1 - b)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    rw [hZt, ENNReal.log_top, EReal.coe_mul_top_of_neg hneg]
  have hfb_int : Integrable (fun x : E ↦ (f x) ^ b) volume := by
    refine ⟨(hfm.pow_const b).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hf0 x) b)]
    have hfun : (fun x : E ↦ ENNReal.ofReal ((f x) ^ b)) = fun x ↦ ENNReal.ofReal (f x) ^ b :=
      funext fun x ↦ (ENNReal.ofReal_rpow_of_nonneg (hf0 x) hb_pos.le).symm
    rw [hfun]; exact lt_top_iff_ne_top.mpr hZ_top
  have hpos_ne_top : (∫⁻ x : E, ENNReal.ofReal (f x * Real.log (f x))) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (b := ENNReal.ofReal ((b - 1)⁻¹) * Z_enn) ?_ ?_)
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x ↦ ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (hf0 x) hb_pos.le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith))]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hx1 : f x ≤ 1
      · have hnonpos : f x * Real.log (f x) ≤ 0 := by
          rcases eq_or_lt_of_le (hf0 x) with hx0 | hxpos
          · simp [← hx0]
          · exact mul_nonpos_of_nonneg_of_nonpos hxpos.le (Real.log_nonpos hxpos.le hx1)
        exact hnonpos.trans (mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg (hf0 x) b))
      · have hxpos : 0 < f x := zero_lt_one.trans (not_le.mp hx1)
        have hexp_le : (b - 1) * Real.log (f x) ≤ (f x) ^ (b - 1) := by
          have h1_exp := Real.add_one_le_exp ((b - 1) * Real.log (f x))
          rw [Real.rpow_def_of_pos hxpos, mul_comm (Real.log (f x)) (b - 1)]
          linarith
        have hmul := mul_le_mul_of_nonneg_right hexp_le hxpos.le
        rw [← Real.rpow_add_one hxpos.ne' (b - 1), sub_add_cancel] at hmul
        exact (le_inv_mul_iff₀ (sub_pos.mpr hb_gt1)).mpr (by linarith)
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hZ_top)
  have hb_ne_top : TauCeti.boltzmannEntropy volume μ ≠ ⊤ := fun hbt ↦
    hpos_ne_top ((TauCeti.boltzmannEntropy_eq_top_iff.mp hbt) hac)
  have hint_flog : Integrable (fun x : E ↦ f x * Real.log (f x)) volume :=
    (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hac).mpr
      ⟨hb_ne_top, hb_ne_bot⟩
  set Z : ℝ := ∫ x : E, (f x) ^ b
  have hZ_pos : 0 < Z := integral_rpow_pos_of_integral_eq_one hf0 hf_one hfb_int
  have hZ_eq : Z_enn = ENNReal.ofReal Z := by
    have hfun : (fun x : E ↦ ENNReal.ofReal (f x) ^ b) = fun x ↦ ENNReal.ofReal ((f x) ^ b) :=
      funext fun x ↦ ENNReal.ofReal_rpow_of_nonneg (hf0 x) hb_pos.le
    dsimp only [Z_enn]
    rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hfb_int
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hf0 x) b)]
  rw [hZ_eq, ENNReal.log_ofReal_of_pos hZ_pos,
    extendedDiffRenyiEntropy_one_of_integrable (Eventually.of_forall hf0) hfm.aemeasurable
      hint_flog, ← EReal.coe_mul, EReal.coe_le_coe_iff, shannonDiffEntropy_def]
  have hpt : ∀ x : E,
      (b - 1) * (f x * Real.log (f x)) - Real.log Z * f x ≤ Z⁻¹ * (f x) ^ b - f x := fun x ↦ by
    rcases eq_or_lt_of_le (hf0 x) with hx0 | hxpos
    · simp [← hx0, hb_pos.ne']
    · have hquo : 0 < (f x) ^ (b - 1) / Z := div_pos (Real.rpow_pos_of_pos hxpos _) hZ_pos
      have hlog_le := Real.log_le_sub_one_of_pos hquo
      rw [Real.log_div (Real.rpow_pos_of_pos hxpos _).ne' hZ_pos.ne',
        Real.log_rpow hxpos] at hlog_le
      have hmul := mul_le_mul_of_nonneg_left hlog_le hxpos.le
      have hrpow_mul : f x * ((f x) ^ (b - 1) / Z) = Z⁻¹ * (f x) ^ b := by
        rw [mul_div_assoc', mul_comm (f x), ← Real.rpow_add_one hxpos.ne' (b - 1),
          sub_add_cancel, div_eq_inv_mul]
      linarith
  have hint_lhs : Integrable
      (fun x ↦ (b - 1) * (f x * Real.log (f x)) - Real.log Z * f x) volume :=
    (hint_flog.const_mul _).sub (hf_int.const_mul _)
  have hint_rhs : Integrable (fun x ↦ Z⁻¹ * (f x) ^ b - f x) volume :=
    (hfb_int.const_mul _).sub hf_int
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  rw [integral_sub (hint_flog.const_mul _) (hf_int.const_mul _),
    integral_sub (hfb_int.const_mul _) hf_int, integral_const_mul, integral_const_mul,
    integral_const_mul, hf_one, mul_one] at hint_le
  have hZ_cancel : Z⁻¹ * Z - 1 = 0 := by rw [inv_mul_cancel₀ hZ_pos.ne', sub_self]
  have hmain : (b - 1) * ∫ x : E, f x * Real.log (f x) ≤ Real.log Z := by linarith
  have hdiv : -(Real.log Z / (b - 1)) ≤ -∫ x : E, f x * Real.log (f x) :=
    neg_le_neg ((le_div_iff₀' (sub_pos.mpr hb_gt1)).mpr hmain)
  have heq : (1 - b)⁻¹ * Real.log Z = -(Real.log Z / (b - 1)) := by
    have hsub : 1 - b ≠ 0 := by linarith
    have hsub' : b - 1 ≠ 0 := by linarith
    field_simp [hsub, hsub']; ring
  linarith

/-- For every probability measure $\mu$ on $E$ and every $\beta \ge 1$,
$N_\beta(\mu) \le N_1(\mu)$. -/
theorem diffRenyiEntropyPowerMeasure_le_one_of_one_le {β : ℝ≥0∞} (hβ : 1 ≤ β)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    diffRenyiEntropyPowerMeasure β μ ≤ diffRenyiEntropyPowerMeasure 1 μ := by
  by_cases hd : Module.finrank ℝ E = 0
  · simp [diffRenyiEntropyPowerMeasure_def, hd]
  by_cases hac : μ ≪ volume
  · rcases eq_or_lt_of_le hβ with rfl | hβ1
    · exact le_rfl
    rw [diffRenyiEntropyPowerMeasure_def, diffRenyiEntropyPowerMeasure_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h hd, ite_eq_right_iff.mpr fun h ↦ absurd h hd]
    have hc : (0 : ℝ) < 2 / (Module.finrank ℝ E : ℝ) :=
      div_pos two_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))
    refine EReal.exp_monotone (ereal_coe_mul_mono hc.le ?_)
    obtain ⟨_, _, _, _, _, hμf⟩ := rnDeriv_prob_props hac
    rw [diffRenyiEntropyMeasure_eq_extendedDiffRenyiEntropy_rnDeriv β hac,
      diffRenyiEntropyMeasure_eq_extendedDiffRenyiEntropy_rnDeriv 1 hac]
    by_cases h1_top : extendedDiffRenyiEntropy 1 (fun x ↦ (μ.rnDeriv volume x).toReal) = ⊤
    · rw [h1_top]; exact le_top
    by_cases hβ_bot : extendedDiffRenyiEntropy β (fun x ↦ (μ.rnDeriv volume x).toReal) = ⊥
    · rw [hβ_bot]; exact bot_le
    have hb_ne_bot : TauCeti.boltzmannEntropy volume μ ≠ ⊥ := fun hbb ↦
      h1_top (by rw [extendedDiffRenyiEntropy_one, hμf, hbb]; simp)
    by_cases htop : β = ⊤
    · subst htop
      exact extendedDiffRenyiEntropy_top_le_one hac hb_ne_bot hβ_bot
    · exact extendedDiffRenyiEntropy_le_one_of_lt_top hβ1 htop hac hb_ne_bot hβ_bot
  · simp [diffRenyiEntropyPowerMeasure_of_not_ac _ hac]

private lemma one_le_extendedDiffRenyiEntropy_zero {μ : Measure E} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hb_ne_top : TauCeti.boltzmannEntropy volume μ ≠ ⊤)
    (h0_top : extendedDiffRenyiEntropy 0 (fun x ↦ (μ.rnDeriv volume x).toReal) ≠ ⊤) :
    extendedDiffRenyiEntropy 1 (fun x ↦ (μ.rnDeriv volume x).toReal) ≤
      extendedDiffRenyiEntropy 0 (fun x ↦ (μ.rnDeriv volume x).toReal) := by
  obtain ⟨hf0, hfm, _, hf_int, hf_one, _⟩ := rnDeriv_prob_props hac
  set f : E → ℝ := fun x ↦ (μ.rnDeriv volume x).toReal
  rw [extendedDiffRenyiEntropy_zero] at h0_top ⊢
  set S : Set E := {x : E | 0 < f x}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hfm
  have hV_top : volume S ≠ ⊤ := fun hVt ↦ h0_top (by simp [S, hVt])
  have hV_zero : volume S ≠ 0 := by
    intro hVz
    have hae_not : ∀ᵐ x : E ∂volume, ¬ (0 < f x) := ae_iff.mpr (by simpa [S] using hVz)
    have hae0 : f =ᵐ[volume] 0 := hae_not.mono fun x hx ↦ le_antisymm (not_lt.mp hx) (hf0 x)
    exact zero_ne_one ((integral_eq_zero_of_ae hae0).symm.trans hf_one)
  set V : ℝ := (volume S).toReal
  have hV_pos : 0 < V := ENNReal.toReal_pos hV_zero hV_top
  have hneg_ne_top : (∫⁻ x : E, ENNReal.ofReal (-(f x * Real.log (f x)))) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (b := ENNReal.ofReal (Real.exp (-1)) * volume S) ?_ ?_)
    · rw [← lintegral_indicator_const hS_meas]
      refine lintegral_mono fun x ↦ ?_
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS]
        refine ENNReal.ofReal_le_ofReal ?_
        have hxpos : 0 < f x := hxS
        have hlog_le := Real.log_le_sub_one_of_pos (mul_pos (inv_pos.mpr hxpos) (Real.exp_pos (-1)))
        rw [Real.log_mul (inv_ne_zero hxpos.ne') (Real.exp_pos (-1)).ne',
          Real.log_inv, Real.log_exp] at hlog_le
        have hmul := mul_le_mul_of_nonneg_left hlog_le hxpos.le
        have hcancel : f x * ((f x)⁻¹ * Real.exp (-1)) = Real.exp (-1) := by
          rw [← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul]
        linarith
      · have hfx0 : f x = 0 := le_antisymm (not_lt.mp hxS) (hf0 x)
        simp [indicator_of_notMem hxS, hfx0]
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hV_top)
  have hb_ne_bot : TauCeti.boltzmannEntropy volume μ ≠ ⊥ := fun hbb ↦
    hneg_ne_top (TauCeti.boltzmannEntropy_eq_bot_iff.mp hbb).2.2
  have hint_flog : Integrable (fun x : E ↦ f x * Real.log (f x)) volume :=
    (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hac).mpr
      ⟨hb_ne_top, hb_ne_bot⟩
  rw [extendedDiffRenyiEntropy_one_of_integrable (Eventually.of_forall hf0) hfm.aemeasurable
      hint_flog, ENNReal.log_pos_real hV_zero hV_top, EReal.coe_le_coe_iff, shannonDiffEntropy_def]
  have hind_int : Integrable (S.indicator fun _ : E ↦ V⁻¹) volume :=
    (integrableOn_const (hs := hV_top)).integrable_indicator hS_meas
  have hpt : ∀ x : E, -(f x * Real.log (f x)) - Real.log V * f x ≤
      S.indicator (fun _ ↦ V⁻¹) x - f x := fun x ↦ by
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]
      have hxpos : 0 < f x := hxS
      have hlog_le := Real.log_le_sub_one_of_pos (mul_pos (inv_pos.mpr hxpos) (inv_pos.mpr hV_pos))
      rw [Real.log_mul (inv_ne_zero hxpos.ne') (inv_ne_zero hV_pos.ne'),
        Real.log_inv, Real.log_inv] at hlog_le
      have hmul := mul_le_mul_of_nonneg_left hlog_le hxpos.le
      have hcancel : f x * ((f x)⁻¹ * V⁻¹) = V⁻¹ := by
        rw [← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul]
      linarith
    · have hfx0 : f x = 0 := le_antisymm (not_lt.mp hxS) (hf0 x)
      simp [indicator_of_notMem hxS, hfx0]
  have hneg_flog : Integrable (fun x : E ↦ -(f x * Real.log (f x))) volume := hint_flog.neg
  have hint_lhs : Integrable (fun x : E ↦ -(f x * Real.log (f x)) - Real.log V * f x) volume :=
    hneg_flog.sub (hf_int.const_mul _)
  have hint_rhs : Integrable (fun x : E ↦ S.indicator (fun _ ↦ V⁻¹) x - f x) volume :=
    hind_int.sub hf_int
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  rw [integral_sub hneg_flog (hf_int.const_mul _), integral_sub hind_int hf_int,
    integral_neg, integral_const_mul, integral_indicator_const _ hS_meas, smul_eq_mul,
    hf_one, mul_one] at hint_le
  have hV_cancel : volume.real S * V⁻¹ = 1 := mul_inv_cancel₀ hV_pos.ne'
  change (-∫ a : E, f a * Real.log (f a)) - Real.log V ≤ volume.real S * V⁻¹ - 1 at hint_le
  change -∫ a : E, f a * Real.log (f a) ≤ Real.log V
  linarith

private lemma one_le_extendedDiffRenyiEntropy_of_pos {α : ℝ≥0∞} (h0 : α ≠ 0) (hα1 : α < 1)
    {μ : Measure E} [IsProbabilityMeasure μ] (hac : μ ≪ volume)
    (hb_ne_top : TauCeti.boltzmannEntropy volume μ ≠ ⊤)
    (hα_top : extendedDiffRenyiEntropy α (fun x ↦ (μ.rnDeriv volume x).toReal) ≠ ⊤) :
    extendedDiffRenyiEntropy 1 (fun x ↦ (μ.rnDeriv volume x).toReal) ≤
      extendedDiffRenyiEntropy α (fun x ↦ (μ.rnDeriv volume x).toReal) := by
  obtain ⟨_, hfm, _, hf_int, hf_one, _⟩ := rnDeriv_prob_props hac
  set f : E → ℝ := fun x ↦ (μ.rnDeriv volume x).toReal
  have hf0 : ∀ x, 0 ≤ f x := fun _ ↦ ENNReal.toReal_nonneg
  have htop : α ≠ ⊤ := ne_top_of_lt hα1
  have h1 : α ≠ 1 := hα1.ne
  rw [extendedDiffRenyiEntropy_of_ne h0 h1 htop] at hα_top ⊢
  set a := α.toReal
  have ha_pos : 0 < a := ENNReal.toReal_pos h0 htop
  have ha_lt1 : a < 1 := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).mpr hα1
  set Z_enn := ∫⁻ x : E, ENNReal.ofReal (f x) ^ a
  have hZ_top : Z_enn ≠ ⊤ := by
    intro hZt
    apply hα_top
    have hpos_inv : 0 < (1 - a)⁻¹ := inv_pos.mpr (by linarith)
    rw [hZt, ENNReal.log_top, EReal.coe_mul_top_of_pos hpos_inv]
  have hfa_int : Integrable (fun x : E ↦ (f x) ^ a) volume := by
    refine ⟨(hfm.pow_const a).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hf0 x) a)]
    have hfun : (fun x : E ↦ ENNReal.ofReal ((f x) ^ a)) = fun x ↦ ENNReal.ofReal (f x) ^ a :=
      funext fun x ↦ (ENNReal.ofReal_rpow_of_nonneg (hf0 x) ha_pos.le).symm
    rw [hfun]; exact lt_top_iff_ne_top.mpr hZ_top
  have hneg_ne_top : (∫⁻ x : E, ENNReal.ofReal (-(f x * Real.log (f x)))) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (b := ENNReal.ofReal ((1 - a)⁻¹) * Z_enn) ?_ ?_)
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x ↦ ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (hf0 x) ha_pos.le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith))]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hx1 : 1 ≤ f x
      · have hnonpos : -(f x * Real.log (f x)) ≤ 0 :=
          neg_nonpos.mpr (mul_nonneg (hf0 x) (Real.log_nonneg hx1))
        exact hnonpos.trans (mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg (hf0 x) a))
      · rcases eq_or_lt_of_le (hf0 x) with hx0 | hxpos
        · simp [← hx0, ha_pos.ne']
        · have hexp_le : (1 - a) * (-Real.log (f x)) ≤ (f x) ^ (a - 1) := by
            have h1_exp := Real.add_one_le_exp ((1 - a) * (-Real.log (f x)))
            rw [Real.rpow_def_of_pos hxpos]
            have harg : Real.log (f x) * (a - 1) = (1 - a) * (-Real.log (f x)) := by ring
            rw [harg]; linarith
          have hmul := mul_le_mul_of_nonneg_right hexp_le hxpos.le
          rw [← Real.rpow_add_one hxpos.ne' (a - 1), sub_add_cancel] at hmul
          exact (le_inv_mul_iff₀ (sub_pos.mpr ha_lt1)).mpr (by linarith)
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hZ_top)
  have hb_ne_bot : TauCeti.boltzmannEntropy volume μ ≠ ⊥ := fun hbb ↦
    hneg_ne_top (TauCeti.boltzmannEntropy_eq_bot_iff.mp hbb).2.2
  have hint_flog : Integrable (fun x : E ↦ f x * Real.log (f x)) volume :=
    (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hac).mpr
      ⟨hb_ne_top, hb_ne_bot⟩
  set Z : ℝ := ∫ x : E, (f x) ^ a
  have hZ_pos : 0 < Z := integral_rpow_pos_of_integral_eq_one hf0 hf_one hfa_int
  have hZ_eq : Z_enn = ENNReal.ofReal Z := by
    have hfun : (fun x : E ↦ ENNReal.ofReal (f x) ^ a) = fun x ↦ ENNReal.ofReal ((f x) ^ a) :=
      funext fun x ↦ ENNReal.ofReal_rpow_of_nonneg (hf0 x) ha_pos.le
    dsimp only [Z_enn]
    rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hfa_int
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hf0 x) a)]
  rw [hZ_eq, ENNReal.log_ofReal_of_pos hZ_pos,
    extendedDiffRenyiEntropy_one_of_integrable (Eventually.of_forall hf0) hfm.aemeasurable
      hint_flog, ← EReal.coe_mul, EReal.coe_le_coe_iff, shannonDiffEntropy_def]
  have hpt : ∀ x : E,
      (1 - a) * (-(f x * Real.log (f x))) - Real.log Z * f x ≤ Z⁻¹ * (f x) ^ a - f x := fun x ↦ by
    rcases eq_or_lt_of_le (hf0 x) with hx0 | hxpos
    · simp [← hx0, ha_pos.ne']
    · have hquo : 0 < (f x) ^ (a - 1) / Z := div_pos (Real.rpow_pos_of_pos hxpos _) hZ_pos
      have hlog_le := Real.log_le_sub_one_of_pos hquo
      rw [Real.log_div (Real.rpow_pos_of_pos hxpos _).ne' hZ_pos.ne',
        Real.log_rpow hxpos] at hlog_le
      have hmul := mul_le_mul_of_nonneg_left hlog_le hxpos.le
      have hrpow_mul : f x * ((f x) ^ (a - 1) / Z) = Z⁻¹ * (f x) ^ a := by
        rw [mul_div_assoc', mul_comm (f x), ← Real.rpow_add_one hxpos.ne' (a - 1),
          sub_add_cancel, div_eq_inv_mul]
      linarith
  have hneg_flog : Integrable (fun x : E ↦ -(f x * Real.log (f x))) volume := hint_flog.neg
  have hint_lhs : Integrable
      (fun x ↦ (1 - a) * (-(f x * Real.log (f x))) - Real.log Z * f x) volume :=
    (hneg_flog.const_mul _).sub (hf_int.const_mul _)
  have hint_rhs : Integrable (fun x ↦ Z⁻¹ * (f x) ^ a - f x) volume :=
    (hfa_int.const_mul _).sub hf_int
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  rw [integral_sub (hneg_flog.const_mul _) (hf_int.const_mul _),
    integral_sub (hfa_int.const_mul _) hf_int, integral_const_mul, integral_neg,
    integral_const_mul, integral_const_mul, hf_one, mul_one] at hint_le
  have hZ_cancel : Z⁻¹ * Z - 1 = 0 := by rw [inv_mul_cancel₀ hZ_pos.ne', sub_self]
  have hmain : (1 - a) * (-∫ x : E, f x * Real.log (f x)) ≤ Real.log Z := by linarith
  exact (le_inv_mul_iff₀ (sub_pos.mpr ha_lt1)).mpr hmain

/-- For every probability measure $\mu$ on $E$ and every $\alpha \le 1$,
$N_1(\mu) \le N_\alpha(\mu)$. -/
theorem one_le_diffRenyiEntropyPowerMeasure_of_le_one {α : ℝ≥0∞} (hα : α ≤ 1)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    diffRenyiEntropyPowerMeasure 1 μ ≤ diffRenyiEntropyPowerMeasure α μ := by
  by_cases hd : Module.finrank ℝ E = 0
  · simp [diffRenyiEntropyPowerMeasure_def, hd]
  by_cases hac : μ ≪ volume
  · rcases eq_or_lt_of_le hα with rfl | hα1
    · exact le_rfl
    rw [diffRenyiEntropyPowerMeasure_def, diffRenyiEntropyPowerMeasure_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h hd, ite_eq_right_iff.mpr fun h ↦ absurd h hd]
    have hc : (0 : ℝ) < 2 / (Module.finrank ℝ E : ℝ) :=
      div_pos two_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))
    refine EReal.exp_monotone (ereal_coe_mul_mono hc.le ?_)
    obtain ⟨_, _, _, _, _, hμf⟩ := rnDeriv_prob_props hac
    rw [diffRenyiEntropyMeasure_eq_extendedDiffRenyiEntropy_rnDeriv 1 hac,
      diffRenyiEntropyMeasure_eq_extendedDiffRenyiEntropy_rnDeriv α hac]
    by_cases h1_bot : extendedDiffRenyiEntropy 1 (fun x ↦ (μ.rnDeriv volume x).toReal) = ⊥
    · rw [h1_bot]; exact bot_le
    by_cases hα_top : extendedDiffRenyiEntropy α (fun x ↦ (μ.rnDeriv volume x).toReal) = ⊤
    · rw [hα_top]; exact le_top
    have hb_ne_top : TauCeti.boltzmannEntropy volume μ ≠ ⊤ := fun hbt ↦
      h1_bot (by rw [extendedDiffRenyiEntropy_one, hμf, hbt]; simp)
    by_cases h0 : α = 0
    · subst h0
      exact one_le_extendedDiffRenyiEntropy_zero hac hb_ne_top hα_top
    · exact one_le_extendedDiffRenyiEntropy_of_pos h0 hα1 hac hb_ne_top hα_top
  · simp [diffRenyiEntropyPowerMeasure_of_not_ac _ hac]

/-- Density-level upper comparison with Shannon entropy power: for any probability density $f$ on
$E$ and any $\beta \ge 1$, $N_\beta(f) \le N_1(f)$. -/
theorem varianceRenyiEntropyPower_le_one_of_one_le {β : ℝ≥0∞} (hβ : 1 ≤ β) {f : E → ℝ}
    (hf : IsProbabilityDensity f) :
    varianceRenyiEntropyPower β f ≤ varianceRenyiEntropyPower 1 f := by
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    hf.isProbabilityMeasure_withDensity
  rw [← diffRenyiEntropyPowerMeasure_withDensity_ofReal β hf.integrable.aemeasurable,
    ← diffRenyiEntropyPowerMeasure_withDensity_ofReal 1 hf.integrable.aemeasurable]
  exact diffRenyiEntropyPowerMeasure_le_one_of_one_le hβ _

/-- Density-level lower comparison with Shannon entropy power: for any probability density $f$ on
$E$ and any $\alpha \le 1$, $N_1(f) \le N_\alpha(f)$. -/
theorem one_le_varianceRenyiEntropyPower_of_le_one {α : ℝ≥0∞} (hα : α ≤ 1) {f : E → ℝ}
    (hf : IsProbabilityDensity f) :
    varianceRenyiEntropyPower 1 f ≤ varianceRenyiEntropyPower α f := by
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    hf.isProbabilityMeasure_withDensity
  rw [← diffRenyiEntropyPowerMeasure_withDensity_ofReal 1 hf.integrable.aemeasurable,
    ← diffRenyiEntropyPowerMeasure_withDensity_ofReal α hf.integrable.aemeasurable]
  exact one_le_diffRenyiEntropyPowerMeasure_of_le_one hα _

end OrderComparison

end InformationTheory
end
