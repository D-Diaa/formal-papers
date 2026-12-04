module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_2_1P1.BoundaryRepresentations

/-!
# `L^p(ℝ)` Boundary Isometric Embedding and Convergence for `H^p(ℂ_{<a})` (`1 ≤ p < ∞`)

This module establishes the `L^p(ℝ)` boundary norm identity, `L^p(ℝ)` radial/vertical
convergence, and canonical `ℂ`-linear isometric embedding of `Complex.LeftHalfPlaneHardySpace a p`
into `MeasureTheory.Lp ℂ (ENNReal.ofReal p) volume` for every `1 ≤ p < ∞` (`[Fact (1 ≤ p)]`),
together with non-surjectivity of the boundary embedding (Duren, *Theory of H^p Spaces*,
Chapter 11, Theorems 11.2–11.3):

1. **Poisson convolution contraction (`eLpNorm_poissonKernelRight_conv_le`)**:
   For `δ > 0`, `1 ≤ p`, and every `AEStronglyMeasurable` `f : ℝ → ℂ`,
   `eLpNorm (fun y ↦ ∫ t, Real.poissonKernelRight δ (y - t) • f t) (ENNReal.ofReal p) volume ≤
     eLpNorm f (ENNReal.ofReal p) volume`.
2. **Boundary `L^p(ℝ)` norm equality (`eLpNorm_boundaryFun_eq`, `norm_boundaryFun_eq`)**:
   `eLpNorm (boundaryFun Φ) (ENNReal.ofReal p) volume = leftHalfPlaneHardyENorm a p Φ` and
   `(eLpNorm (boundaryFun Φ) (ENNReal.ofReal p) volume).toReal = ‖Φ‖`.
3. **`L^p(ℝ)` boundary convergence (`tendsto_eLpNorm_vertical_sub_boundaryFun`)**:
   For every `Φ : LeftHalfPlaneHardySpace a p` (`1 ≤ p < ∞`), the vertical difference
   `fun y ↦ Φ (σ + i y) - boundaryFun Φ y` tends to `0` in `L^p(ℝ)` as `σ → a⁻`.
4. **Canonical `ℂ`-linear isometry (`boundaryLp`, `boundaryLpIsometry`, `boundaryLpCLM`)**:
   The boundary trace map `Φ ↦ boundaryLp Φ` is a `ℂ`-linear isometry from
   `LeftHalfPlaneHardySpace a p` onto a proper closed subspace of
   `Lp ℂ (ENNReal.ofReal p) volume` (`indicatorIccZeroOneLp_notMem_range_boundaryLpIsometry`).

## Main declarations

* `Complex.LeftHalfPlaneHardySpace.eLpNorm_poissonKernelRight_conv_le`: `L^p(ℝ)` contraction of
  convolution with `Real.poissonKernelRight δ` for `δ > 0` and `1 ≤ p`.
* `Complex.LeftHalfPlaneHardySpace.eLpNorm_boundaryFun_eq`,
  `Complex.LeftHalfPlaneHardySpace.norm_boundaryFun_eq`: exact `L^p(ℝ)` boundary norm identity on
  `H^p(ℂ_{<a})` for all `1 ≤ p < ∞`.
* `Complex.LeftHalfPlaneHardySpace.tendsto_eLpNorm_vertical_sub_boundaryFun`: `L^p(ℝ)` boundary
  convergence as `σ → a⁻` for all `1 ≤ p < ∞`.
* `Complex.LeftHalfPlaneHardySpace.boundaryLp`,
  `Complex.LeftHalfPlaneHardySpace.boundaryLpIsometry`,
  `Complex.LeftHalfPlaneHardySpace.boundaryLpCLM`,
  `Complex.LeftHalfPlaneHardySpace.tendsto_boundaryLp_vertical`: canonical `L^p(ℝ)` boundary
  trace embedding for `1 ≤ p < ∞`.
* `Complex.LeftHalfPlaneHardySpace.indicatorIccZeroOneLp`,
  `Complex.LeftHalfPlaneHardySpace.indicatorIccZeroOneLp_notMem_range_boundaryLpIsometry`:
  non-surjectivity witness showing the range of `boundaryLpIsometry a p` is proper in `L^p(ℝ)`.

## Source correspondence

Standalone reusable `L^p(ℝ)` boundary isometric embedding and convergence theory for
`H^p(ℂ_{<a})` (`1 ≤ p < ∞`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

namespace LeftHalfPlaneHardySpace

private lemma nhdsLT_neBot'''' (a : ℝ) : (𝓝[<] a).NeBot := nhdsWithin_Iio_neBot (le_refl a)

/-! ### Part 1: `L^p(ℝ)` Contraction of the Poisson Integral Operator -/

section PoissonContraction

private lemma lintegral_poissonKernelRight_sub_eq_one {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.poissonKernelRight δ (y - t)) = 1 := by
  have hsub : (fun t : ℝ ↦ ENNReal.ofReal (Real.poissonKernelRight δ (y - t))) =
      fun t : ℝ ↦ ENNReal.ofReal (Real.poissonKernelRight δ (t - y)) := by
    ext t; rw [← Real.poissonKernelRight_neg δ (y - t), neg_sub]
  rw [hsub, lintegral_sub_right_eq_self (fun t ↦ ENNReal.ofReal (Real.poissonKernelRight δ t)) y,
    ← ofReal_integral_eq_lintegral_ofReal (Real.integrable_poissonKernelRight hδ)
      (ae_of_all _ (Real.poissonKernelRight_nonneg hδ.le)),
    Real.integral_poissonKernelRight hδ, ENNReal.ofReal_one]

private lemma enorm_poissonKernelRight_conv_rpow_le {δ p : ℝ} (hδ : 0 < δ) (hp1 : 1 ≤ p)
    {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) (y : ℝ) :
    ‖∫ t : ℝ, Real.poissonKernelRight δ (y - t) • f t‖ₑ ^ p ≤
      ∫⁻ t : ℝ, ENNReal.ofReal (Real.poissonKernelRight δ (y - t)) * ‖f t‖ₑ ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hK_meas : Measurable (fun t : ℝ ↦ Real.poissonKernelRight δ (y - t)) :=
    (Real.continuous_poissonKernelRight hδ.ne').measurable.comp (measurable_const.sub measurable_id)
  have hK_nn : ∀ t : ℝ, 0 ≤ Real.poissonKernelRight δ (y - t) := fun t ↦
    Real.poissonKernelRight_nonneg hδ.le _
  have hpt_enorm : ∀ t : ℝ,
      ‖Real.poissonKernelRight δ (y - t) • f t‖ₑ =
        ENNReal.ofReal (Real.poissonKernelRight δ (y - t)) * ‖f t‖ₑ := fun t ↦ by
    rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hK_nn t)]
  by_cases hp_eq1 : (1 : ℝ) = p
  · subst hp_eq1
    simp only [ENNReal.rpow_one]
    calc ‖∫ t : ℝ, Real.poissonKernelRight δ (y - t) • f t‖ₑ
        ≤ ∫⁻ t : ℝ, ‖Real.poissonKernelRight δ (y - t) • f t‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ t : ℝ, ENNReal.ofReal (Real.poissonKernelRight δ (y - t)) * ‖f t‖ₑ :=
          lintegral_congr hpt_enorm
  · have hp_gt1 : 1 < p := lt_of_le_of_ne hp1 hp_eq1
    set r : ℝ := p / (p - 1)
    have hr_gt1 : 1 < r := by dsimp [r]; rw [lt_div_iff₀ (by linarith)]; linarith
    have hr_pos : 0 < r := by linarith
    have hinv_sum : 1 / p + 1 / r = 1 := by
      dsimp [r]; rw [one_div_div]; field_simp [hp_pos.ne']; ring
    let u : ℝ → ℂ := fun t ↦ ((Real.poissonKernelRight δ (y - t) ^ (1 / p) : ℝ) : ℂ) * f t
    let v : ℝ → ℂ := fun t ↦ ((Real.poissonKernelRight δ (y - t) ^ (1 / r) : ℝ) : ℂ)
    have hu_meas : AEStronglyMeasurable u volume :=
      (Complex.continuous_ofReal.measurable.comp
        (hK_meas.pow_const (1 / p))).aestronglyMeasurable.mul hf
    have hv_meas : AEStronglyMeasurable v volume :=
      (Complex.continuous_ofReal.measurable.comp
        (hK_meas.pow_const (1 / r))).aestronglyMeasurable
    have huv : ∀ t : ℝ, Real.poissonKernelRight δ (y - t) • f t = u t * v t := fun t ↦ by
      dsimp [u, v]
      rw [mul_right_comm, ← Complex.ofReal_mul,
        ← Real.rpow_add (Real.poissonKernelRight_pos hδ (y - t)), hinv_sum, Real.rpow_one]
    have hht : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal r) (ENNReal.ofReal 1) :=
      ⟨by
        rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos hr_pos,
          ENNReal.ofReal_one, inv_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← one_div, ← one_div, hinv_sum, ENNReal.ofReal_one]⟩
    have hv_eLp : eLpNorm v (ENNReal.ofReal r) volume = 1 := by
      rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_ne_zero_iff.mpr hr_pos) ENNReal.ofReal_ne_top hv_meas,
        eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hr_pos.le]
      have hv_lint : ∫⁻ t : ℝ, ‖v t‖ₑ ^ r =
          ∫⁻ t : ℝ, ENNReal.ofReal (Real.poissonKernelRight δ (y - t)) := by
        refine lintegral_congr fun t ↦ ?_
        dsimp [v]
        rw [← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (hK_nn t) _),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hK_nn t) _) hr_pos.le,
          ← Real.rpow_mul (hK_nn t), one_div_mul_cancel hr_pos.ne', Real.rpow_one]
      rw [hv_lint, lintegral_poissonKernelRight_sub_eq_one hδ y, ENNReal.one_rpow]
    have hu_eLp : eLpNorm u (ENNReal.ofReal p) volume =
        (∫⁻ t : ℝ, ENNReal.ofReal (Real.poissonKernelRight δ (y - t)) * ‖f t‖ₑ ^ p) ^ (1 / p) := by
      rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_ne_zero_iff.mpr hp_pos) ENNReal.ofReal_ne_top hu_meas,
        eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le]
      congr 1
      refine lintegral_congr fun t ↦ ?_
      dsimp [u]
      rw [eNorm_mul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (hK_nn t) _),
        ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hK_nn t) _) hp_pos.le,
        ← Real.rpow_mul (hK_nn t), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hmul := MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
      (μ := volume) (p := ENNReal.ofReal p) (q := ENNReal.ofReal r) (r := ENNReal.ofReal 1)
      (fun x w : ℂ ↦ x * w) 1 continuous_mul hu_meas hv_meas (.of_forall fun _ ↦ by simp)
    have h1_eq : eLpNorm (fun x ↦ u x * v x) 1 volume = ∫⁻ x, ‖(u * v) x‖ₑ :=
      eLpNorm_one_eq_lintegral_eNorm (hu_meas.mul hv_meas)
    rw [ENNReal.coe_one, one_mul, ENNReal.ofReal_one, h1_eq, hu_eLp, hv_eLp, mul_one] at hmul
    dsimp only [Pi.mul_apply] at hmul
    have hbase : ‖∫ t : ℝ, Real.poissonKernelRight δ (y - t) • f t‖ₑ ≤
        (∫⁻ t : ℝ, ENNReal.ofReal (Real.poissonKernelRight δ (y - t)) * ‖f t‖ₑ ^ p) ^ (1 / p) :=
      (eNorm_integral_le_lintegral_eNorm _).trans
        ((lintegral_congr fun t ↦ by rw [huv t]).le.trans hmul)
    calc ‖∫ t : ℝ, Real.poissonKernelRight δ (y - t) • f t‖ₑ ^ p
        ≤ ((∫⁻ t : ℝ, ENNReal.ofReal (Real.poissonKernelRight δ (y - t)) * ‖f t‖ₑ ^ p) ^
            (1 / p)) ^ p := ENNReal.rpow_le_rpow hbase hp_pos.le
      _ = ∫⁻ t : ℝ, ENNReal.ofReal (Real.poissonKernelRight δ (y - t)) * ‖f t‖ₑ ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]

/-- **`L^p(ℝ)` contraction of the right half-plane Poisson integral operator** for `δ > 0` and
`1 ≤ p < ∞`: convolving any `AEStronglyMeasurable` function `f : ℝ → ℂ` with
`Real.poissonKernelRight δ` does not increase `eLpNorm · (ENNReal.ofReal p) volume`. -/
theorem eLpNorm_poissonKernelRight_conv_le {δ p : ℝ} (hδ : 0 < δ) (hp1 : 1 ≤ p)
    {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun y : ℝ ↦ ∫ t : ℝ, Real.poissonKernelRight δ (y - t) • f t)
        (ENNReal.ofReal p) volume ≤
      eLpNorm f (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have h2 : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ Real.poissonKernelRight δ (q.1 - q.2) • f q.2)
      (volume.prod volume) :=
    ((Real.continuous_poissonKernelRight hδ.ne').comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable.smul hf.comp_snd
  have hconv_meas : AEStronglyMeasurable
      (fun y : ℝ ↦ ∫ t : ℝ, Real.poissonKernelRight δ (y - t) • f t) volume :=
    h2.integral_prod_right'
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_ne_zero_iff.mpr hp_pos) ENNReal.ofReal_ne_top hconv_meas,
    eLpNorm'_eq_lintegral_eNorm,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_ne_zero_iff.mpr hp_pos) ENNReal.ofReal_ne_top hf,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hK_meas2 : Measurable
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal (Real.poissonKernelRight δ (q.1 - q.2))) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_poissonKernelRight hδ.ne').measurable.comp
        (measurable_fst.sub measurable_snd))
  have hf_meas : AEMeasurable (fun t : ℝ ↦ ‖f t‖ₑ ^ p) volume :=
    hf.eNorm.pow_const p
  have hswap : ∫⁻ y : ℝ, ∫⁻ t : ℝ,
        ENNReal.ofReal (Real.poissonKernelRight δ (y - t)) * ‖f t‖ₑ ^ p =
      ∫⁻ t : ℝ, ‖f t‖ₑ ^ p := by
    rw [lintegral_lintegral_swap (hK_meas2.aemeasurable.mul hf_meas.comp_snd)]
    refine lintegral_congr fun t ↦ ?_
    have hm_t : Measurable (fun y : ℝ ↦ ENNReal.ofReal (Real.poissonKernelRight δ (y - t))) :=
      ENNReal.measurable_ofReal.comp
        ((Real.continuous_poissonKernelRight hδ.ne').measurable.comp
          (measurable_id.sub measurable_const))
    calc ∫⁻ y : ℝ, ENNReal.ofReal (Real.poissonKernelRight δ (y - t)) * ‖f t‖ₑ ^ p
        = (∫⁻ y : ℝ, ENNReal.ofReal (Real.poissonKernelRight δ (y - t))) * ‖f t‖ₑ ^ p :=
          lintegral_mul_const _ hm_t
      _ = (∫⁻ y : ℝ, ENNReal.ofReal (Real.poissonKernelRight δ (t - y))) * ‖f t‖ₑ ^ p := by
          simp_rw [← Real.poissonKernelRight_neg δ (_ - t), neg_sub]
      _ = 1 * ‖f t‖ₑ ^ p := by rw [lintegral_poissonKernelRight_sub_eq_one hδ t]
      _ = ‖f t‖ₑ ^ p := one_mul _
  exact (lintegral_mono (enorm_poissonKernelRight_conv_rpow_le hδ hp1 hf)).trans_eq hswap

end PoissonContraction

/-! ### Part 2: Exact `L^p(ℝ)` Boundary Norm Identity and `L^p(ℝ)` Boundary Convergence -/

section BoundaryNormAndConvergence

variable {a p : ℝ}

/-- **`L^p(ℝ)` boundary `eLpNorm` identity on `H^p(ℂ_{<a})` for ALL `1 ≤ p < ∞`**:
`eLpNorm (boundaryFun Φ) (ENNReal.ofReal p) volume = leftHalfPlaneHardyENorm a p Φ`. -/
theorem eLpNorm_boundaryFun_eq [hp : Fact (1 ≤ p)] (Φ : LeftHalfPlaneHardySpace a p) :
    eLpNorm (boundaryFun Φ) (ENNReal.ofReal p) volume = leftHalfPlaneHardyENorm a p Φ := by
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one hp.out⟩
  refine le_antisymm (eLpNorm_boundaryFun_le Φ) ?_
  rw [leftHalfPlaneHardyENorm_def]
  refine iSup_le fun ⟨σ, hσ⟩ ↦ ?_
  have hconv : (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) =
      fun y : ℝ ↦ ∫ t : ℝ, Real.poissonKernelRight (a - σ) (y - t) • boundaryFun Φ t := by
    ext y
    simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add] using
      Φ.eq_integral_poissonKernelRight_boundaryFun (z := (σ : ℂ) + (y : ℂ) * I)
        (by simpa using hσ)
  rw [hconv]
  exact eLpNorm_poissonKernelRight_conv_le (sub_pos.mpr hσ) hp.out
    (aestronglyMeasurable_boundaryFun Φ)

/-- **`L^p(ℝ)` boundary norm identity on `H^p(ℂ_{<a})` for ALL `1 ≤ p < ∞`**:
`(eLpNorm (boundaryFun Φ) (ENNReal.ofReal p) volume).toReal = ‖Φ‖`. -/
theorem norm_boundaryFun_eq [Fact (1 ≤ p)] (Φ : LeftHalfPlaneHardySpace a p) :
    (eLpNorm (boundaryFun Φ) (ENNReal.ofReal p) volume).toReal = ‖Φ‖ := by
  rw [eLpNorm_boundaryFun_eq Φ, norm_eq_toReal]

private lemma integrable_inv_one_add_sq : Integrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) volume := by
  have h1 := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
    (by simp only [Module.finrank_self, Nat.cast_one]; norm_num :
      (Module.finrank ℝ ℝ : ℝ) < (2 : ℝ))
  exact h1.congr (ae_of_all _ fun u ↦ by
    simp only [Real.norm_eq_abs, sq_abs]
    norm_num; rw [Real.rpow_neg_one])

private lemma integrable_poissonKernelRight_smul {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℂ}
    (hg : Integrable g volume) (y : ℝ) :
    Integrable (fun t : ℝ ↦ Real.poissonKernelRight δ (y - t) • g t) volume := by
  have hK : Continuous (fun t : ℝ ↦ ((Real.poissonKernelRight δ (y - t) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((Real.continuous_poissonKernelRight hδ.ne').comp (continuous_const.sub continuous_id))
  refine (hg.bdd_mul (c := (Real.pi * δ)⁻¹) hK.aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)).congr
    (ae_of_all _ fun t ↦ by simp only [Complex.real_smul])
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.poissonKernelRight_nonneg hδ.le _)]
  exact Real.poissonKernelRight_le_inv_pi_mul hδ _

private lemma continuous_poissonKernelRight_conv {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℂ}
    (hg_cont : Continuous g) (hg_int : Integrable g volume) :
    Continuous (fun y : ℝ ↦ ∫ t : ℝ, Real.poissonKernelRight δ (y - t) • g t) := by
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
  refine continuousAt_of_dominated (bound := fun t : ℝ ↦ (Real.pi * δ)⁻¹ * ‖g t‖)
    ?_ ?_ (hg_int.norm.const_mul _) ?_
  · exact Eventually.of_forall fun y ↦
      (((Real.continuous_poissonKernelRight hδ.ne').comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
        hg_cont.aestronglyMeasurable)
  · refine Eventually.of_forall fun y ↦ ae_of_all _ fun t ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.poissonKernelRight_nonneg hδ.le _)]
    exact mul_le_mul_of_nonneg_right (Real.poissonKernelRight_le_inv_pi_mul hδ _) (norm_nonneg _)
  · exact ae_of_all _ fun t ↦
      ((Real.continuous_poissonKernelRight hδ.ne').continuousAt.comp
        (continuousAt_id.sub continuousAt_const)).smul continuousAt_const

private lemma tendsto_poissonKernelRight_conv_compactSupport_eLpNorm {p : ℝ} (hp1 : 1 ≤ p)
    {g : ℝ → ℂ} (hg_cont : Continuous g) (hg_cs : HasCompactSupport g) :
    Tendsto (fun δ : ℝ ↦
        eLpNorm (fun y : ℝ ↦ (∫ t : ℝ, Real.poissonKernelRight δ (y - t) • g t) - g y)
          (ENNReal.ofReal p) volume)
      (𝓝[>] 0) (𝓝 0) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_cs
  obtain ⟨M₀, hM₀⟩ := hg_cs.exists_bound_of_continuous hg_cont
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := by positivity
  have hM_bd : ∀ x : ℝ, ‖g x‖ ≤ M := fun x ↦ (hM₀ x).trans (le_max_left _ _)
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_ball (0 : ℝ)).mp hg_cs.isBounded
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := by positivity
  have hR_supp : ∀ x : ℝ, R < |x| → g x = 0 := fun x hx ↦ by
    by_contra hgx
    have hx_mem : x ∈ tsupport g := subset_tsupport g (Function.mem_support.mpr hgx)
    have hball := hR₀ hx_mem
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
    linarith [le_max_left R₀ 1]
  have huc : UniformContinuous g := hg_cs.uniformContinuous_of_continuous hg_cont
  let I₁ : ℝ := ∫ u : ℝ, (1 + u ^ 2)⁻¹
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun u ↦ inv_nonneg.mpr (by positivity)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ENNReal.ofReal ε₀ ≤ ε := by
    by_cases htop : ε = ⊤
    · subst htop; exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' htop),
        (ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)).trans_eq
          (ENNReal.ofReal_toReal htop)⟩
  let η : ℝ := ε₀ / 2
  have hη_pos : 0 < η := half_pos hε₀_pos
  -- Step 1: Interior interval `K = [-2R, 2R]` of finite measure `4R`
  let K : Set ℝ := Set.Icc (-(2 * R)) (2 * R)
  have hK_meas : MeasurableSet K := measurableSet_Icc
  have hK_vol : volume K = ENNReal.ofReal (4 * R) := by
    rw [Real.volume_Icc]; congr 1; ring
  let μK : ℝ := (4 * R) ^ (1 / p)
  have hμK_pos : 0 < μK := Real.rpow_pos_of_pos (by positivity) _
  have hμK_vol : volume K ^ (1 / p) = ENNReal.ofReal μK := by
    rw [hK_vol, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  obtain ⟨r, hr_pos, hr_uc⟩ := Metric.uniformContinuous_iff.mp huc (η / (2 * μK)) (by positivity)
  let Ctail_in : ℝ := 2 * M * (1 + r ^ 2) * (I₁ + 1) / (Real.pi * r ^ 2)
  have hCtail_in_pos : 0 < Ctail_in := by positivity
  let δ₁ : ℝ := min 1 (η / (2 * μK * Ctail_in))
  have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (by positivity)
  -- Step 2: Exterior tail bound on `Kᶜ`
  have htail_int : Integrable (fun y : ℝ ↦ (y ^ 2)⁻¹) (volume.restrict Kᶜ) := by
    refine (integrable_inv_one_add_sq.mul_const 2).restrict.mono'
      ((measurable_id.pow_const 2).inv.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem hK_meas.compl fun y hy ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hy
    have hy_abs : 2 * R < |y| := by
      rcases hy with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h2
    have hy_ge1 : 1 ≤ y ^ 2 := by
      have : 1 ≤ |y| := by linarith [le_max_right R₀ 1]
      nlinarith [sq_abs y]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg y))]
    calc (y ^ 2)⁻¹ = 2 * (2 * y ^ 2)⁻¹ := by field_simp [show y ^ 2 ≠ 0 by positivity]
      _ ≤ 2 * (1 + y ^ 2)⁻¹ := by gcongr; linarith
      _ = (1 + y ^ 2)⁻¹ * 2 := mul_comm _ _
  have htail_eLp_ne_top :
      eLpNorm (fun y : ℝ ↦ (y ^ 2)⁻¹) (ENNReal.ofReal p) (volume.restrict Kᶜ) ≠ ⊤ := by
    by_cases hp_eq1 : (1 : ℝ) = p
    · subst hp_eq1
      rw [ENNReal.ofReal_one]
      exact (memLp_one_iff_integrable.mpr htail_int).eLpNorm_lt_top.ne
    · have hp_gt1 : 1 < p := lt_of_le_of_ne hp1 hp_eq1
      have h_all : Integrable (fun y : ℝ ↦ (1 + y ^ 2) ^ (-(2 * p) / 2)) volume := by
        have h1 := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
          (by simp only [Module.finrank_self, Nat.cast_one]; linarith :
            (Module.finrank ℝ ℝ : ℝ) < 2 * p)
        exact h1.congr (ae_of_all _ fun y ↦ by simp [Real.norm_eq_abs, sq_abs])
      have h_pow_int : Integrable (fun y : ℝ ↦ ((y ^ 2)⁻¹) ^ p) (volume.restrict Kᶜ) := by
        refine (h_all.mul_const (2 ^ p)).restrict.mono'
          (((measurable_id.pow_const 2).inv.pow_const p).aestronglyMeasurable) ?_
        refine ae_restrict_of_forall_mem hK_meas.compl fun y hy ↦ ?_
        rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hy
        have hy_abs : 2 * R < |y| := by
          rcases hy with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact h2
        have hy_ge1 : 1 ≤ y ^ 2 := by
          have : 1 ≤ |y| := by linarith [le_max_right R₀ 1]
          nlinarith [sq_abs y]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (sq_nonneg y)) _)]
        have hpow : (1 + y ^ 2) ^ (-(2 * p) / 2) = ((1 + y ^ 2)⁻¹) ^ p := by
          have : -(2 * p) / 2 = -p := by ring
          rw [this, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity)]
        rw [hpow, ← Real.mul_rpow (by positivity) (by positivity)]
        refine Real.rpow_le_rpow (by positivity) ?_ hp_pos.le
        calc (y ^ 2)⁻¹ = 2 * (2 * y ^ 2)⁻¹ := by field_simp [show y ^ 2 ≠ 0 by positivity]
          _ ≤ 2 * (1 + y ^ 2)⁻¹ := by gcongr; linarith
          _ = (1 + y ^ 2)⁻¹ * 2 := mul_comm _ _
      have hmeas_sq : AEStronglyMeasurable (fun y : ℝ ↦ (y ^ 2)⁻¹) (volume.restrict Kᶜ) :=
        (measurable_id.pow_const 2).inv.aestronglyMeasurable
      rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_ne_zero_iff.mpr hp_pos) ENNReal.ofReal_ne_top
          hmeas_sq, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le]
      have hlint_eq : (∫⁻ y in Kᶜ, ‖(y ^ 2)⁻¹‖ₑ ^ p) =
          ENNReal.ofReal (∫ y in Kᶜ, ((y ^ 2)⁻¹) ^ p) := by
        rw [ofReal_integral_eq_lintegral_ofReal h_pow_int
          (ae_of_all _ fun y ↦ Real.rpow_nonneg (inv_nonneg.mpr (sq_nonneg y)) _)]
        refine lintegral_congr fun y ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg y)),
          ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (sq_nonneg y)) hp_pos.le]
      rw [hlint_eq]
      exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne
  let Ctail : ℝ := (eLpNorm (fun y : ℝ ↦ (y ^ 2)⁻¹) (ENNReal.ofReal p) (volume.restrict Kᶜ)).toReal
  let Cext : ℝ := 8 * R * M / Real.pi * (Ctail + 1)
  have hCext_pos : 0 < Cext := by positivity
  let δ₂ : ℝ := η / Cext
  have hδ₂_pos : 0 < δ₂ := by positivity
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁_pos hδ₂_pos)] with δ hδ_mem
  have hδ_pos : 0 < δ := hδ_mem.1
  have hδ_lt₁ : δ < δ₁ := lt_of_lt_of_le hδ_mem.2 (min_le_left _ _)
  have hδ_lt₂ : δ < δ₂ := lt_of_lt_of_le hδ_mem.2 (min_le_right _ _)
  let D : ℝ → ℂ := fun y ↦ (∫ t : ℝ, Real.poissonKernelRight δ (y - t) • g t) - g y
  have hD_cont : Continuous D := by
    have hD_eq_sub : D = (fun y : ℝ ↦ ∫ t : ℝ, Real.poissonKernelRight δ (y - t) • g t) - g := by
      ext y; rfl
    rw [hD_eq_sub]
    exact (continuous_poissonKernelRight_conv hδ_pos hg_cont hg_int).sub hg_cont
  -- Bound on `K = [-2R, 2R]`
  have hD_unif : ∀ y : ℝ, ‖D y‖ ≤ η / μK := fun y ↦ by
    have hK_int_y : Integrable (fun t : ℝ ↦ Real.poissonKernelRight δ (y - t)) volume := by
      have hsub : (fun t : ℝ ↦ Real.poissonKernelRight δ (y - t)) =
          fun t : ℝ ↦ Real.poissonKernelRight δ (t - y) := by
        ext t; rw [← Real.poissonKernelRight_neg δ (y - t), neg_sub]
      rw [hsub]; exact (Real.integrable_poissonKernelRight hδ_pos).comp_sub_right y
    have hK_int_one : ∫ t : ℝ, Real.poissonKernelRight δ (y - t) = 1 := by
      have hsub : (fun t : ℝ ↦ Real.poissonKernelRight δ (y - t)) =
          fun t : ℝ ↦ Real.poissonKernelRight δ (t - y) := by
        ext t; rw [← Real.poissonKernelRight_neg δ (y - t), neg_sub]
      rw [hsub, integral_sub_right_eq_self (Real.poissonKernelRight δ) y,
        Real.integral_poissonKernelRight hδ_pos]
    have hD_eq : D y = ∫ t : ℝ, Real.poissonKernelRight δ (y - t) • (g t - g y) := by
      have hi1 := integrable_poissonKernelRight_smul hδ_pos hg_int y
      have hi2 : Integrable (fun t : ℝ ↦ Real.poissonKernelRight δ (y - t) • g y) volume :=
        hK_int_y.smul_const (g y)
      dsimp only [D]
      have hsub_int : (fun t : ℝ ↦ Real.poissonKernelRight δ (y - t) • (g t - g y)) =
          fun t : ℝ ↦ Real.poissonKernelRight δ (y - t) • g t -
            Real.poissonKernelRight δ (y - t) • g y := by
        ext t; exact smul_sub _ _ _
      rw [hsub_int, integral_sub hi1 hi2, integral_smul_const, hK_int_one, one_smul]
    have hnorm_int :
        Integrable (fun t : ℝ ↦ Real.poissonKernelRight δ (y - t) * ‖g t - g y‖) volume := by
      refine (hK_int_y.mul_const (2 * M)).mono'
        (((Real.continuous_poissonKernelRight hδ_pos.ne').comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          (hg_cont.sub continuous_const).norm.aestronglyMeasurable) ?_
      refine ae_of_all _ fun t ↦ ?_
      rw [Real.norm_of_nonneg
        (mul_nonneg (Real.poissonKernelRight_nonneg hδ_pos.le _) (norm_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (Real.poissonKernelRight_nonneg hδ_pos.le _)
      calc ‖g t - g y‖ ≤ ‖g t‖ + ‖g y‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hM_bd t) (hM_bd y)
        _ = 2 * M := by ring
    have hsplit : ∫ t : ℝ, Real.poissonKernelRight δ (y - t) * ‖g t - g y‖ =
        (∫ t in Metric.ball y r, Real.poissonKernelRight δ (y - t) * ‖g t - g y‖) +
          ∫ t in (Metric.ball y r)ᶜ, Real.poissonKernelRight δ (y - t) * ‖g t - g y‖ :=
      (integral_add_compl measurableSet_ball hnorm_int).symm
    have hball_le : (∫ t in Metric.ball y r, Real.poissonKernelRight δ (y - t) * ‖g t - g y‖) ≤
        η / (2 * μK) := by
      calc (∫ t in Metric.ball y r, Real.poissonKernelRight δ (y - t) * ‖g t - g y‖)
          ≤ ∫ t in Metric.ball y r, Real.poissonKernelRight δ (y - t) * (η / (2 * μK)) := by
            refine setIntegral_mono_on hnorm_int.integrableOn (hK_int_y.mul_const _).integrableOn
              measurableSet_ball fun t ht ↦ ?_
            have hdist : ‖g t - g y‖ ≤ η / (2 * μK) := by
              rw [← dist_eq_norm]; exact (hr_uc ht).le
            exact mul_le_mul_of_nonneg_left hdist (Real.poissonKernelRight_nonneg hδ_pos.le _)
        _ = (∫ t in Metric.ball y r, Real.poissonKernelRight δ (y - t)) * (η / (2 * μK)) :=
            integral_mul_const _ _
        _ ≤ 1 * (η / (2 * μK)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (setIntegral_le_integral hK_int_y
              (ae_of_all _ fun t ↦ Real.poissonKernelRight_nonneg hδ_pos.le (y - t))).trans_eq
              hK_int_one
        _ = η / (2 * μK) := one_mul _
    have hcompl_le : (∫ t in (Metric.ball y r)ᶜ, Real.poissonKernelRight δ (y - t) * ‖g t - g y‖) ≤
        η / (2 * μK) := by
      let c_out : ℝ := 2 * M * (δ * (1 + r ^ 2) / (Real.pi * r ^ 2))
      have hint_dom : Integrable (fun t : ℝ ↦ c_out * (1 + (y - t) ^ 2)⁻¹) volume := by
        rw [show (fun t : ℝ ↦ c_out * (1 + (y - t) ^ 2)⁻¹) =
            fun t : ℝ ↦ c_out * (1 + (t - y) ^ 2)⁻¹ by ext t; ring_nf]
        exact (integrable_inv_one_add_sq.comp_sub_right y).const_mul c_out
      have hdom_int : ∫ t : ℝ, c_out * (1 + (y - t) ^ 2)⁻¹ = c_out * I₁ := by
        rw [integral_const_mul]
        congr 1
        have hsub : (fun t : ℝ ↦ (1 + (y - t) ^ 2)⁻¹) = fun t : ℝ ↦ (1 + (t - y) ^ 2)⁻¹ := by
          ext t; ring_nf
        rw [hsub, integral_sub_right_eq_self (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) y]
      have hpt_compl : ∀ t ∈ (Metric.ball y r)ᶜ,
          Real.poissonKernelRight δ (y - t) * ‖g t - g y‖ ≤ c_out * (1 + (y - t) ^ 2)⁻¹ := by
        intro t ht
        rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, Real.dist_eq, abs_sub_comm] at ht
        have hr_sq : r ^ 2 ≤ (y - t) ^ 2 := by
          have : r ≤ |y - t| := ht
          nlinarith [sq_abs (y - t)]
        have hden_ge : r ^ 2 * (1 + (y - t) ^ 2) ≤ (1 + r ^ 2) * (δ ^ 2 + (y - t) ^ 2) := by
          nlinarith [sq_nonneg δ, sq_nonneg r]
        have hk_le : Real.poissonKernelRight δ (y - t) ≤
            (δ * (1 + r ^ 2) / (Real.pi * r ^ 2)) * (1 + (y - t) ^ 2)⁻¹ := by
          rw [Real.poissonKernelRight_apply]
          have hden_pos : 0 < Real.pi * (δ ^ 2 + (y - t) ^ 2) := by positivity
          have hden2_pos : 0 < Real.pi * r ^ 2 * (1 + (y - t) ^ 2) := by positivity
          calc δ / (Real.pi * (δ ^ 2 + (y - t) ^ 2))
              ≤ δ * (1 + r ^ 2) / (Real.pi * r ^ 2 * (1 + (y - t) ^ 2)) := by
                rw [div_le_div_iff₀ hden_pos hden2_pos]
                have hpi_mul : Real.pi * (r ^ 2 * (1 + (y - t) ^ 2)) ≤
                    Real.pi * ((1 + r ^ 2) * (δ ^ 2 + (y - t) ^ 2)) :=
                  mul_le_mul_of_nonneg_left hden_ge Real.pi_pos.le
                nlinarith [hδ_pos]
            _ = (δ * (1 + r ^ 2) / (Real.pi * r ^ 2)) * (1 + (y - t) ^ 2)⁻¹ := by
                field_simp [Real.pi_ne_zero, hr_pos.ne',
                  (show 1 + (y - t) ^ 2 ≠ 0 by positivity)]
        have hdiff_le : ‖g t - g y‖ ≤ 2 * M := by
          calc ‖g t - g y‖ ≤ ‖g t‖ + ‖g y‖ := norm_sub_le _ _
            _ ≤ M + M := add_le_add (hM_bd t) (hM_bd y)
            _ = 2 * M := by ring
        calc Real.poissonKernelRight δ (y - t) * ‖g t - g y‖
            ≤ ((δ * (1 + r ^ 2) / (Real.pi * r ^ 2)) * (1 + (y - t) ^ 2)⁻¹) * (2 * M) :=
              mul_le_mul hk_le hdiff_le (norm_nonneg _) (by positivity)
          _ = c_out * (1 + (y - t) ^ 2)⁻¹ := by dsimp [c_out]; ring
      calc (∫ t in (Metric.ball y r)ᶜ, Real.poissonKernelRight δ (y - t) * ‖g t - g y‖)
          ≤ ∫ t in (Metric.ball y r)ᶜ, c_out * (1 + (y - t) ^ 2)⁻¹ :=
            setIntegral_mono_on hnorm_int.integrableOn hint_dom.integrableOn
              measurableSet_ball.compl hpt_compl
        _ ≤ ∫ t : ℝ, c_out * (1 + (y - t) ^ 2)⁻¹ :=
            setIntegral_le_integral hint_dom (ae_of_all _ fun t ↦ by positivity)
        _ = c_out * I₁ := hdom_int
        _ ≤ δ * Ctail_in := by
            dsimp [c_out, Ctail_in]
            have hle_I : I₁ ≤ I₁ + 1 := le_add_of_nonneg_right zero_le_one
            have hnn : 0 ≤ 2 * M * (δ * (1 + r ^ 2) / (Real.pi * r ^ 2)) := by positivity
            calc 2 * M * (δ * (1 + r ^ 2) / (Real.pi * r ^ 2)) * I₁
                ≤ 2 * M * (δ * (1 + r ^ 2) / (Real.pi * r ^ 2)) * (I₁ + 1) :=
                  mul_le_mul_of_nonneg_left hle_I hnn
              _ = δ * (2 * M * (1 + r ^ 2) * (I₁ + 1) / (Real.pi * r ^ 2)) := by
                  field_simp [Real.pi_ne_zero, hr_pos.ne']
        _ ≤ η / (2 * μK) := by
            have hδ_bound : δ ≤ η / (2 * μK * Ctail_in) :=
              le_trans hδ_lt₁.le (min_le_right _ _)
            calc δ * Ctail_in ≤ (η / (2 * μK * Ctail_in)) * Ctail_in :=
                  mul_le_mul_of_nonneg_right hδ_bound (by positivity)
              _ = η / (2 * μK) := by field_simp [hμK_pos.ne', hCtail_in_pos.ne']
    calc ‖D y‖ = ‖∫ t : ℝ, Real.poissonKernelRight δ (y - t) • (g t - g y)‖ := by rw [hD_eq]
      _ ≤ ∫ t : ℝ, ‖Real.poissonKernelRight δ (y - t) • (g t - g y)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ t : ℝ, Real.poissonKernelRight δ (y - t) * ‖g t - g y‖ := by
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg (Real.poissonKernelRight_nonneg hδ_pos.le _)]
      _ ≤ η / (2 * μK) + η / (2 * μK) := by rw [hsplit]; exact add_le_add hball_le hcompl_le
      _ = η / μK := by ring
  have heLp_K : eLpNorm D (ENNReal.ofReal p) (volume.restrict K) ≤ ENNReal.ofReal η := by
    have hK_ne0 : volume.restrict K ≠ 0 := by
      intro h0
      have hv0 : volume K = 0 := by
        simpa [Measure.restrict_apply_univ] using congrArg (fun m : Measure ℝ ↦ m univ) h0
      rw [hK_vol] at hv0
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne' hv0
    calc eLpNorm D (ENNReal.ofReal p) (volume.restrict K)
        ≤ eLpNorm (fun _ : ℝ ↦ (η / μK : ℝ)) (ENNReal.ofReal p) (volume.restrict K) :=
          eLpNorm_mono_real hD_cont.aestronglyMeasurable hD_unif
      _ = ENNReal.ofReal (η / μK) * volume K ^ (1 / p) := by
          rw [eLpNorm_const (η / μK) (ENNReal.ofReal_ne_zero_iff.mpr hp_pos) hK_ne0,
            Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity : 0 ≤ η / μK),
            Measure.restrict_apply_univ, ENNReal.toReal_ofReal hp_pos.le]
      _ = ENNReal.ofReal (η / μK) * ENNReal.ofReal μK := by rw [hμK_vol]
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ η hμK_pos.ne']
  -- Bound on `Kᶜ`
  have hD_ext : ∀ y ∈ Kᶜ, ‖D y‖ ≤ (8 * R * M / Real.pi * δ) * (y ^ 2)⁻¹ := by
    intro y hy
    rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hy
    have hy_abs : 2 * R < |y| := by
      rcases hy with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h2
    have hgy0 : g y = 0 := hR_supp y (by linarith)
    have hD_eq_y : D y = ∫ t : ℝ, Real.poissonKernelRight δ (y - t) • g t := by
      dsimp only [D]; rw [hgy0]; exact sub_zero (∫ t : ℝ, Real.poissonKernelRight δ (y - t) • g t)
    let J : Set ℝ := Set.Icc (-R) R
    have hJ_vol : volume J = ENNReal.ofReal (2 * R) := by
      rw [Real.volume_Icc]; congr 1; ring
    have hJ_int : ∫ t : ℝ, Real.poissonKernelRight δ (y - t) * ‖g t‖ =
        ∫ t in J, Real.poissonKernelRight δ (y - t) * ‖g t‖ := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
      dsimp only [J] at ht
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      have ht_abs : R < |t| := by
        rcases ht with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h2
      rw [hR_supp t ht_abs, norm_zero, mul_zero]
    have hnorm_smul_int :
        Integrable (fun t : ℝ ↦ Real.poissonKernelRight δ (y - t) * ‖g t‖) volume := by
      refine (integrable_poissonKernelRight_smul hδ_pos hg_int y).norm.congr
        (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (Real.poissonKernelRight_nonneg hδ_pos.le _)]
    calc ‖D y‖ = ‖∫ t : ℝ, Real.poissonKernelRight δ (y - t) • g t‖ := by rw [hD_eq_y]
      _ ≤ ∫ t : ℝ, ‖Real.poissonKernelRight δ (y - t) • g t‖ := norm_integral_le_integral_norm _
      _ = ∫ t in J, Real.poissonKernelRight δ (y - t) * ‖g t‖ := by
          rw [← hJ_int]
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg (Real.poissonKernelRight_nonneg hδ_pos.le _)]
      _ ≤ ∫ _ in J, ((4 * δ * M / Real.pi) * (y ^ 2)⁻¹) := by
          refine setIntegral_mono_on hnorm_smul_int.integrableOn
            (integrableOn_const (hs := by rw [hJ_vol]; exact ENNReal.ofReal_ne_top))
            measurableSet_Icc fun t ht ↦ ?_
          have ht_abs : |t| ≤ R := abs_le.mpr ⟨ht.1, ht.2⟩
          have hyt_abs : |y| / 2 ≤ |y - t| := by
            have htri := abs_sub_abs_le_abs_sub y t
            linarith
          have hyt_sq : y ^ 2 / 4 ≤ (y - t) ^ 2 := by
            have : (|y| / 2) ^ 2 ≤ |y - t| ^ 2 :=
              pow_le_pow_left₀ (by positivity) hyt_abs 2
            simpa only [sq_abs, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using this
          have hk_le : Real.poissonKernelRight δ (y - t) ≤
              (4 * δ / Real.pi) * (y ^ 2)⁻¹ := by
            rw [Real.poissonKernelRight_apply]
            have hden_pos : 0 < Real.pi * (δ ^ 2 + (y - t) ^ 2) := by positivity
            have hy_sq_pos : 0 < y ^ 2 := by nlinarith [sq_abs y]
            calc δ / (Real.pi * (δ ^ 2 + (y - t) ^ 2))
                ≤ δ / (Real.pi * (y ^ 2 / 4)) := by
                  gcongr; nlinarith [sq_nonneg δ]
              _ = (4 * δ / Real.pi) * (y ^ 2)⁻¹ := by
                  field_simp [Real.pi_ne_zero, hy_sq_pos.ne']
          calc Real.poissonKernelRight δ (y - t) * ‖g t‖
              ≤ ((4 * δ / Real.pi) * (y ^ 2)⁻¹) * M :=
                mul_le_mul hk_le (hM_bd t) (norm_nonneg _) (by positivity)
            _ = (4 * δ * M / Real.pi) * (y ^ 2)⁻¹ := by ring
      _ = (8 * R * M / Real.pi * δ) * (y ^ 2)⁻¹ := by
          rw [setIntegral_const, Measure.real, hJ_vol, ENNReal.toReal_ofReal (by positivity),
            smul_eq_mul]
          ring
  have heLp_Kc : eLpNorm D (ENNReal.ofReal p) (volume.restrict Kᶜ) ≤ ENNReal.ofReal η := by
    let c_ext : ℝ := 8 * R * M / Real.pi * δ
    calc eLpNorm D (ENNReal.ofReal p) (volume.restrict Kᶜ)
        ≤ eLpNorm (fun y : ℝ ↦ c_ext * (y ^ 2)⁻¹) (ENNReal.ofReal p) (volume.restrict Kᶜ) := by
          refine eLpNorm_mono_ae_real hD_cont.aestronglyMeasurable ?_
          refine ae_restrict_of_forall_mem hK_meas.compl fun y hy ↦ ?_
          exact hD_ext y hy
      _ = ENNReal.ofReal c_ext *
            eLpNorm (fun y : ℝ ↦ (y ^ 2)⁻¹) (ENNReal.ofReal p) (volume.restrict Kᶜ) := by
          have hsmul : (fun y : ℝ ↦ c_ext * (y ^ 2)⁻¹) = c_ext • fun y : ℝ ↦ (y ^ 2)⁻¹ := rfl
          rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
      _ ≤ ENNReal.ofReal c_ext * ENNReal.ofReal (Ctail + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← ENNReal.ofReal_toReal htail_eLp_ne_top]
          exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
      _ = ENNReal.ofReal (Cext * δ) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [c_ext, Cext]; ring
      _ ≤ ENNReal.ofReal η := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc Cext * δ ≤ Cext * δ₂ := mul_le_mul_of_nonneg_left hδ_lt₂.le hCext_pos.le
            _ = η := mul_div_cancel₀ η hCext_pos.ne'
  have hdecomp : D = K.indicator D + Kᶜ.indicator D := (Set.indicator_self_add_compl K D).symm
  calc eLpNorm D (ENNReal.ofReal p) volume
      = eLpNorm (K.indicator D + Kᶜ.indicator D) (ENNReal.ofReal p) volume := by rw [← hdecomp]
    _ ≤ eLpNorm (K.indicator D) (ENNReal.ofReal p) volume +
          eLpNorm (Kᶜ.indicator D) (ENNReal.ofReal p) volume :=
        eLpNorm_add_le (hp1 := hp_ge1)
    _ = eLpNorm D (ENNReal.ofReal p) (volume.restrict K) +
          eLpNorm D (ENNReal.ofReal p) (volume.restrict Kᶜ) := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hK_meas.nullMeasurableSet,
          eLpNorm_indicator_eq_eLpNorm_restrict hK_meas.compl.nullMeasurableSet]
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal η := add_le_add heLp_K heLp_Kc
    _ = ENNReal.ofReal ε₀ := by
        rw [← ENNReal.ofReal_add hη_pos.le hη_pos.le]; congr 1; dsimp [η]; ring
    _ ≤ ε := hε₀_le

private lemma eLpNorm_vertical_sub_boundaryFun_le_of_compactSupport [hp : Fact (1 ≤ p)]
    (Φ : LeftHalfPlaneHardySpace a p) {g : ℝ → ℂ} (hg_cont : Continuous g)
    (hg_int : Integrable g volume) {η : ℝ} (hη_pos : 0 < η)
    (hg_approx : eLpNorm (boundaryFun Φ - g) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal η)
    {σ : ℝ} (hσa : σ < a)
    (hmid : eLpNorm (fun y : ℝ ↦ (∫ t : ℝ, Real.poissonKernelRight (a - σ) (y - t) • g t) - g y)
      (ENNReal.ofReal p) volume ≤ ENNReal.ofReal η) :
    eLpNorm (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I) - boundaryFun Φ y)
      (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (η + (η + η)) := by
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one hp.out⟩
  have hp1 : 1 ≤ p := hp.out
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have hδ_pos : 0 < a - σ := sub_pos.mpr hσa
  generalize hf₁ : (fun y : ℝ ↦
    ∫ t : ℝ, Real.poissonKernelRight (a - σ) (y - t) • (boundaryFun Φ t - g t)) = f₁
  generalize hf₂ : (fun y : ℝ ↦
    (∫ t : ℝ, Real.poissonKernelRight (a - σ) (y - t) • g t) - g y) = f₂
  generalize hf₃ : (fun y : ℝ ↦ g y - boundaryFun Φ y) = f₃
  have hΦ_conv : ∀ y : ℝ, Φ ((σ : ℂ) + (y : ℂ) * I) =
      ∫ t : ℝ, Real.poissonKernelRight (a - σ) (y - t) • boundaryFun Φ t := fun y ↦ by
    simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add] using
      Φ.eq_integral_poissonKernelRight_boundaryFun (z := (σ : ℂ) + (y : ℂ) * I)
        (by simpa using hσa)
  have hdecomp : (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I) - boundaryFun Φ y) =
      f₁ + (f₂ + f₃) := by
    ext y
    have hiΦ : Integrable (fun t : ℝ ↦
        Real.poissonKernelRight (a - σ) (y - t) • boundaryFun Φ t) volume := by
      simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add] using
        Φ.integrable_poissonKernelRight_mul_boundaryFun (z := (σ : ℂ) + (y : ℂ) * I)
          (by simpa using hσa)
    have hig := integrable_poissonKernelRight_smul hδ_pos hg_int y
    have hsub_t : (fun t : ℝ ↦ Real.poissonKernelRight (a - σ) (y - t) • (boundaryFun Φ t - g t)) =
        (fun t : ℝ ↦ Real.poissonKernelRight (a - σ) (y - t) • boundaryFun Φ t) -
          (fun t : ℝ ↦ Real.poissonKernelRight (a - σ) (y - t) • g t) := by
      ext t; simp [smul_sub]
    have h1 : f₁ y =
        (∫ t : ℝ, Real.poissonKernelRight (a - σ) (y - t) • boundaryFun Φ t) -
          ∫ t : ℝ, Real.poissonKernelRight (a - σ) (y - t) • g t := by
      rw [← hf₁]
      dsimp only
      rw [hsub_t]
      exact integral_sub hiΦ hig
    have h2 : f₂ y =
        (∫ t : ℝ, Real.poissonKernelRight (a - σ) (y - t) • g t) - g y := by
      rw [← hf₂]
    have h3 : f₃ y = g y - boundaryFun Φ y := by
      rw [← hf₃]
    calc (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I) - boundaryFun Φ y) y
        = (∫ t : ℝ, Real.poissonKernelRight (a - σ) (y - t) • boundaryFun Φ t) -
            boundaryFun Φ y := by dsimp only; rw [hΦ_conv y]
      _ = ((∫ t : ℝ, Real.poissonKernelRight (a - σ) (y - t) • boundaryFun Φ t) -
            ∫ t : ℝ, Real.poissonKernelRight (a - σ) (y - t) • g t) +
          (((∫ t : ℝ, Real.poissonKernelRight (a - σ) (y - t) • g t) - g y) +
            (g y - boundaryFun Φ y)) := by
          rw [sub_add_sub_cancel, sub_add_sub_cancel]
      _ = (f₁ + (f₂ + f₃)) y := by
          dsimp only [Pi.add_apply]
          rw [← h1, ← h2, ← h3]
  have hf₁_le : eLpNorm f₁ (ENNReal.ofReal p) volume ≤ ENNReal.ofReal η := by
    rw [← hf₁]
    exact (eLpNorm_poissonKernelRight_conv_le hδ_pos hp1
      ((aestronglyMeasurable_boundaryFun Φ).sub hg_cont.aestronglyMeasurable)).trans hg_approx
  have hf₃_le : eLpNorm f₃ (ENNReal.ofReal p) volume ≤ ENNReal.ofReal η := by
    have hneg : f₃ = -(boundaryFun Φ - g) := by
      rw [← hf₃]; ext y; simp
    rw [hneg, eLpNorm_neg]; exact hg_approx
  rw [hf₂] at hmid
  calc eLpNorm (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I) - boundaryFun Φ y)
          (ENNReal.ofReal p) volume
      = eLpNorm (f₁ + (f₂ + f₃)) (ENNReal.ofReal p) volume := by rw [hdecomp]
    _ ≤ eLpNorm f₁ (ENNReal.ofReal p) volume +
          eLpNorm (f₂ + f₃) (ENNReal.ofReal p) volume :=
        eLpNorm_add_le (f := f₁) (g := f₂ + f₃) (hp1 := hp_ge1)
    _ ≤ eLpNorm f₁ (ENNReal.ofReal p) volume +
          (eLpNorm f₂ (ENNReal.ofReal p) volume + eLpNorm f₃ (ENNReal.ofReal p) volume) :=
        add_le_add le_rfl (eLpNorm_add_le (f := f₂) (g := f₃) (hp1 := hp_ge1))
    _ ≤ ENNReal.ofReal η + (ENNReal.ofReal η + ENNReal.ofReal η) :=
        add_le_add hf₁_le (add_le_add hmid hf₃_le)
    _ = ENNReal.ofReal (η + (η + η)) := by
        rw [← ENNReal.ofReal_add hη_pos.le hη_pos.le,
          ← ENNReal.ofReal_add hη_pos.le (by positivity)]

/-- **`L^p(ℝ)` boundary convergence on `H^p(ℂ_{<a})` for ALL `1 ≤ p < ∞`**:
as `σ → a⁻`, `eLpNorm (fun y : ℝ ↦ Φ (σ + i y) - boundaryFun Φ y) (ENNReal.ofReal p) volume → 0`. -/
theorem tendsto_eLpNorm_vertical_sub_boundaryFun [hp : Fact (1 ≤ p)]
    (Φ : LeftHalfPlaneHardySpace a p) :
    Tendsto (fun σ : ℝ ↦
        eLpNorm (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I) - boundaryFun Φ y)
          (ENNReal.ofReal p) volume)
      (𝓝[<] a) (𝓝 0) := by
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one hp.out⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ENNReal.ofReal ε₀ ≤ ε := by
    by_cases htop : ε = ⊤
    · subst htop; exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' htop),
        (ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)).trans_eq
          (ENNReal.ofReal_toReal htop)⟩
  let η : ℝ := ε₀ / 3
  have hη_pos : 0 < η := by positivity
  obtain ⟨g, hg_cs, hg_approx, hg_cont, _⟩ :=
    (memLp_boundaryFun Φ).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofReal_ne_top
      (ENNReal.ofReal_ne_zero_iff.mpr hη_pos)
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_cs
  have hconv_g := tendsto_poissonKernelRight_conv_compactSupport_eLpNorm hp.out hg_cont hg_cs
  have hsub_tend : Tendsto (fun σ : ℝ ↦ a - σ) (𝓝[<] a) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      eventually_nhdsWithin_of_forall fun σ hσ ↦ sub_pos.mpr hσ⟩
    have h1 : Tendsto (fun σ : ℝ ↦ a - σ) (𝓝[<] a) (𝓝 (a - a)) :=
      (tendsto_const_nhds (x := a)).sub (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa only [sub_self] using h1
  filter_upwards [self_mem_nhdsWithin,
    (ENNReal.tendsto_nhds_zero.mp (hconv_g.comp hsub_tend)) (ENNReal.ofReal η)
      (ENNReal.ofReal_pos.mpr hη_pos)] with σ hσ hmid
  refine (eLpNorm_vertical_sub_boundaryFun_le_of_compactSupport Φ hg_cont hg_int hη_pos
    hg_approx hσ hmid).trans ?_
  have hsum_eq : η + (η + η) = ε₀ := by dsimp [η]; ring
  rw [hsum_eq]
  exact hε₀_le

end BoundaryNormAndConvergence

/-! ### Part 3: Canonical `L^p(ℝ)` Boundary Isometric Embedding (`1 ≤ p < ∞`) -/

section BoundaryIsometry

variable {a p : ℝ}

scoped instance instFactOneLeOfReal [hp : Fact (1 ≤ p)] : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.out⟩

/-- The canonical boundary trace `boundaryFun Φ` as an element of
`MeasureTheory.Lp ℂ (ENNReal.ofReal p) (volume : Measure ℝ)` for `1 ≤ p < ∞`. -/
def boundaryLp [hp : Fact (1 ≤ p)] (Φ : LeftHalfPlaneHardySpace a p) :
    Lp ℂ (ENNReal.ofReal p) (volume : Measure ℝ) :=
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one hp.out⟩
  (memLp_boundaryFun Φ).toLp (boundaryFun Φ)

/-- Almost-everywhere equality between the `Lp` representative of `boundaryLp Φ` and
`boundaryFun Φ`. -/
theorem boundaryLp_ae_eq [hp : Fact (1 ≤ p)] (Φ : LeftHalfPlaneHardySpace a p) :
    (boundaryLp Φ : ℝ → ℂ) =ᵐ[volume] boundaryFun Φ := by
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one hp.out⟩
  exact MemLp.coeFn_toLp (memLp_boundaryFun Φ)

/-- Exact `L^p(ℝ)` norm equality `‖boundaryLp Φ‖ = ‖Φ‖` for `1 ≤ p < ∞`. -/
theorem norm_boundaryLp_eq [Fact (1 ≤ p)] (Φ : LeftHalfPlaneHardySpace a p) :
    ‖boundaryLp Φ‖ = ‖Φ‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (boundaryLp_ae_eq Φ), norm_boundaryFun_eq Φ]

@[simp] theorem boundaryLp_zero [Fact (1 ≤ p)] :
    boundaryLp (0 : LeftHalfPlaneHardySpace a p) = 0 := by
  have h0 : (boundaryLp (0 : LeftHalfPlaneHardySpace a p) : ℝ → ℂ) =ᵐ[volume] 0 :=
    (boundaryLp_ae_eq _).trans (ae_of_all _ boundaryFun_zero)
  exact Lp.ext (h0.trans (Lp.coeFn_zero ℂ (ENNReal.ofReal p) volume).symm)

@[simp] theorem boundaryLp_neg [hp : Fact (1 ≤ p)] (Φ : LeftHalfPlaneHardySpace a p) :
    boundaryLp (-Φ) = -boundaryLp Φ := by
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one hp.out⟩
  refine Lp.ext ((boundaryLp_ae_eq (-Φ)).trans ?_)
  filter_upwards [ae_tendsto_boundaryFun (-Φ), ae_tendsto_boundaryFun Φ,
    boundaryLp_ae_eq Φ, Lp.coeFn_neg (boundaryLp Φ)] with y hyNeg hyΦ hLp hneg
  have hnb : (𝓝[<] a).NeBot := nhdsLT_neBot'''' a
  have hpt : boundaryFun (-Φ) y = -boundaryFun Φ y :=
    tendsto_nhds_unique hyNeg hyΦ.neg
  rw [hpt, hneg, Pi.neg_apply, hLp]

@[simp] theorem boundaryLp_add [hp : Fact (1 ≤ p)] (Φ Ψ : LeftHalfPlaneHardySpace a p) :
    boundaryLp (Φ + Ψ) = boundaryLp Φ + boundaryLp Ψ := by
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one hp.out⟩
  refine Lp.ext ((boundaryLp_ae_eq (Φ + Ψ)).trans ?_)
  filter_upwards [ae_tendsto_boundaryFun (Φ + Ψ), ae_tendsto_boundaryFun Φ,
    ae_tendsto_boundaryFun Ψ, boundaryLp_ae_eq Φ, boundaryLp_ae_eq Ψ,
    Lp.coeFn_add (boundaryLp Φ) (boundaryLp Ψ)] with y hyAdd hyΦ hyΨ hLpΦ hLpΨ hadd
  have hnb : (𝓝[<] a).NeBot := nhdsLT_neBot'''' a
  have hpt : boundaryFun (Φ + Ψ) y = boundaryFun Φ y + boundaryFun Ψ y :=
    tendsto_nhds_unique hyAdd (hyΦ.add hyΨ)
  rw [hpt, hadd, Pi.add_apply, hLpΦ, hLpΨ]

@[simp] theorem boundaryLp_sub [Fact (1 ≤ p)] (Φ Ψ : LeftHalfPlaneHardySpace a p) :
    boundaryLp (Φ - Ψ) = boundaryLp Φ - boundaryLp Ψ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, boundaryLp_add, boundaryLp_neg]

@[simp] theorem boundaryLp_smul [hp : Fact (1 ≤ p)] (c : ℂ) (Φ : LeftHalfPlaneHardySpace a p) :
    boundaryLp (c • Φ) = c • boundaryLp Φ := by
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one hp.out⟩
  refine Lp.ext ((boundaryLp_ae_eq (c • Φ)).trans ?_)
  filter_upwards [ae_tendsto_boundaryFun (c • Φ), ae_tendsto_boundaryFun Φ,
    boundaryLp_ae_eq Φ, Lp.coeFn_smul c (boundaryLp Φ)] with y hySmul hyΦ hLp hsmul
  have hnb : (𝓝[<] a).NeBot := nhdsLT_neBot'''' a
  have hpt : boundaryFun (c • Φ) y = c * boundaryFun Φ y :=
    tendsto_nhds_unique hySmul (hyΦ.const_smul c)
  rw [hpt, hsmul, Pi.smul_apply, smul_eq_mul, hLp]

/-- Convergence of vertical `L^p(ℝ)` slices to `boundaryLp Φ` in `Lp ℂ (ENNReal.ofReal p) volume`
as `σ → a⁻` for all `1 ≤ p < ∞`. -/
theorem tendsto_boundaryLp_vertical [Fact (1 ≤ p)] (Φ : LeftHalfPlaneHardySpace a p) :
    Tendsto (fun σ : ℝ ↦
        if hσ : σ < a then
          (Φ.memLp_vertical hσ).toLp (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I))
        else 0)
      (𝓝[<] a) (𝓝 (boundaryLp Φ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun σ : ℝ ↦
      (eLpNorm (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I) - boundaryFun Φ y)
        (ENNReal.ofReal p) volume).toReal) (𝓝[<] a) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (tendsto_eLpNorm_vertical_sub_boundaryFun Φ)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσa : σ < a := hσ
  simp only [hσa, ↓reduceDIte]
  rw [Lp.norm_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub
    ((Φ.memLp_vertical hσa).toLp (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)))
    (boundaryLp Φ), MemLp.coeFn_toLp (Φ.memLp_vertical hσa), boundaryLp_ae_eq Φ]
    with y hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2]

/-- **Canonical `ℂ`-linear isometric boundary embedding**
`LeftHalfPlaneHardySpace a p →ₗᵢ[ℂ] Lp ℂ (ENNReal.ofReal p) (volume : Measure ℝ)`
for every `1 ≤ p < ∞` (`[Fact (1 ≤ p)]`). -/
def boundaryLpIsometry (a p : ℝ) [Fact (1 ≤ p)] :
    LeftHalfPlaneHardySpace a p →ₗᵢ[ℂ] Lp ℂ (ENNReal.ofReal p) (volume : Measure ℝ) where
  toFun := boundaryLp
  map_add' := boundaryLp_add
  map_smul' := boundaryLp_smul
  norm_map' := norm_boundaryLp_eq

/-- Continuous `ℂ`-linear boundary trace operator
`LeftHalfPlaneHardySpace a p →L[ℂ] Lp ℂ (ENNReal.ofReal p) (volume : Measure ℝ)`. -/
def boundaryLpCLM (a p : ℝ) [Fact (1 ≤ p)] :
    LeftHalfPlaneHardySpace a p →L[ℂ] Lp ℂ (ENNReal.ofReal p) (volume : Measure ℝ) :=
  (boundaryLpIsometry a p).toContinuousLinearMap

/-- `MemLp` witness for the indicator of `[0, 1]` on `ℝ`. -/
theorem memLp_indicatorIccZeroOne (p : ℝ) :
    MemLp ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) (ENNReal.ofReal p) volume := by
  let s : Set ℝ := Set.Icc (0 : ℝ) 1
  have hs : MeasurableSet s := measurableSet_Icc
  have hvol : (volume : Measure ℝ) s ≠ ⊤ := by
    dsimp [s]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  exact memLp_indicator_const (μ := volume) (ENNReal.ofReal p) hs.nullMeasurableSet
    (1 : ℂ) (Or.inr hvol)

/-- Characteristic function of `[0, 1]` as an element of `Lp ℂ (ENNReal.ofReal p) volume`. -/
def indicatorIccZeroOneLp (p : ℝ) : Lp ℂ (ENNReal.ofReal p) (volume : Measure ℝ) :=
  (memLp_indicatorIccZeroOne p).toLp ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)))

/-- **Non-surjectivity of the boundary isometric embedding**: for every `a : ℝ` and `1 ≤ p < ∞`,
the compactly supported indicator `1_{[0, 1]} ∈ L^p(ℝ)` does not lie in the range of
`boundaryLpIsometry a p`. -/
theorem indicatorIccZeroOneLp_notMem_range_boundaryLpIsometry (a p : ℝ) [hp : Fact (1 ≤ p)] :
    indicatorIccZeroOneLp p ∉ Set.range (boundaryLpIsometry a p) := by
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one hp.out⟩
  rintro ⟨Φ, hΦ⟩
  have hae : boundaryFun Φ =ᵐ[volume] (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) := by
    have h1 : (boundaryLp Φ : ℝ → ℂ) =ᵐ[volume] (indicatorIccZeroOneLp p : ℝ → ℂ) :=
      Filter.EventuallyEq.of_eq
        (congrArg (fun f : Lp ℂ (ENNReal.ofReal p) volume ↦ (f : ℝ → ℂ)) hΦ)
    exact (boundaryLp_ae_eq Φ).symm.trans
      (h1.trans (MemLp.coeFn_toLp (memLp_indicatorIccZeroOne p)))
  have hΦ_zero : Φ = 0 := by
    refine Φ.eq_zero_of_ae_eq_zero_on_pos_measure_boundaryFun (E := Set.Ioo 1 2)
      (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne') ?_
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_of_forall_mem measurableSet_Ioo
      (fun y (hy : y ∈ Set.Ioo (1 : ℝ) 2) ↦
        Set.indicator_of_notMem (fun h : y ∈ Set.Icc (0 : ℝ) 1 ↦ by linarith [hy.1, h.2])
          (fun _ ↦ (1 : ℂ)))] with y h1 h2
    exact h1.trans h2
  have hbot : ∀ᵐ y ∂volume.restrict (Set.Icc (0 : ℝ) 1), False := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_of_forall_mem measurableSet_Icc
      (fun y (hy : y ∈ Set.Icc (0 : ℝ) 1) ↦ Set.indicator_of_mem hy (fun _ ↦ (1 : ℂ)))]
      with y h1 h2
    have h0 : boundaryFun Φ y = 0 := by rw [hΦ_zero]; exact boundaryFun_zero y
    rw [h0] at h1
    exact zero_ne_one (h1.trans h2)
  rw [ae_iff] at hbot
  simp at hbot

end BoundaryIsometry

end LeftHalfPlaneHardySpace

end Complex
