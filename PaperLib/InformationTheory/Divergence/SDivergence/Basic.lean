module

public import PaperLib.InformationTheory.Divergence.SDivergence.Defs

/-!
# S-Divergence Split Representation, Rigidity, Scaling Lower Bound, and Sharpness Witnesses

Young/Hölder cross-integrability, split-integral decompositions, pointwise and almost-everywhere
nonnegativity and positive-definiteness (`IsStochasticDivergenceOn`), sub-scaling lower bounds
`sDivergence ν α l (ε • g) g ≤ sDivergence ν α l (ε • g) f` and
`densityPowerDivergence ν α (ε • g) g ≤ densityPowerDivergence ν α (ε • g) f` under moment
dominance, and active positive and hypothesis-sharpness witnesses on `Bool` with counting measure.

## Main results

* `PaperLib.InformationTheory.integrable_rpow_mul_rpow_of_param_pos`,
  `PaperLib.InformationTheory.integrable_sDivIntegrand_of_param_pos`,
  `PaperLib.InformationTheory.integral_rpow_mul_rpow_le_rpow_moment`,
  `PaperLib.InformationTheory.sDivergence_eq_split`,
  `PaperLib.InformationTheory.sDivergence_eq_split_of_param_pos`,
  `PaperLib.InformationTheory.densityPowerDivergence_eq_split_of_pos`.
* `PaperLib.InformationTheory.sDivIntegrand_nonneg_of_param_pos`,
  `PaperLib.InformationTheory.sDivIntegrand_eq_zero_iff_of_param_pos`,
  `PaperLib.InformationTheory.sDivIntegrand_nonneg_of_pos`,
  `PaperLib.InformationTheory.sDivIntegrand_eq_zero_iff_of_pos`,
  `PaperLib.InformationTheory.sDivergence_nonneg_of_param_pos`,
  `PaperLib.InformationTheory.sDivergence_self`,
  `PaperLib.InformationTheory.sDivergence_eq_zero_iff_ae_eq_of_param_pos`,
  `PaperLib.InformationTheory.sDivergence_nonneg_of_ae_pos`,
  `PaperLib.InformationTheory.sDivergence_eq_zero_iff_ae_eq_of_ae_pos`,
  `PaperLib.InformationTheory.densityPowerDivergence_nonneg_of_pos`,
  `PaperLib.InformationTheory.densityPowerDivergence_self`,
  `PaperLib.InformationTheory.densityPowerDivergence_eq_zero_iff_ae_eq_of_pos`,
  `PaperLib.InformationTheory.densityPowerDivergence_zero_nonneg`,
  `PaperLib.InformationTheory.densityPowerDivergence_zero_eq_zero_iff_ae_eq`,
  `PaperLib.InformationTheory.isStochasticDivergenceOn_sDivergence_of_param_pos`,
  `PaperLib.InformationTheory.isStochasticDivergenceOn_sDivergence_of_ae_pos`,
  `PaperLib.InformationTheory.isStochasticDivergenceOn_densityPowerDivergence`.
* `PaperLib.InformationTheory.sDivergence_smul_self`,
  `PaperLib.InformationTheory.sDivergence_smul_ge_self`,
  `PaperLib.InformationTheory.densityPowerDivergence_smul_ge_self`.
* `PaperLib.InformationTheory.exists_bool_sDivergence_smul_lt_self_of_paramA_neg`,
  `PaperLib.InformationTheory.exists_bool_densityPowerDivergence_smul_lt_self_of_eps_neg`,
  `PaperLib.InformationTheory.exists_bool_sDivergence_pos`.

## References

* A. Ghosh and A. Basu, *A New Family of Divergences Originating From Model Adequacy Tests and
  Application to Robust Statistical Inference*, IEEE Trans. Inform. Theory **64** (2018),
  DOI `10.1109/tit.2018.2794537`.
* A. Basu, I. R. Harris, N. L. Hjort, and M. C. Jones, *Robust and efficient estimation by
  minimising a density power divergence*, Biometrika **85** (1998), 549–559,
  DOI `10.1093/biomet/85.3.549`.
* L. Pardo, *Statistical Inference Based on Divergence Measures*, Chapman & Hall/CRC, 2010,
  DOI `10.1201/9781420034813`.
-/

public section

open InformationTheory MeasureTheory Real Set

namespace PaperLib.InformationTheory

/-! ### Young/Hölder integrability and split-integral representation -/

section SplitAndHolder

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {α l : ℝ} {g f : X → ℝ}

private lemma rpow_param_mul_le_weighted_add {u v : ℝ} (hα : 0 ≤ α)
    (hA : 0 < sDivParamA α l) (hB : 0 < sDivParamB α l) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    v ^ sDivParamB α l * u ^ sDivParamA α l ≤
      (sDivParamB α l / (1 + α)) * v ^ (1 + α) + (sDivParamA α l / (1 + α)) * u ^ (1 + α) := by
  have h1α : 0 < 1 + α := by linarith
  have hp : 0 ≤ sDivParamB α l / (1 + α) := div_nonneg hB.le h1α.le
  have hq : 0 ≤ sDivParamA α l / (1 + α) := div_nonneg hA.le h1α.le
  have hpq : sDivParamB α l / (1 + α) + sDivParamA α l / (1 + α) = 1 := by
    rw [← add_div, add_comm, sDivParamA_add_sDivParamB, div_self h1α.ne']
  have hv_eq : (v ^ (1 + α)) ^ (sDivParamB α l / (1 + α)) = v ^ sDivParamB α l := by
    rw [← Real.rpow_mul hv, mul_div_cancel₀ _ h1α.ne']
  have hu_eq : (u ^ (1 + α)) ^ (sDivParamA α l / (1 + α)) = u ^ sDivParamA α l := by
    rw [← Real.rpow_mul hu, mul_div_cancel₀ _ h1α.ne']
  rw [← hv_eq, ← hu_eq]
  exact Real.geom_mean_le_arith_mean2_weighted hp hq (Real.rpow_nonneg hv _)
    (Real.rpow_nonneg hu _) hpq

/-- **Young cross-integrability**: when `0 ≤ α`, `0 < sDivParamA α l`, and `0 < sDivParamB α l`,
integrability of `g ^ (1 + α)` and `f ^ (1 + α)` for `ν`-a.e. nonnegative measurable functions `g`
and `f` implies integrability of `x ↦ f x ^ sDivParamB α l * g x ^ sDivParamA α l`. -/
theorem integrable_rpow_mul_rpow_of_param_pos (hα : 0 ≤ α) (hA : 0 < sDivParamA α l)
    (hB : 0 < sDivParamB α l) (hg_meas : AEMeasurable g ν) (hf_meas : AEMeasurable f ν)
    (hg_nn : ∀ᵐ x ∂ν, 0 ≤ g x) (hf_nn : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hg_int : Integrable (fun x ↦ g x ^ (1 + α)) ν)
    (hf_int : Integrable (fun x ↦ f x ^ (1 + α)) ν) :
    Integrable (fun x ↦ f x ^ sDivParamB α l * g x ^ sDivParamA α l) ν := by
  have hmeas : AEStronglyMeasurable (fun x ↦ f x ^ sDivParamB α l * g x ^ sDivParamA α l) ν :=
    ((hf_meas.pow_const (sDivParamB α l)).mul
      (hg_meas.pow_const (sDivParamA α l))).aestronglyMeasurable
  have hdom : Integrable (fun x ↦ (sDivParamB α l / (1 + α)) * f x ^ (1 + α) +
      (sDivParamA α l / (1 + α)) * g x ^ (1 + α)) ν :=
    (hf_int.const_mul _).add (hg_int.const_mul _)
  refine hdom.mono' hmeas ?_
  filter_upwards [hg_nn, hf_nn] with x hgx hfx
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hfx _) (Real.rpow_nonneg hgx _))]
  exact rpow_param_mul_le_weighted_add hα hA hB hgx hfx

/-- Integrability of `x ↦ sDivIntegrand α l (g x) (f x)` in the interior exponent cone
`0 < sDivParamA α l`, `0 < sDivParamB α l` when `g ^ (1 + α)` and `f ^ (1 + α)` are integrable. -/
theorem integrable_sDivIntegrand_of_param_pos (hα : 0 ≤ α) (hA : 0 < sDivParamA α l)
    (hB : 0 < sDivParamB α l) (hg_meas : AEMeasurable g ν) (hf_meas : AEMeasurable f ν)
    (hg_nn : ∀ᵐ x ∂ν, 0 ≤ g x) (hf_nn : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hg_int : Integrable (fun x ↦ g x ^ (1 + α)) ν)
    (hf_int : Integrable (fun x ↦ f x ^ (1 + α)) ν) :
    Integrable (fun x ↦ sDivIntegrand α l (g x) (f x)) ν := by
  have hcross := integrable_rpow_mul_rpow_of_param_pos hα hA hB hg_meas hf_meas hg_nn hf_nn
    hg_int hf_int
  have hsum : Integrable (fun x ↦
      (1 / sDivParamA α l) * f x ^ (1 + α) -
        ((1 + α) / (sDivParamA α l * sDivParamB α l)) *
          (f x ^ sDivParamB α l * g x ^ sDivParamA α l) +
        (1 / sDivParamB α l) * g x ^ (1 + α)) ν :=
    ((hf_int.const_mul _).sub (hcross.const_mul _)).add (hg_int.const_mul _)
  refine hsum.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [sDivIntegrand_of_ne_zero hA.ne' hB.ne', mul_assoc]

/-- **Hölder moment bound** for the `S`-divergence cross-affinity integral in the positive-exponent
cone `0 < sDivParamA α l`, `0 < sDivParamB α l`. -/
theorem integral_rpow_mul_rpow_le_rpow_moment (hα : 0 ≤ α) (hA : 0 < sDivParamA α l)
    (hB : 0 < sDivParamB α l) (hg_meas : AEMeasurable g ν) (hf_meas : AEMeasurable f ν)
    (hg_nn : ∀ᵐ x ∂ν, 0 ≤ g x) (hf_nn : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hg_int : Integrable (fun x ↦ g x ^ (1 + α)) ν)
    (hf_int : Integrable (fun x ↦ f x ^ (1 + α)) ν) :
    ∫ x, f x ^ sDivParamB α l * g x ^ sDivParamA α l ∂ν ≤
      densityPowerMoment ν α f ^ (sDivParamB α l / (1 + α)) *
        densityPowerMoment ν α g ^ (sDivParamA α l / (1 + α)) := by
  have h1α : 0 < 1 + α := by linarith
  set p := sDivParamB α l / (1 + α)
  set q := sDivParamA α l / (1 + α)
  have hp : 0 < p := div_pos hB h1α
  have hq : 0 < q := div_pos hA h1α
  have hpq : p + q = 1 := by
    dsimp [p, q]; rw [← add_div, add_comm, sDivParamA_add_sDivParamB, div_self h1α.ne']
  set Mf := densityPowerMoment ν α f
  set Mg := densityPowerMoment ν α g
  have hMf_nn : 0 ≤ Mf := densityPowerMoment_nonneg α hf_nn
  have hMg_nn : 0 ≤ Mg := densityPowerMoment_nonneg α hg_nn
  rcases hMf_nn.eq_or_lt with hMf0 | hMf_pos
  · have hf0_pow : ∀ᵐ x ∂ν, f x ^ (1 + α) = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hf_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _) hf_int).1
        (by rw [← densityPowerMoment_def]; exact hMf0.symm)
    have hcross0 : (fun x ↦ f x ^ sDivParamB α l * g x ^ sDivParamA α l) =ᵐ[ν] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hf0_pow, hf_nn] with x hfx0 hfx
      have hfx_z : f x = 0 := (Real.rpow_eq_zero hfx h1α.ne').1 hfx0
      simp [hfx_z, Real.zero_rpow hB.ne']
    rw [integral_congr_ae hcross0, integral_zero, ← hMf0, Real.zero_rpow hp.ne', zero_mul]
  · rcases hMg_nn.eq_or_lt with hMg0 | hMg_pos
    · have hg0_pow : ∀ᵐ x ∂ν, g x ^ (1 + α) = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (hg_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _) hg_int).1
          (by rw [← densityPowerMoment_def]; exact hMg0.symm)
      have hcross0 :
          (fun x ↦ f x ^ sDivParamB α l * g x ^ sDivParamA α l) =ᵐ[ν] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hg0_pow, hg_nn] with x hgx0 hgx
        have hgx_z : g x = 0 := (Real.rpow_eq_zero hgx h1α.ne').1 hgx0
        simp [hgx_z, Real.zero_rpow hA.ne']
      rw [integral_congr_ae hcross0, integral_zero, ← hMg0, Real.zero_rpow hq.ne', mul_zero]
    · have hdenom_pos : 0 < Mf ^ p * Mg ^ q :=
        mul_pos (Real.rpow_pos_of_pos hMf_pos _) (Real.rpow_pos_of_pos hMg_pos _)
      rw [← div_le_one hdenom_pos, ← integral_div]
      have hcross := integrable_rpow_mul_rpow_of_param_pos hα hA hB hg_meas hf_meas hg_nn hf_nn
        hg_int hf_int
      have hdom : Integrable (fun x ↦ p * (f x ^ (1 + α) / Mf) + q * (g x ^ (1 + α) / Mg)) ν :=
        ((hf_int.div_const Mf).const_mul p).add ((hg_int.div_const Mg).const_mul q)
      have hint_dom : ∫ x, (p * (f x ^ (1 + α) / Mf) + q * (g x ^ (1 + α) / Mg)) ∂ν = 1 := by
        rw [integral_add ((hf_int.div_const Mf).const_mul p) ((hg_int.div_const Mg).const_mul q),
          integral_const_mul, integral_const_mul, integral_div, integral_div,
          ← densityPowerMoment_def, ← densityPowerMoment_def,
          div_self hMf_pos.ne', div_self hMg_pos.ne', mul_one, mul_one, hpq]
      refine (integral_mono_ae (hcross.div_const _) hdom ?_).trans_eq hint_dom
      filter_upwards [hg_nn, hf_nn] with x hgx hfx
      have hlhs : (f x ^ sDivParamB α l * g x ^ sDivParamA α l) / (Mf ^ p * Mg ^ q) =
          (f x ^ (1 + α) / Mf) ^ p * (g x ^ (1 + α) / Mg) ^ q := by
        rw [Real.div_rpow (Real.rpow_nonneg hfx _) hMf_pos.le,
          Real.div_rpow (Real.rpow_nonneg hgx _) hMg_pos.le,
          ← Real.rpow_mul hfx, ← Real.rpow_mul hgx,
          mul_div_cancel₀ _ h1α.ne', mul_div_cancel₀ _ h1α.ne', div_mul_div_comm]
      rw [hlhs]
      exact Real.geom_mean_le_arith_mean2_weighted hp.le hq.le
        (div_nonneg (Real.rpow_nonneg hfx _) hMf_pos.le)
        (div_nonneg (Real.rpow_nonneg hgx _) hMg_pos.le) hpq

/-- **Split-integral representation of `sDivergence`** whenever `sDivParamA α l ≠ 0`,
`sDivParamB α l ≠ 0`, and all three component integrals are `ν`-integrable. -/
theorem sDivergence_eq_split (hA : sDivParamA α l ≠ 0) (hB : sDivParamB α l ≠ 0)
    (hf_int : Integrable (fun x ↦ f x ^ (1 + α)) ν)
    (hfg_int : Integrable (fun x ↦ f x ^ sDivParamB α l * g x ^ sDivParamA α l) ν)
    (hg_int : Integrable (fun x ↦ g x ^ (1 + α)) ν) :
    sDivergence ν α l g f =
      (1 / sDivParamA α l) * densityPowerMoment ν α f -
        ((1 + α) / (sDivParamA α l * sDivParamB α l)) *
          (∫ x, f x ^ sDivParamB α l * g x ^ sDivParamA α l ∂ν) +
        (1 / sDivParamB α l) * densityPowerMoment ν α g := by
  have h_eq : (fun x ↦ sDivIntegrand α l (g x) (f x)) = fun x ↦
      (1 / sDivParamA α l) * f x ^ (1 + α) -
        ((1 + α) / (sDivParamA α l * sDivParamB α l)) *
          (f x ^ sDivParamB α l * g x ^ sDivParamA α l) +
        (1 / sDivParamB α l) * g x ^ (1 + α) := by
    ext x; rw [sDivIntegrand_of_ne_zero hA hB, mul_assoc]
  have hdiff : Integrable (fun x ↦
      (1 / sDivParamA α l) * f x ^ (1 + α) -
        ((1 + α) / (sDivParamA α l * sDivParamB α l)) *
          (f x ^ sDivParamB α l * g x ^ sDivParamA α l)) ν :=
    (hf_int.const_mul _).sub (hfg_int.const_mul _)
  rw [sDivergence_def, h_eq, integral_add hdiff (hg_int.const_mul _),
    integral_sub (hf_int.const_mul _) (hfg_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    densityPowerMoment_def, densityPowerMoment_def]

/-- **Split-integral representation of `sDivergence` in the positive-exponent cone**, requiring
only moment integrability of `g ^ (1 + α)` and `f ^ (1 + α)`. -/
theorem sDivergence_eq_split_of_param_pos (hα : 0 ≤ α) (hA : 0 < sDivParamA α l)
    (hB : 0 < sDivParamB α l) (hg_meas : AEMeasurable g ν) (hf_meas : AEMeasurable f ν)
    (hg_nn : ∀ᵐ x ∂ν, 0 ≤ g x) (hf_nn : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hg_int : Integrable (fun x ↦ g x ^ (1 + α)) ν)
    (hf_int : Integrable (fun x ↦ f x ^ (1 + α)) ν) :
    sDivergence ν α l g f =
      (1 / sDivParamA α l) * densityPowerMoment ν α f -
        ((1 + α) / (sDivParamA α l * sDivParamB α l)) *
          (∫ x, f x ^ sDivParamB α l * g x ^ sDivParamA α l ∂ν) +
        (1 / sDivParamB α l) * densityPowerMoment ν α g :=
  sDivergence_eq_split hA.ne' hB.ne' hf_int
    (integrable_rpow_mul_rpow_of_param_pos hα hA hB hg_meas hf_meas hg_nn hf_nn hg_int hf_int)
    hg_int

/-- **Split-integral representation of `densityPowerDivergence`** for `0 < α`. -/
theorem densityPowerDivergence_eq_split_of_pos (hα : 0 < α)
    (hg_meas : AEMeasurable g ν) (hf_meas : AEMeasurable f ν)
    (hg_nn : ∀ᵐ x ∂ν, 0 ≤ g x) (hf_nn : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hg_int : Integrable (fun x ↦ g x ^ (1 + α)) ν)
    (hf_int : Integrable (fun x ↦ f x ^ (1 + α)) ν) :
    densityPowerDivergence ν α g f =
      densityPowerMoment ν α f - ((1 + α) / α) * (∫ x, f x ^ α * g x ∂ν) +
        (1 / α) * densityPowerMoment ν α g := by
  have hA : 0 < sDivParamA α 0 := by simp
  have hB : 0 < sDivParamB α 0 := by simpa using hα
  rw [← sDivergence_lambda_zero_eq_densityPowerDivergence ν hα.ne',
    sDivergence_eq_split_of_param_pos hα.le hA hB hg_meas hf_meas hg_nn hf_nn hg_int hf_int,
    sDivParamA_zero_right, sDivParamB_zero_right]
  simp [Real.rpow_one]

end SplitAndHolder

/-! ### Nonnegativity and almost-everywhere rigidity -/

section PointwiseRigidity

private lemma sub_one_sub_log_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ w - 1 - Real.log w := by
  linarith [Real.log_le_sub_one_of_pos hw]

private lemma sub_one_sub_log_eq_zero_iff {w : ℝ} (hw : 0 < w) :
    w - 1 - Real.log w = 0 ↔ w = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hw1
  have hlog_ne : Real.log w ≠ 0 := fun h0 ↦
    hw1 ((Real.log_eq_zero.1 h0).resolve_left hw.ne' |>.resolve_right (by linarith))
  linarith [Real.add_one_lt_exp hlog_ne, Real.exp_log hw]

private lemma sDivIntegrand_eq_weighted_gap {α l u v : ℝ} (hα : 0 ≤ α)
    (hA : 0 < sDivParamA α l) (hB : 0 < sDivParamB α l) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    sDivIntegrand α l u v =
      ((1 + α) / (sDivParamA α l * sDivParamB α l)) *
        ((sDivParamB α l / (1 + α)) * v ^ (1 + α) + (sDivParamA α l / (1 + α)) * u ^ (1 + α) -
          (v ^ (1 + α)) ^ (sDivParamB α l / (1 + α)) *
            (u ^ (1 + α)) ^ (sDivParamA α l / (1 + α))) := by
  have h1α : 0 < 1 + α := by linarith
  rw [sDivIntegrand_of_ne_zero hA.ne' hB.ne', ← Real.rpow_mul hv, ← Real.rpow_mul hu,
    mul_div_cancel₀ _ h1α.ne', mul_div_cancel₀ _ h1α.ne']
  field_simp [hA.ne', hB.ne', h1α.ne']; ring

/-- Pointwise nonnegativity of `sDivIntegrand α l u v` on `u, v ≥ 0` in the positive-exponent cone
`0 < sDivParamA α l`, `0 < sDivParamB α l`. -/
theorem sDivIntegrand_nonneg_of_param_pos {α l u v : ℝ} (hα : 0 ≤ α)
    (hA : 0 < sDivParamA α l) (hB : 0 < sDivParamB α l) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ sDivIntegrand α l u v := by
  have h1α : 0 < 1 + α := by linarith
  have hp : 0 ≤ sDivParamB α l / (1 + α) := div_nonneg hB.le h1α.le
  have hq : 0 ≤ sDivParamA α l / (1 + α) := div_nonneg hA.le h1α.le
  have hpq : sDivParamB α l / (1 + α) + sDivParamA α l / (1 + α) = 1 := by
    rw [← add_div, add_comm, sDivParamA_add_sDivParamB, div_self h1α.ne']
  rw [sDivIntegrand_eq_weighted_gap hα hA hB hu hv]
  exact mul_nonneg (div_nonneg h1α.le (mul_pos hA hB).le) (sub_nonneg.2
    (Real.geom_mean_le_arith_mean2_weighted hp hq (Real.rpow_nonneg hv _)
      (Real.rpow_nonneg hu _) hpq))

/-- Pointwise rigidity of `sDivIntegrand α l u v` on `u, v ≥ 0` in the positive-exponent cone:
`sDivIntegrand α l u v = 0 ↔ u = v`. -/
theorem sDivIntegrand_eq_zero_iff_of_param_pos {α l u v : ℝ} (hα : 0 ≤ α)
    (hA : 0 < sDivParamA α l) (hB : 0 < sDivParamB α l) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    sDivIntegrand α l u v = 0 ↔ u = v := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ sDivIntegrand_self hα hu⟩
  have h1α : 0 < 1 + α := by linarith
  have hp : 0 < sDivParamB α l / (1 + α) := div_pos hB h1α
  have hq : 0 < sDivParamA α l / (1 + α) := div_pos hA h1α
  have hpq : sDivParamB α l / (1 + α) + sDivParamA α l / (1 + α) = 1 := by
    rw [← add_div, add_comm, sDivParamA_add_sDivParamB, div_self h1α.ne']
  rw [sDivIntegrand_eq_weighted_gap hα hA hB hu hv, mul_eq_zero] at h0
  have hcoef : (1 + α) / (sDivParamA α l * sDivParamB α l) ≠ 0 :=
    (div_pos h1α (mul_pos hA hB)).ne'
  have heq := (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hp hq
    (Real.rpow_nonneg hv _) (Real.rpow_nonneg hu _) hpq).1
    (sub_eq_zero.1 (h0.resolve_left hcoef)).symm
  exact ((Real.rpow_left_inj hv hu h1α.ne').1 heq).symm

private lemma neg_exp_core_nonneg_and_eq_zero_iff {a c u v : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 < v) :
    let val := (1 / (-a)) * v ^ c - (c / ((-a) * (c + a))) * v ^ (c + a) * u ^ (-a) +
      (1 / (c + a)) * u ^ c
    0 ≤ val ∧ (val = 0 ↔ u = v) := by
  intro val
  set t := u / v
  have ht : 0 < t := div_pos hu hv
  have hca : 0 < c + a := add_pos hc ha
  set p := a / (c + a)
  set q := c / (c + a)
  have hp : 0 < p := div_pos ha hca
  have hq : 0 < q := div_pos hc hca
  have hpq : p + q = 1 := by dsimp [p, q]; rw [← add_div, add_comm, div_self hca.ne']
  have hprod : (t ^ c) ^ p * (t ^ (-a)) ^ q = 1 := by
    rw [← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    have hexp : c * p + -a * q = 0 := by dsimp [p, q]; ring
    rw [hexp, Real.rpow_zero]
  have hval_eq : val = (v ^ c / a) * (p * t ^ c + q * t ^ (-a) - 1) := by
    have htc : u ^ c = v ^ c * t ^ c := by
      dsimp [t]; rw [Real.div_rpow hu.le hv.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hv c).ne']
    have hta : v ^ (c + a) * u ^ (-a) = v ^ c * t ^ (-a) := by
      dsimp [t]
      rw [Real.rpow_add hv, Real.rpow_neg hu.le, Real.rpow_neg ht.le,
        Real.div_rpow hu.le hv.le, inv_div]
      field_simp [(Real.rpow_pos_of_pos hu a).ne', (Real.rpow_pos_of_pos hv a).ne']
    dsimp [val, p, q]
    rw [htc, mul_assoc (c / (-a * (c + a))), hta]
    field_simp [ha.ne', hca.ne']; ring
  have hcoef_pos : 0 < v ^ c / a := div_pos (Real.rpow_pos_of_pos hv c) ha
  have hgap_nn : 0 ≤ p * t ^ c + q * t ^ (-a) - 1 := by
    rw [← hprod]
    exact sub_nonneg.2 (Real.geom_mean_le_arith_mean2_weighted hp.le hq.le
      (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _) hpq)
  refine ⟨hval_eq ▸ mul_nonneg hcoef_pos.le hgap_nn, ?_⟩
  rw [hval_eq, mul_eq_zero, or_iff_right hcoef_pos.ne', sub_eq_zero, ← hprod, eq_comm,
    Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hp hq (Real.rpow_nonneg ht.le _)
      (Real.rpow_nonneg ht.le _) hpq]
  constructor
  · intro hpow
    have h1 : t ^ (c + a) = 1 ^ (c + a) := by
      rw [one_rpow, Real.rpow_add ht, hpow, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
    have ht1 : t = 1 := (Real.rpow_left_inj ht.le zero_le_one hca.ne').1 h1
    exact (div_eq_one_iff_eq hv.ne').1 ht1
  · intro huv
    have ht1 : t = 1 := (div_eq_one_iff_eq hv.ne').2 huv
    simp [ht1]

/-- Pointwise nonnegativity of `sDivIntegrand α l u v` for arbitrary `l : ℝ` when `0 ≤ α` and
`0 < u`, `0 < v`. -/
theorem sDivIntegrand_nonneg_of_pos {α : ℝ} (hα : 0 ≤ α) (l : ℝ) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) : 0 ≤ sDivIntegrand α l u v := by
  have hc : 0 < 1 + α := by linarith
  rcases lt_trichotomy (sDivParamA α l) 0 with hA_neg | hA0 | hA_pos
  · have hB_eq : sDivParamB α l = (1 + α) + (-sDivParamA α l) := by
      linarith [sDivParamA_add_sDivParamB α l]
    have hB_pos : 0 < sDivParamB α l := by linarith
    have hcore := (neg_exp_core_nonneg_and_eq_zero_iff (neg_pos.2 hA_neg) hc hu hv).1
    rw [sDivIntegrand_of_ne_zero hA_neg.ne hB_pos.ne', hB_eq]
    simpa only [neg_neg] using hcore
  · rw [sDivIntegrand_of_paramA_eq_zero hA0]
    set w := (u / v) ^ (1 + α)
    have hw : 0 < w := Real.rpow_pos_of_pos (div_pos hu hv) _
    have h_eq : v ^ (1 + α) * Real.log (v / u) - (1 / (1 + α)) * (v ^ (1 + α) - u ^ (1 + α)) =
        (v ^ (1 + α) / (1 + α)) * (w - 1 - Real.log w) := by
      dsimp [w]
      rw [Real.log_rpow (div_pos hu hv), Real.log_div hu.ne' hv.ne', Real.log_div hv.ne' hu.ne',
        Real.div_rpow hu.le hv.le]
      field_simp [hc.ne', (Real.rpow_pos_of_pos hv (1 + α)).ne']; ring
    rw [h_eq]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hv.le _) hc.le) (sub_one_sub_log_nonneg hw)
  · rcases lt_trichotomy (sDivParamB α l) 0 with hB_neg | hB0 | hB_pos
    · have hA_eq : sDivParamA α l = (1 + α) + (-sDivParamB α l) := by
        linarith [sDivParamA_add_sDivParamB α l]
      have hcore := (neg_exp_core_nonneg_and_eq_zero_iff (neg_pos.2 hB_neg) hc hv hu).1
      have h_eq : sDivIntegrand α l u v =
          (1 / (-(-sDivParamB α l))) * u ^ (1 + α) -
            ((1 + α) / ((-(-sDivParamB α l)) * ((1 + α) + (-sDivParamB α l)))) *
              u ^ ((1 + α) + (-sDivParamB α l)) * v ^ (-(-sDivParamB α l)) +
            (1 / ((1 + α) + (-sDivParamB α l))) * v ^ (1 + α) := by
        rw [sDivIntegrand_of_ne_zero hA_pos.ne' hB_neg.ne, neg_neg, hA_eq]; ring
      rw [h_eq]; exact hcore
    · rw [sDivIntegrand_of_paramB_eq_zero hA_pos.ne' hB0]
      set w := (v / u) ^ (1 + α)
      have hw : 0 < w := Real.rpow_pos_of_pos (div_pos hv hu) _
      have h_eq : u ^ (1 + α) * Real.log (u / v) - (1 / (1 + α)) * (u ^ (1 + α) - v ^ (1 + α)) =
          (u ^ (1 + α) / (1 + α)) * (w - 1 - Real.log w) := by
        dsimp [w]
        rw [Real.log_rpow (div_pos hv hu), Real.log_div hv.ne' hu.ne', Real.log_div hu.ne' hv.ne',
          Real.div_rpow hv.le hu.le]
        field_simp [hc.ne', (Real.rpow_pos_of_pos hu (1 + α)).ne']; ring
      rw [h_eq]
      exact mul_nonneg (div_nonneg (Real.rpow_nonneg hu.le _) hc.le) (sub_one_sub_log_nonneg hw)
    · exact sDivIntegrand_nonneg_of_param_pos hα hA_pos hB_pos hu.le hv.le

/-- Pointwise rigidity of `sDivIntegrand α l u v` for arbitrary `l : ℝ` when `0 ≤ α` and
`0 < u`, `0 < v`: `sDivIntegrand α l u v = 0 ↔ u = v`. -/
theorem sDivIntegrand_eq_zero_iff_of_pos {α : ℝ} (hα : 0 ≤ α) (l : ℝ) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) : sDivIntegrand α l u v = 0 ↔ u = v := by
  have hc : 0 < 1 + α := by linarith
  rcases lt_trichotomy (sDivParamA α l) 0 with hA_neg | hA0 | hA_pos
  · have hB_eq : sDivParamB α l = (1 + α) + (-sDivParamA α l) := by
      linarith [sDivParamA_add_sDivParamB α l]
    have hB_pos : 0 < sDivParamB α l := by linarith
    have hcore := (neg_exp_core_nonneg_and_eq_zero_iff (neg_pos.2 hA_neg) hc hu hv).2
    rw [sDivIntegrand_of_ne_zero hA_neg.ne hB_pos.ne', hB_eq]
    simpa only [neg_neg] using hcore
  · refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ sDivIntegrand_self hα hu.le⟩
    rw [sDivIntegrand_of_paramA_eq_zero hA0] at h0
    set w := (u / v) ^ (1 + α)
    have hw : 0 < w := Real.rpow_pos_of_pos (div_pos hu hv) _
    have h_eq : v ^ (1 + α) * Real.log (v / u) - (1 / (1 + α)) * (v ^ (1 + α) - u ^ (1 + α)) =
        (v ^ (1 + α) / (1 + α)) * (w - 1 - Real.log w) := by
      dsimp [w]
      rw [Real.log_rpow (div_pos hu hv), Real.log_div hu.ne' hv.ne', Real.log_div hv.ne' hu.ne',
        Real.div_rpow hu.le hv.le]
      field_simp [hc.ne', (Real.rpow_pos_of_pos hv (1 + α)).ne']; ring
    rw [h_eq, mul_eq_zero] at h0
    have hw1 : w = 1 := (sub_one_sub_log_eq_zero_iff hw).1
      (h0.resolve_left (div_pos (Real.rpow_pos_of_pos hv _) hc).ne')
    have hdiv1 : u / v = 1 :=
      (Real.rpow_left_inj (div_pos hu hv).le zero_le_one hc.ne').1 (by simpa [w] using hw1)
    exact (div_eq_one_iff_eq hv.ne').1 hdiv1
  · rcases lt_trichotomy (sDivParamB α l) 0 with hB_neg | hB0 | hB_pos
    · have hA_eq : sDivParamA α l = (1 + α) + (-sDivParamB α l) := by
        linarith [sDivParamA_add_sDivParamB α l]
      have hcore := (neg_exp_core_nonneg_and_eq_zero_iff (neg_pos.2 hB_neg) hc hv hu).2
      have h_eq : sDivIntegrand α l u v =
          (1 / (-(-sDivParamB α l))) * u ^ (1 + α) -
            ((1 + α) / ((-(-sDivParamB α l)) * ((1 + α) + (-sDivParamB α l)))) *
              u ^ ((1 + α) + (-sDivParamB α l)) * v ^ (-(-sDivParamB α l)) +
            (1 / ((1 + α) + (-sDivParamB α l))) * v ^ (1 + α) := by
        rw [sDivIntegrand_of_ne_zero hA_pos.ne' hB_neg.ne, neg_neg, hA_eq]; ring
      rw [h_eq, hcore, eq_comm]
    · refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ sDivIntegrand_self hα hu.le⟩
      rw [sDivIntegrand_of_paramB_eq_zero hA_pos.ne' hB0] at h0
      set w := (v / u) ^ (1 + α)
      have hw : 0 < w := Real.rpow_pos_of_pos (div_pos hv hu) _
      have h_eq : u ^ (1 + α) * Real.log (u / v) - (1 / (1 + α)) * (u ^ (1 + α) - v ^ (1 + α)) =
          (u ^ (1 + α) / (1 + α)) * (w - 1 - Real.log w) := by
        dsimp [w]
        rw [Real.log_rpow (div_pos hv hu), Real.log_div hv.ne' hu.ne', Real.log_div hu.ne' hv.ne',
          Real.div_rpow hv.le hu.le]
        field_simp [hc.ne', (Real.rpow_pos_of_pos hu (1 + α)).ne']; ring
      rw [h_eq, mul_eq_zero] at h0
      have hw1 : w = 1 := (sub_one_sub_log_eq_zero_iff hw).1
        (h0.resolve_left (div_pos (Real.rpow_pos_of_pos hu _) hc).ne')
      have hdiv1 : v / u = 1 :=
        (Real.rpow_left_inj (div_pos hv hu).le zero_le_one hc.ne').1 (by simpa [w] using hw1)
      exact ((div_eq_one_iff_eq hu.ne').1 hdiv1).symm
    · exact sDivIntegrand_eq_zero_iff_of_param_pos hα hA_pos hB_pos hu.le hv.le

/-- Pointwise nonnegativity of `dpdIntegrand α u v` for `0 < α` and `u, v ≥ 0`. -/
theorem dpdIntegrand_nonneg_of_pos {α u v : ℝ} (hα : 0 < α) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ dpdIntegrand α u v := by
  rw [← sDivIntegrand_lambda_zero hα.ne']
  exact sDivIntegrand_nonneg_of_param_pos hα.le (by simp) (by simpa using hα) hu hv

/-- Pointwise rigidity of `dpdIntegrand α u v` for `0 < α` and `u, v ≥ 0`. -/
theorem dpdIntegrand_eq_zero_iff_of_pos {α u v : ℝ} (hα : 0 < α) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    dpdIntegrand α u v = 0 ↔ u = v := by
  rw [← sDivIntegrand_lambda_zero hα.ne']
  exact sDivIntegrand_eq_zero_iff_of_param_pos hα.le (by simp) (by simpa using hα) hu hv

end PointwiseRigidity

section IntegralRigidity

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {α l : ℝ} {g f : X → ℝ}

/-- Nonnegativity of `sDivergence ν α l g f` in the positive-exponent cone for `ν`-a.e. nonnegative
`g` and `f`. -/
theorem sDivergence_nonneg_of_param_pos (hα : 0 ≤ α) (hA : 0 < sDivParamA α l)
    (hB : 0 < sDivParamB α l) (hg_nn : ∀ᵐ x ∂ν, 0 ≤ g x) (hf_nn : ∀ᵐ x ∂ν, 0 ≤ f x) :
    0 ≤ sDivergence ν α l g f := by
  rw [sDivergence_def]
  exact integral_nonneg_of_ae (hg_nn.mp (hf_nn.mono fun _ hfx hgx ↦
    sDivIntegrand_nonneg_of_param_pos hα hA hB hgx hfx))

@[simp, grind =] theorem sDivergence_self (hα : 0 ≤ α) (l : ℝ) (hf_nn : ∀ᵐ x ∂ν, 0 ≤ f x) :
    sDivergence ν α l f f = 0 := by
  rw [sDivergence_def, integral_congr_ae (hf_nn.mono fun _ hx ↦ sDivIntegrand_self hα hx),
    integral_zero]

@[simp, grind =] theorem powerDivergence_self (l : ℝ) (hf_nn : ∀ᵐ x ∂ν, 0 ≤ f x) :
    powerDivergence ν l f f = 0 := by
  rw [powerDivergence_def]
  exact sDivergence_self le_rfl l hf_nn

/-- Almost-everywhere rigidity of `sDivergence` in the positive-exponent cone:
`sDivergence ν α l g f = 0 ↔ g =ᵐ[ν] f`. -/
theorem sDivergence_eq_zero_iff_ae_eq_of_param_pos (hα : 0 ≤ α) (hA : 0 < sDivParamA α l)
    (hB : 0 < sDivParamB α l) (hg_meas : AEMeasurable g ν) (hf_meas : AEMeasurable f ν)
    (hg_nn : ∀ᵐ x ∂ν, 0 ≤ g x) (hf_nn : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hg_int : Integrable (fun x ↦ g x ^ (1 + α)) ν)
    (hf_int : Integrable (fun x ↦ f x ^ (1 + α)) ν) :
    sDivergence ν α l g f = 0 ↔ g =ᵐ[ν] f := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ ?_⟩
  · have hint := integrable_sDivIntegrand_of_param_pos hα hA hB hg_meas hf_meas hg_nn hf_nn
      hg_int hf_int
    have hnn : ∀ᵐ x ∂ν, 0 ≤ sDivIntegrand α l (g x) (f x) :=
      hg_nn.mp (hf_nn.mono fun _ hfx hgx ↦ sDivIntegrand_nonneg_of_param_pos hα hA hB hgx hfx)
    rw [sDivergence_def] at h0
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h0, hg_nn, hf_nn]
      with x hx hgx hfx
    exact (sDivIntegrand_eq_zero_iff_of_param_pos hα hA hB hgx hfx).1 hx
  · rw [sDivergence_def, integral_congr_ae (g := fun x ↦ sDivIntegrand α l (f x) (f x))
      (hae.mono fun _ hx ↦ by dsimp only; rw [hx]), ← sDivergence_def, sDivergence_self hα l hf_nn]

/-- Nonnegativity of `sDivergence ν α l g f` for arbitrary `l : ℝ` when `0 ≤ α` and `g`, `f` are
`ν`-a.e. strictly positive. -/
theorem sDivergence_nonneg_of_ae_pos (hα : 0 ≤ α) (l : ℝ) (hg_pos : ∀ᵐ x ∂ν, 0 < g x)
    (hf_pos : ∀ᵐ x ∂ν, 0 < f x) : 0 ≤ sDivergence ν α l g f := by
  rw [sDivergence_def]
  exact integral_nonneg_of_ae (hg_pos.mp (hf_pos.mono fun _ hfx hgx ↦
    sDivIntegrand_nonneg_of_pos hα l hgx hfx))

/-- Almost-everywhere rigidity of `sDivergence` for arbitrary `l : ℝ` when `0 ≤ α`, `g` and `f` are
`ν`-a.e. strictly positive, and the `S`-divergence integrand is `ν`-integrable. -/
theorem sDivergence_eq_zero_iff_ae_eq_of_ae_pos (hα : 0 ≤ α) (l : ℝ)
    (hg_pos : ∀ᵐ x ∂ν, 0 < g x) (hf_pos : ∀ᵐ x ∂ν, 0 < f x)
    (hint : Integrable (fun x ↦ sDivIntegrand α l (g x) (f x)) ν) :
    sDivergence ν α l g f = 0 ↔ g =ᵐ[ν] f := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ ?_⟩
  · have hnn : ∀ᵐ x ∂ν, 0 ≤ sDivIntegrand α l (g x) (f x) :=
      hg_pos.mp (hf_pos.mono fun _ hfx hgx ↦ sDivIntegrand_nonneg_of_pos hα l hgx hfx)
    rw [sDivergence_def] at h0
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h0, hg_pos, hf_pos]
      with x hx hgx hfx
    exact (sDivIntegrand_eq_zero_iff_of_pos hα l hgx hfx).1 hx
  · rw [sDivergence_def, integral_congr_ae (g := fun x ↦ sDivIntegrand α l (f x) (f x))
      (hae.mono fun _ hx ↦ by dsimp only; rw [hx]), ← sDivergence_def,
      sDivergence_self hα l (hf_pos.mono fun _ hx ↦ hx.le)]

/-- Nonnegativity of `densityPowerDivergence ν α g f` for `0 < α` and `ν`-a.e. nonnegative `g`,
`f`. -/
theorem densityPowerDivergence_nonneg_of_pos (hα : 0 < α) (hg_nn : ∀ᵐ x ∂ν, 0 ≤ g x)
    (hf_nn : ∀ᵐ x ∂ν, 0 ≤ f x) : 0 ≤ densityPowerDivergence ν α g f := by
  rw [← sDivergence_lambda_zero_eq_densityPowerDivergence ν hα.ne']
  exact sDivergence_nonneg_of_param_pos hα.le (by simp) (by simpa using hα) hg_nn hf_nn

@[simp, grind =] theorem densityPowerDivergence_self (hα : 0 ≤ α) (hf_nn : ∀ᵐ x ∂ν, 0 ≤ f x) :
    densityPowerDivergence ν α f f = 0 := by
  rw [densityPowerDivergence_def, integral_congr_ae (hf_nn.mono fun _ hx ↦
    dpdIntegrand_self hα hx), integral_zero]

/-- Almost-everywhere rigidity of `densityPowerDivergence` for `0 < α`. -/
theorem densityPowerDivergence_eq_zero_iff_ae_eq_of_pos (hα : 0 < α)
    (hg_meas : AEMeasurable g ν) (hf_meas : AEMeasurable f ν)
    (hg_nn : ∀ᵐ x ∂ν, 0 ≤ g x) (hf_nn : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hg_int : Integrable (fun x ↦ g x ^ (1 + α)) ν)
    (hf_int : Integrable (fun x ↦ f x ^ (1 + α)) ν) :
    densityPowerDivergence ν α g f = 0 ↔ g =ᵐ[ν] f := by
  rw [← sDivergence_lambda_zero_eq_densityPowerDivergence ν hα.ne']
  exact sDivergence_eq_zero_iff_ae_eq_of_param_pos hα.le (by simp) (by simpa using hα)
    hg_meas hf_meas hg_nn hf_nn hg_int hf_int

private lemma kl_pointwise_nonneg_and_eq_zero_iff {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    0 ≤ u * Real.log (u / v) - u + v ∧ (u * Real.log (u / v) - u + v = 0 ↔ u = v) := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp [hv.le, hv.ne, hv.ne']
  · have h_eq : u * Real.log (u / v) - u + v = u * (v / u - 1 - Real.log (v / u)) := by
      rw [Real.log_div hu_pos.ne' hv.ne', Real.log_div hv.ne' hu_pos.ne']
      field_simp [hu_pos.ne']; ring
    rw [h_eq]
    refine ⟨mul_nonneg hu_pos.le (sub_one_sub_log_nonneg (div_pos hv hu_pos)), ?_⟩
    rw [mul_eq_zero, or_iff_right hu_pos.ne', sub_one_sub_log_eq_zero_iff (div_pos hv hu_pos),
      div_eq_one_iff_eq hu_pos.ne', eq_comm]

/-- Nonnegativity of `densityPowerDivergence ν 0 g f` (`densityRelEntropy ν g f`) for
`ν`-probability densities `g` and `f` when `f` is `ν`-a.e. strictly positive. -/
theorem densityPowerDivergence_zero_nonneg (hg : IsProbDensity ν g) (hf : IsProbDensity ν f)
    (hf_pos : ∀ᵐ x ∂ν, 0 < f x) : 0 ≤ densityPowerDivergence ν 0 g f := by
  rw [densityPowerDivergence_zero_eq_densityRelEntropy, densityRelEntropy_def]
  by_cases hint : Integrable (fun x ↦ g x * Real.log (g x / f x)) ν
  · have hsub_int : Integrable (fun x ↦ g x * Real.log (g x / f x) - g x) ν :=
      hint.sub hg.integrable
    have h_eq : ∫ x, g x * Real.log (g x / f x) ∂ν =
        ∫ x, (g x * Real.log (g x / f x) - g x + f x) ∂ν := by
      rw [integral_add hsub_int hf.integrable, integral_sub hint hg.integrable,
        hg.integral_eq_one, hf.integral_eq_one]; ring
    rw [h_eq]
    exact integral_nonneg_of_ae (hg.ae_nonneg.mp (hf_pos.mono fun _ hfx hgx ↦
      (kl_pointwise_nonneg_and_eq_zero_iff hgx hfx).1))
  · rw [integral_undef hint]

/-- Almost-everywhere rigidity of `densityPowerDivergence ν 0 g f` (`densityRelEntropy ν g f`) for
`ν`-probability densities `g` and `f` when `f` is `ν`-a.e. strictly positive and
`x ↦ g x * Real.log (g x / f x)` is `ν`-integrable. -/
theorem densityPowerDivergence_zero_eq_zero_iff_ae_eq (hg : IsProbDensity ν g)
    (hf : IsProbDensity ν f) (hf_pos : ∀ᵐ x ∂ν, 0 < f x)
    (hint : Integrable (fun x ↦ g x * Real.log (g x / f x)) ν) :
    densityPowerDivergence ν 0 g f = 0 ↔ g =ᵐ[ν] f := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ ?_⟩
  · rw [densityPowerDivergence_zero_eq_densityRelEntropy, densityRelEntropy_def] at h0
    have hsub_int : Integrable (fun x ↦ g x * Real.log (g x / f x) - g x) ν :=
      hint.sub hg.integrable
    have h_int_adj : Integrable (fun x ↦ g x * Real.log (g x / f x) - g x + f x) ν :=
      hsub_int.add hf.integrable
    have h0_adj : ∫ x, (g x * Real.log (g x / f x) - g x + f x) ∂ν = 0 := by
      rw [integral_add hsub_int hf.integrable, integral_sub hint hg.integrable,
        h0, hg.integral_eq_one, hf.integral_eq_one]; ring
    have hnn : ∀ᵐ x ∂ν, 0 ≤ g x * Real.log (g x / f x) - g x + f x :=
      hg.ae_nonneg.mp (hf_pos.mono fun _ hfx hgx ↦ (kl_pointwise_nonneg_and_eq_zero_iff hgx hfx).1)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn h_int_adj).1 h0_adj, hg.ae_nonneg,
      hf_pos] with x hx hgx hfx
    exact (kl_pointwise_nonneg_and_eq_zero_iff hgx hfx).2.1 hx
  · rw [densityPowerDivergence_def, integral_congr_ae (g := fun x ↦ dpdIntegrand 0 (f x) (f x))
      (hae.mono fun _ hx ↦ by dsimp only; rw [hx]), ← densityPowerDivergence_def,
      densityPowerDivergence_self le_rfl hf.ae_nonneg]

/-- In the positive-exponent cone `0 < sDivParamA α l`, `0 < sDivParamB α l` with `0 ≤ α`,
`sDivergence ν α l` is a stochastic divergence on all `ν`-a.e. nonnegative functions. -/
theorem isStochasticDivergenceOn_sDivergence_of_param_pos (ν : Measure X) (hα : 0 ≤ α)
    (hA : 0 < sDivParamA α l) (hB : 0 < sDivParamB α l) :
    IsStochasticDivergenceOn {f | ∀ᵐ x ∂ν, 0 ≤ f x} (sDivergence ν α l) :=
  isStochasticDivergenceOn_iff.2
    ⟨fun _ hg _ hf ↦ sDivergence_nonneg_of_param_pos hα hA hB hg hf,
     fun _ hf ↦ sDivergence_self hα l hf⟩

/-- For arbitrary `l : ℝ` and `0 ≤ α`, `sDivergence ν α l` is a stochastic divergence on all
`ν`-a.e. strictly positive functions. -/
theorem isStochasticDivergenceOn_sDivergence_of_ae_pos (ν : Measure X) (hα : 0 ≤ α) (l : ℝ) :
    IsStochasticDivergenceOn {f | ∀ᵐ x ∂ν, 0 < f x} (sDivergence ν α l) :=
  isStochasticDivergenceOn_iff.2
    ⟨fun _ hg _ hf ↦ sDivergence_nonneg_of_ae_pos hα l hg hf,
     fun _ hf ↦ sDivergence_self hα l (hf.mono fun _ hx ↦ hx.le)⟩

/-- For all `0 ≤ α` (including `α = 0`), `densityPowerDivergence ν α` is a stochastic divergence on
all `ν`-a.e. strictly positive `ν`-probability densities. -/
theorem isStochasticDivergenceOn_densityPowerDivergence (ν : Measure X) (hα : 0 ≤ α) :
    IsStochasticDivergenceOn {f | IsProbDensity ν f ∧ ∀ᵐ x ∂ν, 0 < f x}
      (densityPowerDivergence ν α) := by
  refine isStochasticDivergenceOn_iff.2 ⟨fun g hg f hf ↦ ?_, fun f hf ↦
    densityPowerDivergence_self hα hf.1.ae_nonneg⟩
  rcases hα.eq_or_lt with rfl | hα_pos
  · exact densityPowerDivergence_zero_nonneg hg.1 hf.1 hf.2
  · exact densityPowerDivergence_nonneg_of_pos hα_pos hg.1.ae_nonneg hf.1.ae_nonneg

end IntegralRigidity

/-! ### Scaling lower bound and sharpness witnesses -/

section ScalingLowerBound

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {α l ε : ℝ} {g f : X → ℝ}

/-- Closed-form identity for `sDivergence ν α l (fun x ↦ ε * g x) g` when `0 ≤ α`,
`sDivParamA α l ≠ 0`, `sDivParamB α l ≠ 0`, `0 ≤ ε`, and `g` is `ν`-a.e. nonnegative. -/
theorem sDivergence_smul_self (hα : 0 ≤ α) (hA : sDivParamA α l ≠ 0) (hB : sDivParamB α l ≠ 0)
    (hε : 0 ≤ ε) (hg_nn : ∀ᵐ x ∂ν, 0 ≤ g x) :
    sDivergence ν α l (fun x ↦ ε * g x) g =
      (1 / sDivParamA α l - ((1 + α) / (sDivParamA α l * sDivParamB α l)) * ε ^ sDivParamA α l +
        (1 / sDivParamB α l) * ε ^ (1 + α)) * densityPowerMoment ν α g := by
  have h1α : 1 + α ≠ 0 := by linarith
  rw [sDivergence_def, densityPowerMoment_def, ← integral_const_mul]
  refine integral_congr_ae (hg_nn.mono fun x hx ↦ ?_)
  dsimp only
  rw [sDivIntegrand_of_ne_zero hA hB, Real.mul_rpow hε hx, Real.mul_rpow hε hx]
  rcases hx.eq_or_lt with h0 | hpos
  · simp [← h0, Real.zero_rpow h1α, Real.zero_rpow hA, Real.zero_rpow hB]
  · have hprod : g x ^ sDivParamB α l * (ε ^ sDivParamA α l * g x ^ sDivParamA α l) =
        ε ^ sDivParamA α l * g x ^ (1 + α) := by
      rw [mul_left_comm, ← Real.rpow_add hpos, add_comm, sDivParamA_add_sDivParamB]
    rw [mul_assoc _ (g x ^ sDivParamB α l), hprod]; ring

/-- **Sub-scaling lower bound for `sDivergence`**: in the positive-exponent cone
`0 < sDivParamA α l`, `0 < sDivParamB α l` with `0 ≤ α`, if `0 ≤ ε ≤ (B / (1 + α)) ^ (1 / A)` and
`densityPowerMoment ν α g ≤ densityPowerMoment ν α f`, then scaling `g` by `ε` satisfies
`sDivergence ν α l (fun x ↦ ε * g x) g ≤ sDivergence ν α l (fun x ↦ ε * g x) f`. -/
theorem sDivergence_smul_ge_self (hα : 0 ≤ α) (hA : 0 < sDivParamA α l) (hB : 0 < sDivParamB α l)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ (sDivParamB α l / (1 + α)) ^ (1 / sDivParamA α l))
    (hg_meas : AEMeasurable g ν) (hf_meas : AEMeasurable f ν)
    (hg_nn : ∀ᵐ x ∂ν, 0 ≤ g x) (hf_nn : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hg_int : Integrable (fun x ↦ g x ^ (1 + α)) ν)
    (hf_int : Integrable (fun x ↦ f x ^ (1 + α)) ν)
    (hM : densityPowerMoment ν α g ≤ densityPowerMoment ν α f) :
    sDivergence ν α l (fun x ↦ ε * g x) g ≤ sDivergence ν α l (fun x ↦ ε * g x) f := by
  have h1α : 0 < 1 + α := by linarith
  have hεg_nn : ∀ᵐ x ∂ν, 0 ≤ ε * g x := hg_nn.mono fun _ hx ↦ mul_nonneg hε₀ hx
  have hεg_int : Integrable (fun x ↦ (ε * g x) ^ (1 + α)) ν := by
    refine (hg_int.const_mul (ε ^ (1 + α))).congr (hg_nn.mono fun x hx ↦ ?_)
    dsimp only; exact (Real.mul_rpow hε₀ hx).symm
  rw [sDivergence_smul_self hα hA.ne' hB.ne' hε₀ hg_nn,
    sDivergence_eq_split_of_param_pos hα hA hB (hg_meas.const_mul ε) hf_meas hεg_nn hf_nn
      hεg_int hf_int,
    densityPowerMoment_smul hε₀ (by linarith) g]
  have hcross_scale : ∫ x, f x ^ sDivParamB α l * (ε * g x) ^ sDivParamA α l ∂ν =
      ε ^ sDivParamA α l * ∫ x, f x ^ sDivParamB α l * g x ^ sDivParamA α l ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hg_nn.mono fun x hx ↦ ?_)
    dsimp only; rw [Real.mul_rpow hε₀ hx]; ring
  rw [hcross_scale]
  set Mg := densityPowerMoment ν α g
  set Mf := densityPowerMoment ν α f
  have hMg_nn : 0 ≤ Mg := densityPowerMoment_nonneg α hg_nn
  have hMf_nn : 0 ≤ Mf := densityPowerMoment_nonneg α hf_nn
  have hholder := integral_rpow_mul_rpow_le_rpow_moment hα hA hB hg_meas hf_meas hg_nn hf_nn
    hg_int hf_int
  have hmoment_prod : Mf ^ (sDivParamB α l / (1 + α)) * Mg ^ (sDivParamA α l / (1 + α)) ≤ Mf := by
    have hq_nn : 0 ≤ sDivParamA α l / (1 + α) := div_nonneg hA.le h1α.le
    calc Mf ^ (sDivParamB α l / (1 + α)) * Mg ^ (sDivParamA α l / (1 + α))
      _ ≤ Mf ^ (sDivParamB α l / (1 + α)) * Mf ^ (sDivParamA α l / (1 + α)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hMg_nn hM hq_nn)
          (Real.rpow_nonneg hMf_nn _)
      _ = Mf := by
        rcases hMf_nn.eq_or_lt with h0 | hpos
        · simp [← h0, Real.zero_rpow (div_pos hB h1α).ne']
        · rw [← Real.rpow_add hpos, ← add_div, add_comm, sDivParamA_add_sDivParamB,
            div_self h1α.ne', Real.rpow_one]
  have hεA_le : ε ^ sDivParamA α l ≤ sDivParamB α l / (1 + α) := by
    calc ε ^ sDivParamA α l
      _ ≤ ((sDivParamB α l / (1 + α)) ^ (1 / sDivParamA α l)) ^ sDivParamA α l :=
        Real.rpow_le_rpow hε₀ hε₁ hA.le
      _ = sDivParamB α l / (1 + α) := by
        rw [one_div, Real.rpow_inv_rpow (div_pos hB h1α).le hA.ne']
  have hcoef_nn : 0 ≤ 1 / sDivParamA α l -
      ((1 + α) / (sDivParamA α l * sDivParamB α l)) * ε ^ sDivParamA α l := by
    have hmul : ((1 + α) / (sDivParamA α l * sDivParamB α l)) * ε ^ sDivParamA α l ≤
        ((1 + α) / (sDivParamA α l * sDivParamB α l)) * (sDivParamB α l / (1 + α)) :=
      mul_le_mul_of_nonneg_left hεA_le (div_pos h1α (mul_pos hA hB)).le
    have hsimp : ((1 + α) / (sDivParamA α l * sDivParamB α l)) * (sDivParamB α l / (1 + α)) =
        1 / sDivParamA α l := by
      field_simp [hA.ne', hB.ne', h1α.ne']
    linarith
  have hcross_le : ((1 + α) / (sDivParamA α l * sDivParamB α l)) *
      (ε ^ sDivParamA α l * ∫ x, f x ^ sDivParamB α l * g x ^ sDivParamA α l ∂ν) ≤
      ((1 + α) / (sDivParamA α l * sDivParamB α l)) * (ε ^ sDivParamA α l * Mf) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hholder.trans hmoment_prod)
      (Real.rpow_nonneg hε₀ _)) (div_pos h1α (mul_pos hA hB)).le
  have hmono : (1 / sDivParamA α l -
      ((1 + α) / (sDivParamA α l * sDivParamB α l)) * ε ^ sDivParamA α l) * Mg ≤
      (1 / sDivParamA α l -
        ((1 + α) / (sDivParamA α l * sDivParamB α l)) * ε ^ sDivParamA α l) * Mf :=
    mul_le_mul_of_nonneg_left hM hcoef_nn
  linarith

/-- **Sub-scaling lower bound for `densityPowerDivergence`**: for `0 ≤ α` and
`0 ≤ ε ≤ α / (1 + α)`, if `densityPowerMoment ν α g ≤ densityPowerMoment ν α f`, then
`densityPowerDivergence ν α (fun x ↦ ε * g x) g ≤ densityPowerDivergence ν α (fun x ↦ ε * g x) f`.
-/
theorem densityPowerDivergence_smul_ge_self (hα : 0 ≤ α) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ α / (1 + α))
    (hg_meas : AEMeasurable g ν) (hf_meas : AEMeasurable f ν)
    (hg_nn : ∀ᵐ x ∂ν, 0 ≤ g x) (hf_nn : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hg_int : Integrable (fun x ↦ g x ^ (1 + α)) ν)
    (hf_int : Integrable (fun x ↦ f x ^ (1 + α)) ν)
    (hM : densityPowerMoment ν α g ≤ densityPowerMoment ν α f) :
    densityPowerDivergence ν α (fun x ↦ ε * g x) g ≤
      densityPowerDivergence ν α (fun x ↦ ε * g x) f := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · have hε_eq : ε = 0 := le_antisymm (by simpa using hε₁) hε₀
    subst hε_eq
    simp [densityPowerDivergence_def, dpdIntegrand_zero]
  · rw [← sDivergence_lambda_zero_eq_densityPowerDivergence ν hα_pos.ne',
      ← sDivergence_lambda_zero_eq_densityPowerDivergence ν hα_pos.ne']
    refine sDivergence_smul_ge_self hα_pos.le (by simp) (by simpa using hα_pos) hε₀ ?_
      hg_meas hf_meas hg_nn hf_nn hg_int hf_int hM
    simpa [sDivParamA_zero_right, sDivParamB_zero_right] using hε₁

end ScalingLowerBound

/-! ### Sharpness counterexamples and active witnesses on `Bool` -/

section Witnesses

private def boolPMF (p : ℝ) : Bool → ℝ := fun b ↦ if b then p else 1 - p

private lemma isProbDensity_boolPMF {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsProbDensity (Measure.count : Measure Bool) (boolPMF p) := by
  refine isProbDensity_iff.2 ⟨(measurable_of_countable _).aemeasurable,
    ae_of_all _ fun b ↦ by cases b <;> dsimp [boolPMF] <;> linarith, Integrable.of_finite, ?_⟩
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp [Measure.real, boolPMF]

private lemma integral_bool_count (h : Bool → ℝ) :
    ∫ b, h b ∂(Measure.count : Measure Bool) = h true + h false := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp [Measure.real]

/-- **Sharpness of `0 < sDivParamA α l` in `sDivergence_smul_ge_self`**: at `(α, l) = (1 / 2, -3)`
where `sDivParamA α l = -1 / 2 < 0` and `sDivParamB α l = 2 > 0`, there exist `Measure.count`
probability densities `g` and `f` on `Bool` with equal power moments and
`ε = 1 / 4 ∈ [0, (B / (1 + α)) ^ (1 / A)]` for which
`sDivergence Measure.count α l (fun x ↦ ε * g x) f <
  sDivergence Measure.count α l (fun x ↦ ε * g x) g`. -/
theorem exists_bool_sDivergence_smul_lt_self_of_paramA_neg :
    let α : ℝ := 1 / 2
    let l : ℝ := -3
    let ε : ℝ := 1 / 4
    sDivParamA α l = -1 / 2 ∧ sDivParamA α l < 0 ∧
      sDivParamB α l = 2 ∧ 0 < sDivParamB α l ∧
      ε ∈ Set.Icc 0 ((sDivParamB α l / (1 + α)) ^ (1 / sDivParamA α l)) ∧
      ∃ g f : Bool → ℝ,
        IsProbDensity Measure.count g ∧ IsProbDensity Measure.count f ∧
        densityPowerMoment Measure.count α g = densityPowerMoment Measure.count α f ∧
        sDivergence Measure.count α l (fun x ↦ ε * g x) f <
          sDivergence Measure.count α l (fun x ↦ ε * g x) g := by
  dsimp only
  have hA : sDivParamA (1 / 2) (-3) = -1 / 2 := by rw [sDivParamA_def]; norm_num
  have hB : sDivParamB (1 / 2) (-3) = 2 := by rw [sDivParamB_def]; norm_num
  have hbound : (sDivParamB (1 / 2) (-3) / (1 + 1 / 2)) ^ (1 / sDivParamA (1 / 2) (-3)) =
      9 / 16 := by
    rw [hA, hB]
    have h1 : (2 : ℝ) / (1 + 1 / 2) = 4 / 3 := by norm_num
    have h2 : (1 : ℝ) / (-1 / 2) = (-2 : ℤ) := by norm_num
    rw [h1, h2, Real.rpow_intCast]; norm_num
  refine ⟨hA, by linarith, hB, by linarith, ⟨by norm_num, by rw [hbound]; norm_num⟩, ?_⟩
  have hg := isProbDensity_boolPMF (p := 1) zero_le_one le_rfl
  have hf := isProbDensity_boolPMF (p := 0) le_rfl zero_le_one
  have hM : densityPowerMoment Measure.count (1 / 2) (boolPMF 1) =
      densityPowerMoment Measure.count (1 / 2) (boolPMF 0) := by
    rw [densityPowerMoment_def, densityPowerMoment_def, integral_bool_count, integral_bool_count]
    dsimp [boolPMF]; norm_num
  have hqr_pow1 : (1 / 4 : ℝ) ^ (-1 / 2 : ℝ) = 2 := by
    have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [hsq, ← Real.rpow_mul (by norm_num)]; norm_num
  have hqr_pow2 : (1 / 4 : ℝ) ^ (1 + 1 / 2 : ℝ) = 1 / 8 := by
    have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [hsq, ← Real.rpow_mul (by norm_num)]
    have h3 : (2 : ℝ) * (1 + 1 / 2) = (3 : ℕ) := by norm_num
    rw [h3, Real.rpow_natCast]; norm_num
  have hs_f : sDivergence Measure.count (1 / 2) (-3) (fun x ↦ (1 / 4) * boolPMF 1 x) (boolPMF 0) =
      -31 / 16 := by
    rw [sDivergence_def, integral_bool_count]
    dsimp [boolPMF]
    rw [sub_self, sub_zero, sDivIntegrand_of_ne_zero (by linarith) (by linarith),
      sDivIntegrand_of_ne_zero (by linarith) (by linarith), hA, hB]
    simp only [mul_one, mul_zero, hqr_pow1, hqr_pow2]
    norm_num
  have hs_g : sDivergence Measure.count (1 / 2) (-3) (fun x ↦ (1 / 4) * boolPMF 1 x) (boolPMF 1) =
      17 / 16 := by
    rw [sDivergence_def, integral_bool_count]
    dsimp [boolPMF]
    rw [sub_self, mul_zero, sDivIntegrand_self (by norm_num) le_rfl,
      sDivIntegrand_of_ne_zero (by linarith) (by linarith), hA, hB]
    simp only [mul_one, hqr_pow1, hqr_pow2]
    norm_num
  exact ⟨boolPMF 1, boolPMF 0, hg, hf, hM, by linarith⟩

/-- **Sharpness of `0 ≤ ε` in `densityPowerDivergence_smul_ge_self`**: at `α = 1` and `ε = -1`
(which satisfies `ε ≤ α / (1 + α) = 1 / 2` but violates `0 ≤ ε`), there exist strictly positive
`Measure.count` probability densities `g` and `f` on `Bool` with equal power moments such that
`densityPowerDivergence Measure.count 1 (fun x ↦ ε * g x) f <
  densityPowerDivergence Measure.count 1 (fun x ↦ ε * g x) g`. -/
theorem exists_bool_densityPowerDivergence_smul_lt_self_of_eps_neg :
    let α : ℝ := 1
    let ε : ℝ := -1
    ε < 0 ∧ ε ≤ α / (1 + α) ∧
      ∃ g f : Bool → ℝ,
        IsProbDensity Measure.count g ∧ IsProbDensity Measure.count f ∧
        densityPowerMoment Measure.count α g = densityPowerMoment Measure.count α f ∧
        densityPowerDivergence Measure.count α (fun x ↦ ε * g x) f <
          densityPowerDivergence Measure.count α (fun x ↦ ε * g x) g := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hg := isProbDensity_boolPMF (p := 1 / 4) (by norm_num) (by norm_num)
  have hf := isProbDensity_boolPMF (p := 3 / 4) (by norm_num) (by norm_num)
  have hM : densityPowerMoment Measure.count 1 (boolPMF (1 / 4)) =
      densityPowerMoment Measure.count 1 (boolPMF (3 / 4)) := by
    rw [densityPowerMoment_def, densityPowerMoment_def, integral_bool_count, integral_bool_count]
    dsimp [boolPMF]; norm_num
  have h_lt : densityPowerDivergence Measure.count 1 (fun x ↦ (-1) * boolPMF (1 / 4) x)
      (boolPMF (3 / 4)) <
      densityPowerDivergence Measure.count 1 (fun x ↦ (-1) * boolPMF (1 / 4) x)
      (boolPMF (1 / 4)) := by
    rw [densityPowerDivergence_one_eq_integral_sq, densityPowerDivergence_one_eq_integral_sq,
      integral_bool_count, integral_bool_count]
    dsimp [boolPMF]; norm_num
  exact ⟨boolPMF (1 / 4), boolPMF (3 / 4), hg, hf, hM, h_lt⟩

/-- **Active strict-positivity witness for `sDivergence` on `Bool`**: distinct strictly positive
probability densities on `Bool` with respect to `Measure.count` satisfy
`0 < sDivergence Measure.count (1 / 2) (-1 / 2) g f`. -/
theorem exists_bool_sDivergence_pos :
    ∃ g f : Bool → ℝ,
      IsProbDensity Measure.count g ∧ IsProbDensity Measure.count f ∧
      (∀ b, 0 < g b) ∧ (∀ b, 0 < f b) ∧
      0 < sDivergence Measure.count (1 / 2) (-1 / 2) g f := by
  have hg := isProbDensity_boolPMF (p := 1 / 2) (by norm_num) (by norm_num)
  have hf := isProbDensity_boolPMF (p := 1 / 4) (by norm_num) (by norm_num)
  have hg_pos : ∀ b : Bool, 0 < boolPMF (1 / 2) b := fun b ↦ by
    cases b <;> dsimp [boolPMF] <;> norm_num
  have hf_pos : ∀ b : Bool, 0 < boolPMF (1 / 4) b := fun b ↦ by
    cases b <;> dsimp [boolPMF] <;> norm_num
  have hA : 0 < sDivParamA (1 / 2) (-1 / 2) := by rw [sDivParamA_def]; norm_num
  have hB : 0 < sDivParamB (1 / 2) (-1 / 2) := by rw [sDivParamB_def]; norm_num
  have hne : ¬ (boolPMF (1 / 2) =ᵐ[Measure.count] boolPMF (1 / 4)) := fun hae ↦ by
    have ht : boolPMF (1 / 2) true = boolPMF (1 / 4) true := (Measure.ae_count_iff.1 hae) true
    dsimp [boolPMF] at ht; norm_num at ht
  have hpos : 0 < sDivergence Measure.count (1 / 2) (-1 / 2) (boolPMF (1 / 2)) (boolPMF (1 / 4)) :=
    lt_of_le_of_ne (sDivergence_nonneg_of_param_pos (by norm_num) hA hB hg.ae_nonneg hf.ae_nonneg)
      (Ne.symm (mt (sDivergence_eq_zero_iff_ae_eq_of_param_pos (by norm_num) hA hB
        hg.aemeasurable hf.aemeasurable hg.ae_nonneg hf.ae_nonneg
        Integrable.of_finite Integrable.of_finite).1 hne))
  exact ⟨boolPMF (1 / 2), boolPMF (1 / 4), hg, hf, hg_pos, hf_pos, hpos⟩

end Witnesses

end PaperLib.InformationTheory
