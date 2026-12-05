module

public import PaperLib.MeasureTheory.Integral.TwoWeightHardy.Bradley
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Exponentially Weighted Hardy / Agmon Inequality on `(0, ∞)`

Sharp exponentially weighted $L^2$ Hardy / Agmon inequality on $(0, \infty)$: for $\lambda > 0$
and any a.e. strongly measurable $g : \mathbb{R} \to \mathbb{R}$ with
$e^{-\lambda t} g(t)^2 \in L^1(0, \infty)$,
$$
  \int_0^\infty e^{-\lambda t} \left(\int_0^t g(s)\,ds\right)^2 dt
  \le \frac{4}{\lambda^2} \int_0^\infty e^{-\lambda t} g(t)^2\,dt.
$$
The constant $4 / \lambda^2$ is optimal, approached by $g_\alpha(t) = e^{\alpha t}$ as
$\alpha \uparrow \lambda / 2$.

## Main declarations

- Finite-interval IBP & bound: `intervalIntegral_exp_neg_mul_sq_integral_eq`,
  `intervalIntegral_exp_neg_mul_sq_integral_le`
- Local & global integrability and boundary decay:
  `intervalIntegrable_of_integrableOn_exp_neg_mul_sq`,
  `integrableOn_exp_neg_mul_sq_integral_of_integrableOn`,
  `integrableOn_exp_neg_mul_integral_mul_of_integrableOn`,
  `tendsto_exp_neg_mul_sq_integral_atTop`
- Global IBP, Cauchy–Schwarz & sharp Hardy inequality: `integral_exp_neg_mul_sq_integral_eq`,
  `integral_exp_neg_mul_sq_integral_le_mul_sqrt`, `integral_exp_neg_mul_sq_integral_le`
- Bounded & Lipschitz corollaries: `integrableOn_exp_neg_mul_sq_of_ae_abs_le`,
  `integrableOn_exp_neg_mul_sq_integral_of_ae_abs_le`,
  `integral_exp_neg_mul_sq_integral_le_of_ae_abs_le`,
  `integrableOn_exp_neg_mul_sq_deriv_of_lipschitz`,
  `integrableOn_exp_neg_mul_sq_of_lipschitz_eval_zero`,
  `integral_exp_neg_mul_sq_le_of_lipschitz_eval_zero`
- Bridge to `hardyOp` & Bradley constant: `intervalIntegral_eq_hardyOp`,
  `integrableOn_exp_neg_mul_sq_hardyOp_of_integrableOn`,
  `integral_exp_neg_mul_sq_hardyOp_le`, `hardyBradleyConst_two_two_exp_neg`
- Non-vacuity & sharpness witnesses: `integral_exp_neg_mul_sq_const_one`,
  `integral_exp_neg_mul_sq_integral_const_one`, `integral_exp_neg_mul_sq_integral_const_one_lt`,
  `integrableOn_exp_neg_mul_sq_exp`, `integral_exp_neg_mul_sq_exp`,
  `integral_exp_neg_mul_sq_integral_exp`, `exists_not_exponentialHardy_of_lt`
-/

public section
noncomputable section
namespace MeasureTheory
open Filter Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Finite-Interval Integration by Parts and Sharp Bound -/

private lemma hasDerivAt_exp_const_mul (c t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (c * x)) (c * Real.exp (c * t)) t := by
  convert ((hasDerivAt_id' t).const_mul c).exp using 1; ring

private lemma hasDerivAt_exp_neg_mul_div (lam t : ℝ) (hlam : lam ≠ 0) :
    HasDerivAt (fun x ↦ -(1 / lam) * Real.exp (-lam * x)) (Real.exp (-lam * t)) t := by
  convert (hasDerivAt_exp_const_mul (-lam) t).const_mul (-(1 / lam)) using 1; field_simp [hlam]

private lemma ae_hasDerivAt_sq_intervalIntegral {g : ℝ → ℝ} {T : ℝ}
    (hg : IntervalIntegrable g volume 0 T) :
    ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt (fun x ↦ (∫ s in (0 : ℝ)..x, g s) ^ 2)
      (2 * (∫ s in (0 : ℝ)..t, g s) * g t) t := by
  filter_upwards [hg.ae_hasDerivAt_integral] with t ht hmem
  convert (ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).pow 2 using 1; ring

/-- **Finite-interval integration by parts** for the exponentially weighted primitive square:
for `lam ≠ 0`, `T : ℝ`, and `IntervalIntegrable g volume 0 T`. -/
theorem intervalIntegral_exp_neg_mul_sq_integral_eq {lam T : ℝ} {g : ℝ → ℝ}
    (hlam : lam ≠ 0) (hg : IntervalIntegrable g volume 0 T) :
    (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2) +
        (1 / lam) * (Real.exp (-lam * T) * (∫ s in (0 : ℝ)..T, g s) ^ 2) =
      (2 / lam) * ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) * g t := by
  have hexp : Continuous (fun x : ℝ ↦ Real.exp (-lam * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hf : AbsolutelyContinuousOnInterval (fun x ↦ -(1 / lam) * Real.exp (-lam * x)) 0 T :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (continuous_const.mul hexp).continuousOn countable_empty
      (fun t _ ↦ hasDerivAt_exp_neg_mul_div lam t hlam) (hexp.intervalIntegrable 0 T)
  have hG2 : AbsolutelyContinuousOnInterval (fun x ↦ (∫ s in (0 : ℝ)..x, g s) ^ 2) 0 T :=
    (hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).comp_of_contDiffAt
      (φ := fun y : ℝ ↦ y ^ 2) fun _ _ ↦ (contDiff_id.pow 2).contDiffAt
  have hibp := hf.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hG2
    (Eventually.of_forall fun t _ ↦ hasDerivAt_exp_neg_mul_div lam t hlam)
    (ae_hasDerivAt_sq_intervalIntegral hg)
  rw [show ∫ t in (0 : ℝ)..T, -(1 / lam) * Real.exp (-lam * t) *
        (2 * (∫ s in (0 : ℝ)..t, g s) * g t) =
      -(2 / lam) * ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) * g t by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring] at hibp
  simp only [intervalIntegral.integral_same, zero_pow two_ne_zero, mul_zero, sub_zero] at hibp
  linarith

/-- **Finite-interval exponentially weighted Hardy inequality** for `0 < lam`, `0 ≤ T`, and
`g`, `exp (-lam * t) * (g t)^2` interval-integrable on `0..T`. -/
theorem intervalIntegral_exp_neg_mul_sq_integral_le {lam T : ℝ} {g : ℝ → ℝ}
    (hlam : 0 < lam) (hT : 0 ≤ T) (hg : IntervalIntegrable g volume 0 T)
    (hg2 : IntervalIntegrable (fun t ↦ Real.exp (-lam * t) * (g t) ^ 2) volume 0 T) :
    ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2 ≤
      (4 / lam ^ 2) * ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (g t) ^ 2 := by
  have hibp := intervalIntegral_exp_neg_mul_sq_integral_eq hlam.ne' hg
  have hG_c := (hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  have he_c : ContinuousOn (fun t ↦ Real.exp (-lam * t)) (uIcc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hA : IntervalIntegrable (fun t ↦ Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2)
      volume 0 T := (he_c.mul (hG_c.pow 2)).intervalIntegrable
  have hC : IntervalIntegrable (fun t ↦ Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) * g t)
      volume 0 T := hg.continuousOn_mul (he_c.mul hG_c)
  have hmono := intervalIntegral.integral_mono_on hT (hC.const_mul (2 / lam))
    ((hA.const_mul (1 / 2)).add (hg2.const_mul (2 / lam ^ 2))) fun t _ ↦ by
      have hsq : 0 ≤ (1 / 2) * Real.exp (-lam * t) *
          ((∫ s in (0 : ℝ)..t, g s) - (2 / lam) * g t) ^ 2 := by positivity
      linarith [show (1 / 2) * Real.exp (-lam * t) *
          ((∫ s in (0 : ℝ)..t, g s) - (2 / lam) * g t) ^ 2 =
          (1 / 2) * (Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2) +
            (2 / lam ^ 2) * (Real.exp (-lam * t) * (g t) ^ 2) -
            (2 / lam) * (Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) * g t) by ring]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hA.const_mul _) (hg2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hbd : 0 ≤ (1 / lam) * (Real.exp (-lam * T) * (∫ s in (0 : ℝ)..T, g s) ^ 2) := by positivity
  linarith [show (4 / lam ^ 2) * (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (g t) ^ 2) =
    2 * ((2 / lam ^ 2) * ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (g t) ^ 2) by ring]

/-! ### Section 2: Local and Global Weighted Integrability -/

/-- Local interval integrability of `g` on `[0, t]` from `exp (-lam * s) * (g s)^2 ∈ L^1(0, ∞)`. -/
theorem intervalIntegrable_of_integrableOn_exp_neg_mul_sq {lam t : ℝ} {g : ℝ → ℝ}
    (hlam : 0 < lam) (ht : 0 ≤ t)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_int : IntegrableOn (fun s ↦ Real.exp (-lam * s) * (g s) ^ 2) (Ioi 0)) :
    IntervalIntegrable g volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hdom : IntegrableOn (fun s ↦ (1 : ℝ) + Real.exp (lam * t) *
      (Real.exp (-lam * s) * (g s) ^ 2)) (Ioc 0 t) :=
    (integrableOn_const (by simp)).add ((hg_int.mono_set Ioc_subset_Ioi_self).const_mul _)
  refine hdom.mono' (hg_meas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs]
  have hexp : 1 ≤ Real.exp (lam * t) * Real.exp (-lam * s) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [hs.2])
  nlinarith [sq_abs (g s), sq_nonneg (|g s| - 1), sq_nonneg (g s)]

/-- Global weighted integrability of `exp (-lam * t) * (∫ s in 0..t, g s)^2` on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_sq_integral_of_integrableOn {lam : ℝ} {g : ℝ → ℝ}
    (hlam : 0 < lam) (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * (g t) ^ 2) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2) (Ioi 0) := by
  have hgI (T : ℝ) (hT : 0 ≤ T) :=
    intervalIntegrable_of_integrableOn_exp_neg_mul_sq hlam hT hg_meas hg_int
  have hfi (n : ℕ) : IntegrableOn
      (fun t ↦ Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2) (Ioc 0 (n : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).mp <|
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (((hgI n (Nat.cast_nonneg n)).absolutelyContinuousOnInterval_intervalIntegral
          left_mem_uIcc).continuousOn.pow 2)).intervalIntegrable
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
    ((4 / lam ^ 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (g t) ^ 2) 0
    hfi tendsto_natCast_atTop_atTop (Eventually.of_forall fun n ↦ ?_)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simp_rw [show ∀ t, ‖Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2‖ =
      Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2 from fun _ ↦
    Real.norm_of_nonneg (by positivity)]
  have hg2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hn).mpr
    (hg_int.mono_set Ioc_subset_Ioi_self)
  refine (intervalIntegral_exp_neg_mul_sq_integral_le hlam hn (hgI n hn) hg2).trans ?_
  rw [intervalIntegral.integral_of_le hn]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hg_int
    (ae_of_all _ fun _ ↦ by positivity) (Eventually.of_forall Ioc_subset_Ioi_self)) (by positivity)

/-- Global weighted integrability of `exp (-lam * t) * (∫ s in 0..t, g s) * g t` on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_integral_mul_of_integrableOn {lam : ℝ} {g : ℝ → ℝ}
    (hlam : 0 < lam) (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * (g t) ^ 2) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) * g t) (Ioi 0) := by
  have hG2 := integrableOn_exp_neg_mul_sq_integral_of_integrableOn hlam hg_meas hg_int
  have hG_c : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (Ioi 0) := fun t ht ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have hc := ((intervalIntegrable_of_integrableOn_exp_neg_mul_sq hlam (Nat.cast_nonneg n)
      hg_meas hg_int).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
    exact (hc.continuousAt (Filter.mem_of_superset (Ioo_mem_nhds ht hn) fun _ hx ↦ by
      rw [uIcc_of_le (Nat.cast_nonneg n)]; exact ⟨hx.1.le, hx.2.le⟩)).continuousWithinAt
  have hm : AEStronglyMeasurable
      (fun t ↦ Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) * g t) (volume.restrict (Ioi 0)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      (hG_c.aestronglyMeasurable measurableSet_Ioi)).mul hg_meas
  refine ((hG2.add hg_int).const_mul (1 / 2 : ℝ)).mono' hm ?_
  filter_upwards with t; dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have : 0 < Real.exp (-lam * t) := Real.exp_pos _
  nlinarith [sq_nonneg (|∫ s in (0 : ℝ)..t, g s| - |g t|), sq_abs (∫ s in (0 : ℝ)..t, g s),
    sq_abs (g t)]

private lemma tendsto_zero_of_integrableOn_Ioi_of_tendsto {f : ℝ → ℝ} {L : ℝ}
    (hf_int : IntegrableOn f (Ioi 0)) (hf_nn : ∀ t, 0 ≤ f t)
    (hf_lim : Tendsto f atTop (𝓝 L)) : L = 0 := by
  by_contra hne
  have hL_pos : 0 < L := lt_of_le_of_ne (ge_of_tendsto' hf_lim hf_nn) (Ne.symm hne)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hf_lim.eventually (Ici_mem_nhds (by linarith : L / 2 < L)))
  set M₀ : ℝ := max M 1; set I : ℝ := ∫ t in Ioi (0 : ℝ), f t; set R : ℝ := M₀ + 2 * (|I| + 1) / L
  have hMR : M₀ < R := lt_add_of_pos_right M₀ (by positivity)
  have hsub : Ioc M₀ R ⊆ Ioi (0 : ℝ) :=
    fun _ hx ↦ lt_trans (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hx.1
  have hlow : (R - M₀) * (L / 2) ≤ ∫ t in Ioc M₀ R, f t := by
    rw [show (R - M₀) * (L / 2) = ∫ _ in Ioc M₀ R, (L / 2) by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hMR.le), smul_eq_mul]]
    exact setIntegral_mono_on (integrableOn_const (by simp)) (hf_int.mono_set hsub)
      measurableSet_Ioc fun t ht ↦ hM t (le_trans (le_max_left _ _) ht.1.le)
  have hup := setIntegral_mono_set hf_int (ae_of_all _ hf_nn) (Eventually.of_forall hsub)
  have hcalc : (R - M₀) * (L / 2) = |I| + 1 := by simp only [R]; field_simp [hL_pos.ne']; ring
  linarith [le_abs_self I]

private lemma tendsto_and_eq_exp_neg_mul_sq_integral {lam : ℝ} {g : ℝ → ℝ}
    (hlam : 0 < lam) (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * (g t) ^ 2) (Ioi 0)) :
    Tendsto (fun t ↦ Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2) atTop (𝓝 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2 =
        (2 / lam) * ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) * g t := by
  have hG2 := integrableOn_exp_neg_mul_sq_integral_of_integrableOn hlam hg_meas hg_int
  have hcross := integrableOn_exp_neg_mul_integral_mul_of_integrableOn hlam hg_meas hg_int
  have hlimA : Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) *
      (∫ s in (0 : ℝ)..t, g s) ^ 2) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2)) := by
    simpa only [id_eq] using intervalIntegral_tendsto_integral_Ioi 0 hG2 tendsto_id
  have hlimC : Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) *
      (∫ s in (0 : ℝ)..t, g s) * g t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) * g t)) := by
    simpa only [id_eq] using intervalIntegral_tendsto_integral_Ioi 0 hcross tendsto_id
  set A := ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2
  set C := ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) * g t
  have hbd : Tendsto (fun T ↦ Real.exp (-lam * T) * (∫ s in (0 : ℝ)..T, g s) ^ 2)
      atTop (𝓝 (2 * C - lam * A)) := by
    refine ((hlimC.const_mul 2).sub (hlimA.const_mul lam)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hibp := congr_arg (lam * ·) (intervalIntegral_exp_neg_mul_sq_integral_eq hlam.ne'
      (intervalIntegrable_of_integrableOn_exp_neg_mul_sq hlam hT hg_meas hg_int))
    rw [mul_add, ← mul_assoc, mul_one_div_cancel hlam.ne', one_mul, ← mul_assoc,
      show lam * (2 / lam) = 2 by field_simp [hlam.ne']] at hibp
    linarith
  have hL0 := tendsto_zero_of_integrableOn_Ioi_of_tendsto hG2 (fun _ ↦ by positivity) hbd
  refine ⟨by rwa [hL0] at hbd, ?_⟩
  have hlamA : lam * A = 2 * C := by linarith
  calc A = (lam * A) / lam := by field_simp [hlam.ne']
    _ = (2 / lam) * C := by rw [hlamA]; ring

/-- The boundary term `exp (-lam * t) * (∫ s in 0..t, g s)^2` vanishes as `t → ∞`. -/
theorem tendsto_exp_neg_mul_sq_integral_atTop {lam : ℝ} {g : ℝ → ℝ}
    (hlam : 0 < lam) (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * (g t) ^ 2) (Ioi 0)) :
    Tendsto (fun t ↦ Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2) atTop (𝓝 0) :=
  (tendsto_and_eq_exp_neg_mul_sq_integral hlam hg_meas hg_int).1

/-! ### Section 3: Global Integration by Parts, Cauchy–Schwarz, and Sharp Hardy Inequality -/

/-- **Exact integration-by-parts identity on `(0, ∞)`** for the exponentially weighted primitive
square: `∫ exp (-lam * t) * G(t)^2 = (2 / lam) * ∫ exp (-lam * t) * G(t) * g t`,
where `G(t) = ∫ s in 0..t, g s`. -/
theorem integral_exp_neg_mul_sq_integral_eq {lam : ℝ} {g : ℝ → ℝ}
    (hlam : 0 < lam) (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * (g t) ^ 2) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2 =
      (2 / lam) * ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) * g t :=
  (tendsto_and_eq_exp_neg_mul_sq_integral hlam hg_meas hg_int).2

private lemma sq_integral_exp_neg_mul_le {lam : ℝ} {u v : ℝ → ℝ}
    (hu : IntegrableOn (fun t ↦ Real.exp (-lam * t) * (u t) ^ 2) (Ioi 0))
    (hv : IntegrableOn (fun t ↦ Real.exp (-lam * t) * (v t) ^ 2) (Ioi 0))
    (huv : IntegrableOn (fun t ↦ Real.exp (-lam * t) * u t * v t) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * u t * v t) ^ 2 ≤
      (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (u t) ^ 2) *
        (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (v t) ^ 2) := by
  set A := ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (u t) ^ 2
  set B := ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (v t) ^ 2
  set C := ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * u t * v t
  have hquad (x : ℝ) : 0 ≤ x ^ 2 * A - 2 * x * C + B := by
    have h1 : Integrable (fun t ↦ x ^ 2 * (Real.exp (-lam * t) * (u t) ^ 2))
        (volume.restrict (Ioi 0)) := hu.const_mul _
    have h2 : Integrable (fun t ↦ (2 * x) * (Real.exp (-lam * t) * u t * v t))
        (volume.restrict (Ioi 0)) := huv.const_mul _
    calc 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (x * u t - v t) ^ 2 :=
          setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity
      _ = ∫ t in Ioi (0 : ℝ), ((x ^ 2 * (Real.exp (-lam * t) * (u t) ^ 2) -
            (2 * x) * (Real.exp (-lam * t) * u t * v t)) + Real.exp (-lam * t) * (v t) ^ 2) :=
          setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
      _ = (∫ t in Ioi (0 : ℝ), (x ^ 2 * (Real.exp (-lam * t) * (u t) ^ 2) -
            (2 * x) * (Real.exp (-lam * t) * u t * v t))) + B := integral_add (h1.sub h2) hv
      _ = x ^ 2 * A - 2 * x * C + B := by
          rw [integral_sub h1 h2, integral_const_mul, integral_const_mul]
  have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity
  rcases hA_nn.eq_or_lt with hA0 | hApos
  · rw [← hA0, zero_mul]
    have hC0 : C = 0 := by
      by_contra hCne
      have hval := hquad ((|B| + 1) / (2 * C)); rw [← hA0, mul_zero, zero_sub] at hval
      linarith [le_abs_self B, show 2 * ((|B| + 1) / (2 * C)) * C = |B| + 1 by field_simp [hCne]]
    simp [hC0]
  · have hval := hquad (C / A)
    rw [show (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A by
      field_simp [hApos.ne']; ring] at hval
    exact (div_le_iff₀ hApos).mp (by linarith) |>.trans_eq (mul_comm B A)

/-- **Cauchy–Schwarz step** for the exponentially weighted Hardy inequality:
`∫ exp (-lam * t) * G(t)^2 ≤ (2 / lam) * √(∫ exp (-lam * t) * G(t)^2) * √(∫ exp (-lam * t) * g^2)`
where `G(t) = ∫ s in 0..t, g s`. -/
theorem integral_exp_neg_mul_sq_integral_le_mul_sqrt {lam : ℝ} {g : ℝ → ℝ}
    (hlam : 0 < lam) (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * (g t) ^ 2) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2 ≤
      (2 / lam) *
        Real.sqrt (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2) *
        Real.sqrt (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (g t) ^ 2) := by
  have hG2 := integrableOn_exp_neg_mul_sq_integral_of_integrableOn hlam hg_meas hg_int
  have hcross := integrableOn_exp_neg_mul_integral_mul_of_integrableOn hlam hg_meas hg_int
  have hA_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity
  have hC_le : ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) * g t ≤
      Real.sqrt (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2) *
        Real.sqrt (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (g t) ^ 2) := by
    rw [← Real.sqrt_mul hA_nn]
    exact (le_abs_self _).trans <| (Real.sqrt_sq_eq_abs _).symm.trans_le
      (Real.sqrt_le_sqrt (sq_integral_exp_neg_mul_le hG2 hg_int hcross))
  conv_lhs => rw [integral_exp_neg_mul_sq_integral_eq hlam hg_meas hg_int]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hC_le (by positivity)

/-- **Sharp exponentially weighted Hardy / Agmon inequality on `(0, ∞)`**: for `0 < lam`,
`AEStronglyMeasurable g (volume.restrict (Ioi 0))`, and `exp (-lam * t) * (g t)^2 ∈ L^1(0, ∞)`,
`∫ exp (-lam * t) * (∫_0^t g)^2 ≤ (4 / lam^2) * ∫ exp (-lam * t) * g^2`. -/
theorem integral_exp_neg_mul_sq_integral_le {lam : ℝ} {g : ℝ → ℝ}
    (hlam : 0 < lam) (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * (g t) ^ 2) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2 ≤
      (4 / lam ^ 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (g t) ^ 2 := by
  set A := ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2
  set B := ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (g t) ^ 2
  have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity
  have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity
  have hcs := integral_exp_neg_mul_sq_integral_le_mul_sqrt hlam hg_meas hg_int
  rcases hA_nn.eq_or_lt with hA0 | hApos
  · rw [← hA0]; positivity
  · have hdiv : Real.sqrt A ≤ (2 / lam) * Real.sqrt B := by
      refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.mpr hApos)
      calc Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA_nn
        _ ≤ (2 / lam) * Real.sqrt A * Real.sqrt B := hcs
        _ = (2 / lam) * Real.sqrt B * Real.sqrt A := by ring
    calc A = (Real.sqrt A) ^ 2 := (Real.sq_sqrt hA_nn).symm
      _ ≤ ((2 / lam) * Real.sqrt B) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg A) hdiv 2
      _ = (4 / lam ^ 2) * B := by rw [mul_pow, Real.sq_sqrt hB_nn]; ring

/-! ### Section 4: Bounded and Lipschitz Turnkey Corollaries -/

section Bounded
variable {lam M : ℝ} {g : ℝ → ℝ}
/-- Weighted-$L^2$ integrability of an a.e. bounded function on `(0, ∞)` under `exp (-lam * t)`. -/
theorem integrableOn_exp_neg_mul_sq_of_ae_abs_le (hlam : 0 < lam)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hbound : ∀ᵐ t ∂volume.restrict (Ioi 0), |g t| ≤ M) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * (g t) ^ 2) (Ioi 0) := by
  have hm : AEStronglyMeasurable (fun t ↦ Real.exp (-lam * t) * (g t) ^ 2)
      (volume.restrict (Ioi 0)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      (hg_meas.pow 2)
  refine ((integrableOn_exp_mul_Ioi (a := -lam) (by linarith) 0).mul_const (M ^ 2)).mono' hm ?_
  filter_upwards [hbound] with t ht
  rw [Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← sq_abs (g t)]; exact sq_le_sq' (by linarith [abs_nonneg (g t)]) ht

/-- Weighted-$L^2$ integrability of `∫ s in 0..t, g s` for an a.e. bounded `g`. -/
theorem integrableOn_exp_neg_mul_sq_integral_of_ae_abs_le (hlam : 0 < lam)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hbound : ∀ᵐ t ∂volume.restrict (Ioi 0), |g t| ≤ M) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2) (Ioi 0) :=
  integrableOn_exp_neg_mul_sq_integral_of_integrableOn hlam hg_meas
    (integrableOn_exp_neg_mul_sq_of_ae_abs_le hlam hg_meas hbound)

/-- Sharp exponentially weighted Hardy inequality for an a.e. bounded function `g` on `(0, ∞)`. -/
theorem integral_exp_neg_mul_sq_integral_le_of_ae_abs_le (hlam : 0 < lam)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hbound : ∀ᵐ t ∂volume.restrict (Ioi 0), |g t| ≤ M) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2 ≤
      (4 / lam ^ 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (g t) ^ 2 :=
  integral_exp_neg_mul_sq_integral_le hlam hg_meas
    (integrableOn_exp_neg_mul_sq_of_ae_abs_le hlam hg_meas hbound)
end Bounded

section Lipschitz
variable {lam : ℝ} {K : ℝ≥0} {v : ℝ → ℝ}
/-- Weighted-$L^2$ integrability of `deriv v` for any globally Lipschitz `v : ℝ → ℝ`. -/
theorem integrableOn_exp_neg_mul_sq_deriv_of_lipschitz (hlam : 0 < lam) (hv : LipschitzWith K v) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * (deriv v t) ^ 2) (Ioi 0) :=
  integrableOn_exp_neg_mul_sq_of_ae_abs_le hlam (measurable_deriv v).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hv)

private lemma intervalIntegral_deriv_eq_of_lipschitz (hv : LipschitzWith K v) (hv0 : v 0 = 0)
    (t : ℝ) : ∫ s in (0 : ℝ)..t, deriv v s = v t := by
  have hac : AbsolutelyContinuousOnInterval v 0 t :=
    hv.lipschitzOnWith.absolutelyContinuousOnInterval
  simpa only [hv0, sub_zero] using hac.integral_deriv_eq_sub_of_finiteDimensional

/-- Weighted-$L^2$ integrability of a globally Lipschitz function `v : ℝ → ℝ` with `v 0 = 0`. -/
theorem integrableOn_exp_neg_mul_sq_of_lipschitz_eval_zero (hlam : 0 < lam)
    (hv : LipschitzWith K v) (hv0 : v 0 = 0) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * (v t) ^ 2) (Ioi 0) := by
  simpa only [intervalIntegral_deriv_eq_of_lipschitz hv hv0] using
    integrableOn_exp_neg_mul_sq_integral_of_integrableOn hlam
      (measurable_deriv v).aestronglyMeasurable
      (integrableOn_exp_neg_mul_sq_deriv_of_lipschitz hlam hv)

/-- Exponentially weighted Hardy inequality for globally Lipschitz functions with `v 0 = 0`. -/
theorem integral_exp_neg_mul_sq_le_of_lipschitz_eval_zero (hlam : 0 < lam)
    (hv : LipschitzWith K v) (hv0 : v 0 = 0) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (v t) ^ 2 ≤
      (4 / lam ^ 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (deriv v t) ^ 2 := by
  simpa only [intervalIntegral_deriv_eq_of_lipschitz hv hv0] using
    integral_exp_neg_mul_sq_integral_le hlam (measurable_deriv v).aestronglyMeasurable
      (integrableOn_exp_neg_mul_sq_deriv_of_lipschitz hlam hv)
end Lipschitz

/-! ### Section 5: Bridge to `MeasureTheory.hardyOp` and Bradley's Constant -/

/-- For every `g : ℝ → ℝ` and `0 ≤ t`, `∫ s in 0..t, g s` coincides with `hardyOp g t`. -/
theorem intervalIntegral_eq_hardyOp (g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, g s = hardyOp g t := by
  rw [hardyOp_def, intervalIntegral.integral_of_le ht]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc.symm

/-- Global weighted integrability of `exp (-lam * t) * (hardyOp g t)^2` on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_sq_hardyOp_of_integrableOn {lam : ℝ} {g : ℝ → ℝ} (hlam : 0 < lam)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * (g t) ^ 2) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * (hardyOp g t) ^ 2) (Ioi 0) :=
  (integrableOn_exp_neg_mul_sq_integral_of_integrableOn hlam hg_meas hg_int).congr_fun
    (fun _ ht ↦ by dsimp only; rw [intervalIntegral_eq_hardyOp g (le_of_lt ht)]) measurableSet_Ioi

/-- Sharp exponentially weighted Hardy inequality stated directly via `MeasureTheory.hardyOp`. -/
theorem integral_exp_neg_mul_sq_hardyOp_le {lam : ℝ} {g : ℝ → ℝ} (hlam : 0 < lam)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * (g t) ^ 2) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (hardyOp g t) ^ 2 ≤
      (4 / lam ^ 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (g t) ^ 2 := by
  have heq : ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (hardyOp g t) ^ 2 =
      ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ by
      rw [intervalIntegral_eq_hardyOp g (le_of_lt ht)]
  rw [heq]; exact integral_exp_neg_mul_sq_integral_le hlam hg_meas hg_int

private lemma integral_exp_mul_interval {α t : ℝ} (hα : α ≠ 0) :
    ∫ s in (0 : ℝ)..t, Real.exp (α * s) = (Real.exp (α * t) - 1) / α := by
  have hd (s : ℝ) : HasDerivAt (fun x ↦ Real.exp (α * x) / α) (Real.exp (α * s)) s := by
    convert (hasDerivAt_exp_const_mul α s).div_const α using 1; field_simp [hα]
  simpa only [mul_zero, Real.exp_zero, sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hd s)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)

/-- For `p = q = 2` and equal exponential weights `h(t) = ω(t) = exp (-lam * t)` (`lam > 0`),
Bradley's two-weight constant equals `1 / lam`. -/
theorem hardyBradleyConst_two_two_exp_neg {lam : ℝ} (hlam : 0 < lam) :
    hardyBradleyConst 2 2 (fun t ↦ ENNReal.ofReal (Real.exp (-lam * t)))
      (fun t ↦ ENNReal.ofReal (Real.exp (-lam * t))) = ENNReal.ofReal (1 / lam) := by
  have hterm (t : ℝ) (ht : 0 < t) :
      (∫⁻ s in Ioi t, ENNReal.ofReal (Real.exp (-lam * s))) ^ (1 / 2 : ℝ) *
        (∫⁻ s in Ioo 0 t,
          (ENNReal.ofReal (Real.exp (-lam * s))) ^ (-(1 / ((2 : ℝ) - 1)))) ^ (1 - 1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (1 - Real.exp (-lam * t)) / lam) := by
    have h1 : ∫⁻ s in Ioi t, ENNReal.ofReal (Real.exp (-lam * s)) =
        ENNReal.ofReal (Real.exp (-lam * t) / lam) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) t)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), integral_exp_mul_Ioi (by linarith) t,
        neg_div_neg_eq]
    have h2 : ∫⁻ s in Ioo 0 t,
        (ENNReal.ofReal (Real.exp (-lam * s))) ^ (-(1 / ((2 : ℝ) - 1))) =
        ENNReal.ofReal ((Real.exp (lam * t) - 1) / lam) := by
      have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (lam * s)) volume 0 t :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
      rw [setLIntegral_congr_fun measurableSet_Ioo (fun _ _ ↦ by
            rw [show -(1 / ((2 : ℝ) - 1)) = (-1 : ℝ) by norm_num, ENNReal.rpow_neg_one,
              ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_mul, neg_neg]),
        setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hint)
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        ← intervalIntegral.integral_of_le ht.le, integral_exp_mul_interval hlam.ne']
    have hsub : 0 ≤ 1 - Real.exp (-lam * t) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have hmul : (Real.exp (-lam * t) / lam) * ((Real.exp (lam * t) - 1) / lam) =
        (1 - Real.exp (-lam * t)) / lam ^ 2 := by
      rw [show (Real.exp (-lam * t) / lam) * ((Real.exp (lam * t) - 1) / lam) =
        (Real.exp (-lam * t) * Real.exp (lam * t) - Real.exp (-lam * t)) / lam ^ 2 by ring,
        ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    rw [h1, h2, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (-lam * t) / lam), hmul,
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg hsub (sq_nonneg _)) (by norm_num)]
    congr 1; rw [← Real.sqrt_eq_rpow, Real.sqrt_div hsub, Real.sqrt_sq hlam.le]
  rw [hardyBradleyConst_def]
  refine le_antisymm (iSup_le fun ⟨t, ht⟩ ↦ ?_) ?_
  · rw [hterm t ht]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hlam.le)
    exact (Real.sqrt_le_sqrt (by linarith [Real.exp_pos (-lam * t)])).trans_eq Real.sqrt_one
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
    have hsub1 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-lam * t)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
    have hreal : Tendsto (fun t : ℝ ↦ Real.sqrt (1 - Real.exp (-lam * t)) / lam) atTop
        (𝓝 (1 / lam)) := by
      simpa only [Function.comp_def, Real.sqrt_one] using
        ((Real.continuous_sqrt.tendsto 1).comp hsub1).div_const lam
    refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto (1 / lam)).comp hreal) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Function.comp_def]; rw [← hterm t ht]; exact le_iSup_of_le ⟨t, ht⟩ le_rfl

/-! ### Section 6: Non-Vacuity Witnesses and Sharpness of the Constant `4 / lam ^ 2` -/

/-- Exact evaluation of the squared weighted $L^2$ norm of `g = 1` on `(0, ∞)`: `1 / lam`. -/
theorem integral_exp_neg_mul_sq_const_one {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (1 : ℝ) ^ 2 = 1 / lam := by
  simp only [one_pow, mul_one]
  rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero, neg_div_neg_eq]

/-- Exact evaluation of the squared weighted $L^2$ norm of the primitive of `g = 1` on `(0, ∞)`:
`2 / lam^3`. -/
theorem integral_exp_neg_mul_sq_integral_const_one {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ _ in (0 : ℝ)..t, (1 : ℝ)) ^ 2 = 2 / lam ^ 3 := by
  have h1 : ∀ t : ℝ, (∫ _ in (0 : ℝ)..t, (1 : ℝ)) = t := fun _ ↦ by simp
  have h1_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * (1 : ℝ) ^ 2) (Ioi 0) :=
    integrableOn_exp_neg_mul_sq_of_ae_abs_le (M := 1) hlam aestronglyMeasurable_const
      (ae_of_all _ fun _ ↦ by norm_num)
  have hlim_pow (k : ℕ) : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t) * t ^ k) atTop (𝓝 0) :=
    (show Tendsto (fun t : ℝ ↦ (lam ^ k)⁻¹ * ((lam * t) ^ k * Real.exp (-(lam * t)))) atTop (𝓝 0) by
      simpa only [Function.comp_def, id_eq, mul_zero] using
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
          (tendsto_id.const_mul_atTop hlam)).const_mul (lam ^ k)⁻¹).congr fun t ↦ by
      rw [mul_pow, ← neg_mul]; field_simp [pow_ne_zero k hlam.ne']
  have hF1 : ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * t = 1 / lam ^ 2 := by
    let F : ℝ → ℝ := fun t ↦ -Real.exp (-lam * t) * (t / lam + 1 / lam ^ 2)
    have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-lam * t) * t) t := fun t _ ↦ by
      have hexp : HasDerivAt (fun x ↦ -Real.exp (-lam * x)) (lam * Real.exp (-lam * t)) t := by
        convert (hasDerivAt_exp_const_mul (-lam) t).neg using 1; ring
      have hlin : HasDerivAt (fun x : ℝ ↦ x / lam + 1 / lam ^ 2) (1 / lam) t := by
        convert ((hasDerivAt_id' t).div_const lam).add (hasDerivAt_const t (1 / lam ^ 2)) using 1
        ring
      convert hexp.mul hlin using 1; field_simp [hlam.ne']; ring
    have hF_lim : Tendsto F atTop (𝓝 0) := by
      rw [show F = fun t ↦ -(1 / lam) * (Real.exp (-lam * t) * t ^ 1) -
          (1 / lam ^ 2) * (Real.exp (-lam * t) * t ^ 0) from funext fun t ↦ by
        simp only [F, pow_one, pow_zero]; ring]
      simpa only [mul_zero, sub_zero] using
        ((hlim_pow 1).const_mul (-(1 / lam))).sub ((hlim_pow 0).const_mul (1 / lam ^ 2))
    have hint : IntegrableOn (fun t ↦ Real.exp (-lam * t) * t) (Ioi 0) := by
      simpa only [h1, mul_one] using
        integrableOn_exp_neg_mul_integral_mul_of_integrableOn hlam aestronglyMeasurable_const h1_int
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hF_lim]; simp [F]
  rw [integral_exp_neg_mul_sq_integral_eq hlam aestronglyMeasurable_const h1_int]
  simp_rw [h1, mul_one]; rw [hF1]; ring

/-- Non-vacuity witness at `g = 1`: `2 / lam^3 < (4 / lam^2) * (1 / lam)`. -/
theorem integral_exp_neg_mul_sq_integral_const_one_lt {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ _ in (0 : ℝ)..t, (1 : ℝ)) ^ 2 <
      (4 / lam ^ 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (1 : ℝ) ^ 2 := by
  rw [integral_exp_neg_mul_sq_integral_const_one hlam, integral_exp_neg_mul_sq_const_one hlam,
    show (4 / lam ^ 2) * (1 / lam) = 4 / lam ^ 3 by ring]
  exact div_lt_div_of_pos_right (by norm_num) (pow_pos hlam 3)

private lemma exp_neg_mul_sq_exp (lam α t : ℝ) :
    Real.exp (-lam * t) * (Real.exp (α * t)) ^ 2 = Real.exp (-(lam - 2 * α) * t) := by
  rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Weighted-$L^2$ integrability of `g(t) = exp (α * t)` for `2 * α < lam`. -/
theorem integrableOn_exp_neg_mul_sq_exp {lam α : ℝ} (hα : 2 * α < lam) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * (Real.exp (α * t)) ^ 2) (Ioi 0) := by
  simp_rw [exp_neg_mul_sq_exp]; exact integrableOn_exp_mul_Ioi (by linarith) 0

/-- Exact evaluation of the squared weighted $L^2$ norm of `g(t) = exp (α * t)` for `2 * α < lam`:
`1 / (lam - 2 * α)`. -/
theorem integral_exp_neg_mul_sq_exp {lam α : ℝ} (hα : 2 * α < lam) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (Real.exp (α * t)) ^ 2 = 1 / (lam - 2 * α) := by
  simp_rw [exp_neg_mul_sq_exp]
  rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero, neg_div_neg_eq]

/-- Exact evaluation of the squared weighted $L^2$ norm of the primitive of `g(t) = exp (α * t)`
for `0 < lam`, `α ≠ 0`, and `2 * α < lam`: `2 / (lam * (lam - α) * (lam - 2 * α))`. -/
theorem integral_exp_neg_mul_sq_integral_exp {lam α : ℝ}
    (hlam : 0 < lam) (hα_ne : α ≠ 0) (hα : 2 * α < lam) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, Real.exp (α * s)) ^ 2 =
      2 / (lam * (lam - α) * (lam - 2 * α)) := by
  have h1 : lam - 2 * α ≠ 0 := by linarith
  have h2 : lam - α ≠ 0 := by linarith
  have hi1 : Integrable (fun t ↦ Real.exp (-(lam - 2 * α) * t)) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hi2 : Integrable (fun t ↦ 2 * Real.exp (-(lam - α) * t)) (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul 2
  have hi12 : Integrable (fun t ↦ Real.exp (-(lam - 2 * α) * t) - 2 * Real.exp (-(lam - α) * t))
      (volume.restrict (Ioi 0)) := hi1.sub hi2
  have hi3 : Integrable (fun t ↦ Real.exp (-lam * t)) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hexp_eq (t : ℝ) : Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, Real.exp (α * s)) ^ 2 =
      (1 / α ^ 2) * ((Real.exp (-(lam - 2 * α) * t) - 2 * Real.exp (-(lam - α) * t)) +
        Real.exp (-lam * t)) := by
    rw [integral_exp_mul_interval hα_ne,
      show Real.exp (-lam * t) * ((Real.exp (α * t) - 1) / α) ^ 2 =
        (1 / α ^ 2) * (Real.exp (-lam * t) * (Real.exp (α * t)) ^ 2 -
          2 * (Real.exp (-lam * t) * Real.exp (α * t)) + Real.exp (-lam * t)) by ring,
      exp_neg_mul_sq_exp, ← Real.exp_add]
    congr 2; congr 2; congr 1; ring
  calc ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, Real.exp (α * s)) ^ 2
      = (1 / α ^ 2) * ∫ t in Ioi (0 : ℝ),
          ((Real.exp (-(lam - 2 * α) * t) - 2 * Real.exp (-(lam - α) * t)) +
            Real.exp (-lam * t)) := by simp_rw [hexp_eq]; rw [integral_const_mul]
    _ = (1 / α ^ 2) * (1 / (lam - 2 * α) - 2 * (1 / (lam - α)) + 1 / lam) := by
          rw [integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul,
            integral_exp_mul_Ioi (by linarith) 0, integral_exp_mul_Ioi (by linarith) 0,
            integral_exp_mul_Ioi (by linarith) 0]
          simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
    _ = 2 / (lam * (lam - α) * (lam - 2 * α)) := by
          rw [show (1 / (lam - 2 * α) - 2 * (1 / (lam - α)) + 1 / lam) =
            2 * α ^ 2 / (lam * (lam - α) * (lam - 2 * α)) by field_simp [hlam.ne', h1, h2]; ring]
          field_simp [hα_ne, hlam.ne', h1, h2]

/-- **Sharpness of the constant `4 / lam ^ 2`**: for every `lam > 0` and every `C < 4 / lam ^ 2`,
there exists a continuous function `g : ℝ → ℝ` with `exp (-lam * t) * (g t)^2 ∈ L^1(0, ∞)`
for which the inequality with constant `C` strictly fails. -/
theorem exists_not_exponentialHardy_of_lt {lam C : ℝ} (hlam : 0 < lam) (hC : C < 4 / lam ^ 2) :
    ∃ g : ℝ → ℝ, Continuous g ∧
      IntegrableOn (fun t ↦ Real.exp (-lam * t) * (g t) ^ 2) (Ioi 0) ∧
      C * ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (g t) ^ 2 <
        ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, g s) ^ 2 := by
  obtain ⟨α, hα_pos, hα_lt, hratio⟩ :
      ∃ α : ℝ, 0 < α ∧ 2 * α < lam ∧ C < 2 / (lam * (lam - α)) := by
    by_cases hC0 : C ≤ 0
    · refine ⟨lam / 4, by linarith, by linarith, lt_of_le_of_lt hC0 ?_⟩
      have : 0 < lam - lam / 4 := by linarith
      positivity
    · push Not at hC0
      have hgap : 0 < 4 - C * lam ^ 2 := by
        have := (lt_div_iff₀ (sq_pos_of_pos hlam)).mp hC; linarith
      let η : ℝ := min (lam / 4) ((4 - C * lam ^ 2) / (4 * lam * C))
      have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
      have hη_le1 : η ≤ lam / 4 := min_le_left _ _
      have hη_le2 : η ≤ (4 - C * lam ^ 2) / (4 * lam * C) := min_le_right _ _
      refine ⟨lam / 2 - η, by linarith, by linarith, ?_⟩
      rw [lt_div_iff₀ (mul_pos hlam (by linarith))]
      have hmul : 4 * lam * C * η ≤ 4 - C * lam ^ 2 := by
        have := mul_le_mul_of_nonneg_left hη_le2 (by positivity : 0 ≤ 4 * lam * C)
        rwa [mul_div_cancel₀ _ (by positivity)] at this
      nlinarith
  refine ⟨fun t ↦ Real.exp (α * t), Real.continuous_exp.comp (continuous_const.mul continuous_id),
    integrableOn_exp_neg_mul_sq_exp hα_lt, ?_⟩
  rw [integral_exp_neg_mul_sq_exp hα_lt,
    integral_exp_neg_mul_sq_integral_exp hlam hα_pos.ne' hα_lt]
  have : 0 < lam - 2 * α := by linarith
  exact (mul_lt_mul_of_pos_right hratio (by positivity)).trans_eq
    (by rw [div_mul_div_comm, mul_one])

end MeasureTheory
