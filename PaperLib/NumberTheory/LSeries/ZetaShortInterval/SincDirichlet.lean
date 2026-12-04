module

public import PaperLib.NumberTheory.LSeries.ZetaShortInterval.SincAbel
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Dirichlet–Wallis–Sinc Integral Identity and Interior Vanishing

This module proves the Dirichlet–Wallis–sinc integral identity and interior vanishing of the
oscillatory phase-kernel integral:

1. $\int_0^1 \frac{1 - (\sin y) / y}{y}\,dy - \int_1^\infty \frac{|\sin y|}{y^2}\,dy = -\log 2$;
2. $\lim_{Y \to \infty} \int_0^Y \varphi_v(y)\,\frac{dy}{y} = 0$ for every $v \in (-1, 1)$.

## Main declarations

- `RiemannZeta.integral_sinSign_mul_ibp`
- `RiemannZeta.integral_one_sub_sinc_sub_integral_abs_sin_div_sq`
- `RiemannZeta.tendsto_integral_sincPhaseKernel_zero`
-/

@[expose] public section

open Complex Filter MeasureTheory
open scoped Interval Real Topology

namespace RiemannZeta

/-! ### 1. Piecewise Integration by Parts and Abel-Limit Transfer for $H_v$ -/

private lemma tendsto_integral_left_nhdsGT {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : IntervalIntegrable f volume 0 b) :
    Tendsto (fun δ : ℝ ↦ ∫ y in δ..b, f y) (𝓝[>] 0) (𝓝 (∫ y in (0 : ℝ)..b, f y)) := by
  have hint : IntegrableOn f (Set.uIcc 0 b) volume := by
    rw [Set.uIcc_of_le hb.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mp hf
  have hc := intervalIntegral.continuousOn_primitive_interval_left hint
  rw [Set.uIcc_of_le hb.le] at hc
  refine (hc 0 ⟨le_rfl, hb.le⟩).tendsto.mono_left ?_
  rw [nhdsWithin_le_iff]
  exact Filter.mem_of_superset (Ioo_mem_nhdsGT hb) fun x hx ↦ ⟨hx.1.le, hx.2.le⟩

/-- Piecewise integration by parts for $\mathrm{sgn}_{\sin}(y) f(y) g(y)$ across the half-period
knots $k\pi$, expressing $\int_a^b \mathrm{sgn}_{\sin}(y) f(y) g(y)\,dy$ in terms of the
antiderivative $y \mapsto \int_0^y \mathrm{sgn}_{\sin}(t) f(t)\,dt$. -/
theorem integral_sinSign_mul_ibp {f : ℝ → ℝ} (hf_cont : Continuous f)
    {g g' : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hg : ∀ y ∈ Set.Icc a b, HasDerivAt g (g' y) y) (hg' : ContinuousOn g' (Set.Icc a b)) :
    ∫ y in a..b, sinSign y * f y * g y =
      (∫ t in (0 : ℝ)..b, sinSign t * f t) * g b -
      (∫ t in (0 : ℝ)..a, sinSign t * f t) * g a -
      ∫ y in a..b, (∫ t in (0 : ℝ)..y, sinSign t * f t) * g' y := by
  let h : ℝ → ℝ := fun t ↦ sinSign t * f t
  let F : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, h t
  have hh_int : ∀ u w : ℝ, IntervalIntegrable h volume u w := fun u w ↦ by
    obtain ⟨M, hM⟩ := (isCompact_uIcc (a := u) (b := w)).exists_bound_of_continuousOn
      hf_cont.continuousOn
    refine (intervalIntegrable_const (c := M)).mono_fun'
      (measurable_sinSign.mul hf_cont.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_sinSign, one_mul]
    exact Real.norm_eq_abs _ ▸ hM t (Set.uIoc_subset_uIcc ht)
  have hF_cont : Continuous F := intervalIntegral.continuous_primitive hh_int 0
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    fun y hy ↦ (hg y hy).continuousAt.continuousWithinAt
  have hstep : ∀ k : ℕ, ∀ u w : ℝ, a ≤ u → u ≤ w → w ≤ b →
      (k : ℝ) * π ≤ u → w ≤ ((k + 1 : ℕ) : ℝ) * π →
      ∫ y in u..w, h y * g y = F w * g w - F u * g u - ∫ y in u..w, F y * g' y := by
    intro k u w hau huw hwb hku hwk
    have hsub : Set.Icc u w ⊆ Set.Icc a b := Set.Icc_subset_Icc hau hwb
    have hFg_cont : ContinuousOn (fun y ↦ F y * g y) (Set.Icc u w) :=
      hF_cont.continuousOn.mul (hg_cont.mono hsub)
    have hi1 : IntervalIntegrable (fun y ↦ h y * g y) volume u w := by
      have heq : (fun y ↦ h y * g y) =ᶠ[ae (volume.restrict (Set.uIoc u w))]
          fun y ↦ (-1 : ℝ) ^ k * f y * g y := by
        filter_upwards [ae_restrict_mem measurableSet_uIoc,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton w))] with y hy hne
        rw [Set.uIoc_of_le huw] at hy
        have hlt : y < ((k + 1 : ℕ) : ℝ) * π :=
          lt_of_lt_of_le (lt_of_le_of_ne hy.2 (by simpa using hne)) hwk
        simp only [h, sinSign_eq_neg_one_pow (lt_of_le_of_lt hku hy.1) hlt]
      exact (((continuousOn_const.mul hf_cont.continuousOn).mul
        (hg_cont.mono hsub)).intervalIntegrable_of_Icc huw).congr_ae heq.symm
    have hi2 : IntervalIntegrable (fun y ↦ F y * g' y) volume u w :=
      (hF_cont.continuousOn.mul (hg'.mono hsub)).intervalIntegrable_of_Icc huw
    have hderiv : ∀ y ∈ Set.Ioo u w,
        HasDerivAt (fun x ↦ F x * g x) (h y * g y + F y * g' y) y := by
      intro y hy
      have hF_d : HasDerivAt F (h y) y := by
        have hcont_h : ContinuousAt h y := by
          have hmem : Set.Ioo ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π) ∈ 𝓝 y :=
            isOpen_Ioo.mem_nhds ⟨lt_of_le_of_lt hku hy.1, lt_of_lt_of_le hy.2 hwk⟩
          have hc : ContinuousAt (fun t : ℝ ↦ (-1 : ℝ) ^ k * f t) y :=
            continuousAt_const.mul hf_cont.continuousAt
          exact hc.congr (Filter.mem_of_superset hmem fun t ht ↦ by
            change (-1 : ℝ) ^ k * f t = sinSign t * f t
            rw [sinSign_eq_neg_one_pow ht.1 ht.2])
        exact intervalIntegral.integral_hasDerivAt_right (hh_int 0 y)
          (measurable_sinSign.mul hf_cont.measurable).stronglyMeasurable.stronglyMeasurableAtFilter
          hcont_h
      exact hF_d.mul (hg y (hsub (Set.Ioo_subset_Icc_self hy)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huw hFg_cont hderiv
      (hi1.add hi2)
    rw [intervalIntegral.integral_add hi1 hi2] at hftc
    linarith
  have hi_fg : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      IntervalIntegrable (fun t ↦ h t * g t) volume x y := fun x y hax hxy hyb ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf_cont.continuousOn.mul hg_cont)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
    refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
    · have hm1 : AEStronglyMeasurable h (volume.restrict (Set.Ioc x y)) :=
        (measurable_sinSign.mul hf_cont.measurable).aestronglyMeasurable.restrict
      have hm2 : AEStronglyMeasurable g (volume.restrict (Set.Ioc x y)) :=
        ((hg_cont.mono (Set.Icc_subset_Icc hax hyb)).aestronglyMeasurable
          measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
      exact hm1.mul hm2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_mem : t ∈ Set.Icc a b := ⟨hax.trans ht.1.le, ht.2.trans hyb⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_sinSign, one_mul, ← abs_mul]
      exact Real.norm_eq_abs _ ▸ hM t ht_mem
  have hi_Fg' : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      IntervalIntegrable (fun t ↦ F t * g' t) volume x y := fun x y hax hxy hyb ↦
    (hF_cont.continuousOn.mul (hg'.mono (Set.Icc_subset_Icc hax hyb))).intervalIntegrable_of_Icc hxy
  have hind : ∀ N : ℕ, ∀ u w : ℝ, a ≤ u → u ≤ w → w ≤ b → w ≤ (N : ℝ) * π →
      ∫ y in u..w, h y * g y = F w * g w - F u * g u - ∫ y in u..w, F y * g' y := by
    intro N
    induction N with
    | zero =>
      intro u w hau huw _ hw0
      have hu0 : u = 0 := le_antisymm (huw.trans (by simpa using hw0)) (ha.trans hau)
      have hw0' : w = 0 := le_antisymm (by simpa using hw0) (hu0 ▸ huw)
      subst hu0; subst hw0'; simp
    | succ m ih =>
      intro u w hau huw hwb hwm
      by_cases hle_m : w ≤ (m : ℝ) * π
      · exact ih u w hau huw hwb hle_m
      · push Not at hle_m
        by_cases hu_m : (m : ℝ) * π ≤ u
        · exact hstep m u w hau huw hwb hu_m hwm
        · push Not at hu_m
          have h1 := ih u ((m : ℝ) * π) hau hu_m.le (hle_m.le.trans hwb) le_rfl
          have h2 := hstep m ((m : ℝ) * π) w (hau.trans hu_m.le) hle_m.le hwb le_rfl hwm
          rw [← intervalIntegral.integral_add_adjacent_intervals
              (hi_fg u _ hau hu_m.le (hle_m.le.trans hwb))
              (hi_fg _ w (hau.trans hu_m.le) hle_m.le hwb),
            ← intervalIntegral.integral_add_adjacent_intervals
              (hi_Fg' u _ hau hu_m.le (hle_m.le.trans hwb))
              (hi_Fg' _ w (hau.trans hu_m.le) hle_m.le hwb), h1, h2]
          ring
  exact hind (⌈b / π⌉₊) a b le_rfl hab le_rfl
    ((div_le_iff₀ Real.pi_pos).mp (Nat.le_ceil (b / π)))

private lemma bounded_antideriv_sinSign_cos_sub_one (v : ℝ) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, 0 ≤ y →
      |∫ t in (0 : ℝ)..y, sinSign t * (Real.cos (v * t) - 1)| ≤ M := by
  have hInt : ∀ a b : ℝ, IntervalIntegrable
      (fun t : ℝ ↦ sinSign t * (Real.cos (v * t) - 1)) volume a b := fun a b ↦
    (intervalIntegrable_const (c := (2 : ℝ))).mono_fun'
      ((measurable_sinSign.mul (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_sinSign, one_mul]
        exact (abs_sub _ _).trans (by rw [abs_one]; linarith [Real.abs_cos_le_one (v * t)]))
  have hper_one : ∀ N : ℕ, |∫ t in (0 : ℝ)..((N : ℝ) * π), sinSign t| ≤ π := by
    intro N
    have hval : ∫ t in (0 : ℝ)..((N : ℝ) * π), sinSign t =
        (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k) * π := by
      induction N with
      | zero => simp
      | succ m ih =>
        have hi : ∀ a b : ℝ, IntervalIntegrable sinSign volume a b := fun a b ↦
          (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
            measurable_sinSign.aestronglyMeasurable
            (Eventually.of_forall fun t ↦ by dsimp only; rw [Real.norm_eq_abs, abs_sinSign])
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 _) (hi _ _), ih,
          Finset.sum_range_succ, add_mul]
        congr 1
        have hle : (m : ℝ) * π ≤ ((m + 1 : ℕ) : ℝ) * π := by push_cast; linarith [Real.pi_pos]
        have hc : ∫ t in ((m : ℝ) * π)..(((m + 1 : ℕ) : ℝ) * π), sinSign t =
            ∫ _ in ((m : ℝ) * π)..(((m + 1 : ℕ) : ℝ) * π), (-1 : ℝ) ^ m := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (((m + 1 : ℕ) : ℝ) * π))] with
            t ht htI
          rw [Set.uIoc_of_le hle] at htI
          exact sinSign_eq_neg_one_pow htI.1 (lt_of_le_of_ne htI.2 (by simpa using ht))
        rw [hc, intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    rw [hval, abs_mul, abs_of_pos Real.pi_pos]
    have hsum : |∑ k ∈ Finset.range N, (-1 : ℝ) ^ k| ≤ 1 := by
      have h2 : ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k = (1 - (-1 : ℝ) ^ N) / 2 := by
        linarith [geom_sum_mul (-1 : ℝ) N]
      rw [h2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |1 - (-1 : ℝ) ^ N| ≤ 2 :=
        (abs_sub _ _).trans (by rw [abs_one, abs_pow, abs_neg, abs_one, one_pow]; norm_num)
      linarith
    nlinarith [Real.pi_pos]
  have hper_cos : ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ,
      |∫ t in (0 : ℝ)..((N : ℝ) * π), sinSign t * Real.cos (v * t)| ≤ B := by
    by_cases hv1 : |v| = 1
    · refine ⟨1, zero_lt_one, fun N ↦ ?_⟩
      have hcos : ∀ t : ℝ, Real.cos (v * t) = Real.cos t := fun t ↦ by
        rcases eq_or_eq_neg_of_abs_eq hv1 with rfl | rfl <;> simp
      have h0 : ∫ t in (0 : ℝ)..((N : ℝ) * π), sinSign t * Real.cos t = 0 := by
        induction N with
        | zero => simp
        | succ m ih =>
          have hi : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ sinSign t * Real.cos t) volume a b :=
            fun a b ↦ (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
              ((measurable_sinSign.mul Real.continuous_cos.measurable).aestronglyMeasurable)
              (Eventually.of_forall fun t ↦ by
                dsimp only
                rw [Real.norm_eq_abs, abs_mul, abs_sinSign, one_mul]
                exact Real.abs_cos_le_one t)
          rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 _) (hi _ _), ih, zero_add]
          have hle : (m : ℝ) * π ≤ ((m + 1 : ℕ) : ℝ) * π := by push_cast; linarith [Real.pi_pos]
          have hc : ∫ t in ((m : ℝ) * π)..(((m + 1 : ℕ) : ℝ) * π), sinSign t * Real.cos t =
              (-1 : ℝ) ^ m * ∫ t in ((m : ℝ) * π)..(((m + 1 : ℕ) : ℝ) * π), Real.cos t := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (((m + 1 : ℕ) : ℝ) * π))] with
              t ht htI
            rw [Set.uIoc_of_le hle] at htI
            rw [sinSign_eq_neg_one_pow htI.1 (lt_of_le_of_ne htI.2 (by simpa using ht))]
          rw [hc, integral_cos, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi, sub_self, mul_zero]
      simp_rw [hcos]; rw [h0, abs_zero]; norm_num
    · have hv_lt : |v| < 1 := lt_of_le_of_ne (abs_le.mpr hv) hv1
      set ζ : ℂ := -Complex.exp (((π * v : ℝ) : ℂ) * I)
      have h1ζ : 1 - ζ ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp only [sub_re, one_re, neg_re, Complex.exp_ofReal_mul_I_re, zero_re, ζ] at hre
        have habs : |π * v| < π := by
          rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
        have hgt : -1 < Real.cos (π * v) := by
          rw [← Real.cos_abs, ← Real.cos_pi]
          exact Real.strictAntiOn_cos ⟨abs_nonneg _, habs.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ habs
        linarith
      refine ⟨2 * π / ‖1 - ζ‖ + 1, by positivity, fun N ↦ ?_⟩
      set I₀ : ℂ := ∫ t in (0 : ℝ)..π, Complex.exp (((v * t : ℝ) : ℂ) * I)
      have hI₀ : ‖I₀‖ ≤ π := by
        calc ‖I₀‖ ≤ ∫ t in (0 : ℝ)..π, ‖Complex.exp (((v * t : ℝ) : ℂ) * I)‖ :=
              intervalIntegral.norm_integral_le_integral_norm Real.pi_pos.le
          _ = ∫ _ in (0 : ℝ)..π, (1 : ℝ) :=
              intervalIntegral.integral_congr fun _ _ ↦ Complex.norm_exp_ofReal_mul_I _
          _ = π := by simp
      have hcomplex : ∫ t in (0 : ℝ)..((N : ℝ) * π),
          (sinSign t : ℂ) * Complex.exp (((v * t : ℝ) : ℂ) * I) =
          (∑ k ∈ Finset.range N, ζ ^ k) * I₀ := by
        induction N with
        | zero => simp
        | succ m ih =>
          have hi : ∀ a b : ℝ, IntervalIntegrable
              (fun t : ℝ ↦ (sinSign t : ℂ) * Complex.exp (((v * t : ℝ) : ℂ) * I)) volume a b :=
            fun a b ↦ (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
              (((Complex.continuous_ofReal.measurable.comp measurable_sinSign).mul
                (by fun_prop)).aestronglyMeasurable)
              (Eventually.of_forall fun t ↦ by
                dsimp only
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sinSign, one_mul,
                  Complex.norm_exp_ofReal_mul_I])
          rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 _) (hi _ _), ih,
            Finset.sum_range_succ, add_mul]
          congr 1
          have hle : (m : ℝ) * π ≤ ((m + 1 : ℕ) : ℝ) * π := by push_cast; linarith [Real.pi_pos]
          have hc : ∫ t in ((m : ℝ) * π)..(((m + 1 : ℕ) : ℝ) * π),
              (sinSign t : ℂ) * Complex.exp (((v * t : ℝ) : ℂ) * I) =
              ((-1 : ℂ) ^ m) * ∫ t in ((m : ℝ) * π)..(((m + 1 : ℕ) : ℝ) * π),
                Complex.exp (((v * t : ℝ) : ℂ) * I) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (((m + 1 : ℕ) : ℝ) * π))] with
              t ht htI
            rw [Set.uIoc_of_le hle] at htI
            rw [sinSign_eq_neg_one_pow htI.1 (lt_of_le_of_ne htI.2 (by simpa using ht))]
            push_cast; rfl
          rw [hc]
          have hshift := intervalIntegral.integral_comp_add_right
            (fun u : ℝ ↦ Complex.exp (((v * u : ℝ) : ℂ) * I)) ((m : ℝ) * π) (a := (0 : ℝ)) (b := π)
          rw [zero_add, show π + (m : ℝ) * π = ((m + 1 : ℕ) : ℝ) * π by push_cast; ring] at hshift
          rw [← hshift]
          have hfac : ∀ u : ℝ, Complex.exp (((v * (u + (m : ℝ) * π) : ℝ) : ℂ) * I) =
              Complex.exp (((π * v : ℝ) : ℂ) * I) ^ m * Complex.exp (((v * u : ℝ) : ℂ) * I) := by
            intro u; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
          simp_rw [hfac, intervalIntegral.integral_const_mul]
          dsimp only [ζ, I₀]; rw [neg_eq_neg_one_mul, mul_pow]; ring
      have hre : (∫ t in (0 : ℝ)..((N : ℝ) * π),
          (sinSign t : ℂ) * Complex.exp (((v * t : ℝ) : ℂ) * I)).re =
          ∫ t in (0 : ℝ)..((N : ℝ) * π), sinSign t * Real.cos (v * t) := by
        have hi : IntervalIntegrable
            (fun t : ℝ ↦ (sinSign t : ℂ) * Complex.exp (((v * t : ℝ) : ℂ) * I)) volume
            0 ((N : ℝ) * π) :=
          (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
            (((Complex.continuous_ofReal.measurable.comp measurable_sinSign).mul
              (by fun_prop)).aestronglyMeasurable)
            (Eventually.of_forall fun t ↦ by
              dsimp only
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sinSign, one_mul,
                Complex.norm_exp_ofReal_mul_I])
        change Complex.reCLM (∫ t in (0 : ℝ)..((N : ℝ) * π),
          (sinSign t : ℂ) * Complex.exp (((v * t : ℝ) : ℂ) * I)) = _
        rw [← Complex.reCLM.intervalIntegral_comp_comm hi]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        change ((sinSign t : ℂ) * Complex.exp (((v * t : ℝ) : ℂ) * I)).re = _
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
          zero_mul, sub_zero]
      rw [← hre]
      have hsum_norm : ‖∑ k ∈ Finset.range N, ζ ^ k‖ ≤ 2 / ‖1 - ζ‖ := by
        have hζ1 : ‖ζ‖ = 1 := by dsimp [ζ]; rw [norm_neg, Complex.norm_exp_ofReal_mul_I]
        have hgeom : (∑ k ∈ Finset.range N, ζ ^ k) * (1 - ζ) = 1 - ζ ^ N := by
          linear_combination -geom_sum_mul ζ N
        rw [eq_div_of_mul_eq h1ζ hgeom, norm_div]
        gcongr
        calc ‖1 - ζ ^ N‖ ≤ ‖(1 : ℂ)‖ + ‖ζ ^ N‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_one, norm_pow, hζ1, one_pow]; norm_num
      calc |(∫ t in (0 : ℝ)..((N : ℝ) * π),
              (sinSign t : ℂ) * Complex.exp (((v * t : ℝ) : ℂ) * I)).re|
          ≤ ‖∫ t in (0 : ℝ)..((N : ℝ) * π),
              (sinSign t : ℂ) * Complex.exp (((v * t : ℝ) : ℂ) * I)‖ := Complex.abs_re_le_norm _
        _ = ‖∑ k ∈ Finset.range N, ζ ^ k‖ * ‖I₀‖ := by rw [hcomplex, norm_mul]
        _ ≤ (2 / ‖1 - ζ‖) * π := mul_le_mul hsum_norm hI₀ (norm_nonneg _) (by positivity)
        _ = 2 * π / ‖1 - ζ‖ := div_mul_eq_mul_div _ _ _
        _ ≤ 2 * π / ‖1 - ζ‖ + 1 := by linarith
  obtain ⟨B, hB, hcos_bd⟩ := hper_cos
  refine ⟨B + π + 2 * π, by positivity, fun y hy ↦ ?_⟩
  set N : ℕ := ⌊y / π⌋₊
  have hN_le : (N : ℝ) * π ≤ y := (le_div_iff₀ Real.pi_pos).mp (Nat.floor_le (by positivity))
  have hy_lt : y - (N : ℝ) * π ≤ π := by
    linarith [(div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one (y / π))]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hInt 0 ((N : ℝ) * π))
    (hInt ((N : ℝ) * π) y)]
  have h1 : |∫ t in (0 : ℝ)..((N : ℝ) * π), sinSign t * (Real.cos (v * t) - 1)| ≤ B + π := by
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ sinSign t * Real.cos (v * t)) volume
        0 ((N : ℝ) * π) :=
      (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
        ((measurable_sinSign.mul (by fun_prop)).aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ by
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_sinSign, one_mul]
          exact Real.abs_cos_le_one _)
    have hi2 : IntervalIntegrable sinSign volume 0 ((N : ℝ) * π) :=
      (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' measurable_sinSign.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by dsimp only; rw [Real.norm_eq_abs, abs_sinSign])
    rw [show (fun t : ℝ ↦ sinSign t * (Real.cos (v * t) - 1)) =
      fun t ↦ sinSign t * Real.cos (v * t) - sinSign t by ext t; ring,
      intervalIntegral.integral_sub hi1 hi2]
    exact (abs_sub _ _).trans (add_le_add (hcos_bd N) (hper_one N))
  have h2 : |∫ t in ((N : ℝ) * π)..y, sinSign t * (Real.cos (v * t) - 1)| ≤ 2 * π := by
    calc |∫ t in ((N : ℝ) * π)..y, sinSign t * (Real.cos (v * t) - 1)|
        ≤ ∫ t in ((N : ℝ) * π)..y, |sinSign t * (Real.cos (v * t) - 1)| :=
          intervalIntegral.abs_integral_le_integral_abs hN_le
      _ ≤ ∫ _ in ((N : ℝ) * π)..y, (2 : ℝ) :=
          intervalIntegral.integral_mono_on hN_le (hInt _ y).abs intervalIntegrable_const
            fun t _ ↦ by
            rw [abs_mul, abs_sinSign, one_mul]
            exact (abs_sub _ _).trans (by rw [abs_one]; linarith [Real.abs_cos_le_one (v * t)])
      _ = (y - (N : ℝ) * π) * 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 2 * π := by linarith
  exact (abs_add_le _ _).trans (by linarith)

private lemma tendsto_integral_H_eq_abel_lim {v L : ℝ} (hv : v ∈ Set.Icc (-1 : ℝ) 1)
    (hL : Tendsto (fun ε : ℝ ↦ abelSincIntegral ε v) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun Y : ℝ ↦ ∫ y in (0 : ℝ)..Y, sinSign y * ((Real.cos (v * y) - 1) / y))
      atTop (𝓝 L) := by
  obtain ⟨M, hM, hF_bd⟩ := bounded_antideriv_sinSign_cos_sub_one v hv
  let f : ℝ → ℝ := fun t ↦ Real.cos (v * t) - 1
  let F : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, sinSign t * f t
  have hf_cont : Continuous f := by fun_prop
  have hsf_int : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ sinSign t * f t) volume a b := fun a b ↦
    (intervalIntegrable_const (c := (2 : ℝ))).mono_fun'
      ((measurable_sinSign.mul hf_cont.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_sinSign, one_mul]
        exact (abs_sub _ _).trans (by rw [abs_one]; linarith [Real.abs_cos_le_one (v * t)]))
  have hF_cont : Continuous F := intervalIntegral.continuous_primitive hsf_int 0
  have hv_sq : v ^ 2 ≤ 1 := by have := abs_le.mpr hv; nlinarith [sq_abs v, abs_nonneg v]
  have hF_small : ∀ y : ℝ, 0 ≤ y → |F y| ≤ y ^ 3 / 6 := fun y hy ↦ by
    calc |F y| ≤ ∫ t in (0 : ℝ)..y, |sinSign t * f t| :=
          intervalIntegral.abs_integral_le_integral_abs hy
      _ ≤ ∫ t in (0 : ℝ)..y, t ^ 2 / 2 :=
          intervalIntegral.integral_mono_on hy (hsf_int 0 y).abs
            ((by fun_prop : Continuous (fun t : ℝ ↦ t ^ 2 / 2)).intervalIntegrable _ _)
            fun t _ ↦ by
            rw [abs_mul, abs_sinSign, one_mul]; dsimp only [f]; rw [abs_sub_comm]
            have h := abs_one_sub_cos_le (v * t)
            have : (v * t) ^ 2 / 2 = v ^ 2 * (t ^ 2 / 2) := by ring
            nlinarith [sq_nonneg t]
      _ = y ^ 3 / 6 := by
          have hd : ∀ t ∈ Set.uIcc (0 : ℝ) y, HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (t ^ 2 / 2) t :=
            fun t _ ↦ ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((by fun_prop : Continuous (fun t : ℝ ↦ t ^ 2 / 2)).intervalIntegrable _ _)]; ring
  have hF_div_sq_int : IntegrableOn (fun y : ℝ ↦ F y / y ^ 2) (Set.Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun y : ℝ ↦ if y ≤ 1 then y / 6 else M / y ^ 2)
        (Set.Ioi (0 : ℝ)) := by
      have h1 : IntegrableOn (fun y : ℝ ↦ y / 6) (Set.Ioc (0 : ℝ) 1) :=
        (by fun_prop : Continuous (fun y : ℝ ↦ y / 6)).integrableOn_Ioc
      have h2 : IntegrableOn (fun y : ℝ ↦ M / y ^ 2) (Set.Ioi (1 : ℝ)) := by
        refine IntegrableOn.congr_fun
          ((integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := (1 : ℝ)) (by norm_num)
            zero_lt_one).const_mul M) (fun y hy ↦ ?_) measurableSet_Ioi
        have hy0 : 0 < y := zero_lt_one.trans hy
        rw [Real.rpow_neg hy0.le, Real.rpow_two, div_eq_mul_inv]
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact (h1.congr_fun (fun _ hy ↦ by simp [hy.2]) measurableSet_Ioc).union
        (h2.congr_fun (fun _ hy ↦ by simp [not_le.mpr hy]) measurableSet_Ioi)
    refine hdom.mono' (hF_cont.measurable.div (by fun_prop)).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hy0)]
    split_ifs with hy1
    · calc |F y| / y ^ 2 ≤ (y ^ 3 / 6) / y ^ 2 :=
            div_le_div_of_nonneg_right (hF_small y hy0.le) (sq_nonneg y)
        _ = y / 6 := by field_simp [hy0.ne']
    · exact div_le_div_of_nonneg_right (hF_bd y hy0.le) (sq_nonneg y)
  have hH_int : ∀ Y : ℝ, 0 ≤ Y →
      IntervalIntegrable (fun y : ℝ ↦ sinSign y * ((Real.cos (v * y) - 1) / y)) volume 0 Y := by
    intro Y hY
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY]
    refine ((by fun_prop : Continuous (fun y : ℝ ↦ y / 2)).integrableOn_Ioc).mono'
      ((measurable_sinSign.mul (by fun_prop)).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy0 : 0 < y := hy.1
    rw [Real.norm_eq_abs, abs_mul, abs_sinSign, one_mul, abs_div, abs_of_pos hy0, abs_sub_comm]
    have h := abs_one_sub_cos_le (v * y)
    have h2 : (v * y) ^ 2 / 2 ≤ y ^ 2 / 2 := by nlinarith [sq_nonneg y]
    calc |1 - Real.cos (v * y)| / y ≤ (y ^ 2 / 2) / y :=
          div_le_div_of_nonneg_right (h.trans h2) hy0.le
      _ = y / 2 := by field_simp [hy0.ne']
  have hlim_F_div : Tendsto (fun δ : ℝ ↦ F δ / δ) (𝓝[>] 0) (𝓝 0) := by
    have hr : Tendsto (fun δ : ℝ ↦ δ ^ 2 / 6) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous (fun δ : ℝ ↦ δ ^ 2 / 6)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hr
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ0 : 0 < δ := hδ
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hδ0]
    calc |F δ| / δ ≤ (δ ^ 3 / 6) / δ := div_le_div_of_nonneg_right (hF_small δ hδ0.le) hδ0.le
      _ = δ ^ 2 / 6 := by field_simp [hδ0.ne']
  -- Step 1: H_v(Y) = F(Y)/Y + ∫_0^Y F(y)/y^2 dy → ∫_0^∞ F(y)/y^2 dy
  have hH_eq : ∀ Y : ℝ, 0 < Y →
      (∫ y in (0 : ℝ)..Y, sinSign y * ((Real.cos (v * y) - 1) / y)) =
        F Y / Y + ∫ y in (0 : ℝ)..Y, F y / y ^ 2 := by
    intro Y hY
    have hδ : ∀ δ : ℝ, 0 < δ → δ ≤ Y →
        (∫ y in δ..Y, sinSign y * ((Real.cos (v * y) - 1) / y)) =
          F Y / Y - F δ / δ + ∫ y in δ..Y, F y / y ^ 2 := by
      intro δ hδ hδY
      have hibp := integral_sinSign_mul_ibp hf_cont hδ.le hδY
        (g := fun y ↦ y⁻¹) (g' := fun y ↦ -((y ^ 2)⁻¹))
        (fun y hy ↦ hasDerivAt_inv (hδ.trans_le hy.1).ne')
        ((continuousOn_inv₀.comp (continuousOn_id.pow 2)
          (fun y (hy : y ∈ Set.Icc δ Y) ↦ (sq_pos_of_pos (hδ.trans_le hy.1)).ne')).neg)
      have hlhs : (∫ y in δ..Y, sinSign y * f y * y⁻¹) =
          ∫ y in δ..Y, sinSign y * ((Real.cos (v * y) - 1) / y) :=
        intervalIntegral.integral_congr fun _ _ ↦ by dsimp [f]; ring
      have hrhs : (∫ y in δ..Y, F y * -((y ^ 2)⁻¹)) = -(∫ y in δ..Y, F y / y ^ 2) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hlhs, hrhs] at hibp
      simpa [div_eq_mul_inv, sub_neg_eq_add] using hibp
    have hlim_l := tendsto_integral_left_nhdsGT hY (hH_int Y hY.le)
    have hlim_r2 := tendsto_integral_left_nhdsGT hY
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le).mpr
        (hF_div_sq_int.mono_set fun _ hx ↦ hx.1))
    have hlim_r : Tendsto (fun δ : ℝ ↦ F Y / Y - F δ / δ + ∫ y in δ..Y, F y / y ^ 2)
        (𝓝[>] 0) (𝓝 (F Y / Y + ∫ y in (0 : ℝ)..Y, F y / y ^ 2)) := by
      simpa using (tendsto_const_nhds.sub hlim_F_div).add hlim_r2
    refine tendsto_nhds_unique hlim_l (hlim_r.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hY] with δ hδ'
    exact (hδ δ hδ'.1 hδ'.2.le).symm
  have hH_tendsto :
      Tendsto (fun Y : ℝ ↦ ∫ y in (0 : ℝ)..Y, sinSign y * ((Real.cos (v * y) - 1) / y))
      atTop (𝓝 (∫ y in Set.Ioi (0 : ℝ), F y / y ^ 2)) := by
    have h1 : Tendsto (fun Y : ℝ ↦ F Y / Y) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        ((tendsto_const_nhds (x := M)).div_atTop tendsto_id)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hY]
      exact div_le_div_of_nonneg_right (hF_bd Y hY.le) hY.le
    have h2 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hF_div_sq_int
      tendsto_id
    have hadd := h1.add h2
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact (hH_eq Y hY).symm
  -- Step 2: abelSincIntegral ε v = ∫_0^∞ F(y) e^{-ε y} (ε/y + 1/y^2) dy
  have habel_eq : ∀ ε : ℝ, 0 < ε →
      abelSincIntegral ε v =
        (∫ y in Set.Ioi (0 : ℝ), F y * Real.exp (-ε * y) * (ε / y)) +
        ∫ y in Set.Ioi (0 : ℝ), F y * Real.exp (-ε * y) / y ^ 2 := by
    intro ε hε
    have hm_hint1 : Measurable (fun y : ℝ ↦ F y * Real.exp (-ε * y) * (ε / y)) :=
      (hF_cont.measurable.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).mul
        (measurable_const.div measurable_id)
    have hint1 : IntegrableOn (fun y : ℝ ↦ F y * Real.exp (-ε * y) * (ε / y))
        (Set.Ioi (0 : ℝ)) := by
      refine ((integrableOn_exp_mul_Ioi (by linarith : -ε < 0) 0).const_mul (ε * (M + 1))).mono'
        hm_hint1.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (div_pos hε hy0)]
      have hFy_div : |F y| / y ≤ M + 1 := by
        by_cases hy1 : y ≤ 1
        · calc |F y| / y ≤ (y ^ 3 / 6) / y :=
                div_le_div_of_nonneg_right (hF_small y hy0.le) hy0.le
            _ = y ^ 2 / 6 := by field_simp [hy0.ne']
            _ ≤ 1 := by nlinarith
            _ ≤ M + 1 := by linarith
        · push Not at hy1
          calc |F y| / y ≤ M / 1 := div_le_div₀ hM.le (hF_bd y hy0.le) zero_lt_one hy1.le
            _ = M := div_one M
            _ ≤ M + 1 := by linarith
      have heq : |F y| * Real.exp (-ε * y) * (ε / y) =
          ε * (|F y| / y) * Real.exp (-ε * y) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFy_div hε.le)
        (Real.exp_pos _).le
    have hint2 : IntegrableOn (fun y : ℝ ↦ F y * Real.exp (-ε * y) / y ^ 2) (Set.Ioi (0 : ℝ)) := by
      refine hF_div_sq_int.abs.mono'
        ((hF_cont.measurable.mul (by fun_prop)).div (by fun_prop)).aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (sq_pos_of_pos hy0), abs_div, abs_of_pos (sq_pos_of_pos hy0),
        mul_div_right_comm]
      exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (sq_nonneg _))
        (Real.exp_le_one_iff.mpr (by nlinarith))
    have hfin : ∀ Y : ℝ, 0 < Y →
        (∫ y in (0 : ℝ)..Y, Real.exp (-ε * y) * sinSign y * ((Real.cos (v * y) - 1) / y)) =
          F Y * (Real.exp (-ε * Y) / Y) +
          (∫ y in (0 : ℝ)..Y, F y * Real.exp (-ε * y) * (ε / y)) +
          ∫ y in (0 : ℝ)..Y, F y * Real.exp (-ε * y) / y ^ 2 := by
      intro Y hY
      have hδ : ∀ δ : ℝ, 0 < δ → δ ≤ Y →
          (∫ y in δ..Y, Real.exp (-ε * y) * sinSign y * ((Real.cos (v * y) - 1) / y)) =
            F Y * (Real.exp (-ε * Y) / Y) - F δ * (Real.exp (-ε * δ) / δ) +
            (∫ y in δ..Y, F y * Real.exp (-ε * y) * (ε / y)) +
            ∫ y in δ..Y, F y * Real.exp (-ε * y) / y ^ 2 := by
        intro δ hδ hδY
        have hibp := integral_sinSign_mul_ibp hf_cont hδ.le hδY
          (g := fun y ↦ Real.exp (-ε * y) / y)
          (g' := fun y ↦ -(Real.exp (-ε * y) * (ε / y) + Real.exp (-ε * y) / y ^ 2))
          (fun y hy ↦ by
            have hy0 : y ≠ 0 := (hδ.trans_le hy.1).ne'
            have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-ε * u)) (-ε * Real.exp (-ε * y)) y :=
              (((hasDerivAt_id y).const_mul (-ε)).exp).congr_deriv (by simp [mul_comm])
            exact (h1.div (hasDerivAt_id y) hy0).congr_deriv
              (by dsimp only [id_eq]; field_simp [hy0]; ring))
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            (continuousOn_const.div continuousOn_id
              fun y (hy : y ∈ Set.Icc δ Y) ↦ (hδ.trans_le hy.1).ne')).add
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
              (continuousOn_id.pow 2)
              fun y (hy : y ∈ Set.Icc δ Y) ↦ (sq_pos_of_pos (hδ.trans_le hy.1)).ne')).neg
        have hlhs : (∫ y in δ..Y, sinSign y * f y * (Real.exp (-ε * y) / y)) =
            ∫ y in δ..Y, Real.exp (-ε * y) * sinSign y * ((Real.cos (v * y) - 1) / y) :=
          intervalIntegral.integral_congr fun _ _ ↦ by dsimp [f]; ring
        have hi1 : IntervalIntegrable (fun y ↦ F y * Real.exp (-ε * y) * (ε / y)) volume δ Y :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hδY).mpr
            (hint1.mono_set fun _ hx ↦ hδ.trans hx.1)
        have hi2 : IntervalIntegrable (fun y ↦ F y * Real.exp (-ε * y) / y ^ 2) volume δ Y :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hδY).mpr
            (hint2.mono_set fun _ hx ↦ hδ.trans hx.1)
        have hrhs : (∫ y in δ..Y, F y * -(Real.exp (-ε * y) * (ε / y) +
            Real.exp (-ε * y) / y ^ 2)) =
            -((∫ y in δ..Y, F y * Real.exp (-ε * y) * (ε / y)) +
              ∫ y in δ..Y, F y * Real.exp (-ε * y) / y ^ 2) := by
          rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring
        rw [hlhs, hrhs] at hibp; linarith
      have hi_l : IntervalIntegrable
          (fun y : ℝ ↦ Real.exp (-ε * y) * sinSign y * ((Real.cos (v * y) - 1) / y)) volume 0 Y :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le).mpr
          ((integrableOn_abelSincIntegral hε v).mono_set fun _ hx ↦ hx.1)
      have hlim_l := tendsto_integral_left_nhdsGT hY hi_l
      have hlim_b : Tendsto (fun δ : ℝ ↦ F δ * (Real.exp (-ε * δ) / δ)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun δ : ℝ ↦ (F δ / δ) * Real.exp (-ε * δ)) (𝓝[>] 0) (𝓝 (0 * 1)) :=
          hlim_F_div.mul (by simpa using ((by fun_prop : Continuous (fun δ : ℝ ↦
            Real.exp (-ε * δ))).tendsto 0).mono_left nhdsWithin_le_nhds)
        rw [zero_mul] at h1
        exact h1.congr fun δ ↦ by ring
      have hlim_i1 := tendsto_integral_left_nhdsGT hY
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le).mpr
          (hint1.mono_set fun _ hx ↦ hx.1))
      have hlim_i2 := tendsto_integral_left_nhdsGT hY
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le).mpr
          (hint2.mono_set fun _ hx ↦ hx.1))
      have hlim_r :=
        (((tendsto_const_nhds (x := F Y * (Real.exp (-ε * Y) / Y))).sub hlim_b).add
          hlim_i1).add hlim_i2
      rw [sub_zero] at hlim_r
      refine tendsto_nhds_unique hlim_l (hlim_r.congr' ?_)
      filter_upwards [Ioo_mem_nhdsGT hY] with δ hδ'
      exact (hδ δ hδ'.1 hδ'.2.le).symm
    have hL1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
      (integrableOn_abelSincIntegral hε v) tendsto_id
    have hR1 : Tendsto (fun Y : ℝ ↦ F Y * (Real.exp (-ε * Y) / Y)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := M).div_atTop tendsto_id)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hY]
      calc |F Y| * (Real.exp (-ε * Y) / Y) ≤ M * (1 / Y) :=
            mul_le_mul (hF_bd Y hY.le)
              (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) hY.le)
              (by positivity) hM.le
        _ = M / Y := by ring
    have hR2 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hint1 tendsto_id
    have hR3 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hint2 tendsto_id
    have hR := (hR1.add hR2).add hR3
    rw [zero_add] at hR
    rw [abelSincIntegral_def]
    refine tendsto_nhds_unique hL1 (hR.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact (hfin Y hY).symm
  -- Step 3: pass ε → 0+ in habel_eq to identify L = ∫_0^∞ F(y)/y^2 dy
  have hlim_part1 : Tendsto (fun ε : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), F y * Real.exp (-ε * y) * (ε / y))
      (𝓝[>] 0) (𝓝 0) := by
    have hdom_lim : Tendsto (fun ε : ℝ ↦ ε / 6 + M * (2 * Real.sqrt ε + ε)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ ε / 6 + M * (2 * Real.sqrt ε + ε)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hdom_lim
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2
    have h1ε : 1 < 1 / ε := (one_lt_div hε0).mpr hε1
    have hm_all : Measurable (fun y : ℝ ↦ F y * Real.exp (-ε * y) * (ε / y)) :=
      (hF_cont.measurable.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).mul
        (measurable_const.div measurable_id)
    have hint_all : IntegrableOn (fun y : ℝ ↦ F y * Real.exp (-ε * y) * (ε / y))
        (Set.Ioi (0 : ℝ)) := by
      refine ((integrableOn_exp_mul_Ioi (by linarith : -ε < 0) 0).const_mul (ε * (M + 1))).mono'
        hm_all.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (div_pos hε0 hy0)]
      have hFy_div : |F y| / y ≤ M + 1 := by
        by_cases hy1 : y ≤ 1
        · calc |F y| / y ≤ (y ^ 3 / 6) / y :=
                div_le_div_of_nonneg_right (hF_small y hy0.le) hy0.le
            _ = y ^ 2 / 6 := by field_simp [hy0.ne']
            _ ≤ M + 1 := by nlinarith
        · push Not at hy1
          calc |F y| / y ≤ M / 1 := div_le_div₀ hM.le (hF_bd y hy0.le) zero_lt_one hy1.le
            _ ≤ M + 1 := by linarith
      rw [show |F y| * Real.exp (-ε * y) * (ε / y) = ε * (|F y| / y) * Real.exp (-ε * y) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hFy_div hε0.le) (Real.exp_pos _).le
    rw [Real.norm_eq_abs]
    have hsplit1 : (∫ y in Set.Ioi (0 : ℝ), F y * Real.exp (-ε * y) * (ε / y)) =
        (∫ y in Set.Ioc (0 : ℝ) 1, F y * Real.exp (-ε * y) * (ε / y)) +
        (∫ y in Set.Ioc (1 : ℝ) (1 / ε), F y * Real.exp (-ε * y) * (ε / y)) +
        ∫ y in Set.Ioi (1 / ε), F y * Real.exp (-ε * y) * (ε / y) := by
      have hu1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
        (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      have hu2 : Set.Ioi (1 : ℝ) = Set.Ioc 1 (1 / ε) ∪ Set.Ioi (1 / ε) :=
        (Set.Ioc_union_Ioi_eq_Ioi h1ε.le).symm
      rw [hu1, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_all.mono_set fun _ hx ↦ hx.1) (hint_all.mono_set fun _ hx ↦ zero_lt_one.trans hx),
        hu2, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_all.mono_set fun _ hx ↦ zero_lt_one.trans hx.1)
          (hint_all.mono_set fun _ hx ↦ (zero_lt_one.trans h1ε).trans hx), add_assoc]
    rw [hsplit1]
    have hb1 : |∫ y in Set.Ioc (0 : ℝ) 1, F y * Real.exp (-ε * y) * (ε / y)| ≤ ε / 6 := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (hint_all.mono_set fun _ hx ↦ hx.1)
      calc |∫ y in (0 : ℝ)..1, F y * Real.exp (-ε * y) * (ε / y)|
          ≤ ∫ y in (0 : ℝ)..1, |F y * Real.exp (-ε * y) * (ε / y)| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ _ in (0 : ℝ)..1, ε / 6 := by
            refine intervalIntegral.integral_mono_ae_restrict zero_le_one hi.abs
              intervalIntegrable_const ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc,
              ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with y hy hy0'
            have hy0 : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm (by simpa using hy0'))
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (div_pos hε0 hy0)]
            have h1 : |F y| / y ≤ 1 / 6 := by
              calc |F y| / y ≤ (y ^ 3 / 6) / y :=
                    div_le_div_of_nonneg_right (hF_small y hy0.le) hy0.le
                _ = y ^ 2 / 6 := by field_simp [hy0.ne']
                _ ≤ 1 / 6 := by nlinarith [hy.2]
            have hexp : Real.exp (-ε * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
            have hprod : |F y| / y * Real.exp (-ε * y) ≤ 1 / 6 := by
              calc |F y| / y * Real.exp (-ε * y) ≤ (1 / 6) * 1 :=
                    mul_le_mul h1 hexp (Real.exp_pos _).le (by norm_num)
                _ = 1 / 6 := mul_one _
            rw [show |F y| * Real.exp (-ε * y) * (ε / y) =
                (|F y| / y * Real.exp (-ε * y)) * ε by ring]
            nlinarith
        _ = ε / 6 := by simp
    have hb2 : |∫ y in Set.Ioc (1 : ℝ) (1 / ε), F y * Real.exp (-ε * y) * (ε / y)| ≤
        M * (2 * Real.sqrt ε) := by
      rw [← intervalIntegral.integral_of_le h1ε.le]
      have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le h1ε.le).mpr
        (hint_all.mono_set fun _ hx ↦ zero_lt_one.trans hx.1)
      have hinv_int : IntervalIntegrable (fun y : ℝ ↦ M * ε * y⁻¹) volume 1 (1 / ε) :=
        ((continuousOn_const.mul continuousOn_inv₀).mono fun y hy ↦ by
          rw [Set.uIcc_of_le h1ε.le] at hy
          exact (zero_lt_one.trans_le hy.1).ne').intervalIntegrable
      have hlog_le : ε * Real.log (1 / ε) ≤ 2 * Real.sqrt ε := by
        have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
        have h1 : Real.log (1 / ε) = 2 * Real.log (1 / Real.sqrt ε) := by
          have h2n : (2 : ℝ) * Real.log (1 / Real.sqrt ε) =
              ((2 : ℕ) : ℝ) * Real.log (1 / Real.sqrt ε) := by norm_num
          rw [h2n, ← Real.log_pow, div_pow, one_pow, Real.sq_sqrt hε0.le]
        have h2 : Real.log (1 / Real.sqrt ε) ≤ 1 / Real.sqrt ε := by
          linarith [Real.log_le_sub_one_of_pos (one_div_pos.mpr hsq)]
        rw [h1]
        calc ε * (2 * Real.log (1 / Real.sqrt ε)) ≤ ε * (2 * (1 / Real.sqrt ε)) := by nlinarith
          _ = 2 * Real.sqrt ε := by
              have hsq_eq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0.le
              field_simp [hsq.ne']; linarith
      calc |∫ y in (1 : ℝ)..(1 / ε), F y * Real.exp (-ε * y) * (ε / y)|
          ≤ ∫ y in (1 : ℝ)..(1 / ε), |F y * Real.exp (-ε * y) * (ε / y)| :=
            intervalIntegral.abs_integral_le_integral_abs h1ε.le
        _ ≤ ∫ y in (1 : ℝ)..(1 / ε), M * ε * y⁻¹ := by
            refine intervalIntegral.integral_mono_on h1ε.le hi.abs hinv_int fun y hy ↦ ?_
            have hy0 : 0 < y := zero_lt_one.trans_le hy.1
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (div_pos hε0 hy0)]
            have hexp : Real.exp (-ε * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
            calc |F y| * Real.exp (-ε * y) * (ε / y)
                ≤ M * 1 * (ε / y) := mul_le_mul_of_nonneg_right
                  (mul_le_mul (hF_bd y hy0.le) hexp (Real.exp_pos _).le hM.le) (by positivity)
              _ = M * ε * y⁻¹ := by ring
        _ = M * ε * Real.log (1 / ε) := by
            rw [intervalIntegral.integral_const_mul,
              integral_inv_of_pos zero_lt_one (by positivity), div_one]
        _ = M * (ε * Real.log (1 / ε)) := by ring
        _ ≤ M * (2 * Real.sqrt ε) := mul_le_mul_of_nonneg_left hlog_le hM.le
    have hb3 : |∫ y in Set.Ioi (1 / ε), F y * Real.exp (-ε * y) * (ε / y)| ≤ M * ε := by
      have hdom : IntegrableOn (fun y : ℝ ↦ (M * ε ^ 2) * Real.exp (-ε * y)) (Set.Ioi (1 / ε)) :=
        (integrableOn_exp_mul_Ioi (by linarith : -ε < 0) (1 / ε)).const_mul (M * ε ^ 2)
      calc |∫ y in Set.Ioi (1 / ε), F y * Real.exp (-ε * y) * (ε / y)|
          ≤ ∫ y in Set.Ioi (1 / ε), |F y * Real.exp (-ε * y) * (ε / y)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y in Set.Ioi (1 / ε), (M * ε ^ 2) * Real.exp (-ε * y) := by
            refine setIntegral_mono_on
              (hint_all.mono_set fun _ hx ↦ (zero_lt_one.trans h1ε).trans hx).abs
              hdom measurableSet_Ioi fun y hy ↦ ?_
            have hy0 : 0 < y := (zero_lt_one.trans h1ε).trans hy
            have hy_inv : ε / y ≤ ε ^ 2 := by
              have h1 : 1 / y ≤ ε := by
                rw [div_le_iff₀ hy0]
                linarith [(div_lt_iff₀ hε0).mp hy]
              nlinarith [show ε / y = ε * (1 / y) by ring]
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (div_pos hε0 hy0)]
            calc |F y| * Real.exp (-ε * y) * (ε / y)
                ≤ M * Real.exp (-ε * y) * ε ^ 2 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (hF_bd y hy0.le) (Real.exp_pos _).le)
                    hy_inv (by positivity) (by positivity)
              _ = (M * ε ^ 2) * Real.exp (-ε * y) := by ring
        _ = (M * ε ^ 2) * (-Real.exp (-ε * (1 / ε)) / (-ε)) := by
            rw [MeasureTheory.integral_const_mul,
              integral_exp_mul_Ioi (by linarith : -ε < 0) (1 / ε)]
        _ = M * ε * Real.exp (-1) := by
            have hmul : -ε * (1 / ε) = -1 := by field_simp [hε0.ne']
            rw [hmul]; field_simp [hε0.ne']
        _ ≤ M * ε * 1 := mul_le_mul_of_nonneg_left
              (Real.exp_le_one_iff.mpr (by norm_num)) (by positivity)
        _ = M * ε := mul_one _
    calc |(∫ y in Set.Ioc (0 : ℝ) 1, F y * Real.exp (-ε * y) * (ε / y)) +
            (∫ y in Set.Ioc (1 : ℝ) (1 / ε), F y * Real.exp (-ε * y) * (ε / y)) +
            ∫ y in Set.Ioi (1 / ε), F y * Real.exp (-ε * y) * (ε / y)|
        ≤ |(∫ y in Set.Ioc (0 : ℝ) 1, F y * Real.exp (-ε * y) * (ε / y)) +
            ∫ y in Set.Ioc (1 : ℝ) (1 / ε), F y * Real.exp (-ε * y) * (ε / y)| +
            |∫ y in Set.Ioi (1 / ε), F y * Real.exp (-ε * y) * (ε / y)| := abs_add_le _ _
      _ ≤ |∫ y in Set.Ioc (0 : ℝ) 1, F y * Real.exp (-ε * y) * (ε / y)| +
            |∫ y in Set.Ioc (1 : ℝ) (1 / ε), F y * Real.exp (-ε * y) * (ε / y)| +
            |∫ y in Set.Ioi (1 / ε), F y * Real.exp (-ε * y) * (ε / y)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ε / 6 + M * (2 * Real.sqrt ε) + M * ε := add_le_add (add_le_add hb1 hb2) hb3
      _ = ε / 6 + M * (2 * Real.sqrt ε + ε) := by ring
  have hlim_part2 : Tendsto (fun ε : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), F y * Real.exp (-ε * y) / y ^ 2)
      (𝓝[>] 0) (𝓝 (∫ y in Set.Ioi (0 : ℝ), F y / y ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun y : ℝ ↦ |F y / y ^ 2|) ?_ ?_ hF_div_sq_int.abs ?_
    · exact Eventually.of_forall fun ε ↦
        ((hF_cont.measurable.mul (by fun_prop)).div (by fun_prop)).aestronglyMeasurable.restrict
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      have hε0 : 0 < ε := hε
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (sq_pos_of_pos hy0), abs_div, abs_of_pos (sq_pos_of_pos hy0),
        mul_div_right_comm]
      exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (sq_nonneg _))
        (Real.exp_le_one_iff.mpr (by nlinarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
      have hc : Continuous (fun ε : ℝ ↦ F y * Real.exp (-ε * y) / y ^ 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_abel : Tendsto (fun ε : ℝ ↦ abelSincIntegral ε v) (𝓝[>] 0)
      (𝓝 (∫ y in Set.Ioi (0 : ℝ), F y / y ^ 2)) := by
    have hadd := hlim_part1.add hlim_part2
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (habel_eq ε hε).symm
  rwa [tendsto_nhds_unique hlim_abel hL] at hH_tendsto

/-! ### 2. Logarithmic Sinc Difference Identity and Interior Vanishing -/

/-- Exact Dirichlet–Wallis–sinc integral identity:
$\int_0^1 \frac{1 - (\sin y)/y}{y}\,dy - \int_1^\infty \frac{|\sin y|}{y^2}\,dy = -\log 2$. -/
theorem integral_one_sub_sinc_sub_integral_abs_sin_div_sq :
    (∫ y in (0 : ℝ)..1, (1 - Real.sin y / y) / y) -
      (∫ y in Set.Ioi (1 : ℝ), |Real.sin y| / y ^ 2) = -Real.log 2 := by
  have hint_tail : IntegrableOn (fun y : ℝ ↦ |Real.sin y| / y ^ 2) (Set.Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := (1 : ℝ)) (by norm_num)
      zero_lt_one).mono'
      ((Real.continuous_sin.abs.measurable.div
        (measurable_id.pow_const 2)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_pos (sq_pos_of_pos hy0),
      Real.rpow_neg hy0.le, Real.rpow_two, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg y)) (Real.abs_sin_le_one y)
  have hint_01 : IntervalIntegrable (fun y : ℝ ↦ (1 - Real.sin y / y) / y) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (((measurable_const.sub (Real.continuous_sin.measurable.div measurable_id)).div
        measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy0 : 0 < y := hy.1
    have h := zero_le_sub_sin_le_cube hy0.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hy0]
    have hnn : 0 ≤ 1 - Real.sin y / y := sub_nonneg.mpr ((div_le_one hy0).mpr (Real.sin_le hy0.le))
    rw [abs_of_nonneg hnn]
    calc (1 - Real.sin y / y) / y = (y - Real.sin y) / y ^ 2 := by field_simp [hy0.ne']
      _ ≤ (y ^ 3 / 6) / y ^ 2 := div_le_div_of_nonneg_right h.2 (sq_nonneg y)
      _ = y / 6 := by field_simp [hy0.ne']
      _ ≤ 1 := by linarith [hy.2]
  -- On [k π, (k+1) π] (k ≥ 1), ∫ |sin y| / y^2 = ∫ sinSign y * cos y / y
  have hibp_per : ∀ k : ℕ, 1 ≤ k →
      (∫ y in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), |Real.sin y| / y ^ 2) =
        ∫ y in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), sinSign y * Real.cos y / y := by
    intro k hk
    have hk_pos : 0 < (k : ℝ) * π := by positivity
    have hle : (k : ℝ) * π ≤ ((k + 1 : ℕ) : ℝ) * π := by push_cast; linarith [Real.pi_pos]
    have hl : (∫ y in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), |Real.sin y| / y ^ 2) =
        (-1 : ℝ) ^ k * ∫ y in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), Real.sin y / y ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (((k + 1 : ℕ) : ℝ) * π))] with
        y hy hyI
      rw [Set.uIoc_of_le hle] at hyI
      have hs := sinSign_eq_neg_one_pow hyI.1 (lt_of_le_of_ne hyI.2 (by simpa using hy))
      rw [← sinSign_mul_sin, hs, mul_div_assoc]
    have hr : (∫ y in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), sinSign y * Real.cos y / y) =
        (-1 : ℝ) ^ k * ∫ y in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), Real.cos y / y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (((k + 1 : ℕ) : ℝ) * π))] with
        y hy hyI
      rw [Set.uIoc_of_le hle] at hyI
      rw [sinSign_eq_neg_one_pow hyI.1 (lt_of_le_of_ne hyI.2 (by simpa using hy)), mul_div_assoc]
    rw [hl, hr]; congr 1
    have hd : ∀ y ∈ Set.uIcc ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π),
        HasDerivAt (fun u : ℝ ↦ -(Real.sin u / u)) (Real.sin y / y ^ 2 - Real.cos y / y) y := by
      intro y hy
      rw [Set.uIcc_of_le hle] at hy
      have hy0 : y ≠ 0 := (hk_pos.trans_le hy.1).ne'
      exact ((Real.hasDerivAt_sin y).div (hasDerivAt_id y) hy0).neg.congr_deriv
        (by dsimp only [id_eq]; field_simp [hy0]; ring)
    have hi1 : IntervalIntegrable (fun y : ℝ ↦ Real.sin y / y ^ 2) volume
        ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π) :=
      (Real.continuous_sin.continuousOn.div (continuousOn_id.pow 2)
        fun y (hy : y ∈ Set.Icc ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π)) ↦
          (sq_pos_of_pos (hk_pos.trans_le hy.1)).ne').intervalIntegrable_of_Icc hle
    have hi2 : IntervalIntegrable (fun y : ℝ ↦ Real.cos y / y) volume
        ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π) :=
      (Real.continuous_cos.continuousOn.div continuousOn_id
        fun y (hy : y ∈ Set.Icc ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π)) ↦
          (hk_pos.trans_le hy.1).ne').intervalIntegrable_of_Icc hle
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi1.sub hi2)
    rw [Real.sin_nat_mul_pi, Real.sin_nat_mul_pi, zero_div, zero_div, neg_zero, sub_self,
      intervalIntegral.integral_sub hi1 hi2] at hftc
    linarith
  have hibp_εN : ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∫ y in ε..((N : ℝ) * π), |Real.sin y| / y ^ 2) =
        Real.sin ε / ε + ∫ y in ε..((N : ℝ) * π), sinSign y * Real.cos y / y := by
    intro N hN ε hε hε1
    have hεπ : ε ≤ π := by linarith [Real.two_le_pi]
    have hbase : (∫ y in ε..π, |Real.sin y| / y ^ 2) =
        Real.sin ε / ε + ∫ y in ε..π, sinSign y * Real.cos y / y := by
      have hl : (∫ y in ε..π, |Real.sin y| / y ^ 2) = ∫ y in ε..π, Real.sin y / y ^ 2 :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [Set.uIcc_of_le hεπ] at hy
          rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hε.le.trans hy.1) hy.2)]
      have hr : (∫ y in ε..π, sinSign y * Real.cos y / y) = ∫ y in ε..π, Real.cos y / y :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [Set.uIcc_of_le hεπ] at hy
          rw [sinSign_of_mem_Icc_zero_pi (hε.le.trans hy.1) hy.2, one_mul]
      rw [hl, hr]
      have hd : ∀ y ∈ Set.uIcc ε π,
          HasDerivAt (fun u : ℝ ↦ -(Real.sin u / u)) (Real.sin y / y ^ 2 - Real.cos y / y) y := by
        intro y hy
        rw [Set.uIcc_of_le hεπ] at hy
        have hy0 : y ≠ 0 := (hε.trans_le hy.1).ne'
        exact ((Real.hasDerivAt_sin y).div (hasDerivAt_id y) hy0).neg.congr_deriv
          (by dsimp only [id_eq]; field_simp [hy0]; ring)
      have hi1 : IntervalIntegrable (fun y : ℝ ↦ Real.sin y / y ^ 2) volume ε π :=
        (Real.continuous_sin.continuousOn.div (continuousOn_id.pow 2)
          fun y (hy : y ∈ Set.Icc ε π) ↦
            (sq_pos_of_pos (hε.trans_le hy.1)).ne').intervalIntegrable_of_Icc hεπ
      have hi2 : IntervalIntegrable (fun y : ℝ ↦ Real.cos y / y) volume ε π :=
        (Real.continuous_cos.continuousOn.div continuousOn_id
          fun y (hy : y ∈ Set.Icc ε π) ↦ (hε.trans_le hy.1).ne').intervalIntegrable_of_Icc hεπ
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi1.sub hi2)
      rw [Real.sin_pi, zero_div, neg_zero, zero_sub, neg_neg,
        intervalIntegral.integral_sub hi1 hi2] at hftc
      linarith
    have hi_abs : ∀ a b : ℝ, ε ≤ a → a ≤ b →
        IntervalIntegrable (fun y : ℝ ↦ |Real.sin y| / y ^ 2) volume a b := fun a b ha hab ↦
      ((Real.continuous_sin.abs.continuousOn).div (continuousOn_id.pow 2)
        fun y (hy : y ∈ Set.Icc a b) ↦
          (sq_pos_of_pos (hε.trans_le (ha.trans hy.1))).ne').intervalIntegrable_of_Icc hab
    have hi_cos : ∀ a b : ℝ, ε ≤ a → a ≤ b →
        IntervalIntegrable (fun y : ℝ ↦ sinSign y * Real.cos y / y) volume a b := by
      intro a b ha hab
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      refine (integrableOn_const (C := ε⁻¹) (hs := measure_Ioc_lt_top.ne)).mono'
        (((measurable_sinSign.mul Real.continuous_cos.measurable).div
          measurable_id).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy0 : 0 < y := hε.trans (ha.trans_lt hy.1)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_sinSign, one_mul, abs_of_pos hy0]
      calc |Real.cos y| / y ≤ 1 / y := div_le_div_of_nonneg_right (Real.abs_cos_le_one y) hy0.le
        _ = y⁻¹ := one_div y
        _ ≤ ε⁻¹ := inv_anti₀ hε (ha.trans hy.1.le)
    induction N with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simpa using hbase
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hεm : ε ≤ (m : ℝ) * π := by
          have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1; nlinarith [Real.two_le_pi]
        have hm_le : (m : ℝ) * π ≤ ((m + 1 : ℕ) : ℝ) * π := by push_cast; linarith [Real.pi_pos]
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi_abs ε _ le_rfl hεm)
            (hi_abs _ _ hεm hm_le),
          ← intervalIntegral.integral_add_adjacent_intervals (hi_cos ε _ le_rfl hεm)
            (hi_cos _ _ hεm hm_le), ih hm1, hibp_per m hm1, add_assoc]
  -- Exact identity for fixed N ≥ 1 after letting ε → 0+
  have hN_id : ∀ N : ℕ, 1 ≤ N →
      (∫ y in (0 : ℝ)..1, (1 - Real.sin y / y) / y) -
        (∫ y in (1 : ℝ)..((N : ℝ) * π), |Real.sin y| / y ^ 2) =
      -1 - (∫ y in (0 : ℝ)..((N : ℝ) * π), sinSign y * ((Real.cos (1 * y) - 1) / y)) -
        (∫ y in (1 : ℝ)..((N : ℝ) * π), sinSign y / y) := by
    intro N hN
    have h1N : (1 : ℝ) ≤ (N : ℝ) * π := by
      have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; nlinarith [Real.two_le_pi]
    have hε_id : ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∫ y in ε..1, (1 - Real.sin y / y) / y) -
          (∫ y in (1 : ℝ)..((N : ℝ) * π), |Real.sin y| / y ^ 2) =
        -(Real.sin ε / ε) - (∫ y in ε..((N : ℝ) * π), sinSign y * ((Real.cos (1 * y) - 1) / y)) -
          (∫ y in (1 : ℝ)..((N : ℝ) * π), sinSign y / y) := by
      intro ε hε hε1
      have h1 := hibp_εN N hN ε hε hε1
      have hεN : ε ≤ (N : ℝ) * π := hε1.le.trans h1N
      have hi_abs1 : IntervalIntegrable (fun y : ℝ ↦ |Real.sin y| / y ^ 2) volume ε 1 :=
        ((Real.continuous_sin.abs.continuousOn).div (continuousOn_id.pow 2)
          fun y (hy : y ∈ Set.Icc ε 1) ↦
            (sq_pos_of_pos (hε.trans_le hy.1)).ne').intervalIntegrable_of_Icc hε1.le
      have hi_abs2 : IntervalIntegrable (fun y : ℝ ↦ |Real.sin y| / y ^ 2) volume
          1 ((N : ℝ) * π) :=
        ((Real.continuous_sin.abs.continuousOn).div (continuousOn_id.pow 2)
          fun y (hy : y ∈ Set.Icc 1 ((N : ℝ) * π)) ↦
            (sq_pos_of_pos (zero_lt_one.trans_le hy.1)).ne').intervalIntegrable_of_Icc h1N
      have hi_inv : IntervalIntegrable (fun y : ℝ ↦ (y : ℝ)⁻¹) volume ε 1 :=
        (continuousOn_inv₀.mono fun y (hy : y ∈ Set.Icc ε 1) ↦
          (hε.trans_le hy.1).ne').intervalIntegrable_of_Icc hε1.le
      have hi_sgn1 : IntervalIntegrable (fun y : ℝ ↦ sinSign y / y) volume ε 1 := by
        refine hi_inv.congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
        rw [Set.uIoc_of_le hε1.le] at hy
        rw [sinSign_of_mem_Icc_zero_pi (hε.le.trans hy.1.le)
          (hy.2.trans (by linarith [Real.two_le_pi])), one_div]
      have hi_sgn2 : IntervalIntegrable (fun y : ℝ ↦ sinSign y / y) volume 1 ((N : ℝ) * π) := by
        refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
          (measurable_sinSign.div measurable_id).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
        rw [Set.uIoc_of_le h1N] at hy
        rw [Real.norm_eq_abs, abs_div, abs_sinSign, abs_of_pos (zero_lt_one.trans hy.1),
          one_div, norm_one]
        exact inv_le_one_of_one_le₀ hy.1.le
      have hi_H : IntervalIntegrable (fun y : ℝ ↦ sinSign y * ((Real.cos (1 * y) - 1) / y))
          volume ε ((N : ℝ) * π) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hεN]
        refine ((by fun_prop : Continuous (fun y : ℝ ↦ y / 2)).integrableOn_Ioc).mono'
          ((measurable_sinSign.mul (by fun_prop)).aestronglyMeasurable.restrict) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hy0 : 0 < y := hε.trans hy.1
        rw [Real.norm_eq_abs, abs_mul, abs_sinSign, one_mul, abs_div, abs_of_pos hy0, one_mul,
          abs_sub_comm]
        calc |1 - Real.cos y| / y ≤ (y ^ 2 / 2) / y :=
              div_le_div_of_nonneg_right (abs_one_sub_cos_le y) hy0.le
          _ = y / 2 := by field_simp [hy0.ne']
      have hsplit_abs : (∫ y in ε..((N : ℝ) * π), |Real.sin y| / y ^ 2) =
          (∫ y in ε..1, |Real.sin y| / y ^ 2) +
            ∫ y in (1 : ℝ)..((N : ℝ) * π), |Real.sin y| / y ^ 2 :=
        (intervalIntegral.integral_add_adjacent_intervals hi_abs1 hi_abs2).symm
      have hsplit_cos : (∫ y in ε..((N : ℝ) * π), sinSign y * Real.cos y / y) =
          (∫ y in ε..((N : ℝ) * π), sinSign y * ((Real.cos (1 * y) - 1) / y)) +
          (∫ y in ε..1, sinSign y / y) + ∫ y in (1 : ℝ)..((N : ℝ) * π), sinSign y / y := by
        have hi_sgn_all := hi_sgn1.trans hi_sgn2
        rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals hi_sgn1 hi_sgn2,
          ← intervalIntegral.integral_add hi_H hi_sgn_all]
        exact intervalIntegral.integral_congr fun y _ ↦ by rw [one_mul]; ring
      have h01_eq : (∫ y in ε..1, (1 - Real.sin y / y) / y) =
          (∫ y in ε..1, sinSign y / y) - ∫ y in ε..1, |Real.sin y| / y ^ 2 := by
        rw [← intervalIntegral.integral_sub hi_sgn1 hi_abs1]
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le hε1.le] at hy
        have hy0 : 0 < y := hε.trans_le hy.1
        have hyπ : y ≤ π := hy.2.trans (by linarith [Real.two_le_pi])
        rw [sinSign_of_mem_Icc_zero_pi hy0.le hyπ,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0.le hyπ)]
        field_simp [hy0.ne']
      linarith
    -- Pass ε → 0+
    have hlim_l : Tendsto (fun ε : ℝ ↦ (∫ y in ε..1, (1 - Real.sin y / y) / y) -
        ∫ y in (1 : ℝ)..((N : ℝ) * π), |Real.sin y| / y ^ 2) (𝓝[>] 0)
        (𝓝 ((∫ y in (0 : ℝ)..1, (1 - Real.sin y / y) / y) -
          ∫ y in (1 : ℝ)..((N : ℝ) * π), |Real.sin y| / y ^ 2)) :=
      (tendsto_integral_left_nhdsGT zero_lt_one hint_01).sub tendsto_const_nhds
    have hlim_sin : Tendsto (fun ε : ℝ ↦ Real.sin ε / ε) (𝓝[>] 0) (𝓝 1) := by
      have hd : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
      simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
    have hi_H0 : IntervalIntegrable (fun y : ℝ ↦ sinSign y * ((Real.cos (1 * y) - 1) / y))
        volume 0 ((N : ℝ) * π) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      refine ((by fun_prop : Continuous (fun y : ℝ ↦ y / 2)).integrableOn_Ioc).mono'
        ((measurable_sinSign.mul (by fun_prop)).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy0 : 0 < y := hy.1
      rw [Real.norm_eq_abs, abs_mul, abs_sinSign, one_mul, abs_div, abs_of_pos hy0, one_mul,
        abs_sub_comm]
      calc |1 - Real.cos y| / y ≤ (y ^ 2 / 2) / y :=
            div_le_div_of_nonneg_right (abs_one_sub_cos_le y) hy0.le
        _ = y / 2 := by field_simp [hy0.ne']
    have hlim_H := tendsto_integral_left_nhdsGT (by positivity : (0 : ℝ) < (N : ℝ) * π) hi_H0
    have hlim_r := (hlim_sin.neg.sub hlim_H).sub
      (tendsto_const_nhds (x := ∫ y in (1 : ℝ)..((N : ℝ) * π), sinSign y / y))
    refine tendsto_nhds_unique hlim_l (hlim_r.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact (hε_id ε hε.1 hε.2).symm
  -- Pass N → ∞
  have hpi_top : Tendsto (fun N : ℕ ↦ (N : ℝ) * π) atTop atTop :=
    Tendsto.atTop_mul_const Real.pi_pos tendsto_natCast_atTop_atTop
  have hL_top : Tendsto (fun N : ℕ ↦ (∫ y in (0 : ℝ)..1, (1 - Real.sin y / y) / y) -
      ∫ y in (1 : ℝ)..((N : ℝ) * π), |Real.sin y| / y ^ 2) atTop
      (𝓝 ((∫ y in (0 : ℝ)..1, (1 - Real.sin y / y) / y) -
        ∫ y in Set.Ioi (1 : ℝ), |Real.sin y| / y ^ 2)) :=
    tendsto_const_nhds.sub
      ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ))
        hint_tail tendsto_id).comp hpi_top)
  have hH1 := (tendsto_integral_H_eq_abel_lim (v := 1) (by norm_num)
    tendsto_abelSincIntegral_one).comp hpi_top
  have hW := tendsto_integral_sinSign_div_self.comp hpi_top
  have hR_top : Tendsto (fun N : ℕ ↦
      -1 - (∫ y in (0 : ℝ)..((N : ℝ) * π), sinSign y * ((Real.cos (1 * y) - 1) / y)) -
        (∫ y in (1 : ℝ)..((N : ℝ) * π), sinSign y / y)) atTop (𝓝 (-Real.log 2)) := by
    have h := (tendsto_const_nhds (x := (-1 : ℝ)).sub hH1).sub hW
    have hval : (-1 : ℝ) - (-1) - Real.log 2 = -Real.log 2 := by ring
    rwa [hval] at h
  refine tendsto_nhds_unique hL_top (hR_top.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (hN_id N hN).symm

/-- For every $v \in (-1, 1)$, $\lim_{Y \to \infty} \int_0^Y \varphi_v(y)\,\frac{dy}{y} = 0$. -/
theorem tendsto_integral_sincPhaseKernel_zero {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (fun Y : ℝ ↦ ∫ y in (0 : ℝ)..Y, sincPhaseKernel v y / y) atTop (𝓝 0) := by
  have hv_le : |v| ≤ 1 := abs_le.mpr ⟨hv.1.le, hv.2.le⟩
  have hint_tail : IntegrableOn (fun y : ℝ ↦ |Real.sin y| / y ^ 2) (Set.Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := (1 : ℝ)) (by norm_num)
      zero_lt_one).mono'
      ((Real.continuous_sin.abs.measurable.div
        (measurable_id.pow_const 2)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_pos (sq_pos_of_pos hy0),
      Real.rpow_neg hy0.le, Real.rpow_two, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg y)) (Real.abs_sin_le_one y)
  have hsplit : ∀ Y : ℝ, 1 ≤ Y →
      (∫ y in (0 : ℝ)..Y, sincPhaseKernel v y / y) =
        (∫ y in (0 : ℝ)..Y, sinSign y * ((Real.cos (v * y) - 1) / y)) +
        ((∫ y in (0 : ℝ)..1, (1 - Real.sin y / y) / y) -
          ∫ y in (1 : ℝ)..Y, |Real.sin y| / y ^ 2) +
        ∫ y in (1 : ℝ)..Y, sinSign y / y := by
    intro Y hY
    have hi_H : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        IntervalIntegrable (fun y : ℝ ↦ sinSign y * ((Real.cos (v * y) - 1) / y)) volume a b := by
      intro a b ha hab
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      refine ((by fun_prop : Continuous (fun y : ℝ ↦ y / 2)).integrableOn_Ioc).mono'
        ((measurable_sinSign.mul (by fun_prop)).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy0 : 0 < y := ha.trans_lt hy.1
      have hv2 : v ^ 2 ≤ 1 := by nlinarith [sq_abs v, abs_nonneg v]
      rw [Real.norm_eq_abs, abs_mul, abs_sinSign, one_mul, abs_div, abs_of_pos hy0, abs_sub_comm]
      calc |1 - Real.cos (v * y)| / y ≤ ((v * y) ^ 2 / 2) / y :=
            div_le_div_of_nonneg_right (abs_one_sub_cos_le (v * y)) hy0.le
        _ ≤ (y ^ 2 / 2) / y := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg y]) hy0.le
        _ = y / 2 := by field_simp [hy0.ne']
    have hi_01 : IntervalIntegrable (fun y : ℝ ↦ (1 - Real.sin y / y) / y) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
        (((measurable_const.sub (Real.continuous_sin.measurable.div measurable_id)).div
          measurable_id).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy0 : 0 < y := hy.1
      have h := zero_le_sub_sin_le_cube hy0.le
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hy0,
        abs_of_nonneg (sub_nonneg.mpr ((div_le_one hy0).mpr (Real.sin_le hy0.le)))]
      calc (1 - Real.sin y / y) / y = (y - Real.sin y) / y ^ 2 := by field_simp [hy0.ne']
        _ ≤ (y ^ 3 / 6) / y ^ 2 := div_le_div_of_nonneg_right h.2 (sq_nonneg y)
        _ = y / 6 := by field_simp [hy0.ne']
        _ ≤ 1 := by linarith [hy.2]
    have hi_abs : IntervalIntegrable (fun y : ℝ ↦ |Real.sin y| / y ^ 2) volume 1 Y :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hY).mpr (hint_tail.mono_set fun _ hx ↦ hx.1)
    have hi_sgn : IntervalIntegrable (fun y : ℝ ↦ sinSign y / y) volume 1 Y := by
      refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
        (measurable_sinSign.div measurable_id).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
      rw [Set.uIoc_of_le hY] at hy
      rw [Real.norm_eq_abs, abs_div, abs_sinSign, abs_of_pos (zero_lt_one.trans hy.1),
        one_div, norm_one]
      exact inv_le_one_of_one_le₀ hy.1.le
    have h1 : (∫ y in (0 : ℝ)..Y, sincPhaseKernel v y / y) =
        (∫ y in (0 : ℝ)..1, sincPhaseKernel v y / y) +
          ∫ y in (1 : ℝ)..Y, sincPhaseKernel v y / y :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sincPhaseKernel_div hv_le le_rfl zero_le_one)
        (intervalIntegrable_sincPhaseKernel_div hv_le zero_le_one hY)).symm
    have h01 : (∫ y in (0 : ℝ)..1, sincPhaseKernel v y / y) =
        (∫ y in (0 : ℝ)..1, sinSign y * ((Real.cos (v * y) - 1) / y)) +
        ∫ y in (0 : ℝ)..1, (1 - Real.sin y / y) / y := by
      rw [← intervalIntegral.integral_add (hi_H 0 1 le_rfl zero_le_one) hi_01]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy0 hyI
      rw [Set.uIoc_of_le zero_le_one] at hyI
      have hy_pos : 0 < y := hyI.1
      have hyπ : y ≤ π := hyI.2.trans (by linarith [Real.two_le_pi])
      rw [sincPhaseKernel_def, sinSign_of_mem_Icc_zero_pi hy_pos.le hyπ,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy_pos.le hyπ)]
      ring
    have h1Y : (∫ y in (1 : ℝ)..Y, sincPhaseKernel v y / y) =
        (∫ y in (1 : ℝ)..Y, sinSign y * ((Real.cos (v * y) - 1) / y)) +
        (∫ y in (1 : ℝ)..Y, sinSign y / y) - ∫ y in (1 : ℝ)..Y, |Real.sin y| / y ^ 2 := by
      rw [← intervalIntegral.integral_add (hi_H 1 Y zero_le_one hY) hi_sgn,
        ← intervalIntegral.integral_sub ((hi_H 1 Y zero_le_one hY).add hi_sgn) hi_abs]
      refine intervalIntegral.integral_congr fun y _ ↦ by rw [sincPhaseKernel_def]; ring
    have hH_split := (intervalIntegral.integral_add_adjacent_intervals
      (hi_H 0 1 le_rfl zero_le_one) (hi_H 1 Y zero_le_one hY)).symm
    linarith
  have h1 := tendsto_integral_H_eq_abel_lim ⟨hv.1.le, hv.2.le⟩ (tendsto_abelSincIntegral_zero hv)
  have h2 : Tendsto (fun Y : ℝ ↦ (∫ y in (0 : ℝ)..1, (1 - Real.sin y / y) / y) -
      ∫ y in (1 : ℝ)..Y, |Real.sin y| / y ^ 2) atTop (𝓝 (-Real.log 2)) := by
    rw [← integral_one_sub_sinc_sub_integral_abs_sin_div_sq]
    exact tendsto_const_nhds.sub
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ)) hint_tail tendsto_id)
  have h3 := tendsto_integral_sinSign_div_self
  have hcomb := (h1.add h2).add h3
  have h0 : (0 : ℝ) + -Real.log 2 + Real.log 2 = 0 := by ring
  rw [h0] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
  exact (hsplit Y hY).symm

end RiemannZeta
