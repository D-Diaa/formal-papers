module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Asymptotics.Karamata
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Causal Half-Line Density Convolution and Subexponential Density Classes

This module defines half-line causal density convolution (`ProbabilityTheory.posDensityConv`),
iterated convolution powers (`ProbabilityTheory.posDensityConvPow`), forced convolution iterates
(`ProbabilityTheory.forcingConvPow`), the defective renewal and Neumann series densities
(`ProbabilityTheory.defectiveRenewalDensity`, `ProbabilityTheory.renewalSeriesSol`), and the
probability density classes `ProbabilityTheory.IsProbDensityIoi`,
`ProbabilityTheory.IsLongTailedDensity`, and `ProbabilityTheory.IsSubexponentialDensity`.

## Main declarations

- `ProbabilityTheory.posDensityConv`, `ProbabilityTheory.posDensityConvPow`,
  `ProbabilityTheory.forcingConvPow`, `ProbabilityTheory.posDensityConv_assoc`,
  `ProbabilityTheory.posDensityConvPow_le_of_bdd`,
  `ProbabilityTheory.posDensityConvPow_le_pow_div_factorial`,
  `ProbabilityTheory.forcingConvPow_succ_eq_posDensityConv`,
  `ProbabilityTheory.summable_posDensityConvPow`, `ProbabilityTheory.summable_forcingConvPow`,
  `ProbabilityTheory.defectiveRenewalDensity`, `ProbabilityTheory.renewalSeriesSol`.
- `ProbabilityTheory.IsProbDensityIoi`, `ProbabilityTheory.isProbDensityIoi_posDensityConv`,
  `ProbabilityTheory.isProbDensityIoi_posDensityConvPow`, `ProbabilityTheory.IsLongTailedDensity`,
  `ProbabilityTheory.IsLongTailedDensity.isSlowlyVarying_comp_log`,
  `ProbabilityTheory.IsLongTailedDensity.tendstoUniformlyOn_shift_div`,
  `ProbabilityTheory.IsLongTailedDensity.exists_pos_inf_Icc`,
  `ProbabilityTheory.IsSubexponentialDensity`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics ENNReal

namespace ProbabilityTheory

/-! ### 1. Half-Line Causal Density Convolution and Iterated Powers -/

private lemma indicator_Ioo_sub_eq {α : Type*} [Zero α] (h : ℝ → α) (a b t s : ℝ) :
    (Ioo (t - b) (t - a)).indicator h (t - s) = (Ioo a b).indicator (fun x ↦ h (t - x)) s := by
  by_cases hs : s ∈ Ioo a b
  · rw [indicator_of_mem (s := Ioo (t - b) (t - a)) ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      indicator_of_mem (s := Ioo a b) hs]
  · rw [indicator_of_notMem (s := Ioo (t - b) (t - a))
      (fun h' ↦ hs ⟨by linarith [h'.2], by linarith [h'.1]⟩),
      indicator_of_notMem (s := Ioo a b) hs]

private lemma setIntegral_Ioo_sub (h : ℝ → ℝ) (a b t : ℝ) :
    ∫ s in Ioo a b, h (t - s) = ∫ u in Ioo (t - b) (t - a), h u := by
  simp only [← integral_indicator measurableSet_Ioo]
  rw [← integral_sub_left_eq_self (fun u ↦ (Ioo (t - b) (t - a)).indicator h u) volume t]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ (indicator_Ioo_sub_eq h a b t s).symm)

private lemma integrableOn_Ioo_sub {h : ℝ → ℝ} {a b t : ℝ}
    (hh : IntegrableOn h (Ioo (t - b) (t - a)) volume) :
    IntegrableOn (fun s ↦ h (t - s)) (Ioo a b) volume := by
  rw [← integrable_indicator_iff measurableSet_Ioo]
  have heq : (Ioo a b).indicator (fun s ↦ h (t - s)) =
      fun s ↦ (Ioo (t - b) (t - a)).indicator h (t - s) :=
    funext fun s ↦ (indicator_Ioo_sub_eq h a b t s).symm
  rw [heq]
  exact ((integrable_indicator_iff measurableSet_Ioo).mpr hh).comp_sub_left t

private lemma setIntegral_Ioo_split {h : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b < c)
    (hint : IntegrableOn h (Ioo a c) volume) :
    ∫ s in Ioo a c, h s = (∫ s in Ioo a b, h s) + ∫ s in Ioo b c, h s := by
  have h1 : IntegrableOn h (Ioc a b) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hint.mono_set (Ioo_subset_Ioo_right hbc.le)
  have hdisj : Disjoint (Ioc a b) (Ioo b c) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx.2 hy.1
  rw [← Ioc_union_Ioo_eq_Ioo hab hbc, setIntegral_union hdisj measurableSet_Ioo h1
    (hint.mono_set (Ioo_subset_Ioo_left hab)), integral_Ioc_eq_integral_Ioo]

private lemma integrableOn_Ioo_of_nonneg_bound {g : ℝ → ℝ} {a b C : ℝ}
    (hg_meas : Measurable g) (hg0 : ∀ s ∈ Ioo a b, 0 ≤ g s) (hC : ∀ s ∈ Ioo a b, g s ≤ C) :
    IntegrableOn g (Ioo a b) volume := by
  refine (integrableOn_const (C := C) (hs := measure_Ioo_lt_top.ne)).mono'
    hg_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (hg0 s hs)]; exact hC s hs

/-- Half-line causal convolution $(f \ast g)(t) = \int_0^t f(t - s) g(s)\,\mathrm{d}s$. -/
noncomputable def posDensityConv (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioo 0 t, f (t - s) * g s

/-- Definitional unfolding of `posDensityConv`. -/
theorem posDensityConv_def (f g : ℝ → ℝ) :
    posDensityConv f g = fun t ↦ ∫ s in Ioo 0 t, f (t - s) * g s := by rfl

@[simp, grind =]
theorem posDensityConv_apply (f g : ℝ → ℝ) (t : ℝ) :
    posDensityConv f g t = ∫ s in Ioo 0 t, f (t - s) * g s := by rfl

/-- Half-line causal convolution vanishes on $(-\infty, 0]$. -/
theorem posDensityConv_of_nonpos {f g : ℝ → ℝ} {t : ℝ} (ht : t ≤ 0) :
    posDensityConv f g t = 0 := by
  rw [posDensityConv_apply, Ioo_eq_empty (not_lt.mpr ht), setIntegral_empty]

/-- Commutativity $(f \ast g)(t) = (g \ast f)(t)$ via the reflection $u = t - s$. -/
theorem posDensityConv_comm (f g : ℝ → ℝ) (t : ℝ) :
    posDensityConv f g t = posDensityConv g f t := by
  simp only [posDensityConv_apply]
  have h := setIntegral_Ioo_sub (fun u ↦ f u * g (t - u)) 0 t t
  rw [sub_self, sub_zero] at h
  exact (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [sub_sub_cancel]).trans
    (h.trans (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_comm _ _))

/-- Pointwise nonnegativity of `posDensityConv` for functions nonnegative on $(0, \infty)$. -/
theorem posDensityConv_nonneg {f g : ℝ → ℝ} (hf : ∀ s > 0, 0 ≤ f s) (hg : ∀ s > 0, 0 ≤ g s)
    (t : ℝ) : 0 ≤ posDensityConv f g t :=
  setIntegral_nonneg measurableSet_Ioo fun s hs ↦
    mul_nonneg (hf (t - s) (sub_pos.mpr hs.2)) (hg s hs.1)

/-- Borel measurability of `posDensityConv f g` when $f$ and $g$ are Borel measurable. -/
theorem measurable_posDensityConv {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (posDensityConv f g) := by
  have heq : posDensityConv f g = fun t ↦ ∫ s,
      ({p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator fun p ↦ f (p.1 - p.2) * g p.2) (t, s) := by
    ext t; rw [posDensityConv_apply, ← integral_indicator measurableSet_Ioo]; rfl
  rw [heq]
  exact (((hf.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)).indicator
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst))).stronglyMeasurable.integral_prod_right'
    |>.measurable

private lemma setLIntegral_Ioi_sub (h : ℝ → ℝ≥0∞) (s : ℝ) :
    ∫⁻ t in Ioi s, h (t - s) = ∫⁻ u in Ioi (0 : ℝ), h u := by
  simp only [← lintegral_indicator measurableSet_Ioi]
  rw [← lintegral_add_right_eq_self (fun u ↦ (Ioi s).indicator (fun t ↦ h (t - s)) u) s]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : 0 < u
  · rw [indicator_of_mem (s := Ioi s) (by linarith : s < u + s), add_sub_cancel_right,
      indicator_of_mem (s := Ioi 0) hu]
  · rw [indicator_of_notMem (s := Ioi s) (by linarith : ¬ s < u + s),
      indicator_of_notMem (s := Ioi 0) hu]

private lemma lintegral_posDensityConv_kernel {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hg0 : ∀ s > 0, 0 ≤ g s) :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioo 0 t, ENNReal.ofReal (f (t - s) * g s)) =
      (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (f u)) *
        (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (g s)) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
    (Iio t).indicator (fun s ↦ ENNReal.ofReal (f (t - s) * g s)) s
  have hF_meas : Measurable (Function.uncurry F) := by
    have heq : Function.uncurry F =
        {p : ℝ × ℝ | p.2 < p.1}.indicator fun p ↦ ENNReal.ofReal (f (p.1 - p.2) * g p.2) := by
      ext ⟨t, s⟩; simp [F, Set.indicator_apply]
    rw [heq]
    exact (((hf.comp (measurable_fst.sub measurable_snd)).mul
      (hg.comp measurable_snd)).ennreal_ofReal).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  have h_lhs : (∫⁻ t, ∫⁻ s, F t s ∂μ ∂μ) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioo 0 t, ENNReal.ofReal (f (t - s) * g s) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      dsimp only [μ, F]
      rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        show Iio t ∩ Ioi 0 = Ioo 0 t by ext s; simp [and_comm]]
  rw [← h_lhs, lintegral_lintegral_swap hF_meas.aemeasurable]
  have h_rhs : (∫⁻ s, ∫⁻ t, F t s ∂μ ∂μ) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (g s) *
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (f u) :=
    setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      have hF_s : (fun t ↦ F t s) = (Ioi s).indicator fun t ↦ ENNReal.ofReal (f (t - s) * g s) := by
        ext t; simp [F, Set.indicator_apply]
      dsimp only [μ]
      rw [hF_s, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi (mem_Ioi.mp hs).le),
        setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          rw [mul_comm, ENNReal.ofReal_mul (hg0 s hs)],
        lintegral_const_mul _ (by fun_prop), setLIntegral_Ioi_sub (fun x ↦ ENNReal.ofReal (f x)) s]
  rw [h_rhs, lintegral_mul_const _ (by fun_prop), mul_comm]

/-- Lebesgue integrability of `posDensityConv f g` on $(0, \infty)$ for Borel measurable functions
integrable on $(0, \infty)$. -/
theorem integrableOn_posDensityConv {f g : ℝ → ℝ} (hf_meas : Measurable f)
    (hg_meas : Measurable g) (hf_int : IntegrableOn f (Ioi 0) volume)
    (hg_int : IntegrableOn g (Ioi 0) volume) :
    IntegrableOn (posDensityConv f g) (Ioi 0) volume := by
  refine ⟨(measurable_posDensityConv hf_meas hg_meas).aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  have h_le : ∀ t ∈ Ioi (0 : ℝ), ‖posDensityConv f g t‖ₑ ≤
      ∫⁻ s in Ioo 0 t, ENNReal.ofReal (|f (t - s)| * |g s|) := fun t _ ↦
    (eNorm_integral_le_lintegral_eNorm _).trans_eq
      (setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_mul])
  have hf_fin : (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal |f u|) < ⊤ :=
    (setLIntegral_mono' measurableSet_Ioi fun _ _ ↦ Real.eNorm_eq_ofReal_abs _ ▸ le_rfl).trans_lt
      (hasFiniteIntegral_iff_eNorm.mp hf_int.2)
  have hg_fin : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal |g s|) < ⊤ :=
    (setLIntegral_mono' measurableSet_Ioi fun _ _ ↦ Real.eNorm_eq_ofReal_abs _ ▸ le_rfl).trans_lt
      (hasFiniteIntegral_iff_eNorm.mp hg_int.2)
  exact (setLIntegral_mono' measurableSet_Ioi h_le).trans_lt
    ((lintegral_posDensityConv_kernel (continuous_abs.measurable.comp hf_meas)
      (continuous_abs.measurable.comp hg_meas) (fun _ _ ↦ abs_nonneg _)).trans_lt
      (ENNReal.mul_lt_top hf_fin hg_fin))

/-- Tonelli product identity $\int_0^\infty (f \ast g)(t)\,\mathrm{d}t =
(\int_0^\infty f(s)\,\mathrm{d}s)(\int_0^\infty g(u)\,\mathrm{d}u)$ for nonnegative integrable
functions on $(0, \infty)$. -/
theorem setIntegral_Ioi_posDensityConv {f g : ℝ → ℝ} (hf_meas : Measurable f)
    (hg_meas : Measurable g) (hf0 : ∀ s > 0, 0 ≤ f s) (hg0 : ∀ s > 0, 0 ≤ g s)
    (hf_int : IntegrableOn f (Ioi 0) volume) (hg_int : IntegrableOn g (Ioi 0) volume) :
    ∫ t in Ioi 0, posDensityConv f g t = (∫ s in Ioi 0, f s) * (∫ u in Ioi 0, g u) := by
  have h_ker := lintegral_posDensityConv_kernel hf_meas hg_meas hg0
  have hf_fin : (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (f u)) < ⊤ :=
    (setLIntegral_mono' measurableSet_Ioi fun u hu ↦ by
      rw [Real.eNorm_eq_ofReal (hf0 u hu)]).trans_lt (hasFiniteIntegral_iff_eNorm.mp hf_int.2)
  have hg_fin : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (g s)) < ⊤ :=
    (setLIntegral_mono' measurableSet_Ioi fun s hs ↦ by
      rw [Real.eNorm_eq_ofReal (hg0 s hs)]).trans_lt (hasFiniteIntegral_iff_eNorm.mp hg_int.2)
  have h_meas_in : Measurable fun t : ℝ ↦ ∫⁻ s in Ioo 0 t, ENNReal.ofReal (f (t - s) * g s) := by
    have heq : (fun t : ℝ ↦ ∫⁻ s in Ioo 0 t, ENNReal.ofReal (f (t - s) * g s)) =
        fun t ↦ ∫⁻ s, ({p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator
          fun p ↦ ENNReal.ofReal (f (p.1 - p.2) * g p.2)) (t, s) := by
      ext t; rw [← lintegral_indicator measurableSet_Ioo]; rfl
    rw [heq]
    exact ((((hf_meas.comp (measurable_fst.sub measurable_snd)).mul
      (hg_meas.comp measurable_snd)).ennreal_ofReal).indicator
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst))).lintegral_prod_right'
  have h_ae_eq : ∀ᵐ t ∂volume.restrict (Ioi 0),
      ENNReal.ofReal (posDensityConv f g t) =
        ∫⁻ s in Ioo 0 t, ENNReal.ofReal (f (t - s) * g s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_lt_top h_meas_in (h_ker ▸ ENNReal.mul_lt_top hf_fin hg_fin).ne] with t _ ht_fin
    have hint_t : IntegrableOn (fun s ↦ f (t - s) * g s) (Ioo 0 t) volume :=
      ⟨((hf_meas.comp (measurable_const.sub measurable_id)).mul hg_meas).aestronglyMeasurable,
        hasFiniteIntegral_iff_eNorm.mpr ((setLIntegral_mono' measurableSet_Ioo fun s hs ↦ by
          rw [Real.eNorm_eq_ofReal (mul_nonneg (hf0 _ (sub_pos.mpr hs.2))
            (hg0 s hs.1))]).trans_lt ht_fin)⟩
    rw [posDensityConv_apply, integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
        mul_nonneg (hf0 _ (sub_pos.mpr hs.2)) (hg0 s hs.1))
      hint_t.aestronglyMeasurable, ENNReal.ofReal_toReal ht_fin.ne]
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ posDensityConv_nonneg hf0 hg0 t)
      (measurable_posDensityConv hf_meas hg_meas).aestronglyMeasurable,
    lintegral_congr_ae h_ae_eq, h_ker, ENNReal.toReal_mul,
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi hf0)
      hf_int.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi hg0)
      hg_int.aestronglyMeasurable]

/-- Iterated half-line causal convolution powers $f^{\ast n}$: $f^{\ast 0} = 0$, $f^{\ast 1} = f$,
and $f^{\ast (n + 2)} = f^{\ast (n + 1)} \ast f$. -/
noncomputable def posDensityConvPow (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => 0
  | 1 => f
  | n + 2 => posDensityConv (posDensityConvPow f (n + 1)) f

/-- Definitional characterization of `posDensityConvPow` on $0$, $1$, and $n + 2$. -/
theorem posDensityConvPow_def (f : ℝ → ℝ) :
    posDensityConvPow f 0 = 0 ∧ posDensityConvPow f 1 = f ∧
      ∀ n : ℕ, posDensityConvPow f (n + 2) = posDensityConv (posDensityConvPow f (n + 1)) f :=
  ⟨by rfl, by rfl, fun _ ↦ by rfl⟩

@[simp, grind =]
theorem posDensityConvPow_zero (f : ℝ → ℝ) (t : ℝ) : posDensityConvPow f 0 t = 0 := by rfl

@[simp, grind =]
theorem posDensityConvPow_one (f : ℝ → ℝ) (t : ℝ) : posDensityConvPow f 1 t = f t := by rfl

@[simp, grind =]
theorem posDensityConvPow_add_two (f : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    posDensityConvPow f (n + 2) t = posDensityConv (posDensityConvPow f (n + 1)) f t := by rfl

/-- Iterated convolution $h \ast k^{\ast n}$ with forcing function $h$: stage $0$ is $h$ and stage
$n + 1$ is $(h \ast k^{\ast n}) \ast k$. -/
noncomputable def forcingConvPow (h k : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => h
  | n + 1 => posDensityConv (forcingConvPow h k n) k

/-- Definitional characterization of `forcingConvPow` on $0$ and $n + 1$. -/
theorem forcingConvPow_def (h k : ℝ → ℝ) :
    forcingConvPow h k 0 = h ∧
      ∀ n : ℕ, forcingConvPow h k (n + 1) = posDensityConv (forcingConvPow h k n) k :=
  ⟨by rfl, fun _ ↦ by rfl⟩

@[simp, grind =]
theorem forcingConvPow_zero (h k : ℝ → ℝ) (t : ℝ) : forcingConvPow h k 0 t = h t := by rfl

@[simp, grind =]
theorem forcingConvPow_succ (h k : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    forcingConvPow h k (n + 1) t = posDensityConv (forcingConvPow h k n) k t := by rfl

/-- Borel measurability of `posDensityConvPow f n` for Borel measurable $f$. -/
theorem measurable_posDensityConvPow {f : ℝ → ℝ} (hf : Measurable f) :
    ∀ n : ℕ, Measurable (posDensityConvPow f n)
  | 0 => measurable_const
  | 1 => hf
  | n + 2 => measurable_posDensityConv (measurable_posDensityConvPow hf (n + 1)) hf

/-- Nonnegativity of `posDensityConvPow f n` on $(0, \infty)$ for nonnegative $f$. -/
theorem posDensityConvPow_nonneg {f : ℝ → ℝ} (hf0 : ∀ t > 0, 0 ≤ f t) :
    ∀ (n : ℕ) {t : ℝ}, 0 < t → 0 ≤ posDensityConvPow f n t
  | 0, _, _ => le_rfl
  | 1, t, ht => hf0 t ht
  | n + 2, t, _ => posDensityConv_nonneg (fun _ hs ↦ posDensityConvPow_nonneg hf0 (n + 1) hs) hf0 t

/-- Borel measurability of `forcingConvPow h k n` for Borel measurable $h$ and $k$. -/
theorem measurable_forcingConvPow {h k : ℝ → ℝ} (hh : Measurable h) (hk : Measurable k) :
    ∀ n : ℕ, Measurable (forcingConvPow h k n)
  | 0 => hh
  | n + 1 => measurable_posDensityConv (measurable_forcingConvPow hh hk n) hk

/-- Nonnegativity of `forcingConvPow h k n` on $(0, \infty)$. -/
theorem forcingConvPow_nonneg {h k : ℝ → ℝ} (hh0 : ∀ t > 0, 0 ≤ h t) (hk0 : ∀ t > 0, 0 ≤ k t) :
    ∀ (n : ℕ) {t : ℝ}, 0 < t → 0 ≤ forcingConvPow h k n t
  | 0, t, ht => hh0 t ht
  | n + 1, t, _ => posDensityConv_nonneg (fun _ hs ↦ forcingConvPow_nonneg hh0 hk0 n hs) hk0 t

/-- Integrability of `posDensityConvPow f n` on $(0, \infty)$. -/
theorem integrableOn_posDensityConvPow {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_int : IntegrableOn f (Ioi 0) volume) :
    ∀ n : ℕ, IntegrableOn (posDensityConvPow f n) (Ioi 0) volume
  | 0 => integrableOn_zero
  | 1 => hf_int
  | n + 2 => integrableOn_posDensityConv (measurable_posDensityConvPow hf_meas (n + 1)) hf_meas
      (integrableOn_posDensityConvPow hf_meas hf_int (n + 1)) hf_int

/-- Half-line integral $\int_0^\infty f^{\ast n}(t)\,\mathrm{d}t =
(\int_0^\infty f(s)\,\mathrm{d}s)^n$ for $n \ge 1$. -/
theorem setIntegral_Ioi_posDensityConvPow {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf0 : ∀ t > 0, 0 ≤ f t) (hf_int : IntegrableOn f (Ioi 0) volume) :
    ∀ {n : ℕ}, 1 ≤ n → ∫ t in Ioi 0, posDensityConvPow f n t = (∫ s in Ioi 0, f s) ^ n
  | 0, hn => absurd hn (by omega)
  | 1, _ => by simp
  | n + 2, _ => by
    change ∫ t in Ioi 0, posDensityConv (posDensityConvPow f (n + 1)) f t = _
    rw [setIntegral_Ioi_posDensityConv (measurable_posDensityConvPow hf_meas (n + 1)) hf_meas
      (fun _ hs ↦ posDensityConvPow_nonneg hf0 (n + 1) hs) hf0
      (integrableOn_posDensityConvPow hf_meas hf_int (n + 1)) hf_int,
      setIntegral_Ioi_posDensityConvPow hf_meas hf0 hf_int (Nat.succ_pos n),
      ← pow_succ (∫ s in Ioi 0, f s) (n + 1)]

/-- Integrability of `forcingConvPow h k n` on $(0, \infty)$. -/
theorem integrableOn_forcingConvPow {h k : ℝ → ℝ} (hh_meas : Measurable h)
    (hk_meas : Measurable k) (hh_int : IntegrableOn h (Ioi 0) volume)
    (hk_int : IntegrableOn k (Ioi 0) volume) :
    ∀ n : ℕ, IntegrableOn (forcingConvPow h k n) (Ioi 0) volume
  | 0 => hh_int
  | n + 1 => integrableOn_posDensityConv (measurable_forcingConvPow hh_meas hk_meas n) hk_meas
      (integrableOn_forcingConvPow hh_meas hk_meas hh_int hk_int n) hk_int

/-- Half-line integral $\int_0^\infty (h \ast k^{\ast n})(t)\,\mathrm{d}t =
(\int_0^\infty h(s)\,\mathrm{d}s)(\int_0^\infty k(u)\,\mathrm{d}u)^n$. -/
theorem setIntegral_Ioi_forcingConvPow {h k : ℝ → ℝ} (hh_meas : Measurable h)
    (hk_meas : Measurable k) (hh0 : ∀ t > 0, 0 ≤ h t) (hk0 : ∀ t > 0, 0 ≤ k t)
    (hh_int : IntegrableOn h (Ioi 0) volume) (hk_int : IntegrableOn k (Ioi 0) volume) :
    ∀ n : ℕ, ∫ t in Ioi 0, forcingConvPow h k n t =
      (∫ s in Ioi 0, h s) * (∫ u in Ioi 0, k u) ^ n
  | 0 => by simp
  | n + 1 => by
    change ∫ t in Ioi 0, posDensityConv (forcingConvPow h k n) k t = _
    rw [setIntegral_Ioi_posDensityConv (measurable_forcingConvPow hh_meas hk_meas n) hk_meas
        (fun _ hs ↦ forcingConvPow_nonneg hh0 hk0 n hs) hk0
        (integrableOn_forcingConvPow hh_meas hk_meas hh_int hk_int n) hk_int,
      setIntegral_Ioi_forcingConvPow hh_meas hk_meas hh0 hk0 hh_int hk_int n, mul_assoc, pow_succ]

/-- Associativity $((f \ast g) \ast w)(t) = (f \ast (g \ast w))(t)$ for Borel measurable functions
when $f$ is integrable on $(0, t)$ and $g, w$ are bounded in absolute value on $(0, t)$. -/
theorem posDensityConv_assoc {f g w : ℝ → ℝ} {t : ℝ} (hf_meas : Measurable f)
    (hg_meas : Measurable g) (hw_meas : Measurable w) (hf_int : IntegrableOn f (Ioo 0 t) volume)
    (hg_bdd : ∃ Mg ≥ 0, ∀ s ∈ Ioo 0 t, |g s| ≤ Mg)
    (hw_bdd : ∃ Mw ≥ 0, ∀ s ∈ Ioo 0 t, |w s| ≤ Mw) :
    posDensityConv (posDensityConv f g) w t = posDensityConv f (posDensityConv g w) t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [posDensityConv_of_nonpos ht, posDensityConv_of_nonpos ht]
  obtain ⟨Mg, hMg0, hMg⟩ := hg_bdd; obtain ⟨Mw, hMw0, hMw⟩ := hw_bdd
  let μt : Measure ℝ := volume.restrict (Ioo 0 t)
  let K : ℝ → ℝ → ℝ := fun v u ↦ (Iio v).indicator (fun u ↦ f (t - v) * g (v - u) * w u) u
  have hK_meas : Measurable (Function.uncurry K) := by
    have heq : Function.uncurry K =
        {p : ℝ × ℝ | p.2 < p.1}.indicator fun p ↦ f (t - p.1) * g (p.1 - p.2) * w p.2 := by
      ext ⟨v, u⟩; simp [K, Set.indicator_apply]
    rw [heq]
    exact (((hf_meas.comp (measurable_const.sub measurable_fst)).mul
      (hg_meas.comp (measurable_fst.sub measurable_snd))).mul
      (hw_meas.comp measurable_snd)).indicator (measurableSet_lt measurable_snd measurable_fst)
  have hK_int : Integrable (Function.uncurry K) (μt.prod μt) := by
    refine ((integrableOn_Ioo_sub (by rw [sub_self, sub_zero]; exact hf_int)).norm.smul_prod
      (integrableOn_const (C := Mg * Mw) (hs := measure_Ioo_lt_top.ne))).mono'
      hK_meas.aestronglyMeasurable ?_
    change ∀ᵐ a ∂(volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t)), _
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ⟨v, u⟩ ⟨hv, hu⟩
    dsimp only [Function.uncurry, K, smul_eq_mul]
    by_cases huv : u < v
    · rw [indicator_of_mem (s := Iio v) huv, Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hMg _ ⟨sub_pos.mpr huv, by linarith [hv.2, hu.1]⟩) (hMw u hu)
          (abs_nonneg _) hMg0) (abs_nonneg _)
    · rw [indicator_of_notMem (s := Iio v) huv, norm_zero]
      exact mul_nonneg (abs_nonneg _) (mul_nonneg hMg0 hMw0)
  have h_rhs : ∫ v, (∫ u, K v u ∂μt) ∂μt = posDensityConv f (posDensityConv g w) t := by
    simp only [posDensityConv_apply]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    dsimp only [μt, K]
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      show Iio v ∩ Ioo 0 t = Ioo 0 v by
        ext u; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2, h1.trans hv.2⟩⟩]
    have h_eq : ∫ u in Ioo 0 v, f (t - v) * g (v - u) * w u =
        ∫ u in Ioo 0 v, f (t - v) * (g (v - u) * w u) :=
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_assoc _ _ _
    rw [h_eq, integral_const_mul]
  have h_lhs : ∫ u, (∫ v, K v u ∂μt) ∂μt = posDensityConv (posDensityConv f g) w t := by
    simp only [posDensityConv_apply]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hK_u : (fun v ↦ K v u) = (Ioi u).indicator fun v ↦ (f (t - v) * g (v - u)) * w u := by
      ext v; simp [K, Set.indicator_apply]
    dsimp only [μt]
    rw [hK_u, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      show Ioi u ∩ Ioo 0 t = Ioo u t by
        ext v; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hu.1.trans h1, h3⟩⟩,
      integral_mul_const]
    congr 1
    have hrefl := setIntegral_Ioo_sub (fun s ↦ f s * g (t - u - s)) u t t
    rw [sub_self] at hrefl
    have h1 : ∫ v in Ioo u t, f (t - v) * g (v - u) = ∫ s in Ioo 0 (t - u), f s * g (t - u - s) :=
      (setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ by congr 2; ring).trans hrefl
    have hcomm := posDensityConv_comm g f (t - u); simp only [posDensityConv_apply] at hcomm
    exact h1.trans ((setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_comm _ _).trans hcomm)
  rw [← h_lhs, ← h_rhs, integral_integral_swap hK_int]

/-- Uniform $L^\infty$ preservation: if $f$ is a nonnegative Borel measurable sub-probability
density on $(0, \infty)$ ($\int_0^\infty f \le 1$) bounded by $M \ge 0$ on $(0, \infty)$, then
$f^{\ast n}(t) \le M$ for all $n \ge 1$ and $t > 0$. -/
theorem posDensityConvPow_le_of_bdd {f : ℝ → ℝ} {M : ℝ} (hf_meas : Measurable f)
    (hf0 : ∀ t > 0, 0 ≤ f t) (hf_int : IntegrableOn f (Ioi 0) volume)
    (hf_le_one : ∫ s in Ioi 0, f s ≤ 1) (hM0 : 0 ≤ M) (hf_bdd : ∀ t > 0, f t ≤ M) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {t : ℝ}, 0 < t → posDensityConvPow f n t ≤ M
  | 0, hn, _, _ => absurd hn (by omega)
  | 1, _, t, ht => hf_bdd t ht
  | n + 2, _, t, _ => by
    rw [posDensityConvPow_add_two, posDensityConv_apply]
    have hg_meas := measurable_posDensityConvPow hf_meas (n + 1)
    have hf_ioo : IntegrableOn f (Ioo 0 t) volume := hf_int.mono_set Ioo_subset_Ioi_self
    have hint : IntegrableOn (fun s ↦ posDensityConvPow f (n + 1) (t - s) * f s)
        (Ioo 0 t) volume := by
      refine (hf_ioo.const_mul M).mono'
        ((hg_meas.comp (measurable_const.sub measurable_id)).mul hf_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (posDensityConvPow_nonneg hf0 (n + 1) (sub_pos.mpr hs.2)) (hf0 s hs.1))]
      exact mul_le_mul_of_nonneg_right (posDensityConvPow_le_of_bdd hf_meas hf0 hf_int hf_le_one
        hM0 hf_bdd (Nat.succ_pos n) (sub_pos.mpr hs.2)) (hf0 s hs.1)
    calc ∫ s in Ioo 0 t, posDensityConvPow f (n + 1) (t - s) * f s
        ≤ ∫ s in Ioo 0 t, M * f s := setIntegral_mono_on hint (hf_ioo.const_mul M)
          measurableSet_Ioo fun s hs ↦ mul_le_mul_of_nonneg_right
            (posDensityConvPow_le_of_bdd hf_meas hf0 hf_int hf_le_one hM0 hf_bdd
              (Nat.succ_pos n) (sub_pos.mpr hs.2)) (hf0 s hs.1)
      _ = M * ∫ s in Ioo 0 t, f s := integral_const_mul M _
      _ ≤ M := mul_le_of_le_one_right hM0
          ((setIntegral_mono_set hf_int (ae_restrict_of_forall_mem measurableSet_Ioi hf0)
            Ioo_subset_Ioi_self.eventuallySubset).trans hf_le_one)

private lemma setIntegral_Ioo_sub_pow {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∫ s in Ioo 0 t, (t - s) ^ n = t ^ (n + 1) / (n + 1 : ℝ) := by
  have hrefl := setIntegral_Ioo_sub (fun u ↦ u ^ n) 0 t t
  rw [sub_self, sub_zero] at hrefl
  rw [hrefl, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht, integral_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero]

private lemma factorial_conv_step {g k : ℝ → ℝ} {u C M : ℝ} {n : ℕ} (hu : 0 ≤ u)
    (hg_meas : Measurable g) (hk_meas : Measurable k) (hg0 : ∀ s > 0, 0 ≤ g s)
    (hk0 : ∀ s > 0, 0 ≤ k s)
    (hg_le : ∀ s ∈ Ioo 0 u, g (u - s) ≤ C * (u - s) ^ n / (n.factorial : ℝ))
    (hk_le : ∀ s ∈ Ioo 0 u, k s ≤ M) (hC0 : 0 ≤ C) :
    posDensityConv g k u ≤ C * M * u ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [posDensityConv_apply]
  have hdom_int : IntegrableOn
      (fun s : ℝ ↦ (C * M / (n.factorial : ℝ)) * (u - s) ^ n) (Ioo 0 u) volume :=
    ((continuous_const.sub continuous_id).pow n |>.const_mul _).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hpt : ∀ s ∈ Ioo 0 u, g (u - s) * k s ≤ (C * M / (n.factorial : ℝ)) * (u - s) ^ n := by
    intro s hs
    calc g (u - s) * k s ≤ (C * (u - s) ^ n / (n.factorial : ℝ)) * M :=
          mul_le_mul (hg_le s hs) (hk_le s hs) (hk0 s hs.1)
            (div_nonneg (mul_nonneg hC0 (pow_nonneg (sub_pos.mpr hs.2).le n)) (Nat.cast_nonneg _))
      _ = (C * M / (n.factorial : ℝ)) * (u - s) ^ n := by ring
  have hint : IntegrableOn (fun s ↦ g (u - s) * k s) (Ioo 0 u) volume := by
    refine hdom_int.mono'
      ((hg_meas.comp (measurable_const.sub measurable_id)).mul hk_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 _ (sub_pos.mpr hs.2)) (hk0 s hs.1))]
    exact hpt s hs
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  calc ∫ s in Ioo 0 u, g (u - s) * k s
      ≤ ∫ s in Ioo 0 u, (C * M / (n.factorial : ℝ)) * (u - s) ^ n :=
        setIntegral_mono_on hint hdom_int measurableSet_Ioo hpt
    _ = (C * M / (n.factorial : ℝ)) * (u ^ (n + 1) / (n + 1 : ℝ)) := by
        rw [integral_const_mul, setIntegral_Ioo_sub_pow hu n]
    _ = C * M * u ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp [hnf, hn1]

/-- Local factorial bound: if $k$ is Borel measurable, nonnegative on $(0, \infty)$, and bounded
by $M \ge 0$ on $(0, T]$ ($T > 0$), then $k^{\ast (n + 1)}(t) \le M^{n + 1} t^n / n!$ for all
$n \in \mathbb{N}$ and $t \in (0, T]$. -/
theorem posDensityConvPow_le_pow_div_factorial {k : ℝ → ℝ} {M T : ℝ} (hk_meas : Measurable k)
    (hk0 : ∀ t > 0, 0 ≤ k t) (hM0 : 0 ≤ M) (hT : 0 < T) (hk_bdd : ∀ s ∈ Ioc 0 T, k s ≤ M) :
    ∀ (n : ℕ) {t : ℝ}, t ∈ Ioc 0 T →
      posDensityConvPow k (n + 1) t ≤ M ^ (n + 1) * t ^ n / (n.factorial : ℝ)
  | 0, t, ht => by simpa using hk_bdd t ht
  | n + 1, t, ht => by
    have hT_nn : 0 ≤ T := hT.le
    rw [posDensityConvPow_add_two]
    have hstep := factorial_conv_step ht.1.le (measurable_posDensityConvPow hk_meas (n + 1)) hk_meas
      (fun _ hs ↦ posDensityConvPow_nonneg hk0 (n + 1) hs) hk0
      (fun s hs ↦ posDensityConvPow_le_pow_div_factorial hk_meas hk0 hM0 hT hk_bdd n
        ⟨sub_pos.mpr hs.2, by linarith [ht.2, hs.1, hT_nn]⟩)
      (fun s hs ↦ hk_bdd s ⟨hs.1, hs.2.le.trans ht.2⟩) (pow_nonneg hM0 (n + 1))
    exact hstep.trans_eq (by rw [pow_succ (M : ℝ) (n + 1)])

/-- Associativity transfer $(h \ast k^{\ast n}) \ast k = h \ast k^{\ast (n + 1)}$ when $h$ is
nonnegative and integrable on $(0, \infty)$ and $k$ is nonnegative and locally bounded on
$(0, \infty)$. -/
theorem forcingConvPow_succ_eq_posDensityConv {h k : ℝ → ℝ} (hh_meas : Measurable h)
    (hk_meas : Measurable k) (hh0 : ∀ t > 0, 0 ≤ h t) (hk0 : ∀ t > 0, 0 ≤ k t)
    (hh_int : IntegrableOn h (Ioi 0) volume)
    (hk_loc : ∀ T > 0, ∃ M ≥ 0, ∀ s ∈ Ioc 0 T, k s ≤ M) :
    ∀ (n : ℕ) (t : ℝ),
      forcingConvPow h k (n + 1) t = posDensityConv h (posDensityConvPow k (n + 1)) t
  | 0, _ => by rfl
  | n + 1, t => by
    rcases le_or_gt t 0 with ht | ht
    · rw [forcingConvPow_succ, posDensityConv_of_nonpos ht, posDensityConv_of_nonpos ht]
    obtain ⟨M, hM0, hM⟩ := hk_loc t ht
    have h_ih : posDensityConv (forcingConvPow h k (n + 1)) k t =
        posDensityConv (posDensityConv h (posDensityConvPow k (n + 1))) k t := by
      rw [posDensityConv_apply, posDensityConv_apply]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ congr_arg (· * k s)
        (forcingConvPow_succ_eq_posDensityConv hh_meas hk_meas hh0 hk0 hh_int hk_loc n (t - s))
    have h_unused_nn := hh0 t ht
    have hg_bdd : ∃ Mg ≥ 0, ∀ s ∈ Ioo 0 t, |posDensityConvPow k (n + 1) s| ≤ Mg :=
      ⟨M ^ (n + 1) * t ^ n / (n.factorial : ℝ), by positivity, fun s hs ↦ by
        rw [abs_of_nonneg (posDensityConvPow_nonneg hk0 (n + 1) hs.1)]
        exact (posDensityConvPow_le_pow_div_factorial hk_meas hk0 hM0 ht hM n
          ⟨hs.1, hs.2.le⟩).trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2.le n) (pow_nonneg hM0 _))
            (Nat.cast_nonneg _))⟩
    rw [forcingConvPow_succ, h_ih, posDensityConv_assoc hh_meas
      (measurable_posDensityConvPow hk_meas (n + 1)) hk_meas
      ((hh_int.mono_set Ioo_subset_Ioi_self).congr_fun
        (fun s hs ↦ by linarith [hh0 s hs.1, h_unused_nn]) measurableSet_Ioo)
      hg_bdd ⟨M, hM0, fun s hs ↦ by rw [abs_of_nonneg (hk0 s hs.1)]; exact hM s ⟨hs.1, hs.2.le⟩⟩]
    rfl

/-- Pointwise summability of $\sum_{n=0}^\infty k^{\ast (n + 1)}(t)$ for locally bounded
nonnegative $k$ on $(0, \infty)$. -/
theorem summable_posDensityConvPow {k : ℝ → ℝ} (hk_meas : Measurable k)
    (hk0 : ∀ t > 0, 0 ≤ k t) (hk_loc : ∀ T > 0, ∃ M ≥ 0, ∀ s ∈ Ioc 0 T, k s ≤ M) (t : ℝ) :
    Summable fun n : ℕ ↦ posDensityConvPow k (n + 1) t := by
  rcases le_or_gt t 0 with ht | ht
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rcases n with _ | m
    · exact absurd (Finset.mem_singleton_self 0) hn
    · exact posDensityConv_of_nonpos ht
  · obtain ⟨M, hM0, hM⟩ := hk_loc t ht
    refine Summable.of_nonneg_of_le (fun n ↦ posDensityConvPow_nonneg hk0 (n + 1) ht)
      (fun n ↦ ?_) ((Real.summable_pow_div_factorial (M * t)).mul_left M)
    exact (posDensityConvPow_le_pow_div_factorial hk_meas hk0 hM0 ht hM n ⟨ht, le_rfl⟩).trans_eq
      (by rw [pow_succ, mul_pow]; ring)

/-- Pointwise summability of $\sum_{n=0}^\infty (h \ast k^{\ast n})(t)$ when $h$ is nonnegative
and integrable on $(0, \infty)$ and $k$ is nonnegative and locally bounded on $(0, \infty)$. -/
theorem summable_forcingConvPow {h k : ℝ → ℝ} (hh_meas : Measurable h) (hk_meas : Measurable k)
    (hh0 : ∀ t > 0, 0 ≤ h t) (hk0 : ∀ t > 0, 0 ≤ k t) (hh_int : IntegrableOn h (Ioi 0) volume)
    (hk_loc : ∀ T > 0, ∃ M ≥ 0, ∀ s ∈ Ioc 0 T, k s ≤ M) (t : ℝ) :
    Summable fun n : ℕ ↦ forcingConvPow h k n t := by
  rcases le_or_gt t 0 with ht | ht
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rcases n with _ | m
    · exact absurd (Finset.mem_singleton_self 0) hn
    · exact posDensityConv_of_nonpos ht
  · obtain ⟨M, hM0, hM⟩ := hk_loc t ht
    rw [← summable_nat_add_iff 1]
    have hh_sub_int : IntegrableOn (fun s ↦ h (t - s)) (Ioo 0 t) volume :=
      integrableOn_Ioo_sub (by rw [sub_self, sub_zero]; exact hh_int.mono_set Ioo_subset_Ioi_self)
    refine Summable.of_nonneg_of_le (fun n ↦ forcingConvPow_nonneg hh0 hk0 (n + 1) ht)
      (fun n ↦ ?_) ((Real.summable_pow_div_factorial (M * t)).mul_left
        ((∫ s in Ioo 0 t, h (t - s)) * M))
    rw [forcingConvPow_succ_eq_posDensityConv hh_meas hk_meas hh0 hk0 hh_int hk_loc n t,
      posDensityConv_apply]
    let B : ℝ := M ^ (n + 1) * t ^ n / (n.factorial : ℝ)
    have hpt : ∀ s ∈ Ioo 0 t, h (t - s) * posDensityConvPow k (n + 1) s ≤ h (t - s) * B :=
      fun s hs ↦ mul_le_mul_of_nonneg_left
        ((posDensityConvPow_le_pow_div_factorial hk_meas hk0 hM0 ht hM n ⟨hs.1, hs.2.le⟩).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hs.1.le hs.2.le n) (pow_nonneg hM0 _)) (Nat.cast_nonneg _)))
        (hh0 _ (sub_pos.mpr hs.2))
    have hint_n : IntegrableOn (fun s ↦ h (t - s) * posDensityConvPow k (n + 1) s)
        (Ioo 0 t) volume := by
      refine (hh_sub_int.mul_const B).mono'
        ((hh_meas.comp (measurable_const.sub measurable_id)).mul
          (measurable_posDensityConvPow hk_meas (n + 1))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hh0 _ (sub_pos.mpr hs.2))
        (posDensityConvPow_nonneg hk0 (n + 1) hs.1))]
      exact hpt s hs
    exact (setIntegral_mono_on hint_n (hh_sub_int.mul_const B) measurableSet_Ioo hpt).trans_eq
      (by rw [integral_mul_const]; dsimp only [B]; rw [pow_succ, mul_pow]; ring)

/-- Defective renewal density $u(t) = \sum_{n=1}^\infty k^{\ast n}(t)$ of a kernel $k$. -/
noncomputable def defectiveRenewalDensity (k : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, posDensityConvPow k (n + 1) t

/-- Definitional unfolding of `defectiveRenewalDensity`. -/
theorem defectiveRenewalDensity_def (k : ℝ → ℝ) :
    defectiveRenewalDensity k = fun t ↦ ∑' n : ℕ, posDensityConvPow k (n + 1) t := by rfl

@[simp, grind =]
theorem defectiveRenewalDensity_apply (k : ℝ → ℝ) (t : ℝ) :
    defectiveRenewalDensity k t = ∑' n : ℕ, posDensityConvPow k (n + 1) t := by rfl

/-- Neumann renewal series solution $z(t) = \sum_{n=0}^\infty (h \ast k^{\ast n})(t)$. -/
noncomputable def renewalSeriesSol (h k : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, forcingConvPow h k n t

/-- Definitional unfolding of `renewalSeriesSol`. -/
theorem renewalSeriesSol_def (h k : ℝ → ℝ) :
    renewalSeriesSol h k = fun t ↦ ∑' n : ℕ, forcingConvPow h k n t := by rfl

@[simp, grind =]
theorem renewalSeriesSol_apply (h k : ℝ → ℝ) (t : ℝ) :
    renewalSeriesSol h k t = ∑' n : ℕ, forcingConvPow h k n t := by rfl

/-! ### 2. Long-Tailed and Subexponential Probability Densities -/

/-- A Borel measurable function $f : \mathbb{R} \to \mathbb{R}$ is a probability density on
$(0, \infty)$ if it is nonnegative on $(0, \infty)$, Lebesgue integrable on $(0, \infty)$, and
satisfies $\int_0^\infty f(t)\,\mathrm{d}t = 1$. -/
def IsProbDensityIoi (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ t > 0, 0 ≤ f t) ∧ IntegrableOn f (Ioi 0) volume ∧ ∫ t in Ioi 0, f t = 1

/-- Definitional unfolding of `IsProbDensityIoi`. -/
theorem isProbDensityIoi_def (f : ℝ → ℝ) :
    IsProbDensityIoi f = (Measurable f ∧ (∀ t > 0, 0 ≤ f t) ∧
      IntegrableOn f (Ioi 0) volume ∧ ∫ t in Ioi 0, f t = 1) := by rfl

@[simp, grind =]
theorem isProbDensityIoi_iff {f : ℝ → ℝ} :
    IsProbDensityIoi f ↔
      Measurable f ∧ (∀ t > 0, 0 ≤ f t) ∧ IntegrableOn f (Ioi 0) volume ∧ ∫ t in Ioi 0, f t = 1 :=
  by rfl

/-- Closure of `IsProbDensityIoi` under half-line causal convolution. -/
theorem isProbDensityIoi_posDensityConv {f g : ℝ → ℝ} (hf : IsProbDensityIoi f)
    (hg : IsProbDensityIoi g) : IsProbDensityIoi (posDensityConv f g) := by
  rcases isProbDensityIoi_iff.mp hf with ⟨hfm, hf0, hfi, hf1⟩
  rcases isProbDensityIoi_iff.mp hg with ⟨hgm, hg0, hgi, hg1⟩
  refine isProbDensityIoi_iff.mpr ⟨measurable_posDensityConv hfm hgm,
    fun t _ ↦ posDensityConv_nonneg hf0 hg0 t, integrableOn_posDensityConv hfm hgm hfi hgi, ?_⟩
  rw [setIntegral_Ioi_posDensityConv hfm hgm hf0 hg0 hfi hgi, hf1, hg1, mul_one]

/-- Closure of `IsProbDensityIoi` under $n$-fold convolution power for $n \ge 1$. -/
theorem isProbDensityIoi_posDensityConvPow {f : ℝ → ℝ} (hf : IsProbDensityIoi f) :
    ∀ {n : ℕ}, 1 ≤ n → IsProbDensityIoi (posDensityConvPow f n)
  | 0, hn => absurd hn (by omega)
  | 1, _ => hf
  | n + 2, _ => isProbDensityIoi_posDensityConv
      (isProbDensityIoi_posDensityConvPow hf (Nat.succ_pos n)) hf

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is a long-tailed density ($\mathcal{L}_d$) if
$f(t) > 0$ eventually as $t \to +\infty$ and $\lim_{t \to +\infty} f(t + s) / f(t) = 1$ for every
$s \in \mathbb{R}$. -/
def IsLongTailedDensity (f : ℝ → ℝ) : Prop :=
  (∀ᶠ t in atTop, 0 < f t) ∧ ∀ s : ℝ, Tendsto (fun t ↦ f (t + s) / f t) atTop (𝓝 1)

/-- Definitional unfolding of `IsLongTailedDensity`. -/
theorem isLongTailedDensity_def (f : ℝ → ℝ) :
    IsLongTailedDensity f =
      ((∀ᶠ t in atTop, 0 < f t) ∧ ∀ s : ℝ, Tendsto (fun t ↦ f (t + s) / f t) atTop (𝓝 1)) :=
  by rfl

@[simp, grind =]
theorem isLongTailedDensity_iff {f : ℝ → ℝ} :
    IsLongTailedDensity f ↔
      (∀ᶠ t in atTop, 0 < f t) ∧ ∀ s : ℝ, Tendsto (fun t ↦ f (t + s) / f t) atTop (𝓝 1) :=
  by rfl

/-- Logarithmic composition $x \mapsto f(\log x)$ converts a long-tailed density $f$ into a
slowly varying function at $+\infty$. -/
theorem IsLongTailedDensity.isSlowlyVarying_comp_log {f : ℝ → ℝ} (hf : IsLongTailedDensity f) :
    Asymptotics.IsSlowlyVarying fun x ↦ f (Real.log x) := by
  rcases isLongTailedDensity_iff.mp hf with ⟨hpos, hlim⟩
  rw [Asymptotics.isSlowlyVarying_iff]
  refine ⟨Real.tendsto_log_atTop.eventually hpos, fun c hc ↦ ?_⟩
  refine ((hlim (Real.log c)).comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp_apply]; rw [Real.log_mul hc.ne' hx.ne', add_comm]

/-- Uniform convergence of shifted density ratios $f(t - s) / f(t) \to 1$ on $[0, A]$ ($A \ge 0$)
as $t \to +\infty$ for Borel measurable long-tailed $f$. -/
theorem IsLongTailedDensity.tendstoUniformlyOn_shift_div {f : ℝ → ℝ} (hf : IsLongTailedDensity f)
    (hmeas : Measurable f) {A : ℝ} (hA : 0 ≤ A) :
    TendstoUniformlyOn (fun t s ↦ f (t - s) / f t) (fun _ ↦ 1) atTop (Icc 0 A) := by
  have hexp_le : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hA)
  have h_uct := hf.isSlowlyVarying_comp_log.tendstoUniformlyOn_div
    (hmeas.comp Real.measurable_log) (Real.exp_pos (-A)) (b := max (Real.exp (-A)) 1)
  rw [max_eq_right hexp_le, Metric.tendstoUniformlyOn_iff] at h_uct
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [Real.tendsto_exp_atTop.eventually (h_uct ε hε)] with t ht s hs
  have hstep := ht (Real.exp (-s))
    ⟨Real.exp_le_exp.mpr (neg_le_neg hs.2), Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)⟩
  rwa [← Real.exp_add, Real.log_exp, Real.log_exp, neg_add_eq_sub] at hstep

private lemma IsLongTailedDensity.exists_pos_inf_and_bdd_Icc {f : ℝ → ℝ}
    (hf : IsLongTailedDensity f) (hmeas : Measurable f) :
    ∃ T₁ > 0, (∀ u ≥ T₁, 0 < f u) ∧
      ∀ T₂ ≥ T₁, ∃ δ > 0, ∃ B > 0, ∀ u ∈ Icc T₁ T₂, δ ≤ f u ∧ f u ≤ B := by
  have hK := hf.isSlowlyVarying_comp_log.hasKaramataRepresentation (hmeas.comp Real.measurable_log)
  rw [Asymptotics.hasKaramataRepresentation_iff] at hK
  rcases hK with ⟨c, ε, x₀, c₀, hrep_all⟩
  rw [Asymptotics.isKaramataRepresentation_iff] at hrep_all
  rcases hrep_all with ⟨hx₀, hc₀, hc_lim, _, ⟨M, hM⟩, _, hrep⟩
  obtain ⟨X_c, hX_c⟩ := eventually_atTop.mp
    (hc_lim.eventually (Ioo_mem_nhds (half_lt_self hc₀) (lt_add_of_pos_right c₀ hc₀)))
  let x₁ : ℝ := max (Real.exp 1) (max x₀ X_c)
  have hx₁_ge_x₀ : x₀ ≤ x₁ := (le_max_left _ _).trans (le_max_right _ _)
  let T₁ : ℝ := Real.log x₁
  have hT₁_pos : 0 < T₁ := by
    have hlog := Real.log_le_log (Real.exp_pos 1) (le_max_left _ _ : Real.exp 1 ≤ x₁)
    rw [Real.log_exp] at hlog; linarith
  have hexp_T₁ : Real.exp T₁ = x₁ := Real.exp_log ((Real.exp_pos 1).trans_le (le_max_left _ _))
  have hpos_T₁ : ∀ u ≥ T₁, 0 < f u := fun u hu ↦ by
    have hx_ge : x₁ ≤ Real.exp u := hexp_T₁ ▸ Real.exp_le_exp.mpr hu
    have hcx := (hX_c (Real.exp u) (((le_max_right _ _).trans (le_max_right _ _)).trans hx_ge)).1
    have hfu := hrep (Real.exp u) (hx₁_ge_x₀.trans hx_ge)
    rw [Real.log_exp] at hfu; rw [hfu]
    exact mul_pos ((half_pos hc₀).trans hcx) (Real.exp_pos _)
  refine ⟨T₁, hT₁_pos, hpos_T₁, fun T₂ _ ↦ ?_⟩
  let K : ℝ := (max M 0 / x₀) * (Real.exp T₂ - x₀)
  refine ⟨(c₀ / 2) * Real.exp (-K), mul_pos (half_pos hc₀) (Real.exp_pos _),
    (2 * c₀) * Real.exp K, mul_pos (mul_pos two_pos hc₀) (Real.exp_pos _), fun u hu ↦ ?_⟩
  have hx_x₁ : x₁ ≤ Real.exp u := hexp_T₁ ▸ Real.exp_le_exp.mpr hu.1
  have hx_x₀ : x₀ ≤ Real.exp u := hx₁_ge_x₀.trans hx_x₁
  have hcx := hX_c (Real.exp u) (((le_max_right _ _).trans (le_max_right _ _)).trans hx_x₁)
  have hint_le : |∫ v in x₀..Real.exp u, ε v / v| ≤ K := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₀) (b := Real.exp u)
      (C := max M 0 / x₀) (f := fun v ↦ ε v / v) fun v hv ↦ by
        rw [uIoc_of_le hx_x₀] at hv
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (hx₀.trans hv.1)]
        exact div_le_div₀ (le_max_right M 0)
          ((hM (mem_image_of_mem _ hv.1.le)).trans (le_max_left M 0)) hx₀ hv.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx_x₀)] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Real.exp_le_exp.mpr hu.2) x₀) (div_nonneg (le_max_right M 0) hx₀.le))
  have hfu := hrep (Real.exp u) hx_x₀
  rw [Real.log_exp] at hfu; rw [hfu]
  exact ⟨mul_le_mul hcx.1.le (Real.exp_le_exp.mpr (neg_le_of_abs_le hint_le))
      (Real.exp_nonneg _) ((half_pos hc₀).trans hcx.1).le,
    mul_le_mul (by linarith [hcx.2]) (Real.exp_le_exp.mpr (le_of_abs_le hint_le))
      (Real.exp_nonneg _) (mul_pos two_pos hc₀).le⟩

/-- Every Borel measurable long-tailed density is bounded away from zero on compact intervals
$[T_1, T_2]$ above a positive threshold $T_1 > 0$. -/
theorem IsLongTailedDensity.exists_pos_inf_Icc {f : ℝ → ℝ} (hf : IsLongTailedDensity f)
    (hmeas : Measurable f) :
    ∃ T₁ > 0, ∀ T₂ ≥ T₁, ∃ δ > 0, ∀ u ∈ Icc T₁ T₂, δ ≤ f u := by
  obtain ⟨T₁, hT₁, _, hbd⟩ := hf.exists_pos_inf_and_bdd_Icc hmeas
  exact ⟨T₁, hT₁, fun T₂ hT₂ ↦ by
    obtain ⟨δ, hδ, _, _, h⟩ := hbd T₂ hT₂
    exact ⟨δ, hδ, fun u hu ↦ (h u hu).1⟩⟩

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is a subexponential probability density on
$(0, \infty)$ ($f \in \mathcal{S}_d$) if it is a probability density on $(0, \infty)$, is
long-tailed, and satisfies $(f \ast f)(t) \sim 2 f(t)$ as $t \to +\infty$. -/
def IsSubexponentialDensity (f : ℝ → ℝ) : Prop :=
  IsProbDensityIoi f ∧ IsLongTailedDensity f ∧
    Asymptotics.IsEquivalent atTop (posDensityConv f f) (fun t ↦ 2 * f t)

/-- Definitional unfolding of `IsSubexponentialDensity`. -/
theorem isSubexponentialDensity_def (f : ℝ → ℝ) :
    IsSubexponentialDensity f = (IsProbDensityIoi f ∧ IsLongTailedDensity f ∧
      Asymptotics.IsEquivalent atTop (posDensityConv f f) (fun t ↦ 2 * f t)) := by rfl

@[simp, grind =]
theorem isSubexponentialDensity_iff {f : ℝ → ℝ} :
    IsSubexponentialDensity f ↔ IsProbDensityIoi f ∧ IsLongTailedDensity f ∧
      Asymptotics.IsEquivalent atTop (posDensityConv f f) (fun t ↦ 2 * f t) := by rfl


end ProbabilityTheory
