module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hilbert Variance, Product-Prism, and Parabolic Poincaré Inequalities

Finite element and space-time Poincaré infrastructure on `Mathlib`
measure spaces and Hilbert spaces:

1. **Hilbert variance, 1D Poincaré–Wirtinger, and one-endpoint Friedrichs (`MeasureTheory`)**:
   left- and right-endpoint 1D Friedrichs inequalities, Pythagorean variance decomposition around
   the set average, `L²` mean optimality, double-integral variance identity, and 1D `H^{1/2}` and
   `H¹` Poincaré–Wirtinger inequalities.
2. **Product-prism, parabolic, and overlapping-patch Poincaré (`MeasureTheory`)**:
   exact Fubini orthogonal decomposition on `K_t × K_x`, anisotropic `L²`-Poincaré, weighted-test
   mean comparison and parabolic Poincaré (general measure-space and FTC time-derivative forms),
   fractional `H^{1/2}` parabolic Poincaré, and overlapping-patch Poincaré glueing on `A ∪ B`.

## Main declarations

* `MeasureTheory.setIntegral_Ioo_norm_sq_le_deriv_of_left_eq_zero`,
  `MeasureTheory.setIntegral_Ioo_norm_sq_le_deriv_of_right_eq_zero`.
* `MeasureTheory.setIntegral_norm_sub_sq_eq_add`,
  `MeasureTheory.setIntegral_norm_sub_setAverage_sq_le`,
  `MeasureTheory.setIntegral_setIntegral_norm_sub_sq`.
* `MeasureTheory.setIntegral_Ioo_norm_sub_setAverage_sq_le_slobodeckij`,
  `MeasureTheory.setIntegral_Ioo_norm_sub_setAverage_sq_le_deriv`.
* `MeasureTheory.setIntegral_prod_norm_sub_setAverage_sq`,
  `MeasureTheory.setIntegral_prod_norm_sub_setAverage_sq_le_anisotropic`.
* `MeasureTheory.norm_setAverage_sub_weighted_integral_sq_le`,
  `MeasureTheory.setIntegral_prod_norm_sub_setAverage_sq_le_weighted`,
  `MeasureTheory.setIntegral_prod_Ioo_norm_sub_setAverage_sq_le_weighted_deriv`,
  `MeasureTheory.setIntegral_prod_Ioo_norm_sub_setAverage_sq_le_slobodeckij`.
* `MeasureTheory.setIntegral_union_norm_sub_setAverage_sq_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Hilbert Variance, 1D Poincaré–Wirtinger, and One-Endpoint Friedrichs -/

section L2Helpers

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]

private lemma volume_Ioo_ne_top (a b : ℝ) : volume (Ioo a b) ≠ ∞ := by
  rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top

private lemma volume_real_Ioo {a b : ℝ} (hab : a ≤ b) : volume.real (Ioo a b) = b - a := by
  rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma memLp_two_of_integrable_norm_sq {μ : Measure α} {u : α → E}
    (hm : AEStronglyMeasurable u μ) (hsq : Integrable (fun x ↦ ‖u x‖ ^ 2) μ) :
    MemLp u 2 μ := (memLp_norm_iff hm).mp ((memLp_two_iff_integrable_sq hm.norm).mpr hsq)

private lemma integrableOn_of_memLp_two {μ : Measure α} {s : Set α}
    (hμ : μ s ≠ ∞) {u : α → E} (hu : MemLp u 2 (μ.restrict s)) : IntegrableOn u s μ := by
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hμ.lt_top⟩
  exact hu.integrable one_le_two

private lemma memLp_sub_const {μ : Measure α} {s : Set α} (hμ : μ s ≠ ∞)
    {u : α → E} (hu : MemLp u 2 (μ.restrict s)) (c : E) :
    MemLp (fun x ↦ u x - c) 2 (μ.restrict s) := by
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hμ.lt_top⟩
  exact hu.sub (memLp_const c)

private lemma integrable_smul_of_memLp [NormedSpace ℝ E] {μ : Measure α} {ψ : α → ℝ} {w : α → E}
    (hψ : MemLp ψ 2 μ) (hw : MemLp w 2 μ) : Integrable (fun x ↦ ψ x • w x) μ :=
  (hψ.norm.integrable_mul hw.norm).mono' (hψ.aestronglyMeasurable.smul hw.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by rw [norm_smul]; rfl)

private lemma memLp_Ioo_of_continuousOn_Icc {a b : ℝ} {u : ℝ → E}
    (hu : ContinuousOn u (Icc a b)) : MemLp u 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  exact MemLp.of_bound ((hu.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hC t (Ioo_subset_Icc_self ht))

private lemma intervalIntegrable_of_memLp_Ioo {a b : ℝ} (hab : a < b) {f : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
    ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr
      (integrableOn_of_memLp_two (volume_Ioo_ne_top a b) hf))

private lemma sq_integral_mul_le_of_memLp {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  have hlinner : inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ((hf.coeFn_toLp.and hg.coeFn_toLp).mono fun x ⟨h1, h2⟩ ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
  have hnorm : ∀ (h : α → ℝ) (hh : MemLp h 2 μ), ‖hh.toLp h‖ ^ 2 = ∫ x, (h x) ^ 2 ∂μ :=
    fun h hh ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (hh.coeFn_toLp.mono fun x hx ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, hx, sq])
  calc (∫ x, f x * g x ∂μ) ^ 2 = |inner ℝ (hf.toLp f) (hg.toLp g)| ^ 2 := by rw [hlinner, sq_abs]
    _ ≤ (‖hf.toLp f‖ * ‖hg.toLp g‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ = (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by rw [mul_pow, hnorm f hf, hnorm g hg]

private lemma continuousOn_of_ftc [NormedSpace ℝ E] {a b : ℝ} (hab : a < b) {u u' : ℝ → E}
    (hu' : IntervalIntegrable u' volume a b)
    (hftc : ∀ t ∈ Icc a b, u t - u a = ∫ s in a..t, u' s) : ContinuousOn u (Icc a b) := by
  have hcont : ContinuousOn (fun t ↦ u a + ∫ s in a..t, u' s) (Icc a b) :=
    continuousOn_const.add fun t ht ↦ by
      have hprim := intervalIntegral.continuousOn_primitive_interval' hu'
        (by rw [uIcc_of_le hab.le]; exact left_mem_Icc.mpr hab.le)
      rw [uIcc_of_le hab.le] at hprim; exact hprim t ht
  exact hcont.congr fun t ht ↦ by dsimp only; rw [← hftc t ht]; abel

private lemma ftc_sub_eq_intervalIntegral [NormedSpace ℝ E] {a b s t : ℝ} (hab : a < b)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {u u' : ℝ → E}
    (hu' : IntervalIntegrable u' volume a b)
    (hftc : ∀ r ∈ Icc a b, u r - u a = ∫ y in a..r, u' y) :
    u t - u s = ∫ r in s..t, u' r := by
  have h_as : IntervalIntegrable u' volume a s :=
    hu'.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab.le]))
  have h_st : IntervalIntegrable u' volume s t :=
    hu'.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le hab.le]) (by rwa [uIcc_of_le hab.le]))
  have hadd := intervalIntegral.integral_add_adjacent_intervals h_as h_st
  rw [← hftc s hs, ← hftc t ht] at hadd
  calc u t - u s = (u t - u a) - (u s - u a) := by abel
    _ = (u s - u a + ∫ r in s..t, u' r) - (u s - u a) := by rw [← hadd]
    _ = ∫ r in s..t, u' r := by abel

private lemma norm_intervalIntegral_sq_le_local [NormedSpace ℝ E] {s t : ℝ} (hst : s ≤ t)
    {u' : ℝ → E} (hu' : MemLp u' 2 (volume.restrict (Ioo s t))) :
    ‖∫ r in s..t, u' r‖ ^ 2 ≤ (t - s) * ∫ r in Ioo s t, ‖u' r‖ ^ 2 := by
  have hnorm_le : ‖∫ r in s..t, u' r‖ ≤ ∫ r in Ioo s t, ‖u' r‖ := by
    rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]
    exact norm_integral_le_integral_norm _
  have : IsFiniteMeasure (volume.restrict (Ioo s t)) := ⟨by simp [Real.volume_Ioo]⟩
  have hcs := sq_integral_mul_le_of_memLp (memLp_const (1 : ℝ)) hu'.norm
  have h1 : ∫ _ in Ioo s t, (1 : ℝ) ^ 2 = t - s := by
    rw [setIntegral_const, smul_eq_mul, one_pow, mul_one, volume_real_Ioo hst]
  simp only [one_mul, h1] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs

private lemma norm_intervalIntegral_sq_le [NormedSpace ℝ E] {a b s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) {u' : ℝ → E}
    (hu' : MemLp u' 2 (volume.restrict (Ioo a b))) :
    ‖∫ r in s..t, u' r‖ ^ 2 ≤ (t - s) * ∫ r in Ioo a b, ‖u' r‖ ^ 2 := by
  have hsub : Ioo s t ⊆ Ioo a b := Ioo_subset_Ioo hs.1 ht.2
  exact (norm_intervalIntegral_sq_le_local hst
    (hu'.mono_measure (Measure.restrict_mono hsub le_rfl))).trans
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set hu'.norm.integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset) (sub_nonneg.mpr hst))

/-- **One-dimensional left-endpoint Friedrichs inequality**: on `(a, b)` (`a < b`), if
`u' ∈ L²(a, b; E)`, `u t - u a = ∫ s in a..t, u' s` on `[a, b]`, and `u a = 0`, then
`∫ t in (a, b), ‖u t‖^2 ≤ ((b - a)^2 / 2) * ∫ t in (a, b), ‖u' t‖^2`. -/
theorem setIntegral_Ioo_norm_sq_le_deriv_of_left_eq_zero [NormedSpace ℝ E] {a b : ℝ} (hab : a < b)
    {u u' : ℝ → E} (hu' : MemLp u' 2 (volume.restrict (Ioo a b)))
    (hftc : ∀ t ∈ Icc a b, u t - u a = ∫ s in a..t, u' s) (ha : u a = 0) :
    ∫ t in Ioo a b, ‖u t‖ ^ 2 ≤ ((b - a) ^ 2 / 2) * ∫ t in Ioo a b, ‖u' t‖ ^ 2 := by
  have hu_sq := (memLp_Ioo_of_continuousOn_Icc
    (continuousOn_of_ftc hab (intervalIntegrable_of_memLp_Ioo hab hu') hftc)).norm.integrable_sq
  set E_int := ∫ r in Ioo a b, ‖u' r‖ ^ 2
  have hlin : IntegrableOn (fun t ↦ (t - a) * E_int) (Ioo a b) volume :=
    ((continuousOn_id.sub continuousOn_const).mul continuousOn_const).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hint_lin : ∫ t in Ioo a b, (t - a) = (b - a) ^ 2 / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
    have hsub := intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x) a (a := a) (b := b)
    rw [sub_self] at hsub; rw [hsub, integral_id]; ring
  calc ∫ t in Ioo a b, ‖u t‖ ^ 2
      ≤ ∫ t in Ioo a b, (t - a) * E_int := setIntegral_mono_on hu_sq hlin measurableSet_Ioo
        fun t ht ↦ by
          have h1 := hftc t (Ioo_subset_Icc_self ht); rw [ha, sub_zero] at h1; rw [h1]
          exact norm_intervalIntegral_sq_le (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self ht)
            ht.1.le hu'
    _ = ((b - a) ^ 2 / 2) * E_int := by rw [integral_mul_const, hint_lin]

/-- **One-dimensional right-endpoint Friedrichs inequality**: on `(a, b)` (`a < b`), if
`u' ∈ L²(a, b; E)`, `u t - u a = ∫ s in a..t, u' s` on `[a, b]`, and `u b = 0`, then
`∫ t in (a, b), ‖u t‖^2 ≤ ((b - a)^2 / 2) * ∫ t in (a, b), ‖u' t‖^2`. -/
theorem setIntegral_Ioo_norm_sq_le_deriv_of_right_eq_zero [NormedSpace ℝ E] {a b : ℝ} (hab : a < b)
    {u u' : ℝ → E} (hu' : MemLp u' 2 (volume.restrict (Ioo a b)))
    (hftc : ∀ t ∈ Icc a b, u t - u a = ∫ s in a..t, u' s) (hb : u b = 0) :
    ∫ t in Ioo a b, ‖u t‖ ^ 2 ≤ ((b - a) ^ 2 / 2) * ∫ t in Ioo a b, ‖u' t‖ ^ 2 := by
  have hu'_int := intervalIntegrable_of_memLp_Ioo hab hu'
  have hu_sq := (memLp_Ioo_of_continuousOn_Icc
    (continuousOn_of_ftc hab hu'_int hftc)).norm.integrable_sq
  set E_int := ∫ r in Ioo a b, ‖u' r‖ ^ 2
  have hlin : IntegrableOn (fun t ↦ (b - t) * E_int) (Ioo a b) volume :=
    ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hint_lin : ∫ t in Ioo a b, (b - t) = (b - a) ^ 2 / 2 := by
    have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume a b := continuous_id.intervalIntegrable a b
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_sub intervalIntegrable_const hid,
      intervalIntegral.integral_const, smul_eq_mul, integral_id]; ring
  calc ∫ t in Ioo a b, ‖u t‖ ^ 2
      ≤ ∫ t in Ioo a b, (b - t) * E_int := setIntegral_mono_on hu_sq hlin measurableSet_Ioo
        fun t ht ↦ by
          have hdiff := ftc_sub_eq_intervalIntegral hab (Ioo_subset_Icc_self ht)
            (right_mem_Icc.mpr hab.le) hu'_int hftc
          rw [hb, zero_sub] at hdiff
          rw [← neg_neg (u t), norm_neg, hdiff]
          exact norm_intervalIntegral_sq_le (Ioo_subset_Icc_self ht)
            (right_mem_Icc.mpr hab.le) ht.2.le hu'
    _ = ((b - a) ^ 2 / 2) * E_int := by rw [integral_mul_const, hint_lin]

end L2Helpers

section HilbertVariance

variable {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma setIntegral_inner_sub_setAverage {μ : Measure α} {s : Set α}
    (hμ : μ s ≠ ∞) {u : α → H} (hu : IntegrableOn u s μ) (w : H) :
    ∫ x in s, inner ℝ (u x - ⨍ y in s, u y ∂μ) w ∂μ = 0 := by
  have hsub : IntegrableOn (fun x ↦ u x - ⨍ y in s, u y ∂μ) s μ :=
    hu.sub (integrableOn_const hμ)
  have hswap : ∫ x in s, inner ℝ (u x - ⨍ y in s, u y ∂μ) w ∂μ =
      ∫ x in s, innerSL ℝ w (u x - ⨍ y in s, u y ∂μ) ∂μ :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [innerSL_apply_apply, real_inner_comm])
  rw [hswap, (innerSL ℝ w).integral_comp_comm hsub, integral_sub hu (integrableOn_const hμ),
    setIntegral_const, measure_smul_setAverage u hμ, sub_self, map_zero]

/-- **Hilbert-space variance identity** (Pythagorean decomposition around the set average):
for any `u ∈ L²(s, μ; H)` on a set `s` of finite measure and any `c : H`,
`∫ x in s, ‖u x - c‖^2 = ∫ x in s, ‖u x - ⨍ y in s, u y‖^2 + μ.real s * ‖⨍ y in s, u y - c‖^2`. -/
theorem setIntegral_norm_sub_sq_eq_add {μ : Measure α} {s : Set α}
    (hμ : μ s ≠ ∞) {u : α → H} (hu : MemLp u 2 (μ.restrict s)) (c : H) :
    ∫ x in s, ‖u x - c‖ ^ 2 ∂μ =
      ∫ x in s, ‖u x - ⨍ y in s, u y ∂μ‖ ^ 2 ∂μ +
        μ.real s * ‖⨍ y in s, u y ∂μ - c‖ ^ 2 := by
  set m := ⨍ y in s, u y ∂μ
  have hu1 := integrableOn_of_memLp_two hμ hu
  have h1 : IntegrableOn (fun x ↦ ‖u x - m‖ ^ 2) s μ := (memLp_sub_const hμ hu m).norm.integrable_sq
  have hsub : IntegrableOn (fun x ↦ u x - m) s μ := hu1.sub (integrableOn_const hμ)
  have h2 : IntegrableOn (fun x ↦ 2 * inner ℝ (u x - m) (m - c)) s μ :=
    (((innerSL ℝ (m - c)).integrable_comp hsub).congr
      (ae_of_all _ fun x ↦ by dsimp only; rw [innerSL_apply_apply, real_inner_comm])).const_mul 2
  have h12 : IntegrableOn (fun x ↦ ‖u x - m‖ ^ 2 + 2 * inner ℝ (u x - m) (m - c)) s μ := h1.add h2
  calc ∫ x in s, ‖u x - c‖ ^ 2 ∂μ
      = ∫ x in s, (‖u x - m‖ ^ 2 + 2 * inner ℝ (u x - m) (m - c) + ‖m - c‖ ^ 2) ∂μ :=
        integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [show u x - c = (u x - m) + (m - c) by abel, norm_add_sq_real])
    _ = (∫ x in s, ‖u x - m‖ ^ 2 ∂μ + ∫ x in s, 2 * inner ℝ (u x - m) (m - c) ∂μ) +
          ∫ x in s, ‖m - c‖ ^ 2 ∂μ := by
        rw [integral_add h12 (integrableOn_const hμ), integral_add h1 h2]
    _ = ∫ x in s, ‖u x - m‖ ^ 2 ∂μ + μ.real s * ‖m - c‖ ^ 2 := by
        rw [integral_const_mul, setIntegral_inner_sub_setAverage hμ hu1 (m - c),
          mul_zero, add_zero, setIntegral_const, smul_eq_mul]

/-- **Mean optimality in `L²`**: the set average `⨍ y in s, u y ∂μ` minimizes
`c ↦ ∫ x in s, ‖u x - c‖^2 ∂μ` over all `c : H`. -/
theorem setIntegral_norm_sub_setAverage_sq_le {μ : Measure α} {s : Set α}
    (hμ : μ s ≠ ∞) {u : α → H} (hu : MemLp u 2 (μ.restrict s)) (c : H) :
    ∫ x in s, ‖u x - ⨍ y in s, u y ∂μ‖ ^ 2 ∂μ ≤ ∫ x in s, ‖u x - c‖ ^ 2 ∂μ := by
  rw [setIntegral_norm_sub_sq_eq_add hμ hu c]
  exact le_add_of_nonneg_right (mul_nonneg measureReal_nonneg (sq_nonneg _))

private lemma integrableOn_inner_norm_sub_sq {μ : Measure α} {s : Set α}
    (hμ : μ s ≠ ∞) {u : α → H} (hu : MemLp u 2 (μ.restrict s)) :
    IntegrableOn (fun x ↦ ∫ y in s, ‖u x - u y‖ ^ 2 ∂μ) s μ := by
  set m := ⨍ y in s, u y ∂μ
  refine ((integrableOn_const (C := ∫ y in s, ‖u y - m‖ ^ 2 ∂μ) hμ).add
    ((memLp_sub_const hμ hu m).norm.integrable_sq.const_mul (μ.real s))).congr
    (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  have hrev : ∫ y in s, ‖u x - u y‖ ^ 2 ∂μ = ∫ y in s, ‖u y - u x‖ ^ 2 ∂μ :=
    integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [norm_sub_rev])
  rw [hrev, setIntegral_norm_sub_sq_eq_add hμ hu (u x), norm_sub_rev m (u x)]

/-- **Double-integral variance identity**: on a set `s` of finite measure,
`∫ x in s, ∫ y in s, ‖u x - u y‖^2 = 2 * μ.real s * ∫ x in s, ‖u x - ⨍ y in s, u y‖^2`. -/
theorem setIntegral_setIntegral_norm_sub_sq {μ : Measure α} {s : Set α}
    (hμ : μ s ≠ ∞) {u : α → H} (hu : MemLp u 2 (μ.restrict s)) :
    ∫ x in s, ∫ y in s, ‖u x - u y‖ ^ 2 ∂μ ∂μ =
      2 * μ.real s * ∫ x in s, ‖u x - ⨍ y in s, u y ∂μ‖ ^ 2 ∂μ := by
  set m := ⨍ y in s, u y ∂μ
  calc ∫ x in s, ∫ y in s, ‖u x - u y‖ ^ 2 ∂μ ∂μ
      = ∫ x in s, (∫ y in s, ‖u y - m‖ ^ 2 ∂μ + μ.real s * ‖u x - m‖ ^ 2) ∂μ :=
        integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only
          have hrev : ∫ y in s, ‖u x - u y‖ ^ 2 ∂μ = ∫ y in s, ‖u y - u x‖ ^ 2 ∂μ :=
            integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [norm_sub_rev])
          rw [hrev, setIntegral_norm_sub_sq_eq_add hμ hu (u x), norm_sub_rev m (u x)])
    _ = μ.real s * ∫ y in s, ‖u y - m‖ ^ 2 ∂μ + μ.real s * ∫ x in s, ‖u x - m‖ ^ 2 ∂μ := by
        rw [integral_add (integrableOn_const hμ)
            ((memLp_sub_const hμ hu m).norm.integrable_sq.const_mul _),
          setIntegral_const, smul_eq_mul, integral_const_mul]
    _ = 2 * μ.real s * ∫ x in s, ‖u x - m‖ ^ 2 ∂μ := by ring

/-- **One-dimensional `H^{1/2}` Poincaré–Wirtinger inequality**: on `(a, b)` (`a < b`), for every
`u ∈ L²(a, b; H)`, the `L²` variance is bounded by `(b - a) / 2` times the `H^{1/2}` seminorm
squared. -/
theorem setIntegral_Ioo_norm_sub_setAverage_sq_le_slobodeckij {a b : ℝ} (hab : a < b)
    {u : ℝ → H} (hu : MemLp u 2 (volume.restrict (Ioo a b))) :
    ENNReal.ofReal (∫ t in Ioo a b, ‖u t - ⨍ s in Ioo a b, u s‖ ^ 2) ≤
      ENNReal.ofReal ((b - a) / 2) *
        ∫⁻ t in Ioo a b, ∫⁻ s in Ioo a b,
          ‖u t - u s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hvar := setIntegral_setIntegral_norm_sub_sq (volume_Ioo_ne_top a b) hu
  rw [volume_real_Ioo hab.le] at hvar
  have hdouble : ENNReal.ofReal (2 * (b - a) * ∫ t in Ioo a b, ‖u t - ⨍ s in Ioo a b, u s‖ ^ 2) =
      ∫⁻ t in Ioo a b, ∫⁻ s in Ioo a b, ‖u t - u s‖ₑ ^ 2 := by
    rw [← hvar, ofReal_integral_eq_lintegral_ofReal
      (integrableOn_inner_norm_sub_sq (volume_Ioo_ne_top a b) hu)
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    have hinner : IntegrableOn (fun s ↦ ‖u t - u s‖ ^ 2) (Ioo a b) volume :=
      (memLp_sub_const (volume_Ioo_ne_top a b) hu (u t)).norm.integrable_sq.congr
        (ae_of_all _ fun s ↦ by dsimp only; rw [norm_sub_rev])
    rw [ofReal_integral_eq_lintegral_ofReal hinner (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun s ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hbound : ∫⁻ t in Ioo a b, ∫⁻ s in Ioo a b, ‖u t - u s‖ₑ ^ 2 ≤
      ENNReal.ofReal ((b - a) ^ 2) * ∫⁻ t in Ioo a b, ∫⁻ s in Ioo a b,
        ‖u t - u s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun t ht ↦ ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hne : ∀ᵐ s ∂volume.restrict (Ioo a b), s ≠ t := by
      rw [ae_iff]; exact measure_mono_null (fun s hs ↦ by simpa using hs)
        (Measure.restrict_le_self.absolutelyContinuous (measure_singleton t))
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).and hne |>.mono
      fun s ⟨hs, hst⟩ ↦ ?_)
    have hts_pos : 0 < (t - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hst.symm)
    have hts_le : (t - s) ^ 2 ≤ (b - a) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (t - s))
        (abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩) 2
    calc ‖u t - u s‖ₑ ^ 2
        = ENNReal.ofReal ((t - s) ^ 2) * (‖u t - u s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) := by
          rw [mul_comm, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hts_pos).ne'
            ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal ((b - a) ^ 2) * (‖u t - u s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) := by
          gcongr
  rw [ENNReal.ofReal_mul (by positivity)] at hdouble
  have hle := hdouble.trans_le hbound
  rw [show ENNReal.ofReal ((b - a) ^ 2) =
      ENNReal.ofReal (2 * (b - a)) * ENNReal.ofReal ((b - a) / 2) by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring, mul_assoc] at hle
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top).mp hle

/-- **One-dimensional `H¹` Poincaré–Wirtinger inequality** for Hilbert-valued functions:
on `(a, b)` (`a < b`), if `u' ∈ L²(a, b; H)` and `u t - u a = ∫ s in a..t, u' s` on `[a, b]`,
then `∫ t in (a, b), ‖u t - ⨍ s in (a, b), u s‖^2 ≤ ((b - a)^2 / 2) * ∫ t in (a, b), ‖u' t‖^2`. -/
theorem setIntegral_Ioo_norm_sub_setAverage_sq_le_deriv {a b : ℝ} (hab : a < b)
    {u u' : ℝ → H} (hu' : MemLp u' 2 (volume.restrict (Ioo a b)))
    (hftc : ∀ t ∈ Icc a b, u t - u a = ∫ s in a..t, u' s) :
    ∫ t in Ioo a b, ‖u t - ⨍ s in Ioo a b, u s‖ ^ 2 ≤
      ((b - a) ^ 2 / 2) * ∫ t in Ioo a b, ‖u' t‖ ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hu'_int := intervalIntegrable_of_memLp_Ioo hab hu'
  have hu_mem := memLp_Ioo_of_continuousOn_Icc (continuousOn_of_ftc hab hu'_int hftc)
  have hvar := setIntegral_setIntegral_norm_sub_sq (volume_Ioo_ne_top a b) hu_mem
  rw [volume_real_Ioo hab.le] at hvar
  set E := ∫ r in Ioo a b, ‖u' r‖ ^ 2
  have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ sq_nonneg _
  have hpt : ∀ t ∈ Ioo a b, ∀ s ∈ Ioo a b, ‖u t - u s‖ ^ 2 ≤ (b - a) * E := fun t ht s hs ↦ by
    have ht_cc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hs_cc : s ∈ Icc a b := Ioo_subset_Icc_self hs
    have hdiff := ftc_sub_eq_intervalIntegral hab hs_cc ht_cc hu'_int hftc
    rcases le_total s t with hst | hts
    · rw [hdiff]
      exact (norm_intervalIntegral_sq_le hs_cc ht_cc hst hu').trans
        (mul_le_mul_of_nonneg_right (by linarith [ht.2, hs.1]) hE_nn)
    · rw [norm_sub_rev, show u s - u t = -(u t - u s) by abel, norm_neg, hdiff,
        intervalIntegral.integral_symm, norm_neg]
      exact (norm_intervalIntegral_sq_le ht_cc hs_cc hts hu').trans
        (mul_le_mul_of_nonneg_right (by linarith [hs.2, ht.1]) hE_nn)
  have houter_le : ∫ t in Ioo a b, ∫ s in Ioo a b, ‖u t - u s‖ ^ 2 ≤ (b - a) ^ 3 * E := by
    have hinner_le : ∀ t ∈ Ioo a b, ∫ s in Ioo a b, ‖u t - u s‖ ^ 2 ≤ (b - a) ^ 2 * E :=
      fun t ht ↦ by
        have hint_s : IntegrableOn (fun s ↦ ‖u t - u s‖ ^ 2) (Ioo a b) volume :=
          (memLp_sub_const (volume_Ioo_ne_top a b) hu_mem (u t)).norm.integrable_sq.congr
            (ae_of_all _ fun s ↦ by dsimp only; rw [norm_sub_rev])
        exact (setIntegral_mono_on hint_s (integrableOn_const (volume_Ioo_ne_top a b))
          measurableSet_Ioo (hpt t ht)).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, volume_real_Ioo hab.le]; ring)
    exact (setIntegral_mono_on (integrableOn_inner_norm_sub_sq (volume_Ioo_ne_top a b) hu_mem)
      (integrableOn_const (volume_Ioo_ne_top a b)) measurableSet_Ioo hinner_le).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, volume_real_Ioo hab.le]; ring)
  rw [hvar] at houter_le; nlinarith

end HilbertVariance

/-! ### 2. Product-Prism Orthogonal Decomposition and Parabolic Poincaré Inequalities -/

section ProductPrism

variable {T X H : Type*} [MeasurableSpace T] [MeasurableSpace X]

private lemma memLp_prod_slice_ae [NormedAddCommGroup H] {μ_t : Measure T} {μ_x : Measure X}
    [SFinite μ_t] [SFinite μ_x] {K_t : Set T} {K_x : Set X}
    (hKt_top : μ_t K_t ≠ ∞) (hKx_top : μ_x K_x ≠ ∞)
    {v : T × X → H} (hv : MemLp v 2 ((μ_t.prod μ_x).restrict (K_t ×ˢ K_x))) :
    ∀ᵐ t ∂μ_t.restrict K_t, MemLp (fun x ↦ v (t, x)) 2 (μ_x.restrict K_x) := by
  have hprod_top : (μ_t.prod μ_x) (K_t ×ˢ K_x) ≠ ∞ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hKt_top hKx_top
  have hv1 : Integrable v ((μ_t.restrict K_t).prod (μ_x.restrict K_x)) := by
    rw [Measure.prod_restrict]; exact integrableOn_of_memLp_two hprod_top hv
  have hsq : Integrable (fun p : T × X ↦ ‖v p‖ ^ 2) ((μ_t.restrict K_t).prod (μ_x.restrict K_x)) :=
    by rw [Measure.prod_restrict]; exact hv.norm.integrable_sq
  filter_upwards [hv1.prod_right_ae, hsq.prod_right_ae] with t hv_t hsq_t
  exact memLp_two_of_integrable_norm_sq hv_t.aestronglyMeasurable hsq_t

private lemma setAverage_prod_eq_iterated [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ_t : Measure T} {μ_x : Measure X} [SFinite μ_t] [SFinite μ_x] {K_t : Set T} {K_x : Set X}
    {v : T × X → H} (hv : IntegrableOn v (K_t ×ˢ K_x) (μ_t.prod μ_x)) :
    ⨍ q in K_t ×ˢ K_x, v q ∂(μ_t.prod μ_x) =
      ⨍ t in K_t, (⨍ x in K_x, v (t, x) ∂μ_x) ∂μ_t := by
  have hprod_real : (μ_t.prod μ_x).real (K_t ×ˢ K_x) = μ_t.real K_t * μ_x.real K_x := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, measureReal_def, measureReal_def]
  have hv' : Integrable v ((μ_t.restrict K_t).prod (μ_x.restrict K_x)) := by
    rwa [Measure.prod_restrict]
  rw [setAverage_eq, hprod_real, mul_inv, mul_smul,
    show ∫ q in K_t ×ˢ K_x, v q ∂(μ_t.prod μ_x) =
      ∫ q, v q ∂((μ_t.restrict K_t).prod (μ_x.restrict K_x)) by rw [Measure.prod_restrict],
    integral_prod v hv', setAverage_eq, ← integral_smul]
  congr 1; exact integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; rw [setAverage_eq])

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma integrable_spatialVariance_of_memLp_prod {μ_t : Measure T} {μ_x : Measure X}
    [SFinite μ_t] [SFinite μ_x] {K_t : Set T} {K_x : Set X}
    (hKt_top : μ_t K_t ≠ ∞) (hKx_top : μ_x K_x ≠ ∞)
    {v : T × X → H} (hv : MemLp v 2 ((μ_t.prod μ_x).restrict (K_t ×ˢ K_x))) (c : H) :
    Integrable (fun t ↦ ∫ x in K_x, ‖v (t, x) - ⨍ y in K_x, v (t, y) ∂μ_x‖ ^ 2 ∂μ_x)
        (μ_t.restrict K_t) ∧
      Integrable (fun t ↦ μ_x.real K_x * ‖⨍ y in K_x, v (t, y) ∂μ_x - c‖ ^ 2)
        (μ_t.restrict K_t) := by
  have hprod_top : (μ_t.prod μ_x) (K_t ×ˢ K_x) ≠ ∞ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hKt_top hKx_top
  have hsub_sq : Integrable (fun p : T × X ↦ ‖v p - c‖ ^ 2)
      ((μ_t.restrict K_t).prod (μ_x.restrict K_x)) := by
    rw [Measure.prod_restrict]; exact (memLp_sub_const hprod_top hv c).norm.integrable_sq
  have hslice := memLp_prod_slice_ae hKt_top hKx_top hv
  have hv_int' : Integrable v ((μ_t.restrict K_t).prod (μ_x.restrict K_x)) := by
    rw [Measure.prod_restrict]; exact integrableOn_of_memLp_two hprod_top hv
  have hmx_ae : AEStronglyMeasurable (fun t ↦ ⨍ y in K_x, v (t, y) ∂μ_x) (μ_t.restrict K_t) :=
    ((hv_int'.integral_prod_left.aestronglyMeasurable).const_smul (μ_x.real K_x)⁻¹).congr
      (ae_of_all _ fun t ↦ by simp [setAverage_eq])
  have hterm2 : Integrable
      (fun t ↦ μ_x.real K_x * ‖⨍ y in K_x, v (t, y) ∂μ_x - c‖ ^ 2) (μ_t.restrict K_t) := by
    refine hsub_sq.integral_prod_left.mono'
      (((hmx_ae.sub aestronglyMeasurable_const).norm.pow 2).const_mul _) ?_
    filter_upwards [hslice] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (sq_nonneg _)),
      setIntegral_norm_sub_sq_eq_add hKx_top ht c]
    exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)
  refine ⟨(hsub_sq.integral_prod_left.sub hterm2).congr ?_, hterm2⟩
  filter_upwards [hslice] with t ht
  dsimp only [Pi.sub_apply]; rw [setIntegral_norm_sub_sq_eq_add hKx_top ht c, add_sub_cancel_right]

private lemma memLp_spatialAverage_of_memLp_prod {μ_t : Measure T} {μ_x : Measure X}
    [SFinite μ_t] [SFinite μ_x] {K_t : Set T} {K_x : Set X}
    (hKt_top : μ_t K_t ≠ ∞) (hKx₀ : μ_x K_x ≠ 0) (hKx_top : μ_x K_x ≠ ∞)
    {v : T × X → H} (hv : MemLp v 2 ((μ_t.prod μ_x).restrict (K_t ×ˢ K_x))) :
    MemLp (fun t ↦ ⨍ y in K_x, v (t, y) ∂μ_x) 2 (μ_t.restrict K_t) := by
  have hprod_top : (μ_t.prod μ_x) (K_t ×ˢ K_x) ≠ ∞ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hKt_top hKx_top
  have hv1 : Integrable v ((μ_t.restrict K_t).prod (μ_x.restrict K_x)) := by
    rw [Measure.prod_restrict]; exact integrableOn_of_memLp_two hprod_top hv
  have hmeas : AEStronglyMeasurable (fun t ↦ ⨍ y in K_x, v (t, y) ∂μ_x) (μ_t.restrict K_t) :=
    ((hv1.integral_prod_left.aestronglyMeasurable).const_smul (μ_x.real K_x)⁻¹).congr
      (ae_of_all _ fun t ↦ by simp [setAverage_eq])
  have hsq : Integrable (fun p : T × X ↦ ‖v p‖ ^ 2) ((μ_t.restrict K_t).prod (μ_x.restrict K_x)) :=
    by rw [Measure.prod_restrict]; exact hv.norm.integrable_sq
  refine memLp_two_of_integrable_norm_sq hmeas
    ((hsq.integral_prod_left.const_mul (μ_x.real K_x)⁻¹).mono' (hmeas.norm.pow 2) ?_)
  filter_upwards [memLp_prod_slice_ae hKt_top hKx_top hv] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hvar := setIntegral_norm_sub_sq_eq_add hKx_top ht (0 : H); simp only [sub_zero] at hvar
  exact (le_inv_mul_iff₀ (ENNReal.toReal_pos hKx₀ hKx_top)).mpr
    (by rw [hvar]; exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _))

/-- **Product-prism orthogonal decomposition** (exact Fubini Pythagorean identity):
on `K_t × K_x` with finite measures, the total variance decomposes orthogonally into
the time-integrated spatial variance plus `μ_x.real K_x` times the temporal variance of the
spatial mean. -/
theorem setIntegral_prod_norm_sub_setAverage_sq {μ_t : Measure T} {μ_x : Measure X}
    [SFinite μ_t] [SFinite μ_x] {K_t : Set T} {K_x : Set X}
    (hKt_top : μ_t K_t ≠ ∞) (hKx_top : μ_x K_x ≠ ∞)
    {v : T × X → H} (hv : MemLp v 2 ((μ_t.prod μ_x).restrict (K_t ×ˢ K_x))) :
    ∫ p in K_t ×ˢ K_x, ‖v p - ⨍ q in K_t ×ˢ K_x, v q ∂(μ_t.prod μ_x)‖ ^ 2 ∂(μ_t.prod μ_x) =
      ∫ t in K_t, (∫ x in K_x, ‖v (t, x) - ⨍ y in K_x, v (t, y) ∂μ_x‖ ^ 2 ∂μ_x) ∂μ_t +
        μ_x.real K_x * ∫ t in K_t,
          ‖⨍ y in K_x, v (t, y) ∂μ_x -
            ⨍ s in K_t, (⨍ y in K_x, v (s, y) ∂μ_x) ∂μ_t‖ ^ 2 ∂μ_t := by
  have hprod_top : (μ_t.prod μ_x) (K_t ×ˢ K_x) ≠ ∞ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hKt_top hKx_top
  set c := ⨍ q in K_t ×ˢ K_x, v q ∂(μ_t.prod μ_x)
  have hc_eq : c = ⨍ s in K_t, (⨍ y in K_x, v (s, y) ∂μ_x) ∂μ_t :=
    setAverage_prod_eq_iterated (integrableOn_of_memLp_two hprod_top hv)
  have hsub_sq : Integrable (fun p : T × X ↦ ‖v p - c‖ ^ 2)
      ((μ_t.restrict K_t).prod (μ_x.restrict K_x)) := by
    rw [Measure.prod_restrict]; exact (memLp_sub_const hprod_top hv c).norm.integrable_sq
  obtain ⟨ht1, ht2⟩ := integrable_spatialVariance_of_memLp_prod hKt_top hKx_top hv c
  rw [show ∫ p in K_t ×ˢ K_x, ‖v p - c‖ ^ 2 ∂(μ_t.prod μ_x) =
      ∫ p, ‖v p - c‖ ^ 2 ∂((μ_t.restrict K_t).prod (μ_x.restrict K_x)) by
    rw [Measure.prod_restrict], integral_prod _ hsub_sq, ← hc_eq]
  calc ∫ t in K_t, (∫ x in K_x, ‖v (t, x) - c‖ ^ 2 ∂μ_x) ∂μ_t
      = ∫ t in K_t, ((∫ x in K_x, ‖v (t, x) - ⨍ y in K_x, v (t, y) ∂μ_x‖ ^ 2 ∂μ_x) +
          μ_x.real K_x * ‖⨍ y in K_x, v (t, y) ∂μ_x - c‖ ^ 2) ∂μ_t :=
        integral_congr_ae ((memLp_prod_slice_ae hKt_top hKx_top hv).mono fun t ht ↦
          setIntegral_norm_sub_sq_eq_add hKx_top ht c)
    _ = ∫ t in K_t, (∫ x in K_x, ‖v (t, x) - ⨍ y in K_x, v (t, y) ∂μ_x‖ ^ 2 ∂μ_x) ∂μ_t +
          μ_x.real K_x * ∫ t in K_t, ‖⨍ y in K_x, v (t, y) ∂μ_x - c‖ ^ 2 ∂μ_t := by
        rw [integral_add ht1 ht2, integral_const_mul]

/-- **Anisotropic `L²`-Poincaré inequality** on a product prism `K_t × K_x`. -/
theorem setIntegral_prod_norm_sub_setAverage_sq_le_anisotropic {μ_t : Measure T} {μ_x : Measure X}
    [SFinite μ_t] [SFinite μ_x] {K_t : Set T} {K_x : Set X}
    (hKt_top : μ_t K_t ≠ ∞) (hKx_top : μ_x K_x ≠ ∞)
    {v : T × X → H} (hv : MemLp v 2 ((μ_t.prod μ_x).restrict (K_t ×ˢ K_x)))
    {E_x : T → ℝ} {C_x C_t E_t : ℝ} (hEx_int : IntegrableOn E_x K_t μ_t)
    (hspatial : ∀ᵐ t ∂μ_t.restrict K_t,
      ∫ x in K_x, ‖v (t, x) - ⨍ y in K_x, v (t, y) ∂μ_x‖ ^ 2 ∂μ_x ≤ C_x * E_x t)
    (htemporal : ∫ t in K_t,
      ‖⨍ y in K_x, v (t, y) ∂μ_x - ⨍ s in K_t, (⨍ y in K_x, v (s, y) ∂μ_x) ∂μ_t‖ ^ 2 ∂μ_t ≤
      C_t * E_t) :
    ∫ p in K_t ×ˢ K_x, ‖v p - ⨍ q in K_t ×ˢ K_x, v q ∂(μ_t.prod μ_x)‖ ^ 2 ∂(μ_t.prod μ_x) ≤
      C_x * ∫ t in K_t, E_x t ∂μ_t + μ_x.real K_x * (C_t * E_t) := by
  rw [setIntegral_prod_norm_sub_setAverage_sq hKt_top hKx_top hv]
  exact add_le_add
    ((integral_mono_ae (integrable_spatialVariance_of_memLp_prod hKt_top hKx_top hv 0).1
      (hEx_int.const_mul C_x) hspatial).trans_eq (integral_const_mul C_x _))
    (mul_le_mul_of_nonneg_left htemporal measureReal_nonneg)

/-- **Weighted-test mean comparison**: for any weight `ψ ∈ L²(K_x, μ_x)` with `∫_{K_x} ψ = 1`
and any `w ∈ L²(K_x, μ_x; H)`,
`‖⨍_{K_x} w - ∫_{K_x} ψ • w‖^2 ≤ (∫_{K_x} ψ^2) * ∫_{K_x} ‖w - ⨍_{K_x} w‖^2`. -/
theorem norm_setAverage_sub_weighted_integral_sq_le {μ_x : Measure X} {K_x : Set X}
    (hKx_top : μ_x K_x ≠ ∞) {ψ : X → ℝ} (hψ : MemLp ψ 2 (μ_x.restrict K_x))
    (hψ_int : ∫ x in K_x, ψ x ∂μ_x = 1) {w : X → H} (hw : MemLp w 2 (μ_x.restrict K_x)) :
    ‖⨍ x in K_x, w x ∂μ_x - ∫ x in K_x, ψ x • w x ∂μ_x‖ ^ 2 ≤
      (∫ x in K_x, (ψ x) ^ 2 ∂μ_x) * ∫ x in K_x, ‖w x - ⨍ y in K_x, w y ∂μ_x‖ ^ 2 ∂μ_x := by
  set m := ⨍ y in K_x, w y ∂μ_x
  have hdiff : m - ∫ x in K_x, ψ x • w x ∂μ_x = ∫ x in K_x, ψ x • (m - w x) ∂μ_x := by
    calc m - ∫ x in K_x, ψ x • w x ∂μ_x
        = (∫ x in K_x, ψ x • m ∂μ_x) - ∫ x in K_x, ψ x • w x ∂μ_x := by
          rw [integral_smul_const, hψ_int, one_smul]
      _ = ∫ x in K_x, ψ x • (m - w x) ∂μ_x := by
          rw [← integral_sub ((integrableOn_of_memLp_two hKx_top hψ).smul_const m)
            (integrable_smul_of_memLp hψ hw)]
          exact integral_congr_ae (ae_of_all _ fun x ↦ (smul_sub _ _ _).symm)
  have hnorm_le : ‖m - ∫ x in K_x, ψ x • w x ∂μ_x‖ ≤ ∫ x in K_x, ‖ψ x‖ * ‖w x - m‖ ∂μ_x := by
    rw [hdiff]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [norm_smul, norm_sub_rev]))
  have hcs := sq_integral_mul_le_of_memLp hψ.norm (memLp_sub_const hKx_top hw m).norm
  simp only [Real.norm_eq_abs, sq_abs] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs

/-- **Weighted-test parabolic Poincaré inequality** (general measure-space form):
for a weight `ψ ∈ L²(K_x, μ_x)` with `∫_{K_x} ψ = 1`, the space-time variance of `v` is bounded
by the time-integrated spatial variance plus `2 μ_x.real K_x` times the temporal variance of the
spatially tested trace `t ↦ ∫_{K_x} ψ(x) • v(t, x) dx`. -/
theorem setIntegral_prod_norm_sub_setAverage_sq_le_weighted {μ_t : Measure T} {μ_x : Measure X}
    [SFinite μ_t] [SFinite μ_x] {K_t : Set T} {K_x : Set X}
    (hKt_top : μ_t K_t ≠ ∞) (hKx₀ : μ_x K_x ≠ 0) (hKx_top : μ_x K_x ≠ ∞)
    {ψ : X → ℝ} (hψ : MemLp ψ 2 (μ_x.restrict K_x)) (hψ_int : ∫ x in K_x, ψ x ∂μ_x = 1)
    {v : T × X → H} (hv : MemLp v 2 ((μ_t.prod μ_x).restrict (K_t ×ˢ K_x))) :
    ∫ p in K_t ×ˢ K_x, ‖v p - ⨍ q in K_t ×ˢ K_x, v q ∂(μ_t.prod μ_x)‖ ^ 2 ∂(μ_t.prod μ_x) ≤
      (1 + 2 * μ_x.real K_x * ∫ x in K_x, (ψ x) ^ 2 ∂μ_x) *
        ∫ t in K_t, (∫ x in K_x, ‖v (t, x) - ⨍ y in K_x, v (t, y) ∂μ_x‖ ^ 2 ∂μ_x) ∂μ_t +
      2 * μ_x.real K_x *
        ∫ t in K_t, ‖(∫ x in K_x, ψ x • v (t, x) ∂μ_x) -
          ⨍ s in K_t, (∫ x in K_x, ψ x • v (s, x) ∂μ_x) ∂μ_t‖ ^ 2 ∂μ_t := by
  set m_x : T → H := fun t ↦ ⨍ y in K_x, v (t, y) ∂μ_x
  set v_ψ : T → H := fun t ↦ ∫ x in K_x, ψ x • v (t, x) ∂μ_x
  set m_ψ : H := ⨍ s in K_t, v_ψ s ∂μ_t
  set A := ∫ t in K_t, (∫ x in K_x, ‖v (t, x) - m_x t‖ ^ 2 ∂μ_x) ∂μ_t
  have hslice := memLp_prod_slice_ae hKt_top hKx_top hv
  have hmx_mem := memLp_spatialAverage_of_memLp_prod hKt_top hKx₀ hKx_top hv
  have hvψ_mem : MemLp v_ψ 2 (μ_t.restrict K_t) := by
    have : IsFiniteMeasure (μ_t.restrict K_t) := ⟨by simpa using hKt_top.lt_top⟩
    have hv_prod : MemLp v 2 ((μ_t.restrict K_t).prod (μ_x.restrict K_x)) := by
      rwa [Measure.prod_restrict]
    have hmeas : AEStronglyMeasurable v_ψ (μ_t.restrict K_t) :=
      (integrable_smul_of_memLp (hψ.comp_snd (μ_t.restrict K_t))
        hv_prod).integral_prod_left.aestronglyMeasurable
    refine memLp_two_of_integrable_norm_sq hmeas
      ((hv_prod.norm.integrable_sq.integral_prod_left.const_mul
        (∫ x in K_x, (ψ x) ^ 2 ∂μ_x)).mono' (hmeas.norm.pow 2) ?_)
    filter_upwards [hslice] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle1 : ‖v_ψ t‖ ≤ ∫ x in K_x, ‖ψ x‖ * ‖v (t, x)‖ ∂μ_x :=
      (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (ae_of_all _ fun x ↦ norm_smul _ _))
    have hcs := sq_integral_mul_le_of_memLp hψ.norm ht.norm
    simp only [Real.norm_eq_abs, sq_abs] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) hle1 2).trans hcs
  have hdiff_sq : Integrable (fun t ↦ ‖m_x t - v_ψ t‖ ^ 2) (μ_t.restrict K_t) :=
    (hmx_mem.sub hvψ_mem).norm.integrable_sq
  have hvψ_sq : Integrable (fun t ↦ ‖v_ψ t - m_ψ‖ ^ 2) (μ_t.restrict K_t) :=
    (memLp_sub_const hKt_top hvψ_mem m_ψ).norm.integrable_sq
  have hcmp : ∫ t in K_t, ‖m_x t - v_ψ t‖ ^ 2 ∂μ_t ≤ (∫ x in K_x, (ψ x) ^ 2 ∂μ_x) * A :=
    (integral_mono_ae hdiff_sq
      ((integrable_spatialVariance_of_memLp_prod hKt_top hKx_top hv 0).1.const_mul _)
      (hslice.mono fun t ht ↦
        norm_setAverage_sub_weighted_integral_sq_le hKx_top hψ hψ_int ht)).trans_eq
      (integral_const_mul _ _)
  have htemp_le : ∫ t in K_t, ‖m_x t - ⨍ s in K_t, m_x s ∂μ_t‖ ^ 2 ∂μ_t ≤
      2 * (∫ x in K_x, (ψ x) ^ 2 ∂μ_x) * A + 2 * ∫ t in K_t, ‖v_ψ t - m_ψ‖ ^ 2 ∂μ_t := by
    calc ∫ t in K_t, ‖m_x t - ⨍ s in K_t, m_x s ∂μ_t‖ ^ 2 ∂μ_t
        ≤ ∫ t in K_t, ‖m_x t - m_ψ‖ ^ 2 ∂μ_t :=
          setIntegral_norm_sub_setAverage_sq_le hKt_top hmx_mem m_ψ
      _ ≤ ∫ t in K_t, (2 * ‖m_x t - v_ψ t‖ ^ 2 + 2 * ‖v_ψ t - m_ψ‖ ^ 2) ∂μ_t :=
          integral_mono (memLp_sub_const hKt_top hmx_mem m_ψ).norm.integrable_sq
            ((hdiff_sq.const_mul 2).add (hvψ_sq.const_mul 2)) fun t ↦
            (pow_le_pow_left₀ (norm_nonneg _)
              (norm_sub_le_norm_sub_add_norm_sub (m_x t) (v_ψ t) m_ψ) 2).trans
              (by nlinarith [sq_nonneg (‖m_x t - v_ψ t‖ - ‖v_ψ t - m_ψ‖)])
      _ = 2 * ∫ t in K_t, ‖m_x t - v_ψ t‖ ^ 2 ∂μ_t + 2 * ∫ t in K_t, ‖v_ψ t - m_ψ‖ ^ 2 ∂μ_t := by
          rw [integral_add (hdiff_sq.const_mul 2) (hvψ_sq.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * (∫ x in K_x, (ψ x) ^ 2 ∂μ_x) * A + 2 * ∫ t in K_t, ‖v_ψ t - m_ψ‖ ^ 2 ∂μ_t := by
          linarith
  rw [setIntegral_prod_norm_sub_setAverage_sq hKt_top hKx_top hv]
  have hmul := mul_le_mul_of_nonneg_left htemp_le (measureReal_nonneg (μ := μ_x) (s := K_x))
  change A + μ_x.real K_x * ∫ t in K_t, ‖m_x t - ⨍ s in K_t, m_x s ∂μ_t‖ ^ 2 ∂μ_t ≤
    (1 + 2 * μ_x.real K_x * ∫ x in K_x, (ψ x) ^ 2 ∂μ_x) * A +
      2 * μ_x.real K_x * ∫ t in K_t, ‖v_ψ t - m_ψ‖ ^ 2 ∂μ_t
  linarith

/-- **Weighted-test parabolic Poincaré inequality with FTC time derivative**: on `(a, b) × K_x`
(`a < b`), if `ψ ∈ L²(K_x, μ_x)` has unit integral and `t ↦ ∫_{K_x} ψ(x) • v(t, x) dx` has `L²`
FTC derivative `g'`, then the space-time variance is controlled by the spatial variance plus
`μ_x.real K_x * (b - a)^2 * ∫_a^b ‖g'‖^2`. -/
theorem setIntegral_prod_Ioo_norm_sub_setAverage_sq_le_weighted_deriv {μ_x : Measure X}
    [SFinite μ_x] {a b : ℝ} (hab : a < b) {K_x : Set X}
    (hKx₀ : μ_x K_x ≠ 0) (hKx_top : μ_x K_x ≠ ∞)
    {ψ : X → ℝ} (hψ : MemLp ψ 2 (μ_x.restrict K_x)) (hψ_int : ∫ x in K_x, ψ x ∂μ_x = 1)
    {v : ℝ × X → H} (hv : MemLp v 2 ((volume.prod μ_x).restrict (Ioo a b ×ˢ K_x)))
    {g' : ℝ → H} (hg' : MemLp g' 2 (volume.restrict (Ioo a b)))
    (hftc : ∀ t ∈ Icc a b,
      (∫ x in K_x, ψ x • v (t, x) ∂μ_x) - (∫ x in K_x, ψ x • v (a, x) ∂μ_x) = ∫ s in a..t, g' s) :
    ∫ p in Ioo a b ×ˢ K_x,
        ‖v p - ⨍ q in Ioo a b ×ˢ K_x, v q ∂(volume.prod μ_x)‖ ^ 2 ∂(volume.prod μ_x) ≤
      (1 + 2 * μ_x.real K_x * ∫ x in K_x, (ψ x) ^ 2 ∂μ_x) *
        (∫ t in Ioo a b, (∫ x in K_x, ‖v (t, x) - ⨍ y in K_x, v (t, y) ∂μ_x‖ ^ 2 ∂μ_x)) +
      μ_x.real K_x * (b - a) ^ 2 * ∫ t in Ioo a b, ‖g' t‖ ^ 2 := by
  have h1 := setIntegral_prod_norm_sub_setAverage_sq_le_weighted
    (volume_Ioo_ne_top a b) hKx₀ hKx_top hψ hψ_int hv
  have hmul := mul_le_mul_of_nonneg_left
    (setIntegral_Ioo_norm_sub_setAverage_sq_le_deriv hab hg' hftc)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (measureReal_nonneg (μ := μ_x) (s := K_x)))
  linarith

/-- **Fractional `H^{1/2}` parabolic Poincaré inequality** on `(a, b) × K_x`: the total `L²`
variance is bounded by the time-integrated spatial variance plus `(b - a) / 2` times the
`H^{1/2}((a, b); L²(K_x; H))` Gagliardo–Slobodeckij seminorm squared. -/
theorem setIntegral_prod_Ioo_norm_sub_setAverage_sq_le_slobodeckij {μ_x : Measure X}
    [SFinite μ_x] {a b : ℝ} (hab : a < b) {K_x : Set X}
    (hKx₀ : μ_x K_x ≠ 0) (hKx_top : μ_x K_x ≠ ∞)
    {v : ℝ × X → H} (hv : MemLp v 2 ((volume.prod μ_x).restrict (Ioo a b ×ˢ K_x))) :
    ENNReal.ofReal (∫ p in Ioo a b ×ˢ K_x,
        ‖v p - ⨍ q in Ioo a b ×ˢ K_x, v q ∂(volume.prod μ_x)‖ ^ 2 ∂(volume.prod μ_x)) ≤
      ENNReal.ofReal (∫ t in Ioo a b,
        (∫ x in K_x, ‖v (t, x) - ⨍ y in K_x, v (t, y) ∂μ_x‖ ^ 2 ∂μ_x)) +
      ENNReal.ofReal ((b - a) / 2) *
        ∫⁻ t in Ioo a b, ∫⁻ s in Ioo a b,
          (∫⁻ x in K_x, ‖v (t, x) - v (s, x)‖ₑ ^ 2 ∂μ_x) / ENNReal.ofReal ((t - s) ^ 2) := by
  have hKt_top := volume_Ioo_ne_top a b
  rw [setIntegral_prod_norm_sub_setAverage_sq hKt_top hKx_top hv,
    ENNReal.ofReal_add (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg measureReal_nonneg (integral_nonneg fun _ ↦ sq_nonneg _))]
  gcongr
  set m_x : ℝ → H := fun t ↦ ⨍ y in K_x, v (t, y) ∂μ_x
  have hslice := memLp_prod_slice_ae hKt_top hKx_top hv
  have h1d := setIntegral_Ioo_norm_sub_setAverage_sq_le_slobodeckij hab
    (memLp_spatialAverage_of_memLp_prod hKt_top hKx₀ hKx_top hv)
  rw [ENNReal.ofReal_mul measureReal_nonneg]
  calc ENNReal.ofReal (μ_x.real K_x) *
        ENNReal.ofReal (∫ t in Ioo a b, ‖m_x t - ⨍ s in Ioo a b, m_x s‖ ^ 2)
      ≤ ENNReal.ofReal ((b - a) / 2) * (ENNReal.ofReal (μ_x.real K_x) *
          ∫⁻ t in Ioo a b, ∫⁻ s in Ioo a b, ‖m_x t - m_x s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) :=
        (mul_le_mul_right h1d _).trans_eq (by ring)
    _ ≤ ENNReal.ofReal ((b - a) / 2) * ∫⁻ t in Ioo a b, ∫⁻ s in Ioo a b,
          (∫⁻ x in K_x, ‖v (t, x) - v (s, x)‖ₑ ^ 2 ∂μ_x) / ENNReal.ofReal ((t - s) ^ 2) := by
        gcongr
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae (hslice.mono fun t ht ↦ ?_)
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae (hslice.mono fun s hs ↦ ?_)
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc,
          mul_comm (ENNReal.ofReal (μ_x.real K_x)), mul_assoc]
        gcongr
        have hdiff : MemLp (fun x ↦ v (t, x) - v (s, x)) 2 (μ_x.restrict K_x) := ht.sub hs
        have hvar := setIntegral_norm_sub_sq_eq_add hKx_top hdiff (0 : H)
        have havg_sub : ⨍ x in K_x, (v (t, x) - v (s, x)) ∂μ_x = m_x t - m_x s :=
          setAverage_sub (integrableOn_of_memLp_two hKx_top ht)
            (integrableOn_of_memLp_two hKx_top hs)
        simp only [sub_zero] at hvar; rw [havg_sub] at hvar
        have hle := ENNReal.ofReal_le_ofReal (show μ_x.real K_x * ‖m_x t - m_x s‖ ^ 2 ≤
            ∫ x in K_x, ‖v (t, x) - v (s, x)‖ ^ 2 ∂μ_x by
          rw [hvar]; exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _))
        rw [ENNReal.ofReal_mul measureReal_nonneg, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
          ofReal_integral_eq_lintegral_ofReal hdiff.norm.integrable_sq
            (ae_of_all _ fun _ ↦ sq_nonneg _)] at hle
        exact hle.trans_eq (lintegral_congr fun x ↦ by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm])

end ProductPrism

section OverlappingPatch

variable {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Overlapping-patch Poincaré glueing**: if `A` and `B` are measurable sets of finite measure
with `μ (A ∩ B) ≠ 0`, then the `L²` variance on `A ∪ B` is bounded by
`(1 + 2 μ(B) / μ(A ∩ B))` times the sum of the variances on `A` and `B`. -/
theorem setIntegral_union_norm_sub_setAverage_sq_le {μ : Measure α} {A B : Set α}
    (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B)
    (hA_top : μ A ≠ ∞) (hB_top : μ B ≠ ∞) (hAB₀ : μ (A ∩ B) ≠ 0)
    {u : α → H} (hu : MemLp u 2 (μ.restrict (A ∪ B))) :
    ∫ x in A ∪ B, ‖u x - ⨍ y in A ∪ B, u y ∂μ‖ ^ 2 ∂μ ≤
      (1 + 2 * μ.real B / μ.real (A ∩ B)) *
        (∫ x in A, ‖u x - ⨍ y in A, u y ∂μ‖ ^ 2 ∂μ +
          ∫ x in B, ‖u x - ⨍ y in B, u y ∂μ‖ ^ 2 ∂μ) := by
  have hU_top : μ (A ∪ B) ≠ ∞ :=
    ((measure_union_le A B).trans_lt (ENNReal.add_lt_top.mpr ⟨hA_top.lt_top, hB_top.lt_top⟩)).ne
  have hAB_top : μ (A ∩ B) ≠ ∞ := ((measure_mono inter_subset_left).trans_lt hA_top.lt_top).ne
  have huA : MemLp u 2 (μ.restrict A) :=
    hu.mono_measure (Measure.restrict_mono subset_union_left le_rfl)
  have huB : MemLp u 2 (μ.restrict B) :=
    hu.mono_measure (Measure.restrict_mono subset_union_right le_rfl)
  have huAB : MemLp u 2 (μ.restrict (A ∩ B)) :=
    huA.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  set mA := ⨍ y in A, u y ∂μ; set mB := ⨍ y in B, u y ∂μ; set mAB := ⨍ y in A ∩ B, u y ∂μ
  set EA := ∫ x in A, ‖u x - mA‖ ^ 2 ∂μ; set EB := ∫ x in B, ‖u x - mB‖ ^ 2 ∂μ
  have hstep1 := setIntegral_norm_sub_setAverage_sq_le hU_top hu mA
  have hsqA : IntegrableOn (fun x ↦ ‖u x - mA‖ ^ 2) A μ :=
    (memLp_sub_const hA_top huA mA).norm.integrable_sq
  have hsqBmA : IntegrableOn (fun x ↦ ‖u x - mA‖ ^ 2) B μ :=
    (memLp_sub_const hB_top huB mA).norm.integrable_sq
  have hstep2 : ∫ x in A ∪ B, ‖u x - mA‖ ^ 2 ∂μ ≤ EA + ∫ x in B, ‖u x - mA‖ ^ 2 ∂μ := by
    rw [← union_sdiff_self, setIntegral_union disjoint_sdiff_self_right (hB_meas.diff hA_meas)
      hsqA (hsqBmA.mono_set sdiff_subset)]
    exact add_le_add le_rfl (setIntegral_mono_set hsqBmA (ae_of_all _ fun _ ↦ sq_nonneg _)
      sdiff_subset.eventuallySubset)
  have hstep3 := setIntegral_norm_sub_sq_eq_add hB_top huB mA
  have htri : ‖mB - mA‖ ^ 2 ≤ 2 * ‖mAB - mA‖ ^ 2 + 2 * ‖mAB - mB‖ ^ 2 := by
    have h1 : ‖mB - mA‖ ≤ ‖mAB - mA‖ + ‖mAB - mB‖ := by
      rw [show mB - mA = (mAB - mA) - (mAB - mB) by abel]; exact norm_sub_le _ _
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (by nlinarith [sq_nonneg (‖mAB - mA‖ - ‖mAB - mB‖)])
  have hAB_pos : 0 < μ.real (A ∩ B) := ENNReal.toReal_pos hAB₀ hAB_top
  have hleA : μ.real (A ∩ B) * ‖mAB - mA‖ ^ 2 ≤ EA := by
    have h1 : μ.real (A ∩ B) * ‖mAB - mA‖ ^ 2 ≤ ∫ x in A ∩ B, ‖u x - mA‖ ^ 2 ∂μ := by
      rw [setIntegral_norm_sub_sq_eq_add hAB_top huAB mA]
      exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)
    exact h1.trans (setIntegral_mono_set hsqA (ae_of_all _ fun _ ↦ sq_nonneg _)
      inter_subset_left.eventuallySubset)
  have hleB : μ.real (A ∩ B) * ‖mAB - mB‖ ^ 2 ≤ EB := by
    have h1 : μ.real (A ∩ B) * ‖mAB - mB‖ ^ 2 ≤ ∫ x in A ∩ B, ‖u x - mB‖ ^ 2 ∂μ := by
      rw [setIntegral_norm_sub_sq_eq_add hAB_top huAB mB]
      exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)
    exact h1.trans (setIntegral_mono_set (memLp_sub_const hB_top huB mB).norm.integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _) inter_subset_right.eventuallySubset)
  have hmean_bd : μ.real B * ‖mB - mA‖ ^ 2 ≤ (2 * μ.real B / μ.real (A ∩ B)) * (EA + EB) := by
    have hdiv : ‖mB - mA‖ ^ 2 ≤ 2 * (EA + EB) / μ.real (A ∩ B) :=
      (le_div_iff₀ hAB_pos).mpr (by have := mul_le_mul_of_nonneg_left htri hAB_pos.le; linarith)
    exact (mul_le_mul_of_nonneg_left hdiv measureReal_nonneg).trans_eq (by ring)
  linarith

end OverlappingPatch

end MeasureTheory
