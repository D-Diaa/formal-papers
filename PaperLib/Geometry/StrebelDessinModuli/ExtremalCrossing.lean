module

public import PaperLib.Geometry.StrebelDessinModuli.GluedManifold
import PaperLib.Geometry.StrebelDessinModuli.GluedTopology
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extremal-Length Crossing and Winding Helpers

Provides periodic Lebesgue integral bounds, elementary winding-number nonvanishing
lemmas on circles, radial derivative formulas, and curve-crossing interval extraction
for `GluedSurface` charts, used by `ExtremalLengthBound`.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace TauCeti.RiemannSurface

open GluedSurface

private theorem setLIntegral_Ioo_add_right (g : ℝ → ℝ≥0∞) (a b c : ℝ) :
    ∫⁻ θ in Set.Ioo (a + c) (b + c), g θ = ∫⁻ θ in Set.Ioo a b, g (θ + c) := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_add_right_eq_self (Set.indicator (Set.Ioo (a + c) (b + c)) g) c]
  congr 1; funext θ
  by_cases h : θ ∈ Set.Ioo a b
  · have h' : θ + c ∈ Set.Ioo (a + c) (b + c) := ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [Set.indicator_of_mem h, Set.indicator_of_mem h']
  · have h' : θ + c ∉ Set.Ioo (a + c) (b + c) := fun h' ↦
      h ⟨by linarith [h'.1], by linarith [h'.2]⟩
    simp [Set.indicator_of_notMem h, Set.indicator_of_notMem h']

private theorem lintegral_Ioo_periodic_eq (g : ℝ → ℝ≥0∞)
    (hper : ∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ) (a : ℝ) :
    ∫⁻ θ in Set.Ioo a (a + 2 * Real.pi), g θ =
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, g θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by linarith
  have hper_z : ∀ (k : ℤ) (θ : ℝ), g (θ + (k : ℝ) * (2 * Real.pi)) = g θ := by
    intro k
    induction k using Int.induction_on with
    | zero => intro θ; simp
    | succ n ih =>
        intro θ
        have h : θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            (θ + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [h, hper, ih]
    | pred n ih =>
        intro θ
        have h : θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
            θ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [← hper, h]; exact ih θ
  let k : ℤ := ⌊(a + Real.pi) / (2 * Real.pi)⌋
  let t : ℝ := a - (k : ℝ) * (2 * Real.pi)
  have ht_lo : -Real.pi ≤ t := by
    have hle : (k : ℝ) ≤ (a + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have := (le_div_iff₀ h2pi).mp hle
    dsimp only [t]; linarith
  have ht_hi : t < Real.pi := by
    have hlt : (a + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have := (div_lt_iff₀ h2pi).mp hlt
    dsimp only [t]; linarith
  have hshift : ∫⁻ θ in Set.Ioo a (a + 2 * Real.pi), g θ =
      ∫⁻ θ in Set.Ioo t (t + 2 * Real.pi), g θ := by
    have ha1 : a = t + (k : ℝ) * (2 * Real.pi) := by dsimp only [t]; ring
    have ha2 : a + 2 * Real.pi = (t + 2 * Real.pi) + (k : ℝ) * (2 * Real.pi) := by
      dsimp only [t]; ring
    rw [ha2, ha1, setLIntegral_Ioo_add_right]
    exact setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ hper_z k θ
  rw [hshift]
  have hsplit1 : Set.Ioo t (t + 2 * Real.pi) =ᵐ[volume]
      Set.Ioo t Real.pi ∪ Set.Ioo Real.pi (t + 2 * Real.pi) := by
    have hsub : Set.Ioo t Real.pi ∪ Set.Ioo Real.pi (t + 2 * Real.pi) ⊆
        Set.Ioo t (t + 2 * Real.pi) := by
      rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    have hdiff : Set.Ioo t (t + 2 * Real.pi) \
        (Set.Ioo t Real.pi ∪ Set.Ioo Real.pi (t + 2 * Real.pi)) ⊆ ({Real.pi} : Set ℝ) := by
      rintro x ⟨⟨h1, h2⟩, hnot⟩
      simp only [Set.mem_union, Set.mem_Ioo, not_or, not_and_or, not_lt] at hnot
      simp only [Set.mem_singleton_iff]
      rcases hnot.1 with h | h <;> rcases hnot.2 with h' | h' <;> linarith
    exact ae_eq_set.mpr ⟨measure_mono_null hdiff (by simp),
      by simp [Set.sdiff_eq_empty.mpr hsub]⟩
  have hsplit2 : Set.Ioo (-Real.pi) Real.pi =ᵐ[volume]
      Set.Ioo (-Real.pi) t ∪ Set.Ioo t Real.pi := by
    have hsub : Set.Ioo (-Real.pi) t ∪ Set.Ioo t Real.pi ⊆ Set.Ioo (-Real.pi) Real.pi := by
      rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    have hdiff : Set.Ioo (-Real.pi) Real.pi \
        (Set.Ioo (-Real.pi) t ∪ Set.Ioo t Real.pi) ⊆ ({t} : Set ℝ) := by
      rintro x ⟨⟨h1, h2⟩, hnot⟩
      simp only [Set.mem_union, Set.mem_Ioo, not_or, not_and_or, not_lt] at hnot
      simp only [Set.mem_singleton_iff]
      rcases hnot.1 with h | h <;> rcases hnot.2 with h' | h' <;> linarith
    exact ae_eq_set.mpr ⟨measure_mono_null hdiff (by simp),
      by simp [Set.sdiff_eq_empty.mpr hsub]⟩
  have hshift2 : ∫⁻ θ in Set.Ioo Real.pi (t + 2 * Real.pi), g θ =
      ∫⁻ θ in Set.Ioo (-Real.pi) t, g θ := by
    have hset : Set.Ioo Real.pi (t + 2 * Real.pi) =
        Set.Ioo ((-Real.pi) + 2 * Real.pi) (t + 2 * Real.pi) := by
      congr 1; ring
    rw [hset, setLIntegral_Ioo_add_right]
    exact setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ hper θ
  have hdisj1 : Disjoint (Set.Ioo t Real.pi) (Set.Ioo Real.pi (t + 2 * Real.pi)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hdisj2 : Disjoint (Set.Ioo (-Real.pi) t) (Set.Ioo t Real.pi) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  rw [setLIntegral_congr hsplit1, setLIntegral_congr hsplit2,
    lintegral_union measurableSet_Ioo hdisj1,
    lintegral_union measurableSet_Ioo hdisj2,
    hshift2, add_comm]

private theorem lintegral_Ioo_le_periodic (g : ℝ → ℝ≥0∞)
    (hper : ∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ) {a b : ℝ} (hb : b ≤ a + 2 * Real.pi) :
    ∫⁻ θ in Set.Ioo a b, g θ ≤ ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, g θ := by
  rw [← lintegral_Ioo_periodic_eq g hper a]
  exact lintegral_mono_set (Set.Ioo_subset_Ioo_right hb)

/-- The logarithmic derivative integral of the circle `r e^{iθ}` around `0` is nonzero. -/
theorem circle_integral_deriv_div_self {r : ℝ} (hr : 0 < r) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (fun t : ℝ ↦ (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) θ /
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 := by
  have hhd : ∀ θ : ℝ,
      HasDerivAt (fun t : ℝ ↦ (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ :=
      (Complex.hasDerivAt_exp _).comp θ h1
    simpa [mul_assoc] using h2.const_mul (r : ℂ)
  have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (fun t : ℝ ↦ (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) θ /
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ∫ _ in (0 : ℝ)..(2 * Real.pi), (Complex.I : ℂ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hne : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
    rw [(hhd θ).deriv, mul_div_cancel_left₀ _ hne]
  rw [hcongr, intervalIntegral.integral_const]
  simp only [sub_zero, Complex.real_smul]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero

/-- The logarithmic derivative integral of the circle `r e^{iθ}` around `a` (`2‖a‖ < r`)
is nonzero. -/
theorem circle_integral_deriv_div_sub {r : ℝ} {a : ℂ} (ha : 2 * ‖a‖ < r) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (fun t : ℝ ↦ (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) θ /
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - a) ≠ 0 := by
  have hr : 0 < r := by linarith [norm_nonneg a]
  let γ : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have hhd : ∀ θ : ℝ, HasDerivAt γ (γ θ * Complex.I) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
    have h2 := (Complex.hasDerivAt_exp _).comp θ h1
    simpa [γ, mul_assoc] using h2.const_mul (r : ℂ)
  have hnorm_γ : ∀ θ : ℝ, ‖γ θ‖ = r := fun θ ↦ by
    simp only [γ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hden_ge : ∀ θ : ℝ, r - ‖a‖ ≤ ‖γ θ - a‖ := fun θ ↦ by
    calc r - ‖a‖ = ‖γ θ‖ - ‖a‖ := by rw [hnorm_γ]
      _ ≤ ‖γ θ - a‖ := norm_sub_norm_le _ _
  have hden_pos : 0 < r - ‖a‖ := by linarith [norm_nonneg a]
  have hden_ne : ∀ θ : ℝ, γ θ - a ≠ 0 := fun θ h0 ↦ by
    have := hden_ge θ; rw [h0, norm_zero] at this; linarith
  have hsplit : ∀ θ : ℝ, deriv γ θ / (γ θ - a) = Complex.I + Complex.I * a / (γ θ - a) := by
    intro θ
    rw [(hhd θ).deriv]
    field_simp [hden_ne θ]; ring
  have hcont_rem : Continuous (fun θ : ℝ ↦ Complex.I * a / (γ θ - a)) := by
    have hγc : Continuous γ :=
      continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))
    exact continuous_const.div (hγc.sub continuous_const) hden_ne
  intro hzero
  have hsum : (∫ _ in (0 : ℝ)..(2 * Real.pi), (Complex.I : ℂ)) +
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.I * a / (γ θ - a) = 0 := by
    rw [← intervalIntegral.integral_add intervalIntegrable_const
      (hcont_rem.intervalIntegrable _ _)]
    simpa only [← hsplit] using hzero
  have heq_neg : ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.I * a / (γ θ - a) =
      -((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul] at hsum
    linear_combination hsum
  have hnorm_lhs : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.I * a / (γ θ - a)‖ = 2 * Real.pi := by
    rw [heq_neg, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_I, mul_one]
  have hbd : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.I * a / (γ θ - a)‖ ≤
      (‖a‖ / (r - ‖a‖)) * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    rw [norm_div, norm_mul, Complex.norm_I, one_mul]
    exact div_le_div_of_nonneg_left (norm_nonneg a) hden_pos (hden_ge θ)
  rw [hnorm_lhs, sub_zero, abs_of_nonneg (by positivity)] at hbd
  have hlt : ‖a‖ / (r - ‖a‖) < 1 := (div_lt_one hden_pos).mpr (by linarith)
  nlinarith [Real.pi_pos]

/-- The logarithmic derivative integral of the inverted circle `(r e^{iθ})⁻¹` around `1`
(`0 < r < 1 / 2`) is nonzero. -/
theorem inv_circle_integral_deriv_div_sub_one {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (fun t : ℝ ↦ ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹) θ /
        (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ - 1) ≠ 0 := by
  let u : ℝ → ℂ := fun t ↦ ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹
  have hu_eq : u = fun t : ℝ ↦ ((r⁻¹ : ℝ) : ℂ) * Complex.exp (-((t : ℂ) * Complex.I)) := by
    funext t
    simp only [u, mul_inv, Complex.exp_neg, Complex.ofReal_inv]
  have hhd : ∀ θ : ℝ, HasDerivAt u (u θ * (-Complex.I)) θ := fun θ ↦ by
    rw [hu_eq]
    have h1 : HasDerivAt (fun t : ℝ ↦ -((t : ℂ) * Complex.I)) (-Complex.I) θ := by
      simpa [Pi.neg_def] using ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).neg
    have h2 := (Complex.hasDerivAt_exp _).comp θ h1
    simpa [mul_assoc] using h2.const_mul ((r⁻¹ : ℝ) : ℂ)
  have hnorm_u : ∀ θ : ℝ, ‖u θ‖ = r⁻¹ := fun θ ↦ by
    simp only [u, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hrinv_gt2 : 2 < r⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) hr0]; linarith
  have hden_ge : ∀ θ : ℝ, r⁻¹ - 1 ≤ ‖u θ - 1‖ := fun θ ↦ by
    calc r⁻¹ - 1 = ‖u θ‖ - ‖(1 : ℂ)‖ := by rw [hnorm_u, norm_one]
      _ ≤ ‖u θ - 1‖ := norm_sub_norm_le _ _
  have hden_pos : 0 < r⁻¹ - 1 := by linarith
  have hden_ne : ∀ θ : ℝ, u θ - 1 ≠ 0 := fun θ h0 ↦ by
    have := hden_ge θ; rw [h0, norm_zero] at this; linarith
  have hsplit : ∀ θ : ℝ, deriv u θ / (u θ - 1) = -Complex.I + (-Complex.I) / (u θ - 1) := by
    intro θ
    rw [(hhd θ).deriv]
    field_simp [hden_ne θ]; ring
  have hcont_rem : Continuous (fun θ : ℝ ↦ (-Complex.I) / (u θ - 1)) := by
    have huc : Continuous u := by
      rw [hu_eq]
      exact continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.mul continuous_const).neg))
    exact continuous_const.div (huc.sub continuous_const) hden_ne
  intro hzero
  have hsum : (∫ _ in (0 : ℝ)..(2 * Real.pi), (-Complex.I : ℂ)) +
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (-Complex.I) / (u θ - 1) = 0 := by
    rw [← intervalIntegral.integral_add intervalIntegrable_const
      (hcont_rem.intervalIntegrable _ _)]
    simpa only [← hsplit] using hzero
  have heq : ∫ θ in (0 : ℝ)..(2 * Real.pi), (-Complex.I) / (u θ - 1) =
      ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul] at hsum
    linear_combination hsum
  have hnorm_lhs : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), (-Complex.I) / (u θ - 1)‖ = 2 * Real.pi := by
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_I, mul_one]
  have hbd : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), (-Complex.I) / (u θ - 1)‖ ≤
      (1 / (r⁻¹ - 1)) * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    rw [norm_div, norm_neg, Complex.norm_I]
    exact div_le_div_of_nonneg_left zero_le_one hden_pos (hden_ge θ)
  rw [hnorm_lhs, sub_zero, abs_of_nonneg (by positivity)] at hbd
  have hlt : 1 / (r⁻¹ - 1) < 1 := (div_lt_one hden_pos).mpr (by linarith)
  nlinarith [Real.pi_pos]

private theorem hasDerivAt_norm_sq_comp {z : ℝ → ℂ} {z' : ℂ} {θ : ℝ}
    (hz : HasDerivAt z z' θ) :
    HasDerivAt (fun t : ℝ ↦ ‖z t‖ ^ 2)
      (2 * ((z θ).re * z'.re + (z θ).im * z'.im)) θ := by
  have heq : (fun t : ℝ ↦ ‖z t‖ ^ 2) = fun t : ℝ ↦ (z t).re ^ 2 + (z t).im ^ 2 := by
    funext t; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [heq]
  have hre : HasDerivAt (fun t : ℝ ↦ (z t).re) z'.re θ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hz
  have him : HasDerivAt (fun t : ℝ ↦ (z t).im) z'.im θ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hz
  have h := (hre.pow 2).add (him.pow 2)
  convert h using 1; ring

/-- Cauchy–Schwarz inequality for the real inner product of two complex numbers. -/
theorem abs_re_mul_add_im_mul_le (a b : ℂ) :
    |a.re * b.re + a.im * b.im| ≤ ‖a‖ * ‖b‖ := by
  have hsq : (a.re * b.re + a.im * b.im) ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]
  exact abs_le_of_sq_le_sq hsq (by positivity)

/-- Derivative of `t ↦ log ‖z t‖` along a differentiable curve `z : ℝ → ℂ` away from `0`. -/
theorem hasDerivAt_log_norm_comp {z : ℝ → ℂ} {z' : ℂ} {θ : ℝ}
    (hz : HasDerivAt z z' θ) (hz0 : z θ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log ‖z t‖)
      (((z θ).re * z'.re + (z θ).im * z'.im) / ‖z θ‖ ^ 2) θ := by
  have heq : (fun t : ℝ ↦ Real.log ‖z t‖) = fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (‖z t‖ ^ 2) := by
    funext t; rw [Real.log_pow]; ring
  rw [heq]
  have hpos : ‖z θ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz0)
  have h := ((hasDerivAt_norm_sq_comp hz).log hpos).const_mul (1 / 2 : ℝ)
  convert h using 1; ring

/-- Derivative of `t ↦ ‖z t‖ ^ p` along a differentiable curve `z : ℝ → ℂ` away from `0`. -/
theorem hasDerivAt_norm_rpow_comp {z : ℝ → ℂ} {z' : ℂ} {θ p : ℝ}
    (hz : HasDerivAt z z' θ) (hz0 : z θ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ‖z t‖ ^ p)
      (p * ‖z θ‖ ^ (p - 2) * ((z θ).re * z'.re + (z θ).im * z'.im)) θ := by
  have heq : (fun t : ℝ ↦ ‖z t‖ ^ p) = fun t : ℝ ↦ (‖z t‖ ^ 2) ^ (p / 2) := by
    funext t
    rw [← Real.rpow_natCast ‖z t‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  rw [heq]
  have hpos : 0 < ‖z θ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
  have h := (hasDerivAt_norm_sq_comp hz).rpow_const (p := p / 2) (Or.inl hpos.ne')
  convert h using 1
  have hrp : (‖z θ‖ ^ 2) ^ (p / 2 - 1) = ‖z θ‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast ‖z θ‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  rw [hrp]; ring

/-- Extracts a subinterval `[s₁, s₂]` of length at most `2π` along which a `2π`-periodic
curve in `GluedSurface D` crosses a chart annulus from radius `r₁` to radius `r₂`. -/
theorem exists_crossing_interval {D : GluedRibbon}
    {Γ : ℝ → GluedSurface D} (hΓ_cont : Continuous Γ)
    (hΓ_per : ∀ θ : ℝ, Γ (θ + 2 * Real.pi) = Γ θ)
    (idx : GluedChartIdx D.G) {c : ℂ} {r₁ r₂ R : ℝ}
    (hr₁₂ : r₁ < r₂) (hr₂R : r₂ < R)
    (hR_sub : Metric.closedBall c R ⊆ (chartDom D idx : Set ℂ))
    {θ₀ : ℝ} (hθ₀ : Γ θ₀ ∈ (gluedChart D idx).symm '' Metric.closedBall c r₁)
    (hnot_all : ∃ θ_out : ℝ, Γ θ_out ∉ (gluedChart D idx).symm '' Metric.ball c r₂) :
    ∃ s₁ s₂ : ℝ, θ₀ ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ θ₀ + 2 * Real.pi ∧
      (∀ θ ∈ Set.Icc s₁ s₂, Γ θ ∈ (gluedChart D idx).source) ∧
      (∀ θ ∈ Set.Ioo s₁ s₂, r₁ < ‖gluedChart D idx (Γ θ) - c‖ ∧
        ‖gluedChart D idx (Γ θ) - c‖ < r₂) ∧
      ‖gluedChart D idx (Γ s₁) - c‖ = r₁ ∧
      ‖gluedChart D idx (Γ s₂) - c‖ = r₂ := by
  have htgt : (gluedChart D idx).target = (chartDom D idx : Set ℂ) :=
    GluedSurface.gluedChart_target D idx
  have hball_sub_tgt : Metric.ball c r₂ ⊆ (gluedChart D idx).target :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr₂R.le)).trans
      (htgt.symm ▸ hR_sub)
  have hcb_sub_tgt : Metric.closedBall c r₂ ⊆ (gluedChart D idx).target :=
    (Metric.closedBall_subset_closedBall hr₂R.le).trans (htgt.symm ▸ hR_sub)
  have hopen_ball_img : IsOpen ((gluedChart D idx).symm '' Metric.ball c r₂) := by
    have heq : (gluedChart D idx).symm '' Metric.ball c r₂ =
        (gluedChart D idx).source ∩ (gluedChart D idx) ⁻¹' Metric.ball c r₂ := by
      ext x; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(gluedChart D idx).map_target (hball_sub_tgt hw),
          by rw [Set.mem_preimage, (gluedChart D idx).right_inv (hball_sub_tgt hw)]; exact hw⟩
      · rintro ⟨hx, hwx⟩
        exact ⟨gluedChart D idx x, hwx, (gluedChart D idx).left_inv hx⟩
    rw [heq]
    exact (gluedChart D idx).continuousOn_toFun.isOpen_inter_preimage
      (gluedChart D idx).open_source Metric.isOpen_ball
  have hcomp_cb_img : IsCompact ((gluedChart D idx).symm '' Metric.closedBall c r₂) :=
    (isCompact_closedBall c r₂).image_of_continuousOn
      ((gluedChart D idx).continuousOn_invFun.mono hcb_sub_tgt)
  have hclosed_cb_img : IsClosed ((gluedChart D idx).symm '' Metric.closedBall c r₂) :=
    hcomp_cb_img.isClosed
  have hθ₀_ball : Γ θ₀ ∈ (gluedChart D idx).symm '' Metric.ball c r₂ := by
    rcases hθ₀ with ⟨w, hw, hwx⟩
    exact ⟨w, Metric.closedBall_subset_ball hr₁₂ hw, hwx⟩
  let T : Set ℝ := Set.Icc θ₀ (θ₀ + 2 * Real.pi) ∩
    (Γ ⁻¹' ((gluedChart D idx).symm '' Metric.ball c r₂)ᶜ)
  have hT_closed : IsClosed T :=
    isClosed_Icc.inter (hopen_ball_img.isClosed_compl.preimage hΓ_cont)
  have hT_nonempty : T.Nonempty := by
    obtain ⟨θ_out, hθ_out⟩ := hnot_all
    have h2pi : 0 < 2 * Real.pi := by positivity
    let k : ℤ := ⌊(θ_out - θ₀) / (2 * Real.pi)⌋
    let θ' : ℝ := θ_out - (k : ℝ) * (2 * Real.pi)
    have hper_z : ∀ (m : ℤ) (θ : ℝ), Γ (θ + (m : ℝ) * (2 * Real.pi)) = Γ θ := by
      intro m
      induction m using Int.induction_on with
      | zero => intro θ; simp
      | succ n ih =>
          intro θ
          have h : θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
              (θ + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
          rw [h, hΓ_per, ih]
      | pred n ih =>
          intro θ
          have h : θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
              θ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
          rw [← hΓ_per, h]; exact ih θ
    have hΓ' : Γ θ' = Γ θ_out := by
      have h := hper_z (-k) θ_out
      have heq : θ_out + ((-k : ℤ) : ℝ) * (2 * Real.pi) = θ' := by
        dsimp only [θ']; push_cast; ring
      rwa [heq] at h
    refine ⟨θ', ⟨?_, ?_⟩, by simpa [hΓ'] using hθ_out⟩
    · have hle := (le_div_iff₀ h2pi).mp (Int.floor_le ((θ_out - θ₀) / (2 * Real.pi)))
      dsimp only [θ']; linarith
    · have hlt := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((θ_out - θ₀) / (2 * Real.pi)))
      dsimp only [θ']; linarith
  have hT_bdd : BddBelow T := ⟨θ₀, fun _ hx ↦ hx.1.1⟩
  let s₂ : ℝ := sInf T
  have hs₂_mem : s₂ ∈ T := hT_closed.csInf_mem hT_nonempty hT_bdd
  have hθ₀_lt_s₂ : θ₀ < s₂ := lt_of_le_of_ne hs₂_mem.1.1 fun h ↦ hs₂_mem.2 (h ▸ hθ₀_ball)
  have hIco_ball : ∀ θ ∈ Set.Ico θ₀ s₂, Γ θ ∈ (gluedChart D idx).symm '' Metric.ball c r₂ := by
    intro θ hθ
    by_contra hnot
    have hmemT : θ ∈ T := ⟨⟨hθ.1, hθ.2.le.trans hs₂_mem.1.2⟩, hnot⟩
    exact not_lt_of_ge (csInf_le hT_bdd hmemT) hθ.2
  have hs₂_cb : Γ s₂ ∈ (gluedChart D idx).symm '' Metric.closedBall c r₂ := by
    have hlim : Tendsto Γ (𝓝[<] s₂) (𝓝 (Γ s₂)) :=
      hΓ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ θ in 𝓝[<] s₂, Γ θ ∈ (gluedChart D idx).symm '' Metric.closedBall c r₂ := by
      filter_upwards [Ioo_mem_nhdsLT hθ₀_lt_s₂] with θ hθ
      rcases hIco_ball θ ⟨hθ.1.le, hθ.2⟩ with ⟨w, hw, hwx⟩
      exact ⟨w, Metric.ball_subset_closedBall hw, hwx⟩
    exact hclosed_cb_img.mem_of_tendsto hlim hev
  have hIcc_src : ∀ θ ∈ Set.Icc θ₀ s₂, Γ θ ∈ (gluedChart D idx).source := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt
    · rcases hs₂_cb with ⟨w, hw, hwx⟩
      exact hwx ▸ (gluedChart D idx).map_target (hcb_sub_tgt hw)
    · rcases hIco_ball θ ⟨hθ.1, hlt⟩ with ⟨w, hw, hwx⟩
      exact hwx ▸ (gluedChart D idx).map_target (hball_sub_tgt hw)
  let f : ℝ → ℝ := fun θ ↦ ‖gluedChart D idx (Γ θ) - c‖
  have hf_cont : ContinuousOn f (Set.Icc θ₀ s₂) := by
    have h1 : ContinuousOn (fun θ ↦ gluedChart D idx (Γ θ)) (Set.Icc θ₀ s₂) :=
      (gluedChart D idx).continuousOn_toFun.comp hΓ_cont.continuousOn hIcc_src
    exact (h1.sub continuousOn_const).norm
  have hf_θ₀ : f θ₀ ≤ r₁ := by
    rcases hθ₀ with ⟨w, hw, hwx⟩
    have hw_tgt : w ∈ (gluedChart D idx).target :=
      hcb_sub_tgt (Metric.closedBall_subset_closedBall hr₁₂.le hw)
    dsimp only [f]
    rw [← hwx, (gluedChart D idx).right_inv hw_tgt]
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hf_s₂ : f s₂ = r₂ := by
    rcases hs₂_cb with ⟨w, hw, hwx⟩
    have hw_tgt : w ∈ (gluedChart D idx).target := hcb_sub_tgt hw
    have hle : f s₂ ≤ r₂ := by
      dsimp only [f]; rw [← hwx, (gluedChart D idx).right_inv hw_tgt]
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hge : r₂ ≤ f s₂ := by
      by_contra hlt; push Not at hlt
      have hw_ball : w ∈ Metric.ball c r₂ := by
        rw [Metric.mem_ball, dist_eq_norm]
        dsimp only [f] at hlt
        rwa [← hwx, (gluedChart D idx).right_inv hw_tgt] at hlt
      exact hs₂_mem.2 ⟨w, hw_ball, hwx⟩
    exact le_antisymm hle hge
  let S : Set ℝ := {θ ∈ Set.Icc θ₀ s₂ | f θ ≤ r₁}
  have hS_nonempty : S.Nonempty := ⟨θ₀, ⟨le_rfl, hθ₀_lt_s₂.le⟩, hf_θ₀⟩
  have hS_bdd : BddAbove S := ⟨s₂, fun _ hx ↦ hx.1.2⟩
  have hS_closed : IsClosed S :=
    hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let s₁ : ℝ := sSup S
  have hs₁_mem : s₁ ∈ S := hS_closed.csSup_mem hS_nonempty hS_bdd
  have hs₁_lt_s₂ : s₁ < s₂ := lt_of_le_of_ne hs₁_mem.1.2 fun h ↦ by
    have := hs₁_mem.2; rw [h, hf_s₂] at this; linarith
  have hIoo_gt : ∀ θ ∈ Set.Ioo s₁ s₂, r₁ < f θ := by
    intro θ hθ
    by_contra hle; push Not at hle
    have hmemS : θ ∈ S := ⟨⟨hs₁_mem.1.1.trans hθ.1.le, hθ.2.le⟩, hle⟩
    exact not_lt_of_ge (le_csSup hS_bdd hmemS) hθ.1
  have hIoo_lt : ∀ θ ∈ Set.Ioo s₁ s₂, f θ < r₂ := by
    intro θ hθ
    rcases hIco_ball θ ⟨hs₁_mem.1.1.trans hθ.1.le, hθ.2⟩ with ⟨w, hw, hwx⟩
    dsimp only [f]; rw [← hwx, (gluedChart D idx).right_inv (hball_sub_tgt hw)]
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hf_s₁ : f s₁ = r₁ := by
    refine le_antisymm hs₁_mem.2 ?_
    have hcont_s₁ : ContinuousWithinAt f (Set.Icc θ₀ s₂) s₁ := hf_cont s₁ hs₁_mem.1
    have hlim' : Tendsto f (𝓝[Set.Ioo s₁ s₂] s₁) (𝓝 (f s₁)) :=
      hcont_s₁.tendsto.mono_left
        (nhdsWithin_mono s₁ fun θ hθ ↦ ⟨hs₁_mem.1.1.trans hθ.1.le, hθ.2.le⟩)
    have hne_bot : (𝓝[Set.Ioo s₁ s₂] s₁).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hs₁_lt_s₂.ne]
      exact ⟨le_rfl, hs₁_lt_s₂.le⟩
    exact ge_of_tendsto hlim' (eventually_nhdsWithin_of_forall fun θ hθ ↦ (hIoo_gt θ hθ).le)
  refine ⟨s₁, s₂, hs₁_mem.1.1, hs₁_lt_s₂, hs₂_mem.1.2,
    fun θ hθ ↦ hIcc_src θ ⟨hs₁_mem.1.1.trans hθ.1, hθ.2⟩,
    fun θ hθ ↦ ⟨hIoo_gt θ hθ, hIoo_lt θ hθ⟩, hf_s₁, hf_s₂⟩

/-- Lower bound on the `2π`-periodic circle Lebesgue integral from a radial crossing
`H s₂ - H s₁`. -/
theorem crossing_lintegral_ge {g : ℝ → ℝ} {H : ℝ → ℝ} {s₁ s₂ : ℝ}
    (hg_per : ∀ θ, g (θ + 2 * Real.pi) = g θ)
    (hs₁₂ : s₁ < s₂) (hs_span : s₂ ≤ s₁ + 2 * Real.pi)
    (hH_hd : ∀ θ ∈ Set.Icc s₁ s₂, HasDerivAt H (deriv H θ) θ)
    (hH'_cont : ContinuousOn (deriv H) (Set.Icc s₁ s₂))
    (hbound : ∀ θ ∈ Set.Ioo s₁ s₂, |deriv H θ| ≤ g θ) :
    ENNReal.ofReal (H s₂ - H s₁) ≤
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (g θ) := by
  have hftc : ∫ θ in s₁..s₂, deriv H θ = H s₂ - H s₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ ↦ hH_hd θ (Set.uIcc_of_le hs₁₂.le ▸ hθ))
      (hH'_cont.intervalIntegrable_of_Icc hs₁₂.le)
  have habs : H s₂ - H s₁ ≤ ∫ θ in s₁..s₂, |deriv H θ| := by
    calc H s₂ - H s₁ ≤ |H s₂ - H s₁| := le_abs_self _
      _ = |∫ θ in s₁..s₂, deriv H θ| := by rw [hftc]
      _ ≤ ∫ θ in s₁..s₂, |deriv H θ| := intervalIntegral.abs_integral_le_integral_abs hs₁₂.le
  have hint_eq : ENNReal.ofReal (∫ θ in s₁..s₂, |deriv H θ|) =
      ∫⁻ θ in Set.Ioo s₁ s₂, ENNReal.ofReal |deriv H θ| := by
    rw [intervalIntegral.integral_of_le hs₁₂.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        ((hH'_cont.abs.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self)
        (ae_of_all _ fun _ ↦ abs_nonneg _)]
  calc ENNReal.ofReal (H s₂ - H s₁)
      ≤ ENNReal.ofReal (∫ θ in s₁..s₂, |deriv H θ|) := ENNReal.ofReal_le_ofReal habs
    _ = ∫⁻ θ in Set.Ioo s₁ s₂, ENNReal.ofReal |deriv H θ| := hint_eq
    _ ≤ ∫⁻ θ in Set.Ioo s₁ s₂, ENNReal.ofReal (g θ) :=
        setLIntegral_mono' measurableSet_Ioo fun θ hθ ↦ ENNReal.ofReal_le_ofReal (hbound θ hθ)
    _ ≤ ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (g θ) :=
        lintegral_Ioo_le_periodic (fun θ ↦ ENNReal.ofReal (g θ)) (fun θ ↦ by rw [hg_per]) hs_span

end TauCeti.RiemannSurface
