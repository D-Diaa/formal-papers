module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# One-Dimensional Absolute Bracket Calculus for Bourgain Spaces

This module develops the one-dimensional bracket calculus for the absolute bracket
$\langle x \rangle = 1 + |x|$ on $\mathbb{R}$ used in bilinear and multilinear Fourier
restriction ($X_{s,b}$) estimates:

1. **Absolute bracket API and Japanese bracket comparability**: positivity, symmetry, Peetre's
   inequality, comparability with the Euclidean Japanese bracket $\sqrt{1 + x^2}$, and exact
   integrability and Bochner/Lebesgue integral evaluation of $\langle x - \alpha \rangle^{-p}$
   for $p > 1$.
2. **Ginibre–Tsutsumi–Velo (1997) one-dimensional bracket convolution inequality**: integrability
   and sharp decay bound
   $\int_{\mathbb{R}} \langle x - \alpha \rangle^{-p} \langle x - \beta \rangle^{-q}\,dx \le
   c \langle \alpha - \beta \rangle^{-\min(p, q, p + q - 1)}$ for $p, q > 0$, $p + q > 1$,
   and $\max(p, q) \ne 1$, together with its `ℝ≥0∞` Lebesgue integral counterpart and sharp
   logarithmic-divergence counterexamples whenever $\max(p, q) = 1$.
3. **Bekiranov–Ogawa–Ponce (1998) quadratic bracket integral**: integrability and sharp
   $|a_2|^{-1/2}$-scaled uniform bound on
   $\int_{\mathbb{R}} \langle a_0 + a_1 x + a_2 x^2 \rangle^{-q}\,dx$ for $q > 1/2$ and
   $a_2 \ne 0$, uniform bounds under a positive lower bound $m \le |a_2|$ (both Bochner and
   `ℝ≥0∞` Lebesgue), and sharp counterexamples for $a_1 = a_2 = 0$ and unguarded $a_2 \ne 0$.
4. **Fractional-Leibniz bracket splitting**: power-splitting inequality
   $\langle \xi \rangle^{s'} \le 2^{s' - s} (\langle \xi \rangle^s \langle \xi_1 \rangle^{s' - s}
   + \langle \xi \rangle^s \langle \xi - \xi_1 \rangle^{s' - s})$ for $s \le s'$, the sharp
   constant-$1$ bound for $0 \le s' - s \le 1$, and a sharp counterexample refuting constant $1$
   whenever $s' - s > 1$.

## Main declarations

* `MeasureTheory.absBracket`, `MeasureTheory.absBracket_le_mul`,
  `MeasureTheory.sqrt_one_add_sq_le_absBracket`,
  `MeasureTheory.absBracket_le_sqrt_two_mul_sqrt_one_add_sq`,
  `MeasureTheory.integrable_absBracket_rpow_neg`,
  `MeasureTheory.integral_absBracket_rpow_neg`,
  `MeasureTheory.lintegral_absBracket_rpow_neg`
* `MeasureTheory.integrable_absBracket_sub_mul`,
  `MeasureTheory.exists_integral_absBracket_sub_mul_le`,
  `MeasureTheory.exists_lintegral_absBracket_sub_mul_le`,
  `MeasureTheory.not_exists_integral_absBracket_sub_mul_le_of_max_eq_one`,
  `MeasureTheory.not_exists_integral_absBracket_sub_mul_le_unconditional`
* `MeasureTheory.integrable_absBracket_quadratic`,
  `MeasureTheory.exists_mul_integral_absBracket_quadratic_le`,
  `MeasureTheory.exists_integral_absBracket_quadratic_le_of_le_abs`,
  `MeasureTheory.exists_lintegral_absBracket_quadratic_le_of_le_abs`,
  `MeasureTheory.not_integrable_absBracket_quadratic_zero`,
  `MeasureTheory.not_exists_integral_absBracket_quadratic_le_const`
* `MeasureTheory.absBracket_rpow_le_two_rpow_mul_add`,
  `MeasureTheory.absBracket_rpow_le_add_of_sub_le_one`,
  `MeasureTheory.not_forall_absBracket_rpow_le_add_of_one_lt_sub`
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Real Set
open scoped ENNReal

/-! ### Absolute bracket API and comparability -/

section AbsBracket

/-- The one-dimensional absolute bracket $\langle x \rangle = 1 + |x|$ on $\mathbb{R}$. -/
def absBracket (x : ℝ) : ℝ := 1 + |x|

lemma absBracket_def : absBracket = fun x : ℝ ↦ 1 + |x| := by rfl

@[grind =]
lemma absBracket_apply (x : ℝ) : absBracket x = 1 + |x| := by rfl

lemma one_le_absBracket (x : ℝ) : 1 ≤ absBracket x := by
  rw [absBracket_apply]; linarith [abs_nonneg x]

lemma absBracket_pos (x : ℝ) : 0 < absBracket x :=
  lt_of_lt_of_le zero_lt_one (one_le_absBracket x)

lemma absBracket_nonneg (x : ℝ) : 0 ≤ absBracket x := (absBracket_pos x).le

lemma absBracket_ne_zero (x : ℝ) : absBracket x ≠ 0 := (absBracket_pos x).ne'

@[simp, grind =]
lemma absBracket_zero : absBracket 0 = 1 := by rw [absBracket_apply, abs_zero, add_zero]

@[simp, grind =]
lemma absBracket_neg (x : ℝ) : absBracket (-x) = absBracket x := by
  rw [absBracket_apply, absBracket_apply, abs_neg]

lemma absBracket_sub_comm (x y : ℝ) : absBracket (x - y) = absBracket (y - x) := by
  rw [absBracket_apply, absBracket_apply, abs_sub_comm]

lemma abs_le_absBracket (x : ℝ) : |x| ≤ absBracket x := by rw [absBracket_apply]; linarith

lemma absBracket_add_le (x y : ℝ) : absBracket (x + y) ≤ absBracket x + absBracket y := by
  rw [absBracket_apply, absBracket_apply, absBracket_apply]; linarith [abs_add_le x y]

lemma absBracket_sub_le (x y : ℝ) : absBracket (x - y) ≤ absBracket x + absBracket y := by
  simpa only [sub_eq_add_neg, absBracket_neg] using absBracket_add_le x (-y)

/-- Peetre-type submultiplicativity of the absolute bracket:
$\langle x + y \rangle \le \langle x \rangle \langle y \rangle$ for all $x, y \in \mathbb{R}$. -/
lemma absBracket_le_mul (x y : ℝ) : absBracket (x + y) ≤ absBracket x * absBracket y := by
  rw [absBracket_apply, absBracket_apply, absBracket_apply]
  nlinarith [abs_add_le x y, abs_nonneg x, abs_nonneg y]

lemma absBracket_le_mul_sub (x y : ℝ) : absBracket x ≤ absBracket y * absBracket (x - y) := by
  simpa only [add_sub_cancel] using absBracket_le_mul y (x - y)

lemma absBracket_rpow_pos (x p : ℝ) : 0 < absBracket x ^ p :=
  Real.rpow_pos_of_pos (absBracket_pos x) p

lemma absBracket_rpow_nonneg (x p : ℝ) : 0 ≤ absBracket x ^ p := (absBracket_rpow_pos x p).le

lemma absBracket_rpow_mono (x : ℝ) {p q : ℝ} (hpq : p ≤ q) :
    absBracket x ^ p ≤ absBracket x ^ q :=
  Real.rpow_le_rpow_of_exponent_le (one_le_absBracket x) hpq

lemma continuous_absBracket : Continuous absBracket := continuous_const.add continuous_abs

lemma measurable_absBracket : Measurable absBracket := continuous_absBracket.measurable

/-- The Euclidean Japanese bracket $\sqrt{1 + x^2}$ is bounded above by the absolute bracket
$\langle x \rangle = 1 + |x|$ for all $x \in \mathbb{R}$. -/
theorem sqrt_one_add_sq_le_absBracket (x : ℝ) : Real.sqrt (1 + x ^ 2) ≤ absBracket x := by
  simpa only [absBracket_apply, Real.norm_eq_abs, sq_abs] using sqrt_one_add_norm_sq_le x

/-- The absolute bracket $\langle x \rangle = 1 + |x|$ is bounded above by
$\sqrt{2}\sqrt{1 + x^2}$ for all $x \in \mathbb{R}$. -/
theorem absBracket_le_sqrt_two_mul_sqrt_one_add_sq (x : ℝ) :
    absBracket x ≤ Real.sqrt 2 * Real.sqrt (1 + x ^ 2) := by
  simpa only [absBracket_apply, Real.norm_eq_abs, sq_abs] using
    one_add_norm_le_sqrt_two_mul_sqrt x

/-- For every $p > 1$ and $\alpha \in \mathbb{R}$, the shifted negative bracket power
$x \mapsto \langle x - \alpha \rangle^{-p}$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_absBracket_rpow_neg {p : ℝ} (hp : 1 < p) (α : ℝ) :
    Integrable (fun x : ℝ ↦ absBracket (x - α) ^ (-p)) volume := by
  have h0 : Integrable (fun x : ℝ ↦ absBracket x ^ (-p)) volume := by
    have hfin : (Module.finrank ℝ ℝ : ℝ) < p := by simpa only [Module.finrank_self, Nat.cast_one]
    simpa only [absBracket_apply, Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) hfin)
  exact h0.comp_sub_right α

private lemma setIntegral_Ioi_comp_add_right (f : ℝ → ℝ) (a c : ℝ) :
    (∫ x in Ioi a, f (x + c)) = ∫ u in Ioi (a + c), f u := by
  have h := (measurableEmbedding_addRight c).setIntegral_map (μ := volume) f (Ioi (a + c))
  rw [map_add_right_eq_self volume c] at h
  have hpre : (fun x : ℝ ↦ x + c) ⁻¹' Ioi (a + c) = Ioi a := by
    ext x; simp only [mem_preimage, mem_Ioi, add_lt_add_iff_right]
  rw [hpre] at h; exact h.symm

/-- Exact Bochner integral evaluation of the shifted absolute bracket power: for $p > 1$ and
$\alpha \in \mathbb{R}$, $\int_{\mathbb{R}} \langle x - \alpha \rangle^{-p}\,dx =
\frac{2}{p - 1}$. -/
theorem integral_absBracket_rpow_neg {p : ℝ} (hp : 1 < p) (α : ℝ) :
    ∫ x : ℝ, absBracket (x - α) ^ (-p) = 2 / (p - 1) := by
  rw [integral_sub_right_eq_self (fun x : ℝ ↦ absBracket x ^ (-p)) α]
  have hfn : (fun x : ℝ ↦ absBracket x ^ (-p)) = fun x : ℝ ↦ (1 + |x|) ^ (-p) := by
    ext x; rw [absBracket_apply]
  rw [hfn, integral_comp_abs (f := fun t : ℝ ↦ (1 + t) ^ (-p))]
  have hcomm : (fun t : ℝ ↦ (1 + t) ^ (-p)) = fun t : ℝ ↦ (t + 1) ^ (-p) := by
    ext t; rw [add_comm]
  rw [hcomm, setIntegral_Ioi_comp_add_right (fun u : ℝ ↦ u ^ (-p)) 0 1, zero_add,
    integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp1' : -p + 1 ≠ 0 := by linarith
  field_simp; ring

/-- Exact `ℝ≥0∞` Lebesgue integral evaluation of the shifted absolute bracket power: for $p > 1$
and $\alpha \in \mathbb{R}$,
$\int^-_{\mathbb{R}} \mathrm{ofReal}(\langle x - \alpha \rangle^{-p})\,dx =
\mathrm{ofReal}\!\left(\frac{2}{p - 1}\right)$. -/
theorem lintegral_absBracket_rpow_neg {p : ℝ} (hp : 1 < p) (α : ℝ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (absBracket (x - α) ^ (-p)) = ENNReal.ofReal (2 / (p - 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_absBracket_rpow_neg hp α)
      (Eventually.of_forall fun x ↦ absBracket_rpow_nonneg (x - α) (-p)),
    integral_absBracket_rpow_neg hp α]

end AbsBracket

/-! ### Ginibre–Tsutsumi–Velo (1997) one-dimensional bracket convolution inequality -/

section BracketConvolution

private lemma continuous_absBracket_rpow_sub (p α : ℝ) :
    Continuous (fun x : ℝ ↦ absBracket (x - α) ^ p) :=
  (continuous_absBracket.comp (continuous_id.sub continuous_const)).rpow_const fun _ ↦
    Or.inl (absBracket_ne_zero _)

/-- For $p, q > 0$ with $p + q > 1$ and any $\alpha, \beta \in \mathbb{R}$, the convolution
integrand $x \mapsto \langle x - \alpha \rangle^{-p} \langle x - \beta \rangle^{-q}$ is
Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_absBracket_sub_mul {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : 1 < p + q)
    (α β : ℝ) :
    Integrable (fun x : ℝ ↦ absBracket (x - α) ^ (-p) * absBracket (x - β) ^ (-q)) volume := by
  have hdom := (integrable_absBracket_rpow_neg hpq α).add (integrable_absBracket_rpow_neg hpq β)
  refine hdom.mono' ((continuous_absBracket_rpow_sub (-p) α).mul
      (continuous_absBracket_rpow_sub (-q) β)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (absBracket_rpow_nonneg _ _) (absBracket_rpow_nonneg _ _))]
  rcases le_total (absBracket (x - α)) (absBracket (x - β)) with hle | hle
  · refine ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (absBracket_pos _) hle (by linarith))
      (absBracket_rpow_nonneg _ _)).trans_eq ?_).trans
      (le_add_of_nonneg_right (absBracket_rpow_nonneg _ _))
    rw [← Real.rpow_add (absBracket_pos _)]; congr 1; ring
  · refine ((mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (absBracket_pos _) hle (by linarith))
      (absBracket_rpow_nonneg _ _)).trans_eq ?_).trans
      (le_add_of_nonneg_left (absBracket_rpow_nonneg _ _))
    rw [← Real.rpow_add (absBracket_pos _)]; congr 1; ring

private lemma setIntegral_Ioi_comp_sub_left (f : ℝ → ℝ) (d c : ℝ) :
    (∫ x in Ioi c, f (d - x)) = ∫ y in Iic (d - c), f y := by
  have h1 : (fun x : ℝ ↦ f (d - x)) = fun x : ℝ ↦ f (-x + d) := by ext x; ring_nf
  rw [h1, integral_comp_neg_Ioi c (fun u : ℝ ↦ f (u + d))]
  have h2 := (measurableEmbedding_addRight d).setIntegral_map (μ := volume) f (Iic (d - c))
  rw [map_add_right_eq_self volume d] at h2
  have hpre : (fun u : ℝ ↦ u + d) ⁻¹' Iic (d - c) = Iic (-c) := by
    ext u; simp only [mem_preimage, mem_Iic]; constructor <;> intro h <;> linarith
  rw [hpre] at h2
  exact h2.symm

private lemma intervalIntegral_absBracket_rpow_neg {q d : ℝ} (hd : 0 ≤ d) :
    ∫ x in (-d)..d, absBracket x ^ (-q) = 2 * ∫ u in (1 : ℝ)..(1 + d), u ^ (-q) := by
  have hcont : Continuous (fun x : ℝ ↦ absBracket x ^ (-q)) :=
    continuous_absBracket.rpow_const fun _ ↦ Or.inl (absBracket_ne_zero _)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-d) 0) (hcont.intervalIntegrable 0 d)]
  have hneg : ∫ x in (-d)..(0 : ℝ), absBracket x ^ (-q) =
      ∫ x in (0 : ℝ)..d, absBracket x ^ (-q) := by
    simpa only [neg_zero, absBracket_neg] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := d)
        (fun x : ℝ ↦ absBracket x ^ (-q))).symm
  have hpos : ∫ x in (0 : ℝ)..d, absBracket x ^ (-q) =
      ∫ u in (1 : ℝ)..(1 + d), u ^ (-q) := by
    have hcongr : EqOn (fun x : ℝ ↦ absBracket x ^ (-q)) (fun x : ℝ ↦ (x + 1) ^ (-q))
        (uIcc 0 d) := by
      rw [uIcc_of_le hd]; intro x hx; dsimp only
      rw [absBracket_apply, abs_of_nonneg hx.1, add_comm]
    rw [intervalIntegral.integral_congr hcongr]
    simpa only [zero_add, add_comm] using
      intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := d) (fun u : ℝ ↦ u ^ (-q)) 1
  rw [hneg, hpos]; ring

private lemma exists_mul_setIntegral_Ioc_absBracket_le {p q : ℝ} (hmax : max p q ≠ 1) :
    ∃ C > 0, ∀ d : ℝ, 0 ≤ d →
      (2 : ℝ) ^ p * absBracket d ^ (-p) * ∫ x in Ioc (-d) (d / 2), absBracket x ^ (-q) ≤
        C * absBracket d ^ (-min p (min q (p + q - 1))) := by
  set r := min p (min q (p + q - 1))
  have hrp : r ≤ p := min_le_left _ _
  have hrq : r ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  have hrpq : r ≤ p + q - 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hle_symm : ∀ d : ℝ, 0 ≤ d →
      (∫ x in Ioc (-d) (d / 2), absBracket x ^ (-q)) ≤
        2 * ∫ u in (1 : ℝ)..(1 + d), u ^ (-q) := fun d hd ↦ by
    have hcont : Continuous (fun x : ℝ ↦ absBracket x ^ (-q)) :=
      continuous_absBracket.rpow_const fun _ ↦ Or.inl (absBracket_ne_zero _)
    have hint_Ioc : IntegrableOn (fun x : ℝ ↦ absBracket x ^ (-q)) (Ioc (-d) d) volume :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    calc
      ∫ x in Ioc (-d) (d / 2), absBracket x ^ (-q)
          ≤ ∫ x in Ioc (-d) d, absBracket x ^ (-q) :=
        setIntegral_mono_set hint_Ioc
          (Eventually.of_forall fun x ↦ absBracket_rpow_nonneg x (-q))
          (Ioc_subset_Ioc_right (by linarith)).eventuallySubset
      _ = ∫ x in (-d)..d, absBracket x ^ (-q) :=
        (intervalIntegral.integral_of_le (by linarith)).symm
      _ = 2 * ∫ u in (1 : ℝ)..(1 + d), u ^ (-q) := intervalIntegral_absBracket_rpow_neg hd
  have hcoeff : ∀ d : ℝ, 0 ≤ (2 : ℝ) ^ p * absBracket d ^ (-p) := fun d ↦
    mul_nonneg (by positivity) (absBracket_rpow_nonneg d (-p))
  rcases lt_trichotomy q 1 with hq_lt | rfl | hq_gt
  · have hq1 : 0 < 1 - q := by linarith
    refine ⟨(2 : ℝ) ^ (p + 1) / (1 - q), div_pos (by positivity) hq1, fun d hd ↦ ?_⟩
    have hmem : (0 : ℝ) ∉ uIcc 1 (1 + d) := by
      rw [uIcc_of_le (by linarith)]; rintro ⟨h0, _⟩; linarith
    have h_eval : ∫ u in (1 : ℝ)..(1 + d), u ^ (-q) = ((1 + d) ^ (1 - q) - 1) / (1 - q) := by
      rw [integral_rpow (Or.inr ⟨by linarith, hmem⟩), Real.one_rpow]; ring_nf
    have h_int_le : (∫ x in Ioc (-d) (d / 2), absBracket x ^ (-q)) ≤
        2 * (absBracket d ^ (1 - q) / (1 - q)) :=
      (hle_symm d hd).trans (by rw [h_eval, absBracket_apply, abs_of_nonneg hd]; gcongr; linarith)
    calc
      (2 : ℝ) ^ p * absBracket d ^ (-p) * ∫ x in Ioc (-d) (d / 2), absBracket x ^ (-q)
          ≤ (2 : ℝ) ^ p * absBracket d ^ (-p) * (2 * (absBracket d ^ (1 - q) / (1 - q))) :=
        mul_le_mul_of_nonneg_left h_int_le (hcoeff d)
      _ = (2 : ℝ) ^ (p + 1) / (1 - q) * absBracket d ^ (-(p + q - 1)) := by
        rw [Real.rpow_add zero_lt_two, Real.rpow_one,
          show -(p + q - 1) = -p + (1 - q) by ring, Real.rpow_add (absBracket_pos d)]; ring
      _ ≤ (2 : ℝ) ^ (p + 1) / (1 - q) * absBracket d ^ (-r) :=
        mul_le_mul_of_nonneg_left (absBracket_rpow_mono d (neg_le_neg hrpq))
          (div_nonneg (by positivity) hq1.le)
  · have hp_gt : 1 < p := by
      rcases lt_or_gt_of_ne hmax with hlt | hgt
      · linarith [le_max_right p (1 : ℝ)]
      · rcases lt_max_iff.mp hgt with hp1 | h11
        · exact hp1
        · exact absurd h11 (lt_irrefl 1)
    have hp1 : 0 < p - 1 := by linarith
    refine ⟨(2 : ℝ) ^ (p + 1) / (p - 1), div_pos (by positivity) hp1, fun d hd ↦ ?_⟩
    have h_eval : ∫ u in (1 : ℝ)..(1 + d), u ^ (-1 : ℝ) = Real.log (1 + d) := by
      rw [intervalIntegral.integral_congr (fun u _ ↦ Real.rpow_neg_one u),
        integral_inv_of_pos zero_lt_one (by linarith), div_one]
    have h_log_le : Real.log (1 + d) ≤ absBracket d ^ (p - 1) / (p - 1) := by
      have h1d : 0 < 1 + d := by linarith
      have hlog_pow : (p - 1) * Real.log (1 + d) ≤ (1 + d) ^ (p - 1) :=
        (Real.log_rpow h1d (p - 1)).symm.trans_le
          ((Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h1d _)).trans (by linarith))
      rw [le_div_iff₀ hp1, absBracket_apply, abs_of_nonneg hd]; linarith
    have h_int_le : (∫ x in Ioc (-d) (d / 2), absBracket x ^ (-1 : ℝ)) ≤
        2 * (absBracket d ^ (p - 1) / (p - 1)) :=
      (hle_symm d hd).trans (by rw [h_eval]; exact mul_le_mul_of_nonneg_left h_log_le zero_le_two)
    calc
      (2 : ℝ) ^ p * absBracket d ^ (-p) * ∫ x in Ioc (-d) (d / 2), absBracket x ^ (-1 : ℝ)
          ≤ (2 : ℝ) ^ p * absBracket d ^ (-p) * (2 * (absBracket d ^ (p - 1) / (p - 1))) :=
        mul_le_mul_of_nonneg_left h_int_le (hcoeff d)
      _ = (2 : ℝ) ^ (p + 1) / (p - 1) * absBracket d ^ (-1 : ℝ) := by
        rw [Real.rpow_add zero_lt_two, Real.rpow_one,
          show (-1 : ℝ) = -p + (p - 1) by ring, Real.rpow_add (absBracket_pos d)]; ring
      _ ≤ (2 : ℝ) ^ (p + 1) / (p - 1) * absBracket d ^ (-r) :=
        mul_le_mul_of_nonneg_left (absBracket_rpow_mono d (neg_le_neg hrq))
          (div_nonneg (by positivity) hp1.le)
  · have hq1 : 0 < q - 1 := by linarith
    refine ⟨(2 : ℝ) ^ (p + 1) / (q - 1), div_pos (by positivity) hq1, fun d hd ↦ ?_⟩
    have hint_q : Integrable (fun x : ℝ ↦ absBracket x ^ (-q)) volume := by
      simpa only [sub_zero] using integrable_absBracket_rpow_neg hq_gt 0
    have h_int_le : (∫ x in Ioc (-d) (d / 2), absBracket x ^ (-q)) ≤ 2 / (q - 1) :=
      (setIntegral_le_integral hint_q
        (Eventually.of_forall fun x ↦ absBracket_rpow_nonneg x (-q))).trans_eq
        (by simpa only [sub_zero] using integral_absBracket_rpow_neg hq_gt 0)
    calc
      (2 : ℝ) ^ p * absBracket d ^ (-p) * ∫ x in Ioc (-d) (d / 2), absBracket x ^ (-q)
          ≤ (2 : ℝ) ^ p * absBracket d ^ (-p) * (2 / (q - 1)) :=
        mul_le_mul_of_nonneg_left h_int_le (hcoeff d)
      _ = (2 : ℝ) ^ (p + 1) / (q - 1) * absBracket d ^ (-p) := by
        rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
      _ ≤ (2 : ℝ) ^ (p + 1) / (q - 1) * absBracket d ^ (-r) :=
        mul_le_mul_of_nonneg_left (absBracket_rpow_mono d (neg_le_neg hrp))
          (div_nonneg (by positivity) hq1.le)

private lemma setIntegral_Iic_neg_absBracket_sub_mul_le {p q d : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : 1 < p + q) (hd : 0 ≤ d) :
    ∫ x in Iic (-d), absBracket (x - d) ^ (-p) * absBracket x ^ (-q) ≤
      1 / (p + q - 1) * absBracket d ^ (-min p (min q (p + q - 1))) := by
  have hint_full : Integrable (fun x : ℝ ↦ absBracket (x - d) ^ (-p) * absBracket x ^ (-q))
      volume := by simpa only [sub_zero] using integrable_absBracket_sub_mul hp hq hpq d 0
  have hint_pq : Integrable (fun x : ℝ ↦ absBracket x ^ (-(p + q))) volume := by
    simpa only [sub_zero] using integrable_absBracket_rpow_neg hpq 0
  have hmono : (∫ x in Iic (-d), absBracket (x - d) ^ (-p) * absBracket x ^ (-q)) ≤
      ∫ x in Iic (-d), absBracket x ^ (-(p + q)) := by
    refine setIntegral_mono_on hint_full.integrableOn hint_pq.integrableOn measurableSet_Iic
      fun x hx ↦ ?_
    have hx' : x ≤ -d := mem_Iic.mp hx
    have hle : absBracket x ≤ absBracket (x - d) := by
      rw [absBracket_apply, absBracket_apply, abs_of_nonpos (by linarith : x ≤ 0),
        abs_of_nonpos (by linarith : x - d ≤ 0)]
      linarith
    calc
      absBracket (x - d) ^ (-p) * absBracket x ^ (-q)
          ≤ absBracket x ^ (-p) * absBracket x ^ (-q) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (absBracket_pos x) hle (by linarith))
          (absBracket_rpow_nonneg x (-q))
      _ = absBracket x ^ (-(p + q)) := by
        rw [← Real.rpow_add (absBracket_pos x)]; congr 1; ring
  have heval : (∫ x in Iic (-d), absBracket x ^ (-(p + q))) =
      1 / (p + q - 1) * absBracket d ^ (-(p + q - 1)) := by
    have hneg := (integral_comp_neg_Ioi (c := d)
      (f := fun x : ℝ ↦ absBracket x ^ (-(p + q)))).symm
    simp only [absBracket_neg] at hneg
    rw [hneg]
    have hcongr : EqOn (fun x : ℝ ↦ absBracket x ^ (-(p + q)))
        (fun x : ℝ ↦ (x + 1) ^ (-(p + q))) (Ioi d) := by
      intro x hx; dsimp only
      rw [absBracket_apply, abs_of_nonneg (by linarith [mem_Ioi.mp hx]), add_comm]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_Ioi_comp_add_right (fun u : ℝ ↦ u ^ (-(p + q))) d 1,
      integral_Ioi_rpow_of_lt (by linarith) (by linarith), absBracket_apply, abs_of_nonneg hd]
    have hden : p + q - 1 ≠ 0 := by linarith
    have hden' : -(p + q) + 1 ≠ 0 := by linarith
    rw [show -(p + q) + 1 = -(p + q - 1) by ring, add_comm 1 d]
    field_simp
  have hrpq : min p (min q (p + q - 1)) ≤ p + q - 1 :=
    (min_le_right _ _).trans (min_le_right _ _)
  calc
    ∫ x in Iic (-d), absBracket (x - d) ^ (-p) * absBracket x ^ (-q)
        ≤ 1 / (p + q - 1) * absBracket d ^ (-(p + q - 1)) := by rwa [heval] at hmono
    _ ≤ 1 / (p + q - 1) * absBracket d ^ (-min p (min q (p + q - 1))) :=
      mul_le_mul_of_nonneg_left (absBracket_rpow_mono d (neg_le_neg hrpq))
        (div_nonneg zero_le_one (by linarith))

private lemma exists_setIntegral_Iic_half_absBracket_sub_mul_le {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : 1 < p + q) (hmax : max p q ≠ 1) :
    ∃ C > 0, ∀ d : ℝ, 0 ≤ d →
      ∫ x in Iic (d / 2), absBracket (x - d) ^ (-p) * absBracket x ^ (-q) ≤
        C * absBracket d ^ (-min p (min q (p + q - 1))) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_mul_setIntegral_Ioc_absBracket_le (p := p) (q := q) hmax
  refine ⟨1 / (p + q - 1) + C₁,
    add_pos (div_pos zero_lt_one (by linarith)) hC₁_pos, fun d hd ↦ ?_⟩
  have hint_full : Integrable (fun x : ℝ ↦ absBracket (x - d) ^ (-p) * absBracket x ^ (-q))
      volume := by simpa only [sub_zero] using integrable_absBracket_sub_mul hp hq hpq d 0
  have hunion : Iic (d / 2) = Iic (-d) ∪ Ioc (-d) (d / 2) :=
    (Iic_union_Ioc_eq_Iic (by linarith)).symm
  have hdisj : Disjoint (Iic (-d)) (Ioc (-d) (d / 2)) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx1 hx2.1
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc
    hint_full.integrableOn hint_full.integrableOn]
  have htail := setIntegral_Iic_neg_absBracket_sub_mul_le hp hq hpq hd
  have hint_rhs : IntegrableOn
      (fun x : ℝ ↦ (2 : ℝ) ^ p * absBracket d ^ (-p) * absBracket x ^ (-q))
      (Ioc (-d) (d / 2)) volume :=
    ((continuous_absBracket.rpow_const fun _ ↦ Or.inl (absBracket_ne_zero _)).integrableOn_Icc
      |>.mono_set Ioc_subset_Icc_self).const_mul _
  have hmono : (∫ x in Ioc (-d) (d / 2), absBracket (x - d) ^ (-p) * absBracket x ^ (-q)) ≤
      ∫ x in Ioc (-d) (d / 2), (2 : ℝ) ^ p * absBracket d ^ (-p) * absBracket x ^ (-q) := by
    refine setIntegral_mono_on hint_full.integrableOn hint_rhs measurableSet_Ioc fun x hx ↦ ?_
    have hxd : absBracket d / 2 ≤ absBracket (x - d) := by
      rw [absBracket_apply, absBracket_apply, abs_of_nonneg hd,
        abs_of_nonpos (by linarith [hx.2] : x - d ≤ 0)]
      linarith [hx.2]
    have hrp : absBracket (x - d) ^ (-p) ≤ (2 : ℝ) ^ p * absBracket d ^ (-p) := by
      refine (Real.rpow_le_rpow_of_nonpos
        (div_pos (absBracket_pos d) zero_lt_two) hxd (by linarith)).trans_eq ?_
      rw [Real.div_rpow (absBracket_nonneg d) zero_le_two, div_eq_mul_inv,
        ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right hrp (absBracket_rpow_nonneg x (-q))
  rw [integral_const_mul] at hmono
  linarith [hmono.trans (hC₁ d hd)]

/-- Ginibre–Tsutsumi–Velo (1997) one-dimensional bracket convolution inequality: for all
$p, q > 0$ with $p + q > 1$ and $\max(p, q) \ne 1$, there exists $c > 0$ depending only on
$(p, q)$ such that for all $\alpha, \beta \in \mathbb{R}$,
$\int_{\mathbb{R}} \langle x - \alpha \rangle^{-p} \langle x - \beta \rangle^{-q}\,dx \le
c \langle \alpha - \beta \rangle^{-\min(p, q, p + q - 1)}$. -/
theorem exists_integral_absBracket_sub_mul_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 < p + q) (hmax : max p q ≠ 1) :
    ∃ c > 0, ∀ α β : ℝ,
      ∫ x : ℝ, absBracket (x - α) ^ (-p) * absBracket (x - β) ^ (-q) ≤
        c * absBracket (α - β) ^ (-min p (min q (p + q - 1))) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_setIntegral_Iic_half_absBracket_sub_mul_le hp hq hpq hmax
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_setIntegral_Iic_half_absBracket_sub_mul_le hq hp (by linarith) (by rwa [max_comm])
  refine ⟨C₁ + C₂, by positivity, fun α β ↦ ?_⟩
  have hshift : (∫ x : ℝ, absBracket (x - α) ^ (-p) * absBracket (x - β) ^ (-q)) =
      ∫ x : ℝ, absBracket (x - (α - β)) ^ (-p) * absBracket x ^ (-q) := by
    rw [← integral_add_right_eq_self (μ := volume)
      (fun x : ℝ ↦ absBracket (x - α) ^ (-p) * absBracket (x - β) ^ (-q)) β]
    congr 1; ext x; rw [show x + β - α = x - (α - β) by ring, add_sub_cancel_right]
  rw [hshift]
  have hnonneg_bound : ∀ d : ℝ, 0 ≤ d →
      (∫ x : ℝ, absBracket (x - d) ^ (-p) * absBracket x ^ (-q)) ≤
        (C₁ + C₂) * absBracket d ^ (-min p (min q (p + q - 1))) := fun d hd ↦ by
    have hint : Integrable (fun x : ℝ ↦ absBracket (x - d) ^ (-p) * absBracket x ^ (-q))
        volume := by simpa only [sub_zero] using integrable_absBracket_sub_mul hp hq hpq d 0
    have hsplit : (∫ x : ℝ, absBracket (x - d) ^ (-p) * absBracket x ^ (-q)) =
        (∫ x in Iic (d / 2), absBracket (x - d) ^ (-p) * absBracket x ^ (-q)) +
          ∫ x in Ioi (d / 2), absBracket (x - d) ^ (-p) * absBracket x ^ (-q) := by
      simpa only [compl_Iic] using (integral_add_compl measurableSet_Iic hint).symm
    have hright : (∫ x in Ioi (d / 2), absBracket (x - d) ^ (-p) * absBracket x ^ (-q)) =
        ∫ y in Iic (d / 2), absBracket (y - d) ^ (-q) * absBracket y ^ (-p) := by
      have h1 := setIntegral_Ioi_comp_sub_left
        (fun y : ℝ ↦ absBracket (y - d) ^ (-q) * absBracket y ^ (-p)) d (d / 2)
      rw [show d - d / 2 = d / 2 by ring] at h1; rw [← h1]
      congr 1; ext x
      rw [show d - x - d = -x by ring, absBracket_neg, absBracket_sub_comm d x, mul_comm]
    rw [hsplit, hright]
    have h2 := hC₂ d hd
    rw [min_left_comm, add_comm q p] at h2
    linarith [hC₁ d hd]
  rcases le_total 0 (α - β) with hd | hd
  · exact hnonneg_bound (α - β) hd
  · have hneg : (∫ x : ℝ, absBracket (x - (α - β)) ^ (-p) * absBracket x ^ (-q)) =
        ∫ x : ℝ, absBracket (x - -(α - β)) ^ (-p) * absBracket x ^ (-q) := by
      rw [← integral_neg_eq_self
        (fun x : ℝ ↦ absBracket (x - -(α - β)) ^ (-p) * absBracket x ^ (-q))]
      congr 1; ext x
      rw [show -x - -(α - β) = -(x - (α - β)) by ring, absBracket_neg, absBracket_neg]
    rw [hneg, ← absBracket_neg (α - β)]
    exact hnonneg_bound (-(α - β)) (by linarith)

/-- `ℝ≥0∞` Lebesgue integral counterpart of the Ginibre–Tsutsumi–Velo (1997) one-dimensional
bracket convolution inequality. -/
theorem exists_lintegral_absBracket_sub_mul_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 < p + q) (hmax : max p q ≠ 1) :
    ∃ c > 0, ∀ α β : ℝ,
      ∫⁻ x : ℝ, ENNReal.ofReal (absBracket (x - α) ^ (-p) * absBracket (x - β) ^ (-q)) ≤
        ENNReal.ofReal (c * absBracket (α - β) ^ (-min p (min q (p + q - 1)))) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_integral_absBracket_sub_mul_le hp hq hpq hmax
  refine ⟨c, hc_pos, fun α β ↦ ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_absBracket_sub_mul hp hq hpq α β)
      (Eventually.of_forall fun _ ↦
        mul_nonneg (absBracket_rpow_nonneg _ _) (absBracket_rpow_nonneg _ _))]
  exact ENNReal.ofReal_le_ofReal (hc α β)

private lemma not_exists_integral_absBracket_sub_mul_le_of_eq_one_of_le_one {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ¬ ∃ c > 0, ∀ α β : ℝ,
      ∫ x : ℝ, absBracket (x - α) ^ (-1 : ℝ) * absBracket (x - β) ^ (-q) ≤
        c * absBracket (α - β) ^ (-min (1 : ℝ) (min q (1 + q - 1))) := by
  rintro ⟨c, _, hc⟩
  have hmin : min (1 : ℝ) (min q (1 + q - 1)) = q := by
    rw [show 1 + q - 1 = q by ring, min_self, min_eq_right hq1]
  let d : ℝ := 2 * Real.exp (c + 1)
  have hd_pos : 0 < d := by positivity
  have hspec := hc d 0
  simp only [sub_zero, hmin] at hspec
  have hint_full : Integrable
      (fun x : ℝ ↦ absBracket (x - d) ^ (-1 : ℝ) * absBracket x ^ (-q)) volume := by
    simpa only [sub_zero] using integrable_absBracket_sub_mul zero_lt_one hq0 (by linarith) d 0
  have hint_low : IntegrableOn
      (fun x : ℝ ↦ absBracket d ^ (-q) * (1 + (d - x))⁻¹) (Ioc (d / 2) d) volume := by
    refine (((continuous_absBracket_rpow_sub (-1) d).const_mul
      (absBracket d ^ (-q))).integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioc
    dsimp only
    rw [Real.rpow_neg_one, absBracket_sub_comm x d, absBracket_apply (d - x),
      abs_of_nonneg (by linarith [hx.2])]
  have hlow_mono :
      (∫ x in Ioc (d / 2) d, absBracket d ^ (-q) * (1 + (d - x))⁻¹) ≤
        ∫ x in Ioc (d / 2) d, absBracket (x - d) ^ (-1 : ℝ) * absBracket x ^ (-q) := by
    refine setIntegral_mono_on hint_low hint_full.integrableOn measurableSet_Ioc fun x hx ↦ ?_
    have hxd_le : absBracket x ≤ absBracket d := by
      rw [absBracket_apply, absBracket_apply, abs_of_pos (by linarith [hx.1]), abs_of_pos hd_pos]
      linarith [hx.2]
    have h2 : absBracket (x - d) ^ (-1 : ℝ) = (1 + (d - x))⁻¹ := by
      rw [absBracket_sub_comm x d, Real.rpow_neg_one, absBracket_apply,
        abs_of_nonneg (by linarith [hx.2])]
    rw [h2, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (absBracket_pos _) hxd_le (by linarith))
      (inv_nonneg.mpr (by linarith [hx.2]))
  have hlog_eval : (∫ x in Ioc (d / 2) d, (1 + (d - x))⁻¹) = Real.log (1 + d / 2) := by
    rw [← intervalIntegral.integral_of_le (by linarith : d / 2 ≤ d),
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ (1 + u)⁻¹) d, sub_self,
      show d - d / 2 = d / 2 by ring,
      intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u⁻¹) 1, add_zero,
      integral_inv_of_pos zero_lt_one (by linarith), div_one]
  rw [integral_const_mul, hlog_eval] at hlow_mono
  have hsub_int := setIntegral_le_integral (s := Ioc (d / 2) d) hint_full
    (Eventually.of_forall fun _ ↦
      mul_nonneg (absBracket_rpow_nonneg _ _) (absBracket_rpow_nonneg _ _))
  have hchain := (hlow_mono.trans hsub_int).trans hspec
  have hlog_le : Real.log (1 + Real.exp (c + 1)) ≤ c := by
    have h1 : Real.log (1 + d / 2) ≤ c := by nlinarith [absBracket_rpow_pos d (-q)]
    rwa [show 1 + d / 2 = 1 + Real.exp (c + 1) by dsimp only [d]; ring] at h1
  have hlog_gt : c + 1 < Real.log (1 + Real.exp (c + 1)) :=
    (Real.log_exp (c + 1)).symm.trans_lt (Real.log_lt_log (Real.exp_pos (c + 1)) (by linarith))
  linarith

/-- Sharpness of the non-criticality condition $\max(p, q) \ne 1$ in the Ginibre–Tsutsumi–Velo
convolution inequality: whenever $p, q > 0$ and $\max(p, q) = 1$, no constant $c > 0$ satisfies
the uniform decay bound. -/
theorem not_exists_integral_absBracket_sub_mul_le_of_max_eq_one {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hmax : max p q = 1) :
    ¬ ∃ c > 0, ∀ α β : ℝ,
      ∫ x : ℝ, absBracket (x - α) ^ (-p) * absBracket (x - β) ^ (-q) ≤
        c * absBracket (α - β) ^ (-min p (min q (p + q - 1))) := by
  have hp_le : p ≤ 1 := hmax ▸ le_max_left p q
  have hq_le : q ≤ 1 := hmax ▸ le_max_right p q
  rcases max_choice p q with hp_eq | hq_eq
  · rw [hp_eq] at hmax; subst hmax
    exact not_exists_integral_absBracket_sub_mul_le_of_eq_one_of_le_one hq hq_le
  · rw [hq_eq] at hmax; subst hmax
    rintro ⟨c, hc_pos, hc⟩
    refine not_exists_integral_absBracket_sub_mul_le_of_eq_one_of_le_one hp hp_le
      ⟨c, hc_pos, fun α β ↦ ?_⟩
    have hmin : min (1 : ℝ) (min p (1 + p - 1)) = min p (min (1 : ℝ) (p + 1 - 1)) := by
      rw [show 1 + p - 1 = p by ring, show p + 1 - 1 = p by ring,
        min_self, min_eq_right hp_le, min_self]
    have hcomm :
        (∫ x : ℝ, absBracket (x - α) ^ (-1 : ℝ) * absBracket (x - β) ^ (-p)) =
          ∫ x : ℝ, absBracket (x - β) ^ (-p) * absBracket (x - α) ^ (-1 : ℝ) := by
      congr 1; ext x; ring
    rw [hcomm, hmin, absBracket_sub_comm α β]
    exact hc β α

/-- Refutation of the unguarded convolution bound without $\max(p, q) \ne 1$, witnessed by
$p = q = 1$. -/
theorem not_exists_integral_absBracket_sub_mul_le_unconditional :
    ¬ ∀ p q : ℝ, 0 < p → 0 < q → 1 < p + q →
      ∃ c > 0, ∀ α β : ℝ,
        ∫ x : ℝ, absBracket (x - α) ^ (-p) * absBracket (x - β) ^ (-q) ≤
          c * absBracket (α - β) ^ (-min p (min q (p + q - 1))) := by
  intro hall
  exact not_exists_integral_absBracket_sub_mul_le_of_max_eq_one
    zero_lt_one zero_lt_one (max_self (1 : ℝ))
    (hall 1 1 zero_lt_one zero_lt_one (by norm_num : (1 : ℝ) < 1 + 1))

end BracketConvolution

/-! ### Bekiranov–Ogawa–Ponce (1998) quadratic bracket integral -/

section QuadraticBracket

private lemma sq_sub_sqrt_le_abs_sq_add (b : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (u - Real.sqrt (max (-b) 0)) ^ 2 ≤ |u ^ 2 + b| := by
  rcases le_or_gt 0 b with hb | hb
  · rw [max_eq_right (by linarith : -b ≤ 0), Real.sqrt_zero, sub_zero,
      abs_of_nonneg (by positivity)]; linarith
  · rw [max_eq_left (by linarith : 0 ≤ -b)]
    set r := Real.sqrt (-b)
    have hr_sq : r ^ 2 = -b := Real.sq_sqrt (by linarith)
    have hfac : u ^ 2 + b = (u - r) * (u + r) := by linarith
    have habs : |u - r| ≤ u + r := abs_le.mpr ⟨by linarith [Real.sqrt_nonneg (-b)],
      by linarith [Real.sqrt_nonneg (-b)]⟩
    calc
      (u - r) ^ 2 = |u - r| * |u - r| := by rw [← sq, sq_abs]
      _ ≤ |u - r| * |u + r| := by
        rw [abs_of_nonneg (add_nonneg hu (Real.sqrt_nonneg (-b)))]
        exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = |u ^ 2 + b| := by rw [← abs_mul, ← hfac]

private lemma absBracket_sq_add_rpow_neg_le {q : ℝ} (hq : 0 < q) (b u : ℝ) :
    absBracket (u ^ 2 + b) ^ (-q) ≤
      (2 : ℝ) ^ q *
        (absBracket (u - Real.sqrt (max (-b) 0)) ^ (-(2 * q)) +
          absBracket (u - -Real.sqrt (max (-b) 0)) ^ (-(2 * q))) := by
  set r := Real.sqrt (max (-b) 0)
  have hnonneg : ∀ v : ℝ, 0 ≤ v →
      absBracket (v ^ 2 + b) ^ (-q) ≤ (2 : ℝ) ^ q * absBracket (v - r) ^ (-(2 * q)) := fun v hv ↦ by
    have hle1 : 1 + (v - r) ^ 2 ≤ absBracket (v ^ 2 + b) := by
      rw [absBracket_apply]; linarith [sq_sub_sqrt_le_abs_sq_add b hv]
    have hjp := rpow_neg_one_add_norm_sq_le (v - r) (by linarith : 0 < 2 * q)
    rw [show -(2 * q) / 2 = -q by ring, show 2 * q / 2 = q by ring, Real.norm_eq_abs, sq_abs] at hjp
    exact (Real.rpow_le_rpow_of_nonpos (by positivity) hle1 (by linarith)).trans
      (by simpa only [absBracket_apply] using hjp)
  rcases le_total 0 u with hu | hu
  · exact (hnonneg u hu).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (absBracket_rpow_nonneg _ _)) (by positivity))
  · have hneg := hnonneg (-u) (by linarith)
    rw [neg_sq, show -u - r = -(u - -r) by ring, absBracket_neg] at hneg
    exact hneg.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (absBracket_rpow_nonneg _ _)) (by positivity))

private lemma integrable_absBracket_sq_add_dom {q : ℝ} (hq : 1 / 2 < q) (b : ℝ) :
    Integrable (fun u : ℝ ↦ (2 : ℝ) ^ q *
      (absBracket (u - Real.sqrt (max (-b) 0)) ^ (-(2 * q)) +
        absBracket (u - -Real.sqrt (max (-b) 0)) ^ (-(2 * q)))) volume :=
  ((integrable_absBracket_rpow_neg (by linarith) _).add
    (integrable_absBracket_rpow_neg (by linarith) _)).const_mul _

private lemma integrable_absBracket_sq_add_rpow_neg {q : ℝ} (hq : 1 / 2 < q) (b : ℝ) :
    Integrable (fun u : ℝ ↦ absBracket (u ^ 2 + b) ^ (-q)) volume := by
  have hcont : Continuous (fun u : ℝ ↦ absBracket (u ^ 2 + b) ^ (-q)) :=
    (continuous_absBracket.comp ((continuous_pow 2).add continuous_const)).rpow_const fun _ ↦
      Or.inl (absBracket_ne_zero _)
  refine (integrable_absBracket_sq_add_dom hq b).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (absBracket_rpow_nonneg _ _)]
  exact absBracket_sq_add_rpow_neg_le (by linarith) b u

private lemma integral_absBracket_sq_add_rpow_neg_le {q : ℝ} (hq : 1 / 2 < q) (b : ℝ) :
    ∫ u : ℝ, absBracket (u ^ 2 + b) ^ (-q) ≤ (2 : ℝ) ^ (q + 2) / (2 * q - 1) := by
  have h2q : 1 < 2 * q := by linarith
  calc
    ∫ u : ℝ, absBracket (u ^ 2 + b) ^ (-q)
        ≤ ∫ u : ℝ, (2 : ℝ) ^ q *
            (absBracket (u - Real.sqrt (max (-b) 0)) ^ (-(2 * q)) +
              absBracket (u - -Real.sqrt (max (-b) 0)) ^ (-(2 * q))) :=
      integral_mono (integrable_absBracket_sq_add_rpow_neg hq b)
        (integrable_absBracket_sq_add_dom hq b) (absBracket_sq_add_rpow_neg_le (by linarith) b)
    _ = (2 : ℝ) ^ q * (2 / (2 * q - 1) + 2 / (2 * q - 1)) := by
      rw [integral_const_mul, integral_add (integrable_absBracket_rpow_neg h2q _)
          (integrable_absBracket_rpow_neg h2q _),
        integral_absBracket_rpow_neg h2q _, integral_absBracket_rpow_neg h2q _]
    _ = (2 : ℝ) ^ (q + 2) / (2 * q - 1) := by
      have h22 : (2 : ℝ) ^ (q + 2) = (2 : ℝ) ^ q * 4 := by
        rw [Real.rpow_add zero_lt_two]; norm_num
      rw [h22]; ring

private lemma quadratic_absBracket_eq (a₀ a₁ : ℝ) {a₂ : ℝ} (ha₂ : a₂ ≠ 0) (x : ℝ) :
    absBracket (a₀ + a₁ * x + a₂ * x ^ 2) =
      absBracket ((|a₂| ^ (1 / 2 : ℝ) * (x + a₁ / (2 * a₂))) ^ 2 +
        (if 0 < a₂ then (1 : ℝ) else -1) * (a₀ - a₁ ^ 2 / (4 * a₂))) := by
  have hs_sq : (|a₂| ^ (1 / 2 : ℝ)) ^ 2 = |a₂| := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (abs_nonneg a₂)]
  have hsign : (if 0 < a₂ then (1 : ℝ) else -1) * |a₂| = a₂ := by
    split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) ha₂)]; ring
  have hsign_sq : (if 0 < a₂ then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
  have habs_sign : |if 0 < a₂ then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
  have hlin : a₀ + a₁ * x + a₂ * x ^ 2 =
      (if 0 < a₂ then (1 : ℝ) else -1) *
        ((|a₂| ^ (1 / 2 : ℝ) * (x + a₁ / (2 * a₂))) ^ 2 +
          (if 0 < a₂ then (1 : ℝ) else -1) * (a₀ - a₁ ^ 2 / (4 * a₂))) := by
    rw [mul_pow, hs_sq, mul_add, ← mul_assoc, hsign, ← mul_assoc, ← sq, hsign_sq, one_mul]
    field_simp; ring
  rw [absBracket_apply, absBracket_apply, hlin, abs_mul, habs_sign, one_mul]

/-- For every $q > 1/2$ and every quadratic polynomial $a_0 + a_1 x + a_2 x^2$ with $a_2 \ne 0$,
the function $x \mapsto \langle a_0 + a_1 x + a_2 x^2 \rangle^{-q}$ is Lebesgue integrable on
$\mathbb{R}$. -/
theorem integrable_absBracket_quadratic {q : ℝ} (hq : 1 / 2 < q) (a₀ a₁ : ℝ) {a₂ : ℝ}
    (ha₂ : a₂ ≠ 0) :
    Integrable (fun x : ℝ ↦ absBracket (a₀ + a₁ * x + a₂ * x ^ 2) ^ (-q)) volume := by
  set s := |a₂| ^ (1 / 2 : ℝ)
  set b := (if 0 < a₂ then (1 : ℝ) else -1) * (a₀ - a₁ ^ 2 / (4 * a₂))
  have hs_ne : s ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr ha₂) _).ne'
  have h3 : Integrable (fun x : ℝ ↦ absBracket ((s * (x + a₁ / (2 * a₂))) ^ 2 + b) ^ (-q))
      volume :=
    ((integrable_absBracket_sq_add_rpow_neg hq b).comp_mul_left' hs_ne).comp_add_right
      (a₁ / (2 * a₂))
  refine h3.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [quadratic_absBracket_eq a₀ a₁ ha₂ x]

/-- Bekiranov–Ogawa–Ponce (1998) quadratic bracket integral inequality: for every $q > 1/2$, there
exists $c > 0$ depending only on $q$ such that for all $a_0, a_1, a_2 \in \mathbb{R}$ with
$a_2 \ne 0$,
$|a_2|^{1/2} \int_{\mathbb{R}} \langle a_0 + a_1 x + a_2 x^2 \rangle^{-q}\,dx \le c$. -/
theorem exists_mul_integral_absBracket_quadratic_le {q : ℝ} (hq : 1 / 2 < q) :
    ∃ c > 0, ∀ a₀ a₁ a₂ : ℝ, a₂ ≠ 0 →
      |a₂| ^ (1 / 2 : ℝ) * ∫ x : ℝ, absBracket (a₀ + a₁ * x + a₂ * x ^ 2) ^ (-q) ≤ c := by
  refine ⟨(2 : ℝ) ^ (q + 2) / (2 * q - 1), div_pos (by positivity) (by linarith),
    fun a₀ a₁ a₂ ha₂ ↦ ?_⟩
  set s := |a₂| ^ (1 / 2 : ℝ)
  set b := (if 0 < a₂ then (1 : ℝ) else -1) * (a₀ - a₁ ^ 2 / (4 * a₂))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (abs_pos.mpr ha₂) _
  have hrewrite : (∫ x : ℝ, absBracket (a₀ + a₁ * x + a₂ * x ^ 2) ^ (-q)) =
      s⁻¹ * ∫ u : ℝ, absBracket (u ^ 2 + b) ^ (-q) := by
    have hcongr : (fun x : ℝ ↦ absBracket (a₀ + a₁ * x + a₂ * x ^ 2) ^ (-q)) =
        fun x : ℝ ↦ absBracket ((s * (x + a₁ / (2 * a₂))) ^ 2 + b) ^ (-q) := by
      ext x; rw [quadratic_absBracket_eq a₀ a₁ ha₂ x]
    rw [hcongr,
      integral_add_right_eq_self (fun x : ℝ ↦ absBracket ((s * x) ^ 2 + b) ^ (-q))
        (a₁ / (2 * a₂)),
      Measure.integral_comp_mul_left (fun u : ℝ ↦ absBracket (u ^ 2 + b) ^ (-q)) s,
      smul_eq_mul, abs_inv, abs_of_pos hs_pos]
  rw [hrewrite, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
  exact integral_absBracket_sq_add_rpow_neg_le hq b

/-- Uniform quadratic bracket integral bound under a positive lower bound $m \le |a_2|$: for
$q > 1/2$ and $m > 0$, there exists $c > 0$ depending only on $(q, m)$ such that
$\int_{\mathbb{R}} \langle a_0 + a_1 x + a_2 x^2 \rangle^{-q}\,dx \le c$ whenever
$m \le |a_2|$. -/
theorem exists_integral_absBracket_quadratic_le_of_le_abs {q m : ℝ} (hq : 1 / 2 < q) (hm : 0 < m) :
    ∃ c > 0, ∀ a₀ a₁ a₂ : ℝ, m ≤ |a₂| →
      ∫ x : ℝ, absBracket (a₀ + a₁ * x + a₂ * x ^ 2) ^ (-q) ≤ c := by
  obtain ⟨C, hC_pos, hC⟩ := exists_mul_integral_absBracket_quadratic_le hq
  refine ⟨C / m ^ (1 / 2 : ℝ), by positivity, fun a₀ a₁ a₂ hma₂ ↦ ?_⟩
  have ha₂ : a₂ ≠ 0 := abs_pos.mp (hm.trans_le hma₂)
  rw [le_div_iff₀' (Real.rpow_pos_of_pos hm _)]
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm.le hma₂ (by norm_num))
    (integral_nonneg fun _ ↦ absBracket_rpow_nonneg _ _)).trans (hC a₀ a₁ a₂ ha₂)

/-- `ℝ≥0∞` Lebesgue integral counterpart of the uniform quadratic bracket integral bound under a
positive lower bound $m \le |a_2|$. -/
theorem exists_lintegral_absBracket_quadratic_le_of_le_abs {q m : ℝ} (hq : 1 / 2 < q)
    (hm : 0 < m) :
    ∃ c > 0, ∀ a₀ a₁ a₂ : ℝ, m ≤ |a₂| →
      ∫⁻ x : ℝ, ENNReal.ofReal (absBracket (a₀ + a₁ * x + a₂ * x ^ 2) ^ (-q)) ≤
        ENNReal.ofReal c := by
  obtain ⟨c, hc_pos, hc⟩ := exists_integral_absBracket_quadratic_le_of_le_abs hq hm
  refine ⟨c, hc_pos, fun a₀ a₁ a₂ hma₂ ↦ ?_⟩
  have ha₂ : a₂ ≠ 0 := abs_pos.mp (hm.trans_le hma₂)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_absBracket_quadratic hq a₀ a₁ ha₂)
      (Eventually.of_forall fun _ ↦ absBracket_rpow_nonneg _ _)]
  exact ENNReal.ofReal_le_ofReal (hc a₀ a₁ a₂ hma₂)

/-- Degenerate quadratic counterexample: when $a_1 = a_2 = 0$, the integrand
$x \mapsto \langle a_0 + 0 \cdot x + 0 \cdot x^2 \rangle^{-q}$ is a strictly positive constant and
is therefore not Lebesgue integrable on $\mathbb{R}$. -/
theorem not_integrable_absBracket_quadratic_zero (q a₀ : ℝ) :
    ¬ Integrable (fun x : ℝ ↦ absBracket (a₀ + 0 * x + 0 * x ^ 2) ^ (-q)) volume := by
  have hconst : (fun x : ℝ ↦ absBracket (a₀ + 0 * x + 0 * x ^ 2) ^ (-q)) =
      fun _ : ℝ ↦ absBracket a₀ ^ (-q) := by ext x; simp only [zero_mul, add_zero]
  rw [hconst, integrable_const_iff]
  push Not
  exact ⟨(absBracket_rpow_pos a₀ (-q)).ne',
    fun _ ↦ (measure_ne_top volume (univ : Set ℝ)) Real.volume_univ⟩

/-- Sharpness of the $|a_2|^{-1/2}$ scaling factor in the quadratic bracket integral: for every
$q > 1/2$, no uniform constant $c > 0$ bounds
$\int_{\mathbb{R}} \langle a_0 + a_1 x + a_2 x^2 \rangle^{-q}\,dx$ over all $a_2 \ne 0$. -/
theorem not_exists_integral_absBracket_quadratic_le_const {q : ℝ} (hq : 1 / 2 < q) :
    ¬ ∃ c > 0, ∀ a₀ a₁ a₂ : ℝ, a₂ ≠ 0 →
      ∫ x : ℝ, absBracket (a₀ + a₁ * x + a₂ * x ^ 2) ^ (-q) ≤ c := by
  rintro ⟨c, hc_pos, hc⟩
  let L : ℝ := (c + 1) * (2 : ℝ) ^ q
  have hL_pos : 0 < L := by positivity
  let a₂ : ℝ := L⁻¹ ^ 2
  have ha₂_pos : 0 < a₂ := by positivity
  have hspec := hc 0 0 a₂ ha₂_pos.ne'
  simp only [zero_add, zero_mul] at hspec
  have hint : Integrable (fun x : ℝ ↦ absBracket (a₂ * x ^ 2) ^ (-q)) volume := by
    simpa only [zero_add, zero_mul] using integrable_absBracket_quadratic hq 0 0 ha₂_pos.ne'
  have hsub := setIntegral_le_integral (s := Ioc 0 L) hint
    (Eventually.of_forall fun _ ↦ absBracket_rpow_nonneg _ _)
  have hlow : (∫ x in Ioc 0 L, (2 : ℝ) ^ (-q)) ≤
      ∫ x in Ioc 0 L, absBracket (a₂ * x ^ 2) ^ (-q) := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Ioc
      fun x hx ↦ ?_
    have hx_le : a₂ * x ^ 2 ≤ 1 := by
      have hx2 : x ^ 2 ≤ L ^ 2 := by nlinarith [hx.1, hx.2]
      calc
        a₂ * x ^ 2 ≤ L⁻¹ ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left hx2 (by positivity)
        _ = (L⁻¹ * L) ^ 2 := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hL_pos.ne', one_pow]
    have hbr : absBracket (a₂ * x ^ 2) ≤ 2 := by
      rw [absBracket_apply, abs_of_nonneg (by positivity)]; linarith
    exact Real.rpow_le_rpow_of_nonpos (absBracket_pos _) hbr (by linarith)
  have hconst_eval : (∫ _ in Ioc 0 L, (2 : ℝ) ^ (-q)) = c + 1 := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hL_pos.le, smul_eq_mul]
    dsimp only [L]
    rw [mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, mul_one]
  rw [hconst_eval] at hlow
  linarith

end QuadraticBracket

/-! ### Fractional-Leibniz bracket splitting -/

section BracketSplitting

/-- Fractional-Leibniz bracket splitting: for all $s \le s'$ and all $\xi, \xi_1 \in \mathbb{R}$,
$\langle \xi \rangle^{s'} \le 2^{s' - s} (\langle \xi \rangle^s \langle \xi_1 \rangle^{s' - s} +
\langle \xi \rangle^s \langle \xi - \xi_1 \rangle^{s' - s})$. -/
theorem absBracket_rpow_le_two_rpow_mul_add {s s' : ℝ} (hss' : s ≤ s') (ξ ξ₁ : ℝ) :
    absBracket ξ ^ s' ≤
      (2 : ℝ) ^ (s' - s) *
        (absBracket ξ ^ s * absBracket ξ₁ ^ (s' - s) +
          absBracket ξ ^ s * absBracket (ξ - ξ₁) ^ (s' - s)) := by
  have hd : 0 ≤ s' - s := sub_nonneg.mpr hss'
  have hmax : absBracket ξ ≤ 2 * max (absBracket ξ₁) (absBracket (ξ - ξ₁)) := by
    have hsum : absBracket ξ ≤ absBracket ξ₁ + absBracket (ξ - ξ₁) := by
      simpa only [add_sub_cancel] using absBracket_add_le ξ₁ (ξ - ξ₁)
    linarith [le_max_left (absBracket ξ₁) (absBracket (ξ - ξ₁)),
      le_max_right (absBracket ξ₁) (absBracket (ξ - ξ₁))]
  have hrpow : absBracket ξ ^ (s' - s) ≤
      (2 : ℝ) ^ (s' - s) * (absBracket ξ₁ ^ (s' - s) + absBracket (ξ - ξ₁) ^ (s' - s)) := by
    calc
      absBracket ξ ^ (s' - s)
          ≤ (2 * max (absBracket ξ₁) (absBracket (ξ - ξ₁))) ^ (s' - s) :=
        Real.rpow_le_rpow (absBracket_nonneg _) hmax hd
      _ = (2 : ℝ) ^ (s' - s) * max (absBracket ξ₁) (absBracket (ξ - ξ₁)) ^ (s' - s) :=
        Real.mul_rpow zero_le_two (le_trans (absBracket_nonneg _) (le_max_left _ _))
      _ ≤ (2 : ℝ) ^ (s' - s) * (absBracket ξ₁ ^ (s' - s) + absBracket (ξ - ξ₁) ^ (s' - s)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases max_choice (absBracket ξ₁) (absBracket (ξ - ξ₁)) with h1 | h2
        · rw [h1]; linarith [absBracket_rpow_nonneg (ξ - ξ₁) (s' - s)]
        · rw [h2]; linarith [absBracket_rpow_nonneg ξ₁ (s' - s)]
  calc
    absBracket ξ ^ s' = absBracket ξ ^ s * absBracket ξ ^ (s' - s) := by
      rw [← Real.rpow_add (absBracket_pos _), add_sub_cancel]
    _ ≤ absBracket ξ ^ s *
          ((2 : ℝ) ^ (s' - s) * (absBracket ξ₁ ^ (s' - s) + absBracket (ξ - ξ₁) ^ (s' - s))) :=
      mul_le_mul_of_nonneg_left hrpow (absBracket_rpow_nonneg ξ s)
    _ = (2 : ℝ) ^ (s' - s) *
          (absBracket ξ ^ s * absBracket ξ₁ ^ (s' - s) +
            absBracket ξ ^ s * absBracket (ξ - ξ₁) ^ (s' - s)) := by ring

/-- Sharp constant-$1$ bracket splitting for $0 \le s' - s \le 1$: for all $\xi, \xi_1 \in
\mathbb{R}$,
$\langle \xi \rangle^{s'} \le \langle \xi \rangle^s \langle \xi_1 \rangle^{s' - s} +
\langle \xi \rangle^s \langle \xi - \xi_1 \rangle^{s' - s}$. -/
theorem absBracket_rpow_le_add_of_sub_le_one {s s' : ℝ} (h0 : s ≤ s') (h1 : s' - s ≤ 1)
    (ξ ξ₁ : ℝ) :
    absBracket ξ ^ s' ≤
      absBracket ξ ^ s * absBracket ξ₁ ^ (s' - s) +
        absBracket ξ ^ s * absBracket (ξ - ξ₁) ^ (s' - s) := by
  have hd0 : 0 ≤ s' - s := sub_nonneg.mpr h0
  have hle_sum : absBracket ξ ≤ absBracket ξ₁ + absBracket (ξ - ξ₁) := by
    simpa only [add_sub_cancel] using absBracket_add_le ξ₁ (ξ - ξ₁)
  have hsub : absBracket ξ ^ (s' - s) ≤
      absBracket ξ₁ ^ (s' - s) + absBracket (ξ - ξ₁) ^ (s' - s) :=
    (Real.rpow_le_rpow (absBracket_nonneg _) hle_sum hd0).trans
      (Real.rpow_add_le_add_rpow (absBracket_nonneg _) (absBracket_nonneg _) hd0 h1)
  calc
    absBracket ξ ^ s' = absBracket ξ ^ s * absBracket ξ ^ (s' - s) := by
      rw [← Real.rpow_add (absBracket_pos _), add_sub_cancel]
    _ ≤ absBracket ξ ^ s * (absBracket ξ₁ ^ (s' - s) + absBracket (ξ - ξ₁) ^ (s' - s)) :=
      mul_le_mul_of_nonneg_left hsub (absBracket_rpow_nonneg ξ s)
    _ = absBracket ξ ^ s * absBracket ξ₁ ^ (s' - s) +
          absBracket ξ ^ s * absBracket (ξ - ξ₁) ^ (s' - s) := by ring

/-- Failure of the constant-$1$ bracket splitting whenever $s' - s > 1$: for every $s, s' \in
\mathbb{R}$ with $1 < s' - s$, there exist $\xi, \xi_1 \in \mathbb{R}$ violating
$\langle \xi \rangle^{s'} \le \langle \xi \rangle^s \langle \xi_1 \rangle^{s' - s} +
\langle \xi \rangle^s \langle \xi - \xi_1 \rangle^{s' - s}$. -/
theorem not_forall_absBracket_rpow_le_add_of_one_lt_sub {s s' : ℝ} (h1 : 1 < s' - s) :
    ¬ ∀ ξ ξ₁ : ℝ, absBracket ξ ^ s' ≤
      absBracket ξ ^ s * absBracket ξ₁ ^ (s' - s) +
        absBracket ξ ^ s * absBracket (ξ - ξ₁) ^ (s' - s) := by
  intro hall
  let d : ℝ := s' - s
  let θ : ℝ := (2 : ℝ) ^ d⁻¹
  have hθ_lt : θ < 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (inv_lt_one_of_one_lt₀ h1)
  have hθ1 : 1 < θ := Real.one_lt_rpow one_lt_two (inv_pos.mpr (by linarith))
  let R : ℝ := 1 / (2 - θ)
  have hR_pos : 0 < R := div_pos zero_lt_one (by linarith)
  have hsub : (2 - θ) * R = 1 := mul_one_div_cancel (by linarith)
  have hlin : θ * absBracket R < absBracket (2 * R) := by
    rw [absBracket_apply, absBracket_apply, abs_of_pos hR_pos, abs_of_pos (by positivity)]
    nlinarith
  have hrpow : 2 * absBracket R ^ d < absBracket (2 * R) ^ d := by
    calc
      2 * absBracket R ^ d = θ ^ d * absBracket R ^ d := by
        rw [← Real.rpow_mul zero_le_two, inv_mul_cancel₀ (by linarith), Real.rpow_one]
      _ = (θ * absBracket R) ^ d := (Real.mul_rpow (by linarith) (absBracket_nonneg _)).symm
      _ < absBracket (2 * R) ^ d :=
        Real.rpow_lt_rpow (mul_nonneg (by linarith) (absBracket_nonneg _)) hlin (by linarith)
  have hspec := hall (2 * R) R
  have hsplit : absBracket (2 * R) ^ s' = absBracket (2 * R) ^ s * absBracket (2 * R) ^ d := by
    rw [← Real.rpow_add (absBracket_pos _), add_sub_cancel]
  rw [show 2 * R - R = R by ring, hsplit] at hspec
  nlinarith [absBracket_rpow_pos (2 * R) s]

end BracketSplitting

end MeasureTheory
