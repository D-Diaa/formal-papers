/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.NumericalAnalysis.Interpolation.SincInterpolation

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Mellin–Fejér Kernels

Develops the Mellin–Fejér kernel family `PaperLib.Real.mellinFejer` (and its canonical
specialization `PaperLib.Real.mellinFejerPi0`) on $(0, \infty)$ under standard Lean axioms, built
directly on the canonical normalized sinc kernel `PaperLib.SincInterpolation.normalizedSinc` from
`PaperLib.NumericalAnalysis.Interpolation.SincInterpolation`. Proves continuity, nonnegativity,
unit Haar mass on $(0, \infty)$ with respect to $\mathrm{d}z / z$, finiteness of fractional
continuous logarithmic moments of order $\alpha \in [0, 1)$, and divergence of the first
continuous logarithmic moment ($\alpha = 1$) of $F_\pi^0$.

## Main definitions

* `PaperLib.Real.mellinFejer`: Mellin–Fejér kernel $F_\beta^t(z)$ with bandwidth $\beta$ and
  shift $t$.
* `PaperLib.Real.mellinFejerPi0`: canonical specialization $F_\pi^0(z)$.

## Main results

* `PaperLib.Real.mellinFejer_zero_eq_of_pos`, `PaperLib.Real.mellinFejerPi0_eq`,
  `PaperLib.Real.continuousOn_mellinFejer_zero`, `PaperLib.Real.mellinFejer_zero_nonneg`,
  `PaperLib.Real.continuousOn_mellinFejerPi0`, `PaperLib.Real.mellinFejerPi0_nonneg`: closed
  forms, continuity, and nonnegativity of $F_\beta^0$ and $F_\pi^0$ on $(0, \infty)$.
* `PaperLib.MeasureTheory.integrableOn_mellinFejer_zero_div`,
  `PaperLib.MeasureTheory.integral_mellinFejer_zero_div`,
  `PaperLib.MeasureTheory.integrableOn_mellinFejerPi0_div`,
  `PaperLib.MeasureTheory.integral_mellinFejerPi0_div`: Haar integrability and unit mass on
  $(0, \infty)$ with respect to $\mathrm{d}z / z$.
* `PaperLib.MeasureTheory.integrableOn_mellinFejer_zero_mul_rpow_div`,
  `PaperLib.MeasureTheory.integrableOn_mellinFejerPi0_mul_rpow_div`: finiteness of fractional
  logarithmic moments of order $\alpha \in [0, 1)$.
* `PaperLib.MeasureTheory.not_integrableOn_mellinFejerPi0_mul_log_div`: divergence of the first
  continuous logarithmic moment ($\alpha = 1$) of $F_\pi^0$.

## References

* P. L. Butzer and H. Berens, *Semi-Groups of Operators and Approximation*, Grundlehren der
  mathematischen Wissenschaften, Vol. 145, Springer, 1967, doi:10.1007/978-3-642-46066-1.
* P. L. Butzer and S. Jansche, *A direct approach to the Mellin transform*, J. Fourier Anal. Appl.
  3 (1997), 325–376, doi:10.1007/bf02649101.
* F. Stenger, *Handbook of Sinc Numerical Methods*, CRC Press, 2010, doi:10.1201/b10375.
* C. Bardaro and I. Mantellini, *A note on the Voronovskaja theorem for Mellin–Fejér convolution
  operators*, Appl. Math. Lett. 24 (2011), 2064–2067, doi:10.1016/j.aml.2011.05.043.
-/

public section

namespace PaperLib.Real

open PaperLib.SincInterpolation
open scoped _root_.Real

/-- The Mellin–Fejér kernel $F_\beta^t(z) = \frac{\beta}{2\pi z^t}
(\mathrm{sinc}(\beta \log \sqrt{z}))^2$ with bandwidth $\beta$ and shift $t$. -/
noncomputable def mellinFejer (β t : ℝ) (z : ℝ) : ℝ :=
  (β / (2 * π * z ^ t)) * (normalizedSinc (β * _root_.Real.log (_root_.Real.sqrt z) / π)) ^ 2

/-- Definitional unfolding of `mellinFejer`. -/
theorem mellinFejer_def (β t : ℝ) (z : ℝ) :
    mellinFejer β t z =
      (β / (2 * π * z ^ t)) *
        (normalizedSinc (β * _root_.Real.log (_root_.Real.sqrt z) / π)) ^ 2 := by
  rfl

/-- The canonical Mellin–Fejér kernel $F_\pi^0(z)$ obtained at $\beta = \pi$ and $t = 0$. -/
noncomputable def mellinFejerPi0 (z : ℝ) : ℝ := mellinFejer π 0 z

/-- Definitional unfolding of `mellinFejerPi0`. -/
theorem mellinFejerPi0_def (z : ℝ) : mellinFejerPi0 z = mellinFejer π 0 z := by rfl

/-- Simplified closed form of $F_\beta^0(z)$ for $z > 0$:
`mellinFejer β 0 z = (β / (2 * π)) * (normalizedSinc (β * Real.log z / (2 * π))) ^ 2`. -/
theorem mellinFejer_zero_eq_of_pos (β : ℝ) {z : ℝ} (hz : 0 < z) :
    mellinFejer β 0 z =
      (β / (2 * π)) * (normalizedSinc (β * _root_.Real.log z / (2 * π))) ^ 2 := by
  rw [mellinFejer_def, _root_.Real.rpow_zero, mul_one, _root_.Real.log_sqrt hz.le]; congr 3; ring

/-- Simplified closed form of $F_\pi^0(z)$ for $z > 0$:
`mellinFejerPi0 z = (1 / 2) * (normalizedSinc (Real.log z / 2)) ^ 2`. -/
theorem mellinFejerPi0_eq {z : ℝ} (hz : 0 < z) :
    mellinFejerPi0 z = (1 / 2) * (normalizedSinc (_root_.Real.log z / 2)) ^ 2 := by
  rw [mellinFejerPi0_def, mellinFejer_zero_eq_of_pos π hz]
  congr 1; · field_simp [_root_.Real.pi_ne_zero]
  · congr 2; field_simp [_root_.Real.pi_ne_zero]

/-- For every $\beta \in \mathbb{R}$, $F_\beta^0$ is continuous on $(0, \infty)$. -/
@[fun_prop] theorem continuousOn_mellinFejer_zero (β : ℝ) :
    ContinuousOn (mellinFejer β 0) (Set.Ioi 0) := by
  refine ContinuousOn.congr ?_ (fun _ hz ↦ mellinFejer_zero_eq_of_pos β hz)
  refine continuousOn_const.mul
    (ContinuousOn.pow (continuous_normalizedSinc.comp_continuousOn ?_) 2)
  exact (continuousOn_const.mul
    (_root_.Real.continuousOn_log.mono fun _ hz ↦ ne_of_gt hz)).div_const _

/-- For $\beta > 0$ and $z > 0$, the Mellin–Fejér kernel $F_\beta^0(z)$ is nonnegative. -/
theorem mellinFejer_zero_nonneg {β : ℝ} (hβ : 0 < β) {z : ℝ} (hz : 0 < z) :
    0 ≤ mellinFejer β 0 z := by rw [mellinFejer_zero_eq_of_pos β hz]; positivity

/-- Continuity of the canonical Mellin–Fejér kernel $F_\pi^0$ on $(0, \infty)$. -/
@[fun_prop] theorem continuousOn_mellinFejerPi0 : ContinuousOn mellinFejerPi0 (Set.Ioi 0) :=
  continuousOn_mellinFejer_zero π

/-- Nonnegativity of $F_\pi^0(z)$ for $z > 0$. -/
theorem mellinFejerPi0_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ mellinFejerPi0 z :=
  mellinFejer_zero_nonneg _root_.Real.pi_pos hz

end PaperLib.Real

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory _root_.Real Set Filter
open PaperLib.Real PaperLib.SincInterpolation
open scoped ENNReal Topology

private lemma integrable_sq_normalizedSinc :
    Integrable (fun x : ℝ ↦ (normalizedSinc x) ^ 2) volume := by
  have h := integrable_normalizedSinc_mul_sub 0 0
  simpa only [sub_zero, zero_sub, normalizedSinc_neg, ← sq] using h

private lemma integrable_of_even_Ioi {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hcont : Continuous f) (hpos : IntegrableOn f (Set.Ioi 1) volume) :
    Integrable f volume := by
  have hint_mid : IntegrableOn f (Set.Icc (-1) 1) volume :=
    hcont.continuousOn.integrableOn_Icc
  have hint_neg : IntegrableOn f (Set.Iio (-1)) volume := by
    have hemb : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hemb.integrableOn_map_iff,
      show (fun x : ℝ ↦ -x) ⁻¹' Set.Iio (-1 : ℝ) = Set.Ioi 1 by ext x; simp]
    exact hpos.congr_fun (fun x _ ↦ (heven x).symm) measurableSet_Ioi
  have huniv : (Set.Iio (-1 : ℝ) ∪ Set.Icc (-1) 1) ∪ Set.Ioi 1 = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge x (-1) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · exact (le_or_gt x 1).imp (fun h2 ↦ Or.inr ⟨h1, h2⟩) id
  rw [← integrableOn_univ, ← huniv]
  exact (hint_neg.union hint_mid).union hpos

/-- For $\beta > 0$, $F_\beta^0$ is integrable with respect to $\mathrm{d}z / z$ on
$(0, \infty)$. -/
theorem integrableOn_mellinFejer_zero_div {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun z : ℝ ↦ mellinFejer β 0 z / z) (Set.Ioi 0) volume := by
  set c : ℝ := β / (2 * _root_.Real.pi)
  have heq : Set.EqOn (fun z : ℝ ↦ mellinFejer β 0 z / z)
      (fun z : ℝ ↦ z⁻¹ • (fun x : ℝ ↦ c * (normalizedSinc (c * x)) ^ 2) (_root_.Real.log z))
      (Set.Ioi 0) := fun z hz ↦ by
    dsimp only [c]
    rw [mellinFejer_zero_eq_of_pos β hz, smul_eq_mul, div_eq_inv_mul, mul_div_right_comm]
  rw [integrableOn_congr_fun heq measurableSet_Ioi,
    integrableOn_comp_log_Ioi_zero (fun x : ℝ ↦ c * (normalizedSinc (c * x)) ^ 2)]
  exact (integrable_sq_normalizedSinc.comp_mul_left'
    (div_ne_zero hβ.ne' (mul_ne_zero two_ne_zero _root_.Real.pi_ne_zero))).const_mul c

/-- For $\beta > 0$, $F_\beta^0$ has unit Haar integral on $(0, \infty)$:
$\int_0^\infty F_\beta^0(z)\,\frac{\mathrm{d}z}{z} = 1$. -/
theorem integral_mellinFejer_zero_div {β : ℝ} (hβ : 0 < β) :
    (∫ z in Set.Ioi (0 : ℝ), mellinFejer β 0 z / z) = 1 := by
  set c : ℝ := β / (2 * _root_.Real.pi)
  have hcpos : 0 < c := div_pos hβ (mul_pos two_pos _root_.Real.pi_pos)
  have heq : Set.EqOn (fun z : ℝ ↦ mellinFejer β 0 z / z)
      (fun z : ℝ ↦ z⁻¹ • (c * (normalizedSinc (c * _root_.Real.log z)) ^ 2)) (Set.Ioi 0) :=
    fun z hz ↦ by
      dsimp only; rw [mellinFejer_zero_eq_of_pos β hz, smul_eq_mul, div_eq_inv_mul]
      simp only [c, mul_div_right_comm]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_comp_log_Ioi_zero (fun x : ℝ ↦ c * (normalizedSinc (c * x)) ^ 2),
    integral_const_mul, Measure.integral_comp_mul_left (fun y : ℝ ↦ (normalizedSinc y) ^ 2) c,
    abs_of_pos (inv_pos.mpr hcpos), smul_eq_mul, integral_normalizedSinc_sq, mul_one,
    mul_inv_cancel₀ hcpos.ne']

/-- For $\beta > 0$ and $0 \le \alpha < 1$, the fractional logarithmic moment
$|F_\beta^0(z)|\,|\log z|^\alpha / z$ is Lebesgue integrable on $(0, \infty)$. -/
theorem integrableOn_mellinFejer_zero_mul_rpow_div {β α : ℝ} (hβ : 0 < β) (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    IntegrableOn (fun z : ℝ ↦ |mellinFejer β 0 z| * |_root_.Real.log z| ^ α / z)
      (Set.Ioi 0) volume := by
  set c : ℝ := β / (2 * _root_.Real.pi)
  have hcpos : 0 < c := div_pos hβ (mul_pos two_pos _root_.Real.pi_pos)
  set φ : ℝ → ℝ := fun x ↦ c * (normalizedSinc (c * x)) ^ 2 * |x| ^ α
  have heq : Set.EqOn (fun z : ℝ ↦ |mellinFejer β 0 z| * |_root_.Real.log z| ^ α / z)
      (fun z : ℝ ↦ z⁻¹ • φ (_root_.Real.log z)) (Set.Ioi 0) := fun z hz ↦ by
    dsimp only [φ]
    rw [abs_of_nonneg (mellinFejer_zero_nonneg hβ hz), mellinFejer_zero_eq_of_pos β hz,
      smul_eq_mul, div_eq_inv_mul]
    simp only [c, mul_div_right_comm]
  rw [integrableOn_congr_fun heq measurableSet_Ioi, integrableOn_comp_log_Ioi_zero φ]
  have hφ_cont : Continuous φ :=
    (continuous_const.mul
      ((continuous_normalizedSinc.comp (continuous_const.mul continuous_id)).pow 2)).mul
      (continuous_abs.rpow_const fun _ ↦ Or.inr hα0)
  have hint_pos : IntegrableOn φ (Set.Ioi 1) volume := by
    have hdom : IntegrableOn (fun x : ℝ ↦ (c * (_root_.Real.pi * c)⁻¹ ^ 2) * x ^ (α - 2))
        (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    refine hdom.mono' hφ_cont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := lt_trans zero_lt_one hx
    have hns : (normalizedSinc (c * x)) ^ 2 ≤ (_root_.Real.pi * c)⁻¹ ^ 2 * x ^ (-2 : ℝ) := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _)
        (abs_normalizedSinc_le_inv_pi_mul_abs (mul_ne_zero hcpos.ne' hxpos.ne')) 2
      have hpow : x⁻¹ ^ 2 = x ^ (-2 : ℝ) := by
        rw [inv_pow, ← _root_.Real.rpow_natCast x 2, ← _root_.Real.rpow_neg hxpos.le]; norm_cast
      calc
        (normalizedSinc (c * x)) ^ 2 = |normalizedSinc (c * x)| ^ 2 := (sq_abs _).symm
        _ ≤ (_root_.Real.pi * |c * x|)⁻¹ ^ 2 := h2
        _ = (_root_.Real.pi * c)⁻¹ ^ 2 * x⁻¹ ^ 2 := by
            rw [abs_mul, abs_of_pos hcpos, abs_of_pos hxpos, ← mul_assoc, mul_inv, mul_pow]
        _ = (_root_.Real.pi * c)⁻¹ ^ 2 * x ^ (-2 : ℝ) := by rw [hpow]
    rw [_root_.Real.norm_eq_abs, abs_of_nonneg (by dsimp only [φ]; positivity)]
    dsimp only [φ]; rw [abs_of_pos hxpos]
    calc
      c * normalizedSinc (c * x) ^ 2 * x ^ α
        ≤ c * ((_root_.Real.pi * c)⁻¹ ^ 2 * x ^ (-2 : ℝ)) * x ^ α := by gcongr
      _ = (c * (_root_.Real.pi * c)⁻¹ ^ 2) * (x ^ (-2 : ℝ) * x ^ α) := by ring
      _ = (c * (_root_.Real.pi * c)⁻¹ ^ 2) * x ^ (α - 2) := by
          rw [← _root_.Real.rpow_add hxpos]; ring_nf
  exact integrable_of_even_Ioi (fun x ↦ by simp [φ, mul_neg]) hφ_cont hint_pos

/-- Integrability of $F_\pi^0(z) / z$ on $(0, \infty)$. -/
theorem integrableOn_mellinFejerPi0_div :
    IntegrableOn (fun z : ℝ ↦ mellinFejerPi0 z / z) (Set.Ioi 0) volume :=
  integrableOn_mellinFejer_zero_div _root_.Real.pi_pos

/-- Unit Haar integral of $F_\pi^0$: $\int_0^\infty F_\pi^0(z)\,\frac{\mathrm{d}z}{z} = 1$. -/
theorem integral_mellinFejerPi0_div :
    (∫ z in Set.Ioi (0 : ℝ), mellinFejerPi0 z / z) = 1 :=
  integral_mellinFejer_zero_div _root_.Real.pi_pos

/-- Fractional logarithmic moment integrability of $F_\pi^0$ for $0 \le \alpha < 1$. -/
theorem integrableOn_mellinFejerPi0_mul_rpow_div {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IntegrableOn (fun z : ℝ ↦ |mellinFejerPi0 z| * |_root_.Real.log z| ^ α / z)
      (Set.Ioi 0) volume :=
  integrableOn_mellinFejer_zero_mul_rpow_div _root_.Real.pi_pos hα0 hα1

private lemma sin_add_nat_mul_pi_sq (m : ℕ) (x : ℝ) :
    (_root_.Real.sin (x + (m : ℝ) * _root_.Real.pi)) ^ 2 = (_root_.Real.sin x) ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
      push_cast
      rw [show x + ((k : ℝ) + 1) * _root_.Real.pi =
          (x + (k : ℝ) * _root_.Real.pi) + _root_.Real.pi by ring,
        _root_.Real.sin_add_pi, neg_sq, ih]

private lemma half_le_sin_sq_of_mem_Ioc {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (_root_.Real.pi / 4) (3 * _root_.Real.pi / 4)) :
    (1 / 2 : ℝ) ≤ (_root_.Real.sin θ) ^ 2 := by
  let ψ : ℝ := 2 * θ - _root_.Real.pi / 2
  have hsin_nn : 0 ≤ _root_.Real.sin ψ :=
    _root_.Real.sin_nonneg_of_mem_Icc
      ⟨by dsimp [ψ]; linarith [hθ.1], by dsimp [ψ]; linarith [hθ.2]⟩
  have hcos2 : _root_.Real.cos (2 * θ) = -_root_.Real.sin ψ := by
    rw [show 2 * θ = ψ + _root_.Real.pi / 2 by dsimp [ψ]; ring, _root_.Real.cos_add,
      _root_.Real.cos_pi_div_two, _root_.Real.sin_pi_div_two]; ring
  linarith [_root_.Real.sin_sq θ, _root_.Real.cos_two_mul θ]

private lemma harmonic_dyadic_lower_bound :
    ∀ k : ℕ, (k : ℝ) / 2 ≤ ∑ m ∈ Finset.range (2 ^ k), 1 / ((m : ℝ) + 1)
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, show 2 ^ k * 2 = 2 ^ k + 2 ^ k by ring, Finset.sum_range_add]
      have htail : (1 / 2 : ℝ) ≤
          ∑ i ∈ Finset.range (2 ^ k), 1 / (((2 ^ k : ℕ) : ℝ) + (i : ℝ) + 1) := by
        have hterm : ∀ i ∈ Finset.range (2 ^ k),
            1 / (2 * ((2 ^ k : ℕ) : ℝ)) ≤ 1 / (((2 ^ k : ℕ) : ℝ) + (i : ℝ) + 1) := fun i hi ↦ by
          have hi_lt : (i : ℝ) + 1 ≤ ((2 ^ k : ℕ) : ℝ) := by
            exact_mod_cast (Finset.mem_range.mp hi : i + 1 ≤ 2 ^ k)
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        calc (1 / 2 : ℝ)
          _ = ((2 ^ k : ℕ) : ℝ) * (1 / (2 * ((2 ^ k : ℕ) : ℝ))) := by field_simp
          _ = ∑ _i ∈ Finset.range (2 ^ k), (1 / (2 * ((2 ^ k : ℕ) : ℝ))) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Finset.range (2 ^ k), 1 / (((2 ^ k : ℕ) : ℝ) + (i : ℝ) + 1) :=
                Finset.sum_le_sum hterm
      push_cast at htail ⊢; linarith [harmonic_dyadic_lower_bound k]

/-- Sharpness of $\alpha < 1$ for the Mellin–Fejér kernel: the first continuous logarithmic
moment $|F_\pi^0(z)|\,|\log z| / z$ is not Lebesgue integrable on $(0, \infty)$. -/
theorem not_integrableOn_mellinFejerPi0_mul_log_div :
    ¬ IntegrableOn (fun z : ℝ ↦ |mellinFejerPi0 z| * |_root_.Real.log z| / z)
      (Set.Ioi 0) volume := by
  intro hm
  -- Step 1: Pull back to an integrable function φ on ℝ via s = log z.
  let φ : ℝ → ℝ := fun s ↦ |mellinFejerPi0 (_root_.Real.exp s)| * |s|
  have heq : Set.EqOn (fun z : ℝ ↦ |mellinFejerPi0 z| * |_root_.Real.log z| / z)
      (fun z : ℝ ↦ z⁻¹ • φ (_root_.Real.log z)) (Set.Ioi 0) := fun z hz ↦ by
    dsimp only [φ]; rw [_root_.Real.exp_log hz, smul_eq_mul, div_eq_inv_mul]
  have hint : Integrable φ volume :=
    (integrableOn_comp_log_Ioi_zero φ).mp ((integrableOn_congr_fun heq measurableSet_Ioi).mp hm)
  -- Step 2: Lower-bound the integral of φ on each unit interval I_m = (2m + 1/2, 2m + 3/2].
  let I : ℕ → Set ℝ := fun m ↦ Set.Ioc (2 * (m : ℝ) + 1 / 2) (2 * (m : ℝ) + 3 / 2)
  have hφ_nn : ∀ s : ℝ, 0 ≤ φ s := fun s ↦ mul_nonneg (abs_nonneg _) (abs_nonneg s)
  have hI_lower : ∀ m : ℕ,
      (1 / (2 * _root_.Real.pi ^ 2)) * (1 / ((m : ℝ) + 1)) ≤ ∫ s in I m, φ s := fun m ↦ by
    let c : ℝ := (1 / (2 * _root_.Real.pi ^ 2)) * (1 / ((m : ℝ) + 1))
    have hpt : ∀ s ∈ I m, c ≤ φ s := fun s hs ↦ by
      have hs_pos : 0 < s := by linarith [hs.1, Nat.cast_nonneg (α := ℝ) m]
      have hs_le : s ≤ 2 * ((m : ℝ) + 1) := by linarith [hs.2]
      have hφ_eq : φ s =
          (2 / _root_.Real.pi ^ 2) * (_root_.Real.sin (_root_.Real.pi * (s / 2))) ^ 2 / s := by
        dsimp only [φ]
        rw [abs_of_nonneg (mellinFejerPi0_nonneg (_root_.Real.exp_pos s)),
          mellinFejerPi0_eq (_root_.Real.exp_pos s), _root_.Real.log_exp,
          normalizedSinc_of_ne_zero (by linarith), abs_of_pos hs_pos]
        field_simp [_root_.Real.pi_ne_zero, hs_pos.ne']
      let θ : ℝ := _root_.Real.pi * (s / 2 - (m : ℝ))
      have hθ_mem : θ ∈ Set.Ioc (_root_.Real.pi / 4) (3 * _root_.Real.pi / 4) := by
        refine ⟨?_, ?_⟩ <;> dsimp [θ] <;> nlinarith [hs.1, hs.2, _root_.Real.pi_pos]
      have hsin : (1 / 2 : ℝ) ≤ (_root_.Real.sin (_root_.Real.pi * (s / 2))) ^ 2 := by
        rw [show _root_.Real.pi * (s / 2) = θ + (m : ℝ) * _root_.Real.pi by dsimp [θ]; ring,
          sin_add_nat_mul_pi_sq]
        exact half_le_sin_sq_of_mem_Ioc hθ_mem
      have hc_eq : c = ((2 / _root_.Real.pi ^ 2) * (1 / 2)) / (2 * ((m : ℝ) + 1)) := by
        dsimp [c]; field_simp [_root_.Real.pi_ne_zero]
      rw [hφ_eq, hc_eq]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hsin (by positivity)) hs_pos hs_le
    have hconst_val : (∫ _s in I m, c) = c := by
      dsimp only [I]; rw [← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_const, smul_eq_mul]; ring
    change c ≤ ∫ s in I m, φ s; rw [← hconst_val]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hint.integrableOn measurableSet_Ioc hpt
  -- Step 3: Accumulate the dyadic harmonic lower bound to contradict ∫ φ < ∞.
  have hsum_Ioc : ∀ N : ℕ,
      (∑ m ∈ Finset.range N, ∫ s in I m, φ s) ≤ ∫ s in Set.Ioc 0 (2 * (N : ℝ) + 1 / 2), φ s := by
    intro N; induction N with
    | zero => simpa using setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hφ_nn s
    | succ n ih =>
        rw [Finset.sum_range_succ]
        have hunion : Set.Ioc 0 (2 * (n : ℝ) + 1 / 2) ∪ I n = Set.Ioc 0 (2 * (n : ℝ) + 3 / 2) :=
          Set.Ioc_union_Ioc_eq_Ioc (by positivity) (by linarith)
        have hsub : Set.Ioc 0 (2 * (n : ℝ) + 3 / 2) ⊆
            Set.Ioc 0 (2 * ((n + 1 : ℕ) : ℝ) + 1 / 2) :=
          Set.Ioc_subset_Ioc_right (by push_cast; linarith)
        exact ((add_le_add ih le_rfl).trans_eq
          ((setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            hint.integrableOn hint.integrableOn).symm.trans (by rw [hunion]))).trans
          (setIntegral_mono_set hint.integrableOn (Filter.Eventually.of_forall hφ_nn)
            (Filter.Eventually.of_forall hsub))
  have hsum_bdd : ∀ k : ℕ,
      (1 / (2 * _root_.Real.pi ^ 2)) * ((k : ℝ) / 2) ≤ ∫ s : ℝ, φ s := fun k ↦
    (((mul_le_mul_of_nonneg_left (harmonic_dyadic_lower_bound k) (by positivity)).trans_eq
      (Finset.mul_sum _ _ _)).trans (Finset.sum_le_sum fun m _ ↦ hI_lower m)).trans
      ((hsum_Ioc (2 ^ k)).trans (setIntegral_le_integral hint (Filter.Eventually.of_forall hφ_nn)))
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * _root_.Real.pi ^ 2 * (∫ s : ℝ, φ s) + 1)
  have h1 := mul_le_mul_of_nonneg_left (hsum_bdd K)
    (by positivity : (0 : ℝ) ≤ 4 * _root_.Real.pi ^ 2)
  have hrew : (4 * _root_.Real.pi ^ 2) * ((1 / (2 * _root_.Real.pi ^ 2)) * ((K : ℝ) / 2)) =
      (K : ℝ) := by
    field_simp [_root_.Real.pi_ne_zero]; ring
  linarith

end PaperLib.MeasureTheory
