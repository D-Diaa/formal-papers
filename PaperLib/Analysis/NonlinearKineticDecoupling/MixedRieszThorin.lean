module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Finite-Index $\ell^2(I; L^p) \to L^p$ Riesz–Thorin Interpolation

This module establishes the complex Riesz–Thorin interpolation theorem for finite sums
$f \mapsto \sum_{i \in s} T_i(f_i)$ acting from the finite-index mixed-norm space
$\ell^2(s; L^p(\mu))$ into $L^q(\nu)$, together with Schwartz-to-simple-function and
simple-function-to-Schwartz transfer lemmas for convolution operators with Schwartz kernels.

## Main declarations

* `MeasureTheory.finsetL2Norm`: finite-index $\ell^2$ norm $(\sum_{i \in s} a_i^2)^{1/2}$ in
  `ℝ≥0∞`, with monotonicity, homogeneity, triangle inequality, and Cauchy–Schwarz bounds.
* `MeasureTheory.eLpNorm_sum_le_rpow_mul_rpow_finsetL2`: $\ell^2(s; L^p(\mu)) \to L^q(\nu)$
  Riesz–Thorin interpolation for simple functions via Hadamard's three-lines theorem.
* `MeasureTheory.simpleFunc_bound_of_schwartz_convolution_bound`: density transfer of finite-$r$
  $\ell^2 L^r \to L^r$ bounds for Schwartz convolution operators from `𝓢(E, ℂ)` to `SimpleFunc`.
* `MeasureTheory.simpleFunc_top_bound_convolution`: direct $L^\infty$ endpoint bound for Schwartz
  convolution operators on `SimpleFunc`.
* `MeasureTheory.eLpNorm_sum_convolution_le_rpow_mul_rpow_finsetL2`: interpolated $\ell^2 L^p \to
  L^p$ bound on Schwartz space `𝓢(E, ℂ)`.
-/

@[expose] public section

open MeasureTheory Filter Complex ContinuousLinearMap
open scoped ENNReal NNReal SchwartzMap Convolution

namespace MeasureTheory

section FinsetL2Norm

/-- Finite-index $\ell^2$ norm $(\sum_{i \in s} a_i^2)^{1/2}$ in `ℝ≥0∞`. -/
noncomputable def finsetL2Norm {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ)

lemma finsetL2Norm_def {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) :
    finsetL2Norm s a = (∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ) :=
  rfl

@[simp]
lemma finsetL2Norm_empty {ι : Type*} (a : ι → ℝ≥0∞) : finsetL2Norm ∅ a = 0 := by
  simp [finsetL2Norm]

@[simp]
lemma finsetL2Norm_zero {ι : Type*} (s : Finset ι) : finsetL2Norm s (fun _ ↦ 0) = 0 := by
  simp [finsetL2Norm]

@[simp]
lemma finsetL2Norm_singleton {ι : Type*} (i : ι) (a : ι → ℝ≥0∞) :
    finsetL2Norm {i} a = a i := by
  simp only [finsetL2Norm, Finset.sum_singleton]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

lemma finsetL2Norm_mono {ι : Type*} {s : Finset ι} {a b : ι → ℝ≥0∞}
    (h : ∀ i ∈ s, a i ≤ b i) : finsetL2Norm s a ≤ finsetL2Norm s b := by
  unfold finsetL2Norm
  gcongr with i hi
  exact h i hi

lemma le_finsetL2Norm {ι : Type*} {s : Finset ι} {a : ι → ℝ≥0∞} {i : ι} (hi : i ∈ s) :
    a i ≤ finsetL2Norm s a := by
  have h1 : a i ^ 2 ≤ ∑ j ∈ s, a j ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ a j ^ 2) (fun _ _ ↦ bot_le) hi
  have h2 := ENNReal.rpow_le_rpow h1 (show (0 : ℝ) ≤ 1 / 2 by positivity)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h2
  simpa [finsetL2Norm] using h2

@[simp]
lemma finsetL2Norm_const_mul {ι : Type*} (s : Finset ι) (c : ℝ≥0∞) (a : ι → ℝ≥0∞) :
    finsetL2Norm s (fun i ↦ c * a i) = c * finsetL2Norm s a := by
  unfold finsetL2Norm
  simp_rw [mul_pow, ← Finset.mul_sum]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

@[simp]
lemma finsetL2Norm_const {ι : Type*} (s : Finset ι) (c : ℝ≥0∞) :
    finsetL2Norm s (fun _ ↦ c) = (s.card : ℝ≥0∞) ^ (1 / 2 : ℝ) * c := by
  unfold finsetL2Norm
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

lemma finsetL2Norm_eq_zero_iff {ι : Type*} {s : Finset ι} {a : ι → ℝ≥0∞} :
    finsetL2Norm s a = 0 ↔ ∀ i ∈ s, a i = 0 := by
  unfold finsetL2Norm
  rw [ENNReal.rpow_eq_zero_iff]
  simp only [one_div, inv_pos, Nat.ofNat_pos, and_true, inv_lt_zero, not_lt.mpr zero_le_two,
    and_false, or_false, Finset.sum_eq_zero_iff, sq_eq_zero_iff]

lemma finsetL2Norm_ne_top_iff {ι : Type*} {s : Finset ι} {a : ι → ℝ≥0∞} :
    finsetL2Norm s a ≠ ∞ ↔ ∀ i ∈ s, a i ≠ ∞ := by
  unfold finsetL2Norm
  rw [ne_eq, ENNReal.rpow_eq_top_iff]
  simp only [one_div, inv_lt_zero, not_lt.mpr zero_le_two, and_false, inv_pos, Nat.ofNat_pos,
    and_true, false_or, ENNReal.sum_eq_top, not_exists, not_and]
  constructor
  · intro h i hi htop
    exact h i hi (by simp [htop])
  · intro h i hi htop
    exact h i hi (by simpa [ENNReal.pow_eq_top_iff] using htop)

/-- Cauchy–Schwarz inequality for `finsetL2Norm` in `ℝ≥0∞`. -/
lemma sum_mul_le_finsetL2Norm_mul {ι : Type*} (s : Finset ι) (a b : ι → ℝ≥0∞) :
    ∑ i ∈ s, a i * b i ≤ finsetL2Norm s a * finsetL2Norm s b := by
  by_cases ha : ∃ i ∈ s, a i = ∞
  · obtain ⟨i, hi, hai⟩ := ha
    by_cases hb0 : ∀ j ∈ s, b j = 0
    · rw [Finset.sum_eq_zero fun j hj ↦ by simp [hb0 j hj]]
      exact bot_le
    · push Not at hb0
      obtain ⟨j, hj, hbj⟩ := hb0
      have hLa : finsetL2Norm s a = ∞ := by
        by_contra hne
        exact (finsetL2Norm_ne_top_iff.mp hne i hi) hai
      have hLb : finsetL2Norm s b ≠ 0 := fun h0 ↦ hbj (finsetL2Norm_eq_zero_iff.mp h0 j hj)
      rw [hLa, ENNReal.top_mul hLb]
      exact le_top
  · by_cases hb : ∃ i ∈ s, b i = ∞
    · obtain ⟨i, hi, hbi⟩ := hb
      by_cases ha0 : ∀ j ∈ s, a j = 0
      · rw [Finset.sum_eq_zero fun j hj ↦ by simp [ha0 j hj]]
        exact bot_le
      · push Not at ha0
        obtain ⟨j, hj, haj⟩ := ha0
        have hLb : finsetL2Norm s b = ∞ := by
          by_contra hne
          exact (finsetL2Norm_ne_top_iff.mp hne i hi) hbi
        have hLa : finsetL2Norm s a ≠ 0 := fun h0 ↦ haj (finsetL2Norm_eq_zero_iff.mp h0 j hj)
        rw [hLb, ENNReal.mul_top hLa]
        exact le_top
    · push Not at ha hb
      have hA : ∑ i ∈ s, a i * b i = ENNReal.ofReal (∑ i ∈ s, (a i).toReal * (b i).toReal) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha i hi),
          ENNReal.ofReal_toReal (hb i hi)]
      have hLa : finsetL2Norm s a =
          ENNReal.ofReal (Real.sqrt (∑ i ∈ s, (a i).toReal ^ 2)) := by
        unfold finsetL2Norm
        rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha i hi)]
      have hLb : finsetL2Norm s b =
          ENNReal.ofReal (Real.sqrt (∑ i ∈ s, (b i).toReal ^ 2)) := by
        unfold finsetL2Norm
        rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hb i hi)]
      rw [hA, hLa, hLb, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ (a i).toReal) (fun i ↦ (b i).toReal)
      have hnn : 0 ≤ ∑ i ∈ s, (a i).toReal * (b i).toReal :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact (Real.sqrt_sq hnn).symm.trans_le (Real.sqrt_le_sqrt hcs)

/-- Cauchy–Schwarz bound `∑ i ∈ s, a i ≤ (#s)^{1/2} * finsetL2Norm s a`. -/
lemma sum_le_sqrt_card_mul_finsetL2Norm {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) :
    ∑ i ∈ s, a i ≤ (s.card : ℝ≥0∞) ^ (1 / 2 : ℝ) * finsetL2Norm s a := by
  have h := sum_mul_le_finsetL2Norm_mul s (fun _ ↦ (1 : ℝ≥0∞)) a
  simpa [finsetL2Norm] using h

/-- Triangle inequality for `finsetL2Norm` in `ℝ≥0∞`. -/
lemma finsetL2Norm_add_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ≥0∞) :
    finsetL2Norm s (fun i ↦ a i + b i) ≤ finsetL2Norm s a + finsetL2Norm s b := by
  by_cases ha : ∃ i ∈ s, a i = ∞
  · obtain ⟨i, hi, hai⟩ := ha
    have hLa : finsetL2Norm s a = ∞ := by
      by_contra hne
      exact (finsetL2Norm_ne_top_iff.mp hne i hi) hai
    simp [hLa]
  · by_cases hb : ∃ i ∈ s, b i = ∞
    · obtain ⟨i, hi, hbi⟩ := hb
      have hLb : finsetL2Norm s b = ∞ := by
        by_contra hne
        exact (finsetL2Norm_ne_top_iff.mp hne i hi) hbi
      simp [hLb]
    · push Not at ha hb
      have hL : ∀ f : ι → ℝ≥0∞, (∀ i ∈ s, f i ≠ ∞) →
          finsetL2Norm s f = ENNReal.ofReal (Real.sqrt (∑ i ∈ s, (f i).toReal ^ 2)) := by
        intro f hf
        unfold finsetL2Norm
        rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hf i hi)]
      have hab : ∀ i ∈ s, a i + b i ≠ ∞ := fun i hi ↦ ENNReal.add_ne_top.mpr ⟨ha i hi, hb i hi⟩
      rw [hL _ hab, hL _ ha, hL _ hb, ← ENNReal.ofReal_add (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      set A := Real.sqrt (∑ i ∈ s, (a i).toReal ^ 2)
      set B := Real.sqrt (∑ i ∈ s, (b i).toReal ^ 2)
      have hsum_eq : ∑ i ∈ s, (a i + b i).toReal ^ 2 =
          ∑ i ∈ s, (a i).toReal ^ 2 + 2 * ∑ i ∈ s, (a i).toReal * (b i).toReal +
            ∑ i ∈ s, (b i).toReal ^ 2 := by
        have h1 : ∀ i ∈ s, (a i + b i).toReal ^ 2 =
            (a i).toReal ^ 2 + 2 * ((a i).toReal * (b i).toReal) + (b i).toReal ^ 2 := by
          intro i hi
          rw [ENNReal.toReal_add (ha i hi) (hb i hi)]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum]
      have hcs : ∑ i ∈ s, (a i).toReal * (b i).toReal ≤ A * B := by
        have hnn : 0 ≤ ∑ i ∈ s, (a i).toReal * (b i).toReal :=
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact (Real.sqrt_sq hnn).symm.trans_le
          (Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq s _ _))
      have hsq : ∑ i ∈ s, (a i + b i).toReal ^ 2 ≤ (A + B) ^ 2 := by
        have hA2 : A ^ 2 = ∑ i ∈ s, (a i).toReal ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hB2 : B ^ 2 = ∑ i ∈ s, (b i).toReal ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        nlinarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

end FinsetL2Norm

section MixedRieszThorinProof

variable {α β γ ι : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {μ : Measure α} {ν : Measure β} {ρ : Measure γ}

private noncomputable def powSign (w c : ℂ) : ℂ :=
  c / (‖c‖ : ℂ) * Complex.exp (w * (Real.log ‖c‖ : ℂ))

private theorem powSign_one (c : ℂ) : powSign 1 c = c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [powSign]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [powSign, one_mul, ← Complex.ofReal_exp, Real.exp_log hpos,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hpos.ne')]

private theorem powSign_zero_right (w : ℂ) : powSign w 0 = 0 := by simp [powSign]

private theorem norm_powSign_le (w c : ℂ) : ‖powSign w c‖ ≤ ‖c‖ ^ w.re := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [powSign_zero_right, Real.rpow_nonneg]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [powSign, norm_mul, norm_div, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, div_self hpos.ne', one_mul, Real.rpow_def_of_pos hpos]
    simp [mul_comm]

private theorem norm_powSign_le_exp (w c : ℂ) :
    ‖powSign w c‖ ≤ Real.exp (|w.re| * |Real.log ‖c‖|) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [powSign_zero_right]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [powSign, norm_mul, norm_div, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, div_self hpos.ne', one_mul]
    gcongr
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact (le_abs_self _).trans (abs_mul _ _).le

private noncomputable def interpSlope (a₀ a₁ θ : ℝ) : ℝ :=
  (a₁ - a₀) / ((1 - θ) * a₀ + θ * a₁)

private noncomputable def interpExpo (a₀ a₁ θ : ℝ) (z : ℂ) : ℂ :=
  1 + (z - θ) * (interpSlope a₀ a₁ θ : ℂ)

private theorem re_interpExpo (a₀ a₁ θ : ℝ) (z : ℂ) :
    (interpExpo a₀ a₁ θ z).re = 1 + (z.re - θ) * interpSlope a₀ a₁ θ := by
  simp [interpExpo]

private theorem interpExpo_self (a₀ a₁ θ : ℝ) : interpExpo a₀ a₁ θ θ = 1 := by
  simp [interpExpo]

private theorem re_interpExpo_mul {a₀ a₁ θ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (z : ℂ) :
    (interpExpo a₀ a₁ θ z).re * ((1 - θ) * a₀ + θ * a₁) = (1 - z.re) * a₀ + z.re * a₁ := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  rw [re_interpExpo, interpSlope]
  rcases eq_or_ne ((1 - θ) * a₀ + θ * a₁) 0 with ha | ha
  · obtain ⟨rfl, rfl⟩ : a₀ = 0 ∧ a₁ = 0 := by
      constructor <;> nlinarith [mul_nonneg (sub_pos.2 hθ1).le ha₀, mul_nonneg hθ0.le ha₁]
    simp
  · rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ ha]
    ring

private theorem re_interpExpo_nonneg {a₀ a₁ θ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (interpExpo a₀ a₁ θ z).re := by
  have h := re_interpExpo_mul ha₀ ha₁ hθ z
  obtain ⟨hθ0, hθ1⟩ := hθ
  have ha : 0 ≤ (1 - θ) * a₀ + θ * a₁ := by
    have := sub_pos.2 hθ1
    positivity
  rcases ha.eq_or_lt with ha | ha
  · obtain ⟨rfl, rfl⟩ : a₀ = 0 ∧ a₁ = 0 := by
      constructor <;> nlinarith [mul_nonneg (sub_pos.2 hθ1).le ha₀, mul_nonneg hθ0.le ha₁]
    simp [re_interpExpo, interpSlope]
  · have : 0 ≤ (1 - z.re) * a₀ + z.re * a₁ := by
      have := hz.1
      have := sub_nonneg.2 hz.2
      positivity
    nlinarith

private theorem abs_re_interpExpo_le {a₀ a₁ θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    |(interpExpo a₀ a₁ θ z).re| ≤ 1 + |interpSlope a₀ a₁ θ| := by
  rw [re_interpExpo]
  have h1 : |z.re - θ| ≤ 1 := abs_le.2 ⟨by linarith [hz.1, hθ.2], by linarith [hz.2, hθ.1]⟩
  calc _ ≤ |(1 : ℝ)| + |(z.re - θ) * interpSlope a₀ a₁ θ| := abs_add_le _ _
    _ ≤ 1 + 1 * |interpSlope a₀ a₁ θ| := by
        rw [abs_one, abs_mul]; gcongr
    _ = _ := by ring

private theorem norm_powSign_interpExpo_le {a₀ a₁ θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) (c : ℂ) :
    ‖powSign (interpExpo a₀ a₁ θ z) c‖ ≤
      Real.exp ((1 + |interpSlope a₀ a₁ θ|) * |Real.log ‖c‖|) :=
  (norm_powSign_le_exp _ _).trans (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (abs_re_interpExpo_le hθ hz) (abs_nonneg _)))

private noncomputable def fiberInd (u : SimpleFunc γ ℂ) (c : ℂ) : SimpleFunc γ ℂ :=
  (SimpleFunc.const γ (1 : ℂ)).restrict (u ⁻¹' {c})

private theorem fiberInd_apply (u : SimpleFunc γ ℂ) (c : ℂ) (x : γ) :
    fiberInd u c x = if u x = c then 1 else 0 := by
  simp only [fiberInd, SimpleFunc.restrict_apply _ (u.measurableSet_fiber c), SimpleFunc.coe_const]
  by_cases h : u x = c <;> simp [h]

private theorem smul_fiberInd (u : SimpleFunc γ ℂ) (a c : ℂ) :
    a • fiberInd u c = (SimpleFunc.const γ a).restrict (u ⁻¹' {c}) := by
  ext x
  simp [fiberInd_apply, SimpleFunc.restrict_apply _ (u.measurableSet_fiber c), Set.indicator]

private theorem map_eq_sum_fiberInd (u : SimpleFunc γ ℂ) (ψ : ℂ → ℂ) :
    u.map ψ = ∑ c ∈ u.range, ψ c • fiberInd u c := by
  simp_rw [smul_fiberInd]
  exact u.map_eq_sum_restrict_const ψ

private theorem map_apply_eq_sum_fiberInd (u : SimpleFunc γ ℂ) (ψ : ℂ → ℂ) (x : γ) :
    u.map ψ x = ∑ c ∈ u.range, ψ c * fiberInd u c x := by
  rw [u.map_apply_eq_sum_restrict_const]
  simp_rw [← smul_fiberInd, _root_.smul_apply, smul_eq_mul]

private theorem ofReal_re_interpExpo_mul_inv {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (interpExpo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z).re * s⁻¹ =
      ENNReal.ofReal (1 - z.re) * s₀⁻¹ + ENNReal.ofReal z.re * s₁⁻¹ := by
  have h₀ : s₀⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hs₀
  have h₁ : s₁⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hs₁
  have hz1 : 0 ≤ 1 - z.re := sub_nonneg.2 hz.2
  have hre := re_interpExpo_mul (ENNReal.toReal_nonneg (a := s₀⁻¹))
    (ENNReal.toReal_nonneg (a := s₁⁻¹)) hθ z
  have hnn := re_interpExpo_nonneg (ENNReal.toReal_nonneg (a := s₀⁻¹))
    (ENNReal.toReal_nonneg (a := s₁⁻¹)) hθ hz
  have h0 : (0 : ℝ) ≤ (s₀⁻¹).toReal := ENNReal.toReal_nonneg
  have h1 : (0 : ℝ) ≤ (s₁⁻¹).toReal := ENNReal.toReal_nonneg
  rw [TauCeti.inv_eq_ofReal_of_inv_eq hs₀ hs₁ (Set.Ioo_subset_Icc_self hθ) hs,
    ← ENNReal.ofReal_mul hnn, hre,
    ENNReal.ofReal_add (mul_nonneg hz1 h0) (mul_nonneg hz.1 h1),
    ENNReal.ofReal_mul hz1, ENNReal.ofReal_mul hz.1, ENNReal.ofReal_toReal h₀,
    ENNReal.ofReal_toReal h₁]

private theorem eLpNorm_map_powSign_le_one (u : SimpleFunc γ ℂ) {s t : ℝ≥0∞} {w : ℂ}
    (hw : 0 ≤ w.re) (ht : t⁻¹ = ENNReal.ofReal w.re * s⁻¹) (hu : eLpNorm u s ρ ≤ 1) :
    eLpNorm (u.map (powSign w)) t ρ ≤ 1 :=
  (TauCeti.eLpNorm_le_eLpNorm_rpow hw (u.map _).aestronglyMeasurable ht
    (ae_of_all _ fun x ↦ norm_powSign_le w (u x))).trans (ENNReal.rpow_le_one hu hw)

private theorem memLp_fiberInd (u : SimpleFunc γ ℂ) {t : ℝ≥0∞} {w c : ℂ} (hc : c ≠ 0)
    (hu : MemLp (u.map (powSign w)) t ρ) : MemLp (fiberInd u c) t ρ := by
  have hne : powSign w c ≠ 0 := by
    have : (c / (‖c‖ : ℂ)) ≠ 0 := div_ne_zero hc (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc))
    simpa [powSign] using this
  refine hu.of_le_mul (fiberInd u c).aestronglyMeasurable (c := ‖powSign w c‖⁻¹)
    (ae_of_all _ fun x ↦ ?_)
  rw [fiberInd_apply, SimpleFunc.map_apply]
  split_ifs with h
  · rw [h, norm_one, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  · simp only [norm_zero]
    positivity

private theorem eLpNorm_map_powSign_interpExpo_le_one_zero (u : SimpleFunc γ ℂ)
    {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    (hu : eLpNorm u s ρ ≤ 1) {z : ℂ} (hz : z.re = 0) :
    eLpNorm (u.map (powSign (interpExpo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z))) s₀ ρ ≤ 1 := by
  have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := by simp [hz]
  refine eLpNorm_map_powSign_le_one u (re_interpExpo_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg hθ hz') ?_ hu
  rw [ofReal_re_interpExpo_mul_inv hs₀ hs₁ hθ hs hz', hz]
  simp

private theorem eLpNorm_map_powSign_interpExpo_le_one_one (u : SimpleFunc γ ℂ)
    {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    (hu : eLpNorm u s ρ ≤ 1) {z : ℂ} (hz : z.re = 1) :
    eLpNorm (u.map (powSign (interpExpo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z))) s₁ ρ ≤ 1 := by
  have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := by simp [hz]
  refine eLpNorm_map_powSign_le_one u (re_interpExpo_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg hθ hz') ?_ hu
  rw [ofReal_re_interpExpo_mul_inv hs₀ hs₁ hθ hs hz', hz]
  simp

private theorem map_powSign_one (u : SimpleFunc γ ℂ) : u.map (powSign 1) = u :=
  SimpleFunc.ext fun x ↦ powSign_one (u x)

private theorem single_op_bound (s : Finset ι) (T : ι → SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ))
    {p q : ℝ≥0∞} {M : ℝ≥0}
    (hT : ∀ f : ι → SimpleFunc α ℂ,
      eLpNorm ⇑(∑ i ∈ s, T i (f i)) q ν ≤ M * finsetL2Norm s (fun i ↦ eLpNorm (f i) p μ))
    {i : ι} (hi : i ∈ s) (u : SimpleFunc α ℂ) :
    eLpNorm (T i u) q ν ≤ M * eLpNorm u p μ := by
  classical
  let f : ι → SimpleFunc α ℂ := fun j ↦ if j = i then u else 0
  have hsum : ∑ j ∈ s, T j (f j) = T i u := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [f, hji]) (fun h ↦ absurd hi h)]
    simp [f]
  have hnorm : finsetL2Norm s (fun j ↦ eLpNorm (f j) p μ) = eLpNorm u p μ := by
    unfold finsetL2Norm
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [f, hji]) (fun h ↦ absurd hi h)]
    simp only [f, ↓reduceIte, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simpa [hsum, hnorm] using hT f

private theorem norm_integral_sum_mul_le_of_le_one
    (s : Finset ι) (T : ι → SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ))
    {p₀ p₁ p q₀ q₁ q₀' q₁' q' : ℝ≥0∞} [hq₀ : q₀.HolderConjugate q₀']
    [hq₁ : q₁.HolderConjugate q₁'] (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hp0 : p ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f : ι → SimpleFunc α ℂ,
      eLpNorm ⇑(∑ i ∈ s, T i (f i)) q₀ ν ≤ M₀ * finsetL2Norm s (fun i ↦ eLpNorm (f i) p₀ μ))
    (h₁ : ∀ f : ι → SimpleFunc α ℂ,
      eLpNorm ⇑(∑ i ∈ s, T i (f i)) q₁ ν ≤ M₁ * finsetL2Norm s (fun i ↦ eLpNorm (f i) p₁ μ))
    {f : ι → SimpleFunc α ℂ} {g : SimpleFunc β ℂ}
    (hf : finsetL2Norm s (fun i ↦ eLpNorm (f i) p μ) ≤ 1) (hg : eLpNorm g q' ν ≤ 1) :
    ‖∫ y, (∑ i ∈ s, T i (f i)) y * g y ∂ν‖ ≤ (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ := by
  classical
  have hq₀' : q₀' ≠ 0 := hq₀.symm.ne_zero
  have hq₁' : q₁' ≠ 0 := hq₁.symm.ne_zero
  set P := interpExpo (p₀⁻¹).toReal (p₁⁻¹).toReal θ with hP
  set Q := interpExpo (q₀'⁻¹).toReal (q₁'⁻¹).toReal θ with hQ
  have hfi_le : ∀ i ∈ s, eLpNorm (f i) p μ ≤ 1 := fun i hi ↦ (le_finsetL2Norm hi).trans hf
  have hfi_ne_top : ∀ i ∈ s, eLpNorm (f i) p μ ≠ ∞ :=
    fun i hi ↦ ((hfi_le i hi).trans_lt ENNReal.one_lt_top).ne
  let c : ι → ℝ := fun i ↦ (eLpNorm (f i) p μ).toReal
  let u : ι → SimpleFunc α ℂ := fun i ↦
    if eLpNorm (f i) p μ = 0 then 0 else (((c i)⁻¹ : ℝ) : ℂ) • f i
  have hu_le : ∀ i ∈ s, eLpNorm (u i) p μ ≤ 1 := by
    intro i hi
    dsimp only [u]
    split_ifs with h0
    · simp
    · have hcpos : 0 < c i := ENNReal.toReal_pos h0 (hfi_ne_top i hi)
      rw [FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 hcpos.le), ENNReal.ofReal_inv_of_pos hcpos,
        ENNReal.ofReal_toReal (hfi_ne_top i hi), ENNReal.inv_mul_cancel h0 (hfi_ne_top i hi)]
  have hTi_eq : ∀ i ∈ s, T i (((c i : ℝ) : ℂ) • u i) = T i (f i) := by
    intro i hi
    dsimp only [u]
    split_ifs with h0
    · simp only [smul_zero, map_zero]
      have hf0' : ⇑(f i) =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp0).1 h0
      have hT0 : eLpNorm (T i (f i)) q₀ ν = 0 := by
        refine nonpos_iff_eq_zero.1 ((single_op_bound s T h₀ hi (f i)).trans_eq ?_)
        rw [eLpNorm_congr_ae hf0']; simp
      have hT0' : ⇑(T i (f i)) =ᵐ[ν] 0 := (eLpNorm_eq_zero_iff hq₀.ne_zero).1 hT0
      exact (AEEqFun.ext (hT0'.trans AEEqFun.coeFn_zero.symm)).symm
    · have hcpos : 0 < c i := ENNReal.toReal_pos h0 (hfi_ne_top i hi)
      congr 1
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hcpos.ne', Complex.ofReal_one, one_smul]
  have hint : ∀ i ∈ s, ∀ a ∈ (u i).range, a ≠ 0 → ∀ b ∈ g.range, b ≠ 0 →
      Integrable (fun y ↦ T i (fiberInd (u i) a) y * fiberInd g b y) ν := by
    intro i hi a _ ha b _ hb
    have hχ : MemLp (fiberInd (u i) a) p₀ μ :=
      memLp_fiberInd (u i) (w := P 0) ha <| memLp_iff.2 <|
        (eLpNorm_map_powSign_interpExpo_le_one_zero (u i) hp₀ hp₁ hθ hp (hu_le i hi)
          (by simp)).trans_lt ENNReal.one_lt_top
    have hTχ : MemLp (T i (fiberInd (u i) a)) q₀ ν :=
      memLp_iff.2 ((single_op_bound s T h₀ hi _).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top hχ.eLpNorm_lt_top))
    have hχ' : MemLp (fiberInd g b) q₀' ν :=
      memLp_fiberInd g (w := Q 0) hb <| memLp_iff.2 <|
        (eLpNorm_map_powSign_interpExpo_le_one_zero g hq₀' hq₁' hθ hq' hg
          (by simp)).trans_lt ENNReal.one_lt_top
    exact hTχ.integrable_mul hχ'
  let F : ℂ → ι → SimpleFunc α ℂ := fun z i ↦
    ((c i : ℝ) : ℂ) • (u i).map (powSign (P z))
  let I : ι → ℂ → ℂ → ℂ := fun i a b ↦
    ∫ y, T i (fiberInd (u i) a) y * fiberInd g b y ∂ν
  let Φ : ℂ → ℂ := fun z ↦
    ∑ i ∈ s, ((c i : ℝ) : ℂ) *
      ∑ a ∈ (u i).range, ∑ b ∈ g.range, powSign (P z) a * powSign (Q z) b * I i a b
  have hΦ : ∀ z, Φ z =
      ∫ y, (∑ i ∈ s, T i (F z i)) y * g.map (powSign (Q z)) y ∂ν := by
    intro z
    have hsum_ae : ⇑(∑ i ∈ s, T i (F z i)) =ᵐ[ν]
        fun y ↦ ∑ i ∈ s, ((c i : ℝ) : ℂ) *
          ∑ a ∈ (u i).range, powSign (P z) a * T i (fiberInd (u i) a) y := by
      have hpiece : ∀ i ∈ s, ⇑(T i (F z i)) =ᵐ[ν]
          fun y ↦ ((c i : ℝ) : ℂ) *
            ∑ a ∈ (u i).range, powSign (P z) a * T i (fiberInd (u i) a) y := by
        intro i _
        dsimp only [F]
        rw [map_eq_sum_fiberInd (u i), map_smul, map_sum]
        simp_rw [map_smul]
        filter_upwards [AEEqFun.coeFn_smul ((c i : ℝ) : ℂ)
            (∑ a ∈ (u i).range, powSign (P z) a • T i (fiberInd (u i) a)),
          AEEqFun.coeFn_finsetSum (u i).range
            (fun a ↦ powSign (P z) a • T i (fiberInd (u i) a)),
          eventuallyEq_sum (s := (u i).range) fun a _ ↦
            AEEqFun.coeFn_smul (powSign (P z) a) (T i (fiberInd (u i) a))] with y h1 h2 h3
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, Finset.sum_apply]
        rfl
      filter_upwards [(AEEqFun.coeFn_finsetSum s fun i ↦ T i (F z i)).trans
        (eventuallyEq_sum hpiece)] with y hy
      rw [hy, Finset.sum_apply]
    have hterm : ∀ i ∈ s, ∀ a ∈ (u i).range, ∀ b ∈ g.range,
        Integrable (fun y ↦ ((c i : ℝ) : ℂ) *
          (powSign (P z) a * powSign (Q z) b *
            (T i (fiberInd (u i) a) y * fiberInd g b y))) ν := by
      intro i hi a ha b hb
      rcases eq_or_ne a 0 with rfl | ha0
      · simp [powSign_zero_right]
      rcases eq_or_ne b 0 with rfl | hb0
      · simp [powSign_zero_right]
      exact ((hint i hi a ha ha0 b hb hb0).const_mul _).const_mul _
    symm
    calc ∫ y, (∑ i ∈ s, T i (F z i)) y * g.map (powSign (Q z)) y ∂ν
        = ∫ y, ∑ i ∈ s, ∑ a ∈ (u i).range, ∑ b ∈ g.range,
            ((c i : ℝ) : ℂ) * (powSign (P z) a * powSign (Q z) b *
              (T i (fiberInd (u i) a) y * fiberInd g b y)) ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards [hsum_ae] with y hy
          rw [hy, map_apply_eq_sum_fiberInd g, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ i ∈ s, ∑ a ∈ (u i).range, ∑ b ∈ g.range,
            ((c i : ℝ) : ℂ) * (powSign (P z) a * powSign (Q z) b * I i a b) := by
          rw [integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun a ha ↦
            integrable_finsetSum _ fun b hb ↦ hterm i hi a ha b hb]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [integral_finsetSum _ fun a ha ↦
            integrable_finsetSum _ fun b hb ↦ hterm i hi a ha b hb]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [integral_finsetSum _ fun b hb ↦ hterm i hi a ha b hb]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [integral_const_mul, integral_const_mul]
      _ = Φ z := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
  have hdiff : Differentiable ℂ Φ := by
    simp only [Φ, hP, hQ, interpExpo, powSign]
    fun_prop
  have hbdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ i ∈ s, ‖((c i : ℝ) : ℂ)‖ *
      ∑ a ∈ (u i).range, ∑ b ∈ g.range,
        Real.exp ((1 + |interpSlope (p₀⁻¹).toReal (p₁⁻¹).toReal θ|) * |Real.log ‖a‖|) *
          Real.exp ((1 + |interpSlope (q₀'⁻¹).toReal (q₁'⁻¹).toReal θ|) * |Real.log ‖b‖|) *
          ‖I i a b‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := hz
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul]
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_))
    rw [norm_mul, norm_mul]
    gcongr
    · exact norm_powSign_interpExpo_le hθ hz' a
    · exact norm_powSign_interpExpo_le hθ hz' b
  have hb₀ : ∀ z ∈ re ⁻¹' {(0 : ℝ)}, ‖Φ z‖ ≤ (M₀ : ℝ) := by
    intro z hz
    rw [hΦ]
    have hF0 : finsetL2Norm s (fun i ↦ eLpNorm (F z i) p₀ μ) ≤ 1 := by
      refine (finsetL2Norm_mono fun i hi ↦ ?_).trans hf
      dsimp only [F]
      rw [FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfi_ne_top i hi)]
      have h1 := eLpNorm_map_powSign_interpExpo_le_one_zero (u i) hp₀ hp₁ hθ hp (hu_le i hi) hz
      calc eLpNorm (f i) p μ * eLpNorm ((u i).map (powSign (P z))) p₀ μ
          ≤ eLpNorm (f i) p μ * 1 := by gcongr
        _ = eLpNorm (f i) p μ := mul_one _
    have hG0 := eLpNorm_map_powSign_interpExpo_le_one_zero g hq₀' hq₁' hθ hq' hg hz
    have hle : ‖∫ y, (∑ i ∈ s, T i (F z i)) y * g.map (powSign (Q z)) y ∂ν‖ₑ ≤ M₀ := by
      calc ‖∫ y, (∑ i ∈ s, T i (F z i)) y * g.map (powSign (Q z)) y ∂ν‖ₑ
          ≤ eLpNorm ⇑(∑ i ∈ s, T i (F z i)) q₀ ν * eLpNorm (g.map (powSign (Q z))) q₀' ν :=
            TauCeti.enorm_integral_mul_le
        _ ≤ (M₀ * finsetL2Norm s (fun i ↦ eLpNorm (F z i) p₀ μ)) * 1 := by gcongr; exact h₀ (F z)
        _ ≤ M₀ * 1 * 1 := by gcongr
        _ = M₀ := by simp
    exact_mod_cast eNorm_le_coe.1 hle
  have hb₁ : ∀ z ∈ re ⁻¹' {(1 : ℝ)}, ‖Φ z‖ ≤ (M₁ : ℝ) := by
    intro z hz
    rw [hΦ]
    have hF1 : finsetL2Norm s (fun i ↦ eLpNorm (F z i) p₁ μ) ≤ 1 := by
      refine (finsetL2Norm_mono fun i hi ↦ ?_).trans hf
      dsimp only [F]
      rw [FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfi_ne_top i hi)]
      have h1 := eLpNorm_map_powSign_interpExpo_le_one_one (u i) hp₀ hp₁ hθ hp (hu_le i hi) hz
      calc eLpNorm (f i) p μ * eLpNorm ((u i).map (powSign (P z))) p₁ μ
          ≤ eLpNorm (f i) p μ * 1 := by gcongr
        _ = eLpNorm (f i) p μ := mul_one _
    have hG1 := eLpNorm_map_powSign_interpExpo_le_one_one g hq₀' hq₁' hθ hq' hg hz
    have hle : ‖∫ y, (∑ i ∈ s, T i (F z i)) y * g.map (powSign (Q z)) y ∂ν‖ₑ ≤ M₁ := by
      calc ‖∫ y, (∑ i ∈ s, T i (F z i)) y * g.map (powSign (Q z)) y ∂ν‖ₑ
          ≤ eLpNorm ⇑(∑ i ∈ s, T i (F z i)) q₁ ν * eLpNorm (g.map (powSign (Q z))) q₁' ν :=
            TauCeti.enorm_integral_mul_le
        _ ≤ (M₁ * finsetL2Norm s (fun i ↦ eLpNorm (F z i) p₁ μ)) * 1 := by gcongr; exact h₁ (F z)
        _ ≤ M₁ * 1 * 1 := by gcongr
        _ = M₁ := by simp
    exact_mod_cast eNorm_le_coe.1 hle
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (z := (θ : ℂ)) zero_lt_one (by simp [Complex.HadamardThreeLines.verticalClosedStrip,
      hθ.1.le, hθ.2.le]) hdiff.diffContOnCl hbdd hb₀ hb₁
  have hFθ : ∑ i ∈ s, T i (F θ i) = ∑ i ∈ s, T i (f i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    dsimp only [F]
    rw [hP, interpExpo_self, map_powSign_one, hTi_eq i hi]
  rw [hΦ, hFθ, hQ, interpExpo_self, map_powSign_one] at key
  simpa using key

private theorem enorm_integral_sum_mul_le_mul
    (s : Finset ι) (T : ι → SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ))
    {p₀ p₁ p q₀ q₁ q₀' q₁' q' : ℝ≥0∞} [hq₀ : q₀.HolderConjugate q₀']
    [hq₁ : q₁.HolderConjugate q₁'] (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hp0 : p ≠ 0) (hq'0 : q' ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hpθ : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f : ι → SimpleFunc α ℂ,
      eLpNorm ⇑(∑ i ∈ s, T i (f i)) q₀ ν ≤ M₀ * finsetL2Norm s (fun i ↦ eLpNorm (f i) p₀ μ))
    (h₁ : ∀ f : ι → SimpleFunc α ℂ,
      eLpNorm ⇑(∑ i ∈ s, T i (f i)) q₁ ν ≤ M₁ * finsetL2Norm s (fun i ↦ eLpNorm (f i) p₁ μ))
    {f : ι → SimpleFunc α ℂ} {g : SimpleFunc β ℂ}
    (hf : finsetL2Norm s (fun i ↦ eLpNorm (f i) p μ) ≠ ∞) (hg : eLpNorm g q' ν ≠ ∞) :
    ‖∫ y, (∑ i ∈ s, T i (f i)) y * g y ∂ν‖ₑ ≤
      ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * finsetL2Norm s (fun i ↦ eLpNorm (f i) p μ) *
        eLpNorm g q' ν := by
  rcases eq_or_ne (finsetL2Norm s (fun i ↦ eLpNorm (f i) p μ)) 0 with hf0 | hf0
  · have hfi0 : ∀ i ∈ s, ⇑(f i) =ᵐ[μ] 0 :=
      fun i hi ↦ (eLpNorm_eq_zero_iff hp0).1 (finsetL2Norm_eq_zero_iff.mp hf0 i hi)
    have hT0 : eLpNorm ⇑(∑ i ∈ s, T i (f i)) q₀ ν = 0 := by
      refine nonpos_iff_eq_zero.1 ((h₀ f).trans_eq ?_)
      have h0 : finsetL2Norm s (fun i ↦ eLpNorm (f i) p₀ μ) = 0 :=
        finsetL2Norm_eq_zero_iff.mpr fun i hi ↦ by rw [eLpNorm_congr_ae (hfi0 i hi)]; simp
      rw [h0, mul_zero]
    have hT0' : ⇑(∑ i ∈ s, T i (f i)) =ᵐ[ν] 0 := (eLpNorm_eq_zero_iff hq₀.ne_zero).1 hT0
    rw [integral_eq_zero_of_ae (hT0'.mono fun y hy ↦ by simp [hy])]
    simp
  rcases eq_or_ne (eLpNorm g q' ν) 0 with hg0 | hg0
  · have hg0' : g =ᵐ[ν] 0 := (eLpNorm_eq_zero_iff hq'0).1 hg0
    rw [integral_eq_zero_of_ae (hg0'.mono fun y hy ↦ by simp [hy])]
    simp
  set a := (finsetL2Norm s (fun i ↦ eLpNorm (f i) p μ)).toReal
  set b := (eLpNorm g q' ν).toReal
  have ha : 0 < a := ENNReal.toReal_pos hf0 hf
  have hb : 0 < b := ENNReal.toReal_pos hg0 hg
  let f' : ι → SimpleFunc α ℂ := fun i ↦ (((a⁻¹ : ℝ) : ℂ) • f i)
  have hfa : finsetL2Norm s (fun i ↦ eLpNorm (f' i) p μ) ≤ 1 := by
    have hrew : (fun i ↦ eLpNorm (f' i) p μ) =
        fun i ↦ ENNReal.ofReal a⁻¹ * eLpNorm (f i) p μ := by
      ext i
      dsimp only [f']
      rw [FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 ha.le)]
    rw [hrew, finsetL2Norm_const_mul, ENNReal.ofReal_inv_of_pos ha,
      ENNReal.ofReal_toReal hf, ENNReal.inv_mul_cancel hf0 hf]
  have hgb : eLpNorm (((b⁻¹ : ℝ) : ℂ) • g) q' ν ≤ 1 := by
    rw [FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hb.le), ENNReal.ofReal_inv_of_pos hb,
      ENNReal.ofReal_toReal hg, ENNReal.inv_mul_cancel hg0 hg]
  have key := norm_integral_sum_mul_le_of_le_one s T hp₀ hp₁ hp0 hθ hpθ hq' h₀ h₁ hfa hgb
  have hscale : ∫ y, (∑ i ∈ s, T i (f' i)) y * ((((b⁻¹ : ℝ) : ℂ) • g) y) ∂ν =
      ((a⁻¹ * b⁻¹ : ℝ) : ℂ) * ∫ y, (∑ i ∈ s, T i (f i)) y * g y ∂ν := by
    rw [← integral_const_mul]
    have hsum_eq : ∑ i ∈ s, T i (f' i) = ((a⁻¹ : ℝ) : ℂ) • ∑ i ∈ s, T i (f i) := by
      simp_rw [f', map_smul, ← Finset.smul_sum]
    refine integral_congr_ae ?_
    filter_upwards [hsum_eq ▸ AEEqFun.coeFn_smul ((a⁻¹ : ℝ) : ℂ) (∑ i ∈ s, T i (f i))] with y hy
    rw [hy, _root_.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at key
  have hle : ‖∫ y, (∑ i ∈ s, T i (f i)) y * g y ∂ν‖ ≤
      (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ * a * b := by
    refine ((le_div_iff₀' (by positivity)).2 key).trans_eq ?_
    rw [div_eq_mul_inv, mul_inv, inv_inv, inv_inv]
    ring
  calc ‖∫ y, (∑ i ∈ s, T i (f i)) y * g y ∂ν‖ₑ
      = ENNReal.ofReal ‖∫ y, (∑ i ∈ s, T i (f i)) y * g y ∂ν‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ * a * b) := ENNReal.ofReal_le_ofReal hle
    _ = ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * finsetL2Norm s (fun i ↦ eLpNorm (f i) p μ) *
          eLpNorm g q' ν := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal hf, ENNReal.ofReal_toReal hg]
        congr
        rw [← NNReal.coe_rpow, ← NNReal.coe_rpow, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]

private theorem eLpNorm_sum_le_of_ne_top_or_sigmaFinite
    (s : Finset ι) {T : ι → SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ)}
    {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hν : q ≠ ∞ ∨ SigmaFinite ν) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f : ι → SimpleFunc α ℂ,
      eLpNorm ⇑(∑ i ∈ s, T i (f i)) q₀ ν ≤ M₀ * finsetL2Norm s (fun i ↦ eLpNorm (f i) p₀ μ))
    (h₁ : ∀ f : ι → SimpleFunc α ℂ,
      eLpNorm ⇑(∑ i ∈ s, T i (f i)) q₁ ν ≤ M₁ * finsetL2Norm s (fun i ↦ eLpNorm (f i) p₁ μ))
    (f : ι → SimpleFunc α ℂ) :
    eLpNorm ⇑(∑ i ∈ s, T i (f i)) q ν ≤
      ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * finsetL2Norm s (fun i ↦ eLpNorm (f i) p μ) := by
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have hq1 := TauCeti.one_le_of_inv_eq hq₀ hq₁ hθ' hq
  have hq' := TauCeti.inv_conjExponent_eq_of_inv_eq hq₀ hq₁ hθ' hq
  have hq₀c := ENNReal.HolderConjugate.conjExponent hq₀
  have hq₁c := ENNReal.HolderConjugate.conjExponent hq₁
  have hqc := ENNReal.HolderConjugate.conjExponent hq1
  have hq₀0 : q₀ ≠ 0 := (zero_lt_one.trans_le hq₀).ne'
  have hq₁0 : q₁ ≠ 0 := (zero_lt_one.trans_le hq₁).ne'
  by_cases hM : M₀ ^ (1 - θ) * M₁ ^ θ = 0
  · rcases mul_eq_zero.1 hM with h | h
    · have hM0 : M₀ = 0 := (NNReal.rpow_eq_zero_iff.1 h).1
      have hzero : eLpNorm ⇑(∑ i ∈ s, T i (f i)) q₀ ν = 0 :=
        nonpos_iff_eq_zero.1 ((h₀ f).trans_eq (by simp [hM0]))
      rw [eLpNorm_congr_ae ((eLpNorm_eq_zero_iff hq₀0).1 hzero)]
      simp
    · have hM1 : M₁ = 0 := (NNReal.rpow_eq_zero_iff.1 h).1
      have hzero : eLpNorm ⇑(∑ i ∈ s, T i (f i)) q₁ ν = 0 :=
        nonpos_iff_eq_zero.1 ((h₁ f).trans_eq (by simp [hM1]))
      rw [eLpNorm_congr_ae ((eLpNorm_eq_zero_iff hq₁0).1 hzero)]
      simp
  rcases eq_or_ne (finsetL2Norm s (fun i ↦ eLpNorm (f i) p μ)) ∞ with hf | hf
  · rw [hf, ENNReal.mul_top (by exact_mod_cast hM)]
    exact le_top
  have hp0 : p ≠ 0 := by
    rw [← ENNReal.inv_ne_top, TauCeti.inv_eq_ofReal_of_inv_eq hp₀ hp₁ hθ' hp]
    exact ENNReal.ofReal_ne_top
  have hfi_ne_top : ∀ i ∈ s, eLpNorm (f i) p μ ≠ ∞ := finsetL2Norm_ne_top_iff.mp hf
  have hfi_mem : ∀ i ∈ s, MemLp (f i) p₀ μ ∧ MemLp (f i) p₁ μ := by
    intro i hi
    rcases eq_or_ne p ∞ with hptop | hptop
    · obtain ⟨rfl, rfl⟩ := (TauCeti.eq_top_iff_of_inv_eq hθ hp).1 hptop
      exact ⟨(f i).memLp_top μ, (f i).memLp_top μ⟩
    · have hfib := SimpleFunc.measure_preimage_lt_top_of_memLp hp0 hptop (f i)
        (memLp_iff.2 (hfi_ne_top i hi).lt_top)
      exact ⟨SimpleFunc.memLp_of_finite_measure_preimage p₀ hfib,
        SimpleFunc.memLp_of_finite_measure_preimage p₁ hfib⟩
  have hT₀ : MemLp ⇑(∑ i ∈ s, T i (f i)) q₀ ν := by
    refine memLp_iff.2 ((h₀ f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_))
    exact (finsetL2Norm_ne_top_iff.mpr fun i hi ↦ (hfi_mem i hi).1.eLpNorm_lt_top.ne).lt_top
  have hT₁ : MemLp ⇑(∑ i ∈ s, T i (f i)) q₁ ν := by
    refine memLp_iff.2 ((h₁ f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_))
    exact (finsetL2Norm_ne_top_iff.mpr fun i hi ↦ (hfi_mem i hi).2.eLpNorm_lt_top.ne).lt_top
  have hTq : MemLp ⇑(∑ i ∈ s, T i (f i)) q ν := by
    rcases Set.mem_uIcc.1 (TauCeti.mem_uIcc_of_inv_eq hθ' hq) with ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩
    · exact hT₀.of_le_of_le hT₁ hq₀0 h₁' h₂'
    · exact hT₁.of_le_of_le hT₀ hq₁0 h₁' h₂'
  have key : ∀ g : SimpleFunc β ℂ, MemLp g q.conjExponent ν →
      ‖∫ y, (∑ i ∈ s, T i (f i)) y * g y ∂ν‖ₑ ≤
        ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * finsetL2Norm s (fun i ↦ eLpNorm (f i) p μ) *
          eLpNorm g q.conjExponent ν := fun g hg ↦
    enorm_integral_sum_mul_le_mul s T hp₀ hp₁ hp0 hqc.symm.ne_zero hθ hp hq' h₀ h₁ hf
      hg.eLpNorm_lt_top.ne
  rcases hν with hqtop | hν
  · exact hTq.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top hqtop key
  · exact hTq.eLpNorm_le_of_forall_enorm_integral_mul_le key

/-- **Finite-index $\ell^2(s; L^p(\mu)) \to L^q(\nu)$ Riesz–Thorin interpolation** on a
$\sigma$-finite target measure space `(β, ν)`. -/
theorem eLpNorm_sum_le_rpow_mul_rpow_finsetL2 [SigmaFinite ν]
    (s : Finset ι) {T : ι → SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ)}
    {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f : ι → SimpleFunc α ℂ,
      eLpNorm ⇑(∑ i ∈ s, T i (f i)) q₀ ν ≤ M₀ * finsetL2Norm s (fun i ↦ eLpNorm (f i) p₀ μ))
    (h₁ : ∀ f : ι → SimpleFunc α ℂ,
      eLpNorm ⇑(∑ i ∈ s, T i (f i)) q₁ ν ≤ M₁ * finsetL2Norm s (fun i ↦ eLpNorm (f i) p₁ μ))
    (f : ι → SimpleFunc α ℂ) :
    eLpNorm ⇑(∑ i ∈ s, T i (f i)) q ν ≤
      ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * finsetL2Norm s (fun i ↦ eLpNorm (f i) p μ) :=
  eLpNorm_sum_le_of_ne_top_or_sigmaFinite s hp₀ hp₁ hq₀ hq₁ hθ hp hq (Or.inr ‹_›) h₀ h₁ f

end MixedRieszThorinProof

section SchwartzConvolutionInterpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Convolution with a Schwartz kernel `ψ : 𝓢(E, ℂ)` as a complex-linear map on simple functions. -/
noncomputable def schwartzConvSimpleOp (ψ : 𝓢(E, ℂ)) :
    SimpleFunc E ℂ →ₗ[ℂ] (E →ₘ[volume] ℂ) where
  toFun u :=
    AEEqFun.mk (⇑ψ ⋆[lsmul ℂ ℂ, volume] ⇑u)
      (ψ.continuous.aestronglyMeasurable.convolution (lsmul ℂ ℂ) u.aestronglyMeasurable)
  map_add' u v := by
    have hint : ∀ (w : SimpleFunc E ℂ) (x : E),
        Integrable (fun t : E ↦ ψ t * w (x - t)) volume := fun w x ↦
      (ψ.memLp 1 volume).integrable_mul
        ((w.memLp_top volume).comp_measurePreserving (Measure.measurePreserving_sub_left volume x))
    refine AEEqFun.ext ?_
    filter_upwards [
      AEEqFun.coeFn_mk (⇑ψ ⋆[lsmul ℂ ℂ, volume] ⇑(u + v))
        (ψ.continuous.aestronglyMeasurable.convolution (lsmul ℂ ℂ) (u + v).aestronglyMeasurable),
      AEEqFun.coeFn_add
        (AEEqFun.mk (⇑ψ ⋆[lsmul ℂ ℂ, volume] ⇑u)
          (ψ.continuous.aestronglyMeasurable.convolution (lsmul ℂ ℂ) u.aestronglyMeasurable))
        (AEEqFun.mk (⇑ψ ⋆[lsmul ℂ ℂ, volume] ⇑v)
          (ψ.continuous.aestronglyMeasurable.convolution (lsmul ℂ ℂ) v.aestronglyMeasurable)),
      AEEqFun.coeFn_mk (⇑ψ ⋆[lsmul ℂ ℂ, volume] ⇑u)
        (ψ.continuous.aestronglyMeasurable.convolution (lsmul ℂ ℂ) u.aestronglyMeasurable),
      AEEqFun.coeFn_mk (⇑ψ ⋆[lsmul ℂ ℂ, volume] ⇑v)
        (ψ.continuous.aestronglyMeasurable.convolution (lsmul ℂ ℂ) v.aestronglyMeasurable)]
      with x hx hadd hxu hxv
    rw [hx, hadd, Pi.add_apply, hxu, hxv]
    simp only [MeasureTheory.convolution_def, lsmul_apply, smul_eq_mul, FunLike.coe_add,
      Pi.add_apply, mul_add]
    exact integral_add (hint u x) (hint v x)
  map_smul' c u := by
    refine AEEqFun.ext ?_
    filter_upwards [
      AEEqFun.coeFn_mk (⇑ψ ⋆[lsmul ℂ ℂ, volume] ⇑(c • u))
        (ψ.continuous.aestronglyMeasurable.convolution (lsmul ℂ ℂ) (c • u).aestronglyMeasurable),
      AEEqFun.coeFn_smul c
        (AEEqFun.mk (⇑ψ ⋆[lsmul ℂ ℂ, volume] ⇑u)
          (ψ.continuous.aestronglyMeasurable.convolution (lsmul ℂ ℂ) u.aestronglyMeasurable)),
      AEEqFun.coeFn_mk (⇑ψ ⋆[lsmul ℂ ℂ, volume] ⇑u)
        (ψ.continuous.aestronglyMeasurable.convolution (lsmul ℂ ℂ) u.aestronglyMeasurable)]
      with x hx hsmul hxu
    rw [hx, RingHom.id_apply, hsmul, Pi.smul_apply, hxu, smul_eq_mul]
    simp only [MeasureTheory.convolution_def, lsmul_apply, smul_eq_mul, FunLike.coe_smul,
      Pi.smul_apply]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ by ring)

@[simp]
lemma schwartzConvSimpleOp_ae_eq (ψ : 𝓢(E, ℂ)) (u : SimpleFunc E ℂ) :
    ⇑(schwartzConvSimpleOp ψ u) =ᵐ[volume] (⇑ψ ⋆[lsmul ℂ ℂ, volume] ⇑u) :=
  AEEqFun.coeFn_mk _ _

private lemma eLpNorm_conv_le_one_mul (ψ : 𝓢(E, ℂ)) {g : E → ℂ}
    (hg : AEStronglyMeasurable g volume) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm (⇑ψ ⋆[lsmul ℂ ℂ, volume] g) r volume ≤
      eLpNorm (ψ : E → ℂ) 1 volume * eLpNorm g r volume := by
  refine (eLpNorm_convolution_le (lsmul ℂ ℂ) ψ.continuous.aestronglyMeasurable hg hr).trans ?_
  grw [opENorm_lsmul_le, one_mul]

/-- Direct $L^\infty$ endpoint bound for a finite sum of Schwartz convolutions on simple
functions. -/
theorem simpleFunc_top_bound_convolution {ι : Type*} (s : Finset ι) (ψ : ι → 𝓢(E, ℂ))
    (u : ι → SimpleFunc E ℂ) :
    eLpNorm ⇑(∑ i ∈ s, schwartzConvSimpleOp (ψ i) (u i)) ∞ volume ≤
      finsetL2Norm s (fun i ↦ eLpNorm (ψ i : E → ℂ) 1 volume) *
        finsetL2Norm s (fun i ↦ eLpNorm (u i) ∞ volume) := by
  calc eLpNorm ⇑(∑ i ∈ s, schwartzConvSimpleOp (ψ i) (u i)) ∞ volume
      ≤ ∑ i ∈ s, eLpNorm (schwartzConvSimpleOp (ψ i) (u i)) ∞ volume := by
        have hsum : ⇑(∑ i ∈ s, schwartzConvSimpleOp (ψ i) (u i)) =ᵐ[volume]
            ∑ i ∈ s, ⇑(schwartzConvSimpleOp (ψ i) (u i)) :=
          AEEqFun.coeFn_finsetSum s fun i ↦ schwartzConvSimpleOp (ψ i) (u i)
        rw [eLpNorm_congr_ae hsum]
        exact eLpNorm_sum_le le_top
    _ ≤ ∑ i ∈ s, eLpNorm (ψ i : E → ℂ) 1 volume * eLpNorm (u i) ∞ volume := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [eLpNorm_congr_ae (schwartzConvSimpleOp_ae_eq (ψ i) (u i))]
        exact eLpNorm_conv_le_one_mul (ψ i) (u i).aestronglyMeasurable le_top
    _ ≤ finsetL2Norm s (fun i ↦ eLpNorm (ψ i : E → ℂ) 1 volume) *
          finsetL2Norm s (fun i ↦ eLpNorm (u i) ∞ volume) :=
        sum_mul_le_finsetL2Norm_mul s _ _

private lemma conv_sub_eq (ψ : 𝓢(E, ℂ)) {f g : E → ℂ} {r : ℝ≥0∞} (hr : 1 ≤ r)
    (hf : MemLp f r volume) (hg : MemLp g r volume) :
    (⇑ψ ⋆[lsmul ℂ ℂ, volume] (f - g)) =
      (⇑ψ ⋆[lsmul ℂ ℂ, volume] f) - (⇑ψ ⋆[lsmul ℂ ℂ, volume] g) := by
  have hint : ∀ (h : E → ℂ), MemLp h r volume → ∀ x : E,
      Integrable (fun t : E ↦ ψ t * h (x - t)) volume := by
    intro h hh x
    have h1 := SchwartzMap.integrable_sub_smul ψ hr hh x
    have hcomp := (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
      (Homeomorph.subLeft x).measurableEmbedding (g := fun y ↦ ψ (x - y) • h y)
    have heq : (fun t : E ↦ ψ t * h (x - t)) = (fun y ↦ ψ (x - y) • h y) ∘ (fun t ↦ x - t) := by
      ext t; simp [Function.comp_apply]
    rw [heq]
    exact hcomp.mpr h1
  ext x
  simp only [MeasureTheory.convolution_def, lsmul_apply, smul_eq_mul, Pi.sub_apply, mul_sub]
  exact integral_sub (hint f hf x) (hint g hg x)

/-- Density transfer of a finite-$r$ $\ell^2 L^r \to L^r$ bound for Schwartz convolution operators
from Schwartz functions `𝓢(E, ℂ)` to all simple functions `SimpleFunc E ℂ`. -/
theorem simpleFunc_bound_of_schwartz_convolution_bound {ι : Type*} (s : Finset ι)
    (ψ : ι → 𝓢(E, ℂ)) {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hrtop : r ≠ ∞) {M : ℝ≥0} (hM : 0 < M)
    (hS : ∀ f : ι → 𝓢(E, ℂ),
      eLpNorm (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] ⇑(f i)) x) r volume ≤
        M * finsetL2Norm s (fun i ↦ eLpNorm (f i : E → ℂ) r volume))
    (u : ι → SimpleFunc E ℂ) :
    eLpNorm ⇑(∑ i ∈ s, schwartzConvSimpleOp (ψ i) (u i)) r volume ≤
      M * finsetL2Norm s (fun i ↦ eLpNorm (u i) r volume) := by
  classical
  by_cases hfin : finsetL2Norm s (fun i ↦ eLpNorm (u i) r volume) = ∞
  · rw [hfin, ENNReal.mul_top (by exact_mod_cast hM.ne')]
    exact le_top
  have hu_mem : ∀ i ∈ s, MemLp (u i) r volume := fun i hi ↦
    memLp_iff.2 (finsetL2Norm_ne_top_iff.mp hfin i hi).lt_top
  let K : ℝ≥0∞ := finsetL2Norm s (fun i ↦ eLpNorm (ψ i : E → ℂ) 1 volume) + M
  have hK_ne_top : K ≠ ∞ := by
    refine ENNReal.add_ne_top.mpr ⟨finsetL2Norm_ne_top_iff.mpr fun i _ ↦ ?_, ENNReal.coe_ne_top⟩
    exact ((ψ i).memLp 1 volume).eLpNorm_lt_top.ne
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let denom : ℝ≥0∞ := (K + 1) * ((s.card : ℝ≥0∞) + 1)
  have hdenom_pos : denom ≠ 0 := mul_ne_zero (by simp) (by simp)
  have hdenom_top : denom ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hK_ne_top, ENNReal.one_ne_top⟩)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)
  set δ : ℝ := ((ε : ℝ≥0∞) / denom).toReal
  have hδ_pos : 0 < δ := ENNReal.toReal_pos
    (ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') hdenom_top).ne'
    (ENNReal.div_ne_top ENNReal.coe_ne_top hdenom_pos)
  have happrox : ∀ i : ι, ∃ φ : 𝓢(E, ℂ),
      i ∈ s → eLpNorm (⇑(u i) - ⇑φ) r volume ≤ ENNReal.ofReal δ := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨g, hg1, hg2, hg3⟩ :=
        MeasureTheory.MemLp.exist_eLpNorm_sub_le hrtop hr1 (hu_mem i hi) hδ_pos
      exact ⟨hg1.toSchwartzMap hg2, fun _ ↦ hg3⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose φ hφ using happrox
  have hδ_mul : (K + 1) * finsetL2Norm s (fun i ↦ eLpNorm (⇑(u i) - ⇑(φ i)) r volume) ≤ ε := by
    have hL2 : finsetL2Norm s (fun i ↦ eLpNorm (⇑(u i) - ⇑(φ i)) r volume) ≤
        ((s.card : ℝ≥0∞) + 1) * ENNReal.ofReal δ := by
      have h1 : finsetL2Norm s (fun i ↦ eLpNorm (⇑(u i) - ⇑(φ i)) r volume) ≤
          finsetL2Norm s (fun _ ↦ ENNReal.ofReal δ) :=
        finsetL2Norm_mono fun i hi ↦ hφ i hi
      refine h1.trans ?_
      rw [finsetL2Norm_const]
      gcongr
      calc (s.card : ℝ≥0∞) ^ (1 / 2 : ℝ)
          ≤ ((s.card : ℝ≥0∞) + 1) ^ (1 / 2 : ℝ) := by gcongr; exact le_self_add
        _ ≤ ((s.card : ℝ≥0∞) + 1) ^ (1 : ℝ) :=
            ENNReal.rpow_le_rpow_of_exponent_le (by simp) (by norm_num)
        _ = (s.card : ℝ≥0∞) + 1 := ENNReal.rpow_one _
    calc (K + 1) * finsetL2Norm s (fun i ↦ eLpNorm (⇑(u i) - ⇑(φ i)) r volume)
        ≤ (K + 1) * (((s.card : ℝ≥0∞) + 1) * ENNReal.ofReal δ) := by gcongr
      _ = denom * ENNReal.ofReal δ := by dsimp only [denom]; ring
      _ = denom * ((ε : ℝ≥0∞) / denom) := by
          rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top ENNReal.coe_ne_top hdenom_pos)]
      _ = (ε : ℝ≥0∞) := ENNReal.mul_div_cancel hdenom_pos hdenom_top
  have hsum_ae : ⇑(∑ i ∈ s, schwartzConvSimpleOp (ψ i) (u i)) =ᵐ[volume]
      fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] ⇑(u i)) x := by
    filter_upwards [(AEEqFun.coeFn_finsetSum s _).trans
      (eventuallyEq_sum fun i _ ↦ schwartzConvSimpleOp_ae_eq (ψ i) (u i))] with x hx
    rw [hx, Finset.sum_apply]
  have hsplit : (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] ⇑(u i)) x) =
      (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] (⇑(u i) - ⇑(φ i))) x) +
        (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] ⇑(φ i)) x) := by
    ext x
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [conv_sub_eq (ψ i) hr1 (hu_mem i hi) ((φ i).memLp r volume), Pi.sub_apply, sub_add_cancel]
  have hdiff_le :
      eLpNorm (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] (⇑(u i) - ⇑(φ i))) x) r volume ≤
        finsetL2Norm s (fun i ↦ eLpNorm (ψ i : E → ℂ) 1 volume) *
          finsetL2Norm s (fun i ↦ eLpNorm (⇑(u i) - ⇑(φ i)) r volume) := by
    have hfeq : (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] (⇑(u i) - ⇑(φ i))) x) =
        ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] (⇑(u i) - ⇑(φ i))) := by
      ext x; simp
    calc eLpNorm (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] (⇑(u i) - ⇑(φ i))) x) r volume
        ≤ ∑ i ∈ s, eLpNorm (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] (⇑(u i) - ⇑(φ i))) r volume := by
          rw [hfeq]; exact eLpNorm_sum_le hr1
      _ ≤ ∑ i ∈ s, eLpNorm (ψ i : E → ℂ) 1 volume * eLpNorm (⇑(u i) - ⇑(φ i)) r volume :=
          Finset.sum_le_sum fun i _ ↦
            eLpNorm_conv_le_one_mul (ψ i)
              ((u i).aestronglyMeasurable.sub (φ i).continuous.aestronglyMeasurable) hr1
      _ ≤ finsetL2Norm s (fun i ↦ eLpNorm (ψ i : E → ℂ) 1 volume) *
            finsetL2Norm s (fun i ↦ eLpNorm (⇑(u i) - ⇑(φ i)) r volume) :=
          sum_mul_le_finsetL2Norm_mul s _ _
  have hφ_norm : finsetL2Norm s (fun i ↦ eLpNorm (φ i : E → ℂ) r volume) ≤
      finsetL2Norm s (fun i ↦ eLpNorm (u i) r volume) +
        finsetL2Norm s (fun i ↦ eLpNorm (⇑(u i) - ⇑(φ i)) r volume) := by
    refine (finsetL2Norm_mono fun i _ ↦ ?_).trans (finsetL2Norm_add_le s _ _)
    have heq : (φ i : E → ℂ) = ⇑(u i) - (⇑(u i) - ⇑(φ i)) := by ext x; simp
    conv_lhs => rw [heq]
    exact eLpNorm_sub_le hr1
  calc eLpNorm ⇑(∑ i ∈ s, schwartzConvSimpleOp (ψ i) (u i)) r volume
      = eLpNorm (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] ⇑(u i)) x) r volume :=
        eLpNorm_congr_ae hsum_ae
    _ ≤ eLpNorm (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] (⇑(u i) - ⇑(φ i))) x) r volume +
          eLpNorm (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] ⇑(φ i)) x) r volume := by
        rw [hsplit]
        exact eLpNorm_add_le hr1
    _ ≤ finsetL2Norm s (fun i ↦ eLpNorm (ψ i : E → ℂ) 1 volume) *
            finsetL2Norm s (fun i ↦ eLpNorm (⇑(u i) - ⇑(φ i)) r volume) +
          M * finsetL2Norm s (fun i ↦ eLpNorm (φ i : E → ℂ) r volume) := by
        gcongr; exact hS φ
    _ ≤ finsetL2Norm s (fun i ↦ eLpNorm (ψ i : E → ℂ) 1 volume) *
            finsetL2Norm s (fun i ↦ eLpNorm (⇑(u i) - ⇑(φ i)) r volume) +
          M * (finsetL2Norm s (fun i ↦ eLpNorm (u i) r volume) +
            finsetL2Norm s (fun i ↦ eLpNorm (⇑(u i) - ⇑(φ i)) r volume)) := by
        gcongr
    _ = M * finsetL2Norm s (fun i ↦ eLpNorm (u i) r volume) +
          K * finsetL2Norm s (fun i ↦ eLpNorm (⇑(u i) - ⇑(φ i)) r volume) := by
        dsimp only [K]; ring
    _ ≤ M * finsetL2Norm s (fun i ↦ eLpNorm (u i) r volume) +
          (K + 1) * finsetL2Norm s (fun i ↦ eLpNorm (⇑(u i) - ⇑(φ i)) r volume) := by
        gcongr; exact le_self_add
    _ ≤ M * finsetL2Norm s (fun i ↦ eLpNorm (u i) r volume) + ε := by gcongr

/-- **Schwartz-space $\ell^2 L^p \to L^p$ Riesz–Thorin interpolation** for a finite sum of
convolution operators with Schwartz kernels. -/
theorem eLpNorm_sum_convolution_le_rpow_mul_rpow_finsetL2 {ι : Type*} (s : Finset ι)
    (ψ : ι → 𝓢(E, ℂ)) {p₀ p₁ p : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hptop : p ≠ ∞)
    {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ u : ι → SimpleFunc E ℂ,
      eLpNorm ⇑(∑ i ∈ s, schwartzConvSimpleOp (ψ i) (u i)) p₀ volume ≤
        M₀ * finsetL2Norm s (fun i ↦ eLpNorm (u i) p₀ volume))
    (h₁ : ∀ u : ι → SimpleFunc E ℂ,
      eLpNorm ⇑(∑ i ∈ s, schwartzConvSimpleOp (ψ i) (u i)) p₁ volume ≤
        M₁ * finsetL2Norm s (fun i ↦ eLpNorm (u i) p₁ volume))
    (f : ι → 𝓢(E, ℂ)) :
    eLpNorm (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] ⇑(f i)) x) p volume ≤
      ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * finsetL2Norm s (fun i ↦ eLpNorm (f i : E → ℂ) p volume) := by
  have hp1 : 1 ≤ p := TauCeti.one_le_of_inv_eq hp₀ hp₁ (Set.Ioo_subset_Icc_self hθ) hp
  have hinterp : ∀ u : ι → SimpleFunc E ℂ,
      eLpNorm ⇑(∑ i ∈ s, schwartzConvSimpleOp (ψ i) (u i)) p volume ≤
        ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * finsetL2Norm s (fun i ↦ eLpNorm (u i) p volume) :=
    eLpNorm_sum_le_rpow_mul_rpow_finsetL2 s (zero_lt_one.trans_le hp₀).ne'
      (zero_lt_one.trans_le hp₁).ne' hp₀ hp₁ hθ hp hp h₀ h₁
  let M : ℝ≥0 := M₀ ^ (1 - θ) * M₁ ^ θ
  let K : ℝ≥0∞ := finsetL2Norm s (fun i ↦ eLpNorm (ψ i : E → ℂ) 1 volume) + M
  have hK_ne_top : K ≠ ∞ := by
    refine ENNReal.add_ne_top.mpr ⟨finsetL2Norm_ne_top_iff.mpr fun i _ ↦ ?_, ENNReal.coe_ne_top⟩
    exact ((ψ i).memLp 1 volume).eLpNorm_lt_top.ne
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let denom : ℝ≥0∞ := (K + 1) * ((s.card : ℝ≥0∞) + 1)
  have hdenom_pos : denom ≠ 0 := mul_ne_zero (by simp) (by simp)
  have hdenom_top : denom ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hK_ne_top, ENNReal.one_ne_top⟩)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)
  set η : ℝ≥0∞ := (ε : ℝ≥0∞) / denom
  have hη_pos : η ≠ 0 := (ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') hdenom_top).ne'
  have happrox : ∀ i : ι, ∃ u : SimpleFunc E ℂ,
      eLpNorm (⇑(f i) - ⇑u) p volume < η ∧ MemLp u p volume :=
    fun i ↦ ((f i).memLp p volume).exists_simpleFunc_eLpNorm_sub_lt hptop hη_pos
  choose u hu_lt hu_mem using happrox
  have hη_mul : (K + 1) * finsetL2Norm s (fun i ↦ eLpNorm (⇑(f i) - ⇑(u i)) p volume) ≤ ε := by
    have hL2 : finsetL2Norm s (fun i ↦ eLpNorm (⇑(f i) - ⇑(u i)) p volume) ≤
        ((s.card : ℝ≥0∞) + 1) * η := by
      have h1 : finsetL2Norm s (fun i ↦ eLpNorm (⇑(f i) - ⇑(u i)) p volume) ≤
          finsetL2Norm s (fun _ ↦ η) :=
        finsetL2Norm_mono fun i _ ↦ (hu_lt i).le
      refine h1.trans ?_
      rw [finsetL2Norm_const]
      gcongr
      calc (s.card : ℝ≥0∞) ^ (1 / 2 : ℝ)
          ≤ ((s.card : ℝ≥0∞) + 1) ^ (1 / 2 : ℝ) := by gcongr; exact le_self_add
        _ ≤ ((s.card : ℝ≥0∞) + 1) ^ (1 : ℝ) :=
            ENNReal.rpow_le_rpow_of_exponent_le (by simp) (by norm_num)
        _ = (s.card : ℝ≥0∞) + 1 := ENNReal.rpow_one _
    calc (K + 1) * finsetL2Norm s (fun i ↦ eLpNorm (⇑(f i) - ⇑(u i)) p volume)
        ≤ (K + 1) * (((s.card : ℝ≥0∞) + 1) * η) := by gcongr
      _ = denom * ((ε : ℝ≥0∞) / denom) := by dsimp only [denom, η]; ring
      _ = (ε : ℝ≥0∞) := ENNReal.mul_div_cancel hdenom_pos hdenom_top
  have hsplit : (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] ⇑(f i)) x) =
      (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] (⇑(f i) - ⇑(u i))) x) +
        (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] ⇑(u i)) x) := by
    ext x
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conv_sub_eq (ψ i) hp1 ((f i).memLp p volume) (hu_mem i), Pi.sub_apply, sub_add_cancel]
  have hsum_ae : ⇑(∑ i ∈ s, schwartzConvSimpleOp (ψ i) (u i)) =ᵐ[volume]
      fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] ⇑(u i)) x := by
    filter_upwards [(AEEqFun.coeFn_finsetSum s _).trans
      (eventuallyEq_sum fun i _ ↦ schwartzConvSimpleOp_ae_eq (ψ i) (u i))] with x hx
    rw [hx, Finset.sum_apply]
  have hdiff_le :
      eLpNorm (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] (⇑(f i) - ⇑(u i))) x) p volume ≤
        finsetL2Norm s (fun i ↦ eLpNorm (ψ i : E → ℂ) 1 volume) *
          finsetL2Norm s (fun i ↦ eLpNorm (⇑(f i) - ⇑(u i)) p volume) := by
    have hfeq : (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] (⇑(f i) - ⇑(u i))) x) =
        ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] (⇑(f i) - ⇑(u i))) := by
      ext x; simp
    calc eLpNorm (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] (⇑(f i) - ⇑(u i))) x) p volume
        ≤ ∑ i ∈ s, eLpNorm (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] (⇑(f i) - ⇑(u i))) p volume := by
          rw [hfeq]; exact eLpNorm_sum_le hp1
      _ ≤ ∑ i ∈ s, eLpNorm (ψ i : E → ℂ) 1 volume * eLpNorm (⇑(f i) - ⇑(u i)) p volume :=
          Finset.sum_le_sum fun i _ ↦
            eLpNorm_conv_le_one_mul (ψ i)
              ((f i).continuous.aestronglyMeasurable.sub (u i).aestronglyMeasurable) hp1
      _ ≤ finsetL2Norm s (fun i ↦ eLpNorm (ψ i : E → ℂ) 1 volume) *
            finsetL2Norm s (fun i ↦ eLpNorm (⇑(f i) - ⇑(u i)) p volume) :=
          sum_mul_le_finsetL2Norm_mul s _ _
  have hu_norm : finsetL2Norm s (fun i ↦ eLpNorm (u i) p volume) ≤
      finsetL2Norm s (fun i ↦ eLpNorm (f i : E → ℂ) p volume) +
        finsetL2Norm s (fun i ↦ eLpNorm (⇑(f i) - ⇑(u i)) p volume) := by
    refine (finsetL2Norm_mono fun i _ ↦ ?_).trans (finsetL2Norm_add_le s _ _)
    have heq : (u i : E → ℂ) = ⇑(f i) - (⇑(f i) - ⇑(u i)) := by ext x; simp
    conv_lhs => rw [heq]
    exact eLpNorm_sub_le hp1
  calc eLpNorm (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] ⇑(f i)) x) p volume
      ≤ eLpNorm (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] (⇑(f i) - ⇑(u i))) x) p volume +
          eLpNorm (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] ⇑(u i)) x) p volume := by
        rw [hsplit]
        exact eLpNorm_add_le hp1
    _ ≤ finsetL2Norm s (fun i ↦ eLpNorm (ψ i : E → ℂ) 1 volume) *
            finsetL2Norm s (fun i ↦ eLpNorm (⇑(f i) - ⇑(u i)) p volume) +
          M * finsetL2Norm s (fun i ↦ eLpNorm (u i) p volume) := by
        gcongr
        rw [← eLpNorm_congr_ae hsum_ae]
        exact hinterp u
    _ ≤ finsetL2Norm s (fun i ↦ eLpNorm (ψ i : E → ℂ) 1 volume) *
            finsetL2Norm s (fun i ↦ eLpNorm (⇑(f i) - ⇑(u i)) p volume) +
          M * (finsetL2Norm s (fun i ↦ eLpNorm (f i : E → ℂ) p volume) +
            finsetL2Norm s (fun i ↦ eLpNorm (⇑(f i) - ⇑(u i)) p volume)) := by
        gcongr
    _ = M * finsetL2Norm s (fun i ↦ eLpNorm (f i : E → ℂ) p volume) +
          K * finsetL2Norm s (fun i ↦ eLpNorm (⇑(f i) - ⇑(u i)) p volume) := by
        dsimp only [K]; ring
    _ ≤ M * finsetL2Norm s (fun i ↦ eLpNorm (f i : E → ℂ) p volume) +
          (K + 1) * finsetL2Norm s (fun i ↦ eLpNorm (⇑(f i) - ⇑(u i)) p volume) := by
        gcongr; exact le_self_add
    _ ≤ M * finsetL2Norm s (fun i ↦ eLpNorm (f i : E → ℂ) p volume) + ε := by gcongr

end SchwartzConvolutionInterpolation

end MeasureTheory
