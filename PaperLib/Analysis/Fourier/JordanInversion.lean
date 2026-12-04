/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Jordan's Classical Dirichlet-Integral Fourier Inversion on `ℝ`

Pointwise Fourier inversion on $\mathbb{R}$ for continuous integrable $g \colon \mathbb{R} \to
\mathbb{R}$ of locally bounded variation (Titchmarsh, *Introduction to the Theory of Fourier
Integrals*, 2nd ed., 1948, §1.9; Donoghue, *Distributions and Fourier Transforms*, 1969;
Zygmund, *Trigonometric Series*, 1959, Ch. II).

## Main declarations

* `MeasureTheory.abs_intervalIntegral_mul_sin_div_le_of_monotoneOn`: monotone Bonnet bound.
* `MeasureTheory.abs_intervalIntegral_mul_sin_div_le_variationOnFromTo`: BV Bonnet bound.
* `MeasureTheory.dirichletFourierIntegral_eq_of_integrable`: Fubini reduction to $(0, \infty)$.
* `MeasureTheory.tendsto_re_dirichletFourierIntegral_of_locallyBoundedVariation`: half-line form.
* `MeasureTheory.tendsto_dirichletFourierIntegral_of_locallyBoundedVariation`: complex form.
* `MeasureTheory.tendsto_dirichletFourierIntegral_exp_neg_abs`: non-smooth example $e^{-|v|}$.
* `MeasureTheory.eight_mul_lt_abs_intervalIntegral_sub_one_mul_sin_div`: sharpness of $\psi(0)=0$.
-/

public section

open Filter Set
open scoped Topology FourierTransform

namespace MeasureTheory

private lemma sin_div_ae_eq_sinc : (fun x : ℝ ↦ Real.sin x / x) =ᵐ[volume] Real.sinc := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
  exact (Real.sinc_of_ne_zero hx).symm

private lemma intervalIntegrable_sin_div (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Real.sin x / x) volume a b :=
  (Real.continuous_sinc.intervalIntegrable a b).congr_ae
    (ae_restrict_of_ae sin_div_ae_eq_sinc.symm)

private lemma abs_intervalIntegral_zero_sin_div_le_self {R : ℝ} (hR : 0 ≤ R) :
    |∫ x in (0 : ℝ)..R, Real.sin x / x| ≤ R := by
  rw [intervalIntegral.integral_congr_ae (sin_div_ae_eq_sinc.mono fun _ hx _ ↦ hx),
    ← Real.norm_eq_abs]
  simpa [abs_of_nonneg hR] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := R) (C := 1) fun x _ ↦ (Real.norm_eq_abs _).trans_le (Real.abs_sinc_le_one x)

private lemma abs_intervalIntegral_zero_sin_div_le {R : ℝ} (hR : 0 ≤ R) :
    |∫ x in (0 : ℝ)..R, Real.sin x / x| ≤ 4 := by
  rcases le_total R 1 with hR1 | h1R
  · exact (abs_intervalIntegral_zero_sin_div_le_self hR).trans (by linarith)
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sin_div 0 1) (intervalIntegrable_sin_div 1 R)
    have hint_cos : IntervalIntegrable (fun x : ℝ ↦ Real.cos x / x ^ 2) volume 1 R :=
      (Real.continuous_cos.continuousOn.div (continuousOn_pow 2) fun x hx ↦
        pow_ne_zero 2 (by linarith [hx.1])).intervalIntegrable_of_Icc h1R
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -Real.cos t / t)
      (fun x hx ↦ by
        rw [uIcc_of_le h1R] at hx; have hx0 : x ≠ 0 := by linarith [hx.1]
        exact (((Real.hasDerivAt_cos x).neg).div (hasDerivAt_id' x) hx0).congr_deriv
          (by dsimp; field_simp [hx0]; ring)) ((intervalIntegrable_sin_div 1 R).add hint_cos)
    rw [intervalIntegral.integral_add (intervalIntegrable_sin_div 1 R) hint_cos] at hftc1
    have hint_inv : IntervalIntegrable (fun x : ℝ ↦ (x ^ 2)⁻¹) volume 1 R :=
      ((continuousOn_pow 2).inv₀ fun x hx ↦
        pow_ne_zero 2 (by linarith [hx.1])).intervalIntegrable_of_Icc h1R
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ by
      rw [uIcc_of_le h1R] at hx
      exact ((hasDerivAt_inv (by linarith [hx.1] : x ≠ 0)).neg).congr_deriv (neg_neg _)) hint_inv
    have htail : |∫ x in (1 : ℝ)..R, Real.cos x / x ^ 2| ≤ 1 :=
      (intervalIntegral.abs_integral_le_integral_abs h1R).trans
        ((intervalIntegral.integral_mono_on h1R hint_cos.abs hint_inv fun x _ ↦ by
          rw [abs_div, abs_of_nonneg (sq_nonneg x), div_eq_mul_inv]
          exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg x))
            (Real.abs_cos_le_one x)).trans
          (by rw [hftc2]; norm_num; linarith [inv_nonneg.mpr hR]))
    have hR_le : |Real.cos R / R| ≤ 1 := by
      have hRpos : 0 < R := by linarith
      rw [abs_div, abs_of_pos hRpos, div_le_one hRpos]; exact (Real.abs_cos_le_one R).trans h1R
    have hbdry : |-Real.cos R / R - -Real.cos 1 / 1| ≤ 2 := by
      rw [show -Real.cos R / R - -Real.cos 1 / 1 = -(Real.cos R / R) + Real.cos 1 by ring]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [Real.abs_cos_le_one 1])
    rw [← hsplit, show ∫ x in (1 : ℝ)..R, Real.sin x / x =
      (-Real.cos R / R - -Real.cos 1 / 1) - ∫ x in (1 : ℝ)..R, Real.cos x / x ^ 2 by linarith]
    have h01 := abs_intervalIntegral_zero_sin_div_le_self zero_le_one
    exact (abs_add_le _ _).trans
      ((add_le_add h01 ((abs_sub _ _).trans (add_le_add hbdry htail))).trans (by norm_num))

private lemma abs_intervalIntegral_sin_div_le_eight {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |∫ x in a..b, Real.sin x / x| ≤ 8 := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sin_div 0 a) (intervalIntegrable_sin_div a b)
  rw [show ∫ x in a..b, Real.sin x / x =
    (∫ x in (0 : ℝ)..b, Real.sin x / x) - ∫ x in (0 : ℝ)..a, Real.sin x / x by linarith]
  exact (abs_sub _ _).trans ((add_le_add (abs_intervalIntegral_zero_sin_div_le (ha.trans hab))
    (abs_intervalIntegral_zero_sin_div_le ha)).trans (by norm_num))

private lemma abs_sin_mul_div_le {T : ℝ} (hT : 0 ≤ T) (w : ℝ) : |Real.sin (T * w) / w| ≤ T := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · simp
  · by_cases hw : w = 0
    · simp [hw, hTpos.le]
    · rw [show Real.sin (T * w) / w = T * Real.sinc (T * w) by
        rw [Real.sinc_of_ne_zero (mul_ne_zero hTpos.ne' hw)]; field_simp [hTpos.ne', hw],
        abs_mul, abs_of_pos hTpos]
      exact mul_le_of_le_one_right hTpos.le (Real.abs_sinc_le_one (T * w))

private lemma intervalIntegrable_mul_sin_mul_div {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (T : ℝ) :
    IntervalIntegrable (fun w : ℝ ↦ f w * (Real.sin (T * w) / w)) volume a b := by
  by_cases hT : T = 0
  · subst hT; simp
  · have hcont : ContinuousOn (fun w : ℝ ↦ f w * (T * Real.sinc (T * w))) (uIcc a b) :=
      uIcc_of_le hab ▸ hf.mul (continuousOn_const.mul
        (Real.continuous_sinc.comp (continuous_const.mul continuous_id')).continuousOn)
    refine hcont.intervalIntegrable.congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with w hw
    rw [Real.sinc_of_ne_zero (mul_ne_zero hT hw)]; field_simp [hT, hw]

private lemma intervalIntegral_sin_mul_div_eq {a b T : ℝ} (hT : 0 < T) :
    ∫ w in a..b, Real.sin (T * w) / w = ∫ x in (T * a)..(T * b), Real.sin x / x := by
  simp_rw [show ∀ w : ℝ, Real.sin (T * w) / w = T * (Real.sin (T * w) / (T * w)) from fun w ↦ by
    rw [mul_comm T w, ← div_div, mul_div_cancel₀ _ hT.ne'], intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ ↦ Real.sin x / x) hT.ne', smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]

private lemma exists_mem_Ioc_grid {δ : ℝ} {N : ℕ} (hN : 0 < N) {w : ℝ} (hw : w ∈ Ioc 0 δ) :
    ∃ m < N, w ∈ Ioc ((m : ℝ) * δ / (N : ℝ)) (((m + 1 : ℕ) : ℝ) * δ / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  suffices ∀ n : ℕ, 0 < n → w ≤ (n : ℝ) * δ / (N : ℝ) →
      ∃ m < n, w ∈ Ioc ((m : ℝ) * δ / (N : ℝ)) (((m + 1 : ℕ) : ℝ) * δ / (N : ℝ)) from
    this N hN (by rw [mul_div_cancel_left₀ δ hN_pos.ne']; exact hw.2)
  intro n; induction n with
  | zero => exact fun h0 ↦ absurd h0 (lt_irrefl 0)
  | succ k ih =>
    intro _ hwk; rcases lt_or_ge ((k : ℝ) * δ / (N : ℝ)) w with hgt | hle
    · exact ⟨k, Nat.lt_succ_self k, hgt, hwk⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp only [Nat.cast_zero, zero_mul, zero_div] at hle; linarith [hw.1]
      · obtain ⟨m, hmk, hm⟩ := ih hkpos hle; exact ⟨m, Nat.lt_succ_of_lt hmk, hm⟩

/-- **Monotone Bonnet–Dirichlet Bound**: for continuous monotone $\psi \colon [0, \delta] \to
\mathbb{R}$ ($\delta \ge 0$) with $\psi(0) = 0$ and $T > 0$,
$|\int_0^\delta \psi(w)\,(\sin(T w)/w)\,\mathrm{d}w| \le 8\,\psi(\delta)$. -/
theorem abs_intervalIntegral_mul_sin_div_le_of_monotoneOn {ψ : ℝ → ℝ} {δ T : ℝ}
    (hδ : 0 ≤ δ) (hT : 0 < T) (hcont : ContinuousOn ψ (Icc 0 δ))
    (hmono : MonotoneOn ψ (Icc 0 δ)) (h0 : ψ 0 = 0) :
    |∫ w in (0 : ℝ)..δ, ψ w * (Real.sin (T * w) / w)| ≤ 8 * ψ δ := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · simp [h0]
  set K : ℝ → ℝ := fun w ↦ Real.sin (T * w) / w
  have hK_ioc : IntegrableOn K (Ioc 0 δ) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hδ]
    simpa [K] using intervalIntegrable_mul_sin_mul_div (f := fun _ ↦ 1) hδ continuousOn_const T
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hdenom : 0 < T * δ + 1 := by positivity
  set η : ℝ := ε / (T * δ + 1); have hη : 0 < η := div_pos hε hdenom
  obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) η hη
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (δ / r); set N : ℕ := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos N₀; have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hmesh_lt : δ / (N : ℝ) < r := by
    rw [div_lt_iff₀ hN_real, ← div_lt_iff₀' hr_pos]
    exact hN₀.trans_le (by exact_mod_cast Nat.le_succ N₀)
  let x : ℕ → ℝ := fun k ↦ (k : ℝ) * δ / (N : ℝ)
  have hx_mem : ∀ k ≤ N, x k ∈ Icc 0 δ := fun k hk ↦ ⟨by positivity, by
    rw [div_le_iff₀ hN_real]; have : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk; nlinarith⟩
  have hx_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → x i ≤ x j := fun _ _ hij ↦ by dsimp [x]; gcongr
  let term : ℕ → ℝ → ℝ := fun k w ↦
    ((ψ (x (k + 1)) - ψ (x k)) * (Ioc (x k) δ).indicator (fun _ ↦ (1 : ℝ)) w) * K w
  have hterm_int : ∀ k ∈ Finset.range N, IntervalIntegrable (term k) volume 0 δ := fun k _ ↦ by
    rw [show term k = fun w ↦ (ψ (x (k + 1)) - ψ (x k)) * (Ioc (x k) δ).indicator K w from
      funext fun w ↦ by dsimp [term]; by_cases hw : w ∈ Ioc (x k) δ <;> simp [hw],
      intervalIntegrable_iff_integrableOn_Ioc_of_le hδ]
    exact (hK_ioc.indicator measurableSet_Ioc).const_mul _
  let ψStep : ℝ → ℝ := fun w ↦
    ∑ k ∈ Finset.range N, (ψ (x (k + 1)) - ψ (x k)) * (Ioc (x k) δ).indicator (fun _ ↦ (1 : ℝ)) w
  have hStep_int : IntervalIntegrable (fun w ↦ ψStep w * K w) volume 0 δ :=
    (show (fun w ↦ ψStep w * K w) = ∑ k ∈ Finset.range N, term k from
      funext fun w ↦ by simp [ψStep, term, Finset.sum_mul, Finset.sum_apply]) ▸
      IntervalIntegrable.sum (Finset.range N) hterm_int
  have hStep_bound : |∫ w in (0 : ℝ)..δ, ψStep w * K w| ≤ 8 * ψ δ := by
    have heval : ∀ k ∈ Finset.range N, ∫ w in (0 : ℝ)..δ, term k w =
        (ψ (x (k + 1)) - ψ (x k)) * ∫ w in (x k)..δ, K w := fun k hk ↦ by
      have hx_k := hx_mem k (Nat.le_of_lt (Finset.mem_range.mp hk))
      dsimp [term]; simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
      congr 1; rw [show (fun w : ℝ ↦ (Ioc (x k) δ).indicator (fun _ ↦ (1 : ℝ)) w * K w) =
        (Ioc (x k) δ).indicator K from funext fun w ↦ by
          by_cases hw : w ∈ Ioc (x k) δ <;> simp [hw],
        intervalIntegral.integral_of_le hδ, intervalIntegral.integral_of_le hx_k.2,
        setIntegral_indicator measurableSet_Ioc,
        inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hx_k.1)]
    rw [show (fun w ↦ ψStep w * K w) = fun w ↦ ∑ k ∈ Finset.range N, term k w from
        funext fun _ ↦ by simp [ψStep, term, Finset.sum_mul],
      intervalIntegral.integral_finsetSum hterm_int, Finset.sum_congr rfl heval]
    have hle_sum : ∑ k ∈ Finset.range N, |(ψ (x (k + 1)) - ψ (x k)) * ∫ w in (x k)..δ, K w| ≤
        ∑ k ∈ Finset.range N, (ψ (x (k + 1)) - ψ (x k)) * 8 := by
      refine Finset.sum_le_sum fun k hk ↦ ?_; have hk_lt := Finset.mem_range.mp hk
      have hnonneg := sub_nonneg.mpr
        (hmono (hx_mem k hk_lt.le) (hx_mem (k + 1) hk_lt) (hx_mono (Nat.le_succ k)))
      rw [abs_mul, abs_of_nonneg hnonneg]; refine mul_le_mul_of_nonneg_left ?_ hnonneg
      dsimp [K]; rw [intervalIntegral_sin_mul_div_eq hT]
      exact abs_intervalIntegral_sin_div_le_eight (mul_nonneg hT.le (hx_mem k hk_lt.le).1)
        (mul_le_mul_of_nonneg_left (hx_mem k hk_lt.le).2 hT.le)
    have htel : (∑ k ∈ Finset.range N, (ψ (x (k + 1)) - ψ (x k)) * 8) = 8 * ψ δ := by
      rw [← Finset.sum_mul, Finset.sum_range_sub (fun k ↦ ψ (x k)) N,
        show x N = δ from mul_div_cancel_left₀ δ hN_real.ne']; simp [x, h0, mul_comm]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hle_sum.trans_eq htel)
  have herr_pt : ∀ w ∈ Ioc 0 δ, ‖(ψ w - ψStep w) * K w‖ ≤ η * T := fun w hw ↦ by
    obtain ⟨m, hm_lt, hmw⟩ := exists_mem_Ioc_grid hN_pos hw
    have hm1_le : m + 1 ≤ N := Nat.succ_le_of_lt hm_lt
    have hStep_val : ψStep w = ψ (x (m + 1)) := by
      dsimp [ψStep]; rw [← Finset.sum_subset (Finset.range_mono hm1_le)]
      · have hon : ∀ k ∈ Finset.range (m + 1),
            (ψ (x (k + 1)) - ψ (x k)) * (Ioc (x k) δ).indicator (fun _ ↦ (1 : ℝ)) w =
              ψ (x (k + 1)) - ψ (x k) := fun k hk ↦ by
          simp [show w ∈ Ioc (x k) δ from
            ⟨(hx_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans_lt hmw.1, hw.2⟩]
        rw [Finset.sum_congr rfl hon, Finset.sum_range_sub (fun k ↦ ψ (x k)) (m + 1)]
        simp [x, h0]
      · intro k _ hk_not; have hmk : m + 1 ≤ k := not_lt.mp (mt Finset.mem_range.mpr hk_not)
        simp [show w ∉ Ioc (x k) δ from fun h ↦ not_lt_of_ge (hmw.2.trans (hx_mono hmk)) h.1]
    rw [Real.norm_eq_abs, hStep_val, abs_mul]
    have hdist : dist w (x (m + 1)) < r := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmw.2)]
      linarith [hmw.1, show x (m + 1) - x m = δ / (N : ℝ) by dsimp [x]; push_cast; ring]
    exact mul_le_mul ((Real.dist_eq (ψ w) (ψ (x (m + 1))) ▸
      hr w ⟨hw.1.le, hw.2⟩ (x (m + 1)) (hx_mem (m + 1) hm1_le) hdist).le)
      (abs_sin_mul_div_le hT.le w) (abs_nonneg _) hη.le
  have herr_int : |∫ w in (0 : ℝ)..δ, (ψ w - ψStep w) * K w| ≤ ε := by
    rw [← Real.norm_eq_abs]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := δ)
      (C := η * T) fun w hw ↦ herr_pt w (by simpa [uIoc_of_le hδ] using hw)
    rw [sub_zero, abs_of_pos hδ_pos] at h1; nlinarith [div_mul_cancel₀ ε hdenom.ne', hη.le]
  have hdiff_int : IntervalIntegrable (fun w ↦ (ψ w - ψStep w) * K w) volume 0 δ := by
    simpa [sub_mul] using (intervalIntegrable_mul_sin_mul_div hδ hcont T).sub hStep_int
  rw [show ∫ w in (0 : ℝ)..δ, ψ w * K w =
      (∫ w in (0 : ℝ)..δ, ψStep w * K w) + ∫ w in (0 : ℝ)..δ, (ψ w - ψStep w) * K w by
    rw [← intervalIntegral.integral_add hStep_int hdiff_int]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
  exact (abs_add_le _ _).trans (add_le_add hStep_bound herr_int)

/-- **Bounded-Variation Bonnet–Dirichlet Bound**: for continuous bounded-variation
$\varphi \colon [0, \delta] \to \mathbb{R}$ ($\delta \ge 0$) with $\varphi(0) = 0$ and $T > 0$,
$|\int_0^\delta \varphi(w)\,(\sin(T w)/w)\,\mathrm{d}w| \le 8\,V_0^\delta(\varphi)$. -/
theorem abs_intervalIntegral_mul_sin_div_le_variationOnFromTo {φ : ℝ → ℝ} {δ T : ℝ}
    (hδ : 0 ≤ δ) (hT : 0 < T) (hcont : ContinuousOn φ (Icc 0 δ))
    (hbv : BoundedVariationOn φ (Icc 0 δ)) (h0 : φ 0 = 0) :
    |∫ w in (0 : ℝ)..δ, φ w * (Real.sin (T * w) / w)| ≤
      8 * variationOnFromTo φ (Icc 0 δ) 0 δ := by
  set s : Set ℝ := Icc 0 δ; have h0s : (0 : ℝ) ∈ s := ⟨le_rfl, hδ⟩
  have hcont_v : ContinuousOn (variationOnFromTo φ s 0) s := fun x hx ↦
    (hbv.continuousWithinAt_variationOnFromTo_iff h0s hx).mpr (hcont x hx)
  set P : ℝ → ℝ := variationOnFromTo φ s 0 + φ; set Q : ℝ → ℝ := variationOnFromTo φ s 0 - φ
  have hP_bd := abs_intervalIntegral_mul_sin_div_le_of_monotoneOn hδ hT (hcont_v.add hcont)
    (variationOnFromTo.add_self_monotoneOn hbv.locallyBoundedVariationOn h0s)
    (by simp [variationOnFromTo.self, h0])
  have hQ_bd := abs_intervalIntegral_mul_sin_div_le_of_monotoneOn hδ hT (hcont_v.sub hcont)
    (variationOnFromTo.sub_self_monotoneOn hbv.locallyBoundedVariationOn h0s)
    (by simp [variationOnFromTo.self, h0])
  set K : ℝ → ℝ := fun w ↦ Real.sin (T * w) / w
  have hP_int := intervalIntegrable_mul_sin_mul_div hδ (hcont_v.add hcont) T
  have hQ_int := intervalIntegrable_mul_sin_mul_div hδ (hcont_v.sub hcont) T
  rw [show ∫ w in (0 : ℝ)..δ, φ w * K w = (1 / 2 : ℝ) * (∫ w in (0 : ℝ)..δ, P w * K w) -
      (1 / 2 : ℝ) * ∫ w in (0 : ℝ)..δ, Q w * K w by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hP_int.const_mul _) (hQ_int.const_mul _)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [P, Q]; ring]
  have htri := abs_sub ((1 / 2 : ℝ) * ∫ w in (0 : ℝ)..δ, P w * K w)
    ((1 / 2 : ℝ) * ∫ w in (0 : ℝ)..δ, Q w * K w)
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] at htri
  linarith [show (1 / 2 : ℝ) * (8 * P δ) + (1 / 2 : ℝ) * (8 * Q δ) =
    8 * variationOnFromTo φ s 0 δ by dsimp [P, Q]; ring]

private lemma intervalIntegral_exp_mul_I_eq {T ω : ℝ} (hω : ω ≠ 0) :
    ∫ t in (-T)..T, Complex.exp ((t : ℂ) * (ω : ℂ) * Complex.I) =
      ((2 * (Real.sin (T * ω) / ω) : ℝ) : ℂ) := by
  have hpt : (fun t : ℝ ↦ Complex.exp ((t : ℂ) * (ω : ℂ) * Complex.I)) = fun t : ℝ ↦
      ((Real.cos (t * ω) : ℝ) : ℂ) + ((Real.sin (t * ω) : ℝ) : ℂ) * Complex.I := funext fun t ↦ by
    rw [show (t : ℂ) * (ω : ℂ) * Complex.I = ((t * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
  rw [hpt, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) (-T) T)
    (Continuous.intervalIntegrable (by fun_prop) (-T) T)]
  have hcos : ∫ t in (-T)..T, ((Real.cos (t * ω) : ℝ) : ℂ) =
      ((2 * (Real.sin (T * ω) / ω) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal]; congr 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
      simpa [mul_div_cancel_right₀ _ hω] using ((hasDerivAt_id' t).mul_const ω).sin.div_const ω)
      (Continuous.intervalIntegrable (by fun_prop) (-T) T), neg_mul, Real.sin_neg]; ring
  have hsin : ∫ t in (-T)..T, ((Real.sin (t * ω) : ℝ) : ℂ) * Complex.I = 0 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
    have h := intervalIntegral.integral_comp_neg (a := -T) (b := T) (fun t : ℝ ↦ Real.sin (t * ω))
    simp only [neg_neg, neg_mul, Real.sin_neg, intervalIntegral.integral_neg] at h
    simp [show ∫ t in (-T)..T, Real.sin (t * ω) = 0 by linarith]
  rw [hcos, hsin, add_zero]

private lemma integrable_sub_left_real {f : ℝ → ℝ} (hf : Integrable f volume) (u : ℝ) :
    Integrable (fun w : ℝ ↦ f (u - w)) volume := by
  have heq : (fun w : ℝ ↦ f (u - w)) = fun w ↦ f (u + -1 * w) := funext fun _ ↦ by ring_nf
  exact heq ▸ (hf.comp_add_left u).comp_mul_left' (R := -1) (by norm_num)

private lemma integrable_symm_mul {g K : ℝ → ℝ} (hg : Integrable g volume) (u : ℝ) {C : ℝ}
    (hKm : AEStronglyMeasurable K volume) (hKb : ∀ w, |K w| ≤ C) :
    Integrable (fun w ↦ (g (u + w) + g (u - w)) * K w) volume := by
  have hsub := integrable_sub_left_real hg u
  refine (((hg.comp_add_left u).norm.add hsub.norm).mul_const C).mono'
    ((((hg.comp_add_left u).add hsub).aestronglyMeasurable).mul hKm)
    (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul (abs_add_le _ _) (hKb w) (abs_nonneg _) (by positivity)

/-- **Fubini Reduction of the Symmetric Complex Fourier Inversion Integral**: for integrable
$g \colon \mathbb{R} \to \mathbb{R}$, $u \in \mathbb{R}$, and $T \ge 0$, the symmetric complex
Fourier integral over $[-T, T]$ equals the real half-line Dirichlet integral. -/
theorem dirichletFourierIntegral_eq_of_integrable {g : ℝ → ℝ} (hint : Integrable g volume)
    (u : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in (-T)..T, (∫ v : ℝ, (g v : ℂ) * Complex.exp (-(t : ℂ) * (v : ℂ) * Complex.I)) *
          Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I) =
      (((Real.pi)⁻¹ *
        ∫ w in Ioi (0 : ℝ), (g (u + w) + g (u - w)) * (Real.sin (T * w) / w) : ℝ) : ℂ) := by
  let F : ℝ → ℝ → ℂ := fun t v ↦ (g v : ℂ) * Complex.exp ((t : ℂ) * ((u - v : ℝ) : ℂ) * Complex.I)
  simp_rw [show ∀ t : ℝ, (∫ v : ℝ, (g v : ℂ) * Complex.exp (-(t : ℂ) * (v : ℂ) * Complex.I)) *
      Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I) = ∫ v : ℝ, F t v from fun t ↦ by
    rw [← integral_mul_const]; refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp [F]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring]
  have hconst : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (uIoc (-T) T)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hmeas_g : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (g p.2 : ℂ))
      ((volume.restrict (uIoc (-T) T)).prod volume) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hint.aestronglyMeasurable.comp_snd)
  have hF_prod :
      Integrable (Function.uncurry F) ((volume.restrict (uIoc (-T) T)).prod volume) :=
    (hconst.mul_prod hint.norm).mono'
      (hmeas_g.mul (Continuous.aestronglyMeasurable (by fun_prop)))
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp [Function.uncurry, F]
        rw [norm_mul, Complex.norm_real, show (p.1 : ℂ) * ((u - p.2 : ℝ) : ℂ) * Complex.I =
          ((p.1 * (u - p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, one_mul]
        exact le_of_eq (Real.norm_eq_abs _))
  rw [intervalIntegral_integral_swap hF_prod]
  let H : ℝ → ℝ := fun v ↦ g v * (Real.sin (T * (u - v)) / (u - v))
  have hmeas_sin : Measurable fun v : ℝ ↦ Real.sin (T * (u - v)) / (u - v) := by fun_prop
  have hH_int : Integrable H volume := (hint.norm.const_mul T).mono'
    (hint.aestronglyMeasurable.mul hmeas_sin.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v ↦ by
      dsimp [H]; rw [abs_mul, mul_comm T |g v|]
      exact mul_le_mul_of_nonneg_left (abs_sin_mul_div_le hT (u - v)) (abs_nonneg (g v)))
  have hae : (fun v : ℝ ↦ ∫ t in (-T)..T, F t v) =ᵐ[volume] fun v : ℝ ↦ ((2 * H v : ℝ) : ℂ) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton u)] with v hv
    dsimp [F, H]; rw [intervalIntegral.integral_const_mul,
      intervalIntegral_exp_mul_I_eq (sub_ne_zero.mpr (Ne.symm hv))]; push_cast; ring
  have hHu := hH_int.comp_add_left u; have hHu_neg := integrable_sub_left_real hH_int u
  rw [integral_congr_ae hae, show ∫ v : ℝ, ((2 * H v : ℝ) : ℂ) = ((∫ v : ℝ, 2 * H v : ℝ) : ℂ) by
    simpa using Complex.ofRealCLM.integral_comp_comm (hH_int.const_mul 2),
    integral_const_mul 2 H, ← integral_add_left_eq_self H u,
    ← integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hHu, compl_Ioi,
    ← integral_indicator measurableSet_Iic,
    ← integral_neg_eq_self (fun w : ℝ ↦ (Iic (0 : ℝ)).indicator (fun y ↦ H (u + y)) w),
    show (fun w : ℝ ↦ (Iic (0 : ℝ)).indicator (fun y ↦ H (u + y)) (-w)) =
      (Ici (0 : ℝ)).indicator (fun w : ℝ ↦ H (u - w)) from
      funext fun _ ↦ by simp [mem_Iic, mem_Ici, Set.indicator_apply, sub_eq_add_neg],
    integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    ← integral_add hHu.integrableOn hHu_neg.integrableOn]
  simp_rw [show ∀ w : ℝ, H (u + w) + H (u - w) =
      (g (u + w) + g (u - w)) * (Real.sin (T * w) / w) from fun w ↦ by
    dsimp [H]; rw [show u - (u + w) = -w by ring, show u - (u - w) = w by ring,
      mul_neg, Real.sin_neg, neg_div_neg_eq]; ring]
  set X : ℝ := ∫ w in Ioi (0 : ℝ), (g (u + w) + g (u - w)) * (Real.sin (T * w) / w)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]

private lemma tendsto_setIntegral_Ioi_mul_sin_div_zero {g : ℝ → ℝ} (hint : Integrable g volume)
    (u : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun T : ℝ ↦ ∫ w in Ioi δ, (g (u + w) + g (u - w)) * (Real.sin (T * w) / w))
      atTop (𝓝 0) := by
  let invδ : ℝ → ℝ := (Ioi δ).indicator fun w ↦ w⁻¹
  let fδ : ℝ → ℝ := fun w ↦ (g (u + w) + g (u - w)) * invδ w
  have hfδ_int : Integrable fδ volume := integrable_symm_mul hint u (C := δ⁻¹)
    (measurable_id.inv.aestronglyMeasurable.indicator measurableSet_Ioi) fun w ↦ by
      dsimp [invδ]; by_cases hw : w ∈ Ioi δ
      · rw [Set.indicator_of_mem hw, abs_of_pos (inv_pos.mpr (hδ.trans hw))]
        exact inv_anti₀ hδ hw.le
      · rw [Set.indicator_of_notMem hw, abs_zero]; exact inv_nonneg.mpr hδ.le
  have hfreq : Tendsto (fun T : ℝ ↦ -(T / (2 * Real.pi))) atTop (cocompact ℝ) :=
    cocompact_eq_atBot_atTop (α := ℝ) ▸ (tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 2 * Real.pi))).mono_right le_sup_left
  refine ((Complex.continuous_im.tendsto 0).comp
    ((Real.tendsto_integral_exp_smul_cocompact (fun w : ℝ ↦ (fδ w : ℂ))).comp hfreq)).congr
    fun T ↦ ?_
  dsimp only [Function.comp_apply]
  rw [show (fun w : ℝ ↦ (𝐞 (-(w * -(T / (2 * Real.pi)))) • (fδ w : ℂ) : ℂ)) =
      fun w : ℝ ↦ Complex.exp (((T * w : ℝ) : ℂ) * Complex.I) * (fδ w : ℂ) from funext fun w ↦ by
    rw [Circle.smul_def, Real.fourierChar_apply]; congr 2
    field_simp [show 2 * Real.pi ≠ 0 by positivity]]
  have hmeas_e : AEStronglyMeasurable
      (fun w : ℝ ↦ Complex.exp (((T * w : ℝ) : ℂ) * Complex.I)) volume :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hint_c : Integrable
      (fun w : ℝ ↦ Complex.exp (((T * w : ℝ) : ℂ) * Complex.I) * (fδ w : ℂ)) volume :=
    hfδ_int.norm.mono' (hmeas_e.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
      hfδ_int.aestronglyMeasurable)) (Filter.Eventually.of_forall fun w ↦ by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
  rw [show (∫ w : ℝ, Complex.exp (((T * w : ℝ) : ℂ) * Complex.I) * (fδ w : ℂ)).im =
      ∫ w : ℝ, (Complex.exp (((T * w : ℝ) : ℂ) * Complex.I) * (fδ w : ℂ)).im by
    simpa using (Complex.imCLM.integral_comp_comm hint_c).symm,
    show (fun w : ℝ ↦ (Complex.exp (((T * w : ℝ) : ℂ) * Complex.I) * (fδ w : ℂ)).im) =
      (Ioi δ).indicator fun w : ℝ ↦ (g (u + w) + g (u - w)) * (Real.sin (T * w) / w) from
      funext fun w ↦ by
        by_cases hw : w ∈ Ioi δ
        · rw [Complex.exp_ofReal_mul_I]; simp only [fδ, invδ, Set.indicator_of_mem hw, add_mul,
            Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im, div_eq_mul_inv]; ring
        · simp [fδ, invδ, Set.indicator_of_notMem hw],
    integral_indicator measurableSet_Ioi]

private lemma boundedVariationOn_symmDiff {g : ℝ → ℝ}
    (hbv : ∀ a b : ℝ, a ≤ b → BoundedVariationOn g (Icc a b)) (u : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    BoundedVariationOn (fun w : ℝ ↦ g (u + w) + g (u - w) - 2 * g u) (Icc 0 δ) := by
  have hplus : BoundedVariationOn (fun w : ℝ ↦ g (u + w)) (Icc 0 δ) :=
    lt_top_iff_ne_top.mp ((eVariationOn.comp_le_of_monotoneOn g (s := Icc u (u + δ))
      (t := Icc 0 δ) (fun w ↦ u + w) (fun _ _ _ _ hab ↦ by dsimp; linarith)
      (fun _ hw ↦ ⟨by linarith [hw.1], by linarith [hw.2]⟩)).trans_lt
      (lt_top_iff_ne_top.mpr (hbv u (u + δ) (by linarith))))
  have hminus : BoundedVariationOn (fun w : ℝ ↦ g (u - w)) (Icc 0 δ) :=
    lt_top_iff_ne_top.mp ((eVariationOn.comp_le_of_antitoneOn g (s := Icc (u - δ) u)
      (t := Icc 0 δ) (fun w ↦ u - w) (fun _ _ _ _ hab ↦ by dsimp; linarith)
      (fun _ hw ↦ ⟨by linarith [hw.2], by linarith [hw.1]⟩)).trans_lt
      (lt_top_iff_ne_top.mpr (hbv (u - δ) u (by linarith))))
  exact (hplus.add hminus).sub
    (MonotoneOn.boundedVariationOn (C := |2 * g u|) (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl))

/-- **Jordan's Classical Fourier Inversion Theorem on `ℝ` (Real Half-Line Form)**: for any
continuous integrable $g \colon \mathbb{R} \to \mathbb{R}$ of bounded variation on every $[a, b]$
and $u \in \mathbb{R}$, the half-line Dirichlet integral converges to $g(u)$ as $T \to \infty$. -/
theorem tendsto_re_dirichletFourierIntegral_of_locallyBoundedVariation {g : ℝ → ℝ}
    (hcont : Continuous g) (hint : Integrable g volume)
    (hbv : ∀ a b : ℝ, a ≤ b → BoundedVariationOn g (Icc a b)) (u : ℝ) :
    Tendsto
      (fun T : ℝ ↦ (Real.pi)⁻¹ *
        ∫ w in Ioi (0 : ℝ), (g (u + w) + g (u - w)) * (Real.sin (T * w) / w))
      atTop (𝓝 (g u)) := by
  let φ : ℝ → ℝ := fun w ↦ g (u + w) + g (u - w) - 2 * g u
  have hφ0 : φ 0 = 0 := by simp [φ]; ring
  have hφ_cont : Continuous φ := by fun_prop
  have hv0 : Tendsto (variationOnFromTo φ (Icc 0 1) 0) (𝓝[>] 0) (𝓝 0) := by
    simpa [variationOnFromTo.self] using (((boundedVariationOn_symmDiff hbv u
      zero_le_one).continuousWithinAt_variationOnFromTo_iff ⟨le_rfl, zero_le_one⟩
      ⟨le_rfl, zero_le_one⟩).mpr hφ_cont.continuousWithinAt).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT zero_lt_one))
  have hv_tendsto : Tendsto (fun δ : ℝ ↦ (Real.pi)⁻¹ * (8 * variationOnFromTo φ (Icc 0 1) 0 δ))
      (𝓝[>] 0) (𝓝 0) := by simpa using (hv0.const_mul 8).const_mul (Real.pi)⁻¹
  rw [Metric.tendsto_atTop]; intro ε hε; have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨δ, ⟨⟨hδ_pos, hδ_lt1⟩, hδ_var⟩, _⟩ :=
    (((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
      ((tendsto_order.mp hv_tendsto).2 (ε / 3) hε3)).and self_mem_nhdsWithin).exists
  have hvar_eq : variationOnFromTo φ (Icc 0 δ) 0 δ = variationOnFromTo φ (Icc 0 1) 0 δ := by
    rw [variationOnFromTo.eq_of_le (f := φ) (s := Icc 0 δ) hδ_pos.le,
      variationOnFromTo.eq_of_le (f := φ) (s := Icc 0 1) hδ_pos.le,
      inter_self, inter_eq_self_of_subset_right (Icc_subset_Icc_right hδ_lt1.le)]
  have hmain_tendsto : Tendsto (fun T : ℝ ↦
      (Real.pi)⁻¹ * (2 * g u) * ∫ x in (0 : ℝ)..(T * δ), Real.sin x / x) atTop (𝓝 (g u)) := by
    have hlim := (TauCeti.Contour.tendsto_integral_sin_div_atTop.comp
      (tendsto_id.atTop_mul_const hδ_pos)).const_mul ((Real.pi)⁻¹ * (2 * g u))
    rwa [show (Real.pi)⁻¹ * (2 * g u) * (Real.pi / 2) = g u by field_simp [Real.pi_ne_zero]]
      at hlim
  have htail_tendsto : Tendsto (fun T : ℝ ↦ (Real.pi)⁻¹ *
      ∫ w in Ioi δ, (g (u + w) + g (u - w)) * (Real.sin (T * w) / w)) atTop (𝓝 0) := by
    simpa using (tendsto_setIntegral_Ioi_mul_sin_div_zero hint u hδ_pos).const_mul (Real.pi)⁻¹
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hmain_tendsto (ε / 3) hε3
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp htail_tendsto (ε / 3) hε3
  refine ⟨max 1 (max T₁ T₂), fun T hT_ge ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hT_ge)
  set K : ℝ → ℝ := fun w ↦ Real.sin (T * w) / w; have hK_meas : Measurable K := by fun_prop
  have hsplit_Ioi := sub_eq_iff_eq_add.mp (intervalIntegral.integral_Ioi_sub_Ioi
    ((integrable_symm_mul hint u hK_meas.aestronglyMeasurable
      (abs_sin_mul_div_le hT_pos.le)).integrableOn) hδ_pos.le)
  have hK_int : IntervalIntegrable K volume 0 δ := by
    simpa [K] using intervalIntegrable_mul_sin_mul_div (f := fun _ ↦ 1) hδ_pos.le
      continuousOn_const T
  have hnear : ∫ w in (0 : ℝ)..δ, (g (u + w) + g (u - w)) * K w =
      (2 * g u) * (∫ x in (0 : ℝ)..(T * δ), Real.sin x / x) + ∫ w in (0 : ℝ)..δ, φ w * K w := by
    rw [show (fun w ↦ (g (u + w) + g (u - w)) * K w) = fun w ↦ (2 * g u) * K w + φ w * K w from
        funext fun _ ↦ by dsimp [φ]; ring,
      intervalIntegral.integral_add (hK_int.const_mul _)
        (intervalIntegrable_mul_sin_mul_div hδ_pos.le hφ_cont.continuousOn T),
      intervalIntegral.integral_const_mul, intervalIntegral_sin_mul_div_eq hT_pos, mul_zero]
  have hmid_lt : |(Real.pi)⁻¹ * ∫ w in (0 : ℝ)..δ, φ w * K w| < ε / 3 := by
    have hbd := abs_intervalIntegral_mul_sin_div_le_variationOnFromTo hδ_pos.le hT_pos
      hφ_cont.continuousOn (boundedVariationOn_symmDiff hbv u hδ_pos.le) hφ0
    rw [hvar_eq] at hbd; rw [abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    exact (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr Real.pi_pos.le)).trans_lt hδ_var
  have hmain_lt : |((Real.pi)⁻¹ * (2 * g u) * ∫ x in (0 : ℝ)..(T * δ), Real.sin x / x) - g u| <
      ε / 3 := by
    simpa [Real.dist_eq] using hT₁ T ((le_max_left T₁ T₂).trans ((le_max_right 1 _).trans hT_ge))
  have htail_lt : |(Real.pi)⁻¹ * ∫ w in Ioi δ, (g (u + w) + g (u - w)) * K w| < ε / 3 := by
    simpa [Real.dist_eq] using hT₂ T ((le_max_right T₁ T₂).trans ((le_max_right 1 _).trans hT_ge))
  rw [Real.dist_eq]
  set E₁ := ((Real.pi)⁻¹ * (2 * g u) * ∫ x in (0 : ℝ)..(T * δ), Real.sin x / x) - g u
  set E₂ := (Real.pi)⁻¹ * ∫ w in (0 : ℝ)..δ, φ w * K w
  set E₃ := (Real.pi)⁻¹ * ∫ w in Ioi δ, (g (u + w) + g (u - w)) * K w
  rw [show ((Real.pi)⁻¹ * ∫ w in Ioi (0 : ℝ), (g (u + w) + g (u - w)) * K w) - g u =
      (E₁ + E₂) + E₃ by dsimp [E₁, E₂, E₃]; rw [hsplit_Ioi, hnear]; ring]
  linarith [(abs_add_le (E₁ + E₂) E₃).trans (add_le_add (abs_add_le E₁ E₂) le_rfl)]

/-- **Jordan's Classical Symmetric Dirichlet-Integral Fourier Inversion Theorem on `ℝ`**: for any
continuous integrable $g \colon \mathbb{R} \to \mathbb{R}$ of bounded variation on every $[a, b]$
and any $u \in \mathbb{R}$, the symmetric Fourier integral over $[-T, T]$ converges to $g(u)$. -/
theorem tendsto_dirichletFourierIntegral_of_locallyBoundedVariation {g : ℝ → ℝ}
    (hcont : Continuous g) (hint : Integrable g volume)
    (hbv : ∀ a b : ℝ, a ≤ b → BoundedVariationOn g (Icc a b)) (u : ℝ) :
    Tendsto
      (fun T : ℝ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in (-T)..T, (∫ v : ℝ, (g v : ℂ) * Complex.exp (-(t : ℂ) * (v : ℂ) * Complex.I)) *
          Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I))
      atTop (𝓝 (g u : ℂ)) := by
  refine ((Complex.continuous_ofReal.tendsto (g u)).comp
    (tendsto_re_dirichletFourierIntegral_of_locallyBoundedVariation hcont hint hbv u)).congr' ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with T hT
  exact (dirichletFourierIntegral_eq_of_integrable hint u hT).symm

/-- **Non-Smooth Example**: Jordan's symmetric Dirichlet Fourier integral for the
non-differentiable two-sided exponential $v \mapsto e^{-|v|}$ converges to $e^{-|u|}$. -/
theorem tendsto_dirichletFourierIntegral_exp_neg_abs (u : ℝ) :
    Tendsto
      (fun T : ℝ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in (-T)..T,
          (∫ v : ℝ, (Real.exp (-|v|) : ℂ) * Complex.exp (-(t : ℂ) * (v : ℂ) * Complex.I)) *
            Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I))
      atTop (𝓝 (Real.exp (-|u|) : ℂ)) := by
  refine tendsto_dirichletFourierIntegral_of_locallyBoundedVariation (by fun_prop)
    (by simpa using TauCeti.integrable_exp_neg_mul_abs (a := 1) one_pos) (fun a b _ ↦ ?_) u
  let p : ℝ → ℝ := fun v ↦ Real.exp (min v 0); let q : ℝ → ℝ := fun v ↦ 1 - Real.exp (-max v 0)
  have hp : BoundedVariationOn p (Icc a b) := MonotoneOn.boundedVariationOn (C := 1)
    (fun _ _ _ _ hxy ↦ Real.exp_le_exp.mpr (min_le_min_right 0 hxy)) fun x _ ↦ by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (min_le_right x 0)
  have hq : BoundedVariationOn q (Icc a b) := MonotoneOn.boundedVariationOn (C := 1)
    (fun _ _ _ _ hxy ↦ by
      dsimp [q]; linarith [Real.exp_le_exp.mpr (neg_le_neg (max_le_max_right 0 hxy))])
    fun x _ ↦ by
      dsimp [q]; have hpos := Real.exp_pos (-max x 0)
      have hle1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right x 0))
      rw [abs_of_nonneg (by linarith)]; linarith
  exact (show (fun v : ℝ ↦ Real.exp (-|v|)) = p - q from funext fun v ↦ by
    simp only [p, q, Pi.sub_apply]; rcases le_total v 0 with hv | hv
    · rw [abs_of_nonpos hv, neg_neg, min_eq_left hv, max_eq_right hv, neg_zero, Real.exp_zero]
      ring
    · rw [abs_of_nonneg hv, min_eq_right hv, max_eq_left hv, Real.exp_zero]; ring) ▸ hp.sub hq

/-- **Sharpness of $\psi(0) = 0$**: the continuous strictly increasing function $\psi(w) = w - 1$
on $[0, 1]$ satisfies $\psi(1) = 0$ yet strictly violates $8\,\psi(1) = 0$ at $T = 1$. -/
theorem eight_mul_lt_abs_intervalIntegral_sub_one_mul_sin_div :
    8 * ((1 : ℝ) - 1) < |∫ w in (0 : ℝ)..1, (w - 1) * (Real.sin (1 * w) / w)| := by
  have hcongr : ∫ w in (0 : ℝ)..1, (w - 1) * (Real.sin (1 * w) / w) =
      -∫ w in (0 : ℝ)..1, (1 - w) * Real.sinc w := by
    rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [sin_div_ae_eq_sinc] with w hw _; simp [one_mul, hw]; ring
  rw [hcongr, abs_neg]
  have hpos : 0 < ∫ w in (0 : ℝ)..1, (1 - w) * Real.sinc w :=
    intervalIntegral.integral_pos zero_lt_one
      (((continuous_const.sub continuous_id').mul Real.continuous_sinc).continuousOn)
      (fun w hw ↦ mul_nonneg (sub_nonneg.mpr hw.2) (by
        rw [Real.sinc_of_ne_zero hw.1.ne']
        exact div_nonneg (Real.sin_pos_of_pos_of_lt_pi hw.1
          (hw.2.trans_lt (by linarith [Real.pi_gt_three]))).le hw.1.le))
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  rw [abs_of_pos hpos]; linarith

end MeasureTheory
