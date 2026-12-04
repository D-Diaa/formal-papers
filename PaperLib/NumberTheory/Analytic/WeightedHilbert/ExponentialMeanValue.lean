module

public import PaperLib.NumberTheory.Analytic.WeightedHilbert.Inequality

import PaperLib.NumberTheory.Analytic.WeightedHilbert.HyperbolicMajorant
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential-Spacing Short-Interval $L^2$ Mean-Value Theorem

Formalizes the short-interval $L^2$ mean-value theorem for exponential sums with exponentially
weighted spacing
$$C^{-1} e^{-\beta (\lambda_m + \lambda_n)} \le |\lambda_m - \lambda_n| \qquad (m \ne n),$$
proving that for any strictly increasing sequence $0 = \lambda_0 < \dots < \lambda_{N-1}$
satisfying this separation, any $C > 0$, $\beta \ge 0$, $D \ge 0$, and
$a : \mathbb{N} \to \mathbb{C}$,
$$\int_0^D \Bigl\|\sum_{n=0}^{N-1} a_n e^{-\lambda_n (\beta + it)}\Bigr\|^2\,dt \le
  (D + 3\pi C) \sum_{n=0}^{N-1} \|a_n\|^2.$$

Also provides the sharpness counterexample `AnalyticNumberTheory.exists_exp_div_minSpacing_gt`
demonstrating that this theorem cannot be obtained by substituting
$z_n = a_n e^{-\beta \lambda_n}$ into the per-index weighted Montgomery–Vaughan inequality,
since $e^{-2\beta \lambda_0} / \mathrm{minSpacing}(\lambda, 0) > C$ can occur for $\beta > C$.

## Main declarations

- `AnalyticNumberTheory.exists_exp_div_minSpacing_gt`: counterexample witness showing that
  $e^{-2\beta \lambda_0} / \mathrm{minSpacing}(\lambda, 0) > C$ can hold under the exponential
  spacing hypothesis.
- `AnalyticNumberTheory.integral_norm_exp_neg_sum_sq_le`: the exponential-spacing short-interval
  $L^2$ mean-value theorem with constant $D + 3\pi C$.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace AnalyticNumberTheory

/-! ### Sharpness Witness Against Direct Substitution into Weighted Montgomery–Vaughan -/

/-- Counterexample witness showing that the exponential-spacing $L^2$ bound cannot be obtained by
directly substituting $z_n = a_n e^{-\beta \lambda_n}$ into the per-index weighted
Montgomery–Vaughan inequality: for $C = 1$, $\beta = 2$, and $\lambda = (0, 1/2)$, the exponential
spacing condition $C^{-1} e^{-\beta(\lambda_m + \lambda_n)} \le |\lambda_m - \lambda_n|$ holds for
all $m \ne n$, yet $e^{-2\beta \lambda_0} / \mathrm{minSpacing}(\lambda, 0) = 2 > 1 = C$. -/
theorem exists_exp_div_minSpacing_gt :
    ∃ (C β : ℝ) (lam : Fin 2 → ℝ), 0 < C ∧ 0 < β ∧ lam 0 = 0 ∧ StrictMono lam ∧
      (∀ m n : Fin 2, m ≠ n →
        C⁻¹ * Real.exp (-β * (lam m + lam n)) ≤ |lam m - lam n|) ∧
      C < Real.exp (-2 * β * lam 0) / minSpacing lam 0 := by
  refine ⟨1, 2, ![0, 1 / 2], zero_lt_one, two_pos, rfl, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro m n hmn
    have hexp : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [Real.exp_one_gt_d9]
    fin_cases m <;> fin_cases n <;> simp at hmn ⊢ <;> norm_num <;> linarith
  · have hms : minSpacing (![0, 1 / 2] : Fin 2 → ℝ) 0 = 1 / 2 := by
      obtain ⟨m, hm0, heq⟩ := exists_ne_abs_sub_eq_minSpacing (![0, 1 / 2] : Fin 2 → ℝ) 0
      rw [← heq]; fin_cases m
      · exact absurd rfl hm0
      · norm_num
    rw [hms]; norm_num


/-! ### Double-Frequency Hilbert Majorant Bound -/

private lemma hilbert_double_endpoint_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ι → ℝ} {δ : ℝ}
    (hμ_sp : IsWellSpaced (Sum.elim μ (fun n ↦ -μ n)) δ) (u : ι → ℂ) (s : ℂ) (hs : ‖s‖ = 1) :
    ‖∑ m : ι, ∑ n : ι, u m * star (u n) *
        ((if m = n then (0 : ℂ) else star s / ((μ m : ℂ) - (μ n : ℂ))) +
          1 / ((μ m : ℂ) + (μ n : ℂ)))‖ ≤
      (Real.pi / δ) * Real.sqrt 2 * ∑ n : ι, ‖u n‖ ^ 2 := by
  let g : Sum ι ι → ℝ := Sum.elim μ (fun n ↦ -μ n)
  let x : Sum ι ι → ℂ := Sum.elim u (fun _ ↦ 0)
  let y : Sum ι ι → ℂ := Sum.elim (fun n ↦ s * u n) u
  have hsum_eq : ∑ p : Sum ι ι, ∑ q : Sum ι ι, x p * star (y q) * (hilbertKernel g p q : ℂ) =
      ∑ m : ι, ∑ n : ι, u m * star (u n) *
        ((if m = n then (0 : ℂ) else star s / ((μ m : ℂ) - (μ n : ℂ))) +
          1 / ((μ m : ℂ) + (μ n : ℂ))) := by
    simp only [Fintype.sum_sum_type, x, y, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have h1 : u m * star (s * u n) * (hilbertKernel g (Sum.inl m) (Sum.inl n) : ℂ) =
        u m * star (u n) * (if m = n then (0 : ℂ) else star s / ((μ m : ℂ) - (μ n : ℂ))) := by
      by_cases hmn : m = n
      · subst hmn; simp [hilbertKernel_self]
      · have hne : (Sum.inl m : Sum ι ι) ≠ Sum.inl n := fun h ↦ hmn (Sum.inl.inj h)
        simp only [hmn, ↓reduceIte]
        rw [hilbertKernel_of_ne g hne]
        dsimp [g]
        rw [map_mul, Complex.ofReal_inv, Complex.ofReal_sub, div_eq_mul_inv]; ring
    have h2 : u m * star (u n) * (hilbertKernel g (Sum.inl m) (Sum.inr n) : ℂ) =
        u m * star (u n) * (1 / ((μ m : ℂ) + (μ n : ℂ))) := by
      have hne : (Sum.inl m : Sum ι ι) ≠ Sum.inr n := Sum.inl_ne_inr
      rw [hilbertKernel_of_ne g hne]
      dsimp [g]
      rw [sub_neg_eq_add, Complex.ofReal_inv, Complex.ofReal_add, one_div]
    rw [h1, h2, mul_add]
  have hx_norm : ∑ p : Sum ι ι, ‖x p‖ ^ 2 = ∑ n : ι, ‖u n‖ ^ 2 := by
    simp [Fintype.sum_sum_type, x]
  have hy_norm : ∑ q : Sum ι ι, ‖y q‖ ^ 2 = 2 * ∑ n : ι, ‖u n‖ ^ 2 := by
    simp only [Fintype.sum_sum_type, y, Sum.elim_inl, Sum.elim_inr, norm_mul, hs, one_mul]
    ring
  have hS_nn : 0 ≤ ∑ n : ι, ‖u n‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbound := norm_sum_hilbert_complex_conj_le hμ_sp x y
  rw [hsum_eq, hx_norm, hy_norm] at hbound
  refine hbound.trans_eq ?_
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul zero_le_two,
    show Real.pi / δ * Real.sqrt (∑ n : ι, ‖u n‖ ^ 2) *
      (Real.sqrt 2 * Real.sqrt (∑ n : ι, ‖u n‖ ^ 2)) =
      (Real.pi / δ) * Real.sqrt 2 *
        (Real.sqrt (∑ n : ι, ‖u n‖ ^ 2) * Real.sqrt (∑ n : ι, ‖u n‖ ^ 2)) by ring,
    Real.mul_self_sqrt hS_nn]

private lemma integral_norm_exp_neg_sub_sq_le_of_wellSpaced_exp {ι : Type*} [Fintype ι]
    {f : ι → ℝ} {c : ι → ℂ} {C β D : ℝ} (hC : 0 < C) (hβ : 0 < β) (hD : 0 ≤ D)
    (hf_nn : ∀ n, 0 ≤ f n)
    (hμ_sp : IsWellSpaced (Sum.elim (fun n ↦ Real.exp (2 * β * f n))
      (fun n ↦ -Real.exp (2 * β * f n))) (2 * β / C)) :
    ∫ t in (0 : ℝ)..D,
      ‖∑ n : ι, c n * Complex.exp (-((f n : ℂ) * ((β : ℂ) + (t : ℂ) * Complex.I)))‖ ^ 2 ≤
      D * ∑ n : ι, Real.exp (-2 * β * f n) * ‖c n‖ ^ 2 +
        2 * Real.sqrt 2 * Real.pi * C * ∑ n : ι, ‖c n‖ ^ 2 := by
  classical
  let μ : ι → ℝ := fun n ↦ Real.exp (2 * β * f n)
  let S : ℝ → ℂ := fun t ↦
    ∑ n : ι, c n * Complex.exp (-((f n : ℂ) * ((β : ℂ) + (t : ℂ) * Complex.I)))
  let E0 : ℝ → ℝ := fun t ↦ (2 * Real.cosh (Real.pi * t / (2 * β)))⁻¹
  let ED : ℝ → ℝ := fun t ↦ E0 (t - D)
  let W : ℝ → ℝ := fun t ↦ phiKernel β D t + E0 t + ED t
  have hE0_int : Integrable E0 := integrable_inv_two_cosh_scaled hβ
  have hED_int : Integrable ED := Integrable.comp_sub_right hE0_int D
  have hW_int : Integrable W := ((integrable_phiKernel hβ hD).add hE0_int).add hED_int
  have hS_bound : ∀ t : ℝ, ‖S t‖ ^ 2 ≤ (∑ n : ι, ‖c n‖) ^ 2 := fun t ↦ by
    have h1 : ‖S t‖ ≤ ∑ n : ι, ‖c n‖ := by
      calc ‖S t‖ ≤ ∑ n : ι, ‖c n * Complex.exp (-((f n : ℂ) * ((β : ℂ) + (t : ℂ) * Complex.I)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n : ι, ‖c n‖ := Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul, Complex.norm_exp]
            have hre : (-((f n : ℂ) * ((β : ℂ) + (t : ℂ) * Complex.I))).re = -(f n * β) := by
              simp [mul_add]
            rw [hre]
            have hexp : Real.exp (-(f n * β)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hf_nn n) hβ.le))
            exact mul_le_of_le_one_right (norm_nonneg _) hexp
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hS_cont : Continuous fun t : ℝ ↦ ‖S t‖ ^ 2 := by fun_prop
  have hWS_int : Integrable fun t : ℝ ↦ W t * ‖S t‖ ^ 2 := by
    refine (hW_int.norm.mul_const ((∑ n : ι, ‖c n‖) ^ 2)).mono'
      (hW_int.aestronglyMeasurable.mul hS_cont.aestronglyMeasurable) (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖S t‖)]
    exact mul_le_mul_of_nonneg_left (hS_bound t) (abs_nonneg _)
  have hind_int : Integrable fun t : ℝ ↦ (Icc 0 D).indicator (fun _ ↦ (1 : ℝ)) t * ‖S t‖ ^ 2 := by
    have h0 : Integrable ((Icc 0 D).indicator (fun _ ↦ (1 : ℝ))) :=
      (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).integrable_indicator measurableSet_Icc
    refine (h0.norm.mul_const ((∑ n : ι, ‖c n‖) ^ 2)).mono'
      (h0.aestronglyMeasurable.mul hS_cont.aestronglyMeasurable) (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖S t‖)]
    exact mul_le_mul_of_nonneg_left (hS_bound t) (abs_nonneg _)
  have hle_majorant : ∫ t in (0 : ℝ)..D, ‖S t‖ ^ 2 ≤ ∫ t : ℝ, W t * ‖S t‖ ^ 2 := by
    have hlhs : ∫ t in (0 : ℝ)..D, ‖S t‖ ^ 2 =
        ∫ t : ℝ, (Icc 0 D).indicator (fun _ ↦ (1 : ℝ)) t * ‖S t‖ ^ 2 := by
      have heq : (fun t : ℝ ↦ (Icc 0 D).indicator (fun _ ↦ (1 : ℝ)) t * ‖S t‖ ^ 2) =
          (Icc 0 D).indicator (fun t : ℝ ↦ ‖S t‖ ^ 2) :=
        funext fun t ↦ by by_cases ht : t ∈ Icc 0 D <;> simp [ht]
      rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hD]
    rw [hlhs]
    refine integral_mono hind_int hWS_int fun t ↦ ?_
    exact mul_le_mul_of_nonneg_right (indicator_le_phiKernel_add_cosh hβ hD t) (sq_nonneg _)
  have hS_sq : ∀ t : ℝ, ((‖S t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m : ι, ∑ n : ι, (c m * star (c n) * (Real.exp (-β * (f m + f n)) : ℂ)) *
        Complex.exp (Complex.I * ((f n - f m : ℝ) : ℂ) * (t : ℂ)) := fun t ↦ by
    have h1 : ((‖S t‖ ^ 2 : ℝ) : ℂ) = S t * star (S t) := by
      change ((‖S t‖ ^ 2 : ℝ) : ℂ) = S t * starRingEnd ℂ (S t)
      rw [Complex.mul_conj', ← Complex.ofReal_pow]
    rw [h1]
    dsimp [S]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change (c m * Complex.exp _) * starRingEnd ℂ (c n * Complex.exp _) = _
    rw [map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-((f n : ℂ) * ((β : ℂ) + (t : ℂ) * Complex.I))) =
        -((f n : ℂ) * ((β : ℂ) - (t : ℂ) * Complex.I)) := by simp [sub_eq_add_neg]
    rw [hconj,
      show c m * Complex.exp (-((f m : ℂ) * ((β : ℂ) + (t : ℂ) * Complex.I))) *
        (starRingEnd ℂ (c n) * Complex.exp (-((f n : ℂ) * ((β : ℂ) - (t : ℂ) * Complex.I)))) =
        c m * starRingEnd ℂ (c n) *
          (Complex.exp (-((f m : ℂ) * ((β : ℂ) + (t : ℂ) * Complex.I))) *
            Complex.exp (-((f n : ℂ) * ((β : ℂ) - (t : ℂ) * Complex.I)))) by ring,
      ← Complex.exp_add, Complex.ofReal_exp,
      show c m * starRingEnd ℂ (c n) * Complex.exp ((-β * (f m + f n) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((f n - f m : ℝ) : ℂ) * (t : ℂ)) =
        c m * starRingEnd ℂ (c n) *
          (Complex.exp ((-β * (f m + f n) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((f n - f m : ℝ) : ℂ) * (t : ℂ))) by ring,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  have hW_exp_int : ∀ ξ : ℝ, Integrable fun t : ℝ ↦
      (W t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) := fun ξ ↦ by
    refine hW_int.norm.mono' (hW_int.ofReal.aestronglyMeasurable.mul (by fun_prop))
      (.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_real, show Complex.I * (ξ : ℂ) * (t : ℂ) =
      ((ξ * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hW_ft : ∀ ξ : ℝ, ∫ t : ℝ, (W t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) =
      (if ξ = 0 then (D : ℂ)
        else (β : ℂ) * (Complex.exp (Complex.I * (ξ : ℂ) * (D : ℂ)) - 1) /
          (Complex.I * (Real.sinh (β * ξ) : ℂ))) +
        ((β / Real.cosh (β * ξ) : ℝ) : ℂ) +
        Complex.exp (Complex.I * (ξ : ℂ) * (D : ℂ)) *
          ((β / Real.cosh (β * ξ) : ℝ) : ℂ) := fun ξ ↦ by
    have hphi_i : Integrable fun t : ℝ ↦
        (phiKernel β D t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) :=
      (integrable_phiKernel hβ hD).norm.mono'
        ((integrable_phiKernel hβ hD).ofReal.aestronglyMeasurable.mul (by fun_prop))
        (.of_forall fun t ↦ by
          rw [norm_mul, Complex.norm_real, show Complex.I * (ξ : ℂ) * (t : ℂ) =
            ((ξ * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
            mul_one])
    have hE0_i : Integrable fun t : ℝ ↦
        (E0 t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) :=
      hE0_int.norm.mono' (hE0_int.ofReal.aestronglyMeasurable.mul (by fun_prop))
        (.of_forall fun t ↦ by
          rw [norm_mul, Complex.norm_real, show Complex.I * (ξ : ℂ) * (t : ℂ) =
            ((ξ * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
            mul_one])
    have hED_i : Integrable fun t : ℝ ↦
        (ED t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) :=
      hED_int.norm.mono' (hED_int.ofReal.aestronglyMeasurable.mul (by fun_prop))
        (.of_forall fun t ↦ by
          rw [norm_mul, Complex.norm_real, show Complex.I * (ξ : ℂ) * (t : ℂ) =
            ((ξ * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
            mul_one])
    have hsplit : (fun t : ℝ ↦ (W t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦
          ((phiKernel β D t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) +
            (E0 t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) +
          (ED t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) :=
      funext fun t ↦ by dsimp [W]; push_cast; ring
    rw [hsplit,
      integral_add
        (f := fun t : ℝ ↦ (phiKernel β D t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) +
          (E0 t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)))
        (g := fun t : ℝ ↦ (ED t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)))
        (hphi_i.add hE0_i) hED_i,
      integral_add hphi_i hE0_i, integral_phiKernel_mul_exp hβ hD ξ]
    have h1 : ∫ t : ℝ, (E0 t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) =
        ((β / Real.cosh (β * ξ) : ℝ) : ℂ) := by
      simpa only [E0, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] using
        integral_inv_two_cosh_scaled_mul_exp hβ ξ
    have h2 : ∫ t : ℝ, (ED t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) =
        Complex.exp (Complex.I * (ξ : ℂ) * (D : ℂ)) * ((β / Real.cosh (β * ξ) : ℝ) : ℂ) := by
      simpa only [ED, E0, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] using
        integral_inv_two_cosh_shift_mul_exp hβ D ξ
    rw [h1, h2]
  have hf_inj : Function.Injective f := fun m n hmn ↦ by
    have heq : Sum.elim μ (fun k ↦ -μ k) (Sum.inl m) = Sum.elim μ (fun k ↦ -μ k) (Sum.inl n) := by
      dsimp [μ]; rw [hmn]
    exact Sum.inl.inj (hμ_sp.injective heq)
  let d : ι → ℂ := fun n ↦ c n * Complex.exp (-((f n * D : ℝ) : ℂ) * Complex.I)
  let T_D : ℂ := ∑ m : ι, ∑ n : ι, d m * star (d n) *
    ((if m = n then (0 : ℂ) else star (-Complex.I) / ((μ m : ℂ) - (μ n : ℂ))) +
      1 / ((μ m : ℂ) + (μ n : ℂ)))
  let T_0 : ℂ := ∑ m : ι, ∑ n : ι, c m * star (c n) *
    ((if m = n then (0 : ℂ) else star Complex.I / ((μ m : ℂ) - (μ n : ℂ))) +
      1 / ((μ m : ℂ) + (μ n : ℂ)))
  have hWS_eval : ((∫ t : ℝ, W t * ‖S t‖ ^ 2 : ℝ) : ℂ) =
      ((D * ∑ n : ι, Real.exp (-2 * β * f n) * ‖c n‖ ^ 2 : ℝ) : ℂ) +
        (2 * β : ℂ) * T_D + (2 * β : ℂ) * T_0 := by
    rw [← integral_complex_ofReal]
    have hrew : (fun t : ℝ ↦ ((W t * ‖S t‖ ^ 2 : ℝ) : ℂ)) = fun t : ℝ ↦
        ∑ m : ι, ∑ n : ι, (c m * star (c n) * (Real.exp (-β * (f m + f n)) : ℂ)) *
          ((W t : ℂ) * Complex.exp (Complex.I * ((f n - f m : ℝ) : ℂ) * (t : ℂ))) :=
      funext fun t ↦ by
        rw [Complex.ofReal_mul, hS_sq t, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hrew, integral_finsetSum Finset.univ fun m _ ↦
        integrable_finsetSum Finset.univ fun n _ ↦ (hW_exp_int (f n - f m)).const_mul _]
    have hinner : ∀ m : ι, ∫ t : ℝ, ∑ n : ι,
          (c m * star (c n) * (Real.exp (-β * (f m + f n)) : ℂ)) *
            ((W t : ℂ) * Complex.exp (Complex.I * ((f n - f m : ℝ) : ℂ) * (t : ℂ))) =
        ∑ n : ι, (c m * star (c n) * (Real.exp (-β * (f m + f n)) : ℂ)) *
          ∫ t : ℝ, (W t : ℂ) * Complex.exp (Complex.I * ((f n - f m : ℝ) : ℂ) * (t : ℂ)) :=
      fun m ↦ by
        rw [integral_finsetSum Finset.univ fun n _ ↦ (hW_exp_int (f n - f m)).const_mul _]
        exact Finset.sum_congr rfl fun n _ ↦ integral_const_mul _ _
    simp_rw [hinner, hW_ft]
    have hdiag_term : ((D * ∑ n : ι, Real.exp (-2 * β * f n) * ‖c n‖ ^ 2 : ℝ) : ℂ) =
        ∑ m : ι, ∑ n : ι, if m = n then
          c m * star (c n) * (Real.exp (-β * (f m + f n)) : ℂ) * (D : ℂ) else 0 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.ofReal_mul,
        Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hmul : c n * star (c n) = ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
        change c n * starRingEnd ℂ (c n) = _
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [hmul, show -β * (f n + f n) = -2 * β * f n by ring]; ring
    rw [hdiag_term, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcosh_id : (Real.exp (-β * (f m + f n)) : ℂ) *
          ((β / Real.cosh (β * (f n - f m)) : ℝ) : ℂ) =
        (2 * β : ℂ) * (1 / ((μ m : ℂ) + (μ n : ℂ))) := by
      rw [← Complex.ofReal_mul]
      have hreal : Real.exp (-β * (f m + f n)) * (β / Real.cosh (β * (f n - f m))) =
          2 * β / (μ m + μ n) := by
        dsimp [μ]
        rw [Real.cosh_eq]
        have hch : (Real.exp (β * (f n - f m)) + Real.exp (-(β * (f n - f m)))) / 2 ≠ 0 := by
          rw [← Real.cosh_eq]; exact (Real.cosh_pos _).ne'
        have hpos : Real.exp (2 * β * f m) + Real.exp (2 * β * f n) ≠ 0 := by positivity
        have he1 : Real.exp (-β * (f m + f n)) * Real.exp (2 * β * f m) =
            Real.exp (-(β * (f n - f m))) := by rw [← Real.exp_add]; congr 1; ring
        have he2 : Real.exp (-β * (f m + f n)) * Real.exp (2 * β * f n) =
            Real.exp (β * (f n - f m)) := by rw [← Real.exp_add]; congr 1; ring
        have hsum_exp : Real.exp (-β * (f m + f n)) *
              (Real.exp (2 * β * f m) + Real.exp (2 * β * f n)) =
            Real.exp (-(β * (f n - f m))) + Real.exp (β * (f n - f m)) := by
          rw [mul_add, he1, he2]
        rw [mul_div_assoc', div_eq_div_iff hch hpos]
        linear_combination β * hsum_exp
      rw [hreal]; push_cast; ring
    have hd_prod : d m * star (d n) =
        c m * star (c n) * Complex.exp (Complex.I * ((f n - f m : ℝ) : ℂ) * (D : ℂ)) := by
      dsimp [d]
      change (c m * Complex.exp _) * starRingEnd ℂ (c n * Complex.exp _) = _
      rw [map_mul, ← Complex.exp_conj,
        show starRingEnd ℂ (-((f n * D : ℝ) : ℂ) * Complex.I) = ((f n * D : ℝ) : ℂ) * Complex.I
          by simp,
        show c m * Complex.exp (-((f m * D : ℝ) : ℂ) * Complex.I) *
          (starRingEnd ℂ (c n) * Complex.exp (((f n * D : ℝ) : ℂ) * Complex.I)) =
          c m * starRingEnd ℂ (c n) * (Complex.exp (-((f m * D : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((f n * D : ℝ) : ℂ) * Complex.I)) by ring, ← Complex.exp_add]
      congr 2; push_cast; ring
    by_cases hmn : m = n
    · subst hmn
      simp only [sub_self, mul_zero] at hcosh_id
      simp only [sub_self, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
        one_mul, zero_add]
      rw [hd_prod]
      simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      linear_combination 2 * c m * star (c m) * hcosh_id
    · have hne : f n - f m ≠ 0 := sub_ne_zero.mpr (hf_inj.ne (Ne.symm hmn))
      simp only [hne, hmn, ↓reduceIte]
      have hsinh_id : (Real.exp (-β * (f m + f n)) : ℂ) *
            ((β : ℂ) / (Complex.I * (Real.sinh (β * (f n - f m)) : ℂ))) =
          (2 * β : ℂ) * (Complex.I / ((μ m : ℂ) - (μ n : ℂ))) := by
        have hsh_real : Real.exp (-β * (f m + f n)) * (β / Real.sinh (β * (f n - f m))) =
            -(2 * β / (μ m - μ n)) := by
          dsimp [μ]
          rw [Real.sinh_eq]
          have hsh : (Real.exp (β * (f n - f m)) - Real.exp (-(β * (f n - f m)))) / 2 ≠ 0 := by
            rw [← Real.sinh_eq]; exact Real.sinh_ne_zero.mpr (mul_ne_zero hβ.ne' hne)
          have hsub : Real.exp (2 * β * f m) - Real.exp (2 * β * f n) ≠ 0 :=
            sub_ne_zero.mpr fun h ↦ hmn (hf_inj (by
              have := Real.exp_injective h; nlinarith))
          have he1 : Real.exp (-β * (f m + f n)) * Real.exp (2 * β * f m) =
              Real.exp (-(β * (f n - f m))) := by rw [← Real.exp_add]; congr 1; ring
          have he2 : Real.exp (-β * (f m + f n)) * Real.exp (2 * β * f n) =
              Real.exp (β * (f n - f m)) := by rw [← Real.exp_add]; congr 1; ring
          have hsub_exp : Real.exp (-β * (f m + f n)) *
                (Real.exp (2 * β * f m) - Real.exp (2 * β * f n)) =
              Real.exp (-(β * (f n - f m))) - Real.exp (β * (f n - f m)) := by
            rw [mul_sub, he1, he2]
          rw [mul_div_assoc', ← neg_div, div_eq_div_iff hsh hsub]
          linear_combination β * hsub_exp
        have hsubC : (μ m : ℂ) - (μ n : ℂ) ≠ 0 := by
          have : μ m - μ n ≠ 0 := sub_ne_zero.mpr fun h ↦ hmn (hf_inj (by
            have := Real.exp_injective h; nlinarith))
          exact_mod_cast this
        have hC_eq : (Real.exp (-β * (f m + f n)) : ℂ) *
              ((β : ℂ) / (Real.sinh (β * (f n - f m)) : ℂ)) =
            -((2 * β : ℂ) / ((μ m : ℂ) - (μ n : ℂ))) := by exact_mod_cast hsh_real
        rw [show (Real.exp (-β * (f m + f n)) : ℂ) *
            ((β : ℂ) / (Complex.I * (Real.sinh (β * (f n - f m)) : ℂ))) =
            ((Real.exp (-β * (f m + f n)) : ℂ) *
              ((β : ℂ) / (Real.sinh (β * (f n - f m)) : ℂ))) / Complex.I by ring, hC_eq]
        field_simp [Complex.I_ne_zero, hsubC]
        linear_combination -(β : ℂ) * Complex.I_sq
      have hstar_I : star (Complex.I : ℂ) = -Complex.I := by simp
      have hstar_nI : star (-Complex.I : ℂ) = Complex.I := by simp
      rw [hstar_I, hstar_nI, hd_prod]
      linear_combination
        c m * star (c n) * (Complex.exp (Complex.I * ((f n - f m : ℝ) : ℂ) * (D : ℂ)) - 1) *
          hsinh_id +
        c m * star (c n) * (Complex.exp (Complex.I * ((f n - f m : ℝ) : ℂ) * (D : ℂ)) + 1) *
          hcosh_id
  have hTD_bound : ‖T_D‖ ≤ (Real.pi / (2 * β / C)) * Real.sqrt 2 * ∑ n : ι, ‖c n‖ ^ 2 := by
    have h := hilbert_double_endpoint_bound hμ_sp d (-Complex.I) (by simp)
    refine h.trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [d]
    rw [norm_mul, show -((f n * D : ℝ) : ℂ) * Complex.I = ((-(f n * D) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hT0_bound : ‖T_0‖ ≤ (Real.pi / (2 * β / C)) * Real.sqrt 2 * ∑ n : ι, ‖c n‖ ^ 2 :=
    hilbert_double_endpoint_bound hμ_sp c Complex.I (by simp)
  have hre := congrArg Complex.re hWS_eval
  simp only [Complex.ofReal_re, Complex.add_re] at hre
  have hre_D : ((2 * β : ℂ) * T_D).re ≤ Real.sqrt 2 * Real.pi * C * ∑ n : ι, ‖c n‖ ^ 2 := by
    calc ((2 * β : ℂ) * T_D).re ≤ ‖(2 * β : ℂ) * T_D‖ := Complex.re_le_norm _
      _ = 2 * β * ‖T_D‖ := by
          rw [norm_mul, show (2 * β : ℂ) = ((2 * β : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ 2 * β * ((Real.pi / (2 * β / C)) * Real.sqrt 2 * ∑ n : ι, ‖c n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hTD_bound (by positivity)
      _ = Real.sqrt 2 * Real.pi * C * ∑ n : ι, ‖c n‖ ^ 2 := by
          field_simp [hβ.ne', hC.ne']
  have hre_0 : ((2 * β : ℂ) * T_0).re ≤ Real.sqrt 2 * Real.pi * C * ∑ n : ι, ‖c n‖ ^ 2 := by
    calc ((2 * β : ℂ) * T_0).re ≤ ‖(2 * β : ℂ) * T_0‖ := Complex.re_le_norm _
      _ = 2 * β * ‖T_0‖ := by
          rw [norm_mul, show (2 * β : ℂ) = ((2 * β : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ 2 * β * ((Real.pi / (2 * β / C)) * Real.sqrt 2 * ∑ n : ι, ‖c n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hT0_bound (by positivity)
      _ = Real.sqrt 2 * Real.pi * C * ∑ n : ι, ‖c n‖ ^ 2 := by
          field_simp [hβ.ne', hC.ne']
  linarith

/-! ### Exponential-Spacing Short-Interval $L^2$ Mean-Value Theorem -/

private lemma exp_two_mul_sub_ge {C β x y : ℝ} (hC : 0 < C) (hβ : 0 < β) (hxy : y ≤ x)
    (hsp : C⁻¹ * Real.exp (-β * (x + y)) ≤ x - y) :
    2 * β / C ≤ Real.exp (2 * β * x) - Real.exp (2 * β * y) := by
  have hdiff : Real.exp (2 * β * x) - Real.exp (2 * β * y) =
      2 * Real.exp (β * (x + y)) * Real.sinh (β * (x - y)) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (β * (x + y)) * Real.exp (β * (x - y)) = Real.exp (2 * β * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (β * (x + y)) * Real.exp (-(β * (x - y))) = Real.exp (2 * β * y) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : 2 * Real.exp (β * (x + y)) *
        ((Real.exp (β * (x - y)) - Real.exp (-(β * (x - y)))) / 2) =
        Real.exp (β * (x + y)) * Real.exp (β * (x - y)) -
          Real.exp (β * (x + y)) * Real.exp (-(β * (x - y))) := by ring
    linarith
  have hsh : β * (x - y) ≤ Real.sinh (β * (x - y)) :=
    Real.self_le_sinh_iff.mpr (mul_nonneg hβ.le (sub_nonneg.mpr hxy))
  rw [hdiff]
  calc 2 * β / C = 2 * Real.exp (β * (x + y)) * (β * (C⁻¹ * Real.exp (-β * (x + y)))) := by
        rw [show -β * (x + y) = -(β * (x + y)) by ring, Real.exp_neg]
        have he : Real.exp (β * (x + y)) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hC.ne', he]
    _ ≤ 2 * Real.exp (β * (x + y)) * (β * (x - y)) := by gcongr
    _ ≤ 2 * Real.exp (β * (x + y)) * Real.sinh (β * (x - y)) := by gcongr

private lemma intervalIntegral_exp_neg_I_mul_norm_sq_le {ω D : ℝ} (hω : 0 < ω) (hD : 0 ≤ D) :
    ‖∫ t in (0 : ℝ)..D, Complex.exp (-((ω : ℂ) * (t : ℂ) * Complex.I))‖ ^ 2 ≤
      min (D ^ 2) (4 / ω ^ 2) := by
  refine le_min ?_ ?_
  · have h1 : ‖∫ t in (0 : ℝ)..D, Complex.exp (-((ω : ℂ) * (t : ℂ) * Complex.I))‖ ≤ D := by
      calc ‖∫ t in (0 : ℝ)..D, Complex.exp (-((ω : ℂ) * (t : ℂ) * Complex.I))‖
          ≤ ∫ t in (0 : ℝ)..D, ‖Complex.exp (-((ω : ℂ) * (t : ℂ) * Complex.I))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hD
        _ = ∫ _ in (0 : ℝ)..D, (1 : ℝ) := intervalIntegral.integral_congr fun t _ ↦ by
            rw [show -((ω : ℂ) * (t : ℂ) * Complex.I) = ((-(ω * t) : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        _ = D := by simp [intervalIntegral.integral_const]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  · have hden : -((ω : ℂ) * Complex.I) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hω.ne') Complex.I_ne_zero)
    have hderiv : ∀ t ∈ Set.uIcc 0 D,
        HasDerivAt (fun x : ℝ ↦ Complex.exp (-((ω : ℂ) * (x : ℂ) * Complex.I)) /
            (-((ω : ℂ) * Complex.I)))
          (Complex.exp (-((ω : ℂ) * (t : ℂ) * Complex.I))) t := fun t _ ↦ by
      have h0 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      have h1 : HasDerivAt (fun x : ℝ ↦ -((ω : ℂ) * (x : ℂ) * Complex.I))
          (-((ω : ℂ) * Complex.I)) t := by
        rw [show (fun x : ℝ ↦ -((ω : ℂ) * (x : ℂ) * Complex.I)) =
          fun x : ℝ ↦ (-((ω : ℂ) * Complex.I)) * (x : ℂ) by ext x; ring]
        simpa using h0.const_mul (-((ω : ℂ) * Complex.I))
      exact (h1.cexp.div_const _).congr_deriv (mul_div_cancel_right₀ _ hden)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable 0 D)]
    have h2 : ‖Complex.exp (-((ω : ℂ) * (D : ℂ) * Complex.I)) / (-((ω : ℂ) * Complex.I)) -
        Complex.exp (-((ω : ℂ) * ((0 : ℝ) : ℂ) * Complex.I)) / (-((ω : ℂ) * Complex.I))‖ ≤
        2 / ω := by
      rw [← sub_div, norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hω.le,
        Complex.norm_I, mul_one]
      refine div_le_div_of_nonneg_right ?_ hω.le
      calc ‖Complex.exp (-((ω : ℂ) * (D : ℂ) * Complex.I)) -
              Complex.exp (-((ω : ℂ) * ((0 : ℝ) : ℂ) * Complex.I))‖
          ≤ ‖Complex.exp (-((ω : ℂ) * (D : ℂ) * Complex.I))‖ +
              ‖Complex.exp (-((ω : ℂ) * ((0 : ℝ) : ℂ) * Complex.I))‖ := norm_sub_le _ _
        _ = 2 := by
            rw [show -((ω : ℂ) * (D : ℂ) * Complex.I) = ((-(ω * D) : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I]
            simp; norm_num
    calc _ ≤ (2 / ω) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = 4 / ω ^ 2 := by ring

private lemma two_mul_sqrt_two_le_three : 2 * Real.sqrt 2 ≤ 3 := by
  have hsq : (2 * Real.sqrt 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

private lemma sum_tail_exp_min_le {N : ℕ} {lam : ℕ → ℝ} {C β D : ℝ}
    (h0 : lam 0 = 0) (hmono : StrictMonoOn lam (Finset.range N : Set ℕ))
    (hN : 2 ≤ N) (hC : 0 < C) (hβ : 0 < β) (hD : 0 < D) (hβC : C < β)
    (hsp : ∀ m ∈ Finset.range N, ∀ n ∈ Finset.range N, m ≠ n →
      C⁻¹ * Real.exp (-β * (lam m + lam n)) ≤ |lam m - lam n|) :
    ∑ k : Fin (N - 1), Real.exp (-2 * β * lam ((k : ℕ) + 1)) *
        min (D ^ 2) (4 / lam ((k : ℕ) + 1) ^ 2) ≤ (16 / 3) * C * D := by
  let M : ℕ := N - 1
  have hM_pos : 0 < M := by omega
  have h0_mem : (0 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have h1_mem : (1 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hlam1_pos : 0 < lam 1 := by
    have := hmono h0_mem h1_mem Nat.zero_lt_one; linarith
  have hsp10 : C⁻¹ * Real.exp (-β * lam 1) ≤ lam 1 := by
    have h := hsp 1 h1_mem 0 h0_mem Nat.one_ne_zero
    rw [h0, add_zero, sub_zero, abs_of_pos hlam1_pos] at h
    exact h
  have hprod_gt : 1 < β * lam 1 * Real.exp (β * lam 1) := by
    have h1 : β / C ≤ β * lam 1 * Real.exp (β * lam 1) := by
      have hmul := mul_le_mul_of_nonneg_left hsp10
        (mul_nonneg hβ.le (Real.exp_pos (β * lam 1)).le)
      have hlhs : β * Real.exp (β * lam 1) * (C⁻¹ * Real.exp (-β * lam 1)) = β / C := by
        rw [show -β * lam 1 = -(β * lam 1) by ring, Real.exp_neg]
        have he : Real.exp (β * lam 1) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hC.ne', he]
      linarith
    have h2 : 1 < β / C := (one_lt_div hC).mpr hβC
    linarith
  have hβlam1_gt : (1 : ℝ) / 2 < β * lam 1 := by
    by_contra hle
    push Not at hle
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp_le : Real.exp (β * lam 1) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hle
    have : β * lam 1 * Real.exp (β * lam 1) ≤ (1 / 2) * 2 := by
      nlinarith [Real.exp_pos (β * lam 1), mul_pos hβ hlam1_pos]
    linarith
  have hexp_neg1_lt : Real.exp (-(β * lam 1)) < 2 / 3 := by
    have hexp_half_gt : (3 : ℝ) / 2 < Real.exp (1 / 2 : ℝ) := by
      have hsq : ((3 : ℝ) / 2) ^ 2 < Real.exp (1 / 2 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
        linarith [Real.exp_one_gt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlt : Real.exp (1 / 2 : ℝ) < Real.exp (β * lam 1) := Real.exp_lt_exp.mpr hβlam1_gt
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2 / 3)]
    linarith
  have hMD_range : ∑ k : Fin M, Real.exp (-2 * β * lam ((k : ℕ) + 1)) *
        min (D ^ 2) (4 / lam ((k : ℕ) + 1) ^ 2) =
      ∑ k ∈ Finset.range M,
        Real.exp (-2 * β * lam (k + 1)) * min (D ^ 2) (4 / lam (k + 1) ^ 2) :=
    Fin.sum_univ_eq_sum_range
      (fun k ↦ Real.exp (-2 * β * lam (k + 1)) * min (D ^ 2) (4 / lam (k + 1) ^ 2)) M
  have hMD_split : ∑ k : Fin M, Real.exp (-2 * β * lam ((k : ℕ) + 1)) *
        min (D ^ 2) (4 / lam ((k : ℕ) + 1) ^ 2) =
      Real.exp (-2 * β * lam 1) * min (D ^ 2) (4 / lam 1 ^ 2) +
        ∑ k ∈ Finset.range (M - 1),
          Real.exp (-2 * β * lam (k + 2)) * min (D ^ 2) (4 / lam (k + 2) ^ 2) := by
    rw [hMD_range]
    conv_lhs => rw [show M = (M - 1) + 1 by omega]
    rw [Finset.sum_range_succ', add_comm]
  have hfirst : Real.exp (-2 * β * lam 1) * min (D ^ 2) (4 / lam 1 ^ 2) ≤ (4 / 3) * C * D := by
    have hmin_le : min (D ^ 2) (4 / lam 1 ^ 2) ≤ 2 * D / lam 1 := by
      have hsq : min (D ^ 2) (4 / lam 1 ^ 2) ^ 2 ≤ (2 * D / lam 1) ^ 2 := by
        calc min (D ^ 2) (4 / lam 1 ^ 2) ^ 2
            = min (D ^ 2) (4 / lam 1 ^ 2) * min (D ^ 2) (4 / lam 1 ^ 2) := sq _
          _ ≤ D ^ 2 * (4 / lam 1 ^ 2) :=
              mul_le_mul (min_le_left _ _) (min_le_right _ _)
                (le_min (sq_nonneg _) (by positivity)) (sq_nonneg _)
          _ = (2 * D / lam 1) ^ 2 := by ring
      nlinarith [le_min (sq_nonneg D) (by positivity : (0 : ℝ) ≤ 4 / lam 1 ^ 2),
        div_nonneg (mul_nonneg zero_le_two hD.le) hlam1_pos.le]
    have hC_bound : Real.exp (-β * lam 1) / lam 1 ≤ C := by
      rw [div_le_iff₀ hlam1_pos]
      have := mul_le_mul_of_nonneg_left hsp10 hC.le
      rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at this
      linarith
    calc Real.exp (-2 * β * lam 1) * min (D ^ 2) (4 / lam 1 ^ 2)
        ≤ Real.exp (-2 * β * lam 1) * (2 * D / lam 1) :=
          mul_le_mul_of_nonneg_left hmin_le (Real.exp_pos _).le
      _ = 2 * D * Real.exp (-(β * lam 1)) * (Real.exp (-β * lam 1) / lam 1) := by
          rw [show -2 * β * lam 1 = -(β * lam 1) + -β * lam 1 by ring, Real.exp_add]; ring
      _ ≤ 2 * D * (2 / 3) * C := by
          have h1 : 2 * D * Real.exp (-(β * lam 1)) ≤ 2 * D * (2 / 3) := by nlinarith
          exact mul_le_mul h1 hC_bound (by positivity) (by positivity)
      _ = (4 / 3) * C * D := by ring
  let z : ℕ → ℝ := fun k ↦ min (lam (k + 1)) (2 / D)
  let y : ℕ → ℝ := fun k ↦ max (lam (k + 1)) (2 / D)
  have htail_step : ∀ k ∈ Finset.range (M - 1),
      Real.exp (-2 * β * lam (k + 2)) * min (D ^ 2) (4 / lam (k + 2) ^ 2) ≤
        C * ((z (k + 1) - z k) * D ^ 2 + (4 / y k - 4 / y (k + 1))) := fun k hk ↦ by
    have hk_lt : k < M - 1 := Finset.mem_range.mp hk
    have hlam_lt : lam (k + 1) < lam (k + 2) :=
      hmono (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) (by omega)
    have hexp_le_sp : Real.exp (-2 * β * lam (k + 2)) ≤ C * (lam (k + 2) - lam (k + 1)) := by
      have hsp' := hsp (k + 2) (Finset.mem_range.mpr (by omega))
        (k + 1) (Finset.mem_range.mpr (by omega)) (by omega)
      rw [abs_of_pos (sub_pos.mpr hlam_lt)] at hsp'
      have hmul := mul_le_mul_of_nonneg_left hsp' hC.le
      rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at hmul
      have he : Real.exp (-2 * β * lam (k + 2)) ≤
          Real.exp (-β * (lam (k + 2) + lam (k + 1))) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith
    have hzy_add : lam (k + 2) - lam (k + 1) = (z (k + 1) - z k) + (y (k + 1) - y k) := by
      dsimp [z, y]
      have h1 := min_add_max (lam (k + 2)) (2 / D)
      have h2 := min_add_max (lam (k + 1)) (2 / D)
      linarith
    have hz_nn : 0 ≤ z (k + 1) - z k := sub_nonneg.mpr (min_le_min_right (2 / D) hlam_lt.le)
    have hy_nn : 0 ≤ y (k + 1) - y k := sub_nonneg.mpr (max_le_max_right (2 / D) hlam_lt.le)
    have hy_pos : ∀ j : ℕ, 0 < y j := fun j ↦ lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have h1 : (z (k + 1) - z k) * min (D ^ 2) (4 / lam (k + 2) ^ 2) ≤ (z (k + 1) - z k) * D ^ 2 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hz_nn
    have h2 : (y (k + 1) - y k) * min (D ^ 2) (4 / lam (k + 2) ^ 2) ≤
        4 / y k - 4 / y (k + 1) := by
      by_cases hcase : lam (k + 2) ≤ 2 / D
      · have hy1 : y (k + 1) = 2 / D := max_eq_right hcase
        have hy0 : y k = 2 / D := max_eq_right (hlam_lt.le.trans hcase)
        rw [hy1, hy0]; simp
      · push Not at hcase
        have hy1 : y (k + 1) = lam (k + 2) := max_eq_left hcase.le
        have hy0_le : y k ≤ y (k + 1) := max_le_max_right (2 / D) hlam_lt.le
        have hsub_eq : 4 / y k - 4 / y (k + 1) =
            (y (k + 1) - y k) * (4 / (y k * y (k + 1))) := by
          field_simp [(hy_pos k).ne', (hy_pos (k + 1)).ne']
        rw [hsub_eq]
        calc (y (k + 1) - y k) * min (D ^ 2) (4 / lam (k + 2) ^ 2)
            ≤ (y (k + 1) - y k) * (4 / lam (k + 2) ^ 2) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hy_nn
          _ = (y (k + 1) - y k) * (4 / (y (k + 1) * y (k + 1))) := by rw [hy1, sq]
          _ ≤ (y (k + 1) - y k) * (4 / (y k * y (k + 1))) := by
              refine mul_le_mul_of_nonneg_left ?_ hy_nn
              exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (hy_pos k) (hy_pos (k + 1)))
                (mul_le_mul_of_nonneg_right hy0_le (hy_pos (k + 1)).le)
    calc Real.exp (-2 * β * lam (k + 2)) * min (D ^ 2) (4 / lam (k + 2) ^ 2)
        ≤ C * (lam (k + 2) - lam (k + 1)) * min (D ^ 2) (4 / lam (k + 2) ^ 2) :=
          mul_le_mul_of_nonneg_right hexp_le_sp (le_min (sq_nonneg _) (by positivity))
      _ = C * ((z (k + 1) - z k) * min (D ^ 2) (4 / lam (k + 2) ^ 2) +
            (y (k + 1) - y k) * min (D ^ 2) (4 / lam (k + 2) ^ 2)) := by
          rw [hzy_add]; ring
      _ ≤ C * ((z (k + 1) - z k) * D ^ 2 + (4 / y k - 4 / y (k + 1))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC.le
  have htail_sum : ∑ k ∈ Finset.range (M - 1),
        Real.exp (-2 * β * lam (k + 2)) * min (D ^ 2) (4 / lam (k + 2) ^ 2) ≤ 4 * C * D := by
    have hsum_le := Finset.sum_le_sum htail_step
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_range_sub z,
      Finset.sum_range_sub' (fun k ↦ 4 / y k)] at hsum_le
    have hz0_nn : 0 ≤ z 0 := le_min hlam1_pos.le (by positivity)
    have hzM_le : z (M - 1) ≤ 2 / D := min_le_right _ _
    have hy0_ge : 2 / D ≤ y 0 := le_max_right _ _
    have hyM_pos : 0 < y (M - 1) := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hz_tel : (z (M - 1) - z 0) * D ^ 2 ≤ 2 * D := by
      calc (z (M - 1) - z 0) * D ^ 2 ≤ (2 / D) * D ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg D)
        _ = 2 * D := by field_simp [hD.ne']
    have hy_tel : 4 / y 0 - 4 / y (M - 1) ≤ 2 * D := by
      have h1 : 4 / y 0 ≤ 2 * D := by
        calc 4 / y 0 ≤ 4 / (2 / D) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hy0_ge
          _ = 2 * D := by field_simp [hD.ne']; ring
      have h2 : 0 ≤ 4 / y (M - 1) := by positivity
      linarith
    calc ∑ k ∈ Finset.range (M - 1),
          Real.exp (-2 * β * lam (k + 2)) * min (D ^ 2) (4 / lam (k + 2) ^ 2)
        ≤ C * ((z (M - 1) - z 0) * D ^ 2 + (4 / y 0 - 4 / y (M - 1))) := hsum_le
      _ ≤ C * (2 * D + 2 * D) := mul_le_mul_of_nonneg_left (add_le_add hz_tel hy_tel) hC.le
      _ = 4 * C * D := by ring
  rw [hMD_split]; linarith

private lemma integral_norm_exp_neg_sum_sq_le_zero {N : ℕ} {lam : ℕ → ℝ} {a : ℕ → ℂ} {C D : ℝ}
    (hC : 0 < C) (hD : 0 ≤ D)
    (hsp : ∀ m ∈ Finset.range N, ∀ n ∈ Finset.range N, m ≠ n →
      C⁻¹ * Real.exp (-(0 : ℝ) * (lam m + lam n)) ≤ |lam m - lam n|) :
    ∫ t in (0 : ℝ)..D,
      ‖∑ n ∈ Finset.range N,
        a n * Complex.exp (-((lam n : ℂ) * (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))‖ ^ 2 ≤
      (D + 3 * Real.pi * C) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  let f : Fin N → ℝ := fun i ↦ lam i
  let b : Fin N → ℂ := fun i ↦ a i
  have hf_ws : IsWellSpaced f C⁻¹ := by
    rw [isWellSpaced_iff]
    refine ⟨inv_pos.mpr hC, fun i j hij ↦ ?_⟩
    have h := hsp i (Finset.mem_range.mpr i.2) j (Finset.mem_range.mpr j.2)
      (fun h' ↦ hij (Fin.ext h'))
    simpa [f] using h
  have hH : ∀ t : ℝ, ‖∑ m : Fin N, ∑ n : Fin N,
      (b m * Complex.exp (-((f m * t : ℝ) : ℂ) * Complex.I)) *
        star (b n * Complex.exp (-((f n * t : ℝ) : ℂ) * Complex.I)) *
        (hilbertKernel f m n : ℂ)‖ ≤ Real.pi * C * ∑ n : Fin N, ‖b n‖ ^ 2 := fun t ↦ by
    have h := norm_sum_hilbert_complex_conj_le hf_ws
      (fun n ↦ b n * Complex.exp (-((f n * t : ℝ) : ℂ) * Complex.I))
      (fun n ↦ b n * Complex.exp (-((f n * t : ℝ) : ℂ) * Complex.I))
    refine h.trans_eq ?_
    have hnorm : ∑ n : Fin N, ‖b n * Complex.exp (-((f n * t : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
        ∑ n : Fin N, ‖b n‖ ^ 2 := Finset.sum_congr rfl fun n _ ↦ by
      rw [norm_mul, show -((f n * t : ℝ) : ℂ) * Complex.I = ((-(f n * t) : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hnorm, div_inv_eq_mul, ← Real.sqrt_eq_rpow, mul_assoc,
      Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hmain := intervalIntegral_norm_expSum_sq_le_of_hilbert hf_ws.injective b (t₀ := 0) hD hH
  rw [zero_add] at hmain
  have hlhs : ∫ t in (0 : ℝ)..D,
        ‖∑ n ∈ Finset.range N,
          a n * Complex.exp (-((lam n : ℂ) * (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))‖ ^ 2 =
      ∫ t in (0 : ℝ)..D,
        ‖∑ n : Fin N, b n * Complex.exp (-((f n * t : ℝ) : ℂ) * Complex.I)‖ ^ 2 :=
    intervalIntegral.integral_congr fun t _ ↦ by
      congr 2; rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by congr 2; push_cast; ring
  have hrhs_sum : ∑ n : Fin N, ‖b n‖ ^ 2 = ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun n ↦ ‖a n‖ ^ 2) N
  rw [hlhs]; rw [hrhs_sum] at hmain
  have hpi : 0 ≤ Real.pi * C * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

private lemma integral_norm_exp_neg_sum_sq_le_of_le {N : ℕ} {lam : ℕ → ℝ} {a : ℕ → ℂ} {C β D : ℝ}
    (hmono : StrictMonoOn lam (Finset.range N : Set ℕ))
    (hlam_nn : ∀ n ∈ Finset.range N, 0 ≤ lam n)
    (hC : 0 < C) (hβ : 0 < β) (hβC : β ≤ C) (hD : 0 ≤ D)
    (hsp : ∀ m ∈ Finset.range N, ∀ n ∈ Finset.range N, m ≠ n →
      C⁻¹ * Real.exp (-β * (lam m + lam n)) ≤ |lam m - lam n|) :
    ∫ t in (0 : ℝ)..D,
      ‖∑ n ∈ Finset.range N,
        a n * Complex.exp (-((lam n : ℂ) * ((β : ℂ) + (t : ℂ) * Complex.I)))‖ ^ 2 ≤
      (D + 3 * Real.pi * C) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  let f : Fin N → ℝ := fun i ↦ lam i
  let c : Fin N → ℂ := fun i ↦ a i
  let μ : Fin N → ℝ := fun i ↦ Real.exp (2 * β * f i)
  have hμ_ge_one : ∀ i : Fin N, 1 ≤ μ i := fun i ↦
    Real.one_le_exp (mul_nonneg (by positivity) (hlam_nn i (Finset.mem_range.mpr i.2)))
  have hμ_ws : IsWellSpaced (Sum.elim μ (fun i ↦ -μ i)) (2 * β / C) := by
    rw [isWellSpaced_iff]
    refine ⟨by positivity, fun p q hpq ↦ ?_⟩
    have hsame : ∀ i j : Fin N, i ≠ j → 2 * β / C ≤ |μ i - μ j| := fun i j hij ↦ by
      rcases lt_or_gt_of_ne (fun h : (i : ℕ) = j ↦ hij (Fin.ext h)) with hlt | hlt
      · have hle : f i ≤ f j :=
          (hmono (Finset.mem_range.mpr i.2) (Finset.mem_range.mpr j.2) hlt).le
        have hsp' := hsp j (Finset.mem_range.mpr j.2) i (Finset.mem_range.mpr i.2) (by omega)
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsp'
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))]
        exact exp_two_mul_sub_ge hC hβ hle hsp'
      · have hle : f j ≤ f i :=
          (hmono (Finset.mem_range.mpr j.2) (Finset.mem_range.mpr i.2) hlt).le
        have hsp' := hsp i (Finset.mem_range.mpr i.2) j (Finset.mem_range.mpr j.2) (by omega)
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsp'
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))]
        exact exp_two_mul_sub_ge hC hβ hle hsp'
    have hopp : ∀ i j : Fin N, 2 * β / C ≤ μ i + μ j := fun i j ↦ by
      have h2 : 2 * β / C ≤ 2 := by rw [div_le_iff₀ hC]; linarith
      linarith [hμ_ge_one i, hμ_ge_one j]
    rcases p with i | i <;> rcases q with j | j
    · exact hsame i j (fun h ↦ hpq (congrArg Sum.inl h))
    · dsimp; rw [sub_neg_eq_add, abs_of_pos (by linarith [hμ_ge_one i, hμ_ge_one j])]
      exact hopp i j
    · dsimp; rw [show -μ i - μ j = -(μ i + μ j) by ring, abs_neg,
        abs_of_pos (by linarith [hμ_ge_one i, hμ_ge_one j])]
      exact hopp i j
    · dsimp; rw [neg_sub_neg, abs_sub_comm]
      exact hsame i j (fun h ↦ hpq (congrArg Sum.inr h))
  have hmain := integral_norm_exp_neg_sub_sq_le_of_wellSpaced_exp hC hβ hD
    (fun i ↦ hlam_nn i (Finset.mem_range.mpr i.2)) hμ_ws (c := c)
  have hlhs : ∫ t in (0 : ℝ)..D,
        ‖∑ n ∈ Finset.range N,
          a n * Complex.exp (-((lam n : ℂ) * ((β : ℂ) + (t : ℂ) * Complex.I)))‖ ^ 2 =
      ∫ t in (0 : ℝ)..D,
        ‖∑ i : Fin N, c i * Complex.exp (-((f i : ℂ) * ((β : ℂ) + (t : ℂ) * Complex.I)))‖ ^ 2 :=
    intervalIntegral.integral_congr fun t _ ↦ by
      congr 2; rw [← Fin.sum_univ_eq_sum_range]
  have hdiag_le : ∑ i : Fin N, Real.exp (-2 * β * f i) * ‖c i‖ ^ 2 ≤
      ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left (sq_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [hlam_nn i (Finset.mem_range.mpr i.2)]))
  have hsum_eq : ∑ i : Fin N, ‖c i‖ ^ 2 = ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun n ↦ ‖a n‖ ^ 2) N
  rw [hlhs]; rw [hsum_eq] at hmain
  have h1 : D * ∑ i : Fin N, Real.exp (-2 * β * f i) * ‖c i‖ ^ 2 ≤
      D * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := mul_le_mul_of_nonneg_left hdiag_le hD
  have h2 : 2 * Real.sqrt 2 * Real.pi * C * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 ≤
      3 * Real.pi * C * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
    have : 0 ≤ Real.pi * C * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith [two_mul_sqrt_two_le_three]
  linarith

private lemma integral_norm_exp_neg_sum_sq_le_of_lt {N : ℕ} {lam : ℕ → ℝ} {a : ℕ → ℂ} {C β D : ℝ}
    (h0 : lam 0 = 0) (hmono : StrictMonoOn lam (Finset.range N : Set ℕ))
    (hN : 2 ≤ N) (hC : 0 < C) (hβ : 0 < β) (hβC : C < β) (hD : 0 < D)
    (hsp : ∀ m ∈ Finset.range N, ∀ n ∈ Finset.range N, m ≠ n →
      C⁻¹ * Real.exp (-β * (lam m + lam n)) ≤ |lam m - lam n|) :
    ∫ t in (0 : ℝ)..D,
      ‖∑ n ∈ Finset.range N,
        a n * Complex.exp (-((lam n : ℂ) * ((β : ℂ) + (t : ℂ) * Complex.I)))‖ ^ 2 ≤
      (D + 3 * Real.pi * C) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  have h0_mem : (0 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have h1_mem : (1 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hlam1_pos : 0 < lam 1 := by
    have := hmono h0_mem h1_mem Nat.zero_lt_one; linarith
  have hsp10 : C⁻¹ * Real.exp (-β * lam 1) ≤ lam 1 := by
    have h := hsp 1 h1_mem 0 h0_mem Nat.one_ne_zero
    rw [h0, add_zero, sub_zero, abs_of_pos hlam1_pos] at h
    exact h
  have hratio_le : β / C ≤ β * lam 1 * Real.exp (β * lam 1) := by
    have hmul := mul_le_mul_of_nonneg_left hsp10
      (mul_nonneg hβ.le (Real.exp_pos (β * lam 1)).le)
    have hlhs : β * Real.exp (β * lam 1) * (C⁻¹ * Real.exp (-β * lam 1)) = β / C := by
      rw [show -β * lam 1 = -(β * lam 1) by ring, Real.exp_neg]
      have he : Real.exp (β * lam 1) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hC.ne', he]
    linarith
  have hβlam1_gt : (1 : ℝ) / 2 < β * lam 1 := by
    have hprod_gt : 1 < β * lam 1 * Real.exp (β * lam 1) :=
      lt_of_lt_of_le ((one_lt_div hC).mpr hβC) hratio_le
    by_contra hle
    push Not at hle
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp_le : Real.exp (β * lam 1) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hle
    have : β * lam 1 * Real.exp (β * lam 1) ≤ (1 / 2) * 2 := by
      nlinarith [Real.exp_pos (β * lam 1), mul_pos hβ hlam1_pos]
    linarith
  have hexp_neg2_lt : Real.exp (-2 * β * lam 1) < 2 / 5 := by
    have hgt : (5 : ℝ) / 2 < Real.exp (2 * β * lam 1) := by
      have h1 : Real.exp 1 < Real.exp (2 * β * lam 1) := Real.exp_lt_exp.mpr (by linarith)
      linarith [Real.exp_one_gt_d9]
    rw [show -2 * β * lam 1 = -(2 * β * lam 1) by ring, Real.exp_neg,
      inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2 / 5)]
    linarith
  let M : ℕ := N - 1
  have hMN : M + 1 = N := Nat.sub_add_cancel (by omega)
  let f : Fin M → ℝ := fun k ↦ lam ((k : ℕ) + 1)
  let c : Fin M → ℂ := fun k ↦ a ((k : ℕ) + 1)
  let μ : Fin M → ℝ := fun k ↦ Real.exp (2 * β * f k)
  have hf_ge1 : ∀ k : Fin M, lam 1 ≤ f k := fun k ↦ by
    dsimp [f]
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
    · rw [hk, zero_add]
    · exact (hmono h1_mem (Finset.mem_range.mpr (by omega)) (by omega)).le
  have hμ_ge : ∀ k : Fin M, β / C < μ k := fun k ↦ by
    have hlt_exp : β * lam 1 < Real.exp (β * lam 1) := by
      linarith [Real.add_one_le_exp (β * lam 1)]
    have h2 : β * lam 1 * Real.exp (β * lam 1) < Real.exp (2 * β * lam 1) := by
      rw [show 2 * β * lam 1 = β * lam 1 + β * lam 1 by ring, Real.exp_add]
      exact mul_lt_mul_of_pos_right hlt_exp (Real.exp_pos _)
    have h3 : Real.exp (2 * β * lam 1) ≤ μ k :=
      Real.exp_le_exp.mpr (by nlinarith [hf_ge1 k])
    linarith
  have hμ_ws : IsWellSpaced (Sum.elim μ (fun k ↦ -μ k)) (2 * β / C) := by
    rw [isWellSpaced_iff]
    refine ⟨by positivity, fun p q hpq ↦ ?_⟩
    have hsame : ∀ i j : Fin M, i ≠ j → 2 * β / C ≤ |μ i - μ j| := fun i j hij ↦ by
      rcases lt_or_gt_of_ne (fun h : (i : ℕ) = j ↦ hij (Fin.ext h)) with hlt | hlt
      · have hle : f i ≤ f j :=
          (hmono (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega))
            (by omega)).le
        have hsp' := hsp ((j : ℕ) + 1) (Finset.mem_range.mpr (by omega))
          ((i : ℕ) + 1) (Finset.mem_range.mpr (by omega)) (by omega)
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsp'
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))]
        exact exp_two_mul_sub_ge hC hβ hle hsp'
      · have hle : f j ≤ f i :=
          (hmono (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega))
            (by omega)).le
        have hsp' := hsp ((i : ℕ) + 1) (Finset.mem_range.mpr (by omega))
          ((j : ℕ) + 1) (Finset.mem_range.mpr (by omega)) (by omega)
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsp'
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))]
        exact exp_two_mul_sub_ge hC hβ hle hsp'
    have hopp : ∀ i j : Fin M, 2 * β / C ≤ μ i + μ j := fun i j ↦ by
      have hi := hμ_ge i
      have hj := hμ_ge j
      rw [show 2 * β / C = β / C + β / C by ring]
      linarith
    rcases p with i | i <;> rcases q with j | j
    · exact hsame i j (fun h ↦ hpq (congrArg Sum.inl h))
    · dsimp; rw [sub_neg_eq_add, abs_of_pos (by linarith [hμ_ge i, hμ_ge j, div_pos hβ hC])]
      exact hopp i j
    · dsimp; rw [show -μ i - μ j = -(μ i + μ j) by ring, abs_neg,
        abs_of_pos (by linarith [hμ_ge i, hμ_ge j, div_pos hβ hC])]
      exact hopp i j
    · dsimp; rw [neg_sub_neg, abs_sub_comm]
      exact hsame i j (fun h ↦ hpq (congrArg Sum.inr h))
  let S1 : ℝ → ℂ := fun t ↦
    ∑ k : Fin M, c k * Complex.exp (-((f k : ℂ) * ((β : ℂ) + (t : ℂ) * Complex.I)))
  let B : ℝ := ∑ k : Fin M, ‖c k‖ ^ 2
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS1_bound : ∫ t in (0 : ℝ)..D, ‖S1 t‖ ^ 2 ≤
      D * Real.exp (-2 * β * lam 1) * B + 2 * Real.sqrt 2 * Real.pi * C * B := by
    have hmain := integral_norm_exp_neg_sub_sq_le_of_wellSpaced_exp hC hβ hD.le
      (fun k ↦ (hlam1_pos.le).trans (hf_ge1 k)) hμ_ws (c := c)
    have hdiag : ∑ k : Fin M, Real.exp (-2 * β * f k) * ‖c k‖ ^ 2 ≤
        Real.exp (-2 * β * lam 1) * B := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [hf_ge1 k])) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hdiag hD.le]
  have hsplit_sum : ∀ t : ℝ, ∑ n ∈ Finset.range N,
        a n * Complex.exp (-((lam n : ℂ) * ((β : ℂ) + (t : ℂ) * Complex.I))) =
      a 0 + S1 t := fun t ↦ by
    rw [← hMN, Finset.sum_range_succ', h0]
    simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, add_comm]
    congr 1; exact (Fin.sum_univ_eq_sum_range (fun k ↦
      a (k + 1) * Complex.exp (-((lam (k + 1) : ℂ) * ((β : ℂ) + (t : ℂ) * Complex.I)))) M).symm
  have hsum_a_split : ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 = ‖a 0‖ ^ 2 + B := by
    rw [← hMN, Finset.sum_range_succ', add_comm]
    congr 1; exact (Fin.sum_univ_eq_sum_range (fun k ↦ ‖a (k + 1)‖ ^ 2) M).symm
  have hexpand : ∀ t : ℝ, ‖a 0 + S1 t‖ ^ 2 =
      ‖a 0‖ ^ 2 + 2 * (star (a 0) * S1 t).re + ‖S1 t‖ ^ 2 := fun t ↦ by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
    have hre_eq : (a 0 * starRingEnd ℂ (S1 t)).re = (star (a 0) * S1 t).re := by
      change (a 0 * starRingEnd ℂ (S1 t)).re = (starRingEnd ℂ (a 0) * S1 t).re
      simp [Complex.mul_re]
    rw [hre_eq]; ring
  set I1 : ℂ := ∫ t in (0 : ℝ)..D, S1 t
  have hcross_int : ∫ t in (0 : ℝ)..D, (star (a 0) * S1 t).re ≤ ‖a 0‖ * ‖I1‖ := by
    have hcont : Continuous fun t : ℝ ↦ star (a 0) * S1 t := by fun_prop
    have hre_comm : ∫ t in (0 : ℝ)..D, (star (a 0) * S1 t).re =
        (∫ t in (0 : ℝ)..D, star (a 0) * S1 t).re :=
      Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 D)
    rw [hre_comm, intervalIntegral.integral_const_mul]
    calc (star (a 0) * I1).re ≤ ‖star (a 0) * I1‖ := Complex.re_le_norm _
      _ = ‖a 0‖ * ‖I1‖ := by rw [norm_mul, norm_star]
  set M_D : ℝ := ∑ k : Fin M, Real.exp (-2 * β * f k) * min (D ^ 2) (4 / f k ^ 2)
  have hMD_nn : 0 ≤ M_D := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (Real.exp_pos _).le (le_min (sq_nonneg _) (by positivity))
  have hS1_int_sq : ‖I1‖ ^ 2 ≤ B * M_D := by
    have hsum_int : I1 = ∑ k : Fin M,
        (c k * (Real.exp (-β * f k) : ℂ)) *
          ∫ t in (0 : ℝ)..D, Complex.exp (-((f k : ℂ) * (t : ℂ) * Complex.I)) := by
      change ∫ t in (0 : ℝ)..D, S1 t = _
      dsimp [S1]
      rw [intervalIntegral.integral_finsetSum fun k _ ↦
          (by fun_prop : Continuous _).intervalIntegrable 0 D]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have htri : ‖I1‖ ≤ ∑ k : Fin M,
        ‖c k‖ * (Real.exp (-β * f k) *
          ‖∫ t in (0 : ℝ)..D, Complex.exp (-((f k : ℂ) * (t : ℂ) * Complex.I))‖) := by
      rw [hsum_int]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
    calc ‖I1‖ ^ 2
        ≤ (∑ k : Fin M, ‖c k‖ * (Real.exp (-β * f k) *
            ‖∫ t in (0 : ℝ)..D, Complex.exp (-((f k : ℂ) * (t : ℂ) * Complex.I))‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ B * ∑ k : Fin M, (Real.exp (-β * f k) *
            ‖∫ t in (0 : ℝ)..D, Complex.exp (-((f k : ℂ) * (t : ℂ) * Complex.I))‖) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ ≤ B * M_D := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hB_nn
          rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-β * f k) = -2 * β * f k by ring]
          exact mul_le_mul_of_nonneg_left
            (intervalIntegral_exp_neg_I_mul_norm_sq_le (hlam1_pos.trans_le (hf_ge1 k)) hD.le)
            (Real.exp_pos _).le
  have hMD_le : M_D ≤ (16 / 3) * C * D :=
    sum_tail_exp_min_le h0 hmono hN hC hβ hD hβC hsp
  set R : ℝ := (1 - Real.exp (-2 * β * lam 1)) * D
  have hR_gt : (3 / 5) * D < R := by dsimp [R]; nlinarith
  have hR_pos : 0 < R := lt_trans (by positivity) hR_gt
  have hMD_div_R : M_D / R ≤ 3 * Real.pi * C := by
    rw [div_le_iff₀ hR_pos]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1 : (16 / 3) * C * D ≤ (27 / 5) * C * D := by nlinarith [mul_pos hC hD]
    have h2 : (27 / 5) * C * D < 3 * Real.pi * C * R := by
      calc (27 / 5) * C * D = (9 * C) * ((3 / 5) * D) := by ring
        _ < (3 * Real.pi * C) * R :=
            mul_lt_mul (by nlinarith) hR_gt.le (by positivity) (by positivity)
    linarith
  have hcross_amgm : 2 * ‖a 0‖ * ‖I1‖ ≤ (M_D / R) * ‖a 0‖ ^ 2 + R * B := by
    set X : ℝ := 2 * ‖a 0‖ * ‖I1‖ * R
    set Y : ℝ := M_D * ‖a 0‖ ^ 2 + R ^ 2 * B
    have hX_nn : 0 ≤ X := by positivity
    have hY_nn : 0 ≤ Y := by positivity
    have hsq : X ^ 2 ≤ Y ^ 2 := by
      have h1 : X ^ 2 = 4 * R ^ 2 * ‖a 0‖ ^ 2 * ‖I1‖ ^ 2 := by dsimp [X]; ring
      have h2 : 4 * R ^ 2 * ‖a 0‖ ^ 2 * ‖I1‖ ^ 2 ≤ 4 * R ^ 2 * ‖a 0‖ ^ 2 * (B * M_D) :=
        mul_le_mul_of_nonneg_left hS1_int_sq (by positivity)
      have h3 : 4 * R ^ 2 * ‖a 0‖ ^ 2 * (B * M_D) ≤ Y ^ 2 := by
        have hdiff : Y ^ 2 - 4 * R ^ 2 * ‖a 0‖ ^ 2 * (B * M_D) =
            (M_D * ‖a 0‖ ^ 2 - R ^ 2 * B) ^ 2 := by dsimp [Y]; ring
        linarith [sq_nonneg (M_D * ‖a 0‖ ^ 2 - R ^ 2 * B)]
      linarith
    have hmul : X ≤ Y := by
      have hprod : 0 ≤ (Y - X) * (Y + X) := by
        linarith [show (Y - X) * (Y + X) = Y ^ 2 - X ^ 2 by ring]
      by_contra hlt
      push Not at hlt
      have : (Y - X) * (Y + X) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
    have hdiv := div_le_div_of_nonneg_right hmul hR_pos.le
    dsimp [X, Y] at hdiv
    rw [mul_div_cancel_right₀ _ hR_pos.ne', add_div, mul_div_right_comm,
      show R ^ 2 * B / R = R * B by field_simp [hR_pos.ne']] at hdiv
    exact hdiv
  have hint_expand : ∫ t in (0 : ℝ)..D,
        ‖∑ n ∈ Finset.range N,
          a n * Complex.exp (-((lam n : ℂ) * ((β : ℂ) + (t : ℂ) * Complex.I)))‖ ^ 2 =
      D * ‖a 0‖ ^ 2 + 2 * (∫ t in (0 : ℝ)..D, (star (a 0) * S1 t).re) +
        ∫ t in (0 : ℝ)..D, ‖S1 t‖ ^ 2 := by
    have hcongr : ∫ t in (0 : ℝ)..D,
          ‖∑ n ∈ Finset.range N,
            a n * Complex.exp (-((lam n : ℂ) * ((β : ℂ) + (t : ℂ) * Complex.I)))‖ ^ 2 =
        ∫ t in (0 : ℝ)..D, (‖a 0‖ ^ 2 + 2 * (star (a 0) * S1 t).re + ‖S1 t‖ ^ 2) :=
      intervalIntegral.integral_congr fun t _ ↦ by rw [hsplit_sum t, hexpand t]
    rw [hcongr]
    have hcont1 : Continuous fun t : ℝ ↦ 2 * (star (a 0) * S1 t).re := by fun_prop
    have hcont2 : Continuous fun t : ℝ ↦ ‖S1 t‖ ^ 2 := by fun_prop
    rw [intervalIntegral.integral_add
        (intervalIntegrable_const.add (hcont1.intervalIntegrable 0 D))
        (hcont2.intervalIntegrable 0 D),
      intervalIntegral.integral_add intervalIntegrable_const (hcont1.intervalIntegrable 0 D),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul]
  rw [hint_expand, hsum_a_split]
  have h1 : (M_D / R) * ‖a 0‖ ^ 2 ≤ 3 * Real.pi * C * ‖a 0‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hMD_div_R (sq_nonneg _)
  have h2 : 2 * Real.sqrt 2 * Real.pi * C * B ≤ 3 * Real.pi * C * B := by
    have : 0 ≤ Real.pi * C * B := by positivity
    nlinarith [two_mul_sqrt_two_le_three]
  have hR_add : R * B + D * Real.exp (-2 * β * lam 1) * B = D * B := by dsimp [R]; ring
  linarith [mul_le_mul_of_nonneg_left hcross_int zero_le_two]

/-- **Exponential-spacing short-interval $L^2$ mean-value theorem**: if
$0 = \lambda_0 < \lambda_1 < \dots < \lambda_{N-1}$ satisfies the exponentially weighted spacing
condition $C^{-1} e^{-\beta (\lambda_m + \lambda_n)} \le |\lambda_m - \lambda_n|$ for all
distinct $m, n \in \{0, \dots, N - 1\}$, then for any $C > 0$, $\beta \ge 0$, $D \ge 0$, and
$a : \mathbb{N} \to \mathbb{C}$,
$$\int_0^D \Bigl\|\sum_{n=0}^{N-1} a_n e^{-\lambda_n (\beta + it)}\Bigr\|^2\,dt \le
  (D + 3\pi C) \sum_{n=0}^{N-1} \|a_n\|^2.$$ -/
theorem integral_norm_exp_neg_sum_sq_le {N : ℕ} {lam : ℕ → ℝ} {a : ℕ → ℂ} {C β D : ℝ}
    (h0 : lam 0 = 0) (hmono : StrictMonoOn lam (Finset.range N : Set ℕ))
    (hC : 0 < C) (hβ : 0 ≤ β) (hD : 0 ≤ D)
    (hsp : ∀ m ∈ Finset.range N, ∀ n ∈ Finset.range N, m ≠ n →
      C⁻¹ * Real.exp (-β * (lam m + lam n)) ≤ |lam m - lam n|) :
    ∫ t in (0 : ℝ)..D,
      ‖∑ n ∈ Finset.range N,
        a n * Complex.exp (-((lam n : ℂ) * ((β : ℂ) + (t : ℂ) * Complex.I)))‖ ^ 2 ≤
      (D + 3 * Real.pi * C) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hD.eq_or_lt with rfl | hD_pos
  · simp only [intervalIntegral.integral_same, zero_add]
    exact mul_nonneg (by positivity) hsum_nn
  rcases Nat.lt_or_ge N 2 with hN_lt | hN_ge
  · interval_cases N
    · simp
    · simp only [Finset.range_one, Finset.sum_singleton, h0, Complex.ofReal_zero, zero_mul,
        neg_zero, Complex.exp_zero, mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have h3 : 0 ≤ 3 * Real.pi * C := by positivity
      nlinarith [sq_nonneg ‖a 0‖]
  have hlam_nn : ∀ n ∈ Finset.range N, 0 ≤ lam n := fun n hn ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [h0]
    · have h0_mem : (0 : ℕ) ∈ (Finset.range N : Set ℕ) := by simp; omega
      have hn_mem : n ∈ (Finset.range N : Set ℕ) := by simpa using hn
      exact h0 ▸ (hmono h0_mem hn_mem hn_pos).le
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · exact integral_norm_exp_neg_sum_sq_le_zero hC hD hsp
  · by_cases hβC : β ≤ C
    · exact integral_norm_exp_neg_sum_sq_le_of_le hmono hlam_nn hC hβ_pos hβC hD hsp
    · push Not at hβC
      exact integral_norm_exp_neg_sum_sq_le_of_lt h0 hmono hN_ge hC hβ_pos hβC hD_pos hsp

end AnalyticNumberTheory
