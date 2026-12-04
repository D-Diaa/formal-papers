module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Sobolev, Lipschitz, and Triangular-Hat Dirichlet Polynomial Mean-Square Bounds

This module establishes the analytic $L^2$-to-$L^\infty$ and triangular-hat Dirichlet mean-square
inequalities used in the upper-bound half of Andersson's short-interval $L^1$ asymptotics on
$\mathrm{Re}(s) = 1$:

1. **One-dimensional Sobolev inequality on $[-a, a]$** (`RiemannZeta.norm_le_sobolev_Icc`):
   for $f \in C^1([-a, a], \mathbb{C})$,
   $$\|f(u)\| \le (2 a)^{-1/2} \Bigl(\int_{-a}^a \|f\|^2\Bigr)^{1/2}
     + (2 a)^{1/2} \Bigl(\int_{-a}^a \|f'\|^2\Bigr)^{1/2}.$$
2. **Lipschitz $L^2$-to-$L^\infty$ interpolation on $[-a, a]$**
   (`RiemannZeta.norm_le_of_lipschitz_integral_sq`):
   if $\|f(u) - f(v)\| \le L |u - v|$ on $[-a, a]$, then
   $$\|f(u)\| \le \max\!\Bigl(2 a^{-1/2} I^{1/2},\; 2 L^{1/3} I^{1/3}\Bigr),
     \qquad I := \int_{-a}^a \|f(t)\|^2\,dt.$$
3. **Triangular-hat mean-square inequality for Dirichlet polynomials**
   (`RiemannZeta.avg_integral_dirichlet_poly_sq_le` and
   `RiemannZeta.avg_integral_dirichlet_poly_sq_le_of_bound`):
   for $U \ge 2$ and $\|a_n\| \le B / n$ ($1 \le n \le N$),
   $$U^{-1} \int_{U - 1}^{2 U + 1} \Bigl\|\sum_{n = 1}^N a_n n^{-i t}\Bigr\|^2 dt
     \le 4 \sum_{n = 1}^N \|a_n\|^2 + \frac{200 B^2 (1 + \log N)^2}{U}.$$
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology

namespace RiemannZeta

/-! ### 1. One-Dimensional $H^1$ Sobolev Bound and Cauchy–Schwarz on $[-a, a]$ -/

/-- Cauchy–Schwarz inequality on a compact interval $[c, d]$ for a continuous real function:
$\bigl(\int_c^d g(t)\,dt\bigr)^2 \le (d - c) \int_c^d g(t)^2\,dt$. -/
theorem sq_integral_le_sub_mul_integral_sq {c d : ℝ} (hcd : c ≤ d) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc c d)) :
    (∫ t in c..d, g t) ^ 2 ≤ (d - c) * ∫ t in c..d, g t ^ 2 := by
  have hint1 : IntervalIntegrable g volume c d := hg.intervalIntegrable_of_Icc hcd
  have hint2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume c d :=
    (hg.pow 2).intervalIntegrable_of_Icc hcd
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · simp
  · set m : ℝ := (∫ t in c..d, g t) / (d - c)
    have hnn : 0 ≤ ∫ t in c..d, (g t - m) ^ 2 :=
      intervalIntegral.integral_nonneg hcd fun _ _ ↦ sq_nonneg _
    have hexp : (∫ t in c..d, (g t - m) ^ 2) =
        (∫ t in c..d, g t ^ 2) - 2 * m * (∫ t in c..d, g t) + m ^ 2 * (d - c) := by
      have h1 : ∀ t : ℝ, (g t - m) ^ 2 = g t ^ 2 - 2 * m * g t + m ^ 2 := fun _ ↦ by ring
      simp_rw [h1]
      have hsub : IntervalIntegrable (fun t ↦ g t ^ 2 - 2 * m * g t) volume c d :=
        hint2.sub (hint1.const_mul (2 * m))
      rw [intervalIntegral.integral_add hsub intervalIntegrable_const,
        intervalIntegral.integral_sub hint2 (hint1.const_mul (2 * m)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hexp] at hnn
    have hdc : 0 < d - c := sub_pos.mpr hlt
    have hident : (d - c) * ((∫ t in c..d, g t ^ 2) - 2 * m * (∫ t in c..d, g t) +
        m ^ 2 * (d - c)) = (d - c) * (∫ t in c..d, g t ^ 2) - (∫ t in c..d, g t) ^ 2 := by
      dsimp only [m]
      field_simp [hdc.ne']; ring
    have hmul : 0 ≤ (d - c) * ((∫ t in c..d, g t ^ 2) - 2 * m * (∫ t in c..d, g t) +
        m ^ 2 * (d - c)) := mul_nonneg hdc.le hnn
    linarith

/-- One-dimensional $H^1$ Sobolev inequality on $[-a, a]$: for $a > 0$ and a continuously
differentiable function $f : \mathbb{R} \to \mathbb{C}$ with derivative $f'$,
$$\|f(u)\| \le (2 a)^{-1/2} \Bigl(\int_{-a}^a \|f(t)\|^2\,dt\Bigr)^{1/2}
  + (2 a)^{1/2} \Bigl(\int_{-a}^a \|f'(t)\|^2\,dt\Bigr)^{1/2}$$
for every $u \in [-a, a]$. -/
theorem norm_le_sobolev_Icc {a : ℝ} (ha : 0 < a) {f f' : ℝ → ℂ}
    (hderiv : ∀ t ∈ Set.Icc (-a) a, HasDerivAt f (f' t) t)
    (hf : ContinuousOn f (Set.Icc (-a) a)) (hf' : ContinuousOn f' (Set.Icc (-a) a))
    {u : ℝ} (hu : u ∈ Set.Icc (-a) a) :
    ‖f u‖ ≤ (2 * a) ^ (-(1 / 2 : ℝ)) * Real.sqrt (∫ t in (-a)..a, ‖f t‖ ^ 2) +
      Real.sqrt (2 * a) * Real.sqrt (∫ t in (-a)..a, ‖f' t‖ ^ 2) := by
  have hle : -a ≤ a := by linarith
  have hpt : ∀ v ∈ Set.Icc (-a) a, ‖f u‖ ≤ ‖f v‖ + ∫ t in (-a)..a, ‖f' t‖ := by
    intro v hv
    have hdiff : f u - f v = ∫ t in v..u, f' t := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_).symm
      · intro t ht
        exact hderiv t (Set.uIcc_subset_Icc hv hu ht)
      · exact (hf'.mono (Set.uIcc_subset_Icc hv hu)).intervalIntegrable
    have hnorm_sub : ‖f u - f v‖ ≤ ∫ t in (-a)..a, ‖f' t‖ := by
      rw [hdiff]
      rcases le_total v u with hvu | huv
      · calc ‖∫ t in v..u, f' t‖
            ≤ ∫ t in v..u, ‖f' t‖ := intervalIntegral.norm_integral_le_integral_norm hvu
          _ ≤ ∫ t in (-a)..a, ‖f' t‖ := by
              have h1 : IntervalIntegrable (fun t ↦ ‖f' t‖) volume (-a) v :=
                (hf'.norm.mono (Set.uIcc_subset_Icc ⟨le_rfl, hle⟩ hv)).intervalIntegrable
              have h2 : IntervalIntegrable (fun t ↦ ‖f' t‖) volume v u :=
                (hf'.norm.mono (Set.uIcc_subset_Icc hv hu)).intervalIntegrable
              have h3 : IntervalIntegrable (fun t ↦ ‖f' t‖) volume u a :=
                (hf'.norm.mono (Set.uIcc_subset_Icc hu ⟨hle, le_rfl⟩)).intervalIntegrable
              rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
                ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
              have hnn1 : 0 ≤ ∫ t in (-a)..v, ‖f' t‖ :=
                intervalIntegral.integral_nonneg hv.1 fun _ _ ↦ norm_nonneg _
              have hnn3 : 0 ≤ ∫ t in u..a, ‖f' t‖ :=
                intervalIntegral.integral_nonneg hu.2 fun _ _ ↦ norm_nonneg _
              linarith
      · rw [intervalIntegral.integral_symm, norm_neg]
        calc ‖∫ t in u..v, f' t‖
            ≤ ∫ t in u..v, ‖f' t‖ := intervalIntegral.norm_integral_le_integral_norm huv
          _ ≤ ∫ t in (-a)..a, ‖f' t‖ := by
              have h1 : IntervalIntegrable (fun t ↦ ‖f' t‖) volume (-a) u :=
                (hf'.norm.mono (Set.uIcc_subset_Icc ⟨le_rfl, hle⟩ hu)).intervalIntegrable
              have h2 : IntervalIntegrable (fun t ↦ ‖f' t‖) volume u v :=
                (hf'.norm.mono (Set.uIcc_subset_Icc hu hv)).intervalIntegrable
              have h3 : IntervalIntegrable (fun t ↦ ‖f' t‖) volume v a :=
                (hf'.norm.mono (Set.uIcc_subset_Icc hv ⟨hle, le_rfl⟩)).intervalIntegrable
              rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
                ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
              have hnn1 : 0 ≤ ∫ t in (-a)..u, ‖f' t‖ :=
                intervalIntegral.integral_nonneg hu.1 fun _ _ ↦ norm_nonneg _
              have hnn3 : 0 ≤ ∫ t in v..a, ‖f' t‖ :=
                intervalIntegral.integral_nonneg hv.2 fun _ _ ↦ norm_nonneg _
              linarith
    have htri : ‖f u‖ ≤ ‖f v‖ + ‖f u - f v‖ := by
      calc ‖f u‖ = ‖f v + (f u - f v)‖ := by abel_nf
        _ ≤ ‖f v‖ + ‖f u - f v‖ := norm_add_le _ _
    linarith
  have hint_norm : IntervalIntegrable (fun v ↦ ‖f v‖) volume (-a) a :=
    hf.norm.intervalIntegrable_of_Icc hle
  have hint_rhs : IntervalIntegrable (fun v ↦ ‖f v‖ + ∫ t in (-a)..a, ‖f' t‖) volume (-a) a :=
    hint_norm.add intervalIntegrable_const
  have havg : (2 * a) * ‖f u‖ ≤ (∫ v in (-a)..a, ‖f v‖) + (2 * a) * ∫ t in (-a)..a, ‖f' t‖ := by
    have hm := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint_rhs hpt
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add hint_norm intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, show a - -a = 2 * a by ring] at hm
    exact hm
  have hcs1 : ∫ v in (-a)..a, ‖f v‖ ≤
      Real.sqrt (2 * a) * Real.sqrt (∫ t in (-a)..a, ‖f t‖ ^ 2) := by
    have hsq := sq_integral_le_sub_mul_integral_sq hle hf.norm
    rw [show a - -a = 2 * a by ring] at hsq
    have hnn_int : 0 ≤ ∫ v in (-a)..a, ‖f v‖ :=
      intervalIntegral.integral_nonneg hle fun _ _ ↦ norm_nonneg _
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * a)]
    exact (Real.le_sqrt hnn_int (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hle fun _ _ ↦ sq_nonneg _))).mpr hsq
  have hcs2 : ∫ t in (-a)..a, ‖f' t‖ ≤
      Real.sqrt (2 * a) * Real.sqrt (∫ t in (-a)..a, ‖f' t‖ ^ 2) := by
    have hsq := sq_integral_le_sub_mul_integral_sq hle hf'.norm
    rw [show a - -a = 2 * a by ring] at hsq
    have hnn_int : 0 ≤ ∫ t in (-a)..a, ‖f' t‖ :=
      intervalIntegral.integral_nonneg hle fun _ _ ↦ norm_nonneg _
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * a)]
    exact (Real.le_sqrt hnn_int (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hle fun _ _ ↦ sq_nonneg _))).mpr hsq
  have h2a_pos : 0 < 2 * a := by positivity
  have hstep : ‖f u‖ ≤ (∫ v in (-a)..a, ‖f v‖) / (2 * a) + ∫ t in (-a)..a, ‖f' t‖ := by
    have := div_le_div_of_nonneg_right havg h2a_pos.le
    rw [mul_div_cancel_left₀ _ h2a_pos.ne', add_div, mul_div_cancel_left₀ _ h2a_pos.ne'] at this
    exact this
  have hdiv_sqrt : Real.sqrt (2 * a) / (2 * a) = (2 * a) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg h2a_pos.le]
    have hsq : (2 * a) ^ (1 / 2 : ℝ) * (2 * a) ^ (1 / 2 : ℝ) = 2 * a := by
      rw [← Real.rpow_add h2a_pos]; norm_num
    have hne : (2 * a) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h2a_pos _).ne'
    field_simp [h2a_pos.ne', hne]; linarith
  calc ‖f u‖
      ≤ (∫ v in (-a)..a, ‖f v‖) / (2 * a) + ∫ t in (-a)..a, ‖f' t‖ := hstep
    _ ≤ (Real.sqrt (2 * a) * Real.sqrt (∫ t in (-a)..a, ‖f t‖ ^ 2)) / (2 * a) +
        Real.sqrt (2 * a) * Real.sqrt (∫ t in (-a)..a, ‖f' t‖ ^ 2) :=
        add_le_add (div_le_div_of_nonneg_right hcs1 h2a_pos.le) hcs2
    _ = (2 * a) ^ (-(1 / 2 : ℝ)) * Real.sqrt (∫ t in (-a)..a, ‖f t‖ ^ 2) +
        Real.sqrt (2 * a) * Real.sqrt (∫ t in (-a)..a, ‖f' t‖ ^ 2) := by
        rw [mul_div_right_comm, hdiv_sqrt]

/-! ### 2. Lipschitz $L^2$-to-$L^\infty$ Interpolation on $[-a, a]$ -/

/-- **Lipschitz $L^2$-to-$L^\infty$ interpolation on $[-a, a]$**:
if $f : \mathbb{R} \to \mathbb{C}$ is $L$-Lipschitz on $[-a, a]$ ($a > 0$, $L > 0$), then for
every $u \in [-a, a]$,
$$\|f(u)\| \le \max\!\Bigl(2 a^{-1/2} I^{1/2},\; 2 L^{1/3} I^{1/3}\Bigr)$$
where $I := \int_{-a}^a \|f(t)\|^2\,dt$. -/
theorem norm_le_of_lipschitz_integral_sq {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc (-a) a))
    (hlip : ∀ u ∈ Set.Icc (-a) a, ∀ v ∈ Set.Icc (-a) a, ‖f u - f v‖ ≤ L * |u - v|)
    {u : ℝ} (hu : u ∈ Set.Icc (-a) a) :
    ‖f u‖ ≤ max (2 * (∫ t in (-a)..a, ‖f t‖ ^ 2) ^ (1 / 2 : ℝ) / Real.sqrt a)
      (2 * L ^ (1 / 3 : ℝ) * (∫ t in (-a)..a, ‖f t‖ ^ 2) ^ (1 / 3 : ℝ)) := by
  set I : ℝ := ∫ t in (-a)..a, ‖f t‖ ^ 2
  have hle : -a ≤ a := by linarith
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hle fun _ _ ↦ sq_nonneg _
  set M : ℝ := ‖f u‖
  by_cases hM : M = 0
  · rw [hM]
    exact le_max_of_le_left (by positivity)
  have hM_pos : 0 < M := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hM)
  set r : ℝ := min a (M / (2 * L))
  have hr_pos : 0 < r := lt_min ha (by positivity)
  have hr_le_a : r ≤ a := min_le_left _ _
  have hr_le_lip : r ≤ M / (2 * L) := min_le_right _ _
  have hsub_int : (M / 2) ^ 2 * r ≤ I := by
    have hpt : ∀ v ∈ Set.Icc (-a) a, |v - u| ≤ r → M / 2 ≤ ‖f v‖ := by
      intro v hv hdist
      have h1 : ‖f u - f v‖ ≤ L * r := by
        calc ‖f u - f v‖ ≤ L * |u - v| := hlip u hu v hv
          _ = L * |v - u| := by rw [abs_sub_comm]
          _ ≤ L * r := mul_le_mul_of_nonneg_left hdist hL.le
      have h2 : L * r ≤ M / 2 := by
        calc L * r ≤ L * (M / (2 * L)) := mul_le_mul_of_nonneg_left hr_le_lip hL.le
          _ = M / 2 := by field_simp [hL.ne']
      have htri : M ≤ ‖f v‖ + ‖f u - f v‖ := by
        calc M = ‖f v + (f u - f v)‖ := by dsimp only [M]; abel_nf
          _ ≤ ‖f v‖ + ‖f u - f v‖ := norm_add_le _ _
      linarith
    have hmono : ∀ p q : ℝ, -a ≤ p → p ≤ q → q ≤ a →
        (∀ v ∈ Set.Icc p q, |v - u| ≤ r) → (M / 2) ^ 2 * (q - p) ≤ I := by
      intro p q hp hpq hqa hdist
      have hpI : p ∈ Set.Icc (-a) a := ⟨hp, hpq.trans hqa⟩
      have hqI : q ∈ Set.Icc (-a) a := ⟨hp.trans hpq, hqa⟩
      have hint1 : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume (-a) p :=
        ((hf.norm.pow 2).mono (Set.uIcc_subset_Icc ⟨le_rfl, hle⟩ hpI)).intervalIntegrable
      have hint2 : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume p q :=
        ((hf.norm.pow 2).mono (Set.uIcc_subset_Icc hpI hqI)).intervalIntegrable
      have hint3 : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume q a :=
        ((hf.norm.pow 2).mono (Set.uIcc_subset_Icc hqI ⟨hle, le_rfl⟩)).intervalIntegrable
      have hsplit : I = (∫ t in (-a)..p, ‖f t‖ ^ 2) + (∫ t in p..q, ‖f t‖ ^ 2) +
          (∫ t in q..a, ‖f t‖ ^ 2) := by
        dsimp only [I]
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
          ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hnn1 : 0 ≤ ∫ t in (-a)..p, ‖f t‖ ^ 2 :=
        intervalIntegral.integral_nonneg hp fun _ _ ↦ sq_nonneg _
      have hnn3 : 0 ≤ ∫ t in q..a, ‖f t‖ ^ 2 :=
        intervalIntegral.integral_nonneg hqa fun _ _ ↦ sq_nonneg _
      have hmid : (M / 2) ^ 2 * (q - p) ≤ ∫ t in p..q, ‖f t‖ ^ 2 := by
        have hm := intervalIntegral.integral_mono_on hpq intervalIntegrable_const hint2 fun v hv ↦
          pow_le_pow_left₀ (by positivity)
            (hpt v ⟨hp.trans hv.1, hv.2.trans hqa⟩ (hdist v hv)) 2
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        linarith
      linarith
    by_cases hu0 : u ≤ 0
    · have h := hmono u (u + r) hu.1 (by linarith) (by linarith) fun v hv ↦ by
        rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.2]
      simpa [add_sub_cancel_left] using h
    · push Not at hu0
      have h := hmono (u - r) u (by linarith) (by linarith) hu.2 fun v hv ↦ by
        rw [abs_of_nonpos (by linarith [hv.2])]; linarith [hv.1]
      simpa [sub_sub_cancel] using h
  by_cases hcase : a ≤ M / (2 * L)
  · have hr_eq : r = a := min_eq_left hcase
    rw [hr_eq] at hsub_int
    refine le_max_of_le_left ?_
    have h1 : M ^ 2 ≤ 4 * I / a := by rw [le_div_iff₀ ha]; linarith
    have h2 : M ≤ Real.sqrt (4 * I / a) := (Real.le_sqrt hM_pos.le (by positivity)).mpr h1
    have h3 : Real.sqrt (4 * I / a) = 2 * I ^ (1 / 2 : ℝ) / Real.sqrt a := by
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), hsqrt4, Real.sqrt_eq_rpow]
    linarith
  · push Not at hcase
    have hr_eq : r = M / (2 * L) := min_eq_right hcase.le
    rw [hr_eq] at hsub_int
    refine le_max_of_le_right ?_
    have hcube : M ^ 3 ≤ 8 * L * I := by
      have hmul : (M / 2) ^ 2 * (M / (2 * L)) * (8 * L) ≤ I * (8 * L) :=
        mul_le_mul_of_nonneg_right hsub_int (by positivity)
      have heq : (M / 2) ^ 2 * (M / (2 * L)) * (8 * L) = M ^ 3 := by
        field_simp [hL.ne']; ring
      linarith
    have hpow : (M ^ 3) ^ (1 / 3 : ℝ) ≤ (8 * L * I) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hcube (by norm_num)
    have hlhs : (M ^ 3) ^ (1 / 3 : ℝ) = M := by
      rw [← Real.rpow_natCast M 3, ← Real.rpow_mul hM_pos.le]; norm_num
    have hrhs : (8 * L * I) ^ (1 / 3 : ℝ) = 2 * L ^ (1 / 3 : ℝ) * I ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by positivity) hI_nn, Real.mul_rpow (by norm_num) hL.le]
      have h8 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
        have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
        rw [this, ← Real.rpow_mul zero_le_two]; norm_num
      rw [h8]
    linarith

/-! ### 3. Triangular-Hat Mean-Square Inequality for Dirichlet Polynomials -/

private lemma integral_hat_mul_cos {H ω : ℝ} (hH : 0 < H) (hω : ω ≠ 0) :
    (∫ s in (-H)..H, (1 - |s| / H) * Real.cos (ω * s)) =
      2 * (1 - Real.cos (ω * H)) / (H * ω ^ 2) := by
  have hint_l : IntervalIntegrable (fun s : ℝ ↦ (1 - |s| / H) * Real.cos (ω * s)) volume (-H) 0 :=
    (by fun_prop : Continuous fun s : ℝ ↦ (1 - |s| / H) * Real.cos (ω * s)).intervalIntegrable _ _
  have hint_r : IntervalIntegrable (fun s : ℝ ↦ (1 - |s| / H) * Real.cos (ω * s)) volume 0 H :=
    (by fun_prop : Continuous fun s : ℝ ↦ (1 - |s| / H) * Real.cos (ω * s)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r]
  have hright : (∫ s in (0 : ℝ)..H, (1 - |s| / H) * Real.cos (ω * s)) =
      (1 - Real.cos (ω * H)) / (H * ω ^ 2) := by
    have hcongr : (∫ s in (0 : ℝ)..H, (1 - |s| / H) * Real.cos (ω * s)) =
        ∫ s in (0 : ℝ)..H, (1 - s / H) * Real.cos (ω * s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hH.le] at hs; rw [abs_of_nonneg hs.1]
    rw [hcongr]
    let F : ℝ → ℝ := fun s ↦ (1 - s / H) * Real.sin (ω * s) / ω -
      Real.cos (ω * s) / (H * ω ^ 2)
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) H, HasDerivAt F ((1 - s / H) * Real.cos (ω * s)) s := by
      intro s _
      have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x / H) (-(1 / H)) s := by
        simpa [Pi.sub_def] using
          (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id s).div_const H)
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x)) (Real.cos (ω * s) * ω) s := by
        have := (Real.hasDerivAt_sin (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)
        simpa [Function.comp_def, mul_comm] using this
      have hd3 : HasDerivAt (fun x : ℝ ↦ Real.cos (ω * x)) (-(Real.sin (ω * s) * ω)) s := by
        have := (Real.hasDerivAt_cos (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)
        simpa [Function.comp_def, mul_comm] using this
      refine (((hd1.mul hd2).div_const ω).sub (hd3.div_const (H * ω ^ 2))).congr_deriv ?_
      field_simp [hH.ne', hω]; ring
    have hcF : Continuous fun s : ℝ ↦ (1 - s / H) * Real.cos (ω * s) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcF.intervalIntegrable _ _)]
    dsimp only [F]
    simp only [zero_div, sub_zero, mul_zero, Real.sin_zero, Real.cos_zero]
    rw [div_self hH.ne', sub_self, zero_mul, zero_div, zero_sub]
    ring
  have hleft : (∫ s in (-H)..(0 : ℝ), (1 - |s| / H) * Real.cos (ω * s)) =
      (1 - Real.cos (ω * H)) / (H * ω ^ 2) := by
    have hsub := intervalIntegral.integral_comp_neg
      (f := fun s : ℝ ↦ (1 - |s| / H) * Real.cos (ω * s)) (a := 0) (b := H)
    simp only [neg_zero, abs_neg, mul_neg, Real.cos_neg] at hsub
    rw [← hsub, hright]
  rw [hleft, hright]; ring

private lemma integral_hat_const {H : ℝ} (hH : 0 < H) :
    (∫ s in (-H)..H, (1 - |s| / H)) = H := by
  have hint_l : IntervalIntegrable (fun s : ℝ ↦ 1 - |s| / H) volume (-H) 0 :=
    (by fun_prop : Continuous fun s : ℝ ↦ 1 - |s| / H).intervalIntegrable _ _
  have hint_r : IntervalIntegrable (fun s : ℝ ↦ 1 - |s| / H) volume 0 H :=
    (by fun_prop : Continuous fun s : ℝ ↦ 1 - |s| / H).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r]
  have hr : (∫ s in (0 : ℝ)..H, (1 - |s| / H)) = H / 2 := by
    have hc : (∫ s in (0 : ℝ)..H, (1 - |s| / H)) = ∫ s in (0 : ℝ)..H, (1 - s / H) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hH.le] at hs; rw [abs_of_nonneg hs.1]
    rw [hc]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) H,
        HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / (2 * H)) (1 - s / H) s := by
      intro s _
      refine ((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const (2 * H))).congr_deriv ?_
      field_simp [hH.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ ↦ 1 - s / H).intervalIntegrable _ _)]
    field_simp [hH.ne']; ring
  have hl : (∫ s in (-H)..(0 : ℝ), (1 - |s| / H)) = H / 2 := by
    have hsub := intervalIntegral.integral_comp_neg
      (f := fun s : ℝ ↦ 1 - |s| / H) (a := 0) (b := H)
    simp only [neg_zero, abs_neg] at hsub
    rw [← hsub, hr]
  linarith

/-- Sharp upper bound on the Fourier transform of the triangular hat weight centered at $c$ with
half-width $H > 0$:
$$\Bigl\|\int_{c - H}^{c + H} \Bigl(1 - \frac{|t - c|}{H}\Bigr) e^{i \omega t}\,dt\Bigr\|
  \le \begin{cases} H & \text{if } \omega = 0, \\
    \min\!\bigl(H,\; 4 / (H \omega^2)\bigr) & \text{if } \omega \ne 0. \end{cases}$$ -/
theorem norm_integral_hat_mul_exp_le {c H ω : ℝ} (hH : 0 < H) :
    ‖∫ t in (c - H)..(c + H),
        (((1 - |t - c| / H : ℝ) : ℂ) * Complex.exp (((ω * t : ℝ) : ℂ) * I))‖ ≤
      if ω = 0 then H else min H (4 / (H * ω ^ 2)) := by
  have hshift : (∫ t in (c - H)..(c + H),
        (((1 - |t - c| / H : ℝ) : ℂ) * Complex.exp (((ω * t : ℝ) : ℂ) * I))) =
      Complex.exp (((ω * c : ℝ) : ℂ) * I) *
        ∫ s in (-H)..H, (((1 - |s| / H : ℝ) : ℂ) * Complex.exp (((ω * s : ℝ) : ℂ) * I)) := by
    have h1 := intervalIntegral.integral_comp_add_right
      (f := fun t : ℝ ↦ (((1 - |t - c| / H : ℝ) : ℂ) * Complex.exp (((ω * t : ℝ) : ℂ) * I)))
      c (a := -H) (b := H)
    rw [show -H + c = c - H by ring, show H + c = c + H by ring] at h1
    rw [← h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [add_sub_cancel_right]
    have hexp : Complex.exp (((ω * (s + c) : ℝ) : ℂ) * I) =
        Complex.exp (((ω * c : ℝ) : ℂ) * I) * Complex.exp (((ω * s : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  rw [hshift, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hle_H : ‖∫ s in (-H)..H,
      (((1 - |s| / H : ℝ) : ℂ) * Complex.exp (((ω * s : ℝ) : ℂ) * I))‖ ≤ H := by
    calc ‖∫ s in (-H)..H, (((1 - |s| / H : ℝ) : ℂ) * Complex.exp (((ω * s : ℝ) : ℂ) * I))‖
        ≤ ∫ s in (-H)..H, ‖(((1 - |s| / H : ℝ) : ℂ) * Complex.exp (((ω * s : ℝ) : ℂ) * I))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ = ∫ s in (-H)..H, (1 - |s| / H) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le (by linarith)] at hs
          have hw_nn : 0 ≤ 1 - |s| / H := by
            have : |s| ≤ H := abs_le.mpr hs
            have : |s| / H ≤ 1 := (div_le_one hH).mpr this
            linarith
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nn,
            Complex.norm_exp_ofReal_mul_I, mul_one]
      _ = H := integral_hat_const hH
  by_cases hω : ω = 0
  · subst hω; simpa only [↓reduceIte] using hle_H
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hω hc).elim]
    refine le_min hle_H ?_
    have hsplit : (∫ s in (-H)..H,
          (((1 - |s| / H : ℝ) : ℂ) * Complex.exp (((ω * s : ℝ) : ℂ) * I))) =
        (((∫ s in (-H)..H, (1 - |s| / H) * Real.cos (ω * s) : ℝ) : ℂ)) := by
      have hdecomp : ∀ s : ℝ,
          (((1 - |s| / H : ℝ) : ℂ) * Complex.exp (((ω * s : ℝ) : ℂ) * I)) =
          (((1 - |s| / H) * Real.cos (ω * s) : ℝ) : ℂ) +
          ((((1 - |s| / H) * Real.sin (ω * s) : ℝ) : ℂ) * I) := by
        intro s
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
      simp_rw [hdecomp]
      have hc_int : IntervalIntegrable
          (fun s : ℝ ↦ (((1 - |s| / H) * Real.cos (ω * s) : ℝ) : ℂ)) volume (-H) H :=
        (by fun_prop : Continuous fun s : ℝ ↦
          (((1 - |s| / H) * Real.cos (ω * s) : ℝ) : ℂ)).intervalIntegrable _ _
      have hs_int : IntervalIntegrable
          (fun s : ℝ ↦ ((((1 - |s| / H) * Real.sin (ω * s) : ℝ) : ℂ) * I)) volume (-H) H :=
        (by fun_prop : Continuous fun s : ℝ ↦
          ((((1 - |s| / H) * Real.sin (ω * s) : ℝ) : ℂ) * I)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hc_int hs_int, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
      have hodd : (∫ s in (-H)..H, (1 - |s| / H) * Real.sin (ω * s)) = 0 := by
        have hneg := intervalIntegral.integral_comp_neg
          (f := fun s : ℝ ↦ (1 - |s| / H) * Real.sin (ω * s)) (a := -H) (b := H)
        simp only [neg_neg, abs_neg, mul_neg, Real.sin_neg] at hneg
        rw [intervalIntegral.integral_neg] at hneg
        linarith
      rw [hodd, Complex.ofReal_zero, zero_mul, add_zero]
    rw [hsplit, Complex.norm_real, Real.norm_eq_abs, integral_hat_mul_cos hH hω]
    have h1 : 0 ≤ 1 - Real.cos (ω * H) := by linarith [Real.cos_le_one (ω * H)]
    have h2 : 1 - Real.cos (ω * H) ≤ 2 := by linarith [Real.neg_one_le_cos (ω * H)]
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma intervalIntegrable_sum_finset_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum_finset_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_sum_finset_c s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

lemma continuous_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Sharp triangular-hat mean-square bound for Dirichlet polynomials on $[U - 1, 2 U + 1]$**:
for $U \ge 2$, $N \ge 1$, and coefficients $a : \mathbb{N} \to \mathbb{C}$,
$$\frac{1}{U} \int_{U - 1}^{2 U + 1} \Bigl\|\sum_{n = 1}^N a_n n^{-i t}\Bigr\|^2 dt
  \le 4 \sum_{n = 1}^N \|a_n\|^2
    + \sum_{\substack{1 \le n, m \le N \\ n \ne m}}
        \|a_n\| \|a_m\| \min\!\Bigl(4,\; \frac{4}{U^2 (\log(n / m))^2}\Bigr).$$ -/
theorem avg_integral_dirichlet_poly_sq_le {U : ℝ} (hU : 2 ≤ U) (N : ℕ) (a : ℕ → ℂ) :
    U⁻¹ * ∫ t in (U - 1)..(2 * U + 1),
        ‖∑ n ∈ Finset.Icc 1 N, a n * ((n : ℂ) ^ (-((t : ℂ) * I)))‖ ^ 2 ≤
      4 * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) +
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          if n = m then (0 : ℝ) else
            ‖a n‖ * ‖a m‖ * min 4 (4 / (U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2)) := by
  have hU_pos : 0 < U := by linarith
  set c : ℝ := 3 * U / 2
  set H : ℝ := 2 * U
  have hH_pos : 0 < H := by positivity
  let S : Finset ℕ := Finset.Icc 1 N
  let P : ℝ → ℂ := fun t ↦ ∑ n ∈ S, a n * ((n : ℂ) ^ (-((t : ℂ) * I)))
  have hP_cont : Continuous P := by
    refine continuous_finset_sum_c S _ fun n hn ↦ ?_
    have hn_pos : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by
      have := (Finset.mem_Icc.mp hn).1; omega)).ne'
    have hfun : (fun t : ℝ ↦ a n * ((n : ℂ) ^ (-((t : ℂ) * I)))) =
        fun t : ℝ ↦ a n * Complex.exp (Complex.log (n : ℂ) * -((t : ℂ) * I)) := by
      ext t; rw [Complex.cpow_def_of_ne_zero hn_pos]
    rw [hfun]; fun_prop
  have hw_ge : ∀ t ∈ Set.Icc (U - 1) (2 * U + 1), (1 / 2 : ℝ) ≤ 1 - |t - c| / H := by
    intro t ht
    have habs : |t - c| ≤ U := abs_le.mpr (by dsimp only [c]; constructor <;> linarith [ht.1, ht.2])
    have hdiv : |t - c| / H ≤ 1 / 2 := (div_le_iff₀ hH_pos).mpr (by dsimp only [H]; linarith)
    linarith
  have hw_nn : ∀ t ∈ Set.Icc (c - H) (c + H), (0 : ℝ) ≤ 1 - |t - c| / H := by
    intro t ht
    have hdiv : |t - c| / H ≤ 1 :=
      (div_le_one hH_pos).mpr (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    linarith
  have hstep1 : (∫ t in (U - 1)..(2 * U + 1), ‖P t‖ ^ 2) ≤
      2 * ∫ t in (c - H)..(c + H), (1 - |t - c| / H) * ‖P t‖ ^ 2 := by
    have hsub1 : c - H ≤ U - 1 := by dsimp only [c, H]; linarith
    have hsub2 : U - 1 ≤ 2 * U + 1 := by linarith
    have hsub3 : 2 * U + 1 ≤ c + H := by dsimp only [c, H]; linarith
    have hint_w : ∀ p q : ℝ,
        IntervalIntegrable (fun t ↦ (1 - |t - c| / H) * ‖P t‖ ^ 2) volume p q := fun p q ↦
      (by fun_prop : Continuous fun t : ℝ ↦ (1 - |t - c| / H) * ‖P t‖ ^ 2).intervalIntegrable p q
    have hsplit : (∫ t in (c - H)..(c + H), (1 - |t - c| / H) * ‖P t‖ ^ 2) =
        (∫ t in (c - H)..(U - 1), (1 - |t - c| / H) * ‖P t‖ ^ 2) +
        (∫ t in (U - 1)..(2 * U + 1), (1 - |t - c| / H) * ‖P t‖ ^ 2) +
        (∫ t in (2 * U + 1)..(c + H), (1 - |t - c| / H) * ‖P t‖ ^ 2) := by
      have h12 := intervalIntegral.integral_add_adjacent_intervals
        (hint_w (c - H) (U - 1)) (hint_w (U - 1) (2 * U + 1))
      have h123 := intervalIntegral.integral_add_adjacent_intervals
        (hint_w (c - H) (2 * U + 1)) (hint_w (2 * U + 1) (c + H))
      linarith
    have hnn_l : 0 ≤ ∫ t in (c - H)..(U - 1), (1 - |t - c| / H) * ‖P t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hsub1 fun t ht ↦
        mul_nonneg (hw_nn t ⟨ht.1, ht.2.trans (hsub2.trans hsub3)⟩) (sq_nonneg _)
    have hnn_r : 0 ≤ ∫ t in (2 * U + 1)..(c + H), (1 - |t - c| / H) * ‖P t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hsub3 fun t ht ↦
        mul_nonneg (hw_nn t ⟨(hsub1.trans hsub2).trans ht.1, ht.2⟩) (sq_nonneg _)
    have hmid : (1 / 2 : ℝ) * (∫ t in (U - 1)..(2 * U + 1), ‖P t‖ ^ 2) ≤
        ∫ t in (U - 1)..(2 * U + 1), (1 - |t - c| / H) * ‖P t‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hsub2
        ((by fun_prop : Continuous fun t : ℝ ↦ (1 / 2 : ℝ) * ‖P t‖ ^ 2).intervalIntegrable _ _)
        (hint_w _ _) fun t ht ↦ mul_le_mul_of_nonneg_right (hw_ge t ht) (sq_nonneg _)
    linarith
  have hnorm_sq : ∀ t : ℝ, ((‖P t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ S, ∑ m ∈ S,
        (a n * starRingEnd ℂ (a m)) *
          Complex.exp (((Real.log ((m : ℝ) / (n : ℝ)) * t : ℝ) : ℂ) * I) := by
    intro t
    have hconj_id : ((‖P t‖ ^ 2 : ℝ) : ℂ) = P t * starRingEnd ℂ (P t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hconj_id, show P t * starRingEnd ℂ (P t) =
        ∑ n ∈ S, ∑ m ∈ S, (a n * ((n : ℂ) ^ (-((t : ℂ) * I)))) *
          starRingEnd ℂ (a m * ((m : ℂ) ^ (-((t : ℂ) * I)))) by
      dsimp only [P]; rw [map_sum, Finset.sum_mul_sum]]
    refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
    have hcpow_eq : ∀ k : ℕ, (0 : ℝ) < k →
        ((k : ℂ) ^ (-((t : ℂ) * I))) = Complex.exp (-(((t * Real.log k : ℝ) : ℂ) * I)) := by
      intro k hk
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hk.ne'), ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hk.le]
      congr 1; push_cast; ring
    rw [hcpow_eq n hn_pos, hcpow_eq m hm_pos, map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-(((t * Real.log m : ℝ) : ℂ) * I)) =
        (((t * Real.log m : ℝ) : ℂ) * I) := by
      rw [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj]
    have hmul_exp : Complex.exp (-(((t * Real.log n : ℝ) : ℂ) * I)) *
        Complex.exp (((t * Real.log m : ℝ) : ℂ) * I) =
        Complex.exp (((Real.log ((m : ℝ) / (n : ℝ)) * t : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add, Real.log_div hm_pos.ne' hn_pos.ne']
      congr 1; push_cast; ring
    calc (a n * Complex.exp (-(((t * Real.log n : ℝ) : ℂ) * I))) *
          (starRingEnd ℂ (a m) * Complex.exp (((t * Real.log m : ℝ) : ℂ) * I))
        = (a n * starRingEnd ℂ (a m)) *
          (Complex.exp (-(((t * Real.log n : ℝ) : ℂ) * I)) *
            Complex.exp (((t * Real.log m : ℝ) : ℂ) * I)) := by ring
      _ = (a n * starRingEnd ℂ (a m)) *
          Complex.exp (((Real.log ((m : ℝ) / (n : ℝ)) * t : ℝ) : ℂ) * I) := by rw [hmul_exp]
  have hnn_int : 0 ≤ ∫ t in (c - H)..(c + H), (1 - |t - c| / H) * ‖P t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ mul_nonneg (hw_nn t ht) (sq_nonneg _)
  have hcast : (((∫ t in (c - H)..(c + H), (1 - |t - c| / H) * ‖P t‖ ^ 2 : ℝ) : ℂ)) =
      ∑ n ∈ S, ∑ m ∈ S, (a n * starRingEnd ℂ (a m)) *
        ∫ t in (c - H)..(c + H), (((1 - |t - c| / H : ℝ) : ℂ) *
          Complex.exp (((Real.log ((m : ℝ) / (n : ℝ)) * t : ℝ) : ℂ) * I)) := by
    rw [← intervalIntegral.integral_ofReal]
    have hcongr : (∫ t in (c - H)..(c + H), (((1 - |t - c| / H) * ‖P t‖ ^ 2 : ℝ) : ℂ)) =
        ∫ t in (c - H)..(c + H), ∑ n ∈ S, ∑ m ∈ S,
          (a n * starRingEnd ℂ (a m)) * ((((1 - |t - c| / H : ℝ) : ℂ) *
            Complex.exp (((Real.log ((m : ℝ) / (n : ℝ)) * t : ℝ) : ℂ) * I))) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Complex.ofReal_mul, hnorm_sq t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hcongr]
    have hint_pair : ∀ n ∈ S, ∀ m ∈ S, IntervalIntegrable (fun t : ℝ ↦
        (a n * starRingEnd ℂ (a m)) * ((((1 - |t - c| / H : ℝ) : ℂ) *
          Complex.exp (((Real.log ((m : ℝ) / (n : ℝ)) * t : ℝ) : ℂ) * I))))
        volume (c - H) (c + H) := fun n _ m _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦ (a n * starRingEnd ℂ (a m)) *
        ((((1 - |t - c| / H : ℝ) : ℂ) *
          Complex.exp (((Real.log ((m : ℝ) / (n : ℝ)) * t : ℝ) : ℂ) * I)))).intervalIntegrable _ _
    rw [intervalIntegral_sum_finset_c S _ (fun n hn ↦
      intervalIntegrable_sum_finset_c S _ fun m hm ↦ hint_pair n hn m hm)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [intervalIntegral_sum_finset_c S _ fun m hm ↦ hint_pair n hn m hm]
    exact Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_const_mul _ _
  have hstep2 : (∫ t in (c - H)..(c + H), (1 - |t - c| / H) * ‖P t‖ ^ 2) ≤
      H * (∑ n ∈ S, ‖a n‖ ^ 2) +
        ∑ n ∈ S, ∑ m ∈ S, if n = m then (0 : ℝ) else
          ‖a n‖ * ‖a m‖ * min H (4 / (H * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2)) := by
    have hnorm_le : (∫ t in (c - H)..(c + H), (1 - |t - c| / H) * ‖P t‖ ^ 2) ≤
        ∑ n ∈ S, ∑ m ∈ S, ‖a n‖ * ‖a m‖ *
          (if n = m then H else min H (4 / (H * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2))) := by
      calc (∫ t in (c - H)..(c + H), (1 - |t - c| / H) * ‖P t‖ ^ 2)
          = ‖(((∫ t in (c - H)..(c + H), (1 - |t - c| / H) * ‖P t‖ ^ 2 : ℝ) : ℂ))‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn_int]
        _ ≤ ∑ n ∈ S, ∑ m ∈ S, ‖(a n * starRingEnd ℂ (a m)) *
              ∫ t in (c - H)..(c + H), (((1 - |t - c| / H : ℝ) : ℂ) *
                Complex.exp (((Real.log ((m : ℝ) / (n : ℝ)) * t : ℝ) : ℂ) * I))‖ := by
              rw [hcast]
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
        _ ≤ ∑ n ∈ S, ∑ m ∈ S, ‖a n‖ * ‖a m‖ *
              (if n = m then H else min H (4 / (H * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2))) := by
              refine Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun m hm ↦ ?_
              rw [norm_mul, norm_mul, Complex.norm_conj]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hhat := norm_integral_hat_mul_exp_le (c := c)
                (ω := Real.log ((m : ℝ) / (n : ℝ))) hH_pos
              have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
              have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
              by_cases hnm : n = m
              · subst hnm
                have hlog0 : Real.log ((n : ℝ) / (n : ℝ)) = 0 := by
                  rw [div_self hn_pos.ne', Real.log_one]
                simpa [hlog0] using hhat
              · have hlog_ne : Real.log ((m : ℝ) / (n : ℝ)) ≠ 0 := by
                  intro h0
                  have hdiv_pos : 0 < (m : ℝ) / (n : ℝ) := div_pos hm_pos hn_pos
                  have hdiv1 : (m : ℝ) / (n : ℝ) = 1 :=
                    ((Real.log_eq_zero.mp h0).resolve_left hdiv_pos.ne').resolve_right
                      (by linarith)
                  have heq : (m : ℝ) = (n : ℝ) := (div_eq_one_iff_eq hn_pos.ne').mp hdiv1
                  exact hnm (by exact_mod_cast heq.symm)
                rw [ite_eq_right_iff.mpr fun hc ↦ (hlog_ne hc).elim] at hhat
                rw [ite_eq_right_iff.mpr fun hc ↦ (hnm hc).elim]
                have hsq_eq : (Real.log ((m : ℝ) / (n : ℝ))) ^ 2 =
                    (Real.log ((n : ℝ) / (m : ℝ))) ^ 2 := by
                  rw [Real.log_div hm_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hm_pos.ne']; ring
                rwa [hsq_eq] at hhat
    refine hnorm_le.trans_eq ?_
    have hsplit_sum : ∀ n ∈ S, (∑ m ∈ S, ‖a n‖ * ‖a m‖ *
          (if n = m then H else min H (4 / (H * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2)))) =
        H * ‖a n‖ ^ 2 + ∑ m ∈ S, if n = m then (0 : ℝ) else
          ‖a n‖ * ‖a m‖ * min H (4 / (H * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2)) := by
      intro n hn
      have hterm : ∀ m ∈ S, ‖a n‖ * ‖a m‖ *
            (if n = m then H else min H (4 / (H * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2))) =
          (if n = m then H * ‖a n‖ ^ 2 else 0) +
          (if n = m then (0 : ℝ) else
            ‖a n‖ * ‖a m‖ * min H (4 / (H * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2))) := by
        intro m _
        by_cases hnm : n = m
        · subst hnm; simp; ring
        · simp only [hnm, ↓reduceIte, zero_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        Finset.sum_ite_eq S n (fun _ ↦ H * ‖a n‖ ^ 2), ite_eq_left_iff.mpr fun hc ↦ (hc hn).elim]
    rw [Finset.sum_congr rfl hsplit_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcomb : U⁻¹ * ∫ t in (U - 1)..(2 * U + 1), ‖P t‖ ^ 2 ≤
      U⁻¹ * (2 * (H * (∑ n ∈ S, ‖a n‖ ^ 2) +
        ∑ n ∈ S, ∑ m ∈ S, if n = m then (0 : ℝ) else
          ‖a n‖ * ‖a m‖ * min H (4 / (H * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2)))) :=
    mul_le_mul_of_nonneg_left (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 zero_le_two))
      (inv_nonneg.mpr hU_pos.le)
  have h1 : U⁻¹ * (2 * (H * ∑ n ∈ S, ‖a n‖ ^ 2)) = 4 * ∑ n ∈ S, ‖a n‖ ^ 2 := by
    dsimp only [H]; field_simp [hU_pos.ne']; ring
  have h2 : U⁻¹ * (2 * ∑ n ∈ S, ∑ m ∈ S, if n = m then (0 : ℝ) else
        ‖a n‖ * ‖a m‖ * min H (4 / (H * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2))) =
      ∑ n ∈ S, ∑ m ∈ S, if n = m then (0 : ℝ) else
        ‖a n‖ * ‖a m‖ * min 4 (4 / (U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2)) := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hnm : n = m
    · simp [hnm]
    · simp only [hnm, ↓reduceIte]
      have hc_nn : 0 ≤ U⁻¹ * 2 := by positivity
      rw [mul_left_comm, mul_min_of_nonneg _ _ hc_nn]
      congr 1
      have hmin1 : U⁻¹ * 2 * H = 4 := by dsimp only [H]; field_simp [hU_pos.ne']; ring
      have hmin2 : U⁻¹ * 2 * (4 / (H * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2)) =
          4 / (U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2) := by
        dsimp only [H]
        by_cases hlog : Real.log ((n : ℝ) / (m : ℝ)) = 0
        · simp [hlog]
        · field_simp [hU_pos.ne', hlog]
      rw [hmin1, hmin2]
  calc U⁻¹ * ∫ t in (U - 1)..(2 * U + 1), ‖P t‖ ^ 2
      ≤ U⁻¹ * (2 * (H * (∑ n ∈ S, ‖a n‖ ^ 2))) +
        U⁻¹ * (2 * ∑ n ∈ S, ∑ m ∈ S, if n = m then (0 : ℝ) else
          ‖a n‖ * ‖a m‖ * min H (4 / (H * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2))) := by linarith
    _ = 4 * (∑ n ∈ S, ‖a n‖ ^ 2) +
        ∑ n ∈ S, ∑ m ∈ S, if n = m then (0 : ℝ) else
          ‖a n‖ * ‖a m‖ * min 4 (4 / (U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2)) := by
        rw [h1, h2]

/-! ### 4. Harmonic and Off-Diagonal Sum Estimates -/

lemma sum_inv_Icc_le_one_add_log (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (max 1 N) := by
  induction N with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hmax1 : max (1 : ℝ) k = (k : ℝ) := max_eq_right (by exact_mod_cast hk1)
      have hmax2 : max (1 : ℝ) ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
        push_cast; exact max_eq_right (by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1])
      rw [hmax1] at ih; rw [hmax2]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hstep : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
        rw [← Real.log_div (by positivity) hk_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) / ((k : ℝ) + 1) by positivity)
        rw [Real.log_div hk_pos.ne' (by positivity),
          show Real.log (k : ℝ) - Real.log ((k : ℝ) + 1) =
            -(Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) by ring] at h1
        rw [Real.log_div (by positivity) hk_pos.ne']
        have heq : 1 - (k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
          field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
        linarith
      push_cast; linarith

private lemma sum_inv_sq_tail_le (k M : ℕ) :
    (∑ d ∈ Finset.Icc (k + 1) M, (1 : ℝ) / (d : ℝ) ^ 2) ≤ if k = 0 then 2 else 1 / (k : ℝ) := by
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte, zero_add]
    induction M with
    | zero => simp
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; norm_num
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        have hstep : ∀ n : ℕ, 1 ≤ n →
            (∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 2 - 1 / (n : ℝ) := by
          intro n hn
          induction n with
          | zero => omega
          | succ j ihj =>
            by_cases hj : j = 0
            · subst hj; norm_num
            · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
              have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.sum_insert (by simp)]
              have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
              have htele : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤
                  1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
                push_cast
                rw [show (1 : ℝ) / (j : ℝ) - 1 / ((j : ℝ) + 1) =
                    1 / ((j : ℝ) * ((j : ℝ) + 1)) by field_simp [hj_pos.ne']; ring]
                exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
              linarith [ihj hj1]
        have h1 := hstep (m + 1) (Nat.succ_pos m)
        have : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
        linarith
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hk hc).elim]
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have htele : ∀ d ∈ Finset.Icc (k + 1) M,
        (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := by
      intro d hd
      have hd2 : 2 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
      have hd1 : 1 ≤ d - 1 := by omega
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [hcast]
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
        linarith
      rw [show (1 : ℝ) / ((d : ℝ) - 1) - 1 / (d : ℝ) = 1 / (((d : ℝ) - 1) * (d : ℝ)) by
        field_simp [hd_pos.ne', hd1_pos.ne']; ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hsum_tele : ∀ m : ℕ, (∑ d ∈ Finset.Icc (k + 1) m,
        (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ))) ≤ 1 / (k : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ j ih =>
        by_cases hj : j < k
        · have hempty : Finset.Icc (k + 1) (j + 1) = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hempty, Finset.sum_empty]; positivity
        · push Not at hj
          have hIcc : Finset.Icc (k + 1) (j + 1) = insert (j + 1) (Finset.Icc (k + 1) j) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hsum_exact : ∀ r : ℕ, k ≤ r →
              (∑ d ∈ Finset.Icc (k + 1) r, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ))) =
                1 / (k : ℝ) - 1 / (r : ℝ) := by
            intro r hr
            induction r with
            | zero => omega
            | succ t iht =>
              by_cases ht : t < k
              · have htk : t + 1 = k := by omega
                rw [htk, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
              · push Not at ht
                have hIcc' : Finset.Icc (k + 1) (t + 1) =
                    insert (t + 1) (Finset.Icc (k + 1) t) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hIcc', Finset.sum_insert (by simp), iht ht]
                simp only [Nat.add_sub_cancel]; ring
          rw [hsum_exact (j + 1) (by omega)]
          have : (0 : ℝ) ≤ 1 / ((j + 1 : ℕ) : ℝ) := by positivity
          linarith
    exact (Finset.sum_le_sum htele).trans (hsum_tele M)

/-- Bound on the off-diagonal triangular-hat sum for weights $1 / (n m)$:
for $U \ge 2$ and $N \ge 1$,
$$\sum_{\substack{1 \le n, m \le N \\ n \ne m}}
    \frac{1}{n m} \min\!\Bigl(4,\; \frac{4}{U^2 (\log(n / m))^2}\Bigr)
  \le \frac{200 (1 + \log N)^2}{U}.$$ -/
private lemma offdiag_hat_sum_le {U : ℝ} (hU : 2 ≤ U) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
      if n = m then (0 : ℝ) else
        (1 / (n : ℝ)) * (1 / (m : ℝ)) *
          min 4 (4 / (U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2))) ≤
      200 * (1 + Real.log N) ^ 2 / U := by
  have hU_pos : 0 < U := by linarith
  let S : Finset ℕ := Finset.Icc 1 N
  let f : ℕ → ℕ → ℝ := fun n m ↦
    (1 / (n : ℝ)) * (1 / (m : ℝ)) *
      min 4 (4 / (U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2))
  have hf_symm : ∀ n ∈ S, ∀ m ∈ S, f n m = f m n := by
    intro n hn m hm
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
    dsimp only [f]
    have hlog : (Real.log ((n : ℝ) / (m : ℝ))) ^ 2 = (Real.log ((m : ℝ) / (n : ℝ))) ^ 2 := by
      rw [Real.log_div hn_pos.ne' hm_pos.ne', Real.log_div hm_pos.ne' hn_pos.ne']; ring
    rw [hlog]; ring
  -- Split into m < n and n < m (equal by symmetry)
  have hsymm_split : (∑ n ∈ S, ∑ m ∈ S, if n = m then (0 : ℝ) else f n m) =
      2 * ∑ m ∈ S, ∑ n ∈ S, if m < n then f n m else 0 := by
    have h1 : ∀ n ∈ S, ∀ m ∈ S, (if n = m then (0 : ℝ) else f n m) =
        (if m < n then f n m else 0) + (if n < m then f n m else 0) := by
      intro n _ m _
      rcases lt_trichotomy n m with hlt | rfl | hgt
      · simp [hlt.ne, hlt, not_lt.mpr hlt.le]
      · simp
      · simp [hgt.ne', hgt, not_lt.mpr hgt.le]
    have hsum1 : (∑ n ∈ S, ∑ m ∈ S, if n = m then (0 : ℝ) else f n m) =
        (∑ n ∈ S, ∑ m ∈ S, if m < n then f n m else 0) +
        (∑ n ∈ S, ∑ m ∈ S, if n < m then f n m else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m hm ↦ h1 n hn m hm
    rw [hsum1, Finset.sum_comm (s := S) (t := S) (f := fun n m ↦ if m < n then f n m else 0)]
    have h2 : (∑ n ∈ S, ∑ m ∈ S, if n < m then f n m else 0) =
        ∑ m ∈ S, ∑ n ∈ S, if m < n then f n m else 0 := by
      refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ ?_
      by_cases hmn : m < n
      · simp only [hmn, ↓reduceIte, hf_symm m hm n hn]
      · simp only [hmn, ↓reduceIte]
    rw [h2]; ring
  rw [hsymm_split]
  -- Split m < n into far (2 * m <= n) and near (m < n < 2 * m)
  have hsplit_far_near : (∑ m ∈ S, ∑ n ∈ S, if m < n then f n m else 0) =
      (∑ m ∈ S, ∑ n ∈ S, if 2 * m ≤ n then f n m else 0) +
      (∑ m ∈ S, ∑ n ∈ S, if m < n ∧ n < 2 * m then f n m else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    by_cases h1 : m < n
    · by_cases h2 : 2 * m ≤ n
      · simp [h1, h2, not_lt.mpr h2]
      · have hlt : n < 2 * m := lt_of_not_ge h2
        simp [h1, h2, hlt]
    · have h2 : ¬ 2 * m ≤ n := by omega
      simp [h1, h2]
  -- Far sum: log(n/m) >= log 2 >= 1/2, so min <= 16 / U^2
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hmaxN : max (1 : ℝ) N = (N : ℝ) := max_eq_right (by exact_mod_cast hN)
  have hH_le : (∑ n ∈ S, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log N := by
    simpa [S, hmaxN] using sum_inv_Icc_le_one_add_log N
  have hfar : (∑ m ∈ S, ∑ n ∈ S, if 2 * m ≤ n then f n m else 0) ≤
      16 * (1 + Real.log N) ^ 2 / U ^ 2 := by
    have hpt : ∀ m ∈ S, ∀ n ∈ S, (if 2 * m ≤ n then f n m else 0) ≤
        (16 / U ^ 2) * ((1 / (m : ℝ)) * (1 / (n : ℝ))) := by
      intro m hm n hn
      by_cases h2 : 2 * m ≤ n
      · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h2).elim]
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
        have hdiv_ge : (2 : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ hm_pos]; exact_mod_cast h2
        have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) / (m : ℝ)) := by
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
            rw [Real.log_inv] at h1; linarith
          exact hlog2.trans (Real.log_le_log zero_lt_two hdiv_ge)
        have hmin_le : min 4 (4 / (U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2)) ≤ 16 / U ^ 2 := by
          refine (min_le_right _ _).trans ?_
          have hsq : (1 / 4 : ℝ) ≤ (Real.log ((n : ℝ) / (m : ℝ))) ^ 2 := by nlinarith
          calc 4 / (U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2)
              ≤ 4 / (U ^ 2 * (1 / 4)) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity)
                  (mul_le_mul_of_nonneg_left hsq (sq_nonneg U))
            _ = 16 / U ^ 2 := by ring
        dsimp only [f]
        calc (1 / (n : ℝ)) * (1 / (m : ℝ)) *
              min 4 (4 / (U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2))
            ≤ (1 / (n : ℝ)) * (1 / (m : ℝ)) * (16 / U ^ 2) :=
              mul_le_mul_of_nonneg_left hmin_le (by positivity)
          _ = (16 / U ^ 2) * ((1 / (m : ℝ)) * (1 / (n : ℝ))) := by ring
      · rw [ite_eq_right_iff.mpr fun hc ↦ (h2 hc).elim]; positivity
    calc (∑ m ∈ S, ∑ n ∈ S, if 2 * m ≤ n then f n m else 0)
        ≤ ∑ m ∈ S, ∑ n ∈ S, (16 / U ^ 2) * ((1 / (m : ℝ)) * (1 / (n : ℝ))) :=
          Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦ hpt m hm n hn
      _ = (16 / U ^ 2) * (∑ m ∈ S, (1 : ℝ) / (m : ℝ)) ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      _ ≤ (16 / U ^ 2) * (1 + Real.log N) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hH_le 2) (by positivity)
      _ = 16 * (1 + Real.log N) ^ 2 / U ^ 2 := by ring
  -- Near sum: for m < n < 2m, write n = m + d (1 <= d < m) and use log((m+d)/m) >= d/(2m)
  have hnear_m : ∀ m ∈ S,
      (∑ n ∈ S, if m < n ∧ n < 2 * m then f n m else 0) ≤
        if (m : ℝ) < U then 32 / U ^ 2 else 36 / ((m : ℝ) * U) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hreidx : (∑ n ∈ S, if m < n ∧ n < 2 * m then f n m else 0) ≤
        ∑ d ∈ Finset.Icc 1 m, min (4 / (m : ℝ) ^ 2) (16 / (U ^ 2 * (d : ℝ) ^ 2)) := by
      have hsub_le : (∑ n ∈ S, if m < n ∧ n < 2 * m then f n m else 0) ≤
          ∑ n ∈ Finset.Icc (m + 1) (2 * m), f n m := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun n _ _ ↦ by
          dsimp only [f]; positivity
        have hnf := Finset.mem_filter.mp hn
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      refine hsub_le.trans ?_
      have hbij : (∑ n ∈ Finset.Icc (m + 1) (2 * m), f n m) =
          ∑ d ∈ Finset.Icc 1 m, f (m + d) m := by
        refine Finset.sum_nbij' (fun n ↦ n - m) (fun d ↦ m + d)
          (fun n hn ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hn; omega))
          (fun d hd ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hd; omega))
          (fun n hn ↦ by have := Finset.mem_Icc.mp hn; omega)
          (fun d _ ↦ by omega)
          (fun n hn ↦ by congr 1; have := Finset.mem_Icc.mp hn; omega)
      rw [hbij]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdm : d ≤ m := (Finset.mem_Icc.mp hd).2
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
      have hdm_r : (d : ℝ) ≤ m := by exact_mod_cast hdm
      have hprod : (1 / ((m + d : ℕ) : ℝ)) * (1 / (m : ℝ)) ≤ 1 / (m : ℝ) ^ 2 := by
        push_cast
        rw [one_div_mul_one_div]
        exact one_div_le_one_div_of_le (sq_pos_of_pos hm_pos) (by nlinarith)
      have hlog_lb : (d : ℝ) / (2 * (m : ℝ)) ≤ Real.log (((m + d : ℕ) : ℝ) / (m : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) / ((m : ℝ) + (d : ℝ)) by positivity)
        have heq_div : ((m + d : ℕ) : ℝ) / (m : ℝ) = ((m : ℝ) / ((m : ℝ) + (d : ℝ)))⁻¹ := by
          push_cast; field_simp [hm_pos.ne', (by positivity : (m : ℝ) + d ≠ 0)]
        rw [heq_div, Real.log_inv]
        have h2 : (d : ℝ) / ((m : ℝ) + (d : ℝ)) = 1 - (m : ℝ) / ((m : ℝ) + (d : ℝ)) := by
          field_simp [(by positivity : (m : ℝ) + d ≠ 0)]; ring
        have h3 : (d : ℝ) / (2 * (m : ℝ)) ≤ (d : ℝ) / ((m : ℝ) + (d : ℝ)) :=
          div_le_div_of_nonneg_left hd_pos.le (by positivity) (by linarith)
        linarith
      dsimp only [f]
      refine le_min ?_ ?_
      · calc (1 / ((m + d : ℕ) : ℝ)) * (1 / (m : ℝ)) *
              min 4 (4 / (U ^ 2 * (Real.log (((m + d : ℕ) : ℝ) / (m : ℝ))) ^ 2))
            ≤ (1 / (m : ℝ) ^ 2) * 4 :=
              mul_le_mul hprod (min_le_left _ _) (by positivity) (by positivity)
          _ = 4 / (m : ℝ) ^ 2 := by ring
      · have hsq_lb : ((d : ℝ) / (2 * (m : ℝ))) ^ 2 ≤
            (Real.log (((m + d : ℕ) : ℝ) / (m : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlog_lb 2
        have hfrac : 4 / (U ^ 2 * (Real.log (((m + d : ℕ) : ℝ) / (m : ℝ))) ^ 2) ≤
            16 * (m : ℝ) ^ 2 / (U ^ 2 * (d : ℝ) ^ 2) := by
          calc 4 / (U ^ 2 * (Real.log (((m + d : ℕ) : ℝ) / (m : ℝ))) ^ 2)
              ≤ 4 / (U ^ 2 * ((d : ℝ) / (2 * (m : ℝ))) ^ 2) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity)
                  (mul_le_mul_of_nonneg_left hsq_lb (sq_nonneg U))
            _ = 16 * (m : ℝ) ^ 2 / (U ^ 2 * (d : ℝ) ^ 2) := by
                field_simp [hU_pos.ne', hd_pos.ne', hm_pos.ne']; ring
        calc (1 / ((m + d : ℕ) : ℝ)) * (1 / (m : ℝ)) *
              min 4 (4 / (U ^ 2 * (Real.log (((m + d : ℕ) : ℝ) / (m : ℝ))) ^ 2))
            ≤ (1 / (m : ℝ) ^ 2) * (16 * (m : ℝ) ^ 2 / (U ^ 2 * (d : ℝ) ^ 2)) :=
              mul_le_mul hprod ((min_le_right _ _).trans hfrac) (by positivity) (by positivity)
          _ = 16 / (U ^ 2 * (d : ℝ) ^ 2) := by
              field_simp [hm_pos.ne', hU_pos.ne', hd_pos.ne']
    refine hreidx.trans ?_
    by_cases hmU : (m : ℝ) < U
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hmU).elim]
      calc (∑ d ∈ Finset.Icc 1 m, min (4 / (m : ℝ) ^ 2) (16 / (U ^ 2 * (d : ℝ) ^ 2)))
          ≤ ∑ d ∈ Finset.Icc 1 m, (16 / U ^ 2) * (1 / (d : ℝ) ^ 2) :=
            Finset.sum_le_sum fun d _ ↦ (min_le_right _ _).trans_eq (by ring)
        _ = (16 / U ^ 2) * ∑ d ∈ Finset.Icc 1 m, 1 / (d : ℝ) ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ (16 / U ^ 2) * 2 :=
            mul_le_mul_of_nonneg_left (by simpa using sum_inv_sq_tail_le 0 m) (by positivity)
        _ = 32 / U ^ 2 := by ring
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hmU hc).elim]
      push Not at hmU
      set k : ℕ := ⌊(m : ℝ) / U⌋₊
      have hk1 : 1 ≤ k := by
        exact (Nat.le_floor_iff (by positivity)).mpr
          (by rw [Nat.cast_one]; exact (one_le_div hU_pos).mpr hmU)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk_le : (k : ℝ) ≤ (m : ℝ) / U := Nat.floor_le (by positivity)
      have hlt_k1 : (m : ℝ) / U < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk_ge_half : (m : ℝ) / (2 * U) ≤ (k : ℝ) := by
        have : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
          linarith
        have : (m : ℝ) / U ≤ 2 * (k : ℝ) := hlt_k1.le.trans this
        rw [div_le_iff₀ (by positivity)]
        have := (div_le_iff₀ hU_pos).mp this
        linarith
      have hpart : (∑ d ∈ Finset.Icc 1 m, min (4 / (m : ℝ) ^ 2) (16 / (U ^ 2 * (d : ℝ) ^ 2))) ≤
          (∑ d ∈ Finset.Icc 1 k, 4 / (m : ℝ) ^ 2) +
          (∑ d ∈ Finset.Icc (k + 1) m, 16 / (U ^ 2 * (d : ℝ) ^ 2)) := by
        have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 k ∪ Finset.Icc (k + 1) m := by
          intro d hd
          have := Finset.mem_Icc.mp hd
          rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]; omega
        calc (∑ d ∈ Finset.Icc 1 m, min (4 / (m : ℝ) ^ 2) (16 / (U ^ 2 * (d : ℝ) ^ 2)))
            ≤ ∑ d ∈ Finset.Icc 1 k ∪ Finset.Icc (k + 1) m,
                min (4 / (m : ℝ) ^ 2) (16 / (U ^ 2 * (d : ℝ) ^ 2)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
                le_min (by positivity) (by positivity)
          _ = (∑ d ∈ Finset.Icc 1 k, min (4 / (m : ℝ) ^ 2) (16 / (U ^ 2 * (d : ℝ) ^ 2))) +
              (∑ d ∈ Finset.Icc (k + 1) m, min (4 / (m : ℝ) ^ 2) (16 / (U ^ 2 * (d : ℝ) ^ 2))) :=
              Finset.sum_union (Finset.disjoint_left.mpr fun d h1 h2 ↦ by
                have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
          _ ≤ (∑ d ∈ Finset.Icc 1 k, 4 / (m : ℝ) ^ 2) +
              (∑ d ∈ Finset.Icc (k + 1) m, 16 / (U ^ 2 * (d : ℝ) ^ 2)) :=
              add_le_add (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _)
                (Finset.sum_le_sum fun _ _ ↦ min_le_right _ _)
      have hpart1 : (∑ _d ∈ Finset.Icc 1 k, 4 / (m : ℝ) ^ 2) ≤ 4 / ((m : ℝ) * U) := by
        rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]
        calc (k : ℝ) * (4 / (m : ℝ) ^ 2)
            ≤ ((m : ℝ) / U) * (4 / (m : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hk_le (by positivity)
          _ = 4 / ((m : ℝ) * U) := by field_simp [hm_pos.ne', hU_pos.ne']
      have hpart2 : (∑ d ∈ Finset.Icc (k + 1) m, 16 / (U ^ 2 * (d : ℝ) ^ 2)) ≤
          32 / ((m : ℝ) * U) := by
        have htail := sum_inv_sq_tail_le k m
        rw [ite_eq_right_iff.mpr fun hc ↦ (Nat.ne_of_gt hk1 hc).elim] at htail
        calc (∑ d ∈ Finset.Icc (k + 1) m, 16 / (U ^ 2 * (d : ℝ) ^ 2))
            = (16 / U ^ 2) * ∑ d ∈ Finset.Icc (k + 1) m, 1 / (d : ℝ) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ (16 / U ^ 2) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left htail (by positivity)
          _ ≤ (16 / U ^ 2) * (1 / ((m : ℝ) / (2 * U))) :=
              mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hk_ge_half)
                (by positivity)
          _ = 32 / ((m : ℝ) * U) := by field_simp [hm_pos.ne', hU_pos.ne']; ring
      have h36 : 4 / ((m : ℝ) * U) + 32 / ((m : ℝ) * U) = 36 / ((m : ℝ) * U) := by ring
      linarith
  have hnear : (∑ m ∈ S, ∑ n ∈ S, if m < n ∧ n < 2 * m then f n m else 0) ≤
      (32 + 36 * (1 + Real.log N)) / U := by
    calc (∑ m ∈ S, ∑ n ∈ S, if m < n ∧ n < 2 * m then f n m else 0)
        ≤ ∑ m ∈ S, if (m : ℝ) < U then 32 / U ^ 2 else 36 / ((m : ℝ) * U) :=
          Finset.sum_le_sum hnear_m
      _ ≤ (∑ m ∈ S, if (m : ℝ) < U then 32 / U ^ 2 else 0) +
          (∑ m ∈ S, 36 / ((m : ℝ) * U)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun m _ ↦ ?_
          split_ifs
          · linarith [show (0 : ℝ) ≤ 36 / ((m : ℝ) * U) by positivity]
          · simp
      _ ≤ 32 / U + 36 * (1 + Real.log N) / U := by
          apply add_le_add
          · have hsub_U : (S.filter fun m : ℕ ↦ (m : ℝ) < U).card ≤ ⌊U⌋₊ := by
              have hss : (S.filter fun m : ℕ ↦ (m : ℝ) < U) ⊆ Finset.Icc 1 ⌊U⌋₊ := by
                intro m hm
                have hmf := Finset.mem_filter.mp hm
                exact Finset.mem_Icc.mpr
                  ⟨(Finset.mem_Icc.mp hmf.1).1, (Nat.le_floor_iff hU_pos.le).mpr hmf.2.le⟩
              exact (Finset.card_le_card hss).trans (by rw [Nat.card_Icc]; omega)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcard_le : ((S.filter fun m : ℕ ↦ (m : ℝ) < U).card : ℝ) ≤ U :=
              (by exact_mod_cast hsub_U : ((S.filter fun m : ℕ ↦ (m : ℝ) < U).card : ℝ) ≤
                (⌊U⌋₊ : ℝ)).trans (Nat.floor_le hU_pos.le)
            calc ((S.filter fun m : ℕ ↦ (m : ℝ) < U).card : ℝ) * (32 / U ^ 2)
                ≤ U * (32 / U ^ 2) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
              _ = 32 / U := by field_simp [hU_pos.ne']
          · calc (∑ m ∈ S, 36 / ((m : ℝ) * U))
                = (36 / U) * ∑ m ∈ S, 1 / (m : ℝ) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ ≤ (36 / U) * (1 + Real.log N) := mul_le_mul_of_nonneg_left hH_le (by positivity)
              _ = 36 * (1 + Real.log N) / U := by ring
      _ = (32 + 36 * (1 + Real.log N)) / U := by ring
  -- Combine far and near sums
  have h1log : 1 ≤ 1 + Real.log N := by linarith
  have h1log_sq : 1 + Real.log N ≤ (1 + Real.log N) ^ 2 := by nlinarith
  have hU_sq : 16 * (1 + Real.log N) ^ 2 / U ^ 2 ≤ 8 * (1 + Real.log N) ^ 2 / U := by
    have hsq_nn : 0 ≤ (1 + Real.log N) ^ 2 := sq_nonneg _
    rw [div_le_div_iff₀ (sq_pos_of_pos hU_pos) hU_pos]
    have hmul : 16 * U ≤ 8 * U ^ 2 := by nlinarith
    nlinarith
  have htot : (∑ m ∈ S, ∑ n ∈ S, if m < n then f n m else 0) ≤
      100 * (1 + Real.log N) ^ 2 / U := by
    rw [hsplit_far_near]
    have hnum : (32 + 36 * (1 + Real.log N)) / U ≤ 68 * (1 + Real.log N) ^ 2 / U :=
      div_le_div_of_nonneg_right (by nlinarith) hU_pos.le
    have hadd : 8 * (1 + Real.log N) ^ 2 / U + 68 * (1 + Real.log N) ^ 2 / U ≤
        100 * (1 + Real.log N) ^ 2 / U := by
      have h1 : 8 * (1 + Real.log N) ^ 2 / U + 68 * (1 + Real.log N) ^ 2 / U =
          76 * ((1 + Real.log N) ^ 2 / U) := by ring
      have h2 : 100 * (1 + Real.log N) ^ 2 / U = 100 * ((1 + Real.log N) ^ 2 / U) := by ring
      rw [h1, h2]; linarith [show 0 ≤ (1 + Real.log N) ^ 2 / U by positivity]
    linarith
  have h200 : 2 * (100 * (1 + Real.log N) ^ 2 / U) = 200 * (1 + Real.log N) ^ 2 / U := by ring
  linarith

/-- **Explicit Dirichlet polynomial mean-square bound under $\|a_n\| \le B / n$**:
for $U \ge 2$, $N \ge 1$, $B \ge 0$, and $\|a_n\| \le B / n$ for all $n \in [1, N]$,
$$\frac{1}{U} \int_{U - 1}^{2 U + 1} \Bigl\|\sum_{n = 1}^N a_n n^{-i t}\Bigr\|^2 dt
  \le 4 \sum_{n = 1}^N \|a_n\|^2 + \frac{200 B^2 (1 + \log N)^2}{U}.$$ -/
theorem avg_integral_dirichlet_poly_sq_le_of_bound {U B : ℝ} (hU : 2 ≤ U) (hB : 0 ≤ B)
    {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℂ} (ha : ∀ n ∈ Finset.Icc 1 N, ‖a n‖ ≤ B / (n : ℝ)) :
    U⁻¹ * ∫ t in (U - 1)..(2 * U + 1),
        ‖∑ n ∈ Finset.Icc 1 N, a n * ((n : ℂ) ^ (-((t : ℂ) * I)))‖ ^ 2 ≤
      4 * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) + 200 * B ^ 2 * (1 + Real.log N) ^ 2 / U := by
  refine (avg_integral_dirichlet_poly_sq_le hU N a).trans ?_
  refine add_le_add le_rfl ?_
  have hstep : (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, if n = m then (0 : ℝ) else
        ‖a n‖ * ‖a m‖ * min 4 (4 / (U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2))) ≤
      B ^ 2 * ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, if n = m then (0 : ℝ) else
        (1 / (n : ℝ)) * (1 / (m : ℝ)) *
          min 4 (4 / (U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    by_cases hnm : n = m
    · simp [hnm]
    · simp only [hnm, ↓reduceIte]
      have hmin_nn : 0 ≤ min 4 (4 / (U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2)) :=
        le_min (by norm_num) (by positivity)
      have hprod : ‖a n‖ * ‖a m‖ ≤ B ^ 2 * ((1 / (n : ℝ)) * (1 / (m : ℝ))) := by
        calc ‖a n‖ * ‖a m‖
            ≤ (B / (n : ℝ)) * (B / (m : ℝ)) :=
              mul_le_mul (ha n hn) (ha m hm) (norm_nonneg _) (by positivity)
          _ = B ^ 2 * ((1 / (n : ℝ)) * (1 / (m : ℝ))) := by ring
      calc ‖a n‖ * ‖a m‖ * min 4 (4 / (U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2))
          ≤ (B ^ 2 * ((1 / (n : ℝ)) * (1 / (m : ℝ)))) *
              min 4 (4 / (U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2)) :=
            mul_le_mul_of_nonneg_right hprod hmin_nn
        _ = B ^ 2 * ((1 / (n : ℝ)) * (1 / (m : ℝ)) *
              min 4 (4 / (U ^ 2 * (Real.log ((n : ℝ) / (m : ℝ))) ^ 2))) := by ring
  calc _ ≤ B ^ 2 * (200 * (1 + Real.log N) ^ 2 / U) :=
        hstep.trans (mul_le_mul_of_nonneg_left (offdiag_hat_sum_le hU hN) (sq_nonneg B))
    _ = 200 * B ^ 2 * (1 + Real.log N) ^ 2 / U := by ring


end RiemannZeta
