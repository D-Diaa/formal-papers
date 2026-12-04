module

public import PaperLib.Analysis.Asymptotics.GevreyBorel.StripBorel
public import Mathlib.Algebra.MvPolynomial.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Borel Differential Convolution and Algebraic Differential Equations

This module establishes the multiplicative and algebraic-ODE layers of complex Borel summation on
horizontal strips, building on `PaperLib.Analysis.Asymptotics.GevreyBorel.StripBorel`:
differential convolution on Borel transforms, closure of `IsStripBorelRep` under Cauchy products,
the Borel--Laplace product theorem on Laplace half-planes, formal and analytic evaluation of
algebraic differential polynomials, and Borel's Theorem on Algebraic Differential Equations in
both complex and real forms.

## Main declarations

- `Asymptotics.borelConvolution`, `Asymptotics.borelConvolution_def`,
  `Asymptotics.borelConvolution_apply`, `Asymptotics.IsStripBorelRep.borelConvolution`,
  `Asymptotics.borelLaplaceSumℂ_borelConvolution`: Borel differential convolution
  $(B_1 *_{\mathrm{B}} B_2)(w) = \frac{d}{dw}\!\left(w \int_0^1 B_1(tw) B_2((1-t)w)\,dt\right)$,
  closure of strip-holomorphic Borel representations under Cauchy products, and the
  Borel--Laplace product identity
  $\mathcal{S}(B_1 *_{\mathrm{B}} B_2)(z) = (\mathcal{S} B_1)(z)(\mathcal{S} B_2)(z)$.
- `Asymptotics.evalFormalDiffPoly`, `Asymptotics.evalAnalyticDiffPoly`, and their `_def`, `_C`,
  `_X_zero`, `_X_succ`, `_add`, `_mul`, `_sub`, `_neg`, `_pow` simplification lemmas;
  `Asymptotics.differentiableOn_evalAnalyticDiffPoly`: formal and analytic evaluation of
  algebraic differential polynomials $F(z, y, y', \dots, y^{(m)})$.
- `Asymptotics.exists_isStripBorelRep_evalFormalDiffPoly`,
  `Asymptotics.evalAnalyticDiffPoly_borelLaplaceSumℂ_eq_zero`,
  `Asymptotics.evalAnalyticDiffPoly_borelLaplaceSum_eq_zero`,
  `Asymptotics.evalAnalyticDiffPoly_eulerSeries_eq_zero`: Borel representation of algebraic
  differential polynomials, Borel's Theorem on Algebraic Differential Equations (complex and real
  forms), and the Euler differential equation witness.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators PowerSeries

namespace Asymptotics

/-! ### Borel Differential Convolution and Laplace Product Theorem -/

section BorelConvolution

/-- Differential convolution product on Borel transforms corresponding to pointwise
multiplication $f_1(z) f_2(z)$ of Borel--Laplace sums:
$(B_1 *_{\mathrm{B}} B_2)(w) = \frac{d}{dw}\left(w \int_0^1 B_1(tw) B_2((1-t)w)\,dt\right)$. -/
noncomputable def borelConvolution (B₁ B₂ : ℂ → ℂ) (w : ℂ) : ℂ :=
  deriv (fun u : ℂ ↦
    u * ∫ t in (0 : ℝ)..1, B₁ ((t : ℂ) * u) * B₂ (((1 - t : ℝ) : ℂ) * u)) w

/-- Definitional unfolding of `borelConvolution`. -/
lemma borelConvolution_def :
    borelConvolution = fun B₁ B₂ w ↦ deriv (fun u : ℂ ↦
      u * ∫ t in (0 : ℝ)..1, B₁ ((t : ℂ) * u) * B₂ (((1 - t : ℝ) : ℂ) * u)) w := rfl

/-- Evaluation formula for `borelConvolution B₁ B₂ w`. -/
@[simp, grind =]
lemma borelConvolution_apply (B₁ B₂ : ℂ → ℂ) (w : ℂ) :
    borelConvolution B₁ B₂ w = deriv (fun u : ℂ ↦
      u * ∫ t in (0 : ℝ)..1, B₁ ((t : ℂ) * u) * B₂ (((1 - t : ℝ) : ℂ) * u)) w := rfl

private lemma intervalIntegral_pow_mul_one_sub_pow (i j : ℕ) :
    (∫ t in (0 : ℝ)..1, (t : ℂ) ^ i * ((1 - t : ℝ) : ℂ) ^ j) =
      ((i.factorial : ℂ) * (j.factorial : ℂ) / ((i + j + 1).factorial : ℂ)) := by
  have hbeta : (∫ t in (0 : ℝ)..1, (t : ℂ) ^ i * ((1 - t : ℝ) : ℂ) ^ j) =
      Complex.betaIntegral ((i : ℂ) + 1) ((j : ℂ) + 1) := by
    rw [Complex.betaIntegral]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Complex.ofReal_sub, Complex.ofReal_one, add_sub_cancel_right, Complex.cpow_natCast]
  rw [hbeta]
  have hi : 0 < ((i : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
  have hj : 0 < ((j : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
  have hij : ((i : ℂ) + 1) + ((j : ℂ) + 1) = (((i + j + 1 : ℕ) : ℂ) + 1) := by
    push_cast; ring
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hi hj, hij,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial]

private lemma mem_borelStrip_scaled {δ : ℝ} (hδ : 0 < δ) {u : ℂ} (hu : u ∈ borelStrip δ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (t : ℂ) * u ∈ borelStrip δ ∧ ((1 - t : ℝ) : ℂ) * u ∈ borelStrip δ := by
  have h0 : (0 : ℂ) ∈ borelStrip δ := zero_mem_borelStrip hδ
  have h1m : (t : ℂ) * u = (1 - t) • (0 : ℂ) + t • u := by simp [Complex.real_smul]
  have h2m : ((1 - t : ℝ) : ℂ) * u = t • (0 : ℂ) + (1 - t) • u := by simp [Complex.real_smul]
  exact ⟨h1m ▸ (convex_borelStrip δ) h0 hu (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _),
    h2m ▸ (convex_borelStrip δ) h0 hu ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel _ _)⟩

private lemma differentiableOn_borelRawConv {B₁ B₂ : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h1 : DifferentiableOn ℂ B₁ (borelStrip δ)) (h2 : DifferentiableOn ℂ B₂ (borelStrip δ)) :
    DifferentiableOn ℂ
      (fun u : ℂ ↦ ∫ t in (0 : ℝ)..1, B₁ ((t : ℂ) * u) * B₂ (((1 - t : ℝ) : ℂ) * u))
      (borelStrip δ) := by
  intro u₀ hu₀
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (isOpen_borelStrip δ) u₀ hu₀
  let r₀ : ℝ := r / 2
  have hr₀ : 0 < r₀ := half_pos hr
  have hsub_cl : Metric.closedBall u₀ r₀ ⊆ borelStrip δ :=
    (Metric.closedBall_subset_ball (by dsimp [r₀]; linarith)).trans hsub
  have hstrip_mem : ∀ u ∈ Metric.closedBall u₀ r₀, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (t : ℂ) * u ∈ borelStrip δ ∧ ((1 - t : ℝ) : ℂ) * u ∈ borelStrip δ :=
    fun u hu t ht ↦ mem_borelStrip_scaled hδ (hsub_cl hu) ht
  let F : ℂ → ℝ → ℂ := fun u t ↦ B₁ ((t : ℂ) * u) * B₂ (((1 - t : ℝ) : ℂ) * u)
  let F' : ℂ → ℝ → ℂ := fun u t ↦
    (t : ℂ) * deriv B₁ ((t : ℂ) * u) * B₂ (((1 - t : ℝ) : ℂ) * u) +
    B₁ ((t : ℂ) * u) * (((1 - t : ℝ) : ℂ) * deriv B₂ (((1 - t : ℝ) : ℂ) * u))
  have hF'_cont : ContinuousOn (fun p : ℂ × ℝ ↦ F' p.1 p.2)
      (Metric.closedBall u₀ r₀ ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hd1 : ContinuousOn (deriv B₁) (borelStrip δ) :=
      (h1.deriv (isOpen_borelStrip δ)).continuousOn
    have hd2 : ContinuousOn (deriv B₂) (borelStrip δ) :=
      (h2.deriv (isOpen_borelStrip δ)).continuousOn
    refine ContinuousOn.add ?_ ?_
    · refine ((Continuous.continuousOn (by fun_prop)).mul
        (hd1.comp (Continuous.continuousOn (by fun_prop))
          fun p (hp : p ∈ Metric.closedBall u₀ r₀ ×ˢ Set.Icc (0 : ℝ) 1) ↦
            (hstrip_mem p.1 hp.1 p.2 hp.2).1)).mul
        (h2.continuousOn.comp (Continuous.continuousOn (by fun_prop))
          fun p (hp : p ∈ Metric.closedBall u₀ r₀ ×ˢ Set.Icc (0 : ℝ) 1) ↦
            (hstrip_mem p.1 hp.1 p.2 hp.2).2)
    · refine (h1.continuousOn.comp (Continuous.continuousOn (by fun_prop))
        fun p (hp : p ∈ Metric.closedBall u₀ r₀ ×ˢ Set.Icc (0 : ℝ) 1) ↦
          (hstrip_mem p.1 hp.1 p.2 hp.2).1).mul
        ((Continuous.continuousOn (by fun_prop)).mul
          (hd2.comp (Continuous.continuousOn (by fun_prop))
            fun p (hp : p ∈ Metric.closedBall u₀ r₀ ×ˢ Set.Icc (0 : ℝ) 1) ↦
              (hstrip_mem p.1 hp.1 p.2 hp.2).2))
  obtain ⟨K, hK⟩ := ((isCompact_closedBall u₀ r₀).prod isCompact_Icc).exists_bound_of_continuousOn
    hF'_cont
  have hF_cont : ∀ u ∈ Metric.closedBall u₀ r₀, ContinuousOn (fun t : ℝ ↦ F u t) (Set.Icc 0 1) :=
    fun u hu ↦
      (h1.continuousOn.comp (Continuous.continuousOn (by fun_prop))
        fun t ht ↦ (hstrip_mem u hu t ht).1).mul
        (h2.continuousOn.comp (Continuous.continuousOn (by fun_prop))
          fun t ht ↦ (hstrip_mem u hu t ht).2)
  have hF'_tcont : ContinuousOn (fun t : ℝ ↦ F' u₀ t) (Set.Icc 0 1) :=
    hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨Metric.mem_closedBall_self hr₀.le, ht⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (a := (0 : ℝ)) (b := 1)
    (F := F) (F' := F') (bound := fun _ ↦ K) (Metric.ball_mem_nhds u₀ hr₀)
    (Eventually.mono (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀)) fun u hu ↦ by
      rw [uIoc_of_le zero_le_one]
      exact ((hF_cont u (Metric.ball_subset_closedBall hu)).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((hF_cont u₀ (Metric.mem_closedBall_self hr₀.le)).intervalIntegrable_of_Icc zero_le_one)
    (by
      rw [uIoc_of_le zero_le_one]
      exact (hF'_tcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (ae_of_all _ fun t ht u hu ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      exact hK (u, t) ⟨Metric.ball_subset_closedBall hu, Ioc_subset_Icc_self ht⟩)
    intervalIntegrable_const
    (ae_of_all _ fun t ht u hu ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      have hmem := hstrip_mem u (Metric.ball_subset_closedBall hu) t (Ioc_subset_Icc_self ht)
      have hd1 : HasDerivAt (fun v : ℂ ↦ B₁ ((t : ℂ) * v))
          ((t : ℂ) * deriv B₁ ((t : ℂ) * u)) u := by
        have hB1 := (h1.differentiableAt ((isOpen_borelStrip δ).mem_nhds hmem.1)).hasDerivAt
        have hlin : HasDerivAt (fun v : ℂ ↦ (t : ℂ) * v) (t : ℂ) u := by
          simpa using (hasDerivAt_id u).const_mul (t : ℂ)
        exact (hB1.comp u hlin).congr_deriv (mul_comm _ _)
      have hd2 : HasDerivAt (fun v : ℂ ↦ B₂ (((1 - t : ℝ) : ℂ) * v))
          (((1 - t : ℝ) : ℂ) * deriv B₂ (((1 - t : ℝ) : ℂ) * u)) u := by
        have hB2 := (h2.differentiableAt ((isOpen_borelStrip δ).mem_nhds hmem.2)).hasDerivAt
        have hlin : HasDerivAt (fun v : ℂ ↦ ((1 - t : ℝ) : ℂ) * v) ((1 - t : ℝ) : ℂ) u := by
          simpa using (hasDerivAt_id u).const_mul ((1 - t : ℝ) : ℂ)
        exact (hB2.comp u hlin).congr_deriv (mul_comm _ _)
      exact hd1.mul hd2)).2.differentiableAt.differentiableWithinAt

private lemma norm_borelRawConv_le {c₁ c₂ : ℕ → ℂ} {B₁ B₂ : ℂ → ℂ} {δ M₁ σ₁ M₂ σ₂ : ℝ}
    (h₁ : IsStripBorelRep c₁ B₁ δ M₁ σ₁) (h₂ : IsStripBorelRep c₂ B₂ δ M₂ σ₂)
    {u : ℂ} (hu : u ∈ borelStrip δ) :
    ‖∫ t in (0 : ℝ)..1, B₁ ((t : ℂ) * u) * B₂ (((1 - t : ℝ) : ℂ) * u)‖ ≤
      (M₁ * M₂) * Real.exp (max σ₁ σ₂ * ‖u‖) := by
  have hr₁ := isStripBorelRep_iff.mp h₁
  have hr₂ := isStripBorelRep_iff.mp h₂
  have hM₁0 : 0 ≤ M₁ := hr₁.2.1
  have hM₂0 : 0 ≤ M₂ := hr₂.2.1
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ ↦ B₁ ((t : ℂ) * u) * B₂ (((1 - t : ℝ) : ℂ) * u))
    (C := (M₁ * M₂) * Real.exp (max σ₁ σ₂ * ‖u‖)) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have ht0 : 0 ≤ t := ht_cc.1
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht_cc.2
      have hmem := mem_borelStrip_scaled hr₁.1 hu ht_cc
      rw [norm_mul]
      calc ‖B₁ ((t : ℂ) * u)‖ * ‖B₂ (((1 - t : ℝ) : ℂ) * u)‖
          ≤ (M₁ * Real.exp (σ₁ * ‖(t : ℂ) * u‖)) *
              (M₂ * Real.exp (σ₂ * ‖((1 - t : ℝ) : ℂ) * u‖)) :=
            mul_le_mul (hr₁.2.2.2.2.2 _ hmem.1) (hr₂.2.2.2.2.2 _ hmem.2) (norm_nonneg _)
              (by positivity)
        _ ≤ (M₁ * Real.exp (max σ₁ σ₂ * (t * ‖u‖))) *
              (M₂ * Real.exp (max σ₁ σ₂ * ((1 - t) * ‖u‖))) := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ht0, Real.norm_of_nonneg ht1]
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = (M₁ * M₂) * Real.exp (max σ₁ σ₂ * ‖u‖) := by
            rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
  simpa using hle

private lemma hasSum_borelRawConv_ball {c₁ c₂ : ℕ → ℂ} {B₁ B₂ : ℂ → ℂ} {δ M₁ σ₁ M₂ σ₂ : ℝ}
    (h₁ : IsStripBorelRep c₁ B₁ δ M₁ σ₁) (h₂ : IsStripBorelRep c₂ B₂ δ M₂ σ₂)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) δ) :
    HasSum (fun n : ℕ ↦ (u ^ (n + 1) / ((n + 1).factorial : ℂ)) *
        (∑ ij ∈ Finset.antidiagonal n, c₁ ij.1 * c₂ ij.2))
      (u * ∫ t in (0 : ℝ)..1, B₁ ((t : ℂ) * u) * B₂ (((1 - t : ℝ) : ℂ) * u)) := by
  have hr₁ := isStripBorelRep_iff.mp h₁
  have hr₂ := isStripBorelRep_iff.mp h₂
  rw [Metric.mem_ball, dist_zero_right] at hu
  obtain ⟨r, hr_eq⟩ : ∃ r : ℝ, r = (‖u‖ + δ) / 2 := ⟨_, rfl⟩
  have hur : ‖u‖ < r := by linarith
  have hr0 : 0 < r := (norm_nonneg u).trans_lt hur
  have hrδ : r < δ := by linarith
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hrδ
  obtain ⟨C₁, hC₁_pos, hC₁_ball⟩ :=
    (Metric.isBounded_range_of_tendsto _
      (hr₁.2.2.2.2.1 (r : ℂ) hr_ball).summable.tendsto_atTop_zero).subset_closedBall_lt 0 0
  have hC₁0 : 0 ≤ C₁ := hC₁_pos.le
  have hC₁ : ∀ k : ℕ, ‖((r : ℂ) ^ k / (k.factorial : ℂ)) * c₁ k‖ ≤ C₁ := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC₁_ball ⟨k, rfl⟩
  obtain ⟨C₂, hC₂_pos, hC₂_ball⟩ :=
    (Metric.isBounded_range_of_tendsto _
      (hr₂.2.2.2.2.1 (r : ℂ) hr_ball).summable.tendsto_atTop_zero).subset_closedBall_lt 0 0
  have hC₂0 : 0 ≤ C₂ := hC₂_pos.le
  have hC₂ : ∀ k : ℕ, ‖((r : ℂ) ^ k / (k.factorial : ℂ)) * c₂ k‖ ≤ C₂ := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC₂_ball ⟨k, rfl⟩
  have hterm : ∀ (c : ℕ → ℂ) (C : ℝ),
      (∀ k : ℕ, ‖((r : ℂ) ^ k / (k.factorial : ℂ)) * c k‖ ≤ C) →
      ∀ k : ℕ, ‖c k‖ / (k.factorial : ℝ) ≤ C / r ^ k := by
    intro c C hC k
    have hk := hC k
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hr0.le] at hk
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    calc ‖c k‖ * r ^ k = (r ^ k / (k.factorial : ℝ) * ‖c k‖) * (k.factorial : ℝ) := by
          field_simp [hfac]
      _ ≤ C * (k.factorial : ℝ) := mul_le_mul_of_nonneg_right hk (by positivity)
  have hterm₁ := hterm c₁ C₁ hC₁
  have hterm₂ := hterm c₂ C₂ hC₂
  let F : ℕ → ℝ → ℂ := fun n t ↦
    ∑ ij ∈ Finset.antidiagonal n,
      ((((t : ℂ) * u) ^ ij.1 / (ij.1.factorial : ℂ)) * c₁ ij.1) *
      (((((1 - t : ℝ) : ℂ) * u) ^ ij.2 / (ij.2.factorial : ℂ)) * c₂ ij.2)
  let bound : ℕ → ℝ → ℝ := fun n _ ↦ (C₁ * C₂) * ((n + 1 : ℝ) * (‖u‖ / r) ^ n)
  have hq : ‖u‖ / r < 1 := (div_lt_one hr0).mpr hur
  have hnorm_q : ‖‖u‖ / r‖ < 1 := by rwa [Real.norm_of_nonneg (by positivity)]
  have hbound_sum : ∀ t ∈ uIoc (0 : ℝ) 1, Summable (fun n : ℕ ↦ bound n t) := fun _ _ ↦ by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm_q
    have h2 := summable_geometric_of_lt_one (by positivity) hq
    simpa [bound, pow_one, add_mul] using ((h1.add h2).mul_left (C₁ * C₂))
  have hF_bound : ∀ n : ℕ, ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → ‖F n t‖ ≤ bound n t := by
    intro n
    refine ae_of_all _ fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    dsimp [F, bound]
    calc ‖∑ ij ∈ Finset.antidiagonal n,
            ((((t : ℂ) * u) ^ ij.1 / (ij.1.factorial : ℂ)) * c₁ ij.1) *
            (((((1 - t : ℝ) : ℂ) * u) ^ ij.2 / (ij.2.factorial : ℂ)) * c₂ ij.2)‖
        ≤ ∑ ij ∈ Finset.antidiagonal n,
            ‖((((t : ℂ) * u) ^ ij.1 / (ij.1.factorial : ℂ)) * c₁ ij.1) *
              (((((1 - t : ℝ) : ℂ) * u) ^ ij.2 / (ij.2.factorial : ℂ)) * c₂ ij.2)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ij ∈ Finset.antidiagonal n, (C₁ * C₂) * (‖u‖ / r) ^ n := by
          refine sum_le_sum fun ij hij ↦ ?_
          have hsum_n : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
          rw [norm_mul, norm_mul, norm_mul, norm_div, norm_div, norm_pow, norm_pow, norm_mul,
            norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht0,
            Real.norm_of_nonneg ht1, Complex.norm_natCast, Complex.norm_natCast]
          have h1p : (t * ‖u‖) ^ ij.1 ≤ ‖u‖ ^ ij.1 := by
            rw [mul_pow]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht0 ht.2)
          have h2p : ((1 - t) * ‖u‖) ^ ij.2 ≤ ‖u‖ ^ ij.2 := by
            rw [mul_pow]
            exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht1 (by linarith))
          have hle1 : (t * ‖u‖) ^ ij.1 * (‖c₁ ij.1‖ / (ij.1.factorial : ℝ)) ≤
              ‖u‖ ^ ij.1 * (C₁ / r ^ ij.1) :=
            mul_le_mul h1p (hterm₁ ij.1) (by positivity) (by positivity)
          have hle2 : ((1 - t) * ‖u‖) ^ ij.2 * (‖c₂ ij.2‖ / (ij.2.factorial : ℝ)) ≤
              ‖u‖ ^ ij.2 * (C₂ / r ^ ij.2) :=
            mul_le_mul h2p (hterm₂ ij.2) (by positivity) (by positivity)
          calc ((t * ‖u‖) ^ ij.1 / (ij.1.factorial : ℝ) * ‖c₁ ij.1‖) *
                (((1 - t) * ‖u‖) ^ ij.2 / (ij.2.factorial : ℝ) * ‖c₂ ij.2‖)
              = ((t * ‖u‖) ^ ij.1 * (‖c₁ ij.1‖ / (ij.1.factorial : ℝ))) *
                (((1 - t) * ‖u‖) ^ ij.2 * (‖c₂ ij.2‖ / (ij.2.factorial : ℝ))) := by ring
            _ ≤ (‖u‖ ^ ij.1 * (C₁ / r ^ ij.1)) * (‖u‖ ^ ij.2 * (C₂ / r ^ ij.2)) :=
                mul_le_mul hle1 hle2 (by positivity) (by positivity)
            _ = (C₁ * C₂) * (‖u‖ / r) ^ n := by
                rw [← hsum_n, pow_add, div_pow, div_pow]; ring
      _ = (C₁ * C₂) * ((n + 1 : ℝ) * (‖u‖ / r) ^ n) := by
          rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]; push_cast; ring
  have hF_hasSum : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      HasSum (fun n : ℕ ↦ F n t) (B₁ ((t : ℂ) * u) * B₂ (((1 - t : ℝ) : ℂ) * u)) := by
    refine ae_of_all _ fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hns : ∀ (c : ℕ → ℂ) (C : ℝ) (s : ℝ), 0 ≤ s → s ≤ 1 →
        (∀ k : ℕ, ‖c k‖ / (k.factorial : ℝ) ≤ C / r ^ k) →
        Summable (fun k : ℕ ↦ ‖(((s : ℂ) * u) ^ k / (k.factorial : ℂ)) * c k‖) := by
      intro c C s hs0 hs1 htc
      refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (by positivity) hq).mul_left C)
      rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0,
        Complex.norm_natCast]
      have hsp : (s * ‖u‖) ^ k ≤ ‖u‖ ^ k := by
        rw [mul_pow]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hs0 hs1)
      calc (s * ‖u‖) ^ k / (k.factorial : ℝ) * ‖c k‖
          = (s * ‖u‖) ^ k * (‖c k‖ / (k.factorial : ℝ)) := by ring
        _ ≤ ‖u‖ ^ k * (C / r ^ k) := mul_le_mul hsp (htc k) (by positivity) (by positivity)
        _ = C * (‖u‖ / r) ^ k := by rw [div_pow]; ring
    have hns1 := hns c₁ C₁ t ht0 ht.2 hterm₁
    have hns2 := hns c₂ C₂ (1 - t) ht1 (by linarith) hterm₂
    have hs1 := hr₁.2.2.2.2.1 ((t : ℂ) * u) (by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      exact (mul_le_of_le_one_left (norm_nonneg u) ht.2).trans_lt hu)
    have hs2 := hr₂.2.2.2.2.1 (((1 - t : ℝ) : ℂ) * u) (by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht1]
      exact (mul_le_of_le_one_left (norm_nonneg u) (by linarith)).trans_lt hu)
    rw [← hs1.tsum_eq, ← hs2.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hns1 hns2]
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hns1 hns2).of_norm.hasSum
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence bound
    (fun n ↦ (Continuous.aestronglyMeasurable (by dsimp [F]; fun_prop))) hF_bound
    (ae_of_all _ hbound_sum)
    (by
      change IntervalIntegrable (fun _ : ℝ ↦ ∑' n : ℕ, (C₁ * C₂) * ((n + 1 : ℝ) * (‖u‖ / r) ^ n))
        volume 0 1
      exact intervalIntegrable_const)
    hF_hasSum
  refine (hdom.mul_left u).congr_fun fun n ↦ ?_
  have hint_n : (∫ t in (0 : ℝ)..1, F n t) =
      (u ^ n / ((n + 1).factorial : ℂ)) * (∑ ij ∈ Finset.antidiagonal n, c₁ ij.1 * c₂ ij.2) := by
    dsimp [F]
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable _ _]
    have hterm_eq : ∀ ij ∈ Finset.antidiagonal n,
        (∫ t in (0 : ℝ)..1,
          ((((t : ℂ) * u) ^ ij.1 / (ij.1.factorial : ℂ)) * c₁ ij.1) *
          (((((1 - t : ℝ) : ℂ) * u) ^ ij.2 / (ij.2.factorial : ℂ)) * c₂ ij.2)) =
        (u ^ n / ((n + 1).factorial : ℂ)) * (c₁ ij.1 * c₂ ij.2) := by
      intro ij hij
      have hsum_n : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
      have hfac1 : (ij.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ij.1.factorial_ne_zero
      have hfac2 : (ij.2.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ij.2.factorial_ne_zero
      have hrew : (fun t : ℝ ↦
          ((((t : ℂ) * u) ^ ij.1 / (ij.1.factorial : ℂ)) * c₁ ij.1) *
          (((((1 - t : ℝ) : ℂ) * u) ^ ij.2 / (ij.2.factorial : ℂ)) * c₂ ij.2)) =
          fun t : ℝ ↦
            ((u ^ ij.1 * u ^ ij.2) / ((ij.1.factorial : ℂ) * (ij.2.factorial : ℂ)) *
              (c₁ ij.1 * c₂ ij.2)) * ((t : ℂ) ^ ij.1 * ((1 - t : ℝ) : ℂ) ^ ij.2) := by
        ext t; rw [mul_pow, mul_pow]; ring
      rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral_pow_mul_one_sub_pow,
        ← pow_add, hsum_n]
      field_simp [hfac1, hfac2]
    rw [sum_congr rfl hterm_eq, ← mul_sum]
  rw [hint_n, pow_succ']; ring

/-- **Cauchy-product closure of `IsStripBorelRep`**: the Borel differential convolution
`borelConvolution B₁ B₂` is a strip-holomorphic Borel representation of the Cauchy product of
`c₁` and `c₂` on any shrunken strip `0 < δ' < δ` with any larger exponential rate
`σ' > max σ₁ σ₂`. -/
theorem IsStripBorelRep.borelConvolution {c₁ c₂ : ℕ → ℂ} {B₁ B₂ : ℂ → ℂ}
    {δ δ' M₁ σ₁ M₂ σ₂ σ' : ℝ}
    (h₁ : IsStripBorelRep c₁ B₁ δ M₁ σ₁) (h₂ : IsStripBorelRep c₂ B₂ δ M₂ σ₂)
    (hδ'0 : 0 < δ') (hδ' : δ' < δ) (hσ' : max σ₁ σ₂ < σ') :
    ∃ M' ≥ 0, IsStripBorelRep
      (fun n ↦ ∑ ij ∈ Finset.antidiagonal n, c₁ ij.1 * c₂ ij.2)
      (Asymptotics.borelConvolution B₁ B₂) δ' M' σ' := by
  have hr₁ := isStripBorelRep_iff.mp h₁
  have hr₂ := isStripBorelRep_iff.mp h₂
  let g : ℂ → ℂ := fun u ↦ ∫ t in (0 : ℝ)..1, B₁ ((t : ℂ) * u) * B₂ (((1 - t : ℝ) : ℂ) * u)
  have hg_diff : DifferentiableOn ℂ g (borelStrip δ) :=
    differentiableOn_borelRawConv hr₁.1 hr₁.2.2.2.1 hr₂.2.2.2.1
  have hσ_nonneg : 0 ≤ max σ₁ σ₂ := le_max_of_le_left hr₁.2.2.1
  obtain ⟨M', hM'0, hbound⟩ := norm_deriv_mul_id_le_on_borelStrip hδ' (mul_nonneg hr₁.2.1 hr₂.2.1)
    hσ_nonneg hσ' hg_diff fun _ hu ↦ norm_borelRawConv_le h₁ h₂ hu
  have hdiff : DifferentiableOn ℂ (Asymptotics.borelConvolution B₁ B₂) (borelStrip δ') := by
    rw [show Asymptotics.borelConvolution B₁ B₂ = deriv (fun u ↦ u * g u) from
      funext (borelConvolution_apply B₁ B₂)]
    exact ((differentiableOn_id.mul hg_diff).deriv (isOpen_borelStrip δ)).mono
      (borelStrip_mono hδ'.le)
  let d : ℕ → ℂ := fun n ↦
    if n = 0 then 0 else ∑ ij ∈ Finset.antidiagonal (n - 1), c₁ ij.1 * c₂ ij.2
  have hd_sum : ∀ u ∈ Metric.ball (0 : ℂ) δ,
      HasSum (fun n : ℕ ↦ (u ^ n / (n.factorial : ℂ)) * d n) (u * g u) := fun u hu ↦
    (hasSum_nat_add_iff' 1).mp (by simpa [d, g] using hasSum_borelRawConv_ball h₁ h₂ hu)
  refine ⟨M', hM'0, isStripBorelRep_iff.mpr ⟨hδ'0, hM'0, hσ_nonneg.trans hσ'.le, hdiff,
    fun w hw ↦ ?_, fun w hw ↦ by simpa [borelConvolution_apply, g] using hbound w hw⟩⟩
  rw [borelConvolution_apply]
  exact (hasSum_deriv_borelSeries_ball hr₁.1 hd_sum w
    (Metric.ball_subset_ball hδ'.le hw)).congr_fun fun _ ↦ by simp [d]

private lemma integrable_laplace_conv_kernel {c₁ c₂ : ℕ → ℂ} {B₁ B₂ : ℂ → ℂ}
    {δ M₁ σ₁ M₂ σ₂ : ℝ} {w : ℂ}
    (h₁ : IsStripBorelRep c₁ B₁ δ M₁ σ₁) (h₂ : IsStripBorelRep c₂ B₂ δ M₂ σ₂)
    (hw : max σ₁ σ₂ < w.re) :
    Integrable (Function.uncurry fun u ξ : ℝ ↦
      (Ioi u).indicator (fun t : ℝ ↦ Complex.exp (-w * t) * (B₁ (u : ℂ) * B₂ ((t - u : ℝ) : ℂ))) ξ)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hr₁ := isStripBorelRep_iff.mp h₁
  have hr₂ := isStripBorelRep_iff.mp h₂
  have hexp_split : ∀ u v : ℝ,
      Complex.exp (-w * ((v + u : ℝ) : ℂ)) * (B₁ (u : ℂ) * B₂ (v : ℂ)) =
        (Complex.exp (-w * u) * B₁ (u : ℂ)) * (Complex.exp (-w * v) * B₂ (v : ℂ)) := by
    intro u v
    have hadd : Complex.exp (-w * ((v + u : ℝ) : ℂ)) =
        Complex.exp (-w * u) * Complex.exp (-w * v) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hadd]; ring
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hw
    linarith [le_max_of_le_left (c := σ₂) hr₁.2.2.1]
  have hi1 : IntegrableOn (fun u : ℝ ↦ Complex.exp (-w * u) * B₁ (u : ℂ)) (Ioi 0) :=
    (integrableOn_cexp_neg_div_mul_of_exp_bound (z := w⁻¹) h₁.aestronglyMeasurable_ofReal
      (fun _ hξ ↦ h₁.norm_ofReal_le hξ.le)
      ⟨inv_ne_zero hw0, by simpa using (le_max_left _ _).trans_lt hw⟩).congr_fun
      (fun ξ _ ↦ by simp [div_eq_mul_inv, mul_comm]) measurableSet_Ioi
  have hi2 : IntegrableOn (fun v : ℝ ↦ Complex.exp (-w * v) * B₂ (v : ℂ)) (Ioi 0) :=
    (integrableOn_cexp_neg_div_mul_of_exp_bound (z := w⁻¹) h₂.aestronglyMeasurable_ofReal
      (fun _ hξ ↦ h₂.norm_ofReal_le hξ.le)
      ⟨inv_ne_zero hw0, by simpa using (le_max_right _ _).trans_lt hw⟩).congr_fun
      (fun ξ _ ↦ by simp [div_eq_mul_inv, mul_comm]) measurableSet_Ioi
  have hK_meas : AEStronglyMeasurable (Function.uncurry fun u ξ : ℝ ↦
      (Ioi u).indicator (fun t : ℝ ↦ Complex.exp (-w * t) * (B₁ (u : ℂ) * B₂ ((t - u : ℝ) : ℂ))) ξ)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
          Complex.exp (-w * p.2) * (B₁ (p.1 : ℂ) * B₂ ((p.2 - p.1 : ℝ) : ℂ)))
        ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∩ {p : ℝ × ℝ | p.1 < p.2}) := by
      have h1c : ContinuousOn (fun p : ℝ × ℝ ↦ B₁ (p.1 : ℂ))
          ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∩ {p : ℝ × ℝ | p.1 < p.2}) := by
        refine hr₁.2.2.2.1.continuousOn.comp
          (Complex.continuous_ofReal.comp continuous_fst).continuousOn ?_
        intro p hp
        exact ofReal_mem_borelStrip hr₁.1 hp.1.1.le
      have h2c : ContinuousOn (fun p : ℝ × ℝ ↦ B₂ ((p.2 - p.1 : ℝ) : ℂ))
          ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∩ {p : ℝ × ℝ | p.1 < p.2}) := by
        refine hr₂.2.2.2.1.continuousOn.comp
          (Complex.continuous_ofReal.comp (continuous_snd.sub continuous_fst)).continuousOn ?_
        intro p hp
        exact ofReal_mem_borelStrip hr₂.1 (sub_pos.mpr hp.2).le
      exact (Continuous.continuousOn (by fun_prop)).mul (h1c.mul h2c)
    rw [Measure.prod_restrict]
    have hbase : AEStronglyMeasurable
        (((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∩ {p : ℝ × ℝ | p.1 < p.2}).indicator
          (fun q : ℝ × ℝ ↦ Complex.exp (-w * q.2) * (B₁ (q.1 : ℂ) * B₂ ((q.2 - q.1 : ℝ) : ℂ))))
        (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
      rw [aestronglyMeasurable_indicator_iff
        ((measurableSet_Ioi.prod measurableSet_Ioi).inter hset), Measure.restrict_restrict
        ((measurableSet_Ioi.prod measurableSet_Ioi).inter hset),
        Set.inter_right_comm, Set.inter_self]
      exact hcont.aestronglyMeasurable ((measurableSet_Ioi.prod measurableSet_Ioi).inter hset)
    refine hbase.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    by_cases hlt : p.1 < p.2
    · simp [Function.uncurry, Set.indicator_of_mem, hp, hlt]
    · simp [Function.uncurry, Set.indicator_of_notMem, hlt]
  rw [integrable_prod_iff hK_meas]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have h2' : IntegrableOn (fun v : ℝ ↦ (Complex.exp (-w * u) * B₁ (u : ℂ)) *
        (Complex.exp (-w * v) * B₂ (v : ℂ))) (Ioi 0) :=
      hi2.const_mul (Complex.exp (-w * u) * B₁ (u : ℂ))
    have hsub := ((measurePreserving_sub_right volume u).integrableOn_comp_preimage
      (measurableEmbedding_subRight u) (s := Ioi 0)).mpr h2'
    have hpre : (· - u) ⁻¹' Ioi (0 : ℝ) = Ioi u := by ext t; simp
    rw [hpre] at hsub
    have hshift_int : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-w * t) * (B₁ (u : ℂ) * B₂ ((t - u : ℝ) : ℂ))) (Ioi u) :=
      hsub.congr_fun (fun t _ ↦ by
        dsimp only [Function.comp_apply]
        simpa [sub_add_cancel] using (hexp_split u (t - u)).symm) measurableSet_Ioi
    change Integrable ((Ioi u).indicator
      (fun t : ℝ ↦ Complex.exp (-w * t) * (B₁ (u : ℂ) * B₂ ((t - u : ℝ) : ℂ))))
      (volume.restrict (Ioi (0 : ℝ)))
    rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left hu.le]
    exact hshift_int
  · refine (hi1.norm.mul_const (∫ v in Ioi (0 : ℝ), ‖Complex.exp (-w * v) * B₂ (v : ℂ)‖)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    change ‖Complex.exp (-w * u) * B₁ (u : ℂ)‖ *
        (∫ v in Ioi (0 : ℝ), ‖Complex.exp (-w * v) * B₂ (v : ℂ)‖) =
      ∫ y in Ioi (0 : ℝ), ‖(Ioi u).indicator
        (fun t : ℝ ↦ Complex.exp (-w * t) * (B₁ (u : ℂ) * B₂ ((t - u : ℝ) : ℂ))) y‖
    have hind_eq : (∫ y in Ioi (0 : ℝ), ‖(Ioi u).indicator
          (fun t : ℝ ↦ Complex.exp (-w * t) * (B₁ (u : ℂ) * B₂ ((t - u : ℝ) : ℂ))) y‖) =
        ∫ t in Ioi u, ‖Complex.exp (-w * t) * (B₁ (u : ℂ) * B₂ ((t - u : ℝ) : ℂ))‖ := by
      simp_rw [norm_indicator_eq_indicator_norm]
      rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hu.le]
    rw [hind_eq]
    have hmp := (measurePreserving_add_right volume u).setIntegral_preimage_emb
      (measurableEmbedding_addRight u)
      (fun t : ℝ ↦ ‖Complex.exp (-w * t) * (B₁ (u : ℂ) * B₂ ((t - u : ℝ) : ℂ))‖) (Ioi u)
    have hpre : (· + u) ⁻¹' Ioi u = Ioi (0 : ℝ) := by ext v; simp
    rw [hpre] at hmp
    rw [← hmp]
    have hfac : (fun v : ℝ ↦ ‖Complex.exp (-w * ((v + u : ℝ) : ℂ)) *
          (B₁ (u : ℂ) * B₂ ((v + u - u : ℝ) : ℂ))‖) =
        fun v : ℝ ↦ ‖Complex.exp (-w * u) * B₁ (u : ℂ)‖ *
          ‖Complex.exp (-w * v) * B₂ (v : ℂ)‖ := by
      ext v; rw [add_sub_cancel_right, hexp_split u v, norm_mul]
    rw [hfac, integral_const_mul]

/-- **Borel--Laplace product theorem**: for any two strip-holomorphic Borel representations
`B₁, B₂` of exponential types `σ₁, σ₂`,
`borelLaplaceSumℂ (borelConvolution B₁ B₂) z = borelLaplaceSumℂ B₁ z * borelLaplaceSumℂ B₂ z`
at every point `z ∈ laplaceHalfPlane (max σ₁ σ₂)`. -/
theorem borelLaplaceSumℂ_borelConvolution {c₁ c₂ : ℕ → ℂ} {B₁ B₂ : ℂ → ℂ}
    {δ M₁ σ₁ M₂ σ₂ : ℝ}
    (h₁ : IsStripBorelRep c₁ B₁ δ M₁ σ₁) (h₂ : IsStripBorelRep c₂ B₂ δ M₂ σ₂)
    {z : ℂ} (hz : z ∈ laplaceHalfPlane (max σ₁ σ₂)) :
    borelLaplaceSumℂ (borelConvolution B₁ B₂) z =
      borelLaplaceSumℂ B₁ z * borelLaplaceSumℂ B₂ z := by
  have hr₁ := isStripBorelRep_iff.mp h₁
  have hr₂ := isStripBorelRep_iff.mp h₂
  set w : ℂ := z⁻¹
  have hw : max σ₁ σ₂ < w.re := hz.2
  set σ' : ℝ := (max σ₁ σ₂ + w.re) / 2
  have hσσ' : max σ₁ σ₂ < σ' := by dsimp [σ']; linarith
  have hσ'w : σ' < w.re := by dsimp [σ']; linarith
  let g : ℂ → ℂ := fun u ↦
    u * ∫ t in (0 : ℝ)..1, B₁ ((t : ℂ) * u) * B₂ (((1 - t : ℝ) : ℂ) * u)
  have hg_diff : DifferentiableOn ℂ g (borelStrip δ) :=
    differentiableOn_id.mul (differentiableOn_borelRawConv hr₁.1 hr₁.2.2.2.1 hr₂.2.2.2.1)
  obtain ⟨M', _, hconv⟩ := h₁.borelConvolution h₂ (half_pos hr₁.1) (half_lt_self hr₁.1) hσσ'
  have hg_exp : ∀ ξ ≥ (0 : ℝ),
      ‖g (ξ : ℂ)‖ ≤ ((σ' - max σ₁ σ₂)⁻¹ * (M₁ * M₂)) * Real.exp (σ' * ξ) := by
    intro ξ hξ
    have hint_le : ‖∫ t in (0 : ℝ)..1,
          B₁ ((t : ℂ) * (ξ : ℂ)) * B₂ (((1 - t : ℝ) : ℂ) * (ξ : ℂ))‖ ≤
        (M₁ * M₂) * Real.exp (max σ₁ σ₂ * ξ) := by
      simpa [Complex.norm_real, Real.norm_of_nonneg hξ] using
        norm_borelRawConv_le h₁ h₂ (ofReal_mem_borelStrip hr₁.1 hξ)
    dsimp [g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hξ]
    have hrate : 0 < σ' - max σ₁ σ₂ := sub_pos.mpr hσσ'
    have hM₁0 : 0 ≤ M₁ := hr₁.2.1
    have hM₂0 : 0 ≤ M₂ := hr₂.2.1
    have hξ_exp : ξ ≤ (σ' - max σ₁ σ₂)⁻¹ * Real.exp ((σ' - max σ₁ σ₂) * ξ) :=
      (le_inv_mul_iff₀ hrate).mpr (by linarith [Real.add_one_le_exp ((σ' - max σ₁ σ₂) * ξ)])
    calc ξ * ‖∫ t in (0 : ℝ)..1, B₁ ((t : ℂ) * (ξ : ℂ)) * B₂ (((1 - t : ℝ) : ℂ) * (ξ : ℂ))‖
        ≤ ((σ' - max σ₁ σ₂)⁻¹ * Real.exp ((σ' - max σ₁ σ₂) * ξ)) *
            ((M₁ * M₂) * Real.exp (max σ₁ σ₂ * ξ)) :=
          mul_le_mul hξ_exp hint_le (norm_nonneg _) (by positivity)
      _ = ((σ' - max σ₁ σ₂)⁻¹ * (M₁ * M₂)) * Real.exp (σ' * ξ) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
  have hibp := integral_cexp_neg_mul_deriv_of_zero (w := w) (half_pos hr₁.1)
    (hg_diff.mono (borelStrip_mono (half_lt_self hr₁.1).le)) (by simp [g]) hg_exp
    (fun ξ hξ ↦ by simpa [borelConvolution_apply, g] using hconv.norm_ofReal_le hξ) hσ'w
  have hLHS : borelLaplaceSumℂ (borelConvolution B₁ B₂) z =
      w ^ 2 * ∫ ξ in Ioi (0 : ℝ), Complex.exp (-w * ξ) * g (ξ : ℂ) := by
    rw [borelLaplaceSumℂ_apply]
    have heq : (fun ξ : ℝ ↦ Complex.exp (-((ξ : ℂ) / z)) * borelConvolution B₁ B₂ (ξ : ℂ)) =
        fun ξ : ℝ ↦ Complex.exp (-w * ξ) * deriv g (ξ : ℂ) := by
      ext ξ; simp [borelConvolution_apply, g, w, div_eq_mul_inv, mul_comm]
    rw [heq, hibp]; dsimp [w]; ring
  have hg_conv : ∀ ξ > (0 : ℝ),
      g (ξ : ℂ) = ∫ s in (0 : ℝ)..ξ, B₁ (s : ℂ) * B₂ ((ξ - s : ℝ) : ℂ) := by
    intro ξ _
    dsimp [g]
    have hsub := intervalIntegral.smul_integral_comp_mul_right
      (f := fun s : ℝ ↦ B₁ (s : ℂ) * B₂ ((ξ - s : ℝ) : ℂ)) (a := (0 : ℝ)) (b := 1) ξ
    have hrew : (fun t : ℝ ↦ B₁ ((t : ℂ) * (ξ : ℂ)) * B₂ (((1 - t : ℝ) : ℂ) * (ξ : ℂ))) =
        fun t : ℝ ↦ B₁ ((t * ξ : ℝ) : ℂ) * B₂ ((ξ - t * ξ : ℝ) : ℂ) := by
      ext t; push_cast; ring_nf
    rw [hrew, ← Complex.real_smul]; simpa [zero_mul, one_mul] using hsub
  have hexp_split : ∀ u v : ℝ,
      Complex.exp (-w * ((v + u : ℝ) : ℂ)) * (B₁ (u : ℂ) * B₂ (v : ℂ)) =
        (Complex.exp (-w * u) * B₁ (u : ℂ)) * (Complex.exp (-w * v) * B₂ (v : ℂ)) := by
    intro u v
    have hadd : Complex.exp (-w * ((v + u : ℝ) : ℂ)) =
        Complex.exp (-w * u) * Complex.exp (-w * v) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hadd]; ring
  let K : ℝ → ℝ → ℂ := fun u ξ ↦
    (Ioi u).indicator (fun t : ℝ ↦ Complex.exp (-w * t) * (B₁ (u : ℂ) * B₂ ((t - u : ℝ) : ℂ))) ξ
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    integrable_laplace_conv_kernel h₁ h₂ hw
  have hL_eval : (∫ u in Ioi (0 : ℝ), ∫ ξ in Ioi (0 : ℝ), K u ξ) =
      (∫ u in Ioi (0 : ℝ), Complex.exp (-w * u) * B₁ (u : ℂ)) *
      (∫ v in Ioi (0 : ℝ), Complex.exp (-w * v) * B₂ (v : ℂ)) := by
    have hinner : ∀ u ∈ Ioi (0 : ℝ),
        (∫ ξ in Ioi (0 : ℝ), K u ξ) =
          (Complex.exp (-w * u) * B₁ (u : ℂ)) *
            ∫ v in Ioi (0 : ℝ), Complex.exp (-w * v) * B₂ (v : ℂ) := by
      intro u (hu : 0 < u)
      dsimp [K]
      rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hu.le]
      have hmp := (measurePreserving_add_right volume u).setIntegral_preimage_emb
        (measurableEmbedding_addRight u)
        (fun t : ℝ ↦ Complex.exp (-w * t) * (B₁ (u : ℂ) * B₂ ((t - u : ℝ) : ℂ))) (Ioi u)
      have hpre : (· + u) ⁻¹' Ioi u = Ioi (0 : ℝ) := by ext v; simp
      rw [hpre] at hmp
      rw [← hmp]
      have hfac : (fun v : ℝ ↦ Complex.exp (-w * ((v + u : ℝ) : ℂ)) *
            (B₁ (u : ℂ) * B₂ ((v + u - u : ℝ) : ℂ))) =
          fun v : ℝ ↦ (Complex.exp (-w * u) * B₁ (u : ℂ)) *
            (Complex.exp (-w * v) * B₂ (v : ℂ)) := by
        ext v; rw [add_sub_cancel_right, hexp_split u v]
      rw [hfac, integral_const_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const]
  have hR_eval : (∫ ξ in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), K u ξ) =
      ∫ ξ in Ioi (0 : ℝ), Complex.exp (-w * ξ) * g (ξ : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ ?_
    rw [hg_conv ξ hξ, ← intervalIntegral.integral_const_mul]
    have hrew : (fun u : ℝ ↦ K u ξ) =
        (Iio ξ).indicator (fun u : ℝ ↦
          Complex.exp (-w * ξ) * (B₁ (u : ℂ) * B₂ ((ξ - u : ℝ) : ℂ))) := by
      ext u
      by_cases hlt : u < ξ
      · simp [K, Set.indicator_of_mem, hlt]
      · simp [K, Set.indicator_of_notMem, hlt]
    rw [hrew, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hξ.le]
  rw [hLHS, ← hR_eval, ← integral_integral_swap hK_int, hL_eval, borelLaplaceSumℂ_apply,
    borelLaplaceSumℂ_apply]
  have heq1 : (fun ξ : ℝ ↦ Complex.exp (-((ξ : ℂ) / z)) * B₁ (ξ : ℂ)) =
      fun ξ : ℝ ↦ Complex.exp (-w * ξ) * B₁ (ξ : ℂ) := by
    ext ξ; simp [w, div_eq_mul_inv, mul_comm]
  have heq2 : (fun ξ : ℝ ↦ Complex.exp (-((ξ : ℂ) / z)) * B₂ (ξ : ℂ)) =
      fun ξ : ℝ ↦ Complex.exp (-w * ξ) * B₂ (ξ : ℂ) := by
    ext ξ; simp [w, div_eq_mul_inv, mul_comm]
  rw [heq1, heq2]; dsimp [w]; ring

end BorelConvolution

/-! ### Algebraic Differential Polynomials and Borel's Theorem -/

section BorelAlgebraicODE

/-- Formal evaluation of an algebraic differential polynomial
$F(X, Y_0, Y_1, \dots, Y_m) \in R[X_0, \dots, X_{m+1}]$ at a formal power series
$p \in R\llbracket X \rrbracket$, substituting $X_0 \mapsto X$ and
$X_{i+1} \mapsto p^{(i)}$ (`PowerSeries.derivative^[i] p`). -/
noncomputable def evalFormalDiffPoly {R : Type*} [CommRing R] {m : ℕ}
    (F : MvPolynomial (Fin (m + 2)) R) (p : R⟦X⟧) : R⟦X⟧ :=
  MvPolynomial.eval₂ (PowerSeries.C (R := R))
    (Fin.cases PowerSeries.X (fun i : Fin (m + 1) ↦ PowerSeries.derivative^[i.val] p)) F

/-- Definitional unfolding of `evalFormalDiffPoly`. -/
lemma evalFormalDiffPoly_def {R : Type*} [CommRing R] {m : ℕ} :
    evalFormalDiffPoly (R := R) (m := m) = fun F p ↦
      MvPolynomial.eval₂ (PowerSeries.C (R := R))
        (Fin.cases PowerSeries.X (fun i : Fin (m + 1) ↦ PowerSeries.derivative^[i.val] p)) F :=
  rfl

/-- Constant evaluation formula for `evalFormalDiffPoly`. -/
@[simp, grind =]
lemma evalFormalDiffPoly_C {R : Type*} [CommRing R] {m : ℕ} (a : R) (p : R⟦X⟧) :
    evalFormalDiffPoly (MvPolynomial.C a : MvPolynomial (Fin (m + 2)) R) p = PowerSeries.C a := by
  simp [evalFormalDiffPoly]

/-- Independent-variable evaluation formula for `evalFormalDiffPoly`. -/
@[simp, grind =]
lemma evalFormalDiffPoly_X_zero {R : Type*} [CommRing R] {m : ℕ} (p : R⟦X⟧) :
    evalFormalDiffPoly (MvPolynomial.X (0 : Fin (m + 2)) : MvPolynomial (Fin (m + 2)) R) p =
      PowerSeries.X := by
  simp [evalFormalDiffPoly]

/-- Derivative-slot evaluation formula for `evalFormalDiffPoly`. -/
@[simp, grind =]
lemma evalFormalDiffPoly_X_succ {R : Type*} [CommRing R] {m : ℕ} (i : Fin (m + 1)) (p : R⟦X⟧) :
    evalFormalDiffPoly (MvPolynomial.X i.succ : MvPolynomial (Fin (m + 2)) R) p =
      PowerSeries.derivative^[i.val] p := by
  simp [evalFormalDiffPoly]

/-- Additivity of `evalFormalDiffPoly`. -/
@[simp, grind =]
lemma evalFormalDiffPoly_add {R : Type*} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (Fin (m + 2)) R) (p : R⟦X⟧) :
    evalFormalDiffPoly (F + G) p = evalFormalDiffPoly F p + evalFormalDiffPoly G p := by
  simp [evalFormalDiffPoly]

/-- Multiplicativity of `evalFormalDiffPoly`. -/
@[simp, grind =]
lemma evalFormalDiffPoly_mul {R : Type*} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (Fin (m + 2)) R) (p : R⟦X⟧) :
    evalFormalDiffPoly (F * G) p = evalFormalDiffPoly F p * evalFormalDiffPoly G p := by
  simp [evalFormalDiffPoly]

/-- Negation formula for `evalFormalDiffPoly`. -/
@[simp, grind =]
lemma evalFormalDiffPoly_neg {R : Type*} [CommRing R] {m : ℕ}
    (F : MvPolynomial (Fin (m + 2)) R) (p : R⟦X⟧) :
    evalFormalDiffPoly (-F) p = -evalFormalDiffPoly F p :=
  map_neg (MvPolynomial.eval₂Hom (PowerSeries.C (R := R)) _) F

/-- Subtraction formula for `evalFormalDiffPoly`. -/
@[simp, grind =]
lemma evalFormalDiffPoly_sub {R : Type*} [CommRing R] {m : ℕ}
    (F G : MvPolynomial (Fin (m + 2)) R) (p : R⟦X⟧) :
    evalFormalDiffPoly (F - G) p = evalFormalDiffPoly F p - evalFormalDiffPoly G p :=
  map_sub (MvPolynomial.eval₂Hom (PowerSeries.C (R := R)) _) F G

/-- Power formula for `evalFormalDiffPoly`. -/
@[simp, grind =]
lemma evalFormalDiffPoly_pow {R : Type*} [CommRing R] {m : ℕ}
    (F : MvPolynomial (Fin (m + 2)) R) (n : ℕ) (p : R⟦X⟧) :
    evalFormalDiffPoly (F ^ n) p = evalFormalDiffPoly F p ^ n := by
  simp [evalFormalDiffPoly]

/-- Analytic evaluation of an algebraic differential polynomial
$F(z, y, y', \dots, y^{(m)}) \in \mathbb{k}[X_0, \dots, X_{m+1}]$ at a function
$f : \mathbb{k} \to \mathbb{k}$ and point $z \in \mathbb{k}$, substituting $X_0 \mapsto z$ and
$X_{i+1} \mapsto f^{(i)}(z)$ (`iteratedDeriv i.val f z`). -/
noncomputable def evalAnalyticDiffPoly {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m : ℕ}
    (F : MvPolynomial (Fin (m + 2)) 𝕜) (f : 𝕜 → 𝕜) (z : 𝕜) : 𝕜 :=
  MvPolynomial.eval
    (Fin.cases z (fun i : Fin (m + 1) ↦ iteratedDeriv i.val f z)) F

/-- Definitional unfolding of `evalAnalyticDiffPoly`. -/
lemma evalAnalyticDiffPoly_def {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m : ℕ} :
    evalAnalyticDiffPoly (𝕜 := 𝕜) (m := m) = fun F f z ↦
      MvPolynomial.eval
        (Fin.cases z (fun i : Fin (m + 1) ↦ iteratedDeriv i.val f z)) F :=
  rfl

/-- Constant evaluation formula for `evalAnalyticDiffPoly`. -/
@[simp, grind =]
lemma evalAnalyticDiffPoly_C {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m : ℕ}
    (a : 𝕜) (f : 𝕜 → 𝕜) (z : 𝕜) :
    evalAnalyticDiffPoly (MvPolynomial.C a : MvPolynomial (Fin (m + 2)) 𝕜) f z = a := by
  simp [evalAnalyticDiffPoly]

/-- Independent-variable evaluation formula for `evalAnalyticDiffPoly`. -/
@[simp, grind =]
lemma evalAnalyticDiffPoly_X_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m : ℕ}
    (f : 𝕜 → 𝕜) (z : 𝕜) :
    evalAnalyticDiffPoly (MvPolynomial.X (0 : Fin (m + 2)) : MvPolynomial (Fin (m + 2)) 𝕜) f z =
      z := by
  simp [evalAnalyticDiffPoly]

/-- Derivative-slot evaluation formula for `evalAnalyticDiffPoly`. -/
@[simp, grind =]
lemma evalAnalyticDiffPoly_X_succ {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m : ℕ}
    (i : Fin (m + 1)) (f : 𝕜 → 𝕜) (z : 𝕜) :
    evalAnalyticDiffPoly (MvPolynomial.X i.succ : MvPolynomial (Fin (m + 2)) 𝕜) f z =
      iteratedDeriv i.val f z := by
  simp [evalAnalyticDiffPoly]

/-- Additivity of `evalAnalyticDiffPoly`. -/
@[simp, grind =]
lemma evalAnalyticDiffPoly_add {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m : ℕ}
    (F G : MvPolynomial (Fin (m + 2)) 𝕜) (f : 𝕜 → 𝕜) (z : 𝕜) :
    evalAnalyticDiffPoly (F + G) f z =
      evalAnalyticDiffPoly F f z + evalAnalyticDiffPoly G f z := by
  simp [evalAnalyticDiffPoly]

/-- Multiplicativity of `evalAnalyticDiffPoly`. -/
@[simp, grind =]
lemma evalAnalyticDiffPoly_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m : ℕ}
    (F G : MvPolynomial (Fin (m + 2)) 𝕜) (f : 𝕜 → 𝕜) (z : 𝕜) :
    evalAnalyticDiffPoly (F * G) f z =
      evalAnalyticDiffPoly F f z * evalAnalyticDiffPoly G f z := by
  simp [evalAnalyticDiffPoly]

/-- Negation formula for `evalAnalyticDiffPoly`. -/
@[simp, grind =]
lemma evalAnalyticDiffPoly_neg {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m : ℕ}
    (F : MvPolynomial (Fin (m + 2)) 𝕜) (f : 𝕜 → 𝕜) (z : 𝕜) :
    evalAnalyticDiffPoly (-F) f z = -evalAnalyticDiffPoly F f z := by
  simp [evalAnalyticDiffPoly]

/-- Subtraction formula for `evalAnalyticDiffPoly`. -/
@[simp, grind =]
lemma evalAnalyticDiffPoly_sub {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m : ℕ}
    (F G : MvPolynomial (Fin (m + 2)) 𝕜) (f : 𝕜 → 𝕜) (z : 𝕜) :
    evalAnalyticDiffPoly (F - G) f z =
      evalAnalyticDiffPoly F f z - evalAnalyticDiffPoly G f z := by
  simp [evalAnalyticDiffPoly]

/-- Power formula for `evalAnalyticDiffPoly`. -/
@[simp, grind =]
lemma evalAnalyticDiffPoly_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m : ℕ}
    (F : MvPolynomial (Fin (m + 2)) 𝕜) (n : ℕ) (f : 𝕜 → 𝕜) (z : 𝕜) :
    evalAnalyticDiffPoly (F ^ n) f z = evalAnalyticDiffPoly F f z ^ n := by
  simp [evalAnalyticDiffPoly]

/-- Holomorphy of `evalAnalyticDiffPoly F f` on an open set `U ⊆ ℂ` whenever `f` is holomorphic on
`U`. -/
theorem differentiableOn_evalAnalyticDiffPoly {m : ℕ} (F : MvPolynomial (Fin (m + 2)) ℂ)
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun z ↦ evalAnalyticDiffPoly F f z) U := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [differentiableOn_const]
  | add p q hp hq =>
    exact (hp.add hq).congr fun _ _ ↦ by simp
  | mul_X p j hp =>
    have hX : DifferentiableOn ℂ (fun z ↦ evalAnalyticDiffPoly (MvPolynomial.X j) f z) U := by
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp_rw [evalAnalyticDiffPoly_X_zero]
        exact differentiableOn_id
      · have hiter : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) U := by
          intro k
          induction k with
          | zero => simpa using hf
          | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv hU
        simpa [evalAnalyticDiffPoly_X_succ] using hiter i.val
    exact (hp.mul hX).congr fun _ _ ↦ by simp

/-- **Borel representation of algebraic differential polynomials**: if
$p \in \mathbb{C}\llbracket X \rrbracket$ admits a strip-holomorphic Borel representation $B$ on
`borelStrip δ` of exponential type $\sigma$, then for every algebraic differential polynomial
$F(z, y, y', \dots, y^{(m)})$, every $0 < \delta' < \delta$, and every $\sigma' > \sigma$, there
exist $M' \ge 0$ and a strip-holomorphic Borel representation $B_F$ of `evalFormalDiffPoly F p` on
`borelStrip δ'` of type $\sigma'$ whose Borel--Laplace sum equals
`evalAnalyticDiffPoly F (borelLaplaceSumℂ B)` on `laplaceHalfPlane σ'`. -/
theorem exists_isStripBorelRep_evalFormalDiffPoly {m : ℕ}
    (F : MvPolynomial (Fin (m + 2)) ℂ) {p : ℂ⟦X⟧} {B : ℂ → ℂ} {δ M σ : ℝ}
    (h : IsStripBorelRep (fun k ↦ PowerSeries.coeff k p) B δ M σ)
    {δ' σ' : ℝ} (hδ'0 : 0 < δ') (hδ' : δ' < δ) (hσσ' : σ < σ') :
    ∃ (M' : ℝ) (B_F : ℂ → ℂ), 0 ≤ M' ∧
      IsStripBorelRep (fun k ↦ PowerSeries.coeff k (evalFormalDiffPoly F p)) B_F δ' M' σ' ∧
      ∀ z ∈ laplaceHalfPlane σ',
        evalAnalyticDiffPoly F (borelLaplaceSumℂ B) z = borelLaplaceSumℂ B_F z := by
  have hr := isStripBorelRep_iff.mp h
  induction F using MvPolynomial.induction_on generalizing δ' σ' with
  | C a =>
    have hσ' : 0 ≤ σ' := hr.2.2.1.trans hσσ'.le
    refine ⟨‖a‖, fun _ ↦ a, norm_nonneg a, ?_, fun z hz ↦ ?_⟩
    · have hC : IsStripBorelRep (fun k ↦ PowerSeries.coeff k (PowerSeries.C a)) (fun _ ↦ a)
          δ' ‖a‖ σ' := by
        have hbase : IsStripBorelRep (fun k ↦ if k = 0 then a else 0) (fun _ ↦ a) δ' ‖a‖ σ' := by
          refine isStripBorelRep_iff.mpr ⟨hδ'0, norm_nonneg a, hσ', differentiableOn_const a,
            fun w _ ↦ ?_, fun w _ ↦ le_mul_of_one_le_right (norm_nonneg a)
              (Real.one_le_exp (mul_nonneg hσ' (norm_nonneg w)))⟩
          convert hasSum_ite_eq (0 : ℕ) a using 1
          ext k; cases k <;> simp
        convert hbase using 1
        ext k; simp [PowerSeries.coeff_C]
      simpa [evalFormalDiffPoly_C] using hC
    · rw [evalAnalyticDiffPoly_C, borelLaplaceSumℂ_const a (laplaceHalfPlane_mono hσ' hz)]
  | add P Q hP hQ =>
    obtain ⟨M₁, B₁, hM₁0, hrep₁, heval₁⟩ := hP hδ'0 hδ' hσσ'
    obtain ⟨M₂, B₂, hM₂0, hrep₂, heval₂⟩ := hQ hδ'0 hδ' hσσ'
    refine ⟨M₁ + M₂, B₁ + B₂, add_nonneg hM₁0 hM₂0, ?_, fun z hz ↦ ?_⟩
    · have hadd := hrep₁.add hrep₂
      simp only [max_self] at hadd
      convert hadd using 1
      ext k; simp [evalFormalDiffPoly_add]
    · rw [evalAnalyticDiffPoly_add, heval₁ z hz, heval₂ z hz,
        borelLaplaceSumℂ_add hrep₁.aestronglyMeasurable_ofReal
          (fun _ hξ ↦ hrep₁.norm_ofReal_le hξ.le) hrep₂.aestronglyMeasurable_ofReal
          (fun _ hξ ↦ hrep₂.norm_ofReal_le hξ.le) hz]
  | mul_X P j hP =>
    set δ₁ : ℝ := (δ' + δ) / 2
    set σ₁ : ℝ := (σ + σ') / 2
    have hδ₁0 : 0 < δ₁ := by dsimp [δ₁]; linarith
    have hδ'δ₁ : δ' < δ₁ := by dsimp [δ₁]; linarith
    have hδ₁δ : δ₁ < δ := by dsimp [δ₁]; linarith
    have hσσ₁ : σ < σ₁ := by dsimp [σ₁]; linarith
    have hσ₁σ' : σ₁ < σ' := by dsimp [σ₁]; linarith
    obtain ⟨M₁, B₁, _, hrep₁, heval₁⟩ := hP hδ₁0 hδ₁δ hσσ₁
    have hX_rep : ∃ (M₂ : ℝ) (B₂ : ℂ → ℂ),
        IsStripBorelRep (fun k ↦ PowerSeries.coeff k (evalFormalDiffPoly (MvPolynomial.X j) p))
          B₂ δ₁ M₂ σ₁ ∧
        ∀ z ∈ laplaceHalfPlane σ₁,
          evalAnalyticDiffPoly (MvPolynomial.X j) (borelLaplaceSumℂ B) z =
            borelLaplaceSumℂ B₂ z := by
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · have hσ₁ : 0 < σ₁ := lt_of_le_of_lt hr.2.2.1 hσσ₁
        refine ⟨σ₁⁻¹, id, ?_, fun z hz ↦ ?_⟩
        · have hX : IsStripBorelRep (fun k ↦ if k = 1 then (1 : ℂ) else 0) id δ₁ σ₁⁻¹ σ₁ := by
            refine isStripBorelRep_iff.mpr ⟨hδ₁0, by positivity, hσ₁.le, differentiableOn_id,
              fun w _ ↦ ?_, fun w _ ↦ by
                simpa using (le_inv_mul_iff₀ hσ₁).mpr
                  (by linarith [Real.add_one_le_exp (σ₁ * ‖w‖)])⟩
            dsimp only [id_eq]
            convert hasSum_ite_eq (1 : ℕ) w using 1
            ext k; rcases k with _ | _ | k <;> simp
          convert hX using 1
          ext k; simp [evalFormalDiffPoly_X_zero, PowerSeries.coeff_X]
        · rw [evalAnalyticDiffPoly_X_zero, borelLaplaceSumℂ_id (laplaceHalfPlane_mono hσ₁.le hz)]
      · obtain ⟨M₂, _, hiter⟩ := IsStripBorelRep.iterate_borelDeriv i.val h hδ₁0 hδ₁δ hσσ₁
        refine ⟨M₂, borelDeriv^[i.val] B, ?_, fun z hz ↦ ?_⟩
        · simpa [evalFormalDiffPoly_X_succ] using hiter
        · rw [evalAnalyticDiffPoly_X_succ,
            iteratedDeriv_borelLaplaceSumℂ i.val h (laplaceHalfPlane_mono hσσ₁.le hz)]
    obtain ⟨M₂, B₂, hrep₂, heval₂⟩ := hX_rep
    obtain ⟨M', hM'0, hconv⟩ := hrep₁.borelConvolution hrep₂ hδ'0 hδ'δ₁ (by simpa using hσ₁σ')
    refine ⟨M', borelConvolution B₁ B₂, hM'0, ?_, fun z hz ↦ ?_⟩
    · convert hconv using 1
      ext k; simp [evalFormalDiffPoly_mul, PowerSeries.coeff_mul]
    · have hz₁ : z ∈ laplaceHalfPlane σ₁ := laplaceHalfPlane_mono hσ₁σ'.le hz
      rw [evalAnalyticDiffPoly_mul, heval₁ z hz₁, heval₂ z hz₁,
        borelLaplaceSumℂ_borelConvolution hrep₁ hrep₂ (by simpa using hz₁)]

/-- **Borel's Theorem on Algebraic Differential Equations (complex form)**: if a formal power
series $p \in \mathbb{C}\llbracket X \rrbracket$ satisfies `evalFormalDiffPoly F p = 0` and admits
a strip-holomorphic Borel representation $B$ on `borelStrip δ` of exponential type $\sigma$, then:
1. $z \mapsto \mathcal{S} B(z)$ solves `evalAnalyticDiffPoly F (borelLaplaceSumℂ B) z = 0` for
   every $z \in \mathrm{laplaceHalfPlane}\,\sigma$,
2. $x \mapsto \mathcal{S} B(x)$ admits $p$'s coefficients as a uniform Gevrey-$1$ asymptotic
   expansion on $(0, (2\sigma + 1)^{-1})$, and
3. $x \mapsto \mathcal{S} B(x)$ admits $p$'s coefficients as an all-orders Poincaré asymptotic
   expansion as $x \to 0^+$. -/
theorem evalAnalyticDiffPoly_borelLaplaceSumℂ_eq_zero {m : ℕ}
    (F : MvPolynomial (Fin (m + 2)) ℂ) {p : ℂ⟦X⟧} {B : ℂ → ℂ} {δ M σ : ℝ}
    (h : IsStripBorelRep (fun k ↦ PowerSeries.coeff k p) B δ M σ)
    (hF : evalFormalDiffPoly F p = 0) :
    (∀ z ∈ laplaceHalfPlane σ, evalAnalyticDiffPoly F (borelLaplaceSumℂ B) z = 0) ∧
    HasGevreyExpansionOn 1 (Ioo 0 (2 * σ + 1)⁻¹)
      (fun x : ℝ ↦ borelLaplaceSumℂ B (x : ℂ)) (fun k ↦ PowerSeries.coeff k p) ∧
    HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k x ↦ x ^ k)
      (fun x : ℝ ↦ borelLaplaceSumℂ B (x : ℂ)) (fun k ↦ PowerSeries.coeff k p) := by
  have hr := isStripBorelRep_iff.mp h
  have hgev := h.hasGevreyExpansionOn_ofReal
  have hpoinc := hgev.hasAllOrdersPoincareExpansion_nhdsGT (inv_pos.mpr (by linarith [hr.2.2.1]))
  refine ⟨?_, hgev, hpoinc⟩
  obtain ⟨M', B_F, _, hrep_F, heval_F⟩ :=
    exists_isStripBorelRep_evalFormalDiffPoly F h (half_pos hr.1) (half_lt_self hr.1) (lt_add_one σ)
  have hBF_zero : EqOn B_F 0 (borelStrip (δ / 2)) :=
    hrep_F.eqOn_zero_of_coeff_eq_zero fun k ↦ by simp [hF]
  have hzero_gt : EqOn (fun z ↦ evalAnalyticDiffPoly F (borelLaplaceSumℂ B) z) 0
      (laplaceHalfPlane (σ + 1)) := by
    intro z hz
    dsimp only [Pi.zero_apply]
    rw [heval_F z hz, borelLaplaceSumℂ_apply]
    have hcongr : EqOn (fun ξ : ℝ ↦ Complex.exp (-((ξ : ℂ) / z)) * B_F (ξ : ℂ)) 0 (Ioi 0) :=
      fun ξ hξ ↦ by
        dsimp only [Pi.zero_apply]
        rw [hBF_zero (ofReal_mem_borelStrip (half_pos hr.1) hξ.le), Pi.zero_apply, mul_zero]
    have hint0 : (∫ ξ in Ioi (0 : ℝ), Complex.exp (-((ξ : ℂ) / z)) * B_F (ξ : ℂ)) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]; simp
    simp [hint0]
  have hdiff_F : DifferentiableOn ℂ (fun z ↦ evalAnalyticDiffPoly F (borelLaplaceSumℂ B) z)
      (laplaceHalfPlane σ) :=
    differentiableOn_evalAnalyticDiffPoly F (isOpen_laplaceHalfPlane σ)
      h.differentiableOn_borelLaplaceSumℂ
  have heq := eqOn_laplaceHalfPlane_of_eqOn_gt hdiff_F (differentiableOn_const 0) hzero_gt
  intro z hz
  exact heq hz

private lemma iteratedDeriv_ofReal_eq {f : ℂ → ℂ} {f_ℝ : ℝ → ℝ} {U : Set ℂ} {V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hf : DifferentiableOn ℂ f U)
    (hsub : ∀ x ∈ V, (x : ℂ) ∈ U) (hreal : ∀ x ∈ V, f (x : ℂ) = (f_ℝ x : ℂ)) :
    ∀ k : ℕ, ∀ x ∈ V, iteratedDeriv k f (x : ℂ) = ((iteratedDeriv k f_ℝ x : ℝ) : ℂ) := by
  intro k
  induction k generalizing f f_ℝ with
  | zero => intro x hx; simpa using hreal x hx
  | succ k ih =>
    have hd_real : ∀ x ∈ V, deriv f (x : ℂ) = ((deriv f_ℝ x : ℝ) : ℂ) := by
      intro x hx
      have hfd : HasDerivAt f (deriv f (x : ℂ)) (x : ℂ) :=
        (hf.differentiableAt (hU.mem_nhds (hsub x hx))).hasDerivAt
      have hev : (fun t : ℝ ↦ f (t : ℂ)) =ᶠ[𝓝 x] (fun t : ℝ ↦ (f_ℝ t : ℂ)) :=
        Eventually.mono (hV.mem_nhds hx) hreal
      have hreal_c : HasDerivAt (fun t : ℝ ↦ (f_ℝ t : ℂ)) (deriv f (x : ℂ)) x :=
        hfd.comp_ofReal.congr_of_eventuallyEq hev.symm
      have hreal_r : HasDerivAt f_ℝ (deriv f (x : ℂ)).re x :=
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hreal_c).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by simp)
      have him_zero : (deriv f (x : ℂ)).im = 0 := by
        have him : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (deriv f (x : ℂ)).im x :=
          (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hreal_c).congr_of_eventuallyEq
            (Eventually.of_forall fun t ↦ by simp)
        exact him.unique (hasDerivAt_const x 0)
      rw [hreal_r.deriv]
      exact Complex.ext (by simp) (by simp [him_zero])
    intro x hx
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    exact ih (hf.deriv hU) hd_real x hx

/-- **Borel's Theorem on Algebraic Differential Equations (real specialization)**: let
$F \in \mathbb{R}[X_0, \dots, X_{m+1}]$, let $p \in \mathbb{R}\llbracket X \rrbracket$ satisfy
`evalFormalDiffPoly F p = 0`, and let $B : \mathbb{C} \to \mathbb{C}$ be a strip-holomorphic
Borel representation of `p.map (algebraMap ℝ ℂ)` on `borelStrip δ` of exponential type $\sigma$
whose restriction to $[0, \infty)$ is real-valued, $B(\xi) = (B_{\mathbb{R}}(\xi) : \mathbb{C})$.
Then the real Borel--Laplace sum $f_{\mathbb{R}} = \mathcal{S}_{\mathbb{R}} B_{\mathbb{R}}$
satisfies `evalAnalyticDiffPoly F f_ℝ x = 0` for all $x \in (0, (2\sigma + 1)^{-1})$ and admits
$p$'s coefficients as a uniform Gevrey-$1$ and all-orders Poincaré asymptotic expansion as
$x \to 0^+$. -/
theorem evalAnalyticDiffPoly_borelLaplaceSum_eq_zero {m : ℕ}
    (F : MvPolynomial (Fin (m + 2)) ℝ) {p : ℝ⟦X⟧} {B : ℂ → ℂ} {B_ℝ : ℝ → ℝ} {δ M σ : ℝ}
    (h : IsStripBorelRep (fun k ↦ ((PowerSeries.coeff k p : ℝ) : ℂ)) B δ M σ)
    (hreal : ∀ ξ ≥ (0 : ℝ), B (ξ : ℂ) = (B_ℝ ξ : ℂ))
    (hF : evalFormalDiffPoly F p = 0) :
    (∀ x ∈ Ioo 0 (2 * σ + 1)⁻¹,
      evalAnalyticDiffPoly F (borelLaplaceSum B_ℝ) x = 0) ∧
    HasGevreyExpansionOn 1 (Ioo 0 (2 * σ + 1)⁻¹) (borelLaplaceSum B_ℝ)
      (fun k ↦ PowerSeries.coeff k p) ∧
    HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k x ↦ x ^ k) (borelLaplaceSum B_ℝ)
      (fun k ↦ PowerSeries.coeff k p) := by
  have hr := isStripBorelRep_iff.mp h
  let Fℂ : MvPolynomial (Fin (m + 2)) ℂ := MvPolynomial.map (algebraMap ℝ ℂ) F
  let pℂ : ℂ⟦X⟧ := PowerSeries.map (algebraMap ℝ ℂ) p
  have hpℂ : (fun k : ℕ ↦ PowerSeries.coeff k pℂ) =
      fun k ↦ ((PowerSeries.coeff k p : ℝ) : ℂ) := by
    ext k; simp [pℂ]
  have hrepℂ : IsStripBorelRep (fun k ↦ PowerSeries.coeff k pℂ) B δ M σ := by rwa [hpℂ]
  have hFℂ : evalFormalDiffPoly Fℂ pℂ = 0 := by
    have hmap_deriv : ∀ i : ℕ,
        PowerSeries.derivative^[i] (PowerSeries.map (algebraMap ℝ ℂ) p) =
          PowerSeries.map (algebraMap ℝ ℂ) (PowerSeries.derivative^[i] p) := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        ext k; simp [PowerSeries.coeff_derivative]
    have hcomm : evalFormalDiffPoly Fℂ pℂ =
        PowerSeries.map (algebraMap ℝ ℂ) (evalFormalDiffPoly F p) := by
      dsimp [evalFormalDiffPoly, Fℂ, pℂ]
      rw [MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂]
      congr 1
      · ext a; simp
      · funext j; refine Fin.cases (by simp) (fun i ↦ by simp [hmap_deriv i.val]) j
    rw [hcomm, hF, map_zero]
  have hmain := evalAnalyticDiffPoly_borelLaplaceSumℂ_eq_zero Fℂ hrepℂ hFℂ
  have hB_eq : ∀ x : ℝ, borelLaplaceSumℂ B (x : ℂ) = ((borelLaplaceSum B_ℝ x : ℝ) : ℂ) := by
    intro x
    rw [borelLaplaceSumℂ_ofReal, borelLaplaceSumℂ_apply, borelLaplaceSumℂ_apply]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ ?_
    rw [hreal ξ hξ.le, Complex.ofReal_re]
  have hiter_real : ∀ k : ℕ, ∀ x ∈ Ioo (0 : ℝ) (2 * σ + 1)⁻¹,
      iteratedDeriv k (borelLaplaceSumℂ B) (x : ℂ) =
        ((iteratedDeriv k (borelLaplaceSum B_ℝ) x : ℝ) : ℂ) :=
    iteratedDeriv_ofReal_eq (isOpen_laplaceHalfPlane σ) isOpen_Ioo
      hrepℂ.differentiableOn_borelLaplaceSumℂ
      (fun x hx ↦ ofReal_mem_laplaceHalfPlane hr.2.2.1 hx) (fun x _ ↦ hB_eq x)
  have hode_real : ∀ x ∈ Ioo (0 : ℝ) (2 * σ + 1)⁻¹,
      evalAnalyticDiffPoly F (borelLaplaceSum B_ℝ) x = 0 := by
    intro x hx
    have hz0 := hmain.1 (x : ℂ) (ofReal_mem_laplaceHalfPlane hr.2.2.1 hx)
    have hcast : ((evalAnalyticDiffPoly F (borelLaplaceSum B_ℝ) x : ℝ) : ℂ) =
        evalAnalyticDiffPoly Fℂ (borelLaplaceSumℂ B) (x : ℂ) := by
      have hmap : ∀ G : MvPolynomial (Fin (m + 2)) ℝ,
          ((evalAnalyticDiffPoly G (borelLaplaceSum B_ℝ) x : ℝ) : ℂ) =
            evalAnalyticDiffPoly (MvPolynomial.map (algebraMap ℝ ℂ) G)
              (borelLaplaceSumℂ B) (x : ℂ) := by
        intro G
        induction G using MvPolynomial.induction_on with
        | C a => simp
        | add P Q hP hQ => simp [hP, hQ]
        | mul_X P j hP =>
          rw [evalAnalyticDiffPoly_mul, Complex.ofReal_mul, hP, map_mul, evalAnalyticDiffPoly_mul,
            MvPolynomial.map_X]
          congr 1
          refine Fin.cases (by simp) (fun i ↦ by simp [hiter_real i.val x hx]) j
      exact hmap F
    exact Complex.ofReal_eq_zero.mp (hcast.trans hz0)
  have hgev_real : HasGevreyExpansionOn 1 (Ioo 0 (2 * σ + 1)⁻¹) (borelLaplaceSum B_ℝ)
      (fun k ↦ PowerSeries.coeff k p) := by
    obtain ⟨C, hC, A, hA, hb⟩ := hmain.2.1
    refine ⟨C, hC, A, hA, fun N x hx ↦ ?_⟩
    have hbx := hb N x hx
    dsimp only at hbx
    rw [hB_eq x] at hbx
    have hsum_cast : (∑ k ∈ range N, x ^ k • PowerSeries.coeff k pℂ) =
        (((∑ k ∈ range N, x ^ k • PowerSeries.coeff k p : ℝ)) : ℂ) := by
      push_cast
      refine sum_congr rfl fun k _ ↦ by simp [pℂ, Complex.real_smul]
    rw [hsum_cast, ← Complex.ofReal_sub, Complex.norm_real] at hbx
    exact hbx
  exact ⟨hode_real, hgev_real,
    hgev_real.hasAllOrdersPoincareExpansion_nhdsGT (inv_pos.mpr (by linarith [hr.2.2.1]))⟩

/-- Non-vacuity witness for Borel's algebraic ODE theorem: Euler's formal power series
$\hat{y}(X) = \sum_{k=0}^\infty (-1)^k k! X^k$ satisfies the algebraic ODE
$X^2 y' + (X + 1) y - 1 = 0$, and its Borel--Laplace sum $f(z) = \mathcal{S}((1 + w)^{-1})(z)$
solves $z^2 f'(z) + (z + 1) f(z) - 1 = 0$ on `laplaceHalfPlane 0`. -/
theorem evalAnalyticDiffPoly_eulerSeries_eq_zero :
    let F : MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 +
        (MvPolynomial.X 0 + 1) * MvPolynomial.X 1 - 1
    (∀ z ∈ laplaceHalfPlane 0,
      evalAnalyticDiffPoly F (borelLaplaceSumℂ (fun w : ℂ ↦ (1 + w)⁻¹)) z = 0) ∧
    HasGevreyExpansionOn 1 (Ioo 0 1)
      (fun x : ℝ ↦ borelLaplaceSumℂ (fun w : ℂ ↦ (1 + w)⁻¹) (x : ℂ))
      (fun k : ℕ ↦ (-1 : ℂ) ^ k * (k.factorial : ℂ)) := by
  intro F
  let p : ℂ⟦X⟧ := PowerSeries.mk fun k ↦ (-1 : ℂ) ^ k * (k.factorial : ℂ)
  have hp_rep : IsStripBorelRep (fun k ↦ PowerSeries.coeff k p)
      (fun w : ℂ ↦ (1 + w)⁻¹) (1 / 2) 2 0 := by
    simpa [p] using isStripBorelRep_eulerSeries
  have hp_ode : evalFormalDiffPoly F p = 0 := by
    have hcoeff_F : evalFormalDiffPoly F p =
        PowerSeries.X ^ 2 * PowerSeries.derivative p + (PowerSeries.X + 1) * p - 1 := by
      have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
      have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
      have hone : (1 : MvPolynomial (Fin 3) ℂ) = MvPolynomial.C 1 := rfl
      dsimp only [F]
      rw [evalFormalDiffPoly_sub, evalFormalDiffPoly_add, evalFormalDiffPoly_mul,
        evalFormalDiffPoly_pow, evalFormalDiffPoly_X_zero, h2, evalFormalDiffPoly_X_succ,
        evalFormalDiffPoly_mul, evalFormalDiffPoly_add, evalFormalDiffPoly_X_zero,
        hone, evalFormalDiffPoly_C, h1, evalFormalDiffPoly_X_succ]
      simp
    rw [hcoeff_F]
    ext k
    have hmulX : ∀ (q : ℂ⟦X⟧) (n : ℕ),
        PowerSeries.coeff (n + 1) (PowerSeries.X * q) = PowerSeries.coeff n q := fun q n ↦ by
      rw [mul_comm, PowerSeries.coeff_succ_mul_X]
    have hmulX0 : ∀ q : ℂ⟦X⟧, PowerSeries.coeff 0 (PowerSeries.X * q) = 0 := fun q ↦ by
      rw [mul_comm, PowerSeries.coeff_zero_mul_X]
    rw [map_sub, map_add, map_zero, sub_eq_zero]
    rcases k with _ | _ | k
    · simp [p, pow_two, mul_assoc, add_mul, hmulX0]
    · simp [p, pow_two, mul_assoc, add_mul, hmulX0, hmulX]
    · have hX2 : PowerSeries.coeff (k + 2) (PowerSeries.X ^ 2 * PowerSeries.derivative p) =
          PowerSeries.coeff k (PowerSeries.derivative p) := by
        rw [pow_two, mul_assoc, hmulX, hmulX]
      have hX1 : PowerSeries.coeff (k + 2) ((PowerSeries.X + 1) * p) =
          PowerSeries.coeff (k + 1) p + PowerSeries.coeff (k + 2) p := by
        rw [add_mul, one_mul, map_add, hmulX]
      rw [hX2, hX1, PowerSeries.coeff_derivative]
      simp only [p, PowerSeries.coeff_mk, PowerSeries.coeff_one,
        show k + 2 ≠ 0 from Nat.succ_ne_zero _, ↓reduceIte]
      rw [Nat.factorial_succ (k + 1), Nat.cast_mul, pow_succ (-1 : ℂ) (k + 1)]
      push_cast; ring
  have hmain := evalAnalyticDiffPoly_borelLaplaceSumℂ_eq_zero F hp_rep hp_ode
  refine ⟨hmain.1, ?_⟩
  simpa [p] using hmain.2.1

end BorelAlgebraicODE

end Asymptotics
