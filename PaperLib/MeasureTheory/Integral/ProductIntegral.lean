module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Scalar Product Integrals and Iterated Self-Integrals

This module develops the scalar Riemann product integral on compact real intervals `[a, b]`,
its multiplicative Fundamental Theorem of Calculus, stability under higher-order perturbations
inside the product factors, and the closed form for `n`-fold nested integrals of a single
integrand.

## Main definitions

* `MeasureTheory.riemannProductIntegralSeq f a b N`: the `N`-step Riemann product
  `∏ k ∈ Finset.range N, (1 + f (a + k * (b - a) / N) * ((b - a) / N))`.
* `MeasureTheory.riemannProductIntegral f a b`: the limit
  `lim_{N → ∞} riemannProductIntegralSeq f a b N` in `ℝ` (via `limUnder atTop`).
* `MeasureTheory.IsProductPrimitive F f a b`: `F` is differentiable and nowhere vanishing on
  `Set.uIcc a b` with derivative `F'(x) = f(x) * F(x)` (equivalently `F'(x) / F(x) = f(x)`).
* `MeasureTheory.iteratedIntegralSame f x₀ n x`: the `n`-fold nested integral
  `∫ t_{n-1} in x₀..x, f t_{n-1} * ... * ∫ t₀ in x₀..t₁, f t₀`.

## Main results

* `MeasureTheory.tendsto_riemannProductIntegralSeq`: for `f` continuous on `uIcc a b`,
  `riemannProductIntegralSeq f a b N → Real.exp (∫ x in a..b, f x)` as `N → ∞`.
* `MeasureTheory.riemannProductIntegral_eq_exp_integral`:
  `riemannProductIntegral f a b = Real.exp (∫ x in a..b, f x)`.
* `MeasureTheory.riemannProductIntegral_eq_div`: Fundamental Theorem of Product Integration — if
  `IsProductPrimitive F f a b` and `f` is continuous on `uIcc a b`, then
  `riemannProductIntegral f a b = F b / F a`.
* `MeasureTheory.IsProductPrimitive.const_mul`: nonzero scalar multiples of a product primitive
  are product primitives for the same integrand.
* `MeasureTheory.tendsto_prod_add_perturbation`: perturbations `r N k` satisfying
  `∑ k < N, |r N k| → 0` inside the product factors do not alter the product integral limit,
  specializing in `tendsto_prod_add_rpow_perturbation` to `|r N k| ≤ C / N ^ α` (`α > 1`).
* `MeasureTheory.iteratedIntegralSame_eq`: for `f` continuous on `uIcc x₀ x` with antiderivative
  `F` (`F' = f`), `iteratedIntegralSame f x₀ n x = (F x - F x₀) ^ n / n!`, together with the
  expanded binomial form `iteratedIntegralSame_eq_sum`.
-/

open Filter Set Finset Topology MeasureTheory

namespace MeasureTheory

public section

/-- The `N`-step Riemann product approximating the scalar product integral of `f` on `[a, b]`. -/
noncomputable def riemannProductIntegralSeq (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  ∏ k ∈ Finset.range N, (1 + f (a + (k : ℝ) * ((b - a) / (N : ℝ))) * ((b - a) / (N : ℝ)))

theorem riemannProductIntegralSeq_def (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    riemannProductIntegralSeq f a b N =
      ∏ k ∈ Finset.range N,
        (1 + f (a + (k : ℝ) * ((b - a) / (N : ℝ))) * ((b - a) / (N : ℝ))) := by
  rfl

@[simp]
theorem riemannProductIntegralSeq_zero (f : ℝ → ℝ) (a b : ℝ) :
    riemannProductIntegralSeq f a b 0 = 1 := by
  simp [riemannProductIntegralSeq]

@[simp]
theorem riemannProductIntegralSeq_self (f : ℝ → ℝ) (a : ℝ) (N : ℕ) :
    riemannProductIntegralSeq f a a N = 1 := by
  simp [riemannProductIntegralSeq]

/-- The scalar Riemann product integral of `f` on `[a, b]`, defined as the limit as `N → ∞`
of the `N`-step Riemann product `riemannProductIntegralSeq f a b N`. -/
noncomputable def riemannProductIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  limUnder atTop (riemannProductIntegralSeq f a b)

theorem riemannProductIntegral_def (f : ℝ → ℝ) (a b : ℝ) :
    riemannProductIntegral f a b = limUnder atTop (riemannProductIntegralSeq f a b) := by
  rfl

@[simp]
theorem riemannProductIntegral_self (f : ℝ → ℝ) (a : ℝ) :
    riemannProductIntegral f a a = 1 := by
  rw [riemannProductIntegral_def]
  have h : riemannProductIntegralSeq f a a = fun _ ↦ (1 : ℝ) :=
    funext (riemannProductIntegralSeq_self f a)
  rw [h]
  exact tendsto_const_nhds.limUnder_eq

/-- `F` is a product primitive of `f` on `[a, b]` if `F` is nowhere vanishing and has derivative
`F'(x) = f(x) * F(x)` (equivalently `F'(x) / F(x) = f(x)`) on `Set.uIcc a b`. -/
def IsProductPrimitive (F f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Set.uIcc a b, F x ≠ 0 ∧ HasDerivAt F (f x * F x) x

theorem isProductPrimitive_def (F f : ℝ → ℝ) (a b : ℝ) :
    IsProductPrimitive F f a b =
      (∀ x ∈ Set.uIcc a b, F x ≠ 0 ∧ HasDerivAt F (f x * F x) x) := by
  rfl

theorem isProductPrimitive_iff {F f : ℝ → ℝ} {a b : ℝ} :
    IsProductPrimitive F f a b ↔
      ∀ x ∈ Set.uIcc a b, F x ≠ 0 ∧ HasDerivAt F (f x * F x) x := by
  rfl

/-- Equivalent logarithmic-derivative characterization of `IsProductPrimitive`:
`F x ≠ 0`, `DifferentiableAt ℝ F x`, and `deriv F x / F x = f x` on `uIcc a b`. -/
theorem isProductPrimitive_iff_deriv_div {F f : ℝ → ℝ} {a b : ℝ} :
    IsProductPrimitive F f a b ↔
      ∀ x ∈ Set.uIcc a b, F x ≠ 0 ∧ DifferentiableAt ℝ F x ∧ deriv F x / F x = f x := by
  constructor
  · intro h x hx
    obtain ⟨hFx, hderiv⟩ := h x hx
    refine ⟨hFx, hderiv.differentiableAt, ?_⟩
    rw [hderiv.deriv, mul_div_cancel_right₀ _ hFx]
  · intro h x hx
    obtain ⟨hFx, hdiff, hdiv⟩ := h x hx
    refine ⟨hFx, ?_⟩
    have hd : deriv F x = f x * F x := (div_eq_iff hFx).mp hdiv
    rw [← hd]
    exact hdiff.hasDerivAt

/-- Nonzero constant multiples of a product primitive are again product primitives for the
same integrand. -/
theorem IsProductPrimitive.const_mul {F f : ℝ → ℝ} {a b c : ℝ}
    (hF : IsProductPrimitive F f a b) (hc : c ≠ 0) :
    IsProductPrimitive (fun x ↦ c * F x) f a b := by
  intro x hx
  obtain ⟨hFx, hderiv⟩ := hF x hx
  refine ⟨mul_ne_zero hc hFx, ?_⟩
  have h1 := hderiv.const_mul c
  convert h1 using 1
  ring

/-- The exponential of an additive integral of a continuous function `f` on `ℝ` is a product
primitive of `f` on any interval `[a, b]`. -/
theorem isProductPrimitive_exp_integral_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IsProductPrimitive (fun x ↦ Real.exp (∫ t in a..x, f t)) f a b := by
  intro x _
  refine ⟨Real.exp_ne_zero _, ?_⟩
  have h1 : HasDerivAt (fun y ↦ ∫ t in a..y, f t) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a x)
      (hf.stronglyMeasurableAtFilter volume (𝓝 x)) hf.continuousAt
  simpa [mul_comm] using h1.exp

/-- Any product primitive `F` of a continuous function `f` on `uIcc a b` satisfies
`F b / F a = Real.exp (∫ x in a..b, f x)`. -/
theorem IsProductPrimitive.div_eq_exp_integral {F f : ℝ → ℝ} {a b : ℝ}
    (hF : IsProductPrimitive F f a b) (hf : ContinuousOn f (Set.uIcc a b)) :
    F b / F a = Real.exp (∫ x in a..b, f x) := by
  have hFa : F a ≠ 0 := (hF a Set.left_mem_uIcc).1
  have hlog : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y ↦ Real.log (|F y|)) (f x) x := by
    intro x hx
    obtain ⟨hFx, hd⟩ := hF x hx
    have h1 : HasDerivAt (fun y ↦ Real.log (F y)) (f x * F x / F x) x := hd.log hFx
    rw [mul_div_cancel_right₀ _ hFx] at h1
    simpa [Real.log_abs] using h1
  have hftc : ∫ x in a..b, f x = Real.log |F b| - Real.log |F a| :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hlog hf.intervalIntegrable
  have hFb : F b ≠ 0 := (hF b Set.right_mem_uIcc).1
  have habs : |F b| / |F a| = Real.exp (∫ x in a..b, f x) := by
    rw [hftc, Real.exp_sub, Real.exp_log (abs_pos.mpr hFb), Real.exp_log (abs_pos.mpr hFa)]
  have hFcont : ContinuousOn F (Set.uIcc a b) := fun x hx ↦
    (hF x hx).2.continuousAt.continuousWithinAt
  have hsign : 0 < F b / F a := by
    by_contra hle
    push Not at hle
    have hne : F b / F a ≠ 0 := div_ne_zero hFb hFa
    have hlt : F b / F a < 0 := lt_of_le_of_ne hle hne
    have hmul : F a * F b < 0 := by
      have : F a * F b = (F b / F a) * (F a) ^ 2 := by field_simp
      rw [this]
      exact mul_neg_of_neg_of_pos hlt (sq_pos_of_ne_zero hFa)
    have hzero : (0 : ℝ) ∈ F '' Set.uIcc a b := by
      rcases lt_or_gt_of_ne hFa with hFa_neg | hFa_pos
      · have hFb_pos : 0 < F b := by nlinarith
        exact intermediate_value_uIcc hFcont
          ⟨min_le_of_left_le hFa_neg.le, le_max_of_le_right hFb_pos.le⟩
      · have hFb_neg : F b < 0 := by nlinarith
        exact intermediate_value_uIcc hFcont
          ⟨min_le_of_right_le hFb_neg.le, le_max_of_le_left hFa_pos.le⟩
    rcases hzero with ⟨c, hc, hFc⟩
    exact (hF c hc).1 hFc
  rw [← abs_of_pos hsign, abs_div, habs]

/-! ### Convergence of Riemann sums and Riemann product integrals -/

private lemma abs_log_one_add_sub_le_two_sq {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have hpos : 0 < 1 + u := by linarith
  have hupper : Real.log (1 + u) - u ≤ 2 * u ^ 2 := by
    have := Real.log_le_sub_one_of_pos hpos
    nlinarith [sq_nonneg u]
  have hlower : -(2 * u ^ 2) ≤ Real.log (1 + u) - u := by
    have hinv : Real.log ((1 + u)⁻¹) ≤ (1 + u)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hinv
    have hfrac : u / (1 + u) ≤ Real.log (1 + u) := by
      have : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
      linarith
    have hdiff : -(u ^ 2 / (1 + u)) = u / (1 + u) - u := by field_simp; ring
    have hbound : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg u]
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Left-endpoint Riemann sums of a continuous function `f` on `Set.uIcc a b` converge to
the interval integral `∫ x in a..b, f x`. -/
theorem tendsto_leftRiemannSum {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Set.uIcc a b)) :
    Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.range N, f (a + (k : ℝ) * ((b - a) / (N : ℝ))) * ((b - a) / (N : ℝ)))
      atTop (𝓝 (∫ x in a..b, f x)) := by
  by_cases hab : a = b
  · subst hab
    simp
  have huc : UniformContinuousOn f (Set.uIcc a b) :=
    isCompact_uIcc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hba_pos : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hab))
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * |b - a|)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|b - a| / δ)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN_pos_nat : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N₀ 1) hN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos_nat
  have hN_gt : |b - a| / δ < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left N₀ 1) hN))
  have hstep_lt : |b - a| / (N : ℝ) < δ := (div_lt_iff₀ hN_pos).mpr
    ((div_lt_iff₀ hδ_pos).mp hN_gt |>.trans_eq (mul_comm _ _))
  let x : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / (N : ℝ))
  have hx_mem : ∀ k ≤ N, x k ∈ Set.uIcc a b := by
    intro k hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) := by positivity
    have hk1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
    have hxeq : x k = (1 - (k : ℝ) / (N : ℝ)) * a + ((k : ℝ) / (N : ℝ)) * b := by
      dsimp [x]; field_simp; ring
    rw [hxeq]
    exact convex_uIcc a b Set.left_mem_uIcc Set.right_mem_uIcc (by linarith) hk0 (by ring)
  have hint_sub : ∀ k < N, IntervalIntegrable f volume (x k) (x (k + 1)) := by
    intro k hk
    exact (hf.mono (Set.uIcc_subset_uIcc (hx_mem k hk.le) (hx_mem (k + 1) hk))).intervalIntegrable
  have hsplit : ∑ k ∈ Finset.range N, ∫ t in x k..x (k + 1), f t = ∫ t in a..b, f t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := x) (μ := volume) hint_sub
    have hx0 : x 0 = a := by simp [x]
    have hxN : x N = b := by
      dsimp [x]
      rw [mul_div_cancel₀ _ hN_pos.ne']
      ring
    rwa [hx0, hxN] at h
  have hconst_int : ∀ k ∈ Finset.range N,
      f (x k) * ((b - a) / (N : ℝ)) = ∫ _t in x k..x (k + 1), f (x k) := by
    intro k _
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hdx : x (k + 1) - x k = (b - a) / (N : ℝ) := by
      dsimp [x]; push_cast; ring
    rw [hdx, mul_comm]
  rw [Real.dist_eq, ← hsplit]
  have hsum_eq :
      (∑ k ∈ Finset.range N, f (x k) * ((b - a) / (N : ℝ))) -
        ∑ k ∈ Finset.range N, ∫ t in x k..x (k + 1), f t =
      ∑ k ∈ Finset.range N, ∫ t in x k..x (k + 1), (f (x k) - f t) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hconst_int k hk, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hint_sub k (Finset.mem_range.mp hk))]
  rw [hsum_eq]
  have hterm : ∀ k ∈ Finset.range N,
      |∫ t in x k..x (k + 1), (f (x k) - f t)| ≤ (ε / (2 * |b - a|)) * (|b - a| / (N : ℝ)) := by
    intro k hk
    have hk' : k < N := Finset.mem_range.mp hk
    have hxk : x k ∈ Set.uIcc a b := hx_mem k hk'.le
    have hxk1 : x (k + 1) ∈ Set.uIcc a b := hx_mem (k + 1) hk'
    have hdx_abs : |x (k + 1) - x k| = |b - a| / (N : ℝ) := by
      have hdx : x (k + 1) - x k = (b - a) / (N : ℝ) := by dsimp [x]; push_cast; ring
      rw [hdx, abs_div, abs_of_pos hN_pos]
    have hbound : ∀ t ∈ Set.uIoc (x k) (x (k + 1)),
        ‖f (x k) - f t‖ ≤ ε / (2 * |b - a|) := by
      intro t ht
      have ht_uIcc : t ∈ Set.uIcc (x k) (x (k + 1)) := Set.uIoc_subset_uIcc ht
      have ht_ab : t ∈ Set.uIcc a b := Set.uIcc_subset_uIcc hxk hxk1 ht_uIcc
      have hdist : dist (x k) t < δ := by
        rw [Real.dist_eq]
        have hle : |x k - t| ≤ |x (k + 1) - x k| := by
          rw [abs_sub_comm]
          rcases le_total (x k) (x (k + 1)) with hle | hle
          · rw [Set.uIcc_of_le hle] at ht_uIcc
            rw [abs_of_nonneg (sub_nonneg.mpr ht_uIcc.1), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [ht_uIcc.2]
          · rw [Set.uIcc_of_ge hle] at ht_uIcc
            rw [abs_of_nonpos (sub_nonpos.mpr ht_uIcc.2), abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith [ht_uIcc.1]
        exact lt_of_le_of_lt (hle.trans_eq hdx_abs) hstep_lt
      exact (hδ (x k) hxk t ht_ab hdist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    simpa [Real.norm_eq_abs, hdx_abs] using hnorm
  calc
    |∑ k ∈ Finset.range N, ∫ t in x k..x (k + 1), (f (x k) - f t)|
        ≤ ∑ k ∈ Finset.range N, |∫ t in x k..x (k + 1), (f (x k) - f t)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, (ε / (2 * |b - a|)) * (|b - a| / (N : ℝ)) :=
          Finset.sum_le_sum hterm
    _ = (N : ℝ) * ((ε / (2 * |b - a|)) * (|b - a| / (N : ℝ))) := by simp
    _ = ε / 2 := by
          have hba_ne : |b - a| ≠ 0 := hba_pos.ne'
          field_simp [hN_pos.ne', hba_ne]
    _ < ε := half_lt_self hε

/-- Convergence of perturbed Riemann products: if `f` is continuous on `Set.uIcc a b` and
`r N k` satisfies `∑ k ∈ Finset.range N, |r N k| → 0` as `N → ∞`, then
`∏ k < N, (1 + f(a + k (b - a) / N) * ((b - a) / N) + r N k) → Real.exp (∫ x in a..b, f x)`. -/
theorem tendsto_prod_add_perturbation {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.uIcc a b))
    {r : ℕ → ℕ → ℝ}
    (hr : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, |r N k|) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦
      ∏ k ∈ Finset.range N,
        (1 + f (a + (k : ℝ) * ((b - a) / (N : ℝ))) * ((b - a) / (N : ℝ)) + r N k))
      atTop (𝓝 (Real.exp (∫ x in a..b, f x))) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.uIcc a b, |f x| ≤ M := by
    obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hf
    refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
    exact (show |f x| ≤ C by simpa [Real.norm_eq_abs] using hC x hx).trans (le_max_left _ _)
  let u : ℕ → ℕ → ℝ := fun N k ↦
    f (a + (k : ℝ) * ((b - a) / (N : ℝ))) * ((b - a) / (N : ℝ)) + r N k
  have hu_small : ∀ᶠ N : ℕ in atTop, ∀ k ∈ Finset.range N, |u N k| ≤ 1 / 2 := by
    have h1 : ∀ᶠ N : ℕ in atTop, M * (|b - a| / (N : ℝ)) ≤ 1 / 4 := by
      have ht : Tendsto (fun N : ℕ ↦ M * (|b - a| / (N : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).const_mul M
      exact ht.eventually (Iic_mem_nhds (by norm_num))
    have h2 : ∀ᶠ N : ℕ in atTop, ∑ k ∈ Finset.range N, |r N k| ≤ 1 / 4 :=
      hr.eventually (Iic_mem_nhds (by norm_num))
    filter_upwards [h1, h2, eventually_gt_atTop 0] with N h1N h2N hN_pos k hk
    have hk' : k < N := Finset.mem_range.mp hk
    have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hmem : a + (k : ℝ) * ((b - a) / (N : ℝ)) ∈ Set.uIcc a b := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) := by positivity
      have hk1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_posR).mpr (Nat.cast_le.mpr hk'.le)
      have hxeq : a + (k : ℝ) * ((b - a) / (N : ℝ)) =
          (1 - (k : ℝ) / (N : ℝ)) * a + ((k : ℝ) / (N : ℝ)) * b := by
        field_simp; ring
      rw [hxeq]
      exact convex_uIcc a b Set.left_mem_uIcc Set.right_mem_uIcc (by linarith) hk0 (by ring)
    have hfk : |f (a + (k : ℝ) * ((b - a) / (N : ℝ))) * ((b - a) / (N : ℝ))| ≤ 1 / 4 := by
      rw [abs_mul, abs_div, abs_of_pos hN_posR]
      exact (mul_le_mul_of_nonneg_right (hM.2 _ hmem) (by positivity)).trans h1N
    have hrk : |r N k| ≤ 1 / 4 := by
      have hle : |r N k| ≤ ∑ j ∈ Finset.range N, |r N j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (r N j)) hk
      exact hle.trans h2N
    calc |u N k|
        ≤ |f (a + (k : ℝ) * ((b - a) / (N : ℝ))) * ((b - a) / (N : ℝ))| + |r N k| :=
          abs_add_le _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hfk hrk
      _ = 1 / 2 := by norm_num
  have hlog_sum : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, Real.log (1 + u N k))
      atTop (𝓝 (∫ x in a..b, f x)) := by
    have hmain := tendsto_leftRiemannSum hf
    have hdiff : Tendsto (fun N : ℕ ↦
        (∑ k ∈ Finset.range N, Real.log (1 + u N k)) -
        ∑ k ∈ Finset.range N,
          f (a + (k : ℝ) * ((b - a) / (N : ℝ))) * ((b - a) / (N : ℝ)))
        atTop (𝓝 0) := by
      have hbound_tendsto : Tendsto (fun N : ℕ ↦
          (∑ k ∈ Finset.range N, |r N k|) +
          4 * (M * |b - a|) ^ 2 / (N : ℝ) +
          4 * (∑ k ∈ Finset.range N, |r N k|) ^ 2) atTop (𝓝 0) := by
        have ht1 : Tendsto (fun N : ℕ ↦ 4 * (M * |b - a|) ^ 2 / (N : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have ht2 : Tendsto (fun N : ℕ ↦ 4 * (∑ k ∈ Finset.range N, |r N k|) ^ 2)
            atTop (𝓝 0) := by
          simpa using (hr.pow 2).const_mul (4 : ℝ)
        simpa using (hr.add ht1).add ht2
      refine squeeze_zero_norm' ?_ hbound_tendsto
      filter_upwards [hu_small, eventually_gt_atTop 0] with N hsmall hN_pos
      have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
      calc
        |∑ k ∈ Finset.range N, (Real.log (1 + u N k) -
            f (a + (k : ℝ) * ((b - a) / (N : ℝ))) * ((b - a) / (N : ℝ)))|
            ≤ ∑ k ∈ Finset.range N, |Real.log (1 + u N k) -
                f (a + (k : ℝ) * ((b - a) / (N : ℝ))) * ((b - a) / (N : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range N, (|r N k| + 2 * (u N k) ^ 2) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hrew : Real.log (1 + u N k) -
                  f (a + (k : ℝ) * ((b - a) / (N : ℝ))) * ((b - a) / (N : ℝ)) =
                  r N k + (Real.log (1 + u N k) - u N k) := by dsimp [u]; ring
              rw [hrew]
              exact (abs_add_le _ _).trans
                (add_le_add_right (abs_log_one_add_sub_le_two_sq (hsmall k hk)) _)
        _ = (∑ k ∈ Finset.range N, |r N k|) + 2 * ∑ k ∈ Finset.range N, (u N k) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (∑ k ∈ Finset.range N, |r N k|) +
              4 * (M * |b - a|) ^ 2 / (N : ℝ) +
              4 * (∑ k ∈ Finset.range N, |r N k|) ^ 2 := by
              have hu_sq : ∑ k ∈ Finset.range N, (u N k) ^ 2 ≤
                  2 * (M * |b - a|) ^ 2 / (N : ℝ) +
                  2 * (∑ k ∈ Finset.range N, |r N k|) ^ 2 := by
                have hM0 : 0 ≤ M := hM.1
                have h1 : ∀ k ∈ Finset.range N,
                    (u N k) ^ 2 ≤ 2 * (M * |b - a| / (N : ℝ)) ^ 2 + 2 * |r N k| ^ 2 := by
                  intro k hk
                  have hk' : k < N := Finset.mem_range.mp hk
                  have hmem : a + (k : ℝ) * ((b - a) / (N : ℝ)) ∈ Set.uIcc a b := by
                    have hk0 : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) := by positivity
                    have hk1 : (k : ℝ) / (N : ℝ) ≤ 1 :=
                      (div_le_one hN_posR).mpr (Nat.cast_le.mpr hk'.le)
                    have hxeq : a + (k : ℝ) * ((b - a) / (N : ℝ)) =
                        (1 - (k : ℝ) / (N : ℝ)) * a + ((k : ℝ) / (N : ℝ)) * b := by
                      field_simp; ring
                    rw [hxeq]
                    exact convex_uIcc a b Set.left_mem_uIcc Set.right_mem_uIcc
                      (by linarith) hk0 (by ring)
                  have hfk : |f (a + (k : ℝ) * ((b - a) / (N : ℝ))) * ((b - a) / (N : ℝ))| ≤
                      M * |b - a| / (N : ℝ) := by
                    rw [abs_mul, abs_div, abs_of_pos hN_posR, mul_div_assoc]
                    exact mul_le_mul_of_nonneg_right (hM.2 _ hmem) (by positivity)
                  have hab2 : (u N k) ^ 2 ≤
                      2 * (f (a + (k : ℝ) * ((b - a) / (N : ℝ))) * ((b - a) / (N : ℝ))) ^ 2 +
                      2 * (r N k) ^ 2 := by
                    dsimp [u]
                    nlinarith [sq_nonneg
                      (f (a + (k : ℝ) * ((b - a) / (N : ℝ))) * ((b - a) / (N : ℝ)) - r N k)]
                  have hfk2 : (f (a + (k : ℝ) * ((b - a) / (N : ℝ))) * ((b - a) / (N : ℝ))) ^ 2 ≤
                      (M * |b - a| / (N : ℝ)) ^ 2 := by
                    rw [← sq_abs]
                    have hnn : (0 : ℝ) ≤ M * |b - a| / (N : ℝ) := by positivity
                    have habs0 : 0 ≤ |f (a + (k : ℝ) * ((b - a) / (N : ℝ))) *
                        ((b - a) / (N : ℝ))| := abs_nonneg _
                    exact sq_le_sq' (by linarith) hfk
                  rw [sq_abs]
                  linarith
                calc ∑ k ∈ Finset.range N, (u N k) ^ 2
                    ≤ ∑ k ∈ Finset.range N,
                        (2 * (M * |b - a| / (N : ℝ)) ^ 2 + 2 * |r N k| ^ 2) :=
                      Finset.sum_le_sum h1
                  _ = (N : ℝ) * (2 * (M * |b - a| / (N : ℝ)) ^ 2) +
                        2 * ∑ k ∈ Finset.range N, |r N k| ^ 2 := by
                      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
                        nsmul_eq_mul, ← Finset.mul_sum]
                  _ = 2 * (M * |b - a|) ^ 2 / (N : ℝ) +
                        2 * ∑ k ∈ Finset.range N, |r N k| ^ 2 := by
                      field_simp [hN_posR.ne']
                  _ ≤ 2 * (M * |b - a|) ^ 2 / (N : ℝ) +
                        2 * (∑ k ∈ Finset.range N, |r N k|) ^ 2 := by
                      have hsq_le : ∑ k ∈ Finset.range N, |r N k| ^ 2 ≤
                          (∑ k ∈ Finset.range N, |r N k|) ^ 2 :=
                        Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ abs_nonneg (r N k)
                      linarith
              have h4 : 2 * (2 * (M * |b - a|) ^ 2 / (N : ℝ)) =
                  4 * (M * |b - a|) ^ 2 / (N : ℝ) := by ring
              linarith
    have hcomb := hmain.add hdiff
    simpa [add_sub_cancel] using hcomb
  have hexp := (Real.continuous_exp.tendsto _).comp hlog_sum
  refine hexp.congr' ?_
  filter_upwards [hu_small] with N hsmall
  dsimp only [Function.comp_apply]
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hpos : 0 < 1 + u N k := by linarith [(abs_le.mp (hsmall k hk)).1]
  have hadd : 1 + u N k =
      1 + f (a + (k : ℝ) * ((b - a) / (N : ℝ))) * ((b - a) / (N : ℝ)) + r N k := by
    dsimp [u]; ring
  rw [Real.exp_log hpos, hadd]

/-- Stability under `O(N⁻ᵅ)` (`α > 1`) perturbations inside the product factors. -/
theorem tendsto_prod_add_rpow_perturbation {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.uIcc a b))
    {r : ℕ → ℕ → ℝ} {C α : ℝ} (hα : 1 < α)
    (hr : ∀ᶠ N : ℕ in atTop, ∀ k ∈ Finset.range N, |r N k| ≤ C / (N : ℝ) ^ α) :
    Tendsto (fun N : ℕ ↦
      ∏ k ∈ Finset.range N,
        (1 + f (a + (k : ℝ) * ((b - a) / (N : ℝ))) * ((b - a) / (N : ℝ)) + r N k))
      atTop (𝓝 (Real.exp (∫ x in a..b, f x))) := by
  refine tendsto_prod_add_perturbation hf ?_
  have hbound : Tendsto (fun N : ℕ ↦ C * ((N : ℝ) ^ (-(α - 1)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ (-(α - 1)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < α - 1)).comp tendsto_natCast_atTop_atTop
    simpa using h1.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _) ?_
    hbound
  filter_upwards [hr, eventually_gt_atTop 0] with N hrN hN_pos
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  calc ∑ k ∈ Finset.range N, |r N k|
      ≤ ∑ _k ∈ Finset.range N, (C / (N : ℝ) ^ α) := Finset.sum_le_sum hrN
    _ = (N : ℝ) * (C / (N : ℝ) ^ α) := by simp
    _ = C * ((N : ℝ) ^ (-(α - 1))) := by
        rw [Real.rpow_neg hN_posR.le, Real.rpow_sub hN_posR, Real.rpow_one]
        field_simp [hN_posR.ne', (Real.rpow_pos_of_pos hN_posR α).ne']

/-- The `N`-step Riemann product of a continuous function `f` on `Set.uIcc a b` converges to
`Real.exp (∫ x in a..b, f x)`. -/
theorem tendsto_riemannProductIntegralSeq {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.uIcc a b)) :
    Tendsto (riemannProductIntegralSeq f a b) atTop (𝓝 (Real.exp (∫ x in a..b, f x))) := by
  have h := tendsto_prod_add_perturbation hf (r := fun _ _ ↦ 0) (by simp)
  simpa only [add_zero, ← riemannProductIntegralSeq_def] using h

/-- For a continuous integrand `f` on `Set.uIcc a b`, the scalar product integral equals
`Real.exp (∫ x in a..b, f x)`. -/
theorem riemannProductIntegral_eq_exp_integral {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.uIcc a b)) :
    riemannProductIntegral f a b = Real.exp (∫ x in a..b, f x) :=
  (tendsto_riemannProductIntegralSeq hf).limUnder_eq

/-- **Fundamental Theorem of Product Integration**: if `F` is a product primitive of a
continuous function `f` on `Set.uIcc a b`, then `riemannProductIntegral f a b = F b / F a`. -/
theorem riemannProductIntegral_eq_div {F f : ℝ → ℝ} {a b : ℝ}
    (hF : IsProductPrimitive F f a b) (hf : ContinuousOn f (Set.uIcc a b)) :
    riemannProductIntegral f a b = F b / F a := by
  rw [riemannProductIntegral_eq_exp_integral hf, hF.div_eq_exp_integral hf]

/-- Multiplicativity of the scalar product integral over adjacent intervals. -/
theorem riemannProductIntegral_mul {f : ℝ → ℝ} {a b c : ℝ}
    (hab : ContinuousOn f (Set.uIcc a b)) (hbc : ContinuousOn f (Set.uIcc b c))
    (hac : ContinuousOn f (Set.uIcc a c)) :
    riemannProductIntegral f a b * riemannProductIntegral f b c =
      riemannProductIntegral f a c := by
  rw [riemannProductIntegral_eq_exp_integral hab, riemannProductIntegral_eq_exp_integral hbc,
    riemannProductIntegral_eq_exp_integral hac, ← Real.exp_add,
    intervalIntegral.integral_add_adjacent_intervals hab.intervalIntegrable hbc.intervalIntegrable]

/-- Swapping endpoints inverts the scalar product integral. -/
theorem riemannProductIntegral_symm {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Set.uIcc a b)) :
    riemannProductIntegral f b a = (riemannProductIntegral f a b)⁻¹ := by
  have hf' : ContinuousOn f (Set.uIcc b a) := by rwa [Set.uIcc_comm]
  rw [riemannProductIntegral_eq_exp_integral hf', riemannProductIntegral_eq_exp_integral hf,
    intervalIntegral.integral_symm, Real.exp_neg]

/-! ### `n`-fold iterated integrals of a single integrand -/

/-- The `n`-fold nested integral of a single function `f` from `x₀` to `x`:
`iteratedIntegralSame f x₀ 0 x = 1`, and
`iteratedIntegralSame f x₀ (n + 1) x = ∫ t in x₀..x, f t * iteratedIntegralSame f x₀ n t`. -/
noncomputable def iteratedIntegralSame (f : ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => ∫ t in x₀..x, f t * iteratedIntegralSame f x₀ n t

@[simp]
theorem iteratedIntegralSame_zero (f : ℝ → ℝ) (x₀ x : ℝ) :
    iteratedIntegralSame f x₀ 0 x = 1 := by
  rfl

@[simp]
theorem iteratedIntegralSame_succ (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) (x : ℝ) :
    iteratedIntegralSame f x₀ (n + 1) x = ∫ t in x₀..x, f t * iteratedIntegralSame f x₀ n t := by
  rfl

theorem iteratedIntegralSame_one (f : ℝ → ℝ) (x₀ x : ℝ) :
    iteratedIntegralSame f x₀ 1 x = ∫ t in x₀..x, f t := by
  simp [iteratedIntegralSame]

/-- Closed form for the `n`-fold iterated self-integral: if `F' = f` on `Set.uIcc x₀ x` and `f`
is continuous on `Set.uIcc x₀ x`, then
`iteratedIntegralSame f x₀ n x = (F x - F x₀) ^ n / n!`. -/
theorem iteratedIntegralSame_eq {f F : ℝ → ℝ} {x₀ x : ℝ}
    (hf : ContinuousOn f (Set.uIcc x₀ x))
    (hF : ∀ t ∈ Set.uIcc x₀ x, HasDerivAt F (f t) t) (n : ℕ) :
    iteratedIntegralSame f x₀ n x = (F x - F x₀) ^ n / (Nat.factorial n : ℝ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedIntegralSame_succ]
    have hcongr : Set.EqOn (fun t ↦ f t * iteratedIntegralSame f x₀ n t)
        (fun t ↦ f t * ((F t - F x₀) ^ n / (Nat.factorial n : ℝ))) (Set.uIcc x₀ x) := by
      intro t ht
      dsimp only
      have hsub : Set.uIcc x₀ t ⊆ Set.uIcc x₀ x := Set.uIcc_subset_uIcc Set.left_mem_uIcc ht
      rw [ih (hf.mono hsub) (fun s hs ↦ hF s (hsub hs))]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ t ∈ Set.uIcc x₀ x,
        HasDerivAt (fun s ↦ (F s - F x₀) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
          (f t * ((F t - F x₀) ^ n / (Nat.factorial n : ℝ))) t := by
      intro t ht
      have h1 : HasDerivAt (fun s ↦ F s - F x₀) (f t) t := (hF t ht).sub_const (F x₀)
      have h2 := (h1.pow (n + 1)).div_const (Nat.factorial (n + 1) : ℝ)
      convert h2 using 1
      rw [Nat.factorial_succ]
      push_cast
      have hne1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hne1, hne2]
    have hcont : ContinuousOn (fun t ↦ f t * ((F t - F x₀) ^ n / (Nat.factorial n : ℝ)))
        (Set.uIcc x₀ x) := by
      have hFcont : ContinuousOn F (Set.uIcc x₀ x) := fun t ht ↦
        (hF t ht).continuousAt.continuousWithinAt
      exact hf.mul (((hFcont.sub continuousOn_const).pow n).div_const _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp

/-- Expanded binomial form of the `n`-fold iterated self-integral for `n ≥ 1`:
`iteratedIntegralSame f x₀ n x` equals
`∑ s ∈ Finset.Icc 1 n, (-1) ^ (n - s) / (n - s)! * F x₀ ^ (n - s) * ((F x ^ s - F x₀ ^ s) / s!)`.
-/
theorem iteratedIntegralSame_eq_sum {f F : ℝ → ℝ} {x₀ x : ℝ}
    (hf : ContinuousOn f (Set.uIcc x₀ x))
    (hF : ∀ t ∈ Set.uIcc x₀ x, HasDerivAt F (f t) t) {n : ℕ} (hn : 1 ≤ n) :
    iteratedIntegralSame f x₀ n x =
      ∑ s ∈ Finset.Icc 1 n,
        ((-1 : ℝ) ^ (n - s) / (Nat.factorial (n - s) : ℝ)) * F x₀ ^ (n - s) *
          ((F x ^ s - F x₀ ^ s) / (Nat.factorial s : ℝ)) := by
  rw [iteratedIntegralSame_eq hf hF n]
  have hbinom : (F x - F x₀) ^ n / (Nat.factorial n : ℝ) =
      ∑ s ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ (n - s) / (Nat.factorial (n - s) : ℝ)) * F x₀ ^ (n - s) *
          (F x ^ s / (Nat.factorial s : ℝ)) := by
    rw [sub_eq_add_neg, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hfact : (Nat.choose n s : ℝ) * (Nat.factorial s : ℝ) * (Nat.factorial (n - s) : ℝ) =
        (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsn
    have hne_s : (Nat.factorial s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    have hne_ns : (Nat.factorial (n - s) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - s))
    have hne_n : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [neg_eq_neg_one_mul, mul_pow]
    field_simp [hne_s, hne_ns, hne_n]
    rw [← hfact]
    ring
  have hzero : (0 : ℝ) =
      ∑ s ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ (n - s) / (Nat.factorial (n - s) : ℝ)) * F x₀ ^ (n - s) *
          (F x₀ ^ s / (Nat.factorial s : ℝ)) := by
    have h0 : (F x₀ - F x₀) ^ n / (Nat.factorial n : ℝ) = 0 := by
      rw [sub_self, zero_pow (by omega), zero_div]
    rw [← h0, sub_eq_add_neg, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hfact : (Nat.choose n s : ℝ) * (Nat.factorial s : ℝ) * (Nat.factorial (n - s) : ℝ) =
        (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsn
    have hne_s : (Nat.factorial s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    have hne_ns : (Nat.factorial (n - s) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - s))
    have hne_n : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [neg_eq_neg_one_mul, mul_pow]
    field_simp [hne_s, hne_ns, hne_n]
    rw [← hfact]
    ring
  have hsub : (F x - F x₀) ^ n / (Nat.factorial n : ℝ) =
      ∑ s ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ (n - s) / (Nat.factorial (n - s) : ℝ)) * F x₀ ^ (n - s) *
          ((F x ^ s - F x₀ ^ s) / (Nat.factorial s : ℝ)) := by
    calc (F x - F x₀) ^ n / (Nat.factorial n : ℝ)
        = (F x - F x₀) ^ n / (Nat.factorial n : ℝ) - 0 := by ring
      _ = _ := by
          rw [hbinom, hzero, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          ring
  rw [hsub, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
  have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
    ext s; simp
  rw [hIco]
  simp

/-! ### Constant integrands -/

/-- Concrete evaluation of the product integral of a constant function `c` on `[a, b]`. -/
theorem riemannProductIntegral_const (c a b : ℝ) :
    riemannProductIntegral (fun _ ↦ c) a b = Real.exp (c * (b - a)) := by
  rw [riemannProductIntegral_eq_exp_integral continuousOn_const, intervalIntegral.integral_const,
    smul_eq_mul, mul_comm]

end

end MeasureTheory
