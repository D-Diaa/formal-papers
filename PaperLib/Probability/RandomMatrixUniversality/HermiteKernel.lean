module

public import PaperLib.Probability.RandomMatrixUniversality.HermiteEdge

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Finite-`N` GUE and GOE Hermite Kernels and Soft-Edge Airy Convergence

This module constructs and analyzes the finite-`N` GUE and GOE correlation kernels built from
`TauCeti.hermiteFunction` and `ProbabilityTheory.hermiteEps`, establishing:
1. The GUE Christoffel--Darboux kernel `gueHermiteKernel`, its algebraic and positive-shift
   integral representations, soft-edge convergence to `(airyKernel ξ η).re`, and uniform
   exponential right-tail bound on `[s₀, ∞)²`.
2. The GOE skew-orthogonal Hermite basis `(goeSkewEven j, goeSkewOdd j) = (ψ_{2j}, ψ_{2j}')` and
   its complete skew-orthonormality with respect to `skewInner`.
3. The finite-`N = 2m` GOE matrix kernel entries `(goeHermiteS, goeHermiteD, goeHermiteI)`, their
   exact rank-one and positive-shift integral reductions (`S_{2m} = K_{2m} + √m ψ_{2m-1} ⊗ εψ_{2m}`,
   `D_{2m}`, and `I_{2m}`).
4. The limiting GOE Airy matrix kernel `(goeAiryS, goeAiryD, goeAiryI)`, pointwise soft-edge
   convergence of all three rescaled entries, and uniform right-tail bounds on `[s₀, ∞)²`.
-/

public section
noncomputable section

open Filter MeasureTheory Real Set Topology

namespace ProbabilityTheory

/-! ### Auxiliary integrability, boundedness, and soft-edge shift helpers -/

private lemma integral_Ioi_edge_shift {N : ℕ} (hN : 1 ≤ N) (F : ℝ → ℝ → ℝ) (ξ η : ℝ) :
    ∫ t in Ioi (0 : ℝ), F (hermiteEdgePt N ξ + t) (hermiteEdgePt N η + t) =
      hermiteEdgeScale N *
        ∫ w in Ioi (0 : ℝ), F (hermiteEdgePt N (ξ + w)) (hermiteEdgePt N (η + w)) := by
  have hsc := hermiteEdgeScale_pos hN
  have h1 := integral_comp_mul_left_Ioi'
    (fun t : ℝ ↦ F (hermiteEdgePt N ξ + t) (hermiteEdgePt N η + t)) 0 hsc
  rw [mul_zero, smul_eq_mul] at h1
  rw [← h1]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
    have hpt : ∀ s : ℝ, hermiteEdgePt N s + hermiteEdgeScale N * w = hermiteEdgePt N (s + w) :=
      fun s ↦ by rw [hermiteEdgePt_def, hermiteEdgePt_def, hermiteEdgeScale_def]; ring
    rw [hpt ξ, hpt η]

private lemma integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun w : ℝ ↦ Real.exp (-c * w)) (Ioi a) :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) a

private lemma integral_exp_neg_mul_Ioi_zero {c : ℝ} (hc : 0 < c) :
    ∫ w in Ioi (0 : ℝ), Real.exp (-c * w) = c⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0]; simp [div_eq_mul_inv]

private lemma abs_scaled_mul_le {a b x y A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |(a * x) * (b * y)| ≤ a * b * (A * B) := by
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hmul := mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)
  calc a * |x| * (b * |y|) = a * b * (|x| * |y|) := by ring
    _ ≤ a * b * (A * B) := mul_le_mul_of_nonneg_left hmul (mul_nonneg ha hb)

private lemma abs_integral_Ioi_exp_le {F : ℝ → ℝ} (hcont : Continuous F)
    {M c : ℝ} (hc : 0 < c) (hpt : ∀ w ∈ Ioi (0 : ℝ), |F w| ≤ M * Real.exp (-c * w)) :
    |∫ w in Ioi (0 : ℝ), F w| ≤ M * c⁻¹ := by
  have hdom := (integrableOn_exp_neg_mul_Ioi hc 0).const_mul M
  have hF_int : IntegrableOn F (Ioi 0) :=
    hdom.mono' hcont.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
          simpa [Real.norm_eq_abs] using hpt w hw)
  rw [← Real.norm_eq_abs]
  calc ‖∫ w in Ioi (0 : ℝ), F w‖
      ≤ ∫ w in Ioi (0 : ℝ), ‖F w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w in Ioi (0 : ℝ), M * Real.exp (-c * w) :=
        setIntegral_mono_on hF_int.norm hdom measurableSet_Ioi fun w hw ↦ by
          simpa [Real.norm_eq_abs] using hpt w hw
    _ = M * c⁻¹ := by rw [integral_const_mul, integral_exp_neg_mul_Ioi_zero hc]

private lemma tendsto_sum_range_zero {m : ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ k < m, Tendsto (f k) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ∑ k ∈ Finset.range m, f k t) atTop (𝓝 0) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h := (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf k (Nat.lt_succ_self k))
    rw [add_zero] at h
    exact h.congr fun t ↦ (Finset.sum_range_succ (fun j ↦ f j t) k).symm

private lemma bounded_hermiteFunction (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |TauCeti.hermiteFunction n x| ≤ B := by
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp (tendsto_hermiteFunction_atTop_edge n) 1 zero_lt_one
  have hbot : Tendsto (fun x : ℝ ↦ TauCeti.hermiteFunction n (-x)) atTop (𝓝 0) :=
    (tendsto_hermiteFunction_atBot_edge n).comp tendsto_neg_atTop_atBot
  obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp hbot 1 zero_lt_one
  set R := max (max R₁ R₂) 1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (TauCeti.continuous_hermiteFunction n).continuousOn
  refine ⟨max M 1, le_trans zero_le_one (le_max_right M 1), fun x ↦ ?_⟩
  by_cases hx1 : R₁ ≤ x
  · have h := hR₁ x hx1; rw [Real.dist_eq, sub_zero] at h; exact le_trans h.le (le_max_right M 1)
  · by_cases hx2 : R₂ ≤ -x
    · have h := hR₂ (-x) hx2; rw [neg_neg, Real.dist_eq, sub_zero] at h
      exact le_trans h.le (le_max_right M 1)
    · push Not at hx1 hx2
      have hmem : x ∈ Icc (-R) R := by
        constructor
        · have : R₂ ≤ R := le_trans (le_max_right R₁ R₂) (le_max_left _ 1); linarith
        · have : R₁ ≤ R := le_trans (le_max_left R₁ R₂) (le_max_left _ 1); linarith
      exact le_trans (by simpa [Real.norm_eq_abs] using hM x hmem) (le_max_left M 1)

private lemma abs_hermiteEps_le (n : ℕ) (x : ℝ) :
    |hermiteEps n x| ≤ (1 / 2 : ℝ) * ∫ y : ℝ, |TauCeti.hermiteFunction n y| := by
  rw [hermiteEps_def, skewEps_eq_integral_skewSign (TauCeti.integrable_hermiteFunction n) x,
    ← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hbd : ∀ y : ℝ, |skewSign (x - y)| ≤ 1 / 2 := fun y ↦ by
    rw [skewSign_def]; split_ifs <;> norm_num
  have hmeas : Measurable (fun y : ℝ ↦ skewSign (x - y)) := by
    have hfun : (fun y : ℝ ↦ skewSign (x - y)) =
        (Iio x).indicator (fun _ ↦ (1 / 2 : ℝ)) + (Ioi x).indicator (fun _ ↦ -(1 / 2 : ℝ)) := by
      funext y; simp only [Pi.add_apply, skewSign_def, indicator, mem_Iio, mem_Ioi]
      split_ifs <;> linarith
    rw [hfun]
    exact (measurable_const.indicator measurableSet_Iio).add
      (measurable_const.indicator measurableSet_Ioi)
  have hint : Integrable (fun y : ℝ ↦ skewSign (x - y) * TauCeti.hermiteFunction n y) :=
    ((TauCeti.integrable_hermiteFunction n).norm.const_mul (1 / 2)).mono'
      (hmeas.aestronglyMeasurable.mul (TauCeti.continuous_hermiteFunction n).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbd y) (abs_nonneg _))
  refine integral_mono hint.norm
    (((TauCeti.integrable_hermiteFunction n).norm.congr (Eventually.of_forall fun y ↦
      Real.norm_eq_abs _)).const_mul (1 / 2)) fun y ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hbd y) (abs_nonneg _)

private lemma continuous_deriv_hermiteFunction (n : ℕ) :
    Continuous (deriv (TauCeti.hermiteFunction n)) := by
  have hfun : deriv (TauCeti.hermiteFunction n) = fun x : ℝ ↦
      Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) x -
        Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) x :=
    funext fun x ↦ TauCeti.deriv_hermiteFunction n x
  rw [hfun]
  exact ((TauCeti.continuous_hermiteFunction (n - 1)).const_mul _).sub
    ((TauCeti.continuous_hermiteFunction (n + 1)).const_mul _)

private lemma tendsto_deriv_hermiteFunction_atTop (n : ℕ) :
    Tendsto (deriv (TauCeti.hermiteFunction n)) atTop (𝓝 0) := by
  have hfun : deriv (TauCeti.hermiteFunction n) = fun x : ℝ ↦
      Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) x -
        Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) x :=
    funext fun x ↦ TauCeti.deriv_hermiteFunction n x
  rw [hfun]
  simpa using ((tendsto_hermiteFunction_atTop_edge (n - 1)).const_mul _).sub
    ((tendsto_hermiteFunction_atTop_edge (n + 1)).const_mul _)

private lemma bounded_deriv_hermiteFunction (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |deriv (TauCeti.hermiteFunction n) x| ≤ B := by
  obtain ⟨B₁, _, h1⟩ := bounded_hermiteFunction (n - 1)
  obtain ⟨B₂, _, h2⟩ := bounded_hermiteFunction (n + 1)
  refine ⟨Real.sqrt ((n : ℝ) / 2) * B₁ + Real.sqrt (((n : ℝ) + 1) / 2) * B₂, by positivity,
    fun x ↦ ?_⟩
  rw [TauCeti.deriv_hermiteFunction]
  calc |Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) x -
        Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) x|
      ≤ |Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) x| +
          |Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) x| := abs_sub _ _
    _ = Real.sqrt ((n : ℝ) / 2) * |TauCeti.hermiteFunction (n - 1) x| +
          Real.sqrt (((n : ℝ) + 1) / 2) * |TauCeti.hermiteFunction (n + 1) x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (h1 x) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left (h2 x) (Real.sqrt_nonneg _))

private lemma integrable_mul_of_bounded {f g : ℝ → ℝ} (hf : Integrable f) (hg : Continuous g)
    {B : ℝ} (hbd : ∀ x : ℝ, |g x| ≤ B) :
    Integrable (fun x : ℝ ↦ f x * g x) :=
  (hf.norm.const_mul B).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hbd x) (abs_nonneg _))

private lemma integrable_comp_add_left_of_integrable {f : ℝ → ℝ} (hf : Integrable f) (a : ℝ) :
    Integrable (fun t : ℝ ↦ f (a + t)) := by
  simpa only [add_comm] using hf.comp_add_right a

/-! ### Part 1: GUE Christoffel--Darboux kernel and soft-edge Airy convergence -/

/-- The finite-`N` GUE Hermite correlation kernel `K_N(x, y) = ∑_{k < N} ψ_k(x) ψ_k(y)`. -/
def gueHermiteKernel (N : ℕ) (x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, TauCeti.hermiteFunction k x * TauCeti.hermiteFunction k y

/-- Definitional expansion of `ProbabilityTheory.gueHermiteKernel`. -/
theorem gueHermiteKernel_def (N : ℕ) (x y : ℝ) :
    gueHermiteKernel N x y =
      ∑ k ∈ Finset.range N, TauCeti.hermiteFunction k x * TauCeti.hermiteFunction k y := (rfl)

@[simp]
theorem gueHermiteKernel_zero (x y : ℝ) : gueHermiteKernel 0 x y = 0 := by
  simp [gueHermiteKernel_def]

/-- Symmetry of the GUE Hermite kernel: `K_N(x, y) = K_N(y, x)`. -/
theorem gueHermiteKernel_symm (N : ℕ) (x y : ℝ) :
    gueHermiteKernel N x y = gueHermiteKernel N y x := by
  simp only [gueHermiteKernel_def]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **Algebraic Christoffel--Darboux identity** for the GUE Hermite kernel:
`(x - y) K_{N+1}(x, y) = √((N + 1) / 2) (ψ_{N+1}(x) ψ_N(y) - ψ_N(x) ψ_{N+1}(y))`. -/
theorem mul_sub_gueHermiteKernel (N : ℕ) (x y : ℝ) :
    (x - y) * gueHermiteKernel (N + 1) x y =
      Real.sqrt (((N + 1 : ℕ) : ℝ) / 2) *
        (TauCeti.hermiteFunction (N + 1) x * TauCeti.hermiteFunction N y -
          TauCeti.hermiteFunction N x * TauCeti.hermiteFunction (N + 1) y) := by
  induction N with
  | zero =>
    simp only [gueHermiteKernel_def, zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_one]
    have hx := TauCeti.mul_hermiteFunction 0 x
    have hy := TauCeti.mul_hermiteFunction 0 y
    simp only [Nat.cast_zero, zero_add, zero_div, Real.sqrt_zero, zero_mul, add_zero] at hx hy
    linear_combination TauCeti.hermiteFunction 0 y * hx - TauCeti.hermiteFunction 0 x * hy
  | succ k ih =>
    have hsplit : gueHermiteKernel (k + 1 + 1) x y = gueHermiteKernel (k + 1) x y +
        TauCeti.hermiteFunction (k + 1) x * TauCeti.hermiteFunction (k + 1) y := by
      rw [gueHermiteKernel_def, gueHermiteKernel_def, Finset.sum_range_succ]
    rw [hsplit, mul_add, ih]
    have hx := TauCeti.mul_hermiteFunction (k + 1) x
    have hy := TauCeti.mul_hermiteFunction (k + 1) y
    simp only [Nat.add_sub_cancel] at hx hy
    push_cast at hx hy ⊢
    linear_combination TauCeti.hermiteFunction (k + 1) y * hx -
      TauCeti.hermiteFunction (k + 1) x * hy

private lemma hasDerivAt_gueHermiteKernel_diag (N : ℕ) (x y t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gueHermiteKernel (N + 1) (x + s) (y + s))
      (-Real.sqrt (((N + 1 : ℕ) : ℝ) / 2) *
        (TauCeti.hermiteFunction N (x + t) * TauCeti.hermiteFunction (N + 1) (y + t) +
          TauCeti.hermiteFunction (N + 1) (x + t) * TauCeti.hermiteFunction N (y + t))) t := by
  induction N with
  | zero =>
    have hfun : (fun s : ℝ ↦ gueHermiteKernel 1 (x + s) (y + s)) =
        fun s : ℝ ↦ TauCeti.hermiteFunction 0 (x + s) * TauCeti.hermiteFunction 0 (y + s) :=
      funext fun s ↦ by simp [gueHermiteKernel_def]
    rw [hfun]
    have hx := (TauCeti.hasDerivAt_hermiteFunction 0 (x + t)).comp t ((hasDerivAt_id t).const_add x)
    have hy := (TauCeti.hasDerivAt_hermiteFunction 0 (y + t)).comp t ((hasDerivAt_id t).const_add y)
    refine (hx.mul hy).congr_deriv ?_
    simp only [Function.comp_apply, Nat.cast_zero, zero_div, Real.sqrt_zero, zero_mul, zero_sub,
      zero_add, Nat.cast_one, mul_one]; ring
  | succ k ih =>
    have hfun : (fun s : ℝ ↦ gueHermiteKernel (k + 1 + 1) (x + s) (y + s)) =
        fun s : ℝ ↦ gueHermiteKernel (k + 1) (x + s) (y + s) +
          TauCeti.hermiteFunction (k + 1) (x + s) * TauCeti.hermiteFunction (k + 1) (y + s) :=
      funext fun s ↦ by rw [gueHermiteKernel_def, gueHermiteKernel_def, Finset.sum_range_succ]
    rw [hfun]
    have hx := (TauCeti.hasDerivAt_hermiteFunction (k + 1) (x + t)).comp t
      ((hasDerivAt_id t).const_add x)
    have hy := (TauCeti.hasDerivAt_hermiteFunction (k + 1) (y + t)).comp t
      ((hasDerivAt_id t).const_add y)
    refine (ih.add (hx.mul hy)).congr_deriv ?_
    simp only [Function.comp_apply, Nat.add_sub_cancel, mul_one]; push_cast; ring

/-- **Positive-shift integral representation** of the GUE Hermite kernel (valid on and off the
diagonal `x = y`):
`K_{N+1}(x, y) = √((N+1)/2) ∫_0^∞ (ψ_N(x+t) ψ_{N+1}(y+t) + ψ_{N+1}(x+t) ψ_N(y+t)) dt`. -/
theorem gueHermiteKernel_eq_integral_Ioi (N : ℕ) (x y : ℝ) :
    gueHermiteKernel (N + 1) x y =
      Real.sqrt (((N + 1 : ℕ) : ℝ) / 2) *
        ∫ t in Ioi (0 : ℝ),
          (TauCeti.hermiteFunction N (x + t) * TauCeti.hermiteFunction (N + 1) (y + t) +
            TauCeti.hermiteFunction (N + 1) (x + t) * TauCeti.hermiteFunction N (y + t)) := by
  obtain ⟨_, _, hbd₁⟩ := bounded_hermiteFunction (N + 1)
  obtain ⟨_, _, hbd₂⟩ := bounded_hermiteFunction N
  have hint1 : Integrable (fun t : ℝ ↦
      TauCeti.hermiteFunction N (x + t) * TauCeti.hermiteFunction (N + 1) (y + t)) :=
    integrable_mul_of_bounded
      (integrable_comp_add_left_of_integrable (TauCeti.integrable_hermiteFunction N) x)
      ((TauCeti.continuous_hermiteFunction (N + 1)).comp (continuous_const.add continuous_id))
      (fun t ↦ hbd₁ (y + t))
  have hint2 : Integrable (fun t : ℝ ↦
      TauCeti.hermiteFunction (N + 1) (x + t) * TauCeti.hermiteFunction N (y + t)) :=
    integrable_mul_of_bounded
      (integrable_comp_add_left_of_integrable (TauCeti.integrable_hermiteFunction (N + 1)) x)
      ((TauCeti.continuous_hermiteFunction N).comp (continuous_const.add continuous_id))
      (fun t ↦ hbd₂ (y + t))
  have htend : Tendsto (fun t : ℝ ↦ gueHermiteKernel (N + 1) (x + t) (y + t)) atTop (𝓝 0) := by
    have hsum := tendsto_sum_range_zero (m := N + 1)
      (f := fun k t ↦ TauCeti.hermiteFunction k (x + t) * TauCeti.hermiteFunction k (y + t))
      fun k _ ↦ by
        simpa using ((tendsto_hermiteFunction_atTop_edge k).comp
          (tendsto_atTop_add_const_left atTop x tendsto_id)).mul
          ((tendsto_hermiteFunction_atTop_edge k).comp
            (tendsto_atTop_add_const_left atTop y tendsto_id))
    exact hsum.congr fun t ↦ (gueHermiteKernel_def (N + 1) (x + t) (y + t)).symm
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (fun t _ ↦ hasDerivAt_gueHermiteKernel_diag N x y t)
    ((hint1.add hint2).const_mul (-Real.sqrt (((N + 1 : ℕ) : ℝ) / 2))).integrableOn htend
  rw [add_zero, add_zero, zero_sub, integral_const_mul] at hftc; linarith

private def gueEdgeIntegrand (N : ℕ) (ξ η w : ℝ) : ℝ :=
  ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12) *
      TauCeti.hermiteFunction N (hermiteEdgePt (N + 1) (ξ + w)))) *
    ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12) *
      TauCeti.hermiteFunction (N + 1) (hermiteEdgePt (N + 1) (η + w)))) +
  ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12) *
      TauCeti.hermiteFunction (N + 1) (hermiteEdgePt (N + 1) (ξ + w)))) *
    ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12) *
      TauCeti.hermiteFunction N (hermiteEdgePt (N + 1) (η + w))))

private lemma continuous_gueEdgeIntegrand (N : ℕ) (ξ η : ℝ) :
    Continuous (gueEdgeIntegrand N ξ η) := by
  unfold gueEdgeIntegrand
  have he : ∀ u : ℝ, Continuous (fun w : ℝ ↦ hermiteEdgePt (N + 1) (u + w)) := fun u ↦ by
    simp_rw [hermiteEdgePt_def]; fun_prop
  exact ((((TauCeti.continuous_hermiteFunction N).comp (he ξ)).const_mul _).const_mul _ |>.mul
    ((((TauCeti.continuous_hermiteFunction (N + 1)).comp (he η)).const_mul _).const_mul _)).add
    ((((TauCeti.continuous_hermiteFunction (N + 1)).comp (he ξ)).const_mul _).const_mul _ |>.mul
    ((((TauCeti.continuous_hermiteFunction N).comp (he η)).const_mul _).const_mul _))

private lemma gueHermiteKernel_edge_eq_integral_Ioi (N : ℕ) (ξ η : ℝ) :
    hermiteEdgeScale (N + 1) *
        gueHermiteKernel (N + 1) (hermiteEdgePt (N + 1) ξ) (hermiteEdgePt (N + 1) η) =
      (1 / 2 : ℝ) * ∫ w in Ioi (0 : ℝ), gueEdgeIntegrand N ξ η w := by
  have hN : 1 ≤ N + 1 := Nat.succ_pos N
  have hN0 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hN
  rw [gueHermiteKernel_eq_integral_Ioi N,
    integral_Ioi_edge_shift hN
      (fun u v ↦ TauCeti.hermiteFunction N u * TauCeti.hermiteFunction (N + 1) v +
        TauCeti.hermiteFunction (N + 1) u * TauCeti.hermiteFunction N v)]
  have hpref : hermiteEdgeScale (N + 1) *
      (Real.sqrt (((N + 1 : ℕ) : ℝ) / 2) * hermiteEdgeScale (N + 1)) =
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 : ℝ) / 4) * ((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12)) ^ 2 := by
    rw [hermiteEdgeScale_def, Real.sqrt_div hN0.le, Real.sqrt_eq_rpow ((N + 1 : ℕ) : ℝ),
      Real.sqrt_eq_rpow (2 : ℝ), mul_pow, ← Real.rpow_mul_natCast two_pos.le,
      ← Real.rpow_mul_natCast hN0.le, mul_inv]
    have h2 : ((2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ * ((2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ *
        ((2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 4 * (2 : ℕ)) := by
      rw [← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
        show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add two_pos]
      congr 1; norm_num
    have hNm : (((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6))⁻¹ *
        (((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6))⁻¹ * ((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) =
        ((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12 * (2 : ℕ)) := by
      rw [← Real.rpow_neg hN0.le, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; norm_num
    calc ((2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ * (((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6))⁻¹ *
          (((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) / (2 : ℝ) ^ ((1 : ℝ) / 2) *
            (((2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ * (((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6))⁻¹))
        = (((2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ * ((2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ *
            ((2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹) *
          ((((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6))⁻¹ * (((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6))⁻¹ *
            ((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) := by rw [div_eq_mul_inv]; ring
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 4 * (2 : ℕ)) *
            ((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12 * (2 : ℕ)) := by rw [h2, hNm]
      _ = _ := by ring
  rw [← mul_assoc, ← mul_assoc, show hermiteEdgeScale (N + 1) * Real.sqrt (((N + 1 : ℕ) : ℝ) / 2) *
      hermiteEdgeScale (N + 1) = hermiteEdgeScale (N + 1) *
        (Real.sqrt (((N + 1 : ℕ) : ℝ) / 2) * hermiteEdgeScale (N + 1)) by ring,
    hpref, mul_assoc, ← integral_const_mul]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by unfold gueEdgeIntegrand; ring

private lemma abs_gueEdgeIntegrand_le (s₀ : ℝ) :
    ∃ K > 0, ∀ N : ℕ, ∀ ξ η w : ℝ, s₀ ≤ ξ → s₀ ≤ η → 0 ≤ w →
      |gueEdgeIntegrand N ξ η w| ≤
        K * Real.exp (-(1 / 2) * (ξ + η)) * Real.exp (-(3 / 2 : ℝ) * w) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := abs_hermiteFunction_pred_edge_le s₀
  obtain ⟨C₂, hC₂, hbd₂⟩ := abs_hermiteFunction_edge_le s₀
  refine ⟨2 * ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (2 : ℝ) ^ (-(1 : ℝ) / 4) * C₁ * C₂ *
    Real.exp (-(1 / 2) * s₀)), by positivity, fun N ξ η w hξ hη hw ↦ ?_⟩
  unfold gueEdgeIntegrand
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 4) := by positivity
  have ha := abs_scaled_mul_le hp hp (hbd₁ N (ξ + w) (by linarith))
    (hbd₂ (N + 1) (Nat.succ_pos N) (η + w) (by linarith))
  have hb := abs_scaled_mul_le hp hp (hbd₂ (N + 1) (Nat.succ_pos N) (ξ + w) (by linarith))
    (hbd₁ N (η + w) (by linarith))
  have hexp1 : Real.exp (-(1 / 2) * (ξ + w)) * Real.exp (-(η + w)) ≤
      Real.exp (-(1 / 2) * s₀) * Real.exp (-(1 / 2) * (ξ + η)) * Real.exp (-(3 / 2 : ℝ) * w) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hexp2 : Real.exp (-(ξ + w)) * Real.exp (-(1 / 2) * (η + w)) ≤
      Real.exp (-(1 / 2) * s₀) * Real.exp (-(1 / 2) * (ξ + η)) * Real.exp (-(3 / 2 : ℝ) * w) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 4) * (2 : ℝ) ^ (-(1 : ℝ) / 4) * C₁ * C₂ := by
    positivity
  exact (abs_add_le _ _).trans (by nlinarith [ha, hb, hexp1, hexp2, hpos])

/-- **GUE soft-edge convergence to the Airy kernel** (on and off the diagonal):
`scale_{N+1} * K_{N+1}(x_{N+1}(ξ), x_{N+1}(η)) → (airyKernel ξ η).re`. -/
theorem tendsto_gueHermiteKernel_edge (ξ η : ℝ) :
    Tendsto (fun N : ℕ ↦ hermiteEdgeScale (N + 1) *
        gueHermiteKernel (N + 1) (hermiteEdgePt (N + 1) ξ) (hermiteEdgePt (N + 1) η))
      atTop (𝓝 (airyKernel ξ η).re) := by
  obtain ⟨K, _, hbd⟩ := abs_gueEdgeIntegrand_le (min ξ η)
  have hint_tend : Tendsto (fun N : ℕ ↦ ∫ w in Ioi (0 : ℝ), gueEdgeIntegrand N ξ η w) atTop
      (𝓝 (∫ w in Ioi (0 : ℝ), (Real.airyAi (ξ + w) * Real.airyAi (η + w) +
        Real.airyAi (ξ + w) * Real.airyAi (η + w)))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun w : ℝ ↦ K * Real.exp (-(1 / 2) * (ξ + η)) * Real.exp (-(3 / 2 : ℝ) * w))
      (fun N ↦ (continuous_gueEdgeIntegrand N ξ η).aestronglyMeasurable)
      ((integrableOn_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 3 / 2) 0).const_mul _)
      (fun N ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        simpa [Real.norm_eq_abs] using hbd N ξ η w (min_le_left ξ η) (min_le_right ξ η) hw.le)
      (Eventually.of_forall fun w ↦ by
        have h1 := tendsto_hermiteFunction_pred_edge (ξ + w)
        have h2 := tendsto_hermiteFunction_edge (η + w)
        have h3 := tendsto_hermiteFunction_edge (ξ + w)
        have h4 := tendsto_hermiteFunction_pred_edge (η + w)
        exact ((h1.mul h2).add (h3.mul h4)).congr fun N ↦ by
          unfold gueEdgeIntegrand; simp only [Nat.cast_add, Nat.cast_one]; ring)
  have hlim : (1 / 2 : ℝ) * ∫ w in Ioi (0 : ℝ),
      (Real.airyAi (ξ + w) * Real.airyAi (η + w) + Real.airyAi (ξ + w) * Real.airyAi (η + w)) =
      (airyKernel ξ η).re := by
    rw [tw_re_aiKer_eq_int_Ioi₁, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by ring
  rw [← hlim]
  exact (hint_tend.const_mul (1 / 2)).congr fun N ↦
    (gueHermiteKernel_edge_eq_integral_Ioi N ξ η).symm

/-- **Uniform exponential right-tail bound for the rescaled GUE Hermite kernel** on `[s₀, ∞)²`:
`|scale_{N+1} * K_{N+1}(x_{N+1}(ξ), x_{N+1}(η))| ≤ C * exp (-(1 / 2) * (ξ + η))`. -/
theorem abs_gueHermiteKernel_edge_le (s₀ : ℝ) :
    ∃ C > 0, ∀ N : ℕ, ∀ ξ η : ℝ, s₀ ≤ ξ → s₀ ≤ η →
      |hermiteEdgeScale (N + 1) *
          gueHermiteKernel (N + 1) (hermiteEdgePt (N + 1) ξ) (hermiteEdgePt (N + 1) η)| ≤
        C * Real.exp (-(1 / 2) * (ξ + η)) := by
  obtain ⟨K, hK, hbd⟩ := abs_gueEdgeIntegrand_le s₀
  refine ⟨K / 3, by positivity, fun N ξ η hξ hη ↦ ?_⟩
  rw [gueHermiteKernel_edge_eq_integral_Ioi N ξ η, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hint := abs_integral_Ioi_exp_le (continuous_gueEdgeIntegrand N ξ η)
    (by norm_num : (0 : ℝ) < 3 / 2) fun w hw ↦ hbd N ξ η w hξ hη hw.le
  linarith

/-! ### Part 2: Skew-orthogonal Hermite basis for GOE -/

/-- The GOE skew-symmetric bilinear pairing `⟨f, g⟩₁ = ∫ f(x) (ε g)(x) dx`. -/
def skewInner (f g : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, f x * skewEps g x

/-- Definitional expansion of `ProbabilityTheory.skewInner`. -/
theorem skewInner_def (f g : ℝ → ℝ) :
    skewInner f g = ∫ x : ℝ, f x * skewEps g x := (rfl)

/-- Even GOE skew-orthonormal basis function `q_{2j} = ψ_{2j}`. -/
def goeSkewEven (j : ℕ) (x : ℝ) : ℝ :=
  TauCeti.hermiteFunction (2 * j) x

/-- Definitional expansion of `ProbabilityTheory.goeSkewEven`. -/
theorem goeSkewEven_def (j : ℕ) (x : ℝ) :
    goeSkewEven j x = TauCeti.hermiteFunction (2 * j) x := (rfl)

/-- Odd GOE skew-orthonormal basis function `q_{2j+1} = ψ_{2j}'`. -/
def goeSkewOdd (j : ℕ) (x : ℝ) : ℝ :=
  deriv (TauCeti.hermiteFunction (2 * j)) x

/-- Definitional expansion of `ProbabilityTheory.goeSkewOdd`. -/
theorem goeSkewOdd_def (j : ℕ) (x : ℝ) :
    goeSkewOdd j x = deriv (TauCeti.hermiteFunction (2 * j)) x := (rfl)

/-- Skew-orthogonality of even--even basis functions: `⟨q_{2j}, q_{2k}⟩₁ = 0`. -/
theorem skewInner_goeSkewEven_even (j k : ℕ) :
    skewInner (goeSkewEven j) (goeSkewEven k) = 0 := by
  have hneg := integral_neg_eq_self
    (fun x : ℝ ↦ TauCeti.hermiteFunction (2 * j) x * hermiteEps (2 * k) x) volume
  have hodd : ∀ x : ℝ,
      TauCeti.hermiteFunction (2 * j) (-x) * hermiteEps (2 * k) (-x) =
      -(TauCeti.hermiteFunction (2 * j) x * hermiteEps (2 * k) x) := fun x ↦ by
    rw [TauCeti.hermiteFunction_neg, hermiteEps_neg]; simp [pow_mul, pow_succ]
  have hfun : (fun x : ℝ ↦ goeSkewEven j x * skewEps (goeSkewEven k) x) =
      fun x : ℝ ↦ TauCeti.hermiteFunction (2 * j) x * hermiteEps (2 * k) x :=
    funext fun x ↦ by rw [goeSkewEven_def, hermiteEps_def]; rfl
  rw [skewInner_def, hfun]; simp_rw [hodd, integral_neg] at hneg; linarith

/-- Skew-orthogonality of odd--odd basis functions: `⟨q_{2j+1}, q_{2k+1}⟩₁ = 0`. -/
theorem skewInner_goeSkewOdd_odd (j k : ℕ) :
    skewInner (goeSkewOdd j) (goeSkewOdd k) = 0 := by
  rw [skewInner_def]
  have hfun : (fun x : ℝ ↦ goeSkewOdd j x * skewEps (goeSkewOdd k) x) =
      fun x : ℝ ↦ deriv (TauCeti.hermiteFunction (2 * j)) x * TauCeti.hermiteFunction (2 * k) x :=
    funext fun x ↦ by
      rw [goeSkewOdd_def]; congr 1; exact skewEps_deriv_hermiteFunction (2 * k) x
  rw [hfun]
  have hneg := integral_neg_eq_self
    (fun x : ℝ ↦ deriv (TauCeti.hermiteFunction (2 * j)) x * TauCeti.hermiteFunction (2 * k) x)
    volume
  have hodd : ∀ x : ℝ,
      deriv (TauCeti.hermiteFunction (2 * j)) (-x) * TauCeti.hermiteFunction (2 * k) (-x) =
      -(deriv (TauCeti.hermiteFunction (2 * j)) x * TauCeti.hermiteFunction (2 * k) x) := fun x ↦ by
    have hd_neg : deriv (TauCeti.hermiteFunction (2 * j)) (-x) =
        -deriv (TauCeti.hermiteFunction (2 * j)) x := by
      rcases j with _ | j'
      · rw [TauCeti.deriv_hermiteFunction, TauCeti.deriv_hermiteFunction]
        simp [TauCeti.hermiteFunction_neg]
      · rw [TauCeti.deriv_hermiteFunction, TauCeti.deriv_hermiteFunction,
          show 2 * (j' + 1) - 1 = 2 * j' + 1 by omega, TauCeti.hermiteFunction_neg,
          TauCeti.hermiteFunction_neg]
        simp [pow_add, pow_mul]; ring
    rw [hd_neg, TauCeti.hermiteFunction_neg, pow_mul]; norm_num; ring
  simp_rw [hodd, integral_neg] at hneg; linarith

/-- Skew-orthonormality of even--odd basis functions: `⟨q_{2j}, q_{2k+1}⟩₁ = δ_{j,k}`. -/
theorem skewInner_goeSkewEven_odd (j k : ℕ) :
    skewInner (goeSkewEven j) (goeSkewOdd k) = if j = k then 1 else 0 := by
  rw [skewInner_def]
  have hfun : (fun x : ℝ ↦ goeSkewEven j x * skewEps (goeSkewOdd k) x) =
      fun x : ℝ ↦ TauCeti.hermiteFunction (2 * j) x * TauCeti.hermiteFunction (2 * k) x :=
    funext fun x ↦ by
      rw [goeSkewEven_def]; congr 1; exact skewEps_deriv_hermiteFunction (2 * k) x
  rw [hfun, TauCeti.integral_hermiteFunction_mul_hermiteFunction]
  have hiff : (2 * j = 2 * k) ↔ (j = k) := by omega
  simp [hiff]

/-- Skew-orthonormality of odd--even basis functions: `⟨q_{2j+1}, q_{2k}⟩₁ = -δ_{j,k}`. -/
theorem skewInner_goeSkewOdd_even (j k : ℕ) :
    skewInner (goeSkewOdd j) (goeSkewEven k) = if j = k then -1 else 0 := by
  have hfun : (fun x : ℝ ↦ goeSkewOdd j x * skewEps (goeSkewEven k) x) =
      fun x : ℝ ↦ deriv (TauCeti.hermiteFunction (2 * j)) x * hermiteEps (2 * k) x :=
    funext fun x ↦ by rw [goeSkewOdd_def, hermiteEps_def]; rfl
  rw [skewInner_def, hfun]
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ TauCeti.hermiteFunction (2 * j) t *
        hermiteEps (2 * k) t)
      (deriv (TauCeti.hermiteFunction (2 * j)) x * hermiteEps (2 * k) x +
        TauCeti.hermiteFunction (2 * j) x * TauCeti.hermiteFunction (2 * k) x) x := fun x ↦
    ((TauCeti.hasDerivAt_hermiteFunction (2 * j) x).differentiableAt.hasDerivAt).mul
      (hasDerivAt_hermiteEps (2 * k) x)
  have hint1 : Integrable (fun x : ℝ ↦
      deriv (TauCeti.hermiteFunction (2 * j)) x * hermiteEps (2 * k) x) :=
    integrable_mul_of_bounded (integrable_deriv_hermiteFunction (2 * j))
      (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_hermiteEps (2 * k) x).continuousAt)
      (abs_hermiteEps_le (2 * k))
  obtain ⟨_, _, hbdψ⟩ := bounded_hermiteFunction (2 * k)
  have hint2 : Integrable (fun x : ℝ ↦
      TauCeti.hermiteFunction (2 * j) x * TauCeti.hermiteFunction (2 * k) x) :=
    integrable_mul_of_bounded (TauCeti.integrable_hermiteFunction (2 * j))
      (TauCeti.continuous_hermiteFunction (2 * k)) hbdψ
  have htend_top : Tendsto (fun x : ℝ ↦ TauCeti.hermiteFunction (2 * j) x * hermiteEps (2 * k) x)
      atTop (𝓝 0) := by
    have h := (tendsto_hermiteFunction_atTop_edge (2 * j)).mul
      (tendsto_skewEps_atTop (TauCeti.integrable_hermiteFunction (2 * k)))
    simpa [hermiteEps_def] using h
  have htend_bot : Tendsto (fun x : ℝ ↦ TauCeti.hermiteFunction (2 * j) x * hermiteEps (2 * k) x)
      atBot (𝓝 0) := by
    have h := (tendsto_hermiteFunction_atBot_edge (2 * j)).mul
      (tendsto_skewEps_atBot (TauCeti.integrable_hermiteFunction (2 * k)))
    simpa [hermiteEps_def] using h
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv (hint1.add hint2) htend_bot htend_top
  rw [sub_zero, integral_add hint1 hint2,
    TauCeti.integral_hermiteFunction_mul_hermiteFunction] at hftc
  split_ifs at hftc ⊢ <;> first | linarith | omega

/-! ### Part 3: Finite-`N = 2m` GOE matrix kernel and exact rank-one / integral reductions -/

/-- The `(1, 1)` entry `S_{2m}(x, y)` of the finite-`N = 2m` GOE matrix kernel. -/
def goeHermiteS (m : ℕ) (x y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m,
    (TauCeti.hermiteFunction (2 * j) x * TauCeti.hermiteFunction (2 * j) y -
      deriv (TauCeti.hermiteFunction (2 * j)) x * hermiteEps (2 * j) y)

/-- Definitional expansion of `ProbabilityTheory.goeHermiteS`. -/
theorem goeHermiteS_def (m : ℕ) (x y : ℝ) :
    goeHermiteS m x y = ∑ j ∈ Finset.range m,
      (TauCeti.hermiteFunction (2 * j) x * TauCeti.hermiteFunction (2 * j) y -
        deriv (TauCeti.hermiteFunction (2 * j)) x * hermiteEps (2 * j) y) := (rfl)

@[simp]
theorem goeHermiteS_zero (x y : ℝ) : goeHermiteS 0 x y = 0 := by
  simp [goeHermiteS_def]

/-- The `(1, 2)` entry `D_{2m}(x, y) = -∂_y S_{2m}(x, y)` of the finite-`N = 2m` GOE kernel. -/
def goeHermiteD (m : ℕ) (x y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m,
    (deriv (TauCeti.hermiteFunction (2 * j)) x * TauCeti.hermiteFunction (2 * j) y -
      TauCeti.hermiteFunction (2 * j) x * deriv (TauCeti.hermiteFunction (2 * j)) y)

/-- Definitional expansion of `ProbabilityTheory.goeHermiteD`. -/
theorem goeHermiteD_def (m : ℕ) (x y : ℝ) :
    goeHermiteD m x y = ∑ j ∈ Finset.range m,
      (deriv (TauCeti.hermiteFunction (2 * j)) x * TauCeti.hermiteFunction (2 * j) y -
        TauCeti.hermiteFunction (2 * j) x * deriv (TauCeti.hermiteFunction (2 * j)) y) := (rfl)

@[simp]
theorem goeHermiteD_zero (x y : ℝ) : goeHermiteD 0 x y = 0 := by
  simp [goeHermiteD_def]

/-- Antisymmetry of `goeHermiteD`: `D_{2m}(y, x) = -D_{2m}(x, y)`. -/
theorem goeHermiteD_swap (m : ℕ) (x y : ℝ) :
    goeHermiteD m y x = -goeHermiteD m x y := by
  rw [goeHermiteD_def, goeHermiteD_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The smooth part `I_{2m}^{\text{smooth}}(x, y) = (ε_x S_{2m})(x, y)` of the `(2, 1)` entry. -/
def goeHermiteISmooth (m : ℕ) (x y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m,
    (hermiteEps (2 * j) x * TauCeti.hermiteFunction (2 * j) y -
      TauCeti.hermiteFunction (2 * j) x * hermiteEps (2 * j) y)

/-- Definitional expansion of `ProbabilityTheory.goeHermiteISmooth`. -/
theorem goeHermiteISmooth_def (m : ℕ) (x y : ℝ) :
    goeHermiteISmooth m x y = ∑ j ∈ Finset.range m,
      (hermiteEps (2 * j) x * TauCeti.hermiteFunction (2 * j) y -
        TauCeti.hermiteFunction (2 * j) x * hermiteEps (2 * j) y) := (rfl)

@[simp]
theorem goeHermiteISmooth_zero (x y : ℝ) : goeHermiteISmooth 0 x y = 0 := by
  simp [goeHermiteISmooth_def]

/-- Antisymmetry of `goeHermiteISmooth`:
`I_{2m}^{\text{smooth}}(y, x) = -I_{2m}^{\text{smooth}}(x, y)`. -/
theorem goeHermiteISmooth_swap (m : ℕ) (x y : ℝ) :
    goeHermiteISmooth m y x = -goeHermiteISmooth m x y := by
  rw [goeHermiteISmooth_def, goeHermiteISmooth_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The full `(2, 1)` entry `I_{2m}(x, y) = I_{2m}^{\text{smooth}}(x, y) - skewSign (x - y)` of the
finite-`N = 2m` GOE matrix kernel. -/
def goeHermiteI (m : ℕ) (x y : ℝ) : ℝ :=
  goeHermiteISmooth m x y - skewSign (x - y)

/-- Definitional expansion of `ProbabilityTheory.goeHermiteI`. -/
theorem goeHermiteI_def (m : ℕ) (x y : ℝ) :
    goeHermiteI m x y = goeHermiteISmooth m x y - skewSign (x - y) := (rfl)

/-- Antisymmetry of `goeHermiteI`: `I_{2m}(y, x) = -I_{2m}(x, y)`. -/
theorem goeHermiteI_swap (m : ℕ) (x y : ℝ) :
    goeHermiteI m y x = -goeHermiteI m x y := by
  rw [goeHermiteI_def, goeHermiteI_def, goeHermiteISmooth_swap,
    show y - x = -(x - y) by ring, skewSign_neg]; ring

private lemma skewEps_sub {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    skewEps (fun y ↦ f y - g y) x = skewEps f x - skewEps g x := by
  rw [skewEps_def, skewEps_def, skewEps_def,
    integral_sub hf.integrableOn hg.integrableOn, integral_sub hf.integrableOn hg.integrableOn]
  ring

private lemma skewEps_const_mul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    skewEps (fun y ↦ c * f y) x = c * skewEps f x := by
  rw [skewEps_def, skewEps_def, integral_const_mul, integral_const_mul]; ring

/-- Ladder relation for `hermiteEps`:
`ψ_{2j+1}(y) = √((2j + 1) / 2) (ε ψ_{2j})(y) - √((2j + 2) / 2) (ε ψ_{2j+2})(y)`. -/
theorem hermiteFunction_odd_eq_sub_hermiteEps (j : ℕ) (y : ℝ) :
    TauCeti.hermiteFunction (2 * j + 1) y =
      Real.sqrt (((2 * j + 1 : ℕ) : ℝ) / 2) * hermiteEps (2 * j) y -
        Real.sqrt (((2 * j + 2 : ℕ) : ℝ) / 2) * hermiteEps (2 * j + 2) y := by
  rw [← skewEps_deriv_hermiteFunction (2 * j + 1) y]
  have hfun : deriv (TauCeti.hermiteFunction (2 * j + 1)) = fun t : ℝ ↦
      Real.sqrt (((2 * j + 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (2 * j) t -
        Real.sqrt (((2 * j + 2 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (2 * j + 2) t :=
    funext fun t ↦ by
      rw [TauCeti.deriv_hermiteFunction (2 * j + 1) t, Nat.add_sub_cancel]; push_cast; ring_nf
  rw [hfun,
    skewEps_sub ((TauCeti.integrable_hermiteFunction (2 * j)).const_mul _)
      ((TauCeti.integrable_hermiteFunction (2 * j + 2)).const_mul _) y,
    skewEps_const_mul, skewEps_const_mul, hermiteEps_def, hermiteEps_def]

/-- **Exact GOE rank-one reduction**: for every `m ≥ 1`,
`S_{2m}(x, y) = K_{2m}(x, y) + √m · ψ_{2m-1}(x) · (ε ψ_{2m})(y)`. -/
theorem goeHermiteS_eq_gue_add_rankOne {m : ℕ} (hm : 1 ≤ m) (x y : ℝ) :
    goeHermiteS m x y =
      gueHermiteKernel (2 * m) x y +
        Real.sqrt (m : ℝ) * TauCeti.hermiteFunction (2 * m - 1) x * hermiteEps (2 * m) y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  induction k with
  | zero =>
    simp only [Nat.cast_one, Real.sqrt_one, one_mul, show 2 - 1 = 1 by decide]
    rw [goeHermiteS_def, Finset.range_one, Finset.sum_singleton, gueHermiteKernel_def,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hd0 : deriv (TauCeti.hermiteFunction 0) x =
        -Real.sqrt (1 / 2) * TauCeti.hermiteFunction 1 x := by
      rw [TauCeti.deriv_hermiteFunction 0 x]; norm_num
    have hl0 := hermiteFunction_odd_eq_sub_hermiteEps 0 y
    simp only [mul_zero, zero_add, Nat.cast_one, Nat.cast_ofNat] at hl0
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.sqrt_one, one_mul] at hl0
    rw [mul_zero, hd0]
    linear_combination -TauCeti.hermiteFunction 1 x * hl0
  | succ k ih =>
    have hS : goeHermiteS (k + 1 + 1) x y = goeHermiteS (k + 1) x y +
        (TauCeti.hermiteFunction (2 * (k + 1)) x * TauCeti.hermiteFunction (2 * (k + 1)) y -
          deriv (TauCeti.hermiteFunction (2 * (k + 1))) x * hermiteEps (2 * (k + 1)) y) := by
      rw [goeHermiteS_def, goeHermiteS_def, Finset.sum_range_succ]
    have hK : gueHermiteKernel (2 * (k + 1 + 1)) x y =
        gueHermiteKernel (2 * (k + 1)) x y +
          TauCeti.hermiteFunction (2 * (k + 1)) x * TauCeti.hermiteFunction (2 * (k + 1)) y +
          TauCeti.hermiteFunction (2 * (k + 1) + 1) x *
            TauCeti.hermiteFunction (2 * (k + 1) + 1) y := by
      rw [show 2 * (k + 1 + 1) = (2 * (k + 1) + 1) + 1 by omega, gueHermiteKernel_def,
        Finset.sum_range_succ, Finset.sum_range_succ, gueHermiteKernel_def]
    have hd : deriv (TauCeti.hermiteFunction (2 * (k + 1))) x =
        Real.sqrt ((k + 1 : ℕ) : ℝ) * TauCeti.hermiteFunction (2 * (k + 1) - 1) x -
          Real.sqrt (((2 * (k + 1) + 1 : ℕ) : ℝ) / 2) *
            TauCeti.hermiteFunction (2 * (k + 1) + 1) x := by
      rw [TauCeti.deriv_hermiteFunction]; congr 2 <;> (push_cast; ring_nf)
    have hl := hermiteFunction_odd_eq_sub_hermiteEps (k + 1) y
    have hsq : Real.sqrt (((2 * (k + 1) + 2 : ℕ) : ℝ) / 2) = Real.sqrt ((k + 1 + 1 : ℕ) : ℝ) := by
      congr 1; push_cast; ring
    rw [hsq] at hl
    rw [hS, ih (Nat.succ_pos k), hK, hd,
      show 2 * (k + 1 + 1) - 1 = 2 * (k + 1) + 1 by omega,
      show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega]
    linear_combination -TauCeti.hermiteFunction (2 * (k + 1) + 1) x * hl

/-- Right partial derivative of `goeHermiteS`: `∂_y S_{2m}(x, y) = -D_{2m}(x, y)`. -/
theorem hasDerivAt_goeHermiteS_right (m : ℕ) (x y : ℝ) :
    HasDerivAt (goeHermiteS m x) (-goeHermiteD m x y) y := by
  have hfun : goeHermiteS m x = fun t ↦ ∑ j ∈ Finset.range m,
      (TauCeti.hermiteFunction (2 * j) x * TauCeti.hermiteFunction (2 * j) t -
        deriv (TauCeti.hermiteFunction (2 * j)) x * hermiteEps (2 * j) t) :=
    funext fun t ↦ goeHermiteS_def m x t
  rw [hfun]
  have hsum := HasDerivAt.fun_sum (u := Finset.range m)
    (A := fun j t ↦ TauCeti.hermiteFunction (2 * j) x * TauCeti.hermiteFunction (2 * j) t -
      deriv (TauCeti.hermiteFunction (2 * j)) x * hermiteEps (2 * j) t)
    (A' := fun j ↦ TauCeti.hermiteFunction (2 * j) x * deriv (TauCeti.hermiteFunction (2 * j)) y -
      deriv (TauCeti.hermiteFunction (2 * j)) x * TauCeti.hermiteFunction (2 * j) y)
    (x := y) fun j _ ↦
      (((TauCeti.hasDerivAt_hermiteFunction (2 * j) y).differentiableAt.hasDerivAt).const_mul _).sub
        ((hasDerivAt_hermiteEps (2 * j) y).const_mul _)
  refine hsum.congr_deriv ?_
  rw [goeHermiteD_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Left partial derivative of `goeHermiteISmooth`:
`∂_x I_{2m}^{\text{smooth}}(x, y) = S_{2m}(x, y)`. -/
theorem hasDerivAt_goeHermiteISmooth_left (m : ℕ) (x y : ℝ) :
    HasDerivAt (fun u : ℝ ↦ goeHermiteISmooth m u y) (goeHermiteS m x y) x := by
  have hfun : (fun u : ℝ ↦ goeHermiteISmooth m u y) = fun u ↦ ∑ j ∈ Finset.range m,
      (hermiteEps (2 * j) u * TauCeti.hermiteFunction (2 * j) y -
        TauCeti.hermiteFunction (2 * j) u * hermiteEps (2 * j) y) :=
    funext fun u ↦ goeHermiteISmooth_def m u y
  rw [hfun, goeHermiteS_def]
  exact HasDerivAt.fun_sum (u := Finset.range m) fun j _ ↦
    ((hasDerivAt_hermiteEps (2 * j) x).mul_const _).sub
      (((TauCeti.hasDerivAt_hermiteFunction (2 * j) x).differentiableAt.hasDerivAt).mul_const _)

private lemma hasDerivAt_deriv_hermiteFunction (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (TauCeti.hermiteFunction n))
      (Real.sqrt ((n : ℝ) / 2) * deriv (TauCeti.hermiteFunction (n - 1)) x -
        Real.sqrt (((n : ℝ) + 1) / 2) * deriv (TauCeti.hermiteFunction (n + 1)) x) x := by
  have hfun : deriv (TauCeti.hermiteFunction n) = fun t : ℝ ↦
      Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) t -
        Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) t :=
    funext fun t ↦ TauCeti.deriv_hermiteFunction n t
  rw [hfun]
  exact (((TauCeti.hasDerivAt_hermiteFunction (n - 1) x).differentiableAt.hasDerivAt).const_mul
    _).sub
    (((TauCeti.hasDerivAt_hermiteFunction (n + 1) x).differentiableAt.hasDerivAt).const_mul _)

private lemma hasDerivAt_goeHermiteD_diag {m : ℕ} (hm : 1 ≤ m) (x y t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ goeHermiteD m (x + s) (y + s))
      (-Real.sqrt (m : ℝ) *
        (deriv (TauCeti.hermiteFunction (2 * m - 1)) (x + t) *
            TauCeti.hermiteFunction (2 * m) (y + t) -
          TauCeti.hermiteFunction (2 * m) (x + t) *
            deriv (TauCeti.hermiteFunction (2 * m - 1)) (y + t))) t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hterm : ∀ j : ℕ,
      HasDerivAt (fun s : ℝ ↦
        deriv (TauCeti.hermiteFunction (2 * j)) (x + s) * TauCeti.hermiteFunction (2 * j) (y + s) -
          TauCeti.hermiteFunction (2 * j) (x + s) * deriv (TauCeti.hermiteFunction (2 * j)) (y + s))
        (Real.sqrt (j : ℝ) * (deriv (TauCeti.hermiteFunction (2 * j - 1)) (x + t) *
            TauCeti.hermiteFunction (2 * j) (y + t) -
            TauCeti.hermiteFunction (2 * j) (x + t) *
            deriv (TauCeti.hermiteFunction (2 * j - 1)) (y + t)) -
          Real.sqrt ((j + 1 : ℕ) : ℝ) * (deriv (TauCeti.hermiteFunction (2 * j + 1)) (x + t) *
            TauCeti.hermiteFunction (2 * j + 2) (y + t) -
            TauCeti.hermiteFunction (2 * j + 2) (x + t) *
            deriv (TauCeti.hermiteFunction (2 * j + 1)) (y + t))) t := fun j ↦ by
    have hdx := (hasDerivAt_deriv_hermiteFunction (2 * j) (x + t)).comp t
      ((hasDerivAt_id t).const_add x)
    have hdy := (hasDerivAt_deriv_hermiteFunction (2 * j) (y + t)).comp t
      ((hasDerivAt_id t).const_add y)
    have hx := (TauCeti.hasDerivAt_hermiteFunction (2 * j) (x + t)).differentiableAt.hasDerivAt
      |>.comp t ((hasDerivAt_id t).const_add x)
    have hy := (TauCeti.hasDerivAt_hermiteFunction (2 * j) (y + t)).differentiableAt.hasDerivAt
      |>.comp t ((hasDerivAt_id t).const_add y)
    refine ((hdx.mul hy).sub (hx.mul hdy)).congr_deriv ?_
    have hlx := TauCeti.deriv_hermiteFunction (2 * j + 1) (x + t)
    have hly := TauCeti.deriv_hermiteFunction (2 * j + 1) (y + t)
    simp only [Function.comp_apply, Nat.add_sub_cancel, mul_one] at hlx hly ⊢
    have hsq1 : Real.sqrt (((2 * j : ℕ) : ℝ) / 2) = Real.sqrt (j : ℝ) := by
      congr 1; push_cast; ring
    have hsq2 : Real.sqrt ((((2 * j + 1 : ℕ) : ℝ) + 1) / 2) = Real.sqrt ((j + 1 : ℕ) : ℝ) := by
      congr 1; push_cast; ring
    have hcast : (((2 * j + 1 : ℕ) : ℝ) / 2) = (((2 * j : ℕ) : ℝ) + 1) / 2 := by push_cast; ring
    rw [hsq1]; rw [hsq2, hcast] at hlx hly
    linear_combination
      deriv (TauCeti.hermiteFunction (2 * j + 1)) (x + t) * hly -
      deriv (TauCeti.hermiteFunction (2 * j + 1)) (y + t) * hlx
  have hfun : (fun s : ℝ ↦ goeHermiteD (k + 1) (x + s) (y + s)) = fun s ↦
      ∑ j ∈ Finset.range (k + 1),
        (deriv (TauCeti.hermiteFunction (2 * j)) (x + s) * TauCeti.hermiteFunction (2 * j) (y + s) -
          TauCeti.hermiteFunction (2 * j) (x + s) *
            deriv (TauCeti.hermiteFunction (2 * j)) (y + s)) :=
    funext fun s ↦ goeHermiteD_def (k + 1) (x + s) (y + s)
  rw [hfun]
  refine (HasDerivAt.fun_sum (u := Finset.range (k + 1)) fun j _ ↦ hterm j).congr_deriv ?_
  let a : ℕ → ℝ := fun j ↦
    Real.sqrt (j : ℝ) * (deriv (TauCeti.hermiteFunction (2 * j - 1)) (x + t) *
      TauCeti.hermiteFunction (2 * j) (y + t) -
      TauCeti.hermiteFunction (2 * j) (x + t) *
      deriv (TauCeti.hermiteFunction (2 * j - 1)) (y + t))
  have hcongr : ∑ j ∈ Finset.range (k + 1),
      (Real.sqrt (j : ℝ) * (deriv (TauCeti.hermiteFunction (2 * j - 1)) (x + t) *
          TauCeti.hermiteFunction (2 * j) (y + t) -
          TauCeti.hermiteFunction (2 * j) (x + t) *
          deriv (TauCeti.hermiteFunction (2 * j - 1)) (y + t)) -
        Real.sqrt ((j + 1 : ℕ) : ℝ) * (deriv (TauCeti.hermiteFunction (2 * j + 1)) (x + t) *
          TauCeti.hermiteFunction (2 * j + 2) (y + t) -
          TauCeti.hermiteFunction (2 * j + 2) (x + t) *
          deriv (TauCeti.hermiteFunction (2 * j + 1)) (y + t))) =
      ∑ j ∈ Finset.range (k + 1), (a j - a (j + 1)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [a]
      rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) = 2 * j + 2 by omega]
  rw [hcongr, Finset.sum_range_sub' a (k + 1)]
  dsimp only [a]; simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, zero_sub, neg_mul]

/-- **Positive-shift integral representation of `goeHermiteD`** (for `m ≥ 1`):
`D_{2m}(x, y) = √m ∫_0^∞ (ψ_{2m-1}'(x + t) ψ_{2m}(y + t) - ψ_{2m}(x + t) ψ_{2m-1}'(y + t)) dt`. -/
theorem goeHermiteD_eq_integral_Ioi {m : ℕ} (hm : 1 ≤ m) (x y : ℝ) :
    goeHermiteD m x y =
      Real.sqrt (m : ℝ) * ∫ t in Ioi (0 : ℝ),
        (deriv (TauCeti.hermiteFunction (2 * m - 1)) (x + t) *
            TauCeti.hermiteFunction (2 * m) (y + t) -
          TauCeti.hermiteFunction (2 * m) (x + t) *
            deriv (TauCeti.hermiteFunction (2 * m - 1)) (y + t)) := by
  obtain ⟨_, _, hbd₁⟩ := bounded_hermiteFunction (2 * m)
  obtain ⟨_, _, hbd₂⟩ := bounded_deriv_hermiteFunction (2 * m - 1)
  have hint1 : Integrable (fun t : ℝ ↦
      deriv (TauCeti.hermiteFunction (2 * m - 1)) (x + t) *
        TauCeti.hermiteFunction (2 * m) (y + t)) :=
    integrable_mul_of_bounded
      (integrable_comp_add_left_of_integrable (integrable_deriv_hermiteFunction (2 * m - 1)) x)
      ((TauCeti.continuous_hermiteFunction (2 * m)).comp (continuous_const.add continuous_id))
      (fun t ↦ hbd₁ (y + t))
  have hint2 : Integrable (fun t : ℝ ↦
      TauCeti.hermiteFunction (2 * m) (x + t) *
        deriv (TauCeti.hermiteFunction (2 * m - 1)) (y + t)) :=
    integrable_mul_of_bounded
      (integrable_comp_add_left_of_integrable (TauCeti.integrable_hermiteFunction (2 * m)) x)
      ((continuous_deriv_hermiteFunction (2 * m - 1)).comp (continuous_const.add continuous_id))
      (fun t ↦ hbd₂ (y + t))
  have htend : Tendsto (fun t : ℝ ↦ goeHermiteD m (x + t) (y + t)) atTop (𝓝 0) := by
    have hsum := tendsto_sum_range_zero (m := m)
      (f := fun j t ↦ deriv (TauCeti.hermiteFunction (2 * j)) (x + t) *
          TauCeti.hermiteFunction (2 * j) (y + t) -
        TauCeti.hermiteFunction (2 * j) (x + t) * deriv (TauCeti.hermiteFunction (2 * j)) (y + t))
      fun j _ ↦ by
        have hx := tendsto_atTop_add_const_left atTop x tendsto_id
        have hy := tendsto_atTop_add_const_left atTop y tendsto_id
        simpa using (((tendsto_deriv_hermiteFunction_atTop (2 * j)).comp hx).mul
          ((tendsto_hermiteFunction_atTop_edge (2 * j)).comp hy)).sub
          (((tendsto_hermiteFunction_atTop_edge (2 * j)).comp hx).mul
            ((tendsto_deriv_hermiteFunction_atTop (2 * j)).comp hy))
    exact hsum.congr fun t ↦ (goeHermiteD_def m (x + t) (y + t)).symm
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (fun t _ ↦ hasDerivAt_goeHermiteD_diag hm x y t)
    ((hint1.sub hint2).const_mul (-Real.sqrt (m : ℝ))).integrableOn htend
  rw [add_zero, add_zero, zero_sub, integral_const_mul] at hftc; linarith

/-- **Positive-shift integral representation of `goeHermiteISmooth`** (for `m ≥ 1`):
`I_{2m}^{\text{smooth}}(x, y) = -√m ∫_0^∞ (ψ_{2m-1}(x+t)(εψ_{2m})(y+t) - (x ↔ y)) dt`. -/
theorem goeHermiteISmooth_eq_integral_Ioi {m : ℕ} (hm : 1 ≤ m) (x y : ℝ) :
    goeHermiteISmooth m x y =
      -Real.sqrt (m : ℝ) * ∫ t in Ioi (0 : ℝ),
        (TauCeti.hermiteFunction (2 * m - 1) (x + t) * hermiteEps (2 * m) (y + t) -
          hermiteEps (2 * m) (x + t) * TauCeti.hermiteFunction (2 * m - 1) (y + t)) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ goeHermiteISmooth m (x + s) (y + s))
      (Real.sqrt (m : ℝ) *
        (TauCeti.hermiteFunction (2 * m - 1) (x + t) * hermiteEps (2 * m) (y + t) -
          hermiteEps (2 * m) (x + t) * TauCeti.hermiteFunction (2 * m - 1) (y + t))) t := fun t ↦ by
    have hfun : (fun s : ℝ ↦ goeHermiteISmooth m (x + s) (y + s)) = fun s ↦
        ∑ j ∈ Finset.range m,
          (hermiteEps (2 * j) (x + s) * TauCeti.hermiteFunction (2 * j) (y + s) -
            TauCeti.hermiteFunction (2 * j) (x + s) * hermiteEps (2 * j) (y + s)) :=
      funext fun s ↦ goeHermiteISmooth_def m (x + s) (y + s)
    rw [hfun]
    have hsum := HasDerivAt.fun_sum (u := Finset.range m) (x := t) fun j _ ↦
      (((hasDerivAt_hermiteEps (2 * j) (x + t)).comp t ((hasDerivAt_id t).const_add x)).mul
        (((TauCeti.hasDerivAt_hermiteFunction (2 * j) (y + t)).differentiableAt.hasDerivAt).comp t
          ((hasDerivAt_id t).const_add y))).sub
      ((((TauCeti.hasDerivAt_hermiteFunction (2 * j) (x + t)).differentiableAt.hasDerivAt).comp t
          ((hasDerivAt_id t).const_add x)).mul
        ((hasDerivAt_hermiteEps (2 * j) (y + t)).comp t ((hasDerivAt_id t).const_add y)))
    refine hsum.congr_deriv ?_
    have hSdiff : goeHermiteS m (x + t) (y + t) - goeHermiteS m (y + t) (x + t) =
        Real.sqrt (m : ℝ) *
          (TauCeti.hermiteFunction (2 * m - 1) (x + t) * hermiteEps (2 * m) (y + t) -
            hermiteEps (2 * m) (x + t) * TauCeti.hermiteFunction (2 * m - 1) (y + t)) := by
      rw [goeHermiteS_eq_gue_add_rankOne hm, goeHermiteS_eq_gue_add_rankOne hm,
        gueHermiteKernel_symm (2 * m) (y + t) (x + t)]; ring
    rw [← hSdiff, goeHermiteS_def, goeHermiteS_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Function.comp_apply, mul_one]; ring
  have hcont_eps : Continuous (hermiteEps (2 * m)) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_hermiteEps (2 * m) z).continuousAt
  have hint1 : Integrable (fun t : ℝ ↦
      TauCeti.hermiteFunction (2 * m - 1) (x + t) * hermiteEps (2 * m) (y + t)) :=
    integrable_mul_of_bounded
      (integrable_comp_add_left_of_integrable (TauCeti.integrable_hermiteFunction (2 * m - 1)) x)
      (hcont_eps.comp (by fun_prop : Continuous fun t : ℝ ↦ y + t))
      (fun t ↦ abs_hermiteEps_le (2 * m) (y + t))
  have hint2 : Integrable (fun t : ℝ ↦
      hermiteEps (2 * m) (x + t) * TauCeti.hermiteFunction (2 * m - 1) (y + t)) := by
    have h := integrable_mul_of_bounded
      (integrable_comp_add_left_of_integrable (TauCeti.integrable_hermiteFunction (2 * m - 1)) y)
      (hcont_eps.comp (by fun_prop : Continuous fun t : ℝ ↦ x + t))
      (fun t ↦ abs_hermiteEps_le (2 * m) (x + t))
    exact h.congr (Eventually.of_forall fun t ↦ mul_comm _ _)
  have htend : Tendsto (fun t : ℝ ↦ goeHermiteISmooth m (x + t) (y + t)) atTop (𝓝 0) := by
    have hsum := tendsto_sum_range_zero (m := m)
      (f := fun j t ↦ hermiteEps (2 * j) (x + t) * TauCeti.hermiteFunction (2 * j) (y + t) -
        TauCeti.hermiteFunction (2 * j) (x + t) * hermiteEps (2 * j) (y + t))
      fun j _ ↦ by
        have he := tendsto_skewEps_atTop (TauCeti.integrable_hermiteFunction (2 * j))
        have hx := tendsto_atTop_add_const_left atTop x tendsto_id
        have hy := tendsto_atTop_add_const_left atTop y tendsto_id
        simpa [hermiteEps_def] using
          ((he.comp hx).mul ((tendsto_hermiteFunction_atTop_edge (2 * j)).comp hy)).sub
          (((tendsto_hermiteFunction_atTop_edge (2 * j)).comp hx).mul (he.comp hy))
    exact hsum.congr fun t ↦ (goeHermiteISmooth_def m (x + t) (y + t)).symm
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (fun t _ ↦ hderiv t) ((hint1.sub hint2).const_mul (Real.sqrt (m : ℝ))).integrableOn htend
  rw [add_zero, add_zero, zero_sub, integral_const_mul] at hftc; linarith

/-! ### Part 4: Limiting GOE Airy matrix kernel and soft-edge convergence + tail bounds -/

/-- Limiting `(1, 1)` entry of the GOE Airy matrix kernel:
`S_GOE(ξ, η) = K_Airy(ξ, η) + (1 / 2) Ai(ξ) (1 - ∫_η^∞ Ai(u) du)`. -/
def goeAiryS (ξ η : ℝ) : ℝ :=
  (airyKernel ξ η).re + (1 / 2 : ℝ) * Real.airyAi ξ * (1 - ∫ u in Ioi η, Real.airyAi u)

/-- Definitional expansion of `ProbabilityTheory.goeAiryS`. -/
theorem goeAiryS_def (ξ η : ℝ) :
    goeAiryS ξ η =
      (airyKernel ξ η).re + (1 / 2 : ℝ) * Real.airyAi ξ * (1 - ∫ u in Ioi η, Real.airyAi u) :=
  (rfl)

/-- Limiting `(1, 2)` entry of the GOE Airy matrix kernel:
`D_GOE(ξ, η) = (1 / 2) ∫_0^∞ (Ai'(ξ + w) Ai(η + w) - Ai(ξ + w) Ai'(η + w)) dw`. -/
def goeAiryD (ξ η : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ w in Ioi (0 : ℝ),
    (deriv Real.airyAi (ξ + w) * Real.airyAi (η + w) -
      Real.airyAi (ξ + w) * deriv Real.airyAi (η + w))

/-- Definitional expansion of `ProbabilityTheory.goeAiryD`. -/
theorem goeAiryD_def (ξ η : ℝ) :
    goeAiryD ξ η = (1 / 2 : ℝ) * ∫ w in Ioi (0 : ℝ),
      (deriv Real.airyAi (ξ + w) * Real.airyAi (η + w) -
        Real.airyAi (ξ + w) * deriv Real.airyAi (η + w)) := (rfl)

/-- Antisymmetry of `goeAiryD`: `D_GOE(η, ξ) = -D_GOE(ξ, η)`. -/
theorem goeAiryD_swap (ξ η : ℝ) : goeAiryD η ξ = -goeAiryD ξ η := by
  rw [goeAiryD_def, goeAiryD_def, ← mul_neg, ← integral_neg]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by ring

/-- Smooth part of the limiting `(2, 1)` entry of the GOE Airy matrix kernel:
`I_GOE^{\text{smooth}}(ξ, η) = -(1 / 2) ∫_0^∞ (Ai(ξ + w)(1 - ∫_{η+w}^∞ Ai) - (ξ ↔ η)) dw`. -/
def goeAiryISmooth (ξ η : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ w in Ioi (0 : ℝ),
    (Real.airyAi (ξ + w) * (1 - ∫ u in Ioi (η + w), Real.airyAi u) -
      Real.airyAi (η + w) * (1 - ∫ u in Ioi (ξ + w), Real.airyAi u))

/-- Definitional expansion of `ProbabilityTheory.goeAiryISmooth`. -/
theorem goeAiryISmooth_def (ξ η : ℝ) :
    goeAiryISmooth ξ η = -(1 / 2 : ℝ) * ∫ w in Ioi (0 : ℝ),
      (Real.airyAi (ξ + w) * (1 - ∫ u in Ioi (η + w), Real.airyAi u) -
        Real.airyAi (η + w) * (1 - ∫ u in Ioi (ξ + w), Real.airyAi u)) := (rfl)

/-- Antisymmetry of `goeAiryISmooth`:
`I_GOE^{\text{smooth}}(η, ξ) = -I_GOE^{\text{smooth}}(ξ, η)`. -/
theorem goeAiryISmooth_swap (ξ η : ℝ) : goeAiryISmooth η ξ = -goeAiryISmooth ξ η := by
  rw [goeAiryISmooth_def, goeAiryISmooth_def, ← mul_neg, ← integral_neg]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by ring

/-- Limiting `(2, 1)` entry of the GOE Airy matrix kernel:
`I_GOE(ξ, η) = I_GOE^{\text{smooth}}(ξ, η) - skewSign (ξ - η)`. -/
def goeAiryI (ξ η : ℝ) : ℝ :=
  goeAiryISmooth ξ η - skewSign (ξ - η)

/-- Definitional expansion of `ProbabilityTheory.goeAiryI`. -/
theorem goeAiryI_def (ξ η : ℝ) :
    goeAiryI ξ η = goeAiryISmooth ξ η - skewSign (ξ - η) := (rfl)

/-- Antisymmetry of `goeAiryI`: `I_GOE(η, ξ) = -I_GOE(ξ, η)`. -/
theorem goeAiryI_swap (ξ η : ℝ) : goeAiryI η ξ = -goeAiryI ξ η := by
  rw [goeAiryI_def, goeAiryI_def, goeAiryISmooth_swap,
    show η - ξ = -(ξ - η) by ring, skewSign_neg]; ring

private lemma goeScale_mul_sqrt_eq {m : ℕ} (hm : 1 ≤ m) :
    hermiteEdgeScale (2 * m) * Real.sqrt (m : ℝ) =
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 : ℝ) / 4) * ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 12)) *
        ((2 : ℝ) ^ ((1 : ℝ) / 4) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 4))) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2m0 : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  rw [hermiteEdgeScale_def, show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; ring, mul_inv]
  have h1 : (Real.sqrt 2)⁻¹ * Real.sqrt (m : ℝ) = (1 / 2 : ℝ) * (2 * (m : ℝ)) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow (m : ℝ), Real.mul_rpow two_pos.le hm0.le, Real.sqrt_eq_rpow (2 : ℝ)]
    have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) * (1 / 2 : ℝ) = ((2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add two_pos,
        ← Real.rpow_neg two_pos.le]; congr 1; norm_num
    linear_combination -(m : ℝ) ^ ((1 : ℝ) / 2) * h2
  have h2 : ((2 * (m : ℝ)) ^ ((1 : ℝ) / 6))⁻¹ * (2 * (m : ℝ)) ^ ((1 : ℝ) / 2) =
      (2 * (m : ℝ)) ^ ((1 : ℝ) / 12) * (2 * (m : ℝ)) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_neg h2m0.le, ← Real.rpow_add h2m0, ← Real.rpow_add h2m0]; congr 1; norm_num
  have h3 : (2 : ℝ) ^ (-(1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add two_pos]; norm_num
  calc (Real.sqrt 2)⁻¹ * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 6))⁻¹ * Real.sqrt (m : ℝ)
      = ((2 * (m : ℝ)) ^ ((1 : ℝ) / 6))⁻¹ * ((Real.sqrt 2)⁻¹ * Real.sqrt (m : ℝ)) := by ring
    _ = (1 / 2 : ℝ) * (((2 * (m : ℝ)) ^ ((1 : ℝ) / 6))⁻¹ * (2 * (m : ℝ)) ^ ((1 : ℝ) / 2)) := by
        rw [h1]; ring
    _ = (1 / 2 : ℝ) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 12) * (2 * (m : ℝ)) ^ ((1 : ℝ) / 4)) *
          ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4)) := by rw [h2, h3, mul_one]
    _ = _ := by ring

/-- **GOE soft-edge convergence for `S_{2m}`**:
`scale_{2(m+1)} * S_{2(m+1)}(x_{2(m+1)}(ξ), x_{2(m+1)}(η)) → goeAiryS ξ η`. -/
theorem tendsto_goeHermiteS_edge (ξ η : ℝ) :
    Tendsto (fun m : ℕ ↦ hermiteEdgeScale (2 * (m + 1)) *
        goeHermiteS (m + 1) (hermiteEdgePt (2 * (m + 1)) ξ) (hermiteEdgePt (2 * (m + 1)) η))
      atTop (𝓝 (goeAiryS ξ η)) := by
  have hsub : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have hK : Tendsto (fun m : ℕ ↦ hermiteEdgeScale (2 * (m + 1)) *
      gueHermiteKernel (2 * (m + 1)) (hermiteEdgePt (2 * (m + 1)) ξ)
        (hermiteEdgePt (2 * (m + 1)) η)) atTop (𝓝 (airyKernel ξ η).re) :=
    ((tendsto_gueHermiteKernel_edge ξ η).comp hsub).congr fun k ↦ by
      dsimp only [Function.comp_def]; rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
  have hψ : Tendsto (fun m : ℕ ↦
      (2 : ℝ) ^ (-(1 : ℝ) / 4) * ((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 12) *
        TauCeti.hermiteFunction (2 * (m + 1) - 1) (hermiteEdgePt (2 * (m + 1)) ξ))
      atTop (𝓝 (Real.airyAi ξ)) :=
    ((tendsto_hermiteFunction_pred_edge ξ).comp hsub).congr fun k ↦ by
      dsimp only [Function.comp_def]
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      push_cast; ring_nf
  have heps : Tendsto (fun m : ℕ ↦
      (2 : ℝ) ^ ((1 : ℝ) / 4) * ((2 * ((m + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)) *
        hermiteEps (2 * (m + 1)) (hermiteEdgePt (2 * (m + 1)) η))
      atTop (𝓝 (1 - ∫ u in Ioi η, Real.airyAi u)) :=
    ((tendsto_hermiteEps_even_edge η).comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl
  have hsum := hK.add ((hψ.const_mul (1 / 2)).mul heps)
  rw [← goeAiryS_def] at hsum
  refine hsum.congr fun m ↦ ?_
  have hS := goeHermiteS_eq_gue_add_rankOne (m := m + 1) (Nat.succ_pos m)
    (hermiteEdgePt (2 * (m + 1)) ξ) (hermiteEdgePt (2 * (m + 1)) η)
  have hsc := goeScale_mul_sqrt_eq (m := m + 1) (Nat.succ_pos m)
  rw [hS, mul_add (hermiteEdgeScale _), ← mul_assoc (hermiteEdgeScale _),
    ← mul_assoc (hermiteEdgeScale _), hsc]; ring

/-- **Uniform soft-edge right-tail bound for `S_{2m}`** on `[s₀, ∞)²`:
`|scale_{2(m+1)} * S_{2(m+1)}(x_{2(m+1)}(ξ), x_{2(m+1)}(η))| ≤ C * exp (-(1 / 2) * ξ)`. -/
theorem abs_goeHermiteS_edge_le (s₀ : ℝ) :
    ∃ C > 0, ∀ m : ℕ, ∀ ξ η : ℝ, s₀ ≤ ξ → s₀ ≤ η →
      |hermiteEdgeScale (2 * (m + 1)) *
          goeHermiteS (m + 1) (hermiteEdgePt (2 * (m + 1)) ξ) (hermiteEdgePt (2 * (m + 1)) η)| ≤
        C * Real.exp (-(1 / 2) * ξ) := by
  obtain ⟨CK, hCK, hbdK⟩ := abs_gueHermiteKernel_edge_le s₀
  obtain ⟨Cψ, hCψ, hbdψ⟩ := abs_hermiteFunction_pred_edge_le s₀
  obtain ⟨Ce, hCe, hbde⟩ := abs_hermiteEps_even_edge_le s₀
  refine ⟨CK * Real.exp (-(1 / 2) * s₀) + (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 4) * Cψ * Ce,
    by positivity, fun m ξ η hξ hη ↦ ?_⟩
  have hS := goeHermiteS_eq_gue_add_rankOne (m := m + 1) (Nat.succ_pos m)
    (hermiteEdgePt (2 * (m + 1)) ξ) (hermiteEdgePt (2 * (m + 1)) η)
  have hsc := goeScale_mul_sqrt_eq (m := m + 1) (Nat.succ_pos m)
  rw [hS, mul_add (hermiteEdgeScale _), ← mul_assoc, ← mul_assoc, hsc]
  have h1 : |hermiteEdgeScale (2 * (m + 1)) *
      gueHermiteKernel (2 * (m + 1)) (hermiteEdgePt (2 * (m + 1)) ξ)
        (hermiteEdgePt (2 * (m + 1)) η)| ≤
      CK * Real.exp (-(1 / 2) * s₀) * Real.exp (-(1 / 2) * ξ) := by
    have h := hbdK (2 * m + 1) ξ η hξ hη
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at h
    have hexp : Real.exp (-(1 / 2) * (ξ + η)) ≤
        Real.exp (-(1 / 2) * s₀) * Real.exp (-(1 / 2) * ξ) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    exact h.trans (by nlinarith [hexp, hCK])
  have h2 : |((1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 : ℝ) / 4) * ((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 12)) *
        ((2 : ℝ) ^ ((1 : ℝ) / 4) * ((2 * ((m + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)))) *
        TauCeti.hermiteFunction (2 * (m + 1) - 1) (hermiteEdgePt (2 * (m + 1)) ξ) *
        hermiteEps (2 * (m + 1)) (hermiteEdgePt (2 * (m + 1)) η)| ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 4) * Cψ * Ce * Real.exp (-(1 / 2) * ξ) := by
    have hψ := hbdψ (2 * m + 1) ξ hξ
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at hψ
    have he := hbde (m + 1) (Nat.succ_pos m) η hη
    have hrew : ((1 / 2 : ℝ) *
          ((2 : ℝ) ^ (-(1 : ℝ) / 4) * ((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 12)) *
          ((2 : ℝ) ^ ((1 : ℝ) / 4) * ((2 * ((m + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)))) *
          TauCeti.hermiteFunction (2 * (m + 1) - 1) (hermiteEdgePt (2 * (m + 1)) ξ) *
          hermiteEps (2 * (m + 1)) (hermiteEdgePt (2 * (m + 1)) η) =
        ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 4) *
          (((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 12) *
            TauCeti.hermiteFunction (2 * m + 1) (hermiteEdgePt (2 * (m + 1)) ξ))) *
        (1 * ((2 : ℝ) ^ ((1 : ℝ) / 4) * ((2 * ((m + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)) *
            hermiteEps (2 * (m + 1)) (hermiteEdgePt (2 * (m + 1)) η))) := by
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; ring
    rw [hrew]
    exact (abs_scaled_mul_le (a := (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 4)) (b := 1)
      (by positivity) zero_le_one hψ he).trans_eq (by ring)
  exact (abs_add_le _ _).trans (by linarith)

private def goeDEdgeIntegrand (m : ℕ) (ξ η w : ℝ) : ℝ :=
  ((2 : ℝ) ^ (-(3 : ℝ) / 4) * (((2 * m : ℕ) : ℝ) ^ (-(1 : ℝ) / 12) *
      deriv (TauCeti.hermiteFunction (2 * m - 1)) (hermiteEdgePt (2 * m) (ξ + w)))) *
    ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 12) *
      TauCeti.hermiteFunction (2 * m) (hermiteEdgePt (2 * m) (η + w)))) -
  ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 12) *
      TauCeti.hermiteFunction (2 * m) (hermiteEdgePt (2 * m) (ξ + w)))) *
    ((2 : ℝ) ^ (-(3 : ℝ) / 4) * (((2 * m : ℕ) : ℝ) ^ (-(1 : ℝ) / 12) *
      deriv (TauCeti.hermiteFunction (2 * m - 1)) (hermiteEdgePt (2 * m) (η + w))))

private lemma continuous_goeDEdgeIntegrand (m : ℕ) (ξ η : ℝ) :
    Continuous (goeDEdgeIntegrand m ξ η) := by
  unfold goeDEdgeIntegrand
  have he : ∀ u : ℝ, Continuous (fun w : ℝ ↦ hermiteEdgePt (2 * m) (u + w)) := fun u ↦ by
    simp_rw [hermiteEdgePt_def]; fun_prop
  exact ((((continuous_deriv_hermiteFunction _).comp (he ξ)).const_mul _).const_mul _ |>.mul
    ((((TauCeti.continuous_hermiteFunction _).comp (he η)).const_mul _).const_mul _)).sub
    ((((TauCeti.continuous_hermiteFunction _).comp (he ξ)).const_mul _).const_mul _ |>.mul
    ((((continuous_deriv_hermiteFunction _).comp (he η)).const_mul _).const_mul _))

private lemma goeHermiteD_edge_eq_integral_Ioi {m : ℕ} (hm : 1 ≤ m) (ξ η : ℝ) :
    hermiteEdgeScale (2 * m) ^ 2 *
        goeHermiteD m (hermiteEdgePt (2 * m) ξ) (hermiteEdgePt (2 * m) η) =
      (1 / 2 : ℝ) * ∫ w in Ioi (0 : ℝ), goeDEdgeIntegrand m ξ η w := by
  have hN : 1 ≤ 2 * m := by omega
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2m0 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr hN
  rw [goeHermiteD_eq_integral_Ioi hm,
    integral_Ioi_edge_shift hN
      (fun u v ↦ deriv (TauCeti.hermiteFunction (2 * m - 1)) u * TauCeti.hermiteFunction (2 * m) v -
        TauCeti.hermiteFunction (2 * m) u * deriv (TauCeti.hermiteFunction (2 * m - 1)) v)]
  have hpref : hermiteEdgeScale (2 * m) ^ 2 * (Real.sqrt (m : ℝ) * hermiteEdgeScale (2 * m)) =
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(3 : ℝ) / 4) * ((2 * m : ℕ) : ℝ) ^ (-(1 : ℝ) / 12)) *
        ((2 : ℝ) ^ (-(1 : ℝ) / 4) * ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 12)) := by
    rw [hermiteEdgeScale_def]
    have hpow3 : ((Real.sqrt 2 * ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 6))⁻¹) ^ 2 *
        (Real.sqrt (m : ℝ) * (Real.sqrt 2 * ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 6))⁻¹) =
        1 / 4 := by
      have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
      rw [hcast, inv_pow, mul_pow, Real.sq_sqrt two_pos.le,
        ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))]
      have hcube : (2 * (m : ℝ)) ^ (((2 : ℕ) : ℝ) / 6) * (2 * (m : ℝ)) ^ ((1 : ℝ) / 6) =
          Real.sqrt 2 * Real.sqrt (m : ℝ) := by
        rw [← Real.rpow_add (by positivity), show ((2 : ℕ) : ℝ) / 6 + 1 / 6 = 1 / 2 by norm_num,
          ← Real.sqrt_eq_rpow, Real.sqrt_mul two_pos.le]
      have hne1 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hne2 : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
      have hne3 : (2 * (m : ℝ)) ^ ((1 : ℝ) / 6 * (2 : ℕ)) ≠ 0 := by positivity
      have hne4 : (2 * (m : ℝ)) ^ ((1 : ℝ) / 6) ≠ 0 := by positivity
      have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
      rw [mul_inv, mul_inv]
      field_simp [hne1, hne2, hne3, hne4]
      calc Real.sqrt (m : ℝ) * 4 = 2 * (Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (m : ℝ))) := by
            linear_combination -2 * Real.sqrt (m : ℝ) * h2sq
        _ = 2 * (Real.sqrt 2 * ((2 * (m : ℝ)) ^ (((2 : ℕ) : ℝ) / 6) *
              (2 * (m : ℝ)) ^ ((1 : ℝ) / 6))) := by rw [hcube]
        _ = _ := by ring
    have hr2 : (2 : ℝ) ^ (-(3 : ℝ) / 4) * (2 : ℝ) ^ (-(1 : ℝ) / 4) = 1 / 2 := by
      rw [← Real.rpow_add two_pos]; norm_num
    have hrm : ((2 * m : ℕ) : ℝ) ^ (-(1 : ℝ) / 12) * ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 12) = 1 := by
      rw [← Real.rpow_add h2m0]; norm_num
    rw [hpow3]
    calc (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2) * 1 := by ring
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(3 : ℝ) / 4) * (2 : ℝ) ^ (-(1 : ℝ) / 4)) *
            (((2 * m : ℕ) : ℝ) ^ (-(1 : ℝ) / 12) * ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 12)) := by
          rw [hr2, hrm]
      _ = _ := by ring
  rw [← mul_assoc, ← mul_assoc,
    show hermiteEdgeScale (2 * m) ^ 2 * Real.sqrt (m : ℝ) * hermiteEdgeScale (2 * m) =
      hermiteEdgeScale (2 * m) ^ 2 * (Real.sqrt (m : ℝ) * hermiteEdgeScale (2 * m)) by ring,
    hpref, mul_assoc (1 / 2 : ℝ), mul_assoc (1 / 2 : ℝ), ← integral_const_mul]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by unfold goeDEdgeIntegrand; ring

private lemma abs_goeDEdgeIntegrand_le (s₀ : ℝ) :
    ∃ K > 0, ∀ m : ℕ, ∀ ξ η w : ℝ, s₀ ≤ ξ → s₀ ≤ η → 0 ≤ w →
      |goeDEdgeIntegrand (m + 1) ξ η w| ≤
        K * Real.exp (-(1 / 4) * (ξ + η)) * Real.exp (-(5 / 4 : ℝ) * w) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := abs_deriv_hermiteFunction_pred_edge_le s₀
  obtain ⟨C₂, hC₂, hbd₂⟩ := abs_hermiteFunction_edge_le s₀
  refine ⟨C₁ * C₂ * Real.exp (-(3 / 4) * s₀), by positivity, fun m ξ η w hξ hη hw ↦ ?_⟩
  unfold goeDEdgeIntegrand
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  have h1 := hbd₁ (2 * m + 1) (by omega) (ξ + w) (by linarith)
  have h2 := hbd₂ (2 * (m + 1)) (by omega) (η + w) (by linarith)
  have h3 := hbd₂ (2 * (m + 1)) (by omega) (ξ + w) (by linarith)
  have h4 := hbd₁ (2 * m + 1) (by omega) (η + w) (by linarith)
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at h1 h4
  have h2prod : (2 : ℝ) ^ (-(3 : ℝ) / 4) * (2 : ℝ) ^ (-(1 : ℝ) / 4) = 1 / 2 := by
    rw [← Real.rpow_add two_pos]; norm_num
  have ha := abs_scaled_mul_le (a := (2 : ℝ) ^ (-(3 : ℝ) / 4)) (b := (2 : ℝ) ^ (-(1 : ℝ) / 4))
    (by positivity) (by positivity) h1 h2
  have hb := abs_scaled_mul_le (a := (2 : ℝ) ^ (-(1 : ℝ) / 4)) (b := (2 : ℝ) ^ (-(3 : ℝ) / 4))
    (by positivity) (by positivity) h3 h4
  have h2prod' : (2 : ℝ) ^ (-(1 : ℝ) / 4) * (2 : ℝ) ^ (-(3 : ℝ) / 4) = 1 / 2 := by
    rw [mul_comm, h2prod]
  rw [h2prod] at ha; rw [h2prod'] at hb
  have hexp1 : Real.exp (-(1 / 4) * (ξ + w)) * Real.exp (-(η + w)) ≤
      Real.exp (-(3 / 4) * s₀) * Real.exp (-(1 / 4) * (ξ + η)) * Real.exp (-(5 / 4 : ℝ) * w) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hexp2 : Real.exp (-(ξ + w)) * Real.exp (-(1 / 4) * (η + w)) ≤
      Real.exp (-(3 / 4) * s₀) * Real.exp (-(1 / 4) * (ξ + η)) * Real.exp (-(5 / 4 : ℝ) * w) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) * C₁ * C₂ := by positivity
  exact (abs_sub _ _).trans (by nlinarith [ha, hb, hexp1, hexp2, hpos])

/-- **GOE soft-edge convergence for `D_{2m}`**:
`scale_{2(m+1)}^2 * D_{2(m+1)}(x_{2(m+1)}(ξ), x_{2(m+1)}(η)) → goeAiryD ξ η`. -/
theorem tendsto_goeHermiteD_edge (ξ η : ℝ) :
    Tendsto (fun m : ℕ ↦ hermiteEdgeScale (2 * (m + 1)) ^ 2 *
        goeHermiteD (m + 1) (hermiteEdgePt (2 * (m + 1)) ξ) (hermiteEdgePt (2 * (m + 1)) η))
      atTop (𝓝 (goeAiryD ξ η)) := by
  obtain ⟨K, _, hbd⟩ := abs_goeDEdgeIntegrand_le (min ξ η)
  have hint_tend : Tendsto (fun m : ℕ ↦ ∫ w in Ioi (0 : ℝ), goeDEdgeIntegrand (m + 1) ξ η w) atTop
      (𝓝 (∫ w in Ioi (0 : ℝ), (deriv Real.airyAi (ξ + w) * Real.airyAi (η + w) -
        Real.airyAi (ξ + w) * deriv Real.airyAi (η + w)))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun w : ℝ ↦ K * Real.exp (-(1 / 4) * (ξ + η)) * Real.exp (-(5 / 4 : ℝ) * w))
      (fun m ↦ (continuous_goeDEdgeIntegrand (m + 1) ξ η).aestronglyMeasurable)
      ((integrableOn_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 5 / 4) 0).const_mul _)
      (fun m ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        simpa [Real.norm_eq_abs] using hbd m ξ η w (min_le_left ξ η) (min_le_right ξ η) hw.le)
      (Eventually.of_forall fun w ↦ by
        have hsub : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
        have h1 := (tendsto_deriv_hermiteFunction_pred_edge (ξ + w)).comp hsub
        have h2 := (tendsto_hermiteFunction_edge (η + w)).comp hsub
        have h3 := (tendsto_hermiteFunction_edge (ξ + w)).comp hsub
        have h4 := (tendsto_deriv_hermiteFunction_pred_edge (η + w)).comp hsub
        exact ((h1.mul h2).sub (h3.mul h4)).congr fun k ↦ by
          dsimp only [Function.comp_def]; unfold goeDEdgeIntegrand
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
          push_cast; ring_nf)
  rw [goeAiryD_def]
  exact (hint_tend.const_mul (1 / 2)).congr fun m ↦
    (goeHermiteD_edge_eq_integral_Ioi (Nat.succ_pos m) ξ η).symm

/-- **Uniform exponential right-tail bound for `D_{2m}`** on `[s₀, ∞)²`:
`|scale_{2(m+1)}^2 * D_{2(m+1)}(x_{2(m+1)}(ξ), x_{2(m+1)}(η))| ≤ C * exp (-(1 / 4) * (ξ + η))`. -/
theorem abs_goeHermiteD_edge_le (s₀ : ℝ) :
    ∃ C > 0, ∀ m : ℕ, ∀ ξ η : ℝ, s₀ ≤ ξ → s₀ ≤ η →
      |hermiteEdgeScale (2 * (m + 1)) ^ 2 *
          goeHermiteD (m + 1) (hermiteEdgePt (2 * (m + 1)) ξ) (hermiteEdgePt (2 * (m + 1)) η)| ≤
        C * Real.exp (-(1 / 4) * (ξ + η)) := by
  obtain ⟨K, hK, hbd⟩ := abs_goeDEdgeIntegrand_le s₀
  refine ⟨2 * K / 5, by positivity, fun m ξ η hξ hη ↦ ?_⟩
  rw [goeHermiteD_edge_eq_integral_Ioi (Nat.succ_pos m) ξ η, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hint := abs_integral_Ioi_exp_le (continuous_goeDEdgeIntegrand (m + 1) ξ η)
    (by norm_num : (0 : ℝ) < 5 / 4) fun w hw ↦ hbd m ξ η w hξ hη hw.le
  linarith

private def goeIEdgeIntegrand (m : ℕ) (ξ η w : ℝ) : ℝ :=
  ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 12) *
      TauCeti.hermiteFunction (2 * m - 1) (hermiteEdgePt (2 * m) (ξ + w)))) *
    (1 * ((2 : ℝ) ^ ((1 : ℝ) / 4) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 4)) *
      hermiteEps (2 * m) (hermiteEdgePt (2 * m) (η + w)))) -
  ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 12) *
      TauCeti.hermiteFunction (2 * m - 1) (hermiteEdgePt (2 * m) (η + w)))) *
    (1 * ((2 : ℝ) ^ ((1 : ℝ) / 4) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 4)) *
      hermiteEps (2 * m) (hermiteEdgePt (2 * m) (ξ + w))))

private lemma continuous_goeIEdgeIntegrand (m : ℕ) (ξ η : ℝ) :
    Continuous (goeIEdgeIntegrand m ξ η) := by
  unfold goeIEdgeIntegrand
  have he : ∀ u : ℝ, Continuous (fun w : ℝ ↦ hermiteEdgePt (2 * m) (u + w)) := fun u ↦ by
    simp_rw [hermiteEdgePt_def]; fun_prop
  have hce : Continuous (hermiteEps (2 * m)) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_hermiteEps _ z).continuousAt
  exact ((((TauCeti.continuous_hermiteFunction _).comp (he ξ)).const_mul _).const_mul _ |>.mul
    (((hce.comp (he η)).const_mul _).const_mul _)).sub
    ((((TauCeti.continuous_hermiteFunction _).comp (he η)).const_mul _).const_mul _ |>.mul
    (((hce.comp (he ξ)).const_mul _).const_mul _))

private lemma goeHermiteISmooth_edge_eq_integral_Ioi {m : ℕ} (hm : 1 ≤ m) (ξ η : ℝ) :
    goeHermiteISmooth m (hermiteEdgePt (2 * m) ξ) (hermiteEdgePt (2 * m) η) =
      -(1 / 2 : ℝ) * ∫ w in Ioi (0 : ℝ), goeIEdgeIntegrand m ξ η w := by
  have hN : 1 ≤ 2 * m := by omega
  rw [goeHermiteISmooth_eq_integral_Ioi hm,
    integral_Ioi_edge_shift hN
      (fun u v ↦ TauCeti.hermiteFunction (2 * m - 1) u * hermiteEps (2 * m) v -
        hermiteEps (2 * m) u * TauCeti.hermiteFunction (2 * m - 1) v),
    ← mul_assoc, show -Real.sqrt (m : ℝ) * hermiteEdgeScale (2 * m) =
      -(hermiteEdgeScale (2 * m) * Real.sqrt (m : ℝ)) by ring,
    goeScale_mul_sqrt_eq hm,
    show -((1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 : ℝ) / 4) * ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 12)) *
        ((2 : ℝ) ^ ((1 : ℝ) / 4) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 4)))) =
      -(1 / 2 : ℝ) * (((2 : ℝ) ^ (-(1 : ℝ) / 4) * ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 12)) *
        ((2 : ℝ) ^ ((1 : ℝ) / 4) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 4)))) by ring,
    mul_assoc (-(1 / 2 : ℝ)), ← integral_const_mul]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by unfold goeIEdgeIntegrand; ring

private lemma abs_goeIEdgeIntegrand_le (s₀ : ℝ) :
    ∃ K > 0, ∀ m : ℕ, ∀ ξ η w : ℝ, s₀ ≤ ξ → s₀ ≤ η → 0 ≤ w →
      |goeIEdgeIntegrand (m + 1) ξ η w| ≤
        K * (Real.exp (-(1 / 2) * ξ) + Real.exp (-(1 / 2) * η)) * Real.exp (-(1 / 2 : ℝ) * w) := by
  obtain ⟨Cψ, hCψ, hbdψ⟩ := abs_hermiteFunction_pred_edge_le s₀
  obtain ⟨Ce, hCe, hbde⟩ := abs_hermiteEps_even_edge_le s₀
  refine ⟨(2 : ℝ) ^ (-(1 : ℝ) / 4) * Cψ * Ce, by positivity, fun m ξ η w hξ hη hw ↦ ?_⟩
  unfold goeIEdgeIntegrand
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  have h1 := hbdψ (2 * m + 1) (ξ + w) (by linarith)
  have h2 := hbde (m + 1) (Nat.succ_pos m) (η + w) (by linarith)
  have h3 := hbdψ (2 * m + 1) (η + w) (by linarith)
  have h4 := hbde (m + 1) (Nat.succ_pos m) (ξ + w) (by linarith)
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at h1 h3
  have ha := abs_scaled_mul_le (a := (2 : ℝ) ^ (-(1 : ℝ) / 4)) (b := 1)
    (by positivity) zero_le_one h1 h2
  have hb := abs_scaled_mul_le (a := (2 : ℝ) ^ (-(1 : ℝ) / 4)) (b := 1)
    (by positivity) zero_le_one h3 h4
  have hexp1 : Real.exp (-(1 / 2) * (ξ + w)) =
      Real.exp (-(1 / 2) * ξ) * Real.exp (-(1 / 2 : ℝ) * w) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-(1 / 2) * (η + w)) =
      Real.exp (-(1 / 2) * η) * Real.exp (-(1 / 2 : ℝ) * w) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp1] at ha; rw [hexp2] at hb
  exact (abs_sub _ _).trans (by linarith)

/-- **GOE soft-edge convergence for `I_{2m}^{\text{smooth}}`**:
`I_{2(m+1)}^{\text{smooth}}(x_{2(m+1)}(ξ), x_{2(m+1)}(η)) → goeAiryISmooth ξ η`. -/
theorem tendsto_goeHermiteISmooth_edge (ξ η : ℝ) :
    Tendsto (fun m : ℕ ↦
        goeHermiteISmooth (m + 1) (hermiteEdgePt (2 * (m + 1)) ξ) (hermiteEdgePt (2 * (m + 1)) η))
      atTop (𝓝 (goeAiryISmooth ξ η)) := by
  obtain ⟨K, _, hbd⟩ := abs_goeIEdgeIntegrand_le (min ξ η)
  have hint_tend : Tendsto (fun m : ℕ ↦ ∫ w in Ioi (0 : ℝ), goeIEdgeIntegrand (m + 1) ξ η w) atTop
      (𝓝 (∫ w in Ioi (0 : ℝ),
        (Real.airyAi (ξ + w) * (1 - ∫ u in Ioi (η + w), Real.airyAi u) -
          Real.airyAi (η + w) * (1 - ∫ u in Ioi (ξ + w), Real.airyAi u)))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun w : ℝ ↦ K * (Real.exp (-(1 / 2) * ξ) + Real.exp (-(1 / 2) * η)) *
        Real.exp (-(1 / 2 : ℝ) * w))
      (fun m ↦ (continuous_goeIEdgeIntegrand (m + 1) ξ η).aestronglyMeasurable)
      ((integrableOn_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) 0).const_mul _)
      (fun m ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        simpa [Real.norm_eq_abs] using hbd m ξ η w (min_le_left ξ η) (min_le_right ξ η) hw.le)
      (Eventually.of_forall fun w ↦ by
        have hsub : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
        have h1 := (tendsto_hermiteFunction_pred_edge (ξ + w)).comp hsub
        have h2 := (tendsto_hermiteEps_even_edge (η + w)).comp (tendsto_add_atTop_nat 1)
        have h3 := (tendsto_hermiteFunction_pred_edge (η + w)).comp hsub
        have h4 := (tendsto_hermiteEps_even_edge (ξ + w)).comp (tendsto_add_atTop_nat 1)
        exact ((h1.mul h2).sub (h3.mul h4)).congr fun k ↦ by
          dsimp only [Function.comp_def]; unfold goeIEdgeIntegrand
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
          push_cast; ring_nf)
  rw [goeAiryISmooth_def]
  exact (hint_tend.const_mul (-(1 / 2 : ℝ))).congr fun m ↦
    (goeHermiteISmooth_edge_eq_integral_Ioi (Nat.succ_pos m) ξ η).symm

/-- **GOE soft-edge convergence for the full `(2, 1)` entry `I_{2m}`**:
`I_{2(m+1)}(x_{2(m+1)}(ξ), x_{2(m+1)}(η)) → goeAiryI ξ η`. -/
theorem tendsto_goeHermiteI_edge (ξ η : ℝ) :
    Tendsto (fun m : ℕ ↦
        goeHermiteI (m + 1) (hermiteEdgePt (2 * (m + 1)) ξ) (hermiteEdgePt (2 * (m + 1)) η))
      atTop (𝓝 (goeAiryI ξ η)) := by
  have hsign : ∀ m : ℕ,
      skewSign (hermiteEdgePt (2 * (m + 1)) ξ - hermiteEdgePt (2 * (m + 1)) η) =
        skewSign (ξ - η) := fun m ↦ by
    have hdiff : hermiteEdgePt (2 * (m + 1)) ξ - hermiteEdgePt (2 * (m + 1)) η =
        hermiteEdgeScale (2 * (m + 1)) * (ξ - η) := by
      rw [hermiteEdgePt_def, hermiteEdgePt_def, hermiteEdgeScale_def]; ring
    have hsc := hermiteEdgeScale_pos (show 1 ≤ 2 * (m + 1) by omega)
    rw [hdiff, skewSign_def, skewSign_def]
    rcases lt_trichotomy (ξ - η) 0 with h | h | h
    · have h1 : hermiteEdgeScale (2 * (m + 1)) * (ξ - η) < 0 := mul_neg_of_pos_of_neg hsc h
      split_ifs <;> linarith
    · rw [h, mul_zero]
    · have h1 : 0 < hermiteEdgeScale (2 * (m + 1)) * (ξ - η) := mul_pos hsc h
      split_ifs; linarith
  rw [goeAiryI_def]
  refine ((tendsto_goeHermiteISmooth_edge ξ η).sub tendsto_const_nhds).congr fun m ↦ ?_
  rw [goeHermiteI_def, hsign m]

/-- **Uniform exponential right-tail bound for `I_{2m}^{\text{smooth}}`** on `[s₀, ∞)²`:
`|I_{2(m+1)}^{\text{smooth}}(x_{2(m+1)}(ξ), x_{2(m+1)}(η))| ≤ C * (exp (-ξ / 2) + exp (-η / 2))`. -/
theorem abs_goeHermiteISmooth_edge_le (s₀ : ℝ) :
    ∃ C > 0, ∀ m : ℕ, ∀ ξ η : ℝ, s₀ ≤ ξ → s₀ ≤ η →
      |goeHermiteISmooth (m + 1) (hermiteEdgePt (2 * (m + 1)) ξ)
          (hermiteEdgePt (2 * (m + 1)) η)| ≤
        C * (Real.exp (-(1 / 2) * ξ) + Real.exp (-(1 / 2) * η)) := by
  obtain ⟨K, hK, hbd⟩ := abs_goeIEdgeIntegrand_le s₀
  refine ⟨K, hK, fun m ξ η hξ hη ↦ ?_⟩
  rw [goeHermiteISmooth_edge_eq_integral_Ioi (Nat.succ_pos m) ξ η, abs_mul,
    show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  have hint := abs_integral_Ioi_exp_le (continuous_goeIEdgeIntegrand (m + 1) ξ η)
    (by norm_num : (0 : ℝ) < 1 / 2) fun w hw ↦ hbd m ξ η w hξ hη hw.le
  linarith

/-- **Uniform soft-edge boundedness for the full `(2, 1)` entry `I_{2m}`** on `[s₀, ∞)²`:
`|I_{2(m+1)}(x_{2(m+1)}(ξ), x_{2(m+1)}(η))| ≤ C`. -/
theorem abs_goeHermiteI_edge_le (s₀ : ℝ) :
    ∃ C > 0, ∀ m : ℕ, ∀ ξ η : ℝ, s₀ ≤ ξ → s₀ ≤ η →
      |goeHermiteI (m + 1) (hermiteEdgePt (2 * (m + 1)) ξ)
          (hermiteEdgePt (2 * (m + 1)) η)| ≤ C := by
  obtain ⟨C₁, hC₁, hbd⟩ := abs_goeHermiteISmooth_edge_le s₀
  refine ⟨2 * C₁ * Real.exp (-(1 / 2) * s₀) + 1 / 2, by positivity, fun m ξ η hξ hη ↦ ?_⟩
  rw [goeHermiteI_def]
  have h1 := hbd m ξ η hξ hη
  have h2 : |skewSign (hermiteEdgePt (2 * (m + 1)) ξ - hermiteEdgePt (2 * (m + 1)) η)| ≤
      1 / 2 := by
    rw [skewSign_def]; split_ifs <;> norm_num
  have he1 : Real.exp (-(1 / 2) * ξ) ≤ Real.exp (-(1 / 2) * s₀) :=
    Real.exp_le_exp.mpr (by linarith)
  have he2 : Real.exp (-(1 / 2) * η) ≤ Real.exp (-(1 / 2) * s₀) :=
    Real.exp_le_exp.mpr (by linarith)
  exact (abs_sub _ _).trans (by nlinarith)

end ProbabilityTheory
