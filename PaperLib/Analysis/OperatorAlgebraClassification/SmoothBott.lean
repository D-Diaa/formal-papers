module

public import PaperLib.Analysis.OperatorAlgebraClassification.TorusBott
public import PaperLib.Analysis.OperatorAlgebraClassification.SmoothTorus
public import PaperLib.Analysis.OperatorAlgebraClassification.DiffForms

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Smooth 2-Torus Bott Projection and Exact Chern Character

Constructs the smooth 2-torus Bott projection `bottSmoothProj : Matrix (Fin 2) (Fin 2)
(SmoothTorus 2 0)` and computes its exact Chern character via 1D Fourier analysis and compactly
supported smooth embeddings into `SmoothTorus 2 0`.

## Main declarations

* 1D Fourier analysis and inversion: `fourierCoeff1D`, `fourierCoeff1D_deriv`,
  `fourierCoeff1D_iteratedDeriv`, `exists_fourierCoeff1D_decay`, `tsum_fourierCoeff1D_eq`.
* Smooth embedding of compactly supported functions on $[1/4, 3/4]$ and loop identification:
  `smoothOfCompact`, `smoothTorus2ToLoop`, `smoothU0`, `torusGen1Unitary`.
* Smooth 2-torus Bott projection and exact Chern character: `bottSmoothF1`, `bottSmoothF2`,
  `bottSmoothF3`, `bottSmoothProj`, `bottSmoothProj_isStarProjection`,
  `bottSmoothProj_image_eq_bottConeProj`, and `chernChar_bottSmoothProj`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Topology Matrix
open MeasureTheory

namespace CStarAlgebra

section FourierOneD

/-- 1D Fourier coefficient $\widehat{f}(k) = \int_0^1 f(t) e^{-2\pi i k t}\,dt$. -/
noncomputable def fourierCoeff1D (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, f t * circlePhase (-(k : ℝ) * t)

/-- Definitional unfolding of `fourierCoeff1D`. -/
lemma fourierCoeff1D_eq (f : ℝ → ℂ) (k : ℤ) :
    fourierCoeff1D f k = ∫ t in (0 : ℝ)..1, f t * circlePhase (-(k : ℝ) * t) := rfl

/-- Derivative of the real-frequency phase map $x \mapsto e^{2\pi i c x}$. -/
lemma hasDerivAt_circlePhase_mul (c : ℝ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ circlePhase (c * x))
      (2 * Real.pi * Complex.I * (c : ℂ) * circlePhase (c * t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have h2 : HasDerivAt (fun x : ℝ ↦ (2 * Real.pi * Complex.I * (c : ℂ)) * (x : ℂ))
      (2 * Real.pi * Complex.I * (c : ℂ)) t := by
    simpa using h1.const_mul (2 * Real.pi * Complex.I * (c : ℂ))
  have h3 := h2.cexp
  have hfun : (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦ circlePhase (c * x) := by
    funext x
    change Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (x : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((c * x : ℝ) : ℂ))
    congr 1; push_cast; ring
  have hval : Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (t : ℂ)) =
      circlePhase (c * t) := congrFun hfun t
  rw [hfun, hval] at h3
  simpa [mul_comm, mul_left_comm, mul_assoc] using h3

/-- Integration by parts for 1D Fourier coefficients of a $C^1$ function vanishing at $0, 1$. -/
lemma fourierCoeff1D_deriv {f : ℝ → ℂ} (hd : Differentiable ℝ f) (hc : Continuous (deriv f))
    (h0 : f 0 = 0) (h1 : f 1 = 0) (k : ℤ) :
    fourierCoeff1D (deriv f) k = (2 * Real.pi * Complex.I * (k : ℂ)) * fourierCoeff1D f k := by
  let v : ℝ → ℂ := fun t ↦ circlePhase (-(k : ℝ) * t)
  let v' : ℝ → ℂ := fun t ↦ -(2 * Real.pi * Complex.I * (k : ℂ)) * v t
  have hv : ∀ t, HasDerivAt v (v' t) t := fun t ↦ by
    have h := hasDerivAt_circlePhase_mul (-(k : ℝ)) t
    simpa [v, v', Complex.ofReal_neg, mul_neg, neg_mul] using h
  have hv_cont : Continuous v :=
    continuous_circlePhase.comp (continuous_const.mul continuous_id)
  have hv'_cont : Continuous v' := continuous_const.mul hv_cont
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ (hd t).hasDerivAt) (fun t _ ↦ hv t)
    (hc.intervalIntegrable 0 1) (hv'_cont.intervalIntegrable 0 1)
  have hrhs : f 1 * v 1 - f 0 * v 0 = 0 := by simp [h0, h1]
  rw [hrhs] at hibp
  have hi1 : IntervalIntegrable (fun t ↦ deriv f t * v t) volume 0 1 :=
    (hc.mul hv_cont).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t ↦ f t * v' t) volume 0 1 :=
    (hd.continuous.mul hv'_cont).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hi1 hi2] at hibp
  have h2eq : (∫ t in (0 : ℝ)..1, f t * v' t) =
      -(2 * Real.pi * Complex.I * (k : ℂ)) * fourierCoeff1D f k := by
    have hfun : (fun t : ℝ ↦ f t * v' t) =
        fun t : ℝ ↦ (-(2 * Real.pi * Complex.I * (k : ℂ))) * (f t * v t) := by
      funext t; simp only [v']; ring
    rw [hfun, intervalIntegral.integral_const_mul, fourierCoeff1D_eq]
  rw [h2eq] at hibp
  change fourierCoeff1D (deriv f) k + -(2 * Real.pi * Complex.I * (k : ℂ)) * fourierCoeff1D f k =
    0 at hibp
  linear_combination hibp

/-- All iterated derivatives vanish on $(-\infty, 1/4)$ when $f$ vanishes on $(-\infty, 1/4)$. -/
lemma iteratedDeriv_eq_zero_of_lt {f : ℝ → ℂ} (hlo : ∀ t < 1 / 4, f t = 0) :
    ∀ (m : ℕ) (t : ℝ), t < 1 / 4 → iteratedDeriv m f t = 0 := by
  intro m
  induction m with
  | zero => intro t ht; simpa using hlo t ht
  | succ m ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m f =ᶠ[𝓝 t] (0 : ℝ → ℂ) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with x hx
      exact ih x hx
    rw [hev.deriv_eq]
    simp

/-- All iterated derivatives vanish on $(3/4, \infty)$ when $f$ vanishes on $(3/4, \infty)$. -/
lemma iteratedDeriv_eq_zero_of_gt {f : ℝ → ℂ} (hhi : ∀ t > 3 / 4, f t = 0) :
    ∀ (m : ℕ) (t : ℝ), t > 3 / 4 → iteratedDeriv m f t = 0 := by
  intro m
  induction m with
  | zero => intro t ht; simpa using hhi t ht
  | succ m ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m f =ᶠ[𝓝 t] (0 : ℝ → ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
      exact ih x hx
    rw [hev.deriv_eq]
    simp

/-- Fourier coefficient of the $m$-th derivative of a smooth function supported in $[1/4, 3/4]$. -/
lemma fourierCoeff1D_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hlo : ∀ t < 1 / 4, f t = 0) (hhi : ∀ t > 3 / 4, f t = 0) (m : ℕ) (k : ℤ) :
    fourierCoeff1D (iteratedDeriv m f) k =
      (2 * Real.pi * Complex.I * (k : ℂ)) ^ m * fourierCoeff1D f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ,
      fourierCoeff1D_deriv
        (hf.differentiable_iteratedDeriv m (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)))
        (by
          rw [← iteratedDeriv_succ]
          exact hf.continuous_iteratedDeriv (m + 1) (by simp))
        (iteratedDeriv_eq_zero_of_lt hlo m 0 (by norm_num))
        (iteratedDeriv_eq_zero_of_gt hhi m 1 (by norm_num)) k,
      ih, pow_succ']
    ring

private lemma exists_norm_fourierCoeff1D_bound {g : ℝ → ℂ} (hg : Continuous g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, ‖fourierCoeff1D g k‖ ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun k ↦ ?_⟩
  rw [fourierCoeff1D_eq]
  have hle : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖g t * circlePhase (-(k : ℝ) * t)‖ ≤ max M 0 := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [norm_mul, norm_circlePhase, mul_one]
    exact (hM t ⟨le_of_lt ht.1, ht.2⟩).trans (le_max_left M 0)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
  simpa using hint

/-- Rapid polynomial decay of 1D Fourier coefficients for smooth functions on $[1/4, 3/4]$. -/
lemma exists_fourierCoeff1D_decay {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hlo : ∀ t < 1 / 4, f t = 0) (hhi : ∀ t > 3 / 4, f t = 0) (d : ℕ) :
    ∃ C : ℝ, ∀ k : ℤ, (1 + (k.natAbs : ℝ)) ^ d * ‖fourierCoeff1D f k‖ ≤ C := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_norm_fourierCoeff1D_bound hf.continuous
  obtain ⟨Cd, hCd_nn, hCd⟩ := exists_norm_fourierCoeff1D_bound
    (hf.continuous_iteratedDeriv d (by simp))
  refine ⟨max C₀ ((1 / Real.pi) ^ d * Cd), fun k ↦ ?_⟩
  by_cases hk : k = 0
  · subst hk
    simpa using (hC₀ 0).trans (le_max_left _ _)
  · have hk_pos : (1 : ℝ) ≤ (k.natAbs : ℝ) := by
      have : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
      exact_mod_cast this
    have h1 : (1 + (k.natAbs : ℝ)) ^ d ≤ (2 * (k.natAbs : ℝ)) ^ d := by
      gcongr; linarith
    have hnorm_fac : ‖(2 * Real.pi * Complex.I * (k : ℂ)) ^ d‖ =
        (2 * Real.pi * (k.natAbs : ℝ)) ^ d := by
      rw [norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
        ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hiter := congrArg norm (fourierCoeff1D_iteratedDeriv hf hlo hhi d k)
    rw [norm_mul, hnorm_fac] at hiter
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hmul : (2 * (k.natAbs : ℝ)) ^ d * ‖fourierCoeff1D f k‖ =
        (1 / Real.pi) ^ d * ‖fourierCoeff1D (iteratedDeriv d f) k‖ := by
      rw [hiter]
      have hsplit : (2 * Real.pi * (k.natAbs : ℝ)) ^ d =
          Real.pi ^ d * (2 * (k.natAbs : ℝ)) ^ d := by
        rw [← mul_pow]; congr 1; ring
      rw [hsplit, ← mul_assoc, ← mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ hpi.ne',
        one_pow, one_mul]
    calc (1 + (k.natAbs : ℝ)) ^ d * ‖fourierCoeff1D f k‖
        ≤ (2 * (k.natAbs : ℝ)) ^ d * ‖fourierCoeff1D f k‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = (1 / Real.pi) ^ d * ‖fourierCoeff1D (iteratedDeriv d f) k‖ := hmul
      _ ≤ (1 / Real.pi) ^ d * Cd :=
          mul_le_mul_of_nonneg_left (hCd k) (by positivity)
      _ ≤ max C₀ ((1 / Real.pi) ^ d * Cd) := le_max_right _ _

/-- Orthogonality of Fourier characters: $\widehat{e^{2\pi i m \cdot}}(k) = \delta_{m, k}$. -/
lemma fourierCoeff1D_circlePhase (m k : ℤ) :
    fourierCoeff1D (fun t ↦ circlePhase ((m : ℝ) * t)) k = if m = k then 1 else 0 := by
  rw [fourierCoeff1D_eq]
  by_cases hmk : m = k
  · subst hmk
    have hfun : (fun t : ℝ ↦ circlePhase ((m : ℝ) * t) * circlePhase (-(m : ℝ) * t)) =
        fun _ ↦ (1 : ℂ) := by
      funext t
      rw [← circlePhase_add]
      have h0 : (m : ℝ) * t + -(m : ℝ) * t = 0 := by ring
      rw [h0, circlePhase_zero]
    rw [hfun]
    simp
  · simp only [hmk, ↓reduceIte]
    have hfun : (fun t : ℝ ↦ circlePhase ((m : ℝ) * t) * circlePhase (-(k : ℝ) * t)) =
        fun t ↦ circlePhase (((m - k : ℤ) : ℝ) * t) := by
      funext t
      rw [← circlePhase_add]
      congr 1; push_cast; ring
    rw [hfun]
    set c : ℂ := 2 * Real.pi * Complex.I * ((m - k : ℤ) : ℂ)
    have hc_ne : c ≠ 0 := by
      have hsub : ((m - k : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmk)
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      exact mul_ne_zero h2pi hsub
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ c⁻¹ * circlePhase (((m - k : ℤ) : ℝ) * x))
          (circlePhase (((m - k : ℤ) : ℝ) * t)) t := fun t _ ↦ by
      have h := (hasDerivAt_circlePhase_mul ((m - k : ℤ) : ℝ) t).const_mul c⁻¹
      have hcoeff : c⁻¹ * (2 * Real.pi * Complex.I * (((m - k : ℤ) : ℝ) : ℂ) *
          circlePhase (((m - k : ℤ) : ℝ) * t)) = circlePhase (((m - k : ℤ) : ℝ) * t) := by
        have hc' : (2 * Real.pi * Complex.I * (((m - k : ℤ) : ℝ) : ℂ)) = c := by
          simp [c]
        rw [← mul_assoc, hc', inv_mul_cancel₀ hc_ne, one_mul]
      rw [← hcoeff]
      exact h
    have hint : IntervalIntegrable (fun t : ℝ ↦ circlePhase (((m - k : ℤ) : ℝ) * t)) volume 0 1 :=
      (continuous_circlePhase.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : circlePhase (((m - k : ℤ) : ℝ) * 1) = 1 := by
      rw [← circlePhase_zpow, circlePhase_one, one_zpow]
    rw [h1, mul_zero, circlePhase_zero, sub_self]

private lemma eq_zero_of_integral_nonneg_eq_zero {g : ℝ → ℝ} (hg : Continuous g)
    (hnn : ∀ t, 0 ≤ g t) (hint : ∫ t in (0 : ℝ)..1, g t = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = 0 := by
  intro t₀ ht₀
  by_contra hne
  have hpos : 0 < g t₀ := lt_of_le_of_ne (hnn t₀) (Ne.symm hne)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hg t₀ (g t₀ / 2) (half_pos hpos)
  set a : ℝ := max 0 (t₀ - δ / 2)
  set b : ℝ := min 1 (t₀ + δ / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have hab : a < b := by
    have ht0 := ht₀.1
    have ht1 := ht₀.2
    simp only [a, b, max_lt_iff, lt_min_iff]
    refine ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hlower : ∀ t ∈ Set.Icc a b, g t₀ / 2 ≤ g t := fun t ht ↦ by
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : t₀ - δ / 2 ≤ a := le_max_right _ _
      have h2 : b ≤ t₀ + δ / 2 := min_le_right _ _
      constructor <;> linarith [ht.1, ht.2]
    have hgt := hδ t hdist
    rw [Real.dist_eq, abs_lt] at hgt
    linarith
  have hi0a : 0 ≤ ∫ t in (0 : ℝ)..a, g t :=
    intervalIntegral.integral_nonneg ha0 (fun t _ ↦ hnn t)
  have hib1 : 0 ≤ ∫ t in b..1, g t :=
    intervalIntegral.integral_nonneg hb1 (fun t _ ↦ hnn t)
  have hiab : (b - a) * (g t₀ / 2) ≤ ∫ t in a..b, g t := by
    have hconst : ∫ _ in a..b, (g t₀ / 2 : ℝ) = (b - a) * (g t₀ / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hab.le (continuous_const.intervalIntegrable a b)
      (hg.intervalIntegrable a b) hlower
  have hsplit : ∫ t in (0 : ℝ)..1, g t =
      (∫ t in (0 : ℝ)..a, g t) + (∫ t in a..b, g t) + (∫ t in b..1, g t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
          (hg.intervalIntegrable 0 a) (hg.intervalIntegrable a b),
      intervalIntegral.integral_add_adjacent_intervals
          (hg.intervalIntegrable 0 b) (hg.intervalIntegrable b 1)]
  have hprod_pos : 0 < (b - a) * (g t₀ / 2) := mul_pos (sub_pos.mpr hab) (half_pos hpos)
  linarith

private lemma continuous_finsetSum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun t : ℝ ↦ ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
    (∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  classical
  have hsum_int : ∀ t : Finset ι,
      (∀ i ∈ t, IntervalIntegrable (f i) MeasureTheory.volume 0 1) →
      IntervalIntegrable (fun x ↦ ∑ i ∈ t, f i x) MeasureTheory.volume 0 1 := fun t ht ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert b t' hb ih' =>
      simp_rw [Finset.sum_insert hb]
      exact (ht b (Finset.mem_insert_self b t')).add
        (ih' fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add (hf a (Finset.mem_insert_self a s))
      (hsum_int s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Uniqueness of 1D Fourier series: continuous periodic functions with zero coefficients vanish. -/
lemma eq_zero_of_fourierCoeff1D_eq_zero {h : ℝ → ℂ} (hh : Continuous h) (h01 : h 0 = h 1)
    (hcoeff : ∀ k : ℤ, fourierCoeff1D h k = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, h t = 0 := by
  let hL : UnitalLoop ℂ :=
    UnitalLoop.mk ⟨fun t : unitInterval ↦ h t, hh.comp continuous_subtype_val⟩
      (by simpa using h01)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hh.continuousOn
  set M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by positivity
  have hnorm_sq_int : ∫ t in (0 : ℝ)..1, ‖h t‖ ^ 2 = 0 := by
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖h t‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) (fun _ _ ↦ sq_nonneg _)
    refine le_antisymm ?_ hnn
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨N, c, hc⟩ := exists_laurentPoly_norm_sub_lt hL (div_pos hε hM'_pos)
    let P : ℝ → ℂ := fun t ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase t ^ k * c k
    have hP_cont : Continuous P := by
      refine continuous_finsetSum_real _ _ fun k _ ↦ ?_
      have hck : Continuous fun t : ℝ ↦ circlePhase t ^ k := by
        have hfun : (fun t : ℝ ↦ circlePhase t ^ k) = fun t ↦ circlePhase ((k : ℝ) * t) := by
          funext t; exact circlePhase_zpow k t
        rw [hfun]
        exact continuous_circlePhase.comp (continuous_const.mul continuous_id)
      exact hck.mul continuous_const
    have hint_hP : ∫ t in (0 : ℝ)..1, h t * star (P t) = 0 := by
      have hexp : ∀ t : ℝ, h t * star (P t) =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            star (c k) * (h t * circlePhase (-(k : ℝ) * t)) := fun t ↦ by
        simp only [P, star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [star_mul', circlePhase_zpow, star_circlePhase, neg_mul]
        ring
      simp_rw [hexp]
      rw [intervalIntegral_finsetSum]
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, ← fourierCoeff1D_eq, hcoeff k, mul_zero]
      · intro k _
        exact (continuous_const.mul (hh.mul
          (continuous_circlePhase.comp (continuous_const.mul continuous_id)))).intervalIntegrable
          0 1
    have hre : (∫ t in (0 : ℝ)..1, ‖h t‖ ^ 2 : ℝ) =
        (∫ t in (0 : ℝ)..1, h t * star (h t - P t)).re := by
      have hsub : (∫ t in (0 : ℝ)..1, h t * star (h t - P t)) =
          (∫ t in (0 : ℝ)..1, h t * star (h t)) - (∫ t in (0 : ℝ)..1, h t * star (P t)) := by
        have hf : (fun t ↦ h t * star (h t - P t)) = fun t ↦ h t * star (h t) - h t * star (P t) :=
          by funext t; rw [star_sub, mul_sub]
        have hi1 : IntervalIntegrable (fun t ↦ h t * star (h t)) MeasureTheory.volume 0 1 :=
          (hh.mul (continuous_star.comp hh)).intervalIntegrable 0 1
        have hi2 : IntervalIntegrable (fun t ↦ h t * star (P t)) MeasureTheory.volume 0 1 :=
          (hh.mul (continuous_star.comp hP_cont)).intervalIntegrable 0 1
        rw [hf, intervalIntegral.integral_sub hi1 hi2]
      rw [hsub, hint_hP, sub_zero]
      have hmul_eq : (fun t ↦ h t * star (h t)) = fun t ↦ ((‖h t‖ ^ 2 : ℝ) : ℂ) := by
        funext t
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul_eq, intervalIntegral.integral_ofReal, Complex.ofReal_re]
    rw [hre]
    have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖h t * star (h t - P t)‖ ≤ ε := fun t ht ↦ by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, ht.2⟩
      have hht : ‖h t‖ ≤ M' := by
        have := (hM t ht_mem).trans (le_max_left M 0)
        linarith
      have hdiff : ‖h t - P t‖ < ε / M' := by
        simpa [hL, P, smul_eq_mul] using hc ⟨t, ht_mem⟩
      rw [norm_mul, norm_star]
      calc ‖h t‖ * ‖h t - P t‖ ≤ M' * (ε / M') :=
            mul_le_mul hht hdiff.le (norm_nonneg _) hM'_pos.le
        _ = ε := mul_div_cancel₀ ε hM'_pos.ne'
    calc (∫ t in (0 : ℝ)..1, h t * star (h t - P t)).re
        ≤ ‖∫ t in (0 : ℝ)..1, h t * star (h t - P t)‖ := Complex.re_le_norm _
      _ ≤ ε * |1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = ε := by norm_num
  have hsq_zero := eq_zero_of_integral_nonneg_eq_zero
    ((continuous_norm.comp hh).pow 2) (fun _ ↦ sq_nonneg _) hnorm_sq_int
  intro t ht
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hsq_zero t ht))

/-- Pointwise 1D Fourier inversion on $[0, 1]$ for continuous periodic functions. -/
lemma tsum_fourierCoeff1D_eq {f : ℝ → ℂ} (hf : Continuous f) (h01 : f 0 = f 1)
    (hsum : Summable fun k : ℤ ↦ ‖fourierCoeff1D f k‖) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑' k : ℤ, fourierCoeff1D f k * circlePhase ((k : ℝ) * t) = f t := by
  let g : ℝ → ℂ := fun t ↦ ∑' k : ℤ, fourierCoeff1D f k * circlePhase ((k : ℝ) * t)
  have hg_cont : Continuous g := by
    refine continuous_tsum (fun k ↦ continuous_const.mul
      (continuous_circlePhase.comp (continuous_const.mul continuous_id))) hsum fun k t ↦ ?_
    rw [norm_mul, norm_circlePhase, mul_one]
  have hg01 : g 0 = g 1 := by
    refine tsum_congr fun k ↦ ?_
    have h1 : circlePhase ((k : ℝ) * 1) = 1 := by
      rw [← circlePhase_zpow, circlePhase_one, one_zpow]
    rw [mul_zero, circlePhase_zero, h1]
  have hg_coeff : ∀ m : ℤ, fourierCoeff1D g m = fourierCoeff1D f m := fun m ↦ by
    apply eq_of_forall_dist_le
    intro ε hε
    rw [dist_eq_norm]
    have htend : Filter.Tendsto (fun s : Finset ℤ ↦ ∑ k ∈ s, ‖fourierCoeff1D f k‖)
        Filter.atTop (nhds (∑' k : ℤ, ‖fourierCoeff1D f k‖)) := hsum.hasSum
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨s₀, hs₀⟩ := htend ε hε
    let s : Finset ℤ := insert m s₀
    have hs_sub : s₀ ⊆ s := Finset.subset_insert m s₀
    have hsm : m ∈ s := Finset.mem_insert_self m s₀
    have hs_dist : |(∑ k ∈ s, ‖fourierCoeff1D f k‖) - ∑' k : ℤ, ‖fourierCoeff1D f k‖| < ε := by
      simpa [Real.dist_eq] using hs₀ s hs_sub
    have hsum_le : ∑ k ∈ s, ‖fourierCoeff1D f k‖ ≤ ∑' k : ℤ, ‖fourierCoeff1D f k‖ :=
      hsum.sum_le_tsum s (fun _ _ ↦ norm_nonneg _)
    have htail : (∑' k : ℤ, ‖fourierCoeff1D f k‖) - ∑ k ∈ s, ‖fourierCoeff1D f k‖ < ε := by
      linarith [(abs_lt.mp hs_dist).1]
    let S : ℝ → ℂ := fun t ↦ ∑ k ∈ s, fourierCoeff1D f k * circlePhase ((k : ℝ) * t)
    have hS_cont : Continuous S := continuous_finsetSum_real _ _ fun k _ ↦
      continuous_const.mul (continuous_circlePhase.comp (continuous_const.mul continuous_id))
    have hS_coeff : fourierCoeff1D S m = fourierCoeff1D f m := by
      rw [fourierCoeff1D_eq]
      have hfun : (fun t : ℝ ↦ S t * circlePhase (-(m : ℝ) * t)) =
          fun t ↦ ∑ k ∈ s, fourierCoeff1D f k *
            (circlePhase ((k : ℝ) * t) * circlePhase (-(m : ℝ) * t)) := by
        funext t; simp only [S, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hfun, intervalIntegral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul, ← fourierCoeff1D_eq,
          fourierCoeff1D_circlePhase]
        rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hkm; simp [hkm]
        · intro hm; exact absurd hsm hm
      · intro k _
        exact (continuous_const.mul
          ((continuous_circlePhase.comp (continuous_const.mul continuous_id)).mul
            (continuous_circlePhase.comp (continuous_const.mul continuous_id)))).intervalIntegrable
          0 1
    have hdiff_coeff : fourierCoeff1D g m - fourierCoeff1D f m =
        ∫ t in (0 : ℝ)..1, (g t - S t) * circlePhase (-(m : ℝ) * t) := by
      rw [← hS_coeff, fourierCoeff1D_eq, fourierCoeff1D_eq, ← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun t _ ↦ by ring
      · exact (hg_cont.mul
          (continuous_circlePhase.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
      · exact (hS_cont.mul
          (continuous_circlePhase.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    rw [hdiff_coeff]
    have hpt : ∀ t : ℝ, ‖g t - S t‖ ≤ ε := fun t ↦ by
      have hsumm : Summable fun k : ℤ ↦ fourierCoeff1D f k * circlePhase ((k : ℝ) * t) :=
        Summable.of_norm (by simpa [norm_mul, norm_circlePhase] using hsum)
      have hsub_eq : g t - S t =
          ∑' k : ℤ, if k ∈ s then (0 : ℂ) else fourierCoeff1D f k * circlePhase ((k : ℝ) * t) := by
        have hs1 : (∑ k ∈ s, fourierCoeff1D f k * circlePhase ((k : ℝ) * t)) =
            ∑' k : ℤ, if k ∈ s then fourierCoeff1D f k * circlePhase ((k : ℝ) * t) else 0 := by
          symm
          rw [tsum_eq_sum (s := s) (fun k hk ↦ by simp [hk])]
          exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
        have hs2 : Summable fun k : ℤ ↦
            if k ∈ s then fourierCoeff1D f k * circlePhase ((k : ℝ) * t) else 0 :=
          summable_of_ne_finset_zero (s := s) fun k hk ↦ by simp [hk]
        rw [show g t = ∑' k, fourierCoeff1D f k * circlePhase ((k : ℝ) * t) from rfl,
          show S t = _ from hs1, ← hsumm.tsum_sub hs2]
        refine tsum_congr fun k ↦ by split_ifs <;> simp
      rw [hsub_eq]
      have hnorm_sum : Summable fun k : ℤ ↦
          ‖if k ∈ s then (0 : ℂ) else fourierCoeff1D f k * circlePhase ((k : ℝ) * t)‖ :=
        hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
          split_ifs
          · simp
          · simp [norm_circlePhase]
      calc ‖∑' k : ℤ, if k ∈ s then (0 : ℂ) else
              fourierCoeff1D f k * circlePhase ((k : ℝ) * t)‖
          ≤ ∑' k : ℤ, ‖if k ∈ s then (0 : ℂ) else
              fourierCoeff1D f k * circlePhase ((k : ℝ) * t)‖ :=
            norm_tsum_le_tsum_norm hnorm_sum
        _ = (∑' k : ℤ, ‖fourierCoeff1D f k‖) - ∑ k ∈ s, ‖fourierCoeff1D f k‖ := by
            have h1 : (∑ k ∈ s, ‖fourierCoeff1D f k‖) =
                ∑' k : ℤ, if k ∈ s then ‖fourierCoeff1D f k‖ else 0 := by
              symm
              rw [tsum_eq_sum (s := s) (fun k hk ↦ by simp [hk])]
              exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
            have h2 : Summable fun k : ℤ ↦ if k ∈ s then ‖fourierCoeff1D f k‖ else 0 :=
              summable_of_ne_finset_zero (s := s) fun k hk ↦ by simp [hk]
            rw [h1, ← hsum.tsum_sub h2]
            refine tsum_congr fun k ↦ by split_ifs <;> simp [norm_circlePhase]
        _ ≤ ε := htail.le
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t ↦ (g t - S t) * circlePhase (-(m : ℝ) * t)) (C := ε) (fun t _ ↦ by
        rw [norm_mul, norm_circlePhase, mul_one]; exact hpt t)
    simpa using hint_le
  have hdiff_zero := eq_zero_of_fourierCoeff1D_eq_zero (hg_cont.sub hf)
    (by simp [hg01, h01]) fun k ↦ by
      rw [fourierCoeff1D_eq]
      have hf1 : (fun t ↦ (g - f) t * circlePhase (-(k : ℝ) * t)) =
          fun t ↦ g t * circlePhase (-(k : ℝ) * t) - f t * circlePhase (-(k : ℝ) * t) := by
        funext t; simp only [Pi.sub_apply]; ring
      have hi1 : IntervalIntegrable (fun t ↦ g t * circlePhase (-(k : ℝ) * t))
          MeasureTheory.volume 0 1 :=
        (hg_cont.mul (continuous_circlePhase.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun t ↦ f t * circlePhase (-(k : ℝ) * t))
          MeasureTheory.volume 0 1 :=
        (hf.mul (continuous_circlePhase.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 1
      rw [hf1, intervalIntegral.integral_sub hi1 hi2,
        ← fourierCoeff1D_eq, ← fourierCoeff1D_eq, hg_coeff k, sub_self]
  intro t ht
  exact sub_eq_zero.mp (hdiff_zero t ht)

end FourierOneD

section SmoothBottTwoTorus

/-- Embed a smooth function $f : \mathbb{R} \to \mathbb{C}$ vanishing outside $[1/4, 3/4]$ into
`SmoothTorus 2 0` along the second circle coordinate. -/
noncomputable def smoothOfCompact (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hlo : ∀ t < 1 / 4, f t = 0) (hhi : ∀ t > 3 / 4, f t = 0) : SmoothTorus 2 0 :=
  SmoothTorus.ofBound (fun k : Fin 2 → ℤ ↦ if k 0 = 0 then fourierCoeff1D f (k 1) else 0)
    fun d ↦ by
      obtain ⟨C, hC⟩ := exists_fourierCoeff1D_decay hf hlo hhi d
      refine ⟨max C 0, fun k ↦ ?_⟩
      by_cases hk0 : k 0 = 0
      · simp only [hk0, ↓reduceIte]
        have hlen : latLen k = (k 1).natAbs := by
          rw [latLen_def, Fin.sum_univ_two, hk0]; simp
        rw [hlen]
        exact (hC (k 1)).trans (le_max_left C 0)
      · simp only [hk0, ↓reduceIte, norm_zero, mul_zero, le_max_right]

/-- Fourier coefficients of `smoothOfCompact f`: $\widehat{f}(k_1)$ if $k_0 = 0$, else $0$. -/
@[simp] lemma smoothOfCompact_coeff (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hlo : ∀ t < 1 / 4, f t = 0) (hhi : ∀ t > 3 / 4, f t = 0) (k : Fin 2 → ℤ) :
    (smoothOfCompact f hf hlo hhi).coeff k = if k 0 = 0 then fourierCoeff1D f (k 1) else 0 := rfl

/-- The $0$-th coordinate derivation annihilates `smoothOfCompact`. -/
lemma smoothOfCompact_deriv_zero (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hlo : ∀ t < 1 / 4, f t = 0) (hhi : ∀ t > 3 / 4, f t = 0) :
    SmoothTorus.deriv 0 (smoothOfCompact f hf hlo hhi) = 0 := by
  ext k
  rw [SmoothTorus.deriv_coeff, smoothOfCompact_coeff, SmoothTorus.zero_coeff]
  split_ifs with hk0
  · simp [hk0]
  · simp

/-- The $1$-st coordinate derivation on `smoothOfCompact` corresponds to $(2\pi i)^{-1} f'$. -/
lemma smoothOfCompact_deriv_one (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hlo : ∀ t < 1 / 4, f t = 0) (hhi : ∀ t > 3 / 4, f t = 0) :
    (2 * Real.pi * Complex.I) • SmoothTorus.deriv 1 (smoothOfCompact f hf hlo hhi) =
      smoothOfCompact (deriv f)
        ((contDiff_infty_iff_deriv.mp hf).2)
        (fun t ht ↦ by
          simpa [iteratedDeriv_one] using iteratedDeriv_eq_zero_of_lt hlo 1 t ht)
        (fun t ht ↦ by
          simpa [iteratedDeriv_one] using iteratedDeriv_eq_zero_of_gt hhi 1 t ht) := by
  ext k
  rw [SmoothTorus.smul_coeff, SmoothTorus.deriv_coeff, smoothOfCompact_coeff, smoothOfCompact_coeff]
  split_ifs with hk0
  · rw [fourierCoeff1D_deriv (hf.differentiable (by simp))
      (by simpa [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by simp))
      (hlo 0 (by norm_num)) (hhi 1 (by norm_num))]
    ring
  · simp

private lemma weylBasis_zero_eq_monomial {n : ℕ} (k : Fin n → ℤ) :
    weylBasis n 0 k = torusMonomial n 0 k := by
  have hphase : weylHalfPhase (0 : Matrix (Fin n) (Fin n) ℝ) k = 1 := by
    change Complex.exp (-(Real.pi : ℂ) * Complex.I *
      ((∑ a : Fin n, ∑ b : Fin n,
        if a < b then (k a : ℝ) * (k b : ℝ) * (0 : Matrix (Fin n) (Fin n) ℝ) a b else 0 : ℝ) :
        ℂ)) = 1
    simp
  change weylHalfPhase (0 : Matrix (Fin n) (Fin n) ℝ) k • torusMonomial n 0 k = _
  rw [hphase, one_smul]

private lemma weylBasis_fin2_zero_snd (m : ℤ) :
    weylBasis 2 0 (Pi.single 1 m) =
      ((torusGen 2 0 (Fin.last 1) ^ m : unitary (TorusModel 2 0)) : TorusModel 2 0) := by
  rw [weylBasis_zero_eq_monomial, torusMonomial_def]
  simp [List.ofFn_succ, Fin.last]

private lemma weylBasis_fin2_zero_fst :
    weylBasis 2 0 (Pi.single 0 1) = (torusGen 2 0 0 : TorusModel 2 0) := by
  rw [weylBasis_zero_eq_monomial, torusMonomial_def]
  simp [List.ofFn_succ]

private def unitalLoopEval {R : Type*} [CStarAlgebra R] (t : unitInterval) :
    UnitalLoop R →⋆ₐ[ℂ] R where
  toFun f := f.toContinuousMap t
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- Canonical $*$-homomorphism from `SmoothTorus 2 0` into `UnitalLoop (TorusModel 1 0)`. -/
noncomputable def smoothTorus2ToLoop : SmoothTorus 2 0 →⋆ₐ[ℂ] UnitalLoop (TorusModel 1 0) :=
  (torusZeroSuccEquiv 1).toStarAlgHom.comp (smoothToTorusModel Matrix.isAlternating_zero)

/-- Injectivity of the loop-algebra embedding `smoothTorus2ToLoop`. -/
lemma smoothTorus2ToLoop_injective : Function.Injective smoothTorus2ToLoop :=
  (torusZeroSuccEquiv 1).injective.comp (smoothToTorusModel_injective Matrix.isAlternating_zero)

/-- `smoothTorus2ToLoop` maps `smoothOfCompact f` to the scalar loop $t \mapsto f(t)\cdot 1$. -/
lemma smoothTorus2ToLoop_smoothOfCompact (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hlo : ∀ t < 1 / 4, f t = 0) (hhi : ∀ t > 3 / 4, f t = 0) (t : unitInterval) :
    (smoothTorus2ToLoop (smoothOfCompact f hf hlo hhi)).toContinuousMap t =
      f (t : ℝ) • (1 : TorusModel 1 0) := by
  set g := smoothOfCompact f hf hlo hhi
  let ev : TorusModel 2 0 →⋆ₐ[ℂ] TorusModel 1 0 :=
    (unitalLoopEval t).comp (torusZeroSuccEquiv 1).toStarAlgHom
  have hev_cont : Continuous ev := by
    have h1 : Continuous (torusZeroSuccEquiv 1) := (torusZeroSuccHom_isometry 1).continuous
    have h2 : Continuous (unitalLoopEval (R := TorusModel 1 0) t) :=
      (continuous_eval_const t).comp continuous_subtype_val
    exact h2.comp h1
  have hsum_weyl : Summable fun k : Fin 2 → ℤ ↦ g.coeff k • weylBasis 2 0 k := by
    refine Summable.of_norm (g.summable_norm_coeff.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun k ↦ ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_weylBasis_le_one 2 0 k)
  have hmap : ev (smoothToTorusModel Matrix.isAlternating_zero g) =
      ∑' k : Fin 2 → ℤ, g.coeff k • ev (weylBasis 2 0 k) := by
    rw [smoothToTorusModel_apply]
    have h := (hsum_weyl.hasSum.map ev.toAddMonoidHom hev_cont).tsum_eq
    simpa [map_smul] using h.symm
  change ev (smoothToTorusModel Matrix.isAlternating_zero g) = _
  rw [hmap]
  have hsingle : (∑' k : Fin 2 → ℤ, g.coeff k • ev (weylBasis 2 0 k)) =
      ∑' m : ℤ, fourierCoeff1D f m • ev (weylBasis 2 0 (Pi.single 1 m)) := by
    let ι : ℤ → (Fin 2 → ℤ) := fun m ↦ Pi.single 1 m
    have hι_inj : Function.Injective ι := fun a b hab ↦ by
      have := congrFun hab 1; simpa [ι] using this
    have hsupp : Function.support (fun k : Fin 2 → ℤ ↦ g.coeff k • ev (weylBasis 2 0 k)) ⊆
        Set.range ι := fun k hk ↦ by
      by_contra hnot
      have hk0 : k 0 ≠ 0 := by
        intro h0
        apply hnot
        refine ⟨k 1, ?_⟩
        ext i; fin_cases i
        · simp [ι, h0]
        · simp [ι]
      exact hk (by simp [g, smoothOfCompact_coeff, hk0])
    rw [← Function.Injective.tsum_eq hι_inj hsupp]
    refine tsum_congr fun m ↦ by simp [g, ι, smoothOfCompact_coeff]
  rw [hsingle]
  have hev_m : ∀ m : ℤ, ev (weylBasis 2 0 (Pi.single 1 m)) =
      circlePhase ((m : ℝ) * (t : ℝ)) • (1 : TorusModel 1 0) := fun m ↦ by
    rw [weylBasis_fin2_zero_snd]
    change (torusZeroSuccEquiv 1
      ((torusGen 2 0 (Fin.last 1) ^ m : unitary (TorusModel 2 0)) : TorusModel 2 0)).toContinuousMap
      t = _
    rw [torusZeroSuccEquiv_apply, torusZeroSuccHom_gen_last_zpow 1 m,
      circlePhaseLoopUnitary_zpow_apply m t, circlePhase_zpow]
  simp_rw [hev_m, smul_smul]
  have hsum1 : Summable fun m : ℤ ↦ ‖fourierCoeff1D f m‖ := by
    let ι : ℤ → (Fin 2 → ℤ) := fun m ↦ Pi.single 1 m
    have hι_inj : Function.Injective ι := fun a b hab ↦ by
      have := congrFun hab 1; simpa [ι] using this
    exact (g.summable_norm_coeff.comp_injective hι_inj).congr fun m ↦ by
      simp [g, ι, smoothOfCompact_coeff]
  have hsum2 : Summable fun m : ℤ ↦ fourierCoeff1D f m * circlePhase ((m : ℝ) * (t : ℝ)) :=
    Summable.of_norm (by simpa [norm_mul, norm_circlePhase] using hsum1)
  have hpull := (hsum2.hasSum.smul_const (1 : TorusModel 1 0)).tsum_eq
  rw [hpull, tsum_fourierCoeff1D_eq hf.continuous
    (by rw [hlo 0 (by norm_num), hhi 1 (by norm_num)]) hsum1 (t : ℝ) t.2]

/-- First coordinate generator $u_0 \in \mathcal{A}_0^\infty(\mathbb{T}^2)$. -/
def smoothU0 : SmoothTorus 2 0 := SmoothTorus.basis (Pi.single 0 1)

/-- The loop embedding sends `smoothU0` to the constant loop at `torusGen 1 0 0`. -/
lemma smoothTorus2ToLoop_smoothU0 :
    smoothTorus2ToLoop smoothU0 = UnitalLoop.const (TorusModel 1 0) (torusGen 1 0 0) := by
  change torusZeroSuccEquiv 1 (smoothToTorusModel Matrix.isAlternating_zero
    (SmoothTorus.basis (Pi.single 0 1))) = _
  rw [smoothToTorusModel_basis, weylBasis_fin2_zero_fst]
  exact torusZeroSuccEquiv_gen_castSucc 1 0

/-- Right unitarity of `smoothU0`: $u_0 u_0^* = 1$. -/
lemma smoothU0_mul_star : smoothU0 * star smoothU0 = 1 :=
  smoothTorus2ToLoop_injective (by
    rw [map_mul, map_star, map_one, smoothTorus2ToLoop_smoothU0]
    exact UnitalLoop.ext fun _ ↦ Unitary.coe_mul_star_self (torusGen 1 0 0))

/-- Left unitarity of `smoothU0`: $u_0^* u_0 = 1$. -/
lemma star_smoothU0_mul : star smoothU0 * smoothU0 = 1 :=
  smoothTorus2ToLoop_injective (by
    rw [map_mul, map_star, map_one, smoothTorus2ToLoop_smoothU0]
    exact UnitalLoop.ext fun _ ↦ Unitary.coe_star_mul_self (torusGen 1 0 0))

/-- The $0$-th coordinate derivation fixes `smoothU0`: $\delta_0 u_0 = u_0$. -/
lemma deriv_zero_smoothU0 : SmoothTorus.deriv 0 smoothU0 = smoothU0 := by
  ext k
  rw [SmoothTorus.deriv_coeff, smoothU0, SmoothTorus.basis_coeff]
  split_ifs with hk
  · subst hk; simp
  · simp

/-- The $1$-st coordinate derivation annihilates `smoothU0`: $\delta_1 u_0 = 0$. -/
lemma deriv_one_smoothU0 : SmoothTorus.deriv 1 smoothU0 = 0 := by
  ext k
  rw [SmoothTorus.deriv_coeff, smoothU0, SmoothTorus.basis_coeff, SmoothTorus.zero_coeff]
  split_ifs with hk
  · subst hk; simp
  · simp

/-- Smooth real bump $f_1(t)$ embedded in `SmoothTorus 2 0`. -/
noncomputable def bottSmoothF1 : SmoothTorus 2 0 :=
  smoothOfCompact (fun t : ℝ ↦ (bottF1 t : ℂ))
    (Complex.ofRealCLM.contDiff.comp contDiff_bottF1)
    (fun t ht ↦ by simp [bottF1_eq_zero_of_le ht.le])
    (fun t ht ↦ by simp [bottF1_eq_zero_of_ge ht.le])

/-- Smooth real bump $f_2(t)$ embedded in `SmoothTorus 2 0`. -/
noncomputable def bottSmoothF2 : SmoothTorus 2 0 :=
  smoothOfCompact (fun t : ℝ ↦ (bottF2 t : ℂ))
    (Complex.ofRealCLM.contDiff.comp contDiff_bottF2)
    (fun t ht ↦ by simp [bottF2_eq_zero_of_le ht.le])
    (fun t ht ↦ by simp [bottF2_eq_zero_of_ge ht.le])

/-- Smooth real bump $f_3(t)$ embedded in `SmoothTorus 2 0`. -/
noncomputable def bottSmoothF3 : SmoothTorus 2 0 :=
  smoothOfCompact (fun t : ℝ ↦ (bottF3 t : ℂ))
    (Complex.ofRealCLM.contDiff.comp contDiff_bottF3)
    (fun t ht ↦ by simp [bottF3_eq_zero_of_le ht.le])
    (fun t ht ↦ by simp [bottF3_eq_zero_of_ge ht.le])

/-- Explicit smooth Bott projection in $M_2(\mathcal{A}_0^\infty(\mathbb{T}^2))$ matching
`bottConeProj` of the unitary generator $u_0 \in A_0(\mathbb{T}^1)$. -/
noncomputable def bottSmoothProj : Matrix (Fin 2) (Fin 2) (SmoothTorus 2 0) :=
  ![![1 + bottSmoothF1 * (smoothU0 + star smoothU0 - (2 : ℂ) • 1),
      bottSmoothF2 * (1 - smoothU0) + bottSmoothF3 * (star smoothU0 - 1)],
    ![bottSmoothF2 * (1 - star smoothU0) + bottSmoothF3 * (smoothU0 - 1),
      bottSmoothF1 * ((2 : ℂ) • 1 - smoothU0 - star smoothU0)]]

/-- Canonical $1 \times 1$ unitary matrix generated by `torusGen 1 0 0`. -/
noncomputable def torusGen1Unitary : unitary (CStarMatrix (Fin 1) (Fin 1) (TorusModel 1 0)) :=
  ⟨CStarMatrix.ofMatrix fun _ _ ↦ (torusGen 1 0 0 : TorusModel 1 0), by
    rw [Unitary.mem_iff]
    let M : Matrix (Fin 1) (Fin 1) (TorusModel 1 0) :=
      fun _ _ ↦ (torusGen 1 0 0 : TorusModel 1 0)
    constructor
    · apply CStarMatrix.ofMatrix.symm.injective
      rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]
      change Mᴴ * M = 1
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i; fin_cases j
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.one_apply_eq]
      exact Unitary.coe_star_mul_self (torusGen 1 0 0)
    · apply CStarMatrix.ofMatrix.symm.injective
      rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]
      change M * Mᴴ = 1
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i; fin_cases j
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.one_apply_eq]
      exact Unitary.coe_mul_star_self (torusGen 1 0 0)⟩

/-- Image of `bottSmoothProj` under `smoothTorus2ToLoop` equals `bottConeProj torusGen1Unitary`. -/
lemma bottSmoothProj_image_eq_bottConeProj :
    bottSmoothProj.map smoothTorus2ToLoop = bottConeProj torusGen1Unitary := by
  refine Matrix.ext fun i j ↦ UnitalLoop.ext fun t ↦ ?_
  rw [Matrix.map_apply, bottConeProj_apply, bottConeProjMat_eq]
  let ev : SmoothTorus 2 0 →⋆ₐ[ℂ] TorusModel 1 0 :=
    (unitalLoopEval t).comp smoothTorus2ToLoop
  have hu0 : ev smoothU0 = (torusGen 1 0 0 : TorusModel 1 0) := by
    change (smoothTorus2ToLoop smoothU0).toContinuousMap t = _
    rw [smoothTorus2ToLoop_smoothU0]; rfl
  have hus : ev (star smoothU0) = star (torusGen 1 0 0 : TorusModel 1 0) := by
    rw [map_star, hu0]
  have hf1 : ev bottSmoothF1 = (bottF1 (t : ℝ) : ℂ) • (1 : TorusModel 1 0) :=
    smoothTorus2ToLoop_smoothOfCompact _ _ _ _ t
  have hf2 : ev bottSmoothF2 = (bottF2 (t : ℝ) : ℂ) • (1 : TorusModel 1 0) :=
    smoothTorus2ToLoop_smoothOfCompact _ _ _ _ t
  have hf3 : ev bottSmoothF3 = (bottF3 (t : ℝ) : ℂ) • (1 : TorusModel 1 0) :=
    smoothTorus2ToLoop_smoothOfCompact _ _ _ _ t
  let M : Matrix (Fin 1) (Fin 1) (TorusModel 1 0) :=
    CStarMatrix.ofMatrix.symm (torusGen1Unitary : CStarMatrix (Fin 1) (Fin 1) _)
  have hM00 : M 0 0 = (torusGen 1 0 0 : TorusModel 1 0) := rfl
  have hMh00 : Mᴴ 0 0 = star (torusGen 1 0 0 : TorusModel 1 0) := rfl
  fin_cases i <;> fin_cases j
  · change ev (1 + bottSmoothF1 * (smoothU0 + star smoothU0 - (2 : ℂ) • 1)) =
      block2x2 _ _ _ _ (Fin.castAdd 1 0) (Fin.castAdd 1 0)
    rw [block2x2_castAdd_castAdd]
    simp only [map_add, map_sub, map_mul, map_one, map_smul, hu0, hus, hf1, smul_mul_assoc, one_mul]
    change (1 : TorusModel 1 0) + (bottF1 (t : ℝ) : ℂ) • _ =
      (1 : TorusModel 1 0) + (bottF1 (t : ℝ) : ℂ) • (M 0 0 + Mᴴ 0 0 - (2 : ℂ) • 1)
    rw [hM00, hMh00]
  · change ev (bottSmoothF2 * (1 - smoothU0) + bottSmoothF3 * (star smoothU0 - 1)) =
      block2x2 _ _ _ _ (Fin.castAdd 1 0) ((0 : Fin 1).addNat 1)
    rw [block2x2_castAdd_natAdd]
    simp only [map_add, map_sub, map_mul, map_one, hu0, hus, hf2, hf3, smul_mul_assoc, one_mul]
    change (bottF2 (t : ℝ) : ℂ) • _ + (bottF3 (t : ℝ) : ℂ) • _ =
      (bottF2 (t : ℝ) : ℂ) • (1 - M 0 0) + (bottF3 (t : ℝ) : ℂ) • (Mᴴ 0 0 - 1)
    rw [hM00, hMh00]
  · change ev (bottSmoothF2 * (1 - star smoothU0) + bottSmoothF3 * (smoothU0 - 1)) =
      block2x2 _ _ _ _ ((0 : Fin 1).addNat 1) (Fin.castAdd 1 0)
    rw [block2x2_natAdd_castAdd]
    simp only [map_add, map_sub, map_mul, map_one, hu0, hus, hf2, hf3, smul_mul_assoc, one_mul]
    change (bottF2 (t : ℝ) : ℂ) • _ + (bottF3 (t : ℝ) : ℂ) • _ =
      (bottF2 (t : ℝ) : ℂ) • (1 - Mᴴ 0 0) + (bottF3 (t : ℝ) : ℂ) • (M 0 0 - 1)
    rw [hM00, hMh00]
  · change ev (bottSmoothF1 * ((2 : ℂ) • 1 - smoothU0 - star smoothU0)) =
      block2x2 _ _ _ _ ((0 : Fin 1).addNat 1) ((0 : Fin 1).addNat 1)
    rw [block2x2_natAdd_natAdd]
    simp only [map_sub, map_mul, map_one, map_smul, hu0, hus, hf1, smul_mul_assoc, one_mul]
    change (bottF1 (t : ℝ) : ℂ) • _ =
      (bottF1 (t : ℝ) : ℂ) • ((2 : ℂ) • 1 - M 0 0 - Mᴴ 0 0)
    rw [hM00, hMh00]

/-- `bottSmoothProj` is a self-adjoint projection in $M_2(\mathcal{A}_0^\infty(\mathbb{T}^2))$. -/
lemma bottSmoothProj_isStarProjection : IsStarProjection bottSmoothProj := by
  have hproj := bottConeProj_isStarProjection torusGen1Unitary
  rw [← bottSmoothProj_image_eq_bottConeProj] at hproj
  refine ⟨?_, ?_⟩
  · apply Matrix.map_injective smoothTorus2ToLoop_injective
    dsimp only
    change (bottSmoothProj * bottSmoothProj).map smoothTorus2ToLoop =
      bottSmoothProj.map smoothTorus2ToLoop
    rw [Matrix.map_mul]
    exact hproj.isIdempotentElem.eq
  · apply Matrix.map_injective smoothTorus2ToLoop_injective
    dsimp only
    change bottSmoothProjᴴ.map smoothTorus2ToLoop = bottSmoothProj.map smoothTorus2ToLoop
    rw [Matrix.conjTranspose_map _ (map_star _), ← Matrix.star_eq_conjTranspose]
    exact hproj.isSelfAdjoint.star_eq

/-- Exact algebraic Chern character of the smooth 2-torus Bott projection:
$\mathrm{ch}(P_{\mathrm{Bott}}) = 1 - e_0 \wedge e_1$. -/
theorem chernChar_bottSmoothProj :
    ((SmoothTorus.smoothTraceAlg 2 0).matrix 2).chernChar bottSmoothProj =
      Pi.single ∅ (1 : ℂ) - Pi.single ({0, 1} : Finset (Fin 2)) 1 := by
  set S := (SmoothTorus.smoothTraceAlg 2 0).matrix 2
  ext s
  have hcard : s.card ≤ 2 := by simpa using s.card_le_univ
  rcases Nat.lt_or_eq_of_le hcard with hlt | h2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h0 | h1
    · have hs : s = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
      subst hs
      rw [S.chernChar_empty]
      simp only [Pi.sub_apply, Pi.single_eq_same]
      have hne : (∅ : Finset (Fin 2)) ≠ {0, 1} := by decide
      rw [Pi.single_eq_of_ne hne, sub_zero]
      have hsum1 : bottSmoothProj 0 0 + bottSmoothProj 1 1 = 1 := by
        change (1 + bottSmoothF1 * (smoothU0 + star smoothU0 - (2 : ℂ) • 1)) +
            bottSmoothF1 * ((2 : ℂ) • 1 - smoothU0 - star smoothU0) = 1
        have : (smoothU0 + star smoothU0 - (2 : ℂ) • 1) +
            ((2 : ℂ) • 1 - smoothU0 - star smoothU0) = 0 := by abel
        rw [add_assoc, ← mul_add, this, mul_zero, add_zero]
      rw [SmoothTraceAlg.matrix_tr_apply, Fin.sum_univ_two,
        SmoothTorus.smoothTraceAlg_tr, SmoothTorus.smoothTraceAlg_tr,
        ← SmoothTorus.add_coeff, hsum1, SmoothTorus.one_coeff]
      simp
    · rw [S.chernChar_odd bottSmoothProj (by rw [h1]; exact odd_one)]
      have hne1 : s ≠ ∅ := by intro h; subst h; simp at h1
      have hne2 : s ≠ {0, 1} := by intro h; subst h; simp at h1
      simp [hne1, hne2]
  · have hs : s = {0, 1} := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ s)
      rw [h2]; decide
    subst hs
    have hne : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
    simp only [Pi.sub_apply, Pi.single_eq_of_ne hne, Pi.single_eq_same, zero_sub]
    rw [S.chernChar_apply_of_card bottSmoothProj (r := 1) (by decide)]
    -- Expand `chernDeg 1 bottSmoothProj {0, 1}`.
    let Q := bottSmoothProj
    let D0Q := S.deriv 0 Q
    let D1Q := S.deriv 1 Q
    let DtQ := (2 * Real.pi * Complex.I) • D1Q
    have hchern1 : S.chernDeg 1 Q {0, 1} = S.tr (Q * (D0Q * DtQ - DtQ * D0Q)) := by
      rw [SmoothTraceAlg.chernDeg_def, Pi.smul_apply, smul_eq_mul, pow_one, Nat.factorial_one,
        Nat.cast_one, div_one, SmoothTraceAlg.formTr_apply]
      have hmul_val : (formMul (formOf0 Q) (formPow (S.formDiff (formOf0 Q)) 2)) {0, 1} =
          Q * (D0Q * D1Q - D1Q * D0Q) := by
        rw [formMul_of0_left, formPow_succ, formPow_one]
        dsimp only
        rw [formMul_apply]
        have hpow : (Finset.powerset ({0, 1} : Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
          decide
        rw [hpow]
        have hm0 : (∅ : Finset (Fin 2)) ∉ ({({0}), ({1}), ({0, 1})} : Finset _) := by decide
        have hm1 : ({0} : Finset (Fin 2)) ∉ ({({1}), ({0, 1})} : Finset _) := by decide
        have hm2 : ({1} : Finset (Fin 2)) ∉ ({({0, 1})} : Finset _) := by decide
        simp only [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
          Finset.sum_singleton]
        have hd_empty : S.formDiff (formOf0 Q) ∅ = 0 := by
          rw [S.formDiff_of0]; simp
        have hd_full : S.formDiff (formOf0 Q) {0, 1} = 0 := by
          rw [S.formDiff_of0, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
          have he1 : ({0, 1} : Finset (Fin 2)).erase 1 ≠ ∅ := by decide
          simp [he1]
        have hd0 : S.formDiff (formOf0 Q) {0} = D0Q := by
          simpa [D0Q] using S.formDiff_of0_singleton Q 0
        have hd1 : S.formDiff (formOf0 Q) {1} = D1Q := by
          simpa [D1Q] using S.formDiff_of0_singleton Q 1
        have hs01 : ({0, 1} : Finset (Fin 2)) \ {0} = {1} := by decide
        have hs10 : ({0, 1} : Finset (Fin 2)) \ {1} = {0} := by decide
        have hsign01 : extSign ({0} : Finset (Fin 2)) {1} = 1 := by
          rw [extSign_def]
          have hc : (({0} : Finset (Fin 2)) ×ˢ {1}).filter (fun p ↦ p.2 < p.1) = ∅ := by decide
          rw [hc]; simp
        have hsign10 : extSign ({1} : Finset (Fin 2)) {0} = -1 := by
          rw [extSign_def]
          have hc : (({1} : Finset (Fin 2)) ×ˢ {0}).filter (fun p ↦ p.2 < p.1) = {(1, 0)} := by
            decide
          rw [hc]; simp
        rw [hd_empty, hd_full, hs01, hs10, hd0, hd1, hsign01, hsign10]
        simp [sub_eq_add_neg, mul_add]
      rw [hmul_val, ← smul_eq_mul, ← map_smul]
      congr 1
      simp only [DtQ, Matrix.mul_smul, Matrix.smul_mul]
      rw [← smul_sub, Matrix.mul_smul]
    rw [hchern1]
    -- Evaluate via `torusTrace_eq_integral_torusZeroSuccEquiv` at each `t ∈ [0, 1]`.
    have htr_int : S.tr (Q * (D0Q * DtQ - DtQ * D0Q)) =
        ∫ t in (0 : ℝ)..1,
          torusTrace 1 0
            ((smoothTorus2ToLoop
              (Matrix.trace (Q * (D0Q * DtQ - DtQ * D0Q)))).toContinuousMap
              (Set.projIcc 0 1 zero_le_one t)) := by
      change SmoothTorus.tr (Matrix.trace (Q * (D0Q * DtQ - DtQ * D0Q))) = _
      rw [SmoothTorus.tr_apply, ← torusTrace_smoothToTorusModel Matrix.isAlternating_zero,
        torusTrace_eq_integral_torusZeroSuccEquiv 1]
      rfl
    rw [htr_int]
    -- Compute the fiberwise integrand at every `t ∈ [0, 1]`.
    have hint_pt : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        torusTrace 1 0
          ((smoothTorus2ToLoop
            (Matrix.trace (Q * (D0Q * DtQ - DtQ * D0Q)))).toContinuousMap
            (Set.projIcc 0 1 zero_le_one t)) =
          ((2 * Real.cos (bottAngle t) * Real.sin (bottAngle t) * deriv bottAngle t : ℝ) : ℂ) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      let τ : unitInterval := Set.projIcc 0 1 zero_le_one t
      have hτ_val : (τ : ℝ) = t := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ht)
      let ev : SmoothTorus 2 0 →⋆ₐ[ℂ] TorusModel 1 0 :=
        (unitalLoopEval τ).comp smoothTorus2ToLoop
      let u : TorusModel 1 0 := (torusGen 1 0 0 : TorusModel 1 0)
      have hu_l : star u * u = 1 := Unitary.coe_star_mul_self (torusGen 1 0 0)
      have hu_r : u * star u = 1 := Unitary.coe_mul_star_self (torusGen 1 0 0)
      have hev_u0 : ev smoothU0 = u := by
        change (smoothTorus2ToLoop smoothU0).toContinuousMap τ = u
        rw [smoothTorus2ToLoop_smoothU0]; rfl
      have hev_us : ev (star smoothU0) = star u := by rw [map_star, hev_u0]
      set φ : ℝ := bottAngle t
      set φ' : ℝ := deriv bottAngle t
      set c : ℂ := (Real.cos φ : ℂ)
      set s : ℂ := (Real.sin φ : ℂ)
      set dφ : ℂ := (φ' : ℂ)
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        simp only [c, s]; norm_cast; exact Real.cos_sq_add_sin_sq φ
      have hev_f1 : ev bottSmoothF1 = (c ^ 2 * s ^ 2) • (1 : TorusModel 1 0) := by
        have h : ev bottSmoothF1 = (bottF1 (τ : ℝ) : ℂ) • (1 : TorusModel 1 0) :=
          smoothTorus2ToLoop_smoothOfCompact _ _ _ _ τ
        rw [h, hτ_val, bottF1_eq]; simp [c, s, φ]
      have hev_f2 : ev bottSmoothF2 = (c ^ 3 * s) • (1 : TorusModel 1 0) := by
        have h : ev bottSmoothF2 = (bottF2 (τ : ℝ) : ℂ) • (1 : TorusModel 1 0) :=
          smoothTorus2ToLoop_smoothOfCompact _ _ _ _ τ
        rw [h, hτ_val, bottF2_eq]; simp [c, s, φ]
      have hev_f3 : ev bottSmoothF3 = (c * s ^ 3) • (1 : TorusModel 1 0) := by
        have h : ev bottSmoothF3 = (bottF3 (τ : ℝ) : ℂ) • (1 : TorusModel 1 0) :=
          smoothTorus2ToLoop_smoothOfCompact _ _ _ _ τ
        rw [h, hτ_val, bottF3_eq]; simp [c, s, φ]
      -- Derivatives of `bottF1`, `bottF2`, `bottF3` in terms of `c, s, φ'`.
      have hφ_hd : HasDerivAt bottAngle φ' t :=
        (contDiff_bottAngle.differentiable (by simp) t).hasDerivAt
      have hc_hd : HasDerivAt (fun x ↦ Real.cos (bottAngle x)) (-Real.sin φ * φ') t := by
        simpa [φ, φ', neg_mul] using hφ_hd.cos
      have hs_hd : HasDerivAt (fun x ↦ Real.sin (bottAngle x)) (Real.cos φ * φ') t := by
        simpa [φ, φ'] using hφ_hd.sin
      have hev_df : ∀ (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
          (hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (g x : ℂ)))
          (hlo : ∀ x < 1 / 4, (g x : ℂ) = 0) (hhi : ∀ x > 3 / 4, (g x : ℂ) = 0),
          ev ((2 * Real.pi * Complex.I) • SmoothTorus.deriv 1
            (smoothOfCompact (fun x : ℝ ↦ (g x : ℂ)) hf hlo hhi)) =
            ((deriv g t : ℝ) : ℂ) • (1 : TorusModel 1 0) := fun g hg hf hlo hhi ↦ by
        change (smoothTorus2ToLoop _).toContinuousMap τ = _
        rw [smoothOfCompact_deriv_one, smoothTorus2ToLoop_smoothOfCompact, hτ_val,
          ((hg.differentiable (by simp) t).hasDerivAt.ofReal_comp).deriv]
      have hev_df1 : ev ((2 * Real.pi * Complex.I) • SmoothTorus.deriv 1 bottSmoothF1) =
          (2 * c * s * (c ^ 2 - s ^ 2) * dφ) • (1 : TorusModel 1 0) := by
        have h : ev ((2 * Real.pi * Complex.I) • SmoothTorus.deriv 1 bottSmoothF1) =
            ((deriv bottF1 t : ℝ) : ℂ) • (1 : TorusModel 1 0) :=
          hev_df bottF1 contDiff_bottF1 _ _ _
        rw [h]
        congr 1
        have h1 := (hc_hd.pow 2).mul (hs_hd.pow 2)
        have hf1 : bottF1 =
            (fun x ↦ Real.cos (bottAngle x)) ^ 2 * (fun x ↦ Real.sin (bottAngle x)) ^ 2 :=
          funext fun x ↦ by simp [bottF1_eq]
        rw [hf1, h1.deriv]; simp only [c, s, dφ, φ, Pi.pow_apply]; push_cast; ring
      have hev_df2 : ev ((2 * Real.pi * Complex.I) • SmoothTorus.deriv 1 bottSmoothF2) =
          (c ^ 2 * (c ^ 2 - 3 * s ^ 2) * dφ) • (1 : TorusModel 1 0) := by
        have h : ev ((2 * Real.pi * Complex.I) • SmoothTorus.deriv 1 bottSmoothF2) =
            ((deriv bottF2 t : ℝ) : ℂ) • (1 : TorusModel 1 0) :=
          hev_df bottF2 contDiff_bottF2 _ _ _
        rw [h]
        congr 1
        have h2 := (hc_hd.pow 3).mul hs_hd
        have hf2 : bottF2 =
            (fun x ↦ Real.cos (bottAngle x)) ^ 3 * (fun x ↦ Real.sin (bottAngle x)) :=
          funext fun x ↦ by simp [bottF2_eq]
        rw [hf2, h2.deriv]; simp only [c, s, dφ, φ, Pi.pow_apply]; push_cast; ring
      have hev_df3 : ev ((2 * Real.pi * Complex.I) • SmoothTorus.deriv 1 bottSmoothF3) =
          (s ^ 2 * (3 * c ^ 2 - s ^ 2) * dφ) • (1 : TorusModel 1 0) := by
        have h : ev ((2 * Real.pi * Complex.I) • SmoothTorus.deriv 1 bottSmoothF3) =
            ((deriv bottF3 t : ℝ) : ℂ) • (1 : TorusModel 1 0) :=
          hev_df bottF3 contDiff_bottF3 _ _ _
        rw [h]
        congr 1
        have h3 := hc_hd.mul (hs_hd.pow 3)
        have hf3 : bottF3 =
            (fun x ↦ Real.cos (bottAngle x)) * (fun x ↦ Real.sin (bottAngle x)) ^ 3 :=
          funext fun x ↦ by simp [bottF3_eq]
        rw [hf3, h3.deriv]; simp only [c, s, dφ, φ, Pi.pow_apply]; push_cast; ring
      have hs2 : s ^ 2 = 1 - c ^ 2 := eq_sub_of_add_eq' hcs
      -- Vector factorization of `Q`, `D0Q`, `DtQ` at `t`.
      let v : Matrix (Fin 2) (Fin 1) (TorusModel 1 0) :=
        ![![c ^ 2 • u + s ^ 2 • 1], ![(c * s) • (u - 1)]]
      let vh : Matrix (Fin 1) (Fin 2) (TorusModel 1 0) :=
        ![![c ^ 2 • star u + s ^ 2 • 1, (c * s) • (star u - 1)]]
      let dv0 : Matrix (Fin 2) (Fin 1) (TorusModel 1 0) :=
        ![![c ^ 2 • u], ![(c * s) • u]]
      let dv0h : Matrix (Fin 1) (Fin 2) (TorusModel 1 0) :=
        ![![(-c ^ 2) • star u, (-(c * s)) • star u]]
      let dvt : Matrix (Fin 2) (Fin 1) (TorusModel 1 0) :=
        ![![((-2 * c * s * dφ) • (u - 1))], ![((c ^ 2 - s ^ 2) * dφ) • (u - 1)]]
      let dvth : Matrix (Fin 1) (Fin 2) (TorusModel 1 0) :=
        ![![((-2 * c * s * dφ) • (star u - 1)), ((c ^ 2 - s ^ 2) * dφ) • (star u - 1)]]
      have hQ_pt : Q.map ev = v * vh := by
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> rw [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_one]
        · change ev (1 + bottSmoothF1 * (smoothU0 + star smoothU0 - (2 : ℂ) • 1)) =
            (c ^ 2 • u + s ^ 2 • 1) * (c ^ 2 • star u + s ^ 2 • 1)
          rw [map_add, map_one, map_mul, hev_f1, map_sub, map_add, hev_u0, hev_us, map_smul,
            map_one]
          simp only [add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
            one_mul, mul_one, hu_r]
          rw [hs2]; module
        · change ev (bottSmoothF2 * (1 - smoothU0) + bottSmoothF3 * (star smoothU0 - 1)) =
            (c ^ 2 • u + s ^ 2 • 1) * ((c * s) • (star u - 1))
          rw [map_add, map_mul, map_mul, hev_f2, hev_f3, map_sub, map_sub, map_one, hev_u0, hev_us]
          simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hu_r]
          module
        · change ev (bottSmoothF2 * (1 - star smoothU0) + bottSmoothF3 * (smoothU0 - 1)) =
            ((c * s) • (u - 1)) * (c ^ 2 • star u + s ^ 2 • 1)
          rw [map_add, map_mul, map_mul, hev_f2, hev_f3, map_sub, map_sub, map_one, hev_u0, hev_us]
          simp only [mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
            mul_one, hu_r]
          module
        · change ev (bottSmoothF1 * ((2 : ℂ) • 1 - smoothU0 - star smoothU0)) =
            ((c * s) • (u - 1)) * ((c * s) • (star u - 1))
          rw [map_mul, hev_f1, map_sub, map_sub, map_smul, map_one, hev_u0, hev_us]
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
            hu_r]
          module
      have hD0_pt : D0Q.map ev = dv0 * vh + v * dv0h := by
        have hd0_f1 : SmoothTorus.deriv 0 bottSmoothF1 = 0 := smoothOfCompact_deriv_zero _ _ _ _
        have hd0_f2 : SmoothTorus.deriv 0 bottSmoothF2 = 0 := smoothOfCompact_deriv_zero _ _ _ _
        have hd0_f3 : SmoothTorus.deriv 0 bottSmoothF3 = 0 := smoothOfCompact_deriv_zero _ _ _ _
        have hd0_1 : SmoothTorus.deriv 0 (1 : SmoothTorus 2 0) = 0 := by
          ext k; rw [SmoothTorus.deriv_coeff, SmoothTorus.one_coeff, SmoothTorus.zero_coeff]
          split_ifs with hk <;> simp [hk]
        have hd0_us : SmoothTorus.deriv 0 (star smoothU0) = -star smoothU0 := by
          rw [SmoothTorus.deriv_star, deriv_zero_smoothU0]
        refine Matrix.ext fun i j ↦ ?_
        dsimp only [D0Q, S]
        fin_cases i <;> fin_cases j <;>
          rw [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
            Fin.sum_univ_one, Fin.sum_univ_one, SmoothTraceAlg.matrix_deriv_apply,
            SmoothTorus.smoothTraceAlg_deriv]
        · change ev (SmoothTorus.deriv 0
              (1 + bottSmoothF1 * (smoothU0 + star smoothU0 - (2 : ℂ) • 1))) =
            (c ^ 2 • u) * (c ^ 2 • star u + s ^ 2 • 1) +
              (c ^ 2 • u + s ^ 2 • 1) * ((-c ^ 2) • star u)
          rw [map_add, hd0_1, zero_add, SmoothTorus.deriv_mul, hd0_f1, zero_mul, zero_add,
            map_sub, map_add, deriv_zero_smoothU0, hd0_us, map_smul, hd0_1, smul_zero, sub_zero,
            map_mul, hev_f1, map_add, map_neg, hev_u0, hev_us]
          simp only [add_mul, mul_add, mul_neg, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
            mul_one, hu_r]
          module
        · change ev (SmoothTorus.deriv 0
              (bottSmoothF2 * (1 - smoothU0) + bottSmoothF3 * (star smoothU0 - 1))) =
            (c ^ 2 • u) * ((c * s) • (star u - 1)) +
              (c ^ 2 • u + s ^ 2 • 1) * ((-(c * s)) • star u)
          rw [map_add, SmoothTorus.deriv_mul, SmoothTorus.deriv_mul, hd0_f2, hd0_f3, zero_mul,
            zero_mul, zero_add, zero_add, map_sub, map_sub, hd0_1, deriv_zero_smoothU0, hd0_us,
            zero_sub, sub_zero, map_add, map_mul, map_mul, hev_f2, hev_f3, map_neg, map_neg,
            hev_u0, hev_us]
          simp only [add_mul, mul_sub, mul_neg, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
            hu_r]
          module
        · change ev (SmoothTorus.deriv 0
              (bottSmoothF2 * (1 - star smoothU0) + bottSmoothF3 * (smoothU0 - 1))) =
            ((c * s) • u) * (c ^ 2 • star u + s ^ 2 • 1) +
              ((c * s) • (u - 1)) * ((-c ^ 2) • star u)
          rw [map_add, SmoothTorus.deriv_mul, SmoothTorus.deriv_mul, hd0_f2, hd0_f3, zero_mul,
            zero_mul, zero_add, zero_add, map_sub, map_sub, hd0_1, deriv_zero_smoothU0, hd0_us,
            zero_sub, neg_neg, sub_zero, map_add, map_mul, map_mul, hev_f2, hev_f3, hev_u0, hev_us]
          simp only [mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
            hu_r]
          module
        · change ev (SmoothTorus.deriv 0
              (bottSmoothF1 * ((2 : ℂ) • 1 - smoothU0 - star smoothU0))) =
            ((c * s) • u) * ((c * s) • (star u - 1)) +
              ((c * s) • (u - 1)) * ((-(c * s)) • star u)
          rw [SmoothTorus.deriv_mul, hd0_f1, zero_mul, zero_add, map_sub, map_sub, map_smul, hd0_1,
            smul_zero, deriv_zero_smoothU0, hd0_us, zero_sub, sub_neg_eq_add, map_mul, hev_f1,
            map_add, map_neg, hev_u0, hev_us]
          simp only [mul_add, sub_mul, mul_sub, mul_neg, smul_mul_assoc, mul_smul_comm, smul_smul,
            one_mul, mul_one, hu_r]
          module
      have hDt_pt : DtQ.map ev = dvt * vh + v * dvth := by
        have hd1_1 : SmoothTorus.deriv 1 (1 : SmoothTorus 2 0) = 0 := by
          ext k; rw [SmoothTorus.deriv_coeff, SmoothTorus.one_coeff, SmoothTorus.zero_coeff]
          split_ifs with hk <;> simp [hk]
        have hd1_2 : SmoothTorus.deriv 1 ((2 : ℂ) • (1 : SmoothTorus 2 0)) = 0 := by
          rw [map_smul, hd1_1, smul_zero]
        have hd1_us : SmoothTorus.deriv 1 (star smoothU0) = 0 := by
          rw [SmoothTorus.deriv_star, deriv_one_smoothU0, star_zero, neg_zero]
        refine Matrix.ext fun i j ↦ ?_
        dsimp only [DtQ, D1Q, S]
        fin_cases i <;> fin_cases j <;>
          rw [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
            Fin.sum_univ_one, Fin.sum_univ_one, Matrix.smul_apply,
            SmoothTraceAlg.matrix_deriv_apply, SmoothTorus.smoothTraceAlg_deriv]
        · change ev ((2 * Real.pi * Complex.I) • SmoothTorus.deriv 1
              (1 + bottSmoothF1 * (smoothU0 + star smoothU0 - (2 : ℂ) • 1))) =
            ((-2 * c * s * dφ) • (u - 1)) * (c ^ 2 • star u + s ^ 2 • 1) +
              (c ^ 2 • u + s ^ 2 • 1) * ((-2 * c * s * dφ) • (star u - 1))
          rw [map_add, hd1_1, zero_add, SmoothTorus.deriv_mul, map_sub, map_add,
            deriv_one_smoothU0, hd1_us, hd1_2, add_zero, sub_zero, mul_zero, add_zero,
            ← smul_mul_assoc, map_mul, hev_df1, map_sub, map_add, map_smul, map_one,
            hev_u0, hev_us]
          simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
            one_mul, mul_one, hu_r]
          module
        · change ev ((2 * Real.pi * Complex.I) • SmoothTorus.deriv 1
              (bottSmoothF2 * (1 - smoothU0) + bottSmoothF3 * (star smoothU0 - 1))) =
            ((-2 * c * s * dφ) • (u - 1)) * ((c * s) • (star u - 1)) +
              (c ^ 2 • u + s ^ 2 • 1) * (((c ^ 2 - s ^ 2) * dφ) • (star u - 1))
          rw [map_add, SmoothTorus.deriv_mul, SmoothTorus.deriv_mul, map_sub, map_sub, hd1_1,
            deriv_one_smoothU0, hd1_us, sub_self, mul_zero, mul_zero, add_zero, add_zero,
            smul_add, ← smul_mul_assoc, ← smul_mul_assoc, map_add, map_mul, map_mul,
            hev_df2, hev_df3, map_sub, map_sub, map_one, hev_u0, hev_us]
          simp only [add_mul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
            hu_r]
          module
        · change ev ((2 * Real.pi * Complex.I) • SmoothTorus.deriv 1
              (bottSmoothF2 * (1 - star smoothU0) + bottSmoothF3 * (smoothU0 - 1))) =
            (((c ^ 2 - s ^ 2) * dφ) • (u - 1)) * (c ^ 2 • star u + s ^ 2 • 1) +
              ((c * s) • (u - 1)) * ((-2 * c * s * dφ) • (star u - 1))
          rw [map_add, SmoothTorus.deriv_mul, SmoothTorus.deriv_mul, map_sub, map_sub, hd1_1,
            deriv_one_smoothU0, hd1_us, sub_self, mul_zero, mul_zero, add_zero, add_zero,
            smul_add, ← smul_mul_assoc, ← smul_mul_assoc, map_add, map_mul, map_mul,
            hev_df2, hev_df3, map_sub, map_sub, map_one, hev_u0, hev_us]
          simp only [mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
            mul_one, hu_r]
          module
        · change ev ((2 * Real.pi * Complex.I) • SmoothTorus.deriv 1
              (bottSmoothF1 * ((2 : ℂ) • 1 - smoothU0 - star smoothU0))) =
            (((c ^ 2 - s ^ 2) * dφ) • (u - 1)) * ((c * s) • (star u - 1)) +
              ((c * s) • (u - 1)) * (((c ^ 2 - s ^ 2) * dφ) • (star u - 1))
          rw [SmoothTorus.deriv_mul, map_sub, map_sub, hd1_2, deriv_one_smoothU0, hd1_us,
            sub_zero, sub_zero, mul_zero, add_zero, ← smul_mul_assoc, map_mul, hev_df1,
            map_sub, map_sub, map_smul, map_one, hev_u0, hev_us]
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
            hu_r]
          module
      -- Apply the `1 × 1` vector trace identity using traciality of `torusTrace 1 0`.
      have hev_tr : ev (Matrix.trace (Q * (D0Q * DtQ - DtQ * D0Q))) =
          Matrix.trace ((v * vh) *
            ((dv0 * vh + v * dv0h) * (dvt * vh + v * dvth) -
              (dvt * vh + v * dvth) * (dv0 * vh + v * dv0h))) := by
        have hmat : (Q * (D0Q * DtQ - DtQ * D0Q)).map ev =
            (v * vh) *
              ((dv0 * vh + v * dv0h) * (dvt * vh + v * dvth) -
                (dvt * vh + v * dvth) * (dv0 * vh + v * dv0h)) := by
          rw [Matrix.map_mul, Matrix.map_sub _ (map_sub ev), Matrix.map_mul, Matrix.map_mul,
            hQ_pt, hD0_pt, hDt_pt]
        rw [← hmat]
        simp only [Matrix.trace, Matrix.diag_apply, map_sum, Matrix.map_apply]
      change torusTrace 1 0 (ev (Matrix.trace (Q * (D0Q * DtQ - DtQ * D0Q)))) = _
      rw [hev_tr]
      have hcyc : ∀ X : Matrix (Fin 2) (Fin 2) (TorusModel 1 0),
          torusTrace 1 0 (Matrix.trace ((v * vh) * X)) =
            torusTrace 1 0 ((vh * X * v) 0 0) := fun X ↦ by
        rw [Matrix.mul_assoc]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_one, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (torusTrace_isTracialState 1 0).2 _ _
      rw [hcyc]
      -- Simplify inner products `vh * v`, `vh * dv0`, `dv0h * v`, `dvth * v`.
      have hvh_v : vh * v = 1 := by
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i; fin_cases j
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq]
        change (c ^ 2 • star u + s ^ 2 • 1) * (c ^ 2 • u + s ^ 2 • 1) +
            ((c * s) • (star u - 1)) * ((c * s) • (u - 1)) = 1
        simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub,
          smul_smul, one_mul, mul_one, hu_l]
        rw [show c * s * (c * s) = c ^ 2 * s ^ 2 by ring, hs2]; module
      have hvh_dv0 : vh * dv0 = c ^ 2 • 1 := by
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i; fin_cases j
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply_eq]
        change (c ^ 2 • star u + s ^ 2 • 1) * (c ^ 2 • u) +
            ((c * s) • (star u - 1)) * ((c * s) • u) = c ^ 2 • 1
        simp only [add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, hu_l]
        rw [show c * s * (c * s) = c ^ 2 * s ^ 2 by ring, hs2]; module
      have hdv0h_v : dv0h * v = (-c ^ 2) • 1 := by
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i; fin_cases j
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply_eq]
        change ((-c ^ 2) • star u) * (c ^ 2 • u + s ^ 2 • 1) +
            ((-(c * s)) • star u) * ((c * s) • (u - 1)) = (-c ^ 2) • 1
        simp only [mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, mul_one,
          hu_l]
        rw [show c * s * -(c * s) = -(c ^ 2 * s ^ 2) by ring, hs2]; module
      have hvh_dvt : vh * dvt = Matrix.of fun _ _ ↦ (c * s * dφ) • (star u - u) := by
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i; fin_cases j
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
        change (c ^ 2 • star u + s ^ 2 • 1) * ((-2 * c * s * dφ) • (u - 1)) +
            ((c * s) • (star u - 1)) * (((c ^ 2 - s ^ 2) * dφ) • (u - 1)) =
          (c * s * dφ) • (star u - u)
        simp only [add_mul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hu_l]
        rw [hs2]; module
      have hdvth_v : dvth * v = -(vh * dvt) := by
        rw [hvh_dvt]
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i; fin_cases j
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.of_apply]
        change ((-2 * c * s * dφ) • (star u - 1)) * (c ^ 2 • u + s ^ 2 • 1) +
            (((c ^ 2 - s ^ 2) * dφ) • (star u - 1)) * ((c * s) • (u - 1)) =
          -((c * s * dφ) • (star u - u))
        simp only [mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
          mul_one, hu_l]
        rw [hs2]; module
      -- Collapse the commutator `vh * (D0Q * DtQ - DtQ * D0Q) * v = dv0h * dvt - dvth * dv0`.
      have hcoll : vh * ((dv0 * vh + v * dv0h) * (dvt * vh + v * dvth) -
            (dvt * vh + v * dvth) * (dv0 * vh + v * dv0h)) * v =
          dv0h * dvt - dvth * dv0 := by
        have hL1 : vh * (dv0 * vh + v * dv0h) = (vh * dv0) * vh + dv0h := by
          rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hvh_v, Matrix.one_mul]
        have hR1 : (dvt * vh + v * dvth) * v = dvt + v * (dvth * v) := by
          rw [Matrix.add_mul, Matrix.mul_assoc, hvh_v, Matrix.mul_one, Matrix.mul_assoc]
        have hL2 : vh * (dvt * vh + v * dvth) = (vh * dvt) * vh + dvth := by
          rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hvh_v, Matrix.one_mul]
        have hR2 : (dv0 * vh + v * dv0h) * v = dv0 + v * (dv0h * v) := by
          rw [Matrix.add_mul, Matrix.mul_assoc, hvh_v, Matrix.mul_one, Matrix.mul_assoc]
        have hT1 : vh * ((dv0 * vh + v * dv0h) * (dvt * vh + v * dvth)) * v =
            dv0h * dvt + (c ^ 2) • (vh * dvt) := by
          calc vh * ((dv0 * vh + v * dv0h) * (dvt * vh + v * dvth)) * v
              = (vh * (dv0 * vh + v * dv0h)) * ((dvt * vh + v * dvth) * v) := by
                simp only [Matrix.mul_assoc]
            _ = ((vh * dv0) * vh + dv0h) * (dvt + v * (dvth * v)) := by rw [hL1, hR1]
            _ = (vh * dv0) * (vh * dvt) + (vh * dv0) * ((vh * v) * (dvth * v)) +
                  (dv0h * dvt + (dv0h * v) * (dvth * v)) := by
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
            _ = dv0h * dvt + (c ^ 2) • (vh * dvt) := by
                rw [hvh_v, Matrix.one_mul, hvh_dv0, hdv0h_v, hdvth_v]
                simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul,
                  neg_smul, neg_neg]
                abel
        have hT2 : vh * ((dvt * vh + v * dvth) * (dv0 * vh + v * dv0h)) * v =
            dvth * dv0 + (c ^ 2) • (vh * dvt) := by
          calc vh * ((dvt * vh + v * dvth) * (dv0 * vh + v * dv0h)) * v
              = (vh * (dvt * vh + v * dvth)) * ((dv0 * vh + v * dv0h) * v) := by
                simp only [Matrix.mul_assoc]
            _ = ((vh * dvt) * vh + dvth) * (dv0 + v * (dv0h * v)) := by rw [hL2, hR2]
            _ = (vh * dvt) * (vh * dv0) + (vh * dvt) * ((vh * v) * (dv0h * v)) +
                  (dvth * dv0 + (dvth * v) * (dv0h * v)) := by
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
            _ = dvth * dv0 + (c ^ 2) • (vh * dvt) := by
                rw [hvh_v, Matrix.one_mul, hvh_dv0, hdv0h_v, hdvth_v]
                simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.neg_mul, neg_smul]
                abel
        rw [Matrix.mul_sub, Matrix.sub_mul, hT1, hT2]
        abel
      rw [hcoll]
      -- Compute `(dv0h * dvt - dvth * dv0) 0 0 = (c * s * dφ) • (2 • 1 - u - star u)`.
      have hfinal : (dv0h * dvt - dvth * dv0) 0 0 =
          (c * s * dφ) • ((2 : ℂ) • 1 - u - star u) := by
        rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.sum_univ_two]
        change ((-c ^ 2) • star u) * ((-2 * c * s * dφ) • (u - 1)) +
              ((-(c * s)) • star u) * (((c ^ 2 - s ^ 2) * dφ) • (u - 1)) -
            (((-2 * c * s * dφ) • (star u - 1)) * (c ^ 2 • u) +
              (((c ^ 2 - s ^ 2) * dφ) • (star u - 1)) * ((c * s) • u)) =
          (c * s * dφ) • ((2 : ℂ) • 1 - u - star u)
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
          hu_l]
        rw [hs2]; module
      rw [hfinal, map_smul, map_sub, map_sub, map_smul]
      have htr1 : torusTrace 1 0 1 = 1 := (torusTrace_isTracialState 1 0).1
      have htru : torusTrace 1 0 u = 0 := by
        have h := torusTrace_weylBasis 1 0 (Pi.single 0 1)
        have hne : (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ) ≠ 0 := by
          intro heq; have := congrFun heq 0; simp at this
        have hwb : weylBasis 1 0 (Pi.single 0 1) = u := by
          rw [weylBasis_zero_eq_monomial, torusMonomial_def]
          simp [u]
        rw [← hwb, h]; simp [hne]
      have htrus : torusTrace 1 0 (star u) = 0 := by
        have h := torusTrace_weylBasis 1 0 (Pi.single 0 (-1))
        have hne : (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ) ≠ 0 := by
          intro heq; have := congrFun heq 0; simp at this
        have hwb : weylBasis 1 0 (Pi.single 0 (-1)) = star u := by
          rw [weylBasis_zero_eq_monomial, torusMonomial_def]
          simp only [List.ofFn_succ, Fin.isValue, Pi.single_eq_same, zpow_neg_one,
            List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
          rfl
        rw [← hwb, h]; simp [hne]
      rw [htr1, htru, htrus]
      simp only [smul_eq_mul, mul_one, sub_zero, c, s, dφ, φ, φ']
      push_cast; ring
    rw [intervalIntegral.integral_congr hint_pt, intervalIntegral.integral_ofReal]
    have hftc : ∫ t in (0 : ℝ)..1,
        2 * Real.cos (bottAngle t) * Real.sin (bottAngle t) * deriv bottAngle t = -1 := by
      have hhd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x ↦ (Real.sin (bottAngle x)) ^ 2)
            (2 * Real.cos (bottAngle t) * Real.sin (bottAngle t) * deriv bottAngle t) t :=
        fun t _ ↦ by
          have h1 := ((contDiff_bottAngle.differentiable (by simp) t).hasDerivAt.sin).pow 2
          change HasDerivAt (fun x ↦ (Real.sin (bottAngle x)) ^ 2) _ t at h1
          convert h1 using 1
          ring
      have hcont_int : Continuous fun t : ℝ ↦
          2 * Real.cos (bottAngle t) * Real.sin (bottAngle t) * deriv bottAngle t := by
        have hd_cont : Continuous (deriv bottAngle) := by
          simpa [iteratedDeriv_one] using contDiff_bottAngle.continuous_iteratedDeriv 1 (by simp)
        exact ((continuous_const.mul (Real.continuous_cos.comp contDiff_bottAngle.continuous)).mul
          (Real.continuous_sin.comp contDiff_bottAngle.continuous)).mul hd_cont
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd (hcont_int.intervalIntegrable 0 1)]
      simp [bottAngle_zero, bottAngle_one]
    rw [hftc]
    norm_num

end SmoothBottTwoTorus

end CStarAlgebra
