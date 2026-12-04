/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Pseudodifferential.KatoMajdaParaproduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Nat.Log
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Meyer–Moser Nonlinear Composition and Compact-Range Localization

This module proves the Meyer–Moser composition estimates on `H^r(E, ℂ)` (`dim E < 2 r`) via
exponential Fourier representation, together with smooth compact-range localization:

* `TauCeti.besselRe`, `TauCeti.besselIm`: real and imaginary parts on `H^r(E, ℂ)`.
* `TauCeti.besselExpSubOne`: `e^{i h} - 1` on `H^r(E, ℂ)` with polynomial-in-`‖h‖_{C₀}` tame
  growth and Lipschitz difference bounds for real-valued `h` via repeated doubling.
* `TauCeti.besselCompS`: Fourier-integral composition `G ∘ U` for `G ∈ 𝓢(kmStateSpace M, ℂ)` with
  `G 0 = 0`, satisfying tame `H^r` Moser bounds, tame `H^r` Lipschitz difference bounds, and
  `L²` Lipschitz bounds.
* `TauCeti.exists_kmLocalizeSchwartz`: smooth compact-range localization on an open set `𝒪 ∋ 0`.
-/

public section

noncomputable section

open MeasureTheory FourierTransform Metric Filter Topology BesselPotentialSpace
open scoped ENNReal SchwartzMap BesselPotentialSpace ContDiff LineDeriv RealInnerProductSpace
  ZeroAtInfty

namespace TauCeti

section ZeroAtInftyHelpers

variable {E : Type*} [NormedAddCommGroup E]

/-- Pointwise norm criterion for `ZeroAtInftyContinuousMap`. -/
theorem norm_zeroAtInfty_le {f : C₀(E, ℂ)} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : E, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).mpr hf

/-- Pointwise evaluation bound for `ZeroAtInftyContinuousMap`. -/
theorem norm_zeroAtInfty_apply_le (f : C₀(E, ℂ)) (x : E) : ‖f x‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF x

/-- Continuous linear evaluation functional on `C₀(E, ℂ)` at a point `x : E`. -/
@[expose] def evalZeroAtInftyCLM (x : E) : C₀(E, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by simpa only [one_mul, LinearMap.coe_mk, AddHom.coe_mk] using
      norm_zeroAtInfty_apply_le f x)

/-- Evaluation formula for `evalZeroAtInftyCLM`. -/
@[simp]
theorem evalZeroAtInftyCLM_apply (x : E) (f : C₀(E, ℂ)) :
    evalZeroAtInftyCLM x f = f x := rfl

end ZeroAtInftyHelpers

section BesselRealExp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise evaluation of `toZeroAtInftyCLM` on `besselConj`. -/
@[simp]
theorem toZeroAtInftyCLM_besselConj_apply {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (u : H^{r}(E, ℂ)) (x : E) :
    toZeroAtInftyCLM hr
        (besselConj (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)] : 0 ≤ r) u) x =
      star (toZeroAtInftyCLM hr u x) := by
  have hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  have heq : (toZeroAtInftyCLM hr (besselConj hr0 u) : E → ℂ) =
      fun y ↦ star (toZeroAtInftyCLM hr u y) := by
    refine (Continuous.ae_eq_iff_eq (volume : Measure E)
      (toZeroAtInftyCLM hr (besselConj hr0 u)).continuous
      (continuous_star.comp (toZeroAtInftyCLM hr u).continuous)).mp ?_
    filter_upwards [ae_eq_toZeroAtInftyCLM hr (besselConj hr0 u),
      ae_eq_toLp_inclusion_besselConj hr0 u,
      ae_eq_toZeroAtInftyCLM hr u] with y h1 h2 h3
    change toZeroAtInftyCLM hr (besselConj hr0 u) y = star (toZeroAtInftyCLM hr u y)
    rw [← h1, h2, h3]
  exact congrFun heq x

/-- Real part of an `H^r(E, ℂ)` function (`dim E < 2 r`). -/
def besselRe {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) (u : H^{r}(E, ℂ)) : H^{r}(E, ℂ) :=
  ((2 : ℂ)⁻¹) •
    (u + besselConj (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)] : 0 ≤ r) u)

/-- Imaginary part of an `H^r(E, ℂ)` function (`dim E < 2 r`). -/
def besselIm {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) (u : H^{r}(E, ℂ)) : H^{r}(E, ℂ) :=
  ((2 * Complex.I)⁻¹) •
    (u - besselConj (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)] : 0 ≤ r) u)

/-- Pointwise evaluation of `besselRe`. -/
@[simp]
theorem toZeroAtInftyCLM_besselRe_apply {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (u : H^{r}(E, ℂ)) (x : E) :
    toZeroAtInftyCLM hr (besselRe hr u) x = ((toZeroAtInftyCLM hr u x).re : ℂ) := by
  simp only [besselRe, map_smul, map_add, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, toZeroAtInftyCLM_besselConj_apply]
  apply Complex.ext
  · simp; ring
  · simp

/-- Pointwise evaluation of `besselIm`. -/
@[simp]
theorem toZeroAtInftyCLM_besselIm_apply {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (u : H^{r}(E, ℂ)) (x : E) :
    toZeroAtInftyCLM hr (besselIm hr u) x = ((toZeroAtInftyCLM hr u x).im : ℂ) := by
  simp only [besselIm, map_smul, map_sub, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, toZeroAtInftyCLM_besselConj_apply]
  apply Complex.ext
  · simp [Complex.inv_I]; ring
  · simp [Complex.inv_I]

/-- `besselRe` is non-expansive on `H^r(E, ℂ)`. -/
theorem norm_besselRe_le {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) (u : H^{r}(E, ℂ)) :
    ‖besselRe hr u‖ ≤ ‖u‖ := by
  have hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  rw [besselRe, norm_smul, norm_inv, Complex.norm_ofNat]
  calc (2 : ℝ)⁻¹ * ‖u + besselConj hr0 u‖
      ≤ (2 : ℝ)⁻¹ * (‖u‖ + ‖besselConj hr0 u‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = ‖u‖ := by rw [norm_besselConj]; ring

/-- `besselIm` is non-expansive on `H^r(E, ℂ)`. -/
theorem norm_besselIm_le {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) (u : H^{r}(E, ℂ)) :
    ‖besselIm hr u‖ ≤ ‖u‖ := by
  have hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  rw [besselIm, norm_smul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  calc (2 : ℝ)⁻¹ * ‖u - besselConj hr0 u‖
      ≤ (2 : ℝ)⁻¹ * (‖u‖ + ‖besselConj hr0 u‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ = ‖u‖ := by rw [norm_besselConj]; ring

/-- `besselRe` is non-expansive in `C₀`. -/
theorem norm_toZeroAtInftyCLM_besselRe_le {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (u : H^{r}(E, ℂ)) :
    ‖toZeroAtInftyCLM hr (besselRe hr u)‖ ≤ ‖toZeroAtInftyCLM hr u‖ := by
  refine norm_zeroAtInfty_le (norm_nonneg _) fun x ↦ ?_
  rw [toZeroAtInftyCLM_besselRe_apply, Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (norm_zeroAtInfty_apply_le _ x)

/-- `besselIm` is non-expansive in `C₀`. -/
theorem norm_toZeroAtInftyCLM_besselIm_le {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (u : H^{r}(E, ℂ)) :
    ‖toZeroAtInftyCLM hr (besselIm hr u)‖ ≤ ‖toZeroAtInftyCLM hr u‖ := by
  refine norm_zeroAtInfty_le (norm_nonneg _) fun x ↦ ?_
  rw [toZeroAtInftyCLM_besselIm_apply, Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm _).trans (norm_zeroAtInfty_apply_le _ x)

/-- `besselRe` respects subtraction. -/
theorem besselRe_sub {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) (u v : H^{r}(E, ℂ)) :
    besselRe hr (u - v) = besselRe hr u - besselRe hr v := by
  refine toZeroAtInftyCLM_injective hr (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
  simp [Complex.sub_re]

/-- `besselIm` respects subtraction. -/
theorem besselIm_sub {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) (u v : H^{r}(E, ℂ)) :
    besselIm hr (u - v) = besselIm hr u - besselIm hr v := by
  refine toZeroAtInftyCLM_injective hr (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
  simp [Complex.sub_im]

/-- Positive integer powers `u^{n + 1}` in the Sobolev algebra `H^r(E, ℂ)`. -/
@[expose] def besselPowSucc {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) (u : H^{r}(E, ℂ)) :
    ℕ → H^{r}(E, ℂ)
  | 0 => u
  | n + 1 => besselMul hr u (besselPowSucc hr u n)

/-- Base case `u^1 = u` for `besselPowSucc`. -/
@[simp]
theorem besselPowSucc_zero {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) (u : H^{r}(E, ℂ)) :
    besselPowSucc hr u 0 = u := rfl

/-- Inductive step `u^{n + 2} = u · u^{n + 1}` for `besselPowSucc`. -/
@[simp]
theorem besselPowSucc_succ {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) (u : H^{r}(E, ℂ)) (n : ℕ) :
    besselPowSucc hr u (n + 1) = besselMul hr u (besselPowSucc hr u n) := rfl

/-- Pointwise evaluation of `besselPowSucc`. -/
@[simp]
theorem toZeroAtInftyCLM_besselPowSucc_apply {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (u : H^{r}(E, ℂ)) (n : ℕ) (x : E) :
    toZeroAtInftyCLM hr (besselPowSucc hr u n) x = (toZeroAtInftyCLM hr u x) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [besselPowSucc_succ, toZeroAtInftyCLM_besselMul_apply, ih, ← pow_succ']

/-- `C₀` norm bound for `besselPowSucc`. -/
theorem norm_toZeroAtInftyCLM_besselPowSucc_le {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (u : H^{r}(E, ℂ)) (n : ℕ) :
    ‖toZeroAtInftyCLM hr (besselPowSucc hr u n)‖ ≤ ‖toZeroAtInftyCLM hr u‖ ^ (n + 1) := by
  refine norm_zeroAtInfty_le (by positivity) fun x ↦ ?_
  rw [toZeroAtInftyCLM_besselPowSucc_apply, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_zeroAtInfty_apply_le _ x) (n + 1)

/-- Tame `H^r` norm bound for `besselPowSucc`. -/
theorem exists_norm_besselPowSucc_le {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : H^{r}(E, ℂ)) (n : ℕ),
      ‖besselPowSucc hr u n‖ ≤ (2 * C * max 1 ‖toZeroAtInftyCLM hr u‖) ^ n * ‖u‖ := by
  obtain ⟨C₀, _, hC₀⟩ :=
    PaperLib.Analysis.Pseudodifferential.exists_norm_besselMul_le_tame (E := E) hr
  set C : ℝ := max 1 C₀
  have hC1 : 1 ≤ C := le_max_left 1 C₀
  have hmul : ∀ a b : H^{r}(E, ℂ),
      ‖besselMul hr a b‖ ≤ C * (‖toZeroAtInftyCLM hr a‖ * ‖b‖ + ‖toZeroAtInftyCLM hr b‖ * ‖a‖) :=
    fun a b ↦ (hC₀ a b).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (by positivity))
  refine ⟨C, hC1, fun u n ↦ ?_⟩
  set M : ℝ := max 1 ‖toZeroAtInftyCLM hr u‖
  have hM1 : 1 ≤ M := le_max_left _ _
  have huM : ‖toZeroAtInftyCLM hr u‖ ≤ M := le_max_right _ _
  have h2C1 : 1 ≤ 2 * C := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [besselPowSucc_succ]
    have hpow_c0 : ‖toZeroAtInftyCLM hr (besselPowSucc hr u n)‖ ≤ M ^ (n + 1) :=
      (norm_toZeroAtInftyCLM_besselPowSucc_le hr u n).trans
        (pow_le_pow_left₀ (norm_nonneg _) huM (n + 1))
    have h1 : ‖toZeroAtInftyCLM hr u‖ * ‖besselPowSucc hr u n‖ ≤
        (2 * C) ^ n * M ^ (n + 1) * ‖u‖ := by
      calc ‖toZeroAtInftyCLM hr u‖ * ‖besselPowSucc hr u n‖
          ≤ M * ((2 * C * M) ^ n * ‖u‖) :=
            mul_le_mul huM ih (norm_nonneg _) (by positivity)
        _ = (2 * C) ^ n * M ^ (n + 1) * ‖u‖ := by rw [mul_pow, pow_succ']; ring
    have h2 : ‖toZeroAtInftyCLM hr (besselPowSucc hr u n)‖ * ‖u‖ ≤
        (2 * C) ^ n * M ^ (n + 1) * ‖u‖ := by
      have h1pow : (1 : ℝ) ≤ (2 * C) ^ n := one_le_pow₀ h2C1
      calc ‖toZeroAtInftyCLM hr (besselPowSucc hr u n)‖ * ‖u‖
          ≤ M ^ (n + 1) * ‖u‖ := mul_le_mul_of_nonneg_right hpow_c0 (norm_nonneg _)
        _ ≤ ((2 * C) ^ n * M ^ (n + 1)) * ‖u‖ :=
            mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_left (by positivity) h1pow) (norm_nonneg _)
        _ = (2 * C) ^ n * M ^ (n + 1) * ‖u‖ := by ring
    calc ‖besselMul hr u (besselPowSucc hr u n)‖
        ≤ C * (‖toZeroAtInftyCLM hr u‖ * ‖besselPowSucc hr u n‖ +
            ‖toZeroAtInftyCLM hr (besselPowSucc hr u n)‖ * ‖u‖) := hmul u _
      _ ≤ C * ((2 * C) ^ n * M ^ (n + 1) * ‖u‖ + (2 * C) ^ n * M ^ (n + 1) * ‖u‖) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = (2 * C * M) ^ (n + 1) * ‖u‖ := by rw [mul_pow, pow_succ', pow_succ']; ring

/-- Exponential minus one `e^{i h} - 1` on `H^r(E, ℂ)`, defined by the globally convergent
Sobolev-algebra power series `∑_{n ≥ 0} (i^{n+1} / (n+1)!) h^{n+1}`. -/
def besselExpSubOne {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) (h : H^{r}(E, ℂ)) :
    H^{r}(E, ℂ) :=
  ∑' n : ℕ, ((Nat.factorial (n + 1) : ℂ)⁻¹ * Complex.I ^ (n + 1)) • besselPowSucc hr h n

/-- Absolute summability of the power series defining `besselExpSubOne`. -/
theorem summable_besselExpSubOne_term {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (h : H^{r}(E, ℂ)) :
    Summable (fun n : ℕ ↦
      ((Nat.factorial (n + 1) : ℂ)⁻¹ * Complex.I ^ (n + 1)) • besselPowSucc hr h n) := by
  obtain ⟨C, _, hC⟩ := exists_norm_besselPowSucc_le (E := E) hr
  set A : ℝ := 2 * C * max 1 ‖toZeroAtInftyCLM hr h‖
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial A).mul_right ‖h‖) fun n ↦ ?_
  rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_I, one_pow,
    mul_one]
  have hfac : (Nat.factorial n : ℝ) ≤ (Nat.factorial (n + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  have hfac_inv : ((Nat.factorial (n + 1) : ℝ))⁻¹ ≤ ((Nat.factorial n : ℝ))⁻¹ :=
    inv_anti₀ (by exact_mod_cast Nat.factorial_pos n) hfac
  calc ((Nat.factorial (n + 1) : ℝ))⁻¹ * ‖besselPowSucc hr h n‖
      ≤ ((Nat.factorial n : ℝ))⁻¹ * (A ^ n * ‖h‖) :=
        mul_le_mul hfac_inv (hC h n) (norm_nonneg _) (by positivity)
    _ = A ^ n / (Nat.factorial n : ℝ) * ‖h‖ := by ring

/-- Pointwise evaluation of `besselExpSubOne`: `(e^{i h} - 1)(x) = exp (I * h x) - 1`. -/
@[simp]
theorem toZeroAtInftyCLM_besselExpSubOne_apply {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (h : H^{r}(E, ℂ)) (x : E) :
    toZeroAtInftyCLM hr (besselExpSubOne hr h) x =
      Complex.exp (Complex.I * toZeroAtInftyCLM hr h x) - 1 := by
  let ev : H^{r}(E, ℂ) →L[ℂ] ℂ := (evalZeroAtInftyCLM x).comp (toZeroAtInftyCLM hr)
  have hev : toZeroAtInftyCLM hr (besselExpSubOne hr h) x = ev (besselExpSubOne hr h) := rfl
  rw [hev, besselExpSubOne, ev.map_tsum (summable_besselExpSubOne_term hr h)]
  set z : ℂ := Complex.I * toZeroAtInftyCLM hr h x
  have hterm (n : ℕ) :
      ev (((Nat.factorial (n + 1) : ℂ)⁻¹ * Complex.I ^ (n + 1)) • besselPowSucc hr h n) =
        z ^ (n + 1) / (Nat.factorial (n + 1) : ℂ) := by
    rw [map_smul]
    simp only [ev, ContinuousLinearMap.comp_apply, evalZeroAtInftyCLM_apply,
      toZeroAtInftyCLM_besselPowSucc_apply, smul_eq_mul, z, div_eq_inv_mul, mul_pow]
    ring
  simp_rw [hterm]
  have hexp : Complex.exp z = ∑' k : ℕ, z ^ k / (Nat.factorial k : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hsum : Summable (fun k : ℕ ↦ z ^ k / (Nat.factorial k : ℂ)) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖z‖) fun k ↦ ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
  rw [hexp, hsum.tsum_eq_zero_add]
  simp

/-- Exact algebraic difference identity for `besselExpSubOne`. -/
theorem besselExpSubOne_sub {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) (h₁ h₂ : H^{r}(E, ℂ)) :
    besselExpSubOne hr h₁ - besselExpSubOne hr h₂ =
      besselMul hr (besselExpSubOne hr h₂) (besselExpSubOne hr (h₁ - h₂)) +
        besselExpSubOne hr (h₁ - h₂) := by
  refine toZeroAtInftyCLM_injective hr (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
  simp only [map_sub, map_add, FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
    toZeroAtInftyCLM_besselExpSubOne_apply, toZeroAtInftyCLM_besselMul_apply]
  have hadd : Complex.exp (Complex.I * toZeroAtInftyCLM hr h₁ x) =
      Complex.exp (Complex.I * toZeroAtInftyCLM hr h₂ x) *
        Complex.exp (Complex.I * (toZeroAtInftyCLM hr h₁ x - toZeroAtInftyCLM hr h₂ x)) := by
    rw [← Complex.exp_add]
    congr 1; ring
  rw [hadd]; ring

/-- Doubling identity for `besselExpSubOne`. -/
theorem besselExpSubOne_two_smul {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) (u : H^{r}(E, ℂ)) :
    besselExpSubOne hr ((2 : ℂ) • u) =
      besselMul hr (besselExpSubOne hr u) (besselExpSubOne hr u) +
        (2 : ℂ) • besselExpSubOne hr u := by
  refine toZeroAtInftyCLM_injective hr (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
  simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    toZeroAtInftyCLM_besselExpSubOne_apply, toZeroAtInftyCLM_besselMul_apply, smul_eq_mul]
  have h2 : Complex.exp (Complex.I * ((2 : ℂ) * toZeroAtInftyCLM hr u x)) =
      Complex.exp (Complex.I * toZeroAtInftyCLM hr u x) *
        Complex.exp (Complex.I * toZeroAtInftyCLM hr u x) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h2]; ring

/-- Pointwise `C₀` bound `‖e^{i h} - 1‖_{C₀} ≤ 2` for real-valued `h`. -/
theorem norm_toZeroAtInftyCLM_besselExpSubOne_le_two {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    {h : H^{r}(E, ℂ)} (hreal : ∀ x, (toZeroAtInftyCLM hr h x).im = 0) :
    ‖toZeroAtInftyCLM hr (besselExpSubOne hr h)‖ ≤ 2 := by
  refine norm_zeroAtInfty_le zero_le_two fun x ↦ ?_
  rw [toZeroAtInftyCLM_besselExpSubOne_apply]
  have hx : toZeroAtInftyCLM hr h x = ((toZeroAtInftyCLM hr h x).re : ℂ) :=
    Complex.ext rfl (by simp [hreal x])
  rw [hx]
  calc ‖Complex.exp (Complex.I * ((toZeroAtInftyCLM hr h x).re : ℂ)) - 1‖
      ≤ ‖Complex.exp (Complex.I * ((toZeroAtInftyCLM hr h x).re : ℂ))‖ + ‖(1 : ℂ)‖ :=
        norm_sub_le _ _
    _ = 2 := by rw [Complex.norm_exp_I_mul_ofReal, norm_one]; norm_num

/-- Pointwise `C₀` bound `‖e^{i h} - 1‖_{C₀} ≤ ‖h‖_{C₀}` for real-valued `h`. -/
theorem norm_toZeroAtInftyCLM_besselExpSubOne_le {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    {h : H^{r}(E, ℂ)} (hreal : ∀ x, (toZeroAtInftyCLM hr h x).im = 0) :
    ‖toZeroAtInftyCLM hr (besselExpSubOne hr h)‖ ≤ ‖toZeroAtInftyCLM hr h‖ := by
  refine norm_zeroAtInfty_le (norm_nonneg _) fun x ↦ ?_
  rw [toZeroAtInftyCLM_besselExpSubOne_apply]
  have hx : toZeroAtInftyCLM hr h x = ((toZeroAtInftyCLM hr h x).re : ℂ) :=
    Complex.ext rfl (by simp [hreal x])
  rw [hx, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  calc 2 * |Real.sin ((toZeroAtInftyCLM hr h x).re / 2)|
      ≤ 2 * |(toZeroAtInftyCLM hr h x).re / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
    _ = |(toZeroAtInftyCLM hr h x).re| := by
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring
    _ ≤ ‖toZeroAtInftyCLM hr h x‖ := Complex.abs_re_le_norm _
    _ ≤ ‖toZeroAtInftyCLM hr h‖ := norm_zeroAtInfty_apply_le _ x

/-- **Tame polynomial-in-`‖h‖_{C₀}` bound for `e^{i h} - 1`** on real-valued `h ∈ H^r(E, ℂ)`:
`‖e^{i h} - 1‖_{H^r} ≤ C (1 + ‖h‖_{C₀})^p ‖h‖_{H^r}`. -/
theorem exists_norm_besselExpSubOne_le {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ (h : H^{r}(E, ℂ)),
      (∀ x, (toZeroAtInftyCLM hr h x).im = 0) →
        ‖besselExpSubOne hr h‖ ≤ C * (1 + ‖toZeroAtInftyCLM hr h‖) ^ p * ‖h‖ := by
  obtain ⟨C₀, _, hC₀⟩ :=
    PaperLib.Analysis.Pseudodifferential.exists_norm_besselMul_le_tame (E := E) hr
  obtain ⟨C₁, _, hpow⟩ := exists_norm_besselPowSucc_le (E := E) hr
  set C_t : ℝ := max 1 (max C₀ C₁)
  have hCt1 : 1 ≤ C_t := le_max_left _ _
  have hmul : ∀ a b : H^{r}(E, ℂ),
      ‖besselMul hr a b‖ ≤ C_t * (‖toZeroAtInftyCLM hr a‖ * ‖b‖ + ‖toZeroAtInftyCLM hr b‖ * ‖a‖) :=
    fun a b ↦ (hC₀ a b).trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₀ C₁).trans (le_max_right 1 _)) (by positivity))
  have hpow' : ∀ (u : H^{r}(E, ℂ)) (n : ℕ),
      ‖besselPowSucc hr u n‖ ≤ (2 * C_t * max 1 ‖toZeroAtInftyCLM hr u‖) ^ n * ‖u‖ := fun u n ↦
    (hpow u n).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((le_max_right C₀ C₁).trans (le_max_right 1 _)) zero_le_two)
        (by positivity)) n) (norm_nonneg u))
  have hsmall : ∀ u : H^{r}(E, ℂ), ‖toZeroAtInftyCLM hr u‖ ≤ 1 →
      ‖besselExpSubOne hr u‖ ≤ Real.exp (2 * C_t) * ‖u‖ := fun u hu1 ↦ by
    have hsum_bd : Summable (fun n : ℕ ↦ (2 * C_t) ^ n / (Nat.factorial n : ℝ) * ‖u‖) :=
      (Real.summable_pow_div_factorial (2 * C_t)).mul_right ‖u‖
    have hterm_bd (n : ℕ) :
        ‖((Nat.factorial (n + 1) : ℂ)⁻¹ * Complex.I ^ (n + 1)) • besselPowSucc hr u n‖ ≤
          (2 * C_t) ^ n / (Nat.factorial n : ℝ) * ‖u‖ := by
      rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_I, one_pow,
        mul_one]
      have hfac : ((Nat.factorial (n + 1) : ℝ))⁻¹ ≤ ((Nat.factorial n : ℝ))⁻¹ :=
        inv_anti₀ (by exact_mod_cast Nat.factorial_pos n)
          (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
      have hm1 : max 1 ‖toZeroAtInftyCLM hr u‖ = 1 := max_eq_left hu1
      have hpu := hpow' u n
      rw [hm1, mul_one] at hpu
      calc ((Nat.factorial (n + 1) : ℝ))⁻¹ * ‖besselPowSucc hr u n‖
          ≤ ((Nat.factorial n : ℝ))⁻¹ * ((2 * C_t) ^ n * ‖u‖) :=
            mul_le_mul hfac hpu (norm_nonneg _) (by positivity)
        _ = (2 * C_t) ^ n / (Nat.factorial n : ℝ) * ‖u‖ := by ring
    have hsum_norm : Summable (fun n : ℕ ↦
        ‖((Nat.factorial (n + 1) : ℂ)⁻¹ * Complex.I ^ (n + 1)) • besselPowSucc hr u n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hsum_bd
    have hle : ‖besselExpSubOne hr u‖ ≤
        ∑' n : ℕ, (2 * C_t) ^ n / (Nat.factorial n : ℝ) * ‖u‖ :=
      (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm_bd hsum_bd)
    refine hle.trans_eq ?_
    rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  set p : ℕ := Nat.clog 2 (Nat.ceil (4 * C_t + 2))
  have hp_le : 4 * C_t + 2 ≤ (2 : ℝ) ^ p := by
    have h1 : 4 * C_t + 2 ≤ (Nat.ceil (4 * C_t + 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 * C_t + 2) : ℝ) ≤ (2 : ℝ) ^ p := by
      exact_mod_cast Nat.le_pow_clog one_lt_two (Nat.ceil (4 * C_t + 2))
    exact h1.trans h2
  refine ⟨Real.exp (2 * C_t) * (2 : ℝ) ^ p, p, by positivity, fun h hreal ↦ ?_⟩
  set m : ℕ := Nat.ceil ‖toZeroAtInftyCLM hr h‖
  set n : ℕ := Nat.clog 2 m
  have h2n_ge : ‖toZeroAtInftyCLM hr h‖ ≤ (2 : ℝ) ^ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two m)
  have h2n_le : (2 : ℝ) ^ n ≤ 2 * (1 + ‖toZeroAtInftyCLM hr h‖) := by
    by_cases hm : m ≤ 1
    · have hn0 : n = 0 := Nat.clog_of_right_le_one hm 2
      rw [hn0, pow_zero]
      linarith [norm_nonneg (toZeroAtInftyCLM hr h)]
    · push Not at hm
      have hn_pos : 0 < n := Nat.clog_pos one_lt_two hm
      have hpred : (2 : ℝ) ^ (n - 1) < (m : ℝ) := by
        exact_mod_cast Nat.pow_pred_clog_lt_self 2 hm
      have hm_lt : (m : ℝ) < ‖toZeroAtInftyCLM hr h‖ + 1 := Nat.ceil_lt_add_one (norm_nonneg _)
      have hpow_eq : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ']
      linarith
  set u : H^{r}(E, ℂ) := ((2 : ℂ) ^ n)⁻¹ • h
  have hu_c0 : ‖toZeroAtInftyCLM hr u‖ ≤ 1 := by
    rw [show toZeroAtInftyCLM hr u = ((2 : ℂ) ^ n)⁻¹ • toZeroAtInftyCLM hr h from map_smul _ _ _,
      norm_smul, norm_inv, norm_pow, Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left h2n_ge (by positivity)).trans_eq
      (inv_mul_cancel₀ (by positivity))
  have hu_real : ∀ (k : ℕ) (x : E), (toZeroAtInftyCLM hr (((2 : ℂ) ^ k) • u) x).im = 0 := by
    intro k x
    have hsmul : ((2 : ℂ) ^ k) • u = ((((2 : ℝ) ^ k * ((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ)) • h := by
      simp only [u, smul_smul]; push_cast; rfl
    rw [hsmul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, hreal x, mul_zero, zero_mul, add_zero]
  have hstep : ∀ k : ℕ, ‖besselExpSubOne hr (((2 : ℂ) ^ k) • u)‖ ≤
      (4 * C_t + 2) ^ k * ‖besselExpSubOne hr u‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2k : ((2 : ℂ) ^ (k + 1)) • u = (2 : ℂ) • (((2 : ℂ) ^ k) • u) := by
        rw [pow_succ', mul_smul]
      rw [h2k, besselExpSubOne_two_smul]
      set z := besselExpSubOne hr (((2 : ℂ) ^ k) • u)
      have hz2 : ‖toZeroAtInftyCLM hr z‖ ≤ 2 :=
        norm_toZeroAtInftyCLM_besselExpSubOne_le_two hr (hu_real k)
      calc ‖besselMul hr z z + (2 : ℂ) • z‖
          ≤ ‖besselMul hr z z‖ + ‖(2 : ℂ) • z‖ := norm_add_le _ _
        _ ≤ C_t * (‖toZeroAtInftyCLM hr z‖ * ‖z‖ + ‖toZeroAtInftyCLM hr z‖ * ‖z‖) + 2 * ‖z‖ := by
            rw [norm_smul, Complex.norm_ofNat]
            exact add_le_add (hmul z z) le_rfl
        _ ≤ C_t * (2 * ‖z‖ + 2 * ‖z‖) + 2 * ‖z‖ := by
            have h1 := mul_le_mul_of_nonneg_right hz2 (norm_nonneg z)
            exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add h1 h1) (by positivity)) le_rfl
        _ = (4 * C_t + 2) * ‖z‖ := by ring
        _ ≤ (4 * C_t + 2) * ((4 * C_t + 2) ^ k * ‖besselExpSubOne hr u‖) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (4 * C_t + 2) ^ (k + 1) * ‖besselExpSubOne hr u‖ := by rw [pow_succ']; ring
  have hback : ((2 : ℂ) ^ n) • u = h := by
    have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    simp only [u, smul_smul, mul_inv_cancel₀ h2ne, one_smul]
  have hu_norm : ‖u‖ ≤ ‖h‖ := by
    have hu_eq : ‖u‖ = ((2 : ℝ) ^ n)⁻¹ * ‖h‖ := by
      simp only [u, norm_smul, norm_inv, norm_pow, Complex.norm_ofNat]
    rw [hu_eq]
    have hinv1 : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    exact (mul_le_mul_of_nonneg_right hinv1 (norm_nonneg h)).trans_eq (one_mul _)
  calc ‖besselExpSubOne hr h‖
      = ‖besselExpSubOne hr (((2 : ℂ) ^ n) • u)‖ := by rw [hback]
    _ ≤ (4 * C_t + 2) ^ n * ‖besselExpSubOne hr u‖ := hstep n
    _ ≤ ((2 : ℝ) ^ p) ^ n * (Real.exp (2 * C_t) * ‖h‖) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hp_le n)
          ((hsmall u hu_c0).trans (mul_le_mul_of_nonneg_left hu_norm (by positivity)))
          (norm_nonneg _) (by positivity)
    _ = Real.exp (2 * C_t) * ((2 : ℝ) ^ n) ^ p * ‖h‖ := by
        rw [← pow_mul, mul_comm p n, pow_mul]; ring
    _ ≤ Real.exp (2 * C_t) * (2 * (1 + ‖toZeroAtInftyCLM hr h‖)) ^ p * ‖h‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2n_le p) (by positivity))
          (norm_nonneg _)
    _ = Real.exp (2 * C_t) * (2 : ℝ) ^ p * (1 + ‖toZeroAtInftyCLM hr h‖) ^ p * ‖h‖ := by
        rw [mul_pow]; ring

/-- **Tame Lipschitz difference bound for `e^{i h} - 1`** on real-valued `h₁, h₂ ∈ H^r(E, ℂ)`. -/
theorem exists_norm_besselExpSubOne_sub_le {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ (h₁ h₂ : H^{r}(E, ℂ)),
      (∀ x, (toZeroAtInftyCLM hr h₁ x).im = 0) → (∀ x, (toZeroAtInftyCLM hr h₂ x).im = 0) →
        ‖besselExpSubOne hr h₁ - besselExpSubOne hr h₂‖ ≤
          C * ((1 + ‖toZeroAtInftyCLM hr (h₁ - h₂)‖) ^ p * ‖h₁ - h₂‖ +
            (1 + ‖toZeroAtInftyCLM hr h₂‖) ^ p * ‖h₂‖ * ‖toZeroAtInftyCLM hr (h₁ - h₂)‖) := by
  obtain ⟨C_m, hCm0, hCm⟩ :=
    PaperLib.Analysis.Pseudodifferential.exists_norm_besselMul_le_tame (E := E) hr
  obtain ⟨C_e, p, hCe0, hCe⟩ := exists_norm_besselExpSubOne_le (E := E) hr
  refine ⟨(2 * C_m + 1) * C_e, p, by positivity, fun h₁ h₂ hr1 hr2 ↦ ?_⟩
  have hr12 : ∀ x, (toZeroAtInftyCLM hr (h₁ - h₂) x).im = 0 := fun x ↦ by
    simp [hr1 x, hr2 x]
  rw [besselExpSubOne_sub]
  have hz2 : ‖toZeroAtInftyCLM hr (besselExpSubOne hr h₂)‖ ≤ 2 :=
    norm_toZeroAtInftyCLM_besselExpSubOne_le_two hr hr2
  have hz12 : ‖toZeroAtInftyCLM hr (besselExpSubOne hr (h₁ - h₂))‖ ≤
      ‖toZeroAtInftyCLM hr (h₁ - h₂)‖ :=
    norm_toZeroAtInftyCLM_besselExpSubOne_le hr hr12
  have he12 := hCe (h₁ - h₂) hr12
  have he2 := hCe h₂ hr2
  calc ‖besselMul hr (besselExpSubOne hr h₂) (besselExpSubOne hr (h₁ - h₂)) +
          besselExpSubOne hr (h₁ - h₂)‖
      ≤ ‖besselMul hr (besselExpSubOne hr h₂) (besselExpSubOne hr (h₁ - h₂))‖ +
          ‖besselExpSubOne hr (h₁ - h₂)‖ := norm_add_le _ _
    _ ≤ C_m * (‖toZeroAtInftyCLM hr (besselExpSubOne hr h₂)‖ * ‖besselExpSubOne hr (h₁ - h₂)‖ +
          ‖toZeroAtInftyCLM hr (besselExpSubOne hr (h₁ - h₂))‖ * ‖besselExpSubOne hr h₂‖) +
          ‖besselExpSubOne hr (h₁ - h₂)‖ := add_le_add (hCm _ _) le_rfl
    _ ≤ C_m * (2 * ‖besselExpSubOne hr (h₁ - h₂)‖ +
          ‖toZeroAtInftyCLM hr (h₁ - h₂)‖ * ‖besselExpSubOne hr h₂‖) +
          ‖besselExpSubOne hr (h₁ - h₂)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hz2 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hz12 (norm_nonneg _))) hCm0) le_rfl
    _ = (2 * C_m + 1) * ‖besselExpSubOne hr (h₁ - h₂)‖ +
          C_m * ‖besselExpSubOne hr h₂‖ * ‖toZeroAtInftyCLM hr (h₁ - h₂)‖ := by ring
    _ ≤ (2 * C_m + 1) * (C_e * (1 + ‖toZeroAtInftyCLM hr (h₁ - h₂)‖) ^ p * ‖h₁ - h₂‖) +
          (2 * C_m + 1) * (C_e * (1 + ‖toZeroAtInftyCLM hr h₂‖) ^ p * ‖h₂‖) *
            ‖toZeroAtInftyCLM hr (h₁ - h₂)‖ := by
        have hCm_le : C_m ≤ 2 * C_m + 1 := by linarith
        refine add_le_add (mul_le_mul_of_nonneg_left he12 (by positivity)) ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hCm_le he2 (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = (2 * C_m + 1) * C_e * ((1 + ‖toZeroAtInftyCLM hr (h₁ - h₂)‖) ^ p * ‖h₁ - h₂‖ +
          (1 + ‖toZeroAtInftyCLM hr h₂‖) ^ p * ‖h₂‖ * ‖toZeroAtInftyCLM hr (h₁ - h₂)‖) := by ring

end BesselRealExp

section BesselCompSchwartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Real Euclidean coordinate space `ℝ^{M × 2}` underlying the complex state space `Fin M → ℂ`. -/
abbrev kmStateSpace (M : ℕ) : Type := EuclideanSpace ℝ (Fin M × Fin 2)

/-- Continuous `ℝ`-linear equivalence identifying `Fin M → ℂ` with `kmStateSpace M`
by separating real and imaginary parts. -/
@[expose] def kmStateEquiv (M : ℕ) : (Fin M → ℂ) ≃L[ℝ] kmStateSpace M :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w ↦ WithLp.toLp 2 fun p : Fin M × Fin 2 ↦
        if p.2 = 0 then (w p.1).re else (w p.1).im
      invFun := fun v α ↦ ⟨v (α, 0), v (α, 1)⟩
      map_add' := fun w₁ w₂ ↦ by
        ext ⟨α, i⟩; fin_cases i <;> simp
      map_smul' := fun c w ↦ by
        ext ⟨α, i⟩; fin_cases i <;> simp
      left_inv := fun w ↦ by
        ext α; apply Complex.ext <;> simp
      right_inv := fun v ↦ by
        ext ⟨α, i⟩; fin_cases i <;> simp }

/-- Coordinate formula for `kmStateEquiv`. -/
@[simp]
theorem kmStateEquiv_apply (M : ℕ) (w : Fin M → ℂ) (α : Fin M) (i : Fin 2) :
    kmStateEquiv M w (α, i) = if i = 0 then (w α).re else (w α).im := rfl

/-- Inverse coordinate formula for `kmStateEquiv`. -/
@[simp]
theorem kmStateEquiv_symm_apply (M : ℕ) (v : kmStateSpace M) (α : Fin M) :
    (kmStateEquiv M).symm v α = ⟨v (α, 0), v (α, 1)⟩ := rfl

/-- Real inner product formula in `kmStateSpace M`. -/
theorem inner_kmStateEquiv {M : ℕ} (ξ : kmStateSpace M) (w : Fin M → ℂ) :
    ⟪ξ, kmStateEquiv M w⟫ =
      ∑ α : Fin M, (ξ (α, 0) * (w α).re + ξ (α, 1) * (w α).im) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [kmStateEquiv_apply, ↓reduceIte, h10, RCLike.inner_apply, conj_trivial]
  ring

/-- Real linear combination `x ↦ 2 π ⟪ξ, U(x)⟫` in `H^r(E, ℂ)`. -/
def kmLinComb {M : ℕ} {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (U : Fin M → H^{r}(E, ℂ)) (ξ : kmStateSpace M) : H^{r}(E, ℂ) :=
  (∑ α : Fin M, ((2 * Real.pi * ξ (α, 0) : ℝ) : ℂ) • besselRe hr (U α)) +
    (∑ α : Fin M, ((2 * Real.pi * ξ (α, 1) : ℝ) : ℂ) • besselIm hr (U α))

/-- Pointwise evaluation of `kmLinComb`. -/
@[simp]
theorem toZeroAtInftyCLM_kmLinComb_apply {M : ℕ} {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (U : Fin M → H^{r}(E, ℂ)) (ξ : kmStateSpace M) (x : E) :
    toZeroAtInftyCLM hr (kmLinComb hr U ξ) x =
      ((2 * Real.pi * ⟪ξ, kmStateEquiv M (fun α ↦ toZeroAtInftyCLM hr (U α) x)⟫ : ℝ) : ℂ) := by
  let ev : H^{r}(E, ℂ) →L[ℂ] ℂ := (evalZeroAtInftyCLM x).comp (toZeroAtInftyCLM hr)
  change ev (kmLinComb hr U ξ) = _
  rw [kmLinComb, map_add, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, ev, ContinuousLinearMap.comp_apply, evalZeroAtInftyCLM_apply,
    toZeroAtInftyCLM_besselRe_apply, toZeroAtInftyCLM_besselIm_apply]
  rw [inner_kmStateEquiv, Complex.ofReal_mul, Complex.ofReal_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  push_cast; ring

/-- `kmLinComb` is real-valued pointwise. -/
theorem im_toZeroAtInftyCLM_kmLinComb {M : ℕ} {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (U : Fin M → H^{r}(E, ℂ)) (ξ : kmStateSpace M) (x : E) :
    (toZeroAtInftyCLM hr (kmLinComb hr U ξ) x).im = 0 := by
  rw [toZeroAtInftyCLM_kmLinComb_apply, Complex.ofReal_im]

/-- `kmLinComb` is subtractive in `U`. -/
theorem kmLinComb_sub_left {M : ℕ} {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (U V : Fin M → H^{r}(E, ℂ)) (ξ : kmStateSpace M) :
    kmLinComb hr U ξ - kmLinComb hr V ξ = kmLinComb hr (U - V) ξ := by
  refine toZeroAtInftyCLM_injective hr (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
  simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, toZeroAtInftyCLM_kmLinComb_apply]
  have hsub : (fun α ↦ toZeroAtInftyCLM hr (U α) x - toZeroAtInftyCLM hr (V α) x) =
      (fun α ↦ toZeroAtInftyCLM hr (U α) x) - (fun α ↦ toZeroAtInftyCLM hr (V α) x) := rfl
  rw [hsub, map_sub, inner_sub_right, mul_sub, Complex.ofReal_sub]

/-- `kmLinComb` is subtractive in `ξ`. -/
theorem kmLinComb_sub_right {M : ℕ} {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (U : Fin M → H^{r}(E, ℂ)) (ξ₁ ξ₂ : kmStateSpace M) :
    kmLinComb hr U ξ₁ - kmLinComb hr U ξ₂ = kmLinComb hr U (ξ₁ - ξ₂) := by
  refine toZeroAtInftyCLM_injective hr (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
  simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, toZeroAtInftyCLM_kmLinComb_apply,
    inner_sub_left, mul_sub, Complex.ofReal_sub]

/-- `H^r` norm bound for `kmLinComb`. -/
theorem norm_kmLinComb_le {M : ℕ} {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (U : Fin M → H^{r}(E, ℂ)) (ξ : kmStateSpace M) :
    ‖kmLinComb hr U ξ‖ ≤ 4 * Real.pi * ‖ξ‖ * ∑ α : Fin M, ‖U α‖ := by
  have hterm0 (α : Fin M) : ‖((2 * Real.pi * ξ (α, 0) : ℝ) : ℂ) • besselRe hr (U α)‖ ≤
      2 * Real.pi * ‖ξ‖ * ‖U α‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hξ0 : |ξ (α, 0)| ≤ ‖ξ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ (α, 0)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hξ0 (by positivity)) (norm_besselRe_le hr _)
      (norm_nonneg _) (by positivity)
  have hterm1 (α : Fin M) : ‖((2 * Real.pi * ξ (α, 1) : ℝ) : ℂ) • besselIm hr (U α)‖ ≤
      2 * Real.pi * ‖ξ‖ * ‖U α‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hξ1 : |ξ (α, 1)| ≤ ‖ξ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ (α, 1)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hξ1 (by positivity)) (norm_besselIm_le hr _)
      (norm_nonneg _) (by positivity)
  rw [kmLinComb]
  calc ‖(∑ α, ((2 * Real.pi * ξ (α, 0) : ℝ) : ℂ) • besselRe hr (U α)) +
          (∑ α, ((2 * Real.pi * ξ (α, 1) : ℝ) : ℂ) • besselIm hr (U α))‖
      ≤ ‖∑ α, ((2 * Real.pi * ξ (α, 0) : ℝ) : ℂ) • besselRe hr (U α)‖ +
          ‖∑ α, ((2 * Real.pi * ξ (α, 1) : ℝ) : ℂ) • besselIm hr (U α)‖ := norm_add_le _ _
    _ ≤ (∑ α, ‖((2 * Real.pi * ξ (α, 0) : ℝ) : ℂ) • besselRe hr (U α)‖) +
          (∑ α, ‖((2 * Real.pi * ξ (α, 1) : ℝ) : ℂ) • besselIm hr (U α)‖) :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ (∑ α, 2 * Real.pi * ‖ξ‖ * ‖U α‖) + (∑ α, 2 * Real.pi * ‖ξ‖ * ‖U α‖) :=
        add_le_add (Finset.sum_le_sum fun α _ ↦ hterm0 α) (Finset.sum_le_sum fun α _ ↦ hterm1 α)
    _ = 4 * Real.pi * ‖ξ‖ * ∑ α, ‖U α‖ := by rw [← Finset.mul_sum]; ring

/-- `C₀` norm bound for `kmLinComb`. -/
theorem norm_toZeroAtInftyCLM_kmLinComb_le {M : ℕ} {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (U : Fin M → H^{r}(E, ℂ)) (ξ : kmStateSpace M) :
    ‖toZeroAtInftyCLM hr (kmLinComb hr U ξ)‖ ≤
      4 * Real.pi * ‖ξ‖ * ∑ α : Fin M, ‖toZeroAtInftyCLM hr (U α)‖ := by
  refine norm_zeroAtInfty_le (by positivity) fun x ↦ ?_
  rw [toZeroAtInftyCLM_kmLinComb_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), inner_kmStateEquiv]
  have hsum : |∑ α : Fin M, (ξ (α, 0) * (toZeroAtInftyCLM hr (U α) x).re +
      ξ (α, 1) * (toZeroAtInftyCLM hr (U α) x).im)| ≤
      2 * ‖ξ‖ * ∑ α : Fin M, ‖toZeroAtInftyCLM hr (U α)‖ := by
    calc |∑ α : Fin M, (ξ (α, 0) * (toZeroAtInftyCLM hr (U α) x).re +
            ξ (α, 1) * (toZeroAtInftyCLM hr (U α) x).im)|
        ≤ ∑ α : Fin M, |ξ (α, 0) * (toZeroAtInftyCLM hr (U α) x).re +
            ξ (α, 1) * (toZeroAtInftyCLM hr (U α) x).im| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ α : Fin M, 2 * ‖ξ‖ * ‖toZeroAtInftyCLM hr (U α)‖ := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          have h0 : |ξ (α, 0)| ≤ ‖ξ‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ (α, 0)
          have h1 : |ξ (α, 1)| ≤ ‖ξ‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ (α, 1)
          have hre : |(toZeroAtInftyCLM hr (U α) x).re| ≤ ‖toZeroAtInftyCLM hr (U α)‖ :=
            (Complex.abs_re_le_norm _).trans (norm_zeroAtInfty_apply_le _ x)
          have him : |(toZeroAtInftyCLM hr (U α) x).im| ≤ ‖toZeroAtInftyCLM hr (U α)‖ :=
            (Complex.abs_im_le_norm _).trans (norm_zeroAtInfty_apply_le _ x)
          calc |ξ (α, 0) * (toZeroAtInftyCLM hr (U α) x).re +
                  ξ (α, 1) * (toZeroAtInftyCLM hr (U α) x).im|
              ≤ |ξ (α, 0) * (toZeroAtInftyCLM hr (U α) x).re| +
                  |ξ (α, 1) * (toZeroAtInftyCLM hr (U α) x).im| := abs_add_le _ _
            _ = |ξ (α, 0)| * |(toZeroAtInftyCLM hr (U α) x).re| +
                  |ξ (α, 1)| * |(toZeroAtInftyCLM hr (U α) x).im| := by rw [abs_mul, abs_mul]
            _ ≤ ‖ξ‖ * ‖toZeroAtInftyCLM hr (U α)‖ + ‖ξ‖ * ‖toZeroAtInftyCLM hr (U α)‖ :=
                add_le_add (mul_le_mul h0 hre (abs_nonneg _) (norm_nonneg _))
                  (mul_le_mul h1 him (abs_nonneg _) (norm_nonneg _))
            _ = 2 * ‖ξ‖ * ‖toZeroAtInftyCLM hr (U α)‖ := by ring
      _ = 2 * ‖ξ‖ * ∑ α : Fin M, ‖toZeroAtInftyCLM hr (U α)‖ := (Finset.mul_sum _ _ _).symm
  calc 2 * Real.pi * |∑ α : Fin M, (ξ (α, 0) * (toZeroAtInftyCLM hr (U α) x).re +
          ξ (α, 1) * (toZeroAtInftyCLM hr (U α) x).im)|
      ≤ 2 * Real.pi * (2 * ‖ξ‖ * ∑ α : Fin M, ‖toZeroAtInftyCLM hr (U α)‖) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 * Real.pi * ‖ξ‖ * ∑ α : Fin M, ‖toZeroAtInftyCLM hr (U α)‖ := by ring

/-- Continuity of `ξ ↦ besselExpSubOne hr (kmLinComb hr U ξ)`. -/
private lemma continuous_besselExpSubOne_kmLinComb {M : ℕ} {r : ℝ}
    (hr : Module.finrank ℝ E < 2 * r) (U : Fin M → H^{r}(E, ℂ)) :
    Continuous (fun ξ : kmStateSpace M ↦ besselExpSubOne hr (kmLinComb hr U ξ)) := by
  obtain ⟨C, p, hC0, hC⟩ := exists_norm_besselExpSubOne_sub_le (E := E) hr
  rw [continuous_iff_continuousAt]
  intro ξ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set S_U : ℝ := ∑ α : Fin M, ‖U α‖
  set M_U : ℝ := ∑ α : Fin M, ‖toZeroAtInftyCLM hr (U α)‖
  set K : ℝ := C * ((1 + 4 * Real.pi * M_U) ^ p * (4 * Real.pi * S_U) +
    (1 + 4 * Real.pi * ‖ξ₀‖ * M_U) ^ p * (4 * Real.pi * ‖ξ₀‖ * S_U) * (4 * Real.pi * M_U))
  have hK0 : 0 ≤ K := by positivity
  refine ⟨min 1 (ε / (K + 1)), lt_min one_pos (div_pos hε (by positivity)), fun ξ hξ ↦ ?_⟩
  have hδ1 : ‖ξ - ξ₀‖ < 1 := by
    rw [← dist_eq_norm]; exact hξ.trans_le (min_le_left _ _)
  have hδ2 : ‖ξ - ξ₀‖ < ε / (K + 1) := by
    rw [← dist_eq_norm]; exact hξ.trans_le (min_le_right _ _)
  rw [dist_eq_norm]
  have hdiff := hC (kmLinComb hr U ξ) (kmLinComb hr U ξ₀)
    (im_toZeroAtInftyCLM_kmLinComb hr U ξ) (im_toZeroAtInftyCLM_kmLinComb hr U ξ₀)
  rw [kmLinComb_sub_right] at hdiff
  have h1 : ‖toZeroAtInftyCLM hr (kmLinComb hr U (ξ - ξ₀))‖ ≤ 4 * Real.pi * M_U := by
    calc ‖toZeroAtInftyCLM hr (kmLinComb hr U (ξ - ξ₀))‖
        ≤ 4 * Real.pi * ‖ξ - ξ₀‖ * M_U := norm_toZeroAtInftyCLM_kmLinComb_le hr U (ξ - ξ₀)
      _ ≤ 4 * Real.pi * 1 * M_U :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hδ1.le (by positivity)) (by positivity)
      _ = 4 * Real.pi * M_U := by ring
  have h2 : ‖kmLinComb hr U (ξ - ξ₀)‖ ≤ 4 * Real.pi * S_U * ‖ξ - ξ₀‖ :=
    (norm_kmLinComb_le hr U (ξ - ξ₀)).trans_eq (by ring)
  have h3 : ‖toZeroAtInftyCLM hr (kmLinComb hr U (ξ - ξ₀))‖ ≤ 4 * Real.pi * M_U * ‖ξ - ξ₀‖ :=
    (norm_toZeroAtInftyCLM_kmLinComb_le hr U (ξ - ξ₀)).trans_eq (by ring)
  have h4 : ‖toZeroAtInftyCLM hr (kmLinComb hr U ξ₀)‖ ≤ 4 * Real.pi * ‖ξ₀‖ * M_U :=
    norm_toZeroAtInftyCLM_kmLinComb_le hr U ξ₀
  have h5 : ‖kmLinComb hr U ξ₀‖ ≤ 4 * Real.pi * ‖ξ₀‖ * S_U :=
    norm_kmLinComb_le hr U ξ₀
  have hbd : ‖besselExpSubOne hr (kmLinComb hr U ξ) - besselExpSubOne hr (kmLinComb hr U ξ₀)‖ ≤
      K * ‖ξ - ξ₀‖ := by
    have hA : (1 + ‖toZeroAtInftyCLM hr (kmLinComb hr U (ξ - ξ₀))‖) ^ p *
          ‖kmLinComb hr U (ξ - ξ₀)‖ ≤
        (1 + 4 * Real.pi * M_U) ^ p * (4 * Real.pi * S_U) * ‖ξ - ξ₀‖ := by
      calc (1 + ‖toZeroAtInftyCLM hr (kmLinComb hr U (ξ - ξ₀))‖) ^ p *
              ‖kmLinComb hr U (ξ - ξ₀)‖
          ≤ (1 + 4 * Real.pi * M_U) ^ p * (4 * Real.pi * S_U * ‖ξ - ξ₀‖) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) p) h2
              (norm_nonneg _) (by positivity)
        _ = (1 + 4 * Real.pi * M_U) ^ p * (4 * Real.pi * S_U) * ‖ξ - ξ₀‖ := by ring
    have hB : (1 + ‖toZeroAtInftyCLM hr (kmLinComb hr U ξ₀)‖) ^ p * ‖kmLinComb hr U ξ₀‖ *
          ‖toZeroAtInftyCLM hr (kmLinComb hr U (ξ - ξ₀))‖ ≤
        (1 + 4 * Real.pi * ‖ξ₀‖ * M_U) ^ p * (4 * Real.pi * ‖ξ₀‖ * S_U) * (4 * Real.pi * M_U) *
          ‖ξ - ξ₀‖ := by
      calc (1 + ‖toZeroAtInftyCLM hr (kmLinComb hr U ξ₀)‖) ^ p * ‖kmLinComb hr U ξ₀‖ *
              ‖toZeroAtInftyCLM hr (kmLinComb hr U (ξ - ξ₀))‖
          ≤ ((1 + 4 * Real.pi * ‖ξ₀‖ * M_U) ^ p * (4 * Real.pi * ‖ξ₀‖ * S_U)) *
              (4 * Real.pi * M_U * ‖ξ - ξ₀‖) :=
            mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) p) h5
              (norm_nonneg _) (by positivity)) h3 (norm_nonneg _) (by positivity)
        _ = (1 + 4 * Real.pi * ‖ξ₀‖ * M_U) ^ p * (4 * Real.pi * ‖ξ₀‖ * S_U) *
              (4 * Real.pi * M_U) * ‖ξ - ξ₀‖ := by ring
    calc ‖besselExpSubOne hr (kmLinComb hr U ξ) - besselExpSubOne hr (kmLinComb hr U ξ₀)‖
        ≤ C * ((1 + ‖toZeroAtInftyCLM hr (kmLinComb hr U (ξ - ξ₀))‖) ^ p *
            ‖kmLinComb hr U (ξ - ξ₀)‖ +
          (1 + ‖toZeroAtInftyCLM hr (kmLinComb hr U ξ₀)‖) ^ p * ‖kmLinComb hr U ξ₀‖ *
            ‖toZeroAtInftyCLM hr (kmLinComb hr U (ξ - ξ₀))‖) := hdiff
      _ ≤ C * ((1 + 4 * Real.pi * M_U) ^ p * (4 * Real.pi * S_U) * ‖ξ - ξ₀‖ +
          (1 + 4 * Real.pi * ‖ξ₀‖ * M_U) ^ p * (4 * Real.pi * ‖ξ₀‖ * S_U) *
            (4 * Real.pi * M_U) * ‖ξ - ξ₀‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hA hB) hC0
      _ = K * ‖ξ - ξ₀‖ := by dsimp only [K]; ring
  calc ‖besselExpSubOne hr (kmLinComb hr U ξ) - besselExpSubOne hr (kmLinComb hr U ξ₀)‖
      ≤ K * ‖ξ - ξ₀‖ := hbd
    _ ≤ (K + 1) * ‖ξ - ξ₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hδ2 (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Integrability of `(1 + ‖ξ‖)^p * ‖ξ‖ * ‖f ξ‖` for any Schwartz function `f`. -/
private lemma integrable_schwartz_mul_norm_mul_one_add_pow {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (f : 𝓢(V, ℂ)) (p : ℕ) :
    Integrable (fun ξ : V ↦ ‖f ξ‖ * ‖ξ‖ * (1 + ‖ξ‖) ^ p) volume := by
  have h1a : Integrable (fun ξ : V ↦ ‖ξ‖ * ‖f ξ‖) volume := by
    simpa [pow_one] using f.integrable_pow_mul volume 1
  have h1 : Integrable (fun ξ : V ↦ (2 : ℝ) ^ p * (‖ξ‖ * ‖f ξ‖ + ‖ξ‖ ^ (p + 1) * ‖f ξ‖)) volume :=
    (h1a.add (f.integrable_pow_mul volume (p + 1))).const_mul _
  refine h1.mono' (by fun_prop) (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow : (1 + ‖ξ‖) ^ p ≤ (2 : ℝ) ^ p * (1 + ‖ξ‖ ^ p) := by
    by_cases hξ : ‖ξ‖ ≤ 1
    · calc (1 + ‖ξ‖) ^ p ≤ (1 + 1 : ℝ) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
        _ = (2 : ℝ) ^ p * 1 := by norm_num
        _ ≤ (2 : ℝ) ^ p * (1 + ‖ξ‖ ^ p) :=
            mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (norm_nonneg ξ) p]) (by positivity)
    · push Not at hξ
      calc (1 + ‖ξ‖) ^ p ≤ (2 * ‖ξ‖) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
        _ = (2 : ℝ) ^ p * ‖ξ‖ ^ p := mul_pow 2 ‖ξ‖ p
        _ ≤ (2 : ℝ) ^ p * (1 + ‖ξ‖ ^ p) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc ‖f ξ‖ * ‖ξ‖ * (1 + ‖ξ‖) ^ p
      ≤ ‖f ξ‖ * ‖ξ‖ * ((2 : ℝ) ^ p * (1 + ‖ξ‖ ^ p)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (2 : ℝ) ^ p * (‖ξ‖ * ‖f ξ‖ + ‖ξ‖ ^ (p + 1) * ‖f ξ‖) := by rw [pow_succ']; ring

/-- Elementary submultiplicativity `(1 + a * b)^p ≤ (1 + a)^p * (1 + b)^p` for `0 ≤ a, b`. -/
private lemma one_add_mul_pow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    (1 + a * b) ^ p ≤ (1 + a) ^ p * (1 + b) ^ p := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) p

/-- **Fourier-integral nonlinear composition** `G ∘ U` on `H^r(E, ℂ)` (`dim E < 2 r`) for a
Schwartz nonlinearity `G : 𝓢(kmStateSpace M, ℂ)` (used with `G 0 = 0`). -/
def besselCompS {M : ℕ} {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (G : 𝓢(kmStateSpace M, ℂ)) (U : Fin M → H^{r}(E, ℂ)) : H^{r}(E, ℂ) :=
  ∫ ξ : kmStateSpace M,
    (𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ • besselExpSubOne hr (kmLinComb hr U ξ)

/-- Bochner integrability of the Fourier-integral integrand defining `besselCompS`. -/
theorem integrable_besselCompS {M : ℕ} {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (G : 𝓢(kmStateSpace M, ℂ)) (U : Fin M → H^{r}(E, ℂ)) :
    Integrable (fun ξ : kmStateSpace M ↦
      (𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ • besselExpSubOne hr (kmLinComb hr U ξ)) volume := by
  obtain ⟨C, p, hC0, hC⟩ := exists_norm_besselExpSubOne_le (E := E) hr
  set S_U : ℝ := ∑ α : Fin M, ‖U α‖
  set M_U : ℝ := ∑ α : Fin M, ‖toZeroAtInftyCLM hr (U α)‖
  set K : ℝ := C * (1 + 4 * Real.pi * M_U) ^ p * (4 * Real.pi * S_U)
  refine ((integrable_schwartz_mul_norm_mul_one_add_pow (𝓕 G : 𝓢(kmStateSpace M, ℂ)) p).const_mul
    K).mono' (((𝓕 G : 𝓢(kmStateSpace M, ℂ)).continuous.smul
      (continuous_besselExpSubOne_kmLinComb hr U)).aestronglyMeasurable) (.of_forall fun ξ ↦ ?_)
  rw [norm_smul]
  have h1 := hC (kmLinComb hr U ξ) (im_toZeroAtInftyCLM_kmLinComb hr U ξ)
  have h2 : ‖toZeroAtInftyCLM hr (kmLinComb hr U ξ)‖ ≤ 4 * Real.pi * M_U * ‖ξ‖ :=
    (norm_toZeroAtInftyCLM_kmLinComb_le hr U ξ).trans_eq (by ring)
  have h3 : ‖kmLinComb hr U ξ‖ ≤ 4 * Real.pi * ‖ξ‖ * S_U := norm_kmLinComb_le hr U ξ
  have hpow : (1 + ‖toZeroAtInftyCLM hr (kmLinComb hr U ξ)‖) ^ p ≤
      (1 + 4 * Real.pi * M_U) ^ p * (1 + ‖ξ‖) ^ p := by
    calc (1 + ‖toZeroAtInftyCLM hr (kmLinComb hr U ξ)‖) ^ p
        ≤ (1 + (4 * Real.pi * M_U) * ‖ξ‖) ^ p :=
          pow_le_pow_left₀ (by positivity) (by linarith) p
      _ ≤ (1 + 4 * Real.pi * M_U) ^ p * (1 + ‖ξ‖) ^ p :=
          one_add_mul_pow_le (by positivity) (norm_nonneg ξ) p
  calc ‖(𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ‖ * ‖besselExpSubOne hr (kmLinComb hr U ξ)‖
      ≤ ‖(𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ‖ *
          (C * (1 + ‖toZeroAtInftyCLM hr (kmLinComb hr U ξ)‖) ^ p * ‖kmLinComb hr U ξ‖) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ ‖(𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ‖ *
          (C * ((1 + 4 * Real.pi * M_U) ^ p * (1 + ‖ξ‖) ^ p) *
            (4 * Real.pi * ‖ξ‖ * S_U)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC0) h3
          (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = K * (‖(𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ‖ * ‖ξ‖ * (1 + ‖ξ‖) ^ p) := by dsimp only [K]; ring

/-- Pointwise evaluation of `besselCompS`: when `G 0 = 0`,
`toZeroAtInftyCLM hr (besselCompS hr G U) x = G (kmStateEquiv M (U x))`. -/
@[simp]
theorem toZeroAtInftyCLM_besselCompS_apply {M : ℕ} {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    {G : 𝓢(kmStateSpace M, ℂ)} (hG0 : G 0 = 0) (U : Fin M → H^{r}(E, ℂ)) (x : E) :
    toZeroAtInftyCLM hr (besselCompS hr G U) x =
      G (kmStateEquiv M fun α ↦ toZeroAtInftyCLM hr (U α) x) := by
  let ev : H^{r}(E, ℂ) →L[ℂ] ℂ := (evalZeroAtInftyCLM x).comp (toZeroAtInftyCLM hr)
  change ev (besselCompS hr G U) = _
  rw [besselCompS, ← ev.integral_comp_comm (integrable_besselCompS hr G U)]
  set w : kmStateSpace M := kmStateEquiv M fun α ↦ toZeroAtInftyCLM hr (U α) x
  have hfun : (fun ξ : kmStateSpace M ↦
      ev ((𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ • besselExpSubOne hr (kmLinComb hr U ξ))) =
      fun ξ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, w⟫) * Complex.I) •
          (𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ -
        (𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ := by
    ext ξ
    rw [map_smul]
    simp only [ev, ContinuousLinearMap.comp_apply, evalZeroAtInftyCLM_apply,
      toZeroAtInftyCLM_besselExpSubOne_apply, toZeroAtInftyCLM_kmLinComb_apply, smul_eq_mul, w]
    rw [mul_comm Complex.I]
    ring
  rw [hfun]
  have hint1 : Integrable (fun ξ : kmStateSpace M ↦
      Complex.exp (↑(2 * Real.pi * ⟪ξ, w⟫) * Complex.I) •
        (𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ) volume := by
    refine (𝓕 G : 𝓢(kmStateSpace M, ℂ)).integrable.norm.mono' (by fun_prop) (.of_forall fun ξ ↦ ?_)
    rw [norm_smul, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal, one_mul]
  rw [integral_sub hint1 (𝓕 G : 𝓢(kmStateSpace M, ℂ)).integrable]
  have hinv_w : (∫ ξ : kmStateSpace M,
      Complex.exp (↑(2 * Real.pi * ⟪ξ, w⟫) * Complex.I) •
        (𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ) = G w := by
    rw [← Real.fourierInv_eq', ← SchwartzMap.fourierInv_coe,
      FourierTransform.fourierInv_fourier_eq]
  have hinv_0 : (∫ ξ : kmStateSpace M, (𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ) = G 0 := by
    have h0 := Real.fourierInv_eq' (𝓕 G : 𝓢(kmStateSpace M, ℂ)) (0 : kmStateSpace M)
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul] at h0
    rw [← h0, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  rw [hinv_w, hinv_0, hG0, sub_zero]

/-- `besselCompS hr G 0 = 0` when `G 0 = 0`. -/
@[simp]
theorem besselCompS_zero {M : ℕ} {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    {G : 𝓢(kmStateSpace M, ℂ)} (hG0 : G 0 = 0) :
    besselCompS hr G (0 : Fin M → H^{r}(E, ℂ)) = 0 := by
  refine toZeroAtInftyCLM_injective hr (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
  rw [toZeroAtInftyCLM_besselCompS_apply hr hG0]
  have h0 : (fun α : Fin M ↦ toZeroAtInftyCLM hr ((0 : Fin M → H^{r}(E, ℂ)) α) x) = 0 := by
    ext α; simp
  rw [h0, map_zero, hG0, map_zero, FunLike.coe_zero, Pi.zero_apply]

/-- `besselCompS` commutes with Sobolev inclusions (`dim E < 2 r ≤ 2 s`). -/
theorem inclusion_besselCompS {M : ℕ} {r s : ℝ} (hr : Module.finrank ℝ E < 2 * r) (hrs : r ≤ s)
    {G : 𝓢(kmStateSpace M, ℂ)} (hG0 : G 0 = 0) (U : Fin M → H^{s}(E, ℂ)) :
    inclusion hrs (besselCompS (by linarith : Module.finrank ℝ E < 2 * s) G U) =
      besselCompS hr G (fun α ↦ inclusion hrs (U α)) := by
  refine toZeroAtInftyCLM_injective hr (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
  have hs : Module.finrank ℝ E < 2 * s := by linarith
  have hinc (v : H^{s}(E, ℂ)) :
      toZeroAtInftyCLM hr (inclusion hrs v) x = toZeroAtInftyCLM hs v x := by
    have heq : (toZeroAtInftyCLM hr (inclusion hrs v) : E → ℂ) = toZeroAtInftyCLM hs v := by
      refine (Continuous.ae_eq_iff_eq (volume : Measure E)
        (toZeroAtInftyCLM hr (inclusion hrs v)).continuous
        (toZeroAtInftyCLM hs v).continuous).mp ?_
      filter_upwards [ae_eq_toZeroAtInftyCLM hr (inclusion hrs v),
        ae_eq_toZeroAtInftyCLM hs v] with y h1 h2
      change toZeroAtInftyCLM hr (inclusion hrs v) y = toZeroAtInftyCLM hs v y
      rw [← h1, ← h2, inclusion_inclusion]
    exact congrFun heq x
  rw [hinc, toZeroAtInftyCLM_besselCompS_apply hs hG0, toZeroAtInftyCLM_besselCompS_apply hr hG0]
  congr 2; ext α; exact (hinc (U α)).symm

/-- **Tame Meyer–Moser composition bound** on `H^r(E, ℂ)` (`dim E < 2 r`):
`‖G ∘ U‖_{H^r} ≤ C (1 + ∑_α ‖U α‖_{C₀})^p · (∑_α ‖U α‖_{H^r})`. -/
theorem exists_norm_besselCompS_le {M : ℕ} {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (G : 𝓢(kmStateSpace M, ℂ)) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ U : Fin M → H^{r}(E, ℂ),
      ‖besselCompS hr G U‖ ≤
        C * (1 + ∑ α : Fin M, ‖toZeroAtInftyCLM hr (U α)‖) ^ p * ∑ α : Fin M, ‖U α‖ := by
  obtain ⟨C_e, p, hCe0, hCe⟩ := exists_norm_besselExpSubOne_le (E := E) hr
  set I_G : ℝ := ∫ ξ : kmStateSpace M,
    ‖(𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ‖ * ‖ξ‖ * (1 + ‖ξ‖) ^ p
  have hIG0 : 0 ≤ I_G := integral_nonneg fun _ ↦ by positivity
  set C : ℝ := C_e * (4 * Real.pi) ^ (p + 1) * I_G
  refine ⟨C, p, by positivity, fun U ↦ ?_⟩
  set S_U : ℝ := ∑ α : Fin M, ‖U α‖
  set M_U : ℝ := ∑ α : Fin M, ‖toZeroAtInftyCLM hr (U α)‖
  have hpi1 : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
  have h1M : (1 + 4 * Real.pi * M_U) ^ p ≤ (4 * Real.pi) ^ p * (1 + M_U) ^ p := by
    calc (1 + 4 * Real.pi * M_U) ^ p
        ≤ (4 * Real.pi * (1 + M_U)) ^ p :=
          pow_le_pow_left₀ (by positivity) (by nlinarith [show 0 ≤ M_U from by positivity]) p
      _ = (4 * Real.pi) ^ p * (1 + M_U) ^ p := mul_pow _ _ p
  have hK_int : Integrable (fun ξ : kmStateSpace M ↦
      (C_e * (4 * Real.pi) ^ (p + 1) * (1 + M_U) ^ p * S_U) *
        (‖(𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ‖ * ‖ξ‖ * (1 + ‖ξ‖) ^ p)) volume :=
    (integrable_schwartz_mul_norm_mul_one_add_pow (𝓕 G : 𝓢(kmStateSpace M, ℂ)) p).const_mul _
  calc ‖besselCompS hr G U‖
      ≤ ∫ ξ : kmStateSpace M,
          ‖(𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ • besselExpSubOne hr (kmLinComb hr U ξ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : kmStateSpace M,
          (C_e * (4 * Real.pi) ^ (p + 1) * (1 + M_U) ^ p * S_U) *
            (‖(𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ‖ * ‖ξ‖ * (1 + ‖ξ‖) ^ p) := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hK_int
          (.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [norm_smul]
        have h1 := hCe (kmLinComb hr U ξ) (im_toZeroAtInftyCLM_kmLinComb hr U ξ)
        have h2 : ‖toZeroAtInftyCLM hr (kmLinComb hr U ξ)‖ ≤ 4 * Real.pi * M_U * ‖ξ‖ :=
          (norm_toZeroAtInftyCLM_kmLinComb_le hr U ξ).trans_eq (by ring)
        have h3 : ‖kmLinComb hr U ξ‖ ≤ 4 * Real.pi * ‖ξ‖ * S_U := norm_kmLinComb_le hr U ξ
        have hpow : (1 + ‖toZeroAtInftyCLM hr (kmLinComb hr U ξ)‖) ^ p ≤
            (4 * Real.pi) ^ p * (1 + M_U) ^ p * (1 + ‖ξ‖) ^ p := by
          calc (1 + ‖toZeroAtInftyCLM hr (kmLinComb hr U ξ)‖) ^ p
              ≤ (1 + (4 * Real.pi * M_U) * ‖ξ‖) ^ p :=
                pow_le_pow_left₀ (by positivity) (by linarith) p
            _ ≤ (1 + 4 * Real.pi * M_U) ^ p * (1 + ‖ξ‖) ^ p :=
                one_add_mul_pow_le (by positivity) (norm_nonneg ξ) p
            _ ≤ (4 * Real.pi) ^ p * (1 + M_U) ^ p * (1 + ‖ξ‖) ^ p :=
                mul_le_mul_of_nonneg_right h1M (by positivity)
        calc ‖(𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ‖ * ‖besselExpSubOne hr (kmLinComb hr U ξ)‖
            ≤ ‖(𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ‖ *
                (C_e * (1 + ‖toZeroAtInftyCLM hr (kmLinComb hr U ξ)‖) ^ p *
                  ‖kmLinComb hr U ξ‖) :=
              mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
          _ ≤ ‖(𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ‖ *
                (C_e * ((4 * Real.pi) ^ p * (1 + M_U) ^ p * (1 + ‖ξ‖) ^ p) *
                  (4 * Real.pi * ‖ξ‖ * S_U)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hpow hCe0) h3
                (norm_nonneg _) (by positivity)) (norm_nonneg _)
          _ = (C_e * (4 * Real.pi) ^ (p + 1) * (1 + M_U) ^ p * S_U) *
                (‖(𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ‖ * ‖ξ‖ * (1 + ‖ξ‖) ^ p) := by
              rw [pow_succ']; ring
    _ = C * (1 + M_U) ^ p * S_U := by rw [integral_const_mul]; dsimp only [C, I_G]; ring

/-- **Tame `H^r` Lipschitz difference bound** for `besselCompS` (`dim E < 2 r`). -/
theorem exists_norm_besselCompS_sub_le {M : ℕ} {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (G : 𝓢(kmStateSpace M, ℂ)) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ U V : Fin M → H^{r}(E, ℂ),
      ‖besselCompS hr G U - besselCompS hr G V‖ ≤
        C * ((1 + ∑ α, ‖toZeroAtInftyCLM hr (U α - V α)‖) ^ p * (∑ α, ‖U α - V α‖) +
          (1 + ∑ α, ‖toZeroAtInftyCLM hr (V α)‖) ^ p * (∑ α, ‖V α‖) *
            (∑ α, ‖toZeroAtInftyCLM hr (U α - V α)‖)) := by
  obtain ⟨C_d, p, hCd0, hCd⟩ := exists_norm_besselExpSubOne_sub_le (E := E) hr
  set I_G : ℝ := ∫ ξ : kmStateSpace M,
    ‖(𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ‖ * ‖ξ‖ * (1 + ‖ξ‖) ^ (p + 1)
  have hIG0 : 0 ≤ I_G := integral_nonneg fun _ ↦ by positivity
  set C : ℝ := C_d * (4 * Real.pi) ^ (p + 2) * I_G
  refine ⟨C, p, by positivity, fun U V ↦ ?_⟩
  set S_D : ℝ := ∑ α : Fin M, ‖U α - V α‖
  set M_D : ℝ := ∑ α : Fin M, ‖toZeroAtInftyCLM hr (U α - V α)‖
  set S_V : ℝ := ∑ α : Fin M, ‖V α‖
  set M_V : ℝ := ∑ α : Fin M, ‖toZeroAtInftyCLM hr (V α)‖
  have hpi1 : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
  have hsub_int : besselCompS hr G U - besselCompS hr G V =
      ∫ ξ : kmStateSpace M, (𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ •
        (besselExpSubOne hr (kmLinComb hr U ξ) - besselExpSubOne hr (kmLinComb hr V ξ)) := by
    rw [besselCompS, besselCompS, ← integral_sub (integrable_besselCompS hr G U)
      (integrable_besselCompS hr G V)]
    refine integral_congr_ae (.of_forall fun ξ ↦ (smul_sub _ _ _).symm)
  rw [hsub_int]
  set K : ℝ := C_d * (4 * Real.pi) ^ (p + 2) *
    ((1 + M_D) ^ p * S_D + (1 + M_V) ^ p * S_V * M_D)
  have hK_int : Integrable (fun ξ : kmStateSpace M ↦
      K * (‖(𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ‖ * ‖ξ‖ * (1 + ‖ξ‖) ^ (p + 1))) volume :=
    (integrable_schwartz_mul_norm_mul_one_add_pow (𝓕 G : 𝓢(kmStateSpace M, ℂ)) (p + 1)).const_mul K
  have h1MD : (1 + 4 * Real.pi * M_D) ^ p ≤ (4 * Real.pi) ^ p * (1 + M_D) ^ p :=
    (pow_le_pow_left₀ (by positivity) (by nlinarith [show 0 ≤ M_D from by positivity]) p).trans_eq
      (mul_pow _ _ p)
  have h1MV : (1 + 4 * Real.pi * M_V) ^ p ≤ (4 * Real.pi) ^ p * (1 + M_V) ^ p :=
    (pow_le_pow_left₀ (by positivity) (by nlinarith [show 0 ≤ M_V from by positivity]) p).trans_eq
      (mul_pow _ _ p)
  calc ‖∫ ξ : kmStateSpace M, (𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ •
          (besselExpSubOne hr (kmLinComb hr U ξ) - besselExpSubOne hr (kmLinComb hr V ξ))‖
      ≤ ∫ ξ : kmStateSpace M, ‖(𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ •
          (besselExpSubOne hr (kmLinComb hr U ξ) - besselExpSubOne hr (kmLinComb hr V ξ))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : kmStateSpace M,
          K * (‖(𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ‖ * ‖ξ‖ * (1 + ‖ξ‖) ^ (p + 1)) := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hK_int
          (.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [norm_smul]
        have hdiff := hCd (kmLinComb hr U ξ) (kmLinComb hr V ξ)
          (im_toZeroAtInftyCLM_kmLinComb hr U ξ) (im_toZeroAtInftyCLM_kmLinComb hr V ξ)
        rw [kmLinComb_sub_left] at hdiff
        have hMD_ξ : ‖toZeroAtInftyCLM hr (kmLinComb hr (U - V) ξ)‖ ≤ 4 * Real.pi * ‖ξ‖ * M_D :=
          norm_toZeroAtInftyCLM_kmLinComb_le hr (U - V) ξ
        have hSD_ξ : ‖kmLinComb hr (U - V) ξ‖ ≤ 4 * Real.pi * ‖ξ‖ * S_D :=
          norm_kmLinComb_le hr (U - V) ξ
        have hMV_ξ : ‖toZeroAtInftyCLM hr (kmLinComb hr V ξ)‖ ≤ 4 * Real.pi * ‖ξ‖ * M_V :=
          norm_toZeroAtInftyCLM_kmLinComb_le hr V ξ
        have hSV_ξ : ‖kmLinComb hr V ξ‖ ≤ 4 * Real.pi * ‖ξ‖ * S_V :=
          norm_kmLinComb_le hr V ξ
        have hpD : (1 + ‖toZeroAtInftyCLM hr (kmLinComb hr (U - V) ξ)‖) ^ p ≤
            (4 * Real.pi) ^ p * (1 + M_D) ^ p * (1 + ‖ξ‖) ^ p := by
          calc (1 + ‖toZeroAtInftyCLM hr (kmLinComb hr (U - V) ξ)‖) ^ p
              ≤ (1 + (4 * Real.pi * M_D) * ‖ξ‖) ^ p :=
                pow_le_pow_left₀ (by positivity) (by linarith) p
            _ ≤ (1 + 4 * Real.pi * M_D) ^ p * (1 + ‖ξ‖) ^ p :=
                one_add_mul_pow_le (by positivity) (norm_nonneg ξ) p
            _ ≤ (4 * Real.pi) ^ p * (1 + M_D) ^ p * (1 + ‖ξ‖) ^ p :=
                mul_le_mul_of_nonneg_right h1MD (by positivity)
        have hpV : (1 + ‖toZeroAtInftyCLM hr (kmLinComb hr V ξ)‖) ^ p ≤
            (4 * Real.pi) ^ p * (1 + M_V) ^ p * (1 + ‖ξ‖) ^ p := by
          calc (1 + ‖toZeroAtInftyCLM hr (kmLinComb hr V ξ)‖) ^ p
              ≤ (1 + (4 * Real.pi * M_V) * ‖ξ‖) ^ p :=
                pow_le_pow_left₀ (by positivity) (by linarith) p
            _ ≤ (1 + 4 * Real.pi * M_V) ^ p * (1 + ‖ξ‖) ^ p :=
                one_add_mul_pow_le (by positivity) (norm_nonneg ξ) p
            _ ≤ (4 * Real.pi) ^ p * (1 + M_V) ^ p * (1 + ‖ξ‖) ^ p :=
                mul_le_mul_of_nonneg_right h1MV (by positivity)
        have hterm1 : (1 + ‖toZeroAtInftyCLM hr (kmLinComb hr (U - V) ξ)‖) ^ p *
              ‖kmLinComb hr (U - V) ξ‖ ≤
            (4 * Real.pi) ^ (p + 2) * ((1 + M_D) ^ p * S_D) * (‖ξ‖ * (1 + ‖ξ‖) ^ (p + 1)) := by
          have h1ξ : (1 : ℝ) ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
          calc (1 + ‖toZeroAtInftyCLM hr (kmLinComb hr (U - V) ξ)‖) ^ p *
                  ‖kmLinComb hr (U - V) ξ‖
              ≤ ((4 * Real.pi) ^ p * (1 + M_D) ^ p * (1 + ‖ξ‖) ^ p) *
                  (4 * Real.pi * ‖ξ‖ * S_D) :=
                mul_le_mul hpD hSD_ξ (norm_nonneg _) (by positivity)
            _ = (4 * Real.pi) ^ (p + 1) * ((1 + M_D) ^ p * S_D) * (‖ξ‖ * (1 + ‖ξ‖) ^ p) := by
                rw [pow_succ']; ring
            _ ≤ (4 * Real.pi) ^ (p + 2) * ((1 + M_D) ^ p * S_D) * (‖ξ‖ * (1 + ‖ξ‖) ^ (p + 1)) := by
                have hA : (4 * Real.pi) ^ (p + 1) ≤ (4 * Real.pi) ^ (p + 2) :=
                  pow_le_pow_right₀ hpi1 (Nat.le_succ _)
                have hB : (1 + ‖ξ‖) ^ p ≤ (1 + ‖ξ‖) ^ (p + 1) :=
                  pow_le_pow_right₀ h1ξ (Nat.le_succ _)
                exact mul_le_mul (mul_le_mul_of_nonneg_right hA (by positivity))
                  (mul_le_mul_of_nonneg_left hB (norm_nonneg _)) (by positivity) (by positivity)
        have hterm2 : (1 + ‖toZeroAtInftyCLM hr (kmLinComb hr V ξ)‖) ^ p *
              ‖kmLinComb hr V ξ‖ * ‖toZeroAtInftyCLM hr (kmLinComb hr (U - V) ξ)‖ ≤
            (4 * Real.pi) ^ (p + 2) * ((1 + M_V) ^ p * S_V * M_D) *
              (‖ξ‖ * (1 + ‖ξ‖) ^ (p + 1)) := by
          have hξ_le : ‖ξ‖ ≤ 1 + ‖ξ‖ := by linarith
          calc (1 + ‖toZeroAtInftyCLM hr (kmLinComb hr V ξ)‖) ^ p * ‖kmLinComb hr V ξ‖ *
                  ‖toZeroAtInftyCLM hr (kmLinComb hr (U - V) ξ)‖
              ≤ (((4 * Real.pi) ^ p * (1 + M_V) ^ p * (1 + ‖ξ‖) ^ p) *
                  (4 * Real.pi * ‖ξ‖ * S_V)) * (4 * Real.pi * ‖ξ‖ * M_D) :=
                mul_le_mul (mul_le_mul hpV hSV_ξ (norm_nonneg _) (by positivity)) hMD_ξ
                  (norm_nonneg _) (by positivity)
            _ = (4 * Real.pi) ^ (p + 2) * ((1 + M_V) ^ p * S_V * M_D) *
                  (‖ξ‖ * (‖ξ‖ * (1 + ‖ξ‖) ^ p)) := by
                rw [pow_succ', pow_succ']; ring
            _ ≤ (4 * Real.pi) ^ (p + 2) * ((1 + M_V) ^ p * S_V * M_D) *
                  (‖ξ‖ * (1 + ‖ξ‖) ^ (p + 1)) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
                  (by positivity)
                rw [pow_succ']
                exact mul_le_mul_of_nonneg_right hξ_le (by positivity)
        calc ‖(𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ‖ *
                ‖besselExpSubOne hr (kmLinComb hr U ξ) - besselExpSubOne hr (kmLinComb hr V ξ)‖
            ≤ ‖(𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ‖ *
                (C_d * ((4 * Real.pi) ^ (p + 2) * ((1 + M_D) ^ p * S_D) *
                    (‖ξ‖ * (1 + ‖ξ‖) ^ (p + 1)) +
                  (4 * Real.pi) ^ (p + 2) * ((1 + M_V) ^ p * S_V * M_D) *
                    (‖ξ‖ * (1 + ‖ξ‖) ^ (p + 1)))) :=
              mul_le_mul_of_nonneg_left (hdiff.trans
                (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hCd0)) (norm_nonneg _)
          _ = K * (‖(𝓕 G : 𝓢(kmStateSpace M, ℂ)) ξ‖ * ‖ξ‖ * (1 + ‖ξ‖) ^ (p + 1)) := by
              dsimp only [K]; ring
    _ = C * ((1 + M_D) ^ p * S_D + (1 + M_V) ^ p * S_V * M_D) := by
        rw [integral_const_mul]; dsimp only [C, K, I_G]; ring

/-- **`L²` Lipschitz difference bound** for `besselCompS` (`dim E < 2 r`, `G 0 = 0`). -/
theorem exists_norm_toLp_besselCompS_sub_le {M : ℕ} {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    {G : 𝓢(kmStateSpace M, ℂ)} (hG0 : G 0 = 0) :
    let hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
    ∃ L : ℝ, 0 ≤ L ∧ ∀ U V : Fin M → H^{r}(E, ℂ),
      ‖(inclusion hr0 (besselCompS hr G U)).toLp - (inclusion hr0 (besselCompS hr G V)).toLp‖ ≤
        L * ∑ α : Fin M, ‖(inclusion hr0 (U α - V α)).toLp‖ := by
  intro hr0
  set L_G : ℝ := SchwartzMap.seminorm ℝ 0 1 G
  have hLG0 : 0 ≤ L_G := apply_nonneg _ _
  have hlip : ∀ v₁ v₂ : kmStateSpace M, ‖G v₁ - G v₂‖ ≤ L_G * ‖v₁ - v₂‖ := fun v₁ v₂ ↦ by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ G.differentiableAt)
      (fun z _ ↦ ?_) convex_univ trivial trivial
    have h := SchwartzMap.le_seminorm ℝ 0 1 G z
    simpa [norm_iteratedFDeriv_one, L_G] using h
  refine ⟨L_G * 2, by positivity, fun U V ↦ ?_⟩
  have hnorm_eq : ∀ w : Fin M → ℂ, ‖kmStateEquiv M w‖ ≤ 2 * ∑ α : Fin M, ‖w α‖ := fun w ↦ by
    have hsq : ‖kmStateEquiv M w‖ ^ 2 ≤ (2 * ∑ α : Fin M, ‖w α‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hterm (α : Fin M) : ∑ i : Fin 2, ‖kmStateEquiv M w (α, i)‖ ^ 2 ≤ (2 * ‖w α‖) ^ 2 := by
        rw [Fin.sum_univ_two]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [kmStateEquiv_apply, ↓reduceIte, h10, Real.norm_eq_abs, sq_abs]
        have hre : (w α).re ^ 2 ≤ ‖w α‖ ^ 2 :=
          sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using Complex.abs_re_le_norm (w α))
        have him : (w α).im ^ 2 ≤ ‖w α‖ ^ 2 :=
          sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using Complex.abs_im_le_norm (w α))
        nlinarith [sq_nonneg ‖w α‖]
      have hsum_sq : ∑ α : Fin M, (2 * ‖w α‖) ^ 2 ≤ (∑ α : Fin M, 2 * ‖w α‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun α _ ↦ by positivity
      calc ∑ α : Fin M, ∑ i : Fin 2, ‖kmStateEquiv M w (α, i)‖ ^ 2
          ≤ ∑ α : Fin M, (2 * ‖w α‖) ^ 2 := Finset.sum_le_sum fun α _ ↦ hterm α
        _ ≤ (∑ α : Fin M, 2 * ‖w α‖) ^ 2 := hsum_sq
        _ = (2 * ∑ α : Fin M, ‖w α‖) ^ 2 := by rw [← Finset.mul_sum]
    exact le_of_sq_le_sq hsq (by positivity)
  have hae : ∀ᵐ x : E ∂volume,
      ‖(((inclusion hr0 (besselCompS hr G U)).toLp -
          (inclusion hr0 (besselCompS hr G V)).toLp : Lp ℂ 2 volume) : E → ℂ) x‖ ≤
        (L_G * 2) * ∑ α : Fin M, ‖((inclusion hr0 (U α - V α)).toLp : E → ℂ) x‖ := by
    filter_upwards [Lp.coeFn_sub (inclusion hr0 (besselCompS hr G U)).toLp
        (inclusion hr0 (besselCompS hr G V)).toLp,
      ae_eq_toZeroAtInftyCLM hr (besselCompS hr G U),
      ae_eq_toZeroAtInftyCLM hr (besselCompS hr G V),
      eventually_all.mpr fun α : Fin M ↦ ae_eq_toZeroAtInftyCLM hr (U α),
      eventually_all.mpr fun α : Fin M ↦ ae_eq_toZeroAtInftyCLM hr (V α),
      eventually_all.mpr fun α : Fin M ↦ ae_eq_toZeroAtInftyCLM hr (U α - V α)]
      with x hsub hGU hGV hU hV hUV
    rw [hsub, Pi.sub_apply, hGU, hGV, toZeroAtInftyCLM_besselCompS_apply hr hG0,
      toZeroAtInftyCLM_besselCompS_apply hr hG0]
    have hdiff_v : kmStateEquiv M (fun α ↦ toZeroAtInftyCLM hr (U α) x) -
        kmStateEquiv M (fun α ↦ toZeroAtInftyCLM hr (V α) x) =
        kmStateEquiv M (fun α ↦ ((inclusion hr0 (U α - V α)).toLp : E → ℂ) x) := by
      rw [← map_sub]
      congr 1; ext α
      rw [Pi.sub_apply, hUV α, map_sub, FunLike.coe_sub, Pi.sub_apply]
    calc ‖G (kmStateEquiv M fun α ↦ toZeroAtInftyCLM hr (U α) x) -
            G (kmStateEquiv M fun α ↦ toZeroAtInftyCLM hr (V α) x)‖
        ≤ L_G * ‖kmStateEquiv M (fun α ↦ toZeroAtInftyCLM hr (U α) x) -
            kmStateEquiv M (fun α ↦ toZeroAtInftyCLM hr (V α) x)‖ := hlip _ _
      _ = L_G * ‖kmStateEquiv M (fun α ↦ ((inclusion hr0 (U α - V α)).toLp : E → ℂ) x)‖ := by
          rw [hdiff_v]
      _ ≤ L_G * (2 * ∑ α : Fin M, ‖((inclusion hr0 (U α - V α)).toLp : E → ℂ) x‖) :=
          mul_le_mul_of_nonneg_left (hnorm_eq _) hLG0
      _ = (L_G * 2) * ∑ α : Fin M, ‖((inclusion hr0 (U α - V α)).toLp : E → ℂ) x‖ := by ring
  let nLp (α : Fin M) : Lp ℝ 2 (volume : Measure E) :=
    (Lp.memLp (inclusion hr0 (U α - V α)).toLp).norm.toLp
      (fun x ↦ ‖((inclusion hr0 (U α - V α)).toLp : E → ℂ) x‖)
  have hnLp_ae (α : Fin M) : (nLp α : E → ℝ) =ᵐ[volume]
      fun x ↦ ‖((inclusion hr0 (U α - V α)).toLp : E → ℂ) x‖ :=
    MemLp.coeFn_toLp _
  have hnLp_norm (α : Fin M) : ‖nLp α‖ = ‖(inclusion hr0 (U α - V α)).toLp‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    exact (eLpNorm_congr_ae (hnLp_ae α)).trans
      (eLpNorm_norm _ (Lp.aestronglyMeasurable _))
  let g_rhs : Lp ℝ 2 (volume : Measure E) := ∑ α : Fin M, (L_G * 2) • nLp α
  have hg_ae : (g_rhs : E → ℝ) =ᵐ[volume]
      fun x ↦ (L_G * 2) * ∑ α : Fin M, ‖((inclusion hr0 (U α - V α)).toLp : E → ℂ) x‖ := by
    have hsum_fn : ∀ (s : Finset (Fin M)),
        ((∑ α ∈ s, (L_G * 2) • nLp α : Lp ℝ 2 (volume : Measure E)) : E → ℝ) =ᵐ[volume]
          fun x ↦ ∑ α ∈ s, (L_G * 2) * ‖((inclusion hr0 (U α - V α)).toLp : E → ℂ) x‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 volume
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add ((L_G * 2) • nLp a) (∑ α ∈ s, (L_G * 2) • nLp α),
          Lp.coeFn_smul (L_G * 2) (nLp a), hnLp_ae a, ih] with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Finset.sum_insert ha]
    filter_upwards [hsum_fn Finset.univ] with x hx
    simpa [g_rhs, Finset.mul_sum] using hx
  have hle_lp : ‖(inclusion hr0 (besselCompS hr G U)).toLp -
      (inclusion hr0 (besselCompS hr G V)).toLp‖ ≤ ‖g_rhs‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top g_rhs) ?_
    refine eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) ?_
    filter_upwards [hae, hg_ae] with x h1 h2
    rwa [h2]
  refine hle_lp.trans ?_
  calc ‖g_rhs‖
      ≤ ∑ α : Fin M, ‖(L_G * 2) • nLp α‖ := norm_sum_le _ _
    _ = ∑ α : Fin M, (L_G * 2) * ‖(inclusion hr0 (U α - V α)).toLp‖ := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hnLp_norm]
    _ = (L_G * 2) * ∑ α : Fin M, ‖(inclusion hr0 (U α - V α)).toLp‖ := (Finset.mul_sum _ _ _).symm

end BesselCompSchwartz

section SmoothLocalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Smooth compact-range localization** on an open set `𝒪 ⊆ (Fin M → ℂ)` containing `0`:
given `F : (Fin M → ℂ) → ℂ` smooth on `𝒪` with `F 0 = 0` and a compact `K ⊆ 𝒪`, constructs a
Schwartz function `G : 𝓢(kmStateSpace M, ℂ)` with `G 0 = 0` agreeing with `F ∘ (kmStateEquiv M)⁻¹`
on `kmStateEquiv M '' K`. -/
theorem exists_kmLocalizeSchwartz {M : ℕ} {𝒪 : Set (Fin M → ℂ)} (h𝒪 : IsOpen 𝒪)
    (h0 : (0 : Fin M → ℂ) ∈ 𝒪) {F : (Fin M → ℂ) → ℂ} (hF : ContDiffOn ℝ ∞ F 𝒪) (hF0 : F 0 = 0)
    {K : Set (Fin M → ℂ)} (hK : IsCompact K) (hK_sub : K ⊆ 𝒪) :
    ∃ G : 𝓢(kmStateSpace M, ℂ),
      G 0 = 0 ∧ ∀ w ∈ K, G (kmStateEquiv M w) = F w := by
  let K' : Set (kmStateSpace M) := kmStateEquiv M '' (K ∪ {0})
  let 𝒪' : Set (kmStateSpace M) := (kmStateEquiv M).symm ⁻¹' 𝒪
  have hK' : IsCompact K' := (hK.union isCompact_singleton).image (kmStateEquiv M).continuous
  have h𝒪' : IsOpen 𝒪' := h𝒪.preimage (kmStateEquiv M).symm.continuous
  have hK'_sub : K' ⊆ 𝒪' := by
    rintro v ⟨w, hw, rfl⟩
    simp only [𝒪', Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    rcases hw with hwK | rfl
    · exact hK_sub hwK
    · exact h0
  obtain ⟨ψ, hψ_smooth, _, hψ_one, hψ_cpt, hψ_tsupp⟩ := hK'.exists_contDiff_cutoff h𝒪' hK'_sub
  have hF' : ContDiffOn ℝ ∞ (fun v : kmStateSpace M ↦ F ((kmStateEquiv M).symm v)) 𝒪' :=
    hF.comp (kmStateEquiv M).symm.contDiff.contDiffOn (fun _ hv ↦ hv)
  have hg_smooth : ContDiff ℝ ∞ (fun v : kmStateSpace M ↦ ψ v • F ((kmStateEquiv M).symm v)) :=
    hF'.contDiff_smul_of_tsupport_subset h𝒪' hψ_smooth.contDiffOn hψ_tsupp
  have hg_cpt : HasCompactSupport (fun v : kmStateSpace M ↦ ψ v • F ((kmStateEquiv M).symm v)) :=
    HasCompactSupport.of_support_subset_isCompact hψ_cpt fun v hv ↦ by
      refine subset_tsupport ψ fun hψ0 ↦ hv ?_
      simp [hψ0]
  let G : 𝓢(kmStateSpace M, ℂ) := hg_cpt.toSchwartzMap hg_smooth
  refine ⟨G, ?_, fun w hw ↦ ?_⟩
  · change ψ 0 • F ((kmStateEquiv M).symm 0) = 0
    rw [map_zero, hF0, smul_zero]
  · change ψ (kmStateEquiv M w) • F ((kmStateEquiv M).symm (kmStateEquiv M w)) = F w
    have hmem : kmStateEquiv M w ∈ K' := ⟨w, Or.inl hw, rfl⟩
    have hψ1 : ψ (kmStateEquiv M w) = 1 := interior_subset (hψ_one hmem)
    rw [hψ1, one_smul, ContinuousLinearEquiv.symm_apply_apply]

end SmoothLocalization

end TauCeti
