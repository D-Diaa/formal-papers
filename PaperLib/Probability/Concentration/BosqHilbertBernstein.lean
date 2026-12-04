module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Bosq's Hilbert-Space Bernstein Concentration Inequality

This module formalizes Bosq's finite-sample dimension-free Bernstein exponential tail inequality
for sums and empirical averages of mutually independent zero-mean Hilbert-space random vectors
satisfying `E[‖Xᵢ‖ ^ b] ≤ (b! / 2) * L₁ * L₂ ^ (b - 2)` for all `b ≥ 2`:

1. **Smoothed potential and Taylor bound**: defines `ProbabilityTheory.hilbertCoshPot` and proves
   `ProbabilityTheory.exp_mul_norm_le_two_mul_hilbertCoshPot` and the second-order Taylor bound
   `ProbabilityTheory.hilbertCoshPot_add_le`.
2. **Bernstein moment series and single-step contraction**: proves exponential integrability and
   the remainder bound (`ProbabilityTheory.integrable_exp_mul_norm_of_bernstein_moment`,
   `ProbabilityTheory.integral_exp_mul_norm_sub_one_sub_le`), plus single-step potential contraction
   `ProbabilityTheory.integral_hilbertCoshPot_add_le`.
3. **Independent-sum potential induction and Bosq tail bounds**: establishes
   `ProbabilityTheory.iIndepFun.integral_hilbertCoshPot_sum_le`, takes `eps → 0+` to obtain
   `ProbabilityTheory.iIndepFun.integral_exp_mul_norm_sum_le_bernstein`, and proves Bosq's tail
   bounds (`ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le_bernstein_of_var`,
   `ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le_bernstein`,
   `ProbabilityTheory.iIndepFun.measureReal_norm_finset_avg_ge_le_bernstein`,
   `ProbabilityTheory.iIndepFun.measureReal_norm_avg_ge_le_bernstein`).
4. **Moment-condition criteria**: derives the Bernstein moment condition from bounded norms
   (`MeasureTheory.Integrable.bernstein_moment_of_norm_le`,
   `MeasureTheory.Integrable.bernstein_moment_of_norm_le_sq`), factorial bounds
   (`ProbabilityTheory.bernstein_moment_of_factorial_le`), and even-moment growth
   (`ProbabilityTheory.bernstein_moment_of_even_moment_le`).
5. **Concrete examples and counterexamples**: provides a `EuclideanSpace ℝ (Fin 2)` example with
   `12` i.i.d. Rademacher-scaled basis vectors and a nonzero-mean counterexample showing that the
   zero-mean hypothesis is necessary.

## Main declarations

- `ProbabilityTheory.hilbertCoshPot`, `ProbabilityTheory.hilbertCoshPot_def`,
  `ProbabilityTheory.hilbertCoshPot_zero`, `ProbabilityTheory.hilbertCoshPot_neg`,
  `ProbabilityTheory.hilbertCoshPot_neg_eps`, `ProbabilityTheory.hilbertCoshPot_neg_lam`,
  `ProbabilityTheory.hilbertCoshPot_zero_lam`, `ProbabilityTheory.hilbertCoshPot_pos`,
  `ProbabilityTheory.one_le_hilbertCoshPot`,
  `ProbabilityTheory.exp_mul_norm_le_two_mul_hilbertCoshPot`,
  `ProbabilityTheory.continuous_hilbertCoshPot`, `ProbabilityTheory.hilbertCoshPot_add_le`.
- `ProbabilityTheory.integrable_exp_mul_norm_of_bernstein_moment`,
  `ProbabilityTheory.integral_exp_mul_norm_sub_one_sub_le`,
  `ProbabilityTheory.integral_hilbertCoshPot_add_le`.
- `ProbabilityTheory.iIndepFun.integral_hilbertCoshPot_sum_le`,
  `ProbabilityTheory.iIndepFun.integral_exp_mul_norm_sum_le_bernstein`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le_bernstein_of_var`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le_bernstein`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_finset_avg_ge_le_bernstein`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_avg_ge_le_bernstein`.
- `MeasureTheory.Integrable.bernstein_moment_of_norm_le`,
  `MeasureTheory.Integrable.bernstein_moment_of_norm_le_sq`,
  `ProbabilityTheory.bernstein_moment_of_factorial_le`,
  `ProbabilityTheory.bernstein_moment_of_even_moment_le`.
-/

public section

open MeasureTheory Finset Filter
open scoped InnerProductSpace RealInnerProductSpace ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Smoothed hyperbolic cosine potential and Taylor bound -/

section PotentialBasic

variable {H : Type*} [NormedAddCommGroup H]

/-- Smoothed hyperbolic cosine potential `Real.cosh (Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x‖ ^ 2))` on
a normed additive commutative group. -/
@[expose] noncomputable def hilbertCoshPot (eps lam : ℝ) (x : H) : ℝ :=
  Real.cosh (Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x‖ ^ 2))

/-- Definitional equality unfolding `ProbabilityTheory.hilbertCoshPot`. -/
theorem hilbertCoshPot_def (eps lam : ℝ) (x : H) :
    hilbertCoshPot eps lam x = Real.cosh (Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x‖ ^ 2)) := rfl

/-- At the origin, `hilbertCoshPot eps lam 0 = Real.cosh eps`. -/
@[simp, grind =]
theorem hilbertCoshPot_zero (eps lam : ℝ) : hilbertCoshPot eps lam (0 : H) = Real.cosh eps := by
  simp [hilbertCoshPot_def, Real.sqrt_sq_eq_abs]

/-- Negation invariance of `ProbabilityTheory.hilbertCoshPot`. -/
@[simp, grind =]
theorem hilbertCoshPot_neg (eps lam : ℝ) (x : H) :
    hilbertCoshPot eps lam (-x) = hilbertCoshPot eps lam x := by
  simp [hilbertCoshPot_def]

/-- Evenness of `ProbabilityTheory.hilbertCoshPot` in the smoothing parameter `eps`. -/
@[simp, grind =]
theorem hilbertCoshPot_neg_eps (eps lam : ℝ) (x : H) :
    hilbertCoshPot (-eps) lam x = hilbertCoshPot eps lam x := by
  simp [hilbertCoshPot_def]

/-- Evenness of `ProbabilityTheory.hilbertCoshPot` in the tilt parameter `lam`. -/
@[simp, grind =]
theorem hilbertCoshPot_neg_lam (eps lam : ℝ) (x : H) :
    hilbertCoshPot eps (-lam) x = hilbertCoshPot eps lam x := by
  simp [hilbertCoshPot_def]

/-- Evaluation of `ProbabilityTheory.hilbertCoshPot` at `lam = 0`. -/
@[simp, grind =]
theorem hilbertCoshPot_zero_lam (eps : ℝ) (x : H) :
    hilbertCoshPot eps 0 x = Real.cosh eps := by
  simp [hilbertCoshPot_def, Real.sqrt_sq_eq_abs]

/-- `ProbabilityTheory.hilbertCoshPot` is strictly positive everywhere. -/
theorem hilbertCoshPot_pos (eps lam : ℝ) (x : H) : 0 < hilbertCoshPot eps lam x :=
  Real.cosh_pos _

/-- `ProbabilityTheory.hilbertCoshPot` is bounded below by `1` everywhere. -/
theorem one_le_hilbertCoshPot (eps lam : ℝ) (x : H) : 1 ≤ hilbertCoshPot eps lam x :=
  Real.one_le_cosh _

/-- For `0 ≤ lam`, `Real.exp (lam * ‖x‖)` is at most `2 * hilbertCoshPot eps lam x`. -/
theorem exp_mul_norm_le_two_mul_hilbertCoshPot {lam : ℝ} (hlam : 0 ≤ lam) (eps : ℝ) (x : H) :
    Real.exp (lam * ‖x‖) ≤ 2 * hilbertCoshPot eps lam x := by
  have h1 : lam * ‖x‖ ≤ Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x‖ ^ 2) := by
    rw [← Real.sqrt_sq (mul_nonneg hlam (norm_nonneg x)), mul_pow]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg eps])
  have h2 : Real.exp (Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x‖ ^ 2)) ≤
      2 * Real.cosh (Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x‖ ^ 2)) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x‖ ^ 2))]
  exact (Real.exp_le_exp.mpr h1).trans (by simpa [hilbertCoshPot_def] using h2)

/-- `ProbabilityTheory.hilbertCoshPot eps lam` is continuous on `H`. -/
theorem continuous_hilbertCoshPot (eps lam : ℝ) : Continuous (hilbertCoshPot eps lam : H → ℝ) := by
  unfold hilbertCoshPot
  fun_prop

end PotentialBasic

section PotentialTaylor

private lemma sinh_div_le_cosh {u : ℝ} (hu : 0 < u) : Real.sinh u / u ≤ Real.cosh u := by
  let f : ℝ → ℝ := fun s ↦ s * Real.cosh s - Real.sinh s
  have hderiv : ∀ s : ℝ, HasDerivAt f (s * Real.sinh s) s := fun s ↦ by
    refine (((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub
      (Real.hasDerivAt_sinh s)).congr_deriv ?_
    simp only [id_eq]; ring
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hs
    rw [(hderiv s).deriv]
    exact mul_nonneg hs.le (Real.sinh_nonneg_iff.mpr hs.le)
  have h0 : f 0 ≤ f u := hmono Set.self_mem_Ici hu.le hu.le
  simp only [f, zero_mul, Real.sinh_zero, sub_zero] at h0
  exact (div_le_iff₀ hu).mpr (by linarith)

private lemma cosh_add_le_cosh_mul_exp (u : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    Real.cosh (u + v) ≤ Real.cosh u * Real.exp v := by
  rw [Real.cosh_add, ← Real.cosh_add_sinh v, mul_add]
  have hsinh : Real.sinh u * Real.sinh v ≤ Real.cosh u * Real.sinh v :=
    mul_le_mul_of_nonneg_right (Real.sinh_lt_cosh u).le (Real.sinh_nonneg_iff.mpr hv)
  linarith

private lemma sqrt_sq_add_sq_add_le (e a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Real.sqrt (e ^ 2 + (a + b) ^ 2) ≤ Real.sqrt (e ^ 2 + a ^ 2) + b := by
  have ha_le : a ≤ Real.sqrt (e ^ 2 + a ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg e])
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq : Real.sqrt (e ^ 2 + a ^ 2) ^ 2 = e ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith [Real.sqrt_nonneg (e ^ 2 + a ^ 2)]

private lemma intervalIntegral_one_sub_mul_sq_exp (u : ℝ) :
    ∫ t in (0 : ℝ)..1, (1 - t) * (u ^ 2 * Real.exp (t * u)) = Real.exp u - 1 - u := by
  let F : ℝ → ℝ := fun s ↦ ((1 - s) * u + 1) * Real.exp (s * u)
  let f' : ℝ → ℝ := fun s ↦ (1 - s) * (u ^ 2 * Real.exp (s * u))
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f' s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * u + 1) (-u) s := by
      simpa using (((hasDerivAt_id s).const_sub (1 : ℝ)).mul_const u).add_const 1
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t * u)) (u * Real.exp (s * u)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).mul_const u).exp
    convert h1.mul h2 using 1
    dsimp only [f']; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by dsimp only [f']; fun_prop) 0 1)
  dsimp only [f', F] at hftc
  rw [hftc]
  simp only [sub_self, zero_mul, zero_add, Real.exp_zero, mul_one, sub_zero, one_mul]
  ring

private noncomputable def coshPotR {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (eps lam : ℝ) (x y : H) (t : ℝ) : ℝ :=
  Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x + t • y‖ ^ 2)

private noncomputable def coshPotRDeriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (eps lam : ℝ) (x y : H) (t : ℝ) : ℝ :=
  lam ^ 2 * ⟪x + t • y, y⟫_ℝ / coshPotR eps lam x y t

private noncomputable def coshPotRSecondDeriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (eps lam : ℝ) (x y : H) (t : ℝ) : ℝ :=
  (lam ^ 2 * ‖y‖ ^ 2 - coshPotRDeriv eps lam x y t ^ 2) / coshPotR eps lam x y t

private noncomputable def coshPotG {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (eps lam : ℝ) (x y : H) (t : ℝ) : ℝ :=
  hilbertCoshPot eps lam (x + t • y)

private noncomputable def coshPotGDeriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (eps lam : ℝ) (x y : H) (t : ℝ) : ℝ :=
  Real.sinh (coshPotR eps lam x y t) * coshPotRDeriv eps lam x y t

private noncomputable def coshPotGSecondDeriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (eps lam : ℝ) (x y : H) (t : ℝ) : ℝ :=
  Real.cosh (coshPotR eps lam x y t) * coshPotRDeriv eps lam x y t ^ 2 +
    Real.sinh (coshPotR eps lam x y t) * coshPotRSecondDeriv eps lam x y t

private lemma continuous_coshPotGSecondDeriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {eps : ℝ} (heps : 0 < eps) (lam : ℝ) (x y : H) :
    Continuous (coshPotGSecondDeriv eps lam x y) := by
  have hγ_cont : Continuous (fun t : ℝ ↦ x + t • y) := by fun_prop
  have hr_cont : Continuous (coshPotR eps lam x y) := by unfold coshPotR; fun_prop
  have hr_ne : ∀ t : ℝ, coshPotR eps lam x y t ≠ 0 :=
    fun t ↦ (Real.sqrt_pos.mpr (by positivity) : 0 < coshPotR eps lam x y t).ne'
  have hr'_cont : Continuous (coshPotRDeriv eps lam x y) :=
    (continuous_const.mul (hγ_cont.inner continuous_const)).div hr_cont hr_ne
  have hr''_cont : Continuous (coshPotRSecondDeriv eps lam x y) :=
    (continuous_const.sub (hr'_cont.pow 2)).div hr_cont hr_ne
  exact ((Real.continuous_cosh.comp hr_cont).mul (hr'_cont.pow 2)).add
    ((Real.continuous_sinh.comp hr_cont).mul hr''_cont)

private lemma hasDerivAt_coshPot_taylor_rem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {eps : ℝ} (heps : 0 < eps) (lam : ℝ) (x y : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ coshPotG eps lam x y s + (1 - s) * coshPotGDeriv eps lam x y s)
      ((1 - t) * coshPotGSecondDeriv eps lam x y t) t := by
  let γ : ℝ → H := fun s ↦ x + s • y
  have hγ : HasDerivAt γ y t :=
    (((hasDerivAt_id t).smul_const y).const_add x).congr_deriv (one_smul ℝ y)
  have hnorm_sq : HasDerivAt (fun s ↦ ‖γ s‖ ^ 2) (2 * ⟪γ t, y⟫_ℝ) t := by
    have h := hγ.inner ℝ hγ
    simp_rw [real_inner_self_eq_norm_sq] at h
    exact h.congr_deriv (by rw [real_inner_comm, two_mul])
  have hq : HasDerivAt (fun s ↦ eps ^ 2 + lam ^ 2 * ‖γ s‖ ^ 2)
      (2 * lam ^ 2 * ⟪γ t, y⟫_ℝ) t :=
    ((hnorm_sq.const_mul (lam ^ 2)).const_add (eps ^ 2)).congr_deriv (by ring)
  have hq_ne : eps ^ 2 + lam ^ 2 * ‖γ t‖ ^ 2 ≠ 0 :=
    (by positivity : 0 < eps ^ 2 + lam ^ 2 * ‖γ t‖ ^ 2).ne'
  have hr : HasDerivAt (coshPotR eps lam x y) (coshPotRDeriv eps lam x y t) t := by
    refine (hq.sqrt hq_ne).congr_deriv ?_
    simp only [coshPotRDeriv, coshPotR, γ]
    rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero]
  have hinner : HasDerivAt (fun s ↦ ⟪γ s, y⟫_ℝ) (‖y‖ ^ 2) t := by
    simpa [inner_zero_right, real_inner_self_eq_norm_sq] using hγ.inner ℝ (hasDerivAt_const t y)
  have hr_ne : coshPotR eps lam x y t ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity) : 0 < coshPotR eps lam x y t).ne'
  have hr' : HasDerivAt (coshPotRDeriv eps lam x y) (coshPotRSecondDeriv eps lam x y t) t := by
    refine ((hinner.const_mul (lam ^ 2)).div hr hr_ne).congr_deriv ?_
    simp only [coshPotRSecondDeriv, coshPotRDeriv, γ]
    field_simp
  have hg : HasDerivAt (coshPotG eps lam x y) (coshPotGDeriv eps lam x y t) t :=
    (Real.hasDerivAt_cosh _).comp t hr
  have hsinh : HasDerivAt (fun s ↦ Real.sinh (coshPotR eps lam x y s))
      (Real.cosh (coshPotR eps lam x y t) * coshPotRDeriv eps lam x y t) t :=
    (Real.hasDerivAt_sinh _).comp t hr
  have hg' : HasDerivAt (coshPotGDeriv eps lam x y) (coshPotGSecondDeriv eps lam x y t) t :=
    (hsinh.mul hr').congr_deriv (by simp only [coshPotGSecondDeriv]; ring)
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  exact (hg.add (hlin.mul hg')).congr_deriv (by ring)

private lemma coshPotGSecondDeriv_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {eps : ℝ} (heps : 0 < eps) (lam : ℝ) (x y : H) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    coshPotGSecondDeriv eps lam x y t ≤
      hilbertCoshPot eps lam x * ((|lam| * ‖y‖) ^ 2 * Real.exp (t * (|lam| * ‖y‖))) := by
  set r := coshPotR eps lam x y t
  set r' := coshPotRDeriv eps lam x y t
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = eps ^ 2 + lam ^ 2 * ‖x + t • y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : ⟪x + t • y, y⟫_ℝ ^ 2 ≤ ‖x + t • y‖ ^ 2 * ‖y‖ ^ 2 := by
    have h2 : |⟪x + t • y, y⟫_ℝ| ^ 2 ≤ (‖x + t • y‖ * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (x + t • y) y) 2
    rwa [sq_abs, mul_pow] at h2
  have hr'_sq_le : r' ^ 2 ≤ lam ^ 2 * ‖y‖ ^ 2 := by
    have hnum : lam ^ 4 * ⟪x + t • y, y⟫_ℝ ^ 2 ≤ (lam ^ 2 * ‖y‖ ^ 2) * r ^ 2 := by
      have hlam_norm : lam ^ 2 * ‖x + t • y‖ ^ 2 ≤ r ^ 2 := by
        rw [hr_sq]; linarith [sq_nonneg eps]
      calc lam ^ 4 * ⟪x + t • y, y⟫_ℝ ^ 2
          = lam ^ 2 * (lam ^ 2 * ⟪x + t • y, y⟫_ℝ ^ 2) := by ring
        _ ≤ lam ^ 2 * (lam ^ 2 * (‖x + t • y‖ ^ 2 * ‖y‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (sq_nonneg lam))
              (sq_nonneg lam)
        _ = (lam ^ 2 * ‖y‖ ^ 2) * (lam ^ 2 * ‖x + t • y‖ ^ 2) := by ring
        _ ≤ (lam ^ 2 * ‖y‖ ^ 2) * r ^ 2 :=
            mul_le_mul_of_nonneg_left hlam_norm (by positivity)
    dsimp only [r', coshPotRDeriv]
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hr_pos)]
    simpa [r, mul_pow, show (lam ^ 2) ^ 2 = lam ^ 4 by ring] using hnum
  have hg''_le : coshPotGSecondDeriv eps lam x y t ≤ Real.cosh r * (lam ^ 2 * ‖y‖ ^ 2) := by
    have hg''_eq : coshPotGSecondDeriv eps lam x y t =
        Real.cosh r * r' ^ 2 + (Real.sinh r / r) * (lam ^ 2 * ‖y‖ ^ 2 - r' ^ 2) := by
      simp only [coshPotGSecondDeriv, coshPotRSecondDeriv, r, r']; ring
    rw [hg''_eq]
    have hterm := mul_le_mul_of_nonneg_right (sinh_div_le_cosh hr_pos) (sub_nonneg.mpr hr'_sq_le)
    linarith
  have hnorm_xy : ‖x + t • y‖ ≤ ‖x‖ + t * ‖y‖ := by
    calc ‖x + t • y‖ ≤ ‖x‖ + ‖t • y‖ := norm_add_le _ _
      _ = ‖x‖ + t * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  have h_prod_nn : 0 ≤ t * (|lam| * ‖y‖) := mul_nonneg ht.1 (by positivity)
  have hr_le : r ≤ Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x‖ ^ 2) + t * (|lam| * ‖y‖) := by
    have hmul : |lam| * ‖x + t • y‖ ≤ |lam| * ‖x‖ + t * (|lam| * ‖y‖) := by
      calc |lam| * ‖x + t • y‖ ≤ |lam| * (‖x‖ + t * ‖y‖) :=
            mul_le_mul_of_nonneg_left hnorm_xy (abs_nonneg lam)
        _ = |lam| * ‖x‖ + t * (|lam| * ‖y‖) := by ring
    have hpow : lam ^ 2 * ‖x + t • y‖ ^ 2 ≤ (|lam| * ‖x‖ + t * (|lam| * ‖y‖)) ^ 2 := by
      simpa [mul_pow, sq_abs] using
        pow_le_pow_left₀ (mul_nonneg (abs_nonneg lam) (norm_nonneg _)) hmul 2
    calc r = Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x + t • y‖ ^ 2) := rfl
      _ ≤ Real.sqrt (eps ^ 2 + (|lam| * ‖x‖ + t * (|lam| * ‖y‖)) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
      _ ≤ Real.sqrt (eps ^ 2 + (|lam| * ‖x‖) ^ 2) + t * (|lam| * ‖y‖) :=
          sqrt_sq_add_sq_add_le eps (|lam| * ‖x‖) h_prod_nn
      _ = Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x‖ ^ 2) + t * (|lam| * ‖y‖) := by rw [mul_pow, sq_abs]
  have hcosh_le : Real.cosh r ≤ hilbertCoshPot eps lam x * Real.exp (t * (|lam| * ‖y‖)) := by
    have hle_abs : |r| ≤ |Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x‖ ^ 2) + t * (|lam| * ‖y‖)| := by
      rw [abs_of_nonneg hr_pos.le,
        abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) h_prod_nn)]
      exact hr_le
    calc Real.cosh r ≤ Real.cosh (Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x‖ ^ 2) + t * (|lam| * ‖y‖)) :=
          Real.cosh_le_cosh.mpr hle_abs
      _ ≤ hilbertCoshPot eps lam x * Real.exp (t * (|lam| * ‖y‖)) := by
          simpa [hilbertCoshPot_def] using
            cosh_add_le_cosh_mul_exp (Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x‖ ^ 2)) h_prod_nn
  calc coshPotGSecondDeriv eps lam x y t
      ≤ Real.cosh r * (lam ^ 2 * ‖y‖ ^ 2) := hg''_le
    _ ≤ (hilbertCoshPot eps lam x * Real.exp (t * (|lam| * ‖y‖))) * (lam ^ 2 * ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hcosh_le (by positivity)
    _ = hilbertCoshPot eps lam x * ((|lam| * ‖y‖) ^ 2 * Real.exp (t * (|lam| * ‖y‖))) := by
        rw [mul_pow, sq_abs]; ring

/-- Second-order Taylor inequality for `ProbabilityTheory.hilbertCoshPot`: for any real inner
product space `H`, `0 < eps`, `lam : ℝ`, and `x, y : H`,
`hilbertCoshPot eps lam (x + y) ≤ hilbertCoshPot eps lam x +`
`(Real.sinh (Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x‖ ^ 2)) /`
`Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x‖ ^ 2)) * lam ^ 2 * ⟪x, y⟫_ℝ +`
`hilbertCoshPot eps lam x * (Real.exp (|lam| * ‖y‖) - 1 - |lam| * ‖y‖)`. -/
theorem hilbertCoshPot_add_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {eps : ℝ} (heps : 0 < eps) (lam : ℝ) (x y : H) :
    hilbertCoshPot eps lam (x + y) ≤
      hilbertCoshPot eps lam x +
        (Real.sinh (Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x‖ ^ 2)) /
          Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x‖ ^ 2)) * lam ^ 2 * ⟪x, y⟫_ℝ +
        hilbertCoshPot eps lam x * (Real.exp (|lam| * ‖y‖) - 1 - |lam| * ‖y‖) := by
  let u : ℝ := |lam| * ‖y‖
  have hcont_int : Continuous (fun t : ℝ ↦ (1 - t) * coshPotGSecondDeriv eps lam x y t) :=
    (continuous_const.sub continuous_id).mul (continuous_coshPotGSecondDeriv heps lam x y)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_coshPot_taylor_rem heps lam x y t)
    (hcont_int.intervalIntegrable 0 1)
  have hmono : ∫ t in (0 : ℝ)..1, (1 - t) * coshPotGSecondDeriv eps lam x y t ≤
      ∫ t in (0 : ℝ)..1, (1 - t) * (hilbertCoshPot eps lam x * (u ^ 2 * Real.exp (t * u))) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      hcont_int.continuousOn.intervalIntegrable
      (Continuous.intervalIntegrable (by fun_prop) 0 1) fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_left (coshPotGSecondDeriv_le heps lam x y ht) (sub_nonneg.mpr ht.2)
  have hrhs_eq :
      ∫ t in (0 : ℝ)..1, (1 - t) * (hilbertCoshPot eps lam x * (u ^ 2 * Real.exp (t * u))) =
        hilbertCoshPot eps lam x * (Real.exp u - 1 - u) := by
    simp_rw [show ∀ t : ℝ, (1 - t) * (hilbertCoshPot eps lam x * (u ^ 2 * Real.exp (t * u))) =
      hilbertCoshPot eps lam x * ((1 - t) * (u ^ 2 * Real.exp (t * u))) from fun _ ↦ by ring]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_one_sub_mul_sq_exp]
  have hrem_le : coshPotG eps lam x y 1 - (coshPotG eps lam x y 0 + coshPotGDeriv eps lam x y 0) ≤
      hilbertCoshPot eps lam x * (Real.exp u - 1 - u) := by
    have h1 : coshPotG eps lam x y 1 - (coshPotG eps lam x y 0 + coshPotGDeriv eps lam x y 0) =
        ∫ t in (0 : ℝ)..1, (1 - t) * coshPotGSecondDeriv eps lam x y t := by
      simpa using hftc.symm
    linarith
  have hg1 : coshPotG eps lam x y 1 = hilbertCoshPot eps lam (x + y) := by simp [coshPotG]
  have hg0 : coshPotG eps lam x y 0 = hilbertCoshPot eps lam x := by simp [coshPotG]
  have hg'0 : coshPotGDeriv eps lam x y 0 =
      (Real.sinh (Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x‖ ^ 2)) /
        Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x‖ ^ 2)) * lam ^ 2 * ⟪x, y⟫_ℝ := by
    simp only [coshPotGDeriv, coshPotRDeriv, coshPotR, zero_smul, add_zero]; ring
  rw [hg1, hg0, hg'0] at hrem_le
  dsimp only [u] at hrem_le
  linarith

end PotentialTaylor

/-! ### 2. Bernstein moment series and single-step contraction -/

section SingleStep

private lemma hasSum_real_exp_series (r : ℝ) :
    HasSum (fun b : ℕ ↦ r ^ b / (Nat.factorial b : ℝ)) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp r

private lemma integrable_of_aestronglyMeasurable_norm_sq {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → H}
    (hY : AEStronglyMeasurable Y P) (hY2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P) :
    Integrable Y P := by
  refine ((integrable_const (1 : ℝ)).add hY2).mono' hY (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖Y ω‖ - 1)]

private lemma bernstein_series_step {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → H} {L₁ L₂ lam : ℝ}
    (hY : AEStronglyMeasurable Y P) (hL₂ : 0 ≤ L₂)
    (hmom : ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖Y ω‖ ^ b) P ∧
        ∫ ω, ‖Y ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * L₁ * L₂ ^ (b - 2))
    (hlam0 : 0 ≤ lam) (hlam_lt : lam * L₂ < 1) :
    let F : ℕ → Ω → ℝ := fun b ω ↦ (lam * ‖Y ω‖) ^ b / (Nat.factorial b : ℝ)
    (∀ b : ℕ, Integrable (F b) P) ∧
      (∀ k : ℕ, ∫ ω, F (k + 2) ω ∂P ≤ (lam ^ 2 * L₁ / 2) * (lam * L₂) ^ k) ∧
      Summable (fun b : ℕ ↦ ∫ ω, ‖F b ω‖ ∂P) ∧
      Summable (fun k : ℕ ↦ ∫ ω, ‖F (k + 2) ω‖ ∂P) := by
  intro F
  have hY_int : Integrable Y P :=
    integrable_of_aestronglyMeasurable_norm_sq hY (hmom 2 le_rfl).1
  have hF_int (b : ℕ) : Integrable (F b) P := by
    cases b with
    | zero => simp [F]
    | succ b =>
      cases b with
      | zero => simpa [F] using hY_int.norm.const_mul lam
      | succ k =>
        have hrew : F (k + 2) =
            fun ω ↦ (lam ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) * ‖Y ω‖ ^ (k + 2) := by
          ext ω; simp only [F, mul_pow]; ring
        rw [hrew]
        exact (hmom (k + 2) (by omega)).1.const_mul _
  have htail_le (k : ℕ) : ∫ ω, F (k + 2) ω ∂P ≤ (lam ^ 2 * L₁ / 2) * (lam * L₂) ^ k := by
    have hrew : F (k + 2) =
        fun ω ↦ (lam ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) * ‖Y ω‖ ^ (k + 2) := by
      ext ω; simp only [F, mul_pow]; ring
    rw [hrew, integral_const_mul]
    have hmk := (hmom (k + 2) (by omega)).2
    simp only [Nat.add_sub_cancel] at hmk
    have hfac_pos : (0 : ℝ) < (Nat.factorial (k + 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    refine (mul_le_mul_of_nonneg_left hmk (by positivity)).trans_eq ?_
    rw [pow_add, mul_pow]
    field_simp [hfac_pos.ne']
  have htail_norm (k : ℕ) :
      ∫ ω, ‖F (k + 2) ω‖ ∂P ≤ (lam ^ 2 * L₁ / 2) * (lam * L₂) ^ k := by
    simpa only [Real.norm_of_nonneg (show 0 ≤ F (k + 2) _ by positivity)] using htail_le k
  have hsum_tail : Summable (fun k : ℕ ↦ ∫ ω, ‖F (k + 2) ω‖ ∂P) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) htail_norm
      ((summable_geometric_of_lt_one (mul_nonneg hlam0 hL₂) hlam_lt).mul_left _)
  exact ⟨hF_int, htail_le, (summable_nat_add_iff 2).mp hsum_tail, hsum_tail⟩

/-- Exponential-norm integrability under the Bernstein moment growth condition when `0 ≤ lam` and
`lam * L₂ < 1`. -/
theorem integrable_exp_mul_norm_of_bernstein_moment
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → H} {L₁ L₂ lam : ℝ}
    (hY : AEStronglyMeasurable Y P) (hL₂ : 0 ≤ L₂)
    (hmom : ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖Y ω‖ ^ b) P ∧
        ∫ ω, ‖Y ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * L₁ * L₂ ^ (b - 2))
    (hlam0 : 0 ≤ lam) (hlam_lt : lam * L₂ < 1) :
    Integrable (fun ω ↦ Real.exp (lam * ‖Y ω‖)) P := by
  let F : ℕ → Ω → ℝ := fun b ω ↦ (lam * ‖Y ω‖) ^ b / (Nat.factorial b : ℝ)
  obtain ⟨hF_int, _, hsum_all, _⟩ := bernstein_series_step hY hL₂ hmom hlam0 hlam_lt
  have hF_nn (b : ℕ) (ω : Ω) : 0 ≤ F b ω := by positivity
  have hexp_meas : AEStronglyMeasurable (fun ω ↦ Real.exp (lam * ‖Y ω‖)) P :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).comp_aestronglyMeasurable
      hY
  have hfin_lt : ∫⁻ ω, ‖Real.exp (lam * ‖Y ω‖)‖ₑ ∂P < ⊤ := by
    have hpt (ω : Ω) : ‖Real.exp (lam * ‖Y ω‖)‖ₑ = ∑' b : ℕ, ENNReal.ofReal (F b ω) := by
      have hs := hasSum_real_exp_series (lam * ‖Y ω‖)
      rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le, ← hs.tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun b ↦ hF_nn b ω) hs.summable]
    have h_eq : ∫⁻ ω, ‖Real.exp (lam * ‖Y ω‖)‖ₑ ∂P =
        ENNReal.ofReal (∑' b : ℕ, ∫ ω, ‖F b ω‖ ∂P) := by
      simp_rw [hpt]
      rw [lintegral_tsum fun b ↦ (hF_int b).aestronglyMeasurable.aemeasurable.ennreal_ofReal,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_all]
      refine tsum_congr fun b ↦ ?_
      rw [show (fun ω ↦ ‖F b ω‖) = F b from funext fun ω ↦ Real.norm_of_nonneg (hF_nn b ω)]
      exact (ofReal_integral_eq_lintegral_ofReal (hF_int b)
        (ae_of_all _ fun ω ↦ hF_nn b ω)).symm
    rw [h_eq]
    exact ENNReal.ofReal_lt_top
  exact ⟨hexp_meas, hfin_lt⟩

/-- Expectation bound for `Real.exp (lam * ‖Y ω‖) - 1 - lam * ‖Y ω‖` under the Bernstein moment
growth condition when `0 ≤ lam` and `lam * L₂ < 1`. -/
theorem integral_exp_mul_norm_sub_one_sub_le
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → H} {L₁ L₂ lam : ℝ}
    (hY : AEStronglyMeasurable Y P) (hL₂ : 0 ≤ L₂)
    (hmom : ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖Y ω‖ ^ b) P ∧
        ∫ ω, ‖Y ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * L₁ * L₂ ^ (b - 2))
    (hlam0 : 0 ≤ lam) (hlam_lt : lam * L₂ < 1) :
    Integrable (fun ω ↦ Real.exp (lam * ‖Y ω‖) - 1 - lam * ‖Y ω‖) P ∧
      ∫ ω, (Real.exp (lam * ‖Y ω‖) - 1 - lam * ‖Y ω‖) ∂P ≤
        lam ^ 2 * L₁ / (2 * (1 - lam * L₂)) := by
  let F : ℕ → Ω → ℝ := fun b ω ↦ (lam * ‖Y ω‖) ^ b / (Nat.factorial b : ℝ)
  obtain ⟨hF_int, htail_le, _, hsum_tail⟩ := bernstein_series_step hY hL₂ hmom hlam0 hlam_lt
  have hY_int : Integrable Y P :=
    integrable_of_aestronglyMeasurable_norm_sq hY (hmom 2 le_rfl).1
  have hrem_int : Integrable (fun ω ↦ Real.exp (lam * ‖Y ω‖) - 1 - lam * ‖Y ω‖) P :=
    ((integrable_exp_mul_norm_of_bernstein_moment hY hL₂ hmom hlam0 hlam_lt).sub
      (integrable_const (1 : ℝ))).sub (hY_int.norm.const_mul lam)
  have htsum_eq (ω : Ω) :
      Real.exp (lam * ‖Y ω‖) - 1 - lam * ‖Y ω‖ = ∑' k : ℕ, F (k + 2) ω := by
    have hs := hasSum_real_exp_series (lam * ‖Y ω‖)
    have hsplit := hs.summable.sum_add_tsum_nat_add 2
    rw [hs.tsum_eq] at hsplit
    have h01 : ∑ i ∈ Finset.range 2, (lam * ‖Y ω‖) ^ i / (Nat.factorial i : ℝ) =
        1 + lam * ‖Y ω‖ := by
      simp [Finset.sum_range_succ]
    dsimp only [F]; linarith
  have h_int_eq :
      ∑' k : ℕ, ∫ ω, F (k + 2) ω ∂P = ∫ ω, (Real.exp (lam * ‖Y ω‖) - 1 - lam * ‖Y ω‖) ∂P := by
    simp_rw [htsum_eq]
    exact integral_tsum_of_summable_integral_norm (fun k ↦ hF_int (k + 2)) hsum_tail
  have hsum_tail_val : Summable (fun k : ℕ ↦ ∫ ω, F (k + 2) ω ∂P) :=
    hsum_tail.congr fun k ↦
      integral_congr_ae (ae_of_all _ fun ω ↦ Real.norm_of_nonneg (by positivity))
  have htsum_le : ∑' k : ℕ, ∫ ω, F (k + 2) ω ∂P ≤
      ∑' k : ℕ, (lam ^ 2 * L₁ / 2) * (lam * L₂) ^ k :=
    hsum_tail_val.tsum_le_tsum htail_le
      ((summable_geometric_of_lt_one (mul_nonneg hlam0 hL₂) hlam_lt).mul_left _)
  have hgeom_eq : ∑' k : ℕ, (lam ^ 2 * L₁ / 2) * (lam * L₂) ^ k =
      lam ^ 2 * L₁ / (2 * (1 - lam * L₂)) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hlam0 hL₂) hlam_lt]
    field_simp [(sub_pos.mpr hlam_lt).ne']
  exact ⟨hrem_int, by linarith⟩

/-- Single-step expected potential contraction for a zero-mean Hilbert-space random vector under the
Bernstein moment growth condition (`0 < eps`, `0 ≤ lam`, `lam * L₂ < 1`). -/
theorem integral_hilbertCoshPot_add_le
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → H}
    {eps L₁ L₂ lam : ℝ} (heps : 0 < eps) (hY : AEStronglyMeasurable Y P)
    (hmean : ∫ ω, Y ω ∂P = 0) (hL₂ : 0 ≤ L₂)
    (hmom : ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖Y ω‖ ^ b) P ∧
        ∫ ω, ‖Y ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * L₁ * L₂ ^ (b - 2))
    (hlam0 : 0 ≤ lam) (hlam_lt : lam * L₂ < 1) (x : H) :
    Integrable (fun ω ↦ hilbertCoshPot eps lam (x + Y ω)) P ∧
      ∫ ω, hilbertCoshPot eps lam (x + Y ω) ∂P ≤
        hilbertCoshPot eps lam x * Real.exp (lam ^ 2 * L₁ / (2 * (1 - lam * L₂))) := by
  let a : ℝ := hilbertCoshPot eps lam x
  let c : ℝ :=
    (Real.sinh (Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x‖ ^ 2)) /
      Real.sqrt (eps ^ 2 + lam ^ 2 * ‖x‖ ^ 2)) * lam ^ 2
  let U : Ω → ℝ := fun ω ↦ a + c * ⟪x, Y ω⟫_ℝ + a * (Real.exp (lam * ‖Y ω‖) - 1 - lam * ‖Y ω‖)
  have hY_int : Integrable Y P :=
    integrable_of_aestronglyMeasurable_norm_sq hY (hmom 2 le_rfl).1
  have hinner_int : Integrable (fun ω ↦ ⟪x, Y ω⟫_ℝ) P := (innerSL ℝ x).integrable_comp hY_int
  have hinner_eq : ∫ ω, ⟪x, Y ω⟫_ℝ ∂P = 0 := by
    simpa [innerSL_apply_apply, hmean] using
      ContinuousLinearMap.integral_comp_comm (innerSL ℝ x) hY_int
  have hrem := integral_exp_mul_norm_sub_one_sub_le hY hL₂ hmom hlam0 hlam_lt
  have hU_int : Integrable U P :=
    (((integrable_const a).add (hinner_int.const_mul c)).add (hrem.1.const_mul a))
  have hf_meas : AEStronglyMeasurable (fun ω ↦ hilbertCoshPot eps lam (x + Y ω)) P :=
    ((continuous_hilbertCoshPot eps lam).comp
      (continuous_const.add continuous_id)).comp_aestronglyMeasurable hY
  have hpt : ∀ ω, hilbertCoshPot eps lam (x + Y ω) ≤ U ω := fun ω ↦ by
    simpa [U, a, c, abs_of_nonneg hlam0] using hilbertCoshPot_add_le heps lam x (Y ω)
  have hf_int : Integrable (fun ω ↦ hilbertCoshPot eps lam (x + Y ω)) P :=
    hU_int.mono' hf_meas (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hilbertCoshPot_pos _ _ _).le]; exact hpt ω)
  have hU_integral : ∫ ω, U ω ∂P =
      a * (1 + ∫ ω, (Real.exp (lam * ‖Y ω‖) - 1 - lam * ‖Y ω‖) ∂P) := by
    have h1 : Integrable (fun ω ↦ a + c * ⟪x, Y ω⟫_ℝ) P :=
      (integrable_const a).add (hinner_int.const_mul c)
    rw [integral_add h1 (hrem.1.const_mul a),
      integral_add (integrable_const a) (hinner_int.const_mul c), integral_const_mul,
      integral_const_mul, hinner_eq, mul_zero, add_zero, integral_const, smul_eq_mul,
      probReal_univ, one_mul]
    ring
  refine ⟨hf_int, ?_⟩
  calc ∫ ω, hilbertCoshPot eps lam (x + Y ω) ∂P
      ≤ ∫ ω, U ω ∂P := integral_mono hf_int hU_int hpt
    _ = a * (1 + ∫ ω, (Real.exp (lam * ‖Y ω‖) - 1 - lam * ‖Y ω‖) ∂P) := hU_integral
    _ ≤ a * (1 + lam ^ 2 * L₁ / (2 * (1 - lam * L₂))) := by
        gcongr; exacts [(hilbertCoshPot_pos _ _ _).le, hrem.2]
    _ = a * (lam ^ 2 * L₁ / (2 * (1 - lam * L₂)) + 1) := by ring
    _ ≤ a * Real.exp (lam ^ 2 * L₁ / (2 * (1 - lam * L₂))) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hilbertCoshPot_pos _ _ _).le

end SingleStep

/-! ### 3. Independent-sum potential induction and Bosq tail bounds -/

section IndependentSums

private lemma indepFun_integral_hilbertCoshPot_add_le
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → H} {eps v L₂ lam M : ℝ}
    (hUV : IndepFun U V P) (heps : 0 < eps) (hU : AEStronglyMeasurable U P)
    (hV : AEStronglyMeasurable V P) (hV_mean : ∫ ω, V ω ∂P = 0) (hL₂ : 0 ≤ L₂)
    (hV_mom : ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖V ω‖ ^ b) P ∧
        ∫ ω, ‖V ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * v * L₂ ^ (b - 2))
    (hlam0 : 0 ≤ lam) (hlam_lt : lam * L₂ < 1)
    (hU_int : Integrable (fun ω ↦ hilbertCoshPot eps lam (U ω)) P)
    (hU_le : ∫ ω, hilbertCoshPot eps lam (U ω) ∂P ≤ M) :
    Integrable (fun ω ↦ hilbertCoshPot eps lam (U ω + V ω)) P ∧
      ∫ ω, hilbertCoshPot eps lam (U ω + V ω) ∂P ≤
        Real.exp (lam ^ 2 * v / (2 * (1 - lam * L₂))) * M := by
  let g : H × H → ℝ := fun p ↦ hilbertCoshPot eps lam (p.1 + p.2)
  let ge : H × H → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (g p)
  have hg_cont : Continuous g := (continuous_hilbertCoshPot eps lam).comp continuous_add
  have hge_meas : Measurable ge := ENNReal.continuous_ofReal.measurable.comp hg_cont.measurable
  have hsum_meas : AEStronglyMeasurable (fun ω ↦ hilbertCoshPot eps lam (U ω + V ω)) P :=
    (continuous_hilbertCoshPot eps lam).comp_aestronglyMeasurable (hU.add hV)
  have hge_eq (ω : Ω) : ‖hilbertCoshPot eps lam (U ω + V ω)‖ₑ = ge (U ω, V ω) := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hilbertCoshPot_pos _ _ _).le]
  have hU_aem : AEMeasurable U P := hU.aemeasurable
  have hV_aem : AEMeasurable V P := hV.aemeasurable
  have hU_map_int : Integrable (fun u ↦ hilbertCoshPot eps lam u) (P.map U) :=
    (integrable_map_measure (continuous_hilbertCoshPot eps lam).aestronglyMeasurable
      hU_aem).mpr hU_int
  have h_inner (u : H) : ∫⁻ w, ge (u, w) ∂(P.map V) ≤
      ENNReal.ofReal (Real.exp (lam ^ 2 * v / (2 * (1 - lam * L₂)))) *
        ENNReal.ofReal (hilbertCoshPot eps lam u) := by
    have hstep := integral_hilbertCoshPot_add_le heps hV hV_mean hL₂ hV_mom hlam0 hlam_lt u
    calc ∫⁻ w, ge (u, w) ∂(P.map V)
        = ∫⁻ ω, ENNReal.ofReal (hilbertCoshPot eps lam (u + V ω)) ∂P :=
          lintegral_map' (hge_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable hV_aem
      _ = ENNReal.ofReal (∫ ω, hilbertCoshPot eps lam (u + V ω) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hstep.1
            (ae_of_all _ fun _ ↦ (hilbertCoshPot_pos _ _ _).le)).symm
      _ ≤ ENNReal.ofReal (hilbertCoshPot eps lam u *
            Real.exp (lam ^ 2 * v / (2 * (1 - lam * L₂)))) :=
          ENNReal.ofReal_le_ofReal hstep.2
      _ = ENNReal.ofReal (Real.exp (lam ^ 2 * v / (2 * (1 - lam * L₂)))) *
            ENNReal.ofReal (hilbertCoshPot eps lam u) := by
          rw [mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have h_lintegral_le :
      ∫⁻ ω, ‖hilbertCoshPot eps lam (U ω + V ω)‖ₑ ∂P ≤
        ENNReal.ofReal (Real.exp (lam ^ 2 * v / (2 * (1 - lam * L₂))) * M) := by
    calc ∫⁻ ω, ‖hilbertCoshPot eps lam (U ω + V ω)‖ₑ ∂P
        = ∫⁻ ω, ge (U ω, V ω) ∂P := lintegral_congr hge_eq
      _ = ∫⁻ p, ge p ∂(P.map (fun ω ↦ (U ω, V ω))) :=
          (lintegral_map' hge_meas.aemeasurable (hU_aem.prodMk hV_aem)).symm
      _ = ∫⁻ p, ge p ∂((P.map U).prod (P.map V)) := by
          rw [hUV.map_prod_eq_prod_map_map hU_aem hV_aem]
      _ = ∫⁻ u, ∫⁻ w, ge (u, w) ∂(P.map V) ∂(P.map U) := lintegral_prod _ hge_meas.aemeasurable
      _ ≤ ∫⁻ u, ENNReal.ofReal (Real.exp (lam ^ 2 * v / (2 * (1 - lam * L₂)))) *
            ENNReal.ofReal (hilbertCoshPot eps lam u) ∂(P.map U) := lintegral_mono h_inner
      _ = ENNReal.ofReal (Real.exp (lam ^ 2 * v / (2 * (1 - lam * L₂)))) *
            ∫⁻ u, ENNReal.ofReal (hilbertCoshPot eps lam u) ∂(P.map U) :=
          lintegral_const_mul _ (ENNReal.continuous_ofReal.measurable.comp
            (continuous_hilbertCoshPot eps lam).measurable)
      _ = ENNReal.ofReal (Real.exp (lam ^ 2 * v / (2 * (1 - lam * L₂)))) *
            ENNReal.ofReal (∫ u, hilbertCoshPot eps lam u ∂(P.map U)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hU_map_int
            (ae_of_all _ fun _ ↦ (hilbertCoshPot_pos _ _ _).le)]
      _ = ENNReal.ofReal (Real.exp (lam ^ 2 * v / (2 * (1 - lam * L₂)))) *
            ENNReal.ofReal (∫ ω, hilbertCoshPot eps lam (U ω) ∂P) := by
          rw [integral_map hU_aem (continuous_hilbertCoshPot eps lam).aestronglyMeasurable]
      _ ≤ ENNReal.ofReal (Real.exp (lam ^ 2 * v / (2 * (1 - lam * L₂)))) * ENNReal.ofReal M := by
          gcongr
      _ = ENNReal.ofReal (Real.exp (lam ^ 2 * v / (2 * (1 - lam * L₂))) * M) :=
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  have hint : Integrable (fun ω ↦ hilbertCoshPot eps lam (U ω + V ω)) P :=
    ⟨hsum_meas, h_lintegral_le.trans_lt ENNReal.ofReal_lt_top⟩
  have hM_nn : 0 ≤ M := (integral_nonneg fun _ ↦ (hilbertCoshPot_pos _ _ _).le).trans hU_le
  have hle_enn : ENNReal.ofReal (∫ ω, hilbertCoshPot eps lam (U ω + V ω) ∂P) ≤
      ENNReal.ofReal (Real.exp (lam ^ 2 * v / (2 * (1 - lam * L₂))) * M) := by
    calc ENNReal.ofReal (∫ ω, hilbertCoshPot eps lam (U ω + V ω) ∂P)
        = ∫⁻ ω, ENNReal.ofReal (hilbertCoshPot eps lam (U ω + V ω)) ∂P :=
          ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun _ ↦ (hilbertCoshPot_pos _ _ _).le)
      _ = ∫⁻ ω, ‖hilbertCoshPot eps lam (U ω + V ω)‖ₑ ∂P :=
          lintegral_congr fun ω ↦ by
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hilbertCoshPot_pos _ _ _).le]
      _ ≤ ENNReal.ofReal (Real.exp (lam ^ 2 * v / (2 * (1 - lam * L₂))) * M) := h_lintegral_le
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le hM_nn)).mp hle_enn⟩

private lemma integral_hilbertCoshPot_sum_all_le
    {Ω κ H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {Y : κ → Ω → H} (t : Finset κ) {eps L₂ lam : ℝ} {v : κ → ℝ}
    (h_indep : iIndepFun Y P) (heps : 0 < eps)
    (h_meas : ∀ i, AEStronglyMeasurable (Y i) P) (h_mean : ∀ i, ∫ ω, Y i ω ∂P = 0)
    (hL₂ : 0 ≤ L₂)
    (hmom : ∀ i, ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖Y i ω‖ ^ b) P ∧
        ∫ ω, ‖Y i ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * v i * L₂ ^ (b - 2))
    (hlam0 : 0 ≤ lam) (hlam_lt : lam * L₂ < 1) :
    Integrable (fun ω ↦ hilbertCoshPot eps lam (∑ i ∈ t, Y i ω)) P ∧
      ∫ ω, hilbertCoshPot eps lam (∑ i ∈ t, Y i ω) ∂P ≤
        Real.cosh eps * Real.exp (lam ^ 2 * (∑ i ∈ t, v i) / (2 * (1 - lam * L₂))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, hilbertCoshPot_zero, mul_zero, zero_div, Real.exp_zero, mul_one]
    exact ⟨integrable_const _, by simp⟩
  | insert a u ha ih =>
    have hUV : IndepFun (fun ω ↦ ∑ i ∈ u, Y i ω) (Y a) P := by
      have h := h_indep.indepFun_finsetSum_of_notMem₀ (fun i ↦ (h_meas i).aemeasurable) ha
      convert h using 1; ext ω; exact (Finset.sum_apply ω u Y).symm
    have hstep := indepFun_integral_hilbertCoshPot_add_le hUV heps
      (Finset.aestronglyMeasurable_fun_sum u fun i _ ↦ h_meas i) (h_meas a)
      (h_mean a) hL₂ (hmom a) hlam0 hlam_lt ih.1 ih.2
    simp_rw [Finset.sum_insert ha, add_comm (Y a _)]
    refine ⟨hstep.1, hstep.2.trans_eq ?_⟩
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring

private lemma integral_hilbertCoshPot_sum_var_le
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {X : ι → Ω → H} {s : Finset ι} {eps L₂ lam : ℝ} {v : ι → ℝ}
    (h_indep : iIndepFun X P) (heps : 0 < eps)
    (h_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hL₂ : 0 ≤ L₂)
    (hmom : ∀ i ∈ s, ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖X i ω‖ ^ b) P ∧
        ∫ ω, ‖X i ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * v i * L₂ ^ (b - 2))
    (hlam0 : 0 ≤ lam) (hlam_lt : lam * L₂ < 1) :
    Integrable (fun ω ↦ hilbertCoshPot eps lam (∑ i ∈ s, X i ω)) P ∧
      ∫ ω, hilbertCoshPot eps lam (∑ i ∈ s, X i ω) ∂P ≤
        Real.cosh eps * Real.exp (lam ^ 2 * (∑ i ∈ s, v i) / (2 * (1 - lam * L₂))) := by
  have hY := integral_hilbertCoshPot_sum_all_le (Y := fun i : ↥s ↦ X i.1)
    s.attach (v := fun i : ↥s ↦ v i.1)
    (h_indep.precomp Subtype.val_injective) heps (fun i ↦ h_meas i.1 i.2)
    (fun i ↦ h_mean i.1 i.2) hL₂ (fun i ↦ hmom i.1 i.2) hlam0 hlam_lt
  have hfun :
      (fun ω ↦ hilbertCoshPot eps lam (∑ i ∈ s.attach, X i.1 ω)) =
        fun ω ↦ hilbertCoshPot eps lam (∑ i ∈ s, X i ω) :=
    funext fun ω ↦ congrArg (hilbertCoshPot eps lam) (Finset.sum_attach s fun i ↦ X i ω)
  rwa [hfun, Finset.sum_attach s v] at hY

private lemma integral_exp_mul_norm_sum_var_le
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {X : ι → Ω → H} {s : Finset ι} {L₂ lam : ℝ} {v : ι → ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hL₂ : 0 ≤ L₂)
    (hmom : ∀ i ∈ s, ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖X i ω‖ ^ b) P ∧
        ∫ ω, ‖X i ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * v i * L₂ ^ (b - 2))
    (hlam0 : 0 ≤ lam) (hlam_lt : lam * L₂ < 1) :
    Integrable (fun ω ↦ Real.exp (lam * ‖∑ i ∈ s, X i ω‖)) P ∧
      ∫ ω, Real.exp (lam * ‖∑ i ∈ s, X i ω‖) ∂P ≤
        2 * Real.exp (lam ^ 2 * (∑ i ∈ s, v i) / (2 * (1 - lam * L₂))) := by
  have hpot1 := integral_hilbertCoshPot_sum_var_le h_indep one_pos h_meas h_mean hL₂ hmom hlam0
    hlam_lt
  have hexp_meas : AEStronglyMeasurable (fun ω ↦ Real.exp (lam * ‖∑ i ∈ s, X i ω‖)) P :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum s h_meas)
  have hint : Integrable (fun ω ↦ Real.exp (lam * ‖∑ i ∈ s, X i ω‖)) P :=
    (hpot1.1.const_mul 2).mono' hexp_meas (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact exp_mul_norm_le_two_mul_hilbertCoshPot hlam0 1 _)
  have h_eps_bound (eps : ℝ) (heps : 0 < eps) :
      ∫ ω, Real.exp (lam * ‖∑ i ∈ s, X i ω‖) ∂P ≤
        2 * (Real.cosh eps * Real.exp (lam ^ 2 * (∑ i ∈ s, v i) / (2 * (1 - lam * L₂)))) := by
    have hpot := integral_hilbertCoshPot_sum_var_le h_indep heps h_meas h_mean hL₂ hmom hlam0
      hlam_lt
    calc ∫ ω, Real.exp (lam * ‖∑ i ∈ s, X i ω‖) ∂P
        ≤ ∫ ω, 2 * hilbertCoshPot eps lam (∑ i ∈ s, X i ω) ∂P :=
          integral_mono hint (hpot.1.const_mul 2)
            fun ω ↦ exp_mul_norm_le_two_mul_hilbertCoshPot hlam0 eps _
      _ = 2 * ∫ ω, hilbertCoshPot eps lam (∑ i ∈ s, X i ω) ∂P := integral_const_mul _ _
      _ ≤ 2 * (Real.cosh eps * Real.exp (lam ^ 2 * (∑ i ∈ s, v i) / (2 * (1 - lam * L₂)))) :=
          mul_le_mul_of_nonneg_left hpot.2 zero_le_two
  have h_tendsto :
      Tendsto (fun eps : ℝ ↦
        2 * (Real.cosh eps * Real.exp (lam ^ 2 * (∑ i ∈ s, v i) / (2 * (1 - lam * L₂)))))
        (𝓝[>] (0 : ℝ))
        (𝓝 (2 * Real.exp (lam ^ 2 * (∑ i ∈ s, v i) / (2 * (1 - lam * L₂))))) := by
    have hc : Continuous (fun eps : ℝ ↦
        2 * (Real.cosh eps * Real.exp (lam ^ 2 * (∑ i ∈ s, v i) / (2 * (1 - lam * L₂))))) := by
      fun_prop
    simpa [Real.cosh_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ⟨hint, ge_of_tendsto h_tendsto (eventually_nhdsWithin_of_forall h_eps_bound)⟩

private lemma measureReal_norm_sum_ge_le_of_exp_bound
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {P : Measure Ω} [IsFiniteMeasure P] {S : Ω → H} {lam t M : ℝ}
    (hlam : 0 ≤ lam) (hint : Integrable (fun ω ↦ Real.exp (lam * ‖S ω‖)) P)
    (hint_le : ∫ ω, Real.exp (lam * ‖S ω‖) ∂P ≤ M) :
    P.real {ω | t ≤ ‖S ω‖} ≤ Real.exp (-lam * t) * M := by
  have hsub : {ω | t ≤ ‖S ω‖} ⊆ {ω | Real.exp (lam * t) ≤ Real.exp (lam * ‖S ω‖)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun _ ↦ (Real.exp_pos _).le) hint (Real.exp (lam * t))
  have h1 : Real.exp (lam * t) * P.real {ω | t ≤ ‖S ω‖} ≤ M :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (hmarkov.trans hint_le)
  simpa [div_eq_inv_mul, ← Real.exp_neg, neg_mul] using
    (le_div_iff₀' (Real.exp_pos (lam * t))).mpr h1

/-- Inductive smoothed hyperbolic-cosine potential MGF bound for sums of mutually independent
zero-mean Hilbert-space random vectors satisfying the Bernstein moment growth condition
(`0 < eps`, `0 ≤ lam`, `lam * L₂ < 1`). -/
theorem iIndepFun.integral_hilbertCoshPot_sum_le
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {X : ι → Ω → H} {s : Finset ι} {eps L₁ L₂ lam : ℝ}
    (h_indep : iIndepFun X P) (heps : 0 < eps)
    (h_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hL₂ : 0 ≤ L₂)
    (hmom : ∀ i ∈ s, ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖X i ω‖ ^ b) P ∧
        ∫ ω, ‖X i ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * L₁ * L₂ ^ (b - 2))
    (hlam0 : 0 ≤ lam) (hlam_lt : lam * L₂ < 1) :
    Integrable (fun ω ↦ hilbertCoshPot eps lam (∑ i ∈ s, X i ω)) P ∧
      ∫ ω, hilbertCoshPot eps lam (∑ i ∈ s, X i ω) ∂P ≤
        Real.cosh eps * Real.exp ((#s : ℝ) * lam ^ 2 * L₁ / (2 * (1 - lam * L₂))) := by
  have h := integral_hilbertCoshPot_sum_var_le (v := fun _ : ι ↦ L₁) h_indep heps h_meas h_mean
    hL₂ hmom hlam0 hlam_lt
  refine ⟨h.1, h.2.trans_eq ?_⟩
  simp only [Finset.sum_const, nsmul_eq_mul]; congr 2; ring

/-- Dimension-free exponential-moment bound for the norm of an independent sum of zero-mean
Hilbert-space random vectors satisfying the Bernstein moment growth condition (`0 ≤ lam` with
`lam * L₂ < 1`). -/
theorem iIndepFun.integral_exp_mul_norm_sum_le_bernstein
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {X : ι → Ω → H} {s : Finset ι} {L₁ L₂ lam : ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hL₂ : 0 ≤ L₂)
    (hmom : ∀ i ∈ s, ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖X i ω‖ ^ b) P ∧
        ∫ ω, ‖X i ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * L₁ * L₂ ^ (b - 2))
    (hlam0 : 0 ≤ lam) (hlam_lt : lam * L₂ < 1) :
    Integrable (fun ω ↦ Real.exp (lam * ‖∑ i ∈ s, X i ω‖)) P ∧
      ∫ ω, Real.exp (lam * ‖∑ i ∈ s, X i ω‖) ∂P ≤
        2 * Real.exp ((#s : ℝ) * lam ^ 2 * L₁ / (2 * (1 - lam * L₂))) := by
  have h := integral_exp_mul_norm_sum_var_le (v := fun _ : ι ↦ L₁) h_indep h_meas h_mean hL₂ hmom
    hlam0 hlam_lt
  refine ⟨h.1, h.2.trans_eq ?_⟩
  simp only [Finset.sum_const, nsmul_eq_mul]; congr 2; ring

/-- **Bosq's Hilbert-space Bernstein inequality (heterogeneous variance form).** For mutually
independent zero-mean random vectors `(X i)_{i ∈ s}` in a separable real Hilbert space satisfying
`∫ ‖X i‖ ^ b ∂P ≤ (b! / 2) * v i * L₂ ^ (b - 2)` for all `b ≥ 2` with `∑ i ∈ s, v i ≤ V`
(`0 < V`, `0 ≤ L₂`), every `t ≥ 0` satisfies
`P.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤ 2 * Real.exp (-t ^ 2 / (2 * V + 2 * L₂ * t))`. -/
theorem iIndepFun.measureReal_norm_sum_ge_le_bernstein_of_var
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {X : ι → Ω → H} {s : Finset ι} {v : ι → ℝ} {V L₂ t : ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hL₂ : 0 ≤ L₂)
    (hmom : ∀ i ∈ s, ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖X i ω‖ ^ b) P ∧
        ∫ ω, ‖X i ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * v i * L₂ ^ (b - 2))
    (hV_sum : ∑ i ∈ s, v i ≤ V) (hV_pos : 0 < V) (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤ 2 * Real.exp (-t ^ 2 / (2 * V + 2 * L₂ * t)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let lam : ℝ := t / (V + L₂ * t)
  have hden_pos : 0 < V + L₂ * t := by positivity
  have hlam0 : 0 ≤ lam := div_nonneg ht hden_pos.le
  have hlam_lt : lam * L₂ < 1 := by
    dsimp only [lam]; rw [div_mul_eq_mul_div, div_lt_one hden_pos]; linarith
  have hmgf := integral_exp_mul_norm_sum_var_le h_indep h_meas h_mean hL₂ hmom hlam0 hlam_lt
  have hmgf_le : ∫ ω, Real.exp (lam * ‖∑ i ∈ s, X i ω‖) ∂P ≤
      2 * Real.exp (lam ^ 2 * V / (2 * (1 - lam * L₂))) := by
    refine hmgf.2.trans ?_
    have hden_sub : 0 < 2 * (1 - lam * L₂) := by linarith
    gcongr
  have htail := measureReal_norm_sum_ge_le_of_exp_bound (t := t) hlam0 hmgf.1 hmgf_le
  refine htail.trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  have h1sub : 1 - lam * L₂ = V / (V + L₂ * t) := by
    dsimp only [lam]; field_simp [hden_pos.ne']; ring
  rw [h1sub]
  dsimp only [lam]; field_simp [hden_pos.ne', hV_pos.ne']; ring

/-- **Bosq's Hilbert-space Bernstein inequality for independent sums.** For a nonempty finite
family `(X i)_{i ∈ s}` of mutually independent, a.e. strongly measurable, zero-mean random vectors
in a separable real Hilbert space satisfying `∫ ‖X i‖ ^ b ∂P ≤ (b! / 2) * L₁ * L₂ ^ (b - 2)` for
all `b ≥ 2` (`0 < L₁`, `0 ≤ L₂`), every `t ≥ 0` satisfies
`P.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤ 2 * Real.exp (-t ^ 2 / (2 * (#s : ℝ) * L₁ + 2 * L₂ * t))`. -/
theorem iIndepFun.measureReal_norm_sum_ge_le_bernstein
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {X : ι → Ω → H} {s : Finset ι} {L₁ L₂ t : ℝ}
    (h_indep : iIndepFun X P) (hs : s.Nonempty)
    (h_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂)
    (hmom : ∀ i ∈ s, ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖X i ω‖ ^ b) P ∧
        ∫ ω, ‖X i ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * L₁ * L₂ ^ (b - 2))
    (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      2 * Real.exp (-t ^ 2 / (2 * (#s : ℝ) * L₁ + 2 * L₂ * t)) := by
  have hn_pos : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have h := h_indep.measureReal_norm_sum_ge_le_bernstein_of_var (v := fun _ : ι ↦ L₁)
    (V := (#s : ℝ) * L₁) h_meas h_mean hL₂ hmom (by simp [Finset.sum_const, nsmul_eq_mul])
    (mul_pos hn_pos hL₁) ht
  refine h.trans_eq ?_; congr 3; ring

/-- **Bosq's Hilbert-space Bernstein inequality for finset empirical averages.** For a nonempty
finite family `(X i)_{i ∈ s}` satisfying the Bernstein moment growth condition (`0 < L₁`, `0 ≤ L₂`),
every `δ ≥ 0` satisfies
`P.real {ω | δ ≤ ‖(#s : ℝ)⁻¹ • ∑ i ∈ s, X i ω‖} ≤`
`2 * Real.exp (-(#s : ℝ) * δ ^ 2 / (2 * L₁ + 2 * L₂ * δ))`. -/
theorem iIndepFun.measureReal_norm_finset_avg_ge_le_bernstein
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {X : ι → Ω → H} {s : Finset ι} {L₁ L₂ δ : ℝ}
    (h_indep : iIndepFun X P) (hs : s.Nonempty)
    (h_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂)
    (hmom : ∀ i ∈ s, ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖X i ω‖ ^ b) P ∧
        ∫ ω, ‖X i ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * L₁ * L₂ ^ (b - 2))
    (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ ‖(#s : ℝ)⁻¹ • ∑ i ∈ s, X i ω‖} ≤
      2 * Real.exp (-(#s : ℝ) * δ ^ 2 / (2 * L₁ + 2 * L₂ * δ)) := by
  have hn : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hset : {ω | δ ≤ ‖(#s : ℝ)⁻¹ • ∑ i ∈ s, X i ω‖} =
      {ω | (#s : ℝ) * δ ≤ ‖∑ i ∈ s, X i ω‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
    rw [inv_mul_eq_div, le_div_iff₀ hn, mul_comm]
  rw [hset]
  have htail := h_indep.measureReal_norm_sum_ge_le_bernstein hs h_meas h_mean hL₁ hL₂ hmom
    (mul_nonneg hn.le hδ)
  refine htail.trans_eq ?_
  have hden : 2 * L₁ + 2 * L₂ * δ ≠ 0 := (by positivity : 0 < 2 * L₁ + 2 * L₂ * δ).ne'
  congr 2
  field_simp [hn.ne', hden]

/-- **Bosq's Hilbert-space Bernstein inequality for `Fin n` empirical averages (`1 ≤ n`).** -/
theorem iIndepFun.measureReal_norm_avg_ge_le_bernstein
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → H} {L₁ L₂ δ : ℝ}
    (h_indep : iIndepFun X P) (hn : 1 ≤ n)
    (h_meas : ∀ i, AEStronglyMeasurable (X i) P)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0) (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂)
    (hmom : ∀ i, ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖X i ω‖ ^ b) P ∧
        ∫ ω, ‖X i ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * L₁ * L₂ ^ (b - 2))
    (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖} ≤
      2 * Real.exp (-(n : ℝ) * δ ^ 2 / (2 * L₁ + 2 * L₂ * δ)) := by
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fin.pos_iff_nonempty.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  simpa using h_indep.measureReal_norm_finset_avg_ge_le_bernstein (s := Finset.univ) hs
    (fun i _ ↦ h_meas i) (fun i _ ↦ h_mean i) hL₁ hL₂ (fun i _ ↦ hmom i) hδ

end IndependentSums

/-! ### 4. Moment-condition criteria -/

end ProbabilityTheory

namespace MeasureTheory.Integrable

/-- Bounded-norm Bernstein moment condition: on a finite measure space, if `‖X ω‖ ≤ M` a.e.
(`0 ≤ M`) and `∫ ω, ‖X ω‖ ^ 2 ∂P ≤ L₁`, then `‖X‖ ^ b` is `P`-integrable and satisfies
`∫ ω, ‖X ω‖ ^ b ∂P ≤ (b! / 2) * L₁ * M ^ (b - 2)` for every `b ≥ 2`. -/
theorem bernstein_moment_of_norm_le {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → H} {M L₁ : ℝ}
    (hX : Integrable X P) (hM : 0 ≤ M) (hb : ∀ᵐ ω ∂P, ‖X ω‖ ≤ M)
    (hL₁ : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ L₁) :
    ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖X ω‖ ^ b) P ∧
        ∫ ω, ‖X ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * L₁ * M ^ (b - 2) := by
  intro b hb2
  have h_int_b : Integrable (fun ω ↦ ‖X ω‖ ^ b) P :=
    (integrable_const (M ^ b)).mono' (hX.aestronglyMeasurable.norm.pow b)
      (hb.mono fun _ hω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hω b)
  have h_int_2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P :=
    (integrable_const (M ^ 2)).mono' (hX.aestronglyMeasurable.norm.pow 2)
      (hb.mono fun _ hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
  have hpt : ∀ᵐ ω ∂P, ‖X ω‖ ^ b ≤ M ^ (b - 2) * ‖X ω‖ ^ 2 := by
    filter_upwards [hb] with ω hω
    calc ‖X ω‖ ^ b = ‖X ω‖ ^ (b - 2) * ‖X ω‖ ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel hb2]
      _ ≤ M ^ (b - 2) * ‖X ω‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hω (b - 2)) (sq_nonneg _)
  have hL₁_nn : 0 ≤ L₁ := (integral_nonneg fun _ ↦ sq_nonneg _).trans hL₁
  have hfac_ge : (1 : ℝ) ≤ (Nat.factorial b : ℝ) / 2 := by
    rw [le_div_iff₀ zero_lt_two, one_mul]
    exact_mod_cast (by simpa using Nat.factorial_le hb2 : 2 ≤ Nat.factorial b)
  refine ⟨h_int_b, ?_⟩
  calc ∫ ω, ‖X ω‖ ^ b ∂P
      ≤ ∫ ω, M ^ (b - 2) * ‖X ω‖ ^ 2 ∂P := integral_mono_ae h_int_b (h_int_2.const_mul _) hpt
    _ = M ^ (b - 2) * ∫ ω, ‖X ω‖ ^ 2 ∂P := integral_const_mul _ _
    _ ≤ M ^ (b - 2) * L₁ := mul_le_mul_of_nonneg_left hL₁ (pow_nonneg hM _)
    _ ≤ ((Nat.factorial b : ℝ) / 2) * (L₁ * M ^ (b - 2)) := by
        rw [mul_comm (M ^ (b - 2)) L₁]
        exact le_mul_of_one_le_left (mul_nonneg hL₁_nn (pow_nonneg hM _)) hfac_ge
    _ = (Nat.factorial b : ℝ) / 2 * L₁ * M ^ (b - 2) := by ring

/-- Bounded-norm Bernstein moment condition on a probability space using `L₁ = M ^ 2` and
`L₂ = M`. -/
theorem bernstein_moment_of_norm_le_sq {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → H} {M : ℝ}
    (hX : Integrable X P) (hM : 0 ≤ M) (hb : ∀ᵐ ω ∂P, ‖X ω‖ ≤ M) :
    ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖X ω‖ ^ b) P ∧
        ∫ ω, ‖X ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * M ^ 2 * M ^ (b - 2) := by
  have h_int_2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P :=
    (integrable_const (M ^ 2)).mono' (hX.aestronglyMeasurable.norm.pow 2)
      (hb.mono fun _ hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
  have hL₁ : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ M ^ 2 := by
    have hle : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ ∫ _ : Ω, M ^ 2 ∂P :=
      integral_mono_ae h_int_2 (integrable_const _)
        (hb.mono fun _ hω ↦ pow_le_pow_left₀ (norm_nonneg _) hω 2)
    simpa using hle
  exact hX.bernstein_moment_of_norm_le hM hb hL₁

end MeasureTheory.Integrable

namespace ProbabilityTheory

private lemma sq_integral_mul_le_integral_sq_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → ℝ}
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) (hg2 : Integrable (fun ω ↦ g ω ^ 2) P)
    (hfg : Integrable (fun ω ↦ f ω * g ω) P) :
    (∫ ω, f ω * g ω ∂P) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂P) * ∫ ω, g ω ^ 2 ∂P := by
  set a : ℝ := ∫ ω, f ω ^ 2 ∂P
  set b : ℝ := ∫ ω, g ω ^ 2 ∂P
  set c : ℝ := ∫ ω, f ω * g ω ∂P
  have hb_nn : 0 ≤ b := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ a - 2 * c * t + b * t ^ 2 := by
    have h0 : 0 ≤ ∫ ω, (f ω - t * g ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hid : (fun ω ↦ (f ω - t * g ω) ^ 2) =
        fun ω ↦ (f ω ^ 2 - 2 * t * (f ω * g ω)) + t ^ 2 * g ω ^ 2 := by ext ω; ring
    rw [hid] at h0
    have hsplit : ∫ ω, (f ω ^ 2 - 2 * t * (f ω * g ω)) + t ^ 2 * g ω ^ 2 ∂P =
        a - 2 * c * t + b * t ^ 2 := by
      have hmul : Integrable (fun ω ↦ 2 * t * (f ω * g ω)) P := hfg.const_mul (2 * t)
      have hsub : Integrable (fun ω ↦ f ω ^ 2 - 2 * t * (f ω * g ω)) P := hf2.sub hmul
      have hsq : Integrable (fun ω ↦ t ^ 2 * g ω ^ 2) P := hg2.const_mul (t ^ 2)
      rw [integral_add hsub hsq, integral_sub hf2 hmul, integral_const_mul, integral_const_mul]
      dsimp only [a, b, c]; ring
    linarith
  rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
  · have hc0 : c = 0 := by
      by_contra hne
      have hbad := hquad ((a + 1) / (2 * c))
      rw [← hb0, zero_mul, add_zero, show 2 * c * ((a + 1) / (2 * c)) = a + 1 by field_simp [hne]]
        at hbad
      linarith
    rw [hc0, ← hb0]; norm_num
  · have hmul := mul_le_mul_of_nonneg_left (hquad (c / b)) hb_pos.le
    have hid : b * (a - 2 * c * (c / b) + b * (c / b) ^ 2) = a * b - c ^ 2 := by
      field_simp [hb_pos.ne']; ring
    linarith

/-- Bridges factorial-type moment bounds `∫ ‖X‖ ^ b ∂P ≤ C * R ^ b * b!` (`b ≥ 2`) to the
standard Bernstein moment growth condition with `L₁ = 2 * C * R ^ 2` and `L₂ = R`. -/
theorem bernstein_moment_of_factorial_le {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {P : Measure Ω} {X : Ω → H} {C R : ℝ}
    (hmom : ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖X ω‖ ^ b) P ∧
        ∫ ω, ‖X ω‖ ^ b ∂P ≤ C * R ^ b * (Nat.factorial b : ℝ)) :
    ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖X ω‖ ^ b) P ∧
        ∫ ω, ‖X ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * (2 * C * R ^ 2) * R ^ (b - 2) := by
  intro b hb2
  refine ⟨(hmom b hb2).1, (hmom b hb2).2.trans_eq ?_⟩
  rw [show R ^ b = R ^ 2 * R ^ (b - 2) by rw [← pow_add, Nat.add_sub_cancel' hb2]]; ring

/-- Bridges even-moment factorial bounds `∫ ‖X‖ ^ (2 * k) ∂P ≤ A * R ^ (2 * k) * (2 * k)!`
(`1 ≤ k`, `0 ≤ A`, `0 ≤ R`) to the full Bernstein moment growth condition for all `b ≥ 2` with
`L₁ = 4 * A * R ^ 2` and `L₂ = R` via Cauchy–Schwarz for odd powers. -/
theorem bernstein_moment_of_even_moment_le {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] {P : Measure Ω} {X : Ω → H} {A R : ℝ}
    (hA : 0 ≤ A) (hR : 0 ≤ R)
    (heven : ∀ k : ℕ, 1 ≤ k →
      Integrable (fun ω ↦ ‖X ω‖ ^ (2 * k)) P ∧
        ∫ ω, ‖X ω‖ ^ (2 * k) ∂P ≤ A * R ^ (2 * k) * (Nat.factorial (2 * k) : ℝ)) :
    ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖X ω‖ ^ b) P ∧
        ∫ ω, ‖X ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * (4 * A * R ^ 2) * R ^ (b - 2) := by
  intro b hb2
  rcases Nat.even_or_odd' b with ⟨k, rfl | rfl⟩
  · have hk_res := heven k (by omega)
    refine ⟨hk_res.1, hk_res.2.trans ?_⟩
    rw [show R ^ (2 * k) = R ^ 2 * R ^ (2 * k - 2) by rw [← pow_add, Nat.add_sub_cancel' hb2],
      show A * (R ^ 2 * R ^ (2 * k - 2)) * (Nat.factorial (2 * k) : ℝ) =
        ((Nat.factorial (2 * k) : ℝ) / 2) * (2 * A * R ^ 2) * R ^ (2 * k - 2) by ring]
    have hle : 2 * A * R ^ 2 ≤ 4 * A * R ^ 2 := by linarith [mul_nonneg hA (sq_nonneg R)]
    gcongr
  · have h2k := heven k (by omega)
    have h2k2 := heven (k + 1) (by omega)
    have h_int_odd : Integrable (fun ω ↦ ‖X ω‖ ^ (2 * k + 1)) P := by
      have hsqrt : (fun ω ↦ ‖X ω‖ ^ (2 * k + 1)) =
          fun ω ↦ Real.sqrt (‖X ω‖ ^ (2 * k)) * Real.sqrt (‖X ω‖ ^ (2 * (k + 1))) := by
        ext ω
        rw [show 2 * k = k * 2 by ring, pow_mul, Real.sqrt_sq (pow_nonneg (norm_nonneg _) _),
          show 2 * (k + 1) = (k + 1) * 2 by ring, pow_mul,
          Real.sqrt_sq (pow_nonneg (norm_nonneg _) _), ← pow_add]
        congr 1; omega
      have hmeas : AEStronglyMeasurable (fun ω ↦ ‖X ω‖ ^ (2 * k + 1)) P := by
        rw [hsqrt]
        exact (Real.continuous_sqrt.comp_aestronglyMeasurable h2k.1.aestronglyMeasurable).mul
          (Real.continuous_sqrt.comp_aestronglyMeasurable h2k2.1.aestronglyMeasurable)
      refine (h2k.1.add h2k2.1).mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      dsimp only [Pi.add_apply]
      have hpow : ‖X ω‖ ^ (2 * k + 1) = ‖X ω‖ ^ k * ‖X ω‖ ^ (k + 1) := by
        rw [← pow_add]; congr 1; omega
      have hsq1 : ‖X ω‖ ^ (2 * k) = (‖X ω‖ ^ k) ^ 2 := by rw [← pow_mul]; ring_nf
      have hsq2 : ‖X ω‖ ^ (2 * (k + 1)) = (‖X ω‖ ^ (k + 1)) ^ 2 := by rw [← pow_mul]; ring_nf
      rw [hpow, hsq1, hsq2]
      nlinarith [sq_nonneg (‖X ω‖ ^ k - ‖X ω‖ ^ (k + 1))]
    have hcs := sq_integral_mul_le_integral_sq_mul (P := P) (f := fun ω ↦ ‖X ω‖ ^ k)
      (g := fun ω ↦ ‖X ω‖ ^ (k + 1))
      (by simpa [← pow_mul, mul_comm] using h2k.1)
      (by simpa [← pow_mul, mul_comm] using h2k2.1)
      (by simpa [← pow_add, two_mul, add_assoc] using h_int_odd)
    have hprod_eq : (fun ω ↦ ‖X ω‖ ^ k * ‖X ω‖ ^ (k + 1)) = fun ω ↦ ‖X ω‖ ^ (2 * k + 1) := by
      ext ω; rw [← pow_add]; congr 1; omega
    have hsq1_eq : (fun ω ↦ (‖X ω‖ ^ k) ^ 2) = fun ω ↦ ‖X ω‖ ^ (2 * k) := by
      ext ω; rw [← pow_mul, mul_comm k 2]
    have hsq2_eq : (fun ω ↦ (‖X ω‖ ^ (k + 1)) ^ 2) = fun ω ↦ ‖X ω‖ ^ (2 * (k + 1)) := by
      ext ω; rw [← pow_mul, mul_comm (k + 1) 2]
    rw [hprod_eq, hsq1_eq, hsq2_eq] at hcs
    have hfac : (Nat.factorial (2 * k) : ℝ) * (Nat.factorial (2 * (k + 1)) : ℝ) ≤
        4 * (Nat.factorial (2 * k + 1) : ℝ) ^ 2 := by
      have hnat : Nat.factorial (2 * k) * Nat.factorial (2 * (k + 1)) ≤
          4 * Nat.factorial (2 * k + 1) ^ 2 := by
        have hstep1 := Nat.factorial_succ (2 * k)
        have hstep2 : Nat.factorial (2 * (k + 1)) =
            (2 * k + 2) * Nat.factorial (2 * k + 1) := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]; exact Nat.factorial_succ (2 * k + 1)
        rw [hstep2, sq, hstep1]; nlinarith [Nat.factorial_pos (2 * k)]
      exact_mod_cast hnat
    have hsq_bound :
        (∫ ω, ‖X ω‖ ^ (2 * k + 1) ∂P) ^ 2 ≤
          (2 * A * R ^ (2 * k + 1) * (Nat.factorial (2 * k + 1) : ℝ)) ^ 2 := by
      calc (∫ ω, ‖X ω‖ ^ (2 * k + 1) ∂P) ^ 2
          ≤ (∫ ω, ‖X ω‖ ^ (2 * k) ∂P) * ∫ ω, ‖X ω‖ ^ (2 * (k + 1)) ∂P := hcs
        _ ≤ (A * R ^ (2 * k) * (Nat.factorial (2 * k) : ℝ)) *
              (A * R ^ (2 * (k + 1)) * (Nat.factorial (2 * (k + 1)) : ℝ)) := by
            refine mul_le_mul h2k.2 h2k2.2 (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
              (mul_nonneg (mul_nonneg hA (pow_nonneg hR _)) (Nat.cast_nonneg _))
        _ = A ^ 2 * (R ^ (2 * k) * R ^ (2 * (k + 1))) *
              ((Nat.factorial (2 * k) : ℝ) * (Nat.factorial (2 * (k + 1)) : ℝ)) := by ring
        _ = A ^ 2 * R ^ (4 * k + 2) *
              ((Nat.factorial (2 * k) : ℝ) * (Nat.factorial (2 * (k + 1)) : ℝ)) := by
            rw [← pow_add, show 2 * k + 2 * (k + 1) = 4 * k + 2 by omega]
        _ ≤ A ^ 2 * R ^ (4 * k + 2) * (4 * (Nat.factorial (2 * k + 1) : ℝ) ^ 2) := by gcongr
        _ = (2 * A * R ^ (2 * k + 1) * (Nat.factorial (2 * k + 1) : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, show (2 * k + 1) * 2 = 4 * k + 2 by omega]
            ring
    have hlin_bound := le_of_sq_le_sq hsq_bound
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hA) (pow_nonneg hR _)) (Nat.cast_nonneg _))
    refine ⟨h_int_odd, hlin_bound.trans_eq ?_⟩
    rw [show R ^ (2 * k + 1) = R ^ 2 * R ^ ((2 * k + 1) - 2) by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
    ring

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)` with `12` i.i.d. Rademacher-scaled basis
vectors: all hypotheses of Bosq's Hilbert-space Bernstein inequality hold with `L₁ = 1`, `L₂ = 1`,
and the empirical average at `δ = 1 / 2` satisfies `0 < P.real {...} ≤ 2 * Real.exp (-1) < 1`. -/
theorem exists_nontrivial_bosqHilbertBernstein_witness :
    ∃ (P : Measure (Fin 12 → ℝ))
      (X : Fin 12 → (Fin 12 → ℝ) → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ IsProbabilityMeasure P ∧
        iIndepFun X P ∧ (∀ i, AEStronglyMeasurable (X i) P) ∧
        (∀ i, ∫ ω, X i ω ∂P = 0) ∧
        (∀ i, ∀ b : ℕ, 2 ≤ b →
          Integrable (fun ω ↦ ‖X i ω‖ ^ b) P ∧
            ∫ ω, ‖X i ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * 1 * 1 ^ (b - 2)) ∧
        0 < P.real {ω | (1 / 2 : ℝ) ≤ ‖(12 : ℝ)⁻¹ • ∑ i : Fin 12, X i ω‖} ∧
        P.real {ω | (1 / 2 : ℝ) ≤ ‖(12 : ℝ)⁻¹ • ∑ i : Fin 12, X i ω‖} ≤ 2 * Real.exp (-1) ∧
        2 * Real.exp (-1 : ℝ) < 1 := by
  let P : Measure (Fin 12 → ℝ) :=
    Measure.pi (fun _ : Fin 12 ↦ TauCeti.Probability.rademacherMeasure)
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  let dir : Fin 12 → Fin 2 := fun i ↦ if i.1 % 2 = 0 then 0 else 1
  let X : Fin 12 → (Fin 12 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i • e (dir i)
  have hcoord_cont (i : Fin 12) : Continuous (fun r : ℝ ↦ r • e (dir i)) :=
    continuous_id.smul continuous_const
  have h_indep : iIndepFun X P :=
    iIndepFun_pi (μ := fun _ : Fin 12 ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun i r ↦ r • e (dir i)) (fun i ↦ (hcoord_cont i).measurable.aemeasurable)
  have h_meas (i : Fin 12) : AEStronglyMeasurable (X i) P :=
    ((hcoord_cont i).comp (continuous_apply i)).aestronglyMeasurable
  have h_eval (i : Fin 12) :
      MeasurePreserving (fun ω : Fin 12 → ℝ ↦ ω i) P TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval (fun _ : Fin 12 ↦ TauCeti.Probability.rademacherMeasure) i
  have h_mean (i : Fin 12) : ∫ ω, X i ω ∂P = 0 := by
    have h_int : ∫ ω, ω i • e (dir i) ∂P =
        ∫ r, r • e (dir i) ∂TauCeti.Probability.rademacherMeasure := by
      rw [← (h_eval i).map_eq,
        integral_map (h_eval i).measurable.aemeasurable (hcoord_cont i).aestronglyMeasurable]
    rw [show ∫ ω, X i ω ∂P = ∫ ω, ω i • e (dir i) ∂P from rfl, h_int,
      TauCeti.Probability.integral_rademacherMeasure]
    simp
  have h_bound (i : Fin 12) : ∀ᵐ ω ∂P, ‖X i ω‖ ≤ (1 : ℝ) := by
    filter_upwards [(h_eval i).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id)] with ω hω
    rcases hω with h | h <;> simp [X, e, show ω i = _ from h]
  have h_int (i : Fin 12) : Integrable (X i) P := Integrable.of_bound (h_meas i) 1 (h_bound i)
  have h_mom (i : Fin 12) : ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖X i ω‖ ^ b) P ∧
        ∫ ω, ‖X i ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * 1 * 1 ^ (b - 2) := by
    simpa only [one_pow] using (h_int i).bernstein_moment_of_norm_le_sq zero_le_one (h_bound i)
  have h_tail :
      P.real {ω | (1 / 2 : ℝ) ≤ ‖(12 : ℝ)⁻¹ • ∑ i : Fin 12, X i ω‖} ≤ 2 * Real.exp (-1) := by
    have h := h_indep.measureReal_norm_avg_ge_le_bernstein (by decide : 1 ≤ 12) h_meas h_mean
      one_pos zero_le_one h_mom (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine h.trans_eq ?_; congr 1; norm_num
  have h_pos_event :
      0 < P.real {ω | (1 / 2 : ℝ) ≤ ‖(12 : ℝ)⁻¹ • ∑ i : Fin 12, X i ω‖} := by
    let ones : Fin 12 → ℝ := fun _ ↦ (1 : ℝ)
    have h_norm_ones : (1 / 2 : ℝ) ≤ ‖(12 : ℝ)⁻¹ • ∑ i : Fin 12, X i ones‖ := by
      have hsum_val : ∑ i : Fin 12, X i ones = (6 : ℝ) • e 0 + (6 : ℝ) • e 1 := by
        have hcongr : (∑ i : Fin 12, X i ones) =
            ∑ i : Fin 12, (if i.1 % 2 = 0 then e 0 else e 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [X, ones, one_smul, dir]
          split_ifs <;> rfl
        have hc0 : (Finset.univ.filter fun i : Fin 12 ↦ i.1 % 2 = 0).card = 6 := by decide
        have hc1 : (Finset.univ.filter fun i : Fin 12 ↦ ¬ i.1 % 2 = 0).card = 6 := by decide
        rw [hcongr, Finset.sum_ite, Finset.sum_const, Finset.sum_const, hc0, hc1,
          ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ]
        norm_num
      have havg_val : (12 : ℝ)⁻¹ • ∑ i : Fin 12, X i ones =
          (1 / 2 : ℝ) • e 0 + (1 / 2 : ℝ) • e 1 := by
        rw [hsum_val, smul_add, smul_smul, smul_smul]; norm_num
      have hnorm_sq : ‖(12 : ℝ)⁻¹ • ∑ i : Fin 12, X i ones‖ ^ 2 = 1 / 2 := by
        rw [havg_val, EuclideanSpace.norm_sq_eq]; simp [e, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg ((12 : ℝ)⁻¹ • ∑ i : Fin 12, X i ones)]
    have hsub : {ones} ⊆ {ω | (1 / 2 : ℝ) ≤ ‖(12 : ℝ)⁻¹ • ∑ i : Fin 12, X i ω‖} := by
      intro ω hω; rw [Set.mem_singleton_iff] at hω; subst hω; exact h_norm_ones
    have h_pi_eq : P {ones} = (1 / 2 : ℝ≥0∞) ^ 12 := by
      have hset : ({ones} : Set (Fin 12 → ℝ)) = Set.univ.pi fun _ ↦ {(1 : ℝ)} := by
        ext ω; simp [ones, funext_iff]
      rw [hset, Measure.pi_pi]
      simp [TauCeti.Probability.rademacherMeasure_singleton]
    have h_pos_ones : 0 < P.real {ones} := by rw [measureReal_def, h_pi_eq]; norm_num
    exact h_pos_ones.trans_le (measureReal_mono hsub)
  exact ⟨P, X, inferInstance, inferInstance, h_indep, h_meas, h_mean, h_mom, h_pos_event,
    h_tail, by linarith [Real.exp_neg_one_lt_half]⟩

/-- Sharpness witness for the zero-mean hypothesis in Bosq's Hilbert-space Bernstein inequality:
constant random variables `X i ω := 1` under `TauCeti.Probability.rademacherMeasure` are mutually
independent and satisfy the Bernstein moment bound with `L₁ = 1, L₂ = 1`, yet `∫ X i ∂P = 1 ≠ 0`
and the empirical-average tail probability stays `1` while the centered Bernstein bound drops
strictly below `1`. -/
theorem exists_nonzero_mean_violates_hilbertBernstein :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X : ℕ → ℝ → ℝ),
      iIndepFun X P ∧ (∀ i, AEStronglyMeasurable (X i) P) ∧
      (∀ i, ∀ b : ℕ, 2 ≤ b →
        Integrable (fun ω ↦ ‖X i ω‖ ^ b) P ∧
          ∫ ω, ‖X i ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * 1 * 1 ^ (b - 2)) ∧
      (∀ i, ∫ ω, X i ω ∂P ≠ 0) ∧
      (∀ {n : ℕ} {δ : ℝ}, 1 ≤ n → 0 < δ → δ < 1 →
        Real.log 2 < (n : ℝ) * δ ^ 2 / (2 * 1 + 2 * 1 * δ) →
        2 * Real.exp (-(n : ℝ) * δ ^ 2 / (2 * 1 + 2 * 1 * δ)) <
          P.real {ω | δ ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i.1 ω‖}) ∧
      2 * Real.exp (-(12 : ℝ) * (1 / 2) ^ 2 / (2 * 1 + 2 * 1 * (1 / 2))) <
        P.real {ω | (1 / 2 : ℝ) ≤ ‖(12 : ℝ)⁻¹ • ∑ i : Fin 12, X i.1 ω‖} := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let X : ℕ → ℝ → ℝ := fun _ _ ↦ (1 : ℝ)
  have h_indep : iIndepFun X P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    classical
    by_cases hmem : ∀ i ∈ S, (1 : ℝ) ∈ sets i
    · have hinter : (⋂ i ∈ S, X i ⁻¹' sets i) = Set.univ := by ext ω; simpa [X] using hmem
      have hprod : ∏ i ∈ S, P (X i ⁻¹' sets i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          have hi_univ : X i ⁻¹' sets i = Set.univ := Set.eq_univ_of_forall fun _ ↦ hmem i hi
          rw [hi_univ, measure_univ]
      rw [hinter, hprod, measure_univ]
    · push Not at hmem
      obtain ⟨i₀, hi₀, hi₀_nmem⟩ := hmem
      have hempty_i : X i₀ ⁻¹' sets i₀ = ∅ := Set.eq_empty_of_forall_notMem fun _ ↦ hi₀_nmem
      have hinter : (⋂ i ∈ S, X i ⁻¹' sets i) = ∅ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
          not_forall]
        exact ⟨i₀, hi₀, hi₀_nmem⟩
      rw [hinter, Finset.prod_eq_zero hi₀ (by rw [hempty_i, measure_empty]), measure_empty]
  have h_mom (i : ℕ) : ∀ b : ℕ, 2 ≤ b →
      Integrable (fun ω ↦ ‖X i ω‖ ^ b) P ∧
        ∫ ω, ‖X i ω‖ ^ b ∂P ≤ (Nat.factorial b : ℝ) / 2 * 1 * 1 ^ (b - 2) := by
    simpa only [X, one_pow] using
      (integrable_const (1 : ℝ)).bernstein_moment_of_norm_le_sq (P := P) (M := 1)
        zero_le_one (ae_of_all P fun _ ↦ by norm_num)
  have h_fail : ∀ {n : ℕ} {δ : ℝ}, 1 ≤ n → 0 < δ → δ < 1 →
      Real.log 2 < (n : ℝ) * δ ^ 2 / (2 * 1 + 2 * 1 * δ) →
      2 * Real.exp (-(n : ℝ) * δ ^ 2 / (2 * 1 + 2 * 1 * δ)) <
        P.real {ω | δ ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i.1 ω‖} := by
    intro n δ hn _ hδ1 hlog
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hevent : {ω : ℝ | δ ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i.1 ω‖} = Set.univ := by
      ext ω
      simp only [X, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        smul_eq_mul, inv_mul_cancel₀ hn_ne, norm_one, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hδ1.le
    rw [hevent, probReal_univ]
    have hneg : -(n : ℝ) * δ ^ 2 / (2 * 1 + 2 * 1 * δ) < -Real.log 2 := by
      rw [show -(n : ℝ) * δ ^ 2 / (2 * 1 + 2 * 1 * δ) =
        -((n : ℝ) * δ ^ 2 / (2 * 1 + 2 * 1 * δ)) by ring]
      exact neg_lt_neg hlog
    calc 2 * Real.exp (-(n : ℝ) * δ ^ 2 / (2 * 1 + 2 * 1 * δ))
        < 2 * Real.exp (-Real.log 2) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hneg) zero_lt_two
      _ = 1 := by rw [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
  have h12 :
      2 * Real.exp (-(12 : ℝ) * (1 / 2) ^ 2 / (2 * 1 + 2 * 1 * (1 / 2))) <
        P.real {ω | (1 / 2 : ℝ) ≤ ‖(12 : ℝ)⁻¹ • ∑ i : Fin 12, X i.1 ω‖} := by
    have hlog2_lt : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log zero_lt_two Real.exp_one_gt_two
    refine h_fail (n := 12) (δ := 1 / 2) (by decide) (by norm_num) (by norm_num) ?_
    linarith [show (12 : ℝ) * (1 / 2 : ℝ) ^ 2 / (2 * 1 + 2 * 1 * (1 / 2)) = 1 by norm_num]
  exact ⟨P, inferInstance, X, h_indep, fun _ ↦ aestronglyMeasurable_const, h_mom,
    fun _ ↦ by simp [X], h_fail, h12⟩

end Witnesses

end ProbabilityTheory
