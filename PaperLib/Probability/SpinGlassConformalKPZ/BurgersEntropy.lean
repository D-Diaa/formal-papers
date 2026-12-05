module

public import PaperLib.Probability.SpinGlassConformalKPZ.BurgersHopfLax

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cole–Hopf Viscous Burgers Solutions and Vanishing-Viscosity Convergence

Constructs and analyzes the Cole–Hopf viscous Burgers solutions for measurable initial profiles
$\rho_0 : \mathbb{R} \to [0, 1]$ and establishes their vanishing-viscosity limit toward the
Hopf–Lax density `burgersHopfLaxDensity ρ₀`.

1. Gaussian domination and Cole–Hopf heat-kernel integrals $I_\nu(t, x)$ and their derivatives on
   $(0, \infty) \times \mathbb{R}$.
2. Viscous Burgers potentials `chPot` and densities `chRho` ($\rho_\nu = \nu \partial_x I_\nu /
   I_\nu$) satisfying the viscous Burgers PDE (`chRho_viscous_burgers`), together with the Laplace
   potential limit $\nu \log I_\nu \to U$, the monotone-slope squeeze
   `tendsto_of_monotone_slope_squeeze`, and pointwise convergence `tendsto_chRho_of_continuousAt`
   at continuity points of `burgersRightMaximizer ρ₀ t`.
3. Joint continuity of `chRho`, `chRhoX`, `chRhoXX`, and `chRhoT` on
   $(0, \infty) \times \mathbb{R}$, together with the $[0, 1]$ range bound
   `chRho_mem_Icc_of_continuous` and initial trace `tendsto_chRho_zero` for continuous
   $\rho_0 : \mathbb{R} \to [0, 1]$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Gaussian Domination and Cole–Hopf Heat Integrals -/

section ColeHopfKernel

private lemma poly_mul_exp_neg_le (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : ℝ, |y| ^ k * Real.exp (-a * y ^ 2) ≤ C * Real.exp (-(a / 2) * y ^ 2) := by
  let c : ℝ := a / (2 * ((k : ℝ) + 1))
  have hc : 0 < c := by positivity
  let M : ℝ := max 1 (1 / c)
  have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  refine ⟨M ^ k, pow_nonneg hM_nn k, fun y ↦ ?_⟩
  have h1 : |y| ≤ M * Real.exp (c * y ^ 2) := by
    have hsq : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_abs y, sq_nonneg (|y| - 1 / 2)]
    have hlin : 1 + y ^ 2 ≤ M * (1 + c * y ^ 2) := by
      have hM1 : 1 ≤ M := le_max_left _ _
      have hM2 : 1 ≤ M * c := by
        have : 1 / c ≤ M := le_max_right _ _
        calc (1 : ℝ) = (1 / c) * c := by field_simp [hc.ne']
          _ ≤ M * c := mul_le_mul_of_nonneg_right this hc.le
      nlinarith [sq_nonneg y]
    have hexp : 1 + c * y ^ 2 ≤ Real.exp (c * y ^ 2) := by
      linarith [Real.add_one_le_exp (c * y ^ 2)]
    exact hsq.trans (hlin.trans (mul_le_mul_of_nonneg_left hexp hM_nn))
  have hpow : |y| ^ k ≤ M ^ k * Real.exp ((k : ℝ) * (c * y ^ 2)) := by
    calc |y| ^ k ≤ (M * Real.exp (c * y ^ 2)) ^ k := pow_le_pow_left₀ (abs_nonneg y) h1 k
      _ = M ^ k * (Real.exp (c * y ^ 2)) ^ k := mul_pow _ _ _
      _ = M ^ k * Real.exp ((k : ℝ) * (c * y ^ 2)) := by rw [← Real.exp_nat_mul]
  have hkc : (k : ℝ) * c ≤ a / 2 := by
    dsimp only [c]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hexp_le : Real.exp ((k : ℝ) * (c * y ^ 2)) * Real.exp (-a * y ^ 2) ≤
      Real.exp (-(a / 2) * y ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
  calc |y| ^ k * Real.exp (-a * y ^ 2)
      ≤ M ^ k * Real.exp ((k : ℝ) * (c * y ^ 2)) * Real.exp (-a * y ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = M ^ k * (Real.exp ((k : ℝ) * (c * y ^ 2)) * Real.exp (-a * y ^ 2)) := mul_assoc _ _ _
    _ ≤ M ^ k * Real.exp (-(a / 2) * y ^ 2) :=
        mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hM_nn k)

/-- Unnormalized Cole–Hopf integrand $\exp(U_0(y) / \nu - (x - t - y)^2 / (4 \nu t))$. -/
private noncomputable def chWeight (ρ₀ : ℝ → ℝ) (ν t x y : ℝ) : ℝ :=
  Real.exp (burgersInitialPotential ρ₀ y / ν - (x - t - y) ^ 2 / (4 * ν * t))

private lemma chWeight_pos (ρ₀ : ℝ → ℝ) (ν t x y : ℝ) : 0 < chWeight ρ₀ ν t x y :=
  Real.exp_pos _

/-- Uniform Gaussian envelope for `chWeight` on a compact box `t ∈ [t₁, t₂] ⊂ (0, ∞)`, `|x| ≤ X`. -/
private lemma chWeight_le_gaussian {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t₁ t₂ X : ℝ} (hν : 0 < ν) (ht₁ : 0 < t₁)
    (ht₁₂ : t₁ ≤ t₂) (hX : 0 ≤ X) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc t₁ t₂, ∀ x, |x| ≤ X → ∀ y : ℝ,
      chWeight ρ₀ ν t x y ≤ C * Real.exp (-(1 / (16 * ν * t₂)) * y ^ 2) := by
  have ht₂ : 0 < t₂ := ht₁.trans_le ht₁₂
  let A : ℝ := (X + t₂) ^ 2 / (4 * ν * t₁) + 4 * t₂ / ν
  refine ⟨Real.exp A, Real.exp_pos A, fun t ht x hx y ↦ ?_⟩
  have htpos : 0 < t := ht₁.trans_le ht.1
  have hU : burgersInitialPotential ρ₀ y ≤ |y| := by
    have h1 := abs_burgersInitialPotential_sub_le hmeas hmem 0 y
    rw [burgersInitialPotential_zero, sub_zero, sub_zero] at h1
    exact (le_abs_self _).trans h1
  have hquad : y ^ 2 / 2 - (x - t) ^ 2 ≤ (x - t - y) ^ 2 := by
    nlinarith [sq_nonneg (y - 2 * (x - t))]
  have hxt : (x - t) ^ 2 ≤ (X + t₂) ^ 2 := by
    have h1 : |x - t| ≤ X + t₂ := by
      calc |x - t| ≤ |x| + |t| := abs_sub x t
        _ ≤ X + t₂ := add_le_add hx (by rw [abs_of_pos htpos]; exact ht.2)
    nlinarith [sq_abs (x - t), abs_nonneg (x - t), show 0 ≤ X + t₂ by linarith]
  have hterm1 : -((x - t - y) ^ 2 / (4 * ν * t)) ≤
      -(y ^ 2 / (8 * ν * t₂)) + (X + t₂) ^ 2 / (4 * ν * t₁) := by
    have h1 : (y ^ 2 / 2 - (x - t) ^ 2) / (4 * ν * t) ≤ (x - t - y) ^ 2 / (4 * ν * t) :=
      div_le_div_of_nonneg_right hquad (by positivity)
    have h2 : y ^ 2 / (8 * ν * t₂) ≤ (y ^ 2 / 2) / (4 * ν * t) := by
      have : (y ^ 2 / 2) / (4 * ν * t) = y ^ 2 / (8 * ν * t) := by ring
      rw [this]
      exact div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by nlinarith [ht.2])
    have h3 : (x - t) ^ 2 / (4 * ν * t) ≤ (X + t₂) ^ 2 / (4 * ν * t₁) := by
      calc (x - t) ^ 2 / (4 * ν * t) ≤ (X + t₂) ^ 2 / (4 * ν * t) :=
            div_le_div_of_nonneg_right hxt (by positivity)
        _ ≤ (X + t₂) ^ 2 / (4 * ν * t₁) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [ht.1])
    have hsplit : (y ^ 2 / 2 - (x - t) ^ 2) / (4 * ν * t) =
        (y ^ 2 / 2) / (4 * ν * t) - (x - t) ^ 2 / (4 * ν * t) := sub_div _ _ _
    linarith
  have hterm2 : burgersInitialPotential ρ₀ y / ν ≤ y ^ 2 / (16 * ν * t₂) + 4 * t₂ / ν := by
    have h1 : burgersInitialPotential ρ₀ y / ν ≤ |y| / ν := div_le_div_of_nonneg_right hU hν.le
    have h2 : |y| ≤ y ^ 2 / (16 * t₂) + 4 * t₂ := by
      have hsq : 0 ≤ (|y| - 8 * t₂) ^ 2 := sq_nonneg _
      have h16 : 0 < 16 * t₂ := by positivity
      rw [← mul_le_mul_iff_right₀ h16]
      have : 16 * t₂ * (y ^ 2 / (16 * t₂) + 4 * t₂) = y ^ 2 + 64 * t₂ ^ 2 := by
        field_simp [ht₂.ne']; ring
      rw [this]
      nlinarith [sq_abs y]
    have h3 : |y| / ν ≤ (y ^ 2 / (16 * t₂) + 4 * t₂) / ν := div_le_div_of_nonneg_right h2 hν.le
    have h4 : (y ^ 2 / (16 * t₂) + 4 * t₂) / ν = y ^ 2 / (16 * ν * t₂) + 4 * t₂ / ν := by
      field_simp [hν.ne', ht₂.ne']
    linarith
  dsimp only [chWeight]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsimp : -(1 / (16 * ν * t₂)) * y ^ 2 = -(y ^ 2 / (16 * ν * t₂)) := by ring
  have hhalf : -(y ^ 2 / (8 * ν * t₂)) + y ^ 2 / (16 * ν * t₂) = -(y ^ 2 / (16 * ν * t₂)) := by
    field_simp [hν.ne', ht₂.ne']; ring
  dsimp only [A]
  linarith

/-- Uniform domination of `|x - t - y|^k * chWeight ρ₀ ν t x y` by an integrable Gaussian on any
compact box `t ∈ [t₁, t₂] ⊂ (0, ∞)`, `|x| ≤ X`. -/
private lemma pow_w_mul_chWeight_le {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t₁ t₂ X : ℝ} (hν : 0 < ν) (ht₁ : 0 < t₁)
    (ht₁₂ : t₁ ≤ t₂) (hX : 0 ≤ X) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc t₁ t₂, ∀ x, |x| ≤ X → ∀ y : ℝ,
      |x - t - y| ^ k * chWeight ρ₀ ν t x y ≤ C * Real.exp (-(1 / (32 * ν * t₂)) * y ^ 2) := by
  have ht₂ : 0 < t₂ := ht₁.trans_le ht₁₂
  obtain ⟨C₀, hC₀, hG⟩ := chWeight_le_gaussian hmeas hmem hν ht₁ ht₁₂ hX
  obtain ⟨Ck, hCk, hpoly⟩ := poly_mul_exp_neg_le k (a := 1 / (16 * ν * t₂)) (by positivity)
  let B : ℝ := X + t₂
  have hB : 0 ≤ B := by linarith
  refine ⟨C₀ * (2 ^ k * (B ^ k + Ck)), by positivity, fun t ht x hx y ↦ ?_⟩
  have htpos : 0 < t := ht₁.trans_le ht.1
  have hw : |x - t - y| ≤ B + |y| := by
    have h1 : |x - t| ≤ B := by
      calc |x - t| ≤ |x| + |t| := abs_sub x t
        _ ≤ X + t₂ := add_le_add hx (by rw [abs_of_pos htpos]; exact ht.2)
    have h2 : |x - t - y| ≤ |x - t| + |y| := abs_sub (x - t) y
    linarith
  have hpow : |x - t - y| ^ k ≤ 2 ^ k * (B ^ k + |y| ^ k) := by
    have hle : (B + |y|) ^ k ≤ (2 * max B |y|) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith [le_max_left B |y|, le_max_right B |y|]) k
    have hmax : (max B |y|) ^ k ≤ B ^ k + |y| ^ k := by
      rcases le_total B |y| with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg hB k]
      · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg y) k]
    calc |x - t - y| ^ k ≤ (B + |y|) ^ k := pow_le_pow_left₀ (abs_nonneg _) hw k
      _ ≤ (2 * max B |y|) ^ k := hle
      _ = 2 ^ k * (max B |y|) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (B ^ k + |y| ^ k) := mul_le_mul_of_nonneg_left hmax (by positivity)
  have hhalf : 1 / (16 * ν * t₂) / 2 = 1 / (32 * ν * t₂) := by ring
  have hdecay : Real.exp (-(1 / (16 * ν * t₂)) * y ^ 2) ≤
      Real.exp (-(1 / (32 * ν * t₂)) * y ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hle : 1 / (32 * ν * t₂) ≤ 1 / (16 * ν * t₂) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    nlinarith [sq_nonneg y]
  have hpk := hpoly y
  rw [show -(1 / (16 * ν * t₂) / 2) = -(1 / (32 * ν * t₂)) by rw [hhalf]] at hpk
  calc |x - t - y| ^ k * chWeight ρ₀ ν t x y
      ≤ (2 ^ k * (B ^ k + |y| ^ k)) * (C₀ * Real.exp (-(1 / (16 * ν * t₂)) * y ^ 2)) :=
        mul_le_mul hpow (hG t ht x hx y) (chWeight_pos _ _ _ _ _).le (by positivity)
    _ = C₀ * (2 ^ k * (B ^ k * Real.exp (-(1 / (16 * ν * t₂)) * y ^ 2) +
          |y| ^ k * Real.exp (-(1 / (16 * ν * t₂)) * y ^ 2))) := by ring
    _ ≤ C₀ * (2 ^ k * (B ^ k * Real.exp (-(1 / (32 * ν * t₂)) * y ^ 2) +
          Ck * Real.exp (-(1 / (32 * ν * t₂)) * y ^ 2))) := by
        gcongr
    _ = C₀ * (2 ^ k * (B ^ k + Ck)) * Real.exp (-(1 / (32 * ν * t₂)) * y ^ 2) := by ring

private noncomputable def chI (ρ₀ : ℝ → ℝ) (ν t x : ℝ) : ℝ :=
  ∫ y : ℝ, chWeight ρ₀ ν t x y

private noncomputable def chIx (ρ₀ : ℝ → ℝ) (ν t x : ℝ) : ℝ :=
  ∫ y : ℝ, -((x - t - y) / (2 * ν * t)) * chWeight ρ₀ ν t x y

private noncomputable def chIxx (ρ₀ : ℝ → ℝ) (ν t x : ℝ) : ℝ :=
  ∫ y : ℝ, (((x - t - y) / (2 * ν * t)) ^ 2 - 1 / (2 * ν * t)) * chWeight ρ₀ ν t x y

private noncomputable def chIxxx (ρ₀ : ℝ → ℝ) (ν t x : ℝ) : ℝ :=
  ∫ y : ℝ, (-(((x - t - y) / (2 * ν * t)) ^ 3) + 3 * (x - t - y) / (2 * ν * t) ^ 2) *
    chWeight ρ₀ ν t x y

private noncomputable def chIt (ρ₀ : ℝ → ℝ) (ν t x : ℝ) : ℝ :=
  ∫ y : ℝ, ((x - t - y) ^ 2 / (4 * ν * t ^ 2) + (x - t - y) / (2 * ν * t)) *
    chWeight ρ₀ ν t x y

private noncomputable def chItx (ρ₀ : ℝ → ℝ) (ν t x : ℝ) : ℝ :=
  ∫ y : ℝ, (-(x - t - y) ^ 3 / (8 * ν ^ 2 * t ^ 3) - (x - t - y) ^ 2 / (4 * ν ^ 2 * t ^ 2) +
      (x - t - y) / (2 * ν * t ^ 2) + 1 / (2 * ν * t)) * chWeight ρ₀ ν t x y

private lemma integrable_pow_w_mul_chWeight {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) (k : ℕ) :
    Integrable (fun y ↦ (x - t - y) ^ k * chWeight ρ₀ ν t x y) volume := by
  obtain ⟨C, _, hC⟩ := pow_w_mul_chWeight_le hmeas hmem hν ht le_rfl (abs_nonneg x) k
  have hcont : Continuous (fun y ↦ (x - t - y) ^ k * chWeight ρ₀ ν t x y) := by
    have hU := continuous_burgersInitialPotential hmeas hmem
    unfold chWeight; fun_prop
  refine ((integrable_exp_neg_mul_sq
    (show (0 : ℝ) < 1 / (32 * ν * t) by positivity)).const_mul C).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (chWeight_pos _ _ _ _ _)]
  exact hC t ⟨le_rfl, le_rfl⟩ x le_rfl y

private lemma chI_pos {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀) (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1)
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) : 0 < chI ρ₀ ν t x := by
  have hint : Integrable (fun y ↦ chWeight ρ₀ ν t x y) volume := by
    simpa using integrable_pow_w_mul_chWeight hmeas hmem hν ht x 0
  have hcont : Continuous (fun y ↦ chWeight ρ₀ ν t x y) := by
    have hU := continuous_burgersInitialPotential hmeas hmem
    unfold chWeight; fun_prop
  exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hcont hint
    (fun y ↦ (chWeight_pos _ _ _ _ _).le) (ne_of_gt (chWeight_pos _ _ _ _ 0))

private lemma hasDerivAt_chWeight_x (ρ₀ : ℝ → ℝ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun x' ↦ chWeight ρ₀ ν t x' y)
      (-((x - t - y) / (2 * ν * t)) * chWeight ρ₀ ν t x y) x := by
  have h1 : HasDerivAt (fun x' ↦ burgersInitialPotential ρ₀ y / ν -
      (x' - t - y) ^ 2 / (4 * ν * t)) (-((x - t - y) / (2 * ν * t))) x := by
    have hsub : HasDerivAt (fun x' ↦ x' - t - y) 1 x :=
      ((hasDerivAt_id x).sub_const t).sub_const y
    have hsq := (hsub.pow 2).div_const (4 * ν * t)
    have hneg := (hasDerivAt_const x (burgersInitialPotential ρ₀ y / ν)).sub hsq
    convert hneg using 1
    field_simp [hν.ne', ht.ne']; ring
  simpa [chWeight, mul_comm] using h1.exp

private lemma hasDerivAt_chWeight_t (ρ₀ : ℝ → ℝ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun s ↦ chWeight ρ₀ ν s x y)
      (((x - t - y) ^ 2 / (4 * ν * t ^ 2) + (x - t - y) / (2 * ν * t)) *
        chWeight ρ₀ ν t x y) t := by
  have h1 : HasDerivAt (fun s ↦ burgersInitialPotential ρ₀ y / ν -
      (x - s - y) ^ 2 / (4 * ν * s))
      ((x - t - y) ^ 2 / (4 * ν * t ^ 2) + (x - t - y) / (2 * ν * t)) t := by
    have hsub : HasDerivAt (fun s ↦ x - s - y) (-1) t := by
      simpa using ((hasDerivAt_const t x).sub (hasDerivAt_id t)).sub_const y
    have hnum : HasDerivAt (fun s ↦ (x - s - y) ^ 2) (2 * (x - t - y) ^ 1 * (-1)) t :=
      hsub.pow 2
    have hden : HasDerivAt (fun s ↦ 4 * ν * s) (4 * ν) t := by
      simpa using (hasDerivAt_id t).const_mul (4 * ν)
    have hquot := hnum.div hden (by positivity)
    have hneg := (hasDerivAt_const t (burgersInitialPotential ρ₀ y / ν)).sub hquot
    convert hneg using 1
    field_simp [hν.ne', ht.ne']; ring
  simpa [chWeight, mul_comm] using h1.exp

private lemma hasDerivAt_chI_x {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (chI ρ₀ ν t) (chIx ρ₀ ν t x) x := by
  have hU := continuous_burgersInitialPotential hmeas hmem
  obtain ⟨C, _, hbd⟩ := pow_w_mul_chWeight_le hmeas hmem hν ht le_rfl
    (show 0 ≤ |x| + 1 by positivity) 1
  let bound : ℝ → ℝ := fun y ↦ (C / (2 * ν * t)) * Real.exp (-(1 / (32 * ν * t)) * y ^ 2)
  have hb_int : Integrable bound volume :=
    (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / (32 * ν * t) by positivity)).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x' y ↦ chWeight ρ₀ ν t x' y)
    (F' := fun x' y ↦ -((x' - t - y) / (2 * ν * t)) * chWeight ρ₀ ν t x' y)
    (s := Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun x' ↦
      (by unfold chWeight; fun_prop : Continuous _).aestronglyMeasurable)
    (by simpa using integrable_pow_w_mul_chWeight hmeas hmem hν ht x 0)
    (by unfold chWeight; fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun y x' hx' ↦ ?_) hb_int
    (ae_of_all _ fun y x' _ ↦ hasDerivAt_chWeight_x ρ₀ hν ht x' y)).2
  have hx'le : |x'| ≤ |x| + 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at hx'
    have := abs_sub_abs_le_abs_sub x' x; linarith
  have h1 := hbd t ⟨le_rfl, le_rfl⟩ x' hx'le y
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * ν * t),
    abs_of_pos (chWeight_pos _ _ _ _ _)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  dsimp only [bound]
  have hrew : C / (2 * ν * t) * Real.exp (-(1 / (32 * ν * t)) * y ^ 2) * (2 * ν * t) =
      C * Real.exp (-(1 / (32 * ν * t)) * y ^ 2) := by field_simp [hν.ne', ht.ne']
  rw [hrew]; simpa using h1

private lemma hasDerivAt_chIx_x {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (chIx ρ₀ ν t) (chIxx ρ₀ ν t x) x := by
  have hU := continuous_burgersInitialPotential hmeas hmem
  obtain ⟨C₀, _, hbd0⟩ := pow_w_mul_chWeight_le hmeas hmem hν ht le_rfl
    (show 0 ≤ |x| + 1 by positivity) 0
  obtain ⟨C₂, _, hbd2⟩ := pow_w_mul_chWeight_le hmeas hmem hν ht le_rfl
    (show 0 ≤ |x| + 1 by positivity) 2
  let K : ℝ := C₂ / (2 * ν * t) ^ 2 + C₀ / (2 * ν * t)
  let bound : ℝ → ℝ := fun y ↦ K * Real.exp (-(1 / (32 * ν * t)) * y ^ 2)
  have hb_int : Integrable bound volume :=
    (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / (32 * ν * t) by positivity)).const_mul _
  have hint_x : Integrable
      (fun y ↦ -((x - t - y) / (2 * ν * t)) * chWeight ρ₀ ν t x y) volume :=
    ((integrable_pow_w_mul_chWeight hmeas hmem hν ht x 1).const_mul (-(1 / (2 * ν * t)))).congr
      (ae_of_all _ fun y ↦ by ring)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x' y ↦ -((x' - t - y) / (2 * ν * t)) * chWeight ρ₀ ν t x' y)
    (F' := fun x' y ↦ (((x' - t - y) / (2 * ν * t)) ^ 2 - 1 / (2 * ν * t)) *
      chWeight ρ₀ ν t x' y)
    (s := Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun x' ↦
      (by unfold chWeight; fun_prop : Continuous _).aestronglyMeasurable)
    hint_x (by unfold chWeight; fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun y x' hx' ↦ ?_) hb_int (ae_of_all _ fun y x' _ ↦ ?_)).2
  · have hx'le : |x'| ≤ |x| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hx'
      have := abs_sub_abs_le_abs_sub x' x; linarith
    have h0 := hbd0 t ⟨le_rfl, le_rfl⟩ x' hx'le y
    have h2 := hbd2 t ⟨le_rfl, le_rfl⟩ x' hx'le y
    rw [pow_zero, one_mul] at h0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (chWeight_pos _ _ _ _ _)]
    have htri : |((x' - t - y) / (2 * ν * t)) ^ 2 - 1 / (2 * ν * t)| ≤
        |x' - t - y| ^ 2 / (2 * ν * t) ^ 2 + 1 / (2 * ν * t) := by
      calc |((x' - t - y) / (2 * ν * t)) ^ 2 - 1 / (2 * ν * t)|
          ≤ |((x' - t - y) / (2 * ν * t)) ^ 2| + |1 / (2 * ν * t)| := abs_sub _ _
        _ = |x' - t - y| ^ 2 / (2 * ν * t) ^ 2 + 1 / (2 * ν * t) := by
            rw [abs_pow, abs_div, div_pow, abs_of_pos (by positivity : 0 < 2 * ν * t),
              abs_of_pos (by positivity : 0 < 1 / (2 * ν * t))]
    have hmul := mul_le_mul_of_nonneg_right htri (chWeight_pos ρ₀ ν t x' y).le
    have h1 : |x' - t - y| ^ 2 / (2 * ν * t) ^ 2 * chWeight ρ₀ ν t x' y ≤
        C₂ / (2 * ν * t) ^ 2 * Real.exp (-(1 / (32 * ν * t)) * y ^ 2) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h2 (by positivity)
    have h2' : 1 / (2 * ν * t) * chWeight ρ₀ ν t x' y ≤
        C₀ / (2 * ν * t) * Real.exp (-(1 / (32 * ν * t)) * y ^ 2) := by
      rw [one_div_mul_eq_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h0 (by positivity)
    dsimp only [bound, K]
    linarith [add_mul (|x' - t - y| ^ 2 / (2 * ν * t) ^ 2) (1 / (2 * ν * t)) (chWeight ρ₀ ν t x' y),
      add_mul (C₂ / (2 * ν * t) ^ 2) (C₀ / (2 * ν * t)) (Real.exp (-(1 / (32 * ν * t)) * y ^ 2))]
  · have hlin : HasDerivAt (fun z ↦ -((z - t - y) / (2 * ν * t))) (-(1 / (2 * ν * t))) x' := by
      have hsub : HasDerivAt (fun z ↦ z - t - y) 1 x' :=
        ((hasDerivAt_id x').sub_const t).sub_const y
      exact (hsub.div_const (2 * ν * t)).neg
    have hprod := hlin.mul (hasDerivAt_chWeight_x ρ₀ hν ht x' y)
    convert hprod using 1
    ring

private lemma hasDerivAt_chIxx_x {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (chIxx ρ₀ ν t) (chIxxx ρ₀ ν t x) x := by
  have hU := continuous_burgersInitialPotential hmeas hmem
  obtain ⟨C₁, _, hbd1⟩ := pow_w_mul_chWeight_le hmeas hmem hν ht le_rfl
    (show 0 ≤ |x| + 1 by positivity) 1
  obtain ⟨C₃, _, hbd3⟩ := pow_w_mul_chWeight_le hmeas hmem hν ht le_rfl
    (show 0 ≤ |x| + 1 by positivity) 3
  let K : ℝ := C₃ / (2 * ν * t) ^ 3 + 3 * C₁ / (2 * ν * t) ^ 2
  let bound : ℝ → ℝ := fun y ↦ K * Real.exp (-(1 / (32 * ν * t)) * y ^ 2)
  have hb_int : Integrable bound volume :=
    (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / (32 * ν * t) by positivity)).const_mul _
  have hint_xx : Integrable
      (fun y ↦ (((x - t - y) / (2 * ν * t)) ^ 2 - 1 / (2 * ν * t)) * chWeight ρ₀ ν t x y)
      volume := by
    have h2 := (integrable_pow_w_mul_chWeight hmeas hmem hν ht x 2).const_mul (1 / (2 * ν * t) ^ 2)
    have h0 := (integrable_pow_w_mul_chWeight hmeas hmem hν ht x 0).const_mul (1 / (2 * ν * t))
    exact (h2.sub h0).congr (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply]; ring)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x' y ↦ (((x' - t - y) / (2 * ν * t)) ^ 2 - 1 / (2 * ν * t)) *
      chWeight ρ₀ ν t x' y)
    (F' := fun x' y ↦ (-(((x' - t - y) / (2 * ν * t)) ^ 3) +
      3 * (x' - t - y) / (2 * ν * t) ^ 2) * chWeight ρ₀ ν t x' y)
    (s := Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun x' ↦
      (by unfold chWeight; fun_prop : Continuous _).aestronglyMeasurable)
    hint_xx (by unfold chWeight; fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun y x' hx' ↦ ?_) hb_int (ae_of_all _ fun y x' _ ↦ ?_)).2
  · have hx'le : |x'| ≤ |x| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hx'
      have := abs_sub_abs_le_abs_sub x' x; linarith
    have h1 := hbd1 t ⟨le_rfl, le_rfl⟩ x' hx'le y
    have h3 := hbd3 t ⟨le_rfl, le_rfl⟩ x' hx'le y
    rw [pow_one] at h1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (chWeight_pos _ _ _ _ _)]
    have htri : |-(((x' - t - y) / (2 * ν * t)) ^ 3) + 3 * (x' - t - y) / (2 * ν * t) ^ 2| ≤
        |x' - t - y| ^ 3 / (2 * ν * t) ^ 3 + 3 * |x' - t - y| / (2 * ν * t) ^ 2 := by
      calc |-(((x' - t - y) / (2 * ν * t)) ^ 3) + 3 * (x' - t - y) / (2 * ν * t) ^ 2|
          ≤ |-(((x' - t - y) / (2 * ν * t)) ^ 3)| + |3 * (x' - t - y) / (2 * ν * t) ^ 2| :=
            abs_add_le _ _
        _ = |x' - t - y| ^ 3 / (2 * ν * t) ^ 3 + 3 * |x' - t - y| / (2 * ν * t) ^ 2 := by
            rw [abs_neg, abs_pow, abs_div, div_pow, abs_of_pos (by positivity : 0 < 2 * ν * t),
              abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3),
              abs_of_pos (by positivity : 0 < (2 * ν * t) ^ 2)]
    have hmul := mul_le_mul_of_nonneg_right htri (chWeight_pos ρ₀ ν t x' y).le
    have ha : |x' - t - y| ^ 3 / (2 * ν * t) ^ 3 * chWeight ρ₀ ν t x' y ≤
        C₃ / (2 * ν * t) ^ 3 * Real.exp (-(1 / (32 * ν * t)) * y ^ 2) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h3 (by positivity)
    have hb : 3 * |x' - t - y| / (2 * ν * t) ^ 2 * chWeight ρ₀ ν t x' y ≤
        3 * C₁ / (2 * ν * t) ^ 2 * Real.exp (-(1 / (32 * ν * t)) * y ^ 2) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)]) (by positivity)
    dsimp only [bound, K]
    linarith [add_mul (|x' - t - y| ^ 3 / (2 * ν * t) ^ 3) (3 * |x' - t - y| / (2 * ν * t) ^ 2)
        (chWeight ρ₀ ν t x' y),
      add_mul (C₃ / (2 * ν * t) ^ 3) (3 * C₁ / (2 * ν * t) ^ 2)
        (Real.exp (-(1 / (32 * ν * t)) * y ^ 2))]
  · have hsub : HasDerivAt (fun z ↦ (z - t - y) / (2 * ν * t)) (1 / (2 * ν * t)) x' :=
      (((hasDerivAt_id x').sub_const t).sub_const y).div_const (2 * ν * t)
    have hfac : HasDerivAt (fun z ↦ ((z - t - y) / (2 * ν * t)) ^ 2 - 1 / (2 * ν * t))
        (2 * ((x' - t - y) / (2 * ν * t)) ^ 1 * (1 / (2 * ν * t))) x' :=
      (hsub.pow 2).sub_const _
    have hprod := hfac.mul (hasDerivAt_chWeight_x ρ₀ hν ht x' y)
    convert hprod using 1
    field_simp [hν.ne', ht.ne']; ring

private lemma hasDerivAt_chI_t {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ chI ρ₀ ν s x) (chIt ρ₀ ν t x) t := by
  have hU := continuous_burgersInitialPotential hmeas hmem
  let t₁ : ℝ := t / 2
  let t₂ : ℝ := 3 * t / 2
  have ht₁ : 0 < t₁ := half_pos ht
  have ht₁₂ : t₁ ≤ t₂ := by dsimp only [t₁, t₂]; linarith
  have hs_mem : Icc t₁ t₂ ∈ nhds t :=
    Icc_mem_nhds (by dsimp only [t₁]; linarith) (by dsimp only [t₂]; linarith)
  obtain ⟨C₁, _, hbd1⟩ := pow_w_mul_chWeight_le hmeas hmem hν ht₁ ht₁₂ (abs_nonneg x) 1
  obtain ⟨C₂, _, hbd2⟩ := pow_w_mul_chWeight_le hmeas hmem hν ht₁ ht₁₂ (abs_nonneg x) 2
  let K : ℝ := C₂ / (4 * ν * t₁ ^ 2) + C₁ / (2 * ν * t₁)
  let bound : ℝ → ℝ := fun y ↦ K * Real.exp (-(1 / (32 * ν * t₂)) * y ^ 2)
  have hb_int : Integrable bound volume :=
    (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / (32 * ν * t₂) by positivity)).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y ↦ chWeight ρ₀ ν s x y)
    (F' := fun s y ↦ ((x - s - y) ^ 2 / (4 * ν * s ^ 2) + (x - s - y) / (2 * ν * s)) *
      chWeight ρ₀ ν s x y)
    hs_mem
    (Eventually.of_forall fun s ↦
      (by unfold chWeight; fun_prop : Continuous _).aestronglyMeasurable)
    (by simpa using integrable_pow_w_mul_chWeight hmeas hmem hν ht x 0)
    (by unfold chWeight; fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun y s hs ↦ ?_) hb_int
    (ae_of_all _ fun y s hs ↦ hasDerivAt_chWeight_t ρ₀ hν (ht₁.trans_le hs.1) x y)).2
  have hspos : 0 < s := ht₁.trans_le hs.1
  have h1 := hbd1 s hs x le_rfl y
  have h2 := hbd2 s hs x le_rfl y
  rw [pow_one] at h1
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (chWeight_pos _ _ _ _ _)]
  have htri : |(x - s - y) ^ 2 / (4 * ν * s ^ 2) + (x - s - y) / (2 * ν * s)| ≤
      |x - s - y| ^ 2 / (4 * ν * t₁ ^ 2) + |x - s - y| / (2 * ν * t₁) := by
    calc |(x - s - y) ^ 2 / (4 * ν * s ^ 2) + (x - s - y) / (2 * ν * s)|
        ≤ |(x - s - y) ^ 2 / (4 * ν * s ^ 2)| + |(x - s - y) / (2 * ν * s)| := abs_add_le _ _
      _ = |x - s - y| ^ 2 / (4 * ν * s ^ 2) + |x - s - y| / (2 * ν * s) := by
          rw [abs_div, abs_div, abs_pow, abs_of_pos (by positivity : 0 < 4 * ν * s ^ 2),
            abs_of_pos (by positivity : 0 < 2 * ν * s)]
      _ ≤ |x - s - y| ^ 2 / (4 * ν * t₁ ^ 2) + |x - s - y| / (2 * ν * t₁) := by
          gcongr
          · exact hs.1
          · exact hs.1
  have hmul := mul_le_mul_of_nonneg_right htri (chWeight_pos ρ₀ ν s x y).le
  have ha : |x - s - y| ^ 2 / (4 * ν * t₁ ^ 2) * chWeight ρ₀ ν s x y ≤
      C₂ / (4 * ν * t₁ ^ 2) * Real.exp (-(1 / (32 * ν * t₂)) * y ^ 2) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h2 (by positivity)
  have hb : |x - s - y| / (2 * ν * t₁) * chWeight ρ₀ ν s x y ≤
      C₁ / (2 * ν * t₁) * Real.exp (-(1 / (32 * ν * t₂)) * y ^ 2) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  dsimp only [bound, K]
  linarith [add_mul (|x - s - y| ^ 2 / (4 * ν * t₁ ^ 2)) (|x - s - y| / (2 * ν * t₁))
      (chWeight ρ₀ ν s x y),
    add_mul (C₂ / (4 * ν * t₁ ^ 2)) (C₁ / (2 * ν * t₁))
      (Real.exp (-(1 / (32 * ν * t₂)) * y ^ 2))]

private lemma hasDerivAt_chIx_t {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ chIx ρ₀ ν s x) (chItx ρ₀ ν t x) t := by
  have hU := continuous_burgersInitialPotential hmeas hmem
  let t₁ : ℝ := t / 2
  let t₂ : ℝ := 3 * t / 2
  have ht₁ : 0 < t₁ := half_pos ht
  have ht₁₂ : t₁ ≤ t₂ := by dsimp only [t₁, t₂]; linarith
  have hs_mem : Icc t₁ t₂ ∈ nhds t :=
    Icc_mem_nhds (by dsimp only [t₁]; linarith) (by dsimp only [t₂]; linarith)
  obtain ⟨C₀, _, hbd0⟩ := pow_w_mul_chWeight_le hmeas hmem hν ht₁ ht₁₂ (abs_nonneg x) 0
  obtain ⟨C₁, _, hbd1⟩ := pow_w_mul_chWeight_le hmeas hmem hν ht₁ ht₁₂ (abs_nonneg x) 1
  obtain ⟨C₂, _, hbd2⟩ := pow_w_mul_chWeight_le hmeas hmem hν ht₁ ht₁₂ (abs_nonneg x) 2
  obtain ⟨C₃, _, hbd3⟩ := pow_w_mul_chWeight_le hmeas hmem hν ht₁ ht₁₂ (abs_nonneg x) 3
  let K : ℝ := C₃ / (8 * ν ^ 2 * t₁ ^ 3) + C₂ / (4 * ν ^ 2 * t₁ ^ 2) +
    C₁ / (2 * ν * t₁ ^ 2) + C₀ / (2 * ν * t₁)
  let bound : ℝ → ℝ := fun y ↦ K * Real.exp (-(1 / (32 * ν * t₂)) * y ^ 2)
  have hb_int : Integrable bound volume :=
    (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / (32 * ν * t₂) by positivity)).const_mul _
  have hint_x : Integrable
      (fun y ↦ -((x - t - y) / (2 * ν * t)) * chWeight ρ₀ ν t x y) volume :=
    ((integrable_pow_w_mul_chWeight hmeas hmem hν ht x 1).const_mul (-(1 / (2 * ν * t)))).congr
      (ae_of_all _ fun y ↦ by ring)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y ↦ -((x - s - y) / (2 * ν * s)) * chWeight ρ₀ ν s x y)
    (F' := fun s y ↦ (-(x - s - y) ^ 3 / (8 * ν ^ 2 * s ^ 3) -
      (x - s - y) ^ 2 / (4 * ν ^ 2 * s ^ 2) +
      (x - s - y) / (2 * ν * s ^ 2) + 1 / (2 * ν * s)) * chWeight ρ₀ ν s x y)
    hs_mem
    (Eventually.of_forall fun s ↦
      (by unfold chWeight; fun_prop : Continuous _).aestronglyMeasurable)
    hint_x (by unfold chWeight; fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun y s hs ↦ ?_) hb_int (ae_of_all _ fun y s hs ↦ ?_)).2
  · have hspos : 0 < s := ht₁.trans_le hs.1
    have h0 := hbd0 s hs x le_rfl y
    have h1 := hbd1 s hs x le_rfl y
    have h2 := hbd2 s hs x le_rfl y
    have h3 := hbd3 s hs x le_rfl y
    rw [pow_zero, one_mul] at h0; rw [pow_one] at h1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (chWeight_pos _ _ _ _ _)]
    have htri : |-(x - s - y) ^ 3 / (8 * ν ^ 2 * s ^ 3) - (x - s - y) ^ 2 / (4 * ν ^ 2 * s ^ 2) +
        (x - s - y) / (2 * ν * s ^ 2) + 1 / (2 * ν * s)| ≤
        |x - s - y| ^ 3 / (8 * ν ^ 2 * t₁ ^ 3) + |x - s - y| ^ 2 / (4 * ν ^ 2 * t₁ ^ 2) +
        |x - s - y| / (2 * ν * t₁ ^ 2) + 1 / (2 * ν * t₁) := by
      have ha1 := abs_add_le (-(x - s - y) ^ 3 / (8 * ν ^ 2 * s ^ 3) -
        (x - s - y) ^ 2 / (4 * ν ^ 2 * s ^ 2) + (x - s - y) / (2 * ν * s ^ 2))
        (1 / (2 * ν * s))
      have ha2 := abs_add_le (-(x - s - y) ^ 3 / (8 * ν ^ 2 * s ^ 3) -
        (x - s - y) ^ 2 / (4 * ν ^ 2 * s ^ 2)) ((x - s - y) / (2 * ν * s ^ 2))
      have ha3 := abs_sub (-(x - s - y) ^ 3 / (8 * ν ^ 2 * s ^ 3))
        ((x - s - y) ^ 2 / (4 * ν ^ 2 * s ^ 2))
      have hb3 : |-(x - s - y) ^ 3 / (8 * ν ^ 2 * s ^ 3)| ≤
          |x - s - y| ^ 3 / (8 * ν ^ 2 * t₁ ^ 3) := by
        rw [abs_div, abs_neg, abs_pow, abs_of_pos (by positivity : 0 < 8 * ν ^ 2 * s ^ 3)]
        gcongr; exact hs.1
      have hb2 : |(x - s - y) ^ 2 / (4 * ν ^ 2 * s ^ 2)| ≤
          |x - s - y| ^ 2 / (4 * ν ^ 2 * t₁ ^ 2) := by
        rw [abs_div, abs_pow, abs_of_pos (by positivity : 0 < 4 * ν ^ 2 * s ^ 2)]
        gcongr; exact hs.1
      have hb1 : |(x - s - y) / (2 * ν * s ^ 2)| ≤ |x - s - y| / (2 * ν * t₁ ^ 2) := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ν * s ^ 2)]
        gcongr; exact hs.1
      have hb0 : |1 / (2 * ν * s)| ≤ 1 / (2 * ν * t₁) := by
        rw [abs_of_pos (by positivity : 0 < 1 / (2 * ν * s))]
        gcongr; exact hs.1
      linarith
    have hmul := mul_le_mul_of_nonneg_right htri (chWeight_pos ρ₀ ν s x y).le
    have h3' : |x - s - y| ^ 3 / (8 * ν ^ 2 * t₁ ^ 3) * chWeight ρ₀ ν s x y ≤
        C₃ / (8 * ν ^ 2 * t₁ ^ 3) * Real.exp (-(1 / (32 * ν * t₂)) * y ^ 2) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h3 (by positivity)
    have h2' : |x - s - y| ^ 2 / (4 * ν ^ 2 * t₁ ^ 2) * chWeight ρ₀ ν s x y ≤
        C₂ / (4 * ν ^ 2 * t₁ ^ 2) * Real.exp (-(1 / (32 * ν * t₂)) * y ^ 2) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h2 (by positivity)
    have h1' : |x - s - y| / (2 * ν * t₁ ^ 2) * chWeight ρ₀ ν s x y ≤
        C₁ / (2 * ν * t₁ ^ 2) * Real.exp (-(1 / (32 * ν * t₂)) * y ^ 2) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    have h0' : 1 / (2 * ν * t₁) * chWeight ρ₀ ν s x y ≤
        C₀ / (2 * ν * t₁) * Real.exp (-(1 / (32 * ν * t₂)) * y ^ 2) := by
      rw [one_div_mul_eq_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h0 (by positivity)
    dsimp only [bound, K]
    nlinarith
  · have hspos : 0 < s := ht₁.trans_le hs.1
    have hsub : HasDerivAt (fun r ↦ x - r - y) (-1) s := by
      simpa using ((hasDerivAt_const s x).sub (hasDerivAt_id s)).sub_const y
    have hden : HasDerivAt (fun r ↦ 2 * ν * r) (2 * ν) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * ν)
    have hfac : HasDerivAt (fun r ↦ -((x - r - y) / (2 * ν * r)))
        (-(((-1) * (2 * ν * s) - (x - s - y) * (2 * ν)) / (2 * ν * s) ^ 2)) s :=
      (hsub.div hden (by positivity)).neg
    have hprod := hfac.mul (hasDerivAt_chWeight_t ρ₀ hν hspos x y)
    convert hprod using 1
    field_simp [hν.ne', hspos.ne']; ring

private lemma chIt_eq {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀) (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1)
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    chIt ρ₀ ν t x = ν * chIxx ρ₀ ν t x - chIx ρ₀ ν t x + 1 / (2 * t) * chI ρ₀ ν t x := by
  have hi0 := integrable_pow_w_mul_chWeight hmeas hmem hν ht x 0
  have hi1 := integrable_pow_w_mul_chWeight hmeas hmem hν ht x 1
  have hi2 := integrable_pow_w_mul_chWeight hmeas hmem hν ht x 2
  have hIxx : Integrable
      (fun y ↦ (((x - t - y) / (2 * ν * t)) ^ 2 - 1 / (2 * ν * t)) * chWeight ρ₀ ν t x y)
      volume :=
    ((hi2.const_mul (1 / (2 * ν * t) ^ 2)).sub (hi0.const_mul (1 / (2 * ν * t)))).congr
      (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply]; ring)
  have hIx : Integrable (fun y ↦ -((x - t - y) / (2 * ν * t)) * chWeight ρ₀ ν t x y) volume :=
    (hi1.const_mul (-(1 / (2 * ν * t)))).congr (ae_of_all _ fun y ↦ by ring)
  have hI : Integrable (fun y ↦ chWeight ρ₀ ν t x y) volume := by simpa using hi0
  have hsub_int : Integrable (fun y ↦ ν * ((((x - t - y) / (2 * ν * t)) ^ 2 - 1 / (2 * ν * t)) *
      chWeight ρ₀ ν t x y) - -((x - t - y) / (2 * ν * t)) * chWeight ρ₀ ν t x y) volume :=
    (hIxx.const_mul ν).sub hIx
  dsimp only [chIt, chIxx, chIx, chI]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hIxx.const_mul ν) hIx,
    ← integral_add hsub_int (hI.const_mul (1 / (2 * t)))]
  congr 1; ext y
  field_simp [hν.ne', ht.ne']; ring

private lemma chItx_eq {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀) (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1)
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    chItx ρ₀ ν t x = ν * chIxxx ρ₀ ν t x - chIxx ρ₀ ν t x + 1 / (2 * t) * chIx ρ₀ ν t x := by
  have hi0 := integrable_pow_w_mul_chWeight hmeas hmem hν ht x 0
  have hi1 := integrable_pow_w_mul_chWeight hmeas hmem hν ht x 1
  have hi2 := integrable_pow_w_mul_chWeight hmeas hmem hν ht x 2
  have hi3 := integrable_pow_w_mul_chWeight hmeas hmem hν ht x 3
  have hIxxx : Integrable
      (fun y ↦ (-(((x - t - y) / (2 * ν * t)) ^ 3) + 3 * (x - t - y) / (2 * ν * t) ^ 2) *
        chWeight ρ₀ ν t x y) volume :=
    ((hi3.const_mul (-(1 / (2 * ν * t) ^ 3))).add (hi1.const_mul (3 / (2 * ν * t) ^ 2))).congr
      (ae_of_all _ fun y ↦ by dsimp only [Pi.add_apply]; ring)
  have hIxx : Integrable
      (fun y ↦ (((x - t - y) / (2 * ν * t)) ^ 2 - 1 / (2 * ν * t)) * chWeight ρ₀ ν t x y)
      volume :=
    ((hi2.const_mul (1 / (2 * ν * t) ^ 2)).sub (hi0.const_mul (1 / (2 * ν * t)))).congr
      (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply]; ring)
  have hIx : Integrable (fun y ↦ -((x - t - y) / (2 * ν * t)) * chWeight ρ₀ ν t x y) volume :=
    (hi1.const_mul (-(1 / (2 * ν * t)))).congr (ae_of_all _ fun y ↦ by ring)
  have hsub_int : Integrable (fun y ↦ ν * ((-(((x - t - y) / (2 * ν * t)) ^ 3) +
      3 * (x - t - y) / (2 * ν * t) ^ 2) * chWeight ρ₀ ν t x y) -
      (((x - t - y) / (2 * ν * t)) ^ 2 - 1 / (2 * ν * t)) * chWeight ρ₀ ν t x y) volume :=
    (hIxxx.const_mul ν).sub hIxx
  dsimp only [chItx, chIxxx, chIxx, chIx]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hIxxx.const_mul ν) hIxx,
    ← integral_add hsub_int (hIx.const_mul (1 / (2 * t)))]
  congr 1; ext y
  field_simp [hν.ne', ht.ne']; ring

end ColeHopfKernel

/-! ### 2. Viscous Burgers Solution, Laplace Limit, and Monotone-Slope Convergence -/

section ViscousBurgers

/-- Cole–Hopf viscous Burgers potential $\nu \log I_\nu(t, x)$. -/
noncomputable def chPot (ρ₀ : ℝ → ℝ) (ν t x : ℝ) : ℝ :=
  ν * Real.log (chI ρ₀ ν t x)

@[simp] lemma chPot_zero_visc (ρ₀ : ℝ → ℝ) (t x : ℝ) : chPot ρ₀ 0 t x = 0 := by
  simp [chPot]

/-- Cole–Hopf viscous Burgers density $\rho_\nu(t, x) = \partial_x(\nu \log I_\nu(t, x))$. -/
noncomputable def chRho (ρ₀ : ℝ → ℝ) (ν t x : ℝ) : ℝ :=
  ν * chIx ρ₀ ν t x / chI ρ₀ ν t x

@[simp] lemma chRho_zero_visc (ρ₀ : ℝ → ℝ) (t x : ℝ) : chRho ρ₀ 0 t x = 0 := by
  simp [chRho]

/-- First spatial derivative $\partial_x \rho_\nu(t, x)$ of the Cole–Hopf viscous density. -/
noncomputable def chRhoX (ρ₀ : ℝ → ℝ) (ν t x : ℝ) : ℝ :=
  ν * (chIxx ρ₀ ν t x * chI ρ₀ ν t x - chIx ρ₀ ν t x ^ 2) / chI ρ₀ ν t x ^ 2

@[simp] lemma chRhoX_zero_visc (ρ₀ : ℝ → ℝ) (t x : ℝ) : chRhoX ρ₀ 0 t x = 0 := by
  simp [chRhoX]

/-- Second spatial derivative $\partial_{xx} \rho_\nu(t, x)$ of the Cole–Hopf viscous density. -/
noncomputable def chRhoXX (ρ₀ : ℝ → ℝ) (ν t x : ℝ) : ℝ :=
  ν * (chIxxx ρ₀ ν t x * chI ρ₀ ν t x ^ 2 -
      3 * chIx ρ₀ ν t x * chIxx ρ₀ ν t x * chI ρ₀ ν t x + 2 * chIx ρ₀ ν t x ^ 3) /
    chI ρ₀ ν t x ^ 3

@[simp] lemma chRhoXX_zero_visc (ρ₀ : ℝ → ℝ) (t x : ℝ) : chRhoXX ρ₀ 0 t x = 0 := by
  simp [chRhoXX]

/-- Time derivative $\partial_t \rho_\nu(t, x)$ of the Cole–Hopf viscous density. -/
noncomputable def chRhoT (ρ₀ : ℝ → ℝ) (ν t x : ℝ) : ℝ :=
  ν * (chItx ρ₀ ν t x * chI ρ₀ ν t x - chIx ρ₀ ν t x * chIt ρ₀ ν t x) / chI ρ₀ ν t x ^ 2

@[simp] lemma chRhoT_zero_visc (ρ₀ : ℝ → ℝ) (t x : ℝ) : chRhoT ρ₀ 0 t x = 0 := by
  simp [chRhoT]

lemma hasDerivAt_chPot_x {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (chPot ρ₀ ν t) (chRho ρ₀ ν t x) x := by
  have hIpos := chI_pos hmeas hmem hν ht x
  have hlog := (hasDerivAt_chI_x hmeas hmem hν ht x).log hIpos.ne'
  have hmul := hlog.const_mul ν
  change HasDerivAt (fun y ↦ ν * Real.log (chI ρ₀ ν t y)) (ν * chIx ρ₀ ν t x / chI ρ₀ ν t x) x
  convert hmul using 1
  ring

lemma hasDerivAt_chRho_x {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (chRho ρ₀ ν t) (chRhoX ρ₀ ν t x) x := by
  have hIpos := chI_pos hmeas hmem hν ht x
  have hnum := (hasDerivAt_chIx_x hmeas hmem hν ht x).const_mul ν
  have hden := hasDerivAt_chI_x hmeas hmem hν ht x
  change HasDerivAt (fun y ↦ ν * chIx ρ₀ ν t y / chI ρ₀ ν t y)
    (ν * (chIxx ρ₀ ν t x * chI ρ₀ ν t x - chIx ρ₀ ν t x ^ 2) / chI ρ₀ ν t x ^ 2) x
  convert hnum.div hden hIpos.ne' using 1
  ring

lemma hasDerivAt_chRhoX_x {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (chRhoX ρ₀ ν t) (chRhoXX ρ₀ ν t x) x := by
  have hIpos := chI_pos hmeas hmem hν ht x
  have hI := hasDerivAt_chI_x hmeas hmem hν ht x
  have hIx := hasDerivAt_chIx_x hmeas hmem hν ht x
  have hIxx := hasDerivAt_chIxx_x hmeas hmem hν ht x
  have hnum := (((hIxx.mul hI).sub (hIx.pow 2)).const_mul ν)
  have hden := hI.pow 2
  change HasDerivAt (fun y ↦ ν * (chIxx ρ₀ ν t y * chI ρ₀ ν t y - chIx ρ₀ ν t y ^ 2) /
      chI ρ₀ ν t y ^ 2)
    (ν * (chIxxx ρ₀ ν t x * chI ρ₀ ν t x ^ 2 -
      3 * chIx ρ₀ ν t x * chIxx ρ₀ ν t x * chI ρ₀ ν t x + 2 * chIx ρ₀ ν t x ^ 3) /
      chI ρ₀ ν t x ^ 3) x
  convert hnum.div hden (pow_ne_zero 2 hIpos.ne') using 1
  dsimp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp [hIpos.ne']; ring

lemma hasDerivAt_chRho_t {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ chRho ρ₀ ν s x) (chRhoT ρ₀ ν t x) t := by
  have hIpos := chI_pos hmeas hmem hν ht x
  have hnum := (hasDerivAt_chIx_t hmeas hmem hν ht x).const_mul ν
  have hden := hasDerivAt_chI_t hmeas hmem hν ht x
  change HasDerivAt (fun s ↦ ν * chIx ρ₀ ν s x / chI ρ₀ ν s x)
    (ν * (chItx ρ₀ ν t x * chI ρ₀ ν t x - chIx ρ₀ ν t x * chIt ρ₀ ν t x) /
      chI ρ₀ ν t x ^ 2) t
  convert hnum.div hden hIpos.ne' using 1
  ring

lemma chRho_viscous_burgers {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    chRhoT ρ₀ ν t x + (1 - 2 * chRho ρ₀ ν t x) * chRhoX ρ₀ ν t x =
      ν * chRhoXX ρ₀ ν t x := by
  have hIpos := chI_pos hmeas hmem hν ht x
  dsimp only [chRhoT, chRho, chRhoX, chRhoXX]
  rw [chIt_eq hmeas hmem hν ht x, chItx_eq hmeas hmem hν ht x]
  field_simp [hIpos.ne', ht.ne']; ring

private lemma chRhoX_add_nonneg {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    0 ≤ chRhoX ρ₀ ν t x + 1 / (2 * t) := by
  have hIpos := chI_pos hmeas hmem hν ht x
  have hi0 := integrable_pow_w_mul_chWeight hmeas hmem hν ht x 0
  have hi1 := integrable_pow_w_mul_chWeight hmeas hmem hν ht x 1
  have hi2 := integrable_pow_w_mul_chWeight hmeas hmem hν ht x 2
  set m : ℝ := chIx ρ₀ ν t x / chI ρ₀ ν t x
  have hsq_nn : 0 ≤ ∫ y : ℝ, (-(x - t - y) / (2 * ν * t) - m) ^ 2 * chWeight ρ₀ ν t x y :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (chWeight_pos _ _ _ _ _).le
  have hvar : ∫ y : ℝ, (-(x - t - y) / (2 * ν * t) - m) ^ 2 * chWeight ρ₀ ν t x y =
      (chIxx ρ₀ ν t x + 1 / (2 * ν * t) * chI ρ₀ ν t x) -
        2 * m * chIx ρ₀ ν t x + m ^ 2 * chI ρ₀ ν t x := by
    have hA : Integrable (fun y ↦ ((x - t - y) / (2 * ν * t)) ^ 2 * chWeight ρ₀ ν t x y) volume :=
      (hi2.const_mul (1 / (2 * ν * t) ^ 2)).congr (ae_of_all _ fun y ↦ by ring)
    have hB : Integrable (fun y ↦ -((x - t - y) / (2 * ν * t)) * chWeight ρ₀ ν t x y) volume :=
      (hi1.const_mul (-(1 / (2 * ν * t)))).congr (ae_of_all _ fun y ↦ by ring)
    have hC : Integrable (fun y ↦ chWeight ρ₀ ν t x y) volume := by simpa using hi0
    have hIxx_eq : chIxx ρ₀ ν t x + 1 / (2 * ν * t) * chI ρ₀ ν t x =
        ∫ y : ℝ, ((x - t - y) / (2 * ν * t)) ^ 2 * chWeight ρ₀ ν t x y := by
      dsimp only [chIxx, chI]
      have hsub : Integrable
          (fun y ↦ (((x - t - y) / (2 * ν * t)) ^ 2 - 1 / (2 * ν * t)) * chWeight ρ₀ ν t x y)
          volume := (hA.sub (hC.const_mul (1 / (2 * ν * t)))).congr
        (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply]; ring)
      rw [← integral_const_mul, ← integral_add hsub (hC.const_mul (1 / (2 * ν * t)))]
      congr 1; ext y; ring
    rw [hIxx_eq]
    dsimp only [chIx, chI]
    have hsub1 : Integrable (fun y ↦ ((x - t - y) / (2 * ν * t)) ^ 2 * chWeight ρ₀ ν t x y -
        2 * m * (-((x - t - y) / (2 * ν * t)) * chWeight ρ₀ ν t x y)) volume :=
      hA.sub (hB.const_mul (2 * m))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hA (hB.const_mul (2 * m)),
      ← integral_add hsub1 (hC.const_mul (m ^ 2))]
    congr 1; ext y; ring
  have hrel : chRhoX ρ₀ ν t x + 1 / (2 * t) =
      ν / chI ρ₀ ν t x * ((chIxx ρ₀ ν t x + 1 / (2 * ν * t) * chI ρ₀ ν t x) -
        2 * m * chIx ρ₀ ν t x + m ^ 2 * chI ρ₀ ν t x) := by
    dsimp only [chRhoX, m]
    field_simp [hIpos.ne', hν.ne', ht.ne']; ring
  rw [hrel, ← hvar]
  exact mul_nonneg (by positivity) hsq_nn

private lemma monotone_chRho_add_div {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    Monotone (fun x ↦ chRho ρ₀ ν t x + x / (2 * t)) := by
  refine monotone_of_deriv_nonneg ?_ fun x ↦ ?_
  · exact fun x ↦ ((hasDerivAt_chRho_x hmeas hmem hν ht x).add
      ((hasDerivAt_id x).div_const (2 * t))).differentiableAt
  · have hd : HasDerivAt (fun u ↦ chRho ρ₀ ν t u + u / (2 * t))
        (chRhoX ρ₀ ν t x + 1 / (2 * t)) x :=
      (hasDerivAt_chRho_x hmeas hmem hν ht x).add ((hasDerivAt_id x).div_const (2 * t))
    rw [hd.deriv]
    exact chRhoX_add_nonneg hmeas hmem hν ht x

/-- Laplace's method: $\nu \log I_\nu(t, x) \to U(t, x)$ as $\nu \downarrow 0$. -/
private lemma tendsto_chPot_nhds {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ chPot ρ₀ (1 / ((n : ℝ) + 1)) t x) atTop
      (nhds (burgersHopfLaxPotential ρ₀ t x)) := by
  set M := burgersHopfLaxPotential ρ₀ t x
  let f : ℝ → ℝ := fun y ↦ burgersInitialPotential ρ₀ y - (x - t - y) ^ 2 / (4 * t)
  have hf_eq : ∀ y, f y = burgersInitialPotential ρ₀ y - (t - (x - y)) ^ 2 / (4 * t) := fun y ↦ by
    dsimp only [f]; congr 2; ring
  have hf_le : ∀ y, f y ≤ M := fun y ↦ by
    rw [hf_eq y]; exact hopfLaxObj_le_burgersHopfLaxPotential hmeas hmem ht x y
  have hf_cont : Continuous f := by
    have hU := continuous_burgersInitialPotential hmeas hmem; unfold f; fun_prop
  obtain ⟨y₀, _, hy₀_eq⟩ := exists_maximizer_burgersHopfLaxPotential hmeas hmem ht x
  have hfy₀ : f y₀ = M := by rw [hf_eq y₀, hy₀_eq]
  have hI1_pos : 0 < chI ρ₀ 1 t x := chI_pos hmeas hmem zero_lt_one ht x
  have hI1_int : Integrable (fun y ↦ chWeight ρ₀ 1 t x y) volume := by
    simpa using integrable_pow_w_mul_chWeight hmeas hmem zero_lt_one ht x 0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := y₀)) (ε / 2) (half_pos hε)
  have hlog_lo : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * Real.log (2 * δ)) atTop (nhds 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (Real.log (2 * δ))
  have hlog_hi : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (Real.log (chI ρ₀ 1 t x) - M))
      atTop (nhds 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (Real.log (chI ρ₀ 1 t x) - M)
  have hev1 : ∀ᶠ n : ℕ in atTop, dist ((1 / ((n : ℝ) + 1)) * Real.log (2 * δ)) 0 < ε / 2 :=
    hlog_lo.eventually (Metric.ball_mem_nhds 0 (half_pos hε))
  have hev2 : ∀ᶠ n : ℕ in atTop,
      dist ((1 / ((n : ℝ) + 1)) * (Real.log (chI ρ₀ 1 t x) - M)) 0 < ε :=
    hlog_hi.eventually (Metric.ball_mem_nhds 0 hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev1.and hev2)
  refine ⟨N, fun n hn ↦ ?_⟩
  let ν : ℝ := 1 / ((n : ℝ) + 1)
  have hν : 0 < ν := by positivity
  have hν_le : ν ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hIn_pos : 0 < chI ρ₀ ν t x := chI_pos hmeas hmem hν ht x
  have hIn_int : Integrable (fun y ↦ chWeight ρ₀ ν t x y) volume := by
    simpa using integrable_pow_w_mul_chWeight hmeas hmem hν ht x 0
  have hwt_eq : ∀ y, chWeight ρ₀ ν t x y = Real.exp (f y / ν) := fun y ↦ by
    dsimp only [chWeight, f]; congr 1; field_simp [hν.ne', ht.ne']
  -- Upper bound: `chWeight ν y ≤ exp ((1 - ν) / ν * M) * chWeight 1 y`
  have hup_I : chI ρ₀ ν t x ≤ Real.exp ((1 - ν) / ν * M) * chI ρ₀ 1 t x := by
    dsimp only [chI]
    rw [← integral_const_mul]
    refine integral_mono hIn_int (hI1_int.const_mul _) fun y ↦ ?_
    rw [hwt_eq y, show chWeight ρ₀ 1 t x y = Real.exp (f y) by
      dsimp only [chWeight, f]; congr 1; field_simp [ht.ne']]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsplit : f y / ν = (1 - ν) / ν * f y + f y := by field_simp [hν.ne']; ring
    rw [hsplit]
    have hcoeff : 0 ≤ (1 - ν) / ν := div_nonneg (by linarith) hν.le
    linarith [mul_le_mul_of_nonneg_left (hf_le y) hcoeff]
  have hup : chPot ρ₀ ν t x ≤ M + ν * (Real.log (chI ρ₀ 1 t x) - M) := by
    dsimp only [chPot]
    have hlog := Real.log_le_log hIn_pos hup_I
    rw [Real.log_mul (Real.exp_pos _).ne' hI1_pos.ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hν.le
    have hsimp : ν * ((1 - ν) / ν * M + Real.log (chI ρ₀ 1 t x)) =
        M + ν * (Real.log (chI ρ₀ 1 t x) - M) := by field_simp [hν.ne']; ring
    linarith
  -- Lower bound: integrate over `Ioo (y₀ - δ) (y₀ + δ)`
  have hlo_I : (2 * δ) * Real.exp ((M - ε / 2) / ν) ≤ chI ρ₀ ν t x := by
    have hset : ∫ y in Ioo (y₀ - δ) (y₀ + δ), chWeight ρ₀ ν t x y ≤ chI ρ₀ ν t x :=
      setIntegral_le_integral hIn_int (ae_of_all _ fun y ↦ (chWeight_pos _ _ _ _ _).le)
    have hconst : ∫ _ in Ioo (y₀ - δ) (y₀ + δ), Real.exp ((M - ε / 2) / ν) =
        (2 * δ) * Real.exp ((M - ε / 2) / ν) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [← hconst]
    refine le_trans ?_ hset
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      hIn_int.integrableOn measurableSet_Ioo fun y hy ↦ ?_
    rw [hwt_eq y]
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hν.le
    have hdist : dist y y₀ < δ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hfdist := hδ hdist
    rw [Real.dist_eq, hfy₀, abs_lt] at hfdist
    linarith
  have hlo : M - ε / 2 + ν * Real.log (2 * δ) ≤ chPot ρ₀ ν t x := by
    dsimp only [chPot]
    have hlog := Real.log_le_log (by positivity) hlo_I
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hν.le
    have hsimp : ν * (Real.log (2 * δ) + (M - ε / 2) / ν) =
        M - ε / 2 + ν * Real.log (2 * δ) := by field_simp [hν.ne']; ring
    linarith
  have hbd := hN n hn
  rw [Real.dist_eq, sub_zero, Real.dist_eq, sub_zero] at hbd
  rw [Real.dist_eq, abs_lt]
  have hbd1 := abs_lt.mp hbd.1
  have hbd2 := abs_lt.mp hbd.2
  constructor <;> linarith

/-- Reusable monotone-slope squeeze: if potentials $U_n \to U$ pointwise with slopes $r_n$ such
that $u \mapsto r_n(u) + u / (2 t)$ is monotone, then $r_n(x) \to \rho(t, x)$ at every continuity
point $x$ of $y^*(t, \cdot)$. -/
lemma tendsto_of_monotone_slope_squeeze {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {t x : ℝ} (ht : 0 < t)
    (hcont : ContinuousAt (burgersRightMaximizer ρ₀ t) x)
    {Useq rseq : ℕ → ℝ → ℝ}
    (hmono : ∀ n, Monotone (fun u ↦ rseq n u + u / (2 * t)))
    (hint : ∀ n a b, a ≤ b → Useq n b - Useq n a = ∫ u in a..b, rseq n u)
    (hUlim : ∀ z, Tendsto (fun n ↦ Useq n z) atTop (nhds (burgersHopfLaxPotential ρ₀ t z))) :
    Tendsto (fun n ↦ rseq n x) atTop (nhds (burgersHopfLaxDensity ρ₀ t x)) := by
  let g : ℝ → ℝ := fun u ↦ burgersHopfLaxDensity ρ₀ t u + u / (2 * t)
  have hg_eq : ∀ u, g u = 1 / 2 + burgersRightMaximizer ρ₀ t u / (2 * t) := fun u ↦ by
    dsimp only [g]; rw [burgersHopfLaxDensity_def, ite_eq_left ht]; field_simp [ht.ne']; ring
  have hg_cont : ContinuousAt g x := by
    have h1 : ContinuousAt (fun u ↦ 1 / 2 + burgersRightMaximizer ρ₀ t u / (2 * t)) x :=
      continuousAt_const.add (hcont.div_const (2 * t))
    exact h1.congr (Eventually.of_forall fun u ↦ (hg_eq u).symm)
  let G : ℝ → ℝ := fun u ↦ burgersHopfLaxPotential ρ₀ t u + u ^ 2 / (4 * t)
  let Gn : ℕ → ℝ → ℝ := fun n u ↦ Useq n u + u ^ 2 / (4 * t)
  let gn : ℕ → ℝ → ℝ := fun n u ↦ rseq n u + u / (2 * t)
  have hGn_int : ∀ n a b, a ≤ b → Gn n b - Gn n a = ∫ u in a..b, gn n u := by
    intro n a b hab
    have hgn_int : IntervalIntegrable (gn n) volume a b := (hmono n).intervalIntegrable
    have hlin_int : IntervalIntegrable (fun u ↦ u / (2 * t)) volume a b :=
      (continuous_id.div_const (2 * t)).intervalIntegrable a b
    have hr_int : IntervalIntegrable (rseq n) volume a b := by
      have : rseq n = fun u ↦ gn n u - u / (2 * t) := by ext u; dsimp only [gn]; ring
      rw [this]; exact hgn_int.sub hlin_int
    have hlin_val : ∫ u in a..b, u / (2 * t) = (b ^ 2 - a ^ 2) / (4 * t) := by
      rw [intervalIntegral.integral_div, integral_id]; field_simp [ht.ne']; ring
    have hadd : ∫ u in a..b, gn n u =
        (∫ u in a..b, rseq n u) + (b ^ 2 - a ^ 2) / (4 * t) := by
      dsimp only [gn]; rw [intervalIntegral.integral_add hr_int hlin_int, hlin_val]
    dsimp only [Gn]
    rw [hadd, ← hint n a b hab]
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨h, hh_pos, hh⟩ := Metric.continuousAt_iff.mp hg_cont (ε / 2) (half_pos hε)
  have hlo_g : g x - ε / 2 < g (x - h / 2) := by
    have hd : dist (x - h / 2) x < h := by
      rw [Real.dist_eq, show x - h / 2 - x = -(h / 2) by ring, abs_neg,
        abs_of_pos (half_pos hh_pos)]
      linarith
    have := abs_lt.mp (by simpa [Real.dist_eq] using hh hd)
    linarith
  have hhi_g : g (x + h / 2) < g x + ε / 2 := by
    have hd : dist (x + h / 2) x < h := by
      rw [Real.dist_eq, show x + h / 2 - x = h / 2 by ring, abs_of_pos (half_pos hh_pos)]
      linarith
    have := abs_lt.mp (by simpa [Real.dist_eq] using hh hd)
    linarith
  set δ : ℝ := h / 2
  have hδ : 0 < δ := half_pos hh_pos
  have hGn_lim : ∀ z, Tendsto (fun n ↦ Gn n z) atTop (nhds (G z)) := fun z ↦
    (hUlim z).add tendsto_const_nhds
  have hlim_R : Tendsto (fun n ↦ Gn n (x + δ) - Gn n x) atTop (nhds (G (x + δ) - G x)) :=
    (hGn_lim (x + δ)).sub (hGn_lim x)
  have hlim_L : Tendsto (fun n ↦ Gn n x - Gn n (x - δ)) atTop (nhds (G x - G (x - δ))) :=
    (hGn_lim x).sub (hGn_lim (x - δ))
  have hbd_R := (burgersHopfLaxPotential_slope_bounds hmeas hmem ht x (x + δ)).2
  have hbd_L := (burgersHopfLaxPotential_slope_bounds hmeas hmem ht (x - δ) x).1
  have hG_R : G (x + δ) - G x < δ * (g x + ε) := by
    have h1 : G (x + δ) - G x ≤ δ * g (x + δ) := by simpa [G, g] using hbd_R
    have h2 : δ * g (x + δ) < δ * (g x + ε) := by nlinarith
    linarith
  have hG_L : δ * (g x - ε) < G x - G (x - δ) := by
    have h1 : δ * g (x - δ) ≤ G x - G (x - δ) := by simpa [G, g] using hbd_L
    have h2 : δ * (g x - ε) < δ * g (x - δ) := by nlinarith
    linarith
  have hev := (hlim_R.eventually (Iio_mem_nhds hG_R)).and (hlim_L.eventually (Ioi_mem_nhds hG_L))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hR, hL⟩ := hN n hn
  have hgn_R : δ * gn n x ≤ Gn n (x + δ) - Gn n x := by
    rw [hGn_int n x (x + δ) (by linarith)]
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : x ≤ x + δ)
      intervalIntegrable_const (hmono n).intervalIntegrable (fun u hu ↦ hmono n hu.1)
    simpa only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] using h1
  have hgn_L : Gn n x - Gn n (x - δ) ≤ δ * gn n x := by
    rw [hGn_int n (x - δ) x (by linarith)]
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : x - δ ≤ x)
      (hmono n).intervalIntegrable intervalIntegrable_const (fun u hu ↦ hmono n hu.2)
    simpa only [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] using h1
  have hlt1 : g x - ε < gn n x := by nlinarith
  have hlt2 : gn n x < g x + ε := by nlinarith
  rw [Real.dist_eq, abs_lt]
  dsimp only [g, gn] at hlt1 hlt2
  constructor <;> linarith

lemma tendsto_chRho_of_continuousAt {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {t x : ℝ} (ht : 0 < t)
    (hcont : ContinuousAt (burgersRightMaximizer ρ₀ t) x) :
    Tendsto (fun n : ℕ ↦ chRho ρ₀ (1 / ((n : ℝ) + 1)) t x) atTop
      (nhds (burgersHopfLaxDensity ρ₀ t x)) := by
  refine tendsto_of_monotone_slope_squeeze hmeas hmem ht hcont
    (Useq := fun n ↦ chPot ρ₀ (1 / ((n : ℝ) + 1)) t)
    (rseq := fun n ↦ chRho ρ₀ (1 / ((n : ℝ) + 1)) t)
    (fun n ↦ monotone_chRho_add_div hmeas hmem (by positivity) ht)
    (fun n a b _ ↦ ?_)
    (fun z ↦ tendsto_chPot_nhds hmeas hmem ht z)
  have hν : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hcont_r : Continuous (chRho ρ₀ (1 / ((n : ℝ) + 1)) t) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_chRho_x hmeas hmem hν ht u).continuousAt
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_chPot_x hmeas hmem hν ht u)
    (hcont_r.intervalIntegrable a b)).symm

end ViscousBurgers

/-! ### 3. Joint Continuity on $(0, \infty) \times \mathbb{R}$ and Continuous Initial Trace -/

section JointContinuityAndTrace

private lemma continuousOn_pow_w_chIntegral {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y : ℝ, (p.2 - p.1 - y) ^ k * chWeight ρ₀ ν p.1 p.2 y)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have hU := continuous_burgersInitialPotential hmeas hmem
  intro p hp
  have ht : 0 < p.1 := hp.1
  refine ContinuousAt.continuousWithinAt ?_
  let t₁ : ℝ := p.1 / 2
  let t₂ : ℝ := 3 * p.1 / 2
  have ht₁ : 0 < t₁ := half_pos ht
  have ht₁₂ : t₁ ≤ t₂ := by dsimp only [t₁, t₂]; linarith
  have hX : 0 ≤ |p.2| + 1 := by positivity
  obtain ⟨C, _, hC⟩ := pow_w_mul_chWeight_le hmeas hmem hν ht₁ ht₁₂ hX k
  let s : Set (ℝ × ℝ) := Ioo t₁ t₂ ×ˢ Ioo (p.2 - 1) (p.2 + 1)
  have hs_mem : s ∈ nhds p :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by dsimp only [t₁]; linarith, by dsimp only [t₂]; linarith⟩, by linarith, by linarith⟩
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun y ↦ C * Real.exp (-(1 / (32 * ν * t₂)) * y ^ 2))
    (Eventually.of_forall fun q ↦
      (by unfold chWeight; fun_prop : Continuous _).aestronglyMeasurable)
    (Filter.mem_of_superset hs_mem fun q hq ↦ ae_of_all _ fun y ↦ ?_)
    ((integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / (32 * ν * t₂) by positivity)).const_mul C)
    (ae_of_all _ fun y ↦ ?_)
  · have hq1 : q.1 ∈ Icc t₁ t₂ := ⟨hq.1.1.le, hq.1.2.le⟩
    have hq2 : |q.2| ≤ |p.2| + 1 := by
      have h1 : |q.2 - p.2| ≤ 1 := abs_le.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
      have h2 := abs_sub_abs_le_abs_sub q.2 p.2
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (chWeight_pos _ _ _ _ _)]
    exact hC q.1 hq1 q.2 hq2 y
  · have hne : 4 * ν * p.1 ≠ 0 := by positivity
    unfold chWeight
    fun_prop (disch := exact hne)

private lemma continuousOn_chI {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ chI ρ₀ ν p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ) := by
  simpa [chI] using continuousOn_pow_w_chIntegral hmeas hmem hν 0

private lemma continuousOn_chIx {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ chIx ρ₀ ν p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ) := by
  have h1 := continuousOn_pow_w_chIntegral hmeas hmem hν 1
  have hcoeff : ContinuousOn (fun p : ℝ × ℝ ↦ -(1 / (2 * ν * p.1))) (Ioi (0 : ℝ) ×ˢ univ) :=
    ContinuousOn.neg (continuousOn_const.div (continuousOn_const.mul continuousOn_fst)
      (fun p hp ↦ by have : 0 < p.1 := hp.1; positivity))
  refine (hcoeff.mul h1).congr fun p _ ↦ ?_
  dsimp only [chIx, Pi.mul_apply]
  rw [← integral_const_mul]
  congr 1; ext y; ring

private lemma continuousOn_chIxx {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ chIxx ρ₀ ν p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ) := by
  have h0 := continuousOn_pow_w_chIntegral hmeas hmem hν 0
  have h2 := continuousOn_pow_w_chIntegral hmeas hmem hν 2
  have hc2 : ContinuousOn (fun p : ℝ × ℝ ↦ 1 / (2 * ν * p.1) ^ 2) (Ioi (0 : ℝ) ×ˢ univ) :=
    continuousOn_const.div ((continuousOn_const.mul continuousOn_fst).pow 2)
      (fun p hp ↦ by have : 0 < p.1 := hp.1; positivity)
  have hc0 : ContinuousOn (fun p : ℝ × ℝ ↦ 1 / (2 * ν * p.1)) (Ioi (0 : ℝ) ×ˢ univ) :=
    continuousOn_const.div (continuousOn_const.mul continuousOn_fst)
      (fun p hp ↦ by have : 0 < p.1 := hp.1; positivity)
  refine ((hc2.mul h2).sub (hc0.mul h0)).congr fun p hp ↦ ?_
  have hi0 := integrable_pow_w_mul_chWeight hmeas hmem hν hp.1 p.2 0
  have hi2 := integrable_pow_w_mul_chWeight hmeas hmem hν hp.1 p.2 2
  dsimp only [chIxx, Pi.sub_apply, Pi.mul_apply]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hi2.const_mul _) (hi0.const_mul _)]
  congr 1; ext y; ring

private lemma continuousOn_chIxxx {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ chIxxx ρ₀ ν p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ) := by
  have h1 := continuousOn_pow_w_chIntegral hmeas hmem hν 1
  have h3 := continuousOn_pow_w_chIntegral hmeas hmem hν 3
  have hc3 : ContinuousOn (fun p : ℝ × ℝ ↦ -(1 / (2 * ν * p.1) ^ 3)) (Ioi (0 : ℝ) ×ˢ univ) :=
    ContinuousOn.neg (continuousOn_const.div ((continuousOn_const.mul continuousOn_fst).pow 3)
      (fun p hp ↦ by have : 0 < p.1 := hp.1; positivity))
  have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ 3 / (2 * ν * p.1) ^ 2) (Ioi (0 : ℝ) ×ˢ univ) :=
    continuousOn_const.div ((continuousOn_const.mul continuousOn_fst).pow 2)
      (fun p hp ↦ by have : 0 < p.1 := hp.1; positivity)
  refine ((hc3.mul h3).add (hc1.mul h1)).congr fun p hp ↦ ?_
  have hi1 := integrable_pow_w_mul_chWeight hmeas hmem hν hp.1 p.2 1
  have hi3 := integrable_pow_w_mul_chWeight hmeas hmem hν hp.1 p.2 3
  dsimp only [chIxxx, Pi.add_apply, Pi.mul_apply]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi3.const_mul _) (hi1.const_mul _)]
  congr 1; ext y; ring

private lemma continuousOn_chIt {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ chIt ρ₀ ν p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ) := by
  have hI := continuousOn_chI hmeas hmem hν
  have hIx := continuousOn_chIx hmeas hmem hν
  have hIxx := continuousOn_chIxx hmeas hmem hν
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ 1 / (2 * p.1)) (Ioi (0 : ℝ) ×ˢ univ) :=
    continuousOn_const.div (continuousOn_const.mul continuousOn_fst)
      (fun p hp ↦ by have : 0 < p.1 := hp.1; positivity)
  refine ((((continuousOn_const (c := ν)).mul hIxx).sub hIx).add (hc.mul hI)).congr fun p hp ↦ ?_
  exact chIt_eq hmeas hmem hν hp.1 p.2

private lemma continuousOn_chItx {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ chItx ρ₀ ν p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ) := by
  have hIx := continuousOn_chIx hmeas hmem hν
  have hIxx := continuousOn_chIxx hmeas hmem hν
  have hIxxx := continuousOn_chIxxx hmeas hmem hν
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ 1 / (2 * p.1)) (Ioi (0 : ℝ) ×ˢ univ) :=
    continuousOn_const.div (continuousOn_const.mul continuousOn_fst)
      (fun p hp ↦ by have : 0 < p.1 := hp.1; positivity)
  refine ((((continuousOn_const (c := ν)).mul hIxxx).sub hIxx).add (hc.mul hIx)).congr
    fun p hp ↦ ?_
  exact chItx_eq hmeas hmem hν hp.1 p.2

lemma continuousOn_chRho {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ chRho ρ₀ ν p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ) :=
  (((continuousOn_const (c := ν)).mul (continuousOn_chIx hmeas hmem hν)).div
    (continuousOn_chI hmeas hmem hν) (fun p hp ↦ (chI_pos hmeas hmem hν hp.1 p.2).ne')).congr
    fun _ _ ↦ rfl

lemma continuousOn_chRhoX {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ chRhoX ρ₀ ν p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ) :=
  (((continuousOn_const (c := ν)).mul (((continuousOn_chIxx hmeas hmem hν).mul
      (continuousOn_chI hmeas hmem hν)).sub ((continuousOn_chIx hmeas hmem hν).pow 2))).div
    ((continuousOn_chI hmeas hmem hν).pow 2)
    (fun p hp ↦ pow_ne_zero 2 (chI_pos hmeas hmem hν hp.1 p.2).ne')).congr fun _ _ ↦ rfl

lemma continuousOn_chRhoXX {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ chRhoXX ρ₀ ν p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ) := by
  have hI := continuousOn_chI hmeas hmem hν
  have hIx := continuousOn_chIx hmeas hmem hν
  have hIxx := continuousOn_chIxx hmeas hmem hν
  have hIxxx := continuousOn_chIxxx hmeas hmem hν
  have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ ν * (chIxxx ρ₀ ν p.1 p.2 * chI ρ₀ ν p.1 p.2 ^ 2 -
      3 * chIx ρ₀ ν p.1 p.2 * chIxx ρ₀ ν p.1 p.2 * chI ρ₀ ν p.1 p.2 +
      2 * chIx ρ₀ ν p.1 p.2 ^ 3)) (Ioi (0 : ℝ) ×ˢ univ) :=
    ((continuousOn_const (c := ν)).mul (((hIxxx.mul (hI.pow 2)).sub
      ((((continuousOn_const (c := (3 : ℝ))).mul hIx).mul hIxx).mul hI)).add
      ((continuousOn_const (c := (2 : ℝ))).mul (hIx.pow 3)))).congr fun _ _ ↦ rfl
  exact (hnum.div (hI.pow 3)
    (fun p hp ↦ pow_ne_zero 3 (chI_pos hmeas hmem hν hp.1 p.2).ne')).congr fun _ _ ↦ rfl

lemma continuousOn_chRhoT {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ chRhoT ρ₀ ν p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ) :=
  (((continuousOn_const (c := ν)).mul (((continuousOn_chItx hmeas hmem hν).mul
      (continuousOn_chI hmeas hmem hν)).sub
      ((continuousOn_chIx hmeas hmem hν).mul (continuousOn_chIt hmeas hmem hν)))).div
    ((continuousOn_chI hmeas hmem hν).pow 2)
    (fun p hp ↦ pow_ne_zero 2 (chI_pos hmeas hmem hν hp.1 p.2).ne')).congr fun _ _ ↦ rfl

private lemma integrable_rho_mul_chWeight {ρ₀ : ℝ → ℝ} (hcont : Continuous ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    Integrable (fun y ↦ ρ₀ y * chWeight ρ₀ ν t x y) volume := by
  have hmeas : Measurable ρ₀ := hcont.measurable
  have hIint : Integrable (fun y ↦ chWeight ρ₀ ν t x y) volume := by
    simpa using integrable_pow_w_mul_chWeight hmeas hmem hν ht x 0
  refine hIint.mono' (hcont.mul (by
    have hU := continuous_burgersInitialPotential hmeas hmem
    unfold chWeight; fun_prop)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hmem y).1, abs_of_pos (chWeight_pos _ _ _ _ _)]
  exact mul_le_of_le_one_left (chWeight_pos _ _ _ _ _).le (hmem y).2

private lemma chRho_eq_ratio_of_continuous {ρ₀ : ℝ → ℝ} (hcont : Continuous ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    chRho ρ₀ ν t x = (∫ y : ℝ, ρ₀ y * chWeight ρ₀ ν t x y) / chI ρ₀ ν t x := by
  have hmeas : Measurable ρ₀ := hcont.measurable
  have hIint : Integrable (fun y ↦ chWeight ρ₀ ν t x y) volume := by
    simpa using integrable_pow_w_mul_chWeight hmeas hmem hν ht x 0
  have hIxint : Integrable (fun y ↦ -((x - t - y) / (2 * ν * t)) * chWeight ρ₀ ν t x y) volume :=
    ((integrable_pow_w_mul_chWeight hmeas hmem hν ht x 1).const_mul (-(1 / (2 * ν * t)))).congr
      (ae_of_all _ fun y ↦ by ring)
  have hρint := integrable_rho_mul_chWeight hcont hmem hν ht x
  have hderiv : ∀ y, HasDerivAt (fun z ↦ chWeight ρ₀ ν t x z)
      ((ρ₀ y / ν + (x - t - y) / (2 * ν * t)) * chWeight ρ₀ ν t x y) y := by
    intro y
    have hU : HasDerivAt (burgersInitialPotential ρ₀) (ρ₀ y) y := by
      rw [show burgersInitialPotential ρ₀ = fun u ↦ ∫ v in (0 : ℝ)..u, ρ₀ v from
        funext (burgersInitialPotential_def ρ₀)]
      exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 y)
        (hcont.stronglyMeasurableAtFilter volume (nhds y)) hcont.continuousAt
    have hsub : HasDerivAt (fun z ↦ x - t - z) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub (x - t)
    have hquad : HasDerivAt (fun z ↦ (x - t - z) ^ 2 / (4 * ν * t))
        (-((x - t - y) / (2 * ν * t))) y := by
      convert (hsub.pow 2).div_const (4 * ν * t) using 1
      field_simp [hν.ne', ht.ne']; ring
    have harg : HasDerivAt
        (fun z ↦ burgersInitialPotential ρ₀ z / ν - (x - t - z) ^ 2 / (4 * ν * t))
        (ρ₀ y / ν + (x - t - y) / (2 * ν * t)) y := by
      convert (hU.div_const ν).sub hquad using 1
      ring
    simpa [chWeight, mul_comm] using harg.exp
  have hdint : Integrable
      (fun y ↦ (ρ₀ y / ν + (x - t - y) / (2 * ν * t)) * chWeight ρ₀ ν t x y) volume :=
    ((hρint.div_const ν).sub hIxint).congr (ae_of_all _ fun y ↦ by
      dsimp only [Pi.sub_apply]; ring)
  have hzero : ∫ y : ℝ, (ρ₀ y / ν + (x - t - y) / (2 * ν * t)) * chWeight ρ₀ ν t x y = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hderiv hdint hIint
  have hsplit : (∫ y : ℝ, ρ₀ y * chWeight ρ₀ ν t x y) / ν - chIx ρ₀ ν t x = 0 := by
    rw [← integral_div]
    dsimp only [chIx]
    rw [← integral_sub (hρint.div_const ν) hIxint]
    convert hzero using 2
    ext y; ring
  have hnum : ν * chIx ρ₀ ν t x = ∫ y : ℝ, ρ₀ y * chWeight ρ₀ ν t x y := by
    have h1 : (∫ y : ℝ, ρ₀ y * chWeight ρ₀ ν t x y) / ν = chIx ρ₀ ν t x := by linarith
    rw [← h1, mul_div_cancel₀ _ hν.ne']
  dsimp only [chRho]
  rw [hnum]

lemma chRho_mem_Icc_of_continuous {ρ₀ : ℝ → ℝ} (hcont : Continuous ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    chRho ρ₀ ν t x ∈ Icc (0 : ℝ) 1 := by
  have hmeas : Measurable ρ₀ := hcont.measurable
  have hIpos : 0 < chI ρ₀ ν t x := chI_pos hmeas hmem hν ht x
  have hIint : Integrable (fun y ↦ chWeight ρ₀ ν t x y) volume := by
    simpa using integrable_pow_w_mul_chWeight hmeas hmem hν ht x 0
  have hρint := integrable_rho_mul_chWeight hcont hmem hν ht x
  rw [chRho_eq_ratio_of_continuous hcont hmem hν ht x]
  constructor
  · exact div_nonneg (integral_nonneg fun y ↦ mul_nonneg (hmem y).1 (chWeight_pos _ _ _ _ _).le)
      hIpos.le
  · refine (div_le_one hIpos).mpr ?_
    exact integral_mono hρint hIint fun y ↦
      mul_le_of_le_one_left (chWeight_pos _ _ _ _ _).le (hmem y).2

private lemma chWeight_norm_lower {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (ht_ν : t ≤ ν)
    (x : ℝ) :
    t * Real.exp (-2) ≤
      Real.exp (-(burgersInitialPotential ρ₀ x / ν)) * chI ρ₀ ν t x := by
  set sU : ℝ := Real.exp (-(burgersInitialPotential ρ₀ x / ν))
  have hIint : Integrable (fun y ↦ chWeight ρ₀ ν t x y) volume := by
    simpa using integrable_pow_w_mul_chWeight hmeas hmem hν ht x 0
  have hW_int : Integrable (fun y ↦ sU * chWeight ρ₀ ν t x y) volume := hIint.const_mul sU
  rw [show sU * chI ρ₀ ν t x = ∫ y : ℝ, sU * chWeight ρ₀ ν t x y from
    (integral_const_mul sU _).symm]
  have hset : ∫ y in Ioo (x - t) x, sU * chWeight ρ₀ ν t x y ≤
      ∫ y : ℝ, sU * chWeight ρ₀ ν t x y :=
    setIntegral_le_integral hW_int
      (ae_of_all _ fun y ↦ mul_nonneg (Real.exp_pos _).le (chWeight_pos _ _ _ _ _).le)
  have hconst : ∫ _ in Ioo (x - t) x, Real.exp (-2) = t * Real.exp (-2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [← hconst]
  refine le_trans ?_ hset
  refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    hW_int.integrableOn measurableSet_Ioo fun y hy ↦ ?_
  dsimp only [sU, chWeight]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hUbd : |burgersInitialPotential ρ₀ y - burgersInitialPotential ρ₀ x| ≤ t := by
    have h1 := abs_burgersInitialPotential_sub_le hmeas hmem x y
    have h2 : |y - x| ≤ t := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    linarith
  have hUlo : -1 ≤ (burgersInitialPotential ρ₀ y - burgersInitialPotential ρ₀ x) / ν := by
    have h1 : -ν ≤ burgersInitialPotential ρ₀ y - burgersInitialPotential ρ₀ x := by
      linarith [(abs_le.mp hUbd).1]
    exact (le_div_iff₀ hν).mpr (by linarith)
  have hqlo : -1 ≤ -((x - t - y) ^ 2 / (4 * ν * t)) := by
    have h1 : (x - t - y) ^ 2 ≤ t ^ 2 := by nlinarith [hy.1, hy.2]
    have h2 : (x - t - y) ^ 2 / (4 * ν * t) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by nlinarith)
    linarith
  have hrew : -(burgersInitialPotential ρ₀ x / ν) + burgersInitialPotential ρ₀ y / ν =
      (burgersInitialPotential ρ₀ y - burgersInitialPotential ρ₀ x) / ν := by ring
  linarith

private lemma chWeight_norm_tail_le {ρ₀ : ℝ → ℝ} (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν t δ : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (ht_δ : t ≤ δ / 2) (ht_1 : t ≤ 1) (x y : ℝ) (hy : δ ≤ |y - x|) :
    Real.exp (-(burgersInitialPotential ρ₀ x / ν)) * chWeight ρ₀ ν t x y ≤
      Real.exp (16 / ν) * Real.exp (-(δ ^ 2 / (32 * ν)) / t) *
        Real.exp (-(1 / (64 * ν)) * (y - x) ^ 2) := by
  dsimp only [chWeight]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hUhi : (burgersInitialPotential ρ₀ y - burgersInitialPotential ρ₀ x) / ν ≤
      (y - x) ^ 2 / (64 * ν) + 16 / ν := by
    have h1 := (le_abs_self _).trans (abs_burgersInitialPotential_sub_le hmeas hmem x y)
    have h2 : |y - x| ≤ (y - x) ^ 2 / 64 + 16 := by
      nlinarith [sq_nonneg (|y - x| / 8 - 4), sq_abs (y - x)]
    have h3 := div_le_div_of_nonneg_right (show burgersInitialPotential ρ₀ y -
      burgersInitialPotential ρ₀ x ≤ (y - x) ^ 2 / 64 + 16 by linarith) hν.le
    have h4 : ((y - x) ^ 2 / 64 + 16) / ν = (y - x) ^ 2 / (64 * ν) + 16 / ν := by
      field_simp [hν.ne']
    linarith
  have htri : |y - x| / 2 ≤ |x - t - y| := by
    have h1 : |y - x| = |(x - t - y) + t| := by
      rw [show (x - t - y) + t = -(y - x) by ring, abs_neg]
    have h2 := abs_add_le (x - t - y) t
    rw [abs_of_pos ht] at h2
    linarith
  have hsq : (y - x) ^ 2 / 4 ≤ (x - t - y) ^ 2 := by
    have := sq_abs (y - x); have := sq_abs (x - t - y)
    nlinarith [abs_nonneg (y - x), abs_nonneg (x - t - y)]
  have hq1 : (y - x) ^ 2 / (16 * ν * t) ≤ (x - t - y) ^ 2 / (4 * ν * t) := by
    have h1 := div_le_div_of_nonneg_right hsq (show (0 : ℝ) ≤ 4 * ν * t by positivity)
    have h2 : (y - x) ^ 2 / 4 / (4 * ν * t) = (y - x) ^ 2 / (16 * ν * t) := by ring
    linarith
  have hpart1 : (y - x) ^ 2 / (32 * ν) ≤ (y - x) ^ 2 / (32 * ν * t) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  have hpart2 : δ ^ 2 / (32 * ν) / t ≤ (y - x) ^ 2 / (32 * ν * t) := by
    have hδsq : δ ^ 2 ≤ (y - x) ^ 2 := by nlinarith [sq_abs (y - x), abs_nonneg (y - x)]
    have h1 := div_le_div_of_nonneg_right hδsq (show (0 : ℝ) ≤ 32 * ν * t by positivity)
    have h2 : δ ^ 2 / (32 * ν) / t = δ ^ 2 / (32 * ν * t) := by ring
    linarith
  have hsum : (y - x) ^ 2 / (32 * ν * t) + (y - x) ^ 2 / (32 * ν * t) =
      (y - x) ^ 2 / (16 * ν * t) := by field_simp [hν.ne', ht.ne']; ring
  have hrearr1 : -(burgersInitialPotential ρ₀ x / ν) + burgersInitialPotential ρ₀ y / ν =
      (burgersInitialPotential ρ₀ y - burgersInitialPotential ρ₀ x) / ν := by ring
  have hrearr2 : -(1 / (64 * ν)) * (y - x) ^ 2 = -((y - x) ^ 2 / (64 * ν)) := by ring
  have hrearr3 : (y - x) ^ 2 / (64 * ν) - (y - x) ^ 2 / (32 * ν) =
      -((y - x) ^ 2 / (64 * ν)) := by field_simp [hν.ne']; ring
  have hrearr4 : -(δ ^ 2 / (32 * ν)) / t = -(δ ^ 2 / (32 * ν) / t) := neg_div t _
  linarith

private lemma exp_neg_div_t_le {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    Real.exp (-c / t) / t ≤ (4 / c ^ 2) * t := by
  have hu : (c / t) ^ 2 / 4 ≤ Real.exp (c / t) := by
    have h0 : 0 ≤ c / (2 * t) := by positivity
    have h1 : c / (2 * t) ≤ Real.exp (c / (2 * t)) := by
      linarith [Real.add_one_le_exp (c / (2 * t))]
    have h2 : Real.exp (c / (2 * t)) * Real.exp (c / (2 * t)) = Real.exp (c / t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsq : (c / (2 * t)) ^ 2 ≤ Real.exp (c / (2 * t)) ^ 2 := by nlinarith
    have h3 : (c / (2 * t)) ^ 2 = (c / t) ^ 2 / 4 := by ring
    nlinarith [sq (Real.exp (c / (2 * t)))]
  have hinv : Real.exp (-c / t) ≤ 4 * t ^ 2 / c ^ 2 := by
    rw [neg_div, Real.exp_neg]
    have h1 : (Real.exp (c / t))⁻¹ ≤ ((c / t) ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) hu
    have h2 : ((c / t) ^ 2 / 4)⁻¹ = 4 * t ^ 2 / c ^ 2 := by field_simp [hc.ne', ht.ne']
    linarith
  have h3 := div_le_div_of_nonneg_right hinv ht.le
  have h4 : 4 * t ^ 2 / c ^ 2 / t = (4 / c ^ 2) * t := by field_simp [hc.ne', ht.ne']
  linarith

/-- Initial trace of the Cole–Hopf viscous Burgers solution for continuous $\rho_0$. -/
lemma tendsto_chRho_zero {ρ₀ : ℝ → ℝ} (hcont : Continuous ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    Tendsto (fun t ↦ chRho ρ₀ ν t x) (nhdsWithin 0 (Ioi 0)) (nhds (ρ₀ x)) := by
  have hmeas : Measurable ρ₀ := hcont.measurable
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := x)) (ε / 2) (half_pos hε)
  set c : ℝ := δ ^ 2 / (32 * ν)
  have hc : 0 < c := by positivity
  have hgauss_int : Integrable (fun y : ℝ ↦ Real.exp (-(1 / (64 * ν)) * (y - x) ^ 2)) volume := by
    simpa [sub_eq_add_neg] using
      (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / (64 * ν) by positivity)).comp_sub_right x
  set G : ℝ := ∫ y : ℝ, Real.exp (-(1 / (64 * ν)) * (y - x) ^ 2)
  have hG_nn : 0 ≤ G := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  set K : ℝ := Real.exp (16 / ν + 2) * G * (4 / c ^ 2)
  have hK_nn : 0 ≤ K := by positivity
  set t₀ : ℝ := min (δ / 2) (min ν (min 1 (ε / (2 * (K + 1)))))
  refine ⟨t₀, by positivity, fun t ht_pos ht_dist ↦ ?_⟩
  have ht : 0 < t := ht_pos
  have ht_lt : t < t₀ := by rwa [Real.dist_eq, sub_zero, abs_of_pos ht] at ht_dist
  have ht_δ : t ≤ δ / 2 := (ht_lt.trans_le (min_le_left _ _)).le
  have ht_ν : t ≤ ν := (ht_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have ht_1 : t ≤ 1 :=
    (ht_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le
  have ht_K : t < ε / (2 * (K + 1)) :=
    ht_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  set sU : ℝ := Real.exp (-(burgersInitialPotential ρ₀ x / ν))
  have hsU_pos : 0 < sU := Real.exp_pos _
  have hIpos : 0 < chI ρ₀ ν t x := chI_pos hmeas hmem hν ht x
  have hIint : Integrable (fun y ↦ chWeight ρ₀ ν t x y) volume := by
    simpa using integrable_pow_w_mul_chWeight hmeas hmem hν ht x 0
  have hρint := integrable_rho_mul_chWeight hcont hmem hν ht x
  have hdiff_eq : chRho ρ₀ ν t x - ρ₀ x =
      (∫ y : ℝ, (ρ₀ y - ρ₀ x) * (sU * chWeight ρ₀ ν t x y)) / (sU * chI ρ₀ ν t x) := by
    rw [chRho_eq_ratio_of_continuous hcont hmem hν ht x]
    have hnum : ∫ y : ℝ, (ρ₀ y - ρ₀ x) * (sU * chWeight ρ₀ ν t x y) =
        sU * ((∫ y : ℝ, ρ₀ y * chWeight ρ₀ ν t x y) - ρ₀ x * chI ρ₀ ν t x) := by
      dsimp only [chI]
      rw [← integral_const_mul (ρ₀ x), ← integral_sub hρint (hIint.const_mul (ρ₀ x)),
        ← integral_const_mul sU]
      congr 1; ext y; ring
    rw [hnum]
    field_simp [hsU_pos.ne', hIpos.ne']
  have hpt : ∀ y, |ρ₀ y - ρ₀ x| * (sU * chWeight ρ₀ ν t x y) ≤
      (ε / 2) * (sU * chWeight ρ₀ ν t x y) +
      Real.exp (16 / ν) * Real.exp (-c / t) * Real.exp (-(1 / (64 * ν)) * (y - x) ^ 2) := by
    intro y
    have hwpos : 0 < sU * chWeight ρ₀ ν t x y := mul_pos hsU_pos (chWeight_pos _ _ _ _ _)
    by_cases hlt : |y - x| < δ
    · have hρ := hδ (by rwa [Real.dist_eq] : dist y x < δ)
      rw [Real.dist_eq] at hρ
      have h1 := mul_le_mul_of_nonneg_right hρ.le hwpos.le
      have h2 : 0 ≤ Real.exp (16 / ν) * Real.exp (-c / t) *
          Real.exp (-(1 / (64 * ν)) * (y - x) ^ 2) := by positivity
      linarith
    · push Not at hlt
      have hρle : |ρ₀ y - ρ₀ x| ≤ 1 := abs_le.mpr
        ⟨by linarith [(hmem y).1, (hmem x).2], by linarith [(hmem y).2, (hmem x).1]⟩
      have hWbd := chWeight_norm_tail_le hmeas hmem hν ht ht_δ ht_1 x y hlt
      have h1 : |ρ₀ y - ρ₀ x| * (sU * chWeight ρ₀ ν t x y) ≤ sU * chWeight ρ₀ ν t x y :=
        mul_le_of_le_one_left hwpos.le hρle
      have h2 : 0 ≤ (ε / 2) * (sU * chWeight ρ₀ ν t x y) := mul_nonneg (half_pos hε).le hwpos.le
      linarith
  have hW_int : Integrable (fun y ↦ sU * chWeight ρ₀ ν t x y) volume := hIint.const_mul sU
  have habs_int : Integrable (fun y ↦ |ρ₀ y - ρ₀ x| * (sU * chWeight ρ₀ ν t x y)) volume := by
    refine (hW_int.const_mul 2).mono' ((hcont.sub continuous_const).abs.mul (by
      have hU := continuous_burgersInitialPotential hmeas hmem
      unfold chWeight; fun_prop)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hwpos : 0 < sU * chWeight ρ₀ ν t x y := mul_pos hsU_pos (chWeight_pos _ _ _ _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos hwpos]
    have hρle : |ρ₀ y - ρ₀ x| ≤ 2 := abs_le.mpr
      ⟨by linarith [(hmem y).1, (hmem x).2], by linarith [(hmem y).2, (hmem x).1]⟩
    exact mul_le_mul_of_nonneg_right hρle hwpos.le
  have hnum_bd : ∫ y : ℝ, |ρ₀ y - ρ₀ x| * (sU * chWeight ρ₀ ν t x y) ≤
      (ε / 2) * (sU * chI ρ₀ ν t x) + Real.exp (16 / ν) * Real.exp (-c / t) * G := by
    have hrhs_int : Integrable (fun y ↦ (ε / 2) * (sU * chWeight ρ₀ ν t x y) +
        Real.exp (16 / ν) * Real.exp (-c / t) * Real.exp (-(1 / (64 * ν)) * (y - x) ^ 2))
        volume :=
      (hW_int.const_mul (ε / 2)).add
        (hgauss_int.const_mul (Real.exp (16 / ν) * Real.exp (-c / t)))
    have hmono := integral_mono habs_int hrhs_int hpt
    rw [integral_add (hW_int.const_mul _) (hgauss_int.const_mul _),
      integral_const_mul (ε / 2), integral_const_mul sU,
      integral_const_mul (Real.exp (16 / ν) * Real.exp (-c / t))] at hmono
    exact hmono
  have hlo := chWeight_norm_lower hmeas hmem hν ht ht_ν x
  have hden_pos : 0 < sU * chI ρ₀ ν t x := mul_pos hsU_pos hIpos
  rw [Real.dist_eq, hdiff_eq, abs_div, abs_of_pos hden_pos]
  have habs_int_le : |∫ y : ℝ, (ρ₀ y - ρ₀ x) * (sU * chWeight ρ₀ ν t x y)| ≤
      ∫ y : ℝ, |ρ₀ y - ρ₀ x| * (sU * chWeight ρ₀ ν t x y) := by
    refine abs_integral_le_integral_abs.trans_eq ?_
    congr 1; ext y; rw [abs_mul, abs_of_pos (mul_pos hsU_pos (chWeight_pos _ _ _ _ _))]
  have hdiv : |∫ y : ℝ, (ρ₀ y - ρ₀ x) * (sU * chWeight ρ₀ ν t x y)| / (sU * chI ρ₀ ν t x) ≤
      ε / 2 + Real.exp (16 / ν) * Real.exp (-c / t) * G / (t * Real.exp (-2)) := by
    calc |∫ y : ℝ, (ρ₀ y - ρ₀ x) * (sU * chWeight ρ₀ ν t x y)| / (sU * chI ρ₀ ν t x)
        ≤ ((ε / 2) * (sU * chI ρ₀ ν t x) + Real.exp (16 / ν) * Real.exp (-c / t) * G) /
            (sU * chI ρ₀ ν t x) :=
          div_le_div_of_nonneg_right (habs_int_le.trans hnum_bd) hden_pos.le
      _ = ε / 2 + Real.exp (16 / ν) * Real.exp (-c / t) * G / (sU * chI ρ₀ ν t x) := by
          rw [add_div, mul_div_cancel_right₀ _ hden_pos.ne']
      _ ≤ ε / 2 + Real.exp (16 / ν) * Real.exp (-c / t) * G / (t * Real.exp (-2)) := by
          gcongr
  have htail : Real.exp (16 / ν) * Real.exp (-c / t) * G / (t * Real.exp (-2)) ≤ K * t := by
    have hrew : Real.exp (16 / ν) * Real.exp (-c / t) * G / (t * Real.exp (-2)) =
        Real.exp (16 / ν + 2) * G * (Real.exp (-c / t) / t) := by
      rw [Real.exp_add, show Real.exp (-2) = (Real.exp 2)⁻¹ from Real.exp_neg 2]
      field_simp [ht.ne', (Real.exp_pos 2).ne']
    rw [hrew]
    dsimp only [K]
    have hmul := mul_le_mul_of_nonneg_left (exp_neg_div_t_le hc ht)
      (show 0 ≤ Real.exp (16 / ν + 2) * G by positivity)
    linarith
  have hKt : K * t < ε / 2 := by
    have h1 : t * (2 * (K + 1)) < ε := (lt_div_iff₀ (by positivity)).mp ht_K
    nlinarith
  linarith

end JointContinuityAndTrace

end ProbabilityTheory
