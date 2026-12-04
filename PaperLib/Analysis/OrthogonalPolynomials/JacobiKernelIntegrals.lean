module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRodrigues
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Analysis.OrthogonalPolynomials.JacobiBernsteinBound
import PaperLib.Analysis.OrthogonalPolynomials.JacobiMaximum
import PaperLib.Analysis.OrthogonalPolynomials.JacobiWeightAsymptotics
import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Lattice
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Jacobi Kernel Polynomials and Weighted Kernel Integral Estimates

This module defines the ball-projection Jacobi coefficients `Polynomial.ballJacobiCoeff` and the
reproducing harmonic kernel polynomials `Polynomial.harmonicKernelPoly` on Jacobi weight spaces,
and establishes sharp pointwise, weighted $L^2$, and multiscale ball-kernel integral estimates
building on `Jacobi`, `JacobiZeros`, `JacobiMaximum`, `JacobiRodrigues`,
`JacobiWeightAsymptotics`, and `JacobiBernsteinBound`. All theorems use standard Lean axioms.

## Main declarations

* `Polynomial.ballJacobiCoeff`: normalized radial coefficient appearing in ball-projection
  expansions of Jacobi polynomials, with `_def`, `_zero`, and `_succ`.
* `Polynomial.harmonicKernelPoly`, `Polynomial.harmonicKernelPoly_def`,
  `Polynomial.harmonicKernelPoly_eq_sum`: closed-form and projective-sum representations of the
  Jacobi reproducing kernel polynomial at endpoint $1$.
* `Polynomial.ballJacobiTerm_le`: uniform pointwise bound for squared `ballJacobiCoeff` terms
  weighted by `projJacobiMult α β n / (jacobiPoly ℝ α β n).eval 1`.
* `Polynomial.integral_ballJacobiTerm_mul_sin_two_mul_ge`: sharp weighted $L^2$ lower bound against
  $\sin(2r)$.
* `Polynomial.integral_harmonicKernelPoly_sq_mul_sin_le`,
  `Polynomial.integral_harmonicKernelPoly_sq_mul_id_le`: $\log N / N$-type weighted $L^2$
  kernel bounds.
* `Polynomial.integral_harmonicKernelPoly_sq_min_ball_le`: multiscale small-ball kernel bound.
-/

public section

namespace Polynomial

/-- Normalized coefficient for ball-projection Jacobi expansions. -/
noncomputable def ballJacobiCoeff (α β : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  if n = 0 then 0
  else (2 * (n : ℝ) * (jacobiPoly ℝ α β n).eval 1)⁻¹ *
    Real.sin r ^ (2 * α + 2) * Real.cos r ^ (2 * β + 2) *
    (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval (Real.cos (2 * r))

/-- Unfolding lemma for `ballJacobiCoeff`. -/
theorem ballJacobiCoeff_def (α β : ℝ) (n : ℕ) (r : ℝ) :
    ballJacobiCoeff α β n r =
      if n = 0 then 0
      else (2 * (n : ℝ) * (jacobiPoly ℝ α β n).eval 1)⁻¹ *
        Real.sin r ^ (2 * α + 2) * Real.cos r ^ (2 * β + 2) *
        (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval (Real.cos (2 * r)) := by
  rfl

/-- Evaluation of `ballJacobiCoeff` at index `0`. -/
@[simp] theorem ballJacobiCoeff_zero (α β r : ℝ) : ballJacobiCoeff α β 0 r = 0 := by
  simp [ballJacobiCoeff_def]

/-- Evaluation of `ballJacobiCoeff` at successor indices `n + 1`. -/
@[simp] theorem ballJacobiCoeff_succ (α β : ℝ) (n : ℕ) (r : ℝ) :
    ballJacobiCoeff α β (n + 1) r =
      (2 * ((n : ℝ) + 1) * (jacobiPoly ℝ α β (n + 1)).eval 1)⁻¹ *
        Real.sin r ^ (2 * α + 2) * Real.cos r ^ (2 * β + 2) *
        (jacobiPoly ℝ (α + 1) (β + 1) n).eval (Real.cos (2 * r)) := by
  simp [ballJacobiCoeff_def]

/-- Closed-form reproducing harmonic kernel polynomial associated with Jacobi parameters `(α, β)`
of degree `N`. -/
noncomputable def harmonicKernelPoly (α β : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ((ascPochhammer ℝ N).eval (α + β + 2) / (ascPochhammer ℝ N).eval (β + 1)) *
    (jacobiPoly ℝ (α + 1) β N).eval x

/-- Unfolding lemma for `harmonicKernelPoly`. -/
theorem harmonicKernelPoly_def (α β : ℝ) (N : ℕ) (x : ℝ) :
    harmonicKernelPoly α β N x =
      ((ascPochhammer ℝ N).eval (α + β + 2) / (ascPochhammer ℝ N).eval (β + 1)) *
        (jacobiPoly ℝ (α + 1) β N).eval x := by
  rfl

/-- Summation identity expressing `harmonicKernelPoly` via `projJacobiMult`. -/
theorem harmonicKernelPoly_eq_sum {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (N : ℕ) (x : ℝ) :
    harmonicKernelPoly α β N x =
      ∑ n ∈ Finset.range (N + 1),
        (projJacobiMult α β n / (jacobiPoly ℝ α β n).eval 1) *
          (jacobiPoly ℝ α β n).eval x := by
  have h := congrArg (fun p : ℝ[X] ↦ p.eval x) (sum_projJacobiMult_smul_jacobiPoly hα hβ N)
  rw [← coe_evalRingHom, map_sum] at h
  simp only [harmonicKernelPoly_def, coe_evalRingHom, eval_smul, eval_mul, eval_C, smul_eq_mul]
    at h ⊢
  exact h.symm

/-! ### Private Helpers -/

private lemma sin_nonneg_of_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    0 ≤ Real.sin θ :=
  Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])

private lemma cos_nonneg_of_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    0 ≤ Real.cos θ :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩

private lemma sin_pos_of_Ioc {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) :
    0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])

private lemma continuousOn_rpow_nonneg_exp {f : ℝ → ℝ} {s : Set ℝ} {p : ℝ}
    (hf : ContinuousOn f s) (hp : 0 ≤ p) : ContinuousOn (fun θ ↦ f θ ^ p) s :=
  hf.rpow_const fun _ _ ↦ Or.inr hp

private lemma continuousOn_harmonicKernelPoly_sq_weight {α β p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (N : ℕ) :
    ContinuousOn (fun θ ↦ harmonicKernelPoly α β N (Real.cos (2 * θ)) ^ 2 *
      Real.sin θ ^ p * Real.cos θ ^ q) (Set.Icc (0 : ℝ) (Real.pi / 2)) :=
  ((((Polynomial.continuous (jacobiPoly ℝ (α + 1) β N)).comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).const_mul
      ((ascPochhammer ℝ N).eval (α + β + 2) / (ascPochhammer ℝ N).eval (β +
        1))).pow 2 |>.continuousOn.mul
    (continuousOn_rpow_nonneg_exp Real.continuous_sin.continuousOn hp)).mul
    (continuousOn_rpow_nonneg_exp Real.continuous_cos.continuousOn hq)

private lemma sin_inv_le_pi_div_two_mul_inv {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    (Real.sin θ)⁻¹ ≤ (Real.pi / 2) * θ⁻¹ := by
  have hs := sin_pos_of_Ioc ⟨hθ0, hθpi⟩
  rw [← one_div, div_le_iff₀ hs]
  calc (1 : ℝ) = (Real.pi / 2) * (2 / Real.pi) := by field_simp [Real.pi_pos.ne']
    _ ≤ (Real.pi / 2) * (Real.sin θ * θ⁻¹) := by
        gcongr; rw [← div_eq_mul_inv, le_div_iff₀ hθ0]; exact Real.mul_le_sin hθ0.le hθpi
    _ = (Real.pi / 2) * θ⁻¹ * Real.sin θ := by ring

private lemma ballJacobiPrefactor_bounds {α β : ℝ} (hβ : -1 / 2 ≤ β) (hba : β ≤ α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      let A := (4 : ℝ)⁻¹ * projJacobiMult α β n * ((n : ℝ) ^ 2)⁻¹ *
        (((jacobiPoly ℝ α β n).eval 1) ^ 3)⁻¹
      0 ≤ A ∧ c * (n : ℝ) ^ (-(α + 1)) ≤ A ∧ A ≤ C * (n : ℝ) ^ (-(α + 1)) := by
  have hα : -1 < α := by linarith
  have hβ1 : -1 < β := by linarith
  obtain ⟨c_m, C_m, hcm, hCm, hm_asymp⟩ := projJacobiMult_asymp hα hβ1
  obtain ⟨c_1, C_1, hc1, hC1, h1_asymp⟩ := eval_one_jacobiPoly_asymp hα β
  refine ⟨(4 : ℝ)⁻¹ * c_m / C_1 ^ 3, (4 : ℝ)⁻¹ * C_m / c_1 ^ 3, by positivity, by positivity,
    fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hP_pos : 0 < (jacobiPoly ℝ α β n).eval 1 := eval_one_jacobiPoly_pos hα β n
  have hP_lo : c_1 ^ 3 * (n : ℝ) ^ (3 * α) ≤ ((jacobiPoly ℝ α β n).eval 1) ^ 3 := by
    have h := pow_le_pow_left₀ (by positivity) (h1_asymp n hn).1 3
    rwa [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ α) 3, ← Real.rpow_mul hn_pos.le,
      show α * ((3 : ℕ) : ℝ) = 3 * α by norm_num; ring] at h
  have hP_hi : ((jacobiPoly ℝ α β n).eval 1) ^ 3 ≤ C_1 ^ 3 * (n : ℝ) ^ (3 * α) := by
    have h := pow_le_pow_left₀ hP_pos.le (h1_asymp n hn).2 3
    rwa [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ α) 3, ← Real.rpow_mul hn_pos.le,
      show α * ((3 : ℕ) : ℝ) = 3 * α by norm_num; ring] at h
  have hpow : (n : ℝ) ^ (2 * α + 1) * ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) ^ (3 * α))⁻¹ =
      (n : ℝ) ^ (-(α + 1)) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn_pos.le,
      ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    ring_nf
  have hm_nn : 0 ≤ projJacobiMult α β n := (projJacobiMult_pos hα hβ1 n).le
  refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hm_nn)
    (by positivity)) (inv_nonneg.mpr (pow_nonneg hP_pos.le 3)), ?_, ?_⟩
  · calc (4 : ℝ)⁻¹ * c_m / C_1 ^ 3 * (n : ℝ) ^ (-(α + 1)) =
          (4 : ℝ)⁻¹ * (c_m * (n : ℝ) ^ (2 * α + 1)) * ((n : ℝ) ^ 2)⁻¹ *
            (C_1 ^ 3 * (n : ℝ) ^ (3 * α))⁻¹ := by
          rw [← hpow, mul_inv]; ring
      _ ≤ _ := by gcongr; exact (hm_asymp n hn).1
  · calc _ ≤ (4 : ℝ)⁻¹ * (C_m * (n : ℝ) ^ (2 * α + 1)) * ((n : ℝ) ^ 2)⁻¹ *
            (c_1 ^ 3 * (n : ℝ) ^ (3 * α))⁻¹ := by
          gcongr; exact (hm_asymp n hn).2
      _ = (4 : ℝ)⁻¹ * C_m / c_1 ^ 3 * (n : ℝ) ^ (-(α + 1)) := by
          rw [← hpow, mul_inv]; ring

private lemma harmonicKernelPoly_prefactor_asymp {α β : ℝ} (hβ : -1 / 2 ≤ β) (hba : β ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      0 ≤ (ascPochhammer ℝ N).eval (α + β + 2) / (ascPochhammer ℝ N).eval (β + 1) ∧
      (ascPochhammer ℝ N).eval (α + β + 2) / (ascPochhammer ℝ N).eval (β + 1) ≤
        C * (N : ℝ) ^ (α + 1) := by
  have hab2 : 0 < α + β + 2 := by linarith
  have hb1 : 0 < β + 1 := by linarith
  obtain ⟨_, C_g, _, hCg, hg⟩ :=
    Real.gamma_ratio_bounds_of_neg_one_lt (by linarith : -1 < α + β + 2) (by linarith : -1 < β + 1)
  let c0 : ℝ := Real.Gamma (β + 1) / Real.Gamma (α + β + 2)
  have hc0 : 0 < c0 := div_pos (Real.Gamma_pos_of_pos hb1) (Real.Gamma_pos_of_pos hab2)
  refine ⟨c0 * C_g, mul_pos hc0 hCg, fun N hN ↦ ?_⟩
  have hg1 : (ascPochhammer ℝ N).eval (α + β + 2) =
      Real.Gamma (α + β + 2 + N) / Real.Gamma (α + β + 2) :=
    (Real.Gamma_add_nat_div_Gamma_eq (α + β + 2) fun k ↦ by linarith).symm
  have hg2 : (ascPochhammer ℝ N).eval (β + 1) =
      Real.Gamma (β + 1 + N) / Real.Gamma (β + 1) :=
    (Real.Gamma_add_nat_div_Gamma_eq (β + 1) fun k ↦ by linarith).symm
  have heq : (ascPochhammer ℝ N).eval (α + β + 2) / (ascPochhammer ℝ N).eval (β + 1) =
      c0 * (Real.Gamma ((N : ℝ) + (α + β + 2)) / Real.Gamma ((N : ℝ) + (β + 1))) := by
    rw [hg1, hg2]
    have hga : Real.Gamma (α + β + 2) ≠ 0 := (Real.Gamma_pos_of_pos hab2).ne'
    have hgb : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos hb1).ne'
    dsimp [c0]; rw [add_comm (N : ℝ) (α + β + 2), add_comm (N : ℝ) (β + 1)]
    field_simp [hga, hgb]
  refine ⟨div_nonneg (ascPochhammer_pos N _ hab2).le (ascPochhammer_pos N _ hb1).le, ?_⟩
  rw [heq]
  calc c0 * (Real.Gamma ((N : ℝ) + (α + β + 2)) / Real.Gamma ((N : ℝ) + (β + 1))) ≤
        c0 * (C_g * (N : ℝ) ^ ((α + β + 2) - (β + 1))) := by gcongr; exact (hg N hN).2
    _ = c0 * C_g * (N : ℝ) ^ (α + 1) := by ring_nf

private lemma harmonicKernelPoly_eval_sq_le_near_zero {α β : ℝ} (hβ : -1 / 2 ≤ β) (hba : β ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ θ ∈ Set.Icc (0 : ℝ) (1 / (N : ℝ)),
      (harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 ≤ C * (N : ℝ) ^ (4 * α + 4) := by
  obtain ⟨C_K, hCK, hK⟩ := harmonicKernelPoly_prefactor_asymp hβ hba
  obtain ⟨_, C_P, _, hCP, hP⟩ := eval_one_jacobiPoly_asymp (by linarith : -1 < α + 1) β
  refine ⟨(C_K * C_P) ^ 2, sq_pos_of_pos (mul_pos hCK hCP), fun N hN θ _hθ ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hJ := le_trans (abs_eval_jacobiPoly_le_eval_one (by linarith : -1 / 2 ≤ α + 1)
    (by linarith : -1 < β) (by linarith : β ≤ α + 1) N
    ⟨Real.neg_one_le_cos (2 * θ), Real.cos_le_one (2 * θ)⟩) (hP N hN1).2
  have hH_abs : |harmonicKernelPoly α β N (Real.cos (2 * θ))| ≤
      (C_K * C_P) * (N : ℝ) ^ (2 * α + 2) := by
    rw [harmonicKernelPoly_def, abs_mul, abs_of_nonneg (hK N hN1).1]
    calc _ ≤ (C_K * (N : ℝ) ^ (α + 1)) * (C_P * (N : ℝ) ^ (α + 1)) :=
          mul_le_mul (hK N hN1).2 hJ (abs_nonneg _) (by positivity)
      _ = (C_K * C_P) * ((N : ℝ) ^ (α + 1) * (N : ℝ) ^ (α + 1)) := by ring
      _ = (C_K * C_P) * (N : ℝ) ^ (2 * α + 2) := by
          rw [← Real.rpow_add hN_pos]; ring_nf
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hH_abs 2
  rw [sq_abs, mul_pow, ← Real.rpow_two ((N : ℝ) ^ (2 * α + 2)), ← Real.rpow_mul hN_pos.le] at hsq
  simpa [show (2 * α + 2) * 2 = 4 * α + 4 by ring] using hsq

private lemma harmonicKernelPoly_sq_sin_rpow_le {α β : ℝ} (hβ : -1 / 2 ≤ β) (hba : β ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2),
      (harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 *
          Real.sin θ ^ (2 * α + 1) * Real.cos θ ^ (2 * β + 1) ≤
        C * (N : ℝ) ^ (2 * α + 1) * (Real.sin θ ^ 2)⁻¹ := by
  obtain ⟨C_K, hCK, hK⟩ := harmonicKernelPoly_prefactor_asymp hβ hba
  obtain ⟨C_B, hCB, hB⟩ :=
    jacobiPoly_bernstein_bound (by linarith : -1 / 2 < α + 1) hβ (by linarith)
  refine ⟨(C_K * C_B) ^ 2, sq_pos_of_pos (mul_pos hCK hCB), fun N hN θ hθ ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hs := sin_pos_of_Ioc hθ
  have hc := cos_nonneg_of_Icc ⟨hθ.1.le, hθ.2⟩
  have hK_nn := (hK N hN).1
  have hH := mul_le_mul (hK N hN).2 (hB N hN θ ⟨hθ.1.le, hθ.2⟩) (by positivity) (by positivity)
  have hH_sq := pow_le_pow_left₀ (by positivity) hH 2
  have hsin_sq : (Real.sin θ ^ (α + 1 + 1 / 2)) ^ 2 = Real.sin θ ^ (2 * α + 3) := by
    rw [← Real.rpow_two (Real.sin θ ^ _), ← Real.rpow_mul hs.le]; ring_nf
  have hcos_sq : (Real.cos θ ^ (β + 1 / 2)) ^ 2 = Real.cos θ ^ (2 * β + 1) := by
    rw [← Real.rpow_two (Real.cos θ ^ _), ← Real.rpow_mul hc]; ring_nf
  have hN_sq : ((N : ℝ) ^ (α + 1)) ^ 2 * ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 =
      (N : ℝ) ^ (2 * α + 1) := by
    rw [← Real.rpow_two ((N : ℝ) ^ (α + 1)), ← Real.rpow_mul hN_pos.le,
      ← Real.rpow_two ((N : ℝ) ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul hN_pos.le,
      ← Real.rpow_add hN_pos]
    ring_nf
  have hB_sq :
      (((ascPochhammer ℝ N).eval (α + β + 2) / (ascPochhammer ℝ N).eval (β + 1)) *
        (Real.sin θ ^ (α + 1 + 1 / 2) * Real.cos θ ^ (β + 1 / 2) *
          |(jacobiPoly ℝ (α + 1) β N).eval (Real.cos (2 * θ))|)) ^ 2 =
      (harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 *
        (Real.sin θ ^ (2 * α + 3) * Real.cos θ ^ (2 * β + 1)) := by
    rw [harmonicKernelPoly_def, mul_pow, mul_pow, mul_pow, sq_abs, hsin_sq, hcos_sq]; ring
  have hcomb : (harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 *
        (Real.sin θ ^ (2 * α + 3) * Real.cos θ ^ (2 * β + 1)) ≤
      (C_K * C_B) ^ 2 * (N : ℝ) ^ (2 * α + 1) := by
    rw [← hB_sq]
    calc _ ≤ (C_K * (N : ℝ) ^ (α + 1) * (C_B * (N : ℝ) ^ (-(1 / 2 : ℝ)))) ^ 2 := hH_sq
      _ = (C_K * C_B) ^ 2 * (((N : ℝ) ^ (α + 1)) ^ 2 * ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) := by ring
      _ = (C_K * C_B) ^ 2 * (N : ℝ) ^ (2 * α + 1) := by rw [hN_sq]
  have hsin_split : Real.sin θ ^ (2 * α + 1) = Real.sin θ ^ (2 * α + 3) * (Real.sin θ ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]; ring_nf
  rw [hsin_split]
  calc (harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 *
          (Real.sin θ ^ (2 * α + 3) * (Real.sin θ ^ 2)⁻¹) * Real.cos θ ^ (2 * β + 1) =
        ((harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 *
          (Real.sin θ ^ (2 * α + 3) * Real.cos θ ^ (2 * β + 1))) * (Real.sin θ ^ 2)⁻¹ := by ring
    _ ≤ ((C_K * C_B) ^ 2 * (N : ℝ) ^ (2 * α + 1)) * (Real.sin θ ^ 2)⁻¹ := by gcongr

private lemma integral_inv_sin_sq_le {L : ℝ} (hL0 : 0 < L) (hLpi : L ≤ Real.pi / 2) :
    ∫ θ in L..(Real.pi / 2), (Real.sin θ ^ 2)⁻¹ ≤ Real.pi / (2 * L) := by
  let F : ℝ → ℝ := fun θ ↦ -Real.cos θ / Real.sin θ
  have hF : ∀ θ ∈ Set.uIcc L (Real.pi / 2), HasDerivAt F ((Real.sin θ ^ 2)⁻¹) θ := fun θ hθ ↦ by
    rw [Set.uIcc_of_le hLpi] at hθ
    have hs : Real.sin θ ≠ 0 := (sin_pos_of_Ioc ⟨lt_of_lt_of_le hL0 hθ.1, hθ.2⟩).ne'
    refine ((Real.hasDerivAt_cos θ).neg.div (Real.hasDerivAt_sin θ) hs).congr_deriv ?_
    dsimp; field_simp [hs]; linarith [Real.sin_sq_add_cos_sq θ]
  have hint : IntervalIntegrable (fun θ ↦ (Real.sin θ ^ 2)⁻¹) MeasureTheory.volume L
      (Real.pi / 2) := by
    refine intervalIntegral.intervalIntegrable_inv (fun θ hθ ↦ ?_)
      ((Real.continuous_sin.pow 2).continuousOn)
    rw [Set.uIcc_of_le hLpi] at hθ
    exact pow_ne_zero 2 (sin_pos_of_Ioc ⟨lt_of_lt_of_le hL0 hθ.1, hθ.2⟩).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have hF_eval : F (Real.pi / 2) - F L = Real.cos L / Real.sin L := by
    dsimp [F]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  rw [hF_eval]
  calc Real.cos L / Real.sin L ≤ 1 / (2 / Real.pi * L) :=
        div_le_div₀ zero_le_one (Real.cos_le_one L) (by positivity) (Real.mul_le_sin hL0.le hLpi)
    _ = Real.pi / (2 * L) := by field_simp [Real.pi_pos.ne', hL0.ne']

/-! ### Main Kernel and Coefficient Bounds -/

/-- Uniform pointwise upper bound for squared `ballJacobiCoeff` terms. -/
theorem ballJacobiTerm_le {α β : ℝ} (hβ : -1 / 2 ≤ β) (hba : β ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ r ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      (projJacobiMult α β n / (jacobiPoly ℝ α β n).eval 1) *
        (ballJacobiCoeff α β n r) ^ 2 ≤
      C * Real.sin r ^ (2 * α + 1) * Real.cos r ^ (2 * β + 1) * (n : ℝ) ^ (-(α + 2)) := by
  obtain ⟨_, C_pref, _, hCpref, hpref⟩ := ballJacobiPrefactor_bounds hβ hba
  obtain ⟨C_B, hCB, hB⟩ := jacobiPoly_bernstein_bound (by linarith : -1 / 2 < α + 1)
    (by linarith : -1 / 2 ≤ β + 1) (by linarith)
  refine ⟨C_pref * max 1 (2 * C_B ^ 2), mul_pos hCpref (by positivity), fun n hn r hr ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hA_eq :
      (projJacobiMult α β n / (jacobiPoly ℝ α β n).eval 1) *
        (ballJacobiCoeff α β n r) ^ 2 =
      ((4 : ℝ)⁻¹ * projJacobiMult α β n * ((n : ℝ) ^ 2)⁻¹ *
          (((jacobiPoly ℝ α β n).eval 1) ^ 3)⁻¹) *
        (Real.sin r ^ (2 * α + 2) * Real.cos r ^ (2 * β + 2) *
          (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval (Real.cos (2 * r))) ^ 2 := by
    rw [ballJacobiCoeff_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)]
    ring
  rw [hA_eq]
  have hA_ub := (hpref n hn).2.2
  have hT_ub : (Real.sin r ^ (2 * α + 2) * Real.cos r ^ (2 * β + 2) *
        (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval (Real.cos (2 * r))) ^ 2 ≤
      max 1 (2 * C_B ^ 2) * (Real.sin r ^ (2 * α + 1) * Real.cos r ^ (2 * β + 1)) *
        (n : ℝ) ^ (-1 : ℝ) := by
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · simp only [Real.sin_zero, Real.zero_rpow (by linarith : 2 * α + 2 ≠ 0), zero_mul, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)))
        (Real.rpow_nonneg hn_pos.le _)
    rcases eq_or_lt_of_le hr.2 with rfl | hrpi
    · simp only [Real.cos_pi_div_two, Real.zero_rpow (by linarith : 2 * β + 2 ≠ 0), mul_zero,
        zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)))
        (Real.rpow_nonneg hn_pos.le _)
    have hs := sin_pos_of_Ioc ⟨hr0, hrpi.le⟩
    have hc : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hrpi⟩
    have h4s : (Real.sin r ^ (2 * α + 2)) ^ 2 =
        Real.sin r ^ (2 * α + 1) * Real.sin r ^ (2 * α + 3) := by
      rw [← Real.rpow_two (Real.sin r ^ _), ← Real.rpow_mul hs.le, ← Real.rpow_add hs]; ring_nf
    have h4c : (Real.cos r ^ (2 * β + 2)) ^ 2 =
        Real.cos r ^ (2 * β + 1) * Real.cos r ^ (2 * β + 3) := by
      rw [← Real.rpow_two (Real.cos r ^ _), ← Real.rpow_mul hc.le, ← Real.rpow_add hc]; ring_nf
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp only [Nat.sub_self, jacobiPoly_zero, eval_one, mul_one, Nat.cast_one, Real.one_rpow]
      have hsc_le : Real.sin r ^ (2 * α + 3) * Real.cos r ^ (2 * β + 3) ≤ 1 :=
        (mul_le_mul (Real.rpow_le_one hs.le (Real.sin_le_one r) (by linarith))
          (Real.rpow_le_one hc.le (Real.cos_le_one r) (by linarith))
          (Real.rpow_nonneg hc.le _) zero_le_one).trans_eq (one_mul 1)
      have hsc_nn : 0 ≤ Real.sin r ^ (2 * α + 1) * Real.cos r ^ (2 * β + 1) :=
        mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hc.le _)
      rw [mul_pow, h4s, h4c]
      calc Real.sin r ^ (2 * α + 1) * Real.sin r ^ (2 * α + 3) *
              (Real.cos r ^ (2 * β + 1) * Real.cos r ^ (2 * β + 3)) =
            (Real.sin r ^ (2 * α + 1) * Real.cos r ^ (2 * β + 1)) *
              (Real.sin r ^ (2 * α + 3) * Real.cos r ^ (2 * β + 3)) := by ring
        _ ≤ (Real.sin r ^ (2 * α + 1) * Real.cos r ^ (2 * β + 1)) * 1 :=
            mul_le_mul_of_nonneg_left hsc_le hsc_nn
        _ = 1 * (Real.sin r ^ (2 * α + 1) * Real.cos r ^ (2 * β + 1)) := mul_comm _ _
        _ ≤ max 1 (2 * C_B ^ 2) * (Real.sin r ^ (2 * α + 1) * Real.cos r ^ (2 * β + 1)) := by
            gcongr; exact le_max_left _ _
    · let m : ℕ := n - 1
      have hm : 1 ≤ m := Nat.le_sub_one_of_lt hn2
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hBm := pow_le_pow_left₀ (by positivity) (hB m hm r hr) 2
      have hms : (Real.sin r ^ (α + 1 + 1 / 2)) ^ 2 = Real.sin r ^ (2 * α + 3) := by
        rw [← Real.rpow_two (Real.sin r ^ _), ← Real.rpow_mul hs.le]; ring_nf
      have hmc : (Real.cos r ^ (β + 1 + 1 / 2)) ^ 2 = Real.cos r ^ (2 * β + 3) := by
        rw [← Real.rpow_two (Real.cos r ^ _), ← Real.rpow_mul hc.le]; ring_nf
      have hm_inv : (m : ℝ) ^ (-1 : ℝ) ≤ 2 * (n : ℝ) ^ (-1 : ℝ) := by
        have hnm : (n : ℝ) ≤ 2 * m := by exact_mod_cast (by omega : n ≤ 2 * (n - 1))
        rw [Real.rpow_neg_one, Real.rpow_neg_one, inv_le_iff_one_le_mul₀ hm_pos]
        calc (1 : ℝ) = n * (n : ℝ)⁻¹ := (mul_inv_cancel₀ hn_pos.ne').symm
          _ ≤ (2 * m) * (n : ℝ)⁻¹ := by gcongr
          _ = (2 * (n : ℝ)⁻¹) * m := by ring
      rw [mul_pow, mul_pow, sq_abs, hms, hmc, mul_pow, ← Real.rpow_two ((m : ℝ) ^ _),
        ← Real.rpow_mul hm_pos.le, show -(1 / 2 : ℝ) * 2 = -1 by norm_num] at hBm
      have hpoly : Real.sin r ^ (2 * α + 3) * Real.cos r ^ (2 * β + 3) *
            ((jacobiPoly ℝ (α + 1) (β + 1) m).eval (Real.cos (2 * r))) ^ 2 ≤
          2 * C_B ^ 2 * (n : ℝ) ^ (-1 : ℝ) := by
        calc _ ≤ C_B ^ 2 * (m : ℝ) ^ (-1 : ℝ) := hBm
          _ ≤ C_B ^ 2 * (2 * (n : ℝ) ^ (-1 : ℝ)) := mul_le_mul_of_nonneg_left hm_inv (sq_nonneg _)
          _ = 2 * C_B ^ 2 * (n : ℝ) ^ (-1 : ℝ) := by ring
      have hsc_nn : 0 ≤ Real.sin r ^ (2 * α + 1) * Real.cos r ^ (2 * β + 1) :=
        mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hc.le _)
      rw [mul_pow, mul_pow, h4s, h4c]
      calc (Real.sin r ^ (2 * α + 1) * Real.sin r ^ (2 * α + 3)) *
              (Real.cos r ^ (2 * β + 1) * Real.cos r ^ (2 * β + 3)) *
              ((jacobiPoly ℝ (α + 1) (β + 1) m).eval (Real.cos (2 * r))) ^ 2 =
            (Real.sin r ^ (2 * α + 1) * Real.cos r ^ (2 * β + 1)) *
              (Real.sin r ^ (2 * α + 3) * Real.cos r ^ (2 * β + 3) *
                ((jacobiPoly ℝ (α + 1) (β + 1) m).eval (Real.cos (2 * r))) ^ 2) := by ring
        _ ≤ (Real.sin r ^ (2 * α + 1) * Real.cos r ^ (2 * β + 1)) *
              (2 * C_B ^ 2 * (n : ℝ) ^ (-1 : ℝ)) := by gcongr
        _ ≤ max 1 (2 * C_B ^ 2) * (Real.sin r ^ (2 * α + 1) * Real.cos r ^ (2 * β + 1)) *
              (n : ℝ) ^ (-1 : ℝ) := by
            nlinarith [le_max_right (1 : ℝ) (2 * C_B ^ 2),
              mul_nonneg hsc_nn (Real.rpow_nonneg hn_pos.le (-1 : ℝ))]
  calc _ ≤ (C_pref * (n : ℝ) ^ (-(α + 1))) *
          (max 1 (2 * C_B ^ 2) * (Real.sin r ^ (2 * α + 1) * Real.cos r ^ (2 * β + 1)) *
            (n : ℝ) ^ (-1 : ℝ)) :=
        mul_le_mul hA_ub hT_ub (sq_nonneg _) (by positivity)
    _ = (C_pref * max 1 (2 * C_B ^ 2)) * Real.sin r ^ (2 * α + 1) *
          Real.cos r ^ (2 * β + 1) * ((n : ℝ) ^ (-(α + 1)) * (n : ℝ) ^ (-1 : ℝ)) := by ring
    _ = (C_pref * max 1 (2 * C_B ^ 2)) * Real.sin r ^ (2 * α + 1) *
          Real.cos r ^ (2 * β + 1) * (n : ℝ) ^ (-(α + 2)) := by
        rw [← Real.rpow_add hn_pos]; ring_nf

/-- Weighted $L^2$ lower bound for `ballJacobiCoeff` terms integrated against `sin (2 * r)`. -/
theorem integral_ballJacobiTerm_mul_sin_two_mul_ge {α β : ℝ} (hβ : -1 / 2 ≤ β) (hba : β ≤ α) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-(α + 2)) ≤
        ∫ r in (0 : ℝ)..(Real.pi / 2),
          (projJacobiMult α β n / (jacobiPoly ℝ α β n).eval 1) *
            (ballJacobiCoeff α β n r) ^ 2 * Real.sin (2 * r) := by
  obtain ⟨c_pref, _, hcpref, _, hpref⟩ := ballJacobiPrefactor_bounds hβ hba
  obtain ⟨c_L, hcL, hL⟩ := integral_jacobiWeight_sq_lower_bound hβ hba
  refine ⟨c_pref * ((2 : ℝ) ^ (-(2 * α + 2 * β + 5)) * c_L),
    mul_pos hcpref (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hcL), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let A_n : ℝ :=
    (4 : ℝ)⁻¹ * projJacobiMult α β n * ((n : ℝ) ^ 2)⁻¹ *
      (((jacobiPoly ℝ α β n).eval 1) ^ 3)⁻¹
  have hA_nn : 0 ≤ A_n := (hpref n hn).1
  have hA_lb : c_pref * (n : ℝ) ^ (-(α + 1)) ≤ A_n := (hpref n hn).2.1
  let g : ℝ → ℝ := fun x ↦
    (1 - x) ^ (2 * α + 2) * (1 + x) ^ (2 * β + 2) *
      ((jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval x) ^ 2
  let f : ℝ → ℝ := fun r ↦ Real.cos (2 * r)
  let f' : ℝ → ℝ := fun r ↦ -2 * Real.sin (2 * r)
  have hf_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt f (f' r) r := fun r _ ↦
    ((Real.hasDerivAt_cos (2 * r)).comp r ((hasDerivAt_id r).const_mul 2)).congr_deriv (by ring)
  have hf'_cont : ContinuousOn f' (Set.uIcc (0 : ℝ) (Real.pi / 2)) :=
    (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn
  have hg_cont : ContinuousOn g (f '' Set.uIcc (0 : ℝ) (Real.pi / 2)) :=
    (((continuousOn_const.sub continuousOn_id).rpow_const (p := 2 * α + 2) fun _ _ ↦
        Or.inr (by linarith)).mul
      ((continuousOn_const.add continuousOn_id).rpow_const (p := 2 * β + 2) fun _ _ ↦
        Or.inr (by linarith))).mul
      ((Polynomial.continuous (jacobiPoly ℝ (α + 1) (β + 1) (n - 1))).pow 2).continuousOn
  have hcomp := intervalIntegral.integral_comp_mul_deriv' hf_deriv hf'_cont hg_cont
  have hrew : ∀ r ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      (Real.sin r ^ (2 * α + 2) * Real.cos r ^ (2 * β + 2) *
          (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval (Real.cos (2 * r))) ^ 2 *
        Real.sin (2 * r) =
      -(2 : ℝ) ^ (-(2 * α + 2 * β + 5)) * ((g ∘ f) r * f' r) := fun r hr ↦ by
    have hs := sin_nonneg_of_Icc hr
    have hc := cos_nonneg_of_Icc hr
    have h1s : (1 - Real.cos (2 * r)) ^ (2 * α + 2) =
        2 ^ (2 * α + 2) * (Real.sin r ^ (2 * α + 2)) ^ 2 := by
      rw [show 1 - Real.cos (2 * r) = 2 * Real.sin r ^ 2 by
          linarith [Real.cos_two_mul r, Real.sin_sq_add_cos_sq r],
        Real.mul_rpow zero_lt_two.le (sq_nonneg _), ← Real.rpow_two (Real.sin r ^ _),
        ← Real.rpow_two (Real.sin r), ← Real.rpow_mul hs, ← Real.rpow_mul hs,
        mul_comm (2 : ℝ) (2 * α + 2)]
    have h1c : (1 + Real.cos (2 * r)) ^ (2 * β + 2) =
        2 ^ (2 * β + 2) * (Real.cos r ^ (2 * β + 2)) ^ 2 := by
      rw [show 1 + Real.cos (2 * r) = 2 * Real.cos r ^ 2 by linarith [Real.cos_two_mul r],
        Real.mul_rpow zero_lt_two.le (sq_nonneg _), ← Real.rpow_two (Real.cos r ^ _),
        ← Real.rpow_two (Real.cos r), ← Real.rpow_mul hc, ← Real.rpow_mul hc,
        mul_comm (2 : ℝ) (2 * β + 2)]
    have h2p : (2 : ℝ) ^ (-(2 * α + 2 * β + 5)) *
        ((2 : ℝ) ^ (2 * α + 2) * (2 : ℝ) ^ (2 * β + 2) * 2) = 1 := by
      calc _ = (2 : ℝ) ^ (-(2 * α + 2 * β + 5)) *
              ((2 : ℝ) ^ (2 * α + 2) * (2 : ℝ) ^ (2 * β + 2) * (2 : ℝ) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (-(2 * α + 2 * β + 5) + ((2 * α + 2) + (2 * β + 2) + 1)) := by
            rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two,
              ← Real.rpow_add zero_lt_two]
        _ = 1 := by
            rw [show -(2 * α + 2 * β + 5) + ((2 * α + 2) + (2 * β + 2) + 1) = 0 by ring,
              Real.rpow_zero]
    dsimp [Function.comp, g, f, f']
    rw [h1s, h1c]
    linear_combination
      -((Real.sin r ^ (2 * α + 2)) ^ 2 * (Real.cos r ^ (2 * β + 2)) ^ 2 *
        ((jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval (Real.cos (2 * r))) ^ 2 * Real.sin (2 * r)) *
        h2p
  have h1 : ∀ r,
      (projJacobiMult α β n / (jacobiPoly ℝ α β n).eval 1) *
        (ballJacobiCoeff α β n r) ^ 2 * Real.sin (2 * r) =
      A_n * ((Real.sin r ^ (2 * α + 2) * Real.cos r ^ (2 * β + 2) *
        (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval (Real.cos (2 * r))) ^ 2 *
        Real.sin (2 * r)) := fun r ↦ by
    rw [ballJacobiCoeff_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)]
    dsimp [A_n]; ring
  have h2 : ∫ r in (0 : ℝ)..(Real.pi / 2),
        (Real.sin r ^ (2 * α + 2) * Real.cos r ^ (2 * β + 2) *
          (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval (Real.cos (2 * r))) ^ 2 *
          Real.sin (2 * r) =
      (2 : ℝ) ^ (-(2 * α + 2 * β + 5)) * ∫ x in (-1 : ℝ)..1, g x := by
    have hcon := intervalIntegral.integral_congr (μ := MeasureTheory.volume) fun r hr ↦
      hrew r (by rwa [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hr)
    rw [hcon, intervalIntegral.integral_const_mul, hcomp,
      show f 0 = 1 by simp [f], show f (Real.pi / 2) = -1 by
        simp [f, show 2 * (Real.pi / 2) = Real.pi by ring],
      intervalIntegral.integral_symm]
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, h2]
  calc c_pref * ((2 : ℝ) ^ (-(2 * α + 2 * β + 5)) * c_L) * (n : ℝ) ^ (-(α + 2)) =
        (c_pref * (n : ℝ) ^ (-(α + 1))) *
          ((2 : ℝ) ^ (-(2 * α + 2 * β + 5)) * (c_L * (n : ℝ) ^ (-1 : ℝ))) := by
        rw [show (n : ℝ) ^ (-(α + 2)) = (n : ℝ) ^ (-(α + 1)) * (n : ℝ) ^ (-1 : ℝ) by
          rw [← Real.rpow_add hn_pos]; ring_nf]
        ring
    _ ≤ A_n * ((2 : ℝ) ^ (-(2 * α + 2 * β + 5)) * ∫ x in (-1 : ℝ)..1, g x) := by
        gcongr; exact hL n hn

/-- Weighted $L^2$ kernel integral bound with extra factor `sin θ` (`O(N^(2α+2) log N / N)`). -/
theorem integral_harmonicKernelPoly_sq_mul_sin_le {α β : ℝ} (hβ : -1 / 2 ≤ β) (hba : β ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 *
          Real.sin θ ^ (2 * α + 2) * Real.cos θ ^ (2 * β + 1) ≤
      C * (N : ℝ) ^ (2 * α + 2) * (Real.log N / N) := by
  obtain ⟨C_0, hC0, h_near⟩ := harmonicKernelPoly_eval_sq_le_near_zero hβ hba
  obtain ⟨C_1, hC1, h_bern⟩ := harmonicKernelPoly_sq_sin_rpow_le hβ hba
  refine ⟨2 * C_0 + Real.pi * C_1, by positivity, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hsplit_lo : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  have hsplit_hi : 1 / (N : ℝ) ≤ Real.pi / 2 := by
    have : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2N
    linarith [Real.pi_gt_three]
  let F : ℝ → ℝ := fun θ ↦
    (harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 *
      Real.sin θ ^ (2 * α + 2) * Real.cos θ ^ (2 * β + 1)
  have hF_int : IntervalIntegrable F MeasureTheory.volume 0 (Real.pi / 2) :=
    (continuousOn_harmonicKernelPoly_sq_weight (by linarith)
      (by linarith) N).intervalIntegrable_of_Icc
      (by positivity)
  have hF_sub1 : IntervalIntegrable F MeasureTheory.volume 0 (1 / (N : ℝ)) :=
    hF_int.mono_set (by
      rw [Set.uIcc_of_le hsplit_lo, Set.uIcc_of_le (by positivity)]
      exact Set.Icc_subset_Icc le_rfl hsplit_hi)
  have hF_sub2 : IntervalIntegrable F MeasureTheory.volume (1 / (N : ℝ)) (Real.pi / 2) :=
    hF_int.mono_set (by
      rw [Set.uIcc_of_le hsplit_hi, Set.uIcc_of_le (by positivity)]
      exact Set.Icc_subset_Icc hsplit_lo le_rfl)
  have hlog2 : 1 ≤ 2 * Real.log N := by
    have h : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    linarith [Real.log_le_log (by norm_num) h2N]
  have hI1 : ∫ θ in (0 : ℝ)..(1 / (N : ℝ)), F θ ≤
      (2 * C_0) * (N : ℝ) ^ (2 * α + 2) * (Real.log N / N) := by
    have hmono := intervalIntegral.integral_mono_on hsplit_lo hF_sub1
      (continuousOn_const.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hsplit_lo)
      fun θ hθ ↦ by
        have hs := sin_nonneg_of_Icc ⟨hθ.1, le_trans hθ.2 hsplit_hi⟩
        have hc := cos_nonneg_of_Icc ⟨hθ.1, le_trans hθ.2 hsplit_hi⟩
        have hsin_le : Real.sin θ ^ (2 * α + 2) ≤ (N : ℝ) ^ (-(2 * α + 2)) := by
          calc Real.sin θ ^ (2 * α + 2) ≤ (1 / (N : ℝ)) ^ (2 * α + 2) :=
                Real.rpow_le_rpow hs (le_trans (Real.sin_le hθ.1) hθ.2) (by linarith)
            _ = (N : ℝ) ^ (-(2 * α + 2)) := by
                rw [one_div, Real.inv_rpow hN_pos.le, Real.rpow_neg hN_pos.le]
        have hcos_le : Real.cos θ ^ (2 * β + 1) ≤ 1 :=
          Real.rpow_le_one hc (Real.cos_le_one θ) (by linarith)
        calc F θ ≤ (C_0 * (N : ℝ) ^ (4 * α + 4)) * (N : ℝ) ^ (-(2 * α + 2)) * 1 := by
              dsimp [F]
              exact mul_le_mul (mul_le_mul (h_near N hN θ hθ) hsin_le
                (Real.rpow_nonneg hs _) (by positivity)) hcos_le (Real.rpow_nonneg hc _)
                (by positivity)
          _ = C_0 * (N : ℝ) ^ (2 * α + 2) := by
              rw [mul_one, mul_assoc, ← Real.rpow_add hN_pos]; ring_nf
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    calc ∫ θ in (0 : ℝ)..(1 / (N : ℝ)), F θ ≤
          (1 / (N : ℝ)) * (C_0 * (N : ℝ) ^ (2 * α + 2)) := hmono
      _ = C_0 * (N : ℝ) ^ (2 * α + 2) * (1 / N) := by ring
      _ ≤ C_0 * (N : ℝ) ^ (2 * α + 2) * (2 * Real.log N / N) := by gcongr
      _ = (2 * C_0) * (N : ℝ) ^ (2 * α + 2) * (Real.log N / N) := by ring
  have hI2 : ∫ θ in (1 / (N : ℝ))..(Real.pi / 2), F θ ≤
      (Real.pi * C_1) * (N : ℝ) ^ (2 * α + 2) * (Real.log N / N) := by
    have hinv_int : IntervalIntegrable (fun θ : ℝ ↦ (Real.pi / 2) * C_1 * (N : ℝ) ^ (2 * α + 1) *
          θ⁻¹) MeasureTheory.volume (1 / (N : ℝ)) (Real.pi / 2) :=
      ((intervalIntegral.intervalIntegrable_inv (fun θ hθ ↦ by
        rw [Set.uIcc_of_le hsplit_hi] at hθ; dsimp at *; linarith [hθ.1, one_div_pos.mpr hN_pos])
        continuousOn_id).const_mul _)
    have hmono := intervalIntegral.integral_mono_on hsplit_hi hF_sub2 hinv_int fun θ hθ ↦ by
      have hθ_pos : 0 < θ := lt_of_lt_of_le (one_div_pos.mpr hN_pos) hθ.1
      have hs := sin_pos_of_Ioc ⟨hθ_pos, hθ.2⟩
      have hsin_eq : Real.sin θ ^ (2 * α + 2) = Real.sin θ * Real.sin θ ^ (2 * α + 1) := by
        calc Real.sin θ ^ (2 * α + 2) = Real.sin θ ^ ((1 : ℝ) + (2 * α + 1)) := by ring_nf
          _ = Real.sin θ ^ (1 : ℝ) * Real.sin θ ^ (2 * α + 1) := Real.rpow_add hs _ _
          _ = Real.sin θ * Real.sin θ ^ (2 * α + 1) := by rw [Real.rpow_one]
      have hB_θ := h_bern N hN1 θ ⟨hθ_pos, hθ.2⟩
      have hsin_mul_inv : Real.sin θ * (Real.sin θ ^ 2)⁻¹ = (Real.sin θ)⁻¹ := by
        field_simp [hs.ne']
      calc F θ = Real.sin θ * ((harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 *
              Real.sin θ ^ (2 * α + 1) * Real.cos θ ^ (2 * β + 1)) := by
            dsimp [F]; rw [hsin_eq]; ring
        _ ≤ Real.sin θ * (C_1 * (N : ℝ) ^ (2 * α + 1) * (Real.sin θ ^ 2)⁻¹) := by gcongr
        _ = C_1 * (N : ℝ) ^ (2 * α + 1) * (Real.sin θ * (Real.sin θ ^ 2)⁻¹) := by ring
        _ = C_1 * (N : ℝ) ^ (2 * α + 1) * (Real.sin θ)⁻¹ := by rw [hsin_mul_inv]
        _ ≤ C_1 * (N : ℝ) ^ (2 * α + 1) * ((Real.pi / 2) * θ⁻¹) := by
            gcongr; exact sin_inv_le_pi_div_two_mul_inv hθ_pos hθ.2
        _ = (Real.pi / 2) * C_1 * (N : ℝ) ^ (2 * α + 1) * θ⁻¹ := by ring
    have hlog_ub : Real.log ((Real.pi / 2) / (1 / (N : ℝ))) ≤ 2 * Real.log N := by
      have harg : (Real.pi / 2) / (1 / (N : ℝ)) ≤ (N : ℝ) ^ 2 := by
        rw [div_div_eq_mul_div, div_one]
        nlinarith [show Real.pi / 2 ≤ N by linarith [Real.pi_lt_four], hN_pos]
      calc Real.log ((Real.pi / 2) / (1 / (N : ℝ))) ≤ Real.log ((N : ℝ) ^ 2) :=
            Real.log_le_log (div_pos (by positivity) (one_div_pos.mpr hN_pos)) harg
        _ = 2 * Real.log N := by rw [Real.log_pow]; ring
    rw [intervalIntegral.integral_const_mul,
      integral_inv_of_pos (one_div_pos.mpr hN_pos) (by positivity)] at hmono
    calc ∫ θ in (1 / (N : ℝ))..(Real.pi / 2), F θ ≤
          (Real.pi / 2) * C_1 * (N : ℝ) ^ (2 * α + 1) *
            Real.log ((Real.pi / 2) / (1 / (N : ℝ))) := hmono
      _ ≤ (Real.pi / 2) * C_1 * (N : ℝ) ^ (2 * α + 1) * (2 * Real.log N) := by gcongr
      _ = (Real.pi * C_1) * (N : ℝ) ^ (2 * α + 2) * (Real.log N / N) := by
          have hpow : (N : ℝ) ^ (2 * α + 1) = (N : ℝ) ^ (2 * α + 2) * (N : ℝ)⁻¹ := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; ring_nf
          rw [hpow]; ring
  have hsum : ∫ θ in (0 : ℝ)..(Real.pi / 2), F θ =
      (∫ θ in (0 : ℝ)..(1 / (N : ℝ)), F θ) +
        (∫ θ in (1 / (N : ℝ))..(Real.pi / 2), F θ) :=
    (intervalIntegral.integral_add_adjacent_intervals hF_sub1 hF_sub2).symm
  rw [hsum]
  calc (∫ θ in (0 : ℝ)..(1 / (N : ℝ)), F θ) + (∫ θ in (1 / (N : ℝ))..(Real.pi / 2), F θ) ≤
        (2 * C_0) * (N : ℝ) ^ (2 * α + 2) * (Real.log N / N) +
          (Real.pi * C_1) * (N : ℝ) ^ (2 * α + 2) * (Real.log N / N) := add_le_add hI1 hI2
    _ = (2 * C_0 + Real.pi * C_1) * (N : ℝ) ^ (2 * α + 2) * (Real.log N / N) := by ring

/-- Weighted $L^2$ kernel integral bound with extra factor `θ` (`O(N^(2α+2) log N / N)`). -/
theorem integral_harmonicKernelPoly_sq_mul_id_le {α β : ℝ} (hβ : -1 / 2 ≤ β) (hba : β ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 *
          (θ * Real.sin θ ^ (2 * α + 1)) * Real.cos θ ^ (2 * β + 1) ≤
      C * (N : ℝ) ^ (2 * α + 2) * (Real.log N / N) := by
  obtain ⟨C_s, hCs, hsin⟩ := integral_harmonicKernelPoly_sq_mul_sin_le hβ hba
  refine ⟨(Real.pi / 2) * C_s, mul_pos (by positivity) hCs, fun N hN ↦ ?_⟩
  let F_id : ℝ → ℝ := fun θ ↦
    (harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 *
      (θ * Real.sin θ ^ (2 * α + 1)) * Real.cos θ ^ (2 * β + 1)
  let F_sin : ℝ → ℝ := fun θ ↦
    (Real.pi / 2) * ((harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 *
      Real.sin θ ^ (2 * α + 2) * Real.cos θ ^ (2 * β + 1))
  have hFid_cont : ContinuousOn F_id (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    have h_rew : F_id = fun θ ↦ θ * (harmonicKernelPoly α β N (Real.cos (2 * θ)) ^ 2 *
        Real.sin θ ^ (2 * α + 1) * Real.cos θ ^ (2 * β + 1)) := by ext θ; dsimp [F_id]; ring
    rw [h_rew]
    exact continuousOn_id.mul
      (continuousOn_harmonicKernelPoly_sq_weight (p := 2 * α + 1) (q := 2 * β + 1)
        (by linarith) (by linarith) N)
  have hFsin_cont : ContinuousOn F_sin (Set.Icc (0 : ℝ) (Real.pi / 2)) :=
    continuousOn_const.mul (continuousOn_harmonicKernelPoly_sq_weight (by linarith) (by linarith) N)
  have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    (hFid_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) (by positivity))
    (hFsin_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) (by positivity))
    fun θ hθ ↦ by
      rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
      · simp only [F_id, zero_mul, mul_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (sq_nonneg _)
          (Real.rpow_nonneg (sin_nonneg_of_Icc hθ) _)) (Real.rpow_nonneg (cos_nonneg_of_Icc hθ) _))
      have hs := sin_pos_of_Ioc ⟨hθ0, hθ.2⟩
      have hθ_le : θ ≤ (Real.pi / 2) * Real.sin θ := by
        have h := Real.mul_le_sin hθ.1 hθ.2
        calc θ = (Real.pi / 2) * (2 / Real.pi * θ) := by field_simp [Real.pi_pos.ne']
          _ ≤ (Real.pi / 2) * Real.sin θ := by gcongr
      have hsin_eq : Real.sin θ * Real.sin θ ^ (2 * α + 1) = Real.sin θ ^ (2 * α + 2) := by
        calc Real.sin θ * Real.sin θ ^ (2 * α + 1) =
              Real.sin θ ^ (1 : ℝ) * Real.sin θ ^ (2 * α + 1) := by rw [Real.rpow_one]
          _ = Real.sin θ ^ ((1 : ℝ) + (2 * α + 1)) := (Real.rpow_add hs _ _).symm
          _ = Real.sin θ ^ (2 * α + 2) := by ring_nf
      have hc_pow : 0 ≤ Real.cos θ ^ (2 * β + 1) := Real.rpow_nonneg (cos_nonneg_of_Icc hθ) _
      calc F_id θ ≤
            (harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 *
              (((Real.pi / 2) * Real.sin θ) * Real.sin θ ^ (2 * α + 1)) *
              Real.cos θ ^ (2 * β + 1) := by dsimp [F_id]; gcongr
        _ = F_sin θ := by dsimp [F_sin]; rw [mul_assoc (Real.pi / 2), hsin_eq]; ring
  rw [show ∫ θ in (0 : ℝ)..(Real.pi / 2), F_sin θ =
      (Real.pi / 2) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 *
          Real.sin θ ^ (2 * α + 2) * Real.cos θ ^ (2 * β + 1) from
      intervalIntegral.integral_const_mul (Real.pi / 2) _] at hmono
  calc ∫ θ in (0 : ℝ)..(Real.pi / 2), F_id θ ≤
        (Real.pi / 2) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 *
            Real.sin θ ^ (2 * α + 2) * Real.cos θ ^ (2 * β + 1) := hmono
    _ ≤ (Real.pi / 2) * (C_s * (N : ℝ) ^ (2 * α + 2) * (Real.log N / N)) := by
      gcongr; exact hsin N hN
    _ = ((Real.pi / 2) * C_s) * (N : ℝ) ^ (2 * α + 2) * (Real.log N / N) := by ring

/-- Multiscale small-ball kernel integral bound on `[0, π/2]` for `1/(2N) ≤ r ≤ π/4`. -/
theorem integral_harmonicKernelPoly_sq_min_ball_le {α β : ℝ} (hβ : -1 / 2 ≤ β) (hba : β ≤ α)
    {c_ball : ℝ} (hc_ball : 0 < c_ball) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ r : ℝ,
      1 / (2 * (N : ℝ)) ≤ r → r ≤ Real.pi / 4 →
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        min (θ * r ^ (2 * α + 1)) (c_ball * r ^ (2 * α + 2)) *
          (harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 *
          Real.sin θ ^ (2 * α + 1) * Real.cos θ ^ (2 * β + 1) ≤
      C * (N : ℝ) ^ (2 * α + 2) * r ^ (2 * α + 2) *
        ((1 + Real.log (2 * (N : ℝ) * r)) / ((N : ℝ) * r)) := by
  obtain ⟨C_0, hC0, h_near⟩ := harmonicKernelPoly_eval_sq_le_near_zero hβ hba
  obtain ⟨C_1, hC1, h_bern⟩ := harmonicKernelPoly_sq_sin_rpow_le hβ hba
  refine ⟨C_0 + C_1 * (Real.pi ^ 2 / 4) + c_ball * C_1 * (Real.pi / 4), by positivity,
    fun N hN r hr_lo hr_hi ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_lo
  have h1N_nn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  have h1_2Nr : 1 ≤ 2 * (N : ℝ) * r := by
    calc (1 : ℝ) = 2 * (N : ℝ) * (1 / (2 * (N : ℝ))) := by field_simp [hN_pos.ne']
      _ ≤ 2 * (N : ℝ) * r := by gcongr
  have h1N_2r : 1 / (N : ℝ) ≤ 2 * r := by
    rw [one_div, inv_le_iff_one_le_mul₀ hN_pos]; linarith
  have h2r_pi : 2 * r ≤ Real.pi / 2 := by linarith
  have h1N_pi : 1 / (N : ℝ) ≤ Real.pi / 2 := le_trans h1N_2r h2r_pi
  let F : ℝ → ℝ := fun θ ↦
    min (θ * r ^ (2 * α + 1)) (c_ball * r ^ (2 * α + 2)) *
      (harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 *
      Real.sin θ ^ (2 * α + 1) * Real.cos θ ^ (2 * β + 1)
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    have h_rew : F = fun θ ↦ min (θ * r ^ (2 * α + 1)) (c_ball * r ^ (2 * α + 2)) *
        (harmonicKernelPoly α β N (Real.cos (2 * θ)) ^ 2 *
          Real.sin θ ^ (2 * α + 1) * Real.cos θ ^ (2 * β + 1)) := by
      ext θ; dsimp [F]; ring
    rw [h_rew]
    exact ((continuous_id.mul continuous_const).min continuous_const).continuousOn.mul
      (continuousOn_harmonicKernelPoly_sq_weight (by linarith) (by linarith) N)
  have hF_int : IntervalIntegrable F MeasureTheory.volume 0 (Real.pi / 2) :=
    hF_cont.intervalIntegrable_of_Icc (by positivity)
  have hF_sub1 : IntervalIntegrable F MeasureTheory.volume 0 (1 / (N : ℝ)) :=
    hF_int.mono_set (by
      rw [Set.uIcc_of_le h1N_nn, Set.uIcc_of_le (by positivity)]
      exact Set.Icc_subset_Icc le_rfl h1N_pi)
  have hF_sub2 : IntervalIntegrable F MeasureTheory.volume (1 / (N : ℝ)) (2 * r) :=
    hF_int.mono_set (by
      rw [Set.uIcc_of_le h1N_2r, Set.uIcc_of_le (by positivity)]
      exact Set.Icc_subset_Icc h1N_nn h2r_pi)
  have hF_sub3 : IntervalIntegrable F MeasureTheory.volume (2 * r) (Real.pi / 2) :=
    hF_int.mono_set (by
      rw [Set.uIcc_of_le h2r_pi, Set.uIcc_of_le (by positivity)]
      exact Set.Icc_subset_Icc (by positivity) le_rfl)
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ) * r) := Real.log_nonneg h1_2Nr
  have hNr_pos : 0 < (N : ℝ) * r := mul_pos hN_pos hr_pos
  have hbase_eq : (N : ℝ) ^ (2 * α + 1) * r ^ (2 * α + 1) =
      (N : ℝ) ^ (2 * α + 2) * r ^ (2 * α + 2) * (1 / ((N : ℝ) * r)) := by
    have hN2 : (N : ℝ) ^ (2 * α + 1) = (N : ℝ) ^ (2 * α + 2) * (N : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; ring_nf
    have hr2 : r ^ (2 * α + 1) = r ^ (2 * α + 2) * r⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr_pos]; ring_nf
    rw [hN2, hr2, one_div, mul_inv]; ring
  have hI1 : ∫ θ in (0 : ℝ)..(1 / (N : ℝ)), F θ ≤
      C_0 * (N : ℝ) ^ (2 * α + 2) * r ^ (2 * α + 2) *
        ((1 + Real.log (2 * (N : ℝ) * r)) / ((N : ℝ) * r)) := by
    have hmono := intervalIntegral.integral_mono_on h1N_nn hF_sub1
      (continuousOn_const.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) h1N_nn)
      fun θ hθ ↦ by
        have hs := sin_nonneg_of_Icc ⟨hθ.1, le_trans hθ.2 h1N_pi⟩
        have hc := cos_nonneg_of_Icc ⟨hθ.1, le_trans hθ.2 h1N_pi⟩
        have hmin_le : min (θ * r ^ (2 * α + 1)) (c_ball * r ^ (2 * α + 2)) ≤
            (1 / (N : ℝ)) * r ^ (2 * α + 1) :=
          le_trans (min_le_left _ _)
            (mul_le_mul_of_nonneg_right hθ.2 (Real.rpow_nonneg hr_pos.le _))
        have hsin_le : Real.sin θ ^ (2 * α + 1) ≤ (N : ℝ) ^ (-(2 * α + 1)) := by
          calc Real.sin θ ^ (2 * α + 1) ≤ (1 / (N : ℝ)) ^ (2 * α + 1) :=
                Real.rpow_le_rpow hs (le_trans (Real.sin_le hθ.1) hθ.2) (by linarith)
            _ = (N : ℝ) ^ (-(2 * α + 1)) := by
                rw [one_div, Real.inv_rpow hN_pos.le, Real.rpow_neg hN_pos.le]
        have hcos_le : Real.cos θ ^ (2 * β + 1) ≤ 1 :=
          Real.rpow_le_one hc (Real.cos_le_one θ) (by linarith)
        have hmin_nn : 0 ≤ min (θ * r ^ (2 * α + 1)) (c_ball * r ^ (2 * α + 2)) :=
          le_min (mul_nonneg hθ.1 (Real.rpow_nonneg hr_pos.le _))
            (mul_nonneg hc_ball.le (Real.rpow_nonneg hr_pos.le _))
        calc F θ ≤ ((1 / (N : ℝ)) * r ^ (2 * α + 1)) * (C_0 * (N : ℝ) ^ (4 * α + 4)) *
                (N : ℝ) ^ (-(2 * α + 1)) * 1 := by
              dsimp [F]
              exact mul_le_mul (mul_le_mul (mul_le_mul hmin_le (h_near N hN θ hθ) (sq_nonneg _)
                (by positivity)) hsin_le (Real.rpow_nonneg hs _) (by positivity)) hcos_le
                (Real.rpow_nonneg hc _) (by positivity)
          _ = C_0 * r ^ (2 * α + 1) * ((N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (4 * α + 4) *
                (N : ℝ) ^ (-(2 * α + 1))) := by rw [one_div, ← Real.rpow_neg_one]; ring
          _ = C_0 * (N : ℝ) ^ (2 * α + 2) * r ^ (2 * α + 1) := by
              rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; ring_nf
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hstep : (1 / (N : ℝ)) * (C_0 * (N : ℝ) ^ (2 * α + 2) * r ^ (2 * α + 1)) =
        C_0 * (N : ℝ) ^ (2 * α + 1) * r ^ (2 * α + 1) := by
      have hN_pow : (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (2 * α + 2) = (N : ℝ) ^ (2 * α + 1) := by
        rw [← Real.rpow_add hN_pos]; ring_nf
      rw [one_div, ← Real.rpow_neg_one]; linear_combination C_0 * r ^ (2 * α + 1) * hN_pow
    calc ∫ θ in (0 : ℝ)..(1 / (N : ℝ)), F θ ≤
          (1 / (N : ℝ)) * (C_0 * (N : ℝ) ^ (2 * α + 2) * r ^ (2 * α + 1)) := hmono
      _ = C_0 * (N : ℝ) ^ (2 * α + 2) * r ^ (2 * α + 2) * (1 / ((N : ℝ) * r)) := by
          rw [hstep, mul_assoc C_0, hbase_eq]; ring
      _ ≤ C_0 * (N : ℝ) ^ (2 * α + 2) * r ^ (2 * α + 2) *
            ((1 + Real.log (2 * (N : ℝ) * r)) / ((N : ℝ) * r)) := by
          gcongr; linarith
  have hI2 : ∫ θ in (1 / (N : ℝ))..(2 * r), F θ ≤
      (C_1 * (Real.pi ^ 2 / 4)) * (N : ℝ) ^ (2 * α + 2) * r ^ (2 * α + 2) *
        ((1 + Real.log (2 * (N : ℝ) * r)) / ((N : ℝ) * r)) := by
    have hinv_int : IntervalIntegrable (fun θ : ℝ ↦
          C_1 * (Real.pi ^ 2 / 4) * (N : ℝ) ^ (2 * α + 1) * r ^ (2 * α + 1) * θ⁻¹)
        MeasureTheory.volume (1 / (N : ℝ)) (2 * r) :=
      ((intervalIntegral.intervalIntegrable_inv (fun θ hθ ↦ by
        rw [Set.uIcc_of_le h1N_2r] at hθ; dsimp at *; linarith [hθ.1, one_div_pos.mpr hN_pos])
        continuousOn_id).const_mul _)
    have hmono := intervalIntegral.integral_mono_on h1N_2r hF_sub2 hinv_int fun θ hθ ↦ by
      have hθ_pos : 0 < θ := lt_of_lt_of_le (one_div_pos.mpr hN_pos) hθ.1
      have hθ_pi : θ ≤ Real.pi / 2 := le_trans hθ.2 h2r_pi
      have hs := sin_pos_of_Ioc ⟨hθ_pos, hθ_pi⟩
      have hB_θ := h_bern N hN1 θ ⟨hθ_pos, hθ_pi⟩
      have hsin_sq_inv : (Real.sin θ ^ 2)⁻¹ ≤ (Real.pi ^ 2 / 4) * (θ ^ 2)⁻¹ := by
        have hsq : (2 / Real.pi * θ) ^ 2 ≤ Real.sin θ ^ 2 :=
          pow_le_pow_left₀ (by positivity) (Real.mul_le_sin hθ_pos.le hθ_pi) 2
        calc (Real.sin θ ^ 2)⁻¹ ≤ ((2 / Real.pi * θ) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
          _ = (Real.pi ^ 2 / 4) * (θ ^ 2)⁻¹ := by
              field_simp [Real.pi_pos.ne', hθ_pos.ne']; norm_num
      calc F θ ≤ (θ * r ^ (2 * α + 1)) *
              ((harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 *
                Real.sin θ ^ (2 * α + 1) * Real.cos θ ^ (2 * β + 1)) := by
            dsimp [F]
            have hnn : 0 ≤ (harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 *
                Real.sin θ ^ (2 * α + 1) * Real.cos θ ^ (2 * β + 1) :=
              mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hs.le _))
                (Real.rpow_nonneg (cos_nonneg_of_Icc ⟨hθ_pos.le, hθ_pi⟩) _)
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right
              (min_le_left (θ * r ^ (2 * α + 1)) (c_ball * r ^ (2 * α + 2))) hnn
        _ ≤ (θ * r ^ (2 * α + 1)) * (C_1 * (N : ℝ) ^ (2 * α + 1) * (Real.sin θ ^ 2)⁻¹) := by
            gcongr
        _ ≤ (θ * r ^ (2 * α + 1)) *
              (C_1 * (N : ℝ) ^ (2 * α + 1) * ((Real.pi ^ 2 / 4) * (θ ^ 2)⁻¹)) := by
            gcongr
        _ = C_1 * (Real.pi ^ 2 / 4) * (N : ℝ) ^ (2 * α + 1) * r ^ (2 * α + 1) * θ⁻¹ := by
            field_simp [hθ_pos.ne']
    rw [intervalIntegral.integral_const_mul,
      integral_inv_of_pos (one_div_pos.mpr hN_pos) (by positivity),
      show (2 * r) / (1 / (N : ℝ)) = 2 * (N : ℝ) * r by
        rw [div_div_eq_mul_div, div_one]; ring] at hmono
    calc ∫ θ in (1 / (N : ℝ))..(2 * r), F θ ≤
          (C_1 * (Real.pi ^ 2 / 4)) * ((N : ℝ) ^ (2 * α + 1) * r ^ (2 * α + 1)) *
            Real.log (2 * (N : ℝ) * r) := by linarith
      _ = (C_1 * (Real.pi ^ 2 / 4)) * (N : ℝ) ^ (2 * α + 2) * r ^ (2 * α + 2) *
            (Real.log (2 * (N : ℝ) * r) / ((N : ℝ) * r)) := by rw [hbase_eq]; ring
      _ ≤ (C_1 * (Real.pi ^ 2 / 4)) * (N : ℝ) ^ (2 * α + 2) * r ^ (2 * α + 2) *
            ((1 + Real.log (2 * (N : ℝ) * r)) / ((N : ℝ) * r)) := by gcongr; linarith
  have hI3 : ∫ θ in (2 * r)..(Real.pi / 2), F θ ≤
      (c_ball * C_1 * (Real.pi / 4)) * (N : ℝ) ^ (2 * α + 2) * r ^ (2 * α + 2) *
        ((1 + Real.log (2 * (N : ℝ) * r)) / ((N : ℝ) * r)) := by
    have hsin_inv_int : IntervalIntegrable (fun θ : ℝ ↦
          c_ball * r ^ (2 * α + 2) * (C_1 * (N : ℝ) ^ (2 * α + 1)) * (Real.sin θ ^ 2)⁻¹)
        MeasureTheory.volume (2 * r) (Real.pi / 2) :=
      ((intervalIntegral.intervalIntegrable_inv (fun θ hθ ↦ by
        rw [Set.uIcc_of_le h2r_pi] at hθ
        exact pow_ne_zero 2 (sin_pos_of_Ioc ⟨by linarith [hθ.1], hθ.2⟩).ne')
        (Real.continuous_sin.pow 2).continuousOn).const_mul _)
    have hmono := intervalIntegral.integral_mono_on h2r_pi hF_sub3 hsin_inv_int fun θ hθ ↦ by
      have hθ_pos : 0 < θ := by linarith [hθ.1]
      have hs := sin_pos_of_Ioc ⟨hθ_pos, hθ.2⟩
      have hB_θ := h_bern N hN1 θ ⟨hθ_pos, hθ.2⟩
      calc F θ ≤ (c_ball * r ^ (2 * α + 2)) *
              ((harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 *
                Real.sin θ ^ (2 * α + 1) * Real.cos θ ^ (2 * β + 1)) := by
            dsimp [F]
            have hnn : 0 ≤ (harmonicKernelPoly α β N (Real.cos (2 * θ))) ^ 2 *
                Real.sin θ ^ (2 * α + 1) * Real.cos θ ^ (2 * β + 1) :=
              mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hs.le _))
                (Real.rpow_nonneg (cos_nonneg_of_Icc ⟨hθ_pos.le, hθ.2⟩) _)
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right
              (min_le_right (θ * r ^ (2 * α + 1)) (c_ball * r ^ (2 * α + 2))) hnn
        _ ≤ (c_ball * r ^ (2 * α + 2)) *
              (C_1 * (N : ℝ) ^ (2 * α + 1) * (Real.sin θ ^ 2)⁻¹) := by gcongr
        _ = c_ball * r ^ (2 * α + 2) * (C_1 * (N : ℝ) ^ (2 * α + 1)) * (Real.sin θ ^ 2)⁻¹ := by
            ring
    rw [intervalIntegral.integral_const_mul] at hmono
    calc ∫ θ in (2 * r)..(Real.pi / 2), F θ ≤
          c_ball * r ^ (2 * α + 2) * (C_1 * (N : ℝ) ^ (2 * α + 1)) *
            ∫ θ in (2 * r)..(Real.pi / 2), (Real.sin θ ^ 2)⁻¹ := hmono
      _ ≤ c_ball * r ^ (2 * α + 2) * (C_1 * (N : ℝ) ^ (2 * α + 1)) *
            (Real.pi / (2 * (2 * r))) := by
          gcongr; exact integral_inv_sin_sq_le (by positivity) h2r_pi
      _ = (c_ball * C_1 * (Real.pi / 4)) * (N : ℝ) ^ (2 * α + 2) * r ^ (2 * α + 2) *
            (1 / ((N : ℝ) * r)) := by
          have hr_pow : r ^ (2 * α + 2) / r = r ^ (2 * α + 1) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hr_pos]; ring_nf
          have hre : c_ball * r ^ (2 * α + 2) * (C_1 * (N : ℝ) ^ (2 * α + 1)) *
                (Real.pi / (2 * (2 * r))) =
              (c_ball * C_1 * (Real.pi / 4)) *
                ((N : ℝ) ^ (2 * α + 1) * (r ^ (2 * α + 2) / r)) := by ring
          rw [hre, hr_pow, hbase_eq]; ring
      _ ≤ (c_ball * C_1 * (Real.pi / 4)) * (N : ℝ) ^ (2 * α + 2) * r ^ (2 * α + 2) *
            ((1 + Real.log (2 * (N : ℝ) * r)) / ((N : ℝ) * r)) := by
          gcongr; linarith
  have hsum : ∫ θ in (0 : ℝ)..(Real.pi / 2), F θ =
      ((∫ θ in (0 : ℝ)..(1 / (N : ℝ)), F θ) + (∫ θ in (1 / (N : ℝ))..(2 * r), F θ)) +
        (∫ θ in (2 * r)..(Real.pi / 2), F θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hF_sub1.trans hF_sub2) hF_sub3,
      ← intervalIntegral.integral_add_adjacent_intervals hF_sub1 hF_sub2]
  rw [hsum]
  calc (∫ θ in (0 : ℝ)..(1 / (N : ℝ)), F θ) + (∫ θ in (1 / (N : ℝ))..(2 * r), F θ) +
          (∫ θ in (2 * r)..(Real.pi / 2), F θ) ≤
        C_0 * (N : ℝ) ^ (2 * α + 2) * r ^ (2 * α + 2) *
            ((1 + Real.log (2 * (N : ℝ) * r)) / ((N : ℝ) * r)) +
          (C_1 * (Real.pi ^ 2 / 4)) * (N : ℝ) ^ (2 * α + 2) * r ^ (2 * α + 2) *
            ((1 + Real.log (2 * (N : ℝ) * r)) / ((N : ℝ) * r)) +
          (c_ball * C_1 * (Real.pi / 4)) * (N : ℝ) ^ (2 * α + 2) * r ^ (2 * α + 2) *
            ((1 + Real.log (2 * (N : ℝ) * r)) / ((N : ℝ) * r)) :=
        add_le_add (add_le_add hI1 hI2) hI3
    _ = (C_0 + C_1 * (Real.pi ^ 2 / 4) + c_ball * C_1 * (Real.pi / 4)) *
          (N : ℝ) ^ (2 * α + 2) * r ^ (2 * α + 2) *
          ((1 + Real.log (2 * (N : ℝ) * r)) / ((N : ℝ) * r)) := by ring

end Polynomial
