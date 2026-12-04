module

public import PaperLib.NumberTheory.LSeries.ZetaShortInterval.LowerBoundRecip
public import PaperLib.NumberTheory.LSeries.ZetaShortInterval.SincPhaseSum

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Aligned Finite Euler Products and Dominated Convergence Upper Bound

This module defines the aligned finite Euler products $F_X^+(v)$ and $F_X^-(v)$ used in the upper
bound half of Andersson's short-interval $L^1$ asymptotics:
1. Prime-by-prime Taylor log expansion of $F_X^\pm(v)$ against `RiemannZeta.sincPhaseKernel` and
   the prime-log defects, combined with
   `RiemannZeta.exists_abs_sum_sincPhaseKernel_sub_integral_le` and
   `RiemannZeta.exists_abs_tsum_prime_abs_sinc_add_defect_sub_le`.
2. Dominated convergence on $(-1, 1)$ via `RiemannZeta.exists_abs_integral_sincPhaseKernel_le`
   and `RiemannZeta.tendsto_integral_sincPhaseKernel_zero`, yielding arbitrarily large cutoffs $X$
   with $\frac{\delta}{2}\int_{-1}^{1} F_X^\pm(v)\,dv \le \mathcal{M}_\pm\,\delta^2 +
   C_{\mathrm{up}}\,\delta^4 + \varepsilon$.

## Main declarations

- `RiemannZeta.alignedPhase`, `RiemannZeta.alignedEulerProd`
- `RiemannZeta.exists_alignedEulerProd_upper_bound`
-/

@[expose] public section

open Complex Filter Finset MeasureTheory
open scoped Interval Real Topology

namespace RiemannZeta

/-! ### 1. Aligned Phases and Finite Euler Products -/

/-- The aligned unimodular sign $\alpha_p^{\pm} = \mp \mathrm{sgn}_{\sin}(a \log p) \in \{-1, 1\}$
(encoded with `isPlus = true` for $\alpha_p^+ = -\mathrm{sgn}_{\sin}(a \log p)$ and `isPlus = false`
for $\alpha_p^- = +\mathrm{sgn}_{\sin}(a \log p)$). -/
noncomputable def alignedPhase (isPlus : Bool) (a : ℝ) (p : ℕ) : ℝ :=
  if isPlus then -sinSign (a * Real.log p) else sinSign (a * Real.log p)

/-- Defining equation for `RiemannZeta.alignedPhase`. -/
lemma alignedPhase_def (isPlus : Bool) (a : ℝ) (p : ℕ) :
    alignedPhase isPlus a p =
      if isPlus then -sinSign (a * Real.log p) else sinSign (a * Real.log p) := rfl

lemma abs_alignedPhase (isPlus : Bool) (a : ℝ) (p : ℕ) :
    |alignedPhase isPlus a p| = 1 := by
  rw [alignedPhase_def]; cases isPlus <;> simp [abs_sinSign]

lemma alignedPhase_sq (isPlus : Bool) (a : ℝ) (p : ℕ) :
    alignedPhase isPlus a p ^ 2 = 1 := by
  have h := abs_alignedPhase isPlus a p
  rw [← sq_abs, h, one_pow]

/-- The aligned finite Euler product
$F_X^+(v) = \prod_{p \le X} \|1 - \alpha_p^+ p^{-1} e^{-i v a \log p}\|^{-1}$ (`isPlus = true`) and
$F_X^-(v) = \prod_{p \le X} \|1 - \alpha_p^- p^{-1} e^{-i v a \log p}\|$ (`isPlus = false`). -/
noncomputable def alignedEulerProd (isPlus : Bool) (a X v : ℝ) : ℝ :=
  ∏ p ∈ Nat.primesLE ⌊X⌋₊,
    if isPlus then
      ‖(1 : ℂ) - (alignedPhase true a p : ℂ) * ((p : ℝ)⁻¹ : ℂ) *
        Complex.exp (-(((v * a * Real.log p : ℝ) : ℂ) * I))‖⁻¹
    else
      ‖(1 : ℂ) - (alignedPhase false a p : ℂ) * ((p : ℝ)⁻¹ : ℂ) *
        Complex.exp (-(((v * a * Real.log p : ℝ) : ℂ) * I))‖

/-- Defining equation for `RiemannZeta.alignedEulerProd`. -/
lemma alignedEulerProd_def (isPlus : Bool) (a X v : ℝ) :
    alignedEulerProd isPlus a X v =
      ∏ p ∈ Nat.primesLE ⌊X⌋₊,
        if isPlus then
          ‖(1 : ℂ) - (alignedPhase true a p : ℂ) * ((p : ℝ)⁻¹ : ℂ) *
            Complex.exp (-(((v * a * Real.log p : ℝ) : ℂ) * I))‖⁻¹
        else
          ‖(1 : ℂ) - (alignedPhase false a p : ℂ) * ((p : ℝ)⁻¹ : ℂ) *
            Complex.exp (-(((v * a * Real.log p : ℝ) : ℂ) * I))‖ := rfl

private lemma factor_norm_pos {α : ℝ} (hα : |α| = 1) {p : ℕ} (hp : p.Prime) (θ : ℝ) :
    0 < ‖(1 : ℂ) - (α : ℂ) * ((p : ℝ)⁻¹ : ℂ) * Complex.exp (-((θ : ℂ) * I))‖ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
  have hnorm_w : ‖(α : ℂ) * ((p : ℝ)⁻¹ : ℂ) * Complex.exp (-((θ : ℂ) * I))‖ = (p : ℝ)⁻¹ := by
    rw [norm_mul, norm_mul, Complex.norm_real,
      show ‖((p : ℝ)⁻¹ : ℂ)‖ = (p : ℝ)⁻¹ by
        rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hp0],
      Real.norm_eq_abs, hα, one_mul,
      show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hlt : ‖(α : ℂ) * ((p : ℝ)⁻¹ : ℂ) * Complex.exp (-((θ : ℂ) * I))‖ < 1 := by
    rw [hnorm_w, inv_lt_one_iff₀]; right; exact one_lt_two.trans_le hp2
  refine norm_pos_iff.mpr fun h ↦ ?_
  have heq : (α : ℂ) * ((p : ℝ)⁻¹ : ℂ) * Complex.exp (-((θ : ℂ) * I)) = 1 :=
    (sub_eq_zero.mp h).symm
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

lemma alignedEulerProd_pos (isPlus : Bool) (a X v : ℝ) : 0 < alignedEulerProd isPlus a X v := by
  rw [alignedEulerProd_def]
  refine Finset.prod_pos fun p hp ↦ ?_
  have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
  cases isPlus
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact factor_norm_pos (abs_alignedPhase false a p) hpr _
  · simp only [↓reduceIte, inv_pos]
    exact factor_norm_pos (abs_alignedPhase true a p) hpr _

lemma continuous_alignedEulerProd (isPlus : Bool) (a X : ℝ) :
    Continuous (alignedEulerProd isPlus a X) := by
  have heq : alignedEulerProd isPlus a X = fun v ↦
      ∏ p ∈ Nat.primesLE ⌊X⌋₊,
        if isPlus then
          ‖(1 : ℂ) - (alignedPhase true a p : ℂ) * ((p : ℝ)⁻¹ : ℂ) *
            Complex.exp (-(((v * a * Real.log p : ℝ) : ℂ) * I))‖⁻¹
        else
          ‖(1 : ℂ) - (alignedPhase false a p : ℂ) * ((p : ℝ)⁻¹ : ℂ) *
            Complex.exp (-(((v * a * Real.log p : ℝ) : ℂ) * I))‖ := by
    ext v; exact alignedEulerProd_def isPlus a X v
  rw [heq]
  cases isPlus
  · simp only [Bool.false_eq_true, ↓reduceIte]; fun_prop
  · simp only [↓reduceIte]
    have hterm : ∀ p ∈ Nat.primesLE ⌊X⌋₊, Continuous (fun v : ℝ ↦
        ‖(1 : ℂ) - (alignedPhase true a p : ℂ) * ((p : ℝ)⁻¹ : ℂ) *
          Complex.exp (-(((v * a * Real.log p : ℝ) : ℂ) * I))‖⁻¹) := by
      intro p hp
      have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
      exact Continuous.inv₀ (by fun_prop) fun v ↦
        (factor_norm_pos (abs_alignedPhase true a p) hpr _).ne'
    clear heq
    have hsub : ∀ s : Finset ℕ, (∀ p ∈ s, Continuous (fun v : ℝ ↦
        ‖(1 : ℂ) - (alignedPhase true a p : ℂ) * ((p : ℝ)⁻¹ : ℂ) *
          Complex.exp (-(((v * a * Real.log p : ℝ) : ℂ) * I))‖⁻¹)) →
        Continuous (fun v : ℝ ↦ ∏ p ∈ s,
          ‖(1 : ℂ) - (alignedPhase true a p : ℂ) * ((p : ℝ)⁻¹ : ℂ) *
            Complex.exp (-(((v * a * Real.log p : ℝ) : ℂ) * I))‖⁻¹) := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert p s hp ih =>
        simp_rw [Finset.prod_insert hp]
        exact (hs p (Finset.mem_insert_self p s)).mul
          (ih fun q hq ↦ hs q (Finset.mem_insert_of_mem hq))
    exact hsub _ hterm

/-! ### 2. Log Expansion and Prime-by-Prime Error Bounds -/

private lemma log_factor_expansion {α : ℝ} (hα : |α| = 1) {p : ℕ} (hp : p.Prime) (θ : ℝ) :
    -Real.log ‖(1 : ℂ) - (α : ℂ) * ((p : ℝ)⁻¹ : ℂ) * Complex.exp (-((θ : ℂ) * I))‖ =
      α * Real.cos θ / (p : ℝ) +
        ∑' k : ℕ, α ^ (k + 2) * Real.cos (((k + 2 : ℕ) : ℝ) * θ) /
          (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
  set w : ℂ := (α : ℂ) * ((p : ℝ)⁻¹ : ℂ) * Complex.exp (-((θ : ℂ) * I))
  have hw_norm : ‖w‖ = (p : ℝ)⁻¹ := by
    dsimp only [w]
    rw [norm_mul, norm_mul, Complex.norm_real,
      show ‖((p : ℝ)⁻¹ : ℂ)‖ = (p : ℝ)⁻¹ by
        rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hp0],
      Real.norm_eq_abs, hα, one_mul,
      show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw_lt1 : ‖w‖ < 1 := by rw [hw_norm, inv_lt_one_iff₀]; right; exact one_lt_two.trans_le hp2
  have hts := Complex.hasSum_taylorSeries_neg_log hw_lt1
  have h0 : (fun n : ℕ ↦ w ^ n / (n : ℂ)) 0 = 0 := by simp
  rw [← hasSum_nat_add_iff' 1] at hts
  have hts' : HasSum (fun n : ℕ ↦ w ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) (-Complex.log (1 - w)) := by
    simpa [h0] using hts
  have hre := congrArg Complex.re hts'.tsum_eq
  rw [Complex.re_tsum hts'.summable, neg_re, Complex.log_re] at hre
  have hsum_re : Summable (fun n : ℕ ↦ (w ^ (n + 1) / ((n + 1 : ℕ) : ℂ)).re) :=
    Complex.reCLM.summable hts'.summable
  rw [← hre, hsum_re.tsum_eq_zero_add]
  have hterm : ∀ n : ℕ, (w ^ (n + 1) / ((n + 1 : ℕ) : ℂ)).re =
      α ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) /
        (((n + 1 : ℕ) : ℝ) * (p : ℝ) ^ (n + 1)) := by
    intro n
    have hpow : w ^ (n + 1) =
        (((α ^ (n + 1) * ((p : ℝ) ^ (n + 1))⁻¹) : ℝ) : ℂ) *
          Complex.exp (((-(((n + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) * I) := by
      dsimp only [w]
      rw [mul_pow, mul_pow, ← Complex.exp_nat_mul]
      congr 1
      · push_cast; rw [inv_pow]
      · congr 1; push_cast; ring
    rw [hpow, show ((((α ^ (n + 1) * ((p : ℝ) ^ (n + 1))⁻¹) : ℝ) : ℂ) *
          Complex.exp (((-(((n + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) * I)) / ((n + 1 : ℕ) : ℂ) =
        (((α ^ (n + 1) * ((p : ℝ) ^ (n + 1))⁻¹ / ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((-(((n + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      zero_mul, sub_zero, Real.cos_neg]
    ring
  simp_rw [hterm]
  simp only [zero_add, Nat.cast_one, one_mul, pow_one]

private lemma tsum_higher_norm_le {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ ↦ (1 : ℝ) / (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))) ∧
    (∑' k : ℕ, (1 : ℝ) / (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))) ≤ 1 / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
  have hgeom : Summable (fun k : ℕ ↦ (1 / (2 * (p : ℝ) ^ 2)) * ((p : ℝ)⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (by positivity)
      (by rw [inv_lt_one_iff₀]; right; linarith)).mul_left
      _
  have hle : ∀ k : ℕ, (1 : ℝ) / (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2)) ≤
      (1 / (2 * (p : ℝ) ^ 2)) * ((p : ℝ)⁻¹) ^ k := fun k ↦ by
    have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
    rw [pow_add, inv_pow]
    calc (1 : ℝ) / (((k + 2 : ℕ) : ℝ) * ((p : ℝ) ^ k * (p : ℝ) ^ 2))
        ≤ 1 / (2 * ((p : ℝ) ^ k * (p : ℝ) ^ 2)) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hk2 (by positivity))
      _ = (1 / (2 * (p : ℝ) ^ 2)) * ((p : ℝ) ^ k)⁻¹ := by field_simp [hp0.ne']
  have hs : Summable (fun k : ℕ ↦ (1 : ℝ) / (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))) :=
    hgeom.of_nonneg_of_le (fun _ ↦ by positivity) hle
  refine ⟨hs, ?_⟩
  calc ∑' k : ℕ, (1 : ℝ) / (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))
      ≤ ∑' k : ℕ, (1 / (2 * (p : ℝ) ^ 2)) * ((p : ℝ)⁻¹) ^ k := hs.tsum_le_tsum hle hgeom
    _ = (1 / (2 * (p : ℝ) ^ 2)) * (1 - (p : ℝ)⁻¹)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
          (by rw [inv_lt_one_iff₀]; right; linarith)]
    _ ≤ (1 / (2 * (p : ℝ) ^ 2)) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
          have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
            rw [inv_eq_one_div]; exact one_div_le_one_div_of_le zero_lt_two hp2
          linarith
        have h2 : (1 - (p : ℝ)⁻¹)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
        linarith [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
    _ = 1 / (p : ℝ) ^ 2 := by ring

private lemma tsum_higher_cos_diff_le {p : ℕ} (hp : p.Prime) (α θ : ℝ) (hα : |α| = 1) :
    |∑' k : ℕ, α ^ (k + 2) * (Real.cos (((k + 2 : ℕ) : ℝ) * θ) - 1) /
        (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))| ≤
      4 * θ ^ 2 / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
  have hgeom : Summable (fun k : ℕ ↦ (θ ^ 2 / (p : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ k)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hkp : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ m ih =>
      push_cast at ih ⊢
      rw [pow_succ]
      have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      linarith
  have hnorm_le : ∀ k : ℕ,
      ‖α ^ (k + 2) * (Real.cos (((k + 2 : ℕ) : ℝ) * θ) - 1) /
          (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))‖ ≤
        (θ ^ 2 / (p : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ k) := fun k ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, hα, one_pow, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))]
    have hcos : |Real.cos (((k + 2 : ℕ) : ℝ) * θ) - 1| ≤
        (((k + 2 : ℕ) : ℝ) * θ) ^ 2 / 2 := by
      rw [abs_sub_comm]; exact abs_one_sub_cos_le _
    have hpk : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k := pow_le_pow_left₀ zero_le_two hp2 k
    have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    calc |Real.cos (((k + 2 : ℕ) : ℝ) * θ) - 1| / (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))
        ≤ ((((k + 2 : ℕ) : ℝ) * θ) ^ 2 / 2) / (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2)) :=
          div_le_div_of_nonneg_right hcos (by positivity)
      _ = (θ ^ 2 / (2 * (p : ℝ) ^ 2)) * (((k + 2 : ℕ) : ℝ) / (p : ℝ) ^ k) := by
          rw [pow_add]; field_simp [hk_pos.ne', hp0.ne']
      _ ≤ (θ ^ 2 / (2 * (p : ℝ) ^ 2)) * ((2 * (3 / 2 : ℝ) ^ k) / (2 : ℝ) ^ k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div₀ (by positivity) (hkp k) (by positivity) hpk
      _ = (θ ^ 2 / (p : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ k) := by
          rw [mul_div_assoc, ← div_pow]; norm_num; ring
  have hs : Summable (fun k : ℕ ↦ α ^ (k + 2) * (Real.cos (((k + 2 : ℕ) : ℝ) * θ) - 1) /
      (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))) :=
    Summable.of_norm_bounded hgeom hnorm_le
  calc |∑' k : ℕ, α ^ (k + 2) * (Real.cos (((k + 2 : ℕ) : ℝ) * θ) - 1) /
          (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))|
      = ‖∑' k : ℕ, α ^ (k + 2) * (Real.cos (((k + 2 : ℕ) : ℝ) * θ) - 1) /
          (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖α ^ (k + 2) * (Real.cos (((k + 2 : ℕ) : ℝ) * θ) - 1) /
          (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' k : ℕ, (θ ^ 2 / (p : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ k) :=
        hs.norm.tsum_le_tsum hnorm_le hgeom
    _ = 4 * θ ^ 2 / (p : ℝ) ^ 2 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

private lemma prime_tail_inv_sq_le {a : ℝ} (ha : 0 < a) (ha_half : a ≤ 1 / 2) :
    (∑' p : ℕ, if p.Prime ∧ Real.exp (1 / a) < (p : ℝ) then 2 / (p : ℝ) ^ 2 else 0) ≤
      16 * a ^ 2 := by
  set N : ℕ := ⌊Real.exp (1 / a)⌋₊
  have h2a : (2 : ℝ) ≤ 1 / a := (le_div_iff₀ ha).mpr (by linarith)
  have hX_ge2 : (2 : ℝ) ≤ Real.exp (1 / a) :=
    (by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans
      (Real.exp_le_exp.mpr h2a)
  have hN2 : 2 ≤ N := Nat.le_floor hX_ge2
  have hN_ge : Real.exp (1 / a) / 2 ≤ (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp (1 / a))
    have h1 : (1 : ℝ) ≤ Real.exp (1 / a) / 2 := by linarith
    linarith
  have hsum_inv : Summable (fun n : ℕ ↦ if N < n then 2 / (n : ℝ) ^ 2 else 0) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 2
      |>.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun n ↦ by
        split_ifs
        · rw [mul_one_div]
        · positivity
  have hsum_p : Summable (fun p : ℕ ↦
      if p.Prime ∧ Real.exp (1 / a) < (p : ℝ) then 2 / (p : ℝ) ^ 2 else 0) :=
    hsum_inv.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun p ↦ by
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 ((Nat.floor_lt (zero_le_two.trans hX_ge2)).mpr h1.2)
      · positivity
      · exact le_rfl
  have htele_sum : (∑' n : ℕ, if N < n then 2 / (n : ℝ) ^ 2 else 0) ≤ 2 / (N : ℝ) := by
    refine hsum_inv.tsum_le_of_sum_range_le fun M ↦ ?_
    have hle_m : ∀ m : ℕ, (∑ n ∈ Finset.range m, if N < n then 2 / (n : ℝ) ^ 2 else 0) ≤
        if m ≤ N + 1 then 0 else 2 / (N : ℝ) - 2 / ((m - 1 : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ]
        by_cases hr : r ≤ N
        · rw [ite_eq_right_iff.mpr (by omega), add_zero]
          have h1 : r ≤ N + 1 := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim)] at ih
          rw [ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim)]
          exact ih
        · rw [ite_eq_left_iff.mpr (by omega)]
          have hr_ge : N + 1 ≤ r := by omega
          have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
          have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
          have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
          have hr1' : (0 : ℝ) < (r : ℝ) - 1 := hcast ▸ hr1_pos
          have hstep : 2 / (r : ℝ) ^ 2 ≤ 2 / ((r - 1 : ℕ) : ℝ) - 2 / (r : ℝ) := by
            rw [hcast, (show 2 / ((r : ℝ) - 1) - 2 / (r : ℝ) = 2 / ((r : ℝ) * ((r : ℝ) - 1)) by
              field_simp [hr0.ne', hr1'.ne']; ring)]
            exact div_le_div_of_nonneg_left zero_le_two (by nlinarith) (by nlinarith)
          by_cases hrN : r = N + 1
          · subst hrN
            rw [ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim)] at ih
            rw [ite_eq_right_iff.mpr (by omega)]
            simp only [Nat.add_sub_cancel] at hstep ⊢
            linarith
          · rw [ite_eq_right_iff.mpr (by omega)] at ih
            rw [ite_eq_right_iff.mpr (by omega)]
            simp only [Nat.add_sub_cancel]
            linarith
    have hM := hle_m M
    split_ifs at hM with hle
    · exact hM.trans (by positivity)
    · have hnn : 0 ≤ 2 / ((M - 1 : ℕ) : ℝ) := by positivity
      linarith
  have hexp_lb : 1 / (4 * a ^ 2) ≤ Real.exp (1 / a) := by
    have h1 : 1 / (2 * a) ≤ Real.exp (1 / (2 * a)) := by
      linarith [Real.add_one_le_exp (1 / (2 * a))]
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [← Real.exp_nat_mul] at hsq
    calc 1 / (4 * a ^ 2) = (1 / (2 * a)) ^ 2 := by ring
      _ ≤ Real.exp ((2 : ℕ) * (1 / (2 * a))) := hsq
      _ = Real.exp (1 / a) := by congr 1; push_cast; field_simp [ha.ne']
  calc (∑' p : ℕ, if p.Prime ∧ Real.exp (1 / a) < (p : ℝ) then 2 / (p : ℝ) ^ 2 else 0)
      ≤ ∑' n : ℕ, if N < n then 2 / (n : ℝ) ^ 2 else 0 :=
        hsum_p.tsum_le_tsum (fun p ↦ by
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; exact h2 ((Nat.floor_lt (zero_le_two.trans hX_ge2)).mpr h1.2)
          · positivity
          · exact le_rfl) hsum_inv
    _ ≤ 2 / (N : ℝ) := htele_sum
    _ ≤ 2 / (Real.exp (1 / a) / 2) :=
        div_le_div_of_nonneg_left zero_le_two (by positivity) hN_ge
    _ = 4 / Real.exp (1 / a) := by ring
    _ ≤ 4 / (1 / (4 * a ^ 2)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hexp_lb
    _ = 16 * a ^ 2 := by field_simp [ha.ne']; norm_num

private lemma aligned_prime_log_err (isPlus : Bool) {a : ℝ} (ha : 0 < a) {v : ℝ}
    (hv : v ∈ Set.Icc (-1 : ℝ) 1) {p : ℕ} (hp : p.Prime) :
    |(if isPlus then (1 : ℝ) else -1) *
        (-Real.log ‖(1 : ℂ) - (alignedPhase isPlus a p : ℂ) * ((p : ℝ)⁻¹ : ℂ) *
          Complex.exp (-(((v * a * Real.log p : ℝ) : ℂ) * I))‖) -
      (-(|Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p))) -
        sincPhaseKernel v (a * Real.log p) / (p : ℝ) +
        (if isPlus then -Real.log (1 + (p : ℝ)⁻¹) + (p : ℝ)⁻¹
          else -EulerProduct.primeLogDefect p))| ≤
    if (p : ℝ) ≤ Real.exp (1 / a) then
      4 * a ^ 2 * (Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2)
    else 2 / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (one_lt_two.trans_le hp2)
  set y : ℝ := a * Real.log p
  set θ : ℝ := v * y
  have hy0 : 0 < y := mul_pos ha hlp
  have hθ_eq : v * a * Real.log p = θ := by dsimp only [θ, y]; ring
  rw [hθ_eq, log_factor_expansion (abs_alignedPhase isPlus a p) hp θ]
  -- Simplify the k = 1 term: (if isPlus then 1 else -1) * (alignedPhase isPlus a p) = -sinSign y
  have hk1_sign : (if isPlus then (1 : ℝ) else -1) * alignedPhase isPlus a p = -sinSign y := by
    rw [alignedPhase_def]; cases isPlus <;> simp [y]
  have hk1 : (if isPlus then (1 : ℝ) else -1) *
      (alignedPhase isPlus a p * Real.cos θ / (p : ℝ)) =
      -(|Real.sin y| / ((p : ℝ) * y)) - sincPhaseKernel v y / (p : ℝ) := by
    rw [show (if isPlus then (1 : ℝ) else -1) * (alignedPhase isPlus a p * Real.cos θ / (p : ℝ)) =
        ((if isPlus then (1 : ℝ) else -1) * alignedPhase isPlus a p) * Real.cos θ / (p : ℝ) by ring,
      hk1_sign, sincPhaseKernel_def]
    dsimp only [θ]
    field_simp [hp0.ne', hy0.ne']
    ring
  -- Express cp via log_factor_expansion at θ = 0
  have hcp_eq : (if isPlus then -Real.log (1 + (p : ℝ)⁻¹) + (p : ℝ)⁻¹
        else -EulerProduct.primeLogDefect p) =
      (if isPlus then (1 : ℝ) else -1) *
        ∑' k : ℕ, (if isPlus then (-1 : ℝ) else 1) ^ (k + 2) /
          (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2)) := by
    cases isPlus
    · simp only [Bool.false_eq_true, ↓reduceIte,
        EulerProduct.primeLogDefect_apply_of_prime hp, one_div]
      have h0 := log_factor_expansion (α := (1 : ℝ)) (by norm_num) hp 0
      have hnorm : ‖(1 : ℂ) - ((1 : ℝ) : ℂ) * ((p : ℝ)⁻¹ : ℂ) *
          Complex.exp (-(((0 : ℝ) : ℂ) * I))‖ = 1 - (p : ℝ)⁻¹ := by
        simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, neg_zero,
          Complex.exp_zero, mul_one]
        rw [show (1 : ℂ) - ((p : ℝ)⁻¹ : ℂ) = (((1 - (p : ℝ)⁻¹ : ℝ) : ℂ)) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by
            have : (p : ℝ)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
            linarith)]
      rw [hnorm] at h0
      simp only [Real.cos_zero, mul_zero, mul_one, one_div] at h0 ⊢
      linarith
    · simp only [↓reduceIte, one_mul]
      have h0 := log_factor_expansion (α := (-1 : ℝ)) (by norm_num) hp 0
      have hnorm : ‖(1 : ℂ) - ((-1 : ℝ) : ℂ) * ((p : ℝ)⁻¹ : ℂ) *
          Complex.exp (-(((0 : ℝ) : ℂ) * I))‖ = 1 + (p : ℝ)⁻¹ := by
        simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, neg_zero,
          Complex.exp_zero, mul_one]
        rw [show (1 : ℂ) - (-1 : ℂ) * ((p : ℝ)⁻¹ : ℂ) = (((1 + (p : ℝ)⁻¹ : ℝ) : ℂ)) by
              push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [hnorm] at h0
      simp only [Real.cos_zero, mul_zero, mul_one, neg_div, one_div] at h0 ⊢
      linarith
  -- Cancel the k = 1 terms
  rw [mul_add, hk1, hcp_eq]
  have hcancel :
      -(|Real.sin y| / ((p : ℝ) * y)) - sincPhaseKernel v y / (p : ℝ) +
        (if isPlus then (1 : ℝ) else -1) *
          (∑' k : ℕ, alignedPhase isPlus a p ^ (k + 2) * Real.cos (((k + 2 : ℕ) : ℝ) * θ) /
            (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))) -
      (-(|Real.sin y| / ((p : ℝ) * y)) - sincPhaseKernel v y / (p : ℝ) +
        (if isPlus then (1 : ℝ) else -1) *
          (∑' k : ℕ, (if isPlus then (-1 : ℝ) else 1) ^ (k + 2) /
            (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2)))) =
      (if isPlus then (1 : ℝ) else -1) *
        ((∑' k : ℕ, alignedPhase isPlus a p ^ (k + 2) * Real.cos (((k + 2 : ℕ) : ℝ) * θ) /
            (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))) -
         (∑' k : ℕ, (if isPlus then (-1 : ℝ) else 1) ^ (k + 2) /
            (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2)))) := by ring
  rw [hcancel, abs_mul, show |if isPlus then (1 : ℝ) else -1| = 1 by cases isPlus <;> norm_num,
    one_mul]
  have hmaj := tsum_higher_norm_le hp
  have hs1 : Summable (fun k : ℕ ↦ alignedPhase isPlus a p ^ (k + 2) *
      Real.cos (((k + 2 : ℕ) : ℝ) * θ) / (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))) :=
    Summable.of_norm_bounded hmaj.1 fun k ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_alignedPhase, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
  have hs2 : Summable (fun k : ℕ ↦ (if isPlus then (-1 : ℝ) else 1) ^ (k + 2) /
      (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))) :=
    Summable.of_norm_bounded hmaj.1 fun k ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_pow,
        show |if isPlus then (-1 : ℝ) else 1| = 1 by cases isPlus <;> norm_num, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))]
  by_cases hpX : (p : ℝ) ≤ Real.exp (1 / a)
  · simp only [hpX, ↓reduceIte]
    -- Case p ≤ exp(1/a): sinSign y = 1, so alignedPhase = if isPlus then -1 else 1
    have hy_le1 : y ≤ 1 := by
      have h1 := Real.log_le_log hp0 hpX
      rw [Real.log_exp] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 ha.le
      rwa [mul_one_div_cancel ha.ne'] at h2
    have hss : sinSign y = 1 :=
      sinSign_of_mem_Icc_zero_pi hy0.le (hy_le1.trans (by linarith [Real.two_le_pi]))
    have hα_eq : alignedPhase isPlus a p = if isPlus then (-1 : ℝ) else 1 := by
      rw [alignedPhase_def]; change (if isPlus then -sinSign y else sinSign y) = _; rw [hss]
    have hs1' : Summable (fun k : ℕ ↦ (if isPlus then (-1 : ℝ) else 1) ^ (k + 2) *
        Real.cos (((k + 2 : ℕ) : ℝ) * θ) / (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))) := by
      simpa only [← hα_eq] using hs1
    rw [hα_eq, ← hs1'.tsum_sub hs2]
    have hsub_eq : (fun k : ℕ ↦
        (if isPlus then (-1 : ℝ) else 1) ^ (k + 2) * Real.cos (((k + 2 : ℕ) : ℝ) * θ) /
          (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2)) -
        (if isPlus then (-1 : ℝ) else 1) ^ (k + 2) /
          (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))) =
        fun k : ℕ ↦ (if isPlus then (-1 : ℝ) else 1) ^ (k + 2) *
          (Real.cos (((k + 2 : ℕ) : ℝ) * θ) - 1) /
          (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2)) := by
      ext k; ring
    rw [hsub_eq]
    have hbd := tsum_higher_cos_diff_le hp (if isPlus then (-1 : ℝ) else 1) θ
      (by cases isPlus <;> norm_num)
    have hθ2 : θ ^ 2 ≤ a ^ 2 * Real.log (p : ℝ) ^ 2 := by
      dsimp only [θ, y]
      have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
      calc (v * (a * Real.log p)) ^ 2 = v ^ 2 * (a ^ 2 * Real.log (p : ℝ) ^ 2) := by ring
        _ ≤ 1 * (a ^ 2 * Real.log (p : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hv2 (by positivity)
        _ = a ^ 2 * Real.log (p : ℝ) ^ 2 := one_mul _
    calc _ ≤ 4 * θ ^ 2 / (p : ℝ) ^ 2 := hbd
      _ ≤ 4 * (a ^ 2 * Real.log (p : ℝ) ^ 2) / (p : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = 4 * a ^ 2 * (Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2) := by ring
  · simp only [hpX, ↓reduceIte]
    -- Case p > exp(1/a): triangle inequality against 1/p^2 + 1/p^2 = 2/p^2
    have hb1 : |∑' k : ℕ, alignedPhase isPlus a p ^ (k + 2) * Real.cos (((k + 2 : ℕ) : ℝ) * θ) /
        (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))| ≤ 1 / (p : ℝ) ^ 2 := by
      calc _ = ‖∑' k : ℕ, alignedPhase isPlus a p ^ (k + 2) * Real.cos (((k + 2 : ℕ) : ℝ) * θ) /
              (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' k : ℕ, ‖alignedPhase isPlus a p ^ (k + 2) * Real.cos (((k + 2 : ℕ) : ℝ) * θ) /
              (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))‖ := norm_tsum_le_tsum_norm hs1.norm
        _ ≤ ∑' k : ℕ, 1 / (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2)) :=
            hs1.norm.tsum_le_tsum (fun k ↦ by
              rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_alignedPhase, one_pow, one_mul,
                abs_of_pos (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))]
              exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)) hmaj.1
        _ ≤ 1 / (p : ℝ) ^ 2 := hmaj.2
    have hb2 : |∑' k : ℕ, (if isPlus then (-1 : ℝ) else 1) ^ (k + 2) /
        (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))| ≤ 1 / (p : ℝ) ^ 2 := by
      calc _ = ‖∑' k : ℕ, (if isPlus then (-1 : ℝ) else 1) ^ (k + 2) /
              (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' k : ℕ, ‖(if isPlus then (-1 : ℝ) else 1) ^ (k + 2) /
              (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))‖ := norm_tsum_le_tsum_norm hs2.norm
        _ ≤ ∑' k : ℕ, 1 / (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2)) :=
            hs2.norm.tsum_le_tsum (fun k ↦ by
              rw [Real.norm_eq_abs, abs_div, abs_pow,
                show |if isPlus then (-1 : ℝ) else 1| = 1 by cases isPlus <;> norm_num, one_pow,
                abs_of_pos (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2))])
                hmaj.1
        _ ≤ 1 / (p : ℝ) ^ 2 := hmaj.2
    have htri := abs_sub
      (∑' k : ℕ, alignedPhase isPlus a p ^ (k + 2) * Real.cos (((k + 2 : ℕ) : ℝ) * θ) /
        (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2)))
      (∑' k : ℕ, (if isPlus then (-1 : ℝ) else 1) ^ (k + 2) /
        (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ (k + 2)))
    have h2p : 2 / (p : ℝ) ^ 2 = 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 2 := by ring
    linarith

/-! ### 3. Dominated Convergence Upper Bound for $F_X^\pm(v)$ -/

private lemma integral_sincPhaseKernel_head_le {a : ℝ} (ha : 0 < a) (ha_half : a ≤ 1 / 2)
    {v : ℝ} (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    |∫ y in (0 : ℝ)..(a * Real.log 2), sincPhaseKernel v y / y| ≤
      (Real.log 2 ^ 2 / 3) * a ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha2_pos : 0 < a * Real.log 2 := mul_pos ha hlog2
  have ha2_le_pi : a * Real.log 2 ≤ Real.pi := by
    have := Real.log_two_lt_d9; nlinarith [Real.two_le_pi]
  have hi := intervalIntegrable_sincPhaseKernel_div (abs_le.mpr hv) le_rfl ha2_pos.le
  calc |∫ y in (0 : ℝ)..(a * Real.log 2), sincPhaseKernel v y / y|
      ≤ ∫ y in (0 : ℝ)..(a * Real.log 2), |sincPhaseKernel v y / y| :=
        intervalIntegral.abs_integral_le_integral_abs ha2_pos.le
    _ ≤ ∫ y in (0 : ℝ)..(a * Real.log 2), (2 / 3 : ℝ) * y := by
        refine intervalIntegral.integral_mono_ae_restrict ha2_pos.le hi.abs
          ((continuous_const.mul continuous_id).intervalIntegrable _ _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with y hy hy0'
        have hy0 : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm (by simpa using hy0'))
        have hy_pi : y ≤ Real.pi := hy.2.trans ha2_le_pi
        rw [abs_div, abs_of_pos hy0, sincPhaseKernel_def,
          sinSign_of_mem_Icc_zero_pi hy0.le hy_pi, one_mul,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0.le hy_pi)]
        have h1 : |Real.cos (v * y) - 1| ≤ y ^ 2 / 2 := by
          rw [abs_sub_comm]
          have h := abs_one_sub_cos_le (v * y)
          have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
          nlinarith [sq_nonneg y]
        have h2 : |1 - Real.sin y / y| ≤ y ^ 2 / 6 := by
          have hss := zero_le_sub_sin_le_cube hy0.le
          rw [abs_of_nonneg (by rw [sub_nonneg, div_le_one hy0]; linarith [hss.1]),
            (show 1 - Real.sin y / y = (y - Real.sin y) / y by field_simp [hy0.ne'])]
          calc (y - Real.sin y) / y ≤ (y ^ 3 / 6) / y :=
                div_le_div_of_nonneg_right hss.2 hy0.le
            _ = y ^ 2 / 6 := by field_simp [hy0.ne']
        have htri : |Real.cos (v * y) - Real.sin y / y| ≤ (2 / 3 : ℝ) * y ^ 2 := by
          have heq : Real.cos (v * y) - Real.sin y / y =
              (Real.cos (v * y) - 1) + (1 - Real.sin y / y) := by ring
          rw [heq]; linarith [abs_add_le (Real.cos (v * y) - 1) (1 - Real.sin y / y)]
        calc |Real.cos (v * y) - Real.sin y / y| / y ≤ ((2 / 3 : ℝ) * y ^ 2) / y :=
              div_le_div_of_nonneg_right htri hy0.le
          _ = (2 / 3 : ℝ) * y := by field_simp [hy0.ne']
    _ = (Real.log 2 ^ 2 / 3) * a ^ 2 := by
        have hd : ∀ y ∈ Set.uIcc (0 : ℝ) (a * Real.log 2),
            HasDerivAt (fun x : ℝ ↦ x ^ 2 / 3) ((2 / 3 : ℝ) * y) y := fun y _ ↦
          ((HasDerivAt.pow (hasDerivAt_id y) 2).div_const 3).congr_deriv (by simp; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
        ring

private lemma continuousOn_integral_sincPhaseKernel_div {R : ℝ} (hR_pos : 0 < R) :
    ContinuousOn (fun v : ℝ ↦ ∫ y in (0 : ℝ)..R, sincPhaseKernel v y / y) (Set.Icc (-1 : ℝ) 1) := by
  refine Metric.continuousOn_iff.mpr fun v hv ε hε ↦
    ⟨ε / R, div_pos hε hR_pos, fun w hw hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hi_w := intervalIntegrable_sincPhaseKernel_div (abs_le.mpr hw) le_rfl hR_pos.le
  have hi_v := intervalIntegrable_sincPhaseKernel_div (abs_le.mpr hv) le_rfl hR_pos.le
  rw [← intervalIntegral.integral_sub hi_w hi_v]
  calc |∫ y in (0 : ℝ)..R, (sincPhaseKernel w y / y - sincPhaseKernel v y / y)|
      ≤ ∫ y in (0 : ℝ)..R, |sincPhaseKernel w y / y - sincPhaseKernel v y / y| :=
        intervalIntegral.abs_integral_le_integral_abs hR_pos.le
    _ ≤ ∫ _ in (0 : ℝ)..R, |w - v| := by
        refine intervalIntegral.integral_mono_ae_restrict hR_pos.le (hi_w.sub hi_v).abs
          intervalIntegrable_const ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with y hy hy0'
        have hy0 : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm (by simpa using hy0'))
        rw [← sub_div, abs_div, abs_of_pos hy0, sincPhaseKernel_def, sincPhaseKernel_def,
          show sinSign y * Real.cos (w * y) - |Real.sin y| / y -
              (sinSign y * Real.cos (v * y) - |Real.sin y| / y) =
              sinSign y * (Real.cos (w * y) - Real.cos (v * y)) by ring,
          abs_mul, abs_sinSign, one_mul]
        have hlip : |Real.cos (w * y) - Real.cos (v * y)| ≤ |w - v| * y := by
          have h := Real.lipschitzWith_cos.dist_le_mul (w * y) (v * y)
          simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
          rw [show w * y - v * y = (w - v) * y by ring, abs_mul, abs_of_pos hy0] at h
          exact h
        exact (div_le_iff₀ hy0).mpr hlip
    _ = R * |w - v| := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    _ < R * (ε / R) := mul_lt_mul_of_pos_left hdist hR_pos
    _ = ε := mul_div_cancel₀ ε hR_pos.ne'

private lemma tendsto_tsum_prime_tail_zero {f : ℕ → ℝ} (hf_nn : ∀ p, 0 ≤ f p)
    (hf_sum : Summable (fun p : ℕ ↦ if p.Prime then f p else 0)) {Xn : ℕ → ℝ}
    (hXn_nn : ∀ n, 0 ≤ Xn n) (hXn_top : Tendsto Xn atTop atTop) :
    Tendsto (fun n : ℕ ↦ ∑' p : ℕ, if p.Prime ∧ Xn n < (p : ℝ) then f p else 0) atTop (𝓝 0) := by
  have hsub : Tendsto (fun N : ℕ ↦
      (∑' p : ℕ, if p.Prime then f p else 0) -
      ∑ p ∈ Finset.range N, if p.Prime then f p else 0) atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds (x := ∑' p : ℕ, if p.Prime then f p else 0)).sub
        hf_sum.hasSum.tendsto_sum_nat
  refine squeeze_zero (fun n ↦ tsum_nonneg fun p ↦ by split_ifs <;> [exact hf_nn p; exact le_rfl])
    (fun n ↦ ?_) (hsub.comp (tendsto_nat_floor_atTop.comp hXn_top))
  have heq : (∑' p : ℕ, if p.Prime then f p else 0) -
      (∑ p ∈ Finset.range ⌊Xn n⌋₊, if p.Prime then f p else 0) =
      ∑' p : ℕ, if ⌊Xn n⌋₊ ≤ p ∧ p.Prime then f p else 0 := by
    have h := hf_sum.sum_add_tsum_compl (s := Finset.range ⌊Xn n⌋₊)
    have hc : (∑' p : ↥(Finset.range ⌊Xn n⌋₊ : Set ℕ)ᶜ,
        if (p : ℕ).Prime then f (p : ℕ) else 0) =
        ∑' p : ℕ, if ⌊Xn n⌋₊ ≤ p ∧ p.Prime then f p else 0 := by
      symm
      rw [← tsum_subtype_eq_of_support_subset (s := (Finset.range ⌊Xn n⌋₊ : Set ℕ)ᶜ)
        (f := fun p : ℕ ↦ if ⌊Xn n⌋₊ ≤ p ∧ p.Prime then f p else 0) (fun p hp ↦ by
          by_contra hmem
          have hlt : p < ⌊Xn n⌋₊ := Finset.mem_range.mp (by simpa using hmem)
          exact hp (ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hlt h.1).elim))]
      refine tsum_congr fun ⟨p, hp⟩ ↦ ?_
      have hge : ⌊Xn n⌋₊ ≤ p := not_lt.mp (by simpa [Finset.mem_range] using hp)
      by_cases hpr : p.Prime
      · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hge, hpr⟩).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hpr).elim]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hpr h.2).elim,
          ite_eq_right_iff.mpr fun h ↦ (hpr h).elim]
    linarith
  dsimp only [Function.comp_apply]
  rw [heq]
  have hs_big : Summable (fun p : ℕ ↦ if ⌊Xn n⌋₊ ≤ p ∧ p.Prime then f p else 0) :=
    hf_sum.of_nonneg_of_le (fun p ↦ by split_ifs <;> [exact hf_nn p; exact le_rfl]) fun p ↦ by
      split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 h1.2).elim
      · exact hf_nn p
      · exact le_rfl
  have hs_sm : Summable (fun p : ℕ ↦ if p.Prime ∧ Xn n < (p : ℝ) then f p else 0) :=
    hf_sum.of_nonneg_of_le (fun p ↦ by split_ifs <;> [exact hf_nn p; exact le_rfl]) fun p ↦ by
      split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 h1.1).elim
      · exact hf_nn p
      · exact le_rfl
  exact hs_sm.tsum_le_tsum (fun p ↦ by
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      exact h2 ⟨(Nat.floor_lt (hXn_nn n)).mpr h1.2 |>.le, h1.1⟩
    · exact hf_nn p
    · exact le_rfl) hs_big

/-- **Aligned finite Euler product upper bound**: there exists an absolute constant
$C_{\mathrm{up}} > 0$ such that for all $\delta \in (0, 1]$, $\varepsilon > 0$, and
$X_0 \in \mathbb{R}$, there exists a cutoff $X \ge \max(X_0, e^{2/\delta})$ with
$$\frac{\delta}{2}\int_{-1}^{1} F_X^+(v)\,dv \le \frac{e^{-\gamma}\pi^2}{24}\,\delta^2
  + C_{\mathrm{up}}\,\delta^4 + \varepsilon,
\qquad
\frac{\delta}{2}\int_{-1}^{1} F_X^-(v)\,dv \le \frac{e^{-\gamma}}{4}\,\delta^2
  + C_{\mathrm{up}}\,\delta^4 + \varepsilon.$$ -/
theorem exists_alignedEulerProd_upper_bound :
    ∃ C_up : ℝ, 0 < C_up ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∀ X₀ : ℝ,
      ∃ X : ℝ, max X₀ (Real.exp (2 / δ)) ≤ X ∧
        (δ / 2) * (∫ v in (-1 : ℝ)..1, alignedEulerProd true (δ / 2) X v) ≤
          shortIntervalDirectConst * δ ^ 2 + C_up * δ ^ 4 + ε ∧
        (δ / 2) * (∫ v in (-1 : ℝ)..1, alignedEulerProd false (δ / 2) X v) ≤
          shortIntervalRecipConst * δ ^ 2 + C_up * δ ^ 4 + ε := by
  obtain ⟨C_SM, hC_SM, hSM⟩ := exists_abs_tsum_prime_abs_sinc_add_defect_sub_le
  obtain ⟨C_D, hC_D, hD_abel⟩ := exists_abs_sum_sincPhaseKernel_sub_integral_le
  obtain ⟨C₀, hC₀, hK_bd⟩ := exists_abs_integral_sincPhaseKernel_le
  have hsum_logsq : Summable (fun p : ℕ ↦
      if p.Prime then Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2 else 0) := by
    have h32 : Summable (fun n : ℕ ↦ 16 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 16
    refine h32.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity) fun p ↦ ?_
    split_ifs with hp
    · have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
      have hlog_le : Real.log (p : ℝ) ≤ 4 * (p : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : Real.log ((p : ℝ) ^ (1 / 4 : ℝ)) ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
          (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp0 _)).trans (by linarith)
        rw [Real.log_rpow hp0] at h1; linarith
      have hsq : Real.log (p : ℝ) ^ 2 ≤ 16 * (p : ℝ) ^ (1 / 2 : ℝ) := by
        calc Real.log (p : ℝ) ^ 2 ≤ (4 * (p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) hlog_le 2
          _ = 16 * ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by ring
          _ = 16 * (p : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
      calc Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2
          ≤ (16 * (p : ℝ) ^ (1 / 2 : ℝ)) / (p : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hsq (sq_nonneg _)
        _ = 16 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← Real.rpow_natCast (p : ℝ) 2, div_eq_mul_inv, mul_assoc,
              ← Real.rpow_neg hp0.le, ← Real.rpow_add hp0, ← Real.rpow_neg hp0.le]
            norm_num
    · positivity
  set S_logsq : ℝ := ∑' p : ℕ, if p.Prime then Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2 else 0
  have hS_logsq_nn : 0 ≤ S_logsq := tsum_nonneg fun p ↦ by split_ifs <;> positivity
  -- Summability of the prime-log defect term for isPlus = true
  have hsum_plus : Summable (fun p : ℕ ↦
      if p.Prime then -Real.log (1 + (p : ℝ)⁻¹) + (p : ℝ)⁻¹ else 0) := by
    refine EulerProduct.summable_prime_one_div_sq.of_nonneg_of_le (fun p ↦ by
      split_ifs with hp
      · have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (p : ℝ)⁻¹ by positivity)]
      · exact le_rfl) fun p ↦ by
      split_ifs with hp
      · have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
        set r : ℝ := (p : ℝ)⁻¹
        have h1 : r / (1 + r) ≤ Real.log (1 + r) := by
          have := Real.log_le_sub_one_of_pos (show 0 < (1 + r)⁻¹ by positivity)
          rw [Real.log_inv] at this
          have heq : 1 - (1 + r)⁻¹ = r / (1 + r) := by
            field_simp [(by positivity : 1 + r ≠ 0)]; ring
          linarith
        have h2 : r - r / (1 + r) ≤ r ^ 2 := by
          rw [show r - r / (1 + r) = r ^ 2 / (1 + r) by
            field_simp [(by positivity : 1 + r ≠ 0)]; ring]
          have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
          exact div_le_self (sq_nonneg r) (by linarith)
        rw [inv_pow] at h2; rw [one_div]; dsimp only [r] at h1 h2; linarith
      · exact le_rfl
  have hsum_sq_log : Summable (fun p : ℕ ↦
      if p.Prime then -Real.log (1 - (p : ℝ) ^ (-2 : ℤ)) else 0) := by
    have h2sq : Summable (fun p : ℕ ↦ if p.Prime then 2 / (p : ℝ) ^ 2 else 0) :=
      (EulerProduct.summable_prime_one_div_sq.mul_left 2).congr fun p ↦ by split_ifs <;> ring
    refine h2sq.of_nonneg_of_le (fun p ↦ by
      split_ifs with hp
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
        have hp2_ge4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
        have hinv_le : ((p : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hinv_pos : 0 < ((p : ℝ) ^ 2)⁻¹ := by positivity
        rw [zpow_neg, show (p : ℝ) ^ (2 : ℤ) = (p : ℝ) ^ 2 from zpow_ofNat (p : ℝ) 2]
        exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
      · exact le_rfl) fun p ↦ by
      split_ifs with hp
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
        have hp2_ge4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
        have hx : (p : ℝ) ^ (-2 : ℤ) ≤ 1 / 2 := by
          rw [zpow_neg, show (p : ℝ) ^ (2 : ℤ) = (p : ℝ) ^ 2 from zpow_ofNat (p : ℝ) 2,
            inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hp0) zero_lt_two]
          linarith
        have hbd : -Real.log (1 - (p : ℝ) ^ (-2 : ℤ)) ≤
            (p : ℝ) ^ (-2 : ℤ) / (1 - (p : ℝ) ^ (-2 : ℤ)) := by
          have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 - (p : ℝ) ^ (-2 : ℤ))⁻¹ by
            rw [inv_pos]; linarith)
          rw [Real.log_inv] at h1
          have hden_nz : 1 - (p : ℝ) ^ (-2 : ℤ) ≠ 0 := by linarith
          have heq : (1 - (p : ℝ) ^ (-2 : ℤ))⁻¹ - 1 =
              (p : ℝ) ^ (-2 : ℤ) / (1 - (p : ℝ) ^ (-2 : ℤ)) := by
            set x : ℝ := (p : ℝ) ^ (-2 : ℤ)
            field_simp [hden_nz]; ring
          linarith
        have hden : (1 / 2 : ℝ) ≤ 1 - (p : ℝ) ^ (-2 : ℤ) := by linarith
        calc -Real.log (1 - (p : ℝ) ^ (-2 : ℤ))
            ≤ (p : ℝ) ^ (-2 : ℤ) / (1 - (p : ℝ) ^ (-2 : ℤ)) := hbd
          _ ≤ (p : ℝ) ^ (-2 : ℤ) / (1 / 2) :=
              div_le_div_of_nonneg_left (by rw [zpow_neg, zpow_two]; positivity) (by norm_num) hden
          _ = 2 / (p : ℝ) ^ 2 := by rw [zpow_neg, zpow_two]; ring
      · exact le_rfl
  have hplus_eq_zeta2 : (∑' p : ℕ, if p.Prime then -Real.log (1 + (p : ℝ)⁻¹) + (p : ℝ)⁻¹ else 0) +
      (∑' p : ℕ, EulerProduct.primeLogDefect p) =
      ∑' p : ℕ, if p.Prime then -Real.log (1 - (p : ℝ) ^ (-2 : ℤ)) else 0 := by
    rw [← hsum_plus.tsum_add EulerProduct.summable_primeLogDefect]
    refine tsum_congr fun p ↦ ?_
    by_cases hp : p.Prime
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim, ite_eq_left_iff.mpr fun h ↦ (h hp).elim,
        EulerProduct.primeLogDefect_apply_of_prime hp, one_div]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
      have h1 : 0 < 1 + (p : ℝ)⁻¹ := by positivity
      have h2 : 0 < 1 - (p : ℝ)⁻¹ := by
        have : (p : ℝ)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
        linarith
      have hmul : (1 + (p : ℝ)⁻¹) * (1 - (p : ℝ)⁻¹) = 1 - (p : ℝ) ^ (-2 : ℤ) := by
        rw [zpow_neg, zpow_two]; ring
      rw [show -Real.log (1 + (p : ℝ)⁻¹) + (p : ℝ)⁻¹ + (-Real.log (1 - (p : ℝ)⁻¹) - (p : ℝ)⁻¹) =
          -(Real.log (1 + (p : ℝ)⁻¹) + Real.log (1 - (p : ℝ)⁻¹)) by ring,
        ← Real.log_mul h1.ne' h2.ne', hmul]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hp h).elim, ite_eq_right_iff.mpr fun h ↦ (hp h).elim,
        EulerProduct.primeLogDefect_apply_of_not_prime hp, add_zero]
  set K_e : ℝ := C_SM + C_D + 4 * S_logsq + 16 + Real.log 2 ^ 2 / 3
  have hK_e_pos : 0 < K_e := by positivity
  set M_const : ℝ := max shortIntervalDirectConst shortIntervalRecipConst
  have hM_const_pos : 0 < M_const := lt_of_lt_of_le shortIntervalDirectConst_pos (le_max_left _ _)
  set C_up : ℝ := M_const * K_e * Real.exp (K_e / 4) / 4
  refine ⟨C_up, by positivity, fun δ hδ hδ1 ε hε X₀ ↦ ?_⟩
  set a : ℝ := δ / 2
  have ha : 0 < a := half_pos hδ
  have ha_half : a ≤ 1 / 2 := by dsimp only [a]; linarith
  have h2δ : 2 / δ = 1 / a := by dsimp only [a]; field_simp [hδ.ne']
  -- Define tail error T(X) → 0 as X → ∞
  let tailErr : ℝ → ℝ := fun X ↦
    (∑' p : ℕ, if p.Prime ∧ X < (p : ℝ) then
        |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0) +
    (∑' p : ℕ, if p.Prime ∧ X < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0)
  have htailErr_nonneg : ∀ X : ℝ, 0 ≤ tailErr X := fun X ↦
    add_nonneg (tsum_nonneg fun p ↦ by split_ifs <;> positivity)
      (tsum_nonneg fun p ↦ by split_ifs <;> positivity)
  have htailErr_anti : ∀ X₁ X₂ : ℝ, X₁ ≤ X₂ → tailErr X₂ ≤ tailErr X₁ := by
    intro X₁ X₂ hle
    dsimp only [tailErr]
    have hs1 : Summable (fun p : ℕ ↦ if p.Prime ∧ X₁ < (p : ℝ) then
        |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0) :=
      (summable_prime_abs_sinc ha).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        fun p ↦ by
          split_ifs with h1 h2 <;> [exact le_rfl; exact (h2 h1.1).elim; positivity; exact le_rfl]
    have hs1' : Summable (fun p : ℕ ↦ if p.Prime ∧ X₂ < (p : ℝ) then
        |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0) :=
      hs1.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun p ↦ by
        split_ifs with h1 h2 <;> [exact le_rfl; exact (h2 ⟨h1.1, hle.trans_lt h1.2⟩).elim;
          positivity; exact le_rfl]
    have hs2 : Summable (fun p : ℕ ↦ if p.Prime ∧ X₁ < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) :=
      EulerProduct.summable_prime_one_div_sq.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        fun p ↦ by
          split_ifs with h1 h2 <;> [exact le_rfl; exact (h2 h1.1).elim; positivity; exact le_rfl]
    have hs2' : Summable (fun p : ℕ ↦ if p.Prime ∧ X₂ < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) :=
      hs2.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun p ↦ by
        split_ifs with h1 h2 <;> [exact le_rfl; exact (h2 ⟨h1.1, hle.trans_lt h1.2⟩).elim;
          positivity; exact le_rfl]
    exact add_le_add
      (hs1'.tsum_le_tsum (fun p ↦ by
        split_ifs with h1 h2 <;> [exact le_rfl; exact (h2 ⟨h1.1, hle.trans_lt h1.2⟩).elim;
          positivity; exact le_rfl]) hs1)
      (hs2'.tsum_le_tsum (fun p ↦ by
        split_ifs with h1 h2 <;> [exact le_rfl; exact (h2 ⟨h1.1, hle.trans_lt h1.2⟩).elim;
          positivity; exact le_rfl]) hs2)
  -- Pointwise upper bound on alignedEulerProd isPlus a X v for X ≥ exp(1/a), v ∈ [-1, 1]
  have hpointwise : ∀ isPlus : Bool, ∀ X : ℝ, Real.exp (1 / a) ≤ X →
      ∀ v ∈ Set.Icc (-1 : ℝ) 1,
        alignedEulerProd isPlus a X v ≤
          ((if isPlus then shortIntervalDirectConst else shortIntervalRecipConst) * δ) *
            Real.exp (K_e * a ^ 2) *
            Real.exp (tailErr X - ∫ y in (0 : ℝ)..(a * Real.log X), sincPhaseKernel v y / y) := by
    intro isPlus X hX v hv
    have hX_ge2 : (2 : ℝ) ≤ X := by
      have h2a : (2 : ℝ) ≤ 1 / a := (le_div_iff₀ ha).mpr (by linarith)
      exact (by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans
        ((Real.exp_le_exp.mpr h2a).trans hX)
    have hM_pos :
        0 < (if isPlus then shortIntervalDirectConst else shortIntervalRecipConst) * δ := by
      cases isPlus
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact mul_pos shortIntervalRecipConst_pos hδ
      · simp only [↓reduceIte]
        exact mul_pos shortIntervalDirectConst_pos hδ
    rw [← Real.exp_log (alignedEulerProd_pos isPlus a X v),
      ← Real.exp_log hM_pos, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlog_prod : Real.log (alignedEulerProd isPlus a X v) =
        ∑ p ∈ Nat.primesLE ⌊X⌋₊,
          (if isPlus then (1 : ℝ) else -1) *
            (-Real.log ‖(1 : ℂ) - (alignedPhase isPlus a p : ℂ) * ((p : ℝ)⁻¹ : ℂ) *
              Complex.exp (-(((v * a * Real.log p : ℝ) : ℂ) * I))‖) := by
      rw [alignedEulerProd_def, Real.log_prod (fun p hp ↦ by
        have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
        cases isPlus
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (factor_norm_pos (abs_alignedPhase false a p) hpr _).ne'
        · simp only [↓reduceIte]
          exact inv_ne_zero (factor_norm_pos (abs_alignedPhase true a p) hpr _).ne')]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      cases isPlus <;> simp [Real.log_inv]
    rw [hlog_prod]
    let cp : ℕ → ℝ := fun p ↦ if p.Prime then
      if isPlus then -Real.log (1 + (p : ℝ)⁻¹) + (p : ℝ)⁻¹
      else -EulerProduct.primeLogDefect p else 0
    -- Step A: Sum aligned_prime_log_err over p ∈ primesLE X
    have hsum_err : (∑ p ∈ Nat.primesLE ⌊X⌋₊,
        (if isPlus then (1 : ℝ) else -1) *
          (-Real.log ‖(1 : ℂ) - (alignedPhase isPlus a p : ℂ) * ((p : ℝ)⁻¹ : ℂ) *
            Complex.exp (-(((v * a * Real.log p : ℝ) : ℂ) * I))‖)) ≤
        -(∑ p ∈ Nat.primesLE ⌊X⌋₊,
            |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p))) -
        (∑ p ∈ Nat.primesLE ⌊X⌋₊, sincPhaseKernel v (a * Real.log p) / (p : ℝ)) +
        (∑ p ∈ Nat.primesLE ⌊X⌋₊, cp p) + (4 * S_logsq + 16) * a ^ 2 := by
      have h1 : ∀ p ∈ Nat.primesLE ⌊X⌋₊,
          (if isPlus then (1 : ℝ) else -1) *
            (-Real.log ‖(1 : ℂ) - (alignedPhase isPlus a p : ℂ) * ((p : ℝ)⁻¹ : ℂ) *
              Complex.exp (-(((v * a * Real.log p : ℝ) : ℂ) * I))‖) ≤
          -(|Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p))) -
            sincPhaseKernel v (a * Real.log p) / (p : ℝ) + cp p +
            (if (p : ℝ) ≤ Real.exp (1 / a) then
              4 * a ^ 2 * (Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2)
            else 2 / (p : ℝ) ^ 2) := fun p hp ↦ by
        have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
        have h := (abs_le.mp (aligned_prime_log_err isPlus ha hv hpr)).2
        dsimp only [cp]
        rw [ite_eq_left_iff.mpr fun h' ↦ (h' hpr).elim]
        linarith
      have h2 := Finset.sum_le_sum h1
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at h2
      have herr_bd : (∑ p ∈ Nat.primesLE ⌊X⌋₊,
          if (p : ℝ) ≤ Real.exp (1 / a) then
            4 * a ^ 2 * (Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2)
          else 2 / (p : ℝ) ^ 2) ≤ (4 * S_logsq + 16) * a ^ 2 := by
        calc _ ≤ (∑ p ∈ Nat.primesLE ⌊X⌋₊,
                if p.Prime then 4 * a ^ 2 * (Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2) else 0) +
              (∑ p ∈ Nat.primesLE ⌊X⌋₊,
                if p.Prime ∧ Real.exp (1 / a) < (p : ℝ) then 2 / (p : ℝ) ^ 2 else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
              by_cases h1 : (p : ℝ) ≤ Real.exp (1 / a)
              · simp only [hpr, h1, not_lt.mpr h1, and_false, ↓reduceIte, add_zero, le_rfl]
              · simp only [hpr, h1, not_le.mp h1, and_self, ↓reduceIte]
                have hnn : (0 : ℝ) ≤ 4 * a ^ 2 * (Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2) := by
                  positivity
                linarith
          _ ≤ (∑' p : ℕ, if p.Prime then 4 * a ^ 2 * (Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2) else 0) +
              (∑' p : ℕ, if p.Prime ∧ Real.exp (1 / a) < (p : ℝ) then 2 / (p : ℝ) ^ 2 else 0) := by
              apply add_le_add
              · exact ((hsum_logsq.mul_left (4 * a ^ 2)).congr fun p ↦ by
                    split_ifs <;> ring).sum_le_tsum _ fun p _ ↦ by split_ifs <;> positivity
              · have hst : Summable (fun p : ℕ ↦
                    if p.Prime ∧ Real.exp (1 / a) < (p : ℝ) then 2 / (p : ℝ) ^ 2 else 0) :=
                  (EulerProduct.summable_prime_one_div_sq.mul_left 2).of_nonneg_of_le
                    (fun _ ↦ by split_ifs <;> positivity) fun p ↦ by
                      by_cases h1 : p.Prime ∧ Real.exp (1 / a) < (p : ℝ)
                      · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h1).elim,
                          ite_eq_left_iff.mpr fun hc ↦ (hc h1.1).elim, mul_one_div]
                      · rw [ite_eq_right_iff.mpr fun hc ↦ (h1 hc).elim]
                        split_ifs <;> positivity
                exact hst.sum_le_tsum _ fun p _ ↦ by split_ifs <;> positivity
          _ ≤ 4 * S_logsq * a ^ 2 + 16 * a ^ 2 := by
              apply add_le_add
              · have heq : (∑' p : ℕ,
                    if p.Prime then 4 * a ^ 2 * (Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ 2) else 0) =
                    4 * a ^ 2 * S_logsq := by
                  rw [← tsum_mul_left]; refine tsum_congr fun p ↦ by split_ifs <;> ring
                rw [heq]; linarith
              · exact prime_tail_inv_sq_le ha ha_half
          _ = (4 * S_logsq + 16) * a ^ 2 := by ring
      linarith
    -- Step B: Replace finite prime sums by full tsums plus tailErr X
    have hsplit_sinc : (∑' p : ℕ, if p.Prime then
            |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0) =
        (∑ p ∈ Nat.primesLE ⌊X⌋₊, |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p))) +
        (∑' p : ℕ, if p.Prime ∧ X < (p : ℝ) then
            |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0) := by
      have hs := summable_prime_abs_sinc ha
      rw [← hs.sum_add_tsum_compl (s := Nat.primesLE ⌊X⌋₊)]
      congr 1
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.prime_of_mem_primesLE hp)).elim]
      · rw [← tsum_subtype_eq_of_support_subset
          (f := fun p : ℕ ↦ if p.Prime ∧ X < (p : ℝ) then
            |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0)
          (s := (Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ) (fun p hp ↦ by
          by_contra hmem
          have hmem' : p ∈ Nat.primesLE ⌊X⌋₊ := by simpa using hmem
          have hle : (p : ℝ) ≤ X :=
            (Nat.le_floor_iff (zero_le_two.trans hX_ge2)).mp (Nat.le_of_mem_primesLE hmem')
          have : (if p.Prime ∧ X < (p : ℝ) then
              |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hle h.2).elim
          exact hp this)]
        refine tsum_congr fun ⟨p, hp⟩ ↦ ?_
        have hnot : ¬ (p ≤ ⌊X⌋₊ ∧ p.Prime) := by simpa [Nat.mem_primesLE] using hp
        by_cases hpr : p.Prime
        · have hgt : X < (p : ℝ) := lt_of_not_ge fun hle ↦
            hnot ⟨(Nat.le_floor_iff (zero_le_two.trans hX_ge2)).mpr hle, hpr⟩
          rw [ite_eq_left_iff.mpr fun h ↦ (h hpr).elim,
            ite_eq_left_iff.mpr fun h ↦ (h ⟨hpr, hgt⟩).elim]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hpr h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hpr h.1).elim]
    have hsum_cp : Summable cp := by
      cases isPlus
      · exact (EulerProduct.summable_primeLogDefect.neg).congr fun p ↦ by
          dsimp only [cp]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hp : p.Prime
          · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hp).elim]
          · rw [ite_eq_right_iff.mpr fun hc ↦ (hp hc).elim,
              EulerProduct.primeLogDefect_apply_of_not_prime hp, neg_zero]
      · exact hsum_plus.congr fun p ↦ by
          dsimp only [cp]; simp only [↓reduceIte]
    have hcp_bd : ∀ p : ℕ, |cp p| ≤ if p.Prime then 1 / (p : ℝ) ^ 2 else 0 := by
      intro p; dsimp only [cp]
      by_cases hp : p.Prime
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim, ite_eq_left_iff.mpr fun h ↦ (h hp).elim]
        cases isPlus
        · simp only [Bool.false_eq_true, ↓reduceIte, abs_neg]
          have hnn : 0 ≤ EulerProduct.primeLogDefect p := EulerProduct.primeLogDefect_nonneg p
          rw [abs_of_nonneg hnn, EulerProduct.primeLogDefect_apply_of_prime hp]
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
          have hp0 : (0 : ℝ) < p := zero_lt_two.trans_le hp2
          set r : ℝ := 1 / (p : ℝ)
          have hr_le : r ≤ 1 / 2 := by
            dsimp only [r]; exact one_div_le_one_div_of_le zero_lt_two hp2
          have h3 : -Real.log (1 - r) - r ≤ r ^ 2 := by
            by_cases hp3 : p = 2
            · subst hp3
              have hr2 : r = 1 / 2 := by norm_num [r]
              have h12 : -Real.log (1 - 1 / 2 : ℝ) = Real.log 2 := by
                rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
              rw [hr2, h12]; linarith [Real.log_two_lt_d9]
            · have hp3' : (3 : ℝ) ≤ p := by
                exact_mod_cast lt_of_le_of_ne hp.two_le (Ne.symm hp3)
              have hr3 : r ≤ 1 / 3 := by
                dsimp only [r]; exact one_div_le_one_div_of_le (by norm_num) hp3'
              have hsum_tail := (hasSum_nat_add_iff' 1).mpr
                (Real.hasSum_pow_div_log_of_abs_lt_one (x := r) (by
                  rw [abs_of_nonneg (by dsimp only [r]; positivity)]; linarith))
              have hsub : -Real.log (1 - r) - r =
                  ∑' n : ℕ, r ^ (n + 2) / ((n + 2 : ℕ) : ℝ) := by
                have hts := hsum_tail.tsum_eq
                simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one] at hts
                rw [← hts]; exact tsum_congr fun n ↦ by push_cast; ring_nf
              rw [hsub]
              have hgeom :
                  HasSum (fun n : ℕ ↦ (r ^ 2 / 2) * r ^ n) ((r ^ 2 / 2) * (1 - r)⁻¹) :=
                (hasSum_geometric_of_lt_one
                  (by dsimp only [r]; positivity) (by linarith)).mul_left _
              have hle_sum : (∑' n : ℕ, r ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) ≤
                  (r ^ 2 / 2) * (1 - r)⁻¹ := by
                rw [← hgeom.tsum_eq]
                refine (hsum_tail.summable.congr fun n ↦ by push_cast; ring_nf).tsum_le_tsum
                  (fun n ↦ ?_) hgeom.summable
                have h2le : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
                calc r ^ (n + 2) / ((n + 2 : ℕ) : ℝ)
                    ≤ r ^ (n + 2) / 2 :=
                      div_le_div_of_nonneg_left (by dsimp only [r]; positivity) zero_lt_two h2le
                  _ = (r ^ 2 / 2) * r ^ n := by rw [pow_add]; ring
              have hinv : (1 - r)⁻¹ ≤ 3 / 2 := by
                rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
              nlinarith [sq_nonneg r]
          dsimp only [r] at h3; rw [one_div_pow] at h3; exact h3
        · simp only [↓reduceIte]
          have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
          have hnn : 0 ≤ -Real.log (1 + (p : ℝ)⁻¹) + (p : ℝ)⁻¹ := by
            linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (p : ℝ)⁻¹ by positivity)]
          rw [abs_of_nonneg hnn]
          set r : ℝ := (p : ℝ)⁻¹
          have h1 : r / (1 + r) ≤ Real.log (1 + r) := by
            have := Real.log_le_sub_one_of_pos (show 0 < (1 + r)⁻¹ by positivity)
            rw [Real.log_inv] at this
            have heq : 1 - (1 + r)⁻¹ = r / (1 + r) := by
              field_simp [(by positivity : 1 + r ≠ 0)]; ring
            linarith
          have h2 : r - r / (1 + r) ≤ r ^ 2 := by
            have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
            rw [show r - r / (1 + r) = r ^ 2 / (1 + r) by
              field_simp [(by positivity : 1 + r ≠ 0)]; ring]
            exact div_le_self (sq_nonneg r) (by linarith)
          dsimp only [r] at h1 h2; rw [inv_pow] at h2; rw [one_div]; linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ (hp h).elim, ite_eq_right_iff.mpr fun h ↦ (hp h).elim,
          abs_zero]
    have hsplit_cp : (∑ p ∈ Nat.primesLE ⌊X⌋₊, cp p) ≤
        (∑' p : ℕ, cp p) + (∑' p : ℕ, if p.Prime ∧ X < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) := by
      have h1 := hsum_cp.sum_add_tsum_compl (s := Nat.primesLE ⌊X⌋₊)
      have htail_le : |∑' p : ↥(Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ, cp p| ≤
          ∑' p : ℕ, if p.Prime ∧ X < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0 := by
        have hs_sub : Summable (fun p : ↥(Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ ↦ cp p) :=
          hsum_cp.subtype _
        have hs_full : Summable (fun p : ℕ ↦
            if p.Prime ∧ X < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) :=
          EulerProduct.summable_prime_one_div_sq.of_nonneg_of_le
            (fun _ ↦ by split_ifs <;> positivity) fun p ↦ by
              by_cases h1 : p.Prime ∧ X < (p : ℝ)
              · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h1).elim,
                  ite_eq_left_iff.mpr fun hc ↦ (hc h1.1).elim]
              · rw [ite_eq_right_iff.mpr fun hc ↦ (h1 hc).elim]
                split_ifs <;> positivity
        have hs_dom : Summable (fun p : ↥(Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ ↦
            if (p : ℕ).Prime ∧ X < ((p : ℕ) : ℝ) then 1 / ((p : ℕ) : ℝ) ^ 2 else 0) :=
          hs_full.subtype _
        calc |∑' p : ↥(Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ, cp p|
            = ‖∑' p : ↥(Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ, cp p‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∑' p : ↥(Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ, ‖cp p‖ := norm_tsum_le_tsum_norm hs_sub.norm
          _ ≤ ∑' p : ↥(Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ,
                if (p : ℕ).Prime ∧ X < ((p : ℕ) : ℝ) then 1 / ((p : ℕ) : ℝ) ^ 2 else 0 := by
              refine hs_sub.norm.tsum_le_tsum (fun ⟨p, hp⟩ ↦ ?_) hs_dom
              rw [Real.norm_eq_abs]
              have hnot : ¬ (p ≤ ⌊X⌋₊ ∧ p.Prime) := by simpa [Nat.mem_primesLE] using hp
              by_cases hpr : p.Prime
              · have hgt : X < (p : ℝ) := lt_of_not_ge fun hle ↦
                  hnot ⟨(Nat.le_floor_iff (zero_le_two.trans hX_ge2)).mpr hle, hpr⟩
                rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hpr, hgt⟩).elim]
                simpa [hpr] using hcp_bd p
              · rw [ite_eq_right_iff.mpr fun h ↦ (hpr h.1).elim]
                simpa [hpr] using hcp_bd p
          _ = ∑' p : ℕ, if p.Prime ∧ X < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0 := by
              exact tsum_subtype_eq_of_support_subset
                (f := fun p : ℕ ↦ if p.Prime ∧ X < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0)
                (s := (Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ) fun p hp ↦ by
                by_contra hmem
                have hle : (p : ℝ) ≤ X := (Nat.le_floor_iff (zero_le_two.trans hX_ge2)).mp
                  (Nat.le_of_mem_primesLE (by simpa using hmem))
                exact hp (ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hle h.2).elim)
      linarith [(abs_le.mp htail_le).1]
    -- Step C: Compare -(∑' |sinc|/p) + ∑' cp to log(M_± * δ) + C_SM * a^2
    have hmain_const : -(∑' p : ℕ, if p.Prime then
            |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0) +
        (∑' p : ℕ, cp p) ≤
        Real.log ((if isPlus then shortIntervalDirectConst else shortIntervalRecipConst) * δ) +
          C_SM * a ^ 2 := by
      have hSM_a := (abs_le.mp (hSM a ha ha_half)).1
      cases isPlus
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hcp_eq : (∑' p : ℕ, cp p) = -(∑' p : ℕ, EulerProduct.primeLogDefect p) := by
          rw [← tsum_neg]; refine tsum_congr fun p ↦ ?_
          dsimp only [cp]
          by_cases hp : p.Prime
          · simp [hp]
          · simp [hp]
        rw [hcp_eq, shortIntervalRecipConst_def]
        have hlog_eq : Real.log (Real.exp (-Real.eulerMascheroniConstant) / 4 * δ) =
            -(Real.eulerMascheroniConstant - Real.log (a / 2)) := by
          rw [show Real.exp (-Real.eulerMascheroniConstant) / 4 * δ =
              Real.exp (-Real.eulerMascheroniConstant) * (a / 2) by dsimp only [a]; ring,
            Real.log_mul (Real.exp_pos _).ne' (half_pos ha).ne', Real.log_exp]
          ring
        rw [hlog_eq]; linarith
      · simp only [↓reduceIte]
        have hcp_eq : (∑' p : ℕ, cp p) =
            (∑' p : ℕ, if p.Prime then -Real.log (1 - (p : ℝ) ^ (-2 : ℤ)) else 0) -
              (∑' p : ℕ, EulerProduct.primeLogDefect p) := by
          have : (∑' p : ℕ, cp p) =
              ∑' p : ℕ, if p.Prime then -Real.log (1 + (p : ℝ)⁻¹) + (p : ℝ)⁻¹ else 0 :=
            tsum_congr fun p ↦ by dsimp only [cp]; simp only [↓reduceIte]
          rw [this]; linarith [hplus_eq_zeta2]
        rw [hcp_eq, shortIntervalDirectConst_def]
        have hlog_z2 : (∑' p : ℕ, if p.Prime then -Real.log (1 - (p : ℝ) ^ (-2 : ℤ)) else 0) =
            Real.log (Real.pi ^ 2 / 6) := by
          rw [← Real.log_exp (∑' p : ℕ, if p.Prime then -Real.log (1 - (p : ℝ) ^ (-2 : ℤ)) else 0),
            tsum_prime_neg_log_one_sub_sq]
        have hlog_eq : Real.log (Real.exp (-Real.eulerMascheroniConstant) * Real.pi ^ 2 / 24 * δ) =
            -(Real.eulerMascheroniConstant - Real.log (a / 2)) + Real.log (Real.pi ^ 2 / 6) := by
          rw [show Real.exp (-Real.eulerMascheroniConstant) * Real.pi ^ 2 / 24 * δ =
              (Real.exp (-Real.eulerMascheroniConstant) * (a / 2)) * (Real.pi ^ 2 / 6) by
                dsimp only [a]; ring,
            Real.log_mul (mul_pos (Real.exp_pos _) (half_pos ha)).ne' (by positivity),
            Real.log_mul (Real.exp_pos _).ne' (half_pos ha).ne', Real.log_exp]
          ring
        rw [hlog_z2, hlog_eq]; linarith
    -- Step D: Compare -∑ φ_v(a log p)/p to -∫_0^{a log X} φ_v(y)/y + (C_D + log 2^2 / 3) a^2
    have hD_step : -(∑ p ∈ Nat.primesLE ⌊X⌋₊, sincPhaseKernel v (a * Real.log p) / (p : ℝ)) ≤
        -(∫ y in (0 : ℝ)..(a * Real.log X), sincPhaseKernel v y / y) +
          (C_D + Real.log 2 ^ 2 / 3) * a ^ 2 := by
      have hD := (abs_le.mp (hD_abel a ha ha_half v hv X hX)).1
      have hhead := (abs_le.mp (integral_sincPhaseKernel_head_le ha ha_half hv)).2
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have ha2_le_aX : a * Real.log 2 ≤ a * Real.log X :=
        mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two hX_ge2) ha.le
      have hsplit : (∫ y in (0 : ℝ)..(a * Real.log X), sincPhaseKernel v y / y) =
          (∫ y in (0 : ℝ)..(a * Real.log 2), sincPhaseKernel v y / y) +
          (∫ y in (a * Real.log 2)..(a * Real.log X), sincPhaseKernel v y / y) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_sincPhaseKernel_div (abs_le.mpr hv) le_rfl (mul_pos ha hlog2).le)
          (intervalIntegrable_sincPhaseKernel_div (abs_le.mpr hv) (mul_pos ha hlog2).le
            ha2_le_aX)).symm
      linarith
    dsimp only [K_e, tailErr]
    linarith
  -- Now take sequence X_n = max X₀ (exp(1/a)) + n and apply dominated convergence on [-1, 1]
  set X_base : ℝ := max X₀ (Real.exp (1 / a))
  have hX_base_ge : Real.exp (1 / a) ≤ X_base := le_max_right _ _
  let Xn : ℕ → ℝ := fun n ↦ X_base + (n : ℝ)
  have hXn_ge : ∀ n : ℕ, Real.exp (1 / a) ≤ Xn n := fun n ↦
    hX_base_ge.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hXn_ge_max : ∀ n : ℕ, max X₀ (Real.exp (2 / δ)) ≤ Xn n := fun n ↦ by
    rw [h2δ]; exact le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hXn_top : Tendsto Xn atTop atTop :=
    tendsto_atTop_add_const_left atTop X_base tendsto_natCast_atTop_atTop
  have htail_tendsto : Tendsto (fun n : ℕ ↦ tailErr (Xn n)) atTop (𝓝 0) := by
    have hXn_nn : ∀ n : ℕ, 0 ≤ Xn n := fun n ↦ (Real.exp_pos _).le.trans (hXn_ge n)
    have ht1 := tendsto_tsum_prime_tail_zero
      (f := fun p : ℕ ↦ |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)))
      (fun _ ↦ by positivity) (summable_prime_abs_sinc ha) hXn_nn hXn_top
    have ht2 := tendsto_tsum_prime_tail_zero
      (f := fun p : ℕ ↦ 1 / (p : ℝ) ^ 2)
      (fun _ ↦ by positivity) EulerProduct.summable_prime_one_div_sq hXn_nn hXn_top
    simpa [tailErr] using ht1.add ht2
  -- Dominated convergence for the dominating integrand exp(tailErr (Xn n) - ∫_0^{a log Xn n} φ_v/y)
  have hdom_tendsto : Tendsto (fun n : ℕ ↦
      ∫ v in (-1 : ℝ)..1,
        Real.exp (tailErr (Xn n) - ∫ y in (0 : ℝ)..(a * Real.log (Xn n)), sincPhaseKernel v y / y))
      atTop (𝓝 (2 : ℝ)) := by
    have haLog_top : Tendsto (fun n : ℕ ↦ a * Real.log (Xn n)) atTop atTop :=
      (Real.tendsto_log_atTop.comp hXn_top).const_mul_atTop ha
    have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun v : ℝ ↦
        Real.exp (tailErr (Xn n) - ∫ y in (0 : ℝ)..(a * Real.log (Xn n)), sincPhaseKernel v y / y))
        (volume.restrict (Set.uIoc (-1 : ℝ) 1)) := by
      intro n
      set R : ℝ := a * Real.log (Xn n)
      have hR_pos : 0 < R := by
        have h1 : 1 ≤ R := by
          have := Real.log_le_log (Real.exp_pos _) (hXn_ge n)
          rw [Real.log_exp] at this
          have := mul_le_mul_of_nonneg_left this ha.le
          rwa [mul_one_div_cancel ha.ne'] at this
        linarith
      have hcont_on := continuousOn_integral_sincPhaseKernel_div hR_pos
      have hcont_exp : ContinuousOn (fun v : ℝ ↦
          Real.exp (tailErr (Xn n) - ∫ y in (0 : ℝ)..R, sincPhaseKernel v y / y))
          (Set.Icc (-1 : ℝ) 1) :=
        Real.continuous_exp.comp_continuousOn (continuousOn_const.sub hcont_on)
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact (hcont_exp.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hdom_bd : ∀ n : ℕ, ∀ᵐ v ∂volume, v ∈ Set.uIoc (-1 : ℝ) 1 →
        ‖Real.exp (tailErr (Xn n) -
          ∫ y in (0 : ℝ)..(a * Real.log (Xn n)), sincPhaseKernel v y / y)‖ ≤
        Real.exp (tailErr X_base + C₀) := by
      intro n
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with v _ hv
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
      have hR_pos : 0 < a * Real.log (Xn n) := by
        have h1 : 1 ≤ a * Real.log (Xn n) := by
          have := Real.log_le_log (Real.exp_pos _) (hXn_ge n)
          rw [Real.log_exp] at this
          have := mul_le_mul_of_nonneg_left this ha.le
          rwa [mul_one_div_cancel ha.ne'] at this
        linarith
      have hK :=
        (abs_le.mp (hK_bd v (Set.Ioc_subset_Icc_self hv) (a * Real.log (Xn n)) hR_pos)).1
      have hT := htailErr_anti X_base (Xn n) (le_add_of_nonneg_right (Nat.cast_nonneg n))
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by linarith)
    have hpt : ∀ᵐ v ∂volume, v ∈ Set.uIoc (-1 : ℝ) 1 →
        Tendsto (fun n : ℕ ↦ Real.exp (tailErr (Xn n) -
            ∫ y in (0 : ℝ)..(a * Real.log (Xn n)), sincPhaseKernel v y / y))
          atTop (𝓝 (1 : ℝ)) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with v hv1 hv
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
      have hv_oo : v ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hv.1, lt_of_le_of_ne hv.2 (by simpa using hv1)⟩
      have hint_zero : Tendsto (fun n : ℕ ↦
          ∫ y in (0 : ℝ)..(a * Real.log (Xn n)), sincPhaseKernel v y / y) atTop (𝓝 0) :=
        (tendsto_integral_sincPhaseKernel_zero hv_oo).comp haLog_top
      have hexp := Real.continuous_exp.continuousAt.tendsto.comp (htail_tendsto.sub hint_zero)
      simpa [Function.comp_def, sub_zero, Real.exp_zero] using hexp
    have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ Real.exp (tailErr X_base + C₀))
      (Eventually.of_forall hmeas) (Eventually.of_forall hdom_bd) intervalIntegrable_const hpt
    have hconst : (∫ _ in (-1 : ℝ)..1, (1 : ℝ)) = 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
    rwa [hconst] at hlim
  -- Choose n large enough that both isPlus = true and isPlus = false meet the + ε tolerance
  have hfactor_bd : ∀ isPlus : Bool,
      (δ / 2) * (((if isPlus then shortIntervalDirectConst else shortIntervalRecipConst) * δ) *
          Real.exp (K_e * a ^ 2) * 2) ≤
        (if isPlus then shortIntervalDirectConst else shortIntervalRecipConst) * δ ^ 2 +
          C_up * δ ^ 4 := by
    intro isPlus
    have hM_le :
        (if isPlus then shortIntervalDirectConst else shortIntervalRecipConst) ≤ M_const := by
      cases isPlus
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_max_right _ _
      · simp only [↓reduceIte]; exact le_max_left _ _
    have hM_nn : 0 ≤ (if isPlus then shortIntervalDirectConst else shortIntervalRecipConst) := by
      cases isPlus
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact shortIntervalRecipConst_pos.le
      · simp only [↓reduceIte]; exact shortIntervalDirectConst_pos.le
    set x : ℝ := K_e * a ^ 2
    have hx_nn : 0 ≤ x := by positivity
    have hx_le : x ≤ K_e / 4 := by
      dsimp only [x]
      have ha2 : a ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    have hexp_sub : Real.exp x - 1 ≤ x * Real.exp (K_e / 4) := by
      have h1 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
      rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      calc Real.exp x - 1 ≤ x * Real.exp x := h2
        _ ≤ x * Real.exp (K_e / 4) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx_le) hx_nn
    have hmul_id : (δ / 2) *
        (((if isPlus then shortIntervalDirectConst else shortIntervalRecipConst) *
          δ) * Real.exp x * 2) =
        (if isPlus then shortIntervalDirectConst else shortIntervalRecipConst) * δ ^ 2 *
          Real.exp x := by ring
    rw [hmul_id]
    have h1 : (if isPlus then shortIntervalDirectConst else shortIntervalRecipConst) * δ ^ 2 *
          (Real.exp x - 1) ≤ C_up * δ ^ 4 := by
      calc (if isPlus then shortIntervalDirectConst else shortIntervalRecipConst) * δ ^ 2 *
            (Real.exp x - 1)
          ≤ M_const * δ ^ 2 * (x * Real.exp (K_e / 4)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hM_le (sq_nonneg δ)) hexp_sub
              (sub_nonneg.mpr (Real.one_le_exp hx_nn)) (by positivity)
        _ = C_up * δ ^ 4 := by dsimp only [C_up, x, a]; ring
    linarith
  -- Extract n from hdom_tendsto with tolerance ε / (M_const * δ^2 * exp(K_e / 4))
  set B_scale : ℝ := M_const * δ ^ 2 * Real.exp (K_e * a ^ 2)
  have hB_pos : 0 < B_scale := by positivity
  have hev := (Metric.tendsto_atTop.mp hdom_tendsto) (ε / B_scale) (div_pos hε hB_pos)
  obtain ⟨N, hN⟩ := hev
  have hbranch : ∀ isPlus : Bool,
      (δ / 2) * ∫ v in (-1 : ℝ)..1, alignedEulerProd isPlus a (Xn N) v ≤
        (if isPlus then shortIntervalDirectConst else shortIntervalRecipConst) * δ ^ 2 +
          C_up * δ ^ 4 + ε := by
    intro isPlus
    have hdist : ∫ v in (-1 : ℝ)..1,
        Real.exp (tailErr (Xn N) -
          ∫ y in (0 : ℝ)..(a * Real.log (Xn N)), sincPhaseKernel v y / y) ≤ 2 + ε / B_scale := by
      have h := hN N le_rfl
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).2]
    have hR_pos : 0 < a * Real.log (Xn N) := by
      have h1 : 1 ≤ a * Real.log (Xn N) := by
        have := Real.log_le_log (Real.exp_pos _) (hXn_ge N)
        rw [Real.log_exp] at this
        have := mul_le_mul_of_nonneg_left this ha.le
        rwa [mul_one_div_cancel ha.ne'] at this
      linarith
    have hmeas_int : IntervalIntegrable (fun v : ℝ ↦
        Real.exp (tailErr (Xn N) -
          ∫ y in (0 : ℝ)..(a * Real.log (Xn N)), sincPhaseKernel v y / y)) volume (-1) 1 :=
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.sub (continuousOn_integral_sincPhaseKernel_div hR_pos))
      ).intervalIntegrable_of_Icc (by norm_num)
    set M_ip : ℝ := if isPlus then shortIntervalDirectConst else shortIntervalRecipConst
    have hM_pos : 0 < M_ip := by
      dsimp only [M_ip]; cases isPlus
      · simpa using shortIntervalRecipConst_pos
      · simpa using shortIntervalDirectConst_pos
    have hM_le : M_ip ≤ M_const := by
      dsimp only [M_ip, M_const]; cases isPlus
      · simp
      · simp
    have hint_le : (∫ v in (-1 : ℝ)..1, alignedEulerProd isPlus a (Xn N) v) ≤
        (M_ip * δ) * Real.exp (K_e * a ^ 2) *
          ∫ v in (-1 : ℝ)..1,
            Real.exp (tailErr (Xn N) -
              ∫ y in (0 : ℝ)..(a * Real.log (Xn N)), sincPhaseKernel v y / y) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_alignedEulerProd isPlus a (Xn N)).intervalIntegrable _ _)
        (hmeas_int.const_mul _) fun v hv ↦ ?_
      simpa [M_ip, mul_assoc] using hpointwise isPlus (Xn N) (hXn_ge N) v hv
    have hmul_c : (δ / 2) * ((M_ip * δ) * Real.exp (K_e * a ^ 2) * (ε / B_scale)) ≤ ε := by
      calc (δ / 2) * ((M_ip * δ) * Real.exp (K_e * a ^ 2) * (ε / B_scale))
          = (M_ip * δ ^ 2 * Real.exp (K_e * a ^ 2)) * (ε / B_scale) / 2 := by ring
        _ ≤ B_scale * (ε / B_scale) / 2 := by
            apply div_le_div_of_nonneg_right _ zero_le_two
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            dsimp only [B_scale]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le (sq_nonneg δ))
              (Real.exp_pos _).le
        _ = ε / 2 := by rw [mul_div_cancel₀ _ hB_pos.ne']
        _ ≤ ε := by linarith
    have h1 := mul_le_mul_of_nonneg_left hint_le ha.le
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdist
        (mul_nonneg (mul_nonneg hM_pos.le hδ.le) (Real.exp_pos (K_e * a ^ 2)).le)) ha.le
    have h3 := hfactor_bd isPlus
    dsimp only [a, M_ip] at h1 h2 hmul_c ⊢
    linarith
  exact ⟨Xn N, hXn_ge_max N, by simpa using hbranch true, by simpa using hbranch false⟩

end RiemannZeta
