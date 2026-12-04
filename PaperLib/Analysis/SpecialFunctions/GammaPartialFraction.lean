module

public import PaperLib.Analysis.SpecialFunctions.GammaAbel

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Partial Fraction Expansion of $\Gamma(a + z)\Gamma(a - z)$

Analytic continuation of the Abel-regularized partial fraction expansion of
$\Gamma(a + z)\Gamma(a - z)$ via Euler's alternating series transformation to the half-plane
$\mathrm{Re}(a) < 2$ away from the poles $a, 2a, a \pm z \in \mathbb{Z}_{\le 0}$, together with
its $z \to 0$ reciprocal-squares corollary for $\sum_{k=0}^\infty (a + k)^{-2}$.

## Main declarations

- `Complex.tendsto_sum_gammaPfdTerm`: partial-sum convergence
  $$\lim_{N \to \infty} \left(\Gamma(a)^2 + \sum_{k=0}^{N-1} t_k(a, z)\right) =
    \Gamma(a + z)\Gamma(a - z)$$
  for all $a, z \in \mathbb{C}$ with $\mathrm{Re}(a) < 2$ and
  $a, 2a, a + z, a - z \notin \mathbb{Z}_{\le 0}$.
- `Complex.hasSum_gammaPfdTerm`: unconditional `HasSum` convergence of $\sum_{k=0}^\infty t_k(a, z)$
  for $\mathrm{Re}(a) < \frac{3}{2}$ and $a, 2a, a \pm z \notin \mathbb{Z}_{\le 0}$.
- `Complex.Gamma_add_mul_Gamma_sub_eq_tsum`: closed-form `tsum` expansion
  $\Gamma(a + z)\Gamma(a - z) = \Gamma(a)^2 + \sum_{k=0}^\infty t_k(a, z)$ for
  $\mathrm{Re}(a) < \frac{3}{2}$ and $a, 2a, a \pm z \notin \mathbb{Z}_{\le 0}$.
- `Complex.tendsto_sum_inv_add_sq_eq` and `Complex.hasSum_inv_add_sq_eq`: reciprocal-squares
  identity
  $$\sum_{k=0}^\infty \frac{1}{(a + k)^2} =
    -2 \sum_{k=0}^\infty \frac{(-1)^{k+1} \Gamma(2a + k)}{\Gamma(a)^2 k! (a + k)^3}$$
  obtained by differentiating twice with respect to $z$ at $z = 0$.

## Implementation notes

Factoring out $z^2 (-1)^{k+1}$ from `Complex.gammaPfdTerm` yields a reduced sequence whose
forward differences decay as $O(k^{2\,\mathrm{Re}(a) - 5})$ by Stirling's asymptotic expansion.
Euler's alternating-series transformation therefore converges locally uniformly for
$\mathrm{Re}(a) < 2$, allowing two-stage one-dimensional analytic continuation from
$0 < \mathrm{Re}(a), \mathrm{Re}(a \pm z)$. All results hold under standard Lean axioms.
-/

namespace Complex

open Filter Finset Set Topology
open scoped BigOperators Real

private noncomputable def dRed (a z : ℂ) (k : ℕ) : ℂ :=
  Complex.Gamma (2 * a + (k : ℂ)) / ((a + (k : ℂ)) * (k.factorial : ℂ)) *
    (2 / (z ^ 2 - (a + (k : ℂ)) ^ 2))

private lemma gammaPfdTerm_eq_sq_mul_dRed (a z : ℂ) (k : ℕ) :
    gammaPfdTerm a z k = z ^ 2 * ((-1 : ℂ) ^ (k + 1) * dRed a z k) := by
  rw [gammaPfdTerm_def, dRed]
  ring

private lemma two_mul_sum_alt_succ (c : ℕ → ℂ) (N : ℕ) :
    2 * ∑ k ∈ Finset.range (N + 1), (-1 : ℂ) ^ (k + 1) * c k =
      -c 0 + (-1 : ℂ) ^ (N + 1) * c N +
        ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * (c (k + 1) - c k) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
    ring

private lemma one_add_mul_tsum_alt_succ {c : ℕ → ℂ} {r : ℂ}
    (hc : Summable (fun k : ℕ ↦ r ^ k * (-1 : ℂ) ^ (k + 1) * c k)) :
    (1 + r) * ∑' k : ℕ, r ^ k * (-1 : ℂ) ^ (k + 1) * c k =
      -c 0 + ∑' k : ℕ, r ^ (k + 1) * (-1 : ℂ) ^ k * (c (k + 1) - c k) := by
  let f : ℕ → ℂ := fun k ↦ r ^ k * (-1 : ℂ) ^ (k + 1) * c k
  have hshift : Summable (fun k : ℕ ↦ f (k + 1)) := (summable_nat_add_iff 1).mpr hc
  have hmul : Summable (fun k : ℕ ↦ r * f k) := hc.mul_left r
  have h1 : ∑' k : ℕ, f k = -c 0 + ∑' k : ℕ, f (k + 1) := by
    rw [hc.tsum_eq_zero_add]
    simp [f]
  have h2 : r * ∑' k : ℕ, f k = ∑' k : ℕ, r * f k := (tsum_mul_left).symm
  calc
    (1 + r) * ∑' k : ℕ, f k = ∑' k : ℕ, f k + r * ∑' k : ℕ, f k := by ring
    _ = -c 0 + (∑' k : ℕ, f (k + 1) + ∑' k : ℕ, r * f k) := by rw [h2, h1]; ring
    _ = -c 0 + ∑' k : ℕ, (f (k + 1) + r * f k) := by rw [← hshift.tsum_add hmul]
    _ = -c 0 + ∑' k : ℕ, r ^ (k + 1) * (-1 : ℂ) ^ k * (c (k + 1) - c k) := by
      congr 1
      refine tsum_congr fun k ↦ ?_
      simp only [f]
      ring

private noncomputable def cutoffN (R : ℝ) : ℕ :=
  max 12 ⌈4 * R + 2⌉₊

private noncomputable def gammaConst (R : ℝ) : ℝ :=
  Real.exp (10 * R + 3)

private noncomputable def dRedConst (R : ℝ) : ℝ :=
  16 * gammaConst R

private lemma dRedConst_nonneg (R : ℝ) : 0 ≤ dRedConst R :=
  mul_nonneg (by norm_num) (Real.exp_pos _).le

private lemma norm_Gamma_add_div_factorial_le {R σ : ℝ} (hR : 0 ≤ R) {a : ℂ}
    (ha : ‖a‖ ≤ R) (hre : a.re ≤ σ) {k : ℕ} (hk : cutoffN R ≤ k) :
    ‖Complex.Gamma (2 * a + (k : ℂ)) / (k.factorial : ℂ)‖ ≤
      gammaConst R * (k : ℝ) ^ (2 * σ - 1) := by
  have hk12 : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left _ _).trans hk
  have hk_ge : 4 * R + 2 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hk))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  set s₁ : ℂ := 2 * a + (k : ℂ)
  set s₂ : ℂ := ((k + 1 : ℕ) : ℂ)
  have h2a_re : |2 * a.re| ≤ 2 * R := by
    rw [abs_mul, abs_of_pos two_pos]; nlinarith [Complex.abs_re_le_norm a]
  have h2a_im : |2 * a.im| ≤ 2 * R := by
    rw [abs_mul, abs_of_pos two_pos]; nlinarith [Complex.abs_im_le_norm a]
  have hs₁_re : (k : ℝ) / 2 ≤ s₁.re := by
    simp only [s₁, add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, natCast_re]
    linarith [(abs_le.mp h2a_re).1]
  have hs₁_pos : 0 < s₁.re := by linarith
  have hs₁_ne : s₁ ≠ 0 := fun h ↦ by rw [h, zero_re] at hs₁_pos; exact lt_irrefl 0 hs₁_pos
  have hs₁_norm_lo : (k : ℝ) / 2 ≤ ‖s₁‖ := hs₁_re.trans (Complex.re_le_norm s₁)
  have hs₁_norm_hi : ‖s₁‖ ≤ (k : ℝ) + 2 * R := by
    calc ‖s₁‖ ≤ ‖2 * a‖ + ‖(k : ℂ)‖ := norm_add_le _ _
      _ = 2 * ‖a‖ + (k : ℝ) := by rw [norm_mul, Complex.norm_two, Complex.norm_natCast]
      _ ≤ (k : ℝ) + 2 * R := by linarith
  have hs₁_norm_pos : 0 < ‖s₁‖ := by linarith
  have hs₁_arg : |s₁.arg| ≤ Real.pi - Real.pi / 2 := by
    have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs₁_pos); linarith
  have hs₂_arg : |s₂.arg| ≤ Real.pi - Real.pi / 2 := by
    have hs₂_re_pos : 0 < s₂.re := by
      simp only [s₂, Nat.cast_add, Nat.cast_one, add_re, natCast_re, one_re]; linarith
    have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs₂_re_pos)
    linarith
  have hs₂_ne : s₂ ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hst1 := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := s₁) (δ := Real.pi / 2)
    (by positivity) (half_lt_self Real.pi_pos) hs₁_arg hs₁_ne
  have hst2 := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := s₂) (δ := Real.pi / 2)
    (by positivity) (half_lt_self Real.pi_pos) hs₂_arg hs₂_ne
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst1 hst2
  have hs₂_norm : ‖s₂‖ = (k : ℝ) + 1 := by
    rw [show s₂ = ((k + 1 : ℕ) : ℂ) from rfl, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  have hs₂_re : s₂.re = (k : ℝ) + 1 := by simp [s₂]
  have hs₂_im : s₂.im = 0 := by simp [s₂]
  have hs₁_re_eq : s₁.re = 2 * a.re + (k : ℝ) := by simp [s₁]
  have hs₁_im_eq : s₁.im = 2 * a.im := by simp [s₁]
  have hlog1 : Real.log (‖s₁‖ / ((k : ℝ) + 1)) ≤ 2 * R / (k : ℝ) := by
    calc Real.log (‖s₁‖ / ((k : ℝ) + 1)) ≤ ‖s₁‖ / ((k : ℝ) + 1) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hs₁_norm_pos hk1_pos)
      _ = (‖s₁‖ - ((k : ℝ) + 1)) / ((k : ℝ) + 1) := by field_simp [hk1_pos.ne']
      _ ≤ (2 * R) / ((k : ℝ) + 1) := by gcongr; linarith
      _ ≤ (2 * R) / (k : ℝ) := by gcongr; linarith
  have hlog2 : |Real.log (‖s₁‖ / (k : ℝ))| ≤ 1 := by
    rw [abs_le]
    constructor
    · have h := Real.log_le_sub_one_of_pos (div_pos hk_pos hs₁_norm_pos)
      rw [Real.log_div hk_pos.ne' hs₁_norm_pos.ne'] at h
      rw [Real.log_div hs₁_norm_pos.ne' hk_pos.ne']
      have hdiv : (k : ℝ) / ‖s₁‖ ≤ 2 := (div_le_iff₀ hs₁_norm_pos).mpr (by linarith)
      linarith
    · have h := Real.log_le_sub_one_of_pos (div_pos hs₁_norm_pos hk_pos)
      have hdiv : ‖s₁‖ / (k : ℝ) ≤ 2 := (div_le_iff₀ hk_pos).mpr (by linarith)
      linarith
  have hlog3 : 0 ≤ Real.log (((k : ℝ) + 1) / (k : ℝ)) :=
    Real.log_nonneg ((one_le_div hk_pos).mpr (by linarith))
  have hlog_split : (s₁.re - 1 / 2) * Real.log ‖s₁‖ - (s₂.re - 1 / 2) * Real.log ‖s₂‖ =
      (2 * a.re - 1) * Real.log (k : ℝ) + (k : ℝ) * Real.log (‖s₁‖ / ((k : ℝ) + 1)) +
        (2 * a.re - 1 / 2) * Real.log (‖s₁‖ / (k : ℝ)) -
        (1 / 2) * Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
    rw [hs₁_re_eq, hs₂_re, hs₂_norm, Real.log_div hs₁_norm_pos.ne' hk1_pos.ne',
      Real.log_div hs₁_norm_pos.ne' hk_pos.ne', Real.log_div hk1_pos.ne' hk_pos.ne']
    ring
  have hterm_k : (k : ℝ) * Real.log (‖s₁‖ / ((k : ℝ) + 1)) ≤ 2 * R := by
    calc (k : ℝ) * Real.log (‖s₁‖ / ((k : ℝ) + 1)) ≤ (k : ℝ) * (2 * R / (k : ℝ)) := by gcongr
      _ = 2 * R := mul_div_cancel₀ _ hk_pos.ne'
  have hterm_a : (2 * a.re - 1 / 2) * Real.log (‖s₁‖ / (k : ℝ)) ≤ 2 * R + 1 := by
    calc (2 * a.re - 1 / 2) * Real.log (‖s₁‖ / (k : ℝ))
        ≤ |(2 * a.re - 1 / 2) * Real.log (‖s₁‖ / (k : ℝ))| := le_abs_self _
      _ = |2 * a.re - 1 / 2| * |Real.log (‖s₁‖ / (k : ℝ))| := abs_mul _ _
      _ ≤ (2 * R + 1) * 1 := by
        refine mul_le_mul ?_ hlog2 (abs_nonneg _) (by linarith)
        calc |2 * a.re - 1 / 2| ≤ |2 * a.re| + |1 / 2| := abs_sub _ _
          _ ≤ 2 * R + 1 := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            linarith
      _ = 2 * R + 1 := mul_one _
  have hterm_im : -(s₁.im * s₁.arg) ≤ 4 * R := by
    have hpi : Real.pi < 4 := by linarith [Real.pi_lt_d2]
    calc -(s₁.im * s₁.arg) ≤ |-(s₁.im * s₁.arg)| := le_abs_self _
      _ = |s₁.im| * |s₁.arg| := by rw [abs_neg, abs_mul]
      _ ≤ (2 * R) * (Real.pi / 2) := by
        rw [hs₁_im_eq]; exact mul_le_mul h2a_im (by linarith) (abs_nonneg _) (by linarith)
      _ ≤ 4 * R := by nlinarith
  have herr : 2 / ‖s₁‖ + 2 / ‖s₂‖ ≤ 1 := by
    have h1 : 2 / ‖s₁‖ ≤ 4 / (k : ℝ) := by
      rw [div_le_div_iff₀ hs₁_norm_pos hk_pos]; linarith
    have h2 : 2 / ‖s₂‖ ≤ 2 / (k : ℝ) := by
      rw [hs₂_norm, div_le_div_iff₀ hk1_pos hk_pos]; linarith
    have h3 : 6 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
    have h4 : (4 : ℝ) / (k : ℝ) + 2 / (k : ℝ) = 6 / (k : ℝ) := by ring
    linarith
  have hlog_tot : Real.log ‖Complex.Gamma s₁‖ - Real.log ‖Complex.Gamma s₂‖ ≤
      (2 * σ - 1) * Real.log (k : ℝ) + (10 * R + 3) := by
    have hre_le : (2 * a.re - 1) * Real.log (k : ℝ) ≤ (2 * σ - 1) * Real.log (k : ℝ) := by
      have : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
      gcongr
    have h1 := (abs_le.mp hst1).2
    have h2 := (abs_le.mp hst2).1
    rw [hs₂_im, zero_mul, sub_zero] at h2
    linarith [hlog_split, (abs_le.mp h2a_re).1]
  have hGs₁ : 0 < ‖Complex.Gamma s₁‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hs₁_pos)
  have hGs₂_eq : Complex.Gamma s₂ = (k.factorial : ℂ) := by
    simp only [s₂, Nat.cast_add, Nat.cast_one, Complex.Gamma_nat_eq_factorial]
  have hGs₂ : 0 < ‖Complex.Gamma s₂‖ := by
    rw [hGs₂_eq]; exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hexp := Real.exp_le_exp.mpr hlog_tot
  rw [← Real.log_div hGs₁.ne' hGs₂.ne', Real.exp_log (div_pos hGs₁ hGs₂),
    Real.exp_add, mul_comm (Real.exp _), mul_comm (2 * σ - 1) (Real.log (k : ℝ)),
    ← Real.rpow_def_of_pos hk_pos] at hexp
  simpa only [norm_div, hGs₂_eq, gammaConst] using hexp

private lemma norm_add_nat_ge_half {R : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 2 * R) {k : ℕ}
    (hk : cutoffN R ≤ k) : (k : ℝ) / 2 ≤ ‖w + (k : ℂ)‖ := by
  have hk_ge : 4 * R + 2 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hk))
  have htri : (k : ℝ) - ‖w‖ ≤ ‖w + (k : ℂ)‖ := by
    simpa [add_comm, Complex.norm_natCast] using norm_sub_le_norm_add (k : ℂ) w
  linarith

private lemma norm_sq_sub_add_sq_ge {R : ℝ} {a z : ℂ} (ha : ‖a‖ ≤ R) (hz : ‖z‖ ≤ R)
    {k : ℕ} (hk : cutoffN R ≤ k) :
    (k : ℝ) ^ 2 / 4 ≤ ‖z ^ 2 - (a + (k : ℂ)) ^ 2‖ := by
  have hk12 : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left _ _).trans hk
  have h1 : (k : ℝ) / 2 ≤ ‖(a + z) + (k : ℂ)‖ :=
    norm_add_nat_ge_half ((norm_add_le a z).trans (by linarith)) hk
  have h2 : (k : ℝ) / 2 ≤ ‖(a - z) + (k : ℂ)‖ :=
    norm_add_nat_ge_half ((norm_sub_le a z).trans (by linarith)) hk
  have hfac : z ^ 2 - (a + (k : ℂ)) ^ 2 = -(((a + z) + (k : ℂ)) * ((a - z) + (k : ℂ))) := by ring
  rw [hfac, norm_neg, norm_mul]
  nlinarith

private lemma norm_dRed_le {R σ : ℝ} (hR : 0 ≤ R) {a z : ℂ}
    (ha : ‖a‖ ≤ R) (hz : ‖z‖ ≤ R) (hre : a.re ≤ σ) {k : ℕ} (hk : cutoffN R ≤ k) :
    ‖dRed a z k‖ ≤ dRedConst R * (k : ℝ) ^ (2 * σ - 4) := by
  have hk12 : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left _ _).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hG := norm_Gamma_add_div_factorial_le hR ha hre hk
  have hak : (k : ℝ) / 2 ≤ ‖a + (k : ℂ)‖ := norm_add_nat_ge_half (by linarith) hk
  have hden := norm_sq_sub_add_sq_ge ha hz hk
  have hd_eq : dRed a z k =
      (Complex.Gamma (2 * a + (k : ℂ)) / (k.factorial : ℂ)) * (a + (k : ℂ))⁻¹ *
        (2 / (z ^ 2 - (a + (k : ℂ)) ^ 2)) := by
    rw [dRed, mul_comm (a + (k : ℂ)), ← div_div, div_eq_mul_inv]
  rw [hd_eq, norm_mul, norm_mul, norm_inv, norm_div (2 : ℂ), Complex.norm_two]
  have hinv1 : ‖a + (k : ℂ)‖⁻¹ ≤ 2 / (k : ℝ) := by
    rw [← one_div, div_le_div_iff₀ (by linarith) hk_pos]; linarith
  have hinv2 : 2 / ‖z ^ 2 - (a + (k : ℂ)) ^ 2‖ ≤ 8 / (k : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hden) (by positivity)]; linarith
  have hpow : (k : ℝ) ^ (2 * σ - 1) * (2 / (k : ℝ)) * (8 / (k : ℝ) ^ 2) =
      16 * (k : ℝ) ^ (2 * σ - 4) := by
    have hk3 : (k : ℝ) ^ (2 * σ - 4) * (k : ℝ) ^ (3 : ℝ) = (k : ℝ) ^ (2 * σ - 1) := by
      rw [← Real.rpow_add hk_pos]; congr 1; ring
    have hk3' : (k : ℝ) ^ (3 : ℝ) = (k : ℝ) ^ (3 : ℕ) := by norm_cast
    rw [← hk3, hk3']; field_simp [hk_pos.ne']; ring
  calc
    ‖Complex.Gamma (2 * a + (k : ℂ)) / (k.factorial : ℂ)‖ * ‖a + (k : ℂ)‖⁻¹ *
        (2 / ‖z ^ 2 - (a + (k : ℂ)) ^ 2‖)
        ≤ (gammaConst R * (k : ℝ) ^ (2 * σ - 1)) * (2 / (k : ℝ)) * (8 / (k : ℝ) ^ 2) := by
      have : 0 ≤ gammaConst R := (Real.exp_pos _).le
      gcongr
    _ = dRedConst R * (k : ℝ) ^ (2 * σ - 4) := by
      dsimp only [dRedConst]
      rw [mul_assoc, mul_assoc, ← mul_assoc ((k : ℝ) ^ (2 * σ - 1)), hpow]; ring

private lemma norm_dRed_sub_le {R σ : ℝ} (hR : 0 ≤ R) {a z : ℂ}
    (ha : ‖a‖ ≤ R) (hz : ‖z‖ ≤ R) (hre : a.re ≤ σ) {k : ℕ} (hk : cutoffN R ≤ k) :
    ‖dRed a z (k + 1) - dRed a z k‖ ≤ dRedConst R * (8 * R + 20) * (k : ℝ) ^ (2 * σ - 5) := by
  have hk12 : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left _ _).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ge : 4 * R + 2 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hk))
  have hk1_cut : cutoffN R ≤ k + 1 := le_trans hk (Nat.le_succ k)
  have h2ak_ne : 2 * a + (k : ℂ) ≠ 0 := norm_pos_iff.mp <| lt_of_lt_of_le (by linarith) <|
    norm_add_nat_ge_half (w := 2 * a) (by rw [norm_mul, Complex.norm_two]; linarith) hk
  have hak_ne : a + (k : ℂ) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (norm_add_nat_ge_half (by linarith) hk))
  have hak1_ge : (k : ℝ) / 2 ≤ ‖a + ((k + 1 : ℕ) : ℂ)‖ :=
    le_trans (by push_cast; linarith) (norm_add_nat_ge_half (w := a) (by linarith) hk1_cut)
  have hak1_ne : a + ((k + 1 : ℕ) : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
  have hden_ne : z ^ 2 - (a + (k : ℂ)) ^ 2 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (norm_sq_sub_add_sq_ge ha hz hk))
  have hden1_ge : (k : ℝ) ^ 2 / 4 ≤ ‖z ^ 2 - (a + ((k + 1 : ℕ) : ℂ)) ^ 2‖ :=
    (by push_cast; nlinarith : (k : ℝ) ^ 2 / 4 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / 4).trans
      (norm_sq_sub_add_sq_ge ha hz hk1_cut)
  have hden1_ne : z ^ 2 - (a + ((k + 1 : ℕ) : ℂ)) ^ 2 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hden1_ge)
  set A : ℂ := (2 * a + (k : ℂ)) / ((k : ℂ) + 1)
  set B : ℂ := (a + (k : ℂ)) / (a + ((k + 1 : ℕ) : ℂ))
  set C : ℂ := (z ^ 2 - (a + (k : ℂ)) ^ 2) / (z ^ 2 - (a + ((k + 1 : ℕ) : ℂ)) ^ 2)
  have hk1_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hfac : dRed a z (k + 1) = dRed a z k * (A * B * C) := by
    have hG1 : Complex.Gamma (2 * a + ((k + 1 : ℕ) : ℂ)) =
        (2 * a + (k : ℂ)) * Complex.Gamma (2 * a + (k : ℂ)) := by
      rw [Nat.cast_add, Nat.cast_one,
        show 2 * a + ((k : ℂ) + 1) = (2 * a + (k : ℂ)) + 1 by ring,
        Complex.Gamma_add_one _ h2ak_ne]
    have hf1 : (((k + 1).factorial : ℕ) : ℂ) = ((k : ℂ) + 1) * (k.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hkf_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp only [dRed, A, B, C]; rw [hG1, hf1]
    field_simp [hk1_ne, hkf_ne, hak_ne, hak1_ne, hden_ne, hden1_ne]
  have hA : ‖A - 1‖ ≤ (2 * R + 1) / (k : ℝ) := by
    rw [show A - 1 = (2 * a - 1) / ((k : ℂ) + 1) by dsimp only [A]; field_simp [hk1_ne]; ring,
      norm_div]
    have hnum : ‖2 * a - 1‖ ≤ 2 * R + 1 :=
      (norm_sub_le _ _).trans (by rw [norm_mul, Complex.norm_two, norm_one]; linarith)
    have hden_k : (k : ℝ) ≤ ‖(k : ℂ) + 1‖ := by
      rw [show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast; linarith
    gcongr
  have hB : ‖B - 1‖ ≤ 2 / (k : ℝ) := by
    rw [show B - 1 = -1 / (a + ((k + 1 : ℕ) : ℂ)) by
      dsimp only [B]; field_simp [hak1_ne]; push_cast; ring, norm_div, norm_neg, norm_one,
      div_le_div_iff₀ (by linarith) hk_pos]
    linarith
  have hB_le : ‖B‖ ≤ 2 := by
    have := norm_sub_norm_le B 1; rw [norm_one] at this
    have : 2 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
    linarith
  have hC : ‖C - 1‖ ≤ 12 / (k : ℝ) := by
    rw [show C - 1 = (2 * (a + (k : ℂ)) + 1) / (z ^ 2 - (a + ((k + 1 : ℕ) : ℂ)) ^ 2) by
      dsimp only [C]; field_simp [hden1_ne]; push_cast; ring, norm_div]
    have hnum : ‖2 * (a + (k : ℂ)) + 1‖ ≤ 3 * (k : ℝ) := by
      rw [show 2 * (a + (k : ℂ)) + 1 = 2 * a + 2 * (k : ℂ) + 1 by ring]
      have h1 : ‖2 * a + 2 * (k : ℂ) + 1‖ ≤ ‖2 * a + 2 * (k : ℂ)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      have h2 : ‖2 * a + 2 * (k : ℂ)‖ ≤ ‖2 * a‖ + ‖2 * (k : ℂ)‖ := norm_add_le _ _
      rw [norm_one] at h1
      rw [norm_mul, Complex.norm_two, norm_mul, Complex.norm_two, Complex.norm_natCast] at h2
      linarith
    calc ‖2 * (a + (k : ℂ)) + 1‖ / ‖z ^ 2 - (a + ((k + 1 : ℕ) : ℂ)) ^ 2‖
        ≤ (3 * (k : ℝ)) / ((k : ℝ) ^ 2 / 4) := by gcongr
      _ = 12 / (k : ℝ) := by field_simp [hk_pos.ne']; ring
  have hC_le : ‖C‖ ≤ 2 := by
    have := norm_sub_norm_le C 1; rw [norm_one] at this
    have : 12 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
    linarith
  have hABC : ‖A * B * C - 1‖ ≤ (8 * R + 20) / (k : ℝ) := by
    rw [show A * B * C - 1 = (A - 1) * B * C + (B - 1) * C + (C - 1) by ring]
    have ht1 : ‖(A - 1) * B * C‖ ≤ ((2 * R + 1) / (k : ℝ)) * 2 * 2 := by
      rw [norm_mul, norm_mul]; gcongr
    have ht2 : ‖(B - 1) * C‖ ≤ (2 / (k : ℝ)) * 2 := by rw [norm_mul]; gcongr
    have h1 : ‖(A - 1) * B * C + (B - 1) * C + (C - 1)‖ ≤
        ‖(A - 1) * B * C + (B - 1) * C‖ + ‖C - 1‖ := norm_add_le _ _
    have h2 : ‖(A - 1) * B * C + (B - 1) * C‖ ≤ ‖(A - 1) * B * C‖ + ‖(B - 1) * C‖ :=
      norm_add_le _ _
    have hsum : ((2 * R + 1) / (k : ℝ)) * 2 * 2 + (2 / (k : ℝ)) * 2 + 12 / (k : ℝ) =
        (8 * R + 20) / (k : ℝ) := by ring
    linarith
  rw [show dRed a z (k + 1) - dRed a z k = dRed a z k * (A * B * C - 1) by rw [hfac]; ring,
    norm_mul]
  have hpow : (k : ℝ) ^ (2 * σ - 4) / (k : ℝ) = (k : ℝ) ^ (2 * σ - 5) := by
    rw [← Real.rpow_sub_one hk_pos.ne']; congr 1; ring
  have hdC : 0 ≤ dRedConst R := dRedConst_nonneg R
  calc ‖dRed a z k‖ * ‖A * B * C - 1‖
      ≤ (dRedConst R * (k : ℝ) ^ (2 * σ - 4)) * ((8 * R + 20) / (k : ℝ)) :=
    mul_le_mul (norm_dRed_le hR ha hz hre hk) hABC (norm_nonneg _) (by positivity)
    _ = dRedConst R * (8 * R + 20) * ((k : ℝ) ^ (2 * σ - 4) / (k : ℝ)) := by ring
    _ = dRedConst R * (8 * R + 20) * (k : ℝ) ^ (2 * σ - 5) := by rw [hpow]

private lemma summable_rpow_mul_dRed (a z : ℂ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ (r : ℂ) ^ k * (-1 : ℂ) ^ (k + 1) * dRed a z k) := by
  let R : ℝ := max ‖a‖ ‖z‖
  have hR : 0 ≤ R := le_trans (norm_nonneg a) (le_max_left _ _)
  let m : ℕ := ⌈max 0 (2 * a.re - 4)⌉₊
  have hm : 2 * a.re - 4 ≤ (m : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
  have hr_norm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr.1]; exact hr.2
  have hgeom : Summable (fun k : ℕ ↦ dRedConst R * ((k : ℝ) ^ m * r ^ k)) :=
    (summable_pow_mul_geometric_of_norm_lt_one m hr_norm).mul_left _
  refine hgeom.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop (cutoffN R)] with k hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    have : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left _ _).trans hk
    linarith
  have hd := norm_dRed_le hR (le_max_left _ _) (le_max_right _ _) le_rfl hk
  have hpow : (k : ℝ) ^ (2 * a.re - 4) ≤ (k : ℝ) ^ (m : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hk1 hm
  rw [Real.rpow_natCast] at hpow
  have hdC : 0 ≤ dRedConst R := dRedConst_nonneg R
  have hrk : 0 ≤ r ^ k := pow_nonneg hr.1 k
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1,
    norm_pow, norm_neg, norm_one, one_pow, mul_one]
  calc r ^ k * ‖dRed a z k‖ ≤ r ^ k * (dRedConst R * (k : ℝ) ^ (2 * a.re - 4)) :=
        mul_le_mul_of_nonneg_left hd hrk
    _ ≤ r ^ k * (dRedConst R * (k : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hdC) hrk
    _ = dRedConst R * ((k : ℝ) ^ m * r ^ k) := by ring

private noncomputable def eulerLimitRed (a z : ℂ) : ℂ :=
  -(dRed a z 0) / 2 +
    (1 / 2 : ℂ) * ∑' k : ℕ, (-1 : ℂ) ^ k * (dRed a z (k + 1) - dRed a z k)

private lemma summable_dRed_sub {a z : ℂ} (ha : a.re < 2) :
    Summable (fun k : ℕ ↦ (-1 : ℂ) ^ k * (dRed a z (k + 1) - dRed a z k)) := by
  let R : ℝ := max ‖a‖ ‖z‖
  have hR : 0 ≤ R := le_trans (norm_nonneg a) (le_max_left _ _)
  have hp : Summable (fun k : ℕ ↦ dRedConst R * (8 * R + 20) * (k : ℝ) ^ (2 * a.re - 5)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  refine hp.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop (cutoffN R)] with k hk
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact norm_dRed_sub_le hR (le_max_left _ _) (le_max_right _ _) le_rfl hk

private lemma tendsto_dRed_zero {a z : ℂ} (ha : a.re < 2) :
    Tendsto (fun k : ℕ ↦ dRed a z k) atTop (𝓝 0) := by
  let R : ℝ := max ‖a‖ ‖z‖
  have hR : 0 ≤ R := le_trans (norm_nonneg a) (le_max_left _ _)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h0 : Tendsto (fun k : ℕ ↦ dRedConst R * (k : ℝ) ^ (2 * a.re - 4)) atTop (𝓝 0) := by
    have hr := (tendsto_rpow_neg_atTop (by linarith : 0 < -(2 * a.re - 4))).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using hr.const_mul (dRedConst R)
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop (cutoffN R)] with k hk
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_dRed_le hR (le_max_left _ _) (le_max_right _ _) le_rfl hk

private lemma tendsto_sum_dRed_eulerLimitRed {a z : ℂ} (ha : a.re < 2) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (-1 : ℂ) ^ (k + 1) * dRed a z k)
      atTop (𝓝 (eulerLimitRed a z)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hsum := (summable_dRed_sub (z := z) ha).hasSum.tendsto_sum_nat
  have hzero : Tendsto (fun N : ℕ ↦ (-1 : ℂ) ^ (N + 1) * dRed a z N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_mul, norm_pow] using
      (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_dRed_zero (z := z) ha))
  have hcomb := (((tendsto_const_nhds (x := -dRed a z 0)).add hzero).add hsum).const_mul (1 / 2 : ℂ)
  have hlim : (1 / 2 : ℂ) * (-dRed a z 0 + 0 +
      ∑' k : ℕ, (-1 : ℂ) ^ k * (dRed a z (k + 1) - dRed a z k)) = eulerLimitRed a z := by
    dsimp only [eulerLimitRed]; ring
  rw [hlim] at hcomb
  refine hcomb.congr fun N ↦ ?_
  have h2 := two_mul_sum_alt_succ (dRed a z) N
  have h3 : 2 * ∑ k ∈ Finset.range (N + 1), (-1 : ℂ) ^ (k + 1) * dRed a z k -
      2 * (1 / 2 : ℂ) * (-dRed a z 0 + (-1 : ℂ) ^ (N + 1) * dRed a z N +
        ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * (dRed a z (k + 1) - dRed a z k)) = 0 := by
    linear_combination h2
  linear_combination -(1 / 2 : ℂ) * h3

private lemma eulerLimitRed_eq_of_re_pos {a z : ℂ}
    (ha0 : 0 < a.re) (ha2 : a.re < 2) (haz_add : 0 < (a + z).re) (haz_sub : 0 < (a - z).re) :
    Complex.Gamma a ^ 2 + z ^ 2 * eulerLimitRed a z =
      Complex.Gamma (a + z) * Complex.Gamma (a - z) := by
  have hdiff_sum : Summable (fun k : ℕ ↦ ‖(-1 : ℂ) ^ k * (dRed a z (k + 1) - dRed a z k)‖) :=
    (summable_dRed_sub (z := z) ha2).norm
  have hdom : Tendsto (fun r : ℝ ↦
      ∑' k : ℕ, (r : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k * (dRed a z (k + 1) - dRed a z k))
      (𝓝[<] (1 : ℝ)) (𝓝 (∑' k : ℕ, (-1 : ℂ) ^ k * (dRed a z (k + 1) - dRed a z k))) := by
    refine tendsto_tsum_of_dominated_convergence hdiff_sum (fun k ↦ ?_) ?_
    · have hcont : ContinuousAt (fun r : ℝ ↦
          (r : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k * (dRed a z (k + 1) - dRed a z k)) 1 := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_ge_nhds zero_lt_one),
        self_mem_nhdsWithin] with r hr0 hr1 k
      rw [mul_assoc, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
      have hrp : r ^ (k + 1) ≤ 1 := pow_le_one₀ hr0 hr1.le
      nlinarith [norm_nonneg ((-1 : ℂ) ^ k * (dRed a z (k + 1) - dRed a z k))]
  have h1r : Tendsto (fun r : ℝ ↦ (1 : ℂ) + (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (2 : ℂ)) := by
    have h : ContinuousAt (fun r : ℝ ↦ (1 : ℂ) + (r : ℂ)) 1 := by fun_prop
    simpa [one_add_one_eq_two] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hrhs : Tendsto (fun r : ℝ ↦
      Complex.Gamma a ^ 2 + z ^ 2 *
        ((-dRed a z 0 +
          ∑' k : ℕ, (r : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k * (dRed a z (k + 1) - dRed a z k)) /
          (1 + (r : ℂ))))
      (𝓝[<] (1 : ℝ)) (𝓝 (Complex.Gamma a ^ 2 + z ^ 2 * eulerLimitRed a z)) := by
    have h := ((hdom.const_add (-dRed a z 0)).div h1r (by norm_num)).const_mul (z ^ 2) |>.const_add
      (Complex.Gamma a ^ 2)
    have hlim_eq : Complex.Gamma a ^ 2 + z ^ 2 *
        ((-dRed a z 0 + ∑' k : ℕ, (-1 : ℂ) ^ k * (dRed a z (k + 1) - dRed a z k)) / 2) =
        Complex.Gamma a ^ 2 + z ^ 2 * eulerLimitRed a z := by
      dsimp only [eulerLimitRed]; ring
    rwa [hlim_eq] at h
  have heq : Tendsto
      (fun r : ℝ ↦ Complex.Gamma a ^ 2 + ∑' k : ℕ, (r : ℂ) ^ k * gammaPfdTerm a z k)
      (𝓝[<] (1 : ℝ)) (𝓝 (Complex.Gamma a ^ 2 + z ^ 2 * eulerLimitRed a z)) := by
    refine hrhs.congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_ge_nhds zero_lt_one),
      self_mem_nhdsWithin] with r hr0 hr1
    have h1r_ne : (1 : ℂ) + (r : ℂ) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [add_re, one_re, ofReal_re, zero_re] at this
      linarith
    have heul := one_add_mul_tsum_alt_succ (summable_rpow_mul_dRed a z ⟨hr0, hr1⟩)
    have hdiv : (-dRed a z 0 +
        ∑' k : ℕ, (r : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k * (dRed a z (k + 1) - dRed a z k)) /
        (1 + (r : ℂ)) = ∑' k : ℕ, (r : ℂ) ^ k * (-1 : ℂ) ^ (k + 1) * dRed a z k :=
      (div_eq_iff h1r_ne).mpr (by rw [mul_comm, heul])
    rw [hdiv, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [gammaPfdTerm_eq_sq_mul_dRed]; ring
  exact tendsto_nhds_unique heq (tendsto_abel_gammaPfdTerm ha0 haz_add haz_sub)

private lemma isPreconnected_sdiff_countable {S E : Set ℂ}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (hE : E.Countable) :
    IsPreconnected (S \ E) := by
  refine isPreconnected_of_forall_pair fun x hx y hy ↦ ?_
  by_cases hxy : x = y
  · subst hxy
    exact ⟨{x}, Set.singleton_subset_iff.mpr hx, Set.mem_singleton x,
      Set.mem_singleton x, isPreconnected_singleton⟩
  have hxy_ne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  let m : ℂ := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hmS : m ∈ S := hS_conv hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hS_open m hmS
  let δ : ℝ := r / (2 * ‖y - x‖)
  have hδ : 0 < δ := div_pos hr_pos (mul_pos two_pos (norm_pos_iff.mpr hxy_ne))
  let p : ℝ → ℂ := fun t ↦ m + ((t : ℂ) * Complex.I) * (y - x)
  let f₁ : ℂ → ℝ := fun e ↦ ((e - x) / (y - x)).im / (2 * ((e - x) / (y - x)).re)
  let f₂ : ℂ → ℝ := fun e ↦ ((e - y) / (y - x)).im / (-2 * ((e - y) / (y - x)).re)
  have hbad : (f₁ '' E ∪ f₂ '' E).Countable := (hE.image f₁).union (hE.image f₂)
  have hunc : ¬ (Set.Ioo (-δ) δ).Countable := by
    intro hc
    have hcard := Cardinal.mk_Ioo_real (show -δ < δ by linarith)
    have hle := hc.le_aleph0
    rw [hcard] at hle
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
  obtain ⟨t, ht_Ioo, ht_not⟩ : ∃ t ∈ Set.Ioo (-δ) δ, t ∉ f₁ '' E ∪ f₂ '' E := by
    by_contra h
    push Not at h
    exact hunc (hbad.mono h)
  have hpS : p t ∈ S := by
    refine hr_ball ?_
    rw [Metric.mem_ball, dist_eq_norm,
      show p t - m = ((t : ℂ) * Complex.I) * (y - x) by dsimp [p]; ring,
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
    have habs : |t| < δ := abs_lt.mpr ht_Ioo
    have h1 : |t| * ‖y - x‖ < δ * ‖y - x‖ := by gcongr
    have h2 : δ * ‖y - x‖ = r / 2 := by
      dsimp [δ]; field_simp [(norm_pos_iff.mpr hxy_ne).ne']
    rw [Real.norm_eq_abs]
    linarith
  have hseg1 : segment ℝ x (p t) ⊆ S \ E := by
    refine Set.subset_sdiff.mpr ⟨hS_conv.segment_subset hx.1 hpS, Set.disjoint_left.mpr ?_⟩
    rintro e ⟨a, b, ha, hb, hab, rfl⟩ heE
    have hb0 : b ≠ 0 := by
      rintro rfl
      have : a = 1 := by linarith
      subst this; exact hx.2 (by simpa using heE)
    have hpx : p t - x = (1 / 2 + (t : ℂ) * Complex.I) * (y - x) := by
      dsimp only [p, m]; rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
    have hw : (a • x + b • p t - x) / (y - x) = (b : ℂ) * (1 / 2 + (t : ℂ) * Complex.I) := by
      have h1 : a • x + b • p t - x = (b : ℂ) * (p t - x) := by
        rw [show a = 1 - b by linarith, Complex.real_smul, Complex.real_smul]; push_cast; ring
      rw [h1, hpx]; field_simp [hxy_ne]
    have hre : ((a • x + b • p t - x) / (y - x)).re = b / 2 := by rw [hw]; simp; ring
    have him : ((a • x + b • p t - x) / (y - x)).im = b * t := by rw [hw]; simp
    apply ht_not (Or.inl ⟨_, heE, ?_⟩)
    dsimp only [f₁]
    rw [hre, him]; field_simp [hb0]
  have hseg2 : segment ℝ (p t) y ⊆ S \ E := by
    refine Set.subset_sdiff.mpr ⟨hS_conv.segment_subset hpS hy.1, Set.disjoint_left.mpr ?_⟩
    rintro e ⟨a, b, ha, hb, hab, rfl⟩ heE
    have ha0 : a ≠ 0 := by
      rintro rfl
      have : b = 1 := by linarith
      subst this; exact hy.2 (by simpa using heE)
    have hpy : p t - y = (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) * (y - x) := by
      dsimp only [p, m]; rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
    have hw : (a • p t + b • y - y) / (y - x) = (a : ℂ) * (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
      have h1 : a • p t + b • y - y = (a : ℂ) * (p t - y) := by
        rw [show b = 1 - a by linarith, Complex.real_smul, Complex.real_smul]; push_cast; ring
      rw [h1, hpy]; field_simp [hxy_ne]
    have hre : ((a • p t + b • y - y) / (y - x)).re = -(a / 2) := by rw [hw]; simp; ring
    have him : ((a • p t + b • y - y) / (y - x)).im = a * t := by rw [hw]; simp
    apply ht_not (Or.inr ⟨_, heE, ?_⟩)
    dsimp only [f₂]
    rw [hre, him]; field_simp [ha0]
  have hconn_u : IsPreconnected (segment ℝ x (p t) ∪ segment ℝ (p t) y) :=
    (convex_segment x (p t)).isPreconnected.union (p t) (right_mem_segment ℝ x (p t))
      (left_mem_segment ℝ (p t) y) (convex_segment (p t) y).isPreconnected
  exact ⟨segment ℝ x (p t) ∪ segment ℝ (p t) y, Set.union_subset hseg1 hseg2,
    Or.inl (left_mem_segment ℝ x (p t)), Or.inr (right_mem_segment ℝ (p t) y), hconn_u⟩

private lemma isOpen_avoid_negNat (c : ℂ) :
    IsOpen {w : ℂ | ∀ k : ℕ, w + c ≠ -(k : ℂ)} := by
  rw [Metric.isOpen_iff]
  intro w₀ hw₀
  let N : ℕ := ⌈‖w₀ + c‖ + 2⌉₊
  let s : Finset ℂ := (Finset.range N).image fun k : ℕ ↦ -(k : ℂ) - c
  have hnot : w₀ ∉ (s : Set ℂ) := by
    simp only [s, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    rintro ⟨k, _, hk⟩
    exact hw₀ k (by linear_combination -hk)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp s.finite_toSet.isClosed.isOpen_compl w₀ hnot
  refine ⟨min ε 1, lt_min hε one_pos, fun w hw k hk ↦ ?_⟩
  have h1 : dist w w₀ < 1 := (Metric.mem_ball.mp hw).trans_le (min_le_right _ _)
  by_cases hkN : k < N
  · have hmem : w ∈ (s : Set ℂ) := by
      simp only [s, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
      exact ⟨k, hkN, by linear_combination -hk⟩
    exact hball (Metric.mem_ball.mpr ((Metric.mem_ball.mp hw).trans_le (min_le_left _ _))) hmem
  · have hk_ge : ‖w₀ + c‖ + 2 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast not_lt.mp hkN)
    have hnorm : ‖w + c‖ < ‖w₀ + c‖ + 1 := by
      have : w + c = (w₀ + c) + (w - w₀) := by ring
      rw [this]; calc ‖(w₀ + c) + (w - w₀)‖ ≤ ‖w₀ + c‖ + ‖w - w₀‖ := norm_add_le _ _
        _ < ‖w₀ + c‖ + 1 := by rw [← dist_eq_norm]; linarith
    have hk_norm : ‖w + c‖ = (k : ℝ) := by rw [hk, norm_neg, Complex.norm_natCast]
    linarith

private def poleFreeZ (a : ℂ) : Set ℂ :=
  {z : ℂ | (∀ k : ℕ, a + z ≠ -(k : ℂ)) ∧ (∀ k : ℕ, a - z ≠ -(k : ℂ))}

private def poleFreeA (z : ℂ) : Set ℂ :=
  {a : ℂ | a.re < 2 ∧ (∀ k : ℕ, a ≠ -(k : ℂ)) ∧ (∀ k : ℕ, 2 * a ≠ -(k : ℂ)) ∧
    (∀ k : ℕ, a + z ≠ -(k : ℂ)) ∧ (∀ k : ℕ, a - z ≠ -(k : ℂ))}

private lemma isOpen_poleFreeZ (a : ℂ) : IsOpen (poleFreeZ a) := by
  have h1 : IsOpen {z : ℂ | ∀ k : ℕ, z + a ≠ -(k : ℂ)} := isOpen_avoid_negNat a
  have h2 : IsOpen {z : ℂ | ∀ k : ℕ, (-z) + a ≠ -(k : ℂ)} :=
    (isOpen_avoid_negNat a).preimage continuous_neg
  convert h1.inter h2 using 1
  ext z
  simp only [poleFreeZ, Set.mem_ofPred_eq, mem_inter_iff]
  constructor <;> rintro ⟨ha1, ha2⟩ <;> exact ⟨fun k ↦ by simpa [add_comm] using ha1 k,
    fun k ↦ by simpa [sub_eq_add_neg, add_comm] using ha2 k⟩

private lemma isOpen_poleFreeA (z : ℂ) : IsOpen (poleFreeA z) := by
  have hre : IsOpen {a : ℂ | a.re < 2} := isOpen_lt Complex.continuous_re continuous_const
  have h1 : IsOpen {a : ℂ | ∀ k : ℕ, a + 0 ≠ -(k : ℂ)} := isOpen_avoid_negNat 0
  have h2 : IsOpen {a : ℂ | ∀ k : ℕ, 2 * a + 0 ≠ -(k : ℂ)} :=
    (isOpen_avoid_negNat 0).preimage (continuous_const.mul continuous_id)
  have h3 : IsOpen {a : ℂ | ∀ k : ℕ, a + z ≠ -(k : ℂ)} := isOpen_avoid_negNat z
  have h4 : IsOpen {a : ℂ | ∀ k : ℕ, a + (-z) ≠ -(k : ℂ)} := isOpen_avoid_negNat (-z)
  convert (((hre.inter h1).inter h2).inter h3).inter h4 using 1
  ext a
  simp only [poleFreeA, Set.mem_ofPred_eq, mem_inter_iff, add_zero, sub_eq_add_neg, and_assoc]

private lemma differentiableOn_eulerLimitRed_right {a : ℂ} (ha_re : a.re < 2) :
    DifferentiableOn ℂ (fun z ↦ eulerLimitRed a z) (poleFreeZ a) := by
  intro z₀ hz₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_poleFreeZ a) z₀ hz₀
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := lt_min hε one_pos
  have hsub : Metric.ball z₀ ε' ⊆ poleFreeZ a :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball
  let R : ℝ := max ‖a‖ (‖z₀‖ + 1)
  have hR : 0 ≤ R := le_trans (norm_nonneg a) (le_max_left _ _)
  let N₀ : ℕ := cutoffN R
  have hd_diff : ∀ k : ℕ, DifferentiableOn ℂ (fun z ↦ dRed a z k) (Metric.ball z₀ ε') := by
    intro k z hz
    simp_rw [dRed]
    have hmem := hsub hz
    have hsq : z ^ 2 - (a + (k : ℂ)) ^ 2 ≠ 0 := by
      have : z ^ 2 - (a + (k : ℂ)) ^ 2 = -((a + z + (k : ℂ)) * (a - z + (k : ℂ))) := by ring
      rw [this]
      exact neg_ne_zero.mpr (mul_ne_zero
        (fun h ↦ hmem.1 k (eq_neg_of_add_eq_zero_left h))
        (fun h ↦ hmem.2 k (eq_neg_of_add_eq_zero_left h)))
    have hden_diff : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ 2 - (a + (k : ℂ)) ^ 2) z :=
      (differentiableAt_id.pow 2).sub (differentiableAt_const ((a + (k : ℂ)) ^ 2))
    refine (DifferentiableAt.mul (differentiableAt_const _)
      ((differentiableAt_const _).div hden_diff hsq)).differentiableWithinAt
  have htail_diff : DifferentiableOn ℂ
      (fun z ↦ ∑' k : ℕ, (-1 : ℂ) ^ (k + N₀) * (dRed a z (k + N₀ + 1) - dRed a z (k + N₀)))
      (Metric.ball z₀ ε') := by
    have hu : Summable
        (fun k : ℕ ↦ dRedConst R * (8 * R + 20) * ((k + N₀ : ℕ) : ℝ) ^ (2 * a.re - 5)) :=
      ((summable_nat_add_iff N₀).mpr (Real.summable_nat_rpow.mpr (by linarith))).mul_left _
    refine Complex.differentiableOn_tsum_of_summable_norm hu
      (fun k ↦ ((hd_diff (k + N₀ + 1)).sub (hd_diff (k + N₀))).const_mul _) Metric.isOpen_ball
      fun k z hz ↦ ?_
    have hzR : ‖z‖ ≤ R := by
      have h1 : ‖z - z₀‖ < 1 := by
        rw [← dist_eq_norm]
        exact (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
      have h2 : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
        simpa [add_sub_cancel] using norm_add_le z₀ (z - z₀)
      exact (by linarith : ‖z‖ ≤ ‖z₀‖ + 1).trans (le_max_right _ _)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_dRed_sub_le hR (le_max_left _ _) hzR le_rfl (Nat.le_add_left N₀ k)
  have hfin_diff : DifferentiableOn ℂ
      (fun z ↦ ∑ k ∈ Finset.range N₀, (-1 : ℂ) ^ k * (dRed a z (k + 1) - dRed a z k))
      (Metric.ball z₀ ε') :=
    DifferentiableOn.fun_sum fun k _ ↦ ((hd_diff (k + 1)).sub (hd_diff k)).const_mul _
  have hall : DifferentiableOn ℂ (fun z ↦ eulerLimitRed a z) (Metric.ball z₀ ε') := by
    have hcomb :=
      ((hd_diff 0).neg.div_const 2).add ((hfin_diff.add htail_diff).const_mul (1 / 2 : ℂ))
    refine hcomb.congr fun z _ ↦ ?_
    dsimp only [eulerLimitRed]
    rw [← (summable_dRed_sub (z := z) ha_re).sum_add_tsum_nat_add N₀]
    rfl
  exact (hall.differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε'))).differentiableWithinAt

private lemma differentiableOn_eulerLimitRed_left (z : ℂ) :
    DifferentiableOn ℂ (fun a ↦ eulerLimitRed a z) (poleFreeA z) := by
  intro a₀ ha₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_poleFreeA z) a₀ ha₀
  let σ : ℝ := (a₀.re + 2) / 2
  have hσ2 : σ < 2 := by dsimp [σ]; linarith [ha₀.1]
  let ε' : ℝ := min ε (min 1 ((2 - a₀.re) / 2))
  have hε' : 0 < ε' := lt_min hε (lt_min one_pos (by linarith [ha₀.1]))
  have hsub : Metric.ball a₀ ε' ⊆ poleFreeA z :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball
  let R : ℝ := max (‖a₀‖ + 1) ‖z‖
  have hR : 0 ≤ R := le_trans (norm_nonneg z) (le_max_right _ _)
  let N₀ : ℕ := cutoffN R
  have hd_diff : ∀ k : ℕ, DifferentiableOn ℂ (fun a ↦ dRed a z k) (Metric.ball a₀ ε') := by
    intro k a ha
    simp_rw [dRed]
    have hmem := hsub ha
    have hG : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (2 * w + (k : ℂ))) a := by
      refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp a (by fun_prop)
      exact hmem.2.2.1 (m + k) (by push_cast; linear_combination hm)
    have hak : a + (k : ℂ) ≠ 0 := fun h ↦ hmem.2.1 k (eq_neg_of_add_eq_zero_left h)
    have hsq : z ^ 2 - (a + (k : ℂ)) ^ 2 ≠ 0 := by
      have : z ^ 2 - (a + (k : ℂ)) ^ 2 = -((a + z + (k : ℂ)) * (a - z + (k : ℂ))) := by ring
      rw [this]
      exact neg_ne_zero.mpr (mul_ne_zero
        (fun h ↦ hmem.2.2.2.1 k (eq_neg_of_add_eq_zero_left h))
        (fun h ↦ hmem.2.2.2.2 k (eq_neg_of_add_eq_zero_left h)))
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    refine (DifferentiableAt.mul
      (hG.div ((differentiableAt_id.add_const _).mul_const _) (mul_ne_zero hak hkf))
      ((differentiableAt_const _).div
        ((differentiableAt_const _).sub ((differentiableAt_id.add_const _).pow 2))
        hsq)).differentiableWithinAt
  have htail_diff : DifferentiableOn ℂ
      (fun a ↦ ∑' k : ℕ, (-1 : ℂ) ^ (k + N₀) * (dRed a z (k + N₀ + 1) - dRed a z (k + N₀)))
      (Metric.ball a₀ ε') := by
    have hu : Summable
        (fun k : ℕ ↦ dRedConst R * (8 * R + 20) * ((k + N₀ : ℕ) : ℝ) ^ (2 * σ - 5)) :=
      ((summable_nat_add_iff N₀).mpr (Real.summable_nat_rpow.mpr (by linarith))).mul_left _
    refine Complex.differentiableOn_tsum_of_summable_norm hu
      (fun k ↦ ((hd_diff (k + N₀ + 1)).sub (hd_diff (k + N₀))).const_mul _) Metric.isOpen_ball
      fun k a ha ↦ ?_
    have hdist : ‖a - a₀‖ < ε' := by simpa [dist_eq_norm] using Metric.mem_ball.mp ha
    have haR : ‖a‖ ≤ R := by
      have h1 : ‖a - a₀‖ < 1 := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : ‖a‖ ≤ ‖a₀‖ + ‖a - a₀‖ := by
        simpa [add_sub_cancel] using norm_add_le a₀ (a - a₀)
      exact (by linarith : ‖a‖ ≤ ‖a₀‖ + 1).trans (le_max_left _ _)
    have ha_re : a.re ≤ σ := by
      have h1 : ‖a - a₀‖ < (2 - a₀.re) / 2 :=
        hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := Complex.re_le_norm (a - a₀)
      rw [sub_re] at h2
      dsimp only [σ]; linarith
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_dRed_sub_le hR haR (le_max_right _ _) ha_re (Nat.le_add_left N₀ k)
  have hfin_diff : DifferentiableOn ℂ
      (fun a ↦ ∑ k ∈ Finset.range N₀, (-1 : ℂ) ^ k * (dRed a z (k + 1) - dRed a z k))
      (Metric.ball a₀ ε') :=
    DifferentiableOn.fun_sum fun k _ ↦ ((hd_diff (k + 1)).sub (hd_diff k)).const_mul _
  have hall : DifferentiableOn ℂ (fun a ↦ eulerLimitRed a z) (Metric.ball a₀ ε') := by
    have hcomb :=
      ((hd_diff 0).neg.div_const 2).add ((hfin_diff.add htail_diff).const_mul (1 / 2 : ℂ))
    refine hcomb.congr fun a ha ↦ ?_
    dsimp only [eulerLimitRed]
    rw [← (summable_dRed_sub (z := z) (hsub ha).1).sum_add_tsum_nat_add N₀]
    rfl
  exact (hall.differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε'))).differentiableWithinAt

private lemma eulerLimitRed_eq_Gamma_of_re_pos {a z : ℂ}
    (ha0 : 0 < a.re) (ha2 : a.re < 2) (hz : z ∈ poleFreeZ a) :
    Complex.Gamma a ^ 2 + z ^ 2 * eulerLimitRed a z =
      Complex.Gamma (a + z) * Complex.Gamma (a - z) := by
  let F : ℂ → ℂ := fun w ↦ Complex.Gamma a ^ 2 + w ^ 2 * eulerLimitRed a w
  let G : ℂ → ℂ := fun w ↦ Complex.Gamma (a + w) * Complex.Gamma (a - w)
  have hF_an : AnalyticOnNhd ℂ F (poleFreeZ a) := by
    refine DifferentiableOn.analyticOnNhd ?_ (isOpen_poleFreeZ a)
    exact (differentiableOn_const _).add
      ((differentiableOn_id.pow 2).mul (differentiableOn_eulerLimitRed_right ha2))
  have hG_an : AnalyticOnNhd ℂ G (poleFreeZ a) := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) (isOpen_poleFreeZ a)
    exact (((Complex.differentiableAt_Gamma _ hw.1).comp w (by fun_prop)).mul
      ((Complex.differentiableAt_Gamma _ hw.2).comp w (by fun_prop))).differentiableWithinAt
  have hconn : IsPreconnected (poleFreeZ a) := by
    let E : Set ℂ := Set.range (fun k : ℕ ↦ -(a + (k : ℂ))) ∪ Set.range (fun k : ℕ ↦ a + (k : ℂ))
    have hEq : poleFreeZ a = Set.univ \ E := by
      ext w
      simp only [poleFreeZ, E, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_union,
        Set.mem_range, true_and]
      constructor
      · rintro ⟨h1, h2⟩ (⟨k, hk⟩ | ⟨k, hk⟩)
        · exact h1 k (by linear_combination -hk)
        · exact h2 k (by linear_combination hk)
      · intro h
        refine ⟨fun k hk ↦ h (Or.inl ⟨k, by linear_combination -hk⟩),
          fun k hk ↦ h (Or.inr ⟨k, by linear_combination hk⟩)⟩
    rw [hEq]
    exact isPreconnected_sdiff_countable isOpen_univ convex_univ
      ((Set.countable_range _).union (Set.countable_range _))
  have h0_mem : (0 : ℂ) ∈ poleFreeZ a := by
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have h := congrArg Complex.re hk; simp at h; linarith [Nat.cast_nonneg (α := ℝ) k]
    · have h := congrArg Complex.re hk; simp at h; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hev : F =ᶠ[𝓝 (0 : ℂ)] G := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) ha0] with w hw
    have hw_re : |w.re| < a.re :=
      (Complex.abs_re_le_norm w).trans_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hw)
    have hre1 : 0 < (a + w).re := by simp; linarith [(abs_lt.mp hw_re).1]
    have hre2 : 0 < (a - w).re := by simp; linarith [(abs_lt.mp hw_re).2]
    exact eulerLimitRed_eq_of_re_pos ha0 ha2 hre1 hre2
  exact hF_an.eqOn_of_preconnected_of_eventuallyEq hG_an hconn h0_mem hev hz

private lemma eulerLimitRed_eq_Gamma {a z : ℂ}
    (ha_re : a.re < 2) (ha : ∀ k : ℕ, a ≠ -(k : ℂ)) (h2a : ∀ k : ℕ, 2 * a ≠ -(k : ℂ))
    (haz_add : ∀ k : ℕ, a + z ≠ -(k : ℂ)) (haz_sub : ∀ k : ℕ, a - z ≠ -(k : ℂ)) :
    Complex.Gamma a ^ 2 + z ^ 2 * eulerLimitRed a z =
      Complex.Gamma (a + z) * Complex.Gamma (a - z) := by
  let F : ℂ → ℂ := fun w ↦ Complex.Gamma w ^ 2 + z ^ 2 * eulerLimitRed w z
  let G : ℂ → ℂ := fun w ↦ Complex.Gamma (w + z) * Complex.Gamma (w - z)
  have hF_an : AnalyticOnNhd ℂ F (poleFreeA z) := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) (isOpen_poleFreeA z)
    exact ((((Complex.differentiableAt_Gamma _ hw.2.1).pow 2).differentiableWithinAt).add
      (((differentiableOn_eulerLimitRed_left z) w hw).const_mul _))
  have hG_an : AnalyticOnNhd ℂ G (poleFreeA z) := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) (isOpen_poleFreeA z)
    exact (((Complex.differentiableAt_Gamma _ hw.2.2.2.1).comp w (by fun_prop)).mul
      ((Complex.differentiableAt_Gamma _ hw.2.2.2.2).comp w (by fun_prop))).differentiableWithinAt
  have hconn : IsPreconnected (poleFreeA z) := by
    let E : Set ℂ :=
      Set.range (fun k : ℕ ↦ -(k : ℂ)) ∪ Set.range (fun k : ℕ ↦ -(k : ℂ) / 2) ∪
      Set.range (fun k : ℕ ↦ -(k : ℂ) - z) ∪ Set.range (fun k : ℕ ↦ -(k : ℂ) + z)
    have hEq : poleFreeA z = {w : ℂ | w.re < 2} \ E := by
      ext w
      simp only [poleFreeA, E, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_union, Set.mem_range]
      constructor
      · rintro ⟨hre, h1, h2, h3, h4⟩
        refine ⟨hre, ?_⟩
        rintro (((⟨k, hk⟩ | ⟨k, hk⟩) | ⟨k, hk⟩) | ⟨k, hk⟩)
        · exact h1 k hk.symm
        · exact h2 k (by linear_combination -2 * hk)
        · exact h3 k (by linear_combination -hk)
        · exact h4 k (by linear_combination -hk)
      · rintro ⟨hre, hnot⟩
        refine ⟨hre, fun k hk ↦ hnot (Or.inl (Or.inl (Or.inl ⟨k, hk.symm⟩))),
          fun k hk ↦ hnot (Or.inl (Or.inl (Or.inr ⟨k, by linear_combination -hk / 2⟩))),
          fun k hk ↦ hnot (Or.inl (Or.inr ⟨k, by linear_combination -hk⟩)),
          fun k hk ↦ hnot (Or.inr ⟨k, by linear_combination -hk⟩)⟩
    rw [hEq]
    have hconv : Convex ℝ {w : ℂ | w.re < 2} := fun x hx y hy c d hc hd hcd ↦ by
      simp only [Set.mem_ofPred_eq, add_re, smul_re, smul_eq_mul] at hx hy ⊢
      have h1 : c * x.re ≤ c * 2 := mul_le_mul_of_nonneg_left hx.le hc
      have h2 : d * y.re ≤ d * 2 := mul_le_mul_of_nonneg_left hy.le hd
      rcases lt_or_eq_of_le hc with hc_pos | rfl
      · have h1' : c * x.re < c * 2 := mul_lt_mul_of_pos_left hx hc_pos
        linarith
      · have hd1 : d = 1 := by linarith
        subst hd1; linarith
    exact isPreconnected_sdiff_countable (isOpen_lt Complex.continuous_re continuous_const) hconv
      ((((Set.countable_range _).union (Set.countable_range _)).union
        (Set.countable_range _)).union (Set.countable_range _))
  let a₀ : ℂ := 1 + ((|z.im| + 1 : ℝ) : ℂ) * Complex.I
  have hball_ok : ∀ w ∈ Metric.ball a₀ (1 / 2),
      0 < w.re ∧ w.re < 2 ∧ w ∈ poleFreeA z := by
    intro w hw
    have hdist : ‖w - a₀‖ < 1 / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have hre_diff : |w.re - 1| < 1 / 2 := by
      have h := Complex.abs_re_le_norm (w - a₀)
      simpa [a₀, sub_re] using h.trans_lt hdist
    have him_diff : |w.im - (|z.im| + 1)| < 1 / 2 := by
      have h := Complex.abs_im_le_norm (w - a₀)
      simpa [a₀, sub_im] using h.trans_lt hdist
    have hre0 : 0 < w.re := by linarith [(abs_lt.mp hre_diff).1]
    have hre2 : w.re < 2 := by linarith [(abs_lt.mp hre_diff).2]
    have him_pos : 0 < w.im := by linarith [(abs_lt.mp him_diff).1, abs_nonneg z.im]
    have him1 : 0 < (w + z).im := by
      simp only [add_im]; linarith [(abs_lt.mp him_diff).1, neg_abs_le z.im]
    have him2 : 0 < (w - z).im := by
      simp only [sub_im]; linarith [(abs_lt.mp him_diff).1, le_abs_self z.im]
    refine ⟨hre0, hre2, hre2, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have h := congrArg Complex.im hk; simp at h; linarith
    · have h := congrArg Complex.im hk; simp at h; linarith
    · have h := congrArg Complex.im hk
      have hneg : (-(k : ℂ)).im = 0 := by simp
      linarith
    · have h := congrArg Complex.im hk
      have hneg : (-(k : ℂ)).im = 0 := by simp
      linarith
  have ha₀_mem : a₀ ∈ poleFreeA z := (hball_ok a₀ (Metric.mem_ball_self (by norm_num))).2.2
  have hev : F =ᶠ[𝓝 a₀] G := by
    filter_upwards [Metric.ball_mem_nhds a₀ (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    obtain ⟨h0, h2, hmem⟩ := hball_ok w hw
    exact eulerLimitRed_eq_Gamma_of_re_pos h0 h2 ⟨hmem.2.2.2.1, hmem.2.2.2.2⟩
  exact hF_an.eqOn_of_preconnected_of_eventuallyEq hG_an hconn ha₀_mem hev
    ⟨ha_re, ha, h2a, haz_add, haz_sub⟩

public section

/-- Partial-sum convergence of the Gamma partial fraction decomposition: for all
$a, z \in \mathbb{C}$ with $\mathrm{Re}(a) < 2$ and $a, 2a, a \pm z \notin \mathbb{Z}_{\le 0}$,
$$\lim_{N \to \infty} \left(\Gamma(a)^2 + \sum_{k=0}^{N-1} t_k(a, z)\right) =
  \Gamma(a + z)\Gamma(a - z).$$ -/
theorem tendsto_sum_gammaPfdTerm {a z : ℂ}
    (ha_re : a.re < 2) (ha : ∀ k : ℕ, a ≠ -(k : ℂ)) (h2a : ∀ k : ℕ, 2 * a ≠ -(k : ℂ))
    (haz_add : ∀ k : ℕ, a + z ≠ -(k : ℂ)) (haz_sub : ∀ k : ℕ, a - z ≠ -(k : ℂ)) :
    Filter.Tendsto
      (fun N : ℕ ↦ Complex.Gamma a ^ 2 + ∑ k ∈ Finset.range N, gammaPfdTerm a z k)
      Filter.atTop (nhds (Complex.Gamma (a + z) * Complex.Gamma (a - z))) := by
  have hlim := ((tendsto_sum_dRed_eulerLimitRed (z := z) ha_re).const_mul (z ^ 2)).const_add
    (Complex.Gamma a ^ 2)
  rw [eulerLimitRed_eq_Gamma ha_re ha h2a haz_add haz_sub] at hlim
  refine hlim.congr fun N ↦ ?_
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ (gammaPfdTerm_eq_sq_mul_dRed a z k).symm

/-- Unconditional `HasSum` Gamma partial fraction decomposition: when $\mathrm{Re}(a) < \frac{3}{2}$
and $a, 2a, a \pm z \notin \mathbb{Z}_{\le 0}$, the partial fraction series converges
unconditionally to $\Gamma(a + z)\Gamma(a - z) - \Gamma(a)^2$. -/
theorem hasSum_gammaPfdTerm {a z : ℂ}
    (ha_re : a.re < 3 / 2) (ha : ∀ k : ℕ, a ≠ -(k : ℂ)) (h2a : ∀ k : ℕ, 2 * a ≠ -(k : ℂ))
    (haz_add : ∀ k : ℕ, a + z ≠ -(k : ℂ)) (haz_sub : ∀ k : ℕ, a - z ≠ -(k : ℂ)) :
    HasSum (gammaPfdTerm a z)
      (Complex.Gamma (a + z) * Complex.Gamma (a - z) - Complex.Gamma a ^ 2) := by
  let R : ℝ := max ‖a‖ ‖z‖
  have hR : 0 ≤ R := le_trans (norm_nonneg a) (le_max_left _ _)
  have hdom : Summable (fun k : ℕ ↦ ‖z ^ 2‖ * (dRedConst R * (k : ℝ) ^ (2 * a.re - 4))) :=
    ((Real.summable_nat_rpow.mpr (by linarith)).mul_left (dRedConst R)).mul_left _
  have hsumm : Summable (gammaPfdTerm a z) := by
    refine hdom.of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop (cutoffN R)] with k hk
    rw [gammaPfdTerm_eq_sq_mul_dRed, norm_mul, norm_mul, norm_pow (-1 : ℂ) (k + 1),
      norm_neg, norm_one, one_pow, one_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_dRed_le hR (le_max_left _ _) (le_max_right _ _) le_rfl hk) (norm_nonneg (z ^ 2))
  have ht := (tendsto_sum_gammaPfdTerm (by linarith) ha h2a haz_add haz_sub).sub_const
    (Complex.Gamma a ^ 2)
  have ht' : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, gammaPfdTerm a z k) atTop
      (𝓝 (Complex.Gamma (a + z) * Complex.Gamma (a - z) - Complex.Gamma a ^ 2)) := by
    simpa [add_sub_cancel_left] using ht
  have heq := tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat ht'
  rw [← heq]
  exact hsumm.hasSum

/-- Unconditional `tsum` Gamma partial fraction decomposition: for $\mathrm{Re}(a) < \frac{3}{2}$
and $a, 2a, a \pm z \notin \mathbb{Z}_{\le 0}$,
$$\Gamma(a + z)\Gamma(a - z) = \Gamma(a)^2 + \sum_{k=0}^\infty t_k(a, z).$$ -/
theorem Gamma_add_mul_Gamma_sub_eq_tsum {a z : ℂ}
    (ha_re : a.re < 3 / 2) (ha : ∀ k : ℕ, a ≠ -(k : ℂ)) (h2a : ∀ k : ℕ, 2 * a ≠ -(k : ℂ))
    (haz_add : ∀ k : ℕ, a + z ≠ -(k : ℂ)) (haz_sub : ∀ k : ℕ, a - z ≠ -(k : ℂ)) :
    Complex.Gamma (a + z) * Complex.Gamma (a - z) =
      Complex.Gamma a ^ 2 + ∑' k : ℕ, gammaPfdTerm a z k := by
  rw [(hasSum_gammaPfdTerm ha_re ha h2a haz_add haz_sub).tsum_eq]
  ring

private lemma hasDerivAt_digamma_eq_tsum {a : ℂ} (ha : ∀ k : ℕ, a ≠ -(k : ℂ)) :
    HasDerivAt Complex.digamma (∑' k : ℕ, ((a + (k : ℂ)) ^ 2)⁻¹) a := by
  have hopen : IsOpen {s : ℂ | ∀ k : ℕ, s + 0 ≠ -(k : ℂ)} := isOpen_avoid_negNat 0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen a (by simpa using ha)
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := lt_min hε one_pos
  have hsub : Metric.ball a ε' ⊆ {s : ℂ | ∀ k : ℕ, s ≠ -(k : ℂ)} := fun s hs k ↦ by
    simpa using hball (Metric.ball_subset_ball (min_le_left _ _) hs) k
  let N₀ : ℕ := max 2 ⌈2 * (‖a‖ + 2)⌉₊
  let g : ℕ → ℂ → ℂ := fun k s ↦ 1 / ((k : ℂ) + 1) - 1 / (s + (k : ℂ))
  have hg_deriv : ∀ (k : ℕ) (s : ℂ), s ∈ Metric.ball a ε' →
      HasDerivAt (g k) (((s + (k : ℂ)) ^ 2)⁻¹) s := by
    intro k s hs
    have hsk : s + (k : ℂ) ≠ 0 := fun h ↦ hsub hs k (eq_neg_of_add_eq_zero_left h)
    have h1 := ((hasDerivAt_id s).add_const (k : ℂ)).inv hsk
    have h2 : HasDerivAt (fun x : ℂ ↦ 1 / ((k : ℂ) + 1) - (x + (k : ℂ))⁻¹)
        (0 - -1 / (s + (k : ℂ)) ^ 2) s :=
      (hasDerivAt_const s (1 / ((k : ℂ) + 1))).sub h1
    have hfn : (fun x : ℂ ↦ 1 / ((k : ℂ) + 1) - (x + (k : ℂ))⁻¹) = g k := by
      ext x; simp [g, one_div]
    rw [hfn] at h2
    exact h2.congr_deriv (by ring)
  have hg_bound : ∀ (k : ℕ) (s : ℂ), s ∈ Metric.ball a ε' →
      ‖g (k + N₀) s‖ ≤ 2 * (‖a‖ + 2) / ((k + N₀ : ℕ) : ℝ) ^ 2 := by
    intro k s hs
    have hs_dist : ‖s - a‖ < 1 := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hs).trans_le (min_le_right _ _)
    have hs_norm : ‖s‖ ≤ ‖a‖ + 1 := by
      have := norm_add_le a (s - a); simpa [add_sub_cancel] using this.trans (by linarith)
    have hn_ge : 2 * (‖a‖ + 2) ≤ ((k + N₀ : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans (Nat.le_add_left N₀ k))
    have hn_pos : (0 : ℝ) < ((k + N₀ : ℕ) : ℝ) := by linarith [norm_nonneg a]
    have hsk_ge : ((k + N₀ : ℕ) : ℝ) / 2 ≤ ‖s + ((k + N₀ : ℕ) : ℂ)‖ := by
      have htri : ‖((k + N₀ : ℕ) : ℂ)‖ - ‖s‖ ≤ ‖((k + N₀ : ℕ) : ℂ) + s‖ :=
        norm_sub_le_norm_add ((k + N₀ : ℕ) : ℂ) s
      rw [Complex.norm_natCast, add_comm ((k + N₀ : ℕ) : ℂ) s] at htri
      linarith
    have hsk_ne : s + ((k + N₀ : ℕ) : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
    have hn1_ne : ((k + N₀ : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + N₀)
    have heq : g (k + N₀) s =
        (s - 1) / ((((k + N₀ : ℕ) : ℂ) + 1) * (s + ((k + N₀ : ℕ) : ℂ))) := by
      dsimp only [g]; field_simp [hn1_ne, hsk_ne]; ring
    rw [heq, norm_div, norm_mul]
    have hnum : ‖s - 1‖ ≤ ‖a‖ + 2 := by
      calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖a‖ + 2 := by rw [norm_one]; linarith
    have hden1 : ((k + N₀ : ℕ) : ℝ) ≤ ‖((k + N₀ : ℕ) : ℂ) + 1‖ := by
      rw [show ((k + N₀ : ℕ) : ℂ) + 1 = ((k + N₀ + 1 : ℕ) : ℂ) by push_cast; ring,
        Complex.norm_natCast]
      push_cast; linarith
    calc
      ‖s - 1‖ / (‖((k + N₀ : ℕ) : ℂ) + 1‖ * ‖s + ((k + N₀ : ℕ) : ℂ)‖)
          ≤ (‖a‖ + 2) / (((k + N₀ : ℕ) : ℝ) * (((k + N₀ : ℕ) : ℝ) / 2)) := by gcongr
      _ = 2 * (‖a‖ + 2) / ((k + N₀ : ℕ) : ℝ) ^ 2 := by field_simp [hn_pos.ne']
  have hu : Summable (fun k : ℕ ↦ 2 * (‖a‖ + 2) / ((k + N₀ : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff N₀).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left
      (2 * (‖a‖ + 2)) |>.congr fun k ↦ by rw [mul_div_assoc', mul_one]
  have htail_sum := Complex.hasSum_deriv_of_summable_norm
    (F := fun k s ↦ g (k + N₀) s) (U := Metric.ball a ε') (z := a) hu
    (fun k s hs ↦ (hg_deriv (k + N₀) s hs).differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball hg_bound (Metric.mem_ball_self hε')
  have htail_diff : DifferentiableAt ℂ (fun s ↦ ∑' k : ℕ, g (k + N₀) s) a := by
    have hdo := Complex.differentiableOn_tsum_of_summable_norm
      (F := fun k s ↦ g (k + N₀) s) (U := Metric.ball a ε') hu
      (fun k s hs ↦ (hg_deriv (k + N₀) s hs).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball hg_bound
    exact hdo.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε'))
  have htail_deriv_eq : deriv (fun s ↦ ∑' k : ℕ, g (k + N₀) s) a =
      ∑' k : ℕ, ((a + ((k + N₀ : ℕ) : ℂ)) ^ 2)⁻¹ := by
    rw [← htail_sum.tsum_eq]
    refine tsum_congr fun k ↦ (hg_deriv (k + N₀) a (Metric.mem_ball_self hε')).deriv
  have hsum_all : Summable (fun k : ℕ ↦ ((a + (k : ℂ)) ^ 2)⁻¹) := by
    rw [← summable_nat_add_iff N₀]
    refine htail_sum.summable.congr fun k ↦ (hg_deriv (k + N₀) a (Metric.mem_ball_self hε')).deriv
  have hfin_deriv : HasDerivAt (fun s ↦ ∑ k ∈ Finset.range N₀, g k s)
      (∑ k ∈ Finset.range N₀, ((a + (k : ℂ)) ^ 2)⁻¹) a :=
    HasDerivAt.fun_sum fun k _ ↦ hg_deriv k a (Metric.mem_ball_self hε')
  have hcomb : HasDerivAt
      (fun s ↦ (-Real.eulerMascheroniConstant : ℂ) +
        ((∑ k ∈ Finset.range N₀, g k s) + ∑' k : ℕ, g (k + N₀) s))
      (∑' k : ℕ, ((a + (k : ℂ)) ^ 2)⁻¹) a := by
    have h := (hfin_deriv.add (htail_diff.hasDerivAt.congr_deriv htail_deriv_eq)).const_add
      (-Real.eulerMascheroniConstant : ℂ)
    rwa [hsum_all.sum_add_tsum_nat_add N₀] at h
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds a hε'] with s hs
  rw [Complex.digamma_eq_gaussSeries (hsub hs),
    ← (Complex.summable_gaussSeries s).sum_add_tsum_nat_add N₀]

private lemma eulerLimitRed_zero_eq {a : ℂ}
    (ha_re : a.re < 2) (ha : ∀ k : ℕ, a ≠ -(k : ℂ)) (h2a : ∀ k : ℕ, 2 * a ≠ -(k : ℂ)) :
    eulerLimitRed a 0 = Complex.Gamma a ^ 2 * ∑' k : ℕ, ((a + (k : ℂ)) ^ 2)⁻¹ := by
  have h0_mem : (0 : ℂ) ∈ poleFreeZ a := ⟨by simpa using ha, by simpa using ha⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_poleFreeZ a) 0 h0_mem
  let g : ℂ → ℂ := fun z ↦ Complex.Gamma (a + z) * Complex.Gamma (a - z)
  let h : ℂ → ℂ := fun z ↦ eulerLimitRed a z
  have hball_eq : ∀ z ∈ Metric.ball (0 : ℂ) ε, g z = Complex.Gamma a ^ 2 + z ^ 2 * h z := by
    intro z hz
    have hz' := hball hz
    exact (eulerLimitRed_eq_Gamma ha_re ha h2a hz'.1 hz'.2).symm
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) ε) :=
    (differentiableOn_eulerLimitRed_right ha_re).mono hball
  have hh_an : AnalyticAt ℂ h 0 := hh_diff.analyticAt (Metric.ball_mem_nhds 0 hε)
  have hdg1 : ∀ᶠ z in 𝓝 (0 : ℂ), deriv g z = z * (2 * h z + z * deriv h z) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with z hz
    have hev : g =ᶠ[𝓝 z] fun w ↦ Complex.Gamma a ^ 2 + w ^ 2 * h w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw using hball_eq w hw
    rw [hev.deriv_eq]
    have hhz : HasDerivAt h (deriv h z) z :=
      (hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    have hd := (((hasDerivAt_id z).pow 2).mul hhz).const_add (Complex.Gamma a ^ 2)
    have hd' : HasDerivAt (fun w : ℂ ↦ Complex.Gamma a ^ 2 + w ^ 2 * h w)
        ((↑2 * z ^ (2 - 1) * 1) * h z + z ^ 2 * deriv h z) z :=
      hd
    rw [hd'.deriv]; ring
  have hdd1 : HasDerivAt (deriv g) (2 * h 0) 0 := by
    let k : ℂ → ℂ := fun z ↦ 2 * h z + z * deriv h z
    have hk_cont : ContinuousAt k 0 :=
      (continuousAt_const.mul hh_an.continuousAt).add (continuousAt_id.mul hh_an.deriv.continuousAt)
    have hzk : HasDerivAt (fun z ↦ z * k z) (k 0) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h1 : Tendsto k (𝓝[≠] (0 : ℂ)) (𝓝 (k 0)) := hk_cont.tendsto.mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [smul_eq_mul, zero_add, zero_mul, sub_zero,
        inv_mul_cancel_left₀ (Set.mem_compl_singleton_iff.mp hz)]
    have hk0 : k 0 = 2 * h 0 := by simp [k]
    rw [hk0] at hzk
    exact hzk.congr_of_eventuallyEq hdg1
  have hdg2 : ∀ᶠ z in 𝓝 (0 : ℂ),
      deriv g z = g z * (Complex.digamma (a + z) - Complex.digamma (a - z)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with z hz
    have hz' := hball hz
    have hd1 : HasDerivAt (fun w ↦ Complex.Gamma (a + w))
        (Complex.Gamma (a + z) * Complex.digamma (a + z)) z := by
      have hG := (Complex.differentiableAt_Gamma _ hz'.1).hasDerivAt.comp z
        ((hasDerivAt_id z).const_add a)
      refine hG.congr_deriv ?_
      rw [mul_one, Complex.digamma_def, logDeriv_apply,
        mul_div_cancel₀ _ (Complex.Gamma_ne_zero hz'.1)]
    have hd2 : HasDerivAt (fun w ↦ Complex.Gamma (a - w))
        (-(Complex.Gamma (a - z) * Complex.digamma (a - z))) z := by
      have hG := (Complex.differentiableAt_Gamma _ hz'.2).hasDerivAt.comp z
        ((hasDerivAt_id z).const_sub a)
      refine hG.congr_deriv ?_
      rw [Complex.digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Complex.Gamma_ne_zero hz'.2)]
      ring
    have hmul : HasDerivAt g
        ((Complex.Gamma (a + z) * Complex.digamma (a + z)) * Complex.Gamma (a - z) +
          Complex.Gamma (a + z) * (-(Complex.Gamma (a - z) * Complex.digamma (a - z)))) z :=
      hd1.mul hd2
    rw [hmul.deriv]
    dsimp only [g]; ring
  have hdd2 : HasDerivAt (deriv g)
      (2 * Complex.Gamma a ^ 2 * ∑' k : ℕ, ((a + (k : ℂ)) ^ 2)⁻¹) 0 := by
    have hg0 : g 0 = Complex.Gamma a ^ 2 := by simp [g, sq]
    have hg_diff : HasDerivAt g (deriv g 0) 0 := by
      have hev : g =ᶠ[𝓝 (0 : ℂ)] fun w ↦ Complex.Gamma a ^ 2 + w ^ 2 * h w := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with w hw using hball_eq w hw
      have hd := (((hasDerivAt_id (0 : ℂ)).pow 2).mul hh_an.differentiableAt.hasDerivAt).const_add
        (Complex.Gamma a ^ 2)
      exact (hd.congr_of_eventuallyEq hev).differentiableAt.hasDerivAt
    have hpsi1 : HasDerivAt (fun w : ℂ ↦ Complex.digamma (a + w))
        (∑' k : ℕ, ((a + (k : ℂ)) ^ 2)⁻¹) 0 := by
      have h1 : HasDerivAt (fun w : ℂ ↦ a + w) 1 (0 : ℂ) := (hasDerivAt_id (0 : ℂ)).const_add a
      have h2 := (hasDerivAt_digamma_eq_tsum ha).comp_of_eq (0 : ℂ) h1 (by simp)
      rw [mul_one] at h2
      exact h2
    have hpsi2 : HasDerivAt (fun w : ℂ ↦ Complex.digamma (a - w))
        (-(∑' k : ℕ, ((a + (k : ℂ)) ^ 2)⁻¹)) 0 := by
      have h1 : HasDerivAt (fun w : ℂ ↦ a - w) (-1) (0 : ℂ) := (hasDerivAt_id (0 : ℂ)).const_sub a
      have h2 := (hasDerivAt_digamma_eq_tsum ha).comp_of_eq (0 : ℂ) h1 (by simp)
      rw [mul_neg_one] at h2
      exact h2
    have hprod := hg_diff.mul (hpsi1.sub hpsi2)
    refine (hprod.congr_of_eventuallyEq hdg2).congr_deriv ?_
    rw [hg0]; simp; ring
  have heq := hdd1.unique hdd2
  linear_combination (1 / 2 : ℂ) * heq

/-- Partial-sum reciprocal-squares identity: for $\mathrm{Re}(a) < 2$ and
$a, 2a \notin \mathbb{Z}_{\le 0}$,
$$\lim_{N \to \infty} \left(-2 \sum_{k=0}^{N-1}
  \frac{(-1)^{k+1} \Gamma(2a + k)}{\Gamma(a)^2 k! (a + k)^3}\right) =
  \sum_{k=0}^\infty \frac{1}{(a + k)^2}.$$ -/
theorem tendsto_sum_inv_add_sq_eq {a : ℂ}
    (ha_re : a.re < 2) (ha : ∀ k : ℕ, a ≠ -(k : ℂ)) (h2a : ∀ k : ℕ, 2 * a ≠ -(k : ℂ)) :
    Filter.Tendsto
      (fun N : ℕ ↦ -2 * ∑ k ∈ Finset.range N,
        (-1 : ℂ) ^ (k + 1) * Complex.Gamma (2 * a + (k : ℂ)) /
          (Complex.Gamma a ^ 2 * (k.factorial : ℂ) * (a + (k : ℂ)) ^ 3))
      Filter.atTop (nhds (∑' k : ℕ, ((a + (k : ℂ)) ^ 2)⁻¹)) := by
  have hGa : Complex.Gamma a ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.Gamma_ne_zero ha)
  have hlim := (tendsto_sum_dRed_eulerLimitRed (z := 0) ha_re).div_const (Complex.Gamma a ^ 2)
  rw [eulerLimitRed_zero_eq ha_re ha h2a, mul_div_cancel_left₀ _ hGa] at hlim
  refine hlim.congr fun N ↦ ?_
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dRed]
  have hak : a + (k : ℂ) ≠ 0 := fun h ↦ ha k (eq_neg_of_add_eq_zero_left h)
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hGa, hak, hkf]
  ring

/-- Unconditional `HasSum` reciprocal-squares identity: when $\mathrm{Re}(a) < \frac{3}{2}$ and
$a, 2a \notin \mathbb{Z}_{\le 0}$, the series in `Complex.tendsto_sum_inv_add_sq_eq` converges
unconditionally to $\sum_{k=0}^\infty (a + k)^{-2}$. -/
theorem hasSum_inv_add_sq_eq {a : ℂ}
    (ha_re : a.re < 3 / 2) (ha : ∀ k : ℕ, a ≠ -(k : ℂ)) (h2a : ∀ k : ℕ, 2 * a ≠ -(k : ℂ)) :
    HasSum
      (fun k : ℕ ↦ -2 * ((-1 : ℂ) ^ (k + 1) * Complex.Gamma (2 * a + (k : ℂ)) /
        (Complex.Gamma a ^ 2 * (k.factorial : ℂ) * (a + (k : ℂ)) ^ 3)))
      (∑' k : ℕ, ((a + (k : ℂ)) ^ 2)⁻¹) := by
  have hGa : Complex.Gamma a ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.Gamma_ne_zero ha)
  have hdom : Summable
      (fun k : ℕ ↦ ‖(Complex.Gamma a ^ 2)⁻¹‖ * (dRedConst ‖a‖ * (k : ℝ) ^ (2 * a.re - 4))) :=
    ((Real.summable_nat_rpow.mpr (by linarith)).mul_left (dRedConst ‖a‖)).mul_left _
  have hsumm : Summable (fun k : ℕ ↦ (-1 : ℂ) ^ (k + 1) * dRed a 0 k / Complex.Gamma a ^ 2) := by
    refine hdom.of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop (cutoffN ‖a‖)] with k hk
    rw [div_eq_inv_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_dRed_le (norm_nonneg a) le_rfl (by simp) le_rfl hk) (norm_nonneg _)
  have hsumm' : Summable (fun k : ℕ ↦
      -2 * ((-1 : ℂ) ^ (k + 1) * Complex.Gamma (2 * a + (k : ℂ)) /
        (Complex.Gamma a ^ 2 * (k.factorial : ℂ) * (a + (k : ℂ)) ^ 3))) := by
    refine hsumm.congr fun k ↦ ?_
    rw [dRed]
    have hak : a + (k : ℂ) ≠ 0 := fun h ↦ ha k (eq_neg_of_add_eq_zero_left h)
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hGa, hak, hkf]
    ring
  have ht := tendsto_sum_inv_add_sq_eq (by linarith) ha h2a
  have ht' : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      -2 * ((-1 : ℂ) ^ (k + 1) * Complex.Gamma (2 * a + (k : ℂ)) /
        (Complex.Gamma a ^ 2 * (k.factorial : ℂ) * (a + (k : ℂ)) ^ 3)))
      atTop (𝓝 (∑' k : ℕ, ((a + (k : ℂ)) ^ 2)⁻¹)) := by
    simpa [Finset.mul_sum] using ht
  rw [← tendsto_nhds_unique hsumm'.hasSum.tendsto_sum_nat ht']
  exact hsumm'.hasSum

end

end Complex
