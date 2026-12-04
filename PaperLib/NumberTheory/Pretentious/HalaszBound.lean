module

public import PaperLib.NumberTheory.DirichletCharacter.PrimitiveCount
public import PaperLib.NumberTheory.Pretentious.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.LFunctions.DirichletSmoothedExplicit
import PaperLib.NumberTheory.Pretentious.Convergence
import PaperLib.NumberTheory.Pretentious.ZetaBound
import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.DirichletCharacter.PartialSum

/-!
# Halász-Type Bounds for Dirichlet L-Functions and Twisted Harmonic Sums

Layer 3 analytic estimates used in the Granville–Soundararajan / Granville–Mangerel pretentious
Pólya–Vinogradov reduction:
* `Pretentious.norm_LFunction_le_log_level_add_log_norm`: for a nonprincipal character
  $\psi \pmod Q$ and $1 < \Re(s) \le 2$, $\|L(\psi, s)\| \le \log Q + \log(1 + \|s\|) + 10$.
* `Pretentious.norm_sum_Icc_div_le_of_LFunction_bound`: Riesz-mean Perron bound relating
  $\bigl\|\sum_{1 \le n \le N'} \frac{\psi(n)}{n}\bigr\|$ to
  $\sup_{|t| \le T_0} \|L(\psi, 1 + 1/\log N' + it)\|$.
* `Pretentious.card_halasz_exceptional_le` and
  `Pretentious.norm_LFunction_le_of_not_halasz_exceptional`: Halász exceptional-set cardinality
  bound ($|S| \le 800$) via Cauchy–Schwarz and L-function repulsion off $S$.

## Main declarations

* `Pretentious.norm_LFunction_le_log_level_add_log_norm`
* `Pretentious.norm_sum_Icc_div_le_of_LFunction_bound`
* `Pretentious.card_halasz_exceptional_le`
* `Pretentious.norm_LFunction_le_of_not_halasz_exceptional`
-/

@[expose] public section

open Complex Real Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace Pretentious

private lemma abel_sum_Icc_eq {N M : ℕ} (hNM : N < M) (a : ℕ → ℂ) (b : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc (N + 1) M, a n * b n =
      a M * (∑ n ∈ Finset.Icc (N + 1) M, b n) +
        ∑ n ∈ Finset.Ico (N + 1) M, (a n - a (n + 1)) * (∑ j ∈ Finset.Icc (N + 1) n, b j) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = N + 1 + k := ⟨M - (N + 1), by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc (N + 1) (N + 1 + (k + 1)) =
        insert (N + 1 + k + 1) (Finset.Icc (N + 1) (N + 1 + k)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico (N + 1) (N + 1 + (k + 1)) =
        insert (N + 1 + k) (Finset.Ico (N + 1) (N + 1 + k)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hIco,
      Finset.sum_insert (by simp), ih (by omega), show N + 1 + (k + 1) = N + 1 + k + 1 by omega]
    ring

/-- **Uniform half-plane `L`-function upper bound** for a nonprincipal Dirichlet character
$\psi \pmod Q$ on $1 < \Re(s)$:
$\|L(\psi, s)\| \le \log Q + \log(1 + \|s\|) + 10$. -/
theorem norm_LFunction_le_log_level_add_log_norm {Q : ℕ} [NeZero Q]
    {ψ : DirichletCharacter ℂ Q} (hψ : ψ ≠ 1) {s : ℂ} (hs1 : 1 < s.re) :
    ‖ψ.LFunction s‖ ≤ Real.log Q + Real.log (1 + ‖s‖) + 10 := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have hs_norm_gt1 : 1 < ‖s‖ := hs1.trans_le (Complex.re_le_norm s)
  let X : ℕ := max 1 ⌈(Q : ℝ) * ‖s‖⌉₊
  have hX1 : 1 ≤ X := le_max_left 1 _
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr hX1
  have hQX : (Q : ℝ) * ‖s‖ ≤ X := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hQX1 : (Q : ℝ) ≤ X := by nlinarith
  have hX_le : (X : ℝ) ≤ (Q : ℝ) * (1 + ‖s‖) := by
    have hceil : (⌈(Q : ℝ) * ‖s‖⌉₊ : ℝ) < (Q : ℝ) * ‖s‖ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast NeZero.pos Q
    rcases le_total 1 ⌈(Q : ℝ) * ‖s‖⌉₊ with hle | hle
    · rw [show X = ⌈(Q : ℝ) * ‖s‖⌉₊ from max_eq_right hle]; nlinarith
    · have hX1' : (X : ℝ) = 1 := by simp [X, max_eq_left hle]
      rw [hX1']; nlinarith [norm_nonneg s]
  have hsum : Summable (fun n : ℕ ↦ LSeries.term (ψ ·) s n) :=
    ψ.LSeriesSummable_of_one_lt_re hs1
  have hlim : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (M + 1), LSeries.term (ψ ·) s n)
      atTop (𝓝 (ψ.LFunction s)) := by
    rw [ψ.LFunction_eq_LSeries hs1, LSeries]
    exact hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hbd : ∀ᶠ M : ℕ in atTop,
      ‖∑ n ∈ Finset.range (M + 1), LSeries.term (ψ ·) s n‖ ≤
        Real.log Q + Real.log (1 + ‖s‖) + 10 := by
    filter_upwards [eventually_gt_atTop X] with M hXM
    have hsplit : ∑ n ∈ Finset.range (M + 1), LSeries.term (ψ ·) s n =
        (∑ n ∈ Finset.Icc 1 X, ψ n / (n : ℂ) ^ s) +
          ∑ n ∈ Finset.Icc (X + 1) M, (n : ℂ) ^ (-s) * ψ n := by
      have hIco : Finset.Ico 0 (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [Finset.range_eq_Ico, hIco, Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
      have hU : Finset.Icc 1 M = Finset.Icc 1 X ∪ Finset.Icc (X + 1) M := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      rw [hU, Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)]
      congr 1
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        rw [LSeries.term_of_ne_zero hn0]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        rw [LSeries.term_of_ne_zero hn0, Complex.cpow_neg, div_eq_mul_inv]; ring
    have hpre : ‖∑ n ∈ Finset.Icc 1 X, ψ n / (n : ℂ) ^ s‖ ≤
        Real.log Q + Real.log (1 + ‖s‖) + 1 := by
      calc ‖∑ n ∈ Finset.Icc 1 X, ψ n / (n : ℂ) ^ s‖
          ≤ ∑ n ∈ Finset.Icc 1 X, ‖ψ n / (n : ℂ) ^ s‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / n := Finset.sum_le_sum fun n hn ↦ by
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
            have hn_pow : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
              rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
            rw [norm_div, hn_pow]
            have hpow : (n : ℝ) ≤ (n : ℝ) ^ s.re := by
              calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
                _ ≤ (n : ℝ) ^ s.re :=
                    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hs1.le
            exact div_le_div₀ zero_le_one (ψ.norm_le_one n) hn_pos hpow
        _ ≤ Real.log X + 1 := by simpa [one_div] using Nat.sum_Icc_inv_le_log_add_one hX1
        _ ≤ Real.log ((Q : ℝ) * (1 + ‖s‖)) + 1 := by gcongr
        _ = Real.log Q + Real.log (1 + ‖s‖) + 1 := by
            rw [Real.log_mul hQ_pos.ne' (by positivity)]
    have htail_sum : ∀ B : ℕ, ‖∑ n ∈ Finset.Icc (X + 1) B, ψ n‖ ≤ 2 * (Q : ℝ) := fun B ↦ by
      by_cases hXB : X + 1 ≤ B
      · have hI : Finset.Icc 1 B = Finset.Icc 1 X ∪ Finset.Icc (X + 1) B := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 X) (Finset.Icc (X + 1) B) :=
          Finset.disjoint_left.mpr fun k h1 h2 ↦ by
            have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
        have heq : ∑ n ∈ Finset.Icc (X + 1) B, ψ n =
            (∑ n ∈ Finset.Icc 1 B, ψ n) - ∑ n ∈ Finset.Icc 1 X, ψ n := by
          rw [hI, Finset.sum_union hdisj]; ring
        rw [heq]
        exact (norm_sub_le _ _).trans (by
          linarith [ψ.norm_sum_Icc_le_level hψ B, ψ.norm_sum_Icc_le_level hψ X])
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
    have hdiff_bd : ∀ n : ℕ, 1 ≤ n →
        ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤
          ‖s‖ * 2 * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := fun n hn1 ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      let φ : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (-s)
      have hderiv : ∀ u ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
          HasDerivAt φ (-s * (u : ℂ) ^ (-s - 1)) u := fun u hu ↦ by
        have h1 : HasDerivAt (fun z : ℂ ↦ z ^ (-s)) (-s * (u : ℂ) ^ (-s - 1) * 1) (u : ℂ) :=
          (hasDerivAt_id (u : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr (by linarith [hu.1]))
        simpa [φ] using h1.comp_ofReal
      have hnorm_deriv : ∀ u ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
          ‖deriv φ u‖ ≤ ‖s‖ / (n : ℝ) ^ 2 := fun u hu ↦ by
        have hu_pos : 0 < u := lt_of_lt_of_le hn_pos hu.1
        have hu1 : 1 ≤ u := le_trans (by exact_mod_cast hn1) hu.1
        rw [(hderiv u hu).deriv, norm_mul, norm_neg,
          Complex.norm_cpow_eq_rpow_re_of_pos hu_pos,
          show (-s - 1).re = -(s.re + 1) by simp; ring, Real.rpow_neg hu_pos.le]
        have hpow : (n : ℝ) ^ 2 ≤ u ^ (s.re + 1) := by
          calc (n : ℝ) ^ 2 ≤ u ^ (2 : ℕ) := pow_le_pow_left₀ hn_pos.le hu.1 2
            _ = u ^ (2 : ℝ) := (Real.rpow_natCast u 2).symm
            _ ≤ u ^ (s.re + 1) := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) (norm_nonneg s)
      have hdiff : ‖φ (n : ℝ) - φ ((n + 1 : ℕ) : ℝ)‖ ≤ ‖s‖ / (n : ℝ) ^ 2 := by
        rw [norm_sub_rev]
        have hmvt := (convex_Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)).norm_image_sub_le_of_norm_deriv_le
          (fun u hu ↦ (hderiv u hu).differentiableAt) hnorm_deriv
          (Set.left_mem_Icc.mpr (by push_cast; linarith))
          (Set.right_mem_Icc.mpr (by push_cast; linarith))
        simpa [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring] using hmvt
      have h1_le : 1 / (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [show (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ = 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) by
          push_cast; field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring,
          mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        push_cast; nlinarith
      calc ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖
          = ‖φ (n : ℝ) - φ ((n + 1 : ℕ) : ℝ)‖ := by dsimp [φ]
        _ ≤ ‖s‖ * (1 / (n : ℝ) ^ 2) := hdiff.trans_eq (by ring)
        _ ≤ ‖s‖ * (2 * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left h1_le (norm_nonneg s)
        _ = _ := by ring
    have htail : ‖∑ n ∈ Finset.Icc (X + 1) M, (n : ℂ) ^ (-s) * ψ n‖ ≤ 6 := by
      rw [abel_sum_Icc_eq hXM]
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
      have hM_norm : ‖(M : ℂ) ^ (-s)‖ ≤ (X : ℝ)⁻¹ := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM_pos,
          Complex.neg_re, Real.rpow_neg hM_pos.le]
        have hMp : (X : ℝ) ≤ (M : ℝ) ^ s.re :=
          (by exact_mod_cast hXM.le : (X : ℝ) ≤ M).trans
            ((Real.rpow_one (M : ℝ)).symm.trans_le
              (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ M)) hs1.le))
        exact inv_anti₀ hX_pos hMp
      have hfirst : ‖(M : ℂ) ^ (-s) * ∑ n ∈ Finset.Icc (X + 1) M, ψ n‖ ≤ 2 := by
        rw [norm_mul]
        calc ‖(M : ℂ) ^ (-s)‖ * ‖∑ n ∈ Finset.Icc (X + 1) M, ψ n‖
            ≤ (X : ℝ)⁻¹ * (2 * (Q : ℝ)) :=
              mul_le_mul hM_norm (htail_sum M) (norm_nonneg _) (by positivity)
          _ = 2 * ((Q : ℝ) / X) := by ring
          _ ≤ 2 * 1 := by gcongr; exact (div_le_one hX_pos).mpr hQX1
          _ = 2 := mul_one 2
      have htele : ∑ n ∈ Finset.Ico (X + 1) M, ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) ≤ (X : ℝ)⁻¹ := by
        have hEq : ∀ b, X + 1 ≤ b →
            ∑ n ∈ Finset.Ico (X + 1) b, ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) =
              ((X + 1 : ℕ) : ℝ)⁻¹ - (b : ℝ)⁻¹ := by
          intro b hb
          obtain ⟨k, rfl⟩ : ∃ k, b = X + 1 + k := ⟨b - (X + 1), by omega⟩
          induction k with
          | zero => simp
          | succ k ih =>
            rw [show X + 1 + (k + 1) = (X + 1 + k) + 1 by omega,
              Finset.sum_Ico_succ_top (by omega), ih (by omega)]
            push_cast; ring
        rw [hEq M (by omega)]
        have h1 : ((X + 1 : ℕ) : ℝ)⁻¹ ≤ (X : ℝ)⁻¹ :=
          inv_anti₀ hX_pos (by exact_mod_cast Nat.le_succ X)
        linarith [show (0 : ℝ) ≤ (M : ℝ)⁻¹ by positivity]
      have hsecond : ‖∑ n ∈ Finset.Ico (X + 1) M, ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) *
          ∑ j ∈ Finset.Icc (X + 1) n, ψ j‖ ≤ 4 := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ n ∈ Finset.Ico (X + 1) M, ‖((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) *
              ∑ j ∈ Finset.Icc (X + 1) n, ψ j‖
            ≤ ∑ n ∈ Finset.Ico (X + 1) M,
                (‖s‖ * 2 * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)) * (2 * (Q : ℝ)) :=
              Finset.sum_le_sum fun n hn ↦ by
                rw [norm_mul]
                exact mul_le_mul (hdiff_bd n (by rw [Finset.mem_Ico] at hn; omega))
                  (htail_sum n) (norm_nonneg _) (by
                    have hn_pos : (0 : ℝ) < n :=
                      Nat.cast_pos.mpr (by rw [Finset.mem_Ico] at hn; omega)
                    have : (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ ≥ 0 :=
                      sub_nonneg.mpr (inv_anti₀ hn_pos (by push_cast; linarith))
                    positivity)
          _ = (4 * ((Q : ℝ) * ‖s‖)) *
                ∑ n ∈ Finset.Ico (X + 1) M, ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
          _ ≤ (4 * ((Q : ℝ) * ‖s‖)) * (X : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left htele (by positivity)
          _ = 4 * (((Q : ℝ) * ‖s‖) / X) := by ring
          _ ≤ 4 * 1 := by gcongr; exact (div_le_one hX_pos).mpr hQX
          _ = 4 := mul_one 4
      exact (norm_add_le _ _).trans (by linarith [hfirst, hsecond])
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith [hpre, htail])
  exact le_of_tendsto hlim.norm hbd

/-- **Riesz-mean Perron bound for harmonic character sums**: for any $Q \ge 1$, any
$\psi : \mathrm{DirichletCharacter}\;\mathbb{C}\;Q$, $N' \ge 3$, $T_0 \ge 1$, and $M_T \ge 0$
bounding $\|L(\psi, 1 + 1/\log N' + it)\| \le M_T$ on $[-T_0, T_0]$,
$\bigl\|\sum_{1 \le n \le N'} \frac{\psi(n)}{n}\bigr\| \le
M_T (\log(T_0 \log N') + 2) + 2 (\log N' + 2) / T_0 + 2$. -/
theorem norm_sum_Icc_div_le_of_LFunction_bound {Q : ℕ} [NeZero Q] (ψ : DirichletCharacter ℂ Q)
    {N' : ℕ} (hN' : 3 ≤ N') {T₀ M_T : ℝ} (hT₀ : 1 ≤ T₀) (hMT : 0 ≤ M_T)
    (hL : ∀ t ∈ Set.Icc (-T₀) T₀, ‖ψ.LFunction (1 + 1 / Real.log N' + Complex.I * t)‖ ≤ M_T) :
    ‖∑ n ∈ Finset.Icc 1 N', ψ n / (n : ℂ)‖ ≤
      M_T * (Real.log (T₀ * Real.log N') + 2) + 2 * (Real.log N' + 2) / T₀ + 2 := by
  have hN'_pos : (0 : ℝ) < N' := Nat.cast_pos.mpr (by omega)
  have hlogN_gt1 : 1 < Real.log N' :=
    (Real.lt_log_iff_exp_lt hN'_pos).mpr (Real.exp_one_lt_three.trans_le (by exact_mod_cast hN'))
  have hlogN_pos : 0 < Real.log N' := by linarith
  let δ : ℝ := 1 / Real.log N'
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt1 : δ < 1 := (div_lt_one hlogN_pos).mpr hlogN_gt1
  have hT₀_pos : 0 < T₀ := by linarith
  have hriesz_diff : ‖(∑ n ∈ Finset.Icc 1 N', ψ n / (n : ℂ)) -
      ∑ n ∈ Finset.Icc 1 N', (ψ n / (n : ℂ)) * ((1 - (n : ℝ) / N' : ℝ) : ℂ)‖ ≤ 1 := by
    have heq : (∑ n ∈ Finset.Icc 1 N', ψ n / (n : ℂ)) -
        ∑ n ∈ Finset.Icc 1 N', (ψ n / (n : ℂ)) * ((1 - (n : ℝ) / N' : ℝ) : ℂ) =
        (∑ n ∈ Finset.Icc 1 N', ψ n) / (N' : ℂ) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
      push_cast; field_simp [hn0, Nat.cast_ne_zero.mpr (by omega : N' ≠ 0)]; ring
    rw [heq, norm_div, Complex.norm_natCast]
    calc ‖∑ n ∈ Finset.Icc 1 N', ψ n‖ / (N' : ℝ)
        ≤ (∑ _n ∈ Finset.Icc 1 N', (1 : ℝ)) / (N' : ℝ) :=
          div_le_div_of_nonneg_right
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ψ.norm_le_one n))
            hN'_pos.le
      _ = 1 := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
          div_self hN'_pos.ne']
  set s : ℝ → ℂ := fun t ↦ (1 + δ : ℂ) + (t : ℂ) * Complex.I
  set w : ℝ → ℂ := fun t ↦ (δ : ℂ) + (t : ℂ) * Complex.I
  set F : ℕ → ℝ → ℂ := fun n t ↦
    LSeries.term (ψ ·) (s t) n * ((N' : ℂ) ^ (w t) / (w t * (w t + 1)))
  have hs_eq : ∀ t : ℝ, s t = 1 + 1 / (Real.log N' : ℂ) + Complex.I * (t : ℂ) := fun t ↦ by
    simp only [s, δ]; push_cast; ring
  have hs_re : ∀ t : ℝ, (s t).re = 1 + δ := fun t ↦ by simp [s]
  have hw_re : ∀ t : ℝ, (w t).re = δ := fun t ↦ by simp [w]
  have hterm_eq : ∀ (n : ℕ) (hn : n ≠ 0) (t : ℝ),
      F n t = (ψ n / (n : ℂ)) *
        ((((N' : ℝ) / n : ℝ) : ℂ) ^ (w t) / (w t * (w t + 1))) := fun n hn t ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hdiv_pos : 0 < (N' : ℝ) / n := div_pos hN'_pos hn_pos
    have hpow_n : (n : ℂ) ^ (s t) = (n : ℂ) * (n : ℂ) ^ (w t) := by
      have h1 : s t = 1 + w t := by simp only [s, w]; ring
      rw [h1, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_one]
    have hpow_div : (N' : ℂ) ^ (w t) / (n : ℂ) ^ (w t) = (((N' : ℝ) / n : ℝ) : ℂ) ^ (w t) := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega : N' ≠ 0)),
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hdiv_pos.ne'),
        ← Complex.exp_sub, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hN'_pos.le, ← Complex.ofReal_log hn_pos.le,
        ← Complex.ofReal_log hdiv_pos.le, Real.log_div hN'_pos.ne' hn_pos.ne']
      congr 1; push_cast; ring
    simp only [F, LSeries.term_of_ne_zero hn, hpow_n]
    calc ψ n / ((n : ℂ) * (n : ℂ) ^ (w t)) * ((N' : ℂ) ^ (w t) / (w t * (w t + 1)))
        = (ψ n / (n : ℂ)) * (((N' : ℂ) ^ (w t) / (n : ℂ) ^ (w t)) / (w t * (w t + 1))) := by ring
      _ = _ := by rw [hpow_div]
  have hker_le : ∀ {y : ℝ} (hy : 0 < y) (t : ℝ),
      ‖(y : ℂ) ^ (w t) / (w t * (w t + 1))‖ ≤ y ^ δ / (δ ^ 2 + t ^ 2) := fun {y} hy t ↦ by
    have h1 : ‖w t‖ ^ 2 = δ ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [w]; ring
    have h2 : ‖w t + 1‖ ^ 2 = (δ + 1) ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [w]; ring
    have hle : ‖w t‖ ≤ ‖w t + 1‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [h1, h2]; nlinarith)
    have hden : δ ^ 2 + t ^ 2 ≤ ‖w t * (w t + 1)‖ := by
      rw [norm_mul, ← h1, sq]; exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy, hw_re t]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le δ) (by positivity) hden
  have hint_ker : ∀ {y : ℝ} (hy : 0 < y),
      Integrable (fun t : ℝ ↦ (y : ℂ) ^ (w t) / (w t * (w t + 1))) := fun {y} hy ↦ by
    have hmaj : Integrable (fun t : ℝ ↦ y ^ δ / (δ ^ 2 + t ^ 2)) :=
      ((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hδ_pos.ne')).const_mul
        (y ^ δ / δ ^ 2)).congr (Filter.Eventually.of_forall fun t ↦ by
          have hpos : δ ^ 2 + t ^ 2 ≠ 0 := by positivity
          field_simp [hδ_pos.ne', pow_ne_zero 2 hδ_pos.ne', hpos])
    refine hmaj.mono' ?_ (Filter.Eventually.of_forall fun t ↦ hker_le hy t)
    have hline : Continuous w := by dsimp [w]; fun_prop
    exact ((hline.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).div
      (hline.mul (hline.add continuous_const)) fun t ↦ mul_ne_zero
        (fun h ↦ by have := congrArg Complex.re h; simp [w] at this; linarith)
        (fun h ↦ by have := congrArg Complex.re h; simp [w] at this; linarith)).aestronglyMeasurable
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, LSeries.term_zero]
    · rw [show F n = fun t ↦ (ψ n / (n : ℂ)) *
          ((((N' : ℝ) / n : ℝ) : ℂ) ^ (w t) / (w t * (w t + 1))) from funext (hterm_eq n hn)]
      exact (hint_ker (div_pos hN'_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))).const_mul _
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖) := by
    have hterm_sum : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ))) := by
      have h1 : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-(1 + δ))) :=
        (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (by linarith : 1 < 1 + δ)).summable
      rw [← summable_nat_add_iff 1]
      exact h1.congr fun m ↦ by simp [Nat.cast_add, Nat.cast_one]
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hterm_sum.mul_right ((N' : ℝ) ^ δ * π / δ ^ 2))
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, LSeries.term_zero]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hnorm_F : ∀ t : ℝ,
          ‖F n t‖ ≤ (n : ℝ) ^ (-(1 + δ)) * ((N' : ℝ) ^ δ * (δ ^ 2 + t ^ 2)⁻¹) := fun t ↦ by
        simp only [F, norm_mul, LSeries.norm_term_eq, ite_eq_right hn, hs_re t,
          show ((N' : ℂ) ^ (w t) / (w t * (w t + 1))) =
            (((N' : ℝ) : ℂ) ^ (w t) / (w t * (w t + 1))) by simp]
        have h1 : ‖ψ n‖ / (n : ℝ) ^ (1 + δ) ≤ (n : ℝ) ^ (-(1 + δ)) := by
          rw [Real.rpow_neg hn_pos.le, ← one_div]
          exact div_le_div_of_nonneg_right (ψ.norm_le_one n) (by positivity)
        have h2 : ‖((N' : ℝ) : ℂ) ^ (w t) / (w t * (w t + 1))‖ ≤
            (N' : ℝ) ^ δ * (δ ^ 2 + t ^ 2)⁻¹ :=
          (hker_le hN'_pos t).trans_eq (div_eq_mul_inv _ _)
        exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      have hmaj_int :
          Integrable (fun t : ℝ ↦ (n : ℝ) ^ (-(1 + δ)) * ((N' : ℝ) ^ δ * (δ ^ 2 + t ^ 2)⁻¹)) :=
        (((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hδ_pos.ne')).const_mul
          ((N' : ℝ) ^ δ / δ ^ 2)).congr (Filter.Eventually.of_forall fun t ↦ by
            have hpos : δ ^ 2 + t ^ 2 ≠ 0 := by positivity
            field_simp [hδ_pos.ne', pow_ne_zero 2 hδ_pos.ne', hpos])).const_mul _
      calc ∫ t : ℝ, ‖F n t‖
          ≤ ∫ t : ℝ, (n : ℝ) ^ (-(1 + δ)) * ((N' : ℝ) ^ δ * (δ ^ 2 + t ^ 2)⁻¹) :=
            integral_mono (hF_int n).norm hmaj_int hnorm_F
        _ = (n : ℝ) ^ (-(1 + δ)) * ((N' : ℝ) ^ δ / δ * π) := by
            rw [integral_const_mul,
              show (fun t : ℝ ↦ (N' : ℝ) ^ δ * (δ ^ 2 + t ^ 2)⁻¹) =
                fun t : ℝ ↦ ((N' : ℝ) ^ δ / δ ^ 2) * (1 + (t * δ⁻¹) ^ 2)⁻¹ from funext fun t ↦ by
                  have hpos : δ ^ 2 + t ^ 2 ≠ 0 := by positivity
                  field_simp [hδ_pos.ne', pow_ne_zero 2 hδ_pos.ne', hpos],
              integral_const_mul, Measure.integral_comp_mul_right (fun u ↦ (1 + u ^ 2)⁻¹) δ⁻¹,
              inv_inv, abs_of_pos hδ_pos, smul_eq_mul, integral_univ_inv_one_add_sq]
            field_simp [hδ_pos.ne']
        _ ≤ (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ))) * ((N' : ℝ) ^ δ * π / δ ^ 2) := by
            have hinv : δ⁻¹ ≤ δ⁻¹ ^ 2 := by
              have h1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ_pos).mpr hδ_lt1.le
              nlinarith
            rw [ite_eq_right hn]
            have : (N' : ℝ) ^ δ / δ * π ≤ (N' : ℝ) ^ δ * π / δ ^ 2 := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm ((N' : ℝ) ^ δ) δ⁻¹ π]
              exact mul_le_mul_of_nonneg_left (by rw [← inv_pow]; exact hinv) (by positivity)
            exact mul_le_mul_of_nonneg_left this (by positivity)
  have hperron : (∑ n ∈ Finset.Icc 1 N', (ψ n / (n : ℂ)) * ((1 - (n : ℝ) / N' : ℝ) : ℂ)) =
      ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, ψ.LFunction (s t) * ((N' : ℂ) ^ (w t) / (w t * (w t + 1))) := by
    simp_rw [show ∀ t : ℝ, ψ.LFunction (s t) * ((N' : ℂ) ^ (w t) / (w t * (w t + 1))) =
        ∑' n : ℕ, F n t from fun t ↦ by
      rw [ψ.LFunction_eq_LSeries (by rw [hs_re]; linarith), LSeries, ← tsum_mul_right]]
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
    have hval : ∀ n : ℕ, ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F n t =
        if n ∈ Finset.Icc 1 N' then (ψ n / (n : ℂ)) * ((1 - (n : ℝ) / N' : ℝ) : ℂ) else 0 :=
      fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn
        · simp [F, LSeries.term_zero]
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          simp_rw [hterm_eq n hn]; rw [MeasureTheory.integral_const_mul]
          rw [show ((2 * π : ℝ) : ℂ)⁻¹ * ((ψ n / (n : ℂ)) *
                ∫ t : ℝ, (((N' : ℝ) / n : ℝ) : ℂ) ^ (w t) / (w t * (w t + 1))) =
              (ψ n / (n : ℂ)) * (((2 * π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ,
                (((N' : ℝ) / n : ℝ) : ℂ) ^ ((δ : ℂ) + (t : ℂ) * Complex.I) /
                  (((δ : ℂ) + (t : ℂ) * Complex.I) * ((δ : ℂ) + (t : ℂ) * Complex.I + 1))) by
            simp only [w]; ring,
            DirichletCharacter.integral_rieszPerron_eq (div_pos hN'_pos hn_pos) hδ_pos]
          have hiff : 1 ≤ (N' : ℝ) / n ↔ n ∈ Finset.Icc 1 N' := by
            rw [one_le_div hn_pos, Finset.mem_Icc]
            exact ⟨fun h ↦ ⟨Nat.pos_of_ne_zero hn, by exact_mod_cast h⟩,
              fun h ↦ by exact_mod_cast h.2⟩
          by_cases hmem : n ∈ Finset.Icc 1 N'
          · rw [ite_eq_left (hiff.mpr hmem), ite_eq_left hmem, inv_div]
          · rw [ite_eq_right (mt hiff.mp hmem), ite_eq_right hmem, mul_zero]
    simp_rw [hval]
    rw [tsum_eq_sum (s := Finset.Icc 1 N') (fun _ hn ↦ ite_eq_right hn)]
    exact (Finset.sum_congr rfl fun _ hn ↦ ite_eq_left hn).symm
  have hN'_pow : (N' : ℝ) ^ δ ≤ 3 := by
    rw [Real.rpow_def_of_pos hN'_pos,
      show Real.log N' * δ = 1 by dsimp [δ]; field_simp [hlogN_pos.ne']]
    linarith [Real.exp_one_lt_d9]
  have hL_tail : ∀ t : ℝ, ‖ψ.LFunction (s t)‖ ≤ 1 + Real.log N' := fun t ↦ by
    rw [ψ.LFunction_eq_LSeries (by rw [hs_re]; linarith), LSeries]
    have hsum_t : LSeriesSummable (ψ ·) (s t) :=
      ψ.LSeriesSummable_of_one_lt_re (s := s t) (by rw [hs_re]; linarith)
    refine (norm_tsum_le_tsum_norm hsum_t.norm).trans ?_
    have hzeta_sum : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-(1 + δ))) :=
      (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (by linarith : 1 < 1 + δ)).summable
    have hterm_sum : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ))) := by
      rw [← summable_nat_add_iff 1]
      exact hzeta_sum.congr fun m ↦ by simp [Nat.cast_add, Nat.cast_one]
    have hnorm_le : ∀ n : ℕ, ‖LSeries.term (ψ ·) (s t) n‖ ≤
        if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ)) := fun n ↦ by
      rw [LSeries.norm_term_eq, hs_re t]
      split_ifs with hn
      · exact le_rfl
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        rw [Real.rpow_neg hn_pos.le, ← one_div]
        exact div_le_div_of_nonneg_right (ψ.norm_le_one n) (by positivity)
    have htsum_eq : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ))) =
        ∑' m : ℕ, ((m : ℝ) + 1) ^ (-(1 + δ)) := by
      rw [hterm_sum.tsum_eq_zero_add, ite_eq_left rfl, zero_add]
      congr 1; ext m; simp [Nat.cast_add, Nat.cast_one]
    have hzeta_eq : ∑' m : ℕ, ((m : ℝ) + 1) ^ (-(1 + δ)) = ‖riemannZeta ((1 + δ : ℝ) : ℂ)‖ := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp [hδ_pos]),
        show (∑' m : ℕ, (1 : ℂ) / ((m : ℂ) + 1) ^ ((1 + δ : ℝ) : ℂ)) =
          ((∑' m : ℕ, ((m : ℝ) + 1) ^ (-(1 + δ)) : ℝ) : ℂ) by
          rw [Complex.ofReal_tsum]; congr 1; ext m
          have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hm_c : ((m : ℂ) + 1) = ((((m : ℝ) + 1 : ℝ) : ℂ)) := by push_cast; rfl
          rw [hm_c, ← Complex.ofReal_cpow hm.le, one_div, ← Complex.ofReal_inv,
            ← Real.rpow_neg hm.le],
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
    have hz_bd := RiemannZeta.norm_riemannZeta_le_one_add_inv
      (s := ((1 + δ : ℝ) : ℂ)) (by simp [hδ_pos])
    rw [show (((1 + δ : ℝ) : ℂ).re - 1) = δ by simp, one_div] at hz_bd
    have hlog_eq : 1 + Real.log (N' : ℝ) = 1 + (1 / δ) := by dsimp [δ]; rw [one_div_one_div]
    exact (hsum_t.norm.tsum_le_tsum hnorm_le hterm_sum).trans
      (htsum_eq ▸ hzeta_eq ▸ hlog_eq ▸ (by simpa [one_div] using hz_bd))
  let G₁ : ℝ → ℝ := Set.indicator (Set.Icc (-δ) δ) (fun _ ↦ M_T * 3 / δ)
  let G₂p : ℝ → ℝ := Set.indicator (Set.Icc δ T₀) (fun t ↦ M_T * 3 / t)
  let G₂n : ℝ → ℝ := fun t ↦ G₂p (-t)
  let G₃p : ℝ → ℝ := Set.indicator (Set.Ioi T₀) (fun t ↦ (1 + Real.log N') * 3 / t ^ 2)
  let G₃n : ℝ → ℝ := fun t ↦ G₃p (-t)
  have hG₁_int : Integrable G₁ := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hG₂p_int : Integrable G₂p := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact ContinuousOn.integrableOn_Icc fun t ht ↦
      ContinuousAt.continuousWithinAt (continuousAt_const.div continuousAt_id (by linarith [ht.1]))
  have hG₂n_int : Integrable G₂n := hG₂p_int.comp_neg
  have hG₃p_int : Integrable G₃p := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    have hpow := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT₀_pos
    exact IntegrableOn.congr_fun (hpow.const_mul ((1 + Real.log N') * 3)) (fun t ht ↦ by
      have ht0 : 0 < t := lt_trans hT₀_pos ht
      rw [Real.rpow_neg ht0.le, Real.rpow_two, div_eq_mul_inv]) measurableSet_Ioi
  have hG₃n_int : Integrable G₃n := hG₃p_int.comp_neg
  have hG₁_val : ∫ t : ℝ, G₁ t = 6 * M_T := by
    rw [MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    field_simp [hδ_pos.ne']; ring
  have hG₂p_val : ∫ t : ℝ, G₂p t = 3 * M_T * Real.log (T₀ * Real.log N') := by
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (hδ_lt1.le.trans hT₀)]
    simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]
    rw [integral_inv (by rw [Set.uIcc_of_le (hδ_lt1.le.trans hT₀)]; rintro ⟨h1, _⟩; linarith),
      show T₀ / δ = T₀ * Real.log N' by dsimp [δ]; rw [div_div_eq_mul_div, div_one]]
    ring
  have hG₃p_val : ∫ t : ℝ, G₃p t = 3 * (1 + Real.log N') / T₀ := by
    rw [MeasureTheory.integral_indicator measurableSet_Ioi]
    have heq : Set.EqOn (fun t : ℝ ↦ (1 + Real.log N') * 3 / t ^ 2)
        (fun t : ℝ ↦ ((1 + Real.log N') * 3) * t ^ (-2 : ℝ)) (Set.Ioi T₀) := fun t ht ↦ by
      have ht0 : 0 < t := lt_trans hT₀_pos ht
      dsimp only
      rw [Real.rpow_neg ht0.le, Real.rpow_two, div_eq_mul_inv]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT₀_pos]
    have hpow : T₀ ^ ((-2 : ℝ) + 1) = T₀⁻¹ := by
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    rw [hpow]; ring
  have hpt : ∀ t : ℝ,
      ‖ψ.LFunction (s t) * ((N' : ℂ) ^ (w t) / (w t * (w t + 1)))‖ ≤
        G₁ t + G₂p t + G₂n t + G₃p t + G₃n t := fun t ↦ by
    have hG_nn : 0 ≤ G₁ t ∧ 0 ≤ G₂p t ∧ 0 ≤ G₂n t ∧ 0 ≤ G₃p t ∧ 0 ≤ G₃n t := by
      refine ⟨Set.indicator_nonneg (fun _ _ ↦ by positivity) t,
        Set.indicator_nonneg (fun u hu ↦ div_nonneg (by positivity) (by linarith [hu.1])) t,
        Set.indicator_nonneg (fun u hu ↦ div_nonneg (by positivity) (by linarith [hu.1])) (-t),
        Set.indicator_nonneg (fun _ _ ↦ by positivity) t,
        Set.indicator_nonneg (fun _ _ ↦ by positivity) (-t)⟩
    have hpow_bd : ‖(N' : ℂ) ^ (w t)‖ ≤ 3 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN'_pos, hw_re t]
      exact hN'_pow
    have hw1 : 1 ≤ ‖w t + 1‖ := by
      have hre := Complex.abs_re_le_norm (w t + 1)
      rw [show (w t + 1).re = δ + 1 by simp [w], abs_of_pos (by linarith)] at hre; linarith
    have hw_re_bd : δ ≤ ‖w t‖ := by
      have hre := Complex.abs_re_le_norm (w t)
      rw [hw_re t, abs_of_pos hδ_pos] at hre; exact hre
    have hw_im_bd : |t| ≤ ‖w t‖ := by
      have him := Complex.abs_im_le_norm (w t)
      rwa [show (w t).im = t by simp [w]] at him
    have hw1_im_bd : |t| ≤ ‖w t + 1‖ := by
      have him := Complex.abs_im_le_norm (w t + 1)
      rwa [show (w t + 1).im = t by simp [w]] at him
    rw [norm_mul, norm_div, norm_mul]
    by_cases h1 : |t| ≤ δ
    · have htIcc : t ∈ Set.Icc (-T₀) T₀ := abs_le.mp (h1.trans (hδ_lt1.le.trans hT₀))
      have hden : δ ≤ ‖w t‖ * ‖w t + 1‖ := by
        calc δ = δ * 1 := (mul_one δ).symm
          _ ≤ ‖w t‖ * ‖w t + 1‖ := mul_le_mul hw_re_bd hw1 zero_le_one (norm_nonneg _)
      have hLt : ‖ψ.LFunction (s t)‖ ≤ M_T := by rw [hs_eq t]; exact hL t htIcc
      have hbd1 : ‖ψ.LFunction (s t)‖ * (‖(N' : ℂ) ^ (w t)‖ / (‖w t‖ * ‖w t + 1‖)) ≤
          M_T * 3 / δ := by
        calc ‖ψ.LFunction (s t)‖ * (‖(N' : ℂ) ^ (w t)‖ / (‖w t‖ * ‖w t + 1‖))
            ≤ M_T * (3 / δ) := mul_le_mul hLt
              (div_le_div₀ zero_le_three hpow_bd hδ_pos hden) (by positivity) hMT
          _ = M_T * 3 / δ := by ring
      have hmem : G₁ t = M_T * 3 / δ := Set.indicator_of_mem (abs_le.mp h1) _
      linarith
    · push Not at h1
      by_cases h2 : |t| ≤ T₀
      · have htIcc : t ∈ Set.Icc (-T₀) T₀ := abs_le.mp h2
        have hden : |t| ≤ ‖w t‖ * ‖w t + 1‖ := by
          calc |t| = |t| * 1 := (mul_one _).symm
            _ ≤ ‖w t‖ * ‖w t + 1‖ := mul_le_mul hw_im_bd hw1 zero_le_one (norm_nonneg _)
        have htabs : 0 < |t| := lt_trans hδ_pos h1
        have hLt : ‖ψ.LFunction (s t)‖ ≤ M_T := by rw [hs_eq t]; exact hL t htIcc
        have hbd2 : ‖ψ.LFunction (s t)‖ * (‖(N' : ℂ) ^ (w t)‖ / (‖w t‖ * ‖w t + 1‖)) ≤
            M_T * 3 / |t| := by
          calc ‖ψ.LFunction (s t)‖ * (‖(N' : ℂ) ^ (w t)‖ / (‖w t‖ * ‖w t + 1‖))
              ≤ M_T * (3 / |t|) := mul_le_mul hLt
                (div_le_div₀ zero_le_three hpow_bd htabs hden) (by positivity) hMT
            _ = M_T * 3 / |t| := by ring
        rcases le_total 0 t with ht0 | ht0
        · have hmem : G₂p t = M_T * 3 / t :=
            Set.indicator_of_mem (Set.mem_Icc.mpr ⟨h1.le.trans_eq (abs_of_nonneg ht0),
              (abs_of_nonneg ht0).symm.trans_le h2⟩) _
          rw [abs_of_nonneg ht0] at hbd2; linarith
        · have hmem : G₂n t = M_T * 3 / (-t) :=
            Set.indicator_of_mem (Set.mem_Icc.mpr ⟨h1.le.trans_eq (abs_of_nonpos ht0),
              (abs_of_nonpos ht0).symm.trans_le h2⟩) _
          rw [abs_of_nonpos ht0] at hbd2; linarith
      · push Not at h2
        have ht_sq_pos : 0 < t ^ 2 := by
          have htabs : 0 < |t| := lt_trans hT₀_pos h2
          simpa only [sq_abs] using sq_pos_of_pos htabs
        have hden : t ^ 2 ≤ ‖w t‖ * ‖w t + 1‖ := by
          rw [← sq_abs t, sq]
          exact mul_le_mul hw_im_bd hw1_im_bd (abs_nonneg t) (norm_nonneg _)
        have hbd3 : ‖ψ.LFunction (s t)‖ * (‖(N' : ℂ) ^ (w t)‖ / (‖w t‖ * ‖w t + 1‖)) ≤
            (1 + Real.log N') * 3 / t ^ 2 := by
          calc _ ≤ (1 + Real.log N') * (3 / t ^ 2) := mul_le_mul (hL_tail t)
                (div_le_div₀ zero_le_three hpow_bd ht_sq_pos hden) (by positivity) (by linarith)
            _ = _ := by ring
        rcases le_total 0 t with ht0 | ht0
        · have hmem : G₃p t = (1 + Real.log N') * 3 / t ^ 2 :=
            Set.indicator_of_mem (lt_of_lt_of_eq h2 (abs_of_nonneg ht0)) _
          linarith
        · have hmem : G₃n t = (1 + Real.log N') * 3 / (-t) ^ 2 :=
            Set.indicator_of_mem (lt_of_lt_of_eq h2 (abs_of_nonpos ht0)) _
          rw [neg_sq] at hmem; linarith
  have hsum_int : Integrable (fun t : ℝ ↦ G₁ t + G₂p t + G₂n t + G₃p t + G₃n t) :=
    (((hG₁_int.add hG₂p_int).add hG₂n_int).add hG₃p_int).add hG₃n_int
  have hF_tot_int : Integrable (fun t : ℝ ↦
      ψ.LFunction (s t) * ((N' : ℂ) ^ (w t) / (w t * (w t + 1)))) := by
    have heq : (fun t : ℝ ↦ ψ.LFunction (s t) * ((N' : ℂ) ^ (w t) / (w t * (w t + 1)))) =
        fun t ↦ ∑' n : ℕ, F n t := funext fun t ↦ by
      rw [ψ.LFunction_eq_LSeries (by rw [hs_re]; linarith), LSeries, ← tsum_mul_right]
    rw [heq]
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ∑' n : ℕ, F n t) volume := by
      refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
        (f := fun K ↦ ∑ n ∈ Finset.range K, F n)
        (fun K ↦ Finset.aestronglyMeasurable_sum (Finset.range K) fun n _ ↦
          (hF_int n).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t ↦ ?_)
      have hsumm : Summable (fun n : ℕ ↦ F n t) :=
        (ψ.LSeriesSummable_of_one_lt_re (s := s t) (by rw [hs_re]; linarith)).mul_right _
      simpa only [Finset.sum_apply] using hsumm.hasSum.tendsto_sum_nat
    exact hsum_int.mono' hmeas (Filter.Eventually.of_forall fun t ↦ by
      rw [← congrFun heq t]; exact hpt t)
  have hint_bd : ‖∫ t : ℝ, ψ.LFunction (s t) * ((N' : ℂ) ^ (w t) / (w t * (w t + 1)))‖ ≤
      6 * M_T + 6 * M_T * Real.log (T₀ * Real.log N') + 6 * (1 + Real.log N') / T₀ := by
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono hF_tot_int.norm hsum_int hpt).trans ?_)
    have h12 : Integrable (fun t : ℝ ↦ G₁ t + G₂p t) := hG₁_int.add hG₂p_int
    have h123 : Integrable (fun t : ℝ ↦ G₁ t + G₂p t + G₂n t) := h12.add hG₂n_int
    have h1234 : Integrable (fun t : ℝ ↦ G₁ t + G₂p t + G₂n t + G₃p t) := h123.add hG₃p_int
    rw [integral_add h1234 hG₃n_int, integral_add h123 hG₃p_int, integral_add h12 hG₂n_int,
      integral_add hG₁_int hG₂p_int]
    have h2n : ∫ t : ℝ, G₂n t = ∫ t : ℝ, G₂p t := by
      simpa [G₂n, neg_one_mul] using Measure.integral_comp_mul_left G₂p (-1)
    have h3n : ∫ t : ℝ, G₃n t = ∫ t : ℝ, G₃p t := by
      simpa [G₃n, neg_one_mul] using Measure.integral_comp_mul_left G₃p (-1)
    rw [h2n, h3n, hG₁_val, hG₂p_val, hG₃p_val]; ring_nf; rfl
  have hperron_bd : ‖∑ n ∈ Finset.Icc 1 N', (ψ n / (n : ℂ)) * ((1 - (n : ℝ) / N' : ℝ) : ℂ)‖ ≤
      M_T * (Real.log (T₀ * Real.log N') + 1) + (1 + Real.log N') / T₀ := by
    rw [hperron, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos two_pos Real.pi_pos)]
    have h6 : (2 * π)⁻¹ * 6 ≤ 1 := by
      rw [inv_mul_le_iff₀ (mul_pos two_pos Real.pi_pos)]; linarith [Real.pi_gt_three]
    have hRHS_nn : 0 ≤ M_T * (Real.log (T₀ * Real.log N') + 1) + (1 + Real.log N') / T₀ := by
      have : 1 ≤ T₀ * Real.log N' := by nlinarith
      have := Real.log_nonneg this
      positivity
    calc (2 * π)⁻¹ * ‖∫ t : ℝ, ψ.LFunction (s t) * ((N' : ℂ) ^ (w t) / (w t * (w t + 1)))‖
        ≤ (2 * π)⁻¹ * (6 * M_T + 6 * M_T * Real.log (T₀ * Real.log N') +
            6 * (1 + Real.log N') / T₀) := by gcongr
      _ = ((2 * π)⁻¹ * 6) * (M_T * (Real.log (T₀ * Real.log N') + 1) + (1 + Real.log N') / T₀) := by
          ring
      _ ≤ 1 * (M_T * (Real.log (T₀ * Real.log N') + 1) + (1 + Real.log N') / T₀) := by
          gcongr
      _ = _ := one_mul _
  have hsplit_norm : ‖∑ n ∈ Finset.Icc 1 N', ψ n / (n : ℂ)‖ ≤
      ‖∑ n ∈ Finset.Icc 1 N', (ψ n / (n : ℂ)) * ((1 - (n : ℝ) / N' : ℝ) : ℂ)‖ + 1 := by
    linarith [norm_sub_norm_le (∑ n ∈ Finset.Icc 1 N', ψ n / (n : ℂ))
      (∑ n ∈ Finset.Icc 1 N', (ψ n / (n : ℂ)) * ((1 - (n : ℝ) / N' : ℝ) : ℂ))]
  have hlast : (1 + Real.log N') / T₀ ≤ 2 * (Real.log N' + 2) / T₀ := by
    gcongr; linarith
  linarith [hMT]

private lemma two_mul_sqrt_le_of_log {y : ℝ} (hy : 1 ≤ y) : Real.log y ≤ 2 * Real.sqrt y := by
  have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by linarith)
  have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
  have h2 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [← Real.log_rpow hsqrt_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by rfl, Real.rpow_natCast,
      Real.sq_sqrt (by linarith)]
  linarith

private lemma offdiag_prime_re_sum_le {q r₀ r₁ r₂ : ℕ} [NeZero r₁] [NeZero r₂]
    (hr₀_pos : 0 < r₀) (h1 : r₁ ∣ r₀) (h2 : r₂ ∣ r₀) (hr₀ : (r₀ : ℝ) ≤ (Real.log q) ^ 2)
    (ξ₁ : DirichletCharacter ℂ r₁) (ξ₂ : DirichletCharacter ℂ r₂)
    (hprim₁ : ξ₁.IsPrimitive) (hprim₂ : ξ₂.IsPrimitive)
    (hne : (⟨r₁, ξ₁⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ≠ ⟨r₂, ξ₂⟩)
    {τ₁ τ₂ x₀ : ℝ} (hτ₁ : |τ₁| ≤ (Real.log q) ^ 2) (hτ₂ : |τ₂| ≤ (Real.log q) ^ 2)
    (hx₀ : 3 ≤ x₀) (hq : 3 ≤ q) {C₁ : ℝ}
    (hL_dist : ∀ {Q : ℕ} [NeZero Q] (ψ : DirichletCharacter ℂ Q) (t : ℝ) {x : ℝ}, 3 ≤ x →
      Real.log (Real.log x) - Real.log ‖ψ⁻¹.LFunction (1 + 1 / Real.log x + Complex.I * t)‖ - C₁ ≤
        distanceSq (fun _ ↦ 1) (dirichletTwist ψ t) x) :
    ∑ p ∈ primesInRange 0 x₀,
      (starRingEnd ℂ (dirichletTwist ξ₁ (-τ₁) p) * dirichletTwist ξ₂ (-τ₂) p).re / (p : ℝ) ≤
      Real.log (7 * Real.log (Real.log q) + 13) + C₁ + 24 := by
  have hr₁_pos : 0 < r₁ := NeZero.pos r₁
  have hr₂_pos : 0 < r₂ := NeZero.pos r₂
  let Q : ℕ := r₁ * r₂
  have : NeZero Q := ⟨Nat.mul_ne_zero hr₁_pos.ne' hr₂_pos.ne'⟩
  let ψ : DirichletCharacter ℂ Q :=
    (DirichletCharacter.changeLevel (dvd_mul_right r₁ r₂) ξ₁)⁻¹ *
      DirichletCharacter.changeLevel (dvd_mul_left r₂ r₁) ξ₂
  have hψ_ne : ψ ≠ 1 := by
    intro h1eq
    have heq : DirichletCharacter.changeLevel (dvd_mul_right r₁ r₂) ξ₁ =
        DirichletCharacter.changeLevel (dvd_mul_left r₂ r₁) ξ₂ :=
      inv_mul_eq_one.mp h1eq
    have hcond_eq : r₁ = r₂ := by
      have hL := congrArg DirichletCharacter.conductor heq
      rwa [DirichletCharacter.conductor_changeLevel _ (dvd_mul_right r₁ r₂),
        DirichletCharacter.conductor_changeLevel _ (dvd_mul_left r₂ r₁),
        (DirichletCharacter.isPrimitive_def _).mp hprim₁,
        (DirichletCharacter.isPrimitive_def _).mp hprim₂] at hL
    subst hcond_eq
    have hξ_eq : ξ₁ = ξ₂ :=
      DirichletCharacter.changeLevel_injective (dvd_mul_right r₁ r₁) heq
    exact hne (by subst hξ_eq; rfl)
  have hψinv_ne : ψ⁻¹ ≠ 1 := fun h ↦ hψ_ne (inv_eq_one.mp h)
  have hlogq_gt1 : 1 < Real.log q :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr
      (Real.exp_one_lt_three.trans_le (by exact_mod_cast hq))
  have hllq_pos : 0 < Real.log (Real.log q) := Real.log_pos hlogq_gt1
  have hQ_le : (Q : ℝ) ≤ (Real.log q) ^ 4 := by
    have hle1 : (r₁ : ℝ) ≤ (Real.log q) ^ 2 :=
      (by exact_mod_cast Nat.le_of_dvd hr₀_pos h1 : (r₁ : ℝ) ≤ r₀).trans hr₀
    have hle2 : (r₂ : ℝ) ≤ (Real.log q) ^ 2 :=
      (by exact_mod_cast Nat.le_of_dvd hr₀_pos h2 : (r₂ : ℝ) ≤ r₀).trans hr₀
    calc (Q : ℝ) = (r₁ : ℝ) * (r₂ : ℝ) := by dsimp [Q]; push_cast; rfl
      _ ≤ (Real.log q) ^ 2 * (Real.log q) ^ 2 :=
          mul_le_mul hle1 hle2 (by positivity) (by positivity)
      _ = (Real.log q) ^ 4 := by ring
  have hx₀_pos : 0 < x₀ := by linarith
  have hlogx_gt1 : 1 < Real.log x₀ :=
    (Real.lt_log_iff_exp_lt hx₀_pos).mpr (Real.exp_one_lt_three.trans_le hx₀)
  let t : ℝ := τ₁ - τ₂
  let s : ℂ := 1 + 1 / (Real.log x₀ : ℂ) + Complex.I * (t : ℂ)
  have hs1 : 1 < s.re := by
    rw [show s.re = 1 + 1 / Real.log x₀ by simp [s]]; exact lt_add_of_pos_right 1 (by positivity)
  have hs_norm : 1 + ‖s‖ ≤ 4 + 2 * (Real.log q) ^ 2 := by
    have ht_bd : |t| ≤ 2 * (Real.log q) ^ 2 := by
      dsimp [t]; exact (abs_sub τ₁ τ₂).trans (by linarith)
    have hs_re : ‖(1 + 1 / (Real.log x₀ : ℂ) : ℂ)‖ ≤ 2 := by
      rw [show (1 + 1 / (Real.log x₀ : ℂ) : ℂ) = ((1 + 1 / Real.log x₀ : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [(div_le_one (by linarith : 0 < Real.log x₀)).mpr hlogx_gt1.le]
    have htri : ‖s‖ ≤ ‖(1 + 1 / (Real.log x₀ : ℂ) : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ :=
      norm_add_le _ _
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at htri
    linarith
  have hL_bd : ‖ψ⁻¹.LFunction s‖ ≤ 7 * Real.log (Real.log q) + 13 := by
    have hb := norm_LFunction_le_log_level_add_log_norm hψinv_ne hs1
    have hlogQ : Real.log Q ≤ 4 * Real.log (Real.log q) := by
      calc Real.log Q ≤ Real.log ((Real.log q) ^ 4) := Real.log_le_log (by positivity) hQ_le
        _ = 4 * Real.log (Real.log q) := by rw [Real.log_pow]; norm_num
    have hlogs : Real.log (1 + ‖s‖) ≤ 2 * Real.log (Real.log q) + 3 := by
      have h1 : 1 + ‖s‖ ≤ 6 * (Real.log q) ^ 2 := by
        have : 1 ≤ (Real.log q) ^ 2 := by nlinarith
        linarith
      have hlog6 : Real.log 6 ≤ 2 := by
        have h6 : (6 : ℝ) ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9]
        exact (Real.log_le_log (by norm_num) h6).trans_eq (Real.log_exp 2)
      calc Real.log (1 + ‖s‖) ≤ Real.log (6 * (Real.log q) ^ 2) :=
            Real.log_le_log (by positivity) h1
        _ = Real.log 6 + 2 * Real.log (Real.log q) := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
        _ ≤ 2 * Real.log (Real.log q) + 3 := by linarith
    linarith
  have hL_pos : 0 < ‖ψ⁻¹.LFunction s‖ :=
    norm_pos_iff.mpr (DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ⁻¹ (.inl hψinv_ne) hs1.le)
  have hdsq_lb : Real.log (Real.log x₀) - Real.log (7 * Real.log (Real.log q) + 13) - C₁ ≤
      distanceSq (fun _ ↦ 1) (dirichletTwist ψ t) x₀ := by
    have hl := Real.log_le_log hL_pos hL_bd
    have hd := hL_dist ψ t hx₀
    rw [show (1 + 1 / (Real.log x₀ : ℂ) + Complex.I * (t : ℂ)) = s by rfl] at hd
    linarith
  have hmertens := (abs_le.mp (Nat.abs_sum_primesLE_one_div_sub_log_log_le
    (by linarith : 2 ≤ x₀))).2
  have hprimes_eq : primesInRange 0 x₀ = Nat.primesLE ⌊x₀⌋₊ := by
    ext p; rw [mem_primesInRange, Nat.mem_primesLE]
    exact ⟨fun ⟨hp, _, hpx⟩ ↦ ⟨(Nat.le_floor_iff hx₀_pos.le).mpr hpx, hp⟩,
      fun ⟨hpx, hp⟩ ↦ ⟨hp, Nat.cast_pos.mpr hp.pos, (Nat.le_floor_iff hx₀_pos.le).mp hpx⟩⟩
  have hsum_eq : distanceSq (fun _ ↦ 1) (dirichletTwist ψ t) x₀ =
      (∑ p ∈ primesInRange 0 x₀, (1 : ℝ) / p) -
        ∑ p ∈ primesInRange 0 x₀,
          (starRingEnd ℂ (dirichletTwist ξ₁ (-τ₁) p) * dirichletTwist ξ₂ (-τ₂) p).re / (p : ℝ) := by
    rw [distanceSq_def, distanceSqOn_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hprime : p.Prime := (mem_primesInRange.mp hp).1
    rw [one_mul, dirichletTwist_apply_of_ne_zero ψ t hprime.ne_zero,
      dirichletTwist_apply_of_ne_zero ξ₁ (-τ₁) hprime.ne_zero,
      dirichletTwist_apply_of_ne_zero ξ₂ (-τ₂) hprime.ne_zero, map_mul, map_mul,
      ← archTwist_apply_of_ne_zero (-τ₁) hprime.ne_zero,
      ← archTwist_apply_of_ne_zero (-τ₂) hprime.ne_zero,
      ← archTwist_apply_of_ne_zero t hprime.ne_zero]
    rw [← sub_div]; congr 1; congr 1
    by_cases hpQ : p ∣ Q
    · have hnuQ : ¬ IsUnit (p : ZMod Q) := by
        rw [ZMod.isUnit_iff_coprime, hprime.coprime_iff_not_dvd]; exact not_not.mpr hpQ
      rw [MulChar.map_nonunit ψ hnuQ, map_zero, zero_mul, Complex.zero_re]
      rcases hprime.prime.dvd_mul.mp hpQ with hp1 | hp2
      · have hnu1 : ¬ IsUnit (p : ZMod r₁) := by
          rw [ZMod.isUnit_iff_coprime, hprime.coprime_iff_not_dvd]; exact not_not.mpr hp1
        rw [MulChar.map_nonunit ξ₁ hnu1, map_zero, zero_mul, zero_mul, Complex.zero_re]
      · have hnu2 : ¬ IsUnit (p : ZMod r₂) := by
          rw [ZMod.isUnit_iff_coprime, hprime.coprime_iff_not_dvd]; exact not_not.mpr hp2
        rw [MulChar.map_nonunit ξ₂ hnu2, zero_mul, mul_zero, Complex.zero_re]
    · have hcopQ : IsCoprime (p : ℤ) (Q : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (hprime.coprime_iff_not_dvd.mpr hpQ)
      have hψ_val : ψ (p : ZMod Q) =
          (ξ₁ (p : ZMod r₁))⁻¹ * ξ₂ (p : ZMod r₂) := by
        dsimp [ψ]
        rw [MulChar.inv_apply_eq_inv']
        congr 1
        · congr 1; simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ξ₁
            (dvd_mul_right r₁ r₂) hcopQ
        · simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ξ₂
            (dvd_mul_left r₂ r₁) hcopQ
      have hconj₁ : starRingEnd ℂ (ξ₁ (p : ZMod r₁)) = (ξ₁ (p : ZMod r₁))⁻¹ := by
        have hp1 : ¬ p ∣ r₁ := fun h ↦ hpQ (h.trans (dvd_mul_right r₁ r₂))
        have hu1 : IsUnit (p : ZMod r₁) :=
          (ZMod.isUnit_iff_coprime p r₁).mpr (hprime.coprime_iff_not_dvd.mpr hp1)
        have hn1 : ‖ξ₁ (p : ZMod r₁)‖ = 1 := by
          simpa only [IsUnit.unit_spec] using ξ₁.unit_norm_eq_one hu1.unit
        exact eq_inv_of_mul_eq_one_right (by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn1, one_pow, Complex.ofReal_one])
      have harch : starRingEnd ℂ (archTwist (-τ₁) p) * archTwist (-τ₂) p = archTwist t p := by
        rw [star_archTwist, neg_neg, ← archTwist_add]; congr 1
      rw [← Complex.conj_re, map_mul, hψ_val, ← hconj₁, ← harch, starRingEnd_self_apply,
        starRingEnd_self_apply]
      congr 1; ring
  rw [hsum_eq] at hdsq_lb
  rw [← hprimes_eq] at hmertens
  linarith

/-- **Halász exceptional-set cardinality bound**: there exists an absolute threshold
$Q_0 \ge 3$ such that for all $q \ge Q_0$, $1 \le r_0 \le (\log q)^2$, any character
$\chi \pmod q$, any scale $x_0 \ge \exp((\log q)^{1/2})$, any $0 \le T_0 \le (\log q)^2$,
and any subset $S$ of primitive pairs $(r, \xi)$ with $r \mid r_0$ such that every $(r, \xi) \in S$
satisfies $\mathbb{D}^2(\chi, \xi n^{-i\tau}; x_0) \le \frac{19}{20} \sum_{p \le x_0} \frac{1}{p}$
for some $|\tau| \le T_0$, we have $|S| \le 800$. -/
theorem card_halasz_exceptional_le :
    ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧ ∀ {q r₀ : ℕ}, Q₀ ≤ q → 1 ≤ r₀ → (r₀ : ℝ) ≤ (Real.log q) ^ 2 →
      ∀ (χ : DirichletCharacter ℂ q) {x₀ T₀ : ℝ},
        Real.exp ((Real.log q) ^ (1 / 2 : ℝ)) ≤ x₀ → 0 ≤ T₀ → T₀ ≤ (Real.log q) ^ 2 →
        ∀ (S : Finset ((r : ℕ) × DirichletCharacter ℂ r)),
          S ⊆ r₀.divisors.sigma (fun r ↦ DirichletCharacter.primitiveFinset ℂ r) →
          (∀ p ∈ S, ∃ τ ∈ Set.Icc (-T₀) T₀,
            Pretentious.distanceSq (Pretentious.dirichletTwist χ 0)
              (Pretentious.dirichletTwist p.2 (-τ)) x₀ ≤
              (19 / 20 : ℝ) * ∑ pr ∈ primesInRange 0 x₀, (1 : ℝ) / pr) →
          S.card ≤ 800 := by
  classical
  obtain ⟨C₁, hC₁, hL_dist⟩ := Pretentious.log_log_sub_log_norm_LFunction_le_distanceSq
  let L₀ : ℝ := (1600 * (C₁ + 50) + 10000) ^ 2
  let Q₀ : ℕ := max 3 ⌈Real.exp (Real.exp L₀)⌉₊
  refine ⟨Q₀, le_max_left 3 _,
    fun {q r₀} hq hr₀ hr₀_le χ {x₀ T₀} hx₀ hT₀_nn hT₀ S hS_sub hS_dist ↦ ?_⟩
  have hq3 : 3 ≤ q := (le_max_left 3 _).trans hq
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hL₀_ge : 100000000 ≤ L₀ := by dsimp [L₀]; nlinarith
  have hllq_ge : L₀ ≤ Real.log (Real.log q) := by
    have h1 : Real.exp (Real.exp L₀) ≤ q :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 _).trans hq)
    have h2 : Real.exp L₀ ≤ Real.log q :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)
    exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h2)
  have hlogq_gt1 : 1 < Real.log q :=
    (Real.lt_log_iff_exp_lt hq_pos).mpr (Real.exp_one_lt_three.trans_le (by exact_mod_cast hq3))
  have hlogx₀_ge : (Real.log q) ^ (1 / 2 : ℝ) ≤ Real.log x₀ :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hx₀)
  have hllx₀_ge : (1 / 2 : ℝ) * Real.log (Real.log q) ≤ Real.log (Real.log x₀) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hlogx₀_ge
    rwa [Real.log_rpow (by linarith)] at h
  have hx₀_ge3 : 3 ≤ x₀ := by
    have hL : 2 ≤ (Real.log q) ^ (1 / 2 : ℝ) := by
      have hq_l : 4 ≤ Real.log q := by
        have h4 : (4 : ℝ) ≤ Real.exp L₀ :=
          (Real.add_one_le_exp L₀).trans' (by linarith)
        exact h4.trans ((Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
          ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 _).trans hq))))
      calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
        _ ≤ (Real.log q) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hq_l (by norm_num)
    have : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact this.trans ((Real.exp_le_exp.mpr hL).trans hx₀)
  rcases Nat.eq_zero_or_pos S.card with h0 | hS_pos
  · omega
  let H : ℝ := ∑ pr ∈ primesInRange 0 x₀, (1 : ℝ) / pr
  have hH_lb : (1 / 2 : ℝ) * Real.log (Real.log q) - 23 ≤ H := by
    have hprimes_eq : primesInRange 0 x₀ = Nat.primesLE ⌊x₀⌋₊ := by
      ext p; rw [mem_primesInRange, Nat.mem_primesLE]
      exact ⟨fun ⟨hp, _, hpx⟩ ↦ ⟨(Nat.le_floor_iff (by linarith)).mpr hpx, hp⟩,
        fun ⟨hpx, hp⟩ ↦ ⟨hp, Nat.cast_pos.mpr hp.pos, (Nat.le_floor_iff (by linarith)).mp hpx⟩⟩
    have hmertens := (abs_le.mp (Nat.abs_sum_primesLE_one_div_sub_log_log_le
      (by linarith : 2 ≤ x₀))).1
    dsimp [H]; rw [hprimes_eq]; linarith
  have hH_pos : 0 < H := by linarith
  choose τ hτ_mem hτ_dist using hS_dist
  have hdiag_lb : ∀ p (hp : p ∈ S),
      (1 / 20 : ℝ) * H ≤ ∑ pr ∈ primesInRange 0 x₀,
        (dirichletTwist χ 0 pr * starRingEnd ℂ (dirichletTwist (p.2) (-τ p hp) pr)).re / (pr : ℝ) :=
    fun p hp ↦ by
      have hd := hτ_dist p hp
      rw [distanceSq_def, distanceSqOn_def] at hd
      have hsplit : ∑ pr ∈ primesInRange 0 x₀, (1 : ℝ) / pr -
          ∑ pr ∈ primesInRange 0 x₀,
            (dirichletTwist χ 0 pr * starRingEnd ℂ (dirichletTwist p.2 (-τ p hp) pr)).re /
              (pr : ℝ) =
          ∑ pr ∈ primesInRange 0 x₀,
            (1 - (dirichletTwist χ 0 pr * starRingEnd ℂ (dirichletTwist p.2 (-τ p hp) pr)).re) /
              (pr : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun pr _ ↦ by rw [sub_div]
      dsimp [H]; linarith
  have hsum_lb : (S.card : ℝ) * ((1 / 20 : ℝ) * H) ≤
      ∑ pr ∈ primesInRange 0 x₀, (1 / Real.sqrt pr) *
        ‖(1 / Real.sqrt pr) *
          ∑ p ∈ S.attach, starRingEnd ℂ (dirichletTwist p.1.2 (-τ p.1 p.2) pr)‖ := by
    calc (S.card : ℝ) * ((1 / 20 : ℝ) * H)
        = ∑ _p ∈ S.attach, ((1 / 20 : ℝ) * H) := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S.attach, ∑ pr ∈ primesInRange 0 x₀,
            (dirichletTwist χ 0 pr * starRingEnd ℂ (dirichletTwist p.1.2 (-τ p.1 p.2) pr)).re /
              (pr : ℝ) :=
            Finset.sum_le_sum fun p _ ↦ hdiag_lb p.1 p.2
      _ = ∑ pr ∈ primesInRange 0 x₀,
            (dirichletTwist χ 0 pr * (1 / (pr : ℂ)) *
              ∑ p ∈ S.attach, starRingEnd ℂ (dirichletTwist p.1.2 (-τ p.1 p.2) pr)).re := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun pr hp ↦ ?_
            symm
            rw [Finset.mul_sum, Complex.re_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [show (dirichletTwist χ 0 pr * (1 / (pr : ℂ)) *
                starRingEnd ℂ (dirichletTwist p.1.2 (-τ p.1 p.2) pr)).re =
                (dirichletTwist χ 0 pr * starRingEnd ℂ (dirichletTwist p.1.2 (-τ p.1 p.2) pr) *
                  ((1 / (pr : ℝ) : ℝ) : ℂ)).re by congr 1; push_cast; ring,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_one_div]
      _ ≤ ∑ pr ∈ primesInRange 0 x₀, (1 / Real.sqrt pr) *
            ‖(1 / Real.sqrt pr) *
              ∑ p ∈ S.attach, starRingEnd ℂ (dirichletTwist p.1.2 (-τ p.1 p.2) pr)‖ := by
            refine Finset.sum_le_sum fun pr hp ↦ ?_
            have hpr_pos : (0 : ℝ) < pr := Nat.cast_pos.mpr (mem_primesInRange.mp hp).1.pos
            refine (Complex.re_le_norm _).trans ?_
            have h1 : ‖dirichletTwist χ 0 pr‖ ≤ 1 := norm_dirichletTwist_le_one χ 0 pr
            have hrew : (1 / (pr : ℂ)) =
                (((1 / Real.sqrt pr : ℝ) : ℂ) * ((1 / Real.sqrt pr : ℝ) : ℂ)) := by
              rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt hpr_pos.le]
              push_cast; rfl
            rw [norm_mul, norm_mul, hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by positivity)]
            have hnorm_smul : (1 / Real.sqrt pr) *
                ‖∑ p ∈ S.attach, starRingEnd ℂ (dirichletTwist p.1.2 (-τ p.1 p.2) pr)‖ =
                ‖((1 / Real.sqrt pr : ℝ) : ℂ) *
                  ∑ p ∈ S.attach, starRingEnd ℂ (dirichletTwist p.1.2 (-τ p.1 p.2) pr)‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            calc ‖dirichletTwist χ 0 pr‖ * (1 / Real.sqrt pr * (1 / Real.sqrt pr)) *
                  ‖∑ p ∈ S.attach, starRingEnd ℂ (dirichletTwist p.1.2 (-τ p.1 p.2) pr)‖
                ≤ 1 * (1 / Real.sqrt pr * (1 / Real.sqrt pr)) *
                    ‖∑ p ∈ S.attach, starRingEnd ℂ (dirichletTwist p.1.2 (-τ p.1 p.2) pr)‖ := by
                  gcongr
              _ = (1 / Real.sqrt pr) * ((1 / Real.sqrt pr) *
                    ‖∑ p ∈ S.attach, starRingEnd ℂ (dirichletTwist p.1.2 (-τ p.1 p.2) pr)‖) := by
                  ring
              _ = _ := by rw [hnorm_smul]; push_cast; rfl
  have hcs : ((S.card : ℝ) * ((1 / 20 : ℝ) * H)) ^ 2 ≤
      H * ∑ p₁ ∈ S.attach, ∑ p₂ ∈ S.attach, ∑ pr ∈ primesInRange 0 x₀,
        (starRingEnd ℂ (dirichletTwist p₁.1.2 (-τ p₁.1 p₁.2) pr) *
          dirichletTwist p₂.1.2 (-τ p₂.1 p₂.2) pr).re / (pr : ℝ) := by
    have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (primesInRange 0 x₀)
      (fun pr ↦ 1 / Real.sqrt pr)
      (fun pr ↦ ‖(1 / Real.sqrt pr) *
        ∑ p ∈ S.attach, starRingEnd ℂ (dirichletTwist p.1.2 (-τ p.1 p.2) pr)‖)
    have hsq1 : ∑ pr ∈ primesInRange 0 x₀, (1 / Real.sqrt pr) ^ 2 = H := by
      refine Finset.sum_congr rfl fun pr hp ↦ ?_
      have hpr_pos : (0 : ℝ) < pr := Nat.cast_pos.mpr (mem_primesInRange.mp hp).1.pos
      rw [one_div_pow, Real.sq_sqrt hpr_pos.le]
    have hsq2 : ∑ pr ∈ primesInRange 0 x₀,
        ‖(1 / Real.sqrt pr) *
          ∑ p ∈ S.attach, starRingEnd ℂ (dirichletTwist p.1.2 (-τ p.1 p.2) pr)‖ ^ 2 =
        ∑ p₁ ∈ S.attach, ∑ p₂ ∈ S.attach, ∑ pr ∈ primesInRange 0 x₀,
          (starRingEnd ℂ (dirichletTwist p₁.1.2 (-τ p₁.1 p₁.2) pr) *
            dirichletTwist p₂.1.2 (-τ p₂.1 p₂.2) pr).re / (pr : ℝ) := by
      calc _ = ∑ pr ∈ primesInRange 0 x₀, (1 / (pr : ℝ)) *
            ((∑ p₁ ∈ S.attach, starRingEnd ℂ (dirichletTwist p₁.1.2 (-τ p₁.1 p₁.2) pr)) *
              starRingEnd ℂ (∑ p₂ ∈ S.attach,
                starRingEnd ℂ (dirichletTwist p₂.1.2 (-τ p₂.1 p₂.2) pr))).re := by
            refine Finset.sum_congr rfl fun pr hp ↦ ?_
            have hpr_pos : (0 : ℝ) < pr := Nat.cast_pos.mpr (mem_primesInRange.mp hp).1.pos
            rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, one_div_pow,
              Real.sq_sqrt hpr_pos.le, ← Complex.normSq_eq_norm_sq, Complex.mul_conj,
              Complex.ofReal_re]
        _ = ∑ pr ∈ primesInRange 0 x₀, ∑ p₁ ∈ S.attach, ∑ p₂ ∈ S.attach,
              (starRingEnd ℂ (dirichletTwist p₁.1.2 (-τ p₁.1 p₁.2) pr) *
                dirichletTwist p₂.1.2 (-τ p₂.1 p₂.2) pr).re / (pr : ℝ) := by
            refine Finset.sum_congr rfl fun pr _ ↦ ?_
            rw [map_sum, Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
            rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
            rw [starRingEnd_self_apply, mul_comm (1 / (pr : ℝ)), mul_one_div]
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_comm
    rw [hsq1, hsq2] at hcs1
    exact (pow_le_pow_left₀ (by positivity) hsum_lb 2).trans hcs1
  let C_off : ℝ := Real.log (7 * Real.log (Real.log q) + 13) + C₁ + 24
  have hC_off_nn : 0 ≤ C_off := by
    have : 1 ≤ 7 * Real.log (Real.log q) + 13 := by linarith
    have := Real.log_nonneg this
    dsimp [C_off]; linarith
  have hoff_term : ∀ p₁ ∈ S.attach, ∀ p₂ ∈ S.attach,
      ∑ pr ∈ primesInRange 0 x₀,
        (starRingEnd ℂ (dirichletTwist p₁.1.2 (-τ p₁.1 p₁.2) pr) *
          dirichletTwist p₂.1.2 (-τ p₂.1 p₂.2) pr).re / (pr : ℝ) ≤
      if p₁ = p₂ then H else C_off := fun p₁ _ p₂ _ ↦ by
    by_cases heq : p₁ = p₂
    · rw [ite_eq_left heq]
      refine Finset.sum_le_sum fun pr hp ↦ ?_
      have hpr_pos : (0 : ℝ) < pr := Nat.cast_pos.mpr (mem_primesInRange.mp hp).1.pos
      have h1 : (starRingEnd ℂ (dirichletTwist p₁.1.2 (-τ p₁.1 p₁.2) pr) *
          dirichletTwist p₂.1.2 (-τ p₂.1 p₂.2) pr).re ≤ 1 := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj]
        simpa using mul_le_mul (norm_dirichletTwist_le_one p₁.1.2 _ pr)
          (norm_dirichletTwist_le_one p₂.1.2 _ pr) (norm_nonneg _) zero_le_one
      exact div_le_div_of_nonneg_right h1 hpr_pos.le
    · rw [ite_eq_right heq]
      have hp₁_mem := Finset.mem_sigma.mp (hS_sub p₁.2)
      have hp₂_mem := Finset.mem_sigma.mp (hS_sub p₂.2)
      have hd₁ : p₁.1.1 ∣ r₀ := Nat.dvd_of_mem_divisors hp₁_mem.1
      have hd₂ : p₂.1.1 ∣ r₀ := Nat.dvd_of_mem_divisors hp₂_mem.1
      have : NeZero p₁.1.1 := ⟨(Nat.pos_of_dvd_of_pos hd₁ hr₀).ne'⟩
      have : NeZero p₂.1.1 := ⟨(Nat.pos_of_dvd_of_pos hd₂ hr₀).ne'⟩
      have hprim₁ : p₁.1.2.IsPrimitive := DirichletCharacter.mem_primitiveFinset_iff.mp hp₁_mem.2
      have hprim₂ : p₂.1.2.IsPrimitive := DirichletCharacter.mem_primitiveFinset_iff.mp hp₂_mem.2
      have hne_sig : p₁.1 ≠ p₂.1 := fun h ↦ heq (Subtype.ext h)
      have hτ₁_bd : |τ p₁.1 p₁.2| ≤ (Real.log q) ^ 2 :=
        (abs_le.mpr (hτ_mem p₁.1 p₁.2)).trans hT₀
      have hτ₂_bd : |τ p₂.1 p₂.2| ≤ (Real.log q) ^ 2 :=
        (abs_le.mpr (hτ_mem p₂.1 p₂.2)).trans hT₀
      exact offdiag_prime_re_sum_le hr₀ hd₁ hd₂ hr₀_le p₁.1.2 p₂.1.2 hprim₁ hprim₂ hne_sig
        hτ₁_bd hτ₂_bd hx₀_ge3 hq3 hL_dist
  have hdouble_bd : ∑ p₁ ∈ S.attach, ∑ p₂ ∈ S.attach, ∑ pr ∈ primesInRange 0 x₀,
        (starRingEnd ℂ (dirichletTwist p₁.1.2 (-τ p₁.1 p₁.2) pr) *
          dirichletTwist p₂.1.2 (-τ p₂.1 p₂.2) pr).re / (pr : ℝ) ≤
      (S.card : ℝ) * H + (S.card : ℝ) ^ 2 * C_off := by
    calc _ ≤ ∑ p₁ ∈ S.attach, ∑ p₂ ∈ S.attach, (if p₁ = p₂ then H else C_off) :=
          Finset.sum_le_sum fun p₁ hp₁ ↦ Finset.sum_le_sum fun p₂ hp₂ ↦ hoff_term p₁ hp₁ p₂ hp₂
      _ ≤ ∑ p₁ ∈ S.attach, (H + (S.card : ℝ) * C_off) := by
          refine Finset.sum_le_sum fun p₁ hp₁ ↦ ?_
          calc ∑ p₂ ∈ S.attach, (if p₁ = p₂ then H else C_off)
              ≤ ∑ p₂ ∈ S.attach, ((if p₁ = p₂ then H else 0) + C_off) :=
                Finset.sum_le_sum fun p₂ _ ↦ by split_ifs <;> linarith
            _ = (∑ p₂ ∈ S.attach, if p₁ = p₂ then H else 0) + ∑ _p₂ ∈ S.attach, C_off :=
                Finset.sum_add_distrib
            _ = H + (S.card : ℝ) * C_off := by
                rw [Finset.sum_ite_eq, ite_eq_left hp₁, Finset.sum_const, Finset.card_attach,
                  nsmul_eq_mul]
      _ = (S.card : ℝ) * H + (S.card : ℝ) ^ 2 * C_off := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; ring
  have hC_off_small : C_off ≤ H / 800 := by
    have hlog_bd : Real.log (7 * Real.log (Real.log q) + 13) ≤
        2 * Real.sqrt (7 * Real.log (Real.log q) + 13) :=
      two_mul_sqrt_le_of_log (by linarith)
    have hsqrt_bd : Real.sqrt (7 * Real.log (Real.log q) + 13) ≤
        3 * Real.sqrt (Real.log (Real.log q)) + 4 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ Real.log (Real.log q) by linarith),
        Real.sqrt_nonneg (Real.log (Real.log q))]
    have hL_sqrt : Real.sqrt L₀ ≤ Real.sqrt (Real.log (Real.log q)) := Real.sqrt_le_sqrt hllq_ge
    have hL_val : Real.sqrt L₀ = 1600 * (C₁ + 50) + 10000 :=
      Real.sqrt_sq (by positivity)
    have hll_sq : Real.log (Real.log q) = Real.sqrt (Real.log (Real.log q)) ^ 2 :=
      (Real.sq_sqrt (by linarith)).symm
    have h1 : 800 * C_off ≤ (1 / 2 : ℝ) * Real.log (Real.log q) - 23 := by
      dsimp [C_off]
      nlinarith [Real.sqrt_nonneg (Real.log (Real.log q))]
    linarith
  have hquad : ((S.card : ℝ) * ((1 / 20 : ℝ) * H)) ^ 2 ≤
      H * ((S.card : ℝ) * H + (S.card : ℝ) ^ 2 * (H / 800)) :=
    hcs.trans (mul_le_mul_of_nonneg_left (hdouble_bd.trans (by gcongr)) hH_pos.le)
  have hS_real : (S.card : ℝ) ≤ 800 := by
    have hH2_pos : 0 < H ^ 2 := sq_pos_of_pos hH_pos
    have hquad2 : ((S.card : ℝ) ^ 2 / 400) * H ^ 2 ≤
        ((S.card : ℝ) + (S.card : ℝ) ^ 2 / 800) * H ^ 2 := by linarith only [hquad]
    have hquad3 : (S.card : ℝ) ^ 2 / 400 ≤ (S.card : ℝ) + (S.card : ℝ) ^ 2 / 800 :=
      le_of_mul_le_mul_right hquad2 hH2_pos
    have hS_pos_r : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_pos
    nlinarith
  exact_mod_cast hS_real

/-- **Uniform L-function upper bound off the Halász exceptional set**: for $q \ge Q_0$,
$1 \le r < q$, $\chi \pmod q$ primitive, $\xi \pmod r$, and $x_0 \le N''$ with
$x_0 \ge \exp((\log q)^{1/2})$ and $\log\log N'' \le \frac{21}{20}\log\log x_0$, if
$\mathbb{D}^2(\chi, \xi n^{it}; x_0) \ge \frac{19}{20} \sum_{p \le x_0} \frac{1}{p}$, then
$\|L(\mathrm{Ind}_q^{qr}(\chi) \cdot \mathrm{Ind}_r^{qr}(\xi)^{-1}, 1 + 1/\log N'' + it)\|
\le (\log N'')^{1/10}$. -/
theorem norm_LFunction_le_of_not_halasz_exceptional :
    ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧ ∀ {q r N'' : ℕ} [NeZero q] [NeZero r], Q₀ ≤ q → r < q →
      ∀ (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ r),
        χ.IsPrimitive → ∀ {x₀ t : ℝ},
        Real.exp ((Real.log q) ^ (1 / 2 : ℝ)) ≤ x₀ → x₀ ≤ N'' →
        Real.log (Real.log (N'' : ℝ)) ≤ (21 / 20 : ℝ) * Real.log (Real.log x₀) →
        (19 / 20 : ℝ) * ∑ pr ∈ primesInRange 0 x₀, (1 : ℝ) / pr ≤
          Pretentious.distanceSq (Pretentious.dirichletTwist χ 0)
            (Pretentious.dirichletTwist ξ t) x₀ →
        ‖((χ.changeLevel (dvd_mul_right q r)) *
            (ξ.changeLevel (dvd_mul_left r q))⁻¹).LFunction
            (1 + 1 / Real.log (N'' : ℝ) + Complex.I * t)‖ ≤
          (Real.log (N'' : ℝ)) ^ (1 / 10 : ℝ) := by
  obtain ⟨C₀, hC₀, hL_bridge⟩ := Pretentious.exists_abs_sum_primes_re_sub_log_norm_LFunction_le
  let L₀ : ℝ := 1000 * (C₀ + 50)
  let Q₀ : ℕ := max 3 ⌈Real.exp (Real.exp L₀)⌉₊
  refine ⟨Q₀, le_max_left 3 _, fun {q r N''} _ _ hq hrq χ ξ hχ {x₀ t}
    hx₀ hx₀N hll_ratio hdist ↦ ?_⟩
  have hq3 : 3 ≤ q := (le_max_left 3 _).trans hq
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hllq_ge : L₀ ≤ Real.log (Real.log q) := by
    have h1 : Real.exp (Real.exp L₀) ≤ q :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 _).trans hq)
    have h2 : Real.exp L₀ ≤ Real.log q :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)
    exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h2)
  have hlogq_gt1 : 1 < Real.log q :=
    (Real.lt_log_iff_exp_lt hq_pos).mpr (Real.exp_one_lt_three.trans_le (by exact_mod_cast hq3))
  have hlogx₀_ge : (Real.log q) ^ (1 / 2 : ℝ) ≤ Real.log x₀ :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hx₀)
  have hllx₀_ge : (1 / 2 : ℝ) * Real.log (Real.log q) ≤ Real.log (Real.log x₀) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hlogx₀_ge
    rwa [Real.log_rpow (by linarith)] at h
  have hx₀_ge3 : 3 ≤ x₀ := by
    have hq_l : 4 ≤ Real.log q := by
      have h4 : (4 : ℝ) ≤ Real.exp L₀ :=
        (Real.add_one_le_exp L₀).trans' (by dsimp [L₀]; linarith)
      exact h4.trans ((Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 _).trans hq))))
    have hL : 2 ≤ (Real.log q) ^ (1 / 2 : ℝ) := by
      calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
        _ ≤ (Real.log q) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hq_l (by norm_num)
    have : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact this.trans ((Real.exp_le_exp.mpr hL).trans hx₀)
  have hN''_ge3 : (3 : ℝ) ≤ N'' := hx₀_ge3.trans hx₀N
  have hlogN_gt1 : 1 < Real.log (N'' : ℝ) :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (Real.exp_one_lt_three.trans_le hN''_ge3)
  have hllN_ge : L₀ / 2 ≤ Real.log (Real.log (N'' : ℝ)) := by
    have h1 : Real.log (Real.log x₀) ≤ Real.log (Real.log (N'' : ℝ)) :=
      Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hx₀N)
    linarith
  let Q : ℕ := q * r
  let ψ : DirichletCharacter ℂ Q :=
    (χ.changeLevel (dvd_mul_right q r)) * (ξ.changeLevel (dvd_mul_left r q))⁻¹
  have hψ_ne : ψ ≠ 1 := by
    intro h1eq
    have heq : χ.changeLevel (dvd_mul_right q r) = ξ.changeLevel (dvd_mul_left r q) :=
      mul_inv_eq_one.mp h1eq
    have hcond_eq : q = ξ.conductor := by
      have hL := congrArg DirichletCharacter.conductor heq
      rwa [DirichletCharacter.conductor_changeLevel _ (dvd_mul_right q r),
        DirichletCharacter.conductor_changeLevel _ (dvd_mul_left r q),
        (DirichletCharacter.isPrimitive_def _).mp hχ] at hL
    have hle : ξ.conductor ≤ r :=
      Nat.le_of_dvd (NeZero.pos r) ξ.conductor_dvd_level
    omega
  have hprimes_eq_x₀ : primesInRange 0 x₀ = Nat.primesLE ⌊x₀⌋₊ := by
    ext p; rw [mem_primesInRange, Nat.mem_primesLE]
    exact ⟨fun ⟨hp, _, hpx⟩ ↦ ⟨(Nat.le_floor_iff (by linarith)).mpr hpx, hp⟩,
      fun ⟨hpx, hp⟩ ↦ ⟨hp, Nat.cast_pos.mpr hp.pos, (Nat.le_floor_iff (by linarith)).mp hpx⟩⟩
  have hprimes_eq_N : primesInRange 0 (N'' : ℝ) = Nat.primesLE ⌊(N'' : ℝ)⌋₊ := by
    ext p; rw [mem_primesInRange, Nat.mem_primesLE]
    exact ⟨fun ⟨hp, _, hpx⟩ ↦ ⟨(Nat.le_floor_iff (by linarith)).mpr hpx, hp⟩,
      fun ⟨hpx, hp⟩ ↦ ⟨hp, Nat.cast_pos.mpr hp.pos, (Nat.le_floor_iff (by linarith)).mp hpx⟩⟩
  have hmert_x₀ := (abs_le.mp (Nat.abs_sum_primesLE_one_div_sub_log_log_le
    (by linarith : 2 ≤ x₀))).1
  have hmert_N := (abs_le.mp (Nat.abs_sum_primesLE_one_div_sub_log_log_le
    (by linarith : (2 : ℝ) ≤ N''))).2
  have hconj_char : ∀ {M : ℕ} (η : DirichletCharacter ℂ M) (a : ZMod M),
      starRingEnd ℂ (η a) = η⁻¹ a := fun {M} η a ↦ by
    by_cases ha : IsUnit a
    · have hn : ‖η a‖ = 1 := by simpa only [IsUnit.unit_spec] using η.unit_norm_eq_one ha.unit
      rw [MulChar.inv_apply_eq_inv']
      exact eq_inv_of_mul_eq_one_right (by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one])
    · rw [MulChar.map_nonunit η ha, MulChar.map_nonunit η⁻¹ ha, map_zero]
  have hds_eq : distanceSq (fun _ ↦ 1) (dirichletTwist ψ⁻¹ t) x₀ =
      distanceSq (dirichletTwist χ 0) (dirichletTwist ξ t) x₀ := by
    rw [distanceSq_def, distanceSqOn_def, distanceSq_def, distanceSqOn_def]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hprime : p.Prime := (mem_primesInRange.mp hp).1
    rw [one_mul, dirichletTwist_apply_of_ne_zero ψ⁻¹ t hprime.ne_zero,
      dirichletTwist_apply_of_ne_zero χ 0 hprime.ne_zero,
      dirichletTwist_apply_of_ne_zero ξ t hprime.ne_zero]
    by_cases hpQ : p ∣ Q
    · have hnuQ : ¬ IsUnit (p : ZMod Q) := by
        rw [ZMod.isUnit_iff_coprime, hprime.coprime_iff_not_dvd]; exact not_not.mpr hpQ
      rw [MulChar.map_nonunit ψ⁻¹ hnuQ, zero_mul, map_zero, Complex.zero_re]
      rcases hprime.dvd_mul.mp hpQ with hpq | hpr
      · have hnuq : ¬ IsUnit (p : ZMod q) := by
          rw [ZMod.isUnit_iff_coprime, hprime.coprime_iff_not_dvd]; exact not_not.mpr hpq
        rw [MulChar.map_nonunit χ hnuq, zero_mul, zero_mul, Complex.zero_re]
      · have hnur : ¬ IsUnit (p : ZMod r) := by
          rw [ZMod.isUnit_iff_coprime, hprime.coprime_iff_not_dvd]; exact not_not.mpr hpr
        rw [MulChar.map_nonunit ξ hnur, zero_mul, map_zero, mul_zero, Complex.zero_re]
    · have hcopQ : IsCoprime (p : ℤ) (Q : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (hprime.coprime_iff_not_dvd.mpr hpQ)
      have hc1 : (χ.changeLevel (dvd_mul_right q r)) (p : ZMod Q) = χ (p : ZMod q) := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (dvd_mul_right q r) hcopQ
      have hc2 : (ξ.changeLevel (dvd_mul_left r q)) (p : ZMod Q) = ξ (p : ZMod r) := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ξ (dvd_mul_left r q) hcopQ
      have hψ_val : ψ (p : ZMod Q) = χ (p : ZMod q) * (ξ (p : ZMod r))⁻¹ := by
        dsimp [ψ]
        rw [MulChar.inv_apply_eq_inv', hc1, hc2]
      rw [map_mul, hconj_char, inv_inv, hψ_val, map_mul, hconj_char, MulChar.inv_apply_eq_inv',
        ← archTwist_apply_of_ne_zero t hprime.ne_zero, star_archTwist,
        Complex.ofReal_zero, mul_zero, Complex.cpow_zero, mul_one, mul_assoc]
  have hmono : distanceSq (fun _ ↦ 1) (dirichletTwist ψ⁻¹ t) x₀ ≤
      distanceSq (fun _ ↦ 1) (dirichletTwist ψ⁻¹ t) (N'' : ℝ) :=
    distanceSqOn_mono (y₁ := 0) (y₂ := 0) (x₁ := x₀) (x₂ := (N'' : ℝ))
      le_rfl hx₀N (fun _ _ ↦ by simp) (fun p _ ↦ norm_dirichletTwist_le_one ψ⁻¹ t p)
  have hds_N : distanceSq (fun _ ↦ 1) (dirichletTwist ψ⁻¹ t) (N'' : ℝ) =
      (∑ p ∈ Nat.primesLE ⌊(N'' : ℝ)⌋₊, (1 : ℝ) / p) -
        ∑ p ∈ (Finset.Icc 1 ⌊(N'' : ℝ)⌋₊).filter Nat.Prime,
          (ψ (p : ZMod Q) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re / (p : ℝ) := by
    rw [distanceSq_def, distanceSqOn_def, hprimes_eq_N, Nat.primesLE_eq_filter_Icc_one,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    rw [one_mul, dirichletTwist_apply_of_ne_zero ψ⁻¹ t hprime.ne_zero, map_mul, hconj_char,
      inv_inv, ← archTwist_apply_of_ne_zero t hprime.ne_zero, star_archTwist,
      archTwist_apply_of_ne_zero (-t) hprime.ne_zero, Complex.ofReal_neg, mul_neg, sub_div]
  have hbridge := (abs_le.mp (hL_bridge ψ t hN''_ge3)).1
  have hlogL_le : Real.log ‖ψ.LFunction (1 + 1 / Real.log (N'' : ℝ) + Complex.I * t)‖ ≤
      (1 / 10 : ℝ) * Real.log (Real.log (N'' : ℝ)) := by
    have h1 : (20 / 21 : ℝ) * Real.log (Real.log (N'' : ℝ)) - 23 ≤
        ∑ pr ∈ primesInRange 0 x₀, (1 : ℝ) / pr := by
      rw [hprimes_eq_x₀]; linarith
    have h2 : (19 / 21 : ℝ) * Real.log (Real.log (N'' : ℝ)) - 22 ≤
        distanceSq (fun _ ↦ 1) (dirichletTwist ψ⁻¹ t) (N'' : ℝ) := by
      linarith
    have h3 : Real.log ‖ψ.LFunction (1 + 1 / Real.log (N'' : ℝ) + Complex.I * t)‖ ≤
        (2 / 21 : ℝ) * Real.log (Real.log (N'' : ℝ)) + C₀ + 45 := by
      linarith
    have h4 : (2 / 21 : ℝ) * Real.log (Real.log (N'' : ℝ)) + C₀ + 45 ≤
        (1 / 10 : ℝ) * Real.log (Real.log (N'' : ℝ)) := by
      dsimp [L₀] at hllN_ge
      linarith
    exact h3.trans h4
  have hrpow_eq : Real.log ((Real.log (N'' : ℝ)) ^ (1 / 10 : ℝ)) =
      (1 / 10 : ℝ) * Real.log (Real.log (N'' : ℝ)) :=
    Real.log_rpow (by linarith : 0 < Real.log (N'' : ℝ)) (1 / 10 : ℝ)
  by_cases hzero : ‖ψ.LFunction (1 + 1 / Real.log (N'' : ℝ) + Complex.I * t)‖ = 0
  · rw [hzero]; exact Real.rpow_nonneg (by linarith) _
  · have hpos : 0 < ‖ψ.LFunction (1 + 1 / Real.log (N'' : ℝ) + Complex.I * t)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    exact (Real.log_le_log_iff hpos (Real.rpow_pos_of_pos (by linarith) _)).mp
      (hlogL_le.trans_eq hrpow_eq.symm)

end Pretentious
