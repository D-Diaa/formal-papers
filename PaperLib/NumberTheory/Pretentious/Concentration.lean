module

public import PaperLib.NumberTheory.Pretentious.Basic

import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
import PaperLib.NumberTheory.Sieve.TuranKubilius
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# Pretentious Concentration Inequality in Arithmetic Progressions

This module proves an unconditional concentration inequality for `1`-bounded multiplicative
functions along coprime arithmetic progressions $Q n + a$ ($1 \le n \le x$), following
Klurman–Mangerel–Pohoata–Teräväinen (2021, Lemma 2.5):
$$
\frac{1}{x} \sum_{1 \le n \le x}
  \bigl|f(Q n + a) - \chi(a)(Q n)^{it} \exp(F(f, \chi, t; N, Q, x))\bigr|
  \le C \Bigl(\mathbb{D}(f, \chi(\cdot)(\cdot)^{it}; N, x) + \frac{1}{\sqrt{N}}\Bigr)
$$
for all sufficiently large $x$, with an explicit universal constant $C = 24$ independent of $f$,
$\chi$, $q$, $t$, $N$, $Q$, and $a$. The proof combines left-half-plane exponential contraction,
`TauCeti.norm_prod_sub_prod_le_sum_norm_sub`, the progression Turán–Kubilius inequality
(`Nat.sum_norm_progressionAdditiveSum_sub_le`), explicit Mertens prime-reciprocal bounds
(`Nat.abs_sum_primesLE_one_div_sub_log_log_le`), and Chebyshev's upper bound
(`Nat.primeCounting_floor_le_mul_div_log`).

## Main declarations

* `Pretentious.progressionExpExponent`, `Pretentious.progressionExpExponent_def`,
  `Pretentious.progressionExpExponent_eq_zero_of_le`,
  `Pretentious.progressionExpExponent_eq_zero_lower`,
  `Pretentious.progressionExpExponent_re_nonpos`,
  `Pretentious.norm_exp_progressionExpExponent_le_one`.
* `Pretentious.norm_exp_sub_exp_le_of_re_nonpos`, `Pretentious.norm_sub_exp_sub_one_le`.
* `Pretentious.concentration_arithmeticProgression`,
  `Pretentious.exists_concentration_arithmeticProgression`.
-/

@[expose] public section

open Filter
open scoped BigOperators

namespace Pretentious

/-! ### Elementary Complex Exponential Bounds -/

section AnalyticHelpers

/-- The complex exponential is $1$-Lipschitz on the closed left half-plane $\{z : \mathrm{Re}(z)
\le 0\}$: if $\mathrm{Re}(u) \le 0$ and $\mathrm{Re}(v) \le 0$, then
$\|\exp(u) - \exp(v)\| \le \|u - v\|$. -/
theorem norm_exp_sub_exp_le_of_re_nonpos {u v : ℂ} (hu : u.re ≤ 0) (hv : v.re ≤ 0) :
    ‖Complex.exp u - Complex.exp v‖ ≤ ‖u - v‖ := by
  have hconv : Convex ℝ {z : ℂ | z.re ≤ 0} := fun x hx y hy a b ha hb _ ↦ by
    change (a • x + b • y).re ≤ 0
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)
  simpa only [one_mul] using hconv.norm_image_sub_le_of_norm_deriv_le (C := 1)
    (fun _ _ ↦ Complex.differentiableAt_exp)
    (fun z hz ↦ by rw [Complex.deriv_exp, Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hz)
    hv hu

private lemma norm_sub_one_sq_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖z - 1‖ ^ 2 ≤ 2 * (1 - z.re) := by
  have hnorm : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hnorm ⊢
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]; nlinarith

/-- On the closed unit disk $\|z\| \le 1$, $\|z - \exp(z - 1)\| \le 2 (1 - \mathrm{Re}(z))$. -/
theorem norm_sub_exp_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖z - Complex.exp (z - 1)‖ ≤ 2 * (1 - z.re) := by
  set w : ℂ := z - 1
  have hw_re : w.re ≤ 0 := by
    simp only [w, Complex.sub_re, Complex.one_re]; linarith [(Complex.re_le_norm z).trans hz]
  let φ : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * w) - 1 - (t : ℂ) * w
  have hderiv : ∀ t : ℝ, HasDerivAt φ ((Complex.exp ((t : ℂ) * w) - 1) * w) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * w))
        (Complex.exp ((t : ℂ) * w) * w) t := (Complex.hasDerivAt_exp _).comp t hlin
    convert (hexp.sub_const (1 : ℂ)).sub hlin using 1; ring
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv φ t‖ ≤ ‖w‖ ^ 2 := fun t ht ↦ by
    rw [(hderiv t).deriv, norm_mul, sq]
    have htre : ((t : ℂ) * w).re ≤ 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos ht.1 hw_re
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)
    rw [← Complex.exp_zero]
    refine (norm_exp_sub_exp_le_of_re_nonpos htre (by simp)).trans ?_
    rw [sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)).trans_eq (one_mul _)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hderiv t).differentiableAt) hbound
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  rw [show φ 1 = Complex.exp (z - 1) - z by simp only [φ, w, Complex.ofReal_one, one_mul]; ring,
    show φ 0 = 0 by simp [φ], sub_zero, sub_zero, Real.norm_eq_abs, abs_one, mul_one,
    norm_sub_rev] at hmvt
  exact hmvt.trans (norm_sub_one_sq_le hz)

end AnalyticHelpers

/-! ### Progression Exponential Model Exponent -/

section ProgressionExpExponent

/-- The prime-sum exponent
$F(f, \chi, t; N, Q, x) := \sum_{N < p \le x,\, p \nmid Q}
\frac{f(p)\overline{\chi(p) p^{it}} - 1}{p}$
appearing in the pretentious concentration inequality along progressions modulo $Q$. -/
noncomputable def progressionExpExponent (f : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (N Q : ℕ) (x : ℝ) : ℂ :=
  ∑ p ∈ (primesInRange N x).filter (fun p ↦ ¬ p ∣ Q),
    (f p * starRingEnd ℂ (dirichletTwist χ t p) - 1) / (p : ℂ)

/-- Definitional unfolding of `Pretentious.progressionExpExponent`. -/
theorem progressionExpExponent_def (f : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (N Q : ℕ) (x : ℝ) :
    progressionExpExponent f χ t N Q x =
      ∑ p ∈ (primesInRange N x).filter (fun p ↦ ¬ p ∣ Q),
        (f p * starRingEnd ℂ (dirichletTwist χ t p) - 1) / (p : ℂ) := rfl

/-- When $x \le N$, the prime range $(N, x]$ is empty and `progressionExpExponent` vanishes. -/
theorem progressionExpExponent_eq_zero_of_le (f : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {N : ℕ} (Q : ℕ) {x : ℝ} (hx : x ≤ (N : ℝ)) :
    progressionExpExponent f χ t N Q x = 0 := by
  rw [progressionExpExponent_def]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  exfalso; rcases mem_primesInRange.mp (Finset.mem_filter.mp hp).1 with ⟨_, hNp, hpx⟩; linarith

/-- If every prime $p \le N$ divides $Q$, then lowering the cutoff from $N$ to $0$ does not change
`progressionExpExponent`. -/
theorem progressionExpExponent_eq_zero_lower (f : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {N Q : ℕ} (hpQ : ∀ p : ℕ, p.Prime → p ≤ N → p ∣ Q) (x : ℝ) :
    progressionExpExponent f χ t 0 Q x = progressionExpExponent f χ t N Q x := by
  rw [progressionExpExponent_def, progressionExpExponent_def]; congr 1; ext p
  simp only [Finset.mem_filter, mem_primesInRange]
  exact ⟨fun ⟨⟨hpr, _, hpx⟩, hndvd⟩ ↦
    ⟨⟨hpr, lt_of_not_ge fun hle ↦ hndvd (hpQ p hpr (by exact_mod_cast hle)), hpx⟩, hndvd⟩,
    fun ⟨⟨hpr, _, hpx⟩, hndvd⟩ ↦ ⟨⟨hpr, by exact_mod_cast hpr.pos, hpx⟩, hndvd⟩⟩

private lemma norm_mul_conj_dirichletTwist_le_one {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    ‖f n * starRingEnd ℂ (dirichletTwist χ t n)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_mul (hf n) (norm_dirichletTwist_le_one χ t n)
    (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma norm_mul_conj_dirichletTwist_sub_one_le {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    ‖f n * starRingEnd ℂ (dirichletTwist χ t n) - 1‖ ≤ 2 :=
  (norm_sub_le _ _).trans <| by
    rw [norm_one]; linarith [norm_mul_conj_dirichletTwist_le_one hf χ t n]

/-- For any `1`-bounded function $f$, the real part of `progressionExpExponent` is nonpositive. -/
theorem progressionExpExponent_re_nonpos {f : ℕ → ℂ} (hf : ∀ p : ℕ, ‖f p‖ ≤ 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (N Q : ℕ) (x : ℝ) :
    (progressionExpExponent f χ t N Q x).re ≤ 0 := by
  rw [progressionExpExponent_def, Complex.re_sum]
  refine Finset.sum_nonpos fun p _ ↦ ?_
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg p)
  simp only [Complex.sub_re, Complex.one_re]
  linarith [(Complex.re_le_norm _).trans (norm_mul_conj_dirichletTwist_le_one hf χ t p)]

/-- For any `1`-bounded function $f$, $\|\exp(\mathrm{progressionExpExponent})\| \le 1$. -/
theorem norm_exp_progressionExpExponent_le_one {f : ℕ → ℂ} (hf : ∀ p : ℕ, ‖f p‖ ≤ 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (N Q : ℕ) (x : ℝ) :
    ‖Complex.exp (progressionExpExponent f χ t N Q x)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]; exact progressionExpExponent_re_nonpos hf χ t N Q x

end ProgressionExpExponent

/-! ### Private Proof Helpers for Pretentious Concentration -/

section ConcentrationProof

private lemma coprime_progression_right {Q a : ℕ} (haQ : Nat.Coprime a Q) (n : ℕ) :
    Nat.Coprime (Q * n + a) Q := by
  simpa [Nat.mul_comm, Nat.add_comm] using (Nat.coprime_add_mul_right_left a Q n).mpr haQ

private lemma card_primesInRange_filter_le (N Q : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (((primesInRange N y).filter (fun p ↦ ¬ p ∣ Q)).card : ℝ) ≤ y := by
  have hsub : (primesInRange N y).filter (fun p ↦ ¬ p ∣ Q) ⊆ Finset.Icc 1 ⌊y⌋₊ := fun p hp ↦ by
    rcases mem_primesInRange.mp (Finset.mem_filter.mp hp).1 with ⟨hpr, _, hpy⟩
    exact Finset.mem_Icc.mpr ⟨hpr.one_lt.le, (Nat.le_floor_iff hy).mpr hpy⟩
  exact (Nat.cast_le.mpr (by simpa [Nat.card_Icc] using Finset.card_le_card hsub)).trans
    (Nat.floor_le hy)

private lemma card_primesInRange_filter_le_primeCounting {y z : ℝ} (hz : 0 ≤ z) (Q : ℕ) :
    (((primesInRange y z).filter (fun p ↦ ¬ p ∣ Q)).card : ℝ) ≤ (Nat.primeCounting ⌊z⌋₊ : ℝ) := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact_mod_cast Finset.card_le_card fun p hp ↦ by
    rcases mem_primesInRange.mp (Finset.mem_filter.mp hp).1 with ⟨hpr, _, hpz⟩
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hz).mpr hpz, hpr⟩

private lemma sum_Icc_sum_filter_dvd (M Q a : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 M, ∑ p ∈ S with p ∣ Q * n + a, w p =
      ∑ p ∈ S, ((Nat.progressionDivisibleFinset M Q a p).card : ℝ) * w p := by
  simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_filter, ← Nat.progressionDivisibleFinset_def, Finset.sum_const, nsmul_eq_mul]

private lemma sum_progressionDivisible_mul_le (M Q a : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ Q) (w : ℕ → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p) :
    ∑ p ∈ S, ((Nat.progressionDivisibleFinset M Q a p).card : ℝ) * w p ≤
      (M : ℝ) * (∑ p ∈ S, w p / (p : ℝ)) + ∑ p ∈ S, w p := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rcases hS p hp with ⟨hpr, hpndvdQ⟩
  exact (mul_le_mul_of_nonneg_right (Nat.card_progressionDivisibleFinset_le_div_add_one M a hpr.pos
    (hpr.coprime_iff_not_dvd.mpr hpndvdQ)) (hw p hp)).trans_eq (by ring)

private lemma sum_one_sub_re_div_le_sq_distanceOn {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {y x : ℝ} {S : Finset ℕ}
    (hS : S ⊆ primesInRange y x) :
    ∑ p ∈ S, (1 - (f p * starRingEnd ℂ (dirichletTwist χ t p)).re) / (p : ℝ) ≤
      (distanceOn f (dirichletTwist χ t) y x) ^ 2 := by
  rw [sq_distanceOn (fun p _ ↦ hf p) (fun p _ ↦ norm_dirichletTwist_le_one χ t p), distanceSqOn_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg hS fun p _ _ ↦ div_nonneg ?_ (Nat.cast_nonneg p)
  have hgp := norm_mul_conj_dirichletTwist_le_one hf χ t p
  linarith [Complex.re_le_norm (f p * starRingEnd ℂ (dirichletTwist χ t p))]

private lemma rpow_four_quarter_cancel {r : ℝ} (hr : 0 ≤ r) : (r ^ 4) ^ (1 / 4 : ℝ) = r := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr]; norm_num

private lemma rpow_quarter_le_self {x : ℝ} (hx : 1 ≤ x) : x ^ (1 / 4 : ℝ) ≤ x := by
  simpa using Real.rpow_le_rpow_of_exponent_le hx (show (1 / 4 : ℝ) ≤ 1 by norm_num)

private lemma sum_Icc_one_div_le_two_mul_sqrt (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  have hterm : ∀ n ∈ Finset.Icc 1 M,
      (1 : ℝ) / (n : ℝ) ≤ 2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) := fun n hn ↦ by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hsq : Real.sqrt (n : ℝ) ^ 2 - Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 = 1 := by
      rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_sub hn1, Nat.cast_one]
      ring
    have hle1 := Real.sqrt_le_sqrt (show ((n - 1 : ℕ) : ℝ) ≤ n by exact_mod_cast Nat.sub_le n 1)
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [div_le_iff₀ hn_pos]; nlinarith [Real.sq_sqrt hn_pos.le, sq_nonneg (Real.sqrt (n : ℝ) - 1)]
  refine (Finset.sum_le_sum hterm).trans_eq ?_; rw [← Finset.mul_sum]
  rw [Finset.sum_bij (t := Finset.range M)
      (g := fun k : ℕ ↦ Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) (fun n _ ↦ n - 1)
      (fun n hn ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega))
      (fun _ hn₁ _ hn₂ h ↦ by have := Finset.mem_Icc.mp hn₁; have := Finset.mem_Icc.mp hn₂; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
        by omega⟩)
      (fun n hn ↦ by rw [show n - 1 + 1 = n by have := Finset.mem_Icc.mp hn; omega]),
    Finset.sum_range_sub (fun k : ℕ ↦ Real.sqrt (k : ℝ)) M]; simp

private lemma sum_Ioc_one_div_sq_le {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    ∑ k ∈ Finset.Ioc N K, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
  by_cases hNK : K ≤ N
  · rw [Finset.Ioc_eq_empty (not_lt.mpr hNK), Finset.sum_empty]; positivity
  · push Not at hNK
    have hterm : ∀ k ∈ Finset.Ioc N K,
        (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := fun k hk ↦ by
      have hNk : N < k := (Finset.mem_Ioc.mp hk).1
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < k))
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      rw [Nat.cast_sub (by omega), Nat.cast_one, div_sub_div _ _ hk1.ne' hk0.ne',
        one_mul, mul_one, show (k : ℝ) - ((k : ℝ) - 1) = 1 by ring]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos hk1 hk0) (by rw [sq]; nlinarith)
    refine (Finset.sum_le_sum hterm).trans <| (?_ : _ = 1 / (N : ℝ) - 1 / (K : ℝ)).trans_le
      (sub_le_self _ (by positivity))
    rw [Finset.sum_bij (t := Finset.range (K - N))
      (g := fun j : ℕ ↦ 1 / ((N + j : ℕ) : ℝ) - 1 / ((N + j + 1 : ℕ) : ℝ)) (fun k _ ↦ k - N - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Ioc.mp hk; omega))
      (fun _ hk₁ _ hk₂ h ↦ by have := Finset.mem_Ioc.mp hk₁; have := Finset.mem_Ioc.mp hk₂; omega)
      (fun j hj ↦ ⟨N + j + 1, Finset.mem_Ioc.mpr ⟨by omega,
        by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
      (fun k hk ↦ by
        have := Finset.mem_Ioc.mp hk
        rw [show N + (k - N - 1) = k - 1 by omega, show k - 1 + 1 = k by omega])]
    simpa only [add_zero, Nat.add_sub_of_le hNK.le, Nat.add_assoc] using
      Finset.sum_range_sub' (fun j : ℕ ↦ (1 : ℝ) / ((N + j : ℕ) : ℝ)) (K - N)

private lemma norm_natCast_cpow_add_sub_le (t : ℝ) {m a : ℕ} (hm : 0 < m) :
    ‖((m + a : ℕ) : ℂ) ^ (Complex.I * t) - (m : ℂ) ^ (Complex.I * t)‖ ≤
      |t| * (a : ℝ) / (m : ℝ) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmaR : (0 : ℝ) < (m + a : ℕ) := by positivity
  have hcpow : ∀ {r : ℝ}, 0 < r →
      (r : ℂ) ^ (Complex.I * t) = Complex.exp (Complex.I * (t : ℂ) * (Real.log r : ℂ)) :=
    fun hr ↦ by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
        ← Complex.ofReal_log hr.le]; ring_nf
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, hcpow hmaR, hcpow hmR]
  have hre : ∀ r : ℝ, (Complex.I * (t : ℂ) * (Real.log r : ℂ)).re ≤ 0 := fun _ ↦ by
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  have hstep := norm_exp_sub_exp_le_of_re_nonpos (hre ((m + a : ℕ) : ℝ)) (hre (m : ℝ))
  rw [show Complex.I * (t : ℂ) * (Real.log ((m + a : ℕ) : ℝ) : ℂ) -
        Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ) =
        Complex.I * (t : ℂ) * ((Real.log ((m + a : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) by
      push_cast; ring,
    norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, ← Real.log_div hmaR.ne' hmR.ne',
    show ((m + a : ℕ) : ℝ) / (m : ℝ) = 1 + (a : ℝ) / (m : ℝ) by
      rw [Nat.cast_add, add_div, div_self hmR.ne'],
    abs_of_nonneg (Real.log_nonneg (by linarith [div_nonneg (Nat.cast_nonneg a) hmR.le]))] at hstep
  have hlog := (Real.log_le_sub_one_of_pos (show 0 < 1 + (a : ℝ) / (m : ℝ) by positivity)).trans_eq
    (add_sub_cancel_left 1 _)
  exact hstep.trans ((mul_le_mul_of_nonneg_left hlog (abs_nonneg t)).trans_eq (by ring))

private lemma sum_primesInRange_rpow_quarter_one_div_le {x : ℝ} (hx : 16 ≤ x) :
    ∑ p ∈ primesInRange (x ^ (1 / 4 : ℝ)) x, (1 : ℝ) / (p : ℝ) ≤ 48 := by
  set y : ℝ := x ^ (1 / 4 : ℝ)
  have hy2 : 2 ≤ y := (rpow_four_quarter_cancel zero_le_two).symm ▸
    Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hsub : Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊x⌋₊ := fun p hp ↦ by
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono (rpow_quarter_le_self (by linarith))), hp.2⟩
  have hsdiff : primesInRange y x = Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊y⌋₊ := by
    ext p; simp only [mem_primesInRange, Finset.mem_sdiff, Nat.mem_primesLE]
    exact ⟨fun ⟨hpr, hyp, hpx⟩ ↦ ⟨⟨(Nat.le_floor_iff (by linarith)).mpr hpx, hpr⟩,
      fun ⟨hpy, _⟩ ↦ not_lt.mpr hpy ((Nat.floor_lt (by linarith)).mpr hyp)⟩,
      fun ⟨⟨hpx, hpr⟩, hnot⟩ ↦ ⟨hpr, (Nat.floor_lt (by linarith)).mp
        (lt_of_not_ge fun hle ↦ hnot ⟨hle, hpr⟩), (Nat.le_floor_iff (by linarith)).mp hpx⟩⟩
  have hsum_eq : ∑ p ∈ primesInRange y x, (1 : ℝ) / (p : ℝ) =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) -
        (∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / (p : ℝ)) := by rw [hsdiff, Finset.sum_sdiff_eq_sub hsub]
  have hmx := abs_le.mp (Nat.abs_sum_primesLE_one_div_sub_log_log_le (by linarith : (2 : ℝ) ≤ x))
  have hmy := abs_le.mp (Nat.abs_sum_primesLE_one_div_sub_log_log_le hy2)
  have hloglog : Real.log (Real.log x) - Real.log (Real.log y) = Real.log 4 := by
    rw [show Real.log y = (1 / 4 : ℝ) * Real.log x by
        simp only [y, Real.log_rpow (by linarith : (0 : ℝ) < x)],
      Real.log_mul (by norm_num) (Real.log_pos (by linarith)).ne', one_div, Real.log_inv]; ring
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  linarith

private lemma sum_primesInRange_rpow_quarter_norm_sub_one_div_le {f : ℕ → ℂ}
    (hf : ∀ n : ℕ, ‖f n‖ ≤ 1) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {N : ℕ} {x : ℝ} (hx : 16 ≤ x) (hNy : (N : ℝ) ≤ x ^ (1 / 4 : ℝ)) :
    ∑ p ∈ primesInRange (x ^ (1 / 4 : ℝ)) x,
        ‖f p * starRingEnd ℂ (dirichletTwist χ t p) - 1‖ / (p : ℝ) ≤
      10 * distanceOn f (dirichletTwist χ t) N x := by
  set y : ℝ := x ^ (1 / 4 : ℝ)
  set g : ℕ → ℂ := fun n ↦ f n * starRingEnd ℂ (dirichletTwist χ t n)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (primesInRange y x)
    (fun p ↦ ‖g p - 1‖ / Real.sqrt (p : ℝ)) (fun p ↦ (1 : ℝ) / Real.sqrt (p : ℝ))
  rw [Finset.sum_congr rfl fun p _ ↦ by
    rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt (Nat.cast_nonneg p)]] at hcs
  have hsq1 : ∑ p ∈ primesInRange y x, (‖g p - 1‖ / Real.sqrt (p : ℝ)) ^ 2 ≤
      2 * (distanceOn f (dirichletTwist χ t) N x) ^ 2 := by
    have hle : ∑ p ∈ primesInRange y x, (‖g p - 1‖ / Real.sqrt (p : ℝ)) ^ 2 ≤
        2 * distanceSqOn f (dirichletTwist χ t) y x := by
      rw [distanceSqOn_def, Finset.mul_sum]; refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg p), ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (norm_sub_one_sq_le (norm_mul_conj_dirichletTwist_le_one hf χ t p)) (Nat.cast_nonneg p)
    have hmono := distanceSqOn_mono (x₁ := x) (x₂ := x) hNy le_rfl (fun p _ ↦ hf p)
      (fun p _ ↦ norm_dirichletTwist_le_one χ t p)
    rw [sq_distanceOn (fun p _ ↦ hf p) (fun p _ ↦ norm_dirichletTwist_le_one χ t p)]; linarith
  have hsq2 : ∑ p ∈ primesInRange y x, ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ 2 ≤ 48 := by
    rw [Finset.sum_congr rfl fun p _ ↦ by rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg p)]]
    exact sum_primesInRange_rpow_quarter_one_div_le hx
  have hprod := mul_le_mul hsq1 hsq2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  exact (abs_le_of_sq_le_sq' (by nlinarith [hcs.trans hprod, sq_nonneg (distanceOn f
    (dirichletTwist χ t) N x)]) (mul_nonneg (by norm_num) (distanceOn_nonneg _ _ _ _))).2

private lemma multiplicative_twist_apply_of_squarefree {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {m : ℕ} (hm : Squarefree m) :
    f m * starRingEnd ℂ (dirichletTwist χ t m) =
      ∏ p ∈ m.primeFactors, (f p * starRingEnd ℂ (dirichletTwist χ t p)) := by
  let g : ℕ → ℂ := fun n ↦ f n * starRingEnd ℂ (dirichletTwist χ t n)
  have hgmul : ∀ {a b : ℕ}, Nat.Coprime a b → g (a * b) = g a * g b := fun hab ↦ by
    simp only [g, hf.2 hab, (isCompletelyMultiplicative_dirichletTwist χ t).map_mul, map_mul]; ring
  have hfac := Nat.multiplicative_factorization g (fun _ _ h ↦ hgmul h) (by simp [g, hf.1])
    hm.ne_zero
  rw [Nat.prod_factorization_eq_prod_primeFactors] at hfac
  change g m = ∏ p ∈ m.primeFactors, g p; rw [hfac]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hle : m.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one hm.ne_zero).mp hm p
  have hpos : 0 < m.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa using hp))
  rw [le_antisymm hle hpos, pow_one]

private lemma sum_stepA_cpow_shift_le (M Q a : ℕ) (hQ : 1 ≤ Q) (t : ℝ) :
    ∑ n ∈ Finset.Icc 1 M,
        ‖((Q * n + a : ℕ) : ℂ) ^ (Complex.I * t) - ((Q * n : ℕ) : ℂ) ^ (Complex.I * t)‖ ≤
      2 * |t| * (a : ℝ) * Real.sqrt (M : ℝ) := by
  have hpt : ∀ n ∈ Finset.Icc 1 M,
      ‖((Q * n + a : ℕ) : ℂ) ^ (Complex.I * t) - ((Q * n : ℕ) : ℂ) ^ (Complex.I * t)‖ ≤
        |t| * (a : ℝ) * (1 / (n : ℝ)) := fun n hn ↦ by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hdiv : |t| * (a : ℝ) / ((Q * n : ℕ) : ℝ) ≤ |t| * (a : ℝ) / (n : ℝ) := by
      refine div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < n)) ?_
      rw [Nat.cast_mul]; have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact (norm_natCast_cpow_add_sub_le t (m := Q * n) (a := a)
      (Nat.mul_pos (by omega) (by omega))).trans (hdiv.trans_eq (by ring))
  refine (Finset.sum_le_sum hpt).trans ?_; rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_Icc_one_div_le_two_mul_sqrt M)
    (by positivity)).trans_eq (by ring)

private lemma card_nonSquarefree_progression_le {N Q a : ℕ} (hN : 2 ≤ N) (hQ : 1 ≤ Q) (ha : 1 ≤ a)
    (haQ : Nat.Coprime a Q) (hpQ : ∀ p : ℕ, p.Prime → p ≤ N → p ∣ Q) {x : ℝ} (hx : 1 ≤ x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ Squarefree (Q * n + a))).card : ℝ) ≤
      x / Real.sqrt (N : ℝ) + Real.sqrt ((Q : ℝ) + (a : ℝ)) * Real.sqrt x := by
  set M : ℕ := ⌊x⌋₊; set K : ℕ := Nat.sqrt (Q * M + a)
  set P₂ : Finset ℕ := (Finset.Ioc N K).filter (fun p ↦ p.Prime ∧ ¬ p ∣ Q)
  have hsub : (Finset.Icc 1 M).filter (fun n ↦ ¬ Squarefree (Q * n + a)) ⊆
      P₂.biUnion (fun p ↦ Nat.progressionDivisibleFinset M Q a (p ^ 2)) := fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnsf⟩
    obtain ⟨p, hpr, hp2dvd⟩ : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ Q * n + a := by
      by_contra hall; push Not at hall
      exact hnsf (Nat.squarefree_iff_prime_squarefree.mpr fun p hpr hpp ↦
        hall p hpr (by simpa [sq] using hpp))
    have hpdvd : p ∣ Q * n + a := dvd_trans (dvd_pow_self p two_ne_zero) hp2dvd
    have hpndvdQ : ¬ p ∣ Q := fun hpQ' ↦
      hpr.not_dvd_one ((coprime_progression_right haQ n).gcd_eq_one ▸ Nat.dvd_gcd hpdvd hpQ')
    have hpK : p ≤ K := Nat.le_sqrt.mpr <|
      (by simpa [sq] using Nat.le_of_dvd (by omega) hp2dvd : p * p ≤ Q * n + a).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left Q (Finset.mem_Icc.mp hnI).2) a)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨lt_of_not_ge fun hle ↦ hpndvdQ (hpQ p hpr hle), hpK⟩, hpr, hpndvdQ⟩,
      Nat.mem_progressionDivisibleFinset_iff.mpr ⟨Finset.mem_Icc.mp hnI, hp2dvd⟩⟩
  have hcard_real : (((Finset.Icc 1 M).filter (fun n ↦ ¬ Squarefree (Q * n + a))).card : ℝ) ≤
      (∑ p ∈ P₂, (M : ℝ) / (p : ℝ) ^ 2) + (P₂.card : ℝ) := by
    have hnat : (((Finset.Icc 1 M).filter (fun n ↦ ¬ Squarefree (Q * n + a))).card : ℝ) ≤
        ∑ p ∈ P₂, ((Nat.progressionDivisibleFinset M Q a (p ^ 2)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine hnat.trans <|
      (Finset.sum_le_sum (g := fun p : ℕ ↦ (M : ℝ) / (p : ℝ) ^ 2 + 1) fun p hp ↦ ?_).trans_eq
        (by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one])
    rcases Finset.mem_filter.mp hp with ⟨_, hpr, hpndvdQ⟩
    simpa [Nat.cast_pow] using Nat.card_progressionDivisibleFinset_le_div_add_one M a
      (pow_pos hpr.pos 2) ((hpr.coprime_iff_not_dvd.mpr hpndvdQ).pow_left 2)
  have hM_le : (M : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hsum1 : ∑ p ∈ P₂, (M : ℝ) / (p : ℝ) ^ 2 ≤ x / Real.sqrt (N : ℝ) := by
    rw [show ∑ p ∈ P₂, (M : ℝ) / (p : ℝ) ^ 2 = (M : ℝ) * ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ) ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have h2 : ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (N : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ by positivity).trans (sum_Ioc_one_div_sq_le (by omega) K)
    have h3 : (1 : ℝ) / (N : ℝ) ≤ 1 / Real.sqrt (N : ℝ) := by
      refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))) ?_
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ N), sq_nonneg (Real.sqrt (N : ℝ) - 1)]
    exact (mul_le_mul hM_le (h2.trans h3)
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by linarith)).trans_eq (by ring)
  have hP2_le : (P₂.card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (Nat.card_Ioc N K)).trans (Nat.sub_le K N)
  have hK_le : (K : ℝ) ≤ Real.sqrt ((Q : ℝ) * x + (a : ℝ)) :=
    (Real.le_sqrt (Nat.cast_nonneg K) (by positivity)).mpr <| by
      have hreal : (K : ℝ) ^ 2 ≤ (Q : ℝ) * (M : ℝ) + (a : ℝ) := by
        rw [sq]; exact_mod_cast Nat.sqrt_le (Q * M + a)
      nlinarith [Nat.cast_nonneg (α := ℝ) Q]
  have hsum2 : (P₂.card : ℝ) ≤ Real.sqrt ((Q : ℝ) + (a : ℝ)) * Real.sqrt x :=
    (hP2_le.trans hK_le).trans <| (Real.sqrt_le_sqrt
      (by nlinarith [Nat.cast_nonneg (α := ℝ) a])).trans_eq (Real.sqrt_mul (by positivity) x)
  linarith

private lemma sum_stepC_largePrimes_le {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {N Q a : ℕ} (hQ : 1 ≤ Q) (haQ : Nat.Coprime a Q)
    {x : ℝ} (hx : 16 ≤ x) (hNy : (N : ℝ) ≤ x ^ (1 / 4 : ℝ)) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ∑ p ∈ (Q * n + a).primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ x ^ (1 / 4 : ℝ)),
          ‖f p * starRingEnd ℂ (dirichletTwist χ t p) - 1‖ ≤
      10 * x * distanceOn f (dirichletTwist χ t) N x +
        (16 + 32 * ((Q : ℝ) + (a : ℝ))) * x / Real.log x := by
  set M : ℕ := ⌊x⌋₊; set y : ℝ := x ^ (1 / 4 : ℝ)
  set g : ℕ → ℂ := fun n ↦ f n * starRingEnd ℂ (dirichletTwist χ t n)
  set P_mid : Finset ℕ := (primesInRange y x).filter (fun p ↦ ¬ p ∣ Q)
  set P_hi : Finset ℕ := (primesInRange x ((Q * M + a : ℕ) : ℝ)).filter (fun p ↦ ¬ p ∣ Q)
  have hM_le : (M : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsplit : ∑ n ∈ Finset.Icc 1 M,
      ∑ p ∈ (Q * n + a).primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ y), ‖g p - 1‖ ≤
      (∑ p ∈ P_mid, ((Nat.progressionDivisibleFinset M Q a p).card : ℝ) * ‖g p - 1‖) +
        (∑ p ∈ P_hi, ((Nat.progressionDivisibleFinset M Q a p).card : ℝ) * ‖g p - 1‖) := by
    refine (Finset.sum_le_sum (g := fun n ↦
      (∑ p ∈ P_mid with p ∣ Q * n + a, ‖g p - 1‖) +
        ∑ p ∈ P_hi with p ∣ Q * n + a, ‖g p - 1‖) fun n hn ↦ ?_).trans_eq
      (by rw [Finset.sum_add_distrib, sum_Icc_sum_filter_dvd, sum_Icc_sum_filter_dvd])
    have hdisj : Disjoint (P_mid.filter (· ∣ Q * n + a)) (P_hi.filter (· ∣ Q * n + a)) :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        have hle := (mem_primesInRange.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2.2
        have hlt := (mem_primesInRange.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2.1
        linarith
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun _ _ _ ↦ norm_nonneg _)
    rcases Finset.mem_filter.mp hp with ⟨hpf, hny⟩
    rcases Nat.mem_primeFactors.mp hpf with ⟨hpr, hpdvd, hm0⟩
    have hpndvdQ : ¬ p ∣ Q := fun hpQ' ↦
      hpr.not_dvd_one ((coprime_progression_right haQ n).gcd_eq_one ▸ Nat.dvd_gcd hpdvd hpQ')
    have hp_le_M : p ≤ Q * M + a := (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpdvd).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left Q (Finset.mem_Icc.mp hn).2) a)
    rcases le_or_gt (p : ℝ) x with hpx | hxp
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_primesInRange.mpr ⟨hpr, not_le.mp hny, hpx⟩, hpndvdQ⟩, hpdvd⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_primesInRange.mpr ⟨hpr, hxp, by exact_mod_cast hp_le_M⟩, hpndvdQ⟩, hpdvd⟩)
  have hmid : ∑ p ∈ P_mid, ((Nat.progressionDivisibleFinset M Q a p).card : ℝ) * ‖g p - 1‖ ≤
      10 * x * distanceOn f (dirichletTwist χ t) N x + 16 * x / Real.log x := by
    have h1 := sum_progressionDivisible_mul_le M Q a P_mid
      (fun p hp ↦ ⟨(mem_primesInRange.mp (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_filter.mp hp).2⟩) (fun p ↦ ‖g p - 1‖) (fun _ _ ↦ norm_nonneg _)
    have hmid_a := (mul_le_mul hM_le ((Finset.sum_le_sum_of_subset_of_nonneg
      (show P_mid ⊆ primesInRange y x from Finset.filter_subset _ _)
        fun _ _ _ ↦ by positivity).trans
        (sum_primesInRange_rpow_quarter_norm_sub_one_div_le hf χ t hx hNy))
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by linarith)).trans_eq
        (show x * (10 * distanceOn f (dirichletTwist χ t) N x) =
          10 * x * distanceOn f (dirichletTwist χ t) N x by ring)
    have hle2 : ∑ p ∈ P_mid, ‖g p - 1‖ ≤ 2 * (P_mid.card : ℝ) := by
      simpa [nsmul_eq_mul, mul_comm] using Finset.sum_le_card_nsmul P_mid
        (fun p ↦ ‖g p - 1‖) (2 : ℝ) fun p _ ↦ norm_mul_conj_dirichletTwist_sub_one_le hf χ t p
    have hcard := card_primesInRange_filter_le_primeCounting (y := y) (by linarith : 0 ≤ x) Q
    have hpi := Nat.primeCounting_floor_le_mul_div_log (show (4 : ℝ) ≤ x by linarith)
    linarith [show 2 * (8 * x / Real.log x) = 16 * x / Real.log x by ring]
  have hhi : ∑ p ∈ P_hi, ((Nat.progressionDivisibleFinset M Q a p).card : ℝ) * ‖g p - 1‖ ≤
      32 * ((Q : ℝ) + (a : ℝ)) * x / Real.log x := by
    have h1 : ∑ p ∈ P_hi, ((Nat.progressionDivisibleFinset M Q a p).card : ℝ) * ‖g p - 1‖ ≤
        4 * (P_hi.card : ℝ) := by
      simpa [nsmul_eq_mul, mul_comm] using Finset.sum_le_card_nsmul P_hi
        (fun p ↦ ((Nat.progressionDivisibleFinset M Q a p).card : ℝ) * ‖g p - 1‖) (4 : ℝ)
        fun p hp ↦ by
          rcases Finset.mem_filter.mp hp with ⟨hpr_mem, hpndvdQ⟩
          rcases mem_primesInRange.mp hpr_mem with ⟨hpr, hxp, _⟩
          have hcard := Nat.card_progressionDivisibleFinset_le_div_add_one M a hpr.pos
            (hpr.coprime_iff_not_dvd.mpr hpndvdQ)
          have hMp : (M : ℝ) / (p : ℝ) ≤ 1 :=
            (div_le_one (Nat.cast_pos.mpr hpr.pos)).mpr (by linarith)
          exact (mul_le_mul (by linarith : ((Nat.progressionDivisibleFinset M Q a p).card : ℝ) ≤ 2)
            (norm_mul_conj_dirichletTwist_sub_one_le hf χ t p) (norm_nonneg _)
            (by norm_num)).trans_eq (by norm_num)
    set Xhi : ℝ := (Q : ℝ) * x + (a : ℝ)
    have hXhi_ge : x ≤ Xhi := by
      have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
      dsimp only [Xhi]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    have hXhi_le : Xhi ≤ ((Q : ℝ) + (a : ℝ)) * x := by
      dsimp only [Xhi]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    have hcard_hi : (P_hi.card : ℝ) ≤ (Nat.primeCounting ⌊Xhi⌋₊ : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _
        (primesInRange_subset_primesInRange le_rfl (by
          push_cast; dsimp only [Xhi]; nlinarith [Nat.cast_nonneg (α := ℝ) Q]))))).trans
        (card_primesInRange_filter_le_primeCounting (by linarith) Q)
    have hpi_hi : (Nat.primeCounting ⌊Xhi⌋₊ : ℝ) ≤ 8 * (((Q : ℝ) + (a : ℝ)) * x) / Real.log x :=
      (Nat.primeCounting_floor_le_mul_div_log (by linarith)).trans <|
        (div_le_div_of_nonneg_left (by positivity) hlogx_pos
          (Real.log_le_log (by linarith) hXhi_ge)).trans
        (div_le_div_of_nonneg_right (by linarith) hlogx_pos.le)
    linarith [show 4 * (8 * (((Q : ℝ) + (a : ℝ)) * x) / Real.log x) =
      32 * ((Q : ℝ) + (a : ℝ)) * x / Real.log x by ring]
  linarith [show 16 * x / Real.log x + 32 * ((Q : ℝ) + (a : ℝ)) * x / Real.log x =
    (16 + 32 * ((Q : ℝ) + (a : ℝ))) * x / Real.log x by ring]

private lemma sum_stepD_smallPrimes_exp_le {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {N Q a : ℕ} {x : ℝ} (hx : 16 ≤ x)
    (hD : distanceOn f (dirichletTwist χ t) N x ≤ 1) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ∑ p ∈ (primesInRange N (x ^ (1 / 4 : ℝ))).filter (fun p ↦ ¬ p ∣ Q) with p ∣ Q * n + a,
          2 * (1 - (f p * starRingEnd ℂ (dirichletTwist χ t p)).re) ≤
      2 * x * distanceOn f (dirichletTwist χ t) N x + 4 * x ^ (1 / 4 : ℝ) := by
  set M : ℕ := ⌊x⌋₊; set y : ℝ := x ^ (1 / 4 : ℝ)
  set P : Finset ℕ := (primesInRange N y).filter (fun p ↦ ¬ p ∣ Q)
  set g : ℕ → ℂ := fun n ↦ f n * starRingEnd ℂ (dirichletTwist χ t n)
  have h1re_nn : ∀ n : ℕ, 0 ≤ 1 - (g n).re := fun n ↦ by
    linarith [(Complex.re_le_norm (g n)).trans (norm_mul_conj_dirichletTwist_le_one hf χ t n)]
  rw [sum_Icc_sum_filter_dvd]
  have h1 := sum_progressionDivisible_mul_le M Q a P
    (fun p hp ↦ ⟨(mem_primesInRange.mp (Finset.mem_filter.mp hp).1).1,
      (Finset.mem_filter.mp hp).2⟩) (fun p ↦ 2 * (1 - (g p).re)) fun p _ ↦ by linarith [h1re_nn p]
  have hsubP : P ⊆ primesInRange N x := (Finset.filter_subset _ _).trans
    (primesInRange_subset_primesInRange le_rfl (rpow_quarter_le_self (by linarith)))
  have hsum_a : (M : ℝ) * ∑ p ∈ P, 2 * (1 - (g p).re) / (p : ℝ) ≤
      2 * x * distanceOn f (dirichletTwist χ t) N x := by
    rw [show ∑ p ∈ P, 2 * (1 - (g p).re) / (p : ℝ) = 2 * ∑ p ∈ P, (1 - (g p).re) / (p : ℝ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hle := (sum_one_sub_re_div_le_sq_distanceOn hf χ t hsubP).trans
      (by nlinarith [distanceOn_nonneg f (dirichletTwist χ t) N x] :
        (distanceOn f (dirichletTwist χ t) N x) ^ 2 ≤ distanceOn f (dirichletTwist χ t) N x)
    exact (mul_le_mul (Nat.floor_le (by linarith)) (by linarith :
      2 * ∑ p ∈ P, (1 - (g p).re) / (p : ℝ) ≤ 2 * distanceOn f (dirichletTwist χ t) N x)
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun p _ ↦
        div_nonneg (h1re_nn p) (Nat.cast_nonneg p))) (by linarith)).trans_eq (by ring)
  have hle4 : ∑ p ∈ P, 2 * (1 - (g p).re) ≤ 4 * (P.card : ℝ) := by
    simpa [nsmul_eq_mul, mul_comm] using Finset.sum_le_card_nsmul P
      (fun p ↦ 2 * (1 - (g p).re)) (4 : ℝ) fun p _ ↦ by
        linarith [(abs_le.mp ((Complex.abs_re_le_norm (g p)).trans
          (norm_mul_conj_dirichletTwist_le_one hf χ t p))).1]
  linarith [card_primesInRange_filter_le N Q (show 0 ≤ y by positivity)]

private lemma sum_stepD_turanKubilius_le {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {N Q a : ℕ} {x : ℝ} (hx : 16 ≤ x) :
    let P := (primesInRange N (x ^ (1 / 4 : ℝ))).filter (fun p ↦ ¬ p ∣ Q)
    let c : ℕ → ℂ := fun p ↦ f p * starRingEnd ℂ (dirichletTwist χ t p) - 1
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ‖Nat.progressionAdditiveSum P Q a c n - Nat.progressionPrimeMean P c‖ ≤
      2 * x * distanceOn f (dirichletTwist χ t) N x + 4 * x ^ (3 / 4 : ℝ) := by
  intro P c; set M : ℕ := ⌊x⌋₊; set y : ℝ := x ^ (1 / 4 : ℝ)
  have htk := Nat.sum_norm_progressionAdditiveSum_sub_le M Q a P
    (fun p hp ↦ ⟨(mem_primesInRange.mp (Finset.mem_filter.mp hp).1).1,
      (Finset.mem_filter.mp hp).2⟩) c
  have hM_le : (M : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hterm1 : (M : ℝ) * Real.sqrt (∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ)) ≤
      2 * x * distanceOn f (dirichletTwist χ t) N x := by
    have hsubP : P ⊆ primesInRange N x := (Finset.filter_subset _ _).trans
      (primesInRange_subset_primesInRange le_rfl (rpow_quarter_le_self (by linarith)))
    have h1 : ∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ) ≤
        2 * ∑ p ∈ P, (1 - (f p * starRingEnd ℂ (dirichletTwist χ t p)).re) / (p : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (norm_sub_one_sq_le (norm_mul_conj_dirichletTwist_le_one hf χ t p)) (Nat.cast_nonneg p)
    have h2 := sum_one_sub_re_div_le_sq_distanceOn hf χ t hsubP
    have hsqrt_le := (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (distanceOn f
      (dirichletTwist χ t) N x)] : ∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ) ≤
        (2 * distanceOn f (dirichletTwist χ t) N x) ^ 2)).trans_eq
      (Real.sqrt_sq (mul_nonneg zero_le_two (distanceOn_nonneg _ _ _ _)))
    exact (mul_le_mul hM_le hsqrt_le (Real.sqrt_nonneg _) (by linarith)).trans_eq (by ring)
  have hsum_c : ∑ p ∈ P, ‖c p‖ ≤ 2 * y := by
    have hle2 : ∑ p ∈ P, ‖c p‖ ≤ 2 * (P.card : ℝ) := by
      simpa [nsmul_eq_mul, mul_comm] using Finset.sum_le_card_nsmul P (fun p ↦ ‖c p‖) (2 : ℝ)
        fun p _ ↦ norm_mul_conj_dirichletTwist_sub_one_le hf χ t p
    linarith [card_primesInRange_filter_le N Q (show 0 ≤ y by positivity)]
  have hsqrt_M : Real.sqrt (2 * (M : ℝ)) ≤ 2 * x ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt (show 2 * (M : ℝ) ≤ 4 * x by linarith)).trans_eq <| by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hrpow : x ^ (1 / 2 : ℝ) * y = x ^ (3 / 4 : ℝ) := by
    dsimp only [y]; rw [← Real.rpow_add (by linarith : (0 : ℝ) < x)]; norm_num
  have hterm2 := (mul_le_mul hsqrt_M hsum_c (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (by positivity)).trans_eq (by rw [show (2 * x ^ (1 / 2 : ℝ)) * (2 * y) =
      4 * (x ^ (1 / 2 : ℝ) * y) by ring, hrpow])
  linarith

private lemma pointwise_squarefree_bound {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    (hfn : ∀ n : ℕ, ‖f n‖ ≤ 1) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {N Q a : ℕ} (haQ : Nat.Coprime a Q) (hpQ : ∀ p : ℕ, p.Prime → p ≤ N → p ∣ Q)
    {x : ℝ} (hx : 16 ≤ x) (hNy : (N : ℝ) ≤ x ^ (1 / 4 : ℝ))
    {n : ℕ} (hsf : Squarefree (Q * n + a)) :
    let y := x ^ (1 / 4 : ℝ)
    let P := (primesInRange N y).filter (fun p ↦ ¬ p ∣ Q)
    let g : ℕ → ℂ := fun m ↦ f m * starRingEnd ℂ (dirichletTwist χ t m)
    let c : ℕ → ℂ := fun p ↦ g p - 1
    ‖g (Q * n + a) - Complex.exp (progressionExpExponent f χ t N Q x)‖ ≤
      (∑ p ∈ (Q * n + a).primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ y), ‖g p - 1‖) +
        (∑ p ∈ P with p ∣ Q * n + a, 2 * (1 - (g p).re)) +
        ‖Nat.progressionAdditiveSum P Q a c n - Nat.progressionPrimeMean P c‖ +
        10 * distanceOn f (dirichletTwist χ t) N x := by
  intro y P g c; set m : ℕ := Q * n + a
  have hg_le : ∀ k : ℕ, ‖g k‖ ≤ 1 := fun k ↦ norm_mul_conj_dirichletTwist_le_one hfn χ t k
  have hc_re : ∀ p : ℕ, (c p).re ≤ 0 := fun p ↦ by
    simp only [c, Complex.sub_re, Complex.one_re]; linarith [(Complex.re_le_norm _).trans (hg_le p)]
  have hsmall_eq : m.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ y) = P.filter (fun p ↦ p ∣ m) := by
    ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors, P, mem_primesInRange]
    refine ⟨fun ⟨⟨hpr, hpdvd, _⟩, hpy⟩ ↦ ?_, fun ⟨⟨⟨hpr, _, hpy⟩, _⟩, hpdvd⟩ ↦
      ⟨⟨hpr, hpdvd, hsf.ne_zero⟩, hpy⟩⟩
    have hpndvdQ : ¬ p ∣ Q := fun hpQ' ↦
      hpr.not_dvd_one ((coprime_progression_right haQ n).gcd_eq_one ▸ Nat.dvd_gcd hpdvd hpQ')
    exact ⟨⟨⟨hpr, lt_of_not_ge fun hle ↦ hpndvdQ (hpQ p hpr (by exact_mod_cast hle)), hpy⟩,
      hpndvdQ⟩, hpdvd⟩
  have hgm : g m = (∏ p ∈ P.filter (· ∣ m), g p) *
      (∏ p ∈ m.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ y), g p) := by
    dsimp only [g]
    rw [multiplicative_twist_apply_of_squarefree hf χ t hsf,
      ← Finset.prod_filter_mul_prod_filter_not m.primeFactors (fun p : ℕ ↦ (p : ℝ) ≤ y), hsmall_eq]
  have hpiece1 : ‖g m - ∏ p ∈ P.filter (· ∣ m), g p‖ ≤
      ∑ p ∈ m.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ y), ‖g p - 1‖ := by
    rw [hgm, ← mul_sub_one, norm_mul]
    refine (mul_le_mul_of_nonneg_right (TauCeti.norm_prod_le_one fun p _ ↦ hg_le p)
      (norm_nonneg _)).trans <| (one_mul _).trans_le ?_
    simpa [Finset.prod_const_one] using TauCeti.norm_prod_sub_prod_le_sum_norm_sub
      (m.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ y)) (fun p _ ↦ hg_le p)
      (b := fun _ ↦ (1 : ℂ)) (fun _ _ ↦ by simp)
  have hpiece2 : ‖(∏ p ∈ P.filter (· ∣ m), g p) -
        Complex.exp (Nat.progressionAdditiveSum P Q a c n)‖ ≤
      ∑ p ∈ P with p ∣ m, 2 * (1 - (g p).re) := by
    rw [Nat.progressionAdditiveSum_def, Complex.exp_sum]
    exact (TauCeti.norm_prod_sub_prod_le_sum_norm_sub _ (fun p _ ↦ hg_le p)
      (fun p _ ↦ by rw [Complex.norm_exp, Real.exp_le_one_iff]; exact hc_re p)).trans
      (Finset.sum_le_sum fun p _ ↦ norm_sub_exp_sub_one_le (hg_le p))
  have hA_re : (Nat.progressionAdditiveSum P Q a c n).re ≤ 0 := by
    rw [Nat.progressionAdditiveSum_def, Complex.re_sum]; exact Finset.sum_nonpos fun p _ ↦ hc_re p
  have hμ_re : (Nat.progressionPrimeMean P c).re ≤ 0 := by
    rw [Nat.progressionPrimeMean_def, Complex.re_sum]
    exact Finset.sum_nonpos fun p _ ↦ by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
      exact div_nonpos_of_nonpos_of_nonneg (hc_re p) (Nat.cast_nonneg p)
  have hpiece3 := norm_exp_sub_exp_le_of_re_nonpos hA_re hμ_re
  have hpiece4 : ‖Complex.exp (Nat.progressionPrimeMean P c) -
        Complex.exp (progressionExpExponent f χ t N Q x)‖ ≤
      10 * distanceOn f (dirichletTwist χ t) N x := by
    refine (norm_exp_sub_exp_le_of_re_nonpos hμ_re
      (progressionExpExponent_re_nonpos hfn χ t N Q x)).trans ?_
    rw [show progressionExpExponent f χ t N Q x = Nat.progressionPrimeMean P c +
        ∑ p ∈ (primesInRange y x).filter (fun p ↦ ¬ p ∣ Q), c p / (p : ℂ) by
      rw [progressionExpExponent_def, Nat.progressionPrimeMean_def,
        ← primesInRange_union_primesInRange hNy (rpow_quarter_le_self (by linarith)),
        Finset.filter_union, Finset.sum_union ((disjoint_primesInRange (N : ℝ) y x).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _))], sub_add_cancel_left, norm_neg]
    exact (norm_sum_le _ _).trans <|
      (Finset.sum_congr rfl fun p _ ↦ by rw [norm_div, Complex.norm_natCast]).trans_le <|
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ (primesInRange y x))
        fun _ _ _ ↦ by positivity).trans
        (sum_primesInRange_rpow_quarter_norm_sub_one_div_le hfn χ t hx hNy)
  linarith [norm_sub_le_norm_sub_add_norm_sub (g m) (∏ p ∈ P.filter (· ∣ m), g p)
      (Complex.exp (progressionExpExponent f χ t N Q x)),
    norm_sub_le_norm_sub_add_norm_sub (∏ p ∈ P.filter (· ∣ m), g p)
      (Complex.exp (Nat.progressionAdditiveSum P Q a c n))
      (Complex.exp (progressionExpExponent f χ t N Q x)),
    norm_sub_le_norm_sub_add_norm_sub (Complex.exp (Nat.progressionAdditiveSum P Q a c n))
      (Complex.exp (Nat.progressionPrimeMean P c))
      (Complex.exp (progressionExpExponent f χ t N Q x))]

private lemma pointwise_progression_split {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {Q a n : ℕ} (hQ : 1 ≤ Q) (hqQ : q ∣ Q) (ha : 1 ≤ a) (haQ : Nat.Coprime a Q) (hn : 1 ≤ n)
    (f : ℕ → ℂ) (hf : ∀ m : ℕ, ‖f m‖ ≤ 1) (E : ℂ) :
    ‖f (Q * n + a) - χ (a : ZMod q) * ((Q * n : ℕ) : ℂ) ^ (Complex.I * t) * E‖ ≤
      ‖((Q * n + a : ℕ) : ℂ) ^ (Complex.I * t) - ((Q * n : ℕ) : ℂ) ^ (Complex.I * t)‖ +
        ‖f (Q * n + a) * starRingEnd ℂ (dirichletTwist χ t (Q * n + a)) - E‖ := by
  set m : ℕ := Q * n + a; have hm0 : m ≠ 0 := by omega
  have htw_eq : dirichletTwist χ t m = χ (a : ZMod q) * (m : ℂ) ^ (Complex.I * t) := by
    rw [dirichletTwist_apply_of_ne_zero χ t hm0]; simp [m, (ZMod.natCast_eq_zero_iff Q q).mpr hqQ]
  have htw_norm : ‖dirichletTwist χ t m‖ = 1 := norm_dirichletTwist_eq_one_of_coprime χ t hm0
    ((coprime_progression_right haQ n).coprime_dvd_right hqQ)
  have htw_mul : dirichletTwist χ t m * starRingEnd ℂ (dirichletTwist χ t m) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, htw_norm]; simp
  set g : ℂ := f m * starRingEnd ℂ (dirichletTwist χ t m)
  have hfm : f m = χ (a : ZMod q) * (m : ℂ) ^ (Complex.I * t) * g := by
    rw [← htw_eq]; dsimp only [g]; rw [show dirichletTwist χ t m *
      (f m * starRingEnd ℂ (dirichletTwist χ t m)) =
      f m * (dirichletTwist χ t m * starRingEnd ℂ (dirichletTwist χ t m)) by ring, htw_mul,
      mul_one]
  rw [show f m - χ (a : ZMod q) * ((Q * n : ℕ) : ℂ) ^ (Complex.I * t) * E =
      χ (a : ZMod q) * ((m : ℂ) ^ (Complex.I * t) - ((Q * n : ℕ) : ℂ) ^ (Complex.I * t)) * g +
        χ (a : ZMod q) * ((Q * n : ℕ) : ℂ) ^ (Complex.I * t) * (g - E) by rw [hfm]; ring]
  have hχ_le : ‖χ (a : ZMod q)‖ ≤ 1 := χ.norm_le_one _
  have hg_le : ‖g‖ ≤ 1 := by
    dsimp only [g]; rw [norm_mul, Complex.norm_conj, htw_norm, mul_one]; exact hf m
  have hQn0 : Q * n ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hQn_norm : ‖((Q * n : ℕ) : ℂ) ^ (Complex.I * t)‖ = 1 := by
    rw [← archTwist_apply_of_ne_zero t hQn0, norm_archTwist_of_ne_zero t hQn0]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hχ_le (norm_nonneg _)) hg_le
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [norm_mul, norm_mul, hQn_norm, mul_one]
    exact (mul_le_mul_of_nonneg_right hχ_le (norm_nonneg _)).trans_eq (one_mul _)

private lemma concentration_sum_bound_of_distance_le_one {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative) (hfn : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {N Q a : ℕ} (hN : 2 ≤ N) (hQ : 1 ≤ Q) (hqQ : q ∣ Q)
    (hpQ : ∀ p : ℕ, p.Prime → p ≤ N → p ∣ Q) (ha : 1 ≤ a) (haQ : Nat.Coprime a Q)
    {x : ℝ} (hx16 : 16 ≤ x) (hNy : (N : ℝ) ≤ x ^ (1 / 4 : ℝ))
    (hD : distanceOn f (dirichletTwist χ t) N x ≤ 1) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ‖f (Q * n + a) -
          χ (a : ZMod q) * ((Q * n : ℕ) : ℂ) ^ (Complex.I * t) *
            Complex.exp (progressionExpExponent f χ t N Q x)‖ ≤
      24 * x * distanceOn f (dirichletTwist χ t) N x + 2 * x * (1 / Real.sqrt (N : ℝ)) +
        (2 * |t| * (a : ℝ) + 2 * Real.sqrt ((Q : ℝ) + (a : ℝ)) + 8) * x ^ (3 / 4 : ℝ) +
        (16 + 32 * ((Q : ℝ) + (a : ℝ))) * x / Real.log x := by
  set M : ℕ := ⌊x⌋₊; set y : ℝ := x ^ (1 / 4 : ℝ)
  set D : ℝ := distanceOn f (dirichletTwist χ t) N x
  set E : ℂ := Complex.exp (progressionExpExponent f χ t N Q x)
  set g : ℕ → ℂ := fun m ↦ f m * starRingEnd ℂ (dirichletTwist χ t m)
  set P : Finset ℕ := (primesInRange N y).filter (fun p ↦ ¬ p ∣ Q)
  set c : ℕ → ℂ := fun p ↦ g p - 1
  have hM_le : (M : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hE_le : ‖E‖ ≤ 1 := norm_exp_progressionExpExponent_le_one hfn χ t N Q x
  have hsum_split : ∑ n ∈ Finset.Icc 1 M,
      ‖f (Q * n + a) - χ (a : ZMod q) * ((Q * n : ℕ) : ℂ) ^ (Complex.I * t) * E‖ ≤
      (∑ n ∈ Finset.Icc 1 M,
        ‖((Q * n + a : ℕ) : ℂ) ^ (Complex.I * t) - ((Q * n : ℕ) : ℂ) ^ (Complex.I * t)‖) +
        ∑ n ∈ Finset.Icc 1 M, ‖g (Q * n + a) - E‖ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n hn ↦
      pointwise_progression_split χ t hQ hqQ ha haQ (Finset.mem_Icc.mp hn).1 f hfn E
  have hstepA := (sum_stepA_cpow_shift_le M Q a hQ t).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM_le) (by positivity))
  have hsf_split := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M)
    (fun n ↦ Squarefree (Q * n + a)) (fun n ↦ ‖g (Q * n + a) - E‖)).symm
  have hstepB : ∑ n ∈ (Finset.Icc 1 M).filter (fun n ↦ ¬ Squarefree (Q * n + a)),
      ‖g (Q * n + a) - E‖ ≤
      2 * x * (1 / Real.sqrt (N : ℝ)) + 2 * Real.sqrt ((Q : ℝ) + (a : ℝ)) * Real.sqrt x := by
    have h2 := Finset.sum_le_card_nsmul ((Finset.Icc 1 M).filter (fun n ↦ ¬ Squarefree (Q * n + a)))
      (fun n ↦ ‖g (Q * n + a) - E‖) (2 : ℝ) fun n _ ↦ (norm_sub_le _ _).trans
        (by linarith [norm_mul_conj_dirichletTwist_le_one hfn χ t (Q * n + a)])
    rw [nsmul_eq_mul, mul_comm] at h2
    have hcard := card_nonSquarefree_progression_le hN hQ ha haQ hpQ (x := x) (by linarith)
    calc _ ≤ 2 * (x / Real.sqrt (N : ℝ) + Real.sqrt ((Q : ℝ) + (a : ℝ)) * Real.sqrt x) := by
            linarith
      _ = _ := by ring
  have hpt : ∑ n ∈ (Finset.Icc 1 M).filter (fun n ↦ Squarefree (Q * n + a)), ‖g (Q * n + a) - E‖ ≤
      (∑ n ∈ Finset.Icc 1 M,
        ∑ p ∈ (Q * n + a).primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ y), ‖g p - 1‖) +
      (∑ n ∈ Finset.Icc 1 M, ∑ p ∈ P with p ∣ Q * n + a, 2 * (1 - (g p).re)) +
      (∑ n ∈ Finset.Icc 1 M,
        ‖Nat.progressionAdditiveSum P Q a c n - Nat.progressionPrimeMean P c‖) +
      ∑ _n ∈ Finset.Icc 1 M, 10 * D := by
    simp only [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun n hn ↦
      pointwise_squarefree_bound hf hfn χ t haQ hpQ hx16 hNy (Finset.mem_filter.mp hn).2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ (Finset.Icc 1 M))
        fun n _ _ ↦ ?_)
    have h1nn := Finset.sum_nonneg (s := (Q * n + a).primeFactors.filter
      (fun p : ℕ ↦ ¬ (p : ℝ) ≤ y)) fun p _ ↦ norm_nonneg (g p - 1)
    have h2nn : 0 ≤ ∑ p ∈ P with p ∣ Q * n + a, 2 * (1 - (g p).re) :=
      Finset.sum_nonneg fun p _ ↦ by
        linarith [(Complex.re_le_norm (g p)).trans (norm_mul_conj_dirichletTwist_le_one hfn χ t p)]
    linarith [norm_nonneg (Nat.progressionAdditiveSum P Q a c n - Nat.progressionPrimeMean P c),
      distanceOn_nonneg f (dirichletTwist χ t) N x]
  have hC := sum_stepC_largePrimes_le hfn χ t hQ haQ hx16 hNy
  have hD2 := sum_stepD_smallPrimes_exp_le hfn χ t (Q := Q) (a := a) hx16 hD
  have hD3 := sum_stepD_turanKubilius_le hfn χ t (N := N) (Q := Q) (a := a) hx16
  have hD4 : ∑ _n ∈ Finset.Icc 1 M, 10 * D ≤ 10 * x * D := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    nlinarith [distanceOn_nonneg f (dirichletTwist χ t) N x]
  have hsqrt_le : Real.sqrt x ≤ x ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hy_le : y ≤ x ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left hsqrt_le (show 0 ≤ 2 * |t| * (a : ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hsqrt_le
    (show 0 ≤ 2 * Real.sqrt ((Q : ℝ) + (a : ℝ)) by positivity)
  linarith

end ConcentrationProof

/-! ### Main Concentration Theorems -/

section MainTheorems

/-- **Pretentious concentration inequality in arithmetic progressions** (explicit threshold form):
for every `1`-bounded multiplicative $f$, Dirichlet character $\chi \bmod q$, $t \in \mathbb{R}$,
$N \ge 1$, $Q \ge 1$ with $q \mid Q$ and $\prod_{p \le N} p \mid Q$, and $a \ge 1$ coprime to $Q$,
there is $X_0 \ge 2$ such that for all $x \ge X_0$, the average error of $f(Q n + a)$ around
$\chi(a)(Q n)^{it} \exp(F(f, \chi, t; N, Q, x))$ is at most
$C (\mathbb{D}(f, \chi(\cdot)(\cdot)^{it}; N, x) + N^{-1/2})$ with a universal constant $C > 0$. -/
theorem concentration_arithmeticProgression :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : ArithmeticFunction ℂ), f.IsMultiplicative → (∀ n : ℕ, ‖f n‖ ≤ 1) →
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
        {N Q : ℕ}, 1 ≤ N → 1 ≤ Q → q ∣ Q →
        (∀ p : ℕ, p.Prime → p ≤ N → p ∣ Q) →
      ∀ {a : ℕ}, 1 ≤ a → Nat.Coprime a Q →
      ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
        (1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ‖f (Q * n + a) -
            χ (a : ZMod q) * ((Q * n : ℕ) : ℂ) ^ (Complex.I * t) *
              Complex.exp (progressionExpExponent f χ t N Q x)‖ ≤
          C * (distanceOn f (dirichletTwist χ t) N x + 1 / Real.sqrt (N : ℝ)) := by
  refine ⟨24, by norm_num, fun f hf hfn q _ χ t N Q hN hQ hqQ hpQ a ha haQ ↦ ?_⟩
  let K₁ : ℝ := 2 * |t| * (a : ℝ) + 2 * Real.sqrt ((Q : ℝ) + (a : ℝ)) + 8
  let K₂ : ℝ := 16 + 32 * ((Q : ℝ) + (a : ℝ))
  have hK₁_pos : 0 < K₁ := by dsimp only [K₁]; positivity
  have hK₂_pos : 0 < K₂ := by dsimp only [K₂]; positivity
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let ε : ℝ := 1 / Real.sqrt (N : ℝ)
  have hε_pos : 0 < ε := one_div_pos.mpr (Real.sqrt_pos.mpr hN_pos)
  refine ⟨max 16 (max ((N : ℝ) ^ 4) (max ((2 * K₁ / ε) ^ 4) (Real.exp (2 * K₂ / ε)))),
    le_trans (by norm_num) (le_max_left 16 _), fun x hx ↦ ?_⟩
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hxN4 : (N : ℝ) ^ 4 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxK₁ : (2 * K₁ / ε) ^ 4 ≤ x :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx
  have hxK₂ : Real.exp (2 * K₂ / ε) ≤ x :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx
  have hx_pos : 0 < x := by linarith
  set M : ℕ := ⌊x⌋₊; set D : ℝ := distanceOn f (dirichletTwist χ t) N x
  have hD_nonneg : 0 ≤ D := distanceOn_nonneg f (dirichletTwist χ t) N x
  set E : ℂ := Complex.exp (progressionExpExponent f χ t N Q x)
  have hE_le : ‖E‖ ≤ 1 := norm_exp_progressionExpExponent_le_one hfn χ t N Q x
  by_cases htriv : 1 ≤ D + ε
  · have hle2 : ∑ n ∈ Finset.Icc 1 M,
        ‖f (Q * n + a) - χ (a : ZMod q) * ((Q * n : ℕ) : ℂ) ^ (Complex.I * t) * E‖ ≤
        2 * (M : ℝ) := by
      simpa [Nat.card_Icc, nsmul_eq_mul, mul_comm] using Finset.sum_le_card_nsmul (Finset.Icc 1 M)
        (fun n ↦ ‖f (Q * n + a) - χ (a : ZMod q) * ((Q * n : ℕ) : ℂ) ^ (Complex.I * t) * E‖)
        (2 : ℝ) fun n hn ↦ by
          have hQn0 : Q * n ≠ 0 := Nat.mul_ne_zero (by omega)
            (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1)
          have hprod : ‖χ (a : ZMod q) * ((Q * n : ℕ) : ℂ) ^ (Complex.I * t) * E‖ ≤ 1 := by
            rw [norm_mul, norm_mul, ← archTwist_apply_of_ne_zero t hQn0,
              norm_archTwist_of_ne_zero t hQn0, mul_one]
            exact (mul_le_mul (χ.norm_le_one _) hE_le (norm_nonneg _) zero_le_one).trans_eq
              (mul_one 1)
          exact (norm_sub_le _ _).trans (by linarith [hfn (Q * n + a)])
    have hdiv := (mul_le_mul_of_nonneg_left (by linarith [Nat.floor_le hx_pos.le] :
      ∑ n ∈ Finset.Icc 1 M,
        ‖f (Q * n + a) - χ (a : ZMod q) * ((Q * n : ℕ) : ℂ) ^ (Complex.I * t) * E‖ ≤ 2 * x)
      (by positivity : (0 : ℝ) ≤ 1 / x)).trans_eq (by field_simp : (1 / x) * (2 * x) = 2)
    linarith
  · push Not at htriv
    have hD1 : D ≤ 1 := by linarith
    have hN2 : 2 ≤ N := by
      by_contra hlt
      have hN1 : N = 1 := by omega
      have hε1 : ε = 1 := by simp [ε, hN1]
      linarith
    set y : ℝ := x ^ (1 / 4 : ℝ)
    have hy_pos : 0 < y := Real.rpow_pos_of_pos hx_pos _
    have hNy : (N : ℝ) ≤ y := (rpow_four_quarter_cancel hN_pos.le).symm ▸
      Real.rpow_le_rpow (by positivity) hxN4 (by norm_num)
    have htotal := concentration_sum_bound_of_distance_le_one hf hfn χ t hN2 hQ hqQ hpQ ha haQ
      hx16 hNy hD1
    have hdiv_total : (1 / x) * ∑ n ∈ Finset.Icc 1 M,
        ‖f (Q * n + a) - χ (a : ZMod q) * ((Q * n : ℕ) : ℂ) ^ (Complex.I * t) * E‖ ≤
        24 * D + 2 * ε + K₁ / y + K₂ / Real.log x := by
      have hxy : x ^ (3 / 4 : ℝ) * y = x := by
        dsimp only [y]; rw [← Real.rpow_add hx_pos]; norm_num
      refine (mul_le_mul_of_nonneg_left htotal (by positivity)).trans_eq ?_
      have hpow_div : (1 / x) * (K₁ * x ^ (3 / 4 : ℝ)) = K₁ / y := by
        field_simp [hx_pos.ne', hy_pos.ne']; nlinarith
      rw [show (1 / x) * (24 * x * D + 2 * x * ε + K₁ * x ^ (3 / 4 : ℝ) + K₂ * x / Real.log x) =
          (1 / x) * (24 * x * D) + (1 / x) * (2 * x * ε) + (1 / x) * (K₁ * x ^ (3 / 4 : ℝ)) +
            (1 / x) * (K₂ * x / Real.log x) by ring, hpow_div]
      field_simp [hx_pos.ne']
    have herr1 : K₁ / y ≤ ε / 2 := by
      have hy_ge : 2 * K₁ / ε ≤ y := (rpow_four_quarter_cancel (r := 2 * K₁ / ε)
        (by positivity)).symm ▸ Real.rpow_le_rpow (by positivity) hxK₁ (by norm_num)
      rw [div_le_div_iff₀ hy_pos zero_lt_two]; linarith [(div_le_iff₀ hε_pos).mp hy_ge]
    have herr2 : K₂ / Real.log x ≤ ε / 2 := by
      have hlog_ge : 2 * K₂ / ε ≤ Real.log x :=
        (Real.log_exp (2 * K₂ / ε)).symm ▸ Real.log_le_log (Real.exp_pos _) hxK₂
      rw [div_le_div_iff₀ (Real.log_pos (by linarith)) zero_lt_two]
      linarith [(div_le_iff₀ hε_pos).mp hlog_ge]
    linarith

/-- **Pretentious concentration inequality in arithmetic progressions** (`Filter.atTop` form):
asymptotic version of `Pretentious.concentration_arithmeticProgression` stated with
`∀ᶠ x in Filter.atTop`. -/
theorem exists_concentration_arithmeticProgression :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : ArithmeticFunction ℂ), f.IsMultiplicative → (∀ n : ℕ, ‖f n‖ ≤ 1) →
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
        {N Q : ℕ}, 1 ≤ N → 1 ≤ Q → q ∣ Q →
        (∀ p : ℕ, p.Prime → p ≤ N → p ∣ Q) →
      ∀ {a : ℕ}, 1 ≤ a → Nat.Coprime a Q →
      ∀ᶠ x : ℝ in Filter.atTop,
        (1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ‖f (Q * n + a) -
            χ (a : ZMod q) * ((Q * n : ℕ) : ℂ) ^ (Complex.I * t) *
              Complex.exp (progressionExpExponent f χ t N Q x)‖ ≤
          C * (distanceOn f (dirichletTwist χ t) N x + 1 / Real.sqrt (N : ℝ)) := by
  obtain ⟨C, hC, hmain⟩ := concentration_arithmeticProgression
  refine ⟨C, hC, fun f hf hfn q _ χ t N Q hN hQ hqQ hpQ a ha haQ ↦ ?_⟩
  obtain ⟨X₀, _, hX₀⟩ := hmain f hf hfn χ t hN hQ hqQ hpQ ha haQ
  exact Filter.eventually_atTop.mpr ⟨X₀, hX₀⟩

end MainTheorems

end Pretentious
