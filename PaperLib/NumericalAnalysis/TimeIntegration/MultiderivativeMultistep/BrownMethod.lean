module

public import PaperLib.NumericalAnalysis.TimeIntegration.MultiderivativeMultistep.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Alternating Binomial Harmonic Sums and Brown $(K, L)$ Methods

Algebraic and stability foundations for Brown's $(K, L)$ multiderivative linear multistep methods
(Brown 1977; Jeltsch 1979; Meneguette 1987): alternating binomial harmonic sums $H_{K, L}$,
Meneguette's step-number thresholds $K_L^\ast$ and $K_L$, Pascal–harmonic recurrences and strict
positivity of $H_{K, L}$, the canonical positive-leading Brown $(K, L)$ method $\mathcal{B}_{K, L}$
and its positive characteristic polynomial, maximal consistency order $p = K + L - 1$, exact
$(K + L)$-th error constant, Vandermonde scaling uniqueness of Brown $(K, L)$ methods, and
Meneguette's reduction of $A_0$-stability to positive leading perturbations of the characteristic
polynomial. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.MultiderivMultistep.brownHarmonicSum`,
  `PaperLib.MultiderivMultistep.meneguetteStarThreshold`,
  `PaperLib.MultiderivMultistep.meneguetteThreshold`: alternating binomial harmonic sums
  $H_{K, L}$ and Meneguette's step-number thresholds $K_L^\ast$ and $K_L$.
- `PaperLib.MultiderivMultistep.IsBrownMethod`,
  `PaperLib.MultiderivMultistep.canonicalBrownMethod`,
  `PaperLib.MultiderivMultistep.brownPosCoeff`, `PaperLib.MultiderivMultistep.brownPosPoly`:
  Brown $(K, L)$ methods, canonical normalization $\mathcal{B}_{K, L}$, and positive
  characteristic coefficients and polynomial.

## Main results

- `PaperLib.MultiderivMultistep.meneguetteStarThreshold_lt_meneguetteThreshold`: strict separation
  $K_L^\ast < K_L$ between Meneguette's step-number thresholds.
- `PaperLib.MultiderivMultistep.brownHarmonicSum_sub_pred`,
  `PaperLib.MultiderivMultistep.brownHarmonicSum_eq_sum_div`,
  `PaperLib.MultiderivMultistep.brownHarmonicSum_one_right`,
  `PaperLib.MultiderivMultistep.one_le_brownHarmonicSum`,
  `PaperLib.MultiderivMultistep.brownHarmonicSum_pos`,
  `PaperLib.MultiderivMultistep.brownHarmonicSum_strictMono_left`: Pascal–harmonic recurrence,
  telescoping representation, classical harmonic specialization, and strict positivity /
  monotonicity of $H_{K, L}$.
- `PaperLib.MultiderivMultistep.isBrownMethod_canonicalBrownMethod`,
  `PaperLib.MultiderivMultistep.errorConstant_canonicalBrownMethod_add`,
  `PaperLib.MultiderivMultistep.isBrownMethod_iff_exists_smul_canonicalBrownMethod`,
  `PaperLib.MultiderivMultistep.IsBrownMethod.beta_last_top_ne_zero`,
  `PaperLib.MultiderivMultistep.IsBrownMethod.not_isConsistentOfOrder_add`: maximal order, exact
  leading error constant, and scaling uniqueness of Brown $(K, L)$ methods.
- `PaperLib.MultiderivMultistep.IsBrownMethod.isA0Stable_iff_canonical_perturbed_roots`,
  `PaperLib.MultiderivMultistep.IsBrownMethod.isA0Stable_iff_brownPosPoly_perturbed_roots`, and
  (in `PaperLib.MultiderivMultistep`)
  `IsBrownMethod.isA0Stable_iff_rhoPoly_perturbed_roots_of_alpha_last_pos`:
  Meneguette's reduction of $A_0$-stability to positive leading polynomial perturbations.

## References

- R. L. Brown, *Some Characteristics of Implicit Multistep Multi-Derivative Integration Formulas*,
  SIAM J. Numer. Anal. (1977), `doi:10.1137/0714066`.
- R. Jeltsch, *A0-Stability and stiff stability of Brown's multistep multiderivative methods*,
  Numer. Math. (1979), `doi:10.1007/bf01404873`.
- R. Jeltsch and L. Kratz, *On the stability properties of Brown's multistep multiderivative
  methods*, Numer. Math. (1978), `doi:10.1007/bf01403904`.
- M. Meneguette, *Multistep Multiderivative Methods and Related Topics*, D.Phil. thesis,
  University of Oxford (1987).
-/

public section

open Polynomial

namespace PaperLib.MultiderivMultistep

section HarmonicAndThresholds

/-- Alternating binomial harmonic sum
$H_{K, L} = \sum_{m=1}^K \frac{(-1)^{m-1}}{m^L} \binom{K}{m} \in \mathbb{R}$. -/
noncomputable def brownHarmonicSum (K L : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (m - 1) / ((m : ℝ) ^ L) * (Nat.choose K m : ℝ)

/-- Definitional unfolding of `brownHarmonicSum`. -/
lemma brownHarmonicSum_def (K L : ℕ) :
    brownHarmonicSum K L =
      ∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (m - 1) / ((m : ℝ) ^ L) * (Nat.choose K m : ℝ) := by
  rfl

/-- At $K = 0$, the alternating binomial harmonic sum vanishes: $H_{0, L} = 0$. -/
@[simp, grind =] lemma brownHarmonicSum_zero_left (L : ℕ) : brownHarmonicSum 0 L = 0 := by
  simp [brownHarmonicSum]

/-- Meneguette's strict step-number threshold
$K_L^\ast = \min_{1 \le r \le L} \left\{\frac{(r + 1)^{L+1}}{2 r^L} + r\right\}$ for $L \ge 1$
(and $0$ for $L = 0$). -/
noncomputable def meneguetteStarThreshold (L : ℕ) : ℝ :=
  if hL : 1 ≤ L then
    (Finset.Icc 1 L).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩
      (fun r : ℕ ↦ ((r : ℝ) + 1) ^ (L + 1) / (2 * (r : ℝ) ^ L) + (r : ℝ))
  else 0

/-- Definitional unfolding of `meneguetteStarThreshold`. -/
lemma meneguetteStarThreshold_def (L : ℕ) :
    meneguetteStarThreshold L =
      if hL : 1 ≤ L then
        (Finset.Icc 1 L).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩
          (fun r : ℕ ↦ ((r : ℝ) + 1) ^ (L + 1) / (2 * (r : ℝ) ^ L) + (r : ℝ))
      else 0 := by
  rfl

/-- Characterization of lower bounds for `meneguetteStarThreshold L` ($L \ge 1$). -/
lemma le_meneguetteStarThreshold_iff {L : ℕ} (hL : 1 ≤ L) {x : ℝ} :
    x ≤ meneguetteStarThreshold L ↔
      ∀ r ∈ Finset.Icc 1 L, x ≤ ((r : ℝ) + 1) ^ (L + 1) / (2 * (r : ℝ) ^ L) + (r : ℝ) := by
  rw [meneguetteStarThreshold_def]
  split_ifs
  exact Finset.le_inf'_iff _ _

/-- Characterization of strict lower bounds for `meneguetteStarThreshold L` ($L \ge 1$). -/
lemma lt_meneguetteStarThreshold_iff {L : ℕ} (hL : 1 ≤ L) {x : ℝ} :
    x < meneguetteStarThreshold L ↔
      ∀ r ∈ Finset.Icc 1 L, x < ((r : ℝ) + 1) ^ (L + 1) / (2 * (r : ℝ) ^ L) + (r : ℝ) := by
  rw [meneguetteStarThreshold_def]
  split_ifs
  exact Finset.lt_inf'_iff _

/-- Pointwise upper bound on `meneguetteStarThreshold L` at any $r \in \{1, \dots, L\}$. -/
lemma meneguetteStarThreshold_le_of_mem_Icc {L r : ℕ} (hr : r ∈ Finset.Icc 1 L) :
    meneguetteStarThreshold L ≤ ((r : ℝ) + 1) ^ (L + 1) / (2 * (r : ℝ) ^ L) + (r : ℝ) := by
  have hL : 1 ≤ L := (Finset.mem_Icc.mp hr).1.trans (Finset.mem_Icc.mp hr).2
  exact (le_meneguetteStarThreshold_iff hL).mp le_rfl r hr

/-- Representation of `meneguetteStarThreshold L` as a greatest lower bound (`sInf`) for
$L \ge 1$. -/
lemma meneguetteStarThreshold_eq_sInf {L : ℕ} (hL : 1 ≤ L) :
    meneguetteStarThreshold L =
      sInf ((fun r : ℕ ↦ ((r : ℝ) + 1) ^ (L + 1) / (2 * (r : ℝ) ^ L) + (r : ℝ)) ''
        Set.Icc 1 L) := by
  rw [meneguetteStarThreshold_def]
  split_ifs
  rw [← Finset.coe_Icc]
  exact Finset.inf'_eq_csInf_image (Finset.Icc 1 L) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ _

/-- Meneguette's step-number threshold
$K_L = \min_{1 \le r \le L} \left\{\frac{(r + 1)^{L+1}}{r^L} + r\right\}$ for $L \ge 1$
(and $0$ for $L = 0$). -/
noncomputable def meneguetteThreshold (L : ℕ) : ℝ :=
  if hL : 1 ≤ L then
    (Finset.Icc 1 L).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩
      (fun r : ℕ ↦ ((r : ℝ) + 1) ^ (L + 1) / ((r : ℝ) ^ L) + (r : ℝ))
  else 0

/-- Definitional unfolding of `meneguetteThreshold`. -/
lemma meneguetteThreshold_def (L : ℕ) :
    meneguetteThreshold L =
      if hL : 1 ≤ L then
        (Finset.Icc 1 L).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩
          (fun r : ℕ ↦ ((r : ℝ) + 1) ^ (L + 1) / ((r : ℝ) ^ L) + (r : ℝ))
      else 0 := by
  rfl

/-- Characterization of lower bounds for `meneguetteThreshold L` ($L \ge 1$). -/
lemma le_meneguetteThreshold_iff {L : ℕ} (hL : 1 ≤ L) {x : ℝ} :
    x ≤ meneguetteThreshold L ↔
      ∀ r ∈ Finset.Icc 1 L, x ≤ ((r : ℝ) + 1) ^ (L + 1) / ((r : ℝ) ^ L) + (r : ℝ) := by
  rw [meneguetteThreshold_def]
  split_ifs
  exact Finset.le_inf'_iff _ _

/-- Characterization of strict lower bounds for `meneguetteThreshold L` ($L \ge 1$). -/
lemma lt_meneguetteThreshold_iff {L : ℕ} (hL : 1 ≤ L) {x : ℝ} :
    x < meneguetteThreshold L ↔
      ∀ r ∈ Finset.Icc 1 L, x < ((r : ℝ) + 1) ^ (L + 1) / ((r : ℝ) ^ L) + (r : ℝ) := by
  rw [meneguetteThreshold_def]
  split_ifs
  exact Finset.lt_inf'_iff _

/-- Pointwise upper bound on `meneguetteThreshold L` at any $r \in \{1, \dots, L\}$. -/
lemma meneguetteThreshold_le_of_mem_Icc {L r : ℕ} (hr : r ∈ Finset.Icc 1 L) :
    meneguetteThreshold L ≤ ((r : ℝ) + 1) ^ (L + 1) / ((r : ℝ) ^ L) + (r : ℝ) := by
  have hL : 1 ≤ L := (Finset.mem_Icc.mp hr).1.trans (Finset.mem_Icc.mp hr).2
  exact (le_meneguetteThreshold_iff hL).mp le_rfl r hr

/-- Representation of `meneguetteThreshold L` as a greatest lower bound (`sInf`) for $L \ge 1$. -/
lemma meneguetteThreshold_eq_sInf {L : ℕ} (hL : 1 ≤ L) :
    meneguetteThreshold L =
      sInf ((fun r : ℕ ↦ ((r : ℝ) + 1) ^ (L + 1) / ((r : ℝ) ^ L) + (r : ℝ)) ''
        Set.Icc 1 L) := by
  rw [meneguetteThreshold_def]
  split_ifs
  rw [← Finset.coe_Icc]
  exact Finset.inf'_eq_csInf_image (Finset.Icc 1 L) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ _

/-- Strict separation $K_L^\ast < K_L$ between Meneguette's step-number thresholds for $L \ge 1$. -/
theorem meneguetteStarThreshold_lt_meneguetteThreshold {L : ℕ} (hL : 1 ≤ L) :
    meneguetteStarThreshold L < meneguetteThreshold L := by
  rw [lt_meneguetteThreshold_iff hL]
  intro r hr
  refine (meneguetteStarThreshold_le_of_mem_Icc hr).trans_lt ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hnum_pos : (0 : ℝ) < ((r : ℝ) + 1) ^ (L + 1) := by positivity
  have hden_pos : (0 : ℝ) < (r : ℝ) ^ L := by positivity
  have hdiv_lt : ((r : ℝ) + 1) ^ (L + 1) / (2 * (r : ℝ) ^ L) <
      ((r : ℝ) + 1) ^ (L + 1) / ((r : ℝ) ^ L) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_lt_mul_of_pos_left ?_ hnum_pos
    exact inv_strictAnti₀ hden_pos (by linarith)
  linarith

/-- For $K \ge 1$, the $L = 0$ alternating binomial harmonic sum equals $1$:
$H_{K, 0} = \sum_{m=1}^K (-1)^{m-1} \binom{K}{m} = 1$. -/
@[simp, grind =] theorem brownHarmonicSum_zero_right {K : ℕ} (hK : 1 ≤ K) :
    brownHarmonicSum K 0 = 1 := by
  have hbin : (0 : ℝ) = ∑ m ∈ Finset.range (K + 1), (-1 : ℝ) ^ m * (Nat.choose K m : ℝ) := by
    calc (0 : ℝ) = (-1 + 1) ^ K := by rw [neg_add_cancel, zero_pow (by omega)]
      _ = ∑ m ∈ Finset.range (K + 1), (-1 : ℝ) ^ m * 1 ^ (K - m) * (Nat.choose K m : ℝ) :=
        add_pow (-1 : ℝ) 1 K
      _ = ∑ m ∈ Finset.range (K + 1), (-1 : ℝ) ^ m * (Nat.choose K m : ℝ) := by simp
  have hsplit : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at hbin
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbin
  rw [brownHarmonicSum_def]
  have hneg : ∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ m * (Nat.choose K m : ℝ) =
      -(∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (m - 1) / ((m : ℝ) ^ 0) * (Nat.choose K m : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hpow : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      ring
    rw [pow_zero, div_one, hpow]; ring
  linarith

/-- At $K = 1$, $H_{1, L} = 1$ for every $L \in \mathbb{N}$. -/
@[simp, grind =] theorem brownHarmonicSum_one_left (L : ℕ) : brownHarmonicSum 1 L = 1 := by
  simp [brownHarmonicSum]

/-- Pascal–harmonic recurrence for $H_{K, L}$ ($K \ge 1$, $L \ge 1$):
$H_{K, L} - H_{K-1, L} = \frac{1}{K} H_{K, L-1}$. -/
theorem brownHarmonicSum_sub_pred {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    brownHarmonicSum K L - brownHarmonicSum (K - 1) L =
      1 / (K : ℝ) * brownHarmonicSum K (L - 1) := by
  have hext : brownHarmonicSum (K - 1) L =
      ∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (m - 1) / ((m : ℝ) ^ L) * (Nat.choose (K - 1) m : ℝ) := by
    rw [brownHarmonicSum_def]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le K 1)) fun m hm hnot ↦ ?_
    have hmK : m = K := by simp only [Finset.mem_Icc] at hm hnot; omega
    subst hmK
    simp [Nat.choose_eq_zero_of_lt (by omega : m - 1 < m)]
  rw [brownHarmonicSum_def K L, hext, ← Finset.sum_sub_distrib, brownHarmonicSum_def K (L - 1),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hpascal : Nat.choose K m = Nat.choose (K - 1) m + Nat.choose (K - 1) (m - 1) := by
    have hp := Nat.choose_succ_succ (K - 1) (m - 1)
    rw [show (K - 1).succ = K by omega, show (m - 1).succ = m by omega] at hp; omega
  have habs : (K : ℝ) * (Nat.choose (K - 1) (m - 1) : ℝ) = (Nat.choose K m : ℝ) * (m : ℝ) := by
    have hnat := Nat.add_one_mul_choose_eq (K - 1) (m - 1)
    rw [show (K - 1) + 1 = K by omega, show (m - 1) + 1 = m by omega] at hnat
    exact_mod_cast hnat
  have hsub_choose : (Nat.choose K m : ℝ) - (Nat.choose (K - 1) m : ℝ) =
      (Nat.choose (K - 1) (m - 1) : ℝ) := by rw [hpascal]; push_cast; ring
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpowL : (m : ℝ) ^ L = (m : ℝ) ^ (L - 1) * (m : ℝ) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
  calc (-1 : ℝ) ^ (m - 1) / (m : ℝ) ^ L * (Nat.choose K m : ℝ) -
        (-1 : ℝ) ^ (m - 1) / (m : ℝ) ^ L * (Nat.choose (K - 1) m : ℝ)
      = (-1 : ℝ) ^ (m - 1) / ((m : ℝ) ^ (L - 1) * (m : ℝ)) *
          (Nat.choose (K - 1) (m - 1) : ℝ) := by rw [← mul_sub, hsub_choose, hpowL]
    _ = (-1 : ℝ) ^ (m - 1) / (m : ℝ) ^ (L - 1) *
          ((Nat.choose (K - 1) (m - 1) : ℝ) / (m : ℝ)) := by ring
    _ = (-1 : ℝ) ^ (m - 1) / (m : ℝ) ^ (L - 1) * ((Nat.choose K m : ℝ) / (K : ℝ)) := by
          congr 1; rw [div_eq_div_iff hm_ne hK_ne]; linarith [habs]
    _ = 1 / (K : ℝ) * ((-1 : ℝ) ^ (m - 1) / (m : ℝ) ^ (L - 1) * (Nat.choose K m : ℝ)) := by ring

/-- Telescoping harmonic representation ($L \ge 1$):
$H_{K, L} = \sum_{n=1}^K \frac{1}{n} H_{n, L-1}$. -/
theorem brownHarmonicSum_eq_sum_div (K : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    brownHarmonicSum K L = ∑ n ∈ Finset.Icc 1 K, 1 / (n : ℝ) * brownHarmonicSum n (L - 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hrec := brownHarmonicSum_sub_pred (Nat.succ_le_succ (Nat.zero_le K)) hL
    rw [Nat.succ_sub_one] at hrec
    have hsplit : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]; linarith [ih]

/-- At $L = 1$, $H_{K, 1} = \sum_{n=1}^K \frac{1}{n}$ is the $K$-th classical harmonic number. -/
theorem brownHarmonicSum_one_right (K : ℕ) :
    brownHarmonicSum K 1 = ∑ n ∈ Finset.Icc 1 K, 1 / (n : ℝ) := by
  rw [brownHarmonicSum_eq_sum_div K le_rfl]
  exact Finset.sum_congr rfl fun n hn ↦ by
    rw [Nat.sub_self, brownHarmonicSum_zero_right (Finset.mem_Icc.mp hn).1, mul_one]

/-- Uniform lower bound $H_{K, L} \ge 1$ for all $K \ge 1$ and $L \in \mathbb{N}$. -/
theorem one_le_brownHarmonicSum {K : ℕ} (hK : 1 ≤ K) (L : ℕ) :
    1 ≤ brownHarmonicSum K L := by
  induction L generalizing K with
  | zero => rw [brownHarmonicSum_zero_right hK]
  | succ L ih =>
    rw [brownHarmonicSum_eq_sum_div K (Nat.succ_le_succ (Nat.zero_le L)), Nat.succ_sub_one,
      ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩)]
    have h1 : 1 / ((1 : ℕ) : ℝ) * brownHarmonicSum 1 L = 1 := by simp
    have hnonneg : 0 ≤ ∑ n ∈ (Finset.Icc 1 K).erase 1, 1 / (n : ℝ) * brownHarmonicSum n L :=
      Finset.sum_nonneg fun n hn ↦ by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_erase.mp hn).2).1
        exact mul_nonneg (by positivity) (zero_le_one.trans (ih hn1))
    linarith

/-- Strict positivity $H_{K, L} > 0$ for all $K \ge 1$ and $L \in \mathbb{N}$. -/
theorem brownHarmonicSum_pos {K : ℕ} (hK : 1 ≤ K) (L : ℕ) :
    0 < brownHarmonicSum K L :=
  lt_of_lt_of_le zero_lt_one (one_le_brownHarmonicSum hK L)

/-- For $L \ge 1$, $K \mapsto H_{K, L}$ is strictly increasing on
$\{K \in \mathbb{N} : K \ge 1\}$. -/
theorem brownHarmonicSum_strictMono_left {L : ℕ} (hL : 1 ≤ L) :
    StrictMonoOn (fun K : ℕ ↦ brownHarmonicSum K L) (Set.Ici 1) := by
  intro K₁ hK₁ K₂ hK₂ hlt
  simp only [Set.mem_Ici] at hK₁ hK₂
  dsimp only
  rw [brownHarmonicSum_eq_sum_div K₁ hL, brownHarmonicSum_eq_sum_div K₂ hL]
  refine Finset.sum_lt_sum_of_subset (Finset.Icc_subset_Icc_right hlt.le)
    (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (by simp only [Finset.mem_Icc]; omega)
    (mul_pos (by positivity) (brownHarmonicSum_pos hK₂ (L - 1))) fun n hn _ ↦
      mul_nonneg (by positivity) (brownHarmonicSum_pos (Finset.mem_Icc.mp hn).1 (L - 1)).le

end HarmonicAndThresholds

section BrownMethodDefs

/-- A $(K, L)$ multiderivative linear multistep method $\mathcal{M} = (\alpha, \beta)$ is a Brown
$(K, L)$ method if $\alpha_K \ne 0$, $\mathcal{M}$ has a forward-derivative stencil, and
$\mathcal{M}$ is consistent of order at least $K + L - 1$. -/
def IsBrownMethod {K L : ℕ} (M : MultiderivMultistep K L) : Prop :=
  M.alpha (Fin.last K) ≠ 0 ∧ M.IsForwardDerivativeStencil ∧ M.IsConsistentOfOrder (K + L - 1)

/-- Definitional unfolding of `IsBrownMethod`. -/
lemma isBrownMethod_def {K L : ℕ} (M : MultiderivMultistep K L) :
    M.IsBrownMethod =
      (M.alpha (Fin.last K) ≠ 0 ∧ M.IsForwardDerivativeStencil ∧
        M.IsConsistentOfOrder (K + L - 1)) := by
  rfl

/-- Equivalence characterization of `IsBrownMethod`. -/
@[grind =] lemma isBrownMethod_iff {K L : ℕ} {M : MultiderivMultistep K L} :
    M.IsBrownMethod ↔
      M.alpha (Fin.last K) ≠ 0 ∧ M.IsForwardDerivativeStencil ∧
        M.IsConsistentOfOrder (K + L - 1) := by
  exact Iff.rfl

/-- Scaling invariance of `IsBrownMethod` under nonzero real scalar multiplication. -/
@[grind =] lemma isBrownMethod_smul_iff {K L : ℕ} {M : MultiderivMultistep K L} {c : ℝ}
    (hc : c ≠ 0) : (c • M).IsBrownMethod ↔ M.IsBrownMethod := by
  rw [isBrownMethod_iff, isBrownMethod_iff, smul_alpha, mul_ne_zero_iff_left hc,
    isForwardDerivativeStencil_smul_iff hc, isConsistentOfOrder_smul_iff hc]

/-- For $K \ge 1$ and $L \ge 1$, every Brown $(K, L)$ method is consistent. -/
theorem IsBrownMethod.isConsistent {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    {M : MultiderivMultistep K L} (hM : M.IsBrownMethod) : M.IsConsistent := by
  rw [isConsistent_iff_isConsistentOfOrder_one, isConsistentOfOrder_iff]
  intro q hq
  exact isConsistentOfOrder_iff.mp hM.2.2 q (by omega)

/-- Canonical positive-leading Brown $(K, L)$ method $\mathcal{B}_{K, L} = (\alpha, \beta)$ with
$\alpha_j = \frac{(-1)^{K-j}}{(K - j)^L} \binom{K}{K - j}$ for $0 \le j < K$,
$\alpha_K = H_{K, L}$, $\beta_{i, j} = 0$ for $0 \le j < K$, and
$\beta_{i, K} = \frac{(-1)^i}{(i + 1)!} H_{K, L - (i + 1)}$ for $0 \le i < L$. -/
noncomputable def canonicalBrownMethod (K L : ℕ) : MultiderivMultistep K L where
  alpha j :=
    if (j : ℕ) < K then
      (-1 : ℝ) ^ (K - (j : ℕ)) / ((K - (j : ℕ) : ℕ) : ℝ) ^ L * (Nat.choose K (K - (j : ℕ)) : ℝ)
    else brownHarmonicSum K L
  beta i j :=
    if (j : ℕ) < K then 0
    else (-1 : ℝ) ^ (i : ℕ) / (((i : ℕ) + 1).factorial : ℝ) * brownHarmonicSum K (L - ((i : ℕ) + 1))

/-- Definitional unfolding of `canonicalBrownMethod`. -/
lemma canonicalBrownMethod_def (K L : ℕ) :
    canonicalBrownMethod K L =
      { alpha := fun j ↦
          if (j : ℕ) < K then
            (-1 : ℝ) ^ (K - (j : ℕ)) / ((K - (j : ℕ) : ℕ) : ℝ) ^ L *
              (Nat.choose K (K - (j : ℕ)) : ℝ)
          else brownHarmonicSum K L
        beta := fun i j ↦
          if (j : ℕ) < K then 0
          else (-1 : ℝ) ^ (i : ℕ) / (((i : ℕ) + 1).factorial : ℝ) *
            brownHarmonicSum K (L - ((i : ℕ) + 1)) } := by
  rfl

/-- Past-step state coefficients $\alpha_j$ ($0 \le j < K$) of `canonicalBrownMethod K L`. -/
@[simp, grind =] lemma canonicalBrownMethod_alpha_castSucc (K L : ℕ) (j : Fin K) :
    (canonicalBrownMethod K L).alpha (Fin.castSucc j) =
      (-1 : ℝ) ^ (K - (j : ℕ)) / ((K - (j : ℕ) : ℕ) : ℝ) ^ L *
        (Nat.choose K (K - (j : ℕ)) : ℝ) := by
  simp [canonicalBrownMethod, j.isLt]

/-- Leading step-state coefficient $\alpha_K = H_{K, L}$ of `canonicalBrownMethod K L`. -/
@[simp, grind =] lemma canonicalBrownMethod_alpha_last (K L : ℕ) :
    (canonicalBrownMethod K L).alpha (Fin.last K) = brownHarmonicSum K L := by
  simp [canonicalBrownMethod]

/-- Past-step derivative coefficients $\beta_{i, j} = 0$ ($0 \le j < K$) of
`canonicalBrownMethod K L`. -/
@[simp, grind =] lemma canonicalBrownMethod_beta_castSucc (K L : ℕ) (i : Fin L) (j : Fin K) :
    (canonicalBrownMethod K L).beta i (Fin.castSucc j) = 0 := by
  simp [canonicalBrownMethod, j.isLt]

/-- Leading derivative coefficients $\beta_{i, K}$ ($0 \le i < L$) of `canonicalBrownMethod K L`. -/
@[simp, grind =] lemma canonicalBrownMethod_beta_last (K L : ℕ) (i : Fin L) :
    (canonicalBrownMethod K L).beta i (Fin.last K) =
      (-1 : ℝ) ^ (i : ℕ) / (((i : ℕ) + 1).factorial : ℝ) *
        brownHarmonicSum K (L - ((i : ℕ) + 1)) := by
  simp [canonicalBrownMethod]

/-- The canonical Brown $(K, L)$ method has a forward-derivative stencil. -/
theorem isForwardDerivativeStencil_canonicalBrownMethod (K L : ℕ) :
    (canonicalBrownMethod K L).IsForwardDerivativeStencil := by
  rw [isForwardDerivativeStencil_iff]
  intro i j
  exact canonicalBrownMethod_beta_castSucc K L i j

/-- Positive characteristic coefficients $(c_j)_{j \ge 0}$ of the canonical Brown $(K, L)$ method:
$c_j = \frac{1}{(K - j)^L} \binom{K}{K - j}$ for $0 \le j < K$, $c_K = H_{K, L}$, and $c_j = 0$
for $j > K$. -/
noncomputable def brownPosCoeff (K L j : ℕ) : ℝ :=
  if j < K then (Nat.choose K (K - j) : ℝ) / ((K - j : ℕ) : ℝ) ^ L
  else if j = K then brownHarmonicSum K L
  else 0

/-- Definitional unfolding of `brownPosCoeff`. -/
lemma brownPosCoeff_def (K L j : ℕ) :
    brownPosCoeff K L j =
      if j < K then (Nat.choose K (K - j) : ℝ) / ((K - j : ℕ) : ℝ) ^ L
      else if j = K then brownHarmonicSum K L
      else 0 := by
  rfl

/-- Value of `brownPosCoeff K L j` for $j < K$. -/
@[simp, grind =] lemma brownPosCoeff_of_lt {K L j : ℕ} (hj : j < K) :
    brownPosCoeff K L j = (Nat.choose K (K - j) : ℝ) / ((K - j : ℕ) : ℝ) ^ L := by
  simp [brownPosCoeff, hj]

/-- Value of `brownPosCoeff K L K` ($c_K = H_{K, L}$). -/
@[simp, grind =] lemma brownPosCoeff_self (K L : ℕ) :
    brownPosCoeff K L K = brownHarmonicSum K L := by
  simp [brownPosCoeff]

/-- Vanishing of `brownPosCoeff K L j` for $j > K$. -/
@[simp, grind =] lemma brownPosCoeff_of_gt {K L j : ℕ} (hj : K < j) :
    brownPosCoeff K L j = 0 := by
  rw [brownPosCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Strict positivity $c_j > 0$ of the characteristic coefficients of $\mathcal{B}_{K, L}$ for
$K \ge 1$ and $0 \le j \le K$. -/
theorem brownPosCoeff_pos {K : ℕ} (hK : 1 ≤ K) (L : ℕ) {j : ℕ} (hj : j ≤ K) :
    0 < brownPosCoeff K L j := by
  rcases hj.lt_or_eq with hlt | rfl
  · rw [brownPosCoeff_of_lt hlt]
    have hsub_pos : 0 < K - j := by omega
    have hchoose_pos : 0 < Nat.choose K (K - j) := Nat.choose_pos (by omega)
    positivity
  · rw [brownPosCoeff_self]
    exact brownHarmonicSum_pos hK L

/-- Sign relation $c_j = (-1)^{K+j} \alpha_j$ between the positive characteristic coefficients and
the step-state coefficients of $\mathcal{B}_{K, L}$ for all $j \in \mathrm{Fin}\,(K + 1)$. -/
theorem brownPosCoeff_eq_sign_mul_alpha (K L : ℕ) (j : Fin (K + 1)) :
    brownPosCoeff K L (j : ℕ) = (-1 : ℝ) ^ (K + (j : ℕ)) * (canonicalBrownMethod K L).alpha j := by
  refine Fin.lastCases (motive := fun j ↦
      brownPosCoeff K L (j : ℕ) =
        (-1 : ℝ) ^ (K + (j : ℕ)) * (canonicalBrownMethod K L).alpha j) ?_ ?_ j
  · simp only [Fin.val_last, brownPosCoeff_self, canonicalBrownMethod_alpha_last]
    have heven : (-1 : ℝ) ^ (K + K) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [heven, one_mul]
  · intro j₀
    simp only [Fin.val_castSucc, brownPosCoeff_of_lt j₀.isLt,
      canonicalBrownMethod_alpha_castSucc]
    have hsign : (-1 : ℝ) ^ (K + (j₀ : ℕ)) * (-1 : ℝ) ^ (K - (j₀ : ℕ)) = 1 := by
      rw [← pow_add, show K + (j₀ : ℕ) + (K - (j₀ : ℕ)) = 2 * K by have := j₀.isLt; omega,
        pow_mul]
      norm_num
    calc (Nat.choose K (K - (j₀ : ℕ)) : ℝ) / ((K - (j₀ : ℕ) : ℕ) : ℝ) ^ L
        = ((-1 : ℝ) ^ (K + (j₀ : ℕ)) * (-1 : ℝ) ^ (K - (j₀ : ℕ))) *
            ((Nat.choose K (K - (j₀ : ℕ)) : ℝ) / ((K - (j₀ : ℕ) : ℕ) : ℝ) ^ L) := by
          rw [hsign, one_mul]
      _ = (-1 : ℝ) ^ (K + (j₀ : ℕ)) *
            ((-1 : ℝ) ^ (K - (j₀ : ℕ)) / ((K - (j₀ : ℕ) : ℕ) : ℝ) ^ L *
              (Nat.choose K (K - (j₀ : ℕ)) : ℝ)) := by ring

/-- Positive characteristic polynomial
$\widetilde{p}_0(z) = \sum_{j=0}^K c_j z^j \in \mathbb{R}[z]$ of the canonical Brown $(K, L)$
method. -/
noncomputable def brownPosPoly (K L : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (K + 1), C (brownPosCoeff K L j) * X ^ j

/-- Definitional unfolding of `brownPosPoly`. -/
lemma brownPosPoly_def (K L : ℕ) :
    brownPosPoly K L = ∑ j ∈ Finset.range (K + 1), C (brownPosCoeff K L j) * X ^ j := by
  rfl

/-- The $j$-th coefficient of `brownPosPoly K L` is `brownPosCoeff K L j`. -/
@[simp, grind =] lemma coeff_brownPosPoly (K L j : ℕ) :
    (brownPosPoly K L).coeff j = brownPosCoeff K L j := by
  rw [brownPosPoly_def, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hj : j < K + 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hr
      simp [hr.symm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hj))
  · rw [brownPosCoeff_of_gt (by omega)]
    exact Finset.sum_eq_zero fun r hr ↦ by
      have hr' : r < K + 1 := Finset.mem_range.mp hr
      simp [show j ≠ r by omega]

/-- For $K \ge 1$, `brownPosPoly K L` has exact degree $K$. -/
@[simp, grind =] lemma natDegree_brownPosPoly {K : ℕ} (hK : 1 ≤ K) (L : ℕ) :
    (brownPosPoly K L).natDegree = K := by
  refine le_antisymm ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_brownPosPoly, brownPosCoeff_of_gt hm]
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_brownPosPoly, brownPosCoeff_self]
    exact (brownHarmonicSum_pos hK L).ne'

/-- Complex evaluation identity
$\widetilde{p}_0(z) = (-1)^K \rho_{\mathcal{B}_{K, L}}(-z)$ for all $z \in \mathbb{C}$. -/
theorem aeval_brownPosPoly_eq (K L : ℕ) (z : ℂ) :
    aeval z (brownPosPoly K L) = (-1 : ℂ) ^ K * aeval (-z) (canonicalBrownMethod K L).rhoPoly := by
  rw [brownPosPoly_def, rhoPoly_def, map_sum, map_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, aeval_C, Complex.coe_algebraMap, map_pow, aeval_X]
  rw [brownPosCoeff_eq_sign_mul_alpha K L j]
  push_cast
  have hnegz : (-z) ^ (j : ℕ) = (-1 : ℂ) ^ (j : ℕ) * z ^ (j : ℕ) := by
    rw [neg_eq_neg_one_mul z, mul_pow]
  rw [hnegz, pow_add]
  ring

end BrownMethodDefs

section UniquenessAndMaximalOrder

private lemma euler_poly_identity (K : ℕ) :
    ∀ r ≤ K, ∃ Q : ℝ[X],
      Q.eval 1 = (-1 : ℝ) ^ r * (Nat.descFactorial K r : ℝ) ∧
      ((fun p : ℝ[X] ↦ X * derivative p)^[r] ((1 - X : ℝ[X]) ^ K)) =
        (1 - X) ^ (K - r) * Q := by
  intro r hr
  induction r with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨Q, hQ1, hQeq⟩ := ih (Nat.le_of_succ_le hr)
    have hpow : (1 - X : ℝ[X]) ^ (K - r) = (1 - X) ^ (K - (r + 1)) * (1 - X) := by
      conv_lhs => rw [show K - r = (K - (r + 1)) + 1 by omega, pow_succ]
    refine ⟨X * (-(C ((K - r : ℕ) : ℝ) * Q) + (1 - X) * derivative Q), ?_, ?_⟩
    · simp only [eval_mul, eval_X, eval_add, eval_neg, eval_C, eval_sub, eval_one, sub_self,
        zero_mul, add_zero, one_mul, hQ1, Nat.descFactorial_succ]
      push_cast
      rw [pow_succ]
      ring
    · rw [Function.iterate_succ_apply', hQeq]
      have hderiv_pow :
          derivative ((1 - X : ℝ[X]) ^ (K - r)) =
            -(C ((K - r : ℕ) : ℝ) * (1 - X) ^ (K - (r + 1))) := by
        conv_lhs => rw [show K - r = (K - (r + 1)) + 1 by omega]
        rw [derivative_pow, derivative_sub, derivative_one, derivative_X, zero_sub,
          Nat.add_sub_cancel, show (K - (r + 1)) + 1 = K - r by omega]
        ring
      rw [derivative_mul, hderiv_pow, hpow]
      ring

private lemma euler_alternating_moment (K r : ℕ) (hr1 : 1 ≤ r) (hrK : r ≤ K) :
    ∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ m * (m : ℝ) ^ r * (Nat.choose K m : ℝ) =
      if r < K then 0 else (-1 : ℝ) ^ K * (K.factorial : ℝ) := by
  have hexp : ((1 - X : ℝ[X]) ^ K) =
      ∑ m ∈ Finset.range (K + 1), C ((-1 : ℝ) ^ m * (Nat.choose K m : ℝ)) * X ^ m := by
    calc ((1 - X : ℝ[X]) ^ K) = ((-X) + 1) ^ K := by ring
      _ = ∑ m ∈ Finset.range (K + 1), (-X : ℝ[X]) ^ m * 1 ^ (K - m) * (Nat.choose K m : ℝ[X]) :=
        add_pow (-X : ℝ[X]) 1 K
      _ = ∑ m ∈ Finset.range (K + 1), C ((-1 : ℝ) ^ m * (Nat.choose K m : ℝ)) * X ^ m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp, mul_pow, ← C_pow, one_pow, mul_one,
          ← C_eq_natCast, map_mul]
        ring
  have hop_mon (c : ℝ) (m : ℕ) :
      ∀ s : ℕ, ((fun p : ℝ[X] ↦ X * derivative p)^[s] (C c * X ^ m)) =
        C (c * (m : ℝ) ^ s) * X ^ m := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Function.iterate_succ_apply', ih]
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp [pow_succ]
      · rw [derivative_C_mul_X_pow]
        calc X * (C (c * (m : ℝ) ^ s * (m : ℝ)) * X ^ (m - 1))
            = C (c * (m : ℝ) ^ (s + 1)) * (X * X ^ (m - 1)) := by
              rw [pow_succ, ← mul_assoc c]
              ring
          _ = C (c * (m : ℝ) ^ (s + 1)) * X ^ m := by
            rw [mul_comm X, ← pow_succ, show m - 1 + 1 = m by omega]
  have hop_sum :
      ∀ s : ℕ, ((fun p : ℝ[X] ↦ X * derivative p)^[s] ((1 - X : ℝ[X]) ^ K)) =
        ∑ m ∈ Finset.range (K + 1),
          C ((-1 : ℝ) ^ m * (Nat.choose K m : ℝ) * (m : ℝ) ^ s) * X ^ m := by
    intro s
    induction s with
    | zero =>
      rw [Function.iterate_zero_apply, hexp]
      exact Finset.sum_congr rfl fun m _ ↦ by simp
    | succ s ih =>
      rw [Function.iterate_succ_apply', ih, derivative_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hstep := hop_mon ((-1 : ℝ) ^ m * (Nat.choose K m : ℝ)) m (s + 1)
      rw [Function.iterate_succ_apply', hop_mon] at hstep
      simpa [mul_assoc] using hstep
  obtain ⟨Q, hQ1, hQeq⟩ := euler_poly_identity K r hrK
  have heval := congr_arg (fun P : ℝ[X] ↦ P.eval 1) (hQeq.symm.trans (hop_sum r))
  simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_self, eval_finsetSum, eval_C,
    one_pow, mul_one] at heval
  have hsplit : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega : r ≠ 0), mul_zero,
    zero_add] at heval
  have hsum_eq : ∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ m * (m : ℝ) ^ r * (Nat.choose K m : ℝ) =
      0 ^ (K - r) * Q.eval 1 := by
    rw [heval]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsum_eq]
  split_ifs with hlt
  · rw [zero_pow (by omega : K - r ≠ 0), zero_mul]
  · have hEq : r = K := by omega
    subst hEq
    rw [Nat.sub_self, pow_zero, one_mul, hQ1, Nat.descFactorial_self]

private lemma iteratedDeriv_eval_poly_local (P : ℝ[X]) :
    ∀ m : ℕ, iteratedDeriv m (fun τ : ℝ ↦ P.eval τ) = fun τ ↦ (derivative^[m] P).eval τ
  | 0 => by rfl
  | m + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_eval_poly_local P m]
    ext τ
    rw [Function.iterate_succ_apply', Polynomial.deriv]

private lemma iterate_deriv_X_sub_C_pow (t₀ : ℝ) (q : ℕ) :
    ∀ m : ℕ, derivative^[m] ((X - C t₀ : ℝ[X]) ^ q) =
      C (Nat.descFactorial q m : ℝ) * (X - C t₀) ^ (q - m)
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply', iterate_deriv_X_sub_C_pow t₀ q m, derivative_C_mul]
    rcases Nat.eq_zero_or_pos (q - m) with h0 | _
    · rw [h0, pow_zero, derivative_one, mul_zero,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : q < m + 1), Nat.cast_zero, map_zero,
        zero_mul]
    · rw [derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
        Nat.descFactorial_succ, show q - m - 1 = q - (m + 1) by omega]
      push_cast
      rw [← mul_assoc, ← map_mul, mul_comm (Nat.descFactorial q m : ℝ)]

private lemma iteratedDeriv_shifted_pow (t₀ : ℝ) (q m : ℕ) (τ : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ (s - t₀) ^ q) τ =
      (Nat.descFactorial q m : ℝ) * (τ - t₀) ^ (q - m) := by
  have heq : (fun s : ℝ ↦ (s - t₀) ^ q) = fun s : ℝ ↦ ((X - C t₀ : ℝ[X]) ^ q).eval s := by
    ext s; simp
  rw [heq, iteratedDeriv_eval_poly_local, iterate_deriv_X_sub_C_pow]
  simp

private lemma forwardStencil_defect_shifted {K L : ℕ} (M : MultiderivMultistep K L)
    (hF : M.IsForwardDerivativeStencil) (q : ℕ) :
    M.multiderivDefect (fun τ : ℝ ↦ (τ - (K : ℝ)) ^ q) 0 1 =
      (if q = 0 then M.alpha (Fin.last K) else 0) +
        (∑ j : Fin K, M.alpha (Fin.castSucc j) * (((j : ℕ) : ℝ) - (K : ℝ)) ^ q) -
        ∑ i : Fin L,
          M.beta i (Fin.last K) * (if q = (i : ℕ) + 1 then (q.factorial : ℝ) else 0) := by
  rw [multiderivDefect_def]
  simp only [zero_add, mul_one, one_pow, smul_eq_mul, one_mul]
  congr 1
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc, sub_self]
    rw [add_comm]
    congr 1
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · simp [hq.ne']
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_castSucc]
    have hzero : ∑ j : Fin K,
        M.beta i (Fin.castSucc j) *
          iteratedDeriv ((i : ℕ) + 1) (fun τ : ℝ ↦ (τ - (K : ℝ)) ^ q)
            (((Fin.castSucc j : Fin (K + 1)) : ℕ) : ℝ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [isForwardDerivativeStencil_iff.mp hF i j, zero_mul]
    rw [hzero, zero_add]
    simp only [Fin.val_last, iteratedDeriv_shifted_pow, sub_self]
    by_cases hqi : q = (i : ℕ) + 1
    · rw [hqi, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Nat.sub_self, pow_zero, mul_one,
        Nat.descFactorial_self]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqi, mul_zero]
      rcases lt_trichotomy q ((i : ℕ) + 1) with hlt | heq | hgt
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul, mul_zero]
      · exact absurd heq hqi
      · rw [zero_pow (by omega : q - ((i : ℕ) + 1) ≠ 0), mul_zero, mul_zero]

private lemma canonicalBrownMethod_shifted_defect {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (q : ℕ) (hq : q ≤ K + L) :
    (canonicalBrownMethod K L).multiderivDefect (fun τ : ℝ ↦ (τ - (K : ℝ)) ^ q) 0 1 =
      if q < K + L then 0 else (-1 : ℝ) ^ L * (K.factorial : ℝ) := by
  rw [forwardStencil_defect_shifted _ (isForwardDerivativeStencil_canonicalBrownMethod K L) q]
  have hsum_reindex :
      ∑ j : Fin K,
          (canonicalBrownMethod K L).alpha (Fin.castSucc j) * (((j : ℕ) : ℝ) - (K : ℝ)) ^ q =
        ∑ m ∈ Finset.Icc 1 K,
          (-1 : ℝ) ^ m / ((m : ℝ) ^ L) * (Nat.choose K m : ℝ) * (-(m : ℝ)) ^ q := by
    refine Finset.sum_bij (fun (j : Fin K) _ ↦ K - (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_Icc.mpr ⟨by have := j.isLt; omega, Nat.sub_le K (j : ℕ)⟩
    · intro j₁ _ j₂ _ heq
      exact Fin.ext (by have := j₁.isLt; have := j₂.isLt; omega)
    · intro m hm
      obtain ⟨hm1, hmK⟩ := Finset.mem_Icc.mp hm
      exact ⟨⟨K - m, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro j _
      rw [canonicalBrownMethod_alpha_castSucc]
      have hsub : ((j : ℕ) : ℝ) - (K : ℝ) = -(((K - (j : ℕ) : ℕ) : ℝ)) := by
        rw [Nat.cast_sub j.isLt.le]; ring
      rw [hsub]
  rw [hsum_reindex]
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · simp only [ite_true, canonicalBrownMethod_alpha_last, pow_zero, mul_one]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 0 < K + L) h]
    have hbeta0 : ∑ i : Fin L,
        (canonicalBrownMethod K L).beta i (Fin.last K) *
          (if 0 = (i : ℕ) + 1 then (Nat.factorial 0 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp
    rw [hbeta0, sub_zero, brownHarmonicSum_def]
    have hneg : ∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ m / (m : ℝ) ^ L * (Nat.choose K m : ℝ) =
        -(∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (m - 1) / (m : ℝ) ^ L * (Nat.choose K m : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hpow : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        ring
      rw [hpow]; ring
    linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq_pos.ne', zero_add]
    by_cases hqL : q ≤ L
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : q < K + L) h]
      let i₀ : Fin L := ⟨q - 1, by omega⟩
      have hbeta_eq :
          ∑ i : Fin L,
              (canonicalBrownMethod K L).beta i (Fin.last K) *
                (if q = (i : ℕ) + 1 then (q.factorial : ℝ) else 0) =
            (-1 : ℝ) ^ (q - 1) * brownHarmonicSum K (L - q) := by
        rw [Finset.sum_eq_single i₀]
        · simp only [i₀, canonicalBrownMethod_beta_last, show q - 1 + 1 = q by omega, ite_true]
          have hfac_ne : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
          field_simp [hfac_ne]
        · intro i _ hi
          have hne : q ≠ (i : ℕ) + 1 := fun heq ↦ hi (Fin.ext (by dsimp [i₀]; omega))
          simp [hne]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ i₀))
      rw [hbeta_eq, sub_eq_zero, brownHarmonicSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hneg_m : (-(m : ℝ)) ^ q = (-1 : ℝ) ^ q * (m : ℝ) ^ q := by
        rw [neg_eq_neg_one_mul (m : ℝ), mul_pow]
      have hpow_m : (m : ℝ) ^ L = (m : ℝ) ^ (L - q) * (m : ℝ) ^ q := by
        rw [← pow_add, show L - q + q = L by omega]
      have hsigns :
          (-1 : ℝ) ^ m * (-1 : ℝ) ^ q = (-1 : ℝ) ^ (q - 1) * (-1 : ℝ) ^ (m - 1) := by
        rw [← pow_add, ← pow_add, show m + q = (q - 1) + (m - 1) + 2 by omega, pow_add]
        norm_num
      rw [hneg_m, hpow_m]
      have hmq_ne : (m : ℝ) ^ q ≠ 0 := pow_ne_zero q hm_ne
      have hmlq_ne : (m : ℝ) ^ (L - q) ≠ 0 := pow_ne_zero (L - q) hm_ne
      field_simp [hmq_ne, hmlq_ne]
      linear_combination (Nat.choose K m : ℝ) * hsigns
    · have hbeta0 :
          ∑ i : Fin L,
              (canonicalBrownMethod K L).beta i (Fin.last K) *
                (if q = (i : ℕ) + 1 then (q.factorial : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hne : q ≠ (i : ℕ) + 1 := by have := i.isLt; omega
          simp [hne]
      rw [hbeta0, sub_zero]
      let r : ℕ := q - L
      have hr1 : 1 ≤ r := by omega
      have hrK : r ≤ K := by omega
      have hq_eq : q = L + r := by omega
      have hrew :
          ∑ m ∈ Finset.Icc 1 K,
              (-1 : ℝ) ^ m / (m : ℝ) ^ L * (Nat.choose K m : ℝ) * (-(m : ℝ)) ^ q =
            (-1 : ℝ) ^ q *
              ∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ m * (m : ℝ) ^ r * (Nat.choose K m : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm_ne : (m : ℝ) ^ L ≠ 0 := pow_ne_zero L (Nat.cast_ne_zero.mpr (by omega))
        have hneg_m : (-(m : ℝ)) ^ q = (-1 : ℝ) ^ q * ((m : ℝ) ^ L * (m : ℝ) ^ r) := by
          rw [neg_eq_neg_one_mul (m : ℝ), mul_pow]
          congr 1
          rw [hq_eq, pow_add]
        rw [hneg_m]
        field_simp [hm_ne]
      rw [hrew, euler_alternating_moment K r hr1 hrK]
      split_ifs with hlt1 hlt2 hlt2
      · rw [mul_zero]
      · omega
      · omega
      · have hr_eq : r = K := by omega
        rw [hq_eq, hr_eq, ← mul_assoc, ← pow_add, show L + K + K = L + 2 * K by omega,
          pow_add, pow_mul]
        norm_num

/-- For $K \ge 1$ and $L \ge 1$, the canonical method $\mathcal{B}_{K, L}$ is a Brown $(K, L)$
method. -/
theorem isBrownMethod_canonicalBrownMethod {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    (canonicalBrownMethod K L).IsBrownMethod := by
  rw [isBrownMethod_iff]
  refine ⟨?_, isForwardDerivativeStencil_canonicalBrownMethod K L, ?_⟩
  · rw [canonicalBrownMethod_alpha_last]
    exact (brownHarmonicSum_pos hK L).ne'
  · rw [isConsistentOfOrder_iff_shifted_monomial_defect_eq_zero _ (K : ℝ)]
    intro q hq
    rw [canonicalBrownMethod_shifted_defect hK hL q (by omega),
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : q < K + L) h]

/-- Exact $(K + L)$-th error constant of the canonical Brown $(K, L)$ method ($K \ge 1$,
$L \ge 1$): $C_{K+L}(\mathcal{B}_{K, L}) = \frac{(-1)^L K!}{(K + L)!}$. -/
theorem errorConstant_canonicalBrownMethod_add {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    (canonicalBrownMethod K L).errorConstant (K + L) =
      (-1 : ℝ) ^ L * (K.factorial : ℝ) / ((K + L).factorial : ℝ) := by
  have hcons := (isBrownMethod_canonicalBrownMethod hK hL).2.2
  rw [isConsistentOfOrder_iff_polynomial_defect_eq_zero] at hcons
  let R : ℝ[X] := (X - C (K : ℝ)) ^ (K + L) - X ^ (K + L)
  have hR_deg : R.natDegree ≤ K + L - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    dsimp only [R]
    rw [coeff_sub, coeff_X_pow]
    have hm_ge : K + L ≤ m := by omega
    rcases hm_ge.lt_or_eq with hgt | rfl
    · have h1 : ((X - C (K : ℝ)) ^ (K + L)).coeff m = 0 := by
        refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_pow_le ?_)
        rw [natDegree_X_sub_C, mul_one]
        exact hgt
      rw [h1, ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne', sub_zero]
    · have hmonic : ((X - C (K : ℝ)) ^ (K + L)).Monic := (monic_X_sub_C (K : ℝ)).pow (K + L)
      have hdeg1 : ((X - C (K : ℝ)) ^ (K + L)).natDegree = K + L := by
        rw [(monic_X_sub_C (K : ℝ)).natDegree_pow, natDegree_X_sub_C, mul_one]
      have h1 : ((X - C (K : ℝ)) ^ (K + L)).coeff (K + L) = 1 := by
        have hlc := hmonic.leadingCoeff
        rwa [leadingCoeff, hdeg1] at hlc
      rw [h1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, sub_self]
  have hR_zero := hcons R hR_deg 0 1
  have hfun_eq :
      (fun τ : ℝ ↦ (τ - (K : ℝ)) ^ (K + L)) =
        fun τ : ℝ ↦ (R + X ^ (K + L)).eval τ := by
    ext τ; simp [R]
  have hiter_add (P Q : ℝ[X]) :
      ∀ m : ℕ, derivative^[m] (P + Q) = derivative^[m] P + derivative^[m] Q := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, derivative_add,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
  have hadd_def :
      (canonicalBrownMethod K L).multiderivDefect
          (fun τ : ℝ ↦ (R + X ^ (K + L)).eval τ) 0 1 =
        (canonicalBrownMethod K L).multiderivDefect (fun τ : ℝ ↦ R.eval τ) 0 1 +
          (canonicalBrownMethod K L).multiderivDefect (fun τ : ℝ ↦ τ ^ (K + L)) 0 1 := by
    have hx_eval : (fun τ : ℝ ↦ τ ^ (K + L)) = fun τ : ℝ ↦ (X ^ (K + L) : ℝ[X]).eval τ := by
      ext τ; simp
    rw [hx_eval, multiderivDefect_def, multiderivDefect_def, multiderivDefect_def]
    simp_rw [iteratedDeriv_eval_poly_local, hiter_add]
    simp only [eval_add, zero_add, mul_one, one_pow, smul_eq_mul, one_mul, mul_add,
      Finset.sum_add_distrib]
    ring
  have htop := canonicalBrownMethod_shifted_defect hK hL (K + L) le_rfl
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _), hfun_eq, hadd_def, hR_zero, zero_add,
    multiderivDefect_monomial] at htop
  have hfac_ne : ((K + L).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (K + L).factorial_ne_zero
  rw [eq_div_iff hfac_ne]
  linarith [htop]

/-- Nonvanishing of the $(K + L)$-th error constant of $\mathcal{B}_{K, L}$ ($K \ge 1$,
$L \ge 1$). -/
theorem errorConstant_canonicalBrownMethod_add_ne_zero {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    (canonicalBrownMethod K L).errorConstant (K + L) ≠ 0 := by
  rw [errorConstant_canonicalBrownMethod_add hK hL]
  refine div_ne_zero (mul_ne_zero (pow_ne_zero L (by norm_num)) ?_) ?_
  · exact Nat.cast_ne_zero.mpr K.factorial_ne_zero
  · exact Nat.cast_ne_zero.mpr (K + L).factorial_ne_zero

private lemma vandermonde_alpha_cast_eq_zero {K L : ℕ} (hK : 1 ≤ K)
    {D : MultiderivMultistep K L} (hD_stencil : D.IsForwardDerivativeStencil)
    (hD_shift : ∀ q ≤ K + L - 1, D.multiderivDefect (fun τ : ℝ ↦ (τ - (K : ℝ)) ^ q) 0 1 = 0)
    (hD_alpha0 : D.alpha 0 = 0) :
    ∀ j : Fin K, D.alpha (Fin.castSucc j) = 0 := by
  rcases eq_or_lt_of_le hK with rfl | hK2
  · intro j
    rw [show Fin.castSucc j = 0 from Fin.ext (by
      rw [Fin.val_castSucc, Fin.val_zero]; have := j.isLt; omega), hD_alpha0]
  · let n : ℕ := K - 1
    let f : Fin n → ℝ := fun idx ↦ (((idx : ℕ) + 1 : ℕ) : ℝ)
    let v : Fin n → ℝ := fun idx ↦
      (f idx) ^ (L + 1) * D.alpha (Fin.castSucc ⟨K - ((idx : ℕ) + 1), by omega⟩)
    have hf_inj : Function.Injective f := fun a b hab ↦
      Fin.ext (by have := Nat.cast_injective hab; omega)
    have hv_sum : ∀ s : Fin n, (∑ idx : Fin n, v idx * f idx ^ (s : ℕ)) = 0 := by
      intro s
      let r : ℕ := (s : ℕ) + 1
      have hd0 := hD_shift (L + r) (by have := s.isLt; omega)
      rw [forwardStencil_defect_shifted D hD_stencil (L + r)] at hd0
      have hbeta_van :
          ∑ i : Fin L,
              D.beta i (Fin.last K) *
                (if L + r = (i : ℕ) + 1 then ((L + r).factorial : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [show L + r ≠ (i : ℕ) + 1 by have := i.isLt; omega]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : L + r ≠ 0), zero_add, hbeta_van,
        sub_zero] at hd0
      have hsplit_j :
          ∑ j : Fin K, D.alpha (Fin.castSucc j) * (((j : ℕ) : ℝ) - (K : ℝ)) ^ (L + r) =
            (-1 : ℝ) ^ (L + r) * ∑ idx : Fin n, v idx * f idx ^ (s : ℕ) := by
        have h0_zero :
            D.alpha (Fin.castSucc ⟨0, by omega⟩) * (((0 : ℕ) : ℝ) - (K : ℝ)) ^ (L + r) = 0 := by
          change D.alpha 0 * _ = 0; rw [hD_alpha0, zero_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin K)), h0_zero,
          zero_add, Finset.mul_sum]
        refine Finset.sum_bij
          (fun (j : Fin K) (hj : j ∈ Finset.univ.erase ⟨0, by omega⟩) ↦
            (⟨K - 1 - (j : ℕ), by
              have hj_ne : (j : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
              have := j.isLt; omega⟩ : Fin n))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro j₁ hj₁ j₂ hj₂ heq
          have hval := congr_arg Fin.val heq; dsimp only at hval
          have hj₁_ne : (j₁ : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj₁).1 (Fin.ext h0)
          have hj₂_ne : (j₂ : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj₂).1 (Fin.ext h0)
          exact Fin.ext (by have := j₁.isLt; have := j₂.isLt; omega)
        · intro idx _
          refine ⟨⟨K - ((idx : ℕ) + 1), by have := idx.isLt; omega⟩, ?_, ?_⟩
          · rw [Finset.mem_erase]
            refine ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩
            have hval := congr_arg Fin.val h0; dsimp at hval; have := idx.isLt; omega
          · ext; dsimp only; have := idx.isLt; omega
        · intro j _
          have hfin_eq : (⟨K - (K - 1 - (j : ℕ) + 1), by omega⟩ : Fin K) = j :=
            Fin.ext (by dsimp only; omega)
          have hm_eq : ((K - 1 - (j : ℕ) + 1 : ℕ) : ℝ) = (K : ℝ) - ((j : ℕ) : ℝ) := by
            rw [show K - 1 - (j : ℕ) + 1 = K - (j : ℕ) by omega, Nat.cast_sub j.isLt.le]
          dsimp only [v, f]
          rw [hfin_eq, hm_eq,
            show ((j : ℕ) : ℝ) - (K : ℝ) = (-1 : ℝ) * ((K : ℝ) - ((j : ℕ) : ℝ)) by ring,
            mul_pow, show L + r = (L + 1) + (s : ℕ) by dsimp [r]; omega, pow_add]
          ring
      rw [hsplit_j] at hd0
      exact (mul_eq_zero.mp hd0).resolve_left (pow_ne_zero _ (by norm_num))
    have hv_zero : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hv_sum
    intro j
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj_pos
    · rw [show Fin.castSucc j = 0 from Fin.ext (by rw [Fin.val_castSucc, Fin.val_zero, hj0]),
        hD_alpha0]
    · let idx : Fin n := ⟨K - 1 - (j : ℕ), by have := j.isLt; omega⟩
      have hv_idx := congr_fun hv_zero idx
      dsimp only [v, f, Pi.zero_apply] at hv_idx
      have halpha_idx := (mul_eq_zero.mp hv_idx).resolve_left (by positivity)
      have hfin_eq : (⟨K - ((idx : ℕ) + 1), by omega⟩ : Fin K) = j :=
        Fin.ext (by dsimp [idx]; have := j.isLt; omega)
      rwa [hfin_eq] at halpha_idx

/-- Scaling uniqueness of Brown $(K, L)$ methods ($K \ge 1$, $L \ge 1$): a $(K, L)$ method
$\mathcal{M}$ is a Brown $(K, L)$ method if and only if $\mathcal{M} = \kappa \mathcal{B}_{K, L}$
for some nonzero real scalar $\kappa \ne 0$. -/
theorem isBrownMethod_iff_exists_smul_canonicalBrownMethod {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    {M : MultiderivMultistep K L} :
    M.IsBrownMethod ↔ ∃ κ : ℝ, κ ≠ 0 ∧ M = κ • canonicalBrownMethod K L := by
  refine ⟨fun hM ↦ ?_, ?_⟩
  · obtain ⟨hαK, hF, hcons⟩ := isBrownMethod_iff.mp hM
    let κ : ℝ := (-1 : ℝ) ^ K * (K : ℝ) ^ L * M.alpha 0
    let D : MultiderivMultistep K L := M - κ • canonicalBrownMethod K L
    have hD_stencil : D.IsForwardDerivativeStencil := by
      rw [isForwardDerivativeStencil_iff]
      intro i j; simp [D, isForwardDerivativeStencil_iff.mp hF i j]
    have hD_cons : D.IsConsistentOfOrder (K + L - 1) := by
      rw [isConsistentOfOrder_iff]
      intro q hq
      simp only [D, show M - κ • canonicalBrownMethod K L = M + (-κ) • canonicalBrownMethod K L by
        rw [sub_eq_add_neg, neg_smul], errorConstant_add, errorConstant_smul]
      rw [isConsistentOfOrder_iff.mp hcons q hq,
        isConsistentOfOrder_iff.mp (isBrownMethod_canonicalBrownMethod hK hL).2.2 q hq]
      ring
    have hD_shift :=
      (isConsistentOfOrder_iff_shifted_monomial_defect_eq_zero D (K : ℝ)).mp hD_cons
    have hD_alpha0 : D.alpha 0 = 0 := by
      have h0_eq : (0 : Fin (K + 1)) = Fin.castSucc ⟨0, by omega⟩ := rfl
      have hval : (canonicalBrownMethod K L).alpha 0 = (-1 : ℝ) ^ K / (K : ℝ) ^ L := by
        rw [h0_eq, canonicalBrownMethod_alpha_castSucc]; simp
      change M.alpha 0 - ((-1 : ℝ) ^ K * (K : ℝ) ^ L * M.alpha 0) *
        (canonicalBrownMethod K L).alpha 0 = 0
      rw [hval]
      have hKL_ne : (K : ℝ) ^ L ≠ 0 := pow_ne_zero L (Nat.cast_ne_zero.mpr (by omega))
      have hsign : (-1 : ℝ) ^ K * (-1 : ℝ) ^ K = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc M.alpha 0 - (-1 : ℝ) ^ K * (K : ℝ) ^ L * M.alpha 0 * ((-1 : ℝ) ^ K / (K : ℝ) ^ L)
          = M.alpha 0 - M.alpha 0 * ((-1 : ℝ) ^ K * (-1 : ℝ) ^ K) *
              ((K : ℝ) ^ L / (K : ℝ) ^ L) := by ring
        _ = 0 := by rw [hsign, div_self hKL_ne]; ring
    have hD_alpha_cast := vandermonde_alpha_cast_eq_zero hK hD_stencil hD_shift hD_alpha0
    have hD_alpha_last : D.alpha (Fin.last K) = 0 := by
      have hd0 := hD_shift 0 (Nat.zero_le _)
      rw [forwardStencil_defect_shifted D hD_stencil 0] at hd0
      simp only [ite_true, pow_zero, mul_one, hD_alpha_cast, Finset.sum_const_zero, add_zero]
        at hd0
      have hbeta0 :
          ∑ i : Fin L,
              D.beta i (Fin.last K) * (if 0 = (i : ℕ) + 1 then (Nat.factorial 0 : ℝ) else 0) =
            0 := Finset.sum_eq_zero fun i _ ↦ by simp
      rwa [hbeta0, sub_zero] at hd0
    have hD_beta_last : ∀ i : Fin L, D.beta i (Fin.last K) = 0 := by
      intro i
      have hdi := hD_shift ((i : ℕ) + 1) (by have := i.isLt; omega)
      rw [forwardStencil_defect_shifted D hD_stencil ((i : ℕ) + 1)] at hdi
      simp only [Nat.succ_ne_zero, ite_false, hD_alpha_cast, zero_mul, Finset.sum_const_zero,
        add_zero, zero_sub, neg_eq_zero] at hdi
      rw [Finset.sum_eq_single i] at hdi
      · simp only [ite_true] at hdi
        exact (mul_eq_zero.mp hdi).resolve_right
          (Nat.cast_ne_zero.mpr ((i : ℕ) + 1).factorial_ne_zero)
      · intro i' _ hi'
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hi'.symm, mul_zero]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ i))
    have hD_zero : D = 0 := by
      refine PaperLib.MultiderivMultistep.ext ?_ ?_
      · funext j; exact Fin.lastCases hD_alpha_last hD_alpha_cast j
      · funext i j
        exact Fin.lastCases (hD_beta_last i)
          (fun j₀ ↦ isForwardDerivativeStencil_iff.mp hD_stencil i j₀) j
    have hM_eq : M = κ • canonicalBrownMethod K L := sub_eq_zero.mp hD_zero
    have hκ_ne : κ ≠ 0 := fun hκ0 ↦ by
      rw [hM_eq, hκ0, zero_smul, zero_alpha] at hαK; exact hαK rfl
    exact ⟨κ, hκ_ne, hM_eq⟩
  · rintro ⟨κ, hκ, rfl⟩
    exact (isBrownMethod_smul_iff hκ).mpr (isBrownMethod_canonicalBrownMethod hK hL)

/-- For every Brown $(K, L)$ method ($K \ge 1$, $L \ge 1$), the top-order leading derivative
coefficient $\beta_{L-1, K}$ is nonzero. -/
theorem IsBrownMethod.beta_last_top_ne_zero {K L : ℕ} (hK : 1 ≤ K) (hL : 0 < L)
    {M : MultiderivMultistep K L} (hM : M.IsBrownMethod) :
    M.beta ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ (Fin.last K) ≠ 0 := by
  obtain ⟨κ, hκ, rfl⟩ :=
    (isBrownMethod_iff_exists_smul_canonicalBrownMethod hK hL).mp hM
  rw [smul_beta, canonicalBrownMethod_beta_last]
  simp only [show L - 1 + 1 = L by omega, Nat.sub_self, brownHarmonicSum_zero_right hK, mul_one]
  exact mul_ne_zero hκ (div_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr L.factorial_ne_zero))

/-- Maximal consistency order barrier: for $K \ge 1$ and $L \ge 1$, no Brown $(K, L)$ method is
consistent of order $K + L$. -/
theorem IsBrownMethod.not_isConsistentOfOrder_add {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    {M : MultiderivMultistep K L} (hM : M.IsBrownMethod) :
    ¬ M.IsConsistentOfOrder (K + L) := by
  obtain ⟨κ, hκ, rfl⟩ :=
    (isBrownMethod_iff_exists_smul_canonicalBrownMethod hK hL).mp hM
  rw [isConsistentOfOrder_smul_iff hκ, isConsistentOfOrder_iff]
  exact fun hall ↦ errorConstant_canonicalBrownMethod_add_ne_zero hK hL (hall (K + L) le_rfl)

end UniquenessAndMaximalOrder

section MeneguetteA0Reduction

private noncomputable def canonicalBrownGamma (K L : ℕ) (s : ℝ) : ℝ :=
  ∑ i : Fin L,
    brownHarmonicSum K (L - ((i : ℕ) + 1)) / (((i : ℕ) + 1).factorial : ℝ) * s ^ ((i : ℕ) + 1)

private lemma canonicalBrownGamma_zero (K L : ℕ) : canonicalBrownGamma K L 0 = 0 := by
  simp [canonicalBrownGamma]

private lemma canonicalBrownGamma_continuous (K L : ℕ) :
    Continuous (canonicalBrownGamma K L) := by
  unfold canonicalBrownGamma; continuity

private lemma canonicalBrownGamma_pos {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) {s : ℝ} (hs : 0 < s) :
    0 < canonicalBrownGamma K L s := by
  unfold canonicalBrownGamma
  let i₀ : Fin L := ⟨0, hL⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hi₀_pos :
      0 < brownHarmonicSum K (L - ((i₀ : ℕ) + 1)) / (((i₀ : ℕ) + 1).factorial : ℝ) *
        s ^ ((i₀ : ℕ) + 1) := by
    have hH := brownHarmonicSum_pos hK (L - ((i₀ : ℕ) + 1))
    positivity
  have hrest_nonneg :
      0 ≤ ∑ i ∈ Finset.univ.erase i₀,
        brownHarmonicSum K (L - ((i : ℕ) + 1)) / (((i : ℕ) + 1).factorial : ℝ) *
          s ^ ((i : ℕ) + 1) :=
    Finset.sum_nonneg fun i _ ↦ by
      have hH := (brownHarmonicSum_pos hK (L - ((i : ℕ) + 1))).le
      positivity
  linarith

private lemma canonicalBrownGamma_ge_linear {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) {s : ℝ}
    (hs : 0 ≤ s) :
    s ≤ canonicalBrownGamma K L s := by
  unfold canonicalBrownGamma
  let i₀ : Fin L := ⟨0, hL⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hi₀_ge :
      s ≤ brownHarmonicSum K (L - ((i₀ : ℕ) + 1)) / (((i₀ : ℕ) + 1).factorial : ℝ) *
        s ^ ((i₀ : ℕ) + 1) := by
    simp only [i₀, zero_add, Nat.factorial_one, Nat.cast_one, div_one, pow_one]
    exact le_mul_of_one_le_left hs (one_le_brownHarmonicSum hK (L - 1))
  have hrest_nonneg :
      0 ≤ ∑ i ∈ Finset.univ.erase i₀,
        brownHarmonicSum K (L - ((i : ℕ) + 1)) / (((i : ℕ) + 1).factorial : ℝ) *
          s ^ ((i : ℕ) + 1) :=
    Finset.sum_nonneg fun i _ ↦ by
      have hH := (brownHarmonicSum_pos hK (L - ((i : ℕ) + 1))).le
      positivity
  linarith

private lemma canonicalBrownGamma_surj_pos {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) {γ : ℝ}
    (hγ : 0 < γ) :
    ∃ s > 0, canonicalBrownGamma K L s = γ := by
  have hcont : ContinuousOn (canonicalBrownGamma K L) (Set.Icc 0 γ) :=
    (canonicalBrownGamma_continuous K L).continuousOn
  have hmem : γ ∈ Set.Icc (canonicalBrownGamma K L 0) (canonicalBrownGamma K L γ) := by
    rw [canonicalBrownGamma_zero]
    exact ⟨hγ.le, canonicalBrownGamma_ge_linear hK hL hγ.le⟩
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc hγ.le hcont hmem
  refine ⟨s, ?_, hs_eq⟩
  rcases hs_mem.1.eq_or_lt with rfl | hpos
  · rw [canonicalBrownGamma_zero] at hs_eq; linarith
  · exact hpos

private lemma canonicalBrown_neg_sum_beta (K L : ℕ) (x : ℝ) :
    -(∑ i : Fin L, (x : ℂ) ^ ((i : ℕ) + 1) *
        ((canonicalBrownMethod K L).beta i (Fin.last K) : ℂ)) =
      (canonicalBrownGamma K L (-x) : ℂ) := by
  unfold canonicalBrownGamma
  rw [← Finset.sum_neg_distrib]
  change _ = algebraMap ℝ ℂ (∑ i : Fin L, _)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.coe_algebraMap, canonicalBrownMethod_beta_last]
  push_cast
  have hnegx : (-(x : ℂ)) ^ ((i : ℕ) + 1) = (-1 : ℂ) ^ ((i : ℕ) + 1) * (x : ℂ) ^ ((i : ℕ) + 1) := by
    rw [neg_eq_neg_one_mul (x : ℂ), mul_pow]
  have hsign : -((-1 : ℂ) ^ (i : ℕ)) = (-1 : ℂ) ^ ((i : ℕ) + 1) := by rw [pow_succ]; ring
  rw [hnegx, ← hsign]
  ring

private lemma canonicalBrown_stabilityLeadingCoeff_real (K L : ℕ) (x : ℝ) :
    (canonicalBrownMethod K L).stabilityLeadingCoeff (x : ℂ) =
      ((canonicalBrownMethod K L).alpha (Fin.last K) + canonicalBrownGamma K L (-x) : ℝ) := by
  rw [stabilityLeadingCoeff_def, sub_eq_add_neg, canonicalBrown_neg_sum_beta]
  push_cast
  rfl

private lemma canonicalBrown_eval_stabilityPoly_real (K L : ℕ) (x : ℝ) (ζ : ℂ) :
    ((canonicalBrownMethod K L).stabilityPoly (x : ℂ)).eval ζ =
      aeval ζ ((canonicalBrownMethod K L).rhoPoly + C (canonicalBrownGamma K L (-x)) * X ^ K) := by
  rw [eval_stabilityPoly, map_add, map_mul, aeval_C, Complex.coe_algebraMap, map_pow, aeval_X]
  have hsig :
      ∑ i : Fin L, (x : ℂ) ^ ((i : ℕ) + 1) * aeval ζ ((canonicalBrownMethod K L).sigmaPoly i) =
        (∑ i : Fin L,
            (x : ℂ) ^ ((i : ℕ) + 1) * ((canonicalBrownMethod K L).beta i (Fin.last K) : ℂ)) *
          ζ ^ K := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(isForwardDerivativeStencil_canonicalBrownMethod K L).sigmaPoly_eq i, map_mul, aeval_C,
      Complex.coe_algebraMap, map_pow, aeval_X]
    ring
  rw [hsig, sub_eq_add_neg, ← neg_mul, canonicalBrown_neg_sum_beta]

/-- Meneguette's reduction of $A_0$-stability to positive leading perturbations of
$\rho_{\mathcal{B}_{K, L}}$ ($K \ge 1$, $L \ge 1$): a Brown $(K, L)$ method $\mathcal{M}$ is
$A_0$-stable if and only if for every $\gamma > 0$, all complex roots of
$\rho_{\mathcal{B}_{K, L}}(\zeta) + \gamma \zeta^K = 0$ lie in the open unit disk
$\{|\zeta| < 1\}$. -/
theorem IsBrownMethod.isA0Stable_iff_canonical_perturbed_roots {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    {M : MultiderivMultistep K L} (hM : M.IsBrownMethod) :
    M.IsA0Stable ↔
      ∀ γ > (0 : ℝ), ∀ ζ : ℂ,
        aeval ζ ((canonicalBrownMethod K L).rhoPoly + C γ * X ^ K) = 0 → ‖ζ‖ < 1 := by
  obtain ⟨κ, hκ, rfl⟩ :=
    (isBrownMethod_iff_exists_smul_canonicalBrownMethod hK hL).mp hM
  rw [isA0Stable_smul_iff hκ, isA0Stable_iff]
  refine ⟨fun hA0 γ hγ ζ hζ ↦ ?_, fun hpert x hx ↦ ?_⟩
  · obtain ⟨s, hs_pos, rfl⟩ := canonicalBrownGamma_surj_pos hK hL hγ
    have hmem := (mem_stabilityRegion_iff.mp (hA0 (-s) (by linarith))).2 ζ
    rw [canonicalBrown_eval_stabilityPoly_real, neg_neg] at hmem
    exact hmem hζ
  · rw [mem_stabilityRegion_iff]
    have hΓ_pos : 0 < canonicalBrownGamma K L (-x) :=
      canonicalBrownGamma_pos hK hL (by linarith)
    refine ⟨?_, fun ζ hζ ↦ ?_⟩
    · rw [canonicalBrown_stabilityLeadingCoeff_real, canonicalBrownMethod_alpha_last]
      exact Complex.ofReal_ne_zero.mpr (by linarith [brownHarmonicSum_pos hK L])
    · rw [canonicalBrown_eval_stabilityPoly_real] at hζ
      exact hpert (canonicalBrownGamma K L (-x)) hΓ_pos ζ hζ

/-- Meneguette's reduction of $A_0$-stability to positive leading perturbations of the positive
characteristic polynomial $\widetilde{p}_0(z) = \sum_{j=0}^K c_j z^j$ ($K \ge 1$, $L \ge 1$). -/
theorem IsBrownMethod.isA0Stable_iff_brownPosPoly_perturbed_roots {K L : ℕ} (hK : 1 ≤ K)
    (hL : 1 ≤ L) {M : MultiderivMultistep K L} (hM : M.IsBrownMethod) :
    M.IsA0Stable ↔
      ∀ γ > (0 : ℝ), ∀ z : ℂ,
        aeval z (brownPosPoly K L + C γ * X ^ K) = 0 → ‖z‖ < 1 := by
  rw [hM.isA0Stable_iff_canonical_perturbed_roots hK hL]
  have hrel (γ : ℝ) (z : ℂ) :
      aeval z (brownPosPoly K L + C γ * X ^ K) =
        (-1 : ℂ) ^ K * aeval (-z) ((canonicalBrownMethod K L).rhoPoly + C γ * X ^ K) := by
    simp only [map_add, map_mul, aeval_C, Complex.coe_algebraMap, map_pow, aeval_X,
      aeval_brownPosPoly_eq]
    have hnegz : (-z) ^ K = (-1 : ℂ) ^ K * z ^ K := by
      rw [neg_eq_neg_one_mul z, mul_pow]
    have heven : (-1 : ℂ) ^ K * (-1 : ℂ) ^ K = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hnegz, mul_add]
    calc (-1 : ℂ) ^ K * aeval (-z) (canonicalBrownMethod K L).rhoPoly + (γ : ℂ) * z ^ K
        = (-1 : ℂ) ^ K * aeval (-z) (canonicalBrownMethod K L).rhoPoly +
            ((-1 : ℂ) ^ K * (-1 : ℂ) ^ K) * ((γ : ℂ) * z ^ K) := by rw [heven, one_mul]
      _ = (-1 : ℂ) ^ K * aeval (-z) (canonicalBrownMethod K L).rhoPoly +
            (-1 : ℂ) ^ K * ((γ : ℂ) * ((-1 : ℂ) ^ K * z ^ K)) := by ring
  have hsign_ne : (-1 : ℂ) ^ K ≠ 0 := pow_ne_zero K (by norm_num)
  refine ⟨fun hcan γ hγ z hz ↦ ?_, fun hpos γ hγ ζ hζ ↦ ?_⟩
  · rw [hrel, mul_eq_zero] at hz
    simpa only [norm_neg] using hcan γ hγ (-z) (hz.resolve_left hsign_ne)
  · have hz0 : aeval (-ζ) (brownPosPoly K L + C γ * X ^ K) = 0 := by
      rw [hrel, neg_neg, hζ, mul_zero]
    simpa only [norm_neg] using hpos γ hγ (-ζ) hz0

/-- Positive-leading normalization form of Meneguette's $A_0$-stability reduction ($K \ge 1$,
$L \ge 1$): if $\mathcal{M}$ is a Brown $(K, L)$ method with $\alpha_K(\mathcal{M}) > 0$, then
$\mathcal{M}$ is $A_0$-stable if and only if for every $\gamma > 0$, every complex root of
$\rho_{\mathcal{M}}(\zeta) + \gamma \zeta^K = 0$ satisfies $|\zeta| < 1$. -/
theorem IsBrownMethod.isA0Stable_iff_rhoPoly_perturbed_roots_of_alpha_last_pos {K L : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) {M : MultiderivMultistep K L} (hM : M.IsBrownMethod)
    (hα : 0 < M.alpha (Fin.last K)) :
    M.IsA0Stable ↔
      ∀ γ > (0 : ℝ), ∀ ζ : ℂ, aeval ζ (M.rhoPoly + C γ * X ^ K) = 0 → ‖ζ‖ < 1 := by
  rw [hM.isA0Stable_iff_canonical_perturbed_roots hK hL]
  obtain ⟨κ, hκ, hM_eq⟩ :=
    (isBrownMethod_iff_exists_smul_canonicalBrownMethod hK hL).mp hM
  have hκ_pos : 0 < κ := by
    rw [hM_eq, smul_alpha, canonicalBrownMethod_alpha_last] at hα
    exact pos_of_mul_pos_left hα (brownHarmonicSum_pos hK L).le
  have hκC_ne : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ_pos.ne'
  refine ⟨fun hcan γ hγ ζ hζ ↦ ?_, fun hMpert γ hγ ζ hζ ↦ ?_⟩
  · have hscale :
        aeval ζ (M.rhoPoly + C γ * X ^ K) =
          (κ : ℂ) * aeval ζ ((canonicalBrownMethod K L).rhoPoly + C (γ / κ) * X ^ K) := by
      rw [hM_eq, rhoPoly_smul]
      simp only [map_add, smul_eq_C_mul, map_mul, aeval_C, Complex.coe_algebraMap, map_pow,
        aeval_X]
      rw [Complex.ofReal_div]
      field_simp [hκC_ne]
    rw [hscale, mul_eq_zero] at hζ
    exact hcan (γ / κ) (div_pos hγ hκ_pos) ζ (hζ.resolve_left hκC_ne)
  · have hscale :
        aeval ζ (M.rhoPoly + C (κ * γ) * X ^ K) =
          (κ : ℂ) * aeval ζ ((canonicalBrownMethod K L).rhoPoly + C γ * X ^ K) := by
      rw [hM_eq, rhoPoly_smul]
      simp only [map_add, smul_eq_C_mul, map_mul, aeval_C, Complex.coe_algebraMap, map_pow,
        aeval_X]
      ring
    have hz : aeval ζ (M.rhoPoly + C (κ * γ) * X ^ K) = 0 := by
      rw [hscale, hζ, mul_zero]
    exact hMpert (κ * γ) (mul_pos hκ_pos hγ) ζ hz

end MeneguetteA0Reduction

end PaperLib.MultiderivMultistep
