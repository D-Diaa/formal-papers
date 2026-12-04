module

public import PaperLib.Dynamics.LocalHolomorphicDynamics.BrjunoMultiplier.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Real.Irrational

/-!
# Explicit Diophantine and Cremer Multiplier Witnesses

This module constructs explicit unimodular witnesses separating the Diophantine–Brjuno–Cremer
small-divisor hierarchy over $\mathbb{C}$: the $(1, 1)$-Diophantine (hence
Brjuno) quadratic-irrational multiplier $\exp(2\pi\mathrm{i}\sqrt{2})$, and the super-exponentially
approximable Liouville–Cremer multipliers $\exp(2\pi\mathrm{i}\theta_d)$ for every degree
$d \ge 2$.

## Main declarations

- `Dynamics.sqrtTwoMultiplier`, `Dynamics.isDiophantineMultiplierWith_sqrtTwoMultiplier`,
  `Dynamics.isDiophantineMultiplier_sqrtTwoMultiplier`,
  `Dynamics.isBrjunoMultiplier_sqrtTwoMultiplier`: explicit $(1, 1)$-Diophantine and Brjuno
  multiplier $\exp(2\pi\mathrm{i}\sqrt{2})$.
- `Dynamics.cremerDenom`, `Dynamics.cremerAngle`, `Dynamics.cremerMultiplier`:
  super-exponentially growing denominator sequence $b_k$, Liouville–Cremer angle
  $\theta_d = \sum_{k=0}^\infty b_k^{-1}$, and unimodular multiplier
  $\exp(2\pi\mathrm{i}\theta_d)$.
- `Dynamics.summable_inv_cremerDenom`, `Dynamics.cremerMultiplier_pow_ne_one`,
  `Dynamics.isCremerMultiplier_cremerMultiplier`,
  `Dynamics.not_isBrjunoMultiplier_cremerMultiplier`,
  `Dynamics.not_isDiophantineMultiplier_cremerMultiplier`: proof that $\exp(2\pi\mathrm{i}\theta_d)$
  is a degree-$d$ Cremer multiplier and hence neither Brjuno nor Diophantine.
-/

@[expose] public section

namespace Dynamics

section SmallDivisorHierarchy

/-- Explicit quadratic-irrational multiplier $\lambda_* := \exp(2\pi\mathrm{i}\sqrt{2})$. -/
noncomputable def sqrtTwoMultiplier : ℂ :=
  Complex.exp (2 * Real.pi * Real.sqrt 2 * Complex.I)

/-- Definitional equality expanding `Dynamics.sqrtTwoMultiplier`. -/
lemma sqrtTwoMultiplier_def :
    sqrtTwoMultiplier = Complex.exp (2 * Real.pi * Real.sqrt 2 * Complex.I) := rfl

/-- `Dynamics.sqrtTwoMultiplier` lies on the complex unit circle. -/
@[simp, grind =] lemma norm_sqrtTwoMultiplier : ‖sqrtTwoMultiplier‖ = 1 := by
  rw [sqrtTwoMultiplier_def]
  exact mod_cast Complex.norm_exp_ofReal_mul_I (2 * Real.pi * Real.sqrt 2)

private lemma norm_exp_two_pi_mul_I_sub_one (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * x * Complex.I) - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  rw [show (2 : ℂ) * Real.pi * x * Complex.I = Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) by
      push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), show 2 * Real.pi * x / 2 = Real.pi * x by ring]

/-- $\exp(2\pi\mathrm{i}\sqrt{2})$ is $(1, 1)$-Diophantine, satisfying
$\lVert \exp(2\pi\mathrm{i}\sqrt{2})^n - 1 \rVert \ge n^{-1}$ for every $n \ge 1$. -/
theorem isDiophantineMultiplierWith_sqrtTwoMultiplier :
    IsDiophantineMultiplierWith sqrtTwoMultiplier 1 1 := by
  refine isDiophantineMultiplierWith_iff.mpr
    ⟨norm_sqrtTwoMultiplier, zero_lt_one, zero_lt_one, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set m : ℤ := ⌊(n : ℝ) * Real.sqrt 2 + 1 / 2⌋
  set t : ℝ := (n : ℝ) * Real.sqrt 2 - (m : ℝ)
  have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr
    ⟨by have := Int.floor_le ((n : ℝ) * Real.sqrt 2 + 1 / 2); dsimp only [t]; linarith,
     by have := Int.lt_floor_add_one ((n : ℝ) * Real.sqrt 2 + 1 / 2); dsimp only [t]; linarith⟩
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt_two : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt_gt_one : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by
    have : (1 : ℤ) ≤ m := Int.le_floor.mpr (by push_cast; nlinarith)
    exact_mod_cast (show (0 : ℤ) ≤ m by omega)
  have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast (Int.floor_le_iff.mpr (by push_cast; nlinarith) : m ≤ 2 * (n : ℤ))
  have hsum_pos : 0 < (n : ℝ) * Real.sqrt 2 + (m : ℝ) := by positivity
  have hsum_lt : (n : ℝ) * Real.sqrt 2 + (m : ℝ) < 4 * (n : ℝ) := by nlinarith
  have hdiff_ne : (2 * (n : ℤ) ^ 2 - m ^ 2 : ℤ) ≠ 0 := fun hzero ↦ by
    have hsub : ((2 * (n : ℤ) ^ 2 - m ^ 2 : ℤ) : ℝ) = 0 := by exact_mod_cast hzero
    push_cast at hsub
    have hsq : ((n : ℝ) * Real.sqrt 2) ^ 2 = (m : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
    have hfac : ((n : ℝ) * Real.sqrt 2 - (m : ℝ)) * ((n : ℝ) * Real.sqrt 2 + (m : ℝ)) = 0 := by
      linear_combination hsq
    have : (n : ℝ) * Real.sqrt 2 = (m : ℝ) := by rcases mul_eq_zero.mp hfac with h | h <;> linarith
    exact irrational_sqrt_two ⟨(m : ℚ) / (n : ℚ),
      (by push_cast; exact (eq_div_iff hn_pos.ne').mpr (by linarith) :
        Real.sqrt 2 = ((m : ℚ) / (n : ℚ) : ℚ)).symm⟩
  have hdiff_ge : (1 : ℝ) ≤ |(2 : ℝ) * (n : ℝ) ^ 2 - (m : ℝ) ^ 2| := by
    simpa [Int.cast_abs] using
      (by exact_mod_cast Int.one_le_abs hdiff_ne : (1 : ℝ) ≤ ((|2 * (n : ℤ) ^ 2 - m ^ 2| : ℤ) : ℝ))
  have htabs_ge : 1 / (4 * (n : ℝ)) ≤ |t| := by
    have hprod : |t| * ((n : ℝ) * Real.sqrt 2 + (m : ℝ)) =
        |(2 : ℝ) * (n : ℝ) ^ 2 - (m : ℝ) ^ 2| := by
      rw [← abs_of_pos hsum_pos, ← abs_mul]; congr 1
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      dsimp only [t]; linear_combination (n : ℝ) ^ 2 * hsq2
    rw [div_le_iff₀ (by positivity)]
    exact hdiff_ge.trans (hprod.symm.trans_le (mul_le_mul_of_nonneg_left hsum_lt.le (abs_nonneg t)))
  have hpow_eq : sqrtTwoMultiplier ^ n = Complex.exp (2 * Real.pi * t * Complex.I) := by
    rw [sqrtTwoMultiplier_def, ← Complex.exp_nat_mul,
      show (n : ℂ) * (2 * Real.pi * Real.sqrt 2 * Complex.I) =
        2 * Real.pi * (t : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) by
          simp only [t]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hnorm_eq : ‖sqrtTwoMultiplier ^ n - 1‖ = 2 * Real.sin (Real.pi * |t|) := by
    rw [hpow_eq, norm_exp_two_pi_mul_I_sub_one t]
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi * |t|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (abs_nonneg t))
        (by nlinarith [Real.pi_pos])
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at hsin_nonneg ⊢; rw [abs_of_nonneg hsin_nonneg]
    · rw [abs_of_nonpos ht0] at hsin_nonneg ⊢
      rw [show Real.pi * t = -(Real.pi * (-t)) by ring, Real.sin_neg, abs_neg,
        abs_of_nonneg hsin_nonneg]
  have hjordan : 2 * |t| ≤ Real.sin (Real.pi * |t|) := by
    have hj := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg t))
      (by nlinarith [Real.pi_pos])
    rwa [show 2 / Real.pi * (Real.pi * |t|) = 2 * |t| by field_simp [Real.pi_pos.ne']] at hj
  rw [one_mul, Real.rpow_neg_one, ← one_div, hnorm_eq]
  have : 4 * (1 / (4 * (n : ℝ))) = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
  linarith

/-- $\exp(2\pi\mathrm{i}\sqrt{2})$ is a Diophantine multiplier. -/
theorem isDiophantineMultiplier_sqrtTwoMultiplier :
    IsDiophantineMultiplier sqrtTwoMultiplier :=
  isDiophantineMultiplierWith_sqrtTwoMultiplier.isDiophantineMultiplier

/-- $\exp(2\pi\mathrm{i}\sqrt{2})$ is a Brjuno multiplier. -/
theorem isBrjunoMultiplier_sqrtTwoMultiplier :
    IsBrjunoMultiplier sqrtTwoMultiplier :=
  isDiophantineMultiplierWith_sqrtTwoMultiplier.isBrjunoMultiplier

/-- Super-exponentially growing denominator sequence $b_0 := 2$,
$b_{k + 1} := 2^{(k + 1) d^{b_k}}$ for constructing degree-$d$ Cremer multipliers. -/
def cremerDenom (d : ℕ) : ℕ → ℕ
  | 0 => 2
  | k + 1 => 2 ^ ((k + 1) * d ^ cremerDenom d k)

/-- Definitional equation unfolding `Dynamics.cremerDenom d`. -/
lemma cremerDenom_def (d : ℕ) :
    cremerDenom d = fun k ↦ match k with
      | 0 => 2
      | k + 1 => 2 ^ ((k + 1) * d ^ cremerDenom d k) := by ext (_ | k) <;> rfl

/-- Base value `cremerDenom d 0 = 2`. -/
@[simp, grind =] lemma cremerDenom_zero (d : ℕ) : cremerDenom d 0 = 2 := rfl

/-- Recursive step `cremerDenom d (k + 1) = 2 ^ ((k + 1) * d ^ cremerDenom d k)`. -/
@[simp, grind =] lemma cremerDenom_succ (d k : ℕ) :
    cremerDenom d (k + 1) = 2 ^ ((k + 1) * d ^ cremerDenom d k) := rfl

private def cremerExp (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 1) * d ^ cremerDenom d k

private lemma cremerDenom_eq_two_pow (d k : ℕ) : cremerDenom d k = 2 ^ cremerExp d k := by
  cases k <;> rfl

private lemma cremerExp_strictMono {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    cremerExp d k + 1 ≤ cremerExp d (k + 1) := by
  have : cremerExp d k + 1 ≤ cremerDenom d k :=
    cremerDenom_eq_two_pow d k ▸ Nat.lt_two_pow_self (n := cremerExp d k)
  have : cremerDenom d k + 1 ≤ d ^ cremerDenom d k :=
    Nat.le_trans (Nat.lt_two_pow_self (n := cremerDenom d k)) (Nat.pow_le_pow_left hd _)
  have : d ^ cremerDenom d k ≤ (k + 1) * d ^ cremerDenom d k :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  change cremerExp d k + 1 ≤ (k + 1) * d ^ cremerDenom d k; omega

private lemma cremerExp_add_le {d : ℕ} (hd : 2 ≤ d) (j r : ℕ) :
    cremerExp d j + r ≤ cremerExp d (j + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have := cremerExp_strictMono hd (j + r)
    rw [show j + (r + 1) = j + r + 1 by omega]; omega

private lemma cremerExp_ge_succ {d : ℕ} (hd : 2 ≤ d) (k : ℕ) : k + 1 ≤ cremerExp d k := by
  simpa [cremerExp, add_comm] using cremerExp_add_le hd 0 k

/-- Every denominator `Dynamics.cremerDenom` ($d \ge 2$) is at least $2$. -/
theorem two_le_cremerDenom {d : ℕ} (hd : 2 ≤ d) (k : ℕ) : 2 ≤ cremerDenom d k := by
  rw [cremerDenom_eq_two_pow, ← pow_one 2]
  exact Nat.pow_le_pow_right (by decide) (by have := cremerExp_ge_succ hd k; omega)

/-- Every denominator `Dynamics.cremerDenom` ($d \ge 2$) is strictly positive. -/
theorem cremerDenom_pos {d : ℕ} (hd : 2 ≤ d) (k : ℕ) : 0 < cremerDenom d k :=
  lt_of_lt_of_le (by decide) (two_le_cremerDenom hd k)

/-- Doubling growth $2 b_k \le b_{k + 1}$ of `Dynamics.cremerDenom` for $d \ge 2$. -/
theorem two_mul_cremerDenom_le_succ {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    2 * cremerDenom d k ≤ cremerDenom d (k + 1) := by
  rw [cremerDenom_eq_two_pow d k, cremerDenom_eq_two_pow d (k + 1), mul_comm 2, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (cremerExp_strictMono hd k)

/-- Divisibility $b_j \mid b_k$ ($j \le k$) for `Dynamics.cremerDenom` when $d \ge 2$. -/
theorem cremerDenom_dvd_of_le {d : ℕ} (hd : 2 ≤ d) {j k : ℕ} (hjk : j ≤ k) :
    cremerDenom d j ∣ cremerDenom d k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [cremerDenom_eq_two_pow d j, cremerDenom_eq_two_pow d (j + r)]
  exact Nat.pow_dvd_pow 2 (by have := cremerExp_add_le hd j r; omega)

private lemma two_pow_mul_cremerDenom_le {d : ℕ} (hd : 2 ≤ d) (n j : ℕ) :
    2 ^ j * cremerDenom d n ≤ cremerDenom d (n + j) := by
  rw [cremerDenom_eq_two_pow d n, cremerDenom_eq_two_pow d (n + j), ← pow_add, add_comm j]
  exact Nat.pow_le_pow_right (by decide) (cremerExp_add_le hd n j)

/-- Liouville–Cremer angle $\theta_d := \sum_{k=0}^\infty b_k^{-1} \in \mathbb{R}$. -/
noncomputable def cremerAngle (d : ℕ) : ℝ := ∑' k : ℕ, (cremerDenom d k : ℝ)⁻¹

/-- Definitional equality expanding `Dynamics.cremerAngle d`. -/
lemma cremerAngle_def (d : ℕ) : cremerAngle d = ∑' k : ℕ, (cremerDenom d k : ℝ)⁻¹ := rfl

/-- Summability of the reciprocal denominator series for `Dynamics.cremerAngle` ($d \ge 2$). -/
theorem summable_inv_cremerDenom {d : ℕ} (hd : 2 ≤ d) :
    Summable fun k : ℕ ↦ (cremerDenom d k : ℝ)⁻¹ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp_injective (add_left_injective 1))
  have hnat : 2 ^ (k + 1) ≤ cremerDenom d k :=
    cremerDenom_eq_two_pow d k ▸ Nat.pow_le_pow_right (by decide) (cremerExp_ge_succ hd k)
  rw [Function.comp_apply, one_div, inv_pow]
  exact inv_anti₀ (by positivity) (by exact_mod_cast hnat)

/-- Explicit unimodular Cremer multiplier $\lambda_d := \exp(2\pi\mathrm{i}\theta_d)$. -/
noncomputable def cremerMultiplier (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * cremerAngle d * Complex.I)

/-- Definitional equality expanding `Dynamics.cremerMultiplier d`. -/
lemma cremerMultiplier_def (d : ℕ) :
    cremerMultiplier d = Complex.exp (2 * Real.pi * cremerAngle d * Complex.I) := rfl

/-- `Dynamics.cremerMultiplier d` lies on the complex unit circle. -/
@[simp, grind =] lemma norm_cremerMultiplier (d : ℕ) : ‖cremerMultiplier d‖ = 1 := by
  rw [cremerMultiplier_def]
  exact mod_cast Complex.norm_exp_ofReal_mul_I (2 * Real.pi * cremerAngle d)

private lemma norm_exp_two_pi_mul_I_le (x : ℝ) (hx : 0 ≤ x) :
    ‖Complex.exp (2 * Real.pi * x * Complex.I) - 1‖ ≤ 2 * Real.pi * x := by
  rw [norm_exp_two_pi_mul_I_sub_one x]
  have hsin := Real.abs_sin_le_abs (x := Real.pi * x)
  rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hx)] at hsin; linarith

private lemma cremer_tail_bounds {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ∃ A : ℤ, ∃ r : ℝ, (cremerDenom d n : ℝ) * cremerAngle d = (A : ℝ) + r ∧ 0 < r ∧
      r ≤ 2 * (cremerDenom d n : ℝ) / (cremerDenom d (n + 1) : ℝ) := by
  have hsum := summable_inv_cremerDenom hd
  set A_nat : ℕ := ∑ k ∈ Finset.range (n + 1), cremerDenom d n / cremerDenom d k
  set tail_fn : ℕ → ℝ := fun j ↦ (cremerDenom d n : ℝ) * (cremerDenom d (n + 1 + j) : ℝ)⁻¹
  have htail_sum : Summable tail_fn :=
    (((summable_nat_add_iff (n + 1)).mpr hsum).mul_left (cremerDenom d n : ℝ)).congr
      fun j ↦ by simp [tail_fn, add_comm (n + 1) j]
  refine ⟨(A_nat : ℤ), ∑' j : ℕ, tail_fn j, ?_, ?_, ?_⟩
  · rw [cremerAngle_def, ← tsum_mul_left,
      ← Summable.sum_add_tsum_nat_add (n + 1) (hsum.mul_left (cremerDenom d n : ℝ))]
    congr 1
    · rw [Int.cast_natCast, Nat.cast_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hdvd := cremerDenom_dvd_of_le hd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      have hk_pos : (0 : ℝ) < (cremerDenom d k : ℝ) := by exact_mod_cast cremerDenom_pos hd k
      rw [Nat.cast_div hdvd hk_pos.ne', div_eq_mul_inv]
    · exact tsum_congr fun j ↦ by simp [tail_fn, add_comm j (n + 1)]
  · have h0_pos : 0 < tail_fn 0 := by
      simp only [tail_fn, add_zero]
      have : (0 : ℝ) < (cremerDenom d n : ℝ) := by exact_mod_cast cremerDenom_pos hd n
      have : (0 : ℝ) < (cremerDenom d (n + 1) : ℝ) := by exact_mod_cast cremerDenom_pos hd (n + 1)
      positivity
    exact lt_of_lt_of_le h0_pos (htail_sum.le_tsum 0 fun _ _ ↦ by simp only [tail_fn]; positivity)
  · have hgeom_sum : Summable fun j : ℕ ↦
        ((cremerDenom d n : ℝ) / (cremerDenom d (n + 1) : ℝ)) * (1 / 2 : ℝ) ^ j :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    rw [show 2 * (cremerDenom d n : ℝ) / (cremerDenom d (n + 1) : ℝ) = ∑' j : ℕ,
        ((cremerDenom d n : ℝ) / (cremerDenom d (n + 1) : ℝ)) * (1 / 2 : ℝ) ^ j by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; ring]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) htail_sum hgeom_sum
    simp only [tail_fn]
    have hle_real : (2 : ℝ) ^ j * (cremerDenom d (n + 1) : ℝ) ≤
        (cremerDenom d (n + 1 + j) : ℝ) := by exact_mod_cast two_pow_mul_cremerDenom_le hd (n + 1) j
    have hn1_pos : (0 : ℝ) < (cremerDenom d (n + 1) : ℝ) := by
      exact_mod_cast cremerDenom_pos hd (n + 1)
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hle_real) (by positivity)).trans_eq
      (by rw [mul_inv, one_div, inv_pow, div_eq_mul_inv]; ring)

private lemma nat_add_four_le_two_pow {b : ℕ} (hb : 4 ≤ b) : b + 4 ≤ 2 ^ b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hb
  induction k with
  | zero => decide
  | succ k ih =>
    have := ih (by omega : 4 ≤ k + 4)
    rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]; omega

private lemma four_pi_mul_cremerDenom_lt {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    4 * Real.pi * (cremerDenom d n : ℝ) < (2 : ℝ) ^ (d ^ cremerDenom d n) := by
  have hb_ge4 : 4 ≤ cremerDenom d n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hd2 : 4 ≤ d ^ cremerDenom d m :=
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (two_le_cremerDenom hd m)).trans
        (Nat.pow_le_pow_left hd _)
    rw [cremerDenom_succ]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      (by nlinarith : 2 ≤ (m + 1) * d ^ cremerDenom d m)
  set b := cremerDenom d n
  have hb_le_pow : (b : ℝ) ≤ (2 : ℝ) ^ b := by
    exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
  have hpi : 4 * Real.pi < (2 : ℝ) ^ 4 := by norm_num; linarith [Real.pi_lt_four]
  have hdb : b + 4 ≤ d ^ b := (nat_add_four_le_two_pow hb_ge4).trans (Nat.pow_le_pow_left hd b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  exact (mul_lt_mul_of_pos_right hpi hb_pos).trans_le
    ((mul_le_mul_of_nonneg_left hb_le_pow (by positivity)).trans
      (by rw [← pow_add, add_comm]; exact pow_le_pow_right₀ (by norm_num) hdb))

private lemma norm_cremerMultiplier_pow_lt {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    ‖cremerMultiplier d ^ cremerDenom d n - 1‖ <
      ((1 / 2 : ℝ) ^ n) ^ (d ^ cremerDenom d n) := by
  rcases cremer_tail_bounds hd n with ⟨A, r, hdecomp, hr_pos, hr_le⟩
  set b := cremerDenom d n
  have hcast := congr_arg Complex.ofReal hdecomp; push_cast at hcast
  rw [cremerMultiplier_def, ← Complex.exp_nat_mul,
    show (b : ℂ) * (2 * Real.pi * cremerAngle d * Complex.I) =
      2 * Real.pi * (r : ℂ) * Complex.I + (A : ℂ) * (2 * Real.pi * Complex.I) by
        linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hcast,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h1 := norm_exp_two_pi_mul_I_le r hr_pos.le
  have h2 : 2 * Real.pi * r ≤ 4 * Real.pi * (b : ℝ) / (cremerDenom d (n + 1) : ℝ) :=
    (mul_le_mul_of_nonneg_left hr_le (by positivity)).trans_eq (by ring)
  have hbn1 : (cremerDenom d (n + 1) : ℝ) = (2 : ℝ) ^ (d ^ b) * (2 : ℝ) ^ (n * d ^ b) := by
    rw [cremerDenom_succ, Nat.cast_pow, Nat.cast_ofNat,
      show (n + 1) * d ^ b = d ^ b + n * d ^ b by ring, pow_add]
  have hdenom_pos : (0 : ℝ) < (cremerDenom d (n + 1) : ℝ) := by
    exact_mod_cast cremerDenom_pos hd (n + 1)
  have h3 : 4 * Real.pi * (b : ℝ) / (cremerDenom d (n + 1) : ℝ) < ((1 / 2 : ℝ) ^ n) ^ (d ^ b) := by
    rw [div_lt_iff₀ hdenom_pos, hbn1, one_div, inv_pow, inv_pow, ← pow_mul]
    have hne : (2 : ℝ) ^ (n * d ^ b) ≠ 0 := by positivity
    rw [show ((2 : ℝ) ^ (n * d ^ b))⁻¹ * ((2 : ℝ) ^ (d ^ b) * (2 : ℝ) ^ (n * d ^ b)) =
      (2 : ℝ) ^ (d ^ b) by field_simp [hne]]
    exact four_pi_mul_cremerDenom_lt hd hn
  linarith

/-- For $d \ge 2$, `Dynamics.cremerMultiplier` is not a root of unity. -/
theorem cremerMultiplier_pow_ne_one {d : ℕ} (hd : 2 ≤ d) {q : ℕ} (hq : 1 ≤ q) :
    cremerMultiplier d ^ q ≠ 1 := by
  intro heq
  rw [cremerMultiplier_def, ← Complex.exp_nat_mul] at heq
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp heq
  have hne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have hθ : (q : ℝ) * cremerAngle d = (m : ℝ) := by
    apply Complex.ofReal_injective
    have hI : ((q : ℂ) * (2 * Real.pi * cremerAngle d * Complex.I)) / (2 * Real.pi * Complex.I) =
        (m : ℂ) * (2 * Real.pi * Complex.I) / (2 * Real.pi * Complex.I) := by rw [hm]
    rwa [show ((q : ℂ) * (2 * Real.pi * cremerAngle d * Complex.I)) / (2 * Real.pi * Complex.I) =
          (((q : ℝ) * cremerAngle d : ℝ) : ℂ) by push_cast; field_simp [hne],
      show (m : ℂ) * (2 * Real.pi * Complex.I) / (2 * Real.pi * Complex.I) = ((m : ℝ) : ℂ) by
        push_cast; field_simp [hne]] at hI
  set n : ℕ := q + 1
  rcases cremer_tail_bounds hd n with ⟨A, r, hdecomp, hr_pos, hr_le⟩
  have hr_eq : r = (cremerDenom d n : ℝ) * cremerAngle d - (A : ℝ) := by linarith
  set z : ℤ := m * (cremerDenom d n : ℤ) - (q : ℤ) * A
  have hqr_int : (q : ℝ) * r = (z : ℝ) := by
    simp only [z]; push_cast; rw [hr_eq]
    calc (q : ℝ) * ((cremerDenom d n : ℝ) * cremerAngle d - (A : ℝ))
      _ = (cremerDenom d n : ℝ) * ((q : ℝ) * cremerAngle d) - (q : ℝ) * (A : ℝ) := by ring
      _ = (m : ℝ) * (cremerDenom d n : ℝ) - (q : ℝ) * (A : ℝ) := by rw [hθ]; ring
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqr_pos : 0 < (q : ℝ) * r := by positivity
  have hqr_lt_one : (q : ℝ) * r < 1 := by
    set b := cremerDenom d n
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast cremerDenom_pos hd n
    have h2b_lt : 2 * (b : ℝ) < (2 : ℝ) ^ (d ^ b) := by
      linarith [four_pi_mul_cremerDenom_lt hd (by omega : 1 ≤ n),
        show 2 * (b : ℝ) < 4 * Real.pi * (b : ℝ) by nlinarith [Real.pi_gt_three]]
    have hq_lt_nat : q < 2 ^ (n * d ^ b) :=
      (by omega : q ≤ n).trans_lt (Nat.lt_two_pow_self.trans_le
        (Nat.pow_le_pow_right (by decide)
          (Nat.le_mul_of_pos_right n (Nat.one_le_pow b d (by omega)))))
    have hbn1 : (cremerDenom d (n + 1) : ℝ) = (2 : ℝ) ^ (d ^ b) * (2 : ℝ) ^ (n * d ^ b) := by
      rw [cremerDenom_succ, Nat.cast_pow, Nat.cast_ofNat,
        show (n + 1) * d ^ b = d ^ b + n * d ^ b by ring, pow_add]
    have hdenom_pos : (0 : ℝ) < (cremerDenom d (n + 1) : ℝ) := by
      exact_mod_cast cremerDenom_pos hd (n + 1)
    calc (q : ℝ) * r
      _ ≤ ((q : ℝ) * (2 * (b : ℝ))) / (cremerDenom d (n + 1) : ℝ) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hr_le hq_pos.le
      _ < 1 := by
        rw [div_lt_one hdenom_pos, hbn1, mul_comm ((2 : ℝ) ^ (d ^ b))]
        exact mul_lt_mul'' (by exact_mod_cast hq_lt_nat) h2b_lt (by positivity) (by positivity)
  have hz_pos : (0 : ℤ) < z := by exact_mod_cast (by linarith : (0 : ℝ) < (z : ℝ))
  have hz_lt : z < 1 := by exact_mod_cast (by linarith : (z : ℝ) < (1 : ℝ))
  omega

/-- For every integer $d \ge 2$, $\lambda_d := \exp(2\pi\mathrm{i}\theta_d)$ is a degree-$d$ Cremer
multiplier. -/
theorem isCremerMultiplier_cremerMultiplier {d : ℕ} (hd : 2 ≤ d) :
    IsCremerMultiplier d (cremerMultiplier d) := by
  refine isCremerMultiplier_iff.mpr
    ⟨hd, norm_cremerMultiplier d, fun q hq ↦ cremerMultiplier_pow_ne_one hd hq, fun ε hε ↦ ?_⟩
  rcases le_or_gt ε 1 with hε1 | hε1
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)) ε hε
    have hhalf_lt : (1 / 2 : ℝ) ^ (N + 1) < ε := by
      simpa [Real.dist_eq, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (N + 1))]
        using hN (N + 1) (by omega)
    set q : ℕ := cremerDenom d (N + 1)
    have hdq_pos : 0 < d ^ q := by positivity
    refine ⟨q, by have := two_le_cremerDenom hd (N + 1); omega, ?_⟩
    calc ‖cremerMultiplier d ^ q - 1‖
      _ < ((1 / 2 : ℝ) ^ (N + 1)) ^ (d ^ q) := norm_cremerMultiplier_pow_lt hd (by omega)
      _ < ε ^ (d ^ q) := pow_lt_pow_left₀ hhalf_lt (by positivity) hdq_pos.ne'
      _ ≤ ε ^ (d ^ q - 1) := pow_le_pow_of_le_one hε.le hε1 (Nat.sub_le (d ^ q) 1)
  · set q : ℕ := cremerDenom d 1
    refine ⟨q, by have := two_le_cremerDenom hd 1; omega, ?_⟩
    exact (norm_cremerMultiplier_pow_lt hd le_rfl).trans_le
      ((pow_le_one₀ (by positivity) (by norm_num)).trans (one_le_pow₀ hε1.le))

/-- For every integer $d \ge 2$, `Dynamics.cremerMultiplier` is not a Brjuno multiplier. -/
theorem not_isBrjunoMultiplier_cremerMultiplier {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsBrjunoMultiplier (cremerMultiplier d) :=
  fun hb ↦ hb.not_isCremerMultiplier (isCremerMultiplier_cremerMultiplier hd)

/-- For every integer $d \ge 2$, `Dynamics.cremerMultiplier` is not a Diophantine multiplier. -/
theorem not_isDiophantineMultiplier_cremerMultiplier {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsDiophantineMultiplier (cremerMultiplier d) :=
  fun hdio ↦ hdio.not_isCremerMultiplier (isCremerMultiplier_cremerMultiplier hd)

/-- For every integer $d \ge 2$ and all $C, \tau \in \mathbb{R}$, `Dynamics.cremerMultiplier d` is
not $(C, \tau)$-Diophantine. -/
theorem not_isDiophantineMultiplierWith_cremerMultiplier {d : ℕ} (hd : 2 ≤ d) (C τ : ℝ) :
    ¬ IsDiophantineMultiplierWith (cremerMultiplier d) C τ :=
  fun h ↦ not_isDiophantineMultiplier_cremerMultiplier hd h.isDiophantineMultiplier

end SmallDivisorHierarchy

end Dynamics
