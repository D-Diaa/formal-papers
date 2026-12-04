module

public import PaperLib.Combinatorics.Krawtchouk.Krasikov

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Uniform Exponential Decay of Binary Krawtchouk Polynomials

This module establishes the uniform exponential decay estimate of Harrow, Kolla, and Schulman
(2014, Lemma 2.2) for normalized binary Krawtchouk polynomials `Krawtchouk.realEval`:

1. **HKS decay constant (`Krawtchouk.hksConst`)**: `c_HKS = -2 * Real.log (93 / 100) ∈ (0, 1)` with
   `Real.exp (-hksConst) = 8649 / 10000`.
2. **Region A (`15 * x ≤ 2 * n`)**: paired root-product representation
   `Krawtchouk.realEval_sq_eq_prod_paired` together with Krasikov's interval bound
   `Krawtchouk.abs_sub_two_mul_strictMonoRoots_le`.
3. **Region B (`2 ≤ x ≤ k`, `2 * k ≤ n`, `2 * n < 15 * x`)**: discrete $L^2$ orthogonality bound
   `w * C(n, x) * realEval n k x ^ 2 ≤ 2 ^ n / C(n, k)` (`w = 2` if `2 * x < n`, `1` if
   `2 * x = n`), direct verification for `(14, 2)` and `(22, 3)`, `fastChoose` verification for
   `4 ≤ n ≤ 61`, and Stirling + binary-entropy concavity asymptotics for `62 ≤ n`.
4. **Main theorem, reflection corollary, and witnesses**:
   `Krawtchouk.abs_realEval_le_exp_neg_hks` (`2 * k ≤ n`, `2 * x ≤ n`),
   `Krawtchouk.abs_realEval_le_exp_neg_hks_right` (`2 * k ≤ n`, `n < 2 * x ≤ 2 * n`), and
   concrete positive and sharpness witnesses.

## Main declarations

- `Krawtchouk.hksConst`, `Krawtchouk.hksConst_def`, `Krawtchouk.hksConst_pos`,
  `Krawtchouk.hksConst_lt_one`, `Krawtchouk.exp_neg_hksConst`
- `Krawtchouk.abs_realEval_le_exp_neg_hks`, `Krawtchouk.abs_realEval_le_exp_neg_hks_right`
- `Krawtchouk.exists_hks_positive_witness`, `Krawtchouk.exists_hks_sharpness_witness`
-/

@[expose] public section

namespace Krawtchouk

open Finset Nat

/-! ### Part 1: HKS Decay Constant -/

section HKSConstant

/-- The Harrow--Kolla--Schulman exponential decay constant `-2 * Real.log (93 / 100)`. -/
noncomputable def hksConst : ℝ :=
  -2 * Real.log (93 / 100)

/-- Definitional expansion of `Krawtchouk.hksConst`. -/
theorem hksConst_def : hksConst = -2 * Real.log (93 / 100) := rfl

/-- `hksConst` is strictly positive. -/
theorem hksConst_pos : 0 < hksConst := by
  rw [hksConst_def]
  have hlog : Real.log (93 / 100 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

/-- Exact value `Real.exp (-hksConst) = 8649 / 10000`. -/
@[simp, grind =]
theorem exp_neg_hksConst : Real.exp (-hksConst) = (8649 : ℝ) / 10000 := by
  rw [hksConst_def, show -(-2 * Real.log (93 / 100)) = ((2 : ℕ) : ℝ) * Real.log (93 / 100) by
    norm_num, ← Real.log_pow, Real.exp_log (by norm_num)]
  norm_num

/-- `hksConst` is strictly less than `1`. -/
theorem hksConst_lt_one : hksConst < 1 := by
  have hexp : Real.exp (-1 : ℝ) < Real.exp (-hksConst) := by
    rw [exp_neg_hksConst]
    exact Real.exp_neg_one_lt_half.trans (by norm_num)
  linarith [Real.exp_lt_exp.mp hexp]

end HKSConstant

/-! ### Part 2: Region A (`15 * x ≤ 2 * n`) via Paired Root Product and Krasikov -/

section RegionA

private lemma realEval_sq_x_one {n k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * k ≤ n) :
    realEval n k (1 : ℝ) ^ 2 ≤ Real.exp (-2 * hksConst * (k : ℝ) * (1 : ℝ) / (n : ℝ)) := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  conv_lhs =>
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, realEval_symm (by omega) (by omega),
      realEval_one hn (k : ℝ)]
  have hnn : 0 ≤ 1 - 2 * (k : ℝ) / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn_pos]
    exact_mod_cast hk
  have h1 : 1 - 2 * (k : ℝ) / (n : ℝ) ≤ Real.exp (-2 * (k : ℝ) / (n : ℝ)) := by
    rw [show (1 : ℝ) - 2 * (k : ℝ) / (n : ℝ) = -2 * (k : ℝ) / (n : ℝ) + 1 by ring]
    exact Real.add_one_le_exp (-2 * (k : ℝ) / (n : ℝ))
  have hsq : (1 - 2 * (k : ℝ) / (n : ℝ)) ^ 2 ≤ Real.exp (-2 * (k : ℝ) / (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hnn h1 2
  have hexp2 : Real.exp (-2 * (k : ℝ) / (n : ℝ)) ^ 2 = Real.exp (-4 * (k : ℝ) / (n : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hcmp : -4 * (k : ℝ) / (n : ℝ) ≤ -2 * hksConst * (k : ℝ) * (1 : ℝ) / (n : ℝ) := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hlt := hksConst_lt_one
    rw [div_le_div_iff_of_pos_right hn_pos]
    nlinarith
  exact hsq.trans (hexp2 ▸ Real.exp_le_exp.mpr hcmp)

private lemma realEval_sq_regionA_factor {n k x : ℕ} (hx1 : 1 ≤ x) (hk : 2 * k ≤ n)
    (h15 : 15 * x ≤ 2 * n) (i : Fin x) :
    let r : ℝ := strictMonoRoots n x (by omega) i
    |1 - (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (r * ((n : ℝ) - r))| ≤
      Real.exp (-2 * hksConst * (k : ℝ) / (n : ℝ)) := by
  intro r
  have hxle : x ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_mem := strictMonoRoots_mem_Ioo hxle i
  set u : ℝ := r * ((n : ℝ) - r)
  have hu_pos : 0 < u := mul_pos hr_mem.1 (sub_pos.mpr hr_mem.2)
  have h4u_id : 4 * u = (n : ℝ) ^ 2 - ((n : ℝ) - 2 * r) ^ 2 := by dsimp [u]; ring
  have h4u_le : 4 * u ≤ (n : ℝ) ^ 2 := by linarith [sq_nonneg ((n : ℝ) - 2 * r)]
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hnk_nn : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := sub_nonneg.mpr (by exact_mod_cast (by omega : k ≤ n))
  have hkn_prod_nn : 0 ≤ (k : ℝ) * ((n : ℝ) - (k : ℝ)) := mul_nonneg hk_nn hnk_nn
  have h2kn_le : 2 * (k : ℝ) / (n : ℝ) ≤ (k : ℝ) * ((n : ℝ) - (k : ℝ)) / u := by
    have h4kn_ge : 2 * (k : ℝ) * (n : ℝ) ≤ 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
      have hk_r : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      nlinarith
    have hstep1 : 2 * (k : ℝ) / (n : ℝ) ≤ 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hn_pos (sq_pos_of_pos hn_pos)]
      nlinarith
    have hstep2 : 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) ^ 2 ≤
        (k : ℝ) * ((n : ℝ) - (k : ℝ)) / u := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hu_pos]
      nlinarith
    exact hstep1.trans hstep2
  have hupper : 1 - (k : ℝ) * ((n : ℝ) - (k : ℝ)) / u ≤
      Real.exp (-2 * hksConst * (k : ℝ) / (n : ℝ)) := by
    have h1 : 1 - (k : ℝ) * ((n : ℝ) - (k : ℝ)) / u ≤ 1 - 2 * (k : ℝ) / (n : ℝ) := by linarith
    have h2 : 1 - 2 * (k : ℝ) / (n : ℝ) ≤ Real.exp (-2 * (k : ℝ) / (n : ℝ)) := by
      rw [show (1 : ℝ) - 2 * (k : ℝ) / (n : ℝ) = -2 * (k : ℝ) / (n : ℝ) + 1 by ring]
      exact Real.add_one_le_exp (-2 * (k : ℝ) / (n : ℝ))
    have h3 : -2 * (k : ℝ) / (n : ℝ) ≤ -2 * hksConst * (k : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff_of_pos_right hn_pos]
      nlinarith [hksConst_lt_one]
    exact h1.trans (h2.trans (Real.exp_le_exp.mpr h3))
  have hkras := abs_sub_two_mul_strictMonoRoots_le hx1 (by omega : 2 * x ≤ n) i
  have hkras_sq : ((n : ℝ) - 2 * r) ^ 2 ≤ 4 * (x : ℝ) * ((n : ℝ) - (x : ℝ)) := by
    have hsq : |(n : ℝ) - 2 * r| ^ 2 ≤ (2 * Real.sqrt ((x : ℝ) * ((n : ℝ) - (x : ℝ)))) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hkras 2
    rw [sq_abs, mul_pow, Real.sq_sqrt] at hsq
    · linarith
    · exact mul_nonneg (Nat.cast_nonneg x) (sub_nonneg.mpr (by exact_mod_cast hxle))
  have h4u_ge : (121 : ℝ) / 225 * (n : ℝ) ^ 2 ≤ 4 * u := by
    have hnx : (11 : ℝ) / 15 * (n : ℝ) ≤ (n : ℝ) - 2 * (x : ℝ) := by
      have h15r : 15 * (x : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h15
      linarith
    have hnx_sq : ((11 : ℝ) / 15 * (n : ℝ)) ^ 2 ≤ ((n : ℝ) - 2 * (x : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnx 2
    have hdiff : ((n : ℝ) - 2 * (x : ℝ)) ^ 2 = (n : ℝ) ^ 2 - 4 * (x : ℝ) * ((n : ℝ) - (x : ℝ)) := by
      ring
    linarith
  have hdiv_le : (k : ℝ) * ((n : ℝ) - (k : ℝ)) / u ≤ 225 / 121 := by
    have h4kn_le : 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) ≤ (n : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((n : ℝ) - 2 * (k : ℝ))]
    rw [div_le_iff₀ hu_pos]
    have h1 : 4 * ((k : ℝ) * ((n : ℝ) - (k : ℝ))) ≤ 4 * (225 / 121 * u) := by
      calc 4 * ((k : ℝ) * ((n : ℝ) - (k : ℝ))) ≤ (n : ℝ) ^ 2 := by linarith
        _ = 225 / 121 * ((121 : ℝ) / 225 * (n : ℝ) ^ 2) := by ring
        _ ≤ 225 / 121 * (4 * u) := by gcongr
        _ = 4 * (225 / 121 * u) := by ring
    linarith
  have hlower : -Real.exp (-2 * hksConst * (k : ℝ) / (n : ℝ)) ≤
      1 - (k : ℝ) * ((n : ℝ) - (k : ℝ)) / u := by
    have h1 : (k : ℝ) * ((n : ℝ) - (k : ℝ)) / u - 1 ≤ Real.exp (-hksConst) := by
      rw [exp_neg_hksConst]
      linarith
    have h2 : Real.exp (-hksConst) ≤ Real.exp (-2 * hksConst * (k : ℝ) / (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have h2kn : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      have hdiv : 2 * (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr h2kn
      have hmul := mul_le_mul_of_nonneg_left hdiv hksConst_pos.le
      rw [show hksConst * (2 * (k : ℝ) / (n : ℝ)) = 2 * hksConst * (k : ℝ) / (n : ℝ) by ring,
        mul_one] at hmul
      rw [show -2 * hksConst * (k : ℝ) / (n : ℝ) = -(2 * hksConst * (k : ℝ) / (n : ℝ)) by ring]
      linarith
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

private lemma realEval_sq_regionA {n k x : ℕ} (hx1 : 1 ≤ x) (hxk : x ≤ k) (hk : 2 * k ≤ n)
    (h15 : 15 * x ≤ 2 * n) :
    realEval n k (x : ℝ) ^ 2 ≤ Real.exp (-2 * hksConst * (k : ℝ) * (x : ℝ) / (n : ℝ)) := by
  have hxle : x ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [realEval_symm (by omega) hxle, realEval_sq_eq_prod_paired hxle (k : ℝ)]
  have hprod_nn : 0 ≤ ∏ i : Fin x,
      (1 - (k : ℝ) * ((n : ℝ) - (k : ℝ)) /
        (strictMonoRoots n x hxle i * ((n : ℝ) - strictMonoRoots n x hxle i))) := by
    rw [← realEval_sq_eq_prod_paired hxle (k : ℝ)]
    exact sq_nonneg _
  rw [← abs_of_nonneg hprod_nn, Finset.abs_prod]
  have hexp_prod : Real.exp (-2 * hksConst * (k : ℝ) * (x : ℝ) / (n : ℝ)) =
      ∏ _i : Fin x, Real.exp (-2 * hksConst * (k : ℝ) / (n : ℝ)) := by
    rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul]
    congr 1; ring
  rw [hexp_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
    (fun i _ ↦ realEval_sq_regionA_factor hx1 hk h15 i)

end RegionA

/-! ### Part 3: Region B (`2 ≤ x ≤ k`, `2 * k ≤ n`, `2 * n < 15 * x`) -/

section RegionB

private lemma realEval_sq_le_two_pow_div_choose {n k x : ℕ} (hk : k ≤ n) (hx : x ≤ n) :
    ((if 2 * x < n then (2 : ℝ) else 1) * (n.choose x : ℝ)) * realEval n k (x : ℝ) ^ 2 ≤
      (2 : ℝ) ^ n / (n.choose k : ℝ) := by
  have horth := sum_choose_mul_realEval hk hk
  simp only [↓reduceIte] at horth
  have hsum : ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * realEval n k (j : ℝ) ^ 2 = (2 : ℝ) ^ n / (n.choose k : ℝ) := by
    rw [← horth]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hnn : ∀ j ∈ Finset.range (n + 1),
      0 ≤ (n.choose j : ℝ) * realEval n k (j : ℝ) ^ 2 := fun j _ ↦
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  rw [← hsum]
  split_ifs with hlt
  · have hsub : {x, n - x} ⊆ Finset.range (n + 1) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ hnn j hj
    have hne : x ≠ n - x := by omega
    rw [Finset.sum_pair hne] at hle
    have hsymm_term : (n.choose (n - x) : ℝ) * realEval n k ((n - x : ℕ) : ℝ) ^ 2 =
        (n.choose x : ℝ) * realEval n k (x : ℝ) ^ 2 := by
      rw [Nat.choose_symm hx, Nat.cast_sub hx, realEval_sub, mul_pow,
        show ((-1 : ℝ) ^ k) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, one_mul]
    linarith
  · simpa [one_mul] using Finset.single_le_sum hnn (Finset.mem_range.mpr (Nat.lt_succ_of_le hx))

private lemma choose_le_choose_of_two_mul_le {n x k : ℕ} (hxk : x ≤ k) (hk : 2 * k ≤ n) :
    n.choose x ≤ n.choose k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxk
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    have h1 : n.choose x ≤ n.choose (x + d) := ih (by omega) (by omega)
    have h2 : n.choose (x + d) ≤ n.choose (x + d + 1) := by
      have hsucc := Nat.choose_succ_right_eq n (x + d)
      have hle : (x + d + 1) * n.choose (x + d) ≤ (x + d + 1) * n.choose (x + d + 1) := by
        rw [mul_comm (x + d + 1) (n.choose (x + d + 1)), hsucc, mul_comm (n.choose (x + d)) _]
        exact Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos _)
    simpa [Nat.add_assoc] using h1.trans h2

private def fastChoose (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n - k).factorial) else 0

private lemma fastChoose_eq_choose {n k : ℕ} (hk : k ≤ n) : fastChoose n k = n.choose k := by
  simp [fastChoose, hk, Nat.choose_eq_factorial_div_factorial hk]

private lemma regionB_finite_chunk1 :
    ∀ n ∈ Finset.Icc 4 30, ∀ x ∈ Finset.Icc 2 (n / 2),
      2 * n < 15 * x → (n, x) ≠ (14, 2) → (n, x) ≠ (22, 3) →
        2 ^ n * 10000 ^ x ≤ (if 2 * x < n then 2 else 1) * fastChoose n x ^ 2 * 8649 ^ x := by
  decide

private lemma regionB_finite_chunk2 :
    ∀ n ∈ Finset.Icc 31 48, ∀ x ∈ Finset.Icc 2 (n / 2),
      2 * n < 15 * x →
        2 ^ n * 10000 ^ x ≤ (if 2 * x < n then 2 else 1) * fastChoose n x ^ 2 * 8649 ^ x := by
  decide

private lemma regionB_finite_chunk3 :
    ∀ n ∈ Finset.Icc 49 61, ∀ x ∈ Finset.Icc 2 (n / 2),
      2 * n < 15 * x →
        2 ^ n * 10000 ^ x ≤ (if 2 * x < n then 2 else 1) * fastChoose n x ^ 2 * 8649 ^ x := by
  decide

private lemma exp_neg_hks_pow_le {n k x : ℕ} (hk : 2 * k ≤ n) (hn : 0 < n) :
    ((8649 : ℝ) / 10000) ^ x ≤ Real.exp (-2 * hksConst * (k : ℝ) * (x : ℝ) / (n : ℝ)) := by
  rw [← exp_neg_hksConst, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2kn : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
  have hx_nn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have hmul : 2 * (k : ℝ) * (x : ℝ) ≤ (n : ℝ) * (x : ℝ) := mul_le_mul_of_nonneg_right h2kn hx_nn
  have hmul2 := mul_le_mul_of_nonneg_left hmul hksConst_pos.le
  rw [mul_comm (x : ℝ) (-hksConst), le_div_iff₀ hn_pos]
  linarith

private lemma realEval_sq_regionB_finite {n k x : ℕ} (hx2 : 2 ≤ x) (hxk : x ≤ k)
    (hk : 2 * k ≤ n) (h15 : 2 * n < 15 * x) (hn61 : n ≤ 61) :
    realEval n k (x : ℝ) ^ 2 ≤ Real.exp (-2 * hksConst * (k : ℝ) * (x : ℝ) / (n : ℝ)) := by
  have hn4 : 4 ≤ n := by omega
  have hxle : x ≤ n := by omega
  have hkle : k ≤ n := by omega
  have hexp_ge := exp_neg_hks_pow_le (x := x) hk (by omega)
  suffices hpow : realEval n k (x : ℝ) ^ 2 ≤ ((8649 : ℝ) / 10000) ^ x from hpow.trans hexp_ge
  have hchoose_pos : (0 : ℝ) < (n.choose x : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hxle)
  have hchoose_k_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkle)
  have horth := realEval_sq_le_two_pow_div_choose hkle hxle
  by_cases h14 : n = 14 ∧ x = 2
  · rcases h14 with ⟨rfl, rfl⟩
    by_cases hk2 : k = 2
    · subst hk2
      have hc14 : Nat.choose 14 2 = 91 := by decide
      have hev : realEval 14 2 (2 : ℝ) = 43 / 91 := by
        simp only [realEval_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero, realBinom_def,
          Finset.prod_range_succ, Finset.prod_range_zero, hc14]
        norm_num
      rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, hev]; norm_num
    · have hk3 : 3 ≤ k := by omega
      have hck : Nat.choose 14 3 ≤ Nat.choose 14 k := choose_le_choose_of_two_mul_le hk3 hk
      have hnat : 2 ^ 14 * 10000 ^ 2 ≤
          2 * Nat.choose 14 2 * Nat.choose 14 3 * 8649 ^ 2 := by decide
      have hreal : (2 : ℝ) ^ 14 * 10000 ^ 2 ≤
          2 * (Nat.choose 14 2 : ℝ) * (Nat.choose 14 k : ℝ) * 8649 ^ 2 := by
        have h1 : (2 : ℝ) ^ 14 * 10000 ^ 2 ≤
            2 * (Nat.choose 14 2 : ℝ) * (Nat.choose 14 3 : ℝ) * 8649 ^ 2 := by exact_mod_cast hnat
        exact h1.trans (by gcongr)
      have hw : (if 2 * 2 < 14 then (2 : ℝ) else 1) = 2 := by norm_num
      rw [hw, show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num] at horth
      have horth' : realEval 14 k (2 : ℝ) ^ 2 *
          (2 * (Nat.choose 14 2 : ℝ) * (Nat.choose 14 k : ℝ)) ≤ (2 : ℝ) ^ 14 := by
        have hm := mul_le_mul_of_nonneg_right horth (Nat.cast_nonneg (Nat.choose 14 k))
        rw [div_mul_cancel₀ _ (by positivity)] at hm
        linarith
      have hle : realEval 14 k (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 14 / (2 * (Nat.choose 14 2 : ℝ) *
          (Nat.choose 14 k : ℝ)) := (le_div_iff₀ (by positivity)).mpr horth'
      rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num]
      refine hle.trans ?_
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
  · by_cases h22 : n = 22 ∧ x = 3
    · rcases h22 with ⟨rfl, rfl⟩
      by_cases hk3 : k = 3
      · subst hk3
        have hc22 : Nat.choose 22 3 = 1540 := by decide
        have hev : realEval 22 3 (3 : ℝ) = 128 / 385 := by
          simp only [realEval_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero, realBinom_def,
            Finset.prod_range_succ, Finset.prod_range_zero, hc22]
          norm_num
        rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, hev]; norm_num
      · have hk4 : 4 ≤ k := by omega
        have hck : Nat.choose 22 4 ≤ Nat.choose 22 k := choose_le_choose_of_two_mul_le hk4 hk
        have hnat : 2 ^ 22 * 10000 ^ 3 ≤
            2 * Nat.choose 22 3 * Nat.choose 22 4 * 8649 ^ 3 := by decide
        have hreal : (2 : ℝ) ^ 22 * 10000 ^ 3 ≤
            2 * (Nat.choose 22 3 : ℝ) * (Nat.choose 22 k : ℝ) * 8649 ^ 3 := by
          have h1 : (2 : ℝ) ^ 22 * 10000 ^ 3 ≤
              2 * (Nat.choose 22 3 : ℝ) * (Nat.choose 22 4 : ℝ) * 8649 ^ 3 := by exact_mod_cast hnat
          exact h1.trans (by gcongr)
        have hw : (if 2 * 3 < 22 then (2 : ℝ) else 1) = 2 := by norm_num
        rw [hw, show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num] at horth
        have horth' : realEval 22 k (3 : ℝ) ^ 2 *
            (2 * (Nat.choose 22 3 : ℝ) * (Nat.choose 22 k : ℝ)) ≤ (2 : ℝ) ^ 22 := by
          have hm := mul_le_mul_of_nonneg_right horth (Nat.cast_nonneg (Nat.choose 22 k))
          rw [div_mul_cancel₀ _ (by positivity)] at hm
          linarith
        have hle : realEval 22 k (3 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 22 / (2 * (Nat.choose 22 3 : ℝ) *
            (Nat.choose 22 k : ℝ)) := (le_div_iff₀ (by positivity)).mpr horth'
        rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num]
        refine hle.trans ?_
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
    · have hne14 : (n, x) ≠ (14, 2) := fun h ↦ h14 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      have hne22 : (n, x) ≠ (22, 3) := fun h ↦ h22 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      have hxf : x ∈ Finset.Icc 2 (n / 2) := Finset.mem_Icc.mpr ⟨hx2, by omega⟩
      have hnat_fast : 2 ^ n * 10000 ^ x ≤
          (if 2 * x < n then 2 else 1) * fastChoose n x ^ 2 * 8649 ^ x := by
        rcases le_or_gt n 30 with h30 | h31
        · exact regionB_finite_chunk1 n (Finset.mem_Icc.mpr ⟨hn4, h30⟩) x hxf h15 hne14 hne22
        · rcases le_or_gt n 48 with h48 | h49
          · exact regionB_finite_chunk2 n (Finset.mem_Icc.mpr ⟨h31, h48⟩) x hxf h15
          · exact regionB_finite_chunk3 n (Finset.mem_Icc.mpr ⟨h49, hn61⟩) x hxf h15
      rw [fastChoose_eq_choose hxle] at hnat_fast
      have hcx_ck : n.choose x ≤ n.choose k := choose_le_choose_of_two_mul_le hxk hk
      have hw_pos : (0 : ℝ) < if 2 * x < n then (2 : ℝ) else 1 := by split_ifs <;> norm_num
      have hreal : (2 : ℝ) ^ n * 10000 ^ x ≤
          (if 2 * x < n then (2 : ℝ) else 1) * (n.choose x : ℝ) * (n.choose k : ℝ) *
            8649 ^ x := by
        have h1 : (2 : ℝ) ^ n * 10000 ^ x ≤
            ((if 2 * x < n then (2 : ℝ) else 1) : ℝ) * (n.choose x : ℝ) ^ 2 * 8649 ^ x := by
          have h1' : ((2 ^ n * 10000 ^ x : ℕ) : ℝ) ≤
              (((if 2 * x < n then 2 else 1) * n.choose x ^ 2 * 8649 ^ x : ℕ) : ℝ) := by
            exact_mod_cast hnat_fast
          push_cast at h1' ⊢
          split_ifs at h1' ⊢ <;> simpa [Nat.cast_ite] using h1'
        have h2 : (n.choose x : ℝ) ^ 2 ≤ (n.choose x : ℝ) * (n.choose k : ℝ) := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcx_ck) hchoose_pos.le
        calc (2 : ℝ) ^ n * 10000 ^ x
            ≤ (if 2 * x < n then (2 : ℝ) else 1) * (n.choose x : ℝ) ^ 2 * 8649 ^ x := h1
          _ ≤ (if 2 * x < n then (2 : ℝ) else 1) * ((n.choose x : ℝ) * (n.choose k : ℝ)) *
              8649 ^ x := by gcongr
          _ = _ := by ring
      have horth' : realEval n k (x : ℝ) ^ 2 *
          ((if 2 * x < n then (2 : ℝ) else 1) * (n.choose x : ℝ) * (n.choose k : ℝ)) ≤
          (2 : ℝ) ^ n := by
        have hm := mul_le_mul_of_nonneg_right horth hchoose_k_pos.le
        rw [div_mul_cancel₀ _ hchoose_k_pos.ne'] at hm
        linarith
      have hle : realEval n k (x : ℝ) ^ 2 ≤ (2 : ℝ) ^ n /
          ((if 2 * x < n then (2 : ℝ) else 1) * (n.choose x : ℝ) * (n.choose k : ℝ)) :=
        (le_div_iff₀ (by positivity)).mpr horth'
      refine hle.trans ?_
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith

private lemma factorial_le_stirling {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
  have hant := Stirling.stirlingSeq'_antitone (Nat.zero_le (m - 1))
  simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hm, zero_add,
    Stirling.stirlingSeq_one] at hant
  rw [Stirling.stirlingSeq] at hant
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hden_pos : 0 < Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by positivity
  have hmul := (div_le_iff₀ hden_pos).mp hant
  have hsq2m : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt (m : ℝ) :=
    Real.sqrt_mul zero_le_two (m : ℝ)
  have hfac : Real.exp 1 / Real.sqrt 2 * (Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) =
      Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
    rw [hsq2m]
    have h2ne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h2ne]
  exact hmul.trans_eq hfac

private lemma choose_ge_stirling {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m + 1 ≤ n) :
    2 * Real.sqrt (2 * Real.pi) / (Real.exp 1 ^ 2 * Real.sqrt (n : ℝ)) *
        Real.exp ((n : ℝ) * Real.binEntropy ((m : ℝ) / (n : ℝ))) ≤
      (n.choose m : ℝ) := by
  have hmle : m ≤ n := by omega
  have hnm1 : 1 ≤ n - m := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr hnm1
  have hch_eq : (n.choose m : ℝ) =
      (n.factorial : ℝ) / ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) := by
    have hnat : ((n.choose m * m.factorial * (n - m).factorial : ℕ) : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmle
    rw [Nat.cast_mul, Nat.cast_mul] at hnat
    have hden : (m.factorial : ℝ) * ((n - m).factorial : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hden]; linarith
  have hnum := Stirling.le_factorial_stirling n
  have hden1 := factorial_le_stirling hm1
  have hden2 := factorial_le_stirling hnm1
  have hden_le : (m.factorial : ℝ) * ((n - m).factorial : ℝ) ≤
      Real.exp 1 ^ 2 * (Real.sqrt (m : ℝ) * Real.sqrt ((n - m : ℕ) : ℝ)) *
        (((m : ℝ) / Real.exp 1) ^ m * (((n - m : ℕ) : ℝ) / Real.exp 1) ^ (n - m)) := by
    calc (m.factorial : ℝ) * ((n - m).factorial : ℝ)
        ≤ (Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) *
            (Real.exp 1 * Real.sqrt ((n - m : ℕ) : ℝ) *
              (((n - m : ℕ) : ℝ) / Real.exp 1) ^ (n - m)) := mul_le_mul hden1 hden2 (by positivity)
              (by positivity)
      _ = _ := by ring
  have hsqrt_prod : Real.sqrt (m : ℝ) * Real.sqrt ((n - m : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
    rw [← Real.sqrt_mul hm_pos.le]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsum : (m : ℝ) + ((n - m : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.add_sub_cancel' hmle
    nlinarith [sq_nonneg ((m : ℝ) - ((n - m : ℕ) : ℝ))]
  have hexp_ent : Real.exp ((n : ℝ) * Real.binEntropy ((m : ℝ) / (n : ℝ))) =
      ((n : ℝ) / Real.exp 1) ^ n /
        (((m : ℝ) / Real.exp 1) ^ m * (((n - m : ℕ) : ℝ) / Real.exp 1) ^ (n - m)) := by
    have h1sub : 1 - (m : ℝ) / (n : ℝ) = ((n - m : ℕ) : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hmle]; field_simp [hn_pos.ne']
    have hbin : (n : ℝ) * Real.binEntropy ((m : ℝ) / (n : ℝ)) =
        Real.log (((n : ℝ) / (m : ℝ)) ^ m * ((n : ℝ) / ((n - m : ℕ) : ℝ)) ^ (n - m)) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
      dsimp only
      have hl1 : Real.log ((m : ℝ) / (n : ℝ)) = -Real.log ((n : ℝ) / (m : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      have hl2 : Real.log ((1 : ℝ) - (m : ℝ) / (n : ℝ)) =
          -Real.log ((n : ℝ) / ((n - m : ℕ) : ℝ)) := by
        rw [h1sub, ← Real.log_inv, inv_div]
      rw [hl1, hl2, h1sub]
      have hneg1 : -((m : ℝ) / (n : ℝ)) * -Real.log ((n : ℝ) / (m : ℝ)) =
          (m : ℝ) / (n : ℝ) * Real.log ((n : ℝ) / (m : ℝ)) := by ring
      have hneg2 : -(((n - m : ℕ) : ℝ) / (n : ℝ)) *
          -Real.log ((n : ℝ) / ((n - m : ℕ) : ℝ)) =
          ((n - m : ℕ) : ℝ) / (n : ℝ) * Real.log ((n : ℝ) / ((n - m : ℕ) : ℝ)) := by ring
      rw [hneg1, hneg2, mul_add, ← mul_assoc, mul_div_cancel₀ _ hn_pos.ne', ← mul_assoc,
        mul_div_cancel₀ _ hn_pos.ne', ← Real.log_pow, ← Real.log_pow,
        ← Real.log_mul (by positivity) (by positivity)]
    rw [hbin, Real.exp_log (by positivity)]
    have hexp_pow : Real.exp 1 ^ m * Real.exp 1 ^ (n - m) = Real.exp 1 ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hmle]
    have hnpow : (n : ℝ) ^ m * (n : ℝ) ^ (n - m) = (n : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hmle]
    rw [div_pow, div_pow, div_pow, div_pow, div_pow]
    have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp [hn_pos.ne', hm_pos.ne', hnm_pos.ne', hexp_ne]
    rw [← hnpow, ← hexp_pow]; ring
  have hfront : 2 * Real.sqrt (2 * Real.pi) / (Real.exp 1 ^ 2 * Real.sqrt (n : ℝ)) ≤
      Real.sqrt (2 * Real.pi * (n : ℝ)) / (Real.exp 1 ^ 2 * ((n : ℝ) / 2)) := by
    have h1 : Real.sqrt (2 * Real.pi * (n : ℝ)) = Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) :=
      Real.sqrt_mul (by positivity) (n : ℝ)
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have heq : 2 * Real.sqrt (2 * Real.pi) * (Real.exp 1 ^ 2 * ((n : ℝ) / 2)) =
        Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) * (Real.exp 1 ^ 2 * Real.sqrt (n : ℝ)) := by
      linear_combination -(Real.sqrt (2 * Real.pi) * Real.exp 1 ^ 2) * hsq
    exact heq.le
  have hden_pos : 0 < (m.factorial : ℝ) * ((n - m).factorial : ℝ) := by positivity
  calc 2 * Real.sqrt (2 * Real.pi) / (Real.exp 1 ^ 2 * Real.sqrt (n : ℝ)) *
        Real.exp ((n : ℝ) * Real.binEntropy ((m : ℝ) / (n : ℝ)))
      ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) / (Real.exp 1 ^ 2 * ((n : ℝ) / 2)) *
          (((n : ℝ) / Real.exp 1) ^ n /
            (((m : ℝ) / Real.exp 1) ^ m * (((n - m : ℕ) : ℝ) / Real.exp 1) ^ (n - m))) := by
          rw [hexp_ent]
          exact mul_le_mul_of_nonneg_right hfront (by positivity)
    _ = Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n /
          (Real.exp 1 ^ 2 * ((n : ℝ) / 2) *
            (((m : ℝ) / Real.exp 1) ^ m * (((n - m : ℕ) : ℝ) / Real.exp 1) ^ (n - m))) := by
          ring
    _ ≤ (n.factorial : ℝ) /
          (Real.exp 1 ^ 2 * (Real.sqrt (m : ℝ) * Real.sqrt ((n - m : ℕ) : ℝ)) *
            (((m : ℝ) / Real.exp 1) ^ m * (((n - m : ℕ) : ℝ) / Real.exp 1) ^ (n - m))) := by
          refine div_le_div₀ (by positivity) hnum (by positivity) ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqrt_prod (by positivity)) (by positivity)
    _ ≤ (n.factorial : ℝ) / ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    _ = (n.choose m : ℝ) := hch_eq.symm

private lemma G_ge_half_log_13_12 {t : ℝ} (ht : t ∈ Set.Icc ((2 : ℝ) / 15) (1 / 2)) :
    Real.log (13 / 12) / 2 ≤ Real.binEntropy t - hksConst * t ^ 2 - Real.log 2 / 2 := by
  let G : ℝ → ℝ := fun s ↦ Real.binEntropy s - hksConst * s ^ 2 - Real.log 2 / 2
  have hquad_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun s ↦ -(hksConst * s ^ 2)) := by
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun s ↦ hksConst * s ^ 2) :=
      (convexOn_pow 2).smul hksConst_pos.le
    exact (hconv.subset (fun _ (hx : _ ∈ Set.Icc (0 : ℝ) 1) ↦ hx.1) (convex_Icc 0 1)).neg
  have hG_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) G :=
    ((Real.strictConcave_binEntropy.concaveOn.add hquad_conc).add_const (-Real.log 2 / 2)).congr
      fun s _ ↦ by dsimp [G]; ring
  have hleft : Real.log (13 / 12) / 2 ≤ G (2 / 15) := by
    have h15 : (13 / 12 : ℝ) ^ 15 ≤
        (15 / 2 : ℝ) ^ 4 * (15 / 13 : ℝ) ^ 26 * (93 / 100 : ℝ) ^ 2 * (2⁻¹ : ℝ) ^ 15 := by
      norm_num
    have hlog15 := Real.log_le_log (by positivity) h15
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_pow, Real.log_inv] at hlog15
    have h93 : (16 : ℝ) / 15 * Real.log (93 / 100) ≥ 2 * Real.log (93 / 100) := by
      have hneg : Real.log (93 / 100 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      linarith
    have hG215 : G (2 / 15) = 2 / 15 * Real.log (15 / 2) + 13 / 15 * Real.log (15 / 13) +
        8 / 225 * Real.log (93 / 100) - Real.log 2 / 2 := by
      dsimp only [G]
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
      dsimp only
      have hl1 : Real.log ((2 : ℝ) / 15) = -Real.log (15 / 2) := by
        rw [← Real.log_inv]; norm_num
      have hl2 : Real.log (1 - (2 : ℝ) / 15) = -Real.log (15 / 13) := by
        rw [show (1 - (2 : ℝ) / 15) = (15 / 13 : ℝ)⁻¹ by norm_num, Real.log_inv]
      rw [hksConst_def, hl1, hl2, show (1 - (2 : ℝ) / 15) = 13 / 15 by norm_num]
      ring
    rw [hG215]
    push_cast at hlog15
    linarith
  have hright : Real.log (13 / 12) / 2 ≤ G (1 / 2) := by
    have hlog : Real.log (13 / 12 : ℝ) ≤ Real.log (93 / 50) :=
      Real.log_le_log (by norm_num) (by norm_num)
    have hGhalf : G (1 / 2) = Real.log 2 / 2 + Real.log (93 / 100) / 2 := by
      dsimp only [G]
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv, hksConst_def]
      ring
    have hlog93 : Real.log 2 + Real.log (93 / 100 : ℝ) = Real.log (93 / 50) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [hGhalf]
    linarith
  have hmin := hG_conc.min_le_of_mem_Icc (by norm_num) (by norm_num) ht
  exact (le_min hleft hright).trans hmin

private lemma exp_four_div_eight_pi_lt : Real.exp 1 ^ 4 / (8 * Real.pi) < 229 / 100 := by
  have he4 : Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have hpi : (24 : ℝ) < 8 * Real.pi := by linarith [Real.pi_gt_three]
  calc Real.exp 1 ^ 4 / (8 * Real.pi)
      < (2.7182818286 : ℝ) ^ 4 / (8 * Real.pi) := by gcongr
    _ ≤ (2.7182818286 : ℝ) ^ 4 / 24 := by gcongr
    _ < 229 / 100 := by norm_num

private lemma pow_thirteen_twelve_ge_linear {n : ℕ} (hn : 62 ≤ n) :
    (229 : ℝ) / 100 * (n : ℝ) ≤ ((13 : ℝ) / 12) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn_r : (62 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    calc (229 : ℝ) / 100 * ((n : ℝ) + 1)
        ≤ (13 : ℝ) / 12 * ((229 : ℝ) / 100 * (n : ℝ)) := by nlinarith
      _ ≤ (13 : ℝ) / 12 * ((13 : ℝ) / 12) ^ n := by gcongr
      _ = ((13 : ℝ) / 12) ^ n * ((13 : ℝ) / 12) := mul_comm _ _

private lemma realEval_sq_regionB_asymptotic {n k x : ℕ} (hx2 : 2 ≤ x) (hxk : x ≤ k)
    (hk : 2 * k ≤ n) (h15 : 2 * n < 15 * x) (hn62 : 62 ≤ n) :
    realEval n k (x : ℝ) ^ 2 ≤ Real.exp (-2 * hksConst * (k : ℝ) * (x : ℝ) / (n : ℝ)) := by
  have hkle : k ≤ n := by omega
  have hxle : x ≤ n := by omega
  have hx1 : 1 ≤ x := by omega
  have hk1 : 1 ≤ k := by omega
  have hxn1 : x + 1 ≤ n := by omega
  have hkn1 : k + 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcx := choose_ge_stirling hx1 hxn1
  have hck := choose_ge_stirling hk1 hkn1
  let α : ℝ := (x : ℝ) / (n : ℝ)
  let β : ℝ := (k : ℝ) / (n : ℝ)
  have hα_mem : α ∈ Set.Icc ((2 : ℝ) / 15) (1 / 2) := by
    refine ⟨?_, ?_⟩
    · rw [div_le_div_iff₀ (by norm_num) hn_pos]
      have h15r : 2 * (n : ℝ) ≤ 15 * (x : ℝ) := by exact_mod_cast h15.le
      linarith
    · rw [div_le_div_iff₀ hn_pos (by norm_num)]
      have h2xr : 2 * (x : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * x ≤ n)
      linarith
  have hβ_mem : β ∈ Set.Icc ((2 : ℝ) / 15) (1 / 2) := by
    refine ⟨?_, ?_⟩
    · have h15k : 2 * (n : ℝ) ≤ 15 * (k : ℝ) := by exact_mod_cast (by omega : 2 * n ≤ 15 * k)
      rw [div_le_div_iff₀ (by norm_num) hn_pos]; linarith
    · have h2kr : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
  have hGα := G_ge_half_log_13_12 hα_mem
  have hGβ := G_ge_half_log_13_12 hβ_mem
  have hsq_αβ : 2 * α * β ≤ α ^ 2 + β ^ 2 := by nlinarith [sq_nonneg (α - β)]
  have hexp_comb : (n : ℝ) * (Real.binEntropy α + Real.binEntropy β) -
      2 * hksConst * (k : ℝ) * (x : ℝ) / (n : ℝ) ≥
      (n : ℝ) * Real.log 2 + (n : ℝ) * Real.log (13 / 12) := by
    have hkx_eq : 2 * hksConst * (k : ℝ) * (x : ℝ) / (n : ℝ) =
        (n : ℝ) * (hksConst * (2 * α * β)) := by
      dsimp only [α, β]; field_simp [hn_pos.ne']
    have hkx_le : 2 * hksConst * (k : ℝ) * (x : ℝ) / (n : ℝ) ≤
        (n : ℝ) * (hksConst * (α ^ 2 + β ^ 2)) := by
      rw [hkx_eq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsq_αβ hksConst_pos.le) hn_pos.le
    have hsumG : Real.log (13 / 12) ≤ (Real.binEntropy α - hksConst * α ^ 2 - Real.log 2 / 2) +
        (Real.binEntropy β - hksConst * β ^ 2 - Real.log 2 / 2) := by linarith
    have hnG := mul_le_mul_of_nonneg_left hsumG hn_pos.le
    linarith
  have hpref : 8 * Real.pi / (Real.exp 1 ^ 4 * (n : ℝ)) * ((13 : ℝ) / 12) ^ n ≥ 1 := by
    have hexp_pi := exp_four_div_eight_pi_lt
    have hpow := pow_thirteen_twelve_ge_linear hn62
    have hnum : Real.exp 1 ^ 4 * (n : ℝ) ≤ 8 * Real.pi * ((13 : ℝ) / 12) ^ n := by
      have h1 : Real.exp 1 ^ 4 / (8 * Real.pi) * (n : ℝ) ≤ ((13 : ℝ) / 12) ^ n :=
        (mul_le_mul_of_nonneg_right hexp_pi.le hn_pos.le).trans hpow
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
      linarith
    rw [ge_iff_le, div_mul_eq_mul_div, one_le_div (by positivity)]
    exact hnum
  have hprod_ge : (2 : ℝ) ^ n ≤ (n.choose x : ℝ) * (n.choose k : ℝ) *
      Real.exp (-2 * hksConst * (k : ℝ) * (x : ℝ) / (n : ℝ)) := by
    have hcx_ck : 8 * Real.pi / (Real.exp 1 ^ 4 * (n : ℝ)) *
        Real.exp ((n : ℝ) * (Real.binEntropy α + Real.binEntropy β)) ≤
        (n.choose x : ℝ) * (n.choose k : ℝ) := by
      have h1 := mul_le_mul hcx hck (by positivity) (by positivity)
      have hconst : (2 * Real.sqrt (2 * Real.pi) / (Real.exp 1 ^ 2 * Real.sqrt (n : ℝ))) *
          (2 * Real.sqrt (2 * Real.pi) / (Real.exp 1 ^ 2 * Real.sqrt (n : ℝ))) =
          8 * Real.pi / (Real.exp 1 ^ 4 * (n : ℝ)) := by
        have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have hsq2pi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
          Real.mul_self_sqrt (by positivity)
        calc _ = (4 * (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))) /
              (Real.exp 1 ^ 4 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) := by ring
          _ = 8 * Real.pi / (Real.exp 1 ^ 4 * (n : ℝ)) := by rw [hsq2pi, hsqn]; ring
      calc 8 * Real.pi / (Real.exp 1 ^ 4 * (n : ℝ)) *
            Real.exp ((n : ℝ) * (Real.binEntropy α + Real.binEntropy β))
          = (2 * Real.sqrt (2 * Real.pi) / (Real.exp 1 ^ 2 * Real.sqrt (n : ℝ)) *
              Real.exp ((n : ℝ) * Real.binEntropy α)) *
            (2 * Real.sqrt (2 * Real.pi) / (Real.exp 1 ^ 2 * Real.sqrt (n : ℝ)) *
              Real.exp ((n : ℝ) * Real.binEntropy β)) := by
              rw [mul_add, Real.exp_add]; rw [← hconst]; ring
        _ ≤ (n.choose x : ℝ) * (n.choose k : ℝ) := h1
    have h2 : 8 * Real.pi / (Real.exp 1 ^ 4 * (n : ℝ)) *
        Real.exp ((n : ℝ) * Real.log 2 + (n : ℝ) * Real.log (13 / 12)) ≤
        (n.choose x : ℝ) * (n.choose k : ℝ) *
          Real.exp (-2 * hksConst * (k : ℝ) * (x : ℝ) / (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hcx_ck
        (Real.exp_pos (-2 * hksConst * (k : ℝ) * (x : ℝ) / (n : ℝ))).le
      rw [mul_assoc, ← Real.exp_add] at hmul
      refine le_trans ?_ hmul
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [show (n : ℝ) * (Real.binEntropy α + Real.binEntropy β) +
          -2 * hksConst * (k : ℝ) * (x : ℝ) / (n : ℝ) =
          (n : ℝ) * (Real.binEntropy α + Real.binEntropy β) -
          2 * hksConst * (k : ℝ) * (x : ℝ) / (n : ℝ) by ring]
      exact hexp_comb
    have hpow2 : Real.exp ((n : ℝ) * Real.log 2 + (n : ℝ) * Real.log (13 / 12)) =
        (2 : ℝ) ^ n * ((13 : ℝ) / 12) ^ n := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num),
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hpow2] at h2
    calc (2 : ℝ) ^ n = 1 * (2 : ℝ) ^ n := (one_mul _).symm
      _ ≤ (8 * Real.pi / (Real.exp 1 ^ 4 * (n : ℝ)) * ((13 : ℝ) / 12) ^ n) * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hpref (by positivity)
      _ = 8 * Real.pi / (Real.exp 1 ^ 4 * (n : ℝ)) * ((2 : ℝ) ^ n * ((13 : ℝ) / 12) ^ n) := by ring
      _ ≤ _ := h2
  have horth := realEval_sq_le_two_pow_div_choose hkle hxle
  have hw_ge : (1 : ℝ) ≤ if 2 * x < n then (2 : ℝ) else 1 := by split_ifs <;> norm_num
  have hcx_pos : (0 : ℝ) < (n.choose x : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hxle)
  have hck_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkle)
  have hsq_le : (n.choose x : ℝ) * (n.choose k : ℝ) * realEval n k (x : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by
    have h1 : (n.choose x : ℝ) * realEval n k (x : ℝ) ^ 2 ≤
        ((if 2 * x < n then (2 : ℝ) else 1) * (n.choose x : ℝ)) * realEval n k (x : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hw_ge
        (mul_nonneg hcx_pos.le (sq_nonneg (realEval n k (x : ℝ))))
      linarith
    have h2 := h1.trans horth
    have h3 := mul_le_mul_of_nonneg_left h2 hck_pos.le
    rw [mul_div_cancel₀ _ hck_pos.ne'] at h3
    linarith
  have hfinal := hsq_le.trans hprod_ge
  have hden_pos : (0 : ℝ) < (n.choose x : ℝ) * (n.choose k : ℝ) := mul_pos hcx_pos hck_pos
  have hfinal' : ((n.choose x : ℝ) * (n.choose k : ℝ)) * realEval n k (x : ℝ) ^ 2 ≤
      ((n.choose x : ℝ) * (n.choose k : ℝ)) *
        Real.exp (-2 * hksConst * (k : ℝ) * (x : ℝ) / (n : ℝ)) := by
    linarith
  exact le_of_mul_le_mul_left hfinal' hden_pos

end RegionB

/-! ### Part 4: Main HKS Decay Theorem, Reflection Corollary, and Witnesses -/

section MainDecay

private lemma realEval_sq_le_exp_neg_hks_of_le {n k x : ℕ} (hx1 : 1 ≤ x) (hxk : x ≤ k)
    (hk : 2 * k ≤ n) :
    realEval n k (x : ℝ) ^ 2 ≤ Real.exp (-2 * hksConst * (k : ℝ) * (x : ℝ) / (n : ℝ)) := by
  rcases eq_or_lt_of_le hx1 with rfl | hx2
  · simpa using realEval_sq_x_one (by omega) hk
  · by_cases h15 : 15 * x ≤ 2 * n
    · exact realEval_sq_regionA hx1 hxk hk h15
    · by_cases hn61 : n ≤ 61
      · exact realEval_sq_regionB_finite hx2 hxk hk (by omega) hn61
      · exact realEval_sq_regionB_asymptotic hx2 hxk hk (by omega) (by omega)

/-- **Harrow--Kolla--Schulman (2014, Lemma 2.2) uniform exponential decay** for normalized
binary Krawtchouk polynomials: for all `2 * k ≤ n` and `2 * x ≤ n`,
`|realEval n k x| ≤ Real.exp (-hksConst * k * x / n)`. -/
theorem abs_realEval_le_exp_neg_hks {n k x : ℕ} (hk : 2 * k ≤ n) (hx : 2 * x ≤ n) :
    |realEval n k (x : ℝ)| ≤ Real.exp (-hksConst * (k : ℝ) * (x : ℝ) / (n : ℝ)) := by
  by_cases hk0 : k = 0
  · subst hk0; rw [realEval_zero]; simp
  · by_cases hx0 : x = 0
    · subst hx0; rw [Nat.cast_zero, realEval_at_zero (by omega)]; simp
    · have hsq : realEval n k (x : ℝ) ^ 2 ≤
          Real.exp (-2 * hksConst * (k : ℝ) * (x : ℝ) / (n : ℝ)) := by
        rcases le_total x k with hxk | hkx
        · exact realEval_sq_le_exp_neg_hks_of_le (by omega) hxk hk
        · rw [realEval_symm (by omega) (by omega),
            show -2 * hksConst * (k : ℝ) * (x : ℝ) / (n : ℝ) =
              -2 * hksConst * (x : ℝ) * (k : ℝ) / (n : ℝ) by ring]
          exact realEval_sq_le_exp_neg_hks_of_le (by omega) hkx hx
      have hsq2 : realEval n k (x : ℝ) ^ 2 ≤
          Real.exp (-hksConst * (k : ℝ) * (x : ℝ) / (n : ℝ)) ^ 2 := by
        refine hsq.trans_eq ?_
        rw [← Real.exp_nat_mul]
        congr 1; ring
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq2 (Real.exp_pos _).le)

/-- **Right-half reflection corollary** of HKS uniform exponential decay: whenever `2 * k ≤ n` and
`n < 2 * x ≤ 2 * n`, `|realEval n k x| ≤ Real.exp (-hksConst * k * (n - x) / n)`. -/
theorem abs_realEval_le_exp_neg_hks_right {n k x : ℕ} (hk : 2 * k ≤ n) (hx1 : n < 2 * x)
    (hx2 : x ≤ n) :
    |realEval n k (x : ℝ)| ≤ Real.exp (-hksConst * (k : ℝ) * ((n - x : ℕ) : ℝ) / (n : ℝ)) := by
  have hsymm : |realEval n k (x : ℝ)| = |realEval n k ((n - x : ℕ) : ℝ)| := by
    rw [Nat.cast_sub hx2, realEval_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [hsymm]
  exact abs_realEval_le_exp_neg_hks hk (by omega)

/-- Active nondegenerate witness for HKS exponential decay at `(n, k, x) = (4, 1, 1)`. -/
theorem exists_hks_positive_witness :
    2 * 1 ≤ 4 ∧
      0 < |realEval 4 1 (1 : ℝ)| ∧
      |realEval 4 1 (1 : ℝ)| = 1 / 2 ∧
      |realEval 4 1 (1 : ℝ)| ≤ Real.exp (-hksConst * (1 : ℝ) * (1 : ℝ) / (4 : ℝ)) := by
  have hev : realEval 4 1 (1 : ℝ) = 1 / 2 := by
    rw [realEval_one (by decide : 0 < 4)]
    norm_num
  have habs : |realEval 4 1 (1 : ℝ)| = 1 / 2 := by rw [hev]; norm_num
  exact ⟨by decide, by rw [habs]; norm_num, habs, by
    simpa using abs_realEval_le_exp_neg_hks (n := 4) (k := 1) (x := 1) (by decide) (by decide)⟩

/-- Sharpness counterexample for the hypothesis `2 * k ≤ n`: at `(n, k, x) = (4, 4, 1)`,
`2 * x ≤ n` holds while `2 * k > n`, and `|realEval 4 4 1| = 1 > exp (-hksConst * 4 * 1 / 4)`. -/
theorem exists_hks_sharpness_witness :
    2 * 1 ≤ 4 ∧
      4 < 2 * 4 ∧
      |realEval 4 4 (1 : ℝ)| = 1 ∧
      Real.exp (-hksConst * (4 : ℝ) * (1 : ℝ) / (4 : ℝ)) < |realEval 4 4 (1 : ℝ)| := by
  have hc44 : Nat.choose 4 4 = 1 := by decide
  have hev : realEval 4 4 (1 : ℝ) = -1 := by
    simp only [realEval_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero, realBinom_def,
      Finset.prod_range_succ, Finset.prod_range_zero, hc44]
    norm_num
  have habs : |realEval 4 4 (1 : ℝ)| = 1 := by rw [hev]; norm_num
  have hexp : Real.exp (-hksConst * (4 : ℝ) * (1 : ℝ) / (4 : ℝ)) = 8649 / 10000 := by
    rw [show -hksConst * (4 : ℝ) * (1 : ℝ) / (4 : ℝ) = -hksConst by ring, exp_neg_hksConst]
  exact ⟨by decide, by decide, habs, by rw [habs, hexp]; norm_num⟩

end MainDecay

end Krawtchouk
