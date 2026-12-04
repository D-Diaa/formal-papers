module

public import PaperLib.Analysis.Coagulation.Spatial

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Abel's Binomial Identity, Cayley Tree Convolution, and Recursive Coagulation Bounds

This module proves Abel's binomial identity, the Cayley tree convolution identity, and the
recursive integral representation $\lambda_t(k, x)$ for the discrete spatial multiplicative
Smoluchowski equation with monodisperse initial data, establishing nonnegativity, $C^1$ regularity,
and the Cayley tree mass bound
$$\sum_{x \in S} \lambda_t(k, x) \le \frac{k^{k - 2}}{k!} (B t)^{k - 1}.$$

## Main declarations

* `Coagulation.abel_binomial_identity`: Abel's binomial identity.
* `Coagulation.cayley_tree_conv`, `Coagulation.cayley_tree_conv_eq_mul`,
  `Coagulation.cayley_tree_conv_symm`: Cayley tree convolution identities.
* `Coagulation.spatialRecDepletion`: initial sitewise depletion rate $p(x)$.
* `Coagulation.spatialRecSeq`: recursive integral sequence $\lambda_t(k, x)$ for
  $k \in \mathbb{N}_+$.
* `Coagulation.spatialRecSeq_cayley_bound`: nonnegativity, global summability, and the Cayley tree
  mass bound for monodisperse unit-mass initial data.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology
namespace Coagulation

/-! ### Section 1: Abel's Binomial Identity and Cayley Tree Convolution -/

section AbelCayley

private lemma alternating_sum_choose_mul_pow_eq_zero :
    ∀ (n j : ℕ), j < n →
      ∑ m ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ m * (Nat.choose n m : ℝ) * (m : ℝ) ^ j = 0
  | 0, _, hj => (Nat.not_lt_zero _ hj).elim
  | n + 1, 0, _ => by
    have h := congrArg (Int.cast (R := ℝ))
      (Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero n))
    simpa [mul_assoc] using h
  | n + 1, k + 1, hj => by
    have hk : k < n := Nat.succ_lt_succ_iff.mp hj
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero k), mul_zero, add_zero]
    have hterm (r : ℕ) :
        (-1 : ℝ) ^ (r + 1) * (Nat.choose (n + 1) (r + 1) : ℝ) *
            ((r + 1 : ℕ) : ℝ) ^ (k + 1) =
          -(n + 1 : ℝ) * ∑ s ∈ Finset.range (k + 1),
            (Nat.choose k s : ℝ) * ((-1 : ℝ) ^ r * (Nat.choose n r : ℝ) * (r : ℝ) ^ s) := by
      have hch : (Nat.choose (n + 1) (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (Nat.choose n r : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq n r).symm
      have hpow : (((r + 1 : ℕ) : ℝ)) ^ k =
          ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) * (r : ℝ) ^ s := by
        push_cast; rw [add_pow (r : ℝ) 1 k]
        exact Finset.sum_congr rfl fun s _ ↦ by simp [mul_comm]
      calc (-1 : ℝ) ^ (r + 1) * (Nat.choose (n + 1) (r + 1) : ℝ) *
              ((r + 1 : ℕ) : ℝ) ^ (k + 1)
          = -((-1 : ℝ) ^ r) * ((Nat.choose (n + 1) (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
              ((r + 1 : ℕ) : ℝ) ^ k := by rw [pow_succ, pow_succ]; ring
        _ = -(n + 1 : ℝ) *
              ((-1 : ℝ) ^ r * (Nat.choose n r : ℝ) * ((r + 1 : ℕ) : ℝ) ^ k) := by
            rw [hch]; push_cast; ring
        _ = _ := by
            rw [hpow, Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun s _ ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hzero : ∑ s ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (n + 1),
        (Nat.choose k s : ℝ) * ((-1 : ℝ) ^ r * (Nat.choose n r : ℝ) * (r : ℝ) ^ s) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        rw [← Finset.mul_sum, alternating_sum_choose_mul_pow_eq_zero n s
          ((Finset.mem_range.1 hs).trans_le hk), mul_zero]
    rw [hzero, mul_zero]

private lemma alternating_sum_choose_add_pow_eq_zero {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ m ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ m * (Nat.choose n m : ℝ) * (x + m) ^ (n - 1) = 0 := by
  have hterm (m : ℕ) : (-1 : ℝ) ^ m * (Nat.choose n m : ℝ) * (x + m) ^ (n - 1) =
      ∑ j ∈ Finset.range n, (Nat.choose (n - 1) j : ℝ) * x ^ (n - 1 - j) *
        ((-1 : ℝ) ^ m * (Nat.choose n m : ℝ) * (m : ℝ) ^ j) := by
    rw [add_comm x (m : ℝ), add_pow (m : ℝ) x (n - 1), Nat.sub_add_cancel hn, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j hj ↦ by
    rw [← Finset.mul_sum, alternating_sum_choose_mul_pow_eq_zero n j (Finset.mem_range.1 hj),
      mul_zero]

private noncomputable def abelPoly (n : ℕ) (x y : ℝ) : ℝ :=
  (y + n) ^ n + ∑ m ∈ Finset.Ico 1 (n + 1),
    (Nat.choose n m : ℝ) * x * (x + m) ^ (m - 1) * (y + (n - m : ℕ)) ^ (n - m)

private lemma abelPoly_eq (n : ℕ) (x y : ℝ) : abelPoly n x y = (x + y + n) ^ n := by
  induction n generalizing y with
  | zero => simp [abelPoly]
  | succ n ih =>
    let f : ℝ → ℝ := fun z ↦ abelPoly (n + 1) x z - (x + z + ((n + 1 : ℕ) : ℝ)) ^ (n + 1)
    have hf_deriv (z : ℝ) : HasDerivAt f 0 z := by
      have h0 : HasDerivAt (fun w : ℝ ↦ (w + ((n + 1 : ℕ) : ℝ)) ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * (z + ((n + 1 : ℕ) : ℝ)) ^ n) z := by
        simpa using ((hasDerivAt_id z).add_const ((n + 1 : ℕ) : ℝ)).fun_pow (n + 1)
      have hterm (m : ℕ) (hm : m ∈ Finset.Ico 1 (n + 2)) :
          HasDerivAt (fun w : ℝ ↦ (Nat.choose (n + 1) m : ℝ) * x * (x + m) ^ (m - 1) *
              (w + ((n + 1 - m : ℕ) : ℝ)) ^ (n + 1 - m))
            (if m ≤ n then ((n + 1 : ℕ) : ℝ) * ((Nat.choose n m : ℝ) * x * (x + m) ^ (m - 1) *
              ((z + 1) + ((n - m : ℕ) : ℝ)) ^ (n - m)) else 0) z := by
        rw [Finset.mem_Ico] at hm
        split_ifs with hmn
        · have hsub : n + 1 - m = (n - m) + 1 := by omega
          have hchoose : (Nat.choose (n + 1) m : ℝ) * ((n + 1 - m : ℕ) : ℝ) =
              ((n + 1 : ℕ) : ℝ) * (Nat.choose n m : ℝ) := by
            have hnat : (n + 1) * Nat.choose n m = Nat.choose (n + 1) m * (n + 1 - m) := by
              rw [← Nat.choose_symm hmn, ← Nat.choose_symm (by omega : m ≤ n + 1), hsub]
              exact Nat.add_one_mul_choose_eq n (n - m)
            exact_mod_cast hnat.symm
          have hbase : z + ((n + 1 - m : ℕ) : ℝ) = (z + 1) + ((n - m : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : m ≤ n + 1), Nat.cast_sub hmn]; push_cast; ring
          have hd : HasDerivAt (fun w : ℝ ↦ (w + ((n + 1 - m : ℕ) : ℝ)) ^ (n + 1 - m))
              (((n + 1 - m : ℕ) : ℝ) * ((z + 1) + ((n - m : ℕ) : ℝ)) ^ (n - m)) z := by
            refine (((hasDerivAt_id z).add_const ((n + 1 - m : ℕ) : ℝ)).fun_pow
              (n + 1 - m)).congr_deriv ?_
            dsimp; rw [hbase, hsub]; simp
          refine (hd.const_mul _).congr_deriv ?_
          calc (Nat.choose (n + 1) m : ℝ) * x * (x + m) ^ (m - 1) *
                (((n + 1 - m : ℕ) : ℝ) * ((z + 1) + ((n - m : ℕ) : ℝ)) ^ (n - m))
              = (((n + 1 : ℕ) : ℝ) * (Nat.choose n m : ℝ)) * x * (x + m) ^ (m - 1) *
                  ((z + 1) + ((n - m : ℕ) : ℝ)) ^ (n - m) := by rw [← hchoose]; ring
            _ = _ := by ring
        · have hmeq : m = n + 1 := by omega
          subst hmeq; simp [hasDerivAt_const]
      have hsum : HasDerivAt (fun w ↦ abelPoly (n + 1) x w)
          (((n + 1 : ℕ) : ℝ) * abelPoly n x (z + 1)) z := by
        refine ((h0.fun_add (HasDerivAt.fun_sum fun m hm ↦ hterm m hm)).congr_of_eventuallyEq
          (.of_forall fun _ ↦ rfl)).congr_deriv ?_
        have hsplit : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ite_eq_right (by omega : ¬(n + 1 ≤ n)), zero_add]
        have hcongr : ∑ m ∈ Finset.Ico 1 (n + 1), (if m ≤ n then ((n + 1 : ℕ) : ℝ) *
              ((Nat.choose n m : ℝ) * x * (x + m) ^ (m - 1) *
                ((z + 1) + ((n - m : ℕ) : ℝ)) ^ (n - m)) else 0) =
            ((n + 1 : ℕ) : ℝ) * ∑ m ∈ Finset.Ico 1 (n + 1),
              (Nat.choose n m : ℝ) * x * (x + m) ^ (m - 1) *
                ((z + 1) + ((n - m : ℕ) : ℝ)) ^ (n - m) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m hm ↦
            ite_eq_left (by rw [Finset.mem_Ico] at hm; omega)
        rw [hcongr, abelPoly, show z + ((n + 1 : ℕ) : ℝ) = (z + 1) + (n : ℝ) by push_cast; ring]
        ring
      have hrhs : HasDerivAt (fun w : ℝ ↦ (x + w + ((n + 1 : ℕ) : ℝ)) ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * (x + z + ((n + 1 : ℕ) : ℝ)) ^ n) z := by
        simpa using (((hasDerivAt_id z).const_add x).add_const
          ((n + 1 : ℕ) : ℝ)).fun_pow (n + 1)
      have hsub := hsum.fun_sub hrhs
      rw [ih (z + 1), show x + (z + 1) + (n : ℝ) = x + z + ((n + 1 : ℕ) : ℝ) by push_cast; ring,
        sub_self] at hsub
      exact hsub
    have hconst : f y = f (-x - ((n + 1 : ℕ) : ℝ)) :=
      is_const_of_deriv_eq_zero (fun z ↦ (hf_deriv z).differentiableAt)
        (fun z ↦ (hf_deriv z).deriv) y (-x - ((n + 1 : ℕ) : ℝ))
    have hval : abelPoly (n + 1) x (-x - ((n + 1 : ℕ) : ℝ)) = 0 := by
      have h0 : (-x - ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ^ (n + 1) =
          (-1 : ℝ) ^ (n + 1) * x *
            ((-1 : ℝ) ^ 0 * (Nat.choose (n + 1) 0 : ℝ) * (x + (0 : ℕ)) ^ n) := by
        rw [show -x - ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) = (-1 : ℝ) * x by ring, mul_pow,
          pow_succ]
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
          add_zero, one_mul]; ring
      have hrest (m : ℕ) (hm : m ∈ Finset.Ico 1 (n + 2)) :
          (Nat.choose (n + 1) m : ℝ) * x * (x + m) ^ (m - 1) *
            ((-x - ((n + 1 : ℕ) : ℝ)) + ((n + 1 - m : ℕ) : ℝ)) ^ (n + 1 - m) =
            (-1 : ℝ) ^ (n + 1) * x *
              ((-1 : ℝ) ^ m * (Nat.choose (n + 1) m : ℝ) * (x + m) ^ n) := by
        rw [Finset.mem_Ico] at hm
        have hsub : -x - ((n + 1 : ℕ) : ℝ) + ((n + 1 - m : ℕ) : ℝ) = (-1 : ℝ) * (x + m) := by
          rw [Nat.cast_sub (by omega : m ≤ n + 1)]; push_cast; ring
        have hsign : (-1 : ℝ) ^ (n + 1 - m) = (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ m := by
          have h1 : (-1 : ℝ) ^ (n + 1) = (-1 : ℝ) ^ (n + 1 - m) * (-1 : ℝ) ^ m := by
            rw [← pow_add, Nat.sub_add_cancel (by omega : m ≤ n + 1)]
          rw [h1, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
        rw [hsub, mul_pow]
        calc (Nat.choose (n + 1) m : ℝ) * x * (x + m) ^ (m - 1) *
              ((-1 : ℝ) ^ (n + 1 - m) * (x + m) ^ (n + 1 - m))
            = (-1 : ℝ) ^ (n + 1 - m) * (Nat.choose (n + 1) m : ℝ) * x *
                ((x + m) ^ (m - 1) * (x + m) ^ (n + 1 - m)) := by ring
          _ = (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ m * (Nat.choose (n + 1) m : ℝ) * x *
                (x + m) ^ n := by rw [hsign, ← pow_add (x + (m : ℝ)), show m - 1 + (n + 1 - m) = n
                  by omega]
          _ = _ := by ring
      rw [abelPoly, h0, Finset.sum_congr rfl hrest, ← Finset.mul_sum, ← _root_.mul_add]
      have hrng : Finset.range (n + 2) = insert 0 (Finset.Ico 1 (n + 2)) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have hsum0 : (-1 : ℝ) ^ 0 * (Nat.choose (n + 1) 0 : ℝ) * (x + ((0 : ℕ) : ℝ)) ^ n +
          ∑ m ∈ Finset.Ico 1 (n + 2), (-1 : ℝ) ^ m * (Nat.choose (n + 1) m : ℝ) * (x + m) ^ n =
          0 := by
        rw [← Finset.sum_insert (f := fun m : ℕ ↦
            (-1 : ℝ) ^ m * (Nat.choose (n + 1) m : ℝ) * (x + m) ^ n) (by simp), ← hrng]
        exact alternating_sum_choose_add_pow_eq_zero (Nat.succ_pos n) x
      rw [hsum0, mul_zero]
    have hf0 : f (-x - ((n + 1 : ℕ) : ℝ)) = 0 := by
      dsimp [f]
      rw [hval, show x + (-x - ((n + 1 : ℕ) : ℝ)) + ((n + 1 : ℕ) : ℝ) = 0 by ring,
        zero_pow (Nat.succ_ne_zero n), sub_zero]
    rw [hf0] at hconst
    exact sub_eq_zero.mp hconst

/-- **Abel's binomial identity.** For all $n \in \mathbb{N}$ and $x, y \in \mathbb{R}$ with
$x \neq 0$,
$$x \sum_{m=0}^n \binom{n}{m} (x + m)^{m - 1} (y + n - m)^{n - m} = (x + y + n)^n.$$ -/
theorem abel_binomial_identity (n : ℕ) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    x * ∑ m ∈ Finset.range (n + 1),
      (Nat.choose n m : ℝ) * (x + m) ^ ((m : ℤ) - 1) * (y + ((n - m : ℕ) : ℝ)) ^ (n - m) =
      (x + y + n) ^ n := by
  have hrng : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrng, Finset.sum_insert (by simp), mul_add]
  have h0term : x * ((Nat.choose n 0 : ℝ) * (x + ((0 : ℕ) : ℝ)) ^ (((0 : ℕ) : ℤ) - 1) *
      (y + ((n - 0 : ℕ) : ℝ)) ^ (n - 0)) = (y + n) ^ n := by
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, add_zero, zero_sub,
      zpow_neg_one, Nat.sub_zero, one_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  have hrest : x * ∑ m ∈ Finset.Ico 1 (n + 1), (Nat.choose n m : ℝ) * (x + m) ^ ((m : ℤ) - 1) *
        (y + ((n - m : ℕ) : ℝ)) ^ (n - m) =
      ∑ m ∈ Finset.Ico 1 (n + 1), (Nat.choose n m : ℝ) * x * (x + m) ^ (m - 1) *
        (y + ((n - m : ℕ) : ℝ)) ^ (n - m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    rw [show ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) by omega, zpow_natCast]; ring
  rw [h0term, hrest, ← abelPoly, abelPoly_eq]

/-- **Cayley tree convolution identity.** For every integer $k \ge 2$,
$$\sum_{j = 1}^{k - 1} \frac{j^j}{j!} \frac{(k - j)^{k - j - 1}}{(k - j)!}
= \frac{k^{k - 2}}{(k - 2)!}.$$ -/
theorem cayley_tree_conv {k : ℕ} (hk : 2 ≤ k) :
    ∑ j ∈ Finset.Ico 1 k,
      ((j : ℝ) ^ j / (j.factorial : ℝ)) *
        (((k - j : ℝ) ^ (k - j - 1)) / ((k - j).factorial : ℝ)) =
      (k : ℝ) ^ (k - 2) / ((k - 2).factorial : ℝ) := by
  have hk2_pos : (0 : ℝ) < ((k - 2).factorial : ℝ) := by positivity
  rw [eq_div_iff hk2_pos.ne']
  have habel := abel_binomial_identity (k - 2) one_ne_zero 1
  rw [one_mul, show (1 : ℝ) + 1 + ((k - 2 : ℕ) : ℝ) = (k : ℝ) by push_cast [hk]; ring] at habel
  rw [← habel, Finset.sum_mul]
  have hshift :
      ∑ m ∈ Finset.range (k - 2 + 1), (Nat.choose (k - 2) m : ℝ) * (1 + m) ^ ((m : ℤ) - 1) *
          (1 + ((k - 2 - m : ℕ) : ℝ)) ^ (k - 2 - m) =
        ∑ j ∈ Finset.Ico 1 k, (Nat.choose (k - 2) (j - 1) : ℝ) * (j : ℝ) ^ ((j : ℤ) - 2) *
          ((k - j : ℝ) ^ (k - j - 1)) := by
    refine Finset.sum_nbij' (fun m ↦ m + 1) (fun j ↦ j - 1)
      (fun m hm ↦ by rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega)
      (fun m _ ↦ by simp) (fun j hj ↦ by rw [Finset.mem_Ico] at hj; omega) fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have h2 : (1 : ℝ) + ((k - 2 - m : ℕ) : ℝ) = (k : ℝ) - ((m + 1 : ℕ) : ℝ) := by
      push_cast [show m ≤ k - 2 by omega, hk]; ring
    rw [show (1 : ℝ) + (m : ℝ) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, h2,
      show (((m + 1 : ℕ) : ℤ) - 2) = (m : ℤ) - 1 by omega, show m + 1 - 1 = m by omega,
      show k - (m + 1) - 1 = k - 2 - m by omega]
  rw [hshift]
  refine Finset.sum_nbij' (fun j ↦ k - j) (fun j ↦ k - j)
    (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; omega)
    (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; omega)
    (fun j hj ↦ by rw [Finset.mem_Ico] at hj; omega)
    (fun j hj ↦ by rw [Finset.mem_Ico] at hj; omega) fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  have hch : Nat.choose (k - 2) (k - j - 1) = Nat.choose (k - 2) (j - 1) := by
    rw [← Nat.choose_symm (by omega : j - 1 ≤ k - 2)]; congr 1; omega
  have hfac : (Nat.choose (k - 2) (j - 1) : ℝ) *
      (((j - 1).factorial : ℝ) * ((k - j - 1).factorial : ℝ)) = ((k - 2).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : j - 1 ≤ k - 2)
    rw [show k - 2 - (j - 1) = k - j - 1 by omega] at hnat
    exact_mod_cast (by simpa [mul_assoc] using hnat :
      Nat.choose (k - 2) (j - 1) * ((j - 1).factorial * (k - j - 1).factorial) =
        (k - 2).factorial)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 hj.1
  have hkj_pos : (0 : ℝ) < (k : ℝ) - (j : ℝ) := by
    have : (j : ℝ) < (k : ℝ) := by exact_mod_cast hj.2
    linarith
  have hcast_j : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hj.2.le
  have hj_fac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : j ≠ 0)).symm
  have hkj_fac : ((k - j).factorial : ℝ) =
      ((k : ℝ) - (j : ℝ)) * ((k - j - 1).factorial : ℝ) := by
    rw [← hcast_j]; exact_mod_cast (Nat.mul_factorial_pred (by omega : k - j ≠ 0)).symm
  have hkj_pow : ((k : ℝ) - (j : ℝ)) ^ (((k - j : ℕ) : ℤ) - 2) * ((k : ℝ) - (j : ℝ)) =
      ((k : ℝ) - (j : ℝ)) ^ (k - j - 1) := by
    calc ((k : ℝ) - (j : ℝ)) ^ (((k - j : ℕ) : ℤ) - 2) * ((k : ℝ) - (j : ℝ))
        = ((k : ℝ) - (j : ℝ)) ^ (((k - j : ℕ) : ℤ) - 2) * ((k : ℝ) - (j : ℝ)) ^ (1 : ℤ) := by
          rw [zpow_one]
      _ = ((k : ℝ) - (j : ℝ)) ^ ((((k - j : ℕ) : ℤ) - 2) + 1) := by rw [← zpow_add₀ hkj_pos.ne']
      _ = ((k : ℝ) - (j : ℝ)) ^ (k - j - 1) := by
          rw [show (((k - j : ℕ) : ℤ) - 2) + 1 = ((k - j - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  have hj_pow : (j : ℝ) ^ (j - 1) * (j : ℝ) = (j : ℝ) ^ j := by
    rw [← pow_succ, Nat.sub_add_cancel hj.1]
  have hfac_ne : ((j - 1).factorial : ℝ) * ((k - j - 1).factorial : ℝ) ≠ 0 := by positivity
  rw [hch, (eq_div_iff hfac_ne).2 hfac, hj_fac, hkj_fac, show k - (k - j) - 1 = j - 1 by omega,
    hcast_j, show (k : ℝ) - ((k : ℝ) - (j : ℝ)) = (j : ℝ) by ring]
  have hne1 : ((j - 1).factorial : ℝ) ≠ 0 := by positivity
  have hne2 : ((k - j - 1).factorial : ℝ) ≠ 0 := by positivity
  have hne3 : (j : ℝ) ≠ 0 := hj_pos.ne'
  have hne4 : (k : ℝ) - (j : ℝ) ≠ 0 := hkj_pos.ne'
  field_simp; rw [← hj_pow, ← hkj_pow]; ring

lemma cayley_tree_conv_eq_mul {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ (k - 2) / ((k - 2).factorial : ℝ) =
      ((k : ℝ) - 1) * ((k : ℝ) ^ (k - 1) / (k.factorial : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hfac1 : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
  have hfac2 : ((k - 1).factorial : ℝ) = ((k : ℝ) - 1) * ((k - 2).factorial : ℝ) := by
    have hnat := (Nat.mul_factorial_pred (by omega : k - 1 ≠ 0)).symm
    rw [show k - 1 - 1 = k - 2 by omega] at hnat
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hnat
  rw [hfac1, hfac2, show (k : ℝ) ^ (k - 1) = (k : ℝ) ^ (k - 2) * (k : ℝ) by
    rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]]
  field_simp

lemma cayley_tree_conv_symm {k : ℕ} (hk : 2 ≤ k) :
    ∑ j ∈ Finset.Ico 1 k,
      ((j : ℝ) ^ (j - 1) / (j.factorial : ℝ)) *
        (((k - j : ℝ) ^ (k - j)) / ((k - j).factorial : ℝ)) =
      ((k : ℝ) - 1) * ((k : ℝ) ^ (k - 1) / (k.factorial : ℝ)) := by
  rw [← cayley_tree_conv_eq_mul hk, ← cayley_tree_conv hk]
  refine Finset.sum_nbij' (fun j ↦ k - j) (fun j ↦ k - j)
    (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; omega)
    (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; omega)
    (fun j hj ↦ by rw [Finset.mem_Ico] at hj; omega)
    (fun j hj ↦ by rw [Finset.mem_Ico] at hj; omega) fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  have hcast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hj.2.le
  rw [← hcast, show (k : ℝ) - ((k - j : ℕ) : ℝ) = (j : ℝ) by rw [hcast]; ring,
    show k - (k - j) = j by omega, hcast]
  ring

end AbelCayley

/-! ### Section 2: Recursive Sequence, Local Existence, and Borel--Tanner Solution -/

section RecursiveAndBorelTanner

variable {S : Type*}

/-- The initial sitewise depletion rate $p(x) = \sum_{y \in S} G(x, y) \lambda_0(1, y)$. -/
noncomputable def spatialRecDepletion (G : S → S → ℝ) (lam0 : ℕ+ → S → ℝ) (x : S) : ℝ :=
  ∑' y : S, G x y * lam0 1 y

theorem spatialRecDepletion_def (G : S → S → ℝ) (lam0 : ℕ+ → S → ℝ) (x : S) :
    spatialRecDepletion G lam0 x = ∑' y : S, G x y * lam0 1 y := rfl

lemma spatialRecDepletion_nonneg {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {lam0 : ℕ+ → S → ℝ} (h0 : ∀ x, 0 ≤ lam0 1 x) (x : S) :
    0 ≤ spatialRecDepletion G lam0 x :=
  tsum_nonneg fun y ↦ mul_nonneg (hG.nonneg x y) (h0 y)

lemma spatialRecDepletion_le {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {lam0 : ℕ+ → S → ℝ} {M10 : ℝ} (h0 : ∀ x, 0 ≤ lam0 1 x) (hM : HasSum (lam0 1) M10)
    (x : S) : spatialRecDepletion G lam0 x ≤ B * M10 := by
  have hs : Summable fun y : S ↦ G x y * lam0 1 y :=
    (hM.summable.mul_left B).of_nonneg_of_le (fun y ↦ mul_nonneg (hG.nonneg x y) (h0 y))
      (fun y ↦ mul_le_mul_of_nonneg_right (hG.le x y) (h0 y))
  have hle := hs.tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_right (hG.le x y) (h0 y))
    (hM.summable.mul_left B)
  rwa [tsum_mul_left, hM.tsum_eq] at hle

/-- The recursive integral sequence $\lambda_t(k, x)$ defined inductively on $k \in \mathbb{N}_+$
via $\lambda_t(1, x) = e^{-t p(x)} \lambda_0(1, x)$ and the Duhamel integral of the coagulation
gain term $g_k(x, s)$ for $k \ge 2$. -/
noncomputable def spatialRecSeq (G : S → S → ℝ) (lam0 : ℕ+ → S → ℝ)
    (t : ℝ) (k : ℕ+) (x : S) : ℝ :=
  Nat.lt_wfRel.wf.fix (C := fun _ ↦ ℝ → S → ℝ) (fun n rec ↦
    if n = 0 then fun _ _ ↦ 0
    else if n = 1 then fun t x ↦ Real.exp (-t * spatialRecDepletion G lam0 x) * lam0 1 x
    else fun t x ↦
      Real.exp (-((n : ℕ) : ℝ) * t * spatialRecDepletion G lam0 x) *
          lam0 (n - 1).succPNat x +
        ∫ s in (0 : ℝ)..t,
          Real.exp (-((n : ℕ) : ℝ) * (t - s) * spatialRecDepletion G lam0 x) *
            ∑' y : S, ∑ j ∈ Finset.Ico 1 n,
              if h : j ∈ Finset.Ico 1 n then
                ((j : ℝ) / ((n : ℕ) : ℝ)) * ((j : ℝ) * (((n - j : ℕ) : ℝ))) *
                  G x y * rec j (Finset.mem_Ico.1 h).2 s x *
                  rec (n - j)
                    (by obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 h; exact Nat.sub_lt (by omega) h1)
                    s y
              else (0 : ℝ))
    (k : ℕ) t x

@[simp]
theorem spatialRecSeq_one (G : S → S → ℝ) (lam0 : ℕ+ → S → ℝ) (t : ℝ) (x : S) :
    spatialRecSeq G lam0 t 1 x = Real.exp (-t * spatialRecDepletion G lam0 x) * lam0 1 x := by
  rw [spatialRecSeq, WellFounded.fix_eq]
  simp

lemma sum_Ico_pnat_eq_nat {α : Type*} [AddCommMonoid α] (k : ℕ+) (f : ℕ → α) :
    ∑ j ∈ Finset.Ico (1 : ℕ+) k, f (j : ℕ) = ∑ j ∈ Finset.Ico 1 (k : ℕ), f j := by
  refine Finset.sum_nbij' (fun j : ℕ+ ↦ (j : ℕ)) (fun n : ℕ ↦ (n - 1).succPNat)
    (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; exact ⟨hj.1, hj.2⟩)
    (fun n hn ↦ by
      rw [Finset.mem_Ico] at hn ⊢
      refine ⟨one_le, (PNat.coe_lt_coe _ _).1 ?_⟩
      have h1 := hn.1; have h2 := hn.2; rw [Nat.succPNat_coe]; omega)
    (fun j _ ↦ PNat.coe_inj.1 (by simp [Nat.succPNat_coe]; have := j.pos; omega))
    (fun n hn ↦ by rw [Finset.mem_Ico] at hn; simp [Nat.succPNat_coe]; omega)
    (fun _ _ ↦ rfl)

theorem spatialRecSeq_of_two_le {G : S → S → ℝ} {lam0 : ℕ+ → S → ℝ} {t : ℝ} {k : ℕ+}
    (hk : 2 ≤ k) (x : S) :
    spatialRecSeq G lam0 t k x =
      Real.exp (-((k : ℕ) : ℝ) * t * spatialRecDepletion G lam0 x) * lam0 k x +
        ∫ s in (0 : ℝ)..t,
          Real.exp (-((k : ℕ) : ℝ) * (t - s) * spatialRecDepletion G lam0 x) *
            spatialCoagGain G (spatialRecSeq G lam0) s k x := by
  have hk_nat : 2 ≤ (k : ℕ) := hk
  have hn0 : (k : ℕ) ≠ 0 := by omega
  have hn1 : (k : ℕ) ≠ 1 := by omega
  have hlam : ((k : ℕ) - 1).succPNat = k :=
    PNat.coe_inj.1 (by simp [Nat.succPNat_coe]; omega)
  rw [spatialRecSeq, WellFounded.fix_eq, ite_eq_right hn0, ite_eq_right hn1, hlam]
  congr 2; ext s; congr 1
  rw [spatialCoagGain_def]
  refine tsum_congr fun y ↦ ?_
  rw [← sum_Ico_pnat_eq_nat k]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  have hj' : (j : ℕ) ∈ Finset.Ico 1 (k : ℕ) := Finset.mem_Ico.2 ⟨hj.1, hj.2⟩
  rw [dite_eq_left hj']
  have hsub : ((k - j : ℕ+) : ℕ) = (k : ℕ) - (j : ℕ) := by
    rw [PNat.sub_coe, ite_eq_left hj.2]
  simp only [spatialRecSeq, hsub]

theorem spatialRecSeq_def (G : S → S → ℝ) (lam0 : ℕ+ → S → ℝ) (t : ℝ) (k : ℕ+) (x : S) :
    spatialRecSeq G lam0 t k x =
      Real.exp (-((k : ℕ) : ℝ) * t * spatialRecDepletion G lam0 x) * lam0 k x +
        ∫ s in (0 : ℝ)..t,
          Real.exp (-((k : ℕ) : ℝ) * (t - s) * spatialRecDepletion G lam0 x) *
            spatialCoagGain G (spatialRecSeq G lam0) s k x := by
  by_cases hk : k = 1
  · subst hk; simp [spatialRecSeq_one]
  · refine spatialRecSeq_of_two_le ?_ x
    obtain ⟨n, hn⟩ := k; change 2 ≤ n; have : n ≠ 1 := fun h ↦ hk (Subtype.ext h); omega

@[simp]
theorem spatialRecSeq_zero_time (G : S → S → ℝ) (lam0 : ℕ+ → S → ℝ) (k : ℕ+) (x : S) :
    spatialRecSeq G lam0 0 k x = lam0 k x := by
  rw [spatialRecSeq_def]; simp

lemma summable_pow_mul_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    Summable fun k : ℕ ↦ (k : ℝ) ^ m * r ^ k := by
  rcases hr0.eq_or_lt with rfl | hrpos
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk; simp [zero_pow hk]
  · set q : ℝ := (1 + r) / 2
    have hq0 : 0 ≤ q := by dsimp [q]; linarith
    have hq1 : q < 1 := by dsimp [q]; linarith
    set δ : ℝ := Real.log (q / r)
    have hqr : 1 < q / r := (one_lt_div hrpos).2 (by dsimp [q]; linarith)
    have hδ : 0 < δ := Real.log_pos hqr
    have hexpδ : Real.exp δ * r = q := by
      rw [Real.exp_log (div_pos (by dsimp [q]; linarith) hrpos), div_mul_cancel₀ _ hrpos.ne']
    have hle (k : ℕ) : (k : ℝ) ^ m * r ^ k ≤ ((m.factorial : ℝ) / δ ^ m) * q ^ k := by
      have h1 := Real.pow_div_factorial_le_exp (x := δ * (k : ℝ)) (by positivity) m
      rw [mul_pow, div_le_iff₀ (by positivity)] at h1
      have h2 : (k : ℝ) ^ m ≤ ((m.factorial : ℝ) / δ ^ m) * (Real.exp δ) ^ k := by
        rw [← Real.exp_nat_mul, mul_comm (k : ℝ) δ, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ m)]
        linarith [h1]
      calc (k : ℝ) ^ m * r ^ k
          ≤ (((m.factorial : ℝ) / δ ^ m) * (Real.exp δ) ^ k) * r ^ k :=
            mul_le_mul_of_nonneg_right h2 (pow_nonneg hr0 k)
        _ = ((m.factorial : ℝ) / δ ^ m) * (Real.exp δ * r) ^ k := by rw [mul_assoc, ← mul_pow]
        _ = ((m.factorial : ℝ) / δ ^ m) * q ^ k := by rw [hexpδ]
    exact ((summable_geometric_of_lt_one hq0 hq1).mul_left _).of_nonneg_of_le
      (fun k ↦ by positivity) hle

lemma pnat_sub_lt {j k : ℕ+} (hj : j < k) : k - j < k := by
  change ((k - j : ℕ+) : ℕ) < (k : ℕ)
  rw [PNat.sub_coe, ite_eq_left hj]
  exact Nat.sub_lt k.pos j.pos

lemma spatialCoagGain_summable_and_eq {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {f : ℕ+ → S → ℝ} {k : ℕ+}
    (hnn : ∀ j : ℕ+, j < k → ∀ x, 0 ≤ f j x)
    (hsum : ∀ j : ℕ+, j < k → Summable (f j)) (x : S) :
    (Summable fun y : S ↦ ∑ j ∈ Finset.Ico (1 : ℕ+) k,
      (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
        G x y * f j x * f (k - j) y) ∧
    spatialCoagGain G (fun _ ↦ f) 0 k x =
      ∑ j ∈ Finset.Ico (1 : ℕ+) k,
        (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
          f j x * ∑' y : S, G x y * f (k - j) y := by
  have hsy (j : ℕ+) (hj : j ∈ Finset.Ico (1 : ℕ+) k) : Summable fun y : S ↦ G x y * f (k - j) y :=
    have hlt := pnat_sub_lt (Finset.mem_Ico.1 hj).2
    ((hsum (k - j) hlt).mul_left (max B 0)).of_nonneg_of_le
      (fun y ↦ mul_nonneg (hG.nonneg x y) (hnn (k - j) hlt y))
      (fun y ↦ mul_le_mul_of_nonneg_right ((hG.le x y).trans (le_max_left _ 0))
        (hnn (k - j) hlt y))
  have hsj (j : ℕ+) (hj : j ∈ Finset.Ico (1 : ℕ+) k) : Summable fun y : S ↦
      (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
        G x y * f j x * f (k - j) y := by
    refine ((hsy j hj).mul_left
      ((((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
        f j x)).congr fun y ↦ by ring
  refine ⟨summable_sum hsj, ?_⟩
  rw [spatialCoagGain_def, Summable.tsum_finsetSum hsj]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← (hsy j hj).tsum_mul_left]
  exact tsum_congr fun y ↦ by ring

lemma spatialRecSeq_inductive_package {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} {M10 : ℝ}
    (h0 : ∀ i x, 0 ≤ lam0 i x) (hmono : ∀ i x, 2 ≤ i → lam0 i x = 0)
    (hM10 : HasSum (lam0 1) M10) :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ+, (k : ℕ) = n →
      (∀ t ≥ 0, ∀ x, 0 ≤ spatialRecSeq G lam0 t k x) ∧
      (∀ T ≥ 0, ∃ U : S → ℝ, (∀ y, 0 ≤ U y) ∧ Summable U ∧
        ∀ t ∈ Icc 0 T, ∀ y, spatialRecSeq G lam0 t k y ≤ U y) ∧
      (∀ x, ContinuousOn (fun t ↦ spatialRecSeq G lam0 t k x) (Ici 0)) ∧
      (∀ t ≥ 0, Summable (fun x : S ↦ spatialRecSeq G lam0 t k x) ∧
        ∑' x : S, spatialRecSeq G lam0 t k x ≤
          M10 * (((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) / ((k : ℕ).factorial : ℝ)) *
            (B * M10 * t) ^ ((k : ℕ) - 1)) ∧
      (∀ x, ContinuousOn (fun t ↦ spatialCoagGain G (spatialRecSeq G lam0) t k x) (Ici 0)) ∧
      (∀ t ∈ Ici 0, ∀ x, HasDerivWithinAt (fun s ↦ spatialRecSeq G lam0 s k x)
        (spatialCoagGain G (spatialRecSeq G lam0) t k x -
          ((k : ℕ) : ℝ) * spatialRecDepletion G lam0 x * spatialRecSeq G lam0 t k x)
        (Ici 0) t) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn k hk_eq
    subst hk_eq
    rcases eq_or_lt_of_le hn with h1 | hk2_nat
    · have hk1 : k = 1 := Subtype.ext h1.symm
      subst hk1
      have hnn : ∀ t ≥ 0, ∀ x, 0 ≤ spatialRecSeq G lam0 t 1 x := fun t _ x ↦ by
        rw [spatialRecSeq_one]; exact mul_nonneg (Real.exp_pos _).le (h0 1 x)
      have hmaj : ∀ T ≥ 0, ∃ U : S → ℝ, (∀ y, 0 ≤ U y) ∧ Summable U ∧
          ∀ t ∈ Icc 0 T, ∀ y, spatialRecSeq G lam0 t 1 y ≤ U y := fun T _ ↦
        ⟨lam0 1, h0 1, hM10.summable, fun t ht y ↦ by
          rw [spatialRecSeq_one]
          exact mul_le_of_le_one_left (h0 1 y) (Real.exp_le_one_iff.2
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht.1)
              (spatialRecDepletion_nonneg hG (h0 1) y)))⟩
      have hcont : ∀ x, ContinuousOn (fun t ↦ spatialRecSeq G lam0 t 1 x) (Ici 0) := fun x ↦
        Continuous.continuousOn (by simp_rw [spatialRecSeq_one]; fun_prop)
      have hcay : ∀ t ≥ 0, Summable (fun x : S ↦ spatialRecSeq G lam0 t 1 x) ∧
          ∑' x : S, spatialRecSeq G lam0 t 1 x ≤
            M10 * (((1 : ℕ) : ℝ) ^ ((1 : ℕ) - 2) / ((1 : ℕ).factorial : ℝ)) *
              (B * M10 * t) ^ ((1 : ℕ) - 1) := fun t ht ↦ by
        have hle (x : S) : spatialRecSeq G lam0 t 1 x ≤ lam0 1 x := by
          rw [spatialRecSeq_one]
          exact mul_le_of_le_one_left (h0 1 x) (Real.exp_le_one_iff.2
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht)
              (spatialRecDepletion_nonneg hG (h0 1) x)))
        have hs := hM10.summable.of_nonneg_of_le (hnn t ht) hle
        exact ⟨hs, by simpa using (hs.tsum_le_tsum hle hM10.summable).trans_eq hM10.tsum_eq⟩
      have hderiv : ∀ t ∈ Ici 0, ∀ x, HasDerivWithinAt (fun s ↦ spatialRecSeq G lam0 s 1 x)
          (spatialCoagGain G (spatialRecSeq G lam0) t 1 x -
            ((1 : ℕ) : ℝ) * spatialRecDepletion G lam0 x * spatialRecSeq G lam0 t 1 x)
          (Ici 0) t := fun t _ x ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ -s * spatialRecDepletion G lam0 x)
            (-spatialRecDepletion G lam0 x) t := by
          simpa using (hasDerivAt_id t).neg.mul_const (spatialRecDepletion G lam0 x)
        refine ((hlin.exp.mul_const (lam0 1 x)).hasDerivWithinAt (s := Ici 0)
          |>.congr_of_eventuallyEq (.of_forall fun s ↦ spatialRecSeq_one G lam0 s x)
            (spatialRecSeq_one G lam0 t x)).congr_deriv ?_
        simp [spatialCoagGain_one, spatialRecSeq_one]; ring
      exact ⟨hnn, hmaj, hcont, hcay, fun _ ↦ by simp [continuousOn_const], hderiv⟩
    · have hk2 : 2 ≤ k := hk2_nat
      have ih_lt (j : ℕ+) (hj : j < k) := ih (j : ℕ) hj j.pos j rfl
      have hgain_eq (t : ℝ) (ht : 0 ≤ t) (x : S) :
          spatialCoagGain G (spatialRecSeq G lam0) t k x =
            ∑ j ∈ Finset.Ico (1 : ℕ+) k,
              (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
                spatialRecSeq G lam0 t j x *
                ∑' y : S, G x y * spatialRecSeq G lam0 t (k - j) y := by
        simpa [spatialCoagGain_def] using (spatialCoagGain_summable_and_eq hG
          (fun j hj ↦ (ih_lt j hj).1 t ht)
          (fun j hj ↦ ((ih_lt j hj).2.2.2.1 t ht).1) x).2
      have hgain_nn (t : ℝ) (ht : 0 ≤ t) (x : S) :
          0 ≤ spatialCoagGain G (spatialRecSeq G lam0) t k x := by
        rw [hgain_eq t ht x]
        exact Finset.sum_nonneg fun j hj ↦ mul_nonneg (mul_nonneg (by positivity)
          ((ih_lt j (Finset.mem_Ico.1 hj).2).1 t ht x))
          (tsum_nonneg fun y ↦ mul_nonneg (hG.nonneg x y)
            ((ih_lt (k - j) (pnat_sub_lt (Finset.mem_Ico.1 hj).2)).1 t ht y))
      have hgain_contOn (x : S) :
          ContinuousOn (fun t ↦ spatialCoagGain G (spatialRecSeq G lam0) t k x) (Ici 0) := by
        have hIcc (T : ℝ) (hT : 0 ≤ T) :
            ContinuousOn (fun t ↦ spatialCoagGain G (spatialRecSeq G lam0) t k x) (Icc 0 T) := by
          have hterm (j : ℕ+) (hj : j ∈ Finset.Ico (1 : ℕ+) k) : ContinuousOn (fun t ↦
              (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
                spatialRecSeq G lam0 t j x *
                ∑' y : S, G x y * spatialRecSeq G lam0 t (k - j) y) (Icc 0 T) := by
            have hjlt := (Finset.mem_Ico.1 hj).2
            obtain ⟨V, _, hVs, hVle⟩ := (ih_lt (k - j) (pnat_sub_lt hjlt)).2.1 T hT
            have hcont_y : ContinuousOn
                (fun t ↦ ∑' y : S, G x y * spatialRecSeq G lam0 t (k - j) y) (Icc 0 T) := by
              refine continuousOn_tsum (u := fun y ↦ max B 0 * V y)
                (fun y ↦ ((ih_lt (k - j) (pnat_sub_lt hjlt)).2.2.1 y).mono Icc_subset_Ici_self
                  |>.const_smul (G x y)) (hVs.mul_left _) fun y t ht ↦ ?_
              rw [Real.norm_of_nonneg (mul_nonneg (hG.nonneg x y)
                ((ih_lt (k - j) (pnat_sub_lt hjlt)).1 t ht.1 y))]
              exact mul_le_mul ((hG.le x y).trans (le_max_left _ _)) (hVle t ht y)
                ((ih_lt (k - j) (pnat_sub_lt hjlt)).1 t ht.1 y) (le_max_right _ _)
            exact (continuousOn_const.fun_mul
              ((ih_lt j hjlt).2.2.1 x |>.mono Icc_subset_Ici_self)).fun_mul hcont_y
          exact (continuousOn_finsetSum _ hterm).congr fun t ht ↦ hgain_eq t ht.1 x
        intro t ht
        have hlt : t < t + 1 := by linarith
        exact (hIcc (t + 1) (by linarith [mem_Ici.1 ht]) t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hlt))
            fun s hs ↦ ⟨hs.1, hs.2.le⟩)
      have hnn : ∀ t ≥ 0, ∀ x, 0 ≤ spatialRecSeq G lam0 t k x := fun t ht x ↦ by
        rw [spatialRecSeq_of_two_le hk2, hmono k x hk2, mul_zero, zero_add]
        exact intervalIntegral.integral_nonneg ht fun s hs ↦
          mul_nonneg (Real.exp_pos _).le (hgain_nn s hs.1 x)
      have hmaj : ∀ T ≥ 0, ∃ U : S → ℝ, (∀ y, 0 ≤ U y) ∧ Summable U ∧
          ∀ t ∈ Icc 0 T, ∀ y, spatialRecSeq G lam0 t k y ≤ U y := by
        intro T hT
        choose U hU0 hUs hUle using fun j : {j : ℕ+ // j < k} ↦ (ih_lt j.1 j.2).2.1 T hT
        let C (j : ℕ+) : ℝ := M10 * (((k - j : ℕ+) : ℕ) : ℝ) ^ (((k - j : ℕ+) : ℕ) - 2) /
            (((k - j : ℕ+) : ℕ).factorial : ℝ) * (max B 0 * M10 * T) ^ (((k - j : ℕ+) : ℕ) - 1)
        let maj : S → ℝ := fun y ↦ T * ∑ j ∈ (Finset.Ico (1 : ℕ+) k).attach,
          (((j.1 : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j.1 : ℕ) : ℝ) * (((k - j.1 : ℕ+) : ℕ) : ℝ)) *
            max B 0 * C j.1 * U ⟨j.1, (Finset.mem_Ico.1 j.2).2⟩ y
        have hM0 : 0 ≤ M10 := hM10.nonneg fun x ↦ h0 1 x
        have hC_nn (j : ℕ+) : 0 ≤ C j := by dsimp [C]; positivity
        refine ⟨maj, fun y ↦ mul_nonneg hT (Finset.sum_nonneg
            fun (j : {x // x ∈ Finset.Ico 1 k}) _ ↦
              mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (le_max_right _ _))
                (hC_nn j.1)) (hU0 ⟨j.1, (Finset.mem_Ico.1 j.2).2⟩ y)),
            ?_, fun t ht y ↦ ?_⟩
        · refine ((summable_sum (s := (Finset.Ico (1 : ℕ+) k).attach)
              fun (j : {x // x ∈ Finset.Ico (1 : ℕ+) k}) _ ↦
                (hUs ⟨j.1, (Finset.mem_Ico.1 j.2).2⟩).mul_left
                  (T * ((((j.1 : ℕ) : ℝ) / ((k : ℕ) : ℝ)) *
                    (((j.1 : ℕ) : ℝ) * (((k - j.1 : ℕ+) : ℕ) : ℝ)) * max B 0 * C j.1))).congr
            fun y ↦ ?_)
          simp only [maj, Finset.mul_sum]
          exact Finset.sum_congr rfl fun (j : {x // x ∈ Finset.Ico (1 : ℕ+) k}) _ ↦ by ring
        · rw [spatialRecSeq_of_two_le hk2, hmono k y hk2, mul_zero, zero_add]
          have hc2T : ContinuousOn (fun s ↦ spatialCoagGain G (spatialRecSeq G lam0) s k y)
              (Icc 0 T) := (hgain_contOn y).mono (fun _ h ↦ h.1)
          have hle_int : ∫ s in (0 : ℝ)..t,
                Real.exp (-((k : ℕ) : ℝ) * (t - s) * spatialRecDepletion G lam0 y) *
                  spatialCoagGain G (spatialRecSeq G lam0) s k y ≤
              ∫ s in (0 : ℝ)..T, spatialCoagGain G (spatialRecSeq G lam0) s k y := by
            have hc1 : ContinuousOn (fun s ↦
                Real.exp (-((k : ℕ) : ℝ) * (t - s) * spatialRecDepletion G lam0 y) *
                  spatialCoagGain G (spatialRecSeq G lam0) s k y) (Icc 0 t) :=
              (Continuous.continuousOn (by fun_prop)).fun_mul
                (hc2T.mono (Icc_subset_Icc_right ht.2))
            have h0exp (s : ℝ) (hs : s ∈ Icc 0 t) :
                Real.exp (-((k : ℕ) : ℝ) * (t - s) * spatialRecDepletion G lam0 y) *
                  spatialCoagGain G (spatialRecSeq G lam0) s k y ≤
                  spatialCoagGain G (spatialRecSeq G lam0) s k y := by
              refine mul_le_of_le_one_left (hgain_nn s hs.1 y) (Real.exp_le_one_iff.2 ?_)
              have h1 : 0 ≤ ((k : ℕ) : ℝ) * (t - s) * spatialRecDepletion G lam0 y :=
                mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hs.2))
                  (spatialRecDepletion_nonneg hG (h0 1) y)
              linarith
            refine (intervalIntegral.integral_mono_on ht.1 (hc1.intervalIntegrable_of_Icc ht.1)
              ((hc2T.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
              h0exp).trans
              (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
                (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
                  hgain_nn s hs.1.le y)
                (hc2T.intervalIntegrable_of_Icc hT))
          refine hle_int.trans ?_
          have hg_le (s : ℝ) (hs : s ∈ Icc 0 T) :
              spatialCoagGain G (spatialRecSeq G lam0) s k y ≤
                ∑ j ∈ (Finset.Ico (1 : ℕ+) k).attach,
                  (((j.1 : ℕ) : ℝ) / ((k : ℕ) : ℝ)) *
                    (((j.1 : ℕ) : ℝ) * (((k - j.1 : ℕ+) : ℕ) : ℝ)) *
                    max B 0 * C j.1 * U ⟨j.1, (Finset.mem_Ico.1 j.2).2⟩ y := by
            rw [hgain_eq s hs.1 y, ← Finset.sum_attach (Finset.Ico (1 : ℕ+) k)]
            refine Finset.sum_le_sum fun ⟨j, hj⟩ _ ↦ ?_
            have hjlt := (Finset.mem_Ico.1 hj).2
            have hsum_kj := ((ih_lt (k - j) (pnat_sub_lt hjlt)).2.2.2.1 s hs.1).1
            have hsy : Summable fun z : S ↦ G y z * spatialRecSeq G lam0 s (k - j) z :=
              (hsum_kj.mul_left (max B 0)).of_nonneg_of_le
                (fun z ↦ mul_nonneg (hG.nonneg y z) ((ih_lt _ (pnat_sub_lt hjlt)).1 s hs.1 z))
                (fun z ↦ mul_le_mul_of_nonneg_right ((hG.le y z).trans (le_max_left _ 0))
                  ((ih_lt _ (pnat_sub_lt hjlt)).1 s hs.1 z))
            have hy_le : ∑' z : S, G y z * spatialRecSeq G lam0 s (k - j) z ≤ max B 0 * C j := by
              have hts := hsy.tsum_le_tsum (fun z ↦ mul_le_mul_of_nonneg_right
                ((hG.le y z).trans (le_max_left _ 0)) ((ih_lt _ (pnat_sub_lt hjlt)).1 s hs.1 z))
                (hsum_kj.mul_left (max B 0))
              rw [tsum_mul_left] at hts
              refine hts.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ 0))
              have hcb := ((ih_lt _ (pnat_sub_lt hjlt)).2.2.2.1 s hs.1).2
              rcases isEmpty_or_nonempty S with hS | hS
              · simp [C, hM10.unique hasSum_empty]
              · rw [max_eq_left hG.nonneg_bound] at *
                refine hcb.trans ?_
                have hBmax : max B 0 = B := max_eq_left hG.nonneg_bound
                simp only [C, hBmax, ← mul_div_assoc]
                have hs_nn : 0 ≤ B * M10 * s := mul_nonneg (mul_nonneg hG.nonneg_bound hM0) hs.1
                have hTs : B * M10 * s ≤ B * M10 * T :=
                  mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hG.nonneg_bound hM0)
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_nn hTs _) (by positivity)
            have hnn1 : 0 ≤ (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) *
                (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) := by positivity
            have hnn2 : 0 ≤ ∑' z : S, G y z * spatialRecSeq G lam0 s (k - j) z :=
              tsum_nonneg fun z ↦ mul_nonneg (hG.nonneg y z)
                ((ih_lt _ (pnat_sub_lt hjlt)).1 s hs.1 z)
            calc (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
                  spatialRecSeq G lam0 s j y * ∑' z : S, G y z * spatialRecSeq G lam0 s (k - j) z
                ≤ (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) *
                    (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
                    U ⟨j, hjlt⟩ y * (max B 0 * C j) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (hUle ⟨j, hjlt⟩ s hs y) hnn1) hy_le hnn2
                    (mul_nonneg hnn1 (hU0 ⟨j, hjlt⟩ y))
              _ = _ := by ring
          have hint_le := intervalIntegral.integral_mono_on (μ := volume) hT
            (hc2T.intervalIntegrable_of_Icc hT) intervalIntegrable_const hg_le
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
          exact hint_le.trans_eq (by dsimp [maj])
      have hcont : ∀ x, ContinuousOn (fun t ↦ spatialRecSeq G lam0 t k x) (Ici 0) := fun x ↦ by
        have hfact (t : ℝ) : spatialRecSeq G lam0 t k x =
            Real.exp (-((k : ℕ) : ℝ) * t * spatialRecDepletion G lam0 x) *
              ∫ s in (0 : ℝ)..t, Real.exp (((k : ℕ) : ℝ) * s * spatialRecDepletion G lam0 x) *
                spatialCoagGain G (spatialRecSeq G lam0) s k x := by
          rw [spatialRecSeq_of_two_le hk2, hmono k x hk2, mul_zero, zero_add,
            ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun s _ ↦ by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        have hIcc (T : ℝ) (hT : 0 ≤ T) :
            ContinuousOn (fun t ↦ spatialRecSeq G lam0 t k x) (Icc 0 T) := by
          have hc : ContinuousOn (fun s ↦
              Real.exp (((k : ℕ) : ℝ) * s * spatialRecDepletion G lam0 x) *
                spatialCoagGain G (spatialRecSeq G lam0) s k x) (Icc 0 T) :=
            (Continuous.continuousOn (by fun_prop)).fun_mul
              ((hgain_contOn x).mono Icc_subset_Ici_self)
          have hint_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t,
              Real.exp (((k : ℕ) : ℝ) * s * spatialRecDepletion G lam0 x) *
                spatialCoagGain G (spatialRecSeq G lam0) s k x) (Icc 0 T) := by
            have hint : IntegrableOn (fun s ↦
                Real.exp (((k : ℕ) : ℝ) * s * spatialRecDepletion G lam0 x) *
                  spatialCoagGain G (spatialRecSeq G lam0) s k x) (uIcc 0 T) := by
              rw [uIcc_of_le hT]; exact hc.integrableOn_Icc
            simpa [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hint
          have hexp_c : ContinuousOn
              (fun t : ℝ ↦ Real.exp (-((k : ℕ) : ℝ) * t * spatialRecDepletion G lam0 x))
              (Icc 0 T) :=
            Continuous.continuousOn (by fun_prop)
          exact (hexp_c.fun_mul hint_cont).congr fun t _ ↦ hfact t
        intro t ht
        have hlt : t < t + 1 := by linarith
        exact (hIcc (t + 1) (by linarith [mem_Ici.1 ht]) t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hlt))
            fun s hs ↦ ⟨hs.1, hs.2.le⟩)
      have hcay : ∀ t ≥ 0, Summable (fun x : S ↦ spatialRecSeq G lam0 t k x) ∧
          ∑' x : S, spatialRecSeq G lam0 t k x ≤
            M10 * (((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) / ((k : ℕ).factorial : ℝ)) *
              (B * M10 * t) ^ ((k : ℕ) - 1) := fun t ht ↦ by
        have hM0 : 0 ≤ M10 := hM10.nonneg fun x ↦ h0 1 x
        rcases isEmpty_or_nonempty S with hS | hS
        · simp [summable_empty, tsum_empty, hM10.unique hasSum_empty]
        · have hB0 : 0 ≤ B := hG.nonneg_bound
          set Ck : ℝ := M10 * (B * M10) ^ ((k : ℕ) - 1) * (((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) /
              (((k : ℕ) : ℝ) * (((k : ℕ) - 2).factorial : ℝ)))
          have hfin (F : Finset S) : ∑ x ∈ F, spatialRecSeq G lam0 t k x ≤
              M10 * (((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) / ((k : ℕ).factorial : ℝ)) *
                (B * M10 * t) ^ ((k : ℕ) - 1) := by
            have hle_x (x : S) : spatialRecSeq G lam0 t k x ≤
                ∫ s in (0 : ℝ)..t, spatialCoagGain G (spatialRecSeq G lam0) s k x := by
              rw [spatialRecSeq_of_two_le hk2, hmono k x hk2, mul_zero, zero_add]
              have hc2 : ContinuousOn
                  (fun s ↦ spatialCoagGain G (spatialRecSeq G lam0) s k x) (Icc 0 t) :=
                (hgain_contOn x).mono Icc_subset_Ici_self
              have hc1 : ContinuousOn (fun s ↦
                  Real.exp (-((k : ℕ) : ℝ) * (t - s) * spatialRecDepletion G lam0 x) *
                    spatialCoagGain G (spatialRecSeq G lam0) s k x) (Icc 0 t) :=
                (Continuous.continuousOn (by fun_prop)).fun_mul hc2
              exact intervalIntegral.integral_mono_on ht (hc1.intervalIntegrable_of_Icc ht)
                (hc2.intervalIntegrable_of_Icc ht) fun s hs ↦
                mul_le_of_le_one_left (hgain_nn s hs.1 x) (Real.exp_le_one_iff.2
                  (mul_nonpos_of_nonpos_of_nonneg
                    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _))
                      (sub_nonneg.2 hs.2)) (spatialRecDepletion_nonneg hG (h0 1) x)))
            have hsum_int :
                ∑ x ∈ F, ∫ s in (0 : ℝ)..t, spatialCoagGain G (spatialRecSeq G lam0) s k x =
                  ∫ s in (0 : ℝ)..t, ∑ x ∈ F, spatialCoagGain G (spatialRecSeq G lam0) s k x :=
              (intervalIntegral.integral_finsetSum fun x _ ↦
                ((hgain_contOn x).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht).symm
            have hsum_le (s : ℝ) (hs : s ∈ Icc 0 t) :
                ∑ x ∈ F, spatialCoagGain G (spatialRecSeq G lam0) s k x ≤
                  Ck * s ^ ((k : ℕ) - 2) := by
              have hF_j (j : ℕ+) (hj : j ∈ Finset.Ico (1 : ℕ+) k) :
                  ∑ x ∈ F, (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) *
                      (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
                      spatialRecSeq G lam0 s j x *
                      ∑' y : S, G x y * spatialRecSeq G lam0 s (k - j) y ≤
                    (M10 * (B * M10) ^ ((k : ℕ) - 1) / ((k : ℕ) : ℝ)) *
                      ((((j : ℕ) : ℝ) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) *
                        ((((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ ((k : ℕ) - (j : ℕ) - 1) /
                          (((k : ℕ) - (j : ℕ)).factorial : ℝ))) * s ^ ((k : ℕ) - 2) := by
                have hjlt := (Finset.mem_Ico.1 hj).2
                have hkjlt := pnat_sub_lt hjlt
                have hy_le (x : S) : ∑' y : S, G x y * spatialRecSeq G lam0 s (k - j) y ≤
                    B * ∑' y : S, spatialRecSeq G lam0 s (k - j) y := by
                  have hskj := ((ih_lt _ hkjlt).2.2.2.1 s hs.1).1
                  have hsy : Summable fun y : S ↦ G x y * spatialRecSeq G lam0 s (k - j) y :=
                    (hskj.mul_left B).of_nonneg_of_le
                      (fun y ↦ mul_nonneg (hG.nonneg x y) ((ih_lt _ hkjlt).1 s hs.1 y))
                      (fun y ↦ mul_le_mul_of_nonneg_right (hG.le x y)
                        ((ih_lt _ hkjlt).1 s hs.1 y))
                  have hle := hsy.tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_right (hG.le x y)
                    ((ih_lt _ hkjlt).1 s hs.1 y)) (hskj.mul_left B)
                  rwa [tsum_mul_left] at hle
                have hF_le : ∑ x ∈ F, (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) *
                      (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
                      spatialRecSeq G lam0 s j x *
                      ∑' y : S, G x y * spatialRecSeq G lam0 s (k - j) y ≤
                    ∑ x ∈ F, (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) *
                      (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
                      spatialRecSeq G lam0 s j x *
                      (B * ∑' y : S, spatialRecSeq G lam0 s (k - j) y) :=
                  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hy_le x)
                    (mul_nonneg (by positivity) ((ih_lt j hjlt).1 s hs.1 x))
                refine hF_le.trans ?_
                rw [← Finset.sum_mul, ← Finset.mul_sum]
                have hb1 := (((ih_lt j hjlt).2.2.2.1 s hs.1).1.sum_le_tsum F
                  (fun x _ ↦ (ih_lt j hjlt).1 s hs.1 x)).trans ((ih_lt j hjlt).2.2.2.1 s hs.1).2
                have hb2 := ((ih_lt _ hkjlt).2.2.2.1 s hs.1).2
                have hkj_nat : ((k - j : ℕ+) : ℕ) = (k : ℕ) - (j : ℕ) := by
                  rw [PNat.sub_coe, ite_eq_left hjlt]
                have hFx_nn : 0 ≤ ∑ x ∈ F, spatialRecSeq G lam0 s j x :=
                  Finset.sum_nonneg fun x _ ↦ (ih_lt j hjlt).1 s hs.1 x
                have hB_nn : 0 ≤ B * ∑' y : S, spatialRecSeq G lam0 s (k - j) y :=
                  mul_nonneg hB0 (tsum_nonneg fun y ↦ (ih_lt _ hkjlt).1 s hs.1 y)
                have hs0 : 0 ≤ s := hs.1
                have hk2n : 2 ≤ (k : ℕ) := hk2
                have hmul : (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) *
                      (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
                      (∑ x ∈ F, spatialRecSeq G lam0 s j x) *
                      (B * ∑' y : S, spatialRecSeq G lam0 s (k - j) y) ≤
                    (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) *
                        (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
                      (M10 * (((j : ℕ) : ℝ) ^ ((j : ℕ) - 2) / ((j : ℕ).factorial : ℝ)) *
                        (B * M10 * s) ^ ((j : ℕ) - 1)) *
                      (B * (M10 * ((((k - j : ℕ+) : ℕ) : ℝ) ^ (((k - j : ℕ+) : ℕ) - 2) /
                        (((k - j : ℕ+) : ℕ).factorial : ℝ)) *
                        (B * M10 * s) ^ (((k - j : ℕ+) : ℕ) - 1))) := by gcongr
                refine hmul.trans_eq ?_
                rw [hkj_nat]
                have hj1' : 1 ≤ (j : ℕ) := j.pos
                have hjlt' : (j : ℕ) < (k : ℕ) := hjlt
                have hj_pow : ((j : ℕ) : ℝ) ^ 2 * ((j : ℕ) : ℝ) ^ ((j : ℕ) - 2) =
                    ((j : ℕ) : ℝ) ^ (j : ℕ) := by
                  rcases eq_or_lt_of_le hj1' with hj1 | hj2
                  · simp [← hj1]
                  · rw [← pow_add, show 2 + ((j : ℕ) - 2) = (j : ℕ) by omega]
                have hcast : (((k : ℕ) - (j : ℕ) : ℕ) : ℝ) = ((k : ℕ) : ℝ) - ((j : ℕ) : ℝ) :=
                  Nat.cast_sub hjlt.le
                have hkj_pow : (((k : ℕ) - (j : ℕ) : ℕ) : ℝ) *
                      (((k : ℕ) - (j : ℕ) : ℕ) : ℝ) ^ ((k : ℕ) - (j : ℕ) - 2) =
                    (((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ ((k : ℕ) - (j : ℕ) - 1) := by
                  rcases eq_or_lt_of_le (by omega : 1 ≤ (k : ℕ) - (j : ℕ)) with hkj1 | hkj2
                  · rw [← hcast, ← hkj1]; simp
                  · rw [← hcast, mul_comm, ← pow_succ,
                      show (k : ℕ) - (j : ℕ) - 2 + 1 = (k : ℕ) - (j : ℕ) - 1 by omega]
                have hBM : (B * M10 * s) ^ ((j : ℕ) - 1) *
                      (B * M10 * s) ^ ((k : ℕ) - (j : ℕ) - 1) =
                    (B * M10) ^ ((k : ℕ) - 2) * s ^ ((k : ℕ) - 2) := by
                  rw [← pow_add,
                    show ((j : ℕ) - 1) + ((k : ℕ) - (j : ℕ) - 1) = (k : ℕ) - 2 by omega, mul_pow]
                have hkpow' : (B * M10) ^ ((k : ℕ) - 1) =
                    (B * M10) * (B * M10) ^ ((k : ℕ) - 2) := by
                  rw [← pow_succ', show ((k : ℕ) - 2) + 1 = (k : ℕ) - 1 by omega]
                calc (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) *
                      (((j : ℕ) : ℝ) * (((k : ℕ) - (j : ℕ) : ℕ) : ℝ)) *
                      (M10 * (((j : ℕ) : ℝ) ^ ((j : ℕ) - 2) / ((j : ℕ).factorial : ℝ)) *
                        (B * M10 * s) ^ ((j : ℕ) - 1)) *
                      (B * (M10 * ((((k : ℕ) - (j : ℕ) : ℕ) : ℝ) ^ ((k : ℕ) - (j : ℕ) - 2) /
                        (((k : ℕ) - (j : ℕ)).factorial : ℝ)) *
                        (B * M10 * s) ^ ((k : ℕ) - (j : ℕ) - 1)))
                    = (M10 * (B * M10) / ((k : ℕ) : ℝ)) *
                        (((((j : ℕ) : ℝ) ^ 2 * ((j : ℕ) : ℝ) ^ ((j : ℕ) - 2)) /
                          ((j : ℕ).factorial : ℝ)) *
                        ((((((k : ℕ) - (j : ℕ) : ℕ) : ℝ) *
                          (((k : ℕ) - (j : ℕ) : ℕ) : ℝ) ^ ((k : ℕ) - (j : ℕ) - 2))) /
                          (((k : ℕ) - (j : ℕ)).factorial : ℝ))) *
                        ((B * M10 * s) ^ ((j : ℕ) - 1) *
                          (B * M10 * s) ^ ((k : ℕ) - (j : ℕ) - 1)) := by ring
                  _ = (M10 * (B * M10) / ((k : ℕ) : ℝ)) *
                        ((((j : ℕ) : ℝ) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) *
                          ((((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ ((k : ℕ) - (j : ℕ) - 1) /
                            (((k : ℕ) - (j : ℕ)).factorial : ℝ))) *
                        ((B * M10) ^ ((k : ℕ) - 2) * s ^ ((k : ℕ) - 2)) := by
                      rw [hj_pow, hkj_pow, hBM]
                  _ = (M10 * ((B * M10) * (B * M10) ^ ((k : ℕ) - 2)) / ((k : ℕ) : ℝ)) *
                        ((((j : ℕ) : ℝ) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) *
                          ((((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ ((k : ℕ) - (j : ℕ) - 1) /
                            (((k : ℕ) - (j : ℕ)).factorial : ℝ))) * s ^ ((k : ℕ) - 2) := by
                      ring
                  _ = _ := by rw [← hkpow']
              simp_rw [hgain_eq s hs.1]
              rw [Finset.sum_comm]
              refine (Finset.sum_le_sum hF_j).trans_eq ?_
              rw [← Finset.sum_mul, ← Finset.mul_sum]
              have hconv : ∑ i ∈ Finset.Ico (1 : ℕ+) k,
                    (((i : ℕ) : ℝ) ^ (i : ℕ) / ((i : ℕ).factorial : ℝ)) *
                      ((((k : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ^ ((k : ℕ) - (i : ℕ) - 1) /
                        (((k : ℕ) - (i : ℕ)).factorial : ℝ)) =
                  ((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) / (((k : ℕ) - 2).factorial : ℝ) :=
                (sum_Ico_pnat_eq_nat k (fun j ↦ ((j : ℝ) ^ j / (j.factorial : ℝ)) *
                  ((((k : ℕ) : ℝ) - (j : ℝ)) ^ ((k : ℕ) - j - 1) /
                    (((k : ℕ) - j).factorial : ℝ)))).trans (cayley_tree_conv hk2)
              rw [hconv]
              simp only [Ck]; ring
            have hint_F := intervalIntegral.integral_mono_on (μ := volume) ht
              ((continuousOn_finsetSum _ fun x _ ↦
                (hgain_contOn x).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
              (Continuous.intervalIntegrable (by fun_prop) _ _) hsum_le
            have hint_eval : ∫ s in (0 : ℝ)..t, Ck * s ^ ((k : ℕ) - 2) =
                M10 * (((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) / ((k : ℕ).factorial : ℝ)) *
                  (B * M10 * t) ^ ((k : ℕ) - 1) := by
              have hk2n : 2 ≤ (k : ℕ) := hk2
              rw [intervalIntegral.integral_const_mul, integral_pow,
                zero_pow (Nat.succ_ne_zero _), sub_zero,
                show ((k : ℕ) - 2) + 1 = (k : ℕ) - 1 by omega, mul_pow]
              have hfac : ((k : ℕ).factorial : ℝ) =
                  ((k : ℕ) : ℝ) * (((k : ℕ) : ℝ) - 1) * (((k : ℕ) - 2).factorial : ℝ) := by
                have h1 := (Nat.mul_factorial_pred (by omega : (k : ℕ) ≠ 0)).symm
                have h2 := (Nat.mul_factorial_pred (by omega : (k : ℕ) - 1 ≠ 0)).symm
                rw [show (k : ℕ) - 1 - 1 = (k : ℕ) - 2 by omega] at h2
                have hnat : ((k : ℕ).factorial : ℝ) = ((k : ℕ) : ℝ) *
                    ((((k : ℕ) - 1 : ℕ) : ℝ) * (((k : ℕ) - 2).factorial : ℝ)) := by
                  exact_mod_cast h1.trans (congrArg ((k : ℕ) * ·) h2)
                rw [hnat, Nat.cast_sub (by omega : 1 ≤ (k : ℕ)), Nat.cast_one]; ring
              have hk1 : (((k : ℕ) - 2 : ℕ) : ℝ) + 1 = ((k : ℕ) : ℝ) - 1 := by
                rw [Nat.cast_sub hk2n, Nat.cast_two]; ring
              have hk1_ne : ((k : ℕ) : ℝ) - 1 ≠ 0 := by
                have : (2 : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hk2n
                linarith
              have hk_ne : ((k : ℕ) : ℝ) ≠ 0 := by positivity
              have hfac_ne : (((k : ℕ) - 2).factorial : ℝ) ≠ 0 := by positivity
              rw [hk1]; simp only [Ck]; rw [hfac]; field_simp
            exact ((Finset.sum_le_sum fun x _ ↦ hle_x x).trans_eq hsum_int).trans
              (hint_F.trans_eq hint_eval)
          exact ⟨summable_of_sum_le (fun x ↦ hnn t ht x) hfin,
            Real.tsum_le_of_sum_le (fun x ↦ hnn t ht x) hfin⟩
      have hderiv : ∀ t ∈ Ici 0, ∀ x, HasDerivWithinAt (fun s ↦ spatialRecSeq G lam0 s k x)
          (spatialCoagGain G (spatialRecSeq G lam0) t k x -
            ((k : ℕ) : ℝ) * spatialRecDepletion G lam0 x * spatialRecSeq G lam0 t k x)
          (Ici 0) t := fun t ht x ↦ by
        have hfact (s : ℝ) : spatialRecSeq G lam0 s k x =
            Real.exp (-((k : ℕ) : ℝ) * s * spatialRecDepletion G lam0 x) *
              ∫ r in (0 : ℝ)..s, Real.exp (((k : ℕ) : ℝ) * r * spatialRecDepletion G lam0 x) *
                spatialCoagGain G (spatialRecSeq G lam0) r k x := by
          rw [spatialRecSeq_of_two_le hk2, hmono k x hk2, mul_zero, zero_add,
            ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun r _ ↦ by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        have hg_cont : ContinuousOn (fun r ↦
            Real.exp (((k : ℕ) : ℝ) * r * spatialRecDepletion G lam0 x) *
              spatialCoagGain G (spatialRecSeq G lam0) r k x) (Ici 0) :=
          (Continuous.continuousOn (by fun_prop)).fun_mul (hgain_contOn x)
        have hint_deriv : HasDerivWithinAt (fun s ↦ ∫ r in (0 : ℝ)..s,
              Real.exp (((k : ℕ) : ℝ) * r * spatialRecDepletion G lam0 x) *
                spatialCoagGain G (spatialRecSeq G lam0) r k x)
            (Real.exp (((k : ℕ) : ℝ) * t * spatialRecDepletion G lam0 x) *
              spatialCoagGain G (spatialRecSeq G lam0) t k x) (Ici 0) t := by
          rcases eq_or_lt_of_le (mem_Ici.1 ht) with rfl | htpos
          · exact intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi 0)
              ((hg_cont.mono (t := Icc 0 0) (fun _ h ↦ h.1)).intervalIntegrable_of_Icc le_rfl)
              ((hg_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
                measurableSet_Ioi 0)
              ((hg_cont 0 ht).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
          · exact (intervalIntegral.integral_hasDerivAt_right
              ((hg_cont.mono (t := Icc 0 t) (fun _ h ↦ h.1)).intervalIntegrable_of_Icc htpos.le)
              ((hg_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t htpos)
              (hg_cont.continuousAt (Ici_mem_nhds htpos))).hasDerivWithinAt
        have hexp_deriv : HasDerivWithinAt
            (fun s ↦ Real.exp (-((k : ℕ) : ℝ) * s * spatialRecDepletion G lam0 x))
            (-((k : ℕ) : ℝ) * spatialRecDepletion G lam0 x *
              Real.exp (-((k : ℕ) : ℝ) * t * spatialRecDepletion G lam0 x)) (Ici 0) t := by
          have hlin : HasDerivAt (fun s : ℝ ↦ -((k : ℕ) : ℝ) * s * spatialRecDepletion G lam0 x)
              (-((k : ℕ) : ℝ) * spatialRecDepletion G lam0 x) t := by
            simpa [mul_assoc] using ((hasDerivAt_id t).const_mul (-((k : ℕ) : ℝ))).mul_const
              (spatialRecDepletion G lam0 x)
          exact (hlin.exp.hasDerivWithinAt (s := Ici 0)).congr_deriv (by ring)
        have hd : HasDerivWithinAt (fun s ↦ spatialRecSeq G lam0 s k x)
            ((-((k : ℕ) : ℝ) * spatialRecDepletion G lam0 x *
                Real.exp (-((k : ℕ) : ℝ) * t * spatialRecDepletion G lam0 x)) *
                (∫ r in (0 : ℝ)..t,
                  Real.exp (((k : ℕ) : ℝ) * r * spatialRecDepletion G lam0 x) *
                    spatialCoagGain G (spatialRecSeq G lam0) r k x) +
              Real.exp (-((k : ℕ) : ℝ) * t * spatialRecDepletion G lam0 x) *
                (Real.exp (((k : ℕ) : ℝ) * t * spatialRecDepletion G lam0 x) *
                  spatialCoagGain G (spatialRecSeq G lam0) t k x)) (Ici 0) t :=
          (hexp_deriv.fun_mul hint_deriv).congr (fun s _ ↦ hfact s) (hfact t)
        refine hd.congr_deriv ?_
        have hexp1 :
            Real.exp (-((k : ℕ) : ℝ) * t * spatialRecDepletion G lam0 x) *
              (Real.exp (((k : ℕ) : ℝ) * t * spatialRecDepletion G lam0 x) *
                spatialCoagGain G (spatialRecSeq G lam0) t k x) =
              spatialCoagGain G (spatialRecSeq G lam0) t k x := by
          rw [← mul_assoc, ← Real.exp_add,
            show -((k : ℕ) : ℝ) * t * spatialRecDepletion G lam0 x +
              ((k : ℕ) : ℝ) * t * spatialRecDepletion G lam0 x = 0 by ring,
            Real.exp_zero, one_mul]
        rw [hfact t, hexp1]
        ring
      exact ⟨hnn, hmaj, hcont, hcay, hgain_contOn, hderiv⟩

/-- **Cayley tree mass bound.** For a monodisperse unit-mass initial datum $\lambda_0$ and
bounded nonnegative kernel $0 \le G \le B$, the recursive sequence satisfies $\lambda_t(k, x) \ge 0$
and $\sum_{x \in S} \lambda_t(k, x) \le \frac{k^{k - 2}}{k!} (B t)^{k - 1}$ for all $k \ge 1$
and $t \ge 0$. -/
theorem spatialRecSeq_cayley_bound {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (hIC : IsMonodisperseIC lam0)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ+) :
    (∀ x, 0 ≤ spatialRecSeq G lam0 t k x) ∧
      Summable (fun x : S ↦ spatialRecSeq G lam0 t k x) ∧
      ∑' x : S, spatialRecSeq G lam0 t k x ≤
        ((k : ℝ) ^ ((k : ℕ) - 2) / ((k : ℕ).factorial : ℝ)) * (B * t) ^ ((k : ℕ) - 1) := by
  have hp := spatialRecSeq_inductive_package hG hIC.nonneg (fun i x hi ↦ hIC.eq_zero_of_two_le hi x)
    hIC.hasSum_global (k : ℕ) k.pos k rfl
  refine ⟨hp.1 t ht, ?_⟩
  simpa [hIC.tsum_one_eq_one] using hp.2.2.2.1 t ht

end RecursiveAndBorelTanner

end Coagulation
