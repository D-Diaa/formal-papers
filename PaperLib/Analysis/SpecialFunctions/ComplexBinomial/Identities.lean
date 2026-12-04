module

public import PaperLib.Analysis.SpecialFunctions.ComplexBinomial.Harmonic

/-!
# Batır–Sofo and Frisch Binomial-Harmonic Identities

This module establishes the Batır–Sofo and Frisch binomial-harmonic summation identities on
`Ring.choose`, `Complex.gammaChoose`, and `Complex.harmonic`, following:
* the first and second binomial-harmonic identities of Batır and Sofo via complex differentiation of
  `Ring.choose`;
* Frisch's alternating binomial sum identity over `Complex.gammaChoose` together with its parameter
  derivatives in both arguments.

## Main declarations

- `Complex.sum_range_ringChoose_div_sub`, `Complex.hasDerivAt_ringChoose_eq_sum`,
  `Complex.sum_range_neg_one_pow_div_sub_mul_ringChoose`,
  `Complex.sum_range_neg_one_pow_div_sub_mul_ringChoose_succ`,
  `Complex.sum_Icc_neg_one_pow_mul_harmonic_div`: Batır–Sofo identities and shifted harmonic form
- `Complex.sum_range_neg_one_pow_choose_div_gammaChoose`,
  `Complex.sum_range_neg_one_pow_choose_mul_harmonic_sub_div_gammaChoose`,
  `Complex.sum_range_neg_one_pow_choose_mul_harmonic_sub_div_gammaChoose_right`: Frisch's
  identity and its derivatives with respect to upper and lower parameters
-/

@[expose] public section

open Finset
open scoped Nat Topology

/-! ### Batır–Sofo Identities via Differentiation of `Ring.choose` -/

namespace Complex

private lemma sum_Ico_one_inv_mul_sub (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ Ico 1 m, ((i : ℂ) * ((m : ℂ) - (i : ℂ)))⁻¹ =
      2 * (_root_.harmonic (m - 1) : ℂ) / (m : ℂ) := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · simp
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hsplit : ∀ i ∈ Ico 1 m,
      ((i : ℂ) * ((m : ℂ) - (i : ℂ)))⁻¹ = ((i : ℂ)⁻¹ + ((m : ℂ) - (i : ℂ))⁻¹) / (m : ℂ) := by
    intro i hi
    rw [mem_Ico] at hi
    have hi_ne : (i : ℂ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
    have hmi_ne : (m : ℂ) - (i : ℂ) ≠ 0 := by
      have : ((m - i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m - i ≠ 0)
      simpa [Nat.cast_sub hi.2.le] using this
    field_simp [hm_ne, hi_ne, hmi_ne]
    ring
  rw [sum_congr rfl hsplit, ← sum_div, sum_add_distrib]
  have hharm : ∑ i ∈ Ico 1 m, (i : ℂ)⁻¹ = (_root_.harmonic (m - 1) : ℂ) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [add_tsub_cancel_right]
    clear hm2 hm_ne hsplit
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : 1 ≤ d + 1 := by omega
      rw [Finset.sum_Ico_succ_top h1, ih h1, _root_.harmonic_succ, Rat.cast_add, Rat.cast_inv,
        Rat.cast_natCast]
  have hrefl : ∑ i ∈ Ico 1 m, ((m : ℂ) - (i : ℂ))⁻¹ = ∑ i ∈ Ico 1 m, (i : ℂ)⁻¹ := by
    have hrange1 : ∑ i ∈ Ico 1 m, ((m : ℂ) - (i : ℂ))⁻¹ =
        ∑ j ∈ range (m - 1), ((m : ℂ) - ((j + 1 : ℕ) : ℂ))⁻¹ := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [add_comm 1 j]
    have hrange2 : ∑ i ∈ Ico 1 m, (i : ℂ)⁻¹ =
        ∑ j ∈ range (m - 1), ((j + 1 : ℕ) : ℂ)⁻¹ := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [add_comm 1 j]
    rw [hrange1, hrange2, ← sum_range_reflect (fun j ↦ ((j + 1 : ℕ) : ℂ)⁻¹) (m - 1)]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < m - 1 := mem_range.mp hj
    have hcast : ((m - 1 - 1 - j + 1 : ℕ) : ℂ) = (m : ℂ) - ((j + 1 : ℕ) : ℂ) := by
      have hnat : m - 1 - 1 - j + 1 + (j + 1) = m := by omega
      have h := congrArg (Nat.cast : ℕ → ℂ) hnat
      rw [Nat.cast_add] at h
      linear_combination h
    rw [hcast]
  rw [hrefl, hharm, ← two_mul]

private lemma sum_range_double_swap (n : ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ k ∈ range n, ∑ j ∈ range k, f k j =
      ∑ j ∈ range n, ∑ k ∈ Ico (j + 1) n, f k j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have hrhs : ∑ j ∈ range (n + 1), ∑ k ∈ Ico (j + 1) (n + 1), f k j =
        ∑ j ∈ range n, (∑ k ∈ Ico (j + 1) n, f k j + f n j) := by
      rw [sum_range_succ, Ico_self, sum_empty, add_zero]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j + 1 ≤ n := Nat.succ_le_of_lt (mem_range.mp hj)
      exact Finset.sum_Ico_succ_top hj_lt (fun k ↦ f k j)
    rw [hrhs, sum_add_distrib]

/-- First-order derivative identity for `Ring.choose` (Batır–Sofo Theorem 2.2 before harmonic
rewriting): for any `n : ℕ` and `r : ℂ` avoiding `{0, ..., n - 1}`,
$$\sum_{k=0}^{n-1} \frac{(-1)^{n - 1 - k}}{n - k} \binom{r}{k} =
  \binom{r}{n} \sum_{j=0}^{n-1} \frac{1}{r - j}.$$ -/
theorem sum_range_ringChoose_div_sub {r : ℂ} {n : ℕ} (hr : ∀ j : ℕ, j < n → r - j ≠ 0) :
    ∑ k ∈ range n, (-1 : ℂ) ^ (n - 1 - k) / ((n : ℂ) - (k : ℂ)) * Ring.choose r k =
      Ring.choose r n * ∑ j ∈ range n, (r - (j : ℂ))⁻¹ := by
  have hL : HasDerivAt (fun w : ℂ ↦ Ring.choose (r + w) n)
      (Ring.choose r n * ∑ j ∈ range n, (r - (j : ℂ))⁻¹) 0 := by
    have h0 : HasDerivAt (fun w : ℂ ↦ r + w) 1 0 := (hasDerivAt_id' 0).const_add r
    have hr' : HasDerivAt (fun w : ℂ ↦ Ring.choose w n)
        (Ring.choose r n * ∑ j ∈ range n, (r - (j : ℂ))⁻¹) (r + 0) := by
      rw [add_zero]; exact hasDerivAt_ringChoose n r hr
    simpa only [mul_one, Function.comp_def] using hr'.comp 0 h0
  have hsum_fn : ∀ w : ℂ, Ring.choose (r + w) n =
      (∑ k ∈ range n, Ring.choose r k * Ring.choose w (n - k)) + Ring.choose r n := fun w ↦ by
    rw [Ring.add_choose_eq n (Commute.all r w), Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ Ring.choose r a * Ring.choose w b), sum_range_succ, Nat.sub_self,
      Ring.choose_zero_right, mul_one]
  have hR_term : ∀ k ∈ range n,
      HasDerivAt (fun w : ℂ ↦ Ring.choose r k * Ring.choose w (n - k))
        (Ring.choose r k * ((-1 : ℂ) ^ (n - k - 1) / ((n - k : ℕ) : ℂ))) 0 := by
    intro k hk
    have hk_lt : k < n := mem_range.mp hk
    exact (hasDerivAt_ringChoose_zero (by omega : 1 ≤ n - k)).const_mul (Ring.choose r k)
  have hR := (HasDerivAt.sum hR_term).add (hasDerivAt_const 0 (Ring.choose r n))
  rw [add_zero] at hR
  have hR' : HasDerivAt (fun w : ℂ ↦ Ring.choose (r + w) n)
      (∑ k ∈ range n, (-1 : ℂ) ^ (n - 1 - k) / ((n : ℂ) - (k : ℂ)) * Ring.choose r k) 0 := by
    refine (hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, Finset.sum_apply]
      exact hsum_fn w
    · refine sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n := mem_range.mp hk
      rw [Nat.cast_sub hk_lt.le, show n - k - 1 = n - 1 - k by omega]
      ring
  exact hR'.unique hL

/-- Unconditional first-order derivative identity for `Ring.choose` (valid for all `r : ℂ`):
$$\frac{d}{dr}\binom{r}{n} = \sum_{k=0}^{n-1} \frac{(-1)^{n-1-k}}{n - k}\binom{r}{k}.$$ -/
theorem hasDerivAt_ringChoose_eq_sum (n : ℕ) (r : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Ring.choose w n)
      (∑ k ∈ range n, (-1 : ℂ) ^ (n - 1 - k) / ((n : ℂ) - (k : ℂ)) * Ring.choose r k) r := by
  have hL : HasDerivAt (fun w : ℂ ↦ Ring.choose (r + w) n)
      ((n ! : ℂ)⁻¹ * ∑ j ∈ range n, ∏ i ∈ (range n).erase j, (r - (i : ℂ))) 0 := by
    have h0 : HasDerivAt (fun w : ℂ ↦ r + w) 1 0 := (hasDerivAt_id' 0).const_add r
    have hr' : HasDerivAt (fun w : ℂ ↦ Ring.choose w n)
        ((n ! : ℂ)⁻¹ * ∑ j ∈ range n, ∏ i ∈ (range n).erase j, (r - (i : ℂ))) (r + 0) := by
      rw [add_zero]; exact hasDerivAt_ringChoose_sum_erase n r
    simpa only [mul_one, Function.comp_def] using hr'.comp 0 h0
  have hsum_fn : ∀ w : ℂ, Ring.choose (r + w) n =
      (∑ k ∈ range n, Ring.choose r k * Ring.choose w (n - k)) + Ring.choose r n := fun w ↦ by
    rw [Ring.add_choose_eq n (Commute.all r w), Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ Ring.choose r a * Ring.choose w b), sum_range_succ, Nat.sub_self,
      Ring.choose_zero_right, mul_one]
  have hR_term : ∀ k ∈ range n,
      HasDerivAt (fun w : ℂ ↦ Ring.choose r k * Ring.choose w (n - k))
        (Ring.choose r k * ((-1 : ℂ) ^ (n - k - 1) / ((n - k : ℕ) : ℂ))) 0 := by
    intro k hk
    have hk_lt : k < n := mem_range.mp hk
    exact (hasDerivAt_ringChoose_zero (by omega : 1 ≤ n - k)).const_mul (Ring.choose r k)
  have hR := (HasDerivAt.sum hR_term).add (hasDerivAt_const 0 (Ring.choose r n))
  rw [add_zero] at hR
  have hR' : HasDerivAt (fun w : ℂ ↦ Ring.choose (r + w) n)
      (∑ k ∈ range n, Ring.choose r k * ((-1 : ℂ) ^ (n - k - 1) / ((n - k : ℕ) : ℂ))) 0 :=
    hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
      simp only [Pi.add_apply, Finset.sum_apply]
      exact hsum_fn w)
  have hderiv_eq : (n ! : ℂ)⁻¹ * ∑ j ∈ range n, ∏ i ∈ (range n).erase j, (r - (i : ℂ)) =
      ∑ k ∈ range n, (-1 : ℂ) ^ (n - 1 - k) / ((n : ℂ) - (k : ℂ)) * Ring.choose r k := by
    have heq := hL.unique hR'
    refine heq.trans (sum_congr rfl fun k hk ↦ ?_)
    have hk_lt : k < n := mem_range.mp hk
    rw [Nat.cast_sub hk_lt.le, show n - k - 1 = n - 1 - k by omega]
    ring
  rw [← hderiv_eq]
  exact hasDerivAt_ringChoose_sum_erase n r

/-- Batır–Sofo Theorem 2.2 in complex harmonic form: for any `n : ℕ` and `r : ℂ` with
`r + 1 - n ∉ -ℕ`,
$$\sum_{k=0}^{n-1} \frac{(-1)^{k + 1}}{n - k} \binom{r}{k} =
  (-1)^n \binom{r}{n} (H_r - H_{r - n}).$$ -/
theorem sum_range_neg_one_pow_div_sub_mul_ringChoose {r : ℂ} {n : ℕ}
    (hr : ∀ m : ℕ, r + 1 - n ≠ -(m : ℂ)) :
    ∑ k ∈ range n, (-1 : ℂ) ^ (k + 1) / ((n : ℂ) - (k : ℂ)) * Ring.choose r k =
      (-1 : ℂ) ^ n * Ring.choose r n * (harmonic r - harmonic (r - n)) := by
  have hr_lt : ∀ j : ℕ, j < n → r - j ≠ 0 := fun j hj h0 ↦ by
    refine hr (n - 1 - j) ?_
    have hcast : ((n - 1 - j : ℕ) : ℂ) = (n : ℂ) - 1 - (j : ℂ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    linear_combination h0
  have h := congrArg ((-1 : ℂ) ^ n * ·) (sum_range_ringChoose_div_sub hr_lt)
  rw [← harmonic_sub_harmonic_eq_sum n hr, Finset.mul_sum] at h
  have hsum : ∑ k ∈ range n, (-1 : ℂ) ^ (k + 1) / ((n : ℂ) - (k : ℂ)) * Ring.choose r k =
      ∑ k ∈ range n, (-1 : ℂ) ^ n *
        ((-1 : ℂ) ^ (n - 1 - k) / ((n : ℂ) - (k : ℂ)) * Ring.choose r k) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := mem_range.mp hk
    have hpow : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - 1 - k) = (-1 : ℂ) ^ (k + 1) := by
      have hsplit : n = (n - 1 - k) + (k + 1) := by omega
      nth_rw 1 [hsplit]
      rw [pow_add, mul_comm ((-1 : ℂ) ^ (n - 1 - k)), mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
        one_pow, mul_one]
    calc
      (-1 : ℂ) ^ (k + 1) / ((n : ℂ) - (k : ℂ)) * Ring.choose r k
        = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - 1 - k)) / ((n : ℂ) - (k : ℂ)) * Ring.choose r k := by
          rw [hpow]
      _ = (-1 : ℂ) ^ n *
            ((-1 : ℂ) ^ (n - 1 - k) / ((n : ℂ) - (k : ℂ)) * Ring.choose r k) := by
          ring
  rw [hsum, h]
  ring

/-- Shifted Batır–Sofo Theorem 2.2: for any `n : ℕ` and `r : ℂ` with `r - n ∉ -ℕ`,
$$\sum_{k=0}^{n-1} \frac{(-1)^k}{n - k} \binom{r}{k + 1} =
  (-1)^n \binom{r}{n + 1} (H_{r - n - 1} - H_r) + \frac{1}{n + 1}.$$ -/
theorem sum_range_neg_one_pow_div_sub_mul_ringChoose_succ {r : ℂ} {n : ℕ}
    (hr : ∀ m : ℕ, r - n ≠ -(m : ℂ)) :
    ∑ k ∈ range n, (-1 : ℂ) ^ k / ((n : ℂ) - (k : ℂ)) * Ring.choose r (k + 1) =
      (-1 : ℂ) ^ n * Ring.choose r (n + 1) * (harmonic (r - n - 1) - harmonic r) +
        1 / ((n : ℂ) + 1) := by
  have hr' : ∀ m : ℕ, r + 1 - ((n + 1 : ℕ) : ℂ) ≠ -(m : ℂ) := fun m h ↦
    hr m (by push_cast at h; linear_combination h)
  have h := sum_range_neg_one_pow_div_sub_mul_ringChoose hr'
  rw [Finset.sum_range_succ', pow_one, Nat.cast_zero, sub_zero, Ring.choose_zero_right,
    mul_one] at h
  have hsum : ∑ k ∈ range n, (-1 : ℂ) ^ (k + 1 + 1) / (((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ)) *
      Ring.choose r (k + 1) =
      ∑ k ∈ range n, (-1 : ℂ) ^ k / ((n : ℂ) - (k : ℂ)) * Ring.choose r (k + 1) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ, pow_succ, show (-1 : ℂ) ^ k * (-1) * (-1) = (-1 : ℂ) ^ k by ring]
    congr 2
    push_cast
    ring
  rw [hsum] at h
  have hrhs : (-1 : ℂ) ^ (n + 1) * Ring.choose r (n + 1) *
      (harmonic r - harmonic (r - ((n + 1 : ℕ) : ℂ))) =
      (-1 : ℂ) ^ n * Ring.choose r (n + 1) * (harmonic (r - n - 1) - harmonic r) := by
    rw [pow_succ, show r - ((n + 1 : ℕ) : ℂ) = r - n - 1 by push_cast; ring]
    ring
  rw [hrhs] at h
  have hcast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
  rw [hcast] at h
  linear_combination h

/-- Batır–Sofo Theorem 2.4 in complex harmonic/trigamma form: for any `n : ℕ` and `r : ℂ` with
`r + 1 - n ∉ -ℕ`,
$$\sum_{k=1}^{n} (-1)^k \binom{r}{n - k} \frac{H_{k - 1}}{k} =
  \frac{1}{2} \binom{r}{n} \bigl((H_r - H_{r - n})^2 + \psi'(r + 1) - \psi'(r + 1 - n)\bigr).$$ -/
theorem sum_Icc_neg_one_pow_mul_harmonic_div {r : ℂ} {n : ℕ}
    (hr : ∀ m : ℕ, r + 1 - n ≠ -(m : ℂ)) :
    ∑ k ∈ Icc 1 n, (-1 : ℂ) ^ k * Ring.choose r (n - k) * ((_root_.harmonic (k - 1) : ℂ) / k) =
      1 / 2 * Ring.choose r n *
        ((harmonic r - harmonic (r - n)) ^ 2 + polygamma 1 (r + 1) - polygamma 1 (r + 1 - n)) := by
  have hr_add : ∀ m : ℕ, r + 1 + m ≠ 0 := fun m h ↦ by
    refine hr (m + n) ?_
    push_cast
    linear_combination h
  have hr_sub : ∀ m : ℕ, r + 1 - n + m ≠ 0 := fun m h ↦ hr m (by linear_combination h)
  let U : Set ℂ := {w : ℂ | ∀ m : ℕ, (w + 1 - n) + m ≠ 0}
  have hU_open : IsOpen U := by
    have heq : U = (fun w : ℂ ↦ w + 1 - n) ⁻¹' {z : ℂ | ∀ m : ℕ, z + m ≠ 0} := rfl
    rw [heq]
    exact isOpen_forall_add_natCast_ne_zero.preimage
      ((continuous_id.add continuous_const).sub continuous_const)
  have hrU : r ∈ U := hr_sub
  have hev : (fun w : ℂ ↦
      ∑ k ∈ range n, (-1 : ℂ) ^ (n - 1 - k) / ((n : ℂ) - (k : ℂ)) * Ring.choose w k) =ᶠ[𝓝 r]
      fun w : ℂ ↦ Ring.choose w n * (harmonic w - harmonic (w - n)) := by
    filter_upwards [hU_open.mem_nhds hrU] with w hw
    have hw_sub : ∀ m : ℕ, w + 1 - n ≠ -(m : ℂ) := fun m h ↦ hw m (by linear_combination h)
    have hw_lt : ∀ j : ℕ, j < n → w - j ≠ 0 := fun j hj h0 ↦ by
      refine hw_sub (n - 1 - j) ?_
      have hcast : ((n - 1 - j : ℕ) : ℂ) = (n : ℂ) - 1 - (j : ℂ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      linear_combination h0
    rw [harmonic_sub_harmonic_eq_sum n hw_sub]
    exact sum_range_ringChoose_div_sub hw_lt
  have hL_term : ∀ k ∈ range n,
      HasDerivAt (fun w : ℂ ↦ (-1 : ℂ) ^ (n - 1 - k) / ((n : ℂ) - (k : ℂ)) * Ring.choose w k)
        ((-1 : ℂ) ^ (n - 1 - k) / ((n : ℂ) - (k : ℂ)) *
          ∑ j ∈ range k, (-1 : ℂ) ^ (k - 1 - j) / ((k : ℂ) - (j : ℂ)) * Ring.choose r j) r :=
    fun k _ ↦ (hasDerivAt_ringChoose_eq_sum k r).const_mul _
  have hL : HasDerivAt (fun w : ℂ ↦
      ∑ k ∈ range n, (-1 : ℂ) ^ (n - 1 - k) / ((n : ℂ) - (k : ℂ)) * Ring.choose w k)
      (∑ k ∈ range n, (-1 : ℂ) ^ (n - 1 - k) / ((n : ℂ) - (k : ℂ)) *
        ∑ j ∈ range k, (-1 : ℂ) ^ (k - 1 - j) / ((k : ℂ) - (j : ℂ)) * Ring.choose r j) r :=
    (HasDerivAt.sum hL_term).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by simp only [Finset.sum_apply])
  have hR_choose := hasDerivAt_ringChoose_eq_harmonic n r hr
  have hR_h1 := hasDerivAt_harmonic hr_add
  have hR_h2 := (hasDerivAt_harmonic (fun m h ↦ hr_sub m (by linear_combination h))).comp r
    ((hasDerivAt_id' r).sub_const (n : ℂ))
  have hR_diff := hR_h1.sub hR_h2
  have hR : HasDerivAt (fun w : ℂ ↦ Ring.choose w n * (harmonic w - harmonic (w - n)))
      (Ring.choose r n * (harmonic r - harmonic (r - n)) * (harmonic r - harmonic (r - n)) +
        Ring.choose r n * (polygamma 1 (r + 1) - polygamma 1 (r - n + 1) * 1)) r :=
    (hR_choose.mul hR_diff).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by
        simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply])
  have heq := (hL.congr_of_eventuallyEq hev.symm).unique hR
  rw [mul_one] at heq
  have hL_eval :
      ∑ k ∈ range n, (-1 : ℂ) ^ (n - 1 - k) / ((n : ℂ) - (k : ℂ)) *
        ∑ j ∈ range k, (-1 : ℂ) ^ (k - 1 - j) / ((k : ℂ) - (j : ℂ)) * Ring.choose r j =
      2 * ∑ k ∈ Icc 1 n, (-1 : ℂ) ^ k * Ring.choose r (n - k) *
        ((_root_.harmonic (k - 1) : ℂ) / k) := by
    have hmul_in :
        ∑ k ∈ range n, (-1 : ℂ) ^ (n - 1 - k) / ((n : ℂ) - (k : ℂ)) *
          ∑ j ∈ range k, (-1 : ℂ) ^ (k - 1 - j) / ((k : ℂ) - (j : ℂ)) * Ring.choose r j =
        ∑ k ∈ range n, ∑ j ∈ range k,
          ((-1 : ℂ) ^ (n - 1 - k) / ((n : ℂ) - (k : ℂ))) *
            ((-1 : ℂ) ^ (k - 1 - j) / ((k : ℂ) - (j : ℂ))) * Ring.choose r j := by
      refine sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j _ ↦ by ring
    rw [hmul_in, sum_range_double_swap]
    have hinner :
        ∑ j ∈ range n, ∑ k ∈ Ico (j + 1) n,
          ((-1 : ℂ) ^ (n - 1 - k) / ((n : ℂ) - (k : ℂ))) *
            ((-1 : ℂ) ^ (k - 1 - j) / ((k : ℂ) - (j : ℂ))) * Ring.choose r j =
        ∑ j ∈ range n, 2 * ((-1 : ℂ) ^ (n - j) * Ring.choose r j *
          ((_root_.harmonic (n - j - 1) : ℂ) / ((n - j : ℕ) : ℂ))) := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n := mem_range.mp hj
      have hfactor : ∀ k ∈ Ico (j + 1) n,
          ((-1 : ℂ) ^ (n - 1 - k) / ((n : ℂ) - (k : ℂ))) *
            ((-1 : ℂ) ^ (k - 1 - j) / ((k : ℂ) - (j : ℂ))) * Ring.choose r j =
          ((-1 : ℂ) ^ (n - j) * Ring.choose r j) *
            ((((n - k : ℕ) : ℂ) * ((n - j : ℕ) - ((n - k : ℕ) : ℂ)))⁻¹) := by
        intro k hk
        rw [mem_Ico] at hk
        have hpow : (-1 : ℂ) ^ (n - 1 - k) * (-1 : ℂ) ^ (k - 1 - j) = (-1 : ℂ) ^ (n - j) := by
          have hadd : (n - 1 - k) + (k - 1 - j) + 2 = n - j := by omega
          rw [← hadd, pow_add, pow_add, neg_one_sq, mul_one]
        have h1 : (n : ℂ) - (k : ℂ) = ((n - k : ℕ) : ℂ) := by
          rw [Nat.cast_sub hk.2.le]
        have h2 : (k : ℂ) - (j : ℂ) = ((n - j : ℕ) : ℂ) - ((n - k : ℕ) : ℂ) := by
          rw [Nat.cast_sub hj_lt.le, Nat.cast_sub hk.2.le]
          ring
        rw [h1, h2, mul_inv, ← hpow]
        ring
      rw [sum_congr rfl hfactor, ← Finset.mul_sum]
      have hbij :
          ∑ k ∈ Ico (j + 1) n,
            (((n - k : ℕ) : ℂ) * (((n - j : ℕ) : ℂ) - ((n - k : ℕ) : ℂ)))⁻¹ =
          ∑ i ∈ Ico 1 (n - j), ((i : ℂ) * (((n - j : ℕ) : ℂ) - (i : ℂ)))⁻¹ := by
        refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [mem_Ico] at hk ⊢; omega
        · intro a ha b hb hab; rw [mem_Ico] at ha hb; omega
        · intro i hi
          rw [mem_Ico] at hi
          exact ⟨n - i, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k _; rfl
      rw [hbij, sum_Ico_one_inv_mul_sub (n - j) (by omega)]
      ring
    rw [hinner, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
    · intro a ha b hb hab; rw [mem_range] at ha hb; omega
    · intro k hk
      rw [mem_Icc] at hk
      exact ⟨n - k, mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hj_lt : j < n := mem_range.mp hj
      rw [show n - (n - j) = j by omega]
  rw [hL_eval] at heq
  have hrhs_eq :
      Ring.choose r n * (harmonic r - harmonic (r - n)) * (harmonic r - harmonic (r - n)) +
        Ring.choose r n * (polygamma 1 (r + 1) - polygamma 1 (r - n + 1)) =
      Ring.choose r n *
        ((harmonic r - harmonic (r - n)) ^ 2 + polygamma 1 (r + 1) - polygamma 1 (r + 1 - n)) := by
    rw [show r - (n : ℂ) + 1 = r + 1 - (n : ℂ) by ring]
    ring
  rw [hrhs_eq] at heq
  linear_combination heq / 2

/-! ### Frisch's Identity and Its Parameter Derivatives -/

/-- Frisch's alternating binomial identity over `Complex.gammaChoose`:
$$\sum_{k=0}^n (-1)^k \frac{\binom{n}{k}}{\binom{k + r}{s}_\Gamma} =
  \frac{s}{n + s} \frac{1}{\binom{n + r}{n + s}_\Gamma}$$
for all `n : ℕ` and `r, s : ℂ` with `s ∉ -ℕ`, `r + 1 ∉ -ℕ`, and `r - s + 1 ∉ -ℕ`. -/
theorem sum_range_neg_one_pow_choose_div_gammaChoose {r s : ℂ} (n : ℕ)
    (hs : ∀ m : ℕ, s ≠ -(m : ℂ))
    (hr : ∀ m : ℕ, r + 1 ≠ -(m : ℂ))
    (hrs : ∀ m : ℕ, r - s + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose ((k : ℂ) + r) s) =
      s / ((n : ℂ) + s) / gammaChoose ((n : ℂ) + r) ((n : ℂ) + s) := by
  induction n generalizing r with
  | zero =>
    have hs0 : s ≠ 0 := by simpa using hs 0
    simp [hs0]
  | succ n ih =>
    have hr1 : ∀ m : ℕ, (r + 1) + 1 ≠ -(m : ℂ) := fun m h ↦
      hr (m + 1) (by push_cast; linear_combination h)
    have hrs1 : ∀ m : ℕ, (r + 1) - s + 1 ≠ -(m : ℂ) := fun m h ↦
      hrs (m + 1) (by push_cast; linear_combination h)
    have hsplit :
        ∑ k ∈ range (n + 1 + 1),
          (-1 : ℂ) ^ k * (((n + 1).choose k : ℂ) / gammaChoose ((k : ℂ) + r) s) =
        ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose ((k : ℂ) + r) s) -
          ∑ k ∈ range (n + 1),
            (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose ((k : ℂ) + (r + 1)) s) := by
      rw [sum_range_succ' _ (n + 1)]
      have hpas :
          ∑ k ∈ range (n + 1), (-1 : ℂ) ^ (k + 1) * (((n + 1).choose (k + 1) : ℂ) /
            gammaChoose (((k + 1 : ℕ) : ℂ) + r) s) =
          ∑ k ∈ range (n + 1), (-1 : ℂ) ^ (k + 1) * ((n.choose (k + 1) : ℂ) /
            gammaChoose (((k + 1 : ℕ) : ℂ) + r) s) -
          ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * ((n.choose k : ℂ) /
            gammaChoose ((k : ℂ) + (r + 1)) s) := by
        rw [sub_eq_add_neg, ← sum_neg_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, add_comm (n.choose k : ℂ),
          show ((k + 1 : ℕ) : ℂ) + r = (k : ℂ) + (r + 1) by push_cast; ring, pow_succ]
        ring
      have hfirst :
          (∑ k ∈ range (n + 1), (-1 : ℂ) ^ (k + 1) * ((n.choose (k + 1) : ℂ) /
            gammaChoose (((k + 1 : ℕ) : ℂ) + r) s)) +
            (-1 : ℂ) ^ 0 * (((n + 1).choose 0 : ℂ) / gammaChoose ((0 : ℕ) + r) s) =
          ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose ((k : ℂ) + r) s) := by
        have hdrop :
            ∑ k ∈ range (n + 1), (-1 : ℂ) ^ (k + 1) * ((n.choose (k + 1) : ℂ) /
              gammaChoose (((k + 1 : ℕ) : ℂ) + r) s) =
            ∑ k ∈ range n, (-1 : ℂ) ^ (k + 1) * ((n.choose (k + 1) : ℂ) /
              gammaChoose (((k + 1 : ℕ) : ℂ) + r) s) := by
          rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero,
            zero_div, mul_zero, add_zero]
        rw [hdrop, sum_range_succ']
        simp only [Nat.cast_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, pow_zero,
          one_mul, Nat.cast_add]
      rw [hpas]
      linear_combination hfirst
    rw [hsplit, ih hr hrs, ih hr1 hrs1]
    have hnr1 : (n : ℂ) + r + 1 ≠ 0 := fun h ↦ hr n (by linear_combination h)
    have hnrs1 : (n : ℂ) + r - ((n : ℂ) + s) + 1 ≠ 0 := fun h ↦
      hrs 0 (by linear_combination h)
    have hns1 : (n : ℂ) + s + 1 ≠ 0 := fun h ↦ hs (n + 1) (by push_cast; linear_combination h)
    have hns0 : (n : ℂ) + s ≠ 0 := fun h ↦ hs n (by linear_combination h)
    have hG_nr : Gamma ((n : ℂ) + r + 1) ≠ 0 := Gamma_ne_zero fun m h ↦
      hr (m + n) (by push_cast; linear_combination h)
    have hG_ns : Gamma ((n : ℂ) + s + 1) ≠ 0 := Gamma_ne_zero fun m h ↦
      hs (m + n + 1) (by push_cast; linear_combination h)
    have hG_rs : Gamma ((n : ℂ) + r - ((n : ℂ) + s) + 1) ≠ 0 := Gamma_ne_zero fun m h ↦
      hrs m (by linear_combination h)
    have hgc_ne : gammaChoose ((n : ℂ) + r) ((n : ℂ) + s) ≠ 0 :=
      (gammaChoose_ne_zero_iff _ _).2 ⟨hG_nr, hG_ns, hG_rs⟩
    have hshift1 : gammaChoose ((n : ℂ) + (r + 1)) ((n : ℂ) + s) =
        ((n : ℂ) + r + 1) / ((n : ℂ) + r - ((n : ℂ) + s) + 1) *
          gammaChoose ((n : ℂ) + r) ((n : ℂ) + s) := by
      rw [show (n : ℂ) + (r + 1) = ((n : ℂ) + r) + 1 by ring]
      exact gammaChoose_add_one_left hnr1 hnrs1
    have hshift2 : gammaChoose (((n + 1 : ℕ) : ℂ) + r) (((n + 1 : ℕ) : ℂ) + s) =
        ((n : ℂ) + r + 1) / ((n : ℂ) + s + 1) * gammaChoose ((n : ℂ) + r) ((n : ℂ) + s) := by
      rw [show ((n + 1 : ℕ) : ℂ) + r = ((n : ℂ) + r) + 1 by push_cast; ring,
        show ((n + 1 : ℕ) : ℂ) + s = ((n : ℂ) + s) + 1 by push_cast; ring]
      exact gammaChoose_add_one_add_one hnr1 hns1
    rw [hshift1, hshift2]
    have hc1 : ((n + 1 : ℕ) : ℂ) + s = (n : ℂ) + s + 1 := by push_cast; ring
    rw [hc1]
    field_simp [hns0, hns1, hnr1, hnrs1, hgc_ne]
    ring

/-- Upper-parameter derivative of Frisch's identity:
$$\sum_{k=0}^n (-1)^k \frac{\binom{n}{k}}{\binom{k + r}{s}_\Gamma} (H_{k + r - s} - H_{k + r}) =
  \frac{s}{n + s} \frac{1}{\binom{n + r}{n + s}_\Gamma} (H_{r - s} - H_{n + r}).$$ -/
theorem sum_range_neg_one_pow_choose_mul_harmonic_sub_div_gammaChoose {r s : ℂ} (n : ℕ)
    (hs : ∀ m : ℕ, s ≠ -(m : ℂ))
    (hr : ∀ m : ℕ, r + 1 ≠ -(m : ℂ))
    (hrs : ∀ m : ℕ, r - s + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ range (n + 1),
        (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose ((k : ℂ) + r) s) *
          (harmonic ((k : ℂ) + r - s) - harmonic ((k : ℂ) + r)) =
      s / ((n : ℂ) + s) / gammaChoose ((n : ℂ) + r) ((n : ℂ) + s) *
        (harmonic (r - s) - harmonic ((n : ℂ) + r)) := by
  let U : Set ℂ :=
    {w : ℂ | ∀ m : ℕ, (w + 1) + m ≠ 0} ∩ {w : ℂ | ∀ m : ℕ, (w - s + 1) + m ≠ 0}
  have hU_open : IsOpen U :=
    (isOpen_forall_add_natCast_ne_zero.preimage (continuous_id.add continuous_const)).inter
      (isOpen_forall_add_natCast_ne_zero.preimage
        ((continuous_id.sub continuous_const).add continuous_const))
  have hrU : r ∈ U :=
    ⟨fun m h ↦ hr m (by linear_combination h), fun m h ↦ hrs m (by linear_combination h)⟩
  have hev : (fun w : ℂ ↦
      ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose ((k : ℂ) + w) s)) =ᶠ[𝓝 r]
      fun w : ℂ ↦ s / ((n : ℂ) + s) / gammaChoose ((n : ℂ) + w) ((n : ℂ) + s) := by
    filter_upwards [hU_open.mem_nhds hrU] with w hw
    have hw_r : ∀ m : ℕ, w + 1 ≠ -(m : ℂ) := fun m h ↦ hw.1 m (by linear_combination h)
    have hw_rs : ∀ m : ℕ, w - s + 1 ≠ -(m : ℂ) := fun m h ↦ hw.2 m (by linear_combination h)
    exact sum_range_neg_one_pow_choose_div_gammaChoose n hs hw_r hw_rs
  have hGs : Gamma (s + 1) ≠ 0 :=
    Gamma_ne_zero fun m h ↦ hs (m + 1) (by push_cast; linear_combination h)
  have hGns : Gamma (((n : ℂ) + s) + 1) ≠ 0 := Gamma_ne_zero fun m h ↦
    hs (m + n + 1) (by push_cast; linear_combination h)
  have hL_term : ∀ k ∈ range (n + 1),
      HasDerivAt (fun w : ℂ ↦ (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose ((k : ℂ) + w) s))
        ((-1 : ℂ) ^ k * (n.choose k : ℂ) * ((gammaChoose ((k : ℂ) + r) s)⁻¹ *
          (harmonic ((k : ℂ) + r - s) - harmonic ((k : ℂ) + r)))) r := by
    intro k _
    have hka : ∀ m : ℕ, r + (k : ℂ) + 1 ≠ -(m : ℂ) := fun m h ↦
      hr (m + k) (by push_cast; linear_combination h)
    have hkab : ∀ m : ℕ, r + (k : ℂ) - s + 1 ≠ -(m : ℂ) := fun m h ↦
      hrs (m + k) (by push_cast; linear_combination h)
    have hd := (hasDerivAt_inv_gammaChoose_add_left (k : ℂ) s r hGs hka hkab).const_mul
      ((-1 : ℂ) ^ k * (n.choose k : ℂ))
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · dsimp only
      rw [div_eq_mul_inv, mul_assoc, add_comm (k : ℂ) w]
    · rw [add_comm r (k : ℂ)]
  have hL : HasDerivAt (fun w : ℂ ↦
      ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose ((k : ℂ) + w) s))
      (∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * ((gammaChoose ((k : ℂ) + r) s)⁻¹ *
        (harmonic ((k : ℂ) + r - s) - harmonic ((k : ℂ) + r)))) r :=
    (HasDerivAt.sum hL_term).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by simp only [Finset.sum_apply])
  have hna : ∀ m : ℕ, r + (n : ℂ) + 1 ≠ -(m : ℂ) := fun m h ↦
    hr (m + n) (by push_cast; linear_combination h)
  have hnab : ∀ m : ℕ, r + (n : ℂ) - ((n : ℂ) + s) + 1 ≠ -(m : ℂ) := fun m h ↦
    hrs m (by linear_combination h)
  have hR := (hasDerivAt_inv_gammaChoose_add_left (n : ℂ) ((n : ℂ) + s) r hGns hna hnab).const_mul
    (s / ((n : ℂ) + s))
  have hR' : HasDerivAt
      (fun w : ℂ ↦ s / ((n : ℂ) + s) / gammaChoose ((n : ℂ) + w) ((n : ℂ) + s))
      (s / ((n : ℂ) + s) * ((gammaChoose ((n : ℂ) + r) ((n : ℂ) + s))⁻¹ *
        (harmonic (r - s) - harmonic ((n : ℂ) + r)))) r := by
    refine (hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · dsimp only
      rw [div_eq_mul_inv, add_comm (n : ℂ) w]
    · rw [add_comm r (n : ℂ), show (n : ℂ) + r - ((n : ℂ) + s) = r - s by ring]
  have heq := (hL.congr_of_eventuallyEq hev.symm).unique hR'
  refine Eq.trans (sum_congr rfl fun k _ ↦ ?_) (heq.trans (by ring))
  ring

/-- Lower-parameter derivative of Frisch's identity:
$$\sum_{k=0}^n (-1)^k \frac{\binom{n}{k}}{\binom{k + r}{s}_\Gamma} (H_s - H_{k + r - s}) =
  \frac{n}{(n + s)^2} \frac{1}{\binom{n + r}{n + s}_\Gamma} +
    \frac{s}{n + s} \frac{1}{\binom{n + r}{n + s}_\Gamma} (H_{n + s} - H_{r - s}).$$ -/
theorem sum_range_neg_one_pow_choose_mul_harmonic_sub_div_gammaChoose_right {r s : ℂ} (n : ℕ)
    (hs : ∀ m : ℕ, s ≠ -(m : ℂ))
    (hr : ∀ m : ℕ, r + 1 ≠ -(m : ℂ))
    (hrs : ∀ m : ℕ, r - s + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ range (n + 1),
        (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose ((k : ℂ) + r) s) *
          (harmonic s - harmonic ((k : ℂ) + r - s)) =
      (n : ℂ) / ((n : ℂ) + s) ^ 2 / gammaChoose ((n : ℂ) + r) ((n : ℂ) + s) +
        s / ((n : ℂ) + s) / gammaChoose ((n : ℂ) + r) ((n : ℂ) + s) *
          (harmonic ((n : ℂ) + s) - harmonic (r - s)) := by
  let U : Set ℂ :=
    {w : ℂ | ∀ m : ℕ, w + m ≠ 0} ∩ {w : ℂ | ∀ m : ℕ, (r - w + 1) + m ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_forall_add_natCast_ne_zero.inter
      (isOpen_forall_add_natCast_ne_zero.preimage
        ((continuous_const.sub continuous_id).add continuous_const))
  have hsU : s ∈ U :=
    ⟨fun m h ↦ hs m (by linear_combination h), fun m h ↦ hrs m (by linear_combination h)⟩
  have hev : (fun w : ℂ ↦
      ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose ((k : ℂ) + r) w)) =ᶠ[𝓝 s]
      fun w : ℂ ↦ w / ((n : ℂ) + w) / gammaChoose ((n : ℂ) + r) ((n : ℂ) + w) := by
    filter_upwards [hU_open.mem_nhds hsU] with w hw
    have hw_s : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m h ↦ hw.1 m (by linear_combination h)
    have hw_rs : ∀ m : ℕ, r - w + 1 ≠ -(m : ℂ) := fun m h ↦ hw.2 m (by linear_combination h)
    exact sum_range_neg_one_pow_choose_div_gammaChoose n hw_s hr hw_rs
  have hL_term : ∀ k ∈ range (n + 1),
      HasDerivAt (fun w : ℂ ↦ (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose ((k : ℂ) + r) w))
        ((-1 : ℂ) ^ k * (n.choose k : ℂ) * ((gammaChoose ((k : ℂ) + r) s)⁻¹ *
          (harmonic s - harmonic ((k : ℂ) + r - s)))) s := by
    intro k _
    have hGa : Gamma ((k : ℂ) + r + 1) ≠ 0 := Gamma_ne_zero fun m h ↦
      hr (m + k) (by push_cast; linear_combination h)
    have hsb : ∀ m : ℕ, s + 0 + 1 ≠ -(m : ℂ) := fun m h ↦
      hs (m + 1) (by push_cast; linear_combination h)
    have hsab : ∀ m : ℕ, (k : ℂ) + r - (s + 0) + 1 ≠ -(m : ℂ) := fun m h ↦
      hrs (m + k) (by push_cast; linear_combination h)
    have hd := (hasDerivAt_inv_gammaChoose_add_right ((k : ℂ) + r) 0 s hGa hsb hsab).const_mul
      ((-1 : ℂ) ^ k * (n.choose k : ℂ))
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · dsimp only
      rw [add_zero, div_eq_mul_inv, mul_assoc]
    · rw [add_zero]
  have hL : HasDerivAt (fun w : ℂ ↦
      ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose ((k : ℂ) + r) w))
      (∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * ((gammaChoose ((k : ℂ) + r) s)⁻¹ *
        (harmonic s - harmonic ((k : ℂ) + r - s)))) s :=
    (HasDerivAt.sum hL_term).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by simp only [Finset.sum_apply])
  have hns_ne : (n : ℂ) + s ≠ 0 := fun h ↦ hs n (by linear_combination h)
  have hR_frac : HasDerivAt (fun w : ℂ ↦ w / ((n : ℂ) + w)) ((n : ℂ) / ((n : ℂ) + s) ^ 2) s := by
    have hq := (hasDerivAt_id' s).div ((hasDerivAt_id' s).const_add (n : ℂ)) hns_ne
    refine hq.congr_deriv ?_
    field_simp [hns_ne]
    ring
  have hGnr : Gamma ((n : ℂ) + r + 1) ≠ 0 := Gamma_ne_zero fun m h ↦
    hr (m + n) (by push_cast; linear_combination h)
  have hsn : ∀ m : ℕ, s + (n : ℂ) + 1 ≠ -(m : ℂ) := fun m h ↦
    hs (m + n + 1) (by push_cast; linear_combination h)
  have hsrn : ∀ m : ℕ, (n : ℂ) + r - (s + (n : ℂ)) + 1 ≠ -(m : ℂ) := fun m h ↦
    hrs m (by linear_combination h)
  have hR_gc := hasDerivAt_inv_gammaChoose_add_right ((n : ℂ) + r) (n : ℂ) s hGnr hsn hsrn
  have hR := hR_frac.mul hR_gc
  have hR' : HasDerivAt
      (fun w : ℂ ↦ w / ((n : ℂ) + w) / gammaChoose ((n : ℂ) + r) ((n : ℂ) + w))
      ((n : ℂ) / ((n : ℂ) + s) ^ 2 / gammaChoose ((n : ℂ) + r) ((n : ℂ) + s) +
        s / ((n : ℂ) + s) / gammaChoose ((n : ℂ) + r) ((n : ℂ) + s) *
          (harmonic ((n : ℂ) + s) - harmonic (r - s))) s := by
    refine (hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · dsimp only [Pi.mul_def]
      rw [div_eq_mul_inv, add_comm (n : ℂ) w]
    · rw [add_comm s (n : ℂ), show (n : ℂ) + r - ((n : ℂ) + s) = r - s by ring]
      ring
  have heq := (hL.congr_of_eventuallyEq hev.symm).unique hR'
  refine Eq.trans (sum_congr rfl fun k _ ↦ ?_) heq
  ring

end Complex

