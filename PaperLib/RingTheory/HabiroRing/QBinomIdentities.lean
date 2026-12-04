module

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.RingTheory.HabiroRing.QFallingFactorial
import Mathlib.Tactic.LinearCombination

/-!
# Gaussian $q$-Binomial Summation Identities and Root-of-Unity Evaluations

This module extends the characteristic-free Gaussian $q$-binomial theory of
`PaperLib.RingTheory.HabiroRing.QAnalogue` with integer-indexed $q$-binomial coefficients,
root-of-unity nonvanishing and Radford's $q$-Lucas theorem, general $q$-binomial inversion and
summation identities, and specialized identities at primitive $n$-th roots of unity.

## Main declarations

- `QAnalogue.zqBinom`: integer-bottom Gaussian $q$-binomial coefficient $\binom{n}{m}_q$ for
  $n \in \mathbb{N}$ and $m \in \mathbb{Z}$, vanishing for $m < 0$.
- `QAnalogue.qInt_eq_zero_iff_pow_eq_one`, `QAnalogue.IsPrimitiveRoot.qInt_ne_zero`,
  `QAnalogue.IsPrimitiveRoot.qFactorial_ne_zero`, `QAnalogue.IsPrimitiveRoot.natCast_ne_zero`,
  `QAnalogue.qBinom_eq_qFactorial_div`, `QAnalogue.qBinom_eq_qFactorial_div_of_pred`,
  `QAnalogue.IsPrimitiveRoot.qBinom_eq_zero`, `QAnalogue.IsPrimitiveRoot.qBinom_radford_lucas`:
  root-of-unity criteria, factorial-ratio evaluation, vanishing of intermediate $q$-binomials, and
  Radford's $q$-Lucas theorem over integral domains and fields.
- `QAnalogue.qBinom_eq_pow_mul_qBinom_inv`, `QAnalogue.sum_neg_one_pow_mul_qBinom_eq_zero`,
  `QAnalogue.qBinom_mul_zqBinom_sub`, `QAnalogue.qBinom_mul_qBinom_sub`,
  `QAnalogue.sum_neg_one_pow_mul_qBinom_mul_qBinom_add`,
  `QAnalogue.sum_qBinom_triple_eq_qBinom_mul`, `QAnalogue.one_sub_pow_mul_qBinom_add`,
  `QAnalogue.sum_neg_one_pow_sub_mul_qBinom_mul_qBinom_add`: general $q$-binomial inversion,
  three-term product, and alternating summation identities.
- `QAnalogue.IsPrimitiveRoot.neg_one_pow_mul_pow_mul_qBinom_pred_eq_one`,
  `QAnalogue.neg_one_pow_mul_qBinom_pred_ne_one_of_not_primitive`,
  `QAnalogue.IsPrimitiveRoot.neg_one_pow_mul_pow_mul_qBinom_add_sub_pred`,
  `QAnalogue.IsPrimitiveRoot.sum_qBinom_sub_mul_qBinom_add_sub`,
  `QAnalogue.IsPrimitiveRoot.sum_neg_one_pow_mul_qBinom_add_sub`,
  `QAnalogue.IsPrimitiveRoot.sum_neg_one_pow_mul_qBinom_add_sub_mul_qBinom`:
  primitive $n$-th root of unity identities, alternating summation formulas, and sharpness and
  concrete witnesses on $\mathbb{Q}$.
-/

@[expose] public section

namespace QAnalogue

private lemma tri_succ_nat (n : ℕ) : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + n + 1 := by
  have he1 : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  have he2 : 2 ∣ (n + 1) * (n + 2) := (Nat.even_mul_succ_self (n + 1)).two_dvd
  have hmul : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

private lemma tri_succ_int (n : ℕ) :
    (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) = (((n * (n + 1)) / 2 : ℕ) : ℤ) + (n : ℤ) + 1 := by
  have h := tri_succ_nat n; omega

private lemma tri_pred_nat (n : ℕ) : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
  cases n with
  | zero => rfl
  | succ m =>
    have h := tri_succ_nat m
    rw [Nat.add_sub_cancel, mul_comm (m + 1) m, mul_comm (m + 2) (m + 1)]
    omega

private lemma tri_pred_int (n : ℕ) :
    ((((n + 1) * n) / 2 : ℕ) : ℤ) = (((n * (n - 1)) / 2 : ℕ) : ℤ) + (n : ℤ) := by
  have h := tri_pred_nat n; omega

private lemma tri_pred_le_mul {t l : ℕ} (h : l ≤ t) : l * (l - 1) / 2 ≤ t * l := by
  have hle : l * (l - 1) ≤ 2 * (t * l) := calc
    l * (l - 1) ≤ l * l := Nat.mul_le_mul_left l (Nat.sub_le l 1)
    _ ≤ t * l := Nat.mul_le_mul_right l h
    _ ≤ 2 * (t * l) := Nat.le_mul_of_pos_left _ (by decide)
  omega

private lemma tri_succ_le_mul {t l : ℕ} (h : l + 1 ≤ t) : (l + 1) * l / 2 ≤ t * (l + 1) := by
  simpa [Nat.add_sub_cancel] using tri_pred_le_mul h

private lemma int_tri_div_two_eq (n : ℤ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  have he : (2 : ℤ) ∣ n * (n + 1) := by
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  exact Int.mul_ediv_cancel' he

private lemma int_tri_neg_eq (n : ℕ) :
    (-(n : ℤ) * (-(n : ℤ) + 1)) / 2 = (((n * (n - 1)) / 2 : ℕ) : ℤ) := by
  have h1 := int_tri_div_two_eq (-(n : ℤ))
  cases n with
  | zero => simp
  | succ m =>
    have he : 2 ∣ (m + 1) * m := by simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd
    have hmul : (-(m + 1 : ℤ)) * (-(m + 1 : ℤ) + 1) = (((m + 1) * m : ℕ) : ℤ) := by
      push_cast; ring
    have h1' : 2 * ((-(m + 1 : ℤ) * (-(m + 1 : ℤ) + 1)) / 2) = (((m + 1) * m : ℕ) : ℤ) := by
      have h1m : 2 * ((-(m + 1 : ℤ) * (-(m + 1 : ℤ) + 1)) / 2) =
          (-(m + 1 : ℤ)) * (-(m + 1 : ℤ) + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using h1
      rw [h1m, hmul]
    have h2 : 2 * ((m + 1) * m / 2) = (m + 1) * m := Nat.mul_div_cancel' he
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    omega

private lemma zpow_step_tri {k : Type*} [Field k] {q : k} (hq : q ≠ 0) (s m : ℕ) :
    q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ)) =
    q ^ (-(m : ℤ)) * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * m) := by
  rw [← zpow_add₀ hq]; congr 1; have ht := tri_succ_int s; push_cast at ht ⊢; linarith

private lemma zpow_eq_of_sub_eq_mul_n {k : Type*} [Field k] {q : k} {n : ℕ}
    (hq : _root_.IsPrimitiveRoot q n) (hqn0 : q ≠ 0) {a b c : ℤ}
    (h : a - b = (n : ℤ) * c) : q ^ a = q ^ b := by
  have ha : a = b + (n : ℤ) * c := by linarith
  rw [ha, zpow_add₀ hqn0, zpow_mul, hq.zpow_eq_one, one_zpow, mul_one]

section ZQBinom

variable {A : Type*} [Semiring A]

/-- Integer-bottom Gaussian $q$-binomial coefficient $\binom{n}{m}_q$ for $n \in \mathbb{N}$ and
$m \in \mathbb{Z}$ in a semiring `A`, vanishing when $m < 0$ and agreeing with `QAnalogue.qBinom`
for $m \ge 0$. -/
def zqBinom (q : A) (n : ℕ) (m : ℤ) : A := if m < 0 then 0 else qBinom q n m.toNat

/-- Explicit unfolding of `QAnalogue.zqBinom` in terms of `QAnalogue.qBinom`. -/
lemma zqBinom_def (q : A) (n : ℕ) (m : ℤ) :
    zqBinom q n m = if m < 0 then 0 else qBinom q n m.toNat := rfl

/-- On natural numbers $m \in \mathbb{N}$, `QAnalogue.zqBinom` agrees with `QAnalogue.qBinom`. -/
@[simp, grind =] lemma zqBinom_ofNat (q : A) (n m : ℕ) : zqBinom q n (m : ℤ) = qBinom q n m := by
  simp [zqBinom_def]

/-- Vanishing of `QAnalogue.zqBinom` at negative bottom indices $m < 0$. -/
@[simp, grind =] lemma zqBinom_neg (q : A) (n : ℕ) {m : ℤ} (hm : m < 0) : zqBinom q n m = 0 := by
  simp [zqBinom_def, hm]

/-- Right-zero boundary value $\binom{n}{0}_q = 1$ for `QAnalogue.zqBinom`. -/
@[simp, grind =] lemma zqBinom_zero_right (q : A) (n : ℕ) : zqBinom q n 0 = 1 := by
  simpa using zqBinom_ofNat q n 0

/-- Vanishing of `QAnalogue.zqBinom` when $n < m$. -/
@[simp, grind =] lemma zqBinom_eq_zero_of_lt (q : A) {n : ℕ} {m : ℤ} (h : (n : ℤ) < m) :
    zqBinom q n m = 0 := by
  have hm0 : 0 ≤ m := by omega
  lift m to ℕ using hm0
  rw [zqBinom_ofNat]
  exact qBinom_eq_zero_of_lt q (by omega)

/-- Diagonal evaluation $\binom{n}{n}_q = 1$ for `QAnalogue.zqBinom`. -/
@[grind =] lemma zqBinom_self (q : A) (n : ℕ) : zqBinom q n (n : ℤ) = 1 := by
  rw [zqBinom_ofNat, qBinom_self]

/-- Primary $q$-Pascal recurrence for `QAnalogue.zqBinom`: for all $n \in \mathbb{N}$ and
$m \in \mathbb{Z}$ with $0 \le m$,
$\binom{n + 1}{m}_q = q^{m.\mathrm{toNat}} \binom{n}{m}_q + \binom{n}{m - 1}_q$. -/
theorem zqBinom_succ_succ (q : A) (n : ℕ) {m : ℤ} (hm : 0 ≤ m) :
    zqBinom q (n + 1) m = q ^ m.toNat * zqBinom q n m + zqBinom q n (m - 1) := by
  lift m to ℕ using hm
  cases m with
  | zero => simp
  | succ k =>
    have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hsub, zqBinom_ofNat, zqBinom_ofNat, zqBinom_ofNat, Int.toNat_natCast]
    exact qBinom_succ_succ q n k

/-- Dual $q$-Pascal recurrence for `QAnalogue.zqBinom`: for all $n \in \mathbb{N}$ and
$m \in \mathbb{Z}$,
$\binom{n + 1}{m}_q = \binom{n}{m}_q + q^{(n + 1 - m).\mathrm{toNat}} \binom{n}{m - 1}_q$. -/
theorem zqBinom_succ_succ' (q : A) (n : ℕ) (m : ℤ) :
    zqBinom q (n + 1) m = zqBinom q n m + q ^ (n + 1 - m).toNat * zqBinom q n (m - 1) := by
  rcases lt_or_ge m 0 with hneg | hm0
  · have hneg1 : m - 1 < 0 := by omega
    rw [zqBinom_neg q (n + 1) hneg, zqBinom_neg q n hneg, zqBinom_neg q n hneg1, mul_zero,
      add_zero]
  · lift m to ℕ using hm0
    cases m with
    | zero => simp
    | succ k =>
      have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      have hexp : ((n : ℤ) + 1 - ((k + 1 : ℕ) : ℤ)).toNat = n - k := by omega
      rw [hsub, hexp, zqBinom_ofNat, zqBinom_ofNat, zqBinom_ofNat]
      exact qBinom_succ_succ' q n k

end ZQBinom

section RootOfUnityDomain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain `R`, if $q \ne 1$, then $[n]_q = 0$ if and only if $q^n = 1$. -/
theorem qInt_eq_zero_iff_pow_eq_one {q : R} (hq1 : q ≠ 1) (n : ℕ) :
    qInt q n = 0 ↔ q ^ n = 1 := by
  have h1q : (1 : R) - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  constructor
  · intro h
    have hmul := one_sub_mul_qInt q n
    rw [h, mul_zero] at hmul
    exact (sub_eq_zero.mp hmul.symm).symm
  · intro h
    have hmul := one_sub_mul_qInt q n
    rw [h, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left h1q

/-- Over an integral domain `R`, for a primitive $n$-th root of unity $q$ and $0 < k < n$, the
$q$-integer $[k]_q$ is nonzero. -/
theorem IsPrimitiveRoot.qInt_ne_zero {q : R} {n k : ℕ} (hq : _root_.IsPrimitiveRoot q n)
    (hk0 : 0 < k) (hkn : k < n) : qInt q k ≠ 0 := by
  have hq1 : q ≠ 1 := hq.ne_one (by omega)
  rw [ne_eq, qInt_eq_zero_iff_pow_eq_one hq1 k]
  exact hq.pow_ne_one_of_pos_of_lt hk0.ne' hkn

/-- Over an integral domain `R`, for a primitive $n$-th root of unity $q$ and $k < n$, the
$q$-factorial $[k]_q!$ is nonzero. -/
theorem IsPrimitiveRoot.qFactorial_ne_zero {q : R} {n k : ℕ} (hq : _root_.IsPrimitiveRoot q n)
    (hkn : k < n) : qFactorial q k ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qFactorial_succ]
    exact mul_ne_zero (ih (by omega)) (IsPrimitiveRoot.qInt_ne_zero hq (Nat.succ_pos k) hkn)

/-- Over an integral domain `R`, if $q$ is a primitive $n$-th root of unity with $0 < n$, then
$(n : R) \ne 0$ (in particular, $\mathrm{char}(R) \nmid n$). -/
theorem IsPrimitiveRoot.natCast_ne_zero {q : R} {n : ℕ} (hq : _root_.IsPrimitiveRoot q n)
    (hn : 0 < n) : (n : R) ≠ 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  exact (hq.neZero' (n := n)).out

/-- Over an integral domain `R`, if $q$ is a primitive $n$-th root of unity, then $\binom{n}{m}_q
= 0$ for all $0 < m < n$. -/
theorem IsPrimitiveRoot.qBinom_eq_zero {q : R} {n m : ℕ} (hq : _root_.IsPrimitiveRoot q n)
    (hm0 : 0 < m) (hmn : m < n) : qBinom q n m = 0 := by
  have hq1 : q ≠ 1 := hq.ne_one (by omega)
  have hfac := qBinom_mul_qFactorial q hmn.le
  have hqn0 : qInt q n = 0 := (qInt_eq_zero_iff_pow_eq_one hq1 n).mpr hq.pow_eq_one
  have hfn0 : qFactorial q n = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [qFactorial_succ, hqn0, mul_zero]
  rw [hfn0] at hfac
  have hden : qFactorial q m * qFactorial q (n - m) ≠ 0 :=
    mul_ne_zero (IsPrimitiveRoot.qFactorial_ne_zero hq hmn)
      (IsPrimitiveRoot.qFactorial_ne_zero hq (by omega))
  exact (mul_eq_zero.mp hfac).resolve_right hden

omit [IsDomain R] in
private lemma qBinom_add_of_periodic {q : R} {N : ℕ} (hq : _root_.IsPrimitiveRoot q N) (a : ℕ)
    (f : ℕ → R) (h0 : ∀ m, qBinom q a m = if N ∣ m then f (m / N) else 0) (d m : ℕ) :
    qBinom q (a + d) m =
      ∑ k ∈ Finset.range (d + 1),
        qBinom q d k * (if k ≤ m ∧ N ∣ (m - k) then f ((m - k) / N) else 0) := by
  induction d generalizing m with
  | zero =>
    simp only [add_zero, zero_add, Finset.range_one, Finset.sum_singleton, qBinom_zero_right,
      one_mul, Nat.zero_le, Nat.sub_zero, true_and]
    exact h0 m
  | succ d ih =>
    cases m with
    | zero =>
      rw [qBinom_zero_right, Finset.sum_range_succ']
      have hrest : ∑ x ∈ Finset.range (d + 1), qBinom q (d + 1) (x + 1) *
          (if x + 1 ≤ 0 ∧ N ∣ (0 - (x + 1)) then f ((0 - (x + 1)) / N) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp
      have h00 := h0 0
      simp only [qBinom_zero_right, dvd_zero, ↓reduceIte, Nat.zero_div] at h00
      rw [hrest, zero_add, qBinom_zero_right, one_mul,
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Nat.zero_le 0, dvd_zero N⟩ h),
        Nat.sub_zero, Nat.zero_div, h00]
    | succ m =>
      rw [Nat.add_succ, qBinom_succ_succ, ih (m + 1), ih m, Finset.mul_sum]
      have hterm1 :
          ∑ k ∈ Finset.range (d + 1), q ^ (m + 1) * (qBinom q d k *
            (if k ≤ m + 1 ∧ N ∣ (m + 1 - k) then f ((m + 1 - k) / N) else 0)) =
          ∑ k ∈ Finset.range (d + 1), q ^ k * qBinom q d k *
            (if k ≤ m + 1 ∧ N ∣ (m + 1 - k) then f ((m + 1 - k) / N) else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hc
        · rcases hc with ⟨hle, ⟨c, hc⟩⟩
          have hpow : q ^ (m + 1) = q ^ k := by
            have hm1 : m + 1 = N * c + k := by omega
            rw [hm1, pow_add, pow_mul, hq.pow_eq_one, one_pow, one_mul]
          rw [hpow, mul_assoc]
        · ring
      rw [hterm1]
      have hmid :
          (∑ k ∈ Finset.range d, q ^ (k + 1) * qBinom q d (k + 1) *
            (if k + 1 ≤ m + 1 ∧ N ∣ (m - k) then f ((m - k) / N) else 0)) +
          (∑ k ∈ Finset.range d, qBinom q d k *
            (if k ≤ m ∧ N ∣ (m - k) then f ((m - k) / N) else 0)) =
          ∑ k ∈ Finset.range d, qBinom q (d + 1) (k + 1) *
            (if k + 1 ≤ m + 1 ∧ N ∣ (m - k) then f ((m - k) / N) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hite :
            (if k + 1 ≤ m + 1 ∧ N ∣ (m - k) then f ((m - k) / N) else 0) =
            (if k ≤ m ∧ N ∣ (m - k) then f ((m - k) / N) else 0) :=
          if_congr (by omega) rfl rfl
        rw [hite, qBinom_succ_succ]; ring
      have hlast :
          (if d + 1 ≤ m + 1 ∧ N ∣ (m - d) then f ((m - d) / N) else 0) =
          (if d ≤ m ∧ N ∣ (m - d) then f ((m - d) / N) else 0) :=
        if_congr (by omega) rfl rfl
      rw [Finset.sum_range_succ' _ d, Finset.sum_range_succ _ d]
      conv_rhs => rw [Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ _ d]
      simp only [qBinom_zero_right, qBinom_self, pow_zero, one_mul, Nat.sub_zero,
        Nat.succ_sub_succ_eq_sub]
      rw [hlast]
      linear_combination hmid

private lemma qBinom_mul_N {q : R} {N : ℕ} (hq : _root_.IsPrimitiveRoot q N) (hN : 0 < N) (a : ℕ) :
    ∀ m, qBinom q (a * N) m = if N ∣ m then (Nat.choose a (m / N) : R) else 0 := by
  induction a with
  | zero =>
    intro m
    rw [zero_mul]
    cases m with
    | zero => simp
    | succ m =>
      split_ifs with hdvd
      · have hpos : 0 < (m + 1) / N := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hdvd) hN
        simp [Nat.choose_eq_zero_of_lt hpos]
      · simp
  | succ a ih =>
    intro m
    have hsum := qBinom_add_of_periodic hq (a * N) (fun j ↦ (Nat.choose a j : R)) ih N m
    rw [Nat.add_mul, one_mul, hsum, Finset.sum_range_succ]
    have hsplit :
        ∑ k ∈ Finset.range N, qBinom q N k *
          (if k ≤ m ∧ N ∣ (m - k) then (Nat.choose a ((m - k) / N) : R) else 0) =
        if N ∣ m then (Nat.choose a (m / N) : R) else 0 := by
      rw [Finset.sum_eq_single 0]
      · simp only [qBinom_zero_right, one_mul, Nat.zero_le, Nat.sub_zero, true_and]
      · intro k hk hne
        rw [Finset.mem_range] at hk
        rw [IsPrimitiveRoot.qBinom_eq_zero hq (Nat.pos_of_ne_zero hne) hk, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hN) hnot
    rw [hsplit, qBinom_self, one_mul]
    by_cases hdvd : N ∣ m
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h)]
      obtain ⟨c, rfl⟩ := hdvd
      cases c with
      | zero => simp [Nat.not_le_of_gt hN]
      | succ c =>
        have hle : N ≤ N * (c + 1) := Nat.le_mul_of_pos_right N (Nat.succ_pos c)
        have hsub : N * (c + 1) - N = N * c := by rw [Nat.mul_succ, Nat.add_sub_cancel]
        have hdvd' : N ∣ N * (c + 1) - N := by rw [hsub]; exact dvd_mul_right N c
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hle, hdvd'⟩ h), hsub,
          Nat.mul_div_cancel_left (c + 1) hN, Nat.mul_div_cancel_left c hN,
          Nat.choose_succ_succ, Nat.cast_add, add_comm]
    · have hnot : ¬ (N ≤ m ∧ N ∣ m - N) := by
        rintro ⟨hle, ⟨c, hc⟩⟩
        refine hdvd ⟨c + 1, ?_⟩
        rw [Nat.mul_succ]; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_add]

/-- Radford's $q$-Lucas theorem over an integral domain `R`: if $q$ is a primitive $N$-th root of
unity with $0 < N$, then for all $n, m \in \mathbb{N}$,
$\binom{n}{m}_q = \binom{n \bmod N}{m \bmod N}_q \binom{n / N}{m / N}$. -/
theorem IsPrimitiveRoot.qBinom_radford_lucas {q : R} {N : ℕ} (hq : _root_.IsPrimitiveRoot q N)
    (hN : 0 < N) (n m : ℕ) :
    qBinom q n m = qBinom q (n % N) (m % N) * (Nat.choose (n / N) (m / N) : R) := by
  have hsum := qBinom_add_of_periodic hq (n / N * N) (fun j ↦ (Nat.choose (n / N) j : R))
    (qBinom_mul_N hq hN (n / N)) (n % N) m
  have hn : n / N * N + n % N = n := by rw [mul_comm, Nat.div_add_mod]
  rw [hn] at hsum; rw [hsum]
  by_cases hmr : m % N ≤ n % N
  · rw [Finset.sum_eq_single (m % N)]
    · have hle : m % N ≤ m := Nat.mod_le m N
      have hsub : m - m % N = N * (m / N) := by have := Nat.div_add_mod m N; omega
      have hdvd : N ∣ m - m % N := by rw [hsub]; exact dvd_mul_right N (m / N)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hle, hdvd⟩ h), hsub,
        Nat.mul_div_cancel_left (m / N) hN]
    · intro k hk hne
      rw [Finset.mem_range] at hk
      have hkn : k < N := lt_of_le_of_lt (by omega : k ≤ n % N) (Nat.mod_lt n hN)
      have hnot : ¬ (k ≤ m ∧ N ∣ m - k) := by
        rintro ⟨hle, ⟨c, hc⟩⟩
        have hmod : m % N = k := by
          have hm : m = k + N * c := by omega
          rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hkn]
        exact hne hmod.symm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [qBinom_eq_zero_of_lt q (by omega), zero_mul]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hkn : k < N := lt_of_le_of_lt (by omega : k ≤ n % N) (Nat.mod_lt n hN)
    have hnot : ¬ (k ≤ m ∧ N ∣ m - k) := by
      rintro ⟨hle, ⟨c, hc⟩⟩
      have hmod : m % N = k := by
        have hm : m = k + N * c := by omega
        rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hkn]
      omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]

end RootOfUnityDomain

section QBinomFieldRatio

variable {k : Type*} [Field k]

/-- Over a field `k`, when $m \le n$ and the denominators $[m]_q!$ and $[n - m]_q!$ are nonzero,
$\binom{n}{m}_q = [n]_q! / ([n - m]_q! [m]_q!)$. -/
theorem qBinom_eq_qFactorial_div {q : k} {n m : ℕ} (hm : m ≤ n)
    (hfm : qFactorial q m ≠ 0) (hfnm : qFactorial q (n - m) ≠ 0) :
    qBinom q n m = qFactorial q n / (qFactorial q (n - m) * qFactorial q m) := by
  rw [eq_div_iff (mul_ne_zero hfnm hfm), mul_comm (qFactorial q (n - m)),
    qBinom_mul_qFactorial q hm]

/-- Over a field `k`, when $0 < m < n$ and $[n - 1]_q! \ne 0$,
$\binom{n}{m}_q = [n]_q! / ([n - m]_q! [m]_q!)$. -/
theorem qBinom_eq_qFactorial_div_of_pred {q : k} {n m : ℕ} (hm0 : 0 < m) (hmn : m < n)
    (hpred : qFactorial q (n - 1) ≠ 0) :
    qBinom q n m = qFactorial q n / (qFactorial q (n - m) * qFactorial q m) := by
  have hfac_ne : ∀ r, r ≤ n - 1 → qFactorial q r ≠ 0 := by
    intro r hr hzero
    have hfac_zero : ∀ d, qFactorial q (r + d) = 0 := fun d ↦ by
      induction d with
      | zero => simpa using hzero
      | succ d ihd => rw [Nat.add_succ, qFactorial_succ, ihd, zero_mul]
    have hcontra := hfac_zero (n - 1 - r)
    rw [Nat.add_sub_cancel' hr] at hcontra
    exact hpred hcontra
  exact qBinom_eq_qFactorial_div hmn.le (hfac_ne m (by omega)) (hfac_ne (n - m) (by omega))

end QBinomFieldRatio

section GeneralIdentitiesRing

variable {R : Type*} [CommRing R]

/-- Three-term product identity for `QAnalogue.qBinom` in a commutative ring `R`: for
$k \le i \le j$, $\binom{j}{k}_q \binom{j - k}{i - k}_q = \binom{j}{i}_q \binom{i}{k}_q$. -/
theorem qBinom_mul_qBinom_sub (q : R) {i j k : ℕ} (hki : k ≤ i) (hij : i ≤ j) :
    qBinom q j k * qBinom q (j - k) (i - k) = qBinom q j i * qBinom q i k := by
  have h := (qBinom_mul_qBinom_add q (n := j) (r := i - k) (k := k) (by omega)).symm
  rwa [Nat.sub_add_cancel hki] at h

/-- Three-term product identity with integer-bottom `QAnalogue.zqBinom` in a commutative ring `R`:
for $k \le j$, $\binom{j}{k}_q \binom{j - k}{i - k}_q = \binom{j}{i}_q \binom{i}{k}_q$. -/
theorem qBinom_mul_zqBinom_sub (q : R) {i j k : ℕ} (hkj : k ≤ j) :
    qBinom q j k * zqBinom q (j - k) ((i : ℤ) - k) = qBinom q j i * qBinom q i k := by
  by_cases hki : k ≤ i
  · have hsub : (i : ℤ) - k = ((i - k : ℕ) : ℤ) := by omega
    rw [hsub, zqBinom_ofNat]
    by_cases hij : i ≤ j
    · exact qBinom_mul_qBinom_sub q hki hij
    · have hjklt : j - k < i - k := by omega
      have hjlt : j < i := by omega
      rw [qBinom_eq_zero_of_lt q hjklt, qBinom_eq_zero_of_lt q hjlt, mul_zero, zero_mul]
  · have hneg : (i : ℤ) - k < 0 := by omega
    have hilt : i < k := by omega
    rw [zqBinom_neg q (j - k) hneg, qBinom_eq_zero_of_lt q hilt, mul_zero, mul_zero]

/-- Alternating $q$-binomial summation identity in any commutative ring `R`:
$\sum_{l = 0}^j (-1)^l q^{s l + l (l + 1) / 2} \binom{j}{l}_q \binom{j + t - l}{j + s}_q =
\binom{t}{s}_q$. -/
theorem sum_neg_one_pow_mul_qBinom_mul_qBinom_add (q : R) (j t s : ℕ) :
    ∑ l ∈ Finset.range (j + 1),
      (-1 : R) ^ l * q ^ (s * l + l * (l + 1) / 2) *
        qBinom q j l * qBinom q (j + t - l) (j + s) = qBinom q t s := by
  induction j generalizing t s with
  | zero => simp
  | succ j ih =>
    have hsplit :
        ∑ l ∈ Finset.range (j + 1 + 1),
          (-1 : R) ^ l * q ^ (s * l + l * (l + 1) / 2) *
            qBinom q (j + 1) l * qBinom q (j + 1 + t - l) (j + 1 + s) =
        qBinom q (j + 1 + t) (j + 1 + s) +
          ∑ l ∈ Finset.range (j + 1),
            (-1 : R) ^ (l + 1) * q ^ (s * (l + 1) + (l + 1) * (l + 2) / 2) *
              qBinom q (j + 1) (l + 1) * qBinom q (j + t - l) (j + 1 + s) := by
      rw [Finset.sum_range_succ' _ (j + 1), add_comm]
      simp only [pow_zero, mul_zero, zero_mul, Nat.zero_div, add_zero, one_mul, qBinom_zero_right,
        Nat.sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show j + 1 + t - (l + 1) = j + t - l by omega]
    rw [hsplit]
    have hrec :
        ∑ l ∈ Finset.range (j + 1),
          (-1 : R) ^ (l + 1) * q ^ (s * (l + 1) + (l + 1) * (l + 2) / 2) *
            qBinom q (j + 1) (l + 1) * qBinom q (j + t - l) (j + 1 + s) =
        (∑ l ∈ Finset.range (j + 1),
          (-1 : R) ^ (l + 1) * q ^ (s * (l + 1) + (l + 1) * (l + 2) / 2) *
            (q ^ (l + 1) * qBinom q j (l + 1)) * qBinom q (j + t - l) (j + 1 + s)) +
        (∑ l ∈ Finset.range (j + 1),
          (-1 : R) ^ (l + 1) * q ^ (s * (l + 1) + (l + 1) * (l + 2) / 2) *
            qBinom q j l * qBinom q (j + t - l) (j + 1 + s)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by rw [qBinom_succ_succ]; ring
    rw [hrec]
    have hS1 :
        qBinom q (j + 1 + t) (j + 1 + s) +
          ∑ l ∈ Finset.range (j + 1),
            (-1 : R) ^ (l + 1) * q ^ (s * (l + 1) + (l + 1) * (l + 2) / 2) *
              (q ^ (l + 1) * qBinom q j (l + 1)) * qBinom q (j + t - l) (j + 1 + s) =
        ∑ l ∈ Finset.range (j + 1),
          (-1 : R) ^ l * q ^ ((s + 1) * l + l * (l + 1) / 2) *
            qBinom q j l * qBinom q (j + (t + 1) - l) (j + (s + 1)) := by
      conv_rhs => rw [Finset.sum_range_succ' _ j]
      conv_lhs => arg 2; rw [Finset.sum_range_succ _ j]
      rw [qBinom_eq_zero_of_lt q (Nat.lt_succ_self j), mul_zero, mul_zero, zero_mul, add_zero]
      simp only [pow_zero, mul_zero, zero_mul, Nat.zero_div, add_zero, one_mul, qBinom_zero_right,
        Nat.sub_zero]
      rw [show j + 1 + t = j + (t + 1) by omega, show j + 1 + s = j + (s + 1) by omega, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hexp : s * (l + 1) + (l + 1) * (l + 2) / 2 + (l + 1) =
          (s + 1) * (l + 1) + (l + 1) * (l + 1 + 1) / 2 := by ring
      rw [show j + t - l = j + (t + 1) - (l + 1) by omega]
      calc
        (-1 : R) ^ (l + 1) * q ^ (s * (l + 1) + (l + 1) * (l + 2) / 2) *
            (q ^ (l + 1) * qBinom q j (l + 1)) * qBinom q (j + (t + 1) - (l + 1)) (j + (s + 1))
          = (-1 : R) ^ (l + 1) *
              (q ^ (s * (l + 1) + (l + 1) * (l + 2) / 2) * q ^ (l + 1)) *
              qBinom q j (l + 1) * qBinom q (j + (t + 1) - (l + 1)) (j + (s + 1)) := by ring
        _ = (-1 : R) ^ (l + 1) * q ^ ((s + 1) * (l + 1) + (l + 1) * (l + 1 + 1) / 2) *
              qBinom q j (l + 1) * qBinom q (j + (t + 1) - (l + 1)) (j + (s + 1)) := by
              rw [← pow_add, hexp]
    have hS2 :
        ∑ l ∈ Finset.range (j + 1),
          (-1 : R) ^ (l + 1) * q ^ (s * (l + 1) + (l + 1) * (l + 2) / 2) *
            qBinom q j l * qBinom q (j + t - l) (j + 1 + s) =
        -(q ^ (s + 1) * ∑ l ∈ Finset.range (j + 1),
          (-1 : R) ^ l * q ^ ((s + 1) * l + l * (l + 1) / 2) *
            qBinom q j l * qBinom q (j + t - l) (j + (s + 1))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hexp : s * (l + 1) + (l + 1) * (l + 2) / 2 =
          (s + 1) + ((s + 1) * l + l * (l + 1) / 2) := by
        have ht := tri_succ_nat l
        have hmul : s * (l + 1) + (l + 1) = (s + 1) + (s + 1) * l := by ring
        omega
      rw [show j + 1 + s = j + (s + 1) by omega, pow_succ, hexp, pow_add]; ring
    rw [← add_assoc, hS1, hS2, ih (t + 1) (s + 1), ih t (s + 1), qBinom_succ_succ]; ring

/-- Adjacent $q$-binomial identity in any commutative ring `R`: for $l < t$,
$(1 - q^{t - l}) \binom{t}{l}_q + q^{l + 1} \binom{t}{l + 1}_q = \binom{t}{l + 1}_q$. -/
theorem one_sub_pow_mul_qBinom_add (q : R) {t l : ℕ} (hlt : l < t) :
    (1 - q ^ (t - l)) * qBinom q t l + q ^ (l + 1) * qBinom q t (l + 1) = qBinom q t (l + 1) := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hpoly :
      (1 - (Polynomial.X : Polynomial ℤ) ^ (t' + 1 - l)) * polyQBinom ℤ (t' + 1) l +
        (Polynomial.X : Polynomial ℤ) ^ (l + 1) * polyQBinom ℤ (t' + 1) (l + 1) =
      polyQBinom ℤ (t' + 1) (l + 1) := by
    have hp1 := qBinom_succ_mul_qInt (Polynomial.X : Polynomial ℤ) t' l
    have hp2 := qBinom_mul_qInt_sub (Polynomial.X : Polynomial ℤ) t' l
    have hpmul : polyQBinom ℤ (t' + 1) (l + 1) * polyQInt ℤ (l + 1) =
        polyQBinom ℤ (t' + 1) l * polyQInt ℤ (t' + 1 - l) := by
      simpa [polyQBinom_def, polyQInt_def] using hp1.trans hp2.symm
    have hptele := congrArg ((1 - (Polynomial.X : Polynomial ℤ)) * ·) hpmul
    have h1l := one_sub_mul_qInt (Polynomial.X : Polynomial ℤ) (l + 1)
    have h1r := one_sub_mul_qInt (Polynomial.X : Polynomial ℤ) (t' + 1 - l)
    rw [← polyQInt_def] at h1l h1r
    have heq :
        polyQBinom ℤ (t' + 1) (l + 1) * (1 - (Polynomial.X : Polynomial ℤ) ^ (l + 1)) =
        polyQBinom ℤ (t' + 1) l * (1 - (Polynomial.X : Polynomial ℤ) ^ (t' + 1 - l)) := calc
      polyQBinom ℤ (t' + 1) (l + 1) * (1 - (Polynomial.X : Polynomial ℤ) ^ (l + 1))
        = (1 - Polynomial.X) * (polyQBinom ℤ (t' + 1) (l + 1) * polyQInt ℤ (l + 1)) := by
            rw [← h1l]; ring
      _ = (1 - Polynomial.X) * (polyQBinom ℤ (t' + 1) l * polyQInt ℤ (t' + 1 - l)) := hptele
      _ = polyQBinom ℤ (t' + 1) l * (1 - (Polynomial.X : Polynomial ℤ) ^ (t' + 1 - l)) := by
            rw [← h1r]; ring
    linear_combination -heq
  have heval := congrArg (Polynomial.aeval q) hpoly
  simpa only [map_add, map_mul, map_sub, map_one, map_pow, Polynomial.aeval_X,
    aeval_polyQBinom] using heval

end GeneralIdentitiesRing

section GeneralIdentitiesField

variable {k : Type*} [Field k]

/-- Reciprocal-parameter identity for Gaussian $q$-binomial coefficients over a field `k`:
for $q \ne 0$ and $m \le n$, $\binom{n}{m}_q = q^{m (n - m)} \binom{n}{m}_{q^{-1}}$. -/
theorem qBinom_eq_pow_mul_qBinom_inv {q : k} (hq : q ≠ 0) {n m : ℕ} (hm : m ≤ n) :
    qBinom q n m = q ^ (m * (n - m)) * qBinom q⁻¹ n m := by
  induction n generalizing m with
  | zero => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm; simp
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      rcases eq_or_lt_of_le hm with heq | hlt
      · obtain rfl : m = n := Nat.succ.inj heq; simp
      · have h1 : n + 1 - (m + 1) = n - m := by omega
        have h2 : (m + 1) * (n - m) = (m + 1) + (m + 1) * (n - (m + 1)) := by
          have : n - m = (n - (m + 1)) + 1 := by omega
          rw [this]; ring
        have h3 : (m + 1) * (n - m) = m * (n - m) + (n - m) := by ring
        rw [qBinom_succ_succ q n m, ih (by omega), ih (by omega), qBinom_succ_succ' q⁻¹ n m,
          mul_add]
        congr 1
        · rw [h1, h2, ← mul_assoc, ← pow_add]
        · rw [h1, h3, pow_add, inv_pow]
          have hpow : q ^ (n - m) * (q ^ (n - m))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hq)
          linear_combination q ^ (m * (n - m)) * qBinom q⁻¹ n m * hpow.symm

/-- Alternating Gaussian $q$-binomial vanishing sum over a field `k`: for $q \ne 0$ and $1 \le m$,
$\sum_{r = 0}^m (-1)^r \binom{m}{r}_q q^{r (r + 1) / 2 - r m} = 0$. -/
theorem sum_neg_one_pow_mul_qBinom_eq_zero {q : k} (hq : q ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∑ r ∈ Finset.range (m + 1),
      (-1 : k) ^ r * qBinom q m r *
        q ^ ((((r * (r + 1)) / 2 : ℕ) : ℤ) - (r : ℤ) * m) = 0 := by
  have h := (qFallingFactorial_eq_sum_qBinom q (1 : k) (q ^ (1 - (m : ℤ))) m).symm
  have hzero : qFallingFactorial q (1 : k) (q ^ (1 - (m : ℤ))) m = 0 := by
    rw [qFallingFactorial_def]
    refine Finset.prod_eq_zero (i := m - 1) (Finset.mem_range.mpr (by omega)) ?_
    rw [← zpow_natCast q (m - 1), ← zpow_add₀ hq,
      show ((m - 1 : ℕ) : ℤ) + (1 - (m : ℤ)) = 0 by omega, zpow_zero, sub_self]
  rw [hzero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [one_pow, mul_one, ← zpow_natCast (q ^ (1 - (m : ℤ))) r, ← zpow_mul, ← zpow_natCast q]
  have htri : (r.choose 2 : ℤ) + (1 - (m : ℤ)) * (r : ℤ) =
      (((r * (r + 1)) / 2 : ℕ) : ℤ) - (r : ℤ) * m := by
    have hch : r.choose 2 + r = r * (r + 1) / 2 := by
      have h1 : (r + 1).choose 2 = r.choose 2 + r := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have h2 : 2 * ((r + 1).choose 2) = r * (r + 1) := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (r + 1)]
        exact Nat.mul_div_cancel' (Nat.even_mul_succ_self r).two_dvd
      have h3 : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self r).two_dvd
      omega
    have hchz : (r.choose 2 : ℤ) + (r : ℤ) = ((r * (r + 1) / 2 : ℕ) : ℤ) := by exact_mod_cast hch
    linarith
  calc
    (-1 : k) ^ r * qBinom q m r * q ^ ((((r * (r + 1)) / 2 : ℕ) : ℤ) - (r : ℤ) * m)
      = (-1 : k) ^ r * qBinom q m r *
          (q ^ (r.choose 2 : ℤ) * q ^ ((1 - (m : ℤ)) * (r : ℤ))) := by
          rw [← zpow_add₀ hq, htri]
    _ = (-1 : k) ^ r * q ^ (r.choose 2 : ℤ) * qBinom q m r *
          q ^ ((1 - (m : ℤ)) * (r : ℤ)) := by ring

/-- Shifted alternating $q$-binomial identity over a field `k`: for $q \ne 0$,
$\sum_{s = 0}^m (-1)^{m - s} q^{s (s + 1) / 2 - s m} \binom{m}{s}_q \binom{s + t}{l}_q =
q^{m (m + 1) / 2 + m (t - l)} \binom{t}{l - m}_q$. -/
theorem sum_neg_one_pow_sub_mul_qBinom_mul_qBinom_add {q : k} (hq : q ≠ 0) (m t l : ℕ) :
    ∑ s ∈ Finset.range (m + 1),
      (-1 : k) ^ (m - s) * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * m) *
        qBinom q m s * qBinom q (s + t) l =
    q ^ ((((m * (m + 1)) / 2 : ℕ) : ℤ) + (m : ℤ) * ((t : ℤ) - l)) *
      zqBinom q t ((l : ℤ) - m) := by
  induction m generalizing t l with
  | zero => simp
  | succ m ih =>
    have hsplit :
        ∑ s ∈ Finset.range (m + 1 + 1),
          (-1 : k) ^ (m + 1 - s) *
            q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * ((m + 1 : ℕ) : ℤ)) *
            qBinom q (m + 1) s * qBinom q (s + t) l =
        (-1 : k) ^ (m + 1) * qBinom q t l +
          (∑ s ∈ Finset.range (m + 1),
            (-1 : k) ^ (m - s) *
              q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ)) *
              q ^ (s + 1) * qBinom q m (s + 1) * qBinom q (s + 1 + t) l) +
          (∑ s ∈ Finset.range (m + 1),
            (-1 : k) ^ (m - s) *
              q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ)) *
              qBinom q m s * qBinom q (s + 1 + t) l) := by
      rw [Finset.sum_range_succ' _ (m + 1)]
      simp only [Nat.sub_zero, Nat.zero_div, Nat.cast_zero, zero_mul, sub_zero, zpow_zero,
        mul_one, qBinom_zero_right, zero_add]
      rw [add_assoc, add_comm _ ((-1 : k) ^ (m + 1) * qBinom q t l)]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub, qBinom_succ_succ]; ring
    have hS1 :
        (-1 : k) ^ (m + 1) * qBinom q t l +
          ∑ s ∈ Finset.range (m + 1),
            (-1 : k) ^ (m - s) *
              q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ)) *
              q ^ (s + 1) * qBinom q m (s + 1) * qBinom q (s + 1 + t) l =
        -(∑ s ∈ Finset.range (m + 1),
          (-1 : k) ^ (m - s) * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * m) *
            qBinom q m s * qBinom q (s + t) l) := by
      conv_rhs => rw [Finset.sum_range_succ' _ m, neg_add]
      conv_lhs => arg 2; rw [Finset.sum_range_succ _ m]
      rw [qBinom_eq_zero_of_lt q (Nat.lt_succ_self m), mul_zero, zero_mul, add_zero]
      simp only [Nat.sub_zero, Nat.zero_div, Nat.cast_zero, zero_mul, sub_zero, zpow_zero,
        mul_one, qBinom_zero_right, zero_add]
      rw [add_comm]
      have h0 : (-1 : k) ^ (m + 1) * qBinom q t l = -((-1 : k) ^ m * qBinom q t l) := by
        rw [pow_succ]; ring
      rw [h0]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      have hsign : (-1 : k) ^ (m - s) = -((-1 : k) ^ (m - (s + 1))) := by
        rw [show m - s = (m - (s + 1)) + 1 by omega, pow_succ]; ring
      have hpow :
          q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ)) *
            q ^ (s + 1) =
          q ^ ((((s + 1) * (s + 1 + 1) / 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) * m) := by
        rw [← zpow_natCast q (s + 1), ← zpow_add₀ hq]; congr 1
        rw [show s + 1 + 1 = s + 2 from rfl]; push_cast; ring
      linear_combination
        q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ)) *
          q ^ (s + 1) * qBinom q m (s + 1) * qBinom q (s + 1 + t) l * hsign -
        (-1 : k) ^ (m - (s + 1)) * qBinom q m (s + 1) * qBinom q (s + 1 + t) l * hpow
    have hS2 :
        ∑ s ∈ Finset.range (m + 1),
          (-1 : k) ^ (m - s) *
            q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ)) *
            qBinom q m s * qBinom q (s + 1 + t) l =
        q ^ (-(m : ℤ)) * ∑ s ∈ Finset.range (m + 1),
          (-1 : k) ^ (m - s) * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * m) *
            qBinom q m s * qBinom q (s + (t + 1)) l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show s + 1 + t = s + (t + 1) by omega, zpow_step_tri hq s m]; ring
    rw [hsplit, hS1, hS2, ih t l, ih (t + 1) l]
    have hcoeff1 :
        q ^ (-(m : ℤ)) * q ^ ((((m * (m + 1)) / 2 : ℕ) : ℤ) + (m : ℤ) * ((t + 1 : ℕ) - (l : ℤ))) =
        q ^ ((((m * (m + 1)) / 2 : ℕ) : ℤ) + (m : ℤ) * ((t : ℤ) - l)) := by
      rw [← zpow_add₀ hq]; congr 1; push_cast; ring
    rw [← mul_assoc (q ^ (-(m : ℤ))), hcoeff1]
    have hrec_z := zqBinom_succ_succ' q t ((l : ℤ) - m)
    rw [show (l : ℤ) - m - 1 = (l : ℤ) - ((m + 1 : ℕ) : ℤ) by push_cast; ring] at hrec_z
    rw [hrec_z]
    have hcancel :
        -(q ^ ((((m * (m + 1)) / 2 : ℕ) : ℤ) + (m : ℤ) * ((t : ℤ) - l)) *
            zqBinom q t ((l : ℤ) - m)) +
          q ^ ((((m * (m + 1)) / 2 : ℕ) : ℤ) + (m : ℤ) * ((t : ℤ) - l)) *
            (zqBinom q t ((l : ℤ) - m) +
              q ^ ((t : ℤ) + 1 - ((l : ℤ) - m)).toNat *
                zqBinom q t ((l : ℤ) - ((m + 1 : ℕ) : ℤ))) =
        q ^ ((((m * (m + 1)) / 2 : ℕ) : ℤ) + (m : ℤ) * ((t : ℤ) - l)) *
          q ^ ((t : ℤ) + 1 - ((l : ℤ) - m)).toNat *
          zqBinom q t ((l : ℤ) - ((m + 1 : ℕ) : ℤ)) := by ring
    rw [hcancel]
    by_cases hlm : (l : ℤ) - ((m + 1 : ℕ) : ℤ) ≤ t
    · have hnn : 0 ≤ (t : ℤ) + 1 - ((l : ℤ) - m) := by omega
      rw [← zpow_natCast q ((t : ℤ) + 1 - ((l : ℤ) - m)).toNat, Int.toNat_of_nonneg hnn,
        ← zpow_add₀ hq]
      congr 2
      have ht := tri_succ_int m
      rw [show m + 1 + 1 = m + 2 from rfl]
      push_cast at ht ⊢; linarith
    · rw [zqBinom_eq_zero_of_lt q (by omega), mul_zero, mul_zero]

private lemma sum_qBinom_triple_core {q : k} (hq : q ≠ 0) (m s t : ℕ) :
    q ^ (-(s : ℤ) * (m : ℤ)) *
      ∑ r ∈ Finset.range (m + 1),
        (-1 : k) ^ r * q ^ (((r * (r - 1)) / 2 : ℕ) : ℤ) *
          qBinom q m r * zqBinom q (m + t - r) ((s : ℤ) - r) = qBinom q t s := by
  induction m generalizing s t with
  | zero => simp
  | succ m ihm =>
    have hsum_split :
        ∑ r ∈ Finset.range (m + 1 + 1),
          (-1 : k) ^ r * q ^ (((r * (r - 1)) / 2 : ℕ) : ℤ) *
            qBinom q (m + 1) r * zqBinom q (m + 1 + t - r) ((s : ℤ) - r) =
        (∑ r ∈ Finset.range (m + 1),
          (-1 : k) ^ r * q ^ (((r * (r - 1)) / 2 : ℕ) : ℤ) *
            q ^ r * qBinom q m r * zqBinom q (m + (t + 1) - r) ((s : ℤ) - r)) +
        (∑ r ∈ Finset.range (m + 1),
          (-1 : k) ^ (r + 1) * q ^ ((((r + 1) * r) / 2 : ℕ) : ℤ) *
            qBinom q m r * zqBinom q (m + t - r) ((s : ℤ) - (r + 1))) := by
      rw [Finset.sum_range_succ' _ (m + 1)]
      conv_rhs => arg 1; rw [Finset.sum_range_succ' _ m]
      simp only [pow_zero, zero_mul, Nat.zero_div, Nat.cast_zero, zpow_zero,
        one_mul, qBinom_zero_right, Nat.sub_zero, sub_zero, zqBinom_ofNat]
      have hmid_eq :
          ∑ r ∈ Finset.range (m + 1),
            (-1 : k) ^ (r + 1) * q ^ ((((r + 1) * (r + 1 - 1)) / 2 : ℕ) : ℤ) *
              qBinom q (m + 1) (r + 1) *
              zqBinom q (m + 1 + t - (r + 1)) ((s : ℤ) - ((r + 1 : ℕ) : ℤ)) =
          (∑ r ∈ Finset.range m,
            (-1 : k) ^ (r + 1) * q ^ ((((r + 1) * (r + 1 - 1)) / 2 : ℕ) : ℤ) *
              q ^ (r + 1) * qBinom q m (r + 1) *
              zqBinom q (m + (t + 1) - (r + 1)) ((s : ℤ) - ((r + 1 : ℕ) : ℤ))) +
          (∑ r ∈ Finset.range (m + 1),
            (-1 : k) ^ (r + 1) * q ^ ((((r + 1) * r) / 2 : ℕ) : ℤ) *
              qBinom q m r * zqBinom q (m + t - r) ((s : ℤ) - (r + 1))) := by
        have h1 :
            ∑ r ∈ Finset.range (m + 1),
              (-1 : k) ^ (r + 1) * q ^ ((((r + 1) * (r + 1 - 1)) / 2 : ℕ) : ℤ) *
                qBinom q (m + 1) (r + 1) *
                zqBinom q (m + 1 + t - (r + 1)) ((s : ℤ) - ((r + 1 : ℕ) : ℤ)) =
            (∑ r ∈ Finset.range (m + 1),
              (-1 : k) ^ (r + 1) * q ^ ((((r + 1) * (r + 1 - 1)) / 2 : ℕ) : ℤ) *
                q ^ (r + 1) * qBinom q m (r + 1) *
                zqBinom q (m + (t + 1) - (r + 1)) ((s : ℤ) - ((r + 1 : ℕ) : ℤ))) +
            (∑ r ∈ Finset.range (m + 1),
              (-1 : k) ^ (r + 1) * q ^ ((((r + 1) * r) / 2 : ℕ) : ℤ) *
                qBinom q m r * zqBinom q (m + t - r) ((s : ℤ) - (r + 1))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [show m + 1 + t - (r + 1) = m + t - r by omega,
            show m + (t + 1) - (r + 1) = m + t - r by omega,
            show (s : ℤ) - ((r + 1 : ℕ) : ℤ) = (s : ℤ) - (r + 1) by push_cast; ring,
            Nat.add_sub_cancel, qBinom_succ_succ]
          ring
        rw [h1]; congr 1
        rw [Finset.sum_range_succ, qBinom_eq_zero_of_lt q (Nat.lt_succ_self m), mul_zero,
          zero_mul, add_zero]
      rw [hmid_eq, show m + 1 + t = m + (t + 1) by omega]; ring
    rw [hsum_split]
    have hcancel :
        (∑ r ∈ Finset.range (m + 1),
          (-1 : k) ^ r * q ^ (((r * (r - 1)) / 2 : ℕ) : ℤ) *
            q ^ r * qBinom q m r * zqBinom q (m + (t + 1) - r) ((s : ℤ) - r)) +
        (∑ r ∈ Finset.range (m + 1),
          (-1 : k) ^ (r + 1) * q ^ ((((r + 1) * r) / 2 : ℕ) : ℤ) *
            qBinom q m r * zqBinom q (m + t - r) ((s : ℤ) - (r + 1))) =
        q ^ (s : ℤ) * ∑ r ∈ Finset.range (m + 1),
          (-1 : k) ^ r * q ^ (((r * (r - 1)) / 2 : ℕ) : ℤ) *
            qBinom q m r * zqBinom q (m + t - r) ((s : ℤ) - r) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [show m + (t + 1) - r = (m + t - r) + 1 by omega]
      by_cases hrs : r ≤ s
      · have hrec := zqBinom_succ_succ q (m + t - r) (by omega : 0 ≤ (s : ℤ) - r)
        rw [show (s : ℤ) - r - 1 = (s : ℤ) - (r + 1) by ring,
          show ((s : ℤ) - r).toNat = s - r by omega] at hrec
        have hpow1 : q ^ r * q ^ (s - r) = q ^ (s : ℤ) := by
          rw [← pow_add, Nat.add_sub_cancel' hrs, zpow_natCast]
        have hpow2 :
            q ^ ((((r + 1) * r) / 2 : ℕ) : ℤ) =
            q ^ (((r * (r - 1)) / 2 : ℕ) : ℤ) * q ^ r := by
          rw [← zpow_natCast q r, ← zpow_add₀ hq, tri_pred_int]
        rw [hrec, hpow2, pow_succ]
        linear_combination (-1 : k) ^ r * q ^ (((r * (r - 1)) / 2 : ℕ) : ℤ) * qBinom q m r *
          zqBinom q (m + t - r) ((s : ℤ) - r) * hpow1
      · rw [zqBinom_neg q (m + t - r + 1) (by omega), zqBinom_neg q (m + t - r) (by omega),
          zqBinom_neg q (m + t - r) (by omega)]
        ring
    rw [hcancel, ← mul_assoc, ← zpow_add₀ hq,
      show -(s : ℤ) * ((m + 1 : ℕ) : ℤ) + (s : ℤ) = -(s : ℤ) * (m : ℤ) by push_cast; ring]
    exact ihm s t

/-- Triple $q$-binomial alternating summation identity over a field `k`: for $q \ne 0$,
$q^{s (i - j)} \sum_{l = 0}^j \binom{j}{l}_q \binom{j + t - l}{i + s - l}_q \binom{l}{i}_q
(-1)^{i - l} q^{(i - l) (i - l + 1) / 2} = \binom{j}{i}_q \binom{t}{s}_q$. -/
theorem sum_qBinom_triple_eq_qBinom_mul {q : k} (hq : q ≠ 0) (i j s t : ℕ) :
    q ^ ((s : ℤ) * ((i : ℤ) - j)) *
      ∑ l ∈ Finset.range (j + 1),
        qBinom q j l * zqBinom q (j + t - l) ((i + s : ℤ) - l) * qBinom q l i *
          (-1 : k) ^ ((i : ℤ) - l) * q ^ (((i : ℤ) - l) * ((i : ℤ) - l + 1) / 2) =
    qBinom q j i * qBinom q t s := by
  by_cases hij : i ≤ j
  · have hsplit :
        ∑ l ∈ Finset.range (j + 1),
          qBinom q j l * zqBinom q (j + t - l) ((i + s : ℤ) - l) * qBinom q l i *
            (-1 : k) ^ ((i : ℤ) - l) * q ^ (((i : ℤ) - l) * ((i : ℤ) - l + 1) / 2) =
        qBinom q j i *
          ∑ r ∈ Finset.range (j - i + 1),
            (-1 : k) ^ r * q ^ (((r * (r - 1)) / 2 : ℕ) : ℤ) *
              qBinom q (j - i) r * zqBinom q (j - i + t - r) ((s : ℤ) - r) := by
      rw [show j + 1 = i + (j - i + 1) by omega, Finset.sum_range_add]
      have hlow : ∑ l ∈ Finset.range i, qBinom q j l * zqBinom q (j + t - l) ((i + s : ℤ) - l) *
          qBinom q l i * (-1 : k) ^ ((i : ℤ) - l) *
          q ^ (((i : ℤ) - l) * ((i : ℤ) - l + 1) / 2) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        rw [qBinom_eq_zero_of_lt q (Finset.mem_range.mp hl), mul_zero, zero_mul, zero_mul]
      rw [hlow, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      have hprod := qBinom_mul_qBinom_add q (n := j) (r := r) (k := i) (by omega)
      rw [add_comm i r, show j + t - (r + i) = j - i + t - r by omega,
        show (i + s : ℤ) - ((r + i : ℕ) : ℤ) = (s : ℤ) - r by push_cast; ring,
        show (i : ℤ) - ((r + i : ℕ) : ℤ) = -(r : ℤ) by push_cast; ring,
        show (-1 : k) ^ (-(r : ℤ)) = (-1 : k) ^ r by
          rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one],
        int_tri_neg_eq]
      linear_combination zqBinom q (j - i + t - r) ((s : ℤ) - r) * (-1 : k) ^ r *
        q ^ (((r * (r - 1)) / 2 : ℕ) : ℤ) * hprod
    rw [hsplit, ← mul_assoc, mul_comm (q ^ _), mul_assoc]
    congr 1
    rw [show (s : ℤ) * ((i : ℤ) - j) = -(s : ℤ) * ((j - i : ℕ) : ℤ) by
      rw [show ((j - i : ℕ) : ℤ) = (j : ℤ) - i by omega]; ring]
    exact sum_qBinom_triple_core hq (j - i) s t
  · rw [qBinom_eq_zero_of_lt q (by omega), zero_mul]
    have hzero : ∑ l ∈ Finset.range (j + 1),
        qBinom q j l * zqBinom q (j + t - l) ((i + s : ℤ) - l) * qBinom q l i *
          (-1 : k) ^ ((i : ℤ) - l) * q ^ (((i : ℤ) - l) * ((i : ℤ) - l + 1) / 2) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      rw [qBinom_eq_zero_of_lt q (by omega : l < i), mul_zero, zero_mul, zero_mul]
    rw [hzero, mul_zero]

end GeneralIdentitiesField

section PrimitiveRootField

variable {k : Type*} [Field k]

/-- For a primitive $n$-th root of unity $q$ over a field `k` and $i < n$,
$(-1)^i q^{i (i + 1) / 2} \binom{n - 1}{i}_q = 1$. -/
theorem IsPrimitiveRoot.neg_one_pow_mul_pow_mul_qBinom_pred_eq_one {q : k} {n i : ℕ}
    (hq : _root_.IsPrimitiveRoot q n) (hi : i < n) :
    (-1 : k) ^ i * q ^ (i * (i + 1) / 2) * qBinom q (n - 1) i = 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h0 : qBinom q n (i + 1) = 0 := IsPrimitiveRoot.qBinom_eq_zero hq (Nat.succ_pos i) hi
    rw [show n = (n - 1) + 1 by omega, qBinom_succ_succ] at h0
    have hrel : q ^ (i + 1) * qBinom q (n - 1) (i + 1) = -qBinom q (n - 1) i :=
      eq_neg_of_add_eq_zero_left h0
    have htri : (i + 1) * (i + 2) / 2 = i * (i + 1) / 2 + (i + 1) := by
      have h := tri_succ_nat i; omega
    calc
      (-1 : k) ^ (i + 1) * q ^ ((i + 1) * (i + 2) / 2) * qBinom q (n - 1) (i + 1)
        = (-1 : k) ^ i * q ^ (i * (i + 1) / 2) * (-(q ^ (i + 1) * qBinom q (n - 1) (i + 1))) := by
            rw [pow_succ, htri, pow_add]; ring
      _ = (-1 : k) ^ i * q ^ (i * (i + 1) / 2) * qBinom q (n - 1) i := by rw [hrel, neg_neg]
      _ = 1 := ih (by omega)

/-- For a primitive $n$-th root of unity $q$ over a field `k` and $l \le t < n$,
$(-1)^l q^{t l - l (l - 1) / 2} \binom{n + l - t - 1}{l}_q = \binom{t}{l}_q$. -/
theorem IsPrimitiveRoot.neg_one_pow_mul_pow_mul_qBinom_add_sub_pred {q : k} {n t l : ℕ}
    (hq : _root_.IsPrimitiveRoot q n) (hlt : l ≤ t) (htn : t < n) :
    (-1 : k) ^ l * q ^ (t * l - l * (l - 1) / 2) * qBinom q (n + l - t - 1) l = qBinom q t l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hqInt_ne : qInt q (l + 1) ≠ 0 :=
      IsPrimitiveRoot.qInt_ne_zero hq (Nat.succ_pos l) (by omega)
    have h1 := qBinom_succ_mul_qInt q (n + l - t - 1) l
    rw [show (n + l - t - 1) + 1 = n + (l + 1) - t - 1 by omega] at h1
    have h2 : qBinom q t (l + 1) * qInt q (l + 1) = qBinom q t l * qInt q (t - l) := by
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      rw [qBinom_succ_mul_qInt, qBinom_mul_qInt_sub]
    have hqint_rel : q ^ (t - l) * qInt q (n + l - t) = -qInt q (t - l) := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr (hq.ne_one (by omega)).symm)
      calc
        (1 - q) * (q ^ (t - l) * qInt q (n + l - t))
          = q ^ (t - l) * ((1 - q) * qInt q (n + l - t)) := by ring
        _ = q ^ (t - l) * (1 - q ^ (n + l - t)) := by rw [one_sub_mul_qInt]
        _ = q ^ (t - l) - q ^ n := by
              rw [mul_sub, mul_one, ← pow_add, show (t - l) + (n + l - t) = n by omega]
        _ = (1 - q) * (-qInt q (t - l)) := by
              rw [hq.pow_eq_one, mul_neg, one_sub_mul_qInt]; ring
    have hexp_le : (l + 1) * l / 2 ≤ t * (l + 1) := tri_succ_le_mul hlt
    have hexp_le0 : l * (l - 1) / 2 ≤ t * l := tri_pred_le_mul (by omega)
    have hexp_step :
        t * (l + 1) - (l + 1) * l / 2 = (t * l - l * (l - 1) / 2) + (t - l) := by
      have hp := tri_pred_nat l
      have hmul : t * (l + 1) = t * l + t := by ring
      omega
    apply mul_right_cancel₀ hqInt_ne
    rw [h2, ← ih (by omega)]
    calc
      (-1 : k) ^ (l + 1) * q ^ (t * (l + 1) - (l + 1) * (l + 1 - 1) / 2) *
          qBinom q (n + (l + 1) - t - 1) (l + 1) * qInt q (l + 1)
        = (-1 : k) ^ (l + 1) * q ^ (t * (l + 1) - (l + 1) * l / 2) *
            (qBinom q (n + (l + 1) - t - 1) (l + 1) * qInt q (l + 1)) := by
            rw [Nat.add_sub_cancel]; ring
      _ = (-1 : k) ^ (l + 1) * q ^ ((t * l - l * (l - 1) / 2) + (t - l)) *
            (qInt q (n + l - t) * qBinom q (n + l - t - 1) l) := by
            rw [hexp_step, h1, show n + (l + 1) - t - 1 = n + l - t by omega]
      _ = (-1 : k) ^ l * q ^ (t * l - l * (l - 1) / 2) * qBinom q (n + l - t - 1) l *
            (-(q ^ (t - l) * qInt q (n + l - t))) := by rw [pow_succ, pow_add]; ring
      _ = (-1 : k) ^ l * q ^ (t * l - l * (l - 1) / 2) * qBinom q (n + l - t - 1) l *
            qInt q (t - l) := by rw [hqint_rel, neg_neg]

/-- Alternating double $q$-binomial sum at a primitive $n$-th root of unity over a field `k`:
for $t, l < n$, $n \le t + l$, and $m < t$,
$\sum_{s = 0}^m (-1)^s q^{s (s + 1) / 2 - s m} \binom{t}{m - s}_q \binom{s}{t + l - n}_q =
(-1)^m q^{-m (m - 1) / 2 - t (t + l - m)} \binom{m + n - t}{l}_q$. -/
theorem IsPrimitiveRoot.sum_qBinom_sub_mul_qBinom_add_sub {q : k} {n t l m : ℕ}
    (hq : _root_.IsPrimitiveRoot q n) (htn : t < n) (hln : l < n) (hntl : n ≤ t + l)
    (hmt : m < t) :
    ∑ s ∈ Finset.range (m + 1),
      (-1 : k) ^ s * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * m) *
        qBinom q t (m - s) * qBinom q s (t + l - n) =
    (-1 : k) ^ m * q ^ (-(((m * (m - 1)) / 2 : ℕ) : ℤ) - (t : ℤ) * ((t + l : ℤ) - m)) *
      qBinom q (m + n - t) l := by
  have hqn0 : q ≠ 0 := hq.ne_zero (by omega)
  induction m generalizing l with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, zero_mul, Nat.zero_div,
      Nat.cast_zero, sub_zero, zpow_zero, one_mul, Nat.sub_zero, qBinom_zero_right, mul_one,
      neg_zero, zero_add]
    rcases eq_or_lt_of_le hntl with heq | hlt
    · have hpow : q ^ (0 - (t : ℤ) * (t + l : ℤ)) = 1 := by
        rw [show (0 : ℤ) - (t : ℤ) * (t + l : ℤ) = (n : ℤ) * (-(t : ℤ)) by
          have : (t + l : ℤ) = (n : ℤ) := by omega
          rw [this]; ring, zpow_mul, hq.zpow_eq_one, one_zpow]
      rw [show t + l - n = 0 by omega, show n - t = l by omega, qBinom_zero_right, qBinom_self,
        mul_one, hpow]
    · rw [qBinom_eq_zero_of_lt q (by omega : 0 < t + l - n),
        qBinom_eq_zero_of_lt q (by omega : n - t < l), mul_zero]
  | succ m ih =>
    rcases eq_or_lt_of_le hntl with heq | hlt
    · have hsub : t + l - n = 0 := by omega
      have hsum_simp :
          ∑ s ∈ Finset.range (m + 1 + 1),
            (-1 : k) ^ s * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * ((m + 1 : ℕ) : ℤ)) *
              qBinom q t (m + 1 - s) * qBinom q s (t + l - n) =
          qBinom q t (m + 1) - q ^ (-(m : ℤ)) *
            ∑ s ∈ Finset.range (m + 1),
              (-1 : k) ^ s * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * m) *
                qBinom q t (m - s) * qBinom q s (t + l - n) := by
        rw [Finset.sum_range_succ' _ (m + 1)]
        simp only [hsub, qBinom_zero_right, mul_one, pow_zero, zero_mul, Nat.zero_div,
          Nat.cast_zero, sub_zero, zpow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        rw [Finset.mul_sum, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ by rw [pow_succ, zpow_step_tri hqn0 s m]; ring
      rw [hsum_simp, ih hln hntl (by omega)]
      rw [← qBinom_sub_self q (by omega : l ≤ m + n - t), show m + n - t - l = m by omega,
        ← qBinom_sub_self q (by omega : l ≤ m + 1 + n - t),
        show m + 1 + n - t - l = m + 1 by omega]
      have hneg1 := IsPrimitiveRoot.neg_one_pow_mul_pow_mul_qBinom_add_sub_pred hq
        (t := t - 1) (l := m) (by omega) (by omega)
      have hneg2 := IsPrimitiveRoot.neg_one_pow_mul_pow_mul_qBinom_add_sub_pred hq
        (t := t - 1) (l := m + 1) (by omega) (by omega)
      rw [show n + m - (t - 1) - 1 = m + n - t by omega] at hneg1
      rw [show n + (m + 1) - (t - 1) - 1 = m + 1 + n - t by omega] at hneg2
      have hpow1 :
          q ^ (-(m : ℤ)) *
            q ^ (-(((m * (m - 1)) / 2 : ℕ) : ℤ) - (t : ℤ) * ((t + l : ℤ) - m)) =
          q ^ ((t - 1) * m - m * (m - 1) / 2) := by
        rw [← zpow_add₀ hqn0, ← zpow_natCast]
        have hle1 : m * (m - 1) / 2 ≤ (t - 1) * m := tri_pred_le_mul (by omega)
        refine zpow_eq_of_sub_eq_mul_n hq hqn0 (c := -(t : ℤ)) ?_
        rw [show (t + l : ℤ) = (n : ℤ) by omega, Nat.cast_sub hle1, Nat.cast_mul,
          show ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 by omega]; ring
      have hterm1 :
          q ^ (-(m : ℤ)) *
            ((-1 : k) ^ m * q ^ (-(((m * (m - 1)) / 2 : ℕ) : ℤ) - (t : ℤ) * ((t + l : ℤ) - m)) *
              qBinom q (m + n - t) m) = qBinom q (t - 1) m := by
        calc
          _ = (-1 : k) ^ m * (q ^ (-(m : ℤ)) *
                q ^ (-(((m * (m - 1)) / 2 : ℕ) : ℤ) - (t : ℤ) * ((t + l : ℤ) - m))) *
                qBinom q (m + n - t) m := by ring
          _ = qBinom q (t - 1) m := by rw [hpow1]; exact hneg1
      have hpascal : qBinom q t (m + 1) - qBinom q (t - 1) m =
          q ^ (m + 1) * qBinom q (t - 1) (m + 1) := by
        have h := qBinom_succ_succ q (t - 1) m
        rw [show (t - 1) + 1 = t by omega] at h; linear_combination h
      rw [hterm1, hpascal, ← hneg2]
      have hpow2 :
          q ^ (m + 1) * q ^ ((t - 1) * (m + 1) - (m + 1) * (m + 1 - 1) / 2) =
          q ^ (-((((m + 1) * (m + 1 - 1)) / 2 : ℕ) : ℤ) -
            (t : ℤ) * ((t + l : ℤ) - ((m + 1 : ℕ) : ℤ))) := by
        rw [Nat.add_sub_cancel, ← zpow_natCast q (m + 1), ← zpow_natCast q _, ← zpow_add₀ hqn0]
        have hle2 : (m + 1) * m / 2 ≤ (t - 1) * (m + 1) := tri_succ_le_mul (by omega)
        refine zpow_eq_of_sub_eq_mul_n hq hqn0 (c := (t : ℤ)) ?_
        rw [show (t + l : ℤ) = (n : ℤ) by omega, Nat.cast_sub hle2, Nat.cast_mul,
          show ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 by omega]; push_cast; ring
      linear_combination (-1 : k) ^ (m + 1) * qBinom q (m + 1 + n - t) (m + 1) * hpow2
    · have hpos : 0 < t + l - n := by omega
      have hstep :
          ∑ s ∈ Finset.range (m + 1 + 1),
            (-1 : k) ^ s * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * ((m + 1 : ℕ) : ℤ)) *
              qBinom q t (m + 1 - s) * qBinom q s (t + l - n) =
          -(q ^ (-(m : ℤ)) *
            ∑ s ∈ Finset.range (m + 1),
              (-1 : k) ^ s * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * m) *
                qBinom q t (m - s) * qBinom q s (t + (l - 1) - n)) -
          q ^ ((t + l : ℤ) - (m : ℤ)) *
            ∑ s ∈ Finset.range (m + 1),
              (-1 : k) ^ s * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * m) *
                qBinom q t (m - s) * qBinom q s (t + l - n) := by
        rw [Finset.sum_range_succ' _ (m + 1), qBinom_eq_zero_of_lt q hpos, mul_zero, add_zero,
          Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib,
          ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hsub1 : t + l - n = (t + (l - 1) - n) + 1 := by omega
        have hpow2 :
            q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ)) *
              q ^ (t + l - n) =
            q ^ ((t + l : ℤ) - (m : ℤ)) * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * m) := by
          rw [← zpow_natCast q _, ← zpow_add₀ hqn0, ← zpow_add₀ hqn0]
          refine zpow_eq_of_sub_eq_mul_n hq hqn0 (c := -1) ?_
          have ht := tri_succ_int s
          rw [show ((t + l - n : ℕ) : ℤ) = (t : ℤ) + l - n by omega]; push_cast at ht ⊢; linarith
        rw [show m + 1 - (s + 1) = m - s by omega, pow_succ]
        conv_lhs => rw [hsub1, qBinom_succ_succ, ← hsub1]
        have hpow1 := zpow_step_tri hqn0 s m
        linear_combination (-1 : k) ^ s * qBinom q t (m - s) * (
          -qBinom q s (t + (l - 1) - n) * hpow1 - qBinom q s (t + l - n) * hpow2)
      rw [hstep, ih (by omega : l - 1 < n) (by omega) (by omega), ih hln hntl (by omega)]
      have hpascal : qBinom q (m + 1 + n - t) l =
          q ^ l * qBinom q (m + n - t) l + qBinom q (m + n - t) (l - 1) := by
        have h := qBinom_succ_succ q (m + n - t) (l - 1)
        rwa [show (m + n - t) + 1 = m + 1 + n - t by omega, show (l - 1) + 1 = l by omega] at h
      have hpowA :
          q ^ (-(m : ℤ)) *
            q ^ (-(((m * (m - 1)) / 2 : ℕ) : ℤ) - (t : ℤ) * ((t + (l - 1 : ℕ) : ℤ) - m)) =
          q ^ (-((((m + 1) * (m + 1 - 1)) / 2 : ℕ) : ℤ) -
            (t : ℤ) * ((t + l : ℤ) - ((m + 1 : ℕ) : ℤ))) := by
        rw [← zpow_add₀ hqn0]; congr 1
        have hp := tri_pred_int m
        rw [Nat.add_sub_cancel, show ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 by omega]
        push_cast at hp ⊢; linarith
      have hpowB :
          q ^ ((t + l : ℤ) - (m : ℤ)) *
            q ^ (-(((m * (m - 1)) / 2 : ℕ) : ℤ) - (t : ℤ) * ((t + l : ℤ) - m)) =
          q ^ (-((((m + 1) * (m + 1 - 1)) / 2 : ℕ) : ℤ) -
            (t : ℤ) * ((t + l : ℤ) - ((m + 1 : ℕ) : ℤ))) * q ^ l := by
        rw [← zpow_natCast q l, ← zpow_add₀ hqn0, ← zpow_add₀ hqn0]; congr 1
        have hp := tri_pred_int m; rw [Nat.add_sub_cancel]; push_cast at hp ⊢; linarith
      rw [hpascal, pow_succ]
      linear_combination -((-1 : k) ^ m * qBinom q (m + n - t) (l - 1) * hpowA) -
        ((-1 : k) ^ m * qBinom q (m + n - t) l * hpowB)

/-- Alternating single $q$-binomial sum at a primitive $n$-th root of unity over a field `k`:
for $l \le k' < n$,
$\sum_{s = 0}^l (-1)^s q^{s (s + 1) / 2 - s (l - k')} \binom{n + l - k'}{s}_q = \binom{k'}{l}_q$. -/
theorem IsPrimitiveRoot.sum_neg_one_pow_mul_qBinom_add_sub {q : k} {n k' l : ℕ}
    (hq : _root_.IsPrimitiveRoot q n) (hlk : l ≤ k') (hkn : k' < n) :
    ∑ s ∈ Finset.range (l + 1),
      (-1 : k) ^ s * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * ((l : ℤ) - k')) *
        qBinom q (n + l - k') s = qBinom q k' l := by
  have hqn0 : q ≠ 0 := hq.ne_zero (by omega)
  induction l with
  | zero => simp
  | succ l ih =>
    have hsplit :
        ∑ s ∈ Finset.range (l + 1 + 1),
          (-1 : k) ^ s * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * (((l + 1 : ℕ) : ℤ) - k')) *
            qBinom q (n + (l + 1) - k') s =
        1 +
          (∑ s ∈ Finset.range (l + 1),
            (-1 : k) ^ (s + 1) *
              q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) -
                ((s + 1 : ℕ) : ℤ) * (((l + 1 : ℕ) : ℤ) - k')) *
              q ^ (s + 1) * qBinom q (n + l - k') (s + 1)) +
          (∑ s ∈ Finset.range (l + 1),
            (-1 : k) ^ (s + 1) *
              q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) -
                ((s + 1 : ℕ) : ℤ) * (((l + 1 : ℕ) : ℤ) - k')) *
              qBinom q (n + l - k') s) := by
      rw [Finset.sum_range_succ' _ (l + 1)]
      simp only [pow_zero, zero_mul, Nat.zero_div, Nat.cast_zero, sub_zero, zpow_zero, one_mul,
        qBinom_zero_right]
      rw [add_assoc, add_comm _ (1 : k)]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ by
        rw [show n + (l + 1) - k' = (n + l - k') + 1 by omega, qBinom_succ_succ]; ring
    have hS1 :
        1 +
          ∑ s ∈ Finset.range (l + 1),
            (-1 : k) ^ (s + 1) *
              q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) -
                ((s + 1 : ℕ) : ℤ) * (((l + 1 : ℕ) : ℤ) - k')) *
              q ^ (s + 1) * qBinom q (n + l - k') (s + 1) =
        (∑ s ∈ Finset.range (l + 1),
          (-1 : k) ^ s * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * ((l : ℤ) - k')) *
            qBinom q (n + l - k') s) +
        (-1 : k) ^ (l + 1) *
          q ^ ((((l + 1) * (l + 2) / 2 : ℕ) : ℤ) - ((l + 1 : ℕ) : ℤ) * ((l : ℤ) - k')) *
          qBinom q (n + l - k') (l + 1) := by
      rw [← Finset.sum_range_succ, Finset.sum_range_succ' _ (l + 1)]
      simp only [pow_zero, zero_mul, Nat.zero_div, Nat.cast_zero, sub_zero, zpow_zero, one_mul,
        qBinom_zero_right]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hpow :
          q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) -
              ((s + 1 : ℕ) : ℤ) * (((l + 1 : ℕ) : ℤ) - k')) * q ^ (s + 1) =
          q ^ ((((s + 1) * (s + 1 + 1) / 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) * ((l : ℤ) - k')) := by
        rw [← zpow_natCast q (s + 1), ← zpow_add₀ hqn0]; congr 1
        rw [show s + 1 + 1 = s + 2 from rfl]; push_cast; ring
      linear_combination (-1 : k) ^ (s + 1) * qBinom q (n + l - k') (s + 1) * hpow
    have hS2 :
        ∑ s ∈ Finset.range (l + 1),
          (-1 : k) ^ (s + 1) *
            q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) -
              ((s + 1 : ℕ) : ℤ) * (((l + 1 : ℕ) : ℤ) - k')) *
            qBinom q (n + l - k') s =
        -(q ^ (k' - l) * ∑ s ∈ Finset.range (l + 1),
          (-1 : k) ^ s * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * ((l : ℤ) - k')) *
            qBinom q (n + l - k') s) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hpow :
          q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) -
              ((s + 1 : ℕ) : ℤ) * (((l + 1 : ℕ) : ℤ) - k')) =
          q ^ (k' - l) * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * ((l : ℤ) - k')) := by
        rw [← zpow_natCast q (k' - l), ← zpow_add₀ hqn0]; congr 1
        have ht := tri_succ_int s
        rw [show ((k' - l : ℕ) : ℤ) = (k' : ℤ) - l by omega]; push_cast at ht ⊢; linarith
      rw [pow_succ, hpow]; ring
    rw [hsplit, hS1, hS2, ih (by omega)]
    have hneg := IsPrimitiveRoot.neg_one_pow_mul_pow_mul_qBinom_add_sub_pred hq
      (t := k') (l := l + 1) hlk hkn
    rw [show n + (l + 1) - k' - 1 = n + l - k' by omega, Nat.add_sub_cancel] at hneg
    have hlast :
        (-1 : k) ^ (l + 1) *
          q ^ ((((l + 1) * (l + 2) / 2 : ℕ) : ℤ) - ((l + 1 : ℕ) : ℤ) * ((l : ℤ) - k')) *
          qBinom q (n + l - k') (l + 1) = q ^ (l + 1) * qBinom q k' (l + 1) := by
      have hexp_le : (l + 1) * l / 2 ≤ k' * (l + 1) := tri_succ_le_mul hlk
      have hexp :
          ((((l + 1) * (l + 2) / 2 : ℕ) : ℤ) - ((l + 1 : ℕ) : ℤ) * ((l : ℤ) - k')) =
          ((l + 1 : ℕ) : ℤ) + ((k' * (l + 1) - (l + 1) * l / 2 : ℕ) : ℤ) := by
        have h1 : (l + 1) * (l + 2) / 2 = (l + 1) * l / 2 + (l + 1) := by
          have := tri_pred_nat (l + 1)
          rw [Nat.add_sub_cancel, mul_comm (l + 2) (l + 1)] at this
          exact this
        have h2 : 2 * ((l + 1) * l / 2) = (l + 1) * l :=
          Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self l).two_dvd)
        have h2z : 2 * ((((l + 1) * l) / 2 : ℕ) : ℤ) = ((l + 1 : ℕ) : ℤ) * (l : ℤ) := by
          exact_mod_cast h2
        rw [Nat.cast_sub hexp_le, Nat.cast_mul, show (((l + 1) * (l + 2) / 2 : ℕ) : ℤ) =
          (((l + 1) * l / 2 : ℕ) : ℤ) + ((l + 1 : ℕ) : ℤ) by omega]
        push_cast at h2z ⊢; linarith
      rw [hexp, zpow_add₀ hqn0, zpow_natCast, zpow_natCast]
      linear_combination q ^ (l + 1) * hneg
    rw [hlast]
    linear_combination one_sub_pow_mul_qBinom_add q (t := k') (l := l) (by omega)

/-- Generalized alternating $q$-binomial sum at a primitive $n$-th root of unity over a field `k`:
for $l \le k' < n$ and $l \le m < n$,
$\sum_{s = 0}^m (-1)^s q^{s (s + 1) / 2 - s (l - k')} \binom{n + m - k'}{s}_q
\binom{n + m - s}{n + l - s}_q = \binom{k'}{l}_q$. -/
theorem IsPrimitiveRoot.sum_neg_one_pow_mul_qBinom_add_sub_mul_qBinom {q : k} {n k' l m : ℕ}
    (hq : _root_.IsPrimitiveRoot q n) (hlk : l ≤ k') (hkn : k' < n) (hlm : l ≤ m) (hmn : m < n) :
    ∑ s ∈ Finset.range (m + 1),
      (-1 : k) ^ s * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * ((l : ℤ) - k')) *
        qBinom q (n + m - k') s * qBinom q (n + m - s) (n + l - s) = qBinom q k' l := by
  have hqn0 : q ≠ 0 := hq.ne_zero (by omega)
  induction m, hlm using Nat.le_induction with
  | base =>
    have hcongr :
        ∑ s ∈ Finset.range (l + 1),
          (-1 : k) ^ s * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * ((l : ℤ) - k')) *
            qBinom q (n + l - k') s * qBinom q (n + l - s) (n + l - s) =
        ∑ s ∈ Finset.range (l + 1),
          (-1 : k) ^ s * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * ((l : ℤ) - k')) *
            qBinom q (n + l - k') s :=
      Finset.sum_congr rfl fun s _ ↦ by rw [qBinom_self, mul_one]
    rw [hcongr]
    exact IsPrimitiveRoot.sum_neg_one_pow_mul_qBinom_add_sub hq hlk hkn
  | succ m hlm ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel,
      IsPrimitiveRoot.qBinom_eq_zero hq (by omega) (by omega), mul_zero, add_zero]
    have hsplit :
        ∑ s ∈ Finset.range (m + 1),
          (-1 : k) ^ s * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * ((l : ℤ) - k')) *
            qBinom q (n + (m + 1) - k') s * qBinom q (n + (m + 1) - s) (n + l - s) =
        (∑ s ∈ Finset.range (m + 1),
          (-1 : k) ^ s * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * ((l : ℤ) - k')) *
            qBinom q (n + m - k') s * qBinom q (n + (m + 1) - s) (n + l - s)) +
        (∑ s ∈ Finset.range m,
          (-1 : k) ^ (s + 1) *
            q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) * ((l : ℤ) - k')) *
            (q ^ (n + m - k' - s) * qBinom q (n + m - k') s) *
            qBinom q (n + m - s) (n + l - (s + 1))) := by
      rw [Finset.sum_range_succ' _ m]
      conv_rhs => arg 1; rw [Finset.sum_range_succ' _ m]
      simp only [pow_zero, zero_mul, Nat.zero_div, Nat.cast_zero, sub_zero, zpow_zero, one_mul,
        qBinom_zero_right, Nat.sub_zero]
      have hmid :
          ∑ s ∈ Finset.range m,
            (-1 : k) ^ (s + 1) *
              q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) * ((l : ℤ) - k')) *
              qBinom q (n + (m + 1) - k') (s + 1) *
              qBinom q (n + (m + 1) - (s + 1)) (n + l - (s + 1)) =
          (∑ s ∈ Finset.range m,
            (-1 : k) ^ (s + 1) *
              q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) * ((l : ℤ) - k')) *
              qBinom q (n + m - k') (s + 1) *
              qBinom q (n + (m + 1) - (s + 1)) (n + l - (s + 1))) +
          (∑ s ∈ Finset.range m,
            (-1 : k) ^ (s + 1) *
              q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) * ((l : ℤ) - k')) *
              (q ^ (n + m - k' - s) * qBinom q (n + m - k') s) *
              qBinom q (n + m - s) (n + l - (s + 1))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [show n + (m + 1) - k' = (n + m - k') + 1 by omega,
          show n + (m + 1) - (s + 1) = n + m - s by omega, qBinom_succ_succ']; ring
      rw [hmid]; ring
    have hS2_ext :
        ∑ s ∈ Finset.range m,
          (-1 : k) ^ (s + 1) *
            q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) * ((l : ℤ) - k')) *
            (q ^ (n + m - k' - s) * qBinom q (n + m - k') s) *
            qBinom q (n + m - s) (n + l - (s + 1)) =
        ∑ s ∈ Finset.range (m + 1),
          (-1 : k) ^ (s + 1) *
            q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) * ((l : ℤ) - k')) *
            (q ^ (n + m - k' - s) * qBinom q (n + m - k') s) *
            qBinom q (n + m - s) (n + l - (s + 1)) := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel,
        IsPrimitiveRoot.qBinom_eq_zero hq (by omega) (by omega), mul_zero, add_zero]
    rw [hsplit, hS2_ext, ← Finset.sum_add_distrib]
    have hcongr :
        ∑ s ∈ Finset.range (m + 1),
          ((-1 : k) ^ s * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * ((l : ℤ) - k')) *
              qBinom q (n + m - k') s * qBinom q (n + (m + 1) - s) (n + l - s) +
            (-1 : k) ^ (s + 1) *
              q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) * ((l : ℤ) - k')) *
              (q ^ (n + m - k' - s) * qBinom q (n + m - k') s) *
              qBinom q (n + m - s) (n + l - (s + 1))) =
        ∑ s ∈ Finset.range (m + 1),
          (-1 : k) ^ s * q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * ((l : ℤ) - k')) *
            qBinom q (n + m - k') s * qBinom q (n + m - s) (n + l - s) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      have hpascal :
          qBinom q (n + (m + 1) - s) (n + l - s) =
          qBinom q (n + m - s) (n + l - s) +
            q ^ (m + 1 - l) * qBinom q (n + m - s) (n + l - (s + 1)) := by
        have h := qBinom_succ_succ' q (n + m - s) (n + l - (s + 1))
        rwa [show (n + m - s) + 1 = n + (m + 1) - s by omega,
          show (n + l - (s + 1)) + 1 = n + l - s by omega,
          show (n + m - s) - (n + l - (s + 1)) = m + 1 - l by omega] at h
      have hpow :
          q ^ ((((s + 1) * (s + 2) / 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) * ((l : ℤ) - k')) *
            q ^ (n + m - k' - s) =
          q ^ ((((s * (s + 1)) / 2 : ℕ) : ℤ) - (s : ℤ) * ((l : ℤ) - k')) * q ^ (m + 1 - l) := by
        rw [← zpow_natCast q (n + m - k' - s), ← zpow_natCast q (m + 1 - l),
          ← zpow_add₀ hqn0, ← zpow_add₀ hqn0]
        refine zpow_eq_of_sub_eq_mul_n hq hqn0 (c := 1) ?_
        have ht := tri_succ_int s
        rw [show ((n + m - k' - s : ℕ) : ℤ) = (n : ℤ) + m - k' - s by omega,
          show ((m + 1 - l : ℕ) : ℤ) = (m : ℤ) + 1 - l by omega]
        push_cast at ht ⊢; linarith
      rw [hpascal, pow_succ]
      linear_combination -((-1 : k) ^ s * qBinom q (n + m - k') s *
        qBinom q (n + m - s) (n + l - (s + 1)) * hpow)
    rw [hcongr]
    exact ih (by omega)

end PrimitiveRootField

section Witnesses

/-- Hypothesis sharpness witness: at $n = 4$, $q = -1 \in \mathbb{Q}$, and $i = 2 < 4$, one has
$q^4 = 1$ and $q \ne 1$, yet $q$ is not a primitive $4$-th root of unity and
$(-1)^2 (-1)^{2 \cdot 3 / 2} \binom{3}{2}_{-1} = -1 \ne 1$. -/
theorem neg_one_pow_mul_qBinom_pred_ne_one_of_not_primitive :
    ((-1 : ℚ) ^ 4 = 1 ∧ (-1 : ℚ) ≠ 1) ∧ ¬ _root_.IsPrimitiveRoot (-1 : ℚ) 4 ∧
      (-1 : ℚ) ^ 2 * (-1 : ℚ) ^ (2 * (2 + 1) / 2) * qBinom (-1 : ℚ) (4 - 1) 2 ≠ 1 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro h
    have h42 : 4 ∣ 2 := h.dvd_of_pow_eq_one 2 (by norm_num)
    omega
  · have h32 : qBinom (-1 : ℚ) 3 2 = 1 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, show (2 : ℕ) = 1 + 1 from rfl, qBinom_succ_succ,
        qBinom_self, qBinom_one_right, qInt_succ, qInt_one_right]
      norm_num
    rw [show (4 - 1 : ℕ) = 3 from rfl, h32]
    norm_num

/-- Concrete nontrivial witness on $\mathbb{Q}$: $-1 \in \mathbb{Q}$ is a primitive $2$-nd root of
unity. -/
theorem isPrimitiveRoot_neg_one_rat : _root_.IsPrimitiveRoot (-1 : ℚ) 2 :=
  _root_.IsPrimitiveRoot.neg_one 0 (by decide)

/-- Concrete Radford $q$-Lucas witness on $\mathbb{Q}$ at the primitive $2$-nd root of unity
$q = -1$: $\binom{5}{3}_{-1} = \binom{1}{1}_{-1} \binom{2}{1} = 2$. -/
theorem qBinom_radford_lucas_rat_witness :
    qBinom (-1 : ℚ) 5 3 = qBinom (-1 : ℚ) (5 % 2) (3 % 2) * (Nat.choose (5 / 2) (3 / 2) : ℚ) ∧
      qBinom (-1 : ℚ) 5 3 = 2 := by
  have h := IsPrimitiveRoot.qBinom_radford_lucas isPrimitiveRoot_neg_one_rat (by decide : 0 < 2) 5 3
  refine ⟨h, ?_⟩
  rw [h]
  norm_num

/-- Concrete witness of `QAnalogue.IsPrimitiveRoot.neg_one_pow_mul_pow_mul_qBinom_pred_eq_one` on
$\mathbb{Q}$ at $q = -1$, $n = 2$, $i = 1$. -/
theorem neg_one_pow_mul_pow_mul_qBinom_pred_rat_witness :
    (-1 : ℚ) ^ 1 * (-1 : ℚ) ^ (1 * (1 + 1) / 2) * qBinom (-1 : ℚ) (2 - 1) 1 = 1 :=
  IsPrimitiveRoot.neg_one_pow_mul_pow_mul_qBinom_pred_eq_one isPrimitiveRoot_neg_one_rat
    (by decide : 1 < 2)

end Witnesses

end QAnalogue
