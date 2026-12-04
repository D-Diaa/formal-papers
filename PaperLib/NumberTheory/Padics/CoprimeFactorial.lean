/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.Padics.MoritaGamma
public import Mathlib.RingTheory.Binomial

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Prime-Coprime Factorials and Prime-Power Binomial Congruences

Arithmetic identities and prime-power congruences for the $p$-coprime factorial
`Nat.coprimeFactorial p n = ∏ i ∈ Finset.Icc 1 n with ¬ p ∣ i, i` (imported from
`PaperLib.NumberTheory.Padics.MoritaGamma`) together with binomial periodicity over $\mathbb{Z}$
modulo high prime powers:

1. **Positivity, factorial splitting, and binomial identities**:
   - `Nat.coprimeFactorial_one`, `Nat.coprimeFactorial_one_left`, `Nat.coprimeFactorial_pos`,
     `Nat.coprimeFactorial_ne_zero`, `Nat.prime_coprime_coprimeFactorial`: basic positivity,
     unit values, and coprimality properties complementing `Nat.coprimeFactorial_def`,
     `Nat.coprimeFactorial_zero`, `Nat.coprimeFactorial_succ_of_dvd`,
     `Nat.coprimeFactorial_succ_of_not_dvd`, and `Nat.coprime_coprimeFactorial`.
   - `Nat.coprimeFactorial_mul_eq_factorial`: unconditional factorial splitting
     `coprimeFactorial p n * p ^ (n / p) * (n / p)! = n !`.
   - `Nat.choose_mul_coprimeFactorial` and `Nat.choose_sub_one_mul_coprimeFactorial`:
     division-free $\mathbb{N}$-identities relating $\binom{pn}{pk}$ and $\binom{pn - 1}{pm - 1}$
     to $\binom{n}{k}$, $\binom{n - 1}{m - 1}$, and $p$-coprime factorials.
2. **Block shifts and prime-power congruences**:
   - `Nat.coprimeFactorial_mul_add`: block decomposition of `coprimeFactorial p (M * k + r)`
     when `p ∣ M`.
   - `Nat.primePow_two_mul_dvd_coprimeFactorial_mul_sub`: lifting congruence modulo $p^{2\alpha}$,
     showing $(p^{2\alpha} : \mathbb{Z}) \mid (p^\alpha n)!_p - ((p^\alpha)!_p)^n$ via the
     fixed-point-free involution $i \mapsto p^\alpha - i$ on $\{1 \le i \le p^\alpha : p \nmid i\}$
     when $p \ne 2$ and $\alpha \ge 1$, or $p = 2$ and $\alpha \ge 2$.
   - `Nat.coprimeFactorial_two_mul_succ`, `Nat.coprimeFactorial_two_mul_modEq`: modulo-$4$
     periodicity $(2n)!_2 \equiv (-1)^{\lfloor n/2 \rfloor} \pmod{4}$.
   - `Nat.coprimeFactorial_primePow_zmod`, `Nat.coprimeFactorial_odd_prime_pow_mul_modEq`,
     `Nat.coprimeFactorial_four_mul_modEq`, `Nat.coprimeFactorial_two_pow_mul_modEq`,
     `Nat.coprimeFactorial_two_pow_mul_modEq_pred`, `Nat.coprimeFactorial_mul_modEq`, and
     `Nat.not_coprimeFactorial_four_modEq_one`: complete prime-power congruences for
     $(p^\alpha k)!_p$, including the dyadic $\alpha = 2$ sign $(-1)^k \pmod{4}$ and sharpness at
     $p = 2, \alpha = 2, k = 1$.
3. **Binomial periodicity over $\mathbb{Z}$**:
   - `Nat.primePow_dvd_choose_primePow`, `Int.choose_add_primePow_dvd_of_le`,
     `Int.choose_add_primePow_dvd`, `Ring.choose_add_primePow_modEq_of_le`,
     `Ring.choose_add_primePow_modEq`, and `Int.not_choose_add_four_dvd`: Chu--Vandermonde
     periodicity $\binom{N + p^E}{k} \equiv \binom{N}{k} \pmod{p^{2\alpha}}$ whenever
     $2\alpha + k \le E$, together with the boundary witness at $p = 2, \alpha = 1, k = 2, E = 2$
     showing that taking $E = 2\alpha$ without a $k$-dependent margin fails.

## Main declarations

- `Nat.coprimeFactorial_one`, `Nat.coprimeFactorial_one_left`, `Nat.coprimeFactorial_pos`,
  `Nat.coprimeFactorial_ne_zero`, `Nat.prime_coprime_coprimeFactorial`
- `Nat.coprimeFactorial_mul_eq_factorial`, `Nat.choose_mul_coprimeFactorial`,
  `Nat.choose_sub_one_mul_coprimeFactorial`
- `Nat.coprimeFactorial_mul_add`, `Nat.primePow_two_mul_dvd_coprimeFactorial_mul_sub`
- `Nat.coprimeFactorial_two_mul_succ`, `Nat.coprimeFactorial_two_mul_modEq`
- `Nat.coprimeFactorial_primePow_zmod`, `Nat.coprimeFactorial_odd_prime_pow_mul_modEq`,
  `Nat.coprimeFactorial_four_mul_modEq`, `Nat.coprimeFactorial_two_pow_mul_modEq`,
  `Nat.coprimeFactorial_two_pow_mul_modEq_pred`, `Nat.coprimeFactorial_mul_modEq`,
  `Nat.not_coprimeFactorial_four_modEq_one`
- `Nat.primePow_dvd_choose_primePow`, `Int.choose_add_primePow_dvd_of_le`,
  `Int.choose_add_primePow_dvd`, `Ring.choose_add_primePow_modEq_of_le`,
  `Ring.choose_add_primePow_modEq`, `Int.not_choose_add_four_dvd`
-/

@[expose] public section

namespace Nat

/-! ### Positivity, Factorial Splitting, and Division-Free Binomial Identities -/

/-- The `p`-coprime factorial of `1` is `1` for every `p : ℕ`. -/
@[simp, grind =]
theorem coprimeFactorial_one (p : ℕ) : coprimeFactorial p 1 = 1 := by
  rw [coprimeFactorial_succ]
  split_ifs
  · exact coprimeFactorial_zero p
  · rw [coprimeFactorial_zero, mul_one]

/-- The `1`-coprime factorial of any natural number `n` is `1`. -/
@[simp, grind =]
theorem coprimeFactorial_one_left (n : ℕ) : coprimeFactorial 1 n = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [coprimeFactorial_succ_of_dvd (one_dvd _), ih]

/-- Every `p`-coprime factorial `coprimeFactorial p n` is strictly positive. -/
@[simp]
theorem coprimeFactorial_pos (p n : ℕ) : 0 < coprimeFactorial p n := by
  rw [coprimeFactorial_def]
  exact Finset.prod_pos fun k hk ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1

/-- Every `p`-coprime factorial `coprimeFactorial p n` is nonzero. -/
theorem coprimeFactorial_ne_zero (p n : ℕ) : coprimeFactorial p n ≠ 0 :=
  (coprimeFactorial_pos p n).ne'

/-- Symmetric form of `Nat.coprime_coprimeFactorial`: for a prime `p`,
`p.Coprime (coprimeFactorial p n)`. -/
theorem prime_coprime_coprimeFactorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    p.Coprime (coprimeFactorial p n) :=
  (coprime_coprimeFactorial hp n).symm

/-- Unconditional factorial splitting identity:
`coprimeFactorial p n * p ^ (n / p) * (n / p)! = n !` for all `p, n : ℕ`. -/
theorem coprimeFactorial_mul_eq_factorial (p n : ℕ) :
    coprimeFactorial p n * p ^ (n / p) * (n / p)! = n ! := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hfilter : (Finset.Icc 1 n).filter (fun k ↦ ¬ 0 ∣ k) = Finset.Icc 1 n := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, zero_dvd_iff, and_iff_left_iff_imp]
      omega
    have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [coprimeFactorial_def, hfilter, hIcc, Finset.prod_Ico_id_eq_factorial]
    simp
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, coprimeFactorial_succ]
      split_ifs with hdvd
      · obtain ⟨k, hk⟩ := hdvd
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
          (show k ≠ 0 by rintro rfl; simp at hk)
        have hk' : n + 1 = p * (j + 1) := by rw [hk, Nat.succ_eq_add_one]
        have hdiv_succ : (n + 1) / p = j + 1 := by
          rw [hk', Nat.mul_div_right _ hp]
        have hn_eq : n = (p - 1) + p * j := by
          have hp_split : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
          have hmul : n + 1 = (p - 1) + p * j + 1 := by
            calc
              n + 1 = p * j + p := by rw [hk']; ring
              _ = p * j + ((p - 1) + 1) := by nth_rw 2 [hp_split]
              _ = (p - 1) + p * j + 1 := by ring
          exact Nat.succ_injective hmul
        have hdiv_n : n / p = j := by
          rw [hn_eq, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), zero_add]
        rw [hdiv_succ, pow_succ, Nat.factorial_succ]
        calc
          coprimeFactorial p n * (p ^ j * p) * ((j + 1) * j !)
              = (p * (j + 1)) * (coprimeFactorial p n * p ^ j * j !) := by ring
          _ = (n + 1) * (coprimeFactorial p n * p ^ (n / p) * (n / p)!) := by
              rw [← hk', hdiv_n]
          _ = (n + 1) * n ! := by rw [ih]
      · have hmod_lt : n % p < p := Nat.mod_lt n hp
        have hmod_ne : n % p + 1 ≠ p := fun heq ↦ hdvd ⟨n / p + 1, by
          have hdm := Nat.div_add_mod n p
          linarith⟩
        have hdiv_succ : (n + 1) / p = n / p := by
          rw [show n + 1 = (n % p + 1) + p * (n / p) by
            have hdm := Nat.div_add_mod n p
            linarith, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), zero_add]
        rw [hdiv_succ]
        calc
          (n + 1) * coprimeFactorial p n * p ^ (n / p) * (n / p)!
              = (n + 1) * (coprimeFactorial p n * p ^ (n / p) * (n / p)!) := by ring
          _ = (n + 1) * n ! := by rw [ih]

/-- Division-free binomial identity in `ℕ` for `0 < p`:
`(p * n).choose (p * k) * coprimeFactorial p (p * k) * coprimeFactorial p (p * (n - k)) =
  n.choose k * coprimeFactorial p (p * n)`. -/
theorem choose_mul_coprimeFactorial {p : ℕ} (hp : 0 < p) (n k : ℕ) :
    (p * n).choose (p * k) * coprimeFactorial p (p * k) *
        coprimeFactorial p (p * (n - k)) =
      n.choose k * coprimeFactorial p (p * n) := by
  by_cases hkn : n < k
  · have hpkn : p * n < p * k := Nat.mul_lt_mul_of_pos_left hkn hp
    rw [Nat.choose_eq_zero_of_lt hpkn, Nat.choose_eq_zero_of_lt hkn]
    simp
  · have hle : k ≤ n := not_lt.mp hkn
    have hD_pos : 0 < p ^ n * k ! * (n - k)! := by positivity
    apply Nat.eq_of_mul_eq_mul_right hD_pos
    have hdiv_k : (p * k) / p = k := Nat.mul_div_right k hp
    have hdiv_nk : (p * (n - k)) / p = n - k := Nat.mul_div_right (n - k) hp
    have hdiv_n : (p * n) / p = n := Nat.mul_div_right n hp
    have hfac_k : coprimeFactorial p (p * k) * p ^ k * k ! = (p * k)! := by
      simpa [hdiv_k] using coprimeFactorial_mul_eq_factorial p (p * k)
    have hfac_nk : coprimeFactorial p (p * (n - k)) * p ^ (n - k) * (n - k)! =
        (p * (n - k))! := by
      simpa [hdiv_nk] using coprimeFactorial_mul_eq_factorial p (p * (n - k))
    have hfac_n : coprimeFactorial p (p * n) * p ^ n * n ! = (p * n)! := by
      simpa [hdiv_n] using coprimeFactorial_mul_eq_factorial p (p * n)
    have hpow_n : p ^ n = p ^ k * p ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    have hsub_mul : p * n - p * k = p * (n - k) := (Nat.mul_sub_left_distrib p n k).symm
    have hchoose_pn : (p * n).choose (p * k) * (p * k)! * (p * (n - k))! = (p * n)! := by
      rw [← hsub_mul]
      exact Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_left p hle)
    have hchoose_n : n.choose k * k ! * (n - k)! = n ! :=
      Nat.choose_mul_factorial_mul_factorial hle
    calc
      (p * n).choose (p * k) * coprimeFactorial p (p * k) *
          coprimeFactorial p (p * (n - k)) * (p ^ n * k ! * (n - k)!)
          = (p * n).choose (p * k) *
              (coprimeFactorial p (p * k) * p ^ k * k !) *
              (coprimeFactorial p (p * (n - k)) * p ^ (n - k) * (n - k)!) := by
            rw [hpow_n]
            ring
      _ = (p * n).choose (p * k) * (p * k)! * (p * (n - k))! := by
            rw [hfac_k, hfac_nk]
      _ = (p * n)! := hchoose_pn
      _ = coprimeFactorial p (p * n) * p ^ n * n ! := hfac_n.symm
      _ = coprimeFactorial p (p * n) * p ^ n * (n.choose k * k ! * (n - k)!) := by
            rw [hchoose_n]
      _ = n.choose k * coprimeFactorial p (p * n) * (p ^ n * k ! * (n - k)!) := by ring

/-- Shifted division-free binomial identity in `ℕ` for `0 < p` and `1 ≤ m ≤ n`:
`(p * n - 1).choose (p * m - 1) * coprimeFactorial p (p * m) * coprimeFactorial p (p * (n - m)) =
  (n - 1).choose (m - 1) * coprimeFactorial p (p * n)`. -/
theorem choose_sub_one_mul_coprimeFactorial {p n m : ℕ} (hp : 0 < p) (hm1 : 1 ≤ m)
    (hmn : m ≤ n) :
    (p * n - 1).choose (p * m - 1) * coprimeFactorial p (p * m) *
        coprimeFactorial p (p * (n - m)) =
      (n - 1).choose (m - 1) * coprimeFactorial p (p * n) := by
  have hn1 : 1 ≤ n := hm1.trans hmn
  have hpm_pos : 0 < p * m := Nat.mul_pos hp hm1
  have hpn_pos : 0 < p * n := Nat.mul_pos hp hn1
  have hpm_le_pn : p * m ≤ p * n := Nat.mul_le_mul_left p hmn
  have hpm_le : p * m - 1 ≤ p * n - 1 := Nat.sub_le_sub_right hpm_le_pn 1
  have hm_le : m - 1 ≤ n - 1 := Nat.sub_le_sub_right hmn 1
  have hD_pos : 0 < p ^ n * (m * n * (m - 1)! * (n - m)!) := by positivity
  apply Nat.eq_of_mul_eq_mul_right hD_pos
  have hdiv_m : (p * m) / p = m := Nat.mul_div_right m hp
  have hdiv_nm : (p * (n - m)) / p = n - m := Nat.mul_div_right (n - m) hp
  have hdiv_n : (p * n) / p = n := Nat.mul_div_right n hp
  have hfac_m : coprimeFactorial p (p * m) * p ^ m * m ! = (p * m)! := by
    simpa [hdiv_m] using coprimeFactorial_mul_eq_factorial p (p * m)
  have hfac_nm : coprimeFactorial p (p * (n - m)) * p ^ (n - m) * (n - m)! =
      (p * (n - m))! := by
    simpa [hdiv_nm] using coprimeFactorial_mul_eq_factorial p (p * (n - m))
  have hfac_n : coprimeFactorial p (p * n) * p ^ n * n ! = (p * n)! := by
    simpa [hdiv_n] using coprimeFactorial_mul_eq_factorial p (p * n)
  have hpow_n : p ^ n = p ^ m * p ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hmn]
  have hsub_pm : p * n - 1 - (p * m - 1) = p * (n - m) := by
    rw [Nat.sub_sub, add_comm 1 (p * m - 1), Nat.sub_add_cancel hpm_pos,
      ← Nat.mul_sub_left_distrib]
  have hsub_m : n - 1 - (m - 1) = n - m := by omega
  have hchoose_pm : (p * n - 1).choose (p * m - 1) * (p * m - 1)! * (p * (n - m))! =
      (p * n - 1)! := by
    rw [← hsub_pm]
    exact Nat.choose_mul_factorial_mul_factorial hpm_le
  have hchoose_m : (n - 1).choose (m - 1) * (m - 1)! * (n - m)! = (n - 1)! := by
    rw [← hsub_m]
    exact Nat.choose_mul_factorial_mul_factorial hm_le
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hpm_fac : (p * m)! = (p * m) * (p * m - 1)! := (Nat.mul_factorial_pred hpm_pos.ne').symm
  have hpn_fac : (p * n)! = (p * n) * (p * n - 1)! := (Nat.mul_factorial_pred hpn_pos.ne').symm
  have hm_fac : m ! = m * (m - 1)! := (Nat.mul_factorial_pred hm0).symm
  have hn_fac : n ! = n * (n - 1)! := (Nat.mul_factorial_pred hn0).symm
  calc
    (p * n - 1).choose (p * m - 1) * coprimeFactorial p (p * m) *
        coprimeFactorial p (p * (n - m)) * (p ^ n * (m * n * (m - 1)! * (n - m)!))
        = (p * n - 1).choose (p * m - 1) *
            (coprimeFactorial p (p * m) * p ^ m * (m * (m - 1)!)) *
            (coprimeFactorial p (p * (n - m)) * p ^ (n - m) * (n - m)!) * n := by
          rw [hpow_n]
          ring
    _ = (p * n - 1).choose (p * m - 1) * (p * m)! * (p * (n - m))! * n := by
          rw [← hm_fac, hfac_m, hfac_nm]
    _ = ((p * n - 1).choose (p * m - 1) * (p * m - 1)! * (p * (n - m))!) * (p * m * n) := by
          rw [hpm_fac]
          ring
    _ = (p * n - 1)! * (p * m * n) := by rw [hchoose_pm]
    _ = m * ((p * n) * (p * n - 1)!) := by ring
    _ = m * (p * n)! := by rw [← hpn_fac]
    _ = m * (coprimeFactorial p (p * n) * p ^ n * (n * (n - 1)!)) := by
          rw [← hn_fac, hfac_n]
    _ = m * (coprimeFactorial p (p * n) * p ^ n *
          (n * ((n - 1).choose (m - 1) * (m - 1)! * (n - m)!))) := by
          rw [hchoose_m]
    _ = (n - 1).choose (m - 1) * coprimeFactorial p (p * n) *
          (p ^ n * (m * n * (m - 1)! * (n - m)!)) := by ring

/-! ### Block Shifts and Prime-Power Congruences -/

/-- Block-shift decomposition for `coprimeFactorial`: whenever `p ∣ M`,
`coprimeFactorial p (M * k + r)` factors as `coprimeFactorial p (M * k)` times the product of
`M * k + i` over `1 ≤ i ≤ r` with `¬ p ∣ i`. -/
theorem coprimeFactorial_mul_add {p M : ℕ} (hpM : p ∣ M) (k r : ℕ) :
    coprimeFactorial p (M * k + r) =
      coprimeFactorial p (M * k) *
        ∏ i ∈ (Finset.Icc 1 r).filter (fun i ↦ ¬ p ∣ i), (M * k + i) := by
  let f : ℕ ↪ ℕ := ⟨(M * k + ·), add_right_injective (M * k)⟩
  have hIcc : Finset.Icc 1 (M * k + r) = Finset.Icc 1 (M * k) ∪ (Finset.Icc 1 r).map f := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, f]
    constructor
    · intro hx
      by_cases hle : x ≤ M * k
      · exact Or.inl ⟨hx.1, hle⟩
      · exact Or.inr ⟨x - M * k, ⟨by omega, by omega⟩, by omega⟩
    · rintro (hx | ⟨a, ha, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.Icc 1 (M * k)) ((Finset.Icc 1 r).map f) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk, f] at hx1 hx2
    rcases hx2 with ⟨a, ha, rfl⟩
    omega
  rw [coprimeFactorial_def, coprimeFactorial_def, hIcc, Finset.filter_union,
    Finset.prod_union (Finset.disjoint_filter_filter hdisj), Finset.filter_map, Finset.prod_map]
  congr 1
  refine Finset.prod_congr (Finset.filter_congr fun i _ ↦ ?_) fun _ _ ↦ rfl
  exact not_congr (Nat.dvd_add_right (dvd_mul_of_dvd_left hpM k))

private lemma prod_add_eq_of_sq_eq_zero {ι R : Type*} [DecidableEq ι] [CommRing R]
    {A : R} (hA : A ^ 2 = 0) (s : Finset ι) (f : ι → R) :
    ∏ i ∈ s, (A + f i) = (∏ i ∈ s, f i) + A * ∑ i ∈ s, ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.erase_insert ha]
    have hsum_erase : (∑ i ∈ s, ∏ j ∈ (insert a s).erase i, f j) =
        ∑ i ∈ s, f a * ∏ j ∈ s.erase i, f j := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hai : a ≠ i := fun h ↦ ha (h.symm ▸ hi)
      have ha_erase : a ∉ s.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hai, Finset.prod_insert ha_erase]
    rw [hsum_erase, ← Finset.mul_sum]
    calc
      (A + f a) * ((∏ i ∈ s, f i) + A * ∑ i ∈ s, ∏ j ∈ s.erase i, f j)
          = f a * (∏ i ∈ s, f i) +
              A * ((∏ i ∈ s, f i) + f a * ∑ i ∈ s, ∏ j ∈ s.erase i, f j) +
              A ^ 2 * ∑ i ∈ s, ∏ j ∈ s.erase i, f j := by ring
      _ = f a * (∏ i ∈ s, f i) +
            A * ((∏ i ∈ s, f i) + f a * ∑ i ∈ s, ∏ j ∈ s.erase i, f j) := by
          rw [hA, zero_mul, add_zero]

private lemma sum_eq_zero_of_involution {ι M : Type*} [LinearOrder ι] [AddCommGroup M]
    (s : Finset ι) (σ : ι → ι) (hmem : ∀ i ∈ s, σ i ∈ s)
    (hinv : ∀ i ∈ s, σ (σ i) = i) (hne : ∀ i ∈ s, σ i ≠ i)
    (f : ι → M) (hpair : ∀ i ∈ s, f i + f (σ i) = 0) :
    ∑ i ∈ s, f i = 0 := by
  let s₁ := s.filter (fun i ↦ i < σ i)
  let s₂ := s.filter (fun i ↦ σ i < i)
  have hunion : s = s₁ ∪ s₂ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, s₁, s₂]
    constructor
    · intro hi
      rcases lt_trichotomy i (σ i) with hlt | heq | hgt
      · exact Or.inl ⟨hi, hlt⟩
      · exact absurd heq.symm (hne i hi)
      · exact Or.inr ⟨hi, hgt⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, s₁, s₂] at hi1 hi2
    exact lt_asymm hi1.2 hi2.2
  have hbij : ∑ i ∈ s₁, f (σ i) = ∑ j ∈ s₂, f j := by
    refine Finset.sum_bij' (fun i _ ↦ σ i) (fun j _ ↦ σ j) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro i hi
      simp only [Finset.mem_filter, s₁, s₂] at hi ⊢
      exact ⟨hmem i hi.1, (hinv i hi.1).symm ▸ hi.2⟩
    · intro j hj
      simp only [Finset.mem_filter, s₁, s₂] at hj ⊢
      exact ⟨hmem j hj.1, (hinv j hj.1).symm ▸ hj.2⟩
    · intro i hi
      exact hinv i (Finset.mem_filter.mp hi).1
    · intro j hj
      exact hinv j (Finset.mem_filter.mp hj).1
  rw [hunion, Finset.sum_union hdisj, ← hbij, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i hi ↦ hpair i (Finset.mem_filter.mp hi).1

/-- Prime-power lifting congruence for `coprimeFactorial`: for a prime `p` and `α` with either
`p ≠ 2 ∧ 1 ≤ α` or `p = 2 ∧ 2 ≤ α`,
`(p ^ (2 * α) : ℤ) ∣ (coprimeFactorial p (p ^ α * n) : ℤ) - (coprimeFactorial p (p ^ α) : ℤ) ^ n`.
-/
theorem primePow_two_mul_dvd_coprimeFactorial_mul_sub {p α : ℕ} (hp : p.Prime)
    (hα : (p ≠ 2 ∧ 1 ≤ α) ∨ (p = 2 ∧ 2 ≤ α)) (n : ℕ) :
    (p ^ (2 * α) : ℤ) ∣
      ((coprimeFactorial p (p ^ α * n) : ℤ) - (coprimeFactorial p (p ^ α) : ℤ) ^ n) := by
  have hα1 : 1 ≤ α := by rcases hα with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  set M := p ^ α
  have hpM : p ∣ M := dvd_pow_self p (by omega)
  let S : Finset ℕ := (Finset.Icc 1 M).filter (fun i ↦ ¬ p ∣ i)
  have hS_mem : ∀ i ∈ S, M - i ∈ S := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    have hi_lt : i < M := by
      by_contra hge
      obtain rfl : i = M := by omega
      exact hi.2 hpM
    refine ⟨⟨by omega, Nat.sub_le M i⟩, fun hdvd ↦ hi.2 ?_⟩
    have hsum : (M - i) + i = M := Nat.sub_add_cancel hi.1.2
    exact (Nat.dvd_add_right hdvd).mp (hsum.symm ▸ hpM)
  have hS_inv : ∀ i ∈ S, M - (M - i) = i := fun i hi ↦
    Nat.sub_sub_self (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
  have hS_ne : ∀ i ∈ S, M - i ≠ i := by
    intro i hi heq
    have hi_le : i ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
    have h2i : 2 * i = M := by omega
    have hndvd : ¬ p ∣ i := (Finset.mem_filter.mp hi).2
    rcases hα with ⟨hp2, _⟩ | ⟨rfl, hα2⟩
    · have hp2i : p ∣ 2 * i := h2i.symm ▸ hpM
      rcases hp.dvd_mul.mp hp2i with hp_two | hp_i
      · rcases (Nat.dvd_prime Nat.prime_two).mp hp_two with h1 | h2
        · exact hp.ne_one h1
        · exact hp2 h2
      · exact hndvd hp_i
    · obtain ⟨β, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α ≠ 0)
      have hpow2 : 2 * i = 2 * 2 ^ β := by
        dsimp [M] at h2i
        rw [h2i, pow_succ']
      have hi_pow : i = 2 ^ β := Nat.eq_of_mul_eq_mul_left (by omega) hpow2
      exact hndvd (hi_pow ▸ dvd_pow_self 2 (by omega))
  have hlin_zmod : (∑ i ∈ S, ∏ j ∈ S.erase i, (j : ZMod M)) = 0 := by
    refine sum_eq_zero_of_involution S (fun i ↦ M - i) hS_mem hS_inv hS_ne
      (fun i ↦ ∏ j ∈ S.erase i, (j : ZMod M)) fun i hi ↦ ?_
    have h1 : M - i ∈ S.erase i := Finset.mem_erase.mpr ⟨hS_ne i hi, hS_mem i hi⟩
    have h2 : i ∈ S.erase (M - i) := Finset.mem_erase.mpr ⟨(hS_ne i hi).symm, hi⟩
    have hp1 : (∏ j ∈ S.erase i, (j : ZMod M)) =
        ((M - i : ℕ) : ZMod M) * ∏ j ∈ (S.erase i).erase (M - i), (j : ZMod M) := by
      rw [← Finset.prod_insert (Finset.notMem_erase _ _), Finset.insert_erase h1]
    have hp2 : (∏ j ∈ S.erase (M - i), (j : ZMod M)) =
        (i : ZMod M) * ∏ j ∈ (S.erase i).erase (M - i), (j : ZMod M) := by
      rw [Finset.erase_right_comm, ← Finset.prod_insert (Finset.notMem_erase _ _),
        Finset.insert_erase h2]
    have hi_le : i ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
    have hM_zero : (((M - i : ℕ) : ZMod M) + (i : ZMod M)) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hi_le, ZMod.natCast_self]
    rw [hp1, hp2, ← add_mul, hM_zero, zero_mul]
  let L : ℕ := ∑ i ∈ S, ∏ j ∈ S.erase i, j
  have hL_zmod : (L : ZMod M) = 0 := by
    simpa [L, Nat.cast_sum, Nat.cast_prod] using hlin_zmod
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff L M).mp hL_zmod
  have hblock : ∀ k : ℕ,
      (∏ i ∈ S, ((M * k + i : ℕ) : ZMod (M ^ 2))) =
        (coprimeFactorial p M : ZMod (M ^ 2)) := by
    intro k
    have hA2 : (((M * k : ℕ) : ZMod (M ^ 2))) ^ 2 = 0 := by
      have hcast : (((M * k : ℕ) : ZMod (M ^ 2))) ^ 2 =
          ((M ^ 2 * k ^ 2 : ℕ) : ZMod (M ^ 2)) := by
        push_cast
        ring
      rw [hcast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hprod := prod_add_eq_of_sq_eq_zero hA2 S (fun i ↦ (i : ZMod (M ^ 2)))
    have hlin2 : ((M * k : ℕ) : ZMod (M ^ 2)) *
        ∑ i ∈ S, (∏ j ∈ S.erase i, (j : ZMod (M ^ 2))) = 0 := by
      have hsumL : (∑ i ∈ S, ∏ j ∈ S.erase i, (j : ZMod (M ^ 2))) = (L : ZMod (M ^ 2)) := by
        simp [L]
      rw [hsumL, hq]
      have hcast : ((M * k : ℕ) : ZMod (M ^ 2)) * ((M * q : ℕ) : ZMod (M ^ 2)) =
          ((M ^ 2 * (k * q) : ℕ) : ZMod (M ^ 2)) := by
        push_cast
        ring
      rw [hcast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hlhs : (∏ i ∈ S, ((M * k + i : ℕ) : ZMod (M ^ 2))) =
        ∏ i ∈ S, (((M * k : ℕ) : ZMod (M ^ 2)) + (i : ZMod (M ^ 2))) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_add]
    have hrhs : (∏ i ∈ S, (i : ZMod (M ^ 2))) = (coprimeFactorial p M : ZMod (M ^ 2)) := by
      rw [coprimeFactorial_def, Nat.cast_prod]
    rw [hlhs, hprod, hlin2, add_zero, hrhs]
  have hpow_zmod : (coprimeFactorial p (M * n) : ZMod (M ^ 2)) =
      ((coprimeFactorial p M ^ n : ℕ) : ZMod (M ^ 2)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, coprimeFactorial_mul_add hpM n M, Nat.cast_mul, Nat.cast_prod, hblock n,
        ih, ← Nat.cast_mul, ← pow_succ]
  have hmod : coprimeFactorial p (M * n) ≡ coprimeFactorial p M ^ n [MOD M ^ 2] :=
    (ZMod.natCast_eq_natCast_iff _ _ (M ^ 2)).mp hpow_zmod
  have hmodZ : (coprimeFactorial p (M * n) : ℤ) ≡ (coprimeFactorial p M : ℤ) ^ n
      [ZMOD ((M ^ 2 : ℕ) : ℤ)] := by
    rw [← Nat.cast_pow]
    exact Int.natCast_modEq_iff.mpr hmod
  have hmodP : (coprimeFactorial p (M * n) : ℤ) ≡ (coprimeFactorial p M : ℤ) ^ n
      [ZMOD ((p ^ (2 * α) : ℕ) : ℤ)] := by
    rwa [show M ^ 2 = p ^ (2 * α) by dsimp [M]; rw [← pow_mul, mul_comm α 2]] at hmodZ
  simpa using Int.modEq_iff_dvd.mp hmodP.symm

/-- Two-step recurrence for `2`-coprime factorials at even arguments:
`coprimeFactorial 2 (2 * (k + 1)) = coprimeFactorial 2 (2 * k) * (2 * k + 1)`. -/
theorem coprimeFactorial_two_mul_succ (k : ℕ) :
    coprimeFactorial 2 (2 * (k + 1)) = coprimeFactorial 2 (2 * k) * (2 * k + 1) := by
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
    coprimeFactorial_succ_of_dvd ⟨k + 1, by ring⟩,
    coprimeFactorial_succ_of_not_dvd (by omega), mul_comm]

/-- Modulo-$4$ congruence for `coprimeFactorial 2 (2 * n)`:
`(coprimeFactorial 2 (2 * n) : ℤ) ≡ (-1 : ℤ) ^ (n / 2) [ZMOD 4]` for all `n : ℕ`. -/
theorem coprimeFactorial_two_mul_modEq (n : ℕ) :
    (coprimeFactorial 2 (2 * n) : ℤ) ≡ (-1 : ℤ) ^ (n / 2) [ZMOD 4] := by
  change (coprimeFactorial 2 (2 * n) : ℤ) ≡ (-1 : ℤ) ^ (n / 2) [ZMOD ((4 : ℕ) : ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [coprimeFactorial_two_mul_succ]
    simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast] at ih ⊢
    rw [ih]
    have hdiv := Nat.div_add_mod n 2
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · set q := n / 2
      have hn : n = 2 * q := by omega
      have h1 : ((2 * n + 1 : ℕ) : ZMod 4) = 1 := by
        rw [hn, show 2 * (2 * q) + 1 = 4 * q + 1 by ring, Nat.cast_add, Nat.cast_mul,
          ZMod.natCast_self 4, zero_mul, zero_add, Nat.cast_one]
      rw [hn, show (2 * q + 1) / 2 = q by omega, ← hn, h1, mul_one]
    · set q := n / 2
      have hn : n = 2 * q + 1 := by omega
      have h3 : ((2 * n + 1 : ℕ) : ZMod 4) = -1 := by
        rw [hn, show 2 * (2 * q + 1) + 1 = 4 * q + 3 by ring, Nat.cast_add, Nat.cast_mul,
          ZMod.natCast_self 4, zero_mul, zero_add]
        rfl
      rw [hn, show (2 * q + 1 + 1) / 2 = q + 1 by omega, ← hn, h3]
      push_cast
      ring

/-- Evaluation of `(coprimeFactorial p (p ^ α) : ZMod (p ^ α))` via Gauss's prime-power
Wilson theorem for `p.Prime` and `1 ≤ α`. -/
theorem coprimeFactorial_primePow_zmod {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) :
    (coprimeFactorial p (p ^ α) : ZMod (p ^ α)) =
      if p = 2 ∧ 3 ≤ α then 1 else -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hfilter : (Finset.Icc 1 (p ^ α)).filter (fun k ↦ ¬ p ∣ k) =
      (Finset.range (p ^ α)).filter (fun k ↦ ¬ p ∣ k) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨hk1, hk_le⟩, hndvd⟩
      refine ⟨lt_of_le_of_ne hk_le ?_, hndvd⟩
      rintro rfl
      exact hndvd (dvd_pow_self p (by omega))
    · rintro ⟨hk_lt, hndvd⟩
      refine ⟨⟨?_, hk_lt.le⟩, hndvd⟩
      by_contra h0
      obtain rfl : k = 0 := by omega
      exact hndvd (dvd_zero p)
  rw [coprimeFactorial_def, hfilter, Nat.cast_prod]
  have hbij : (∏ k ∈ (Finset.range (p ^ α)).filter (fun k ↦ ¬ p ∣ k), (k : ZMod (p ^ α))) =
      ∏ u : (ZMod (p ^ α))ˣ, (u : ZMod (p ^ α)) := by
    refine Finset.prod_bij
      (fun k hk ↦ ZMod.unitOfCoprime k
        (((hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hk).2).symm).pow_right α))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      have hval : (k₁ : ZMod (p ^ α)) = (k₂ : ZMod (p ^ α)) := congrArg Units.val heq
      have hv := congrArg ZMod.val hval
      rwa [ZMod.val_natCast_of_lt hk₁.1, ZMod.val_natCast_of_lt hk₂.1] at hv
    · intro u _
      set k := (u : ZMod (p ^ α)).val
      have hk_lt : k < p ^ α := ZMod.val_lt _
      have hk_eq : (k : ZMod (p ^ α)) = (u : ZMod (p ^ α)) := ZMod.natCast_zmod_val _
      have hcop : k.Coprime (p ^ α) := (ZMod.isUnit_iff_coprime k (p ^ α)).mp (hk_eq ▸ u.isUnit)
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, fun hdvd ↦ ?_⟩,
        Units.ext hk_eq⟩
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd (dvd_pow_self p (by omega)))
  exact hbij.trans (ZMod.prod_univ_units_val_prime_pow hα)

private lemma coprimeFactorial_mul_modEq_of_lifting {p α : ℕ} (hp : p.Prime)
    (hα : (p ≠ 2 ∧ 1 ≤ α) ∨ (p = 2 ∧ 2 ≤ α)) (k : ℕ) :
    (coprimeFactorial p (p ^ α * k) : ZMod (p ^ α)) =
      (if p = 2 ∧ 3 ≤ α then (1 : ZMod (p ^ α)) else -1) ^ k := by
  have hα1 : 1 ≤ α := by rcases hα with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hdvd2 := primePow_two_mul_dvd_coprimeFactorial_mul_sub hp hα k
  have hdvd1 : (p ^ α : ℤ) ∣
      ((coprimeFactorial p (p ^ α * k) : ℤ) - (coprimeFactorial p (p ^ α) : ℤ) ^ k) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (by omega))) hdvd2
  have hmodZ : (coprimeFactorial p (p ^ α * k) : ℤ) ≡ (coprimeFactorial p (p ^ α) : ℤ) ^ k
      [ZMOD ((p ^ α : ℕ) : ℤ)] := (Int.modEq_iff_dvd.mpr hdvd1).symm
  have hzmod : (coprimeFactorial p (p ^ α * k) : ZMod (p ^ α)) =
      (coprimeFactorial p (p ^ α) : ZMod (p ^ α)) ^ k := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ (p ^ α)).mpr hmodZ
    simpa using h
  rw [hzmod, coprimeFactorial_primePow_zmod hp hα1]

/-- Odd prime-power congruence for `coprimeFactorial`: for an odd prime `p ≠ 2` and `1 ≤ α`,
`(coprimeFactorial p (p ^ α * k) : ℤ) ≡ (-1 : ℤ) ^ k [ZMOD (p ^ α : ℤ)]`. -/
theorem coprimeFactorial_odd_prime_pow_mul_modEq {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hα : 1 ≤ α) (k : ℕ) :
    (coprimeFactorial p (p ^ α * k) : ℤ) ≡ (-1 : ℤ) ^ k [ZMOD (p ^ α : ℤ)] := by
  have hz := coprimeFactorial_mul_modEq_of_lifting hp (Or.inl ⟨hp2, hα⟩) k
  rw [ite_eq_right_iff.mpr (by tauto)] at hz
  refine (ZMod.intCast_eq_intCast_iff _ _ (p ^ α)).mp ?_
  simpa using hz

/-- Dyadic `α = 2` congruence for `coprimeFactorial`:
`(coprimeFactorial 2 (4 * k) : ℤ) ≡ (-1 : ℤ) ^ k [ZMOD 4]`. -/
theorem coprimeFactorial_four_mul_modEq (k : ℕ) :
    (coprimeFactorial 2 (4 * k) : ℤ) ≡ (-1 : ℤ) ^ k [ZMOD 4] := by
  rw [show 4 * k = 2 * (2 * k) by ring]
  simpa using coprimeFactorial_two_mul_modEq (2 * k)

/-- High dyadic prime-power congruence for `coprimeFactorial`: for `3 ≤ α`,
`(coprimeFactorial 2 (2 ^ α * k) : ℤ) ≡ 1 [ZMOD (2 ^ α : ℤ)]`. -/
theorem coprimeFactorial_two_pow_mul_modEq {α : ℕ} (hα : 3 ≤ α) (k : ℕ) :
    (coprimeFactorial 2 (2 ^ α * k) : ℤ) ≡ 1 [ZMOD (2 ^ α : ℤ)] := by
  have hz := coprimeFactorial_mul_modEq_of_lifting Nat.prime_two
    (Or.inr ⟨rfl, Nat.le_of_succ_le hα⟩) k
  rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨rfl, hα⟩).elim, one_pow] at hz
  refine (ZMod.intCast_eq_intCast_iff _ _ (2 ^ α)).mp ?_
  simpa using hz

/-- Dyadic congruence modulo `2 ^ (α - 1)` for all `2 ≤ α`:
`(coprimeFactorial 2 (2 ^ α * k) : ℤ) ≡ 1 [ZMOD (2 ^ (α - 1) : ℤ)]`. -/
theorem coprimeFactorial_two_pow_mul_modEq_pred {α : ℕ} (hα : 2 ≤ α) (k : ℕ) :
    (coprimeFactorial 2 (2 ^ α * k) : ℤ) ≡ 1 [ZMOD (2 ^ (α - 1) : ℤ)] := by
  rcases eq_or_lt_of_le hα with rfl | hα3
  · have h4 := coprimeFactorial_four_mul_modEq k
    have h2 : ((2 ^ (2 - 1) : ℕ) : ℤ) ∣ (4 : ℤ) := by norm_num
    have hmod2 := h4.of_dvd h2
    have hneg : (-1 : ℤ) ^ k ≡ 1 [ZMOD ((2 ^ (2 - 1) : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      have hneg1 : (-1 : ZMod (2 ^ (2 - 1))) = 1 := by decide
      simp [hneg1]
    exact hmod2.trans hneg
  · exact (coprimeFactorial_two_pow_mul_modEq hα3 k).of_dvd
      (by exact_mod_cast Nat.pow_dvd_pow 2 (Nat.sub_le α 1))

/-- Sharpness witness for the dyadic `α = 2` case:
`coprimeFactorial 2 (2 ^ 2 * 1) = 3 ≡ -1 ≢ 1 [ZMOD 4]`. -/
theorem not_coprimeFactorial_four_modEq_one :
    ¬ ((coprimeFactorial 2 (2 ^ 2 * 1) : ℤ) ≡ 1 [ZMOD (2 ^ 2 : ℤ)]) := by
  have hcf : coprimeFactorial 2 (2 ^ 2 * 1) = 3 := by
    rw [show 2 ^ 2 * 1 = 3 + 1 by rfl, coprimeFactorial_succ_of_dvd (by decide),
      coprimeFactorial_succ_of_not_dvd (by decide),
      coprimeFactorial_succ_of_dvd (by decide), coprimeFactorial_one]
  rw [hcf, show (2 : ℤ) ^ 2 = ((4 : ℕ) : ℤ) by norm_num, ← ZMod.intCast_eq_intCast_iff]
  decide

/-- Complete prime-power congruence classification for `coprimeFactorial p (p ^ α * k)`
when `p.Prime` and `1 ≤ α`. -/
theorem coprimeFactorial_mul_modEq {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) (k : ℕ) :
    (p ≠ 2 → (coprimeFactorial p (p ^ α * k) : ℤ) ≡ (-1 : ℤ) ^ k [ZMOD (p ^ α : ℤ)]) ∧
    (p = 2 → α = 1 → (coprimeFactorial 2 (2 * k) : ℤ) ≡ (-1 : ℤ) ^ (k / 2) [ZMOD 4]) ∧
    (p = 2 → α = 2 → (coprimeFactorial 2 (4 * k) : ℤ) ≡ (-1 : ℤ) ^ k [ZMOD 4]) ∧
    (p = 2 → 3 ≤ α → (coprimeFactorial 2 (2 ^ α * k) : ℤ) ≡ 1 [ZMOD (2 ^ α : ℤ)]) :=
  ⟨fun hp2 ↦ coprimeFactorial_odd_prime_pow_mul_modEq hp hp2 hα k,
   fun _ _ ↦ coprimeFactorial_two_mul_modEq k,
   fun _ _ ↦ coprimeFactorial_four_mul_modEq k,
   fun _ hα3 ↦ coprimeFactorial_two_pow_mul_modEq hα3 k⟩

/-- Divisibility of prime-power binomial coefficients: for a prime `p` and `1 ≤ j` with
`2 * α + j ≤ E`, `p ^ (2 * α) ∣ (p ^ E).choose j`. -/
theorem primePow_dvd_choose_primePow {p E j α : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j)
    (hjk : 2 * α + j ≤ E) :
    p ^ (2 * α) ∣ (p ^ E).choose j := by
  set v := j.factorization p
  have hv_lt : v < j := calc
    v < 2 ^ v := Nat.lt_two_pow_self
    _ ≤ p ^ v := Nat.pow_le_pow_left hp.two_le v
    _ ≤ j := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd j p)
  have hv_le_E : v ≤ E := by omega
  have hpE_pos : 1 ≤ p ^ E := pow_pos hp.pos E
  have hId : p ^ E * (p ^ E - 1).choose (j - 1) = (p ^ E).choose j * j := by
    have h := Nat.add_one_mul_choose_eq (p ^ E - 1) (j - 1)
    rw [Nat.sub_add_cancel hpE_pos, Nat.sub_add_cancel hj1] at h
    exact h
  set q := j / p ^ v
  have hq : p ^ v * q = j := Nat.ordProj_mul_ordCompl_eq_self j p
  have hnq : ¬ p ∣ q := Nat.not_dvd_ordCompl hp (by omega)
  have hpowE : p ^ E = p ^ v * p ^ (E - v) := by
    rw [← pow_add, Nat.add_sub_cancel' hv_le_E]
  have hmul : p ^ v * (p ^ (E - v) * (p ^ E - 1).choose (j - 1)) =
      p ^ v * ((p ^ E).choose j * q) := by
    calc
      p ^ v * (p ^ (E - v) * (p ^ E - 1).choose (j - 1))
          = p ^ E * (p ^ E - 1).choose (j - 1) := by rw [hpowE]; ring
      _ = (p ^ E).choose j * j := hId
      _ = p ^ v * ((p ^ E).choose j * q) := by rw [← hq]; ring
  have hcancel : p ^ (E - v) * (p ^ E - 1).choose (j - 1) = (p ^ E).choose j * q :=
    Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos v) hmul
  have hdvd_prod : p ^ (2 * α) ∣ (p ^ E).choose j * q := by
    rw [← hcancel]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) _
  have hcop : (p ^ (2 * α)).Coprime q :=
    (hp.coprime_iff_not_dvd.mpr hnq).pow_left (2 * α)
  exact hcop.dvd_of_dvd_mul_right hdvd_prod

end Nat

/-! ### Binomial Periodicity over `ℤ` -/

namespace Int

/-- Chu--Vandermonde prime-power periodicity over `ℤ` (under `2 * α + k ≤ E`):
`(p ^ (2 * α) : ℤ) ∣ Ring.choose (N + (p ^ E : ℤ)) k - Ring.choose N k`. -/
theorem choose_add_primePow_dvd_of_le {p E : ℕ} (hp : p.Prime) (N : ℤ) {k α : ℕ}
    (hE : 2 * α + k ≤ E) :
    (p ^ (2 * α) : ℤ) ∣ (Ring.choose (N + (p ^ E : ℤ)) k - Ring.choose N k) := by
  rw [Ring.add_choose_eq (r := N) (s := (p : ℤ) ^ E) k (Commute.all _ _),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ Ring.choose N x * Ring.choose ((p : ℤ) ^ E) y) k,
    Finset.sum_range_succ]
  simp only [Nat.sub_self, Ring.choose_zero_right, mul_one, add_sub_cancel_right]
  refine Finset.dvd_sum fun x hx ↦ ?_
  have hx_lt : x < k := Finset.mem_range.mp hx
  have hchoose_cast : Ring.choose ((p : ℤ) ^ E) (k - x) =
      (((p ^ E).choose (k - x) : ℕ) : ℤ) := by
    rw [← Nat.cast_pow]
    exact Ring.choose_natCast (p ^ E) (k - x)
  rw [hchoose_cast]
  exact dvd_mul_of_dvd_right
    (Int.natCast_dvd_natCast.mpr
      (Nat.primePow_dvd_choose_primePow (E := E) (j := k - x) (α := α) hp (by omega) (by omega)))

/-- Chu--Vandermonde prime-power periodicity over `ℤ`:
whenever `2 * α + k < E`, `(p ^ (2 * α) : ℤ) ∣ Ring.choose (N + (p ^ E : ℤ)) k - Ring.choose N k`.
-/
theorem choose_add_primePow_dvd {p E : ℕ} (hp : p.Prime) (N : ℤ) {k α : ℕ}
    (hE : 2 * α + k < E) :
    (p ^ (2 * α) : ℤ) ∣ (Ring.choose (N + (p ^ E : ℤ)) k - Ring.choose N k) :=
  choose_add_primePow_dvd_of_le hp N hE.le

/-- Boundary witness for `Int.choose_add_primePow_dvd_of_le`: at `p = 2, α = 1, k = 2, E = 2`
(where `E = 2 * α` omits the `k`-dependent shift),
`2 ^ 2 ∤ Ring.choose (0 + 2 ^ 2) 2 - Ring.choose 0 2 = 6`. -/
theorem not_choose_add_four_dvd :
    ¬ ((2 ^ (2 * 1) : ℤ) ∣ (Ring.choose (0 + (2 ^ 2 : ℤ)) 2 - Ring.choose 0 2)) := by
  have h4 : Ring.choose (0 + (2 : ℤ) ^ 2) 2 = ((Nat.choose 4 2 : ℕ) : ℤ) := by
    rw [show (0 + (2 : ℤ) ^ 2) = ((4 : ℕ) : ℤ) by norm_num]
    exact Ring.choose_natCast 4 2
  have h0 : Ring.choose (0 : ℤ) 2 = ((Nat.choose 0 2 : ℕ) : ℤ) :=
    Ring.choose_natCast 0 2
  rw [h4, h0]
  decide

end Int

namespace Ring

/-- Congruence form of prime-power binomial periodicity over `ℤ` (under `2 * α + k ≤ E`):
`Ring.choose (N + (p ^ E : ℤ)) k ≡ Ring.choose N k [ZMOD (p ^ (2 * α) : ℤ)]`. -/
theorem choose_add_primePow_modEq_of_le {p E : ℕ} (hp : p.Prime) (N : ℤ) {k α : ℕ}
    (hE : 2 * α + k ≤ E) :
    Ring.choose (N + (p ^ E : ℤ)) k ≡ Ring.choose N k [ZMOD (p ^ (2 * α) : ℤ)] :=
  (Int.modEq_iff_dvd.mpr (Int.choose_add_primePow_dvd_of_le hp N hE)).symm

/-- Congruence form of prime-power binomial periodicity over `ℤ` (under `2 * α + k < E`):
`Ring.choose (N + (p ^ E : ℤ)) k ≡ Ring.choose N k [ZMOD (p ^ (2 * α) : ℤ)]`. -/
theorem choose_add_primePow_modEq {p E : ℕ} (hp : p.Prime) (N : ℤ) {k α : ℕ}
    (hE : 2 * α + k < E) :
    Ring.choose (N + (p ^ E : ℤ)) k ≡ Ring.choose N k [ZMOD (p ^ (2 * α) : ℤ)] :=
  choose_add_primePow_modEq_of_le hp N hE.le

end Ring
