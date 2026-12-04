module

public import PaperLib.NumberTheory.LSeries.Classical

/-!
# Squarefree Integers in Arithmetic Progressions and Local Progression Density

This module develops the counting function `ArithmeticFunction.sqfreeCountMod`, the local
squarefree progression density `ArithmeticFunction.sqfreeDensity`, and Vaughan's multiplicative
density weight `ArithmeticFunction.vaughanSqfreeG`, together with their arithmetic API and the
uniform `O(√t)` asymptotic for squarefree integers in arithmetic progressions:

1. **Definitions and basic arithmetic API**: `sqfreeCountMod`, `sqfreeDensity`, and
   `vaughanSqfreeG`, with `_def` lemmas, boundary and prime-power evaluations, congruence invariance
   through `Nat.gcd`, coprime multiplicativity of `vaughanSqfreeG`, `|sqfreeDensity q r| ≤ 2`,
   and `|vaughanSqfreeG q| ≤ 1`.
2. **Uniform asymptotic in arithmetic progressions**: for all `q r : ℕ` with `1 ≤ q` and all
   `t : ℝ` with `1 ≤ t`,
   `|sqfreeCountMod t q r - sqfreeDensity q r * t| ≤ 4 * Real.sqrt t`,
   with explicit constant `4` independent of `q` and `r`.

## Main declarations

- `ArithmeticFunction.sqfreeCountMod`, `ArithmeticFunction.sqfreeCountMod_def`,
  `ArithmeticFunction.sqfreeCountMod_eq_sum_sqfree`, `ArithmeticFunction.sqfreeCountMod_zero`,
  `ArithmeticFunction.sqfreeCountMod_of_lt_one`, `ArithmeticFunction.sqfreeCountMod_nonneg`,
  `ArithmeticFunction.sqfreeCountMod_eq_zero_of_not_squarefree_gcd`.
- `ArithmeticFunction.sqfreeDensity`, `ArithmeticFunction.sqfreeDensity_def`,
  `ArithmeticFunction.sqfreeDensity_zero_left`,
  `ArithmeticFunction.sqfreeDensity_of_not_squarefree`, `ArithmeticFunction.sqfreeDensity_gcd`,
  `ArithmeticFunction.sqfreeDensity_congr_gcd`, `ArithmeticFunction.abs_sqfreeDensity_le_two`.
- `ArithmeticFunction.vaughanSqfreeG`, `ArithmeticFunction.vaughanSqfreeG_def`,
  `ArithmeticFunction.vaughanSqfreeG_zero`, `ArithmeticFunction.vaughanSqfreeG_one`,
  `ArithmeticFunction.vaughanSqfreeG_prime`, `ArithmeticFunction.vaughanSqfreeG_prime_sq`,
  `ArithmeticFunction.vaughanSqfreeG_prime_pow_ge_three`,
  `ArithmeticFunction.vaughanSqfreeG_mul_of_coprime`,
  `ArithmeticFunction.abs_vaughanSqfreeG_le_one`.
- `ArithmeticFunction.abs_sqfreeCountMod_sub_mul_le`: uniform `O(√t)` asymptotic.
-/

@[expose] public section

namespace ArithmeticFunction

open Finset Nat
open scoped Moebius

/-! ### Definitions and Basic API -/

section Defs

/-- Number of squarefree integers `n` in `[1, ⌊t⌋₊]` satisfying `n ≡ r [MOD q]`. -/
noncomputable def sqfreeCountMod (t : ℝ) (q r : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n ↦ n ≡ r [MOD q]), ((moebius n : ℝ) ^ 2)

/-- Definitional equality for `ArithmeticFunction.sqfreeCountMod`. -/
theorem sqfreeCountMod_def (t : ℝ) (q r : ℕ) :
    sqfreeCountMod t q r =
      ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n ↦ n ≡ r [MOD q]), ((moebius n : ℝ) ^ 2) :=
  rfl

/-- Expresses `ArithmeticFunction.sqfreeCountMod` in terms of `ArithmeticFunction.sqfree`. -/
theorem sqfreeCountMod_eq_sum_sqfree (t : ℝ) (q r : ℕ) :
    sqfreeCountMod t q r =
      ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n ↦ n ≡ r [MOD q]), (sqfree n : ℝ) := by
  rw [sqfreeCountMod_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have h := congrArg (Int.cast (R := ℝ)) (intCast_sqfree_apply n)
  simp only [Int.cast_natCast, Int.cast_pow] at h
  exact h.symm

/-- For `t < 1`, `ArithmeticFunction.sqfreeCountMod t q r` vanishes. -/
theorem sqfreeCountMod_of_lt_one {t : ℝ} (ht : t < 1) (q r : ℕ) : sqfreeCountMod t q r = 0 := by
  rw [sqfreeCountMod_def, Nat.floor_eq_zero.mpr ht]
  simp

/-- At `t = 0`, `ArithmeticFunction.sqfreeCountMod` vanishes identically. -/
@[simp, grind =]
theorem sqfreeCountMod_zero (q r : ℕ) : sqfreeCountMod 0 q r = 0 :=
  sqfreeCountMod_of_lt_one zero_lt_one q r

/-- `ArithmeticFunction.sqfreeCountMod` is nonnegative for all `t`, `q`, `r`. -/
theorem sqfreeCountMod_nonneg (t : ℝ) (q r : ℕ) : 0 ≤ sqfreeCountMod t q r := by
  rw [sqfreeCountMod_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- When `Nat.gcd q r` is not squarefree, no integer congruent to `r` mod `q` is squarefree, so
`sqfreeCountMod t q r = 0`. -/
theorem sqfreeCountMod_eq_zero_of_not_squarefree_gcd (t : ℝ) {q r : ℕ}
    (h : ¬ Squarefree (Nat.gcd q r)) : sqfreeCountMod t q r = 0 := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p, hp, hp2⟩ := h
  have hp2' : p ^ 2 ∣ Nat.gcd q r := by simpa [pow_two] using hp2
  rw [sqfreeCountMod_def]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hmod := (Finset.mem_filter.mp hn).2.of_dvd (hp2'.trans (Nat.gcd_dvd_left q r))
  have hp2n : p ^ 2 ∣ n :=
    (Nat.ModEq.dvd_iff hmod dvd_rfl).mpr (hp2'.trans (Nat.gcd_dvd_right q r))
  have hnsq : ¬ Squarefree n := fun hsq ↦ hp.not_isUnit (hsq p (by simpa [pow_two] using hp2n))
  simp [moebius_eq_zero_of_not_squarefree hnsq]

/-- Asymptotic density `g(q, r)` of squarefree integers `n ≡ r [MOD q]`. -/
noncomputable def sqfreeDensity (q r : ℕ) : ℝ :=
  if 1 ≤ q ∧ Squarefree (Nat.gcd q r) then
    ∑' n : ℕ,
      if 1 ≤ n ∧ Nat.gcd (n ^ 2) q ∣ r then
        (moebius n : ℝ) * (Nat.gcd (n ^ 2) q : ℝ) / ((n : ℝ) ^ 2 * (q : ℝ))
      else 0
  else 0

/-- Definitional equality for `ArithmeticFunction.sqfreeDensity`. -/
theorem sqfreeDensity_def (q r : ℕ) :
    sqfreeDensity q r =
      if 1 ≤ q ∧ Squarefree (Nat.gcd q r) then
        ∑' n : ℕ,
          if 1 ≤ n ∧ Nat.gcd (n ^ 2) q ∣ r then
            (moebius n : ℝ) * (Nat.gcd (n ^ 2) q : ℝ) / ((n : ℝ) ^ 2 * (q : ℝ))
          else 0
      else 0 :=
  rfl

/-- At modulus `q = 0`, `ArithmeticFunction.sqfreeDensity 0 r` vanishes. -/
@[simp, grind =]
theorem sqfreeDensity_zero_left (r : ℕ) : sqfreeDensity 0 r = 0 := by
  simp [sqfreeDensity_def]

/-- When `Nat.gcd q r` is not squarefree, `ArithmeticFunction.sqfreeDensity q r = 0`. -/
theorem sqfreeDensity_of_not_squarefree {q r : ℕ} (h : ¬ Squarefree (Nat.gcd q r)) :
    sqfreeDensity q r = 0 := by
  simp [sqfreeDensity_def, h]

/-- Congruence invariance of `sqfreeDensity` in `r` through `Nat.gcd q r`. -/
theorem sqfreeDensity_congr_gcd {q r₁ r₂ : ℕ} (h : Nat.gcd q r₁ = Nat.gcd q r₂) :
    sqfreeDensity q r₁ = sqfreeDensity q r₂ := by
  simp only [sqfreeDensity_def, h]
  split_ifs with hq
  · refine tsum_congr fun n ↦ ?_
    have hdvd : Nat.gcd (n ^ 2) q ∣ r₁ ↔ Nat.gcd (n ^ 2) q ∣ r₂ := by
      have h1 : Nat.gcd (n ^ 2) q ∣ Nat.gcd q r₁ ↔ Nat.gcd (n ^ 2) q ∣ r₁ :=
        ⟨fun h' ↦ h'.trans (Nat.gcd_dvd_right q r₁),
          fun h' ↦ Nat.dvd_gcd (Nat.gcd_dvd_right _ q) h'⟩
      have h2 : Nat.gcd (n ^ 2) q ∣ Nat.gcd q r₂ ↔ Nat.gcd (n ^ 2) q ∣ r₂ :=
        ⟨fun h' ↦ h'.trans (Nat.gcd_dvd_right q r₂),
          fun h' ↦ Nat.dvd_gcd (Nat.gcd_dvd_right _ q) h'⟩
      rw [← h1, ← h2, h]
    simp only [hdvd]
  · rfl

/-- Reduction of `sqfreeDensity q (Nat.gcd q r)` to `sqfreeDensity q r`. -/
@[simp, grind =]
theorem sqfreeDensity_gcd (q r : ℕ) : sqfreeDensity q (Nat.gcd q r) = sqfreeDensity q r :=
  sqfreeDensity_congr_gcd (by rw [← Nat.gcd_assoc, Nat.gcd_self])

private lemma summable_one_div_nat_sq : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
  simp

private lemma abs_sqfreeDensityTerm_le {q r n : ℕ} (hq : 1 ≤ q) :
    |(if 1 ≤ n ∧ Nat.gcd (n ^ 2) q ∣ r then
        (moebius n : ℝ) * (Nat.gcd (n ^ 2) q : ℝ) / ((n : ℝ) ^ 2 * (q : ℝ))
      else 0)| ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
  split_ifs with hn
  · have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hn.1)
    have hmu : |(moebius n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := n)
    have hg : (Nat.gcd (n ^ 2) q : ℝ) ≤ q := by exact_mod_cast Nat.gcd_le_right (n ^ 2) hq
    have hgnn : (0 : ℝ) ≤ Nat.gcd (n ^ 2) q := Nat.cast_nonneg _
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hn0 hq0), abs_of_nonneg hgnn]
    calc |(moebius n : ℝ)| * (Nat.gcd (n ^ 2) q : ℝ) / ((n : ℝ) ^ 2 * (q : ℝ))
        ≤ 1 * (q : ℝ) / ((n : ℝ) ^ 2 * (q : ℝ)) := by gcongr
      _ = (1 : ℝ) / (n : ℝ) ^ 2 := by field_simp
  · rw [abs_zero]; positivity

private lemma summable_sqfreeDensityTerm {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    Summable (fun n : ℕ ↦
      if 1 ≤ n ∧ Nat.gcd (n ^ 2) q ∣ r then
        (moebius n : ℝ) * (Nat.gcd (n ^ 2) q : ℝ) / ((n : ℝ) ^ 2 * (q : ℝ))
      else 0) :=
  Summable.of_norm_bounded summable_one_div_nat_sq fun _ ↦ by
    simpa [Real.norm_eq_abs] using abs_sqfreeDensityTerm_le hq

private lemma sum_inv_sq_tail_le {B : ℕ} (hB : 1 ≤ B) :
    ∑' k : ℕ, (1 : ℝ) / ((k + B + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (B : ℝ) := by
  have hsum : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + B + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (B + 1)).mpr summable_one_div_nat_sq
  refine hsum.tsum_le_of_sum_range_le fun N ↦ ?_
  have hle : ∀ k : ℕ,
      (1 : ℝ) / ((k + B + 1 : ℕ) : ℝ) ^ 2 ≤
        1 / ((k + B : ℕ) : ℝ) - 1 / ((k + 1 + B : ℕ) : ℝ) := fun k ↦ by
    have hkB : (0 : ℝ) < (k + B : ℕ) := Nat.cast_pos.mpr (by omega)
    have hkB1 : (0 : ℝ) < (k + 1 + B : ℕ) := Nat.cast_pos.mpr (by omega)
    have hdiff : 1 / ((k + B : ℕ) : ℝ) - 1 / ((k + 1 + B : ℕ) : ℝ) =
        1 / (((k + B : ℕ) : ℝ) * ((k + 1 + B : ℕ) : ℝ)) := by
      field_simp; push_cast; ring
    rw [show k + B + 1 = k + 1 + B by omega, hdiff]
    refine div_le_div_of_nonneg_left zero_le_one (mul_pos hkB hkB1) ?_
    have hmono : ((k + B : ℕ) : ℝ) ≤ ((k + 1 + B : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + B ≤ k + 1 + B)
    nlinarith
  calc ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + B + 1 : ℕ) : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.range N, (1 / ((k + B : ℕ) : ℝ) - 1 / ((k + 1 + B : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ hle k
    _ = 1 / ((0 + B : ℕ) : ℝ) - 1 / ((N + B : ℕ) : ℝ) :=
        Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k + B : ℕ) : ℝ)) N
    _ ≤ 1 / (B : ℝ) := by simp only [zero_add, sub_le_self_iff]; positivity

/-- Uniform upper bound `|sqfreeDensity q r| ≤ 2` for all `q` and `r`. -/
theorem abs_sqfreeDensity_le_two (q r : ℕ) : |sqfreeDensity q r| ≤ 2 := by
  rw [sqfreeDensity_def]
  split_ifs with hq
  · have hsf := summable_sqfreeDensityTerm hq.1 r
    have hsplit : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 =
        (∑ n ∈ Finset.range 2, (1 : ℝ) / (n : ℝ) ^ 2) +
          ∑' k : ℕ, (1 : ℝ) / ((k + 1 + 1 : ℕ) : ℝ) ^ 2 := by
      simpa [add_assoc] using (summable_one_div_nat_sq.sum_add_tsum_nat_add 2).symm
    have htail : ∑' k : ℕ, (1 : ℝ) / ((k + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := by
      simpa using sum_inv_sq_tail_le (B := 1) le_rfl
    have hfin : ∑ n ∈ Finset.range 2, (1 : ℝ) / (n : ℝ) ^ 2 = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    calc |∑' n : ℕ, _| ≤ ∑' n : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hsf.norm
      _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := hsf.norm.tsum_le_tsum
          (fun _ ↦ by simpa [Real.norm_eq_abs] using abs_sqfreeDensityTerm_le hq.1)
          summable_one_div_nat_sq
      _ ≤ 2 := by rw [hsplit, hfin]; linarith
  · norm_num

/-- Vaughan's multiplicative weight `G(q)` supported on cubefree integers `q ≥ 1`, taking value
`-(p^2 - 1)⁻¹` at `p` and `p^2` for each prime `p`. -/
noncomputable def vaughanSqfreeG (q : ℕ) : ℝ :=
  if q = 0 then 0
  else ∏ p ∈ q.primeFactors,
    if q.factorization p ≤ 2 then -(1 : ℝ) / ((p : ℝ) ^ 2 - 1) else 0

/-- Definitional equality for `ArithmeticFunction.vaughanSqfreeG`. -/
theorem vaughanSqfreeG_def (q : ℕ) :
    vaughanSqfreeG q =
      if q = 0 then 0
      else ∏ p ∈ q.primeFactors,
        if q.factorization p ≤ 2 then -(1 : ℝ) / ((p : ℝ) ^ 2 - 1) else 0 :=
  rfl

/-- At `q = 0`, `ArithmeticFunction.vaughanSqfreeG 0` vanishes. -/
@[simp, grind =]
theorem vaughanSqfreeG_zero : vaughanSqfreeG 0 = 0 := by simp [vaughanSqfreeG_def]

/-- At `q = 1`, `ArithmeticFunction.vaughanSqfreeG 1 = 1`. -/
@[simp, grind =]
theorem vaughanSqfreeG_one : vaughanSqfreeG 1 = 1 := by simp [vaughanSqfreeG_def]

private lemma vaughanSqfreeG_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    vaughanSqfreeG (p ^ k) = if k ≤ 2 then -(1 : ℝ) / ((p : ℝ) ^ 2 - 1) else 0 := by
  have hk0 : k ≠ 0 := by omega
  have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  rw [vaughanSqfreeG_def, ite_eq_right hpk0, Nat.primeFactors_prime_pow hk0 hp,
    Finset.prod_singleton, Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]

/-- At any prime `p`, `vaughanSqfreeG p = -(p^2 - 1)⁻¹`. -/
theorem vaughanSqfreeG_prime {p : ℕ} (hp : p.Prime) :
    vaughanSqfreeG p = -(1 : ℝ) / ((p : ℝ) ^ 2 - 1) := by
  simpa using vaughanSqfreeG_prime_pow hp (k := 1) le_rfl

/-- At the square `p^2` of any prime `p`, `vaughanSqfreeG (p^2) = -(p^2 - 1)⁻¹`. -/
theorem vaughanSqfreeG_prime_sq {p : ℕ} (hp : p.Prime) :
    vaughanSqfreeG (p ^ 2) = -(1 : ℝ) / ((p : ℝ) ^ 2 - 1) := by
  simpa using vaughanSqfreeG_prime_pow hp (k := 2) (by decide)

/-- At prime powers `p^k` with `k ≥ 3`, `vaughanSqfreeG (p^k) = 0`. -/
theorem vaughanSqfreeG_prime_pow_ge_three {p k : ℕ} (hp : p.Prime) (hk : 3 ≤ k) :
    vaughanSqfreeG (p ^ k) = 0 := by
  rw [vaughanSqfreeG_prime_pow hp (by omega), ite_eq_right (by omega)]

/-- Multiplicativity of `ArithmeticFunction.vaughanSqfreeG` on coprime inputs. -/
theorem vaughanSqfreeG_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    vaughanSqfreeG (m * n) = vaughanSqfreeG m * vaughanSqfreeG n := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [Nat.coprime_zero_left n |>.mp h]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Nat.coprime_zero_right m |>.mp h]
  rw [vaughanSqfreeG_def, vaughanSqfreeG_def, vaughanSqfreeG_def,
    ite_eq_right (mul_ne_zero hm0 hn0), ite_eq_right hm0, ite_eq_right hn0,
    Nat.primeFactors_mul hm0 hn0, Finset.prod_union h.disjoint_primeFactors]
  have hfac := Nat.factorization_mul hm0 hn0
  refine congr_arg₂ (· * ·) (Finset.prod_congr rfl fun p hp ↦ ?_)
    (Finset.prod_congr rfl fun p hp ↦ ?_)
  · have hnz : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd ↦
      Finset.disjoint_left.mp h.disjoint_primeFactors hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hn0⟩)
    rw [hfac, Finsupp.add_apply, hnz, add_zero]
  · have hmz : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd ↦
      Finset.disjoint_right.mp h.disjoint_primeFactors hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hm0⟩)
    rw [hfac, Finsupp.add_apply, hmz, zero_add]

/-- Global magnitude bound `|vaughanSqfreeG q| ≤ 1` for all `q : ℕ`. -/
theorem abs_vaughanSqfreeG_le_one (q : ℕ) : |vaughanSqfreeG q| ≤ 1 := by
  rw [vaughanSqfreeG_def]
  split_ifs with hq0
  · norm_num
  · rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun p hp ↦ ?_
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hden : (3 : ℝ) ≤ (p : ℝ) ^ 2 - 1 := by nlinarith
    split_ifs
    · rw [abs_div, abs_neg, abs_one, abs_of_pos (by linarith)]
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    · norm_num

end Defs

/-! ### Uniform Asymptotic for Squarefree Integers in Progressions -/

section UniformAsymptotic

private lemma sq_moebius_eq_sum_sq_dvd {n : ℕ} (hn : 1 ≤ n) :
    (moebius n : ℝ) ^ 2 = ∑ b ∈ Finset.Icc 1 n, if b ^ 2 ∣ n then (moebius b : ℝ) else 0 := by
  obtain ⟨s, c, hs_pos, hc_pos, hcs, hs_sq⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hiff : ∀ b : ℕ, b ^ 2 ∣ n ↔ b ∣ c := fun b ↦ by
    refine ⟨fun hbn ↦ ?_, fun hbc ↦ (pow_dvd_pow_of_dvd hbc 2).trans (hcs ▸ dvd_mul_right _ s)⟩
    set g : ℕ := Nat.gcd b c
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right b hc_pos
    have hb_eq : b = g * (b / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left b c)).symm
    have hc_eq : c = g * (c / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right b c)).symm
    have hdvd1 : g ^ 2 * (b / g) ^ 2 ∣ g ^ 2 * ((c / g) ^ 2 * s) := by
      calc g ^ 2 * (b / g) ^ 2 = b ^ 2 := by rw [← mul_pow, ← hb_eq]
        _ ∣ n := hbn
        _ = g ^ 2 * ((c / g) ^ 2 * s) := by rw [← hcs, ← mul_assoc, ← mul_pow, ← hc_eq]
    have hdvd2 := (Nat.mul_dvd_mul_iff_left (sq_pos_of_pos hg_pos)).mp hdvd1
    have hdvd3 := ((Nat.coprime_div_gcd_div_gcd hg_pos).pow 2 2).dvd_of_dvd_mul_left hdvd2
    have hunit := Nat.isUnit_iff.mp (hs_sq (b / g) (by simpa [pow_two] using hdvd3))
    rw [hb_eq, hunit, mul_one]; exact Nat.gcd_dvd_right b c
  have hsum_eq : (∑ b ∈ Finset.Icc 1 n, if b ^ 2 ∣ n then (moebius b : ℝ) else 0) =
      ∑ b ∈ c.divisors, (moebius b : ℝ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext b; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, hiff, hc_pos.ne',
        ne_eq, not_false_eq_true, and_true]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h hc_pos, ?_⟩, h⟩⟩
      have h1 : b ≤ c := Nat.le_of_dvd hc_pos h
      have h2 : c ≤ c ^ 2 := by rw [sq]; exact Nat.le_mul_self c
      have h3 : c ^ 2 ≤ c ^ 2 * s := Nat.le_mul_of_pos_right _ hs_pos
      omega) fun _ _ ↦ rfl
  have hm := congrArg (fun f : ArithmeticFunction ℤ ↦ (f c : ℝ)) moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hm
  rw [hsum_eq]; push_cast at hm; rw [hm]
  by_cases hc1 : c = 1
  · subst hc1; rw [one_pow, one_mul] at hcs; subst hcs
    rw [ite_eq_left rfl, show (moebius s : ℝ) ^ 2 = ((moebius s ^ 2 : ℤ) : ℝ) by norm_cast,
      moebius_sq_eq_one_of_squarefree hs_sq, Int.cast_one]
  · rw [ite_eq_right hc1]
    have hnsq : ¬ Squarefree n := fun hsq ↦ hc1 (Nat.isUnit_iff.mp (hsq c (hcs ▸ ⟨s, by ring⟩)))
    simp [moebius_eq_zero_of_not_squarefree hnsq]

private lemma card_Icc_filter_modEq_sub_le {θ : ℕ} (hθ : 1 ≤ θ) {Y : ℝ} (hY : 0 ≤ Y) (x₀ : ℕ) :
    |(((Finset.Icc 1 ⌊Y⌋₊).filter (fun a ↦ a ≡ x₀ [MOD θ])).card : ℝ) - Y / θ| ≤ 1 := by
  set M : ℕ := ⌊Y⌋₊
  set a₀ : ℕ := if x₀ % θ = 0 then θ else x₀ % θ
  have ha₀_lo : 1 ≤ a₀ := by
    by_cases h : x₀ % θ = 0 <;> simp [a₀, h, hθ]
    omega
  have ha₀_hi : a₀ ≤ θ := by
    by_cases h : x₀ % θ = 0 <;> simp [a₀, h, (Nat.mod_lt x₀ hθ).le]
  have ha₀_mod : a₀ ≡ x₀ [MOD θ] := by
    by_cases h : x₀ % θ = 0
    · dsimp [a₀]; rw [ite_eq_left h, Nat.ModEq, Nat.mod_self, h]
    · dsimp [a₀]; rw [ite_eq_right h]; exact Nat.mod_modEq x₀ θ
  have hθ_pos : (0 : ℝ) < θ := Nat.cast_pos.mpr hθ
  set K : ℕ := if M < a₀ then 0 else (M - a₀) / θ + 1
  have hcard : ((Finset.Icc 1 M).filter (fun a ↦ a ≡ x₀ [MOD θ])).card = K := by
    rw [← Finset.card_range K]
    symm
    refine Finset.card_bij (fun k _ ↦ k * θ + a₀) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      dsimp only [K] at hk
      split_ifs at hk with hM
      · omega
      · have hk_le : k * θ ≤ M - a₀ := (Nat.le_div_iff_mul_le hθ).mp (Nat.lt_succ_iff.mp hk)
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left θ k)).add_right a₀).trans
          (by simpa using ha₀_mod)
    · intro k₁ _ k₂ _ heq; exact Nat.eq_of_mul_eq_mul_right hθ (by omega)
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      have hmod' : a ≡ a₀ [MOD θ] := ha.2.trans ha₀_mod.symm
      have ha₀_le_a : a₀ ≤ a := by
        by_contra! hlt
        have hdvd : θ ∣ a₀ - a := (Nat.modEq_iff_dvd' hlt.le).mp hmod'
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' ha₀_le_a).mp hmod'.symm
      have hk_mul : k * θ = a - a₀ := by rw [hk, mul_comm]
      have hMa₀ : ¬ M < a₀ := by omega
      refine ⟨k, Finset.mem_range.mpr ?_, by omega⟩
      dsimp only [K]; rw [ite_eq_right hMa₀, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hθ]; omega
  rw [hcard]
  by_cases hM : M < a₀
  · have hK0 : K = 0 := ite_eq_left hM
    have hY_lt : Y < θ := by
      have h1 := Nat.lt_floor_add_one Y
      have h2 : (M : ℝ) + 1 ≤ θ := by exact_mod_cast (show M + 1 ≤ θ by omega)
      linarith
    rw [hK0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (div_nonneg hY hθ_pos.le)]
    exact (div_le_one hθ_pos).mpr hY_lt.le
  · have hMa₀ : a₀ ≤ M := Nat.le_of_not_lt hM
    have hK_eq : K = (M - a₀) / θ + 1 := ite_eq_right hM
    have hK_lo : M - a₀ + 1 ≤ K * θ := by
      have hlt : M - a₀ < K * θ := by rw [hK_eq, add_mul, one_mul]; exact Nat.lt_div_mul_add hθ
      omega
    have hK_hi : (K - 1) * θ ≤ M - a₀ := by
      rw [hK_eq, Nat.add_sub_cancel_right]; exact Nat.div_mul_le_self (M - a₀) θ
    have hY_lo : Y < (M : ℝ) + 1 := Nat.lt_floor_add_one Y
    have hY_hi : (M : ℝ) ≤ Y := Nat.floor_le hY
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · rw [show (K : ℝ) - Y / θ ≤ 1 ↔ (K : ℝ) - 1 ≤ Y / θ by constructor <;> intro h <;> linarith,
        le_div_iff₀ hθ_pos]
      have h1 : (K - 1) * θ ≤ M - 1 := hK_hi.trans (Nat.sub_le_sub_left ha₀_lo M)
      have hK_pos : 1 ≤ K := by rw [hK_eq]; exact Nat.le_add_left 1 _
      have hM_pos : 1 ≤ M := ha₀_lo.trans hMa₀
      have h2 : ((K - 1 : ℕ) : ℝ) * θ ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub hK_pos, Nat.cast_sub hM_pos, Nat.cast_one] at h2
      linarith
    · rw [show Y / θ - (K : ℝ) ≤ 1 ↔ Y / θ ≤ (K : ℝ) + 1 by constructor <;> intro h <;> linarith,
        div_le_iff₀ hθ_pos]
      have h1 : M + 1 ≤ K * θ + a₀ := by omega
      have h2 : (M : ℝ) + 1 ≤ (K : ℝ) * θ + a₀ := by exact_mod_cast h1
      have ha₀R : (a₀ : ℝ) ≤ θ := by exact_mod_cast ha₀_hi
      linarith

private lemma card_Icc_filter_mul_modEq_of_not_dvd {q b r : ℕ} {Y : ℝ}
    (hd : ¬ Nat.gcd (b ^ 2) q ∣ r) :
    ((Finset.Icc 1 ⌊Y⌋₊).filter (fun a ↦ a * b ^ 2 ≡ r [MOD q])).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ hmod
  exact hd ((Nat.ModEq.dvd_iff (hmod.of_dvd (Nat.gcd_dvd_right _ q)) dvd_rfl).mp
    ((Nat.gcd_dvd_left (b ^ 2) q).trans (dvd_mul_left (b ^ 2) a)))

private lemma card_Icc_filter_mul_modEq_sub_le {q b r : ℕ} (hq : 1 ≤ q) {Y : ℝ}
    (hY : 0 ≤ Y) (hd : Nat.gcd (b ^ 2) q ∣ r) :
    |(((Finset.Icc 1 ⌊Y⌋₊).filter (fun a ↦ a * b ^ 2 ≡ r [MOD q])).card : ℝ) -
        Y * (Nat.gcd (b ^ 2) q : ℝ) / (q : ℝ)| ≤ 1 := by
  set d := Nat.gcd (b ^ 2) q
  set β := b ^ 2 / d
  set θ := q / d
  set ρ := r / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right (b ^ 2) hq
  have hθ_pos : 1 ≤ θ := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _)) hd_pos
  have : NeZero θ := ⟨Nat.ne_of_gt hθ_pos⟩
  have hu : IsUnit (β : ZMod θ) :=
    (ZMod.isUnit_iff_coprime β θ).mpr (Nat.coprime_div_gcd_div_gcd hd_pos)
  set x₀ : ℕ := (hu.unit⁻¹.val * (ρ : ZMod θ)).val
  have hmod_iff : ∀ a : ℕ, a * b ^ 2 ≡ r [MOD q] ↔ a ≡ x₀ [MOD θ] := fun a ↦ by
    have hb2 : β * d = b ^ 2 := Nat.div_mul_cancel (Nat.gcd_dvd_left (b ^ 2) q)
    have hq' : θ * d = q := Nat.div_mul_cancel (Nat.gcd_dvd_right (b ^ 2) q)
    have hr' : ρ * d = r := Nat.div_mul_cancel hd
    have hmul : a * b ^ 2 ≡ r [MOD q] ↔ (a * β) * d ≡ ρ * d [MOD θ * d] := by
      rw [mul_assoc, hb2, hq', hr']
    rw [hmul, Nat.ModEq.mul_right_cancel_iff' hd_pos.ne', Nat.ModEq, Nat.ModEq,
      ← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff', Nat.cast_mul]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [ZMod.natCast_zmod_val]
      calc (a : ZMod θ) = hu.unit⁻¹.val * (hu.unit.val * (a : ZMod θ)) := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        _ = hu.unit⁻¹.val * (ρ : ZMod θ) := by rw [hu.unit_spec, mul_comm (β : ZMod θ), h]
    · rw [ZMod.natCast_zmod_val] at h
      calc (a : ZMod θ) * (β : ZMod θ) = (hu.unit⁻¹.val * (ρ : ZMod θ)) * hu.unit.val := by
            rw [h, hu.unit_spec]
        _ = (ρ : ZMod θ) * (hu.unit⁻¹.val * hu.unit.val) := by ring
        _ = (ρ : ZMod θ) := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have hq_eq : (q : ℝ) = (θ : ℝ) * (d : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right (b ^ 2) q)).symm
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_pos).ne'
  have hθ_ne : (θ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hθ_pos).ne'
  have hdiv : Y * (d : ℝ) / (q : ℝ) = Y / (θ : ℝ) := by rw [hq_eq]; field_simp
  rw [show (Finset.Icc 1 ⌊Y⌋₊).filter (fun a ↦ a * b ^ 2 ≡ r [MOD q]) =
      (Finset.Icc 1 ⌊Y⌋₊).filter (fun a ↦ a ≡ x₀ [MOD θ]) from by ext; simp [hmod_iff], hdiv]
  exact card_Icc_filter_modEq_sub_le hθ_pos hY x₀

private lemma sqfreeCountMod_eq_sum_filter_card {q r : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    sqfreeCountMod t q r = ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt t⌋₊, (moebius b : ℝ) *
      (((Finset.Icc 1 ⌊t / (b : ℝ) ^ 2⌋₊).filter (fun a ↦ a * b ^ 2 ≡ r [MOD q])).card : ℝ) := by
  set B := ⌊Real.sqrt t⌋₊
  rw [sqfreeCountMod_def]
  have hexp : ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n ↦ n ≡ r [MOD q]), ((moebius n : ℝ) ^ 2) =
      ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n ↦ n ≡ r [MOD q]),
        ∑ b ∈ Finset.Icc 1 ⌊t⌋₊, if b ^ 2 ∣ n then (moebius b : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hn2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    rw [sq_moebius_eq_sum_sq_dvd hn1, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext b; simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨h, hd⟩ ↦ ⟨⟨h.1, h.2.trans hn2⟩, hd⟩, fun ⟨h, hd⟩ ↦ ⟨⟨h.1, ?_⟩, hd⟩⟩
      exact Nat.le_of_dvd hn1 (dvd_trans (by simp [pow_two]) hd)) fun _ _ ↦ rfl
  have hswap : ∀ b ∈ Finset.Icc 1 ⌊t⌋₊,
      (∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n ↦ n ≡ r [MOD q]),
        if b ^ 2 ∣ n then (moebius b : ℝ) else 0) =
      if b ≤ B then (moebius b : ℝ) *
        (((Finset.Icc 1 ⌊t / (b : ℝ) ^ 2⌋₊).filter (fun a ↦ a * b ^ 2 ≡ r [MOD q])).card : ℝ)
      else 0 := fun b hb ↦ by
    have hb1 := (Finset.mem_Icc.mp hb).1
    have hb2_pos : (0 : ℝ) < (b : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hb1)
    have hb_le_B : b ≤ B ↔ (b : ℝ) ^ 2 ≤ t :=
      (Nat.le_floor_iff (Real.sqrt_nonneg t)).trans (Real.le_sqrt (Nat.cast_nonneg b) ht)
    split_ifs with hle
    · rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, mul_one,
        ← Finset.sum_filter, Finset.filter_filter]
      refine Finset.sum_nbij (fun n ↦ n / b ^ 2) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        rcases hn with ⟨⟨hn1, hnt⟩, hmod, hbd⟩
        have han : n / b ^ 2 * b ^ 2 = n := Nat.div_mul_cancel hbd
        have hntR : (n : ℝ) ≤ t := (Nat.le_floor_iff ht).mp hnt
        have hanR : ((n / b ^ 2 : ℕ) : ℝ) * (b : ℝ) ^ 2 = (n : ℝ) := by exact_mod_cast han
        refine ⟨⟨Nat.div_pos (Nat.le_of_dvd hn1 hbd) (sq_pos_of_pos hb1), ?_⟩,
          han.symm ▸ hmod⟩
        rw [Nat.le_floor_iff (div_nonneg ht hb2_pos.le), le_div_iff₀ hb2_pos]; linarith
      · intro n₁ hn₁ n₂ hn₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
        have := congrArg (· * b ^ 2) heq
        rwa [Nat.div_mul_cancel hn₁.2.2, Nat.div_mul_cancel hn₂.2.2] at this
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha
        have hant : (a : ℝ) * (b : ℝ) ^ 2 ≤ t :=
          (le_div_iff₀ hb2_pos).mp ((Nat.le_floor_iff (div_nonneg ht hb2_pos.le)).mp ha.1.2)
        exact ⟨a * b ^ 2, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.mul_pos ha.1.1 (sq_pos_of_pos hb1), Nat.le_floor (by exact_mod_cast hant)⟩,
          ha.2, dvd_mul_left (b ^ 2) a⟩), Nat.mul_div_cancel a (sq_pos_of_pos hb1)⟩
      · intro _ _; rfl
    · refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [ite_eq_right]; intro hbd
      have hb2_leR : (b : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_dvd hn.1.1 hbd
      exact hle (hb_le_B.mpr (hb2_leR.trans ((Nat.le_floor_iff ht).mp hn.1.2)))
  rw [hexp, Finset.sum_comm, Finset.sum_congr rfl hswap, ← Finset.sum_filter]
  refine Finset.sum_congr (by
    ext b; simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
    rw [Nat.le_floor_iff ht]
    have hb2_le := (Real.le_sqrt (Nat.cast_nonneg b) ht).mp
      ((Nat.cast_le.mpr h.2).trans (Nat.floor_le (Real.sqrt_nonneg t)))
    calc (b : ℝ) = (b : ℝ) * 1 := (mul_one _).symm
      _ ≤ (b : ℝ) * b := mul_le_mul_of_nonneg_left (by exact_mod_cast h.1) (Nat.cast_nonneg b)
      _ = (b : ℝ) ^ 2 := (sq _).symm
      _ ≤ t := hb2_le) fun _ _ ↦ rfl

/-- **Uniform asymptotic for squarefree integers in arithmetic progressions**: for all `q r : ℕ`
with `1 ≤ q` and all `t : ℝ` with `1 ≤ t`,
`|sqfreeCountMod t q r - sqfreeDensity q r * t| ≤ 4 * Real.sqrt t`,
with explicit constant `4` independent of `q` and `r`. -/
theorem abs_sqfreeCountMod_sub_mul_le {q r : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : 1 ≤ t) :
    |sqfreeCountMod t q r - sqfreeDensity q r * t| ≤ 4 * Real.sqrt t := by
  by_cases hgcd : Squarefree (Nat.gcd q r)
  · have ht0 : 0 ≤ t := zero_le_one.trans ht
    set B : ℕ := ⌊Real.sqrt t⌋₊
    have hB1 : 1 ≤ B := Nat.floor_pos.mpr (by simpa using Real.sqrt_le_sqrt ht)
    have hBR : (B : ℝ) ≤ Real.sqrt t := Nat.floor_le (Real.sqrt_nonneg t)
    set f : ℕ → ℝ := fun n ↦
      if 1 ≤ n ∧ Nat.gcd (n ^ 2) q ∣ r then
        (moebius n : ℝ) * (Nat.gcd (n ^ 2) q : ℝ) / ((n : ℝ) ^ 2 * (q : ℝ))
      else 0
    have hsf : Summable f := summable_sqfreeDensityTerm hq r
    have hdens : sqfreeDensity q r * t =
        (∑ b ∈ Finset.Icc 1 B, f b * t) + ∑' k : ℕ, f (k + B + 1) * t := by
      rw [sqfreeDensity_def, ite_eq_left ⟨hq, hgcd⟩, ← tsum_mul_right]
      have hsplit := (hsf.mul_right t).sum_add_tsum_nat_add (B + 1)
      have hrange : ∑ b ∈ Finset.range (B + 1), f b * t = ∑ b ∈ Finset.Icc 1 B, f b * t := by
        rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc B.zero_le,
          Finset.sum_insert (by simp)]
        have hf0 : f 0 = 0 := by simp [f]
        rw [hf0, zero_mul, zero_add, zero_add]
      rw [← hsplit, hrange]
      exact congrArg _ (tsum_congr fun k ↦ by rw [add_assoc])
    have hfin_err : |∑ b ∈ Finset.Icc 1 B,
        ((moebius b : ℝ) * (((Finset.Icc 1 ⌊t / (b : ℝ) ^ 2⌋₊).filter
          (fun a ↦ a * b ^ 2 ≡ r [MOD q])).card : ℝ) - f b * t)| ≤ Real.sqrt t := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ b ∈ Finset.Icc 1 B,
          |(moebius b : ℝ) * (((Finset.Icc 1 ⌊t / (b : ℝ) ^ 2⌋₊).filter
            (fun a ↦ a * b ^ 2 ≡ r [MOD q])).card : ℝ) - f b * t| ≤ 1 := fun b hb ↦ by
        have hb1 := (Finset.mem_Icc.mp hb).1
        have hb0 : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb1).ne'
        have hmu : |(moebius b : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := b)
        by_cases hd : Nat.gcd (b ^ 2) q ∣ r
        · have hf_eq : f b * t =
              (moebius b : ℝ) * ((t / (b : ℝ) ^ 2) * (Nat.gcd (b ^ 2) q : ℝ) / (q : ℝ)) := by
            dsimp [f]; rw [ite_eq_left ⟨hb1, hd⟩]; field_simp
          rw [hf_eq, ← mul_sub, abs_mul]
          have hcard := card_Icc_filter_mul_modEq_sub_le (b := b) hq
            (div_nonneg ht0 (sq_nonneg (b : ℝ))) hd
          exact (mul_le_mul_of_nonneg_right hmu (abs_nonneg _)).trans (by simpa using hcard)
        · have hf_eq : f b * t = 0 := by dsimp [f]; rw [ite_eq_right (fun h ↦ hd h.2), zero_mul]
          rw [card_Icc_filter_mul_modEq_of_not_dvd hd, Nat.cast_zero, mul_zero, hf_eq, sub_zero,
            abs_zero]
          exact zero_le_one
      calc ∑ b ∈ Finset.Icc 1 B, _ ≤ ∑ _b ∈ Finset.Icc 1 B, (1 : ℝ) := Finset.sum_le_sum hpt
        _ = (B : ℝ) := by simp
        _ ≤ Real.sqrt t := hBR
    have htail_err : |∑' k : ℕ, f (k + B + 1) * t| ≤ 2 * Real.sqrt t := by
      have hsf_tail : Summable (fun k : ℕ ↦ f (k + B + 1) * t) :=
        ((summable_nat_add_iff (B + 1)).mpr hsf).congr (fun k ↦ by rw [add_assoc]) |>.mul_right t
      have hdom : Summable (fun k : ℕ ↦ t / ((k + B + 1 : ℕ) : ℝ) ^ 2) := by
        simpa [div_eq_mul_inv, mul_comm, add_assoc] using
          ((summable_nat_add_iff (B + 1)).mpr summable_one_div_nat_sq).mul_left t
      have hterm_le : ∀ k : ℕ, ‖f (k + B + 1) * t‖ ≤ t / ((k + B + 1 : ℕ) : ℝ) ^ 2 := fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht0]
        calc |f (k + B + 1)| * t ≤ ((1 : ℝ) / ((k + B + 1 : ℕ) : ℝ) ^ 2) * t :=
              mul_le_mul_of_nonneg_right (abs_sqfreeDensityTerm_le hq) ht0
          _ = t / ((k + B + 1 : ℕ) : ℝ) ^ 2 := by ring
      have htsum_tail : ∑' k : ℕ, t / ((k + B + 1 : ℕ) : ℝ) ^ 2 ≤ t / (B : ℝ) := by
        simp_rw [div_eq_mul_inv]; rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (by simpa [one_div] using sum_inv_sq_tail_le hB1) ht0
      have hdiv_le : t / (B : ℝ) ≤ 2 * Real.sqrt t := by
        have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB1
        have hB_lt : Real.sqrt t < (B : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt t)
        have hB1R : (1 : ℝ) ≤ B := by exact_mod_cast hB1
        have hsqrt_le : Real.sqrt t ≤ 2 * (B : ℝ) := by linarith
        rw [div_le_iff₀ hBpos]
        calc t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht0).symm
          _ ≤ (2 * (B : ℝ)) * Real.sqrt t :=
              mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg t)
          _ = 2 * Real.sqrt t * (B : ℝ) := by ring
      calc |∑' k : ℕ, f (k + B + 1) * t|
          ≤ ∑' k : ℕ, ‖f (k + B + 1) * t‖ := norm_tsum_le_tsum_norm hsf_tail.norm
        _ ≤ ∑' k : ℕ, t / ((k + B + 1 : ℕ) : ℝ) ^ 2 :=
            hsf_tail.norm.tsum_le_tsum hterm_le hdom
        _ ≤ 2 * Real.sqrt t := htsum_tail.trans hdiv_le
    rw [sqfreeCountMod_eq_sum_filter_card ht0, hdens, ← sub_sub, ← Finset.sum_sub_distrib]
    exact (abs_sub _ _).trans (by linarith [hfin_err, htail_err, Real.sqrt_nonneg t])
  · rw [sqfreeCountMod_eq_zero_of_not_squarefree_gcd t hgcd,
      sqfreeDensity_of_not_squarefree hgcd, zero_mul, sub_zero, abs_zero]
    positivity

end UniformAsymptotic

end ArithmeticFunction
