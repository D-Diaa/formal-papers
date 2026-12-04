module

public import PaperLib.NumberTheory.UnitEquation.EvertsePade
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evertse's Cell Cardinality Bound via Cube-Root Padé Approximation

Proves the two-solution archimedean and `p`-adic Padé approximation bounds for
`(1 - z_1)^{1/3} / (1 - z_2)^{1/3}`, the gap principle `c_1 ^ 5 ≤ 6 ^ 9 * c_2 ^ 3`, the Padé
no-huge-gap theorem `c_2 < c_1 ^ 119` for `10 ^ 80 ≤ c_1`, and the resulting uniform bound of at
most `21` large coprime solutions per simplex cell.

## Main declarations

- `TauCeti.EvertseCell.product_formula_int_le`: finite-place product formula
  `1 ≤ |N| * ∏_{p ∈ T} |N|_p` for nonzero integers `N`
- `TauCeti.EvertseCell.abs_pow_mul_aeval_pade_le`: uniform integer bound for
  `q^m * P_m(x / q)` and `q^m * Q_m(x / q)`
- `TauCeti.EvertseCell.pade_approx_archimedean_two`,
  `TauCeti.EvertseCell.pade_approx_padic_two_of_ne_three`,
  `TauCeti.EvertseCell.pade_approx_padic_two_three`: two-solution archimedean and `p`-adic Padé
  bounds with `ξ ^ 3 = (1 - z_1) / (1 - z_2)`
- `TauCeti.EvertseCell.gap_principle_of_cell`: gap principle `c_1 ^ 5 ≤ 6 ^ 9 * c_2 ^ 3` between
  distinct solutions in the same cell
- `TauCeti.EvertseCell.no_huge_gap_of_cell`: Padé upper bound `c_2 < c_1 ^ 119` once
  `10 ^ 80 ≤ c_1`
- `TauCeti.EvertseCell.finite_and_ncard_le_of_gap_and_bound`: pure-combinatorial cardinality bound
  of at most `21` solutions per cell
-/

@[expose] public section

namespace TauCeti.EvertseCell

open Finset Polynomial TauCeti.EvertsePade

/-! ### Elementary `p`-adic and polynomial helpers -/

private lemma padicNorm_pow {p : ℕ} [Fact p.Prime] (q : ℚ) :
    ∀ n : ℕ, padicNorm p (q ^ n) = padicNorm p q ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, pow_succ, padicNorm.mul, padicNorm_pow q n]

private lemma padicNorm_le_inv_of_lt_one {p : ℕ} [hp : Fact p.Prime] {q : ℚ}
    (hq : padicNorm p q < 1) : padicNorm p q ≤ (p : ℚ)⁻¹ := by
  by_cases h0 : q = 0
  · subst h0; simp only [padicNorm.zero]; positivity
  · obtain ⟨v, hv⟩ := padicNorm.values_discrete (p := p) h0
    rw [hv] at hq ⊢
    have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.one_lt
    have hv_pos : (0 : ℤ) < v := by
      by_contra hle; push Not at hle; linarith [one_le_zpow₀ hp1.le (by omega : 0 ≤ -v)]
    exact (zpow_le_zpow_right₀ hp1.le (by omega : -v ≤ -1)).trans_eq (by simp)

private lemma padicNorm_eq_one_of_sub_one_lt {p : ℕ} [Fact p.Prime] {x : ℚ}
    (hx : padicNorm p (x - 1) < 1) : padicNorm p x = 1 := by
  rw [show x = (x - 1) + 1 by ring,
    padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact ne_of_lt hx),
    padicNorm.one, max_eq_right hx.le]

private lemma padicNorm_one_sub_eq_one {p : ℕ} [Fact p.Prime] {z : ℚ}
    (hz : padicNorm p z < 1) : padicNorm p (1 - z) = 1 := by
  rw [show (1 - z : ℚ) = (-z) + 1 by ring,
    padicNorm.add_eq_max_of_ne (by rw [padicNorm.neg, padicNorm.one]; exact ne_of_lt hz),
    padicNorm.one, max_eq_right (by rw [padicNorm.neg]; exact hz.le)]

private lemma aeval_map_intCast {R : Type*} [CommRing R] [Algebra ℚ R] (f : Polynomial ℤ) (z : R) :
    Polynomial.aeval z (f.map (Int.castRingHom ℚ)) = Polynomial.aeval z f := by
  simp only [Polynomial.aeval_def, Polynomial.eval₂_map]; congr 1; exact RingHom.ext_int _ _

private lemma padicNorm_aeval_rat_le {p : ℕ} [Fact p.Prime] {f : Polynomial ℚ} {z B : ℚ}
    (hB : 0 ≤ B) {D : ℕ} (hD : f.natDegree ≤ D)
    (hm : ∀ m ∈ range (D + 1), padicNorm p (f.coeff m) * padicNorm p z ^ m ≤ B) :
    padicNorm p (Polynomial.aeval z f) ≤ B := by
  have heq : (Polynomial.aeval z f : ℚ) = ∑ m ∈ range (D + 1), f.coeff m * z ^ m := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hD)]; simp
  rw [heq]
  exact padicNorm.sum_le' (fun m hmem ↦ by rw [padicNorm.mul, padicNorm_pow]; exact hm m hmem) hB

private lemma padicNorm_aeval_int_le_one {p : ℕ} [Fact p.Prime] (f : Polynomial ℤ) {z : ℚ}
    (hz : padicNorm p z ≤ 1) : padicNorm p (Polynomial.aeval z f : ℚ) ≤ 1 := by
  rw [← aeval_map_intCast f z]
  refine padicNorm_aeval_rat_le zero_le_one (natDegree_map_le (f := Int.castRingHom ℚ)) fun m _ ↦ ?_
  rw [Polynomial.coeff_map, eq_intCast]
  exact (mul_le_mul (padicNorm.of_int _) (pow_le_one₀ (padicNorm.nonneg _) hz)
    (pow_nonneg (padicNorm.nonneg _) _) zero_le_one).trans_eq (one_mul 1)

private lemma padicNorm_coeff_truncThird_le {p : ℕ} [Fact p.Prime] {B : ℚ} (hB : 0 ≤ B)
    {N m : ℕ} (h : m ≤ N → padicNorm p (ratChoose (1 / 3 : ℚ) m) ≤ B) :
    padicNorm p ((truncThird N).coeff m) ≤ B := by
  rw [coeff_truncThird]; split_ifs with hm
  · rw [padicNorm.mul, padicNorm_pow, padicNorm.neg, padicNorm.one, one_pow, one_mul]; exact h hm
  · rw [padicNorm.zero]; exact hB

private lemma padicNorm_coeff_truncThird_pow_le {p : ℕ} [Fact p.Prime] (f : ℕ → ℚ)
    (hf0 : ∀ m, 0 ≤ f m) (hf1 : 1 ≤ f 0) (hfmul : ∀ a b, f a * f b ≤ f (a + b))
    (hfc : ∀ k, padicNorm p (ratChoose (1 / 3 : ℚ) k) ≤ f k) (N : ℕ) :
    ∀ d m : ℕ, padicNorm p (((truncThird N) ^ d).coeff m) ≤ f m
  | 0, m => by
      rw [pow_zero, Polynomial.coeff_one]; split_ifs with h
      · subst h; rw [padicNorm.one]; exact hf1
      · rw [padicNorm.zero]; exact hf0 m
  | d + 1, m => by
      rw [pow_succ, Polynomial.coeff_mul]
      refine padicNorm.sum_le' (fun q hq ↦ ?_) (hf0 m)
      have hadd : q.1 + q.2 = m := Finset.mem_antidiagonal.mp hq
      rw [padicNorm.mul]
      exact (mul_le_mul (padicNorm_coeff_truncThird_pow_le f hf0 hf1 hfmul hfc N d q.1)
        (padicNorm_coeff_truncThird_le (hf0 q.2) fun _ ↦ hfc q.2)
        (padicNorm.nonneg _) (hf0 q.1)).trans (hadd ▸ hfmul q.1 q.2)

private lemma le_rpow_one_third {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 3 ≤ y) :
    x ≤ y ^ ((1 : ℝ) / 3) := by
  calc x = (x ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
    _ ≤ y ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (pow_nonneg hx 3) h (by norm_num)

/-! ### Finite-place product formula for nonzero integers -/

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hga : 0 ≤ g a := le_trans ha0 (hfg a (Finset.mem_insert_self a s))
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hga

/-- For any nonzero integer `N` and any finite set `T` of primes,
`1 ≤ |(N : ℝ)| * ∏ p ∈ T, (padicNorm p (N : ℚ) : ℝ)`. -/
theorem product_formula_int_le {N : ℤ} (hN : N ≠ 0) {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime) :
    (1 : ℝ) ≤ |(N : ℝ)| * ∏ p ∈ T, (padicNorm p (N : ℚ) : ℝ) := by
  classical
  have hna : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  have hcop_prod : ∀ {m : ℕ} (s : Finset ℕ) (f : ℕ → ℕ),
      (∀ p ∈ s, Nat.Coprime m (f p)) → Nat.Coprime m (∏ p ∈ s, f p) := by
    intro m s f
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha]
        exact (hs a (Finset.mem_insert_self a s)).mul_right
          (ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))
  have hprod_dvd : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∏ p ∈ s, p ^ multiplicity p N.natAbs) ∣ N.natAbs := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha]
        have ha_prime : a.Prime := hs a (Finset.mem_insert_self a s)
        have hs_prime : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime (a ^ multiplicity a N.natAbs)
            (∏ p ∈ s, p ^ multiplicity p N.natAbs) :=
          hcop_prod s _ fun p hp ↦
            ((Nat.coprime_primes ha_prime (hs_prime p hp)).mpr (fun h ↦ ha (h ▸ hp))).pow _ _
        exact hcop.mul_dvd_of_dvd_of_dvd (pow_multiplicity_dvd a N.natAbs) (ih hs_prime)
  have hle_nat : ∏ p ∈ T, p ^ multiplicity p N.natAbs ≤ N.natAbs :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hna) (hprod_dvd T hT)
  have hprod_pos : (0 : ℝ) < ∏ p ∈ T, ((p : ℝ) ^ multiplicity p N.natAbs) :=
    Finset.prod_pos fun p hp ↦ pow_pos (by exact_mod_cast (hT p hp).pos) _
  have hpadic : ∀ p ∈ T, (padicNorm p (N : ℚ) : ℝ) = ((p : ℝ) ^ multiplicity p N.natAbs)⁻¹ := by
    intro p hp
    have : Fact p.Prime := ⟨hT p hp⟩
    have hq : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN
    rw [padicNorm.eq_zpow_of_ne_zero hq, padicValRat.of_int, padicValInt, zpow_neg, zpow_natCast]
    push_cast; rfl
  rw [Finset.prod_congr rfl hpadic, Finset.prod_inv_distrib, ← div_eq_mul_inv,
    one_le_div hprod_pos]
  have hcast : (∏ p ∈ T, (p : ℝ) ^ multiplicity p N.natAbs) =
      ((∏ p ∈ T, p ^ multiplicity p N.natAbs : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, show |(N : ℝ)| = (N.natAbs : ℝ) by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl]
  exact_mod_cast hle_nat

/-! ### Two-solution archimedean and `p`-adic Padé bounds -/

private lemma abs_aeval_padeQ_le_two_mul {m : ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    |(Polynomial.aeval z (padeQ m) : ℝ)| ≤ 2 * (72 : ℝ) ^ m := by
  have heq : (Polynomial.aeval z (padeQ m) : ℝ) =
      ∑ k ∈ range (m + 1), ((padeQ m).coeff k : ℝ) * z ^ k := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_padeQ_le m))]
    simp [Algebra.smul_def]
  rw [heq]
  have hsum_half : ∑ k ∈ range (m + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
    have h : ∀ n : ℕ, ∑ k ∈ range n, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [h]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) by positivity]
  calc |∑ k ∈ range (m + 1), ((padeQ m).coeff k : ℝ) * z ^ k|
      ≤ ∑ k ∈ range (m + 1), |((padeQ m).coeff k : ℝ)| * |z| ^ k :=
        (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul, abs_pow]
    _ ≤ ∑ k ∈ range (m + 1), (72 : ℝ) ^ m * (1 / 2 : ℝ) ^ k :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul (abs_coeff_padeQ_le m k)
          (by rw [abs_of_nonneg hz0]; exact pow_le_pow_left₀ hz0 hz1 k) (by positivity)
          (by positivity)
    _ = (72 : ℝ) ^ m * ∑ k ∈ range (m + 1), (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
    _ ≤ (72 : ℝ) ^ m * 2 := by gcongr
    _ = 2 * (72 : ℝ) ^ m := by ring

/-- Uniform bound for the integer evaluations `q^m * P_m(x/q)` and `q^m * Q_m(x/q)` when
`0 ≤ x ≤ c` and `0 < q ≤ c`. -/
theorem abs_pow_mul_aeval_pade_le (m : ℕ) {x q c : ℝ} (hx0 : 0 ≤ x) (hq0 : 0 < q)
    (hxc : x ≤ c) (hqc : q ≤ c) :
    |q ^ m * (Polynomial.aeval (x / q) (padeP m) : ℝ)| ≤ (200 : ℝ) ^ m * c ^ m ∧
    |q ^ m * (Polynomial.aeval (x / q) (padeQ m) : ℝ)| ≤ (200 : ℝ) ^ m * c ^ m := by
  have hc0 : 0 ≤ c := le_trans hq0.le hqc
  have hlin : (m + 1 : ℝ) * (72 : ℝ) ^ m ≤ (200 : ℝ) ^ m := by
    have h2 : ∀ k : ℕ, (k + 1 : ℝ) ≤ (25 / 9 : ℝ) ^ k := fun k ↦ by
      induction k with
      | zero => norm_num
      | succ k ih =>
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          calc ((k + 1 : ℕ) : ℝ) + 1 ≤ (25 / 9 : ℝ) * ((k : ℝ) + 1) := by push_cast; linarith
            _ ≤ (25 / 9 : ℝ) * (25 / 9 : ℝ) ^ k := by gcongr
            _ = (25 / 9 : ℝ) ^ (k + 1) := (pow_succ' _ _).symm
    calc (m + 1 : ℝ) * (72 : ℝ) ^ m ≤ (25 / 9 : ℝ) ^ m * (72 : ℝ) ^ m := by gcongr; exact h2 m
      _ = (200 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  have hbound : ∀ (f : Polynomial ℤ), f.natDegree ≤ m →
      (∀ k, |(f.coeff k : ℝ)| ≤ (72 : ℝ) ^ m) →
      |q ^ m * (Polynomial.aeval (x / q) f : ℝ)| ≤ (200 : ℝ) ^ m * c ^ m := fun f hdeg hcoeff ↦ by
    have heq : q ^ m * (Polynomial.aeval (x / q) f : ℝ) =
        ∑ k ∈ range (m + 1), (f.coeff k : ℝ) * x ^ k * q ^ (m - k) := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [Algebra.smul_def, eq_intCast]
      rw [div_pow, show q ^ m = q ^ k * q ^ (m - k) by rw [← pow_add, Nat.add_sub_cancel' hkm]]
      have hqk : q ^ k ≠ 0 := pow_ne_zero k hq0.ne'
      field_simp [hqk]
    rw [heq]
    calc |∑ k ∈ range (m + 1), (f.coeff k : ℝ) * x ^ k * q ^ (m - k)|
        ≤ ∑ k ∈ range (m + 1), |(f.coeff k : ℝ)| * x ^ k * q ^ (m - k) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx0 _),
              abs_of_nonneg (pow_nonneg hq0.le _)]
      _ ≤ ∑ k ∈ range (m + 1), (72 : ℝ) ^ m * c ^ m :=
          Finset.sum_le_sum fun k hk ↦ by
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            calc |(f.coeff k : ℝ)| * x ^ k * q ^ (m - k)
                ≤ (72 : ℝ) ^ m * c ^ k * c ^ (m - k) :=
                  mul_le_mul (mul_le_mul (hcoeff k) (pow_le_pow_left₀ hx0 hxc k)
                    (pow_nonneg hx0 k) (by positivity))
                    (pow_le_pow_left₀ hq0.le hqc _) (pow_nonneg hq0.le _) (by positivity)
              _ = (72 : ℝ) ^ m * c ^ m := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hkm]
      _ = (m + 1 : ℝ) * (72 : ℝ) ^ m * c ^ m := by simp [mul_assoc]
      _ ≤ (200 : ℝ) ^ m * c ^ m := mul_le_mul_of_nonneg_right hlin (pow_nonneg hc0 m)
  exact ⟨hbound (padeP m) (natDegree_padeP_le m) (abs_coeff_padeP_le m),
    hbound (padeQ m) (natDegree_padeQ_le m) (abs_coeff_padeQ_le m)⟩

/-- Two-solution archimedean Padé bound: if `0 ≤ z₁, z₂ ≤ 1 / 2`, `0 < ξ`, and
`ξ ^ 3 = (1 - z₁) / (1 - z₂)`, then
`|P_m(z₁) - ξ * Q_m(z₁)| ≤ 5 * 200^m * max (z₁ ^ (2m + 1)) z₂`. -/
theorem pade_approx_archimedean_two (m : ℕ) {z₁ z₂ ξ : ℝ}
    (hz₁0 : 0 ≤ z₁) (hz₁1 : z₁ ≤ 1 / 2) (hz₂0 : 0 ≤ z₂) (hz₂1 : z₂ ≤ 1 / 2)
    (hξ0 : 0 < ξ) (hξ : ξ ^ 3 = (1 - z₁) / (1 - z₂)) :
    |(Polynomial.aeval z₁ (padeP m) : ℝ) - ξ * (Polynomial.aeval z₁ (padeQ m) : ℝ)| ≤
      5 * (200 : ℝ) ^ m * max (z₁ ^ (2 * m + 1)) z₂ := by
  set α₁ : ℝ := (1 - z₁) ^ ((1 : ℝ) / 3)
  set α₂ : ℝ := (1 - z₂) ^ ((1 : ℝ) / 3)
  have hα₁_nonneg : 0 ≤ α₁ := Real.rpow_nonneg (by linarith) _
  have hα₂_nonneg : 0 ≤ α₂ := Real.rpow_nonneg (by linarith) _
  have hα₁_cube : α₁ ^ 3 = 1 - z₁ := by
    rw [show α₁ ^ 3 = ((1 - z₁) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) from rfl, ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith)]; norm_num
  have hα₂_cube : α₂ ^ 3 = 1 - z₂ := by
    rw [show α₂ ^ 3 = ((1 - z₂) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) from rfl, ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith)]; norm_num
  have hα₁_le : α₁ ≤ 1 := by
    by_contra hgt; push Not at hgt; linarith [one_lt_pow₀ hgt (by decide : 3 ≠ 0)]
  have hα₂_ge : (1 / 2 : ℝ) ≤ α₂ := by
    by_contra hlt; push Not at hlt; linarith [pow_le_pow_left₀ hα₂_nonneg hlt.le 3]
  have hα₂_le : α₂ ≤ 1 := by
    by_contra hgt; push Not at hgt; linarith [one_lt_pow₀ hgt (by decide : 3 ≠ 0)]
  have hξ_eq : ξ = α₁ / α₂ := by
    have hprod : (ξ * α₂) ^ 3 = α₁ ^ 3 := by
      rw [mul_pow, hξ, hα₁_cube, hα₂_cube, div_mul_cancel₀ _ (by linarith)]
    have hdiff : (ξ * α₂ - α₁) * ((ξ * α₂) ^ 2 + (ξ * α₂) * α₁ + α₁ ^ 2) = 0 := by linarith
    have hpos : (0 : ℝ) < (ξ * α₂) ^ 2 + (ξ * α₂) * α₁ + α₁ ^ 2 := by
      have h1 : 0 < ξ * α₂ := mul_pos hξ0 (by linarith)
      nlinarith
    have heq : ξ * α₂ = α₁ := by
      rcases mul_eq_zero.mp hdiff with h | h <;> linarith
    exact eq_div_of_mul_eq (by linarith) heq
  have hα_diff : |α₁ - ξ| ≤ 2 * z₂ := by
    rw [hξ_eq,
      show α₁ - α₁ / α₂ = -(α₁ * (1 - α₂) / α₂) by field_simp [show α₂ ≠ 0 by linarith]; ring,
      abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hα₁_nonneg (by linarith)) (by linarith)),
      div_le_iff₀ (by linarith : 0 < α₂)]
    have hfac : (1 - α₂) * (1 + α₂ + α₂ ^ 2) = z₂ := by linarith
    have h1 : 1 ≤ 1 + α₂ + α₂ ^ 2 := by nlinarith
    have h2 : 1 - α₂ ≤ z₂ := by nlinarith
    have h3 : α₁ * (1 - α₂) ≤ 1 * z₂ := mul_le_mul hα₁_le h2 (by linarith) zero_le_one
    nlinarith
  have h72 : (72 : ℝ) ^ m ≤ (200 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hsplit : (Polynomial.aeval z₁ (padeP m) : ℝ) - ξ * (Polynomial.aeval z₁ (padeQ m) : ℝ) =
      ((Polynomial.aeval z₁ (padeP m) : ℝ) - α₁ * (Polynomial.aeval z₁ (padeQ m) : ℝ)) +
        (α₁ - ξ) * (Polynomial.aeval z₁ (padeQ m) : ℝ) := by ring
  rw [hsplit]
  calc _ ≤ |(Polynomial.aeval z₁ (padeP m) : ℝ) - α₁ * (Polynomial.aeval z₁ (padeQ m) : ℝ)| +
          |α₁ - ξ| * |(Polynomial.aeval z₁ (padeQ m) : ℝ)| :=
        (abs_add_le _ _).trans (by rw [abs_mul])
    _ ≤ (200 : ℝ) ^ m * z₁ ^ (2 * m + 1) + (2 * z₂) * (2 * (72 : ℝ) ^ m) :=
        add_le_add (pade_approx_archimedean m hz₁0 hz₁1)
          (mul_le_mul hα_diff (abs_aeval_padeQ_le_two_mul hz₁0 hz₁1) (abs_nonneg _) (by linarith))
    _ ≤ (200 : ℝ) ^ m * max (z₁ ^ (2 * m + 1)) z₂ +
          4 * (200 : ℝ) ^ m * max (z₁ ^ (2 * m + 1)) z₂ :=
        add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
          (by
            have h1 : (2 * z₂) * (2 * (72 : ℝ) ^ m) = 4 * (72 : ℝ) ^ m * z₂ := by ring
            rw [h1]
            exact mul_le_mul (by linarith) (le_max_right _ _) hz₂0 (by positivity))
    _ = 5 * (200 : ℝ) ^ m * max (z₁ ^ (2 * m + 1)) z₂ := by ring

private lemma padicNorm_pade_approx_two_core {p : ℕ} [Fact p.Prime] (r : ℕ) {z₁ z₂ ξ B C : ℚ}
    (f : ℕ → ℚ) (hf0 : ∀ m, 0 ≤ f m) (hf1 : ∀ m, 1 ≤ f m) (hfmul : ∀ a b, f a * f b ≤ f (a + b))
    (hfc : ∀ k, padicNorm p (ratChoose (1 / 3 : ℚ) k) ≤ f k)
    (hB0 : 0 ≤ B) (hC0 : 0 < C) (hBC1 : 1 ≤ B * C)
    (hz₁1 : padicNorm p z₁ < 1) (hz₂1 : padicNorm p z₂ < 1)
    (hξ : ξ ^ 3 = (1 - z₁) / (1 - z₂))
    (hU : C ≤ padicNorm p ((Polynomial.aeval z₁ (truncThird (2 * r)) : ℚ) ^ 2 +
      (Polynomial.aeval z₁ (truncThird (2 * r)) : ℚ) * ξ + ξ ^ 2))
    (hf_tail : ∀ m, 2 * r + 1 ≤ m → f m * padicNorm p z₁ ^ (m - (2 * r + 1)) ≤ B * C)
    (hf_rem : ∀ k, k ≤ 2 * r → f k ≤ B) :
    padicNorm p ((Polynomial.aeval z₁ (padeP r) : ℚ) - ξ * (Polynomial.aeval z₁ (padeQ r) : ℚ)) ≤
      B * max ((padicNorm p z₁) ^ (2 * r + 1)) (padicNorm p z₂) := by
  set N : ℕ := 2 * r
  let S : Polynomial ℚ := truncThird N
  let Pq : Polynomial ℚ := (padeP r).map (Int.castRingHom ℚ)
  let Qq : Polynomial ℚ := (padeQ r).map (Int.castRingHom ℚ)
  let T : ℚ := Polynomial.aeval z₁ S
  have hz₁0 : 0 ≤ padicNorm p z₁ := padicNorm.nonneg _
  have hSdeg : S.natDegree ≤ N := natDegree_truncThird_le N
  have hQdeg : Qq.natDegree ≤ r := natDegree_map_le.trans (natDegree_padeQ_le r)
  have hM : 0 ≤ max ((padicNorm p z₁) ^ (N + 1)) (padicNorm p z₂) :=
    le_trans (pow_nonneg hz₁0 _) (le_max_left _ _)
  have hBC0 : 0 ≤ B * C * padicNorm p z₁ ^ (N + 1) :=
    mul_nonneg (mul_nonneg hB0 hC0.le) (pow_nonneg hz₁0 _)
  have hBpow : 0 ≤ B * padicNorm p z₁ ^ (N + 1) := mul_nonneg hB0 (pow_nonneg hz₁0 _)
  have hT_cube : padicNorm p (T ^ 3 - (1 - z₁)) ≤ B * C * padicNorm p z₁ ^ (N + 1) := by
    let G : Polynomial ℚ := S ^ 3 - (1 - Polynomial.X)
    have h1 := padicNorm_aeval_rat_le (p := p) (f := G) (z := z₁) (D := 3 * N + 1)
      (B := B * C * padicNorm p z₁ ^ (N + 1)) hBC0
      ((natDegree_sub_le _ _).trans <| max_le (natDegree_pow_le.trans (by omega))
        ((natDegree_sub_le _ _).trans (by simp))) fun m _ ↦ ?_
    · simpa [G, T] using h1
    · by_cases hm : m ≤ N
      · rw [coeff_truncThird_pow_three_sub_eq_zero N m hm, padicNorm.zero, zero_mul]; exact hBC0
      · have hc : padicNorm p (G.coeff m) ≤ f m := by
          by_cases hm1 : m = 1
          · have hS1 : S = 1 := by
              ext k; rw [coeff_truncThird, Polynomial.coeff_one, show N = 0 by omega]
              cases k <;> simp
            rw [hm1, show G.coeff 1 = 1 by simp [G, hS1], padicNorm.one]; exact hf1 1
          · rw [show G.coeff m = (S ^ 3).coeff m by
              simp [G, Polynomial.coeff_one, Polynomial.coeff_X, show m ≠ 0 by omega, Ne.symm hm1]]
            exact padicNorm_coeff_truncThird_pow_le f hf0 (hf1 0) hfmul hfc N 3 m
        calc padicNorm p (G.coeff m) * padicNorm p z₁ ^ m
            ≤ f m * (padicNorm p z₁ ^ (N + 1) * padicNorm p z₁ ^ (m - (N + 1))) := by
              rw [← pow_add, show (N + 1) + (m - (N + 1)) = m by omega]
              exact mul_le_mul_of_nonneg_right hc (pow_nonneg hz₁0 _)
          _ = (f m * padicNorm p z₁ ^ (m - (N + 1))) * padicNorm p z₁ ^ (N + 1) := by ring
          _ ≤ (B * C) * padicNorm p z₁ ^ (N + 1) :=
              mul_le_mul_of_nonneg_right (hf_tail m (by omega)) (pow_nonneg hz₁0 _)
  have h1z₂_ne : (1 - z₂ : ℚ) ≠ 0 := by
    intro h0; have := padicNorm_one_sub_eq_one hz₂1
    rw [h0, padicNorm.zero] at this; norm_num at this
  have hT_xi3 : padicNorm p (T ^ 3 - ξ ^ 3) ≤
      B * C * max ((padicNorm p z₁) ^ (N + 1)) (padicNorm p z₂) := by
    have hsplit : T ^ 3 - ξ ^ 3 = (T ^ 3 - (1 - z₁)) - ((1 - z₁) / (1 - z₂)) * z₂ := by
      rw [hξ]; field_simp [h1z₂_ne]; ring
    rw [hsplit]
    refine padicNorm.sub.trans (max_le ?_ ?_)
    · exact hT_cube.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hB0 hC0.le))
    · rw [padicNorm.mul, padicNorm.div, padicNorm_one_sub_eq_one hz₁1,
        padicNorm_one_sub_eq_one hz₂1, div_one, one_mul]
      calc padicNorm p z₂ = 1 * padicNorm p z₂ := (one_mul _).symm
        _ ≤ (B * C) * max ((padicNorm p z₁) ^ (N + 1)) (padicNorm p z₂) :=
            mul_le_mul hBC1 (le_max_right _ _) (padicNorm.nonneg _) (mul_nonneg hB0 hC0.le)
  have hT_xi : padicNorm p (T - ξ) ≤ B * max ((padicNorm p z₁) ^ (N + 1)) (padicNorm p z₂) := by
    refine le_of_mul_le_mul_right ?_ hC0
    calc padicNorm p (T - ξ) * C
        ≤ padicNorm p (T - ξ) * padicNorm p (T ^ 2 + T * ξ + ξ ^ 2) :=
          mul_le_mul_of_nonneg_left hU (padicNorm.nonneg _)
      _ = padicNorm p (T ^ 3 - ξ ^ 3) := by rw [← padicNorm.mul]; congr 1; ring
      _ ≤ B * max ((padicNorm p z₁) ^ (N + 1)) (padicNorm p z₂) * C := by linarith
  have hrem : padicNorm p (Polynomial.aeval z₁ Pq - T * Polynomial.aeval z₁ Qq) ≤
      B * padicNorm p z₁ ^ (N + 1) := by
    let R : Polynomial ℚ := Pq - S * Qq
    have h1 := padicNorm_aeval_rat_le (p := p) (f := R) (z := z₁) (D := 3 * r)
      (B := B * padicNorm p z₁ ^ (N + 1)) hBpow ((natDegree_sub_le _ _).trans <| max_le
        ((natDegree_map_le.trans (natDegree_padeP_le r)).trans (by omega))
        (natDegree_mul_le.trans (by omega))) fun m _ ↦ ?_
    · simpa [R, T] using h1
    · by_cases hm : m ≤ N
      · rw [coeff_pade_sub_truncThird_mul_eq_zero r N m le_rfl hm, padicNorm.zero, zero_mul]
        exact hBpow
      · have hP0 : Pq.coeff m = 0 := by
          rw [Polynomial.coeff_map,
            Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_padeP_le r).trans_lt (by omega)),
            map_zero]
        have hcR : padicNorm p (R.coeff m) ≤ B := by
          rw [show R.coeff m = -(S * Qq).coeff m by simp [R, hP0], padicNorm.neg,
            Polynomial.coeff_mul]
          refine padicNorm.sum_le' (fun q _ ↦ ?_) hB0
          rw [padicNorm.mul]
          exact (mul_le_mul
            (padicNorm_coeff_truncThird_le hB0 fun hq1 ↦ (hfc q.1).trans (hf_rem q.1 hq1))
            (by simp only [Qq, Polynomial.coeff_map, eq_intCast]; exact padicNorm.of_int _)
            (padicNorm.nonneg _) hB0).trans_eq (mul_one B)
        exact mul_le_mul hcR (pow_le_pow_of_le_one hz₁0 hz₁1.le (by omega)) (pow_nonneg hz₁0 _) hB0
  rw [← aeval_map_intCast (padeP r) z₁, ← aeval_map_intCast (padeQ r) z₁,
    show Polynomial.aeval z₁ Pq - ξ * Polynomial.aeval z₁ Qq =
      (Polynomial.aeval z₁ Pq - T * Polynomial.aeval z₁ Qq) + (T - ξ) * Polynomial.aeval z₁ Qq by
      ring]
  refine padicNorm.nonarchimedean.trans (max_le ?_ ?_)
  · exact hrem.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hB0)
  · rw [padicNorm.mul, aeval_map_intCast (padeQ r) z₁]
    exact (mul_le_mul hT_xi (padicNorm_aeval_int_le_one (padeQ r) hz₁1.le) (padicNorm.nonneg _)
      (mul_nonneg hB0 hM)).trans_eq (mul_one _)

/-- Two-solution non-archimedean Padé bound for primes `p ≠ 3`: if `|z₁|_p < 1`, `|z₂|_p < 1`,
`ξ ^ 3 = (1 - z₁) / (1 - z₂)`, and `|ξ - 1|_p < 1`, then
`|P_r(z₁) - ξ * Q_r(z₁)|_p ≤ max (|z₁|_p ^ (2r + 1)) |z₂|_p`. -/
theorem pade_approx_padic_two_of_ne_three {p : ℕ} [Fact p.Prime] (hp : p ≠ 3) (r : ℕ)
    {z₁ z₂ ξ : ℚ} (hz₁ : padicNorm p z₁ < 1) (hz₂ : padicNorm p z₂ < 1)
    (hξ : ξ ^ 3 = (1 - z₁) / (1 - z₂)) (hξ1 : padicNorm p (ξ - 1) < 1) :
    padicNorm p ((Polynomial.aeval z₁ (padeP r) : ℚ) - ξ * (Polynomial.aeval z₁ (padeQ r) : ℚ)) ≤
      max ((padicNorm p z₁) ^ (2 * r + 1)) (padicNorm p z₂) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let S : Polynomial ℚ := truncThird (2 * r)
  let T : ℚ := Polynomial.aeval z₁ S
  have hz₁0 : 0 ≤ padicNorm p z₁ := padicNorm.nonneg _
  have hξ_eq1 : padicNorm p ξ = 1 := padicNorm_eq_one_of_sub_one_lt hξ1
  have hT_sub : padicNorm p (T - 1) < 1 := by
    have hle := padicNorm_aeval_rat_le (p := p) (f := S - 1) (z := z₁) (D := 2 * r)
      (B := padicNorm p z₁) hz₁0 ((natDegree_sub_le _ _).trans (max_le (natDegree_truncThird_le _)
        (by simp))) fun m _ ↦ ?_
    · rw [map_sub, map_one] at hle; exact hle.trans_lt hz₁
    · cases m with
      | zero =>
          rw [show (S - 1).coeff 0 = 0 by simp [S, coeff_truncThird], padicNorm.zero, zero_mul]
          exact hz₁0
      | succ m =>
          have hc : padicNorm p ((S - 1).coeff (m + 1)) ≤ 1 := by
            rw [coeff_sub, coeff_one]; simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
            exact padicNorm_coeff_truncThird_le zero_le_one fun _ ↦
              padicNorm_ratChoose_third_le_one hp _
          exact (mul_le_mul hc (by simpa using pow_le_pow_of_le_one hz₁0 hz₁.le (Nat.succ_pos m))
            (pow_nonneg hz₁0 _) zero_le_one).trans_eq (one_mul _)
  have hT_eq1 : padicNorm p T = 1 := padicNorm_eq_one_of_sub_one_lt hT_sub
  have hU : 1 ≤ padicNorm p (T ^ 2 + T * ξ + ξ ^ 2) := by
    have h3 : padicNorm p (3 : ℚ) = 1 := by
      simpa using padicNorm.padicNorm_of_prime_of_ne (p := p) (q := 3) hp
    have hT1 : padicNorm p (T + 1) ≤ 1 :=
      padicNorm.nonarchimedean.trans (max_le hT_eq1.le (by rw [padicNorm.one]))
    have hξ1' : padicNorm p (ξ + 1) ≤ 1 :=
      padicNorm.nonarchimedean.trans (max_le hξ_eq1.le (by rw [padicNorm.one]))
    have hdiff : padicNorm p (T ^ 2 + T * ξ + ξ ^ 2 - 3) < 1 := by
      rw [show T ^ 2 + T * ξ + ξ ^ 2 - 3 =
        (T - 1) * (T + 1) + ((T - 1) * ξ + (ξ - 1)) + (ξ - 1) * (ξ + 1) by ring]
      refine padicNorm.nonarchimedean.trans_lt (max_lt (padicNorm.nonarchimedean.trans_lt
        (max_lt ?_ (padicNorm.nonarchimedean.trans_lt (max_lt ?_ hξ1)))) ?_)
      · rw [padicNorm.mul]
        exact (mul_le_mul_of_nonneg_left hT1 (padicNorm.nonneg _)).trans_lt (by linarith)
      · rw [padicNorm.mul, hξ_eq1, mul_one]; exact hT_sub
      · rw [padicNorm.mul]
        exact (mul_le_mul_of_nonneg_left hξ1' (padicNorm.nonneg _)).trans_lt (by linarith)
    rw [show T ^ 2 + T * ξ + ξ ^ 2 = (T ^ 2 + T * ξ + ξ ^ 2 - 3) + 3 by ring,
      padicNorm.add_eq_max_of_ne (by linarith), h3, max_eq_right hdiff.le]
  simpa using padicNorm_pade_approx_two_core (p := p) r (B := 1) (C := 1) (f := fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (fun _ _ ↦ by norm_num)
    (padicNorm_ratChoose_third_le_one hp) zero_le_one zero_lt_one (by norm_num) hz₁ hz₂ hξ hU
    (fun m _ ↦ by simpa using pow_le_one₀ hz₁0 hz₁.le) (fun _ _ ↦ le_rfl)

/-- Two-solution `3`-adic Padé bound: if `|z₁|_3 ≤ 1 / 9`, `|z₂|_3 < 1`,
`ξ ^ 3 = (1 - z₁) / (1 - z₂)`, and `|ξ - 1|_3 < 1`, then
`|P_r(z₁) - ξ * Q_r(z₁)|_3 ≤ 3 ^ (3r + 2) * max (|z₁|_3 ^ (2r + 1)) |z₂|_3`. -/
theorem pade_approx_padic_two_three (r : ℕ) {z₁ z₂ ξ : ℚ}
    (hz₁ : padicNorm 3 z₁ ≤ 1 / 9) (hz₂ : padicNorm 3 z₂ < 1)
    (hξ : ξ ^ 3 = (1 - z₁) / (1 - z₂)) (hξ1 : padicNorm 3 (ξ - 1) < 1) :
    padicNorm 3 ((Polynomial.aeval z₁ (padeP r) : ℚ) - ξ * (Polynomial.aeval z₁ (padeQ r) : ℚ)) ≤
      (3 : ℚ) ^ (3 * r + 2) * max ((padicNorm 3 z₁) ^ (2 * r + 1)) (padicNorm 3 z₂) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let S : Polynomial ℚ := truncThird (2 * r)
  let T : ℚ := Polynomial.aeval z₁ S
  have hz₁0 : 0 ≤ padicNorm 3 z₁ := padicNorm.nonneg _
  have h3 : padicNorm 3 (3 : ℚ) = 1 / 3 := by
    simpa [one_div] using padicNorm.padicNorm_p_of_prime (p := 3)
  have hξ1_le : padicNorm 3 (ξ - 1) ≤ 1 / 3 := by
    simpa [one_div] using padicNorm_le_inv_of_lt_one (p := 3) hξ1
  have hT_sub : padicNorm 3 (T - 1) ≤ 1 / 3 := by
    have hle := padicNorm_aeval_rat_le (p := 3) (f := S - 1) (z := z₁) (D := 2 * r) (B := 1 / 3)
      (by norm_num) ((natDegree_sub_le _ _).trans (max_le (natDegree_truncThird_le _) (by simp)))
      fun m _ ↦ ?_
    · rw [map_sub, map_one] at hle; exact hle
    · cases m with
      | zero =>
          rw [show (S - 1).coeff 0 = 0 by simp [S, coeff_truncThird], padicNorm.zero, zero_mul]
          norm_num
      | succ m =>
          have hc : padicNorm 3 ((S - 1).coeff (m + 1)) ≤ (3 : ℚ) ^ (2 * m + 1) := by
            rw [coeff_sub, coeff_one]; simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
            exact padicNorm_coeff_truncThird_le (by positivity) fun _ ↦
              (padicNorm_three_ratChoose_third_le (m + 1)).trans
                (pow_le_pow_right₀ (by norm_num) (by omega))
          calc padicNorm 3 ((S - 1).coeff (m + 1)) * padicNorm 3 z₁ ^ (m + 1)
              ≤ (3 : ℚ) ^ (2 * m + 1) * (1 / 9 : ℚ) ^ (m + 1) :=
                mul_le_mul hc (pow_le_pow_left₀ hz₁0 hz₁ _) (pow_nonneg hz₁0 _) (by positivity)
            _ = 1 / 3 := by
                rw [show (1 / 9 : ℚ) = ((3 : ℚ) ^ 2)⁻¹ by norm_num, inv_pow, ← pow_mul,
                  show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]; field_simp; ring
  have hU : 1 / 3 ≤ padicNorm 3 (T ^ 2 + T * ξ + ξ ^ 2) := by
    have hsq : padicNorm 3 ((T - ξ) ^ 2) ≤ 1 / 9 := by
      have hdiff : padicNorm 3 (T - ξ) ≤ 1 / 3 := by
        rw [show T - ξ = (T - 1) - (ξ - 1) by ring]
        exact padicNorm.sub.trans (max_le hT_sub hξ1_le)
      rw [padicNorm_pow]
      exact (pow_le_pow_left₀ (padicNorm.nonneg _) hdiff 2).trans_eq (by norm_num)
    have h3Tξ : padicNorm 3 (3 * T * ξ) = 1 / 3 := by
      rw [padicNorm.mul, padicNorm.mul, h3,
        padicNorm_eq_one_of_sub_one_lt (by linarith : padicNorm 3 (T - 1) < 1),
        padicNorm_eq_one_of_sub_one_lt hξ1]; ring
    rw [show T ^ 2 + T * ξ + ξ ^ 2 = (T - ξ) ^ 2 + 3 * T * ξ by ring,
      padicNorm.add_eq_max_of_ne (by linarith), h3Tξ, max_eq_right (by linarith)]
  have hBC1 : (1 : ℚ) ≤ (3 : ℚ) ^ (3 * r + 2) * (1 / 3) := by
    rw [show 3 * r + 2 = (3 * r + 1) + 1 by omega, pow_succ]
    have h1 : (1 : ℚ) ≤ (3 : ℚ) ^ (3 * r + 1) := one_le_pow₀ (by norm_num)
    linarith
  refine padicNorm_pade_approx_two_core (p := 3) r (B := (3 : ℚ) ^ (3 * r + 2)) (C := 1 / 3)
    (f := fun m ↦ (3 : ℚ) ^ (3 * m / 2)) (fun _ ↦ by positivity)
    (fun _ ↦ one_le_pow₀ (by norm_num))
    (fun a b ↦ by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega))
    padicNorm_three_ratChoose_third_le (by positivity) (by norm_num) hBC1 (by linarith) hz₂ hξ hU
    (fun m hm ↦ ?_) (fun k hk ↦ pow_le_pow_right₀ (by norm_num) (by omega))
  set t : ℕ := m - (2 * r + 1)
  calc (3 : ℚ) ^ (3 * m / 2) * padicNorm 3 z₁ ^ t
      ≤ (3 : ℚ) ^ (3 * r + 1 + 2 * t) * (1 / 9 : ℚ) ^ t :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
          (pow_le_pow_left₀ hz₁0 hz₁ t) (pow_nonneg hz₁0 _) (by positivity)
    _ = (3 : ℚ) ^ (3 * r + 2) * (1 / 3 : ℚ) := by
        rw [pow_add, show (1 / 9 : ℚ) = ((3 : ℚ) ^ 2)⁻¹ by norm_num, inv_pow, ← pow_mul,
          show 3 * r + 2 = (3 * r + 1) + 1 by omega, pow_succ]
        have hne : (3 : ℚ) ^ (2 * t) ≠ 0 := by positivity
        field_simp [hne]; ring

/-! ### Gap principle and Padé no-huge-gap theorem inside a simplex cell -/

private lemma padicNorm_one_sub_xi_le {p : ℕ} [Fact p.Prime] {z₁ z₂ ξ : ℚ}
    (hz₁ : padicNorm p z₁ < 1) (hz₂ : padicNorm p z₂ < 1)
    (hξ : ξ ^ 3 = (1 - z₁) / (1 - z₂)) (hξ1 : padicNorm p (ξ - 1) < 1) :
    padicNorm p (1 - ξ) ≤
      (if p = 3 then (3 : ℚ) else 1) * max (padicNorm p z₁) (padicNorm p z₂) := by
  have h1z₂_ne : (1 - z₂ : ℚ) ≠ 0 := by
    intro h0; have := padicNorm_one_sub_eq_one hz₂
    rw [h0, padicNorm.zero] at this; norm_num at this
  have hnum : padicNorm p (1 - ξ ^ 3) ≤ max (padicNorm p z₁) (padicNorm p z₂) := by
    rw [hξ, show 1 - (1 - z₁) / (1 - z₂) = (z₁ - z₂) / (1 - z₂) by field_simp [h1z₂_ne]; ring,
      padicNorm.div, padicNorm_one_sub_eq_one hz₂, div_one]
    exact padicNorm.sub
  have hξ_eq1 : padicNorm p ξ = 1 := padicNorm_eq_one_of_sub_one_lt hξ1
  by_cases hp3 : p = 3
  · subst hp3
    simp only [↓reduceIte]
    have h3 : padicNorm 3 (3 : ℚ) = 1 / 3 := by
      simpa [one_div] using padicNorm.padicNorm_p_of_prime (p := 3)
    have hξ1_le : padicNorm 3 (ξ - 1) ≤ 1 / 3 := by
      simpa [one_div] using padicNorm_le_inv_of_lt_one (p := 3) hξ1
    have hU : 1 / 3 ≤ padicNorm 3 (1 + ξ + ξ ^ 2) := by
      have hsq : padicNorm 3 ((ξ - 1) ^ 2) ≤ 1 / 9 := by
        rw [padicNorm_pow]
        exact (pow_le_pow_left₀ (padicNorm.nonneg _) hξ1_le 2).trans_eq (by norm_num)
      have h3ξ : padicNorm 3 (3 * ξ) = 1 / 3 := by
        rw [padicNorm.mul, h3, hξ_eq1, mul_one]
      rw [show 1 + ξ + ξ ^ 2 = (ξ - 1) ^ 2 + 3 * ξ by ring,
        padicNorm.add_eq_max_of_ne (by linarith), h3ξ, max_eq_right (by linarith)]
    have hmul : padicNorm 3 (1 - ξ) * (1 / 3) ≤ max (padicNorm 3 z₁) (padicNorm 3 z₂) := by
      calc padicNorm 3 (1 - ξ) * (1 / 3)
          ≤ padicNorm 3 (1 - ξ) * padicNorm 3 (1 + ξ + ξ ^ 2) :=
            mul_le_mul_of_nonneg_left hU (padicNorm.nonneg _)
        _ = padicNorm 3 (1 - ξ ^ 3) := by rw [← padicNorm.mul]; congr 1; ring
        _ ≤ max (padicNorm 3 z₁) (padicNorm 3 z₂) := hnum
    linarith
  · simp only [hp3, ↓reduceIte, one_mul]
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have h3 : padicNorm p (3 : ℚ) = 1 := by
      simpa using padicNorm.padicNorm_of_prime_of_ne (p := p) (q := 3) hp3
    have hU : 1 ≤ padicNorm p (1 + ξ + ξ ^ 2) := by
      have hdiff : padicNorm p (1 + ξ + ξ ^ 2 - 3) < 1 := by
        rw [show 1 + ξ + ξ ^ 2 - 3 = (ξ - 1) * (ξ + 2) by ring, padicNorm.mul]
        have h2 : padicNorm p (ξ + 2) ≤ 1 := by
          rw [show ξ + 2 = ξ + (2 : ℤ) by norm_num]
          exact padicNorm.nonarchimedean.trans (max_le hξ_eq1.le (padicNorm.of_int 2))
        exact (mul_le_mul_of_nonneg_left h2 (padicNorm.nonneg _)).trans_lt (by linarith)
      rw [show 1 + ξ + ξ ^ 2 = (1 + ξ + ξ ^ 2 - 3) + 3 by ring,
        padicNorm.add_eq_max_of_ne (by linarith), h3, max_eq_right hdiff.le]
    calc padicNorm p (1 - ξ)
        ≤ padicNorm p (1 - ξ) * padicNorm p (1 + ξ + ξ ^ 2) :=
          (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left hU (padicNorm.nonneg _))
      _ = padicNorm p (1 - ξ ^ 3) := by rw [← padicNorm.mul]; congr 1; ring
      _ ≤ max (padicNorm p z₁) (padicNorm p z₂) := hnum

private lemma prod_rpow_eq {T : Finset ℕ} {x : ℝ} (hx : 0 < x) (w : ℕ → ℝ) :
    ∏ p ∈ T, x ^ (w p) = x ^ (∑ p ∈ T, w p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← Real.rpow_add hx]

private lemma prod_rpow_neg_eq {T : Finset ℕ} {x : ℝ} (hx : 0 < x) (w : ℕ → ℝ) :
    ∏ p ∈ T, x ^ (-w p) = x ^ (-(∑ p ∈ T, w p)) := by
  simpa [Finset.sum_neg_distrib] using prod_rpow_eq hx (fun p ↦ -w p)

private lemma prod_ite_eq_three {T : Finset ℕ} (A : ℝ) :
    ∏ p ∈ T, (if p = 3 then A else (1 : ℝ)) = if 3 ∈ T then A else 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih]
      by_cases ha3 : a = 3
      · subst ha3; simp [ha]
      · simp [ha3, Ne.symm ha3]

private lemma abs_one_sub_xi_le_two_max {z₁ z₂ ξ : ℝ} (hz₁0 : 0 ≤ z₁) (hz₁1 : z₁ ≤ 1 / 2)
    (hz₂0 : 0 ≤ z₂) (hz₂1 : z₂ ≤ 1 / 2) (hξ0 : 0 < ξ) (hξ : ξ ^ 3 = (1 - z₁) / (1 - z₂)) :
    |1 - ξ| ≤ 2 * max z₁ z₂ := by
  have hξ_ge : (1 / 2 : ℝ) ≤ ξ := by
    by_contra hlt; push Not at hlt
    have hcube : ξ ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hξ0.le hlt.le 3
    have hlow : (1 / 2 : ℝ) ≤ (1 - z₁) / (1 - z₂) := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  have hfac : |1 - ξ| * (1 + ξ + ξ ^ 2) = |1 - ξ ^ 3| := by
    rw [← abs_of_pos (by nlinarith : (0 : ℝ) < 1 + ξ + ξ ^ 2), ← abs_mul]; congr 1; ring
  have hlow_f : (1 : ℝ) ≤ 1 + ξ + ξ ^ 2 := by nlinarith
  have hnum : |1 - ξ ^ 3| ≤ 2 * max z₁ z₂ := by
    have h1z₂ : (0 : ℝ) < 1 - z₂ := by linarith
    rw [hξ, show 1 - (1 - z₁) / (1 - z₂) = (z₁ - z₂) / (1 - z₂) by
        field_simp [h1z₂.ne']; ring, abs_div, abs_of_pos h1z₂, div_le_iff₀ h1z₂]
    have habs : |z₁ - z₂| ≤ max z₁ z₂ := by
      rw [abs_le]; constructor <;> linarith [le_max_left z₁ z₂, le_max_right z₁ z₂]
    have hmax0 : 0 ≤ max z₁ z₂ := le_trans hz₁0 (le_max_left _ _)
    have hhalf : (1 / 2 : ℝ) ≤ 1 - z₂ := by linarith
    nlinarith
  calc |1 - ξ| = |1 - ξ| * 1 := (mul_one _).symm
    _ ≤ |1 - ξ| * (1 + ξ + ξ ^ 2) := mul_le_mul_of_nonneg_left hlow_f (abs_nonneg _)
    _ = |1 - ξ ^ 3| := hfac
    _ ≤ 2 * max z₁ z₂ := hnum

private lemma mul_cube_bound {a b c₁ c₂ : ℕ} (ha : (a : ℝ) ^ 3 ≤ (c₁ : ℝ))
    (hb : (b : ℝ) ^ 3 ≤ (c₂ : ℝ)) :
    (a : ℝ) * (b : ℝ) ≤ (c₁ : ℝ) ^ ((1 : ℝ) / 3) * (c₂ : ℝ) ^ ((1 : ℝ) / 3) :=
  mul_le_mul (le_rpow_one_third (Nat.cast_nonneg _) ha)
    (le_rpow_one_third (Nat.cast_nonneg _) hb) (Nat.cast_nonneg _) (by positivity)

private lemma aeval_rat_cast_real (f : Polynomial ℤ) (z : ℚ) :
    ((Polynomial.aeval z f : ℚ) : ℝ) = (Polynomial.aeval (z : ℝ) f : ℝ) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Algebra.smul_def]

/-- Gap principle inside a simplex cell: for two distinct solutions sharing the same coset,
mod-`p` cube-root branch, and simplex weights summing to `8 / 9`, we have
`c₁ ^ 5 ≤ 6 ^ 9 * c₂ ^ 3`. -/
theorem gap_principle_of_cell {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    {useInf : Bool} {wInf : ℝ} {wFin : ℕ → ℝ}
    (hwInf : 0 ≤ wInf) (hwFin : ∀ p ∈ T, 0 ≤ wFin p)
    (hwSum : (if useInf then wInf else 0) + ∑ p ∈ T, wFin p = 8 / 9)
    {K : ℝ} (hK_ge : 1 ≤ K)
    {c₁ c₂ v₁ w₁ v₂ w₂ : ℕ}
    (hc₁ : 100000 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hv₁ : 0 < v₁) (hw₁ : 0 < w₁) (hv₂ : 0 < v₂) (hw₂ : 0 < w₂)
    (hv₁c : (v₁ : ℝ) ^ 3 ≤ (c₁ : ℝ)) (hw₁c : (w₁ : ℝ) ^ 3 ≤ (c₁ : ℝ))
    (hv₂c : (v₂ : ℝ) ^ 3 ≤ (c₂ : ℝ)) (hw₂c : (w₂ : ℝ) ^ 3 ≤ (c₂ : ℝ))
    (hΛ_ne : (v₂ : ℤ) * (w₁ : ℤ) - (w₂ : ℤ) * (v₁ : ℤ) ≠ 0)
    {z₁ z₂ : ℚ}
    (hξ : ((v₁ : ℚ) * (w₂ : ℚ) / ((w₁ : ℚ) * (v₂ : ℚ))) ^ 3 = (1 - z₁) / (1 - z₂))
    (harch : useInf = true → 0 ≤ (z₁ : ℝ) ∧ (z₁ : ℝ) ≤ 1 / 2 ∧
      0 ≤ (z₂ : ℝ) ∧ (z₂ : ℝ) ≤ 1 / 2 ∧
      (z₁ : ℝ) ≤ ((c₁ : ℝ) / K) ^ (-wInf) ∧ (z₂ : ℝ) ≤ ((c₂ : ℝ) / K) ^ (-wInf))
    (hp_lt : ∀ p ∈ T, padicNorm p z₁ < 1 ∧ padicNorm p z₂ < 1)
    (hp_br : ∀ p ∈ T, padicNorm p ((v₁ : ℚ) * (w₂ : ℚ) / ((w₁ : ℚ) * (v₂ : ℚ)) - 1) < 1)
    (hp_vw : ∀ p ∈ T, padicNorm p (v₂ : ℚ) = 1 ∧ padicNorm p (w₁ : ℚ) = 1)
    (hp_w : ∀ p ∈ T, (padicNorm p z₁ : ℝ) ≤ ((c₁ : ℝ) / K) ^ (-wFin p) ∧
      (padicNorm p z₂ : ℝ) ≤ ((c₂ : ℝ) / K) ^ (-wFin p))
    (hK_cap : (if useInf then (2 : ℝ) else 1) * (if 3 ∈ T then (3 : ℝ) else 1) * K ≤ 6) :
    c₁ ^ 5 ≤ 6 ^ 9 * c₂ ^ 3 := by
  set Λ : ℤ := (v₂ : ℤ) * (w₁ : ℤ) - (w₂ : ℤ) * (v₁ : ℤ)
  set ξ : ℚ := (v₁ : ℚ) * (w₂ : ℚ) / ((w₁ : ℚ) * (v₂ : ℚ))
  have hK_pos : (0 : ℝ) < K := by linarith
  have hc₁_pos : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast (by omega : 0 < c₁)
  have hc₂_pos : (0 : ℝ) < (c₂ : ℝ) := by exact_mod_cast (by omega : 0 < c₂)
  have hc₁₂_r : (c₁ : ℝ) ≤ (c₂ : ℝ) := by exact_mod_cast hc₁₂
  have hc₁K_pos : (0 : ℝ) < (c₁ : ℝ) / K := div_pos hc₁_pos hK_pos
  have hvw_le : (v₂ : ℝ) * (w₁ : ℝ) ≤ (c₁ : ℝ) ^ ((1 : ℝ) / 3) * (c₂ : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [mul_comm (v₂ : ℝ)]; exact mul_cube_bound hw₁c hv₂c
  have hwv_le : (w₂ : ℝ) * (v₁ : ℝ) ≤ (c₁ : ℝ) ^ ((1 : ℝ) / 3) * (c₂ : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [mul_comm (w₂ : ℝ)]; exact mul_cube_bound hv₁c hw₂c
  have hΛ_inf : |(Λ : ℝ)| ≤
      (if useInf then (2 : ℝ) else 1) * (c₁ : ℝ) ^ ((1 : ℝ) / 3) * (c₂ : ℝ) ^ ((1 : ℝ) / 3) *
        ((c₁ : ℝ) / K) ^ (-(if useInf then wInf else 0)) := by
    cases hInf : useInf with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_zero, Real.rpow_zero, mul_one]
        have hΛr : (Λ : ℝ) = (v₂ : ℝ) * (w₁ : ℝ) - (w₂ : ℝ) * (v₁ : ℝ) := by simp [Λ]
        rw [hΛr, abs_le]
        constructor <;> nlinarith [show (0 : ℝ) ≤ (v₂ : ℝ) * (w₁ : ℝ) by positivity,
          show (0 : ℝ) ≤ (w₂ : ℝ) * (v₁ : ℝ) by positivity]
    | true =>
        simp only [↓reduceIte]
        obtain ⟨hz₁0, hz₁1, hz₂0, hz₂1, hz₁w, hz₂w⟩ := harch hInf
        have hξ_pos : (0 : ℝ) < (ξ : ℝ) := by simp only [ξ]; push_cast; positivity
        have hξ_cube : (ξ : ℝ) ^ 3 = (1 - (z₁ : ℝ)) / (1 - (z₂ : ℝ)) := by exact_mod_cast hξ
        have hΛ_eq : (Λ : ℝ) = (v₂ : ℝ) * (w₁ : ℝ) * (1 - (ξ : ℝ)) := by
          have hw₁ne : (w₁ : ℝ) ≠ 0 := by positivity
          have hv₂ne : (v₂ : ℝ) ≠ 0 := by positivity
          simp only [Λ, ξ]; push_cast; field_simp [hw₁ne, hv₂ne]
        have h1_sub : |1 - (ξ : ℝ)| ≤ 2 * max (z₁ : ℝ) (z₂ : ℝ) :=
          abs_one_sub_xi_le_two_max hz₁0 hz₁1 hz₂0 hz₂1 hξ_pos hξ_cube
        have hmax_le : max (z₁ : ℝ) (z₂ : ℝ) ≤ ((c₁ : ℝ) / K) ^ (-wInf) := by
          refine max_le hz₁w (hz₂w.trans ?_)
          exact Real.rpow_le_rpow_of_nonpos hc₁K_pos (div_le_div_of_nonneg_right hc₁₂_r hK_pos.le)
            (by linarith)
        rw [hΛ_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (v₂ : ℝ) * (w₁ : ℝ))]
        calc (v₂ : ℝ) * (w₁ : ℝ) * |1 - (ξ : ℝ)|
            ≤ ((c₁ : ℝ) ^ ((1 : ℝ) / 3) * (c₂ : ℝ) ^ ((1 : ℝ) / 3)) *
                (2 * ((c₁ : ℝ) / K) ^ (-wInf)) :=
              mul_le_mul hvw_le (h1_sub.trans (by linarith)) (abs_nonneg _) (by positivity)
          _ = 2 * (c₁ : ℝ) ^ ((1 : ℝ) / 3) * (c₂ : ℝ) ^ ((1 : ℝ) / 3) *
                ((c₁ : ℝ) / K) ^ (-wInf) := by ring
  have hΛ_padic : ∏ p ∈ T, (padicNorm p (Λ : ℚ) : ℝ) ≤
      (if 3 ∈ T then (3 : ℝ) else 1) * ((c₁ : ℝ) / K) ^ (-(∑ p ∈ T, wFin p)) := by
    have hterm : ∀ p ∈ T, (padicNorm p (Λ : ℚ) : ℝ) ≤
        (if p = 3 then (3 : ℝ) else 1) * ((c₁ : ℝ) / K) ^ (-wFin p) := by
      intro p hp
      have : Fact p.Prime := ⟨hT p hp⟩
      have hΛq : (Λ : ℚ) = (v₂ : ℚ) * (w₁ : ℚ) * (1 - ξ) := by
        have hw₁ne : (w₁ : ℚ) ≠ 0 := by positivity
        have hv₂ne : (v₂ : ℚ) ≠ 0 := by positivity
        simp only [Λ, ξ]; push_cast; field_simp [hw₁ne, hv₂ne]
      rw [hΛq, padicNorm.mul, padicNorm.mul, (hp_vw p hp).1, (hp_vw p hp).2, one_mul, one_mul]
      have h1 := padicNorm_one_sub_xi_le (p := p) (hp_lt p hp).1 (hp_lt p hp).2 hξ (hp_br p hp)
      have h1r : (padicNorm p (1 - ξ) : ℝ) ≤
          (if p = 3 then (3 : ℝ) else 1) * max (padicNorm p z₁ : ℝ) (padicNorm p z₂ : ℝ) := by
        have hcast : ((padicNorm p (1 - ξ) : ℚ) : ℝ) ≤
            (((if p = 3 then (3 : ℚ) else 1) * max (padicNorm p z₁) (padicNorm p z₂) : ℚ) : ℝ) := by
          exact_mod_cast h1
        simpa [apply_ite] using hcast
      have hmax : max (padicNorm p z₁ : ℝ) (padicNorm p z₂ : ℝ) ≤ ((c₁ : ℝ) / K) ^ (-wFin p) := by
        refine max_le (hp_w p hp).1 ((hp_w p hp).2.trans ?_)
        exact Real.rpow_le_rpow_of_nonpos hc₁K_pos (div_le_div_of_nonneg_right hc₁₂_r hK_pos.le)
          (by linarith [hwFin p hp])
      exact h1r.trans (mul_le_mul_of_nonneg_left hmax (by split_ifs <;> norm_num))
    calc ∏ p ∈ T, (padicNorm p (Λ : ℚ) : ℝ)
        ≤ ∏ p ∈ T, ((if p = 3 then (3 : ℝ) else 1) * ((c₁ : ℝ) / K) ^ (-wFin p)) :=
          prod_le_prod_real T (fun p _ ↦ by exact_mod_cast padicNorm.nonneg (p := p) (Λ : ℚ))
            (fun p hp ↦ hterm p hp)
      _ = (∏ p ∈ T, (if p = 3 then (3 : ℝ) else 1)) * ∏ p ∈ T, ((c₁ : ℝ) / K) ^ (-wFin p) :=
          Finset.prod_mul_distrib
      _ = (if 3 ∈ T then (3 : ℝ) else 1) * ((c₁ : ℝ) / K) ^ (-(∑ p ∈ T, wFin p)) := by
          rw [prod_ite_eq_three, prod_rpow_neg_eq hc₁K_pos]
  have hK_rpow : K ^ ((8 : ℝ) / 9) ≤ K :=
    (Real.rpow_le_rpow_of_exponent_le hK_ge (by norm_num)).trans_eq (Real.rpow_one K)
  have hprod_ge : (1 : ℝ) ≤ 6 * (c₁ : ℝ) ^ (-(5 : ℝ) / 9) * (c₂ : ℝ) ^ ((1 : ℝ) / 3) := by
    have hpf := product_formula_int_le hΛ_ne hT
    have hmul : (1 : ℝ) ≤
        ((if useInf then (2 : ℝ) else 1) * (if 3 ∈ T then (3 : ℝ) else 1)) *
          ((c₁ : ℝ) ^ ((1 : ℝ) / 3) * (c₂ : ℝ) ^ ((1 : ℝ) / 3)) *
          (((c₁ : ℝ) / K) ^ (-(if useInf then wInf else 0)) *
            ((c₁ : ℝ) / K) ^ (-(∑ p ∈ T, wFin p))) := by
      calc (1 : ℝ) ≤ |(Λ : ℝ)| * ∏ p ∈ T, (padicNorm p (Λ : ℚ) : ℝ) := hpf
        _ ≤ ((if useInf then (2 : ℝ) else 1) * (c₁ : ℝ) ^ ((1 : ℝ) / 3) *
              (c₂ : ℝ) ^ ((1 : ℝ) / 3) * ((c₁ : ℝ) / K) ^ (-(if useInf then wInf else 0))) *
            ((if 3 ∈ T then (3 : ℝ) else 1) * ((c₁ : ℝ) / K) ^ (-(∑ p ∈ T, wFin p))) :=
            mul_le_mul hΛ_inf hΛ_padic
              (Finset.prod_nonneg fun p _ ↦ by exact_mod_cast padicNorm.nonneg (p := p) (Λ : ℚ))
              (by positivity)
        _ = _ := by ring
    have hcomb : ((c₁ : ℝ) / K) ^ (-(if useInf then wInf else 0)) *
          ((c₁ : ℝ) / K) ^ (-(∑ p ∈ T, wFin p)) =
        K ^ ((8 : ℝ) / 9) * (c₁ : ℝ) ^ (-(8 : ℝ) / 9) := by
      rw [← Real.rpow_add hc₁K_pos,
        show -(if useInf then wInf else 0) + -(∑ p ∈ T, wFin p) = -((8 : ℝ) / 9) by linarith,
        Real.div_rpow hc₁_pos.le hK_pos.le, div_eq_mul_inv, Real.rpow_neg hK_pos.le, inv_inv,
        mul_comm, show -((8 : ℝ) / 9) = -(8 : ℝ) / 9 by ring]
    have hc1_exp : (c₁ : ℝ) ^ ((1 : ℝ) / 3) * (c₁ : ℝ) ^ (-(8 : ℝ) / 9) =
        (c₁ : ℝ) ^ (-(5 : ℝ) / 9) := by
      rw [← Real.rpow_add hc₁_pos]; congr 1; norm_num
    have hconst : (if useInf then (2 : ℝ) else 1) * (if 3 ∈ T then (3 : ℝ) else 1) *
        K ^ ((8 : ℝ) / 9) ≤ 6 :=
      (mul_le_mul_of_nonneg_left hK_rpow (by split_ifs <;> positivity)).trans hK_cap
    rw [hcomb] at hmul
    have hrearr : ((if useInf then (2 : ℝ) else 1) * (if 3 ∈ T then (3 : ℝ) else 1)) *
          ((c₁ : ℝ) ^ ((1 : ℝ) / 3) * (c₂ : ℝ) ^ ((1 : ℝ) / 3)) *
          (K ^ ((8 : ℝ) / 9) * (c₁ : ℝ) ^ (-(8 : ℝ) / 9)) =
        ((if useInf then (2 : ℝ) else 1) * (if 3 ∈ T then (3 : ℝ) else 1) * K ^ ((8 : ℝ) / 9)) *
          ((c₁ : ℝ) ^ (-(5 : ℝ) / 9) * (c₂ : ℝ) ^ ((1 : ℝ) / 3)) := by
      rw [← hc1_exp]; ring
    rw [hrearr] at hmul
    calc (1 : ℝ) ≤ 6 * ((c₁ : ℝ) ^ (-(5 : ℝ) / 9) * (c₂ : ℝ) ^ ((1 : ℝ) / 3)) :=
          hmul.trans (mul_le_mul_of_nonneg_right hconst (by positivity))
      _ = 6 * (c₁ : ℝ) ^ (-(5 : ℝ) / 9) * (c₂ : ℝ) ^ ((1 : ℝ) / 3) := by ring
  have hpow9 : (1 : ℝ) ≤ (6 * (c₁ : ℝ) ^ (-(5 : ℝ) / 9) * (c₂ : ℝ) ^ ((1 : ℝ) / 3)) ^ (9 : ℕ) :=
    one_le_pow₀ hprod_ge
  rw [mul_pow, mul_pow, ← Real.rpow_natCast ((c₁ : ℝ) ^ _), ← Real.rpow_mul hc₁_pos.le,
    ← Real.rpow_natCast ((c₂ : ℝ) ^ _), ← Real.rpow_mul hc₂_pos.le,
    show (-(5 : ℝ) / 9) * (9 : ℕ) = -((5 : ℕ) : ℝ) by norm_num,
    show ((1 : ℝ) / 3) * (9 : ℕ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hc₁_pos.le, Real.rpow_natCast, Real.rpow_natCast] at hpow9
  have hnat_r : (c₁ : ℝ) ^ (5 : ℕ) ≤ (6 : ℝ) ^ (9 : ℕ) * (c₂ : ℝ) ^ (3 : ℕ) := by
    have hc1_5_pos : (0 : ℝ) < (c₁ : ℝ) ^ (5 : ℕ) := pow_pos hc₁_pos 5
    have hmul5 := mul_le_mul_of_nonneg_right hpow9 hc1_5_pos.le
    rw [one_mul, show (6 : ℝ) ^ (9 : ℕ) * ((c₁ : ℝ) ^ (5 : ℕ))⁻¹ * (c₂ : ℝ) ^ (3 : ℕ) *
        (c₁ : ℝ) ^ (5 : ℕ) = (6 : ℝ) ^ (9 : ℕ) * (c₂ : ℝ) ^ (3 : ℕ) by
      field_simp [hc1_5_pos.ne']] at hmul5
    exact hmul5
  exact_mod_cast hnat_r

private lemma exists_pade_degree {c₁ c₂ : ℕ} (hc₁ : 2 ≤ c₁) (hge : c₁ ^ 119 ≤ c₂) :
    ∃ r : ℕ, 60 ≤ r ∧ c₁ ^ (2 * r - 1) ≤ c₂ ∧ c₂ < c₁ ^ (2 * r + 1) := by
  have hex : ∃ n : ℕ, c₂ < c₁ ^ (2 * n + 1) := by
    refine ⟨c₂, ?_⟩
    have h1 : c₂ < 2 ^ c₂ := Nat.lt_two_pow_self
    have h2 : 2 ^ c₂ ≤ c₁ ^ c₂ := Nat.pow_le_pow_left hc₁ c₂
    have h3 : c₁ ^ c₂ ≤ c₁ ^ (2 * c₂ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let n := Nat.find hex
  have hn_lt : c₂ < c₁ ^ (2 * n + 1) := Nat.find_spec hex
  have hn_ge : 60 ≤ n := by
    by_contra hlt; push Not at hlt
    have hpow : c₁ ^ (2 * n + 1) ≤ c₁ ^ 119 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hprev : c₁ ^ (2 * (n - 1) + 1) ≤ c₂ := by
    by_contra hlt; push Not at hlt
    exact Nat.find_min hex (by omega : n - 1 < n) hlt
  refine ⟨n, hn_ge, ?_, hn_lt⟩
  rwa [show 2 * (n - 1) + 1 = 2 * n - 1 by omega] at hprev

private lemma pade_constant_lt_pow {c₁ r m : ℕ} (hc₁ : 10 ^ 80 ≤ c₁) (hr : 60 ≤ r)
    (hm : m ≤ r + 1) :
    (270 * (194400 : ℝ) ^ m) ^ (9 : ℕ) < (c₁ : ℝ) ^ (r - 17) := by
  have h270 : (270 : ℝ) ≤ (10 : ℝ) ^ (6 : ℕ) := by norm_num
  have h194 : (194400 : ℝ) < (10 : ℝ) ^ (6 : ℕ) := by norm_num
  have hbase : 270 * (194400 : ℝ) ^ m < (10 : ℝ) ^ (6 * (m + 1)) := by
    calc 270 * (194400 : ℝ) ^ m
        < (10 : ℝ) ^ (6 : ℕ) * ((10 : ℝ) ^ (6 : ℕ)) ^ m := by
          rcases m with _ | m
          · norm_num
          · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h270
              (pow_lt_pow_left₀ h194 (by norm_num) (Nat.succ_ne_zero m))
              (by positivity) (by positivity)
      _ = (10 : ℝ) ^ (6 * (m + 1)) := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have hpow9 : (270 * (194400 : ℝ) ^ m) ^ (9 : ℕ) < ((10 : ℝ) ^ (6 * (m + 1))) ^ (9 : ℕ) :=
    pow_lt_pow_left₀ hbase (by positivity) (by decide)
  have hexp : 6 * (m + 1) * 9 ≤ 80 * (r - 17) := by omega
  calc (270 * (194400 : ℝ) ^ m) ^ (9 : ℕ)
      < ((10 : ℝ) ^ (6 * (m + 1))) ^ (9 : ℕ) := hpow9
    _ = (10 : ℝ) ^ (6 * (m + 1) * 9) := by rw [← pow_mul]
    _ ≤ (10 : ℝ) ^ (80 * (r - 17)) := pow_le_pow_right₀ (by norm_num) hexp
    _ = ((10 : ℝ) ^ (80 : ℕ)) ^ (r - 17) := by rw [pow_mul]
    _ ≤ (c₁ : ℝ) ^ (r - 17) := by gcongr; exact_mod_cast hc₁

private lemma pade_max_weight_bound {c₁ c₂ : ℕ} {K a b w : ℝ} {m : ℕ}
    (hK_pos : 0 < K) (hK_le : K ≤ 6) (hc₁_pos : 0 < (c₁ : ℝ)) (hc₂_pos : 0 < (c₂ : ℝ))
    (hc₂_lt : (c₂ : ℝ) ≤ (c₁ : ℝ) ^ (2 * m + 1))
    (ha : 0 ≤ a) (hw : 0 ≤ w)
    (ha_le : a ≤ ((c₁ : ℝ) / K) ^ (-w)) (hb_le : b ≤ ((c₂ : ℝ) / K) ^ (-w)) :
    max (a ^ (2 * m + 1)) b ≤ (6 : ℝ) ^ ((2 * m + 1 : ℝ) * w) * (c₂ : ℝ) ^ (-w) := by
  refine max_le ?_ ?_
  · calc a ^ (2 * m + 1) ≤ (((c₁ : ℝ) / K) ^ (-w)) ^ (2 * m + 1) := pow_le_pow_left₀ ha ha_le _
      _ = K ^ ((2 * m + 1 : ℝ) * w) * ((c₁ : ℝ) ^ (2 * m + 1)) ^ (-w) := by
          rw [Real.div_rpow hc₁_pos.le hK_pos.le, div_pow, ← Real.rpow_natCast ((c₁ : ℝ) ^ (-w)),
            ← Real.rpow_mul hc₁_pos.le, ← Real.rpow_natCast (K ^ (-w)),
            ← Real.rpow_mul hK_pos.le, ← Real.rpow_natCast (c₁ : ℝ), ← Real.rpow_mul hc₁_pos.le,
            div_eq_mul_inv, show -w * ((2 * m + 1 : ℕ) : ℝ) = -(((2 * m + 1 : ℝ) * w)) by
              push_cast; ring,
            Real.rpow_neg hK_pos.le, inv_inv, mul_comm,
            show ((2 * m + 1 : ℕ) : ℝ) * -w = -((2 * m + 1 : ℝ) * w) by push_cast; ring]
      _ ≤ (6 : ℝ) ^ ((2 * m + 1 : ℝ) * w) * (c₂ : ℝ) ^ (-w) :=
          mul_le_mul (Real.rpow_le_rpow hK_pos.le hK_le (by positivity))
            (Real.rpow_le_rpow_of_nonpos hc₂_pos hc₂_lt (by linarith))
            (by positivity) (by positivity)
  · calc b ≤ ((c₂ : ℝ) / K) ^ (-w) := hb_le
      _ = K ^ w * (c₂ : ℝ) ^ (-w) := by
          rw [Real.div_rpow hc₂_pos.le hK_pos.le, div_eq_mul_inv, Real.rpow_neg hK_pos.le,
            inv_inv, mul_comm]
      _ ≤ (6 : ℝ) ^ ((2 * m + 1 : ℝ) * w) * (c₂ : ℝ) ^ (-w) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : (1 : ℝ) ≤ (2 * (m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
          calc K ^ w ≤ (6 : ℝ) ^ w := Real.rpow_le_rpow hK_pos.le hK_le hw
            _ ≤ (6 : ℝ) ^ ((2 * m + 1 : ℝ) * w) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)

/-- Padé no-huge-gap theorem: inside a single simplex cell, once `10 ^ 80 ≤ c₁`, no larger
solution in the same cell can satisfy `c₁ ^ 119 ≤ c₂`. -/
theorem no_huge_gap_of_cell {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    {useInf : Bool} {wInf : ℝ} {wFin : ℕ → ℝ}
    (hwInf : 0 ≤ wInf) (hwFin : ∀ p ∈ T, 0 ≤ wFin p)
    (hwSum : (if useInf then wInf else 0) + ∑ p ∈ T, wFin p = 8 / 9)
    {K : ℝ} (hK_ge : 1 ≤ K) (hK_le : K ≤ 6)
    {c₁ c₂ x₁ q₁ v₁ w₁ v₂ w₂ : ℕ}
    (hc₁ : 10 ^ 80 ≤ c₁)
    (hx₁ : 0 < x₁) (hq₁ : 0 < q₁) (hx₁c : x₁ ≤ c₁) (hq₁c : q₁ ≤ c₁)
    (hv₁ : 0 < v₁) (hw₁ : 0 < w₁) (hv₂ : 0 < v₂) (hw₂ : 0 < w₂)
    (hv₁c : (v₁ : ℝ) ^ 3 ≤ (c₁ : ℝ)) (hw₁c : (w₁ : ℝ) ^ 3 ≤ (c₁ : ℝ))
    (hv₂c : (v₂ : ℝ) ^ 3 ≤ (c₂ : ℝ)) (hw₂c : (w₂ : ℝ) ^ 3 ≤ (c₂ : ℝ))
    {z₂ : ℚ}
    (hξ : ((v₁ : ℚ) * (w₂ : ℚ) / ((w₁ : ℚ) * (v₂ : ℚ))) ^ 3 =
      (1 - (x₁ : ℚ) / (q₁ : ℚ)) / (1 - z₂))
    (harch : useInf = true → 0 ≤ ((x₁ : ℚ) / (q₁ : ℚ) : ℝ) ∧
      ((x₁ : ℚ) / (q₁ : ℚ) : ℝ) ≤ 1 / 2 ∧
      0 ≤ (z₂ : ℝ) ∧ (z₂ : ℝ) ≤ 1 / 2 ∧
      ((x₁ : ℚ) / (q₁ : ℚ) : ℝ) ≤ ((c₁ : ℝ) / K) ^ (-wInf) ∧
      (z₂ : ℝ) ≤ ((c₂ : ℝ) / K) ^ (-wInf))
    (hp_lt : ∀ p ∈ T, padicNorm p ((x₁ : ℚ) / (q₁ : ℚ)) < 1 ∧ padicNorm p z₂ < 1)
    (hp_3 : 3 ∈ T → padicNorm 3 ((x₁ : ℚ) / (q₁ : ℚ)) ≤ 1 / 9)
    (hp_br : ∀ p ∈ T, padicNorm p ((v₁ : ℚ) * (w₂ : ℚ) / ((w₁ : ℚ) * (v₂ : ℚ)) - 1) < 1)
    (hp_qvw : ∀ p ∈ T, padicNorm p (q₁ : ℚ) = 1 ∧
      padicNorm p (v₂ : ℚ) = 1 ∧ padicNorm p (w₁ : ℚ) = 1)
    (hp_w : ∀ p ∈ T, (padicNorm p ((x₁ : ℚ) / (q₁ : ℚ)) : ℝ) ≤ ((c₁ : ℝ) / K) ^ (-wFin p) ∧
      (padicNorm p z₂ : ℝ) ≤ ((c₂ : ℝ) / K) ^ (-wFin p)) :
    c₂ < c₁ ^ 119 := by
  by_contra hge; push Not at hge
  have hc₁_ge2 : 2 ≤ c₁ := le_trans (by norm_num) hc₁
  obtain ⟨r, hr, hlo, hhi⟩ := exists_pade_degree hc₁_ge2 hge
  set z₁ : ℚ := (x₁ : ℚ) / (q₁ : ℚ)
  set ξ : ℚ := (v₁ : ℚ) * (w₂ : ℚ) / ((w₁ : ℚ) * (v₂ : ℚ))
  have hz₁_ne : z₁ ≠ 0 := div_ne_zero (by positivity) (by positivity)
  have huv_ne : ((v₂ : ℚ) * (w₁ : ℚ)) ≠ 0 ∨ ((w₂ : ℚ) * (v₁ : ℚ)) ≠ 0 :=
    Or.inl (mul_ne_zero (by positivity) (by positivity))
  obtain ⟨m, hm_mem, hlin_ne⟩ := exists_eval_linear_ne_zero r hz₁_ne huv_ne
  have hm_ge : r ≤ m := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
    rcases hm_mem with rfl | rfl <;> omega
  have hm_le : m ≤ r + 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
    rcases hm_mem with rfl | rfl <;> omega
  let evalHom (f : Polynomial ℤ) : ℤ :=
    ∑ k ∈ range (m + 1), f.coeff k * (x₁ : ℤ) ^ k * (q₁ : ℤ) ^ (m - k)
  let Λ : ℤ := (v₂ : ℤ) * (w₁ : ℤ) * evalHom (padeP m) - (w₂ : ℤ) * (v₁ : ℤ) * evalHom (padeQ m)
  have hevalHom_rat : ∀ (f : Polynomial ℤ), f.natDegree ≤ m →
      (evalHom f : ℚ) = (q₁ : ℚ) ^ m * (Polynomial.aeval z₁ f : ℚ) := fun f hdeg ↦ by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
    simp only [evalHom, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Algebra.smul_def, eq_intCast, z₁]
    rw [div_pow, show (q₁ : ℚ) ^ m = (q₁ : ℚ) ^ k * (q₁ : ℚ) ^ (m - k) by
      rw [← pow_add, Nat.add_sub_cancel' hkm]]
    have hqk : (q₁ : ℚ) ^ k ≠ 0 := pow_ne_zero k (by positivity)
    field_simp [hqk]
  have hΛ_rat : (Λ : ℚ) = (q₁ : ℚ) ^ m *
      ((v₂ : ℚ) * (w₁ : ℚ) * (Polynomial.aeval z₁ (padeP m) : ℚ) -
        (w₂ : ℚ) * (v₁ : ℚ) * (Polynomial.aeval z₁ (padeQ m) : ℚ)) := by
    simp only [Λ, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      hevalHom_rat (padeP m) (natDegree_padeP_le m),
      hevalHom_rat (padeQ m) (natDegree_padeQ_le m)]
    ring
  have hΛ_ne : Λ ≠ 0 := by
    intro h0
    have hq0 : (Λ : ℚ) = 0 := by simp [h0]
    rw [hΛ_rat] at hq0
    exact hlin_ne ((mul_eq_zero.mp hq0).resolve_left (pow_ne_zero m (by positivity)))
  have hK_pos : (0 : ℝ) < K := by linarith
  have hc₁_pos : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast (by omega : 0 < c₁)
  have hc₂_pos : (0 : ℝ) < (c₂ : ℝ) := by
    have hpos : 0 < c₂ := lt_of_lt_of_le (pow_pos (by omega : 0 < c₁) 119) hge
    exact_mod_cast hpos
  have hc₂_lt_pow : (c₂ : ℝ) < (c₁ : ℝ) ^ (2 * m + 1) := by
    have h1 : c₂ < c₁ ^ (2 * m + 1) := hhi.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast h1
  have hvw_le : (v₂ : ℝ) * (w₁ : ℝ) ≤ (c₁ : ℝ) ^ ((1 : ℝ) / 3) * (c₂ : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [mul_comm (v₂ : ℝ)]; exact mul_cube_bound hw₁c hv₂c
  have hwv_le : (w₂ : ℝ) * (v₁ : ℝ) ≤ (c₁ : ℝ) ^ ((1 : ℝ) / 3) * (c₂ : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [mul_comm (w₂ : ℝ)]; exact mul_cube_bound hv₁c hw₂c
  have hΛ_inf : |(Λ : ℝ)| ≤
      5 * (200 : ℝ) ^ m * (c₁ : ℝ) ^ (m + (1 : ℝ) / 3) * (c₂ : ℝ) ^ ((1 : ℝ) / 3) *
        ((6 : ℝ) ^ ((2 * m + 1 : ℝ) * (if useInf then wInf else 0)) *
          (c₂ : ℝ) ^ (-(if useInf then wInf else 0))) := by
    have hΛ_real : (Λ : ℝ) = (q₁ : ℝ) ^ m *
        ((v₂ : ℝ) * (w₁ : ℝ) * (Polynomial.aeval ((x₁ : ℝ) / (q₁ : ℝ)) (padeP m) : ℝ) -
          (w₂ : ℝ) * (v₁ : ℝ) * (Polynomial.aeval ((x₁ : ℝ) / (q₁ : ℝ)) (padeQ m) : ℝ)) := by
      have hcast := congrArg (Rat.cast (K := ℝ)) hΛ_rat
      simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_sub,
        aeval_rat_cast_real, z₁, Rat.cast_div] at hcast
      exact hcast
    cases hInf : useInf with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, Real.rpow_zero, neg_zero, mul_one]
        obtain ⟨hP, hQ⟩ := abs_pow_mul_aeval_pade_le m (x := (x₁ : ℝ)) (q := (q₁ : ℝ))
          (c := (c₁ : ℝ)) (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast hx₁c)
          (by exact_mod_cast hq₁c)
        set A := (q₁ : ℝ) ^ m * (Polynomial.aeval ((x₁ : ℝ) / (q₁ : ℝ)) (padeP m) : ℝ)
        set B := (q₁ : ℝ) ^ m * (Polynomial.aeval ((x₁ : ℝ) / (q₁ : ℝ)) (padeQ m) : ℝ)
        have hsplit : (Λ : ℝ) = ((v₂ : ℝ) * (w₁ : ℝ)) * A - ((w₂ : ℝ) * (v₁ : ℝ)) * B := by
          rw [hΛ_real]; simp only [A, B]; ring
        rw [hsplit]
        calc _ ≤ |((v₂ : ℝ) * (w₁ : ℝ)) * A| + |((w₂ : ℝ) * (v₁ : ℝ)) * B| := abs_sub _ _
          _ = ((v₂ : ℝ) * (w₁ : ℝ)) * |A| + ((w₂ : ℝ) * (v₁ : ℝ)) * |B| := by
              rw [abs_mul ((v₂ : ℝ) * (w₁ : ℝ)) A, abs_mul ((w₂ : ℝ) * (v₁ : ℝ)) B,
                abs_of_pos (by positivity : (0 : ℝ) < (v₂ : ℝ) * (w₁ : ℝ)),
                abs_of_pos (by positivity : (0 : ℝ) < (w₂ : ℝ) * (v₁ : ℝ))]
          _ ≤ ((c₁ : ℝ) ^ ((1 : ℝ) / 3) * (c₂ : ℝ) ^ ((1 : ℝ) / 3)) * ((200 : ℝ) ^ m * (c₁ : ℝ) ^ m)
              + ((c₁ : ℝ) ^ ((1 : ℝ) / 3) * (c₂ : ℝ) ^ ((1 : ℝ) / 3)) *
                  ((200 : ℝ) ^ m * (c₁ : ℝ) ^ m) :=
              add_le_add (mul_le_mul hvw_le hP (abs_nonneg _) (by positivity))
                (mul_le_mul hwv_le hQ (abs_nonneg _) (by positivity))
          _ = 2 * (200 : ℝ) ^ m * ((c₁ : ℝ) ^ m * (c₁ : ℝ) ^ ((1 : ℝ) / 3)) *
                (c₂ : ℝ) ^ ((1 : ℝ) / 3) := by ring
          _ ≤ 5 * (200 : ℝ) ^ m * (c₁ : ℝ) ^ (m + (1 : ℝ) / 3) * (c₂ : ℝ) ^ ((1 : ℝ) / 3) := by
              rw [Real.rpow_add hc₁_pos, Real.rpow_natCast]
              have hnonneg : 0 ≤ (200 : ℝ) ^ m * ((c₁ : ℝ) ^ m * (c₁ : ℝ) ^ ((1 : ℝ) / 3)) *
                  (c₂ : ℝ) ^ ((1 : ℝ) / 3) := by positivity
              linarith
    | true =>
        simp only [↓reduceIte]
        obtain ⟨hz₁0, hz₁1, hz₂0, hz₂1, hz₁w, hz₂w⟩ := harch hInf
        have hz₁_cast : ((x₁ : ℝ) / (q₁ : ℝ)) = ((x₁ : ℚ) / (q₁ : ℚ) : ℝ) := by push_cast; rfl
        have hξ_pos : (0 : ℝ) < (ξ : ℝ) := by simp only [ξ]; push_cast; positivity
        have hξ_cube : (ξ : ℝ) ^ 3 = (1 - ((x₁ : ℝ) / (q₁ : ℝ))) / (1 - (z₂ : ℝ)) := by
          rw [hz₁_cast]; exact_mod_cast hξ
        have hΛ_fac : (Λ : ℝ) = (q₁ : ℝ) ^ m * ((v₂ : ℝ) * (w₁ : ℝ)) *
            ((Polynomial.aeval ((x₁ : ℝ) / (q₁ : ℝ)) (padeP m) : ℝ) -
              (ξ : ℝ) * (Polynomial.aeval ((x₁ : ℝ) / (q₁ : ℝ)) (padeQ m) : ℝ)) := by
          rw [hΛ_real]
          have hw₁ne : (w₁ : ℝ) ≠ 0 := by positivity
          have hv₂ne : (v₂ : ℝ) ≠ 0 := by positivity
          simp only [ξ]; push_cast; field_simp [hw₁ne, hv₂ne]
        have hpade := pade_approx_archimedean_two m (z₁ := (x₁ : ℝ) / (q₁ : ℝ)) (z₂ := (z₂ : ℝ))
          (ξ := (ξ : ℝ)) (hz₁_cast ▸ hz₁0) (hz₁_cast ▸ hz₁1) hz₂0 hz₂1 hξ_pos hξ_cube
        have hmax := pade_max_weight_bound hK_pos hK_le hc₁_pos hc₂_pos hc₂_lt_pow.le
          (hz₁_cast ▸ hz₁0) hwInf (hz₁_cast ▸ hz₁w) hz₂w
        have hq₁_pow : (q₁ : ℝ) ^ m ≤ (c₁ : ℝ) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast hq₁c) m
        rw [hΛ_fac, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (q₁ : ℝ) ^ m * ((v₂ : ℝ) * (w₁ : ℝ)))]
        calc (q₁ : ℝ) ^ m * ((v₂ : ℝ) * (w₁ : ℝ)) *
              |(Polynomial.aeval ((x₁ : ℝ) / (q₁ : ℝ)) (padeP m) : ℝ) -
                (ξ : ℝ) * (Polynomial.aeval ((x₁ : ℝ) / (q₁ : ℝ)) (padeQ m) : ℝ)|
            ≤ ((c₁ : ℝ) ^ m * ((c₁ : ℝ) ^ ((1 : ℝ) / 3) * (c₂ : ℝ) ^ ((1 : ℝ) / 3))) *
                (5 * (200 : ℝ) ^ m * ((6 : ℝ) ^ ((2 * m + 1 : ℝ) * wInf) * (c₂ : ℝ) ^ (-wInf))) :=
              mul_le_mul (mul_le_mul hq₁_pow hvw_le (by positivity) (by positivity))
                (hpade.trans (mul_le_mul_of_nonneg_left hmax (by positivity)))
                (abs_nonneg _) (by positivity)
          _ = 5 * (200 : ℝ) ^ m * (c₁ : ℝ) ^ (m + (1 : ℝ) / 3) * (c₂ : ℝ) ^ ((1 : ℝ) / 3) *
                ((6 : ℝ) ^ ((2 * m + 1 : ℝ) * wInf) * (c₂ : ℝ) ^ (-wInf)) := by
              rw [Real.rpow_add hc₁_pos, Real.rpow_natCast]; ring
  have hΛ_padic : ∏ p ∈ T, (padicNorm p (Λ : ℚ) : ℝ) ≤
      (9 * (27 : ℝ) ^ m) *
        ((6 : ℝ) ^ ((2 * m + 1 : ℝ) * (∑ p ∈ T, wFin p)) * (c₂ : ℝ) ^ (-(∑ p ∈ T, wFin p))) := by
    have hterm : ∀ p ∈ T, (padicNorm p (Λ : ℚ) : ℝ) ≤
        (if p = 3 then (9 * (27 : ℝ) ^ m) else 1) *
          ((6 : ℝ) ^ ((2 * m + 1 : ℝ) * wFin p) * (c₂ : ℝ) ^ (-wFin p)) := by
      intro p hp
      have : Fact p.Prime := ⟨hT p hp⟩
      have hΛ_p : (Λ : ℚ) = (q₁ : ℚ) ^ m * ((v₂ : ℚ) * (w₁ : ℚ)) *
          ((Polynomial.aeval z₁ (padeP m) : ℚ) - ξ * (Polynomial.aeval z₁ (padeQ m) : ℚ)) := by
        rw [hΛ_rat]
        have hw₁ne : (w₁ : ℚ) ≠ 0 := by positivity
        have hv₂ne : (v₂ : ℚ) ≠ 0 := by positivity
        simp only [ξ]; field_simp [hw₁ne, hv₂ne]
      rw [hΛ_p, padicNorm.mul, padicNorm.mul, padicNorm.mul, padicNorm_pow,
        (hp_qvw p hp).1, (hp_qvw p hp).2.1, (hp_qvw p hp).2.2, one_pow, one_mul, one_mul, one_mul]
      have hmax := pade_max_weight_bound hK_pos hK_le hc₁_pos hc₂_pos hc₂_lt_pow.le
        (by exact_mod_cast padicNorm.nonneg (p := p) z₁) (hwFin p hp) (hp_w p hp).1 (hp_w p hp).2
      by_cases hp3 : p = 3
      · subst hp3
        simp only [↓reduceIte]
        have h3 := pade_approx_padic_two_three m (hp_3 hp) (hp_lt 3 hp).2 hξ (hp_br 3 hp)
        have h3r : (padicNorm 3 ((Polynomial.aeval z₁ (padeP m) : ℚ) -
              ξ * (Polynomial.aeval z₁ (padeQ m) : ℚ)) : ℝ) ≤
            (9 * (27 : ℝ) ^ m) * max ((padicNorm 3 z₁ : ℝ) ^ (2 * m + 1)) (padicNorm 3 z₂ : ℝ) := by
          have hcast : ((padicNorm 3 ((Polynomial.aeval z₁ (padeP m) : ℚ) -
                ξ * (Polynomial.aeval z₁ (padeQ m) : ℚ)) : ℚ) : ℝ) ≤
              (((3 : ℚ) ^ (3 * m + 2) *
                max ((padicNorm 3 z₁) ^ (2 * m + 1)) (padicNorm 3 z₂) : ℚ) : ℝ) := by
            exact_mod_cast h3
          rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_max, Rat.cast_pow] at hcast
          have hpow3 : (3 : ℝ) ^ (3 * m + 2) = 9 * (27 : ℝ) ^ m := by
            rw [pow_add, pow_mul]; norm_num; ring
          rwa [hpow3] at hcast
        exact h3r.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
      · simp only [hp3, ↓reduceIte, one_mul]
        have hne := pade_approx_padic_two_of_ne_three (p := p) hp3 m (hp_lt p hp).1 (hp_lt p hp).2
          hξ (hp_br p hp)
        have hner : (padicNorm p ((Polynomial.aeval z₁ (padeP m) : ℚ) -
              ξ * (Polynomial.aeval z₁ (padeQ m) : ℚ)) : ℝ) ≤
            max ((padicNorm p z₁ : ℝ) ^ (2 * m + 1)) (padicNorm p z₂ : ℝ) := by
          have hcast : ((padicNorm p ((Polynomial.aeval z₁ (padeP m) : ℚ) -
                ξ * (Polynomial.aeval z₁ (padeQ m) : ℚ)) : ℚ) : ℝ) ≤
              ((max ((padicNorm p z₁) ^ (2 * m + 1)) (padicNorm p z₂) : ℚ) : ℝ) := by
            exact_mod_cast hne
          simpa [Rat.cast_max, Rat.cast_pow] using hcast
        exact hner.trans hmax
    have hprod6 : ∏ p ∈ T, (6 : ℝ) ^ ((2 * m + 1 : ℝ) * wFin p) =
        (6 : ℝ) ^ ((2 * m + 1 : ℝ) * ∑ p ∈ T, wFin p) := by
      rw [prod_rpow_eq (by norm_num), Finset.mul_sum]
    have h3_le : (if 3 ∈ T then (9 * (27 : ℝ) ^ m) else 1) ≤ 9 * (27 : ℝ) ^ m := by
      split_ifs
      · exact le_rfl
      · have h1 : (1 : ℝ) ≤ (27 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        linarith
    calc ∏ p ∈ T, (padicNorm p (Λ : ℚ) : ℝ)
        ≤ ∏ p ∈ T, ((if p = 3 then (9 * (27 : ℝ) ^ m) else 1) *
            ((6 : ℝ) ^ ((2 * m + 1 : ℝ) * wFin p) * (c₂ : ℝ) ^ (-wFin p))) :=
          prod_le_prod_real T (fun p _ ↦ by exact_mod_cast padicNorm.nonneg (p := p) (Λ : ℚ))
            (fun p hp ↦ hterm p hp)
      _ = (∏ p ∈ T, (if p = 3 then (9 * (27 : ℝ) ^ m) else 1)) *
            ((∏ p ∈ T, (6 : ℝ) ^ ((2 * m + 1 : ℝ) * wFin p)) *
              (∏ p ∈ T, (c₂ : ℝ) ^ (-wFin p))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = (if 3 ∈ T then (9 * (27 : ℝ) ^ m) else 1) *
            ((6 : ℝ) ^ ((2 * m + 1 : ℝ) * ∑ p ∈ T, wFin p) *
              (c₂ : ℝ) ^ (-(∑ p ∈ T, wFin p))) := by
          rw [prod_ite_eq_three, hprod6, prod_rpow_neg_eq hc₂_pos]
      _ ≤ (9 * (27 : ℝ) ^ m) *
            ((6 : ℝ) ^ ((2 * m + 1 : ℝ) * ∑ p ∈ T, wFin p) *
              (c₂ : ℝ) ^ (-(∑ p ∈ T, wFin p))) :=
          mul_le_mul_of_nonneg_right h3_le (by positivity)
  have hpf := product_formula_int_le hΛ_ne hT
  have h6_comb : (6 : ℝ) ^ ((2 * m + 1 : ℝ) * (if useInf then wInf else 0)) *
        (6 : ℝ) ^ ((2 * m + 1 : ℝ) * ∑ p ∈ T, wFin p) ≤ 6 * (36 : ℝ) ^ m := by
    rw [← Real.rpow_add (by norm_num),
      show (2 * m + 1 : ℝ) * (if useInf then wInf else 0) +
          (2 * m + 1 : ℝ) * ∑ p ∈ T, wFin p = (2 * m + 1 : ℝ) * ((8 : ℝ) / 9) by
        rw [← mul_add, hwSum]]
    calc (6 : ℝ) ^ ((2 * m + 1 : ℝ) * ((8 : ℝ) / 9))
        ≤ (6 : ℝ) ^ (2 * m + 1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have : (0 : ℝ) ≤ (2 * (m : ℝ) + 1) := by positivity
            linarith)
      _ = (6 : ℝ) ^ (2 * m + 1 : ℕ) := by rw [← Real.rpow_natCast]; push_cast; rfl
      _ = 6 * (36 : ℝ) ^ m := by rw [pow_succ, pow_mul]; norm_num; ring
  have hc2_comb : (c₂ : ℝ) ^ ((1 : ℝ) / 3) *
        ((c₂ : ℝ) ^ (-(if useInf then wInf else 0)) * (c₂ : ℝ) ^ (-(∑ p ∈ T, wFin p))) =
      (c₂ : ℝ) ^ (-(5 : ℝ) / 9) := by
    rw [← Real.rpow_add hc₂_pos, ← Real.rpow_add hc₂_pos]
    congr 1; linarith
  have hprod_le : (1 : ℝ) ≤
      (270 * (194400 : ℝ) ^ m) * (c₁ : ℝ) ^ (m + (1 : ℝ) / 3) * (c₂ : ℝ) ^ (-(5 : ℝ) / 9) := by
    have hmul := hpf.trans (mul_le_mul hΛ_inf hΛ_padic
      (Finset.prod_nonneg fun p _ ↦ by exact_mod_cast padicNorm.nonneg (p := p) (Λ : ℚ))
      (by positivity))
    have hrew : (5 * (200 : ℝ) ^ m * (c₁ : ℝ) ^ (m + (1 : ℝ) / 3) * (c₂ : ℝ) ^ ((1 : ℝ) / 3) *
          ((6 : ℝ) ^ ((2 * m + 1 : ℝ) * (if useInf then wInf else 0)) *
            (c₂ : ℝ) ^ (-(if useInf then wInf else 0)))) *
        ((9 * (27 : ℝ) ^ m) *
          ((6 : ℝ) ^ ((2 * m + 1 : ℝ) * ∑ p ∈ T, wFin p) * (c₂ : ℝ) ^ (-(∑ p ∈ T, wFin p)))) =
        (45 * (5400 : ℝ) ^ m) *
          ((6 : ℝ) ^ ((2 * m + 1 : ℝ) * (if useInf then wInf else 0)) *
            (6 : ℝ) ^ ((2 * m + 1 : ℝ) * ∑ p ∈ T, wFin p)) *
          ((c₁ : ℝ) ^ (m + (1 : ℝ) / 3) * (c₂ : ℝ) ^ (-(5 : ℝ) / 9)) := by
      rw [← hc2_comb, show (5400 : ℝ) ^ m = (200 : ℝ) ^ m * (27 : ℝ) ^ m by
        rw [← mul_pow]; norm_num]; ring
    rw [hrew] at hmul
    calc (1 : ℝ) ≤ (45 * (5400 : ℝ) ^ m) * (6 * (36 : ℝ) ^ m) *
            ((c₁ : ℝ) ^ (m + (1 : ℝ) / 3) * (c₂ : ℝ) ^ (-(5 : ℝ) / 9)) :=
          hmul.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h6_comb (by positivity)) (by positivity))
      _ = (270 * (194400 : ℝ) ^ m) * (c₁ : ℝ) ^ (m + (1 : ℝ) / 3) * (c₂ : ℝ) ^ (-(5 : ℝ) / 9) := by
          rw [show (194400 : ℝ) ^ m = (5400 : ℝ) ^ m * (36 : ℝ) ^ m by
            rw [← mul_pow]; norm_num]; ring
  have hc2_lo_r : (c₁ : ℝ) ^ (2 * r - 1 : ℕ) ≤ (c₂ : ℝ) := by exact_mod_cast hlo
  have hc2_rpow : (c₂ : ℝ) ^ (-(5 : ℝ) / 9) ≤ ((c₁ : ℝ) ^ (2 * r - 1 : ℕ)) ^ (-(5 : ℝ) / 9) :=
    Real.rpow_le_rpow_of_nonpos (pow_pos hc₁_pos _) hc2_lo_r (by norm_num)
  have h1_le : (1 : ℝ) ≤ (270 * (194400 : ℝ) ^ m) *
      (c₁ : ℝ) ^ ((m : ℝ) + 1 / 3 - 5 / 9 * ((2 * r - 1 : ℕ) : ℝ)) := by
    refine hprod_le.trans ?_
    calc (270 * (194400 : ℝ) ^ m) * (c₁ : ℝ) ^ (m + (1 : ℝ) / 3) * (c₂ : ℝ) ^ (-(5 : ℝ) / 9)
        ≤ (270 * (194400 : ℝ) ^ m) * (c₁ : ℝ) ^ (m + (1 : ℝ) / 3) *
            ((c₁ : ℝ) ^ (2 * r - 1 : ℕ)) ^ (-(5 : ℝ) / 9) := by gcongr
      _ = (270 * (194400 : ℝ) ^ m) *
            (c₁ : ℝ) ^ ((m : ℝ) + 1 / 3 - 5 / 9 * ((2 * r - 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast (c₁ : ℝ), ← Real.rpow_mul hc₁_pos.le, mul_assoc,
            ← Real.rpow_add hc₁_pos]
          congr 2; ring
  have hexp_le : (m : ℝ) + 1 / 3 - 5 / 9 * ((2 * r - 1 : ℕ) : ℝ) ≤ -(((r - 17 : ℕ) : ℝ) / 9) := by
    have hm_r : (m : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hm_le
    have h2r : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hr17 : ((r - 17 : ℕ) : ℝ) = (r : ℝ) - 17 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h2r, hr17]; linarith
  have hc1_ge1 : (1 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ c₁)
  have h1_le' : (1 : ℝ) ≤ (270 * (194400 : ℝ) ^ m) * (c₁ : ℝ) ^ (-(((r - 17 : ℕ) : ℝ) / 9)) :=
    h1_le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hc1_ge1 hexp_le) (by positivity))
  have h9 :
      (1 : ℝ) ≤ ((270 * (194400 : ℝ) ^ m) * (c₁ : ℝ) ^ (-(((r - 17 : ℕ) : ℝ) / 9))) ^ (9 : ℕ) :=
    one_le_pow₀ h1_le'
  rw [mul_pow, ← Real.rpow_natCast ((c₁ : ℝ) ^ _), ← Real.rpow_mul hc₁_pos.le,
    show -(((r - 17 : ℕ) : ℝ) / 9) * (9 : ℕ) = -((r - 17 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hc₁_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
    one_le_div (pow_pos hc₁_pos _)] at h9
  exact not_lt_of_ge h9 (pade_constant_lt_pow hc₁ hr hm_le)

/-! ### Pure-combinatorial cell cardinality bound (`≤ 21` solutions per cell) -/

private lemma gap_step_of_ge_six_pow {a b : ℕ} (ha : 6 ^ 18 ≤ a) (hgap : a ^ 5 ≤ 6 ^ 9 * b ^ 3) :
    a ^ 3 ≤ b ^ 2 := by
  have hsq : (a ^ 5) ^ 2 ≤ (6 ^ 9 * b ^ 3) ^ 2 := Nat.pow_le_pow_left hgap 2
  have h10 : 6 ^ 18 * a ^ 9 ≤ 6 ^ 18 * (b ^ 2) ^ 3 := by
    calc 6 ^ 18 * a ^ 9 ≤ a * a ^ 9 := Nat.mul_le_mul_right _ ha
      _ = (a ^ 5) ^ 2 := by ring
      _ ≤ (6 ^ 9 * b ^ 3) ^ 2 := hsq
      _ = 6 ^ 18 * (b ^ 2) ^ 3 := by ring
  have h9 : (a ^ 3) ^ 3 ≤ (b ^ 2) ^ 3 := by
    have := Nat.le_of_mul_le_mul_left h10 (by positivity : 0 < 6 ^ 18)
    simpa [← pow_mul] using this
  by_contra hlt; push Not at hlt
  exact not_lt_of_ge h9 (Nat.pow_lt_pow_left hlt (by decide))

private lemma gap_iter_three_two {f : ℕ → ℕ} (hstep : ∀ k, f k ^ 3 ≤ f (k + 1) ^ 2) :
    ∀ n : ℕ, f 0 ^ (3 ^ n) ≤ f n ^ (2 ^ n)
  | 0 => by simp
  | n + 1 => by
      have ih := gap_iter_three_two hstep n
      calc f 0 ^ (3 ^ (n + 1)) = (f 0 ^ (3 ^ n)) ^ 3 := by rw [pow_succ, pow_mul]
        _ ≤ (f n ^ (2 ^ n)) ^ 3 := Nat.pow_le_pow_left ih 3
        _ = (f n ^ 3) ^ (2 ^ n) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (f (n + 1) ^ 2) ^ (2 ^ n) := Nat.pow_le_pow_left (hstep n) (2 ^ n)
        _ = f (n + 1) ^ (2 ^ (n + 1)) := by rw [← pow_mul, pow_succ']

private lemma gap_bootstrap_step {a b M : ℕ} (hgap : a ^ 5 ≤ 6 ^ 9 * b ^ 3)
    (hM : 6 ^ 9 * M ^ 3 < a ^ 5) : M ≤ b := by
  by_contra hlt; push Not at hlt
  have hpow : b ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hlt.le 3
  have : 6 ^ 9 * b ^ 3 ≤ 6 ^ 9 * M ^ 3 := Nat.mul_le_mul_left _ hpow
  omega

/-- Any set `A` equipped with a height function `h : A → ℕ` whose distinct elements satisfy
`100000 < h x`, the gap principle `h x ^ 5 ≤ 6 ^ 9 * h y ^ 3` for `h x ≤ h y`, and the Padé
no-huge-gap bound `h y < h x ^ 119` for `10 ^ 80 ≤ h x`, is finite of cardinality at most `21`. -/
theorem finite_and_ncard_le_of_gap_and_bound {α : Type*} {A : Set α} (h : α → ℕ)
    (hmin : ∀ x ∈ A, 100000 < h x)
    (hgap : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → h x ≤ h y → h x ^ 5 ≤ 6 ^ 9 * h y ^ 3)
    (hpade : ∀ x ∈ A, ∀ y ∈ A, 10 ^ 80 ≤ h x → h x ≤ h y → h y < h x ^ 119) :
    A.Finite ∧ A.ncard ≤ 21 := by
  classical
  have hfin_bound : ∀ s : Finset α, (s : Set α) ⊆ A → s.card ≤ 21 := by
    intro s hs
    by_contra hgt; push Not at hgt
    let l : List α := s.toList.mergeSort (fun x y ↦ decide (h x ≤ h y))
    have hl_perm : l.Perm s.toList := List.mergeSort_perm s.toList _
    have hl_len : l.length = s.card := by
      rw [hl_perm.length_eq, Finset.length_toList]
    have hl_nodup : l.Nodup := hl_perm.nodup_iff.mpr (Finset.nodup_toList s)
    have hl_mem : ∀ x ∈ l, x ∈ A := fun x hx ↦ hs (Finset.mem_toList.mp (hl_perm.subset hx))
    have hl_sorted : l.Pairwise (fun x y ↦ h x ≤ h y) := by
      have hp := List.pairwise_mergeSort (le := fun x y ↦ decide (h x ≤ h y))
        (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
        (fun a b ↦ by
          by_cases hle : h a ≤ h b
          · simp [hle]
          · simp [hle, show h b ≤ h a by omega]) s.toList
      exact hp.imp (by simp only [decide_eq_true_eq]; exact fun hxy ↦ hxy)
    have hl_ge22 : 22 ≤ l.length := by omega
    let f : ℕ → ℕ := fun i ↦ if hi : i < l.length then h (l[i]'hi) else 0
    have hf_step : ∀ i, i + 1 < l.length → f i ^ 5 ≤ 6 ^ 9 * f (i + 1) ^ 3 := fun i hi ↦ by
      have hi0 : i < l.length := by omega
      simp only [f, hi0, hi, ↓reduceDIte]
      have hne : l[i]'hi0 ≠ l[i + 1]'hi := fun heq ↦ by
        have := (List.Nodup.getElem_inj_iff hl_nodup).mp heq; omega
      have hle : h (l[i]'hi0) ≤ h (l[i + 1]'hi) :=
        List.pairwise_iff_getElem.mp hl_sorted i (i + 1) hi0 hi (by omega)
      exact hgap _ (hl_mem _ (List.getElem_mem hi0)) _ (hl_mem _ (List.getElem_mem hi)) hne hle
    have hf0 : 10 ^ 5 ≤ f 0 := by
      have h0 : 0 < l.length := by omega
      simp only [f, h0, ↓reduceDIte]
      have := hmin _ (hl_mem _ (List.getElem_mem h0)); omega
    have hf1 : 9 * 10 ^ 5 ≤ f 1 :=
      gap_bootstrap_step ((Nat.pow_le_pow_left hf0 5).trans (hf_step 0 (by omega))) (by norm_num)
    have hf2 : 3 * 10 ^ 7 ≤ f 2 :=
      gap_bootstrap_step ((Nat.pow_le_pow_left hf1 5).trans (hf_step 1 (by omega))) (by norm_num)
    have hf3 : 10 ^ 10 ≤ f 3 :=
      gap_bootstrap_step ((Nat.pow_le_pow_left hf2 5).trans (hf_step 2 (by omega))) (by norm_num)
    have hf4 : 2 * 10 ^ 14 ≤ f 4 :=
      gap_bootstrap_step ((Nat.pow_le_pow_left hf3 5).trans (hf_step 3 (by omega))) (by norm_num)
    have hf_mono : ∀ i j, i ≤ j → j < l.length → f i ≤ f j := fun i j hij hj ↦ by
      have hi : i < l.length := by omega
      simp only [f, hi, hj, ↓reduceDIte]
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hl_sorted i j hi hj hlt
    have hf_ge618 : ∀ i, 4 ≤ i → i < l.length → 6 ^ 18 ≤ f i := fun i hi4 hil ↦
      le_trans (by norm_num : 6 ^ 18 ≤ 2 * 10 ^ 14) (hf4.trans (hf_mono 4 i hi4 hil))
    have hf_sq : ∀ i, 4 ≤ i → i + 1 < l.length → f i ^ 3 ≤ f (i + 1) ^ 2 := fun i hi4 hi1 ↦
      gap_step_of_ge_six_pow (hf_ge618 i hi4 (by omega)) (hf_step i hi1)
    let g : ℕ → ℕ := fun n ↦ if n ≤ 17 then f (4 + n) else (f 21) ^ (2 ^ n)
    have hg_eq : ∀ n ≤ 17, g n = f (4 + n) := fun n hn ↦ by simp [g, hn]
    have hg_step : ∀ n, g n ^ 3 ≤ g (n + 1) ^ 2 := fun n ↦ by
      by_cases hn : n < 17
      · rw [hg_eq n (by omega), hg_eq (n + 1) (by omega)]
        exact hf_sq (4 + n) (by omega) (by omega)
      · by_cases hn17 : n = 17
        · subst hn17
          rw [hg_eq 17 le_rfl]
          simp only [g, show ¬ (18 ≤ 17) by omega, ↓reduceIte]
          rw [← pow_mul]
          have hf21_pos : 0 < f 21 :=
            lt_of_lt_of_le (by positivity) (hf_ge618 21 (by omega) (by omega))
          exact Nat.pow_le_pow_right hf21_pos (by norm_num)
        · simp only [g, show ¬ (n ≤ 17) by omega, show ¬ (n + 1 ≤ 17) by omega, ↓reduceIte]
          rw [← pow_mul, ← pow_mul]
          have hf21_pos : 0 < f 21 :=
            lt_of_lt_of_le (by positivity) (hf_ge618 21 (by omega) (by omega))
          refine Nat.pow_le_pow_right hf21_pos ?_
          rw [pow_succ]; omega
    have hf9_pow := gap_iter_three_two hg_step 5
    rw [hg_eq 0 (by omega), hg_eq 5 (by omega)] at hf9_pow
    have hf9 : 10 ^ 80 ≤ f 9 := by
      have h10_14 : 10 ^ 14 ≤ f 4 := le_trans (by norm_num) hf4
      have hpow : (10 ^ 80) ^ (2 ^ 5) ≤ f 9 ^ (2 ^ 5) := by
        calc (10 ^ 80) ^ (2 ^ 5) = 10 ^ (80 * 2 ^ 5) := by rw [← pow_mul]
          _ ≤ 10 ^ (14 * 3 ^ 5) := Nat.pow_le_pow_right (by norm_num) (by norm_num)
          _ = (10 ^ 14) ^ (3 ^ 5) := by rw [pow_mul]
          _ ≤ f 4 ^ (3 ^ 5) := Nat.pow_le_pow_left h10_14 _
          _ ≤ f 9 ^ (2 ^ 5) := hf9_pow
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge hpow (Nat.pow_lt_pow_left hlt (by positivity))
    let g2 : ℕ → ℕ := fun n ↦ g (5 + n)
    have hg2_step : ∀ n, g2 n ^ 3 ≤ g2 (n + 1) ^ 2 := fun n ↦ by
      simpa [g2, Nat.add_assoc] using hg_step (5 + n)
    have hf21_pow := gap_iter_three_two hg2_step 12
    simp only [g2, hg_eq 5 (by omega), hg_eq 17 (by omega)] at hf21_pow
    have hf9_pos : 0 < f 9 := lt_of_lt_of_le (by positivity) hf9
    have hf21_ge : f 9 ^ 119 ≤ f 21 := by
      have hpow : (f 9 ^ 119) ^ (2 ^ 12) ≤ f 21 ^ (2 ^ 12) := by
        calc (f 9 ^ 119) ^ (2 ^ 12) = f 9 ^ (119 * 2 ^ 12) := by rw [← pow_mul]
          _ ≤ f 9 ^ (3 ^ 12) := Nat.pow_le_pow_right hf9_pos (by norm_num)
          _ ≤ f 21 ^ (2 ^ 12) := hf21_pow
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge hpow (Nat.pow_lt_pow_left hlt (by positivity))
    have h9lt : 9 < l.length := by omega
    have h21lt : 21 < l.length := by omega
    have hlt_pade := hpade (l[9]'h9lt) (hl_mem _ (List.getElem_mem h9lt))
      (l[21]'h21lt) (hl_mem _ (List.getElem_mem h21lt))
      (by simpa [f, h9lt] using hf9)
      (by simpa [f, h9lt, h21lt] using hf_mono 9 21 (by omega) h21lt)
    simp only [f, h9lt, h21lt, ↓reduceDIte] at hf21_ge
    omega
  have hfin : A.Finite := by
    by_contra hinf
    obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf 22
    have := hfin_bound s hs_sub
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card A hfin]
  exact hfin_bound hfin.toFinset (by simp)

end TauCeti.EvertseCell
