module

public import PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# The Chen–Ruzsa Irrationality Theorem

This module proves the Chen–Ruzsa irrationality criterion for base-$\ell$ exponential-type series
whose indices are either $r$-free or squarefull ($2$-full), built on
`PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.Basic`:
* convergence of $\sum_{m} m \ell^{-m}$ (`PaperLib.Nat.summable_coe_mul_pow_neg`,
  `PaperLib.Nat.summable_mul_pow_neg_of_injective`) and geometric/linear tail bounds
  (`PaperLib.Nat.tendsto_tsum_tail_coe_mul_pow_neg`, `PaperLib.Nat.tendsto_tsum_tail_pow_neg`);
* existence of strictly increasing prime chains $p_1 < \dots < p_N$ with $p_i \nmid p_k - 1$ for
  all $i, k$ via Dirichlet's theorem on primes in arithmetic progressions
  (`PaperLib.Nat.exists_prime_list_pairwise_not_dvd_pred`);
* inductive congruence lifting modulo prime powers $p^e$ for exponential-linear combinations
  $c \ell^{By} + By + j$ (`PaperLib.Nat.exists_modEq_pow_linear_exp`);
* the main irrationality theorem in sequence, division, set, and indicator forms
  (`PaperLib.Nat.irrational_tsum_mul_pow_neg_of_isRFree_or_isSquarefull`,
  `PaperLib.Nat.irrational_tsum_div_pow_of_isRFree_or_isSquarefull`,
  `PaperLib.Nat.irrational_tsum_set_mul_pow_neg_of_isRFree_or_isSquarefull`,
  `PaperLib.Nat.irrational_tsum_indicator_mul_pow_neg_of_isRFree_or_isSquarefull`), together with
  concrete irrationality witnesses (`PaperLib.Nat.irrational_tsum_prime_mul_pow_neg_two`,
  `PaperLib.Nat.irrational_tsum_square_mul_pow_neg_two`).

## Main declarations

- `PaperLib.Nat.summable_pow_neg`, `PaperLib.Nat.summable_coe_mul_pow_neg`,
  `PaperLib.Nat.summable_mul_pow_neg_of_injective`, `PaperLib.Nat.tendsto_tsum_tail_pow_neg`,
  `PaperLib.Nat.tendsto_tsum_tail_coe_mul_pow_neg`: convergence and tail decay of base-$\ell$
  geometric and linear-geometric series for $\ell \ge 2$
- `PaperLib.Nat.exists_prime_list_pairwise_not_dvd_pred`: mutually non-dividing shifted prime
  chains
- `PaperLib.Nat.exists_modEq_pow_linear_exp`: congruence lifting modulo $p^e$ for
  $c \ell^{By} + By + j$
- `PaperLib.Nat.irrational_tsum_indicator_mul_pow_neg_of_isRFree_or_isSquarefull`,
  `PaperLib.Nat.irrational_tsum_set_mul_pow_neg_of_isRFree_or_isSquarefull`,
  `PaperLib.Nat.irrational_tsum_mul_pow_neg_of_isRFree_or_isSquarefull`,
  `PaperLib.Nat.irrational_tsum_div_pow_of_isRFree_or_isSquarefull`: the Chen–Ruzsa irrationality
  theorem
- `PaperLib.Nat.irrational_tsum_prime_mul_pow_neg_two`,
  `PaperLib.Nat.irrational_tsum_square_mul_pow_neg_two`: concrete prime and squarefull witnesses
-/

public section

namespace PaperLib.Nat

open Filter
open scoped Topology

/-! ### Series Convergence and Tail Decay -/

section Convergence

private lemma inv_natCast_lt_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : (ℓ : ℝ)⁻¹ < 1 := by
  have h1 : (1 : ℝ) < (ℓ : ℝ) := by
    exact_mod_cast (by omega : 1 < ℓ)
  exact inv_lt_one_of_one_lt₀ h1

private lemma zpow_neg_natCast_eq_inv_pow (ℓ m : ℕ) :
    (ℓ : ℝ) ^ (-(m : ℤ)) = ((ℓ : ℝ)⁻¹) ^ m := by
  rw [zpow_neg, zpow_natCast, inv_pow]

/-- For `ℓ ≥ 2`, the geometric series `∑' m : ℕ, (ℓ : ℝ) ^ (-(m : ℤ))` is summable. -/
theorem summable_pow_neg {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Summable (fun m : ℕ ↦ (ℓ : ℝ) ^ (-(m : ℤ))) := by
  have h0 : 0 ≤ (ℓ : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg ℓ)
  have hlt : (ℓ : ℝ)⁻¹ < 1 := inv_natCast_lt_one hℓ
  simpa only [← zpow_neg_natCast_eq_inv_pow] using summable_geometric_of_lt_one h0 hlt

/-- For `ℓ ≥ 2`, the series `∑' m : ℕ, (m : ℝ) * (ℓ : ℝ) ^ (-(m : ℤ))` is summable. -/
theorem summable_coe_mul_pow_neg {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Summable (fun m : ℕ ↦ (m : ℝ) * (ℓ : ℝ) ^ (-(m : ℤ))) := by
  have hnorm : ‖(ℓ : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg ℓ))]
    exact inv_natCast_lt_one hℓ
  have hsum := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  simpa only [pow_one, ← zpow_neg_natCast_eq_inv_pow] using hsum

/-- For `ℓ ≥ 2` and any injective sequence `a : ℕ → ℕ`, the series
`∑' n : ℕ, (a n : ℝ) * (ℓ : ℝ) ^ (-(a n : ℤ))` is summable. -/
theorem summable_mul_pow_neg_of_injective {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {a : ℕ → ℕ}
    (ha : Function.Injective a) :
    Summable (fun n : ℕ ↦ (a n : ℝ) * (ℓ : ℝ) ^ (-(a n : ℤ))) :=
  (summable_coe_mul_pow_neg hℓ).comp_injective ha

/-- For `ℓ ≥ 2`, the geometric tail sum `∑' j : ℕ, (ℓ : ℝ) ^ (-((j + K + 1 : ℕ) : ℤ))`
tends to `0` as `K → ∞`. -/
theorem tendsto_tsum_tail_pow_neg {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Tendsto (fun K : ℕ ↦ ∑' j : ℕ, (ℓ : ℝ) ^ (-((j + K + 1 : ℕ) : ℤ))) atTop (𝓝 0) := by
  have hsum : Summable (fun m : ℕ ↦ (ℓ : ℝ) ^ (-(m : ℤ))) := summable_pow_neg hℓ
  have heq : (fun K : ℕ ↦ ∑' j : ℕ, (ℓ : ℝ) ^ (-((j + K : ℕ) : ℤ))) =
      fun K : ℕ ↦ (∑' m : ℕ, (ℓ : ℝ) ^ (-(m : ℤ))) -
        ∑ m ∈ Finset.range K, (ℓ : ℝ) ^ (-(m : ℤ)) := by
    ext K
    exact eq_sub_of_add_eq' (hsum.sum_add_tsum_nat_add K)
  have h : Tendsto (fun K : ℕ ↦ ∑' j : ℕ, (ℓ : ℝ) ^ (-((j + K : ℕ) : ℤ))) atTop (𝓝 0) := by
    rw [heq, ← sub_self (∑' m : ℕ, (ℓ : ℝ) ^ (-(m : ℤ)))]
    exact tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
  simpa only [add_assoc] using (tendsto_add_atTop_iff_nat 1).2 h

/-- For `ℓ ≥ 2`, the tail sum
`∑' i : ℕ, (i + K + 1 : ℝ) * (ℓ : ℝ) ^ (-((i + K + 1 : ℕ) : ℤ))` tends to `0` as `K → ∞`. -/
theorem tendsto_tsum_tail_coe_mul_pow_neg {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Tendsto
      (fun K : ℕ ↦ ∑' i : ℕ, (i + K + 1 : ℝ) * (ℓ : ℝ) ^ (-((i + K + 1 : ℕ) : ℤ)))
      atTop (𝓝 0) := by
  have hsum : Summable (fun m : ℕ ↦ (m : ℝ) * (ℓ : ℝ) ^ (-(m : ℤ))) :=
    summable_coe_mul_pow_neg hℓ
  have heq : (fun K : ℕ ↦ ∑' i : ℕ, ((i + K : ℕ) : ℝ) * (ℓ : ℝ) ^ (-((i + K : ℕ) : ℤ))) =
      fun K : ℕ ↦ (∑' m : ℕ, (m : ℝ) * (ℓ : ℝ) ^ (-(m : ℤ))) -
        ∑ m ∈ Finset.range K, (m : ℝ) * (ℓ : ℝ) ^ (-(m : ℤ)) := by
    ext K
    exact eq_sub_of_add_eq' (hsum.sum_add_tsum_nat_add K)
  have h :
      Tendsto (fun K : ℕ ↦ ∑' i : ℕ, ((i + K : ℕ) : ℝ) * (ℓ : ℝ) ^ (-((i + K : ℕ) : ℤ)))
        atTop (𝓝 0) := by
    rw [heq, ← sub_self (∑' m : ℕ, (m : ℝ) * (ℓ : ℝ) ^ (-(m : ℤ)))]
    exact tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
  have h1 := (tendsto_add_atTop_iff_nat 1).2 h
  refine h1.congr fun K ↦ tsum_congr fun i ↦ ?_
  simp only [Nat.cast_add, Nat.cast_one, add_assoc]

end Convergence

/-! ### Prime Chains and Congruence Lifting -/

section CongruenceLifting

private lemma mem_le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact le_max_left x (t.foldr max 0)
    · exact (ih hxt).trans (le_max_right a (t.foldr max 0))

private lemma list_prod_pos_of_pos {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hl a List.mem_cons_self) (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))

private lemma coprime_two_mul_sub_one {Q : ℕ} (hQ : 1 ≤ Q) : Nat.Coprime (2 * Q - 1) Q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  refine Nat.dvd_one.mp ?_
  have hd1 : (2 * Q - 1).gcd Q ∣ 2 * Q - 1 := Nat.gcd_dvd_left (2 * Q - 1) Q
  have hd2 : (2 * Q - 1).gcd Q ∣ Q := Nat.gcd_dvd_right (2 * Q - 1) Q
  have hadd : (2 * Q - 1) + 1 = 2 * Q := by omega
  exact (Nat.dvd_add_right hd1).mp (hadd ▸ hd2.mul_left 2)

/-- For any `M ≥ 1` and `N : ℕ`, there exists a strictly increasing list `ps` of `N` primes
exceeding `max M 2` such that no prime in `ps` divides `M` or `q - 1` for any `q ∈ ps`. -/
theorem exists_prime_list_pairwise_not_dvd_pred (M : ℕ) (hM : 1 ≤ M) (N : ℕ) :
    ∃ ps : List ℕ, ps.length = N ∧ ps.Pairwise (· < ·) ∧
      (∀ p ∈ ps, p.Prime ∧ M < p ∧ 2 < p ∧ ¬ p ∣ M) ∧
      (∀ p ∈ ps, ∀ q ∈ ps, ¬ p ∣ (q - 1)) := by
  induction N with
  | zero =>
    exact ⟨[], rfl, List.Pairwise.nil, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | succ N ih =>
    obtain ⟨ps, hlen, hpair, hmem, hndvd⟩ := ih
    let Q : ℕ := ps.prod
    have hQ_pos : 0 < Q := list_prod_pos_of_pos fun q hq ↦ (hmem q hq).1.pos
    have hcop : Nat.Coprime (2 * Q - 1) Q := coprime_two_mul_sub_one hQ_pos
    let bound : ℕ := max (max M 2) (ps.foldr max 0)
    obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq bound hQ_pos.ne' hcop
    have hp_gt_M : M < p := (le_trans (le_max_left M 2) (le_max_left _ _)).trans_lt hp_gt
    have hp_gt_two : 2 < p := (le_trans (le_max_right M 2) (le_max_left _ _)).trans_lt hp_gt
    have hp_not_M : ¬ p ∣ M := Nat.not_dvd_of_pos_of_lt hM hp_gt_M
    have hlt_ps : ∀ q ∈ ps, q < p := fun q hq ↦
      ((mem_le_foldr_max hq).trans (le_max_right _ _)).trans_lt hp_gt
    refine ⟨ps ++ [p], by simp [hlen], ?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      exact ⟨hpair, List.pairwise_singleton _ _, fun q hq r hr ↦ by
        simp only [List.mem_singleton] at hr
        subst hr
        exact hlt_ps q hq⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx_ps | hx_p
      · exact hmem x hx_ps
      · simp only [List.mem_singleton] at hx_p
        subst hx_p
        exact ⟨hp_prime, hp_gt_M, hp_gt_two, hp_not_M⟩
    · intro x hx y hy
      rcases List.mem_append.mp hx with hx_ps | hx_p <;>
        rcases List.mem_append.mp hy with hy_ps | hy_p
      · exact hndvd x hx_ps y hy_ps
      · have hy_eq : y = p := List.mem_singleton.mp hy_p
        rw [hy_eq]
        intro hdiv
        have hx_dvd_Q : x ∣ Q := List.dvd_prod hx_ps
        have hmod_x : p ≡ 2 * Q - 1 [MOD x] := hp_mod.of_dvd hx_dvd_Q
        have hmod_succ : p + 1 ≡ (2 * Q - 1) + 1 [MOD x] := hmod_x.add_right 1
        have haddQ : (2 * Q - 1) + 1 = 2 * Q := by omega
        rw [haddQ] at hmod_succ
        have hx_dvd_2Q : x ∣ 2 * Q := hx_dvd_Q.mul_left 2
        have hx_dvd_p1 : x ∣ p + 1 :=
          Nat.modEq_zero_iff_dvd.mp (hmod_succ.trans hx_dvd_2Q.modEq_zero_nat)
        have hp_eq : p + 1 = (p - 1) + 2 := by omega
        rw [hp_eq] at hx_dvd_p1
        have hx_dvd_two : x ∣ 2 := (Nat.dvd_add_right hdiv).mp hx_dvd_p1
        have hx_le_two : x ≤ 2 := Nat.le_of_dvd (by decide) hx_dvd_two
        have hx_gt_two : 2 < x := (hmem x hx_ps).2.2.1
        omega
      · have hx_eq : x = p := List.mem_singleton.mp hx_p
        rw [hx_eq]
        intro hdiv
        have hy_gt_two : 2 < y := (hmem y hy_ps).2.2.1
        have hlt_y : y - 1 < p := by
          have := hlt_ps y hy_ps
          omega
        have hpos_y : 0 < y - 1 := by omega
        exact hpos_y.ne' (Nat.eq_zero_of_dvd_of_lt hdiv hlt_y)
      · have hx_eq : x = p := List.mem_singleton.mp hx_p
        have hy_eq : y = p := List.mem_singleton.mp hy_p
        rw [hx_eq, hy_eq]
        intro hdiv
        have hpos_p : 0 < p - 1 := by omega
        exact hpos_p.ne' (Nat.eq_zero_of_dvd_of_lt hdiv (by omega))

private lemma pow_modEq_of_modEq {ℓ B y₁ y₂ p e : ℕ} (hp : p.Prime) (hℓp : ¬ p ∣ ℓ)
    (hBp1 : p - 1 ∣ B) (he : 1 ≤ e) (hy : y₁ ≡ y₂ [MOD p ^ e]) :
    ℓ ^ (B * y₁) ≡ ℓ ^ (B * y₂) [MOD p ^ e] := by
  have hℓ_cop : Nat.Coprime ℓ (p ^ e) := (hp.coprime_iff_not_dvd.mpr hℓp).symm.pow_right e
  have htot : (p ^ e).totient = p ^ (e - 1) * (p - 1) := Nat.totient_prime_pow hp he
  have htot_dvd : (p ^ e).totient ∣ B * p ^ e := by
    rw [htot, mul_comm B]
    exact Nat.mul_dvd_mul (pow_dvd_pow p (Nat.sub_le e 1)) hBp1
  have step : ∀ a b : ℕ, a ≤ b → a ≡ b [MOD p ^ e] →
      ℓ ^ (B * b) ≡ ℓ ^ (B * a) [MOD p ^ e] := by
    intro a b hab hmod
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hab).mp hmod
    have hb_eq : b = a + p ^ e * k := by omega
    obtain ⟨t, ht⟩ := htot_dvd
    have hmul : B * b = B * a + (p ^ e).totient * (t * k) := by
      calc B * b = B * (a + p ^ e * k) := by rw [hb_eq]
        _ = B * a + (B * p ^ e) * k := by ring
        _ = B * a + (p ^ e).totient * (t * k) := by rw [ht]; ring
    have h1 : (ℓ ^ (p ^ e).totient) ^ (t * k) ≡ 1 ^ (t * k) [MOD p ^ e] :=
      (Nat.ModEq.pow_totient hℓ_cop).pow (t * k)
    conv_lhs =>
      rw [hmul, pow_add]
      rhs
      rw [pow_mul]
    simpa only [one_pow, mul_one] using (Nat.ModEq.rfl (a := ℓ ^ (B * a))).mul h1
  rcases le_total y₁ y₂ with hle | hle
  · exact (step y₁ y₂ hle hy).symm
  · exact step y₂ y₁ hle hy.symm

private lemma pow_add_mul_pow_modEq {ℓ B y u p e : ℕ} (hp : p.Prime) (hℓp : ¬ p ∣ ℓ)
    (hBp1 : p - 1 ∣ B) (_he : 1 ≤ e) :
    ℓ ^ (B * (y + u * p ^ e)) ≡ ℓ ^ (B * y) [MOD p ^ (e + 1)] := by
  have hℓ_cop : Nat.Coprime ℓ (p ^ (e + 1)) :=
    (hp.coprime_iff_not_dvd.mpr hℓp).symm.pow_right (e + 1)
  have htot : (p ^ (e + 1)).totient = p ^ e * (p - 1) :=
    Nat.totient_prime_pow hp (Nat.succ_pos e)
  obtain ⟨b, hb⟩ := hBp1
  have hmul : B * (y + u * p ^ e) = B * y + (p ^ (e + 1)).totient * (b * u) := by
    rw [htot, hb]
    ring
  have h1 : (ℓ ^ (p ^ (e + 1)).totient) ^ (b * u) ≡ 1 ^ (b * u) [MOD p ^ (e + 1)] :=
    (Nat.ModEq.pow_totient hℓ_cop).pow (b * u)
  conv_lhs =>
    rw [hmul, pow_add]
    rhs
    rw [pow_mul]
  simpa only [one_pow, mul_one] using (Nat.ModEq.rfl (a := ℓ ^ (B * y))).mul h1

/-- If `p` is prime, `p ∤ ℓ`, `p ∤ B`, `(p - 1) ∣ B`, and `1 ≤ e`, then for any `c, j, t : ℕ`
there exists `y : ℕ` such that `c * ℓ ^ (B * y) + B * y + j ≡ t [MOD p ^ e]`. -/
theorem exists_modEq_pow_linear_exp {p ℓ B c j t e : ℕ} (hp : p.Prime)
    (hℓp : ¬ p ∣ ℓ) (hBp : ¬ p ∣ B) (hBp1 : p - 1 ∣ B) (he : 1 ≤ e) :
    ∃ y : ℕ, c * ℓ ^ (B * y) + B * y + j ≡ t [MOD p ^ e] := by
  have hp_nz : NeZero p := ⟨hp.ne_zero⟩
  have hB_unit : IsUnit (B : ZMod p) :=
    (ZMod.isUnit_iff_coprime B p).mpr (hp.coprime_iff_not_dvd.mpr hBp).symm
  induction e, he using Nat.le_induction with
  | base =>
    have hℓ_cop : Nat.Coprime ℓ p := (hp.coprime_iff_not_dvd.mpr hℓp).symm
    have hflt : ℓ ^ (p - 1) ≡ 1 [MOD p] := by
      simpa only [Nat.totient_prime hp] using Nat.ModEq.pow_totient hℓ_cop
    obtain ⟨b, hb⟩ := hBp1
    let y : ℕ := ((B : ZMod p)⁻¹ * ((t : ZMod p) - c - j)).val
    refine ⟨y, ?_⟩
    have hpow : ℓ ^ (B * y) ≡ 1 [MOD p] := by
      rw [hb, mul_assoc, pow_mul]
      simpa only [one_pow] using hflt.pow (b * y)
    have hpow_z : (ℓ : ZMod p) ^ (B * y) = 1 := by
      simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpow
    have hBy_z : (B : ZMod p) * (y : ZMod p) = (t : ZMod p) - c - j := by
      dsimp only [y]
      rw [ZMod.natCast_zmod_val, ← mul_assoc, ZMod.mul_inv_of_unit _ hB_unit, one_mul]
    have hz : ((c * ℓ ^ (B * y) + B * y + j : ℕ) : ZMod p) = (t : ZMod p) := by
      push_cast
      rw [hpow_z, mul_one, hBy_z]
      ring
    rw [pow_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
  | succ e he ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨d, hd⟩ := Nat.modEq_iff_dvd.mp hy
    let u : ℕ := ((B : ZMod p)⁻¹ * (d : ZMod p)).val
    refine ⟨y + u * p ^ e, ?_⟩
    have hpow : ℓ ^ (B * (y + u * p ^ e)) ≡ ℓ ^ (B * y) [MOD p ^ (e + 1)] :=
      pow_add_mul_pow_modEq hp hℓp hBp1 he
    have hcongr1 :
        c * ℓ ^ (B * (y + u * p ^ e)) + B * (y + u * p ^ e) + j ≡
          c * ℓ ^ (B * y) + B * y + j + B * (u * p ^ e) [MOD p ^ (e + 1)] := by
      have h1 : c * ℓ ^ (B * (y + u * p ^ e)) ≡ c * ℓ ^ (B * y) [MOD p ^ (e + 1)] :=
        hpow.mul_left c
      have h2 := (h1.add_right (B * (y + u * p ^ e))).add_right j
      have hrhs : c * ℓ ^ (B * y) + B * (y + u * p ^ e) + j =
          c * ℓ ^ (B * y) + B * y + j + B * (u * p ^ e) := by ring
      simpa only [hrhs] using h2
    have hBu_z : ((d - ((B * u : ℕ) : ℤ) : ℤ) : ZMod p) = 0 := by
      push_cast
      have hu_z : (B : ZMod p) * (u : ZMod p) = (d : ZMod p) := by
        dsimp only [u]
        rw [ZMod.natCast_zmod_val, ← mul_assoc, ZMod.mul_inv_of_unit _ hB_unit, one_mul]
      rw [hu_z, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hBu_z
    have hdvd : ((p ^ (e + 1) : ℕ) : ℤ) ∣
        (t : ℤ) - ((c * ℓ ^ (B * y) + B * y + j + B * (u * p ^ e) : ℕ) : ℤ) := by
      refine ⟨k, ?_⟩
      push_cast at hd ⊢
      calc (t : ℤ) - ((c : ℤ) * (ℓ : ℤ) ^ (B * y) + (B : ℤ) * (y : ℤ) + (j : ℤ) +
              (B : ℤ) * ((u : ℤ) * (p : ℤ) ^ e))
          = ((t : ℤ) - ((c : ℤ) * (ℓ : ℤ) ^ (B * y) + (B : ℤ) * (y : ℤ) + (j : ℤ))) -
              (p : ℤ) ^ e * ((B * u : ℕ) : ℤ) := by push_cast; ring
        _ = (p : ℤ) ^ e * (d - ((B * u : ℕ) : ℤ)) := by rw [hd]; ring
        _ = (p : ℤ) ^ (e + 1) * k := by rw [hk]; ring
    exact hcongr1.trans (Nat.modEq_iff_dvd.mpr hdvd)

end CongruenceLifting

/-! ### Chen–Ruzsa Irrationality Theorem -/

section MainTheorem

private lemma exists_prime_list_gt (L N : ℕ) :
    ∃ ps : List ℕ, ps.length = N ∧ ps.Pairwise (· < ·) ∧ ∀ p ∈ ps, p.Prime ∧ L < p := by
  obtain ⟨ps, hlen, hpair, hmem, _⟩ :=
    exists_prime_list_pairwise_not_dvd_pred (max L 1) (le_max_right L 1) N
  exact ⟨ps, hlen, hpair, fun p hp ↦
    ⟨(hmem p hp).1, lt_of_le_of_lt (le_max_left L 1) (hmem p hp).2.1⟩⟩

private lemma prime_not_dvd_list_prod {p : ℕ} (hp : p.Prime) {l : List ℕ}
    (h : ∀ q ∈ l, ¬ p ∣ q) : ¬ p ∣ l.prod := by
  induction l with
  | nil =>
    rw [List.prod_nil]
    exact hp.not_dvd_one
  | cons q t ih =>
    rw [List.prod_cons]
    intro hd
    rcases hp.dvd_mul.mp hd with hq | ht
    · exact h q List.mem_cons_self hq
    · exact ih (fun x hx ↦ h x (List.mem_cons_of_mem q hx)) ht

private lemma exists_int_eq_scaled_tails {ℓ v : ℕ} (hℓ : 2 ≤ ℓ) (hv : 1 ≤ v) {u : ℤ}
    {A : Set ℕ} [DecidablePred (· ∈ A)] (hA_pos : ∀ k ∈ A, 0 < k)
    (hθ : (∑' k : ℕ, Set.indicator A (fun k ↦ (k : ℝ) * (ℓ : ℝ) ^ (-(k : ℤ))) k) =
      (u : ℝ) / (v : ℝ))
    (c m : ℕ) :
    ∃ T : ℤ, (T : ℝ) =
      (v : ℝ) * (c : ℝ) *
        (∑' j : ℕ, if c * ℓ ^ m + m + (j + 1) ∈ A then (ℓ : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) else 0) +
      (v : ℝ) *
        (∑' i : ℕ, if c * ℓ ^ m + (i + 1) ∈ A
          then ((i + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) else 0) := by
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let M : ℕ := c * ℓ ^ m
  let g : ℕ → ℝ := Set.indicator A (fun k ↦ (k : ℝ) * (ℓ : ℝ) ^ (-(k : ℤ)))
  have hg : Summable g := (summable_coe_mul_pow_neg hℓ).indicator A
  have hvθ : (v : ℝ) * (∑' k : ℕ, g k) = (u : ℝ) := by
    rw [hθ, mul_div_cancel₀ _ hv_ne]
  have h0_notMem : (0 : ℕ) ∉ A := fun h0 ↦ Nat.lt_irrefl 0 (hA_pos 0 h0)
  have hg0 : g 0 = 0 := Set.indicator_of_notMem h0_notMem _
  have hsplit :
      (∑ k ∈ Finset.range M, g (k + 1)) + ∑' i : ℕ, g (i + (M + 1)) = ∑' k : ℕ, g k := by
    have hs := hg.sum_add_tsum_nat_add (M + 1)
    rwa [Finset.sum_range_succ', hg0, add_zero] at hs
  let RTerm : ℤ := u * ((ℓ ^ M : ℕ) : ℤ) -
    ∑ k ∈ Finset.range M,
      if k + 1 ∈ A then ((v * (k + 1) * ℓ ^ (M - (k + 1)) : ℕ) : ℤ) else 0
  have hR_eq : (RTerm : ℝ) = (v : ℝ) * (ℓ : ℝ) ^ (M : ℤ) * ∑' i : ℕ, g (i + (M + 1)) := by
    have hsum_cast :
        (∑ k ∈ Finset.range M,
            if k + 1 ∈ A then (v : ℝ) * (k + 1 : ℝ) * (ℓ : ℝ) ^ (M - (k + 1)) else 0) =
          ∑ k ∈ Finset.range M, (v : ℝ) * (ℓ : ℝ) ^ (M : ℤ) * g (k + 1) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkM : k + 1 ≤ M := Finset.mem_range.mp hk
      by_cases hkA : k + 1 ∈ A
      · simp only [hkA, ↓reduceIte, g, Set.indicator_of_mem]
        have hz : (ℓ : ℝ) ^ (M : ℤ) * (ℓ : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) =
            (ℓ : ℝ) ^ (M - (k + 1)) := by
          rw [zpow_natCast, zpow_neg, zpow_natCast]
          conv_lhs => lhs; rw [← Nat.sub_add_cancel hkM, pow_add]
          rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hℓ_ne), mul_one]
        calc (v : ℝ) * (k + 1 : ℝ) * (ℓ : ℝ) ^ (M - (k + 1))
            = (v : ℝ) * ((k + 1 : ℕ) : ℝ) *
                ((ℓ : ℝ) ^ (M : ℤ) * (ℓ : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) := by
              rw [hz, Nat.cast_add, Nat.cast_one]
          _ = (v : ℝ) * (ℓ : ℝ) ^ (M : ℤ) *
                (((k + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) := by ring
      · simp only [hkA, ↓reduceIte, g, Set.indicator_of_notMem, not_false_eq_true, mul_zero]
    dsimp only [RTerm]
    push_cast
    rw [hsum_cast, ← hvθ, zpow_natCast, ← Finset.mul_sum]
    conv_lhs =>
      lhs
      rw [mul_assoc, mul_comm (∑' k : ℕ, g k) _, ← mul_assoc]
    rw [← hsplit]
    ring
  let f₁ : ℕ → ℝ := fun i ↦ if M + (i + 1) ∈ A then (M : ℝ) * (ℓ : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) else 0
  let f₂ : ℕ → ℝ :=
    fun i ↦ if M + (i + 1) ∈ A then ((i + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) else 0
  have hf₁_sum : Summable f₁ := by
    have hdom : Summable (fun i : ℕ ↦ (M : ℝ) * (ℓ : ℝ) ^ (-((i + 1 : ℕ) : ℤ))) :=
      ((summable_nat_add_iff 1).mpr (summable_pow_neg hℓ)).mul_left (M : ℝ)
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hdom
    · dsimp only [f₁]
      split_ifs <;> positivity
    · dsimp only [f₁]
      split_ifs
      · exact le_rfl
      · positivity
  have hf₂_sum : Summable f₂ := by
    have hdom : Summable (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ (-((i + 1 : ℕ) : ℤ))) :=
      (summable_nat_add_iff 1).mpr (summable_coe_mul_pow_neg hℓ)
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hdom
    · dsimp only [f₂]
      split_ifs <;> positivity
    · dsimp only [f₂]
      split_ifs
      · exact le_rfl
      · positivity
  have hterm_eq : ∀ i : ℕ, (ℓ : ℝ) ^ (M : ℤ) * g (i + (M + 1)) = f₁ i + f₂ i := by
    intro i
    have hi_eq : i + (M + 1) = M + (i + 1) := by omega
    rw [hi_eq]
    by_cases hmem : M + (i + 1) ∈ A
    · simp only [g, Set.indicator_of_mem hmem, f₁, f₂, hmem, ↓reduceIte]
      have hzpow :
          (ℓ : ℝ) ^ (M : ℤ) * (ℓ : ℝ) ^ (-((M + (i + 1) : ℕ) : ℤ)) =
            (ℓ : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hℓ_ne]
        congr 1
        push_cast
        ring
      calc (ℓ : ℝ) ^ (M : ℤ) * (((M + (i + 1) : ℕ) : ℝ) * (ℓ : ℝ) ^ (-((M + (i + 1) : ℕ) : ℤ)))
          = ((M + (i + 1) : ℕ) : ℝ) *
              ((ℓ : ℝ) ^ (M : ℤ) * (ℓ : ℝ) ^ (-((M + (i + 1) : ℕ) : ℤ))) := by ring
        _ = ((M : ℝ) + ((i + 1 : ℕ) : ℝ)) * (ℓ : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
          rw [hzpow, Nat.cast_add]
        _ = (M : ℝ) * (ℓ : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) +
              ((i + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by ring
    · simp only [g, Set.indicator_of_notMem hmem, mul_zero, f₁, f₂, hmem, ↓reduceIte, add_zero]
  have hf₁_split := hf₁_sum.sum_add_tsum_nat_add m
  let subTerm : ℤ := ∑ i ∈ Finset.range m,
    if M + (i + 1) ∈ A then ((v * c * ℓ ^ (m - (i + 1)) : ℕ) : ℤ) else 0
  have hsub_cast : (subTerm : ℝ) = (v : ℝ) * ∑ i ∈ Finset.range m, f₁ i := by
    dsimp only [subTerm]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i + 1 ≤ m := Finset.mem_range.mp hi
    by_cases hmem : M + (i + 1) ∈ A
    · simp only [hmem, ↓reduceIte, f₁]
      have hzpow :
          (ℓ : ℝ) ^ (m : ℤ) * (ℓ : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) = (ℓ : ℝ) ^ (m - (i + 1)) := by
        rw [zpow_natCast, zpow_neg, zpow_natCast]
        conv_lhs => lhs; rw [← Nat.sub_add_cancel him, pow_add]
        rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hℓ_ne), mul_one]
      dsimp only [M]
      push_cast
      calc (v : ℝ) * (c : ℝ) * (ℓ : ℝ) ^ (m - (i + 1))
          = (v : ℝ) * (c : ℝ) * ((ℓ : ℝ) ^ (m : ℤ) * (ℓ : ℝ) ^ (-((i + 1 : ℕ) : ℤ))) := by
            rw [hzpow]
        _ = (v : ℝ) * ((c : ℝ) * (ℓ : ℝ) ^ m * (ℓ : ℝ) ^ (-((i + 1 : ℕ) : ℤ))) := by
            rw [zpow_natCast]; ring
    · simp only [hmem, ↓reduceIte, f₁, mul_zero]
  have htail_f₁ :
      (v : ℝ) * ∑' j : ℕ, f₁ (j + m) =
        (v : ℝ) * (c : ℝ) *
          ∑' j : ℕ, if M + m + (j + 1) ∈ A then (ℓ : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) else 0 := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hidx : M + (j + m + 1) = M + m + (j + 1) := by omega
    dsimp only [f₁]
    rw [hidx]
    by_cases hmem : M + m + (j + 1) ∈ A
    · simp only [hmem, ↓reduceIte]
      have hzpow :
          (ℓ : ℝ) ^ (m : ℤ) * (ℓ : ℝ) ^ (-((j + m + 1 : ℕ) : ℤ)) =
            (ℓ : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hℓ_ne]
        congr 1
        push_cast
        ring
      dsimp only [M]
      push_cast
      calc (v : ℝ) * ((c : ℝ) * (ℓ : ℝ) ^ m * (ℓ : ℝ) ^ (-((j + m + 1 : ℕ) : ℤ)))
          = (v : ℝ) * (c : ℝ) * ((ℓ : ℝ) ^ (m : ℤ) * (ℓ : ℝ) ^ (-((j + m + 1 : ℕ) : ℤ))) := by
            rw [zpow_natCast]; ring
        _ = (v : ℝ) * (c : ℝ) * (ℓ : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) := by rw [hzpow]
    · simp only [hmem, ↓reduceIte, mul_zero]
  refine ⟨RTerm - subTerm, ?_⟩
  rw [Int.cast_sub RTerm subTerm, hR_eq, hsub_cast, mul_assoc (v : ℝ), ← tsum_mul_left]
  have htsum_eq : ∑' i : ℕ, (ℓ : ℝ) ^ (M : ℤ) * g (i + (M + 1)) = (∑' i, f₁ i) + ∑' i, f₂ i := by
    rw [tsum_congr hterm_eq, hf₁_sum.tsum_add hf₂_sum]
  rw [htsum_eq, ← hf₁_split, mul_add, mul_add, htail_f₁]
  ring

private lemma exists_c_crt (r ℓ K₁ : ℕ) (hℓ : 2 ≤ ℓ) :
    ∃ c D₁ : ℕ, 1 ≤ c ∧ 1 ≤ D₁ ∧ Nat.Coprime ℓ D₁ ∧
      ∃ (p q : Fin K₁ → ℕ),
        (∀ i, (p i).Prime ∧ (q i).Prime ∧ (p i) ^ r ∣ D₁ ∧ (q i) ^ 2 ∣ D₁) ∧
        (∀ i, (p i) ^ r ∣ c + (i.1 + 1) ∧ c + (i.1 + 1) ≡ q i [MOD (q i) ^ 2]) := by
  obtain ⟨ps, hlen, hpair, hmem⟩ := exists_prime_list_gt ℓ (2 * K₁)
  let primeAt : Fin (2 * K₁) → ℕ := fun idx ↦ ps[idx.1]'(by omega)
  have hprimeAt : ∀ idx, (primeAt idx).Prime ∧ ℓ < primeAt idx := fun idx ↦
    hmem (primeAt idx) (List.getElem_mem _)
  let expAt : Fin (2 * K₁) → ℕ := fun idx ↦ if idx.1 < K₁ then r else 2
  let modAt : Fin (2 * K₁) → ℕ := fun idx ↦ primeAt idx ^ expAt idx
  let remAt : Fin (2 * K₁) → ℕ := fun idx ↦
    if idx.1 < K₁ then modAt idx - (idx.1 + 1) % modAt idx
    else primeAt idx + modAt idx - (idx.1 - K₁ + 1) % modAt idx
  have hinj : ∀ {a b : Fin (2 * K₁)}, a ≠ b → primeAt a ≠ primeAt b := by
    intro a b hab
    have hlt_or : a.1 < b.1 ∨ b.1 < a.1 := lt_or_gt_of_ne (Fin.val_ne_of_ne hab)
    rcases hlt_or with hlt | hlt
    · exact ((List.pairwise_iff_getElem.mp hpair) a.1 b.1 (by omega) (by omega) hlt).ne
    · exact ((List.pairwise_iff_getElem.mp hpair) b.1 a.1 (by omega) (by omega) hlt).ne'
  have hco : (List.finRange (2 * K₁)).Pairwise (fun a b ↦ Nat.Coprime (modAt a) (modAt b)) := by
    refine (List.nodup_finRange (2 * K₁)).pairwise_of_forall_ne fun a _ b _ hab ↦ ?_
    have hcop_pq : Nat.Coprime (primeAt a) (primeAt b) :=
      (Nat.coprime_primes (hprimeAt a).1 (hprimeAt b).1).mpr (hinj hab)
    exact hcop_pq.pow (expAt a) (expAt b)
  let D₁ : ℕ := ((List.finRange (2 * K₁)).map modAt).prod
  have hmodAt_pos : ∀ idx : Fin (2 * K₁), 0 < modAt idx := fun idx ↦
    pow_pos (hprimeAt idx).1.pos _
  have hD₁_pos : 0 < D₁ := list_prod_pos_of_pos fun x hx ↦ by
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hx
    exact hmodAt_pos idx
  have hℓD₁ : Nat.Coprime ℓ D₁ := by
    refine Nat.coprime_list_prod_right_iff.mpr fun x hx ↦ ?_
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hx
    have hnotdvd : ¬ primeAt idx ∣ ℓ := Nat.not_dvd_of_pos_of_lt (by omega) (hprimeAt idx).2
    exact ((hprimeAt idx).1.coprime_iff_not_dvd.mpr hnotdvd).symm.pow_right (expAt idx)
  let crt := Nat.chineseRemainderOfList remAt modAt (List.finRange (2 * K₁)) hco
  refine ⟨crt.1 + D₁, D₁, by omega, hD₁_pos, hℓD₁,
    fun i ↦ primeAt ⟨i.1, by omega⟩, fun i ↦ primeAt ⟨K₁ + i.1, by omega⟩, ?_, ?_⟩
  · intro i
    let idx₁ : Fin (2 * K₁) := ⟨i.1, by omega⟩
    let idx₂ : Fin (2 * K₁) := ⟨K₁ + i.1, by omega⟩
    have hdvd₁ : modAt idx₁ ∣ D₁ :=
      List.dvd_prod (List.mem_map.mpr ⟨idx₁, List.mem_finRange idx₁, rfl⟩)
    have hdvd₂ : modAt idx₂ ∣ D₁ :=
      List.dvd_prod (List.mem_map.mpr ⟨idx₂, List.mem_finRange idx₂, rfl⟩)
    have hlt₁ : idx₁.1 < K₁ := i.2
    have hnot₂ : ¬ idx₂.1 < K₁ := by
      dsimp only [idx₂]
      omega
    have hexp₁ : expAt idx₁ = r := by simp only [expAt, hlt₁, ↓reduceIte]
    have hexp₂ : expAt idx₂ = 2 := by simp only [expAt, hnot₂, ↓reduceIte]
    refine ⟨(hprimeAt idx₁).1, (hprimeAt idx₂).1, ?_, ?_⟩
    · simpa only [modAt, hexp₁] using hdvd₁
    · simpa only [modAt, hexp₂] using hdvd₂
  · intro i
    let idx₁ : Fin (2 * K₁) := ⟨i.1, by omega⟩
    let idx₂ : Fin (2 * K₁) := ⟨K₁ + i.1, by omega⟩
    have hlt₁ : idx₁.1 < K₁ := i.2
    have hnot₂ : ¬ idx₂.1 < K₁ := by
      dsimp only [idx₂]
      omega
    have hcrt₁ : crt.1 + D₁ ≡ remAt idx₁ [MOD modAt idx₁] := by
      have hdvd₁ : modAt idx₁ ∣ D₁ :=
        List.dvd_prod (List.mem_map.mpr ⟨idx₁, List.mem_finRange idx₁, rfl⟩)
      have h0 := (crt.2 idx₁ (List.mem_finRange idx₁)).add hdvd₁.modEq_zero_nat
      simpa only [add_zero] using h0
    have hcrt₂ : crt.1 + D₁ ≡ remAt idx₂ [MOD modAt idx₂] := by
      have hdvd₂ : modAt idx₂ ∣ D₁ :=
        List.dvd_prod (List.mem_map.mpr ⟨idx₂, List.mem_finRange idx₂, rfl⟩)
      have h0 := (crt.2 idx₂ (List.mem_finRange idx₂)).add hdvd₂.modEq_zero_nat
      simpa only [add_zero] using h0
    have hexp₁ : modAt idx₁ = primeAt idx₁ ^ r := by simp only [modAt, expAt, hlt₁, ↓reduceIte]
    have hexp₂ : modAt idx₂ = primeAt idx₂ ^ 2 := by simp only [modAt, expAt, hnot₂, ↓reduceIte]
    constructor
    · have hrem₁ : remAt idx₁ = modAt idx₁ - (i.1 + 1) % modAt idx₁ := by
        simp only [remAt, hlt₁, ↓reduceIte]
        rfl
      have hlt_mod₁ : (i.1 + 1) % modAt idx₁ < modAt idx₁ := Nat.mod_lt _ (hmodAt_pos idx₁)
      have hadd₁ : remAt idx₁ + (i.1 + 1) % modAt idx₁ = modAt idx₁ := by
        rw [hrem₁]
        omega
      have hmod_step : crt.1 + D₁ + (i.1 + 1) ≡ 0 [MOD modAt idx₁] := by
        have h1 := hcrt₁.add (Nat.mod_modEq (i.1 + 1) (modAt idx₁)).symm
        rw [hadd₁] at h1
        exact h1.trans Nat.modulus_modEq_zero
      rw [← hexp₁]
      exact Nat.modEq_zero_iff_dvd.mp hmod_step
    · have hidx_sub : idx₂.1 - K₁ + 1 = i.1 + 1 := by
        dsimp only [idx₂]
        omega
      have hrem₂ : remAt idx₂ = primeAt idx₂ + modAt idx₂ - (i.1 + 1) % modAt idx₂ := by
        simp only [remAt, hnot₂, ↓reduceIte, hidx_sub]
      have hlt_mod₂ : (i.1 + 1) % modAt idx₂ < modAt idx₂ := Nat.mod_lt _ (hmodAt_pos idx₂)
      have hadd₂ : remAt idx₂ + (i.1 + 1) % modAt idx₂ = primeAt idx₂ + modAt idx₂ := by
        rw [hrem₂]
        omega
      have hmod_step : crt.1 + D₁ + (i.1 + 1) ≡ primeAt idx₂ [MOD modAt idx₂] := by
        have h1 := hcrt₂.add (Nat.mod_modEq (i.1 + 1) (modAt idx₂)).symm
        rw [hadd₂] at h1
        exact h1.trans Nat.add_modEq_right
      rwa [← hexp₂]

private lemma exists_m_crt (r ℓ c D₁ K₂ : ℕ) (hr : 2 ≤ r) (hℓ : 2 ≤ ℓ) (hD₁ : 1 ≤ D₁) :
    ∃ m : ℕ, 1 ≤ m ∧ D₁.totient ∣ m ∧
      ∃ (p' q' : Fin K₂ → ℕ),
        (∀ j, (p' j).Prime ∧ (q' j).Prime) ∧
        (∀ j, (p' j) ^ r ∣ c * ℓ ^ m + m + (j.1 + 1) ∧
          c * ℓ ^ m + m + (j.1 + 1) ≡ q' j [MOD (q' j) ^ 2]) := by
  have htot_pos : 1 ≤ D₁.totient := Nat.totient_pos.mpr hD₁
  let M₀ : ℕ := ℓ * D₁.totient
  have hM₀ : 1 ≤ M₀ := Nat.mul_pos (by omega) htot_pos
  obtain ⟨ps, hlen, hpair, hmem, hndvd⟩ :=
    exists_prime_list_pairwise_not_dvd_pred M₀ hM₀ (2 * K₂)
  let B : ℕ := M₀ * (ps.map (· - 1)).prod
  have hB_pos : 1 ≤ B := by
    refine Nat.mul_pos hM₀ (list_prod_pos_of_pos fun x hx ↦ ?_)
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hx
    have hP2 := (hmem P hP).2.2.1
    omega
  have hD₁_dvd_B : D₁.totient ∣ B := (dvd_mul_left D₁.totient ℓ).trans (dvd_mul_right M₀ _)
  have hP_props : ∀ P ∈ ps, P.Prime ∧ ¬ P ∣ ℓ ∧ ¬ P ∣ B ∧ P - 1 ∣ B := by
    intro P hP
    obtain ⟨hPp, hPM, _, hP_not_M₀⟩ := hmem P hP
    have hP_not_ℓ : ¬ P ∣ ℓ := by
      have hℓ_le : ℓ ≤ M₀ := Nat.le_mul_of_pos_right ℓ htot_pos
      exact Nat.not_dvd_of_pos_of_lt (by omega) (lt_of_le_of_lt hℓ_le hPM)
    have hP_not_prod : ¬ P ∣ (ps.map (· - 1)).prod := by
      refine prime_not_dvd_list_prod hPp fun x hx ↦ ?_
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hx
      exact hndvd P hP Q hQ
    have hP_not_B : ¬ P ∣ B := by
      intro hd
      rcases hPp.dvd_mul.mp hd with h1 | h2
      · exact hP_not_M₀ h1
      · exact hP_not_prod h2
    have hP1_dvd_B : P - 1 ∣ B :=
      (List.dvd_prod (List.mem_map.mpr ⟨P, hP, rfl⟩)).trans (dvd_mul_left _ M₀)
    exact ⟨hPp, hP_not_ℓ, hP_not_B, hP1_dvd_B⟩
  let primeAt : Fin (2 * K₂) → ℕ := fun idx ↦ ps[idx.1]'(by omega)
  let expAt : Fin (2 * K₂) → ℕ := fun idx ↦ if idx.1 < K₂ then r else 2
  let modAt : Fin (2 * K₂) → ℕ := fun idx ↦ primeAt idx ^ expAt idx
  let jAt : Fin (2 * K₂) → ℕ := fun idx ↦ if idx.1 < K₂ then idx.1 + 1 else idx.1 - K₂ + 1
  let tAt : Fin (2 * K₂) → ℕ := fun idx ↦ if idx.1 < K₂ then 0 else primeAt idx
  have hy_ex : ∀ idx : Fin (2 * K₂),
      ∃ y : ℕ, c * ℓ ^ (B * y) + B * y + jAt idx ≡ tAt idx [MOD modAt idx] := by
    intro idx
    obtain ⟨hPp, hP_not_ℓ, hP_not_B, hP1_dvd_B⟩ := hP_props (primeAt idx) (List.getElem_mem _)
    have hexp_ge : 1 ≤ expAt idx := by
      dsimp only [expAt]
      split_ifs <;> omega
    exact exists_modEq_pow_linear_exp hPp hP_not_ℓ hP_not_B hP1_dvd_B hexp_ge
  let yAt : Fin (2 * K₂) → ℕ := fun idx ↦ Classical.choose (hy_ex idx)
  have hyAt_spec : ∀ idx : Fin (2 * K₂),
      c * ℓ ^ (B * yAt idx) + B * yAt idx + jAt idx ≡ tAt idx [MOD modAt idx] :=
    fun idx ↦ Classical.choose_spec (hy_ex idx)
  have hinj : ∀ {a b : Fin (2 * K₂)}, a ≠ b → primeAt a ≠ primeAt b := by
    intro a b hab
    have hlt_or : a.1 < b.1 ∨ b.1 < a.1 := lt_or_gt_of_ne (Fin.val_ne_of_ne hab)
    rcases hlt_or with hlt | hlt
    · exact ((List.pairwise_iff_getElem.mp hpair) a.1 b.1 (by omega) (by omega) hlt).ne
    · exact ((List.pairwise_iff_getElem.mp hpair) b.1 a.1 (by omega) (by omega) hlt).ne'
  have hco : (List.finRange (2 * K₂)).Pairwise (fun a b ↦ Nat.Coprime (modAt a) (modAt b)) := by
    refine (List.nodup_finRange (2 * K₂)).pairwise_of_forall_ne fun a _ b _ hab ↦ ?_
    have hp_a := (hP_props (primeAt a) (List.getElem_mem _)).1
    have hp_b := (hP_props (primeAt b) (List.getElem_mem _)).1
    exact ((Nat.coprime_primes hp_a hp_b).mpr (hinj hab)).pow (expAt a) (expAt b)
  let D₂ : ℕ := ((List.finRange (2 * K₂)).map modAt).prod
  have hD₂_pos : 0 < D₂ := list_prod_pos_of_pos fun x hx ↦ by
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hx
    exact pow_pos (hP_props (primeAt idx) (List.getElem_mem _)).1.pos _
  let crt := Nat.chineseRemainderOfList yAt modAt (List.finRange (2 * K₂)) hco
  let y : ℕ := crt.1 + D₂
  let m : ℕ := B * y
  have hy_pos : 1 ≤ y := by omega
  have hm_pos : 1 ≤ m := Nat.mul_pos hB_pos hy_pos
  have hm_congr : ∀ idx : Fin (2 * K₂),
      c * ℓ ^ m + m + jAt idx ≡ tAt idx [MOD modAt idx] := by
    intro idx
    have hy_mod : y ≡ yAt idx [MOD modAt idx] := by
      have hdvd : modAt idx ∣ D₂ :=
        List.dvd_prod (List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩)
      have h0 := (crt.2 idx (List.mem_finRange idx)).add hdvd.modEq_zero_nat
      simpa only [add_zero] using h0
    obtain ⟨hPp, hP_not_ℓ, _, hP1_dvd_B⟩ := hP_props (primeAt idx) (List.getElem_mem _)
    have hexp_ge : 1 ≤ expAt idx := by
      dsimp only [expAt]
      split_ifs <;> omega
    have hpow : ℓ ^ (B * y) ≡ ℓ ^ (B * yAt idx) [MOD modAt idx] :=
      pow_modEq_of_modEq hPp hP_not_ℓ hP1_dvd_B hexp_ge hy_mod
    have hBy : B * y ≡ B * yAt idx [MOD modAt idx] := hy_mod.mul_left B
    have hcomb := ((hpow.mul_left c).add hBy).add_right (jAt idx)
    exact hcomb.trans (hyAt_spec idx)
  refine ⟨m, hm_pos, hD₁_dvd_B.trans (dvd_mul_right B y),
    fun j ↦ primeAt ⟨j.1, by omega⟩, fun j ↦ primeAt ⟨K₂ + j.1, by omega⟩, ?_, ?_⟩
  · intro j
    exact ⟨(hP_props _ (List.getElem_mem _)).1, (hP_props _ (List.getElem_mem _)).1⟩
  · intro j
    let idx₁ : Fin (2 * K₂) := ⟨j.1, by omega⟩
    let idx₂ : Fin (2 * K₂) := ⟨K₂ + j.1, by omega⟩
    have hlt₁ : idx₁.1 < K₂ := j.2
    have hnot₂ : ¬ idx₂.1 < K₂ := by
      dsimp only [idx₂]
      omega
    have h1 := hm_congr idx₁
    have h2 := hm_congr idx₂
    have hj₁ : jAt idx₁ = j.1 + 1 := by
      simp only [jAt, hlt₁, ↓reduceIte]
      rfl
    have ht₁ : tAt idx₁ = 0 := by simp only [tAt, hlt₁, ↓reduceIte]
    have hm₁ : modAt idx₁ = primeAt idx₁ ^ r := by simp only [modAt, expAt, hlt₁, ↓reduceIte]
    have hj₂ : jAt idx₂ = j.1 + 1 := by
      simp only [jAt, hnot₂, ↓reduceIte]
      dsimp only [idx₂]
      omega
    have ht₂ : tAt idx₂ = primeAt idx₂ := by simp only [tAt, hnot₂, ↓reduceIte]
    have hm₂ : modAt idx₂ = primeAt idx₂ ^ 2 := by simp only [modAt, expAt, hnot₂, ↓reduceIte]
    rw [hj₁, ht₁, hm₁] at h1
    rw [hj₂, ht₂, hm₂] at h2
    exact ⟨Nat.modEq_zero_iff_dvd.mp h1, h2⟩

/-- **Chen–Ruzsa Irrationality Theorem (indicator form)**: for `r ≥ 2`, `ℓ ≥ 2`, and an
infinite set `A` of positive integers each either `r`-free or squarefull (`2`-full), the series
`∑' m : ℕ, Set.indicator A (fun k ↦ (k : ℝ) * (ℓ : ℝ) ^ (-(k : ℤ))) m` is irrational. -/
theorem irrational_tsum_indicator_mul_pow_neg_of_isRFree_or_isSquarefull {r ℓ : ℕ}
    (hr : 2 ≤ r) (hℓ : 2 ≤ ℓ) (A : Set ℕ) (hA_inf : A.Infinite)
    (hA_pos : ∀ m ∈ A, 0 < m) (hA_mem : ∀ m ∈ A, IsRFree r m ∨ IsRFull 2 m) :
    Irrational (∑' m : ℕ, Set.indicator A (fun k ↦ (k : ℝ) * (ℓ : ℝ) ^ (-(k : ℤ))) m) := by
  classical
  intro ⟨q, hq⟩
  have hθ :
      (∑' k : ℕ, Set.indicator A (fun k ↦ (k : ℝ) * (ℓ : ℝ) ^ (-(k : ℤ))) k) =
        (q.num : ℝ) / (q.den : ℝ) := by
    rw [← hq, Rat.cast_def]
  have hv : 1 ≤ q.den := q.pos
  obtain ⟨K₁, hK₁⟩ :=
    ((tendsto_tsum_tail_coe_mul_pow_neg hℓ).const_mul (q.den : ℝ)).eventually
      (gt_mem_nhds (show (q.den : ℝ) * 0 < 1 / 2 by norm_num)) |>.exists
  obtain ⟨c, D₁, hc_pos, hD₁_pos, hℓD₁, p, q', hpq_prop, hc_mod⟩ := exists_c_crt r ℓ K₁ hℓ
  obtain ⟨K₂, hK₂⟩ :=
    ((tendsto_tsum_tail_pow_neg hℓ).const_mul ((q.den : ℝ) * (c : ℝ))).eventually
      (gt_mem_nhds (show (q.den : ℝ) * (c : ℝ) * 0 < 1 / 2 by norm_num)) |>.exists
  obtain ⟨m, _hm_pos, hD₁_dvd_m, p', q'', hp'q''_prime, hm_mod⟩ :=
    exists_m_crt r ℓ c D₁ K₂ hr hℓ hD₁_pos
  have hℓm_D₁ : ℓ ^ m ≡ 1 [MOD D₁] := by
    obtain ⟨k, hk⟩ := hD₁_dvd_m
    rw [hk, pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hℓD₁).pow k
  have hnotA₁ : ∀ i < K₁, c * ℓ ^ m + (i + 1) ∉ A := by
    intro i hi hmem
    let idx : Fin K₁ := ⟨i, hi⟩
    obtain ⟨hp_prime, hq_prime, hp_dvd_D₁, hq_dvd_D₁⟩ := hpq_prop idx
    obtain ⟨hc_p, hc_q⟩ := hc_mod idx
    have hℓm_p : ℓ ^ m ≡ 1 [MOD p idx ^ r] := hℓm_D₁.of_dvd hp_dvd_D₁
    have hℓm_q : ℓ ^ m ≡ 1 [MOD q' idx ^ 2] := hℓm_D₁.of_dvd hq_dvd_D₁
    have hdiv_p : p idx ^ r ∣ c * ℓ ^ m + (i + 1) := by
      have hmod : c * ℓ ^ m + (i + 1) ≡ c + (i + 1) [MOD p idx ^ r] := by
        simpa only [mul_one] using (hℓm_p.mul_left c).add_right (i + 1)
      exact Nat.modEq_zero_iff_dvd.mp (hmod.trans hc_p.modEq_zero_nat)
    have hmod_q : c * ℓ ^ m + (i + 1) ≡ q' idx [MOD q' idx ^ 2] := by
      have hmod : c * ℓ ^ m + (i + 1) ≡ c + (i + 1) [MOD q' idx ^ 2] := by
        simpa only [mul_one] using (hℓm_q.mul_left c).add_right (i + 1)
      exact hmod.trans hc_q
    obtain ⟨hnfree, hnfull⟩ :=
      not_isRFree_and_not_isSquarefull_of_modEq hp_prime hq_prime hdiv_p hmod_q
    rcases hA_mem _ hmem with hfree | hfull
    · exact hnfree hfree
    · exact hnfull hfull
  have hnotA₂ : ∀ j < K₂, c * ℓ ^ m + m + (j + 1) ∉ A := by
    intro j hj hmem
    let idx : Fin K₂ := ⟨j, hj⟩
    obtain ⟨hp_prime, hq_prime⟩ := hp'q''_prime idx
    obtain ⟨hdiv_p, hmod_q⟩ := hm_mod idx
    obtain ⟨hnfree, hnfull⟩ :=
      not_isRFree_and_not_isSquarefull_of_modEq hp_prime hq_prime hdiv_p hmod_q
    rcases hA_mem _ hmem with hfree | hfull
    · exact hnfree hfree
    · exact hnfull hfull
  obtain ⟨T, hT⟩ := exists_int_eq_scaled_tails hℓ hv hA_pos hθ c m
  let S₁ : ℕ → ℝ :=
    fun j ↦ if c * ℓ ^ m + m + (j + 1) ∈ A then (ℓ : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) else 0
  let S₂ : ℕ → ℝ := fun i ↦
    if c * ℓ ^ m + (i + 1) ∈ A then ((i + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) else 0
  have hS₁_sum : Summable S₁ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp [S₁]; split_ifs <;> positivity)
      (fun _ ↦ by dsimp [S₁]; split_ifs <;> [exact le_rfl; positivity])
      ((summable_nat_add_iff 1).mpr (summable_pow_neg hℓ))
  have hS₂_sum : Summable S₂ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp [S₂]; split_ifs <;> positivity)
      (fun _ ↦ by dsimp [S₂]; split_ifs <;> [exact le_rfl; positivity])
      ((summable_nat_add_iff 1).mpr (summable_coe_mul_pow_neg hℓ))
  have hT_pos : 0 < (T : ℝ) := by
    obtain ⟨k, hkA, hk_gt⟩ := Set.infinite_iff_exists_gt.mp hA_inf (c * ℓ ^ m)
    let i₀ : ℕ := k - c * ℓ ^ m - 1
    have hi₀_eq : c * ℓ ^ m + (i₀ + 1) = k := by omega
    have hS₂_pos : 0 < ∑' i : ℕ, S₂ i := by
      refine hS₂_sum.tsum_pos (fun _ ↦ by dsimp [S₂]; split_ifs <;> positivity) i₀ ?_
      dsimp only [S₂]
      rw [hi₀_eq]
      simp only [hkA, ↓reduceIte]
      positivity
    have hS₁_nonneg : 0 ≤ ∑' j : ℕ, S₁ j :=
      tsum_nonneg fun _ ↦ by dsimp [S₁]; split_ifs <;> positivity
    have hv_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr hv
    have hvc_nonneg : (0 : ℝ) ≤ (q.den : ℝ) * (c : ℝ) := by positivity
    rw [hT]
    linarith [mul_nonneg hvc_nonneg hS₁_nonneg, mul_pos hv_pos hS₂_pos]
  have hT_ge_one : (1 : ℝ) ≤ (T : ℝ) := by
    have hT_int_pos : (0 : ℤ) < T := Int.cast_lt.mp (by simpa only [Int.cast_zero] using hT_pos)
    exact_mod_cast (by omega : (1 : ℤ) ≤ T)
  have hS₁_le :
      ∑' j : ℕ, S₁ j ≤ ∑' j : ℕ, (ℓ : ℝ) ^ (-((j + K₂ + 1 : ℕ) : ℤ)) := by
    rw [← hS₁_sum.sum_add_tsum_nat_add K₂]
    have hzero : ∑ j ∈ Finset.range K₂, S₁ j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      dsimp only [S₁]
      simp only [hnotA₂ j (Finset.mem_range.mp hj), ↓reduceIte]
    rw [hzero, zero_add]
    have htail_sum : Summable (fun j : ℕ ↦ (ℓ : ℝ) ^ (-((j + K₂ + 1 : ℕ) : ℤ))) := by
      simpa only [add_assoc] using (summable_nat_add_iff (K₂ + 1)).mpr (summable_pow_neg hℓ)
    refine Summable.tsum_le_tsum (fun j ↦ ?_) ((summable_nat_add_iff K₂).mpr hS₁_sum) htail_sum
    dsimp only [S₁]
    split_ifs
    · simp only [add_assoc]
      exact le_rfl
    · positivity
  have hS₂_le :
      ∑' i : ℕ, S₂ i ≤
        ∑' i : ℕ, (i + K₁ + 1 : ℝ) * (ℓ : ℝ) ^ (-((i + K₁ + 1 : ℕ) : ℤ)) := by
    rw [← hS₂_sum.sum_add_tsum_nat_add K₁]
    have hzero : ∑ i ∈ Finset.range K₁, S₂ i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      dsimp only [S₂]
      simp only [hnotA₁ i (Finset.mem_range.mp hi), ↓reduceIte]
    rw [hzero, zero_add]
    have htail_sum :
        Summable (fun i : ℕ ↦ (i + K₁ + 1 : ℝ) * (ℓ : ℝ) ^ (-((i + K₁ + 1 : ℕ) : ℤ))) := by
      refine ((summable_nat_add_iff (K₁ + 1)).mpr (summable_coe_mul_pow_neg hℓ)).congr fun i ↦ ?_
      simp only [Nat.cast_add, Nat.cast_one, add_assoc]
    refine Summable.tsum_le_tsum (fun i ↦ ?_) ((summable_nat_add_iff K₁).mpr hS₂_sum) htail_sum
    dsimp only [S₂]
    split_ifs
    · simp only [Nat.cast_add, Nat.cast_one, add_assoc]
      exact le_rfl
    · positivity
  have hT_lt_one : (T : ℝ) < 1 := by
    rw [hT]
    have h1 : (q.den : ℝ) * (c : ℝ) * ∑' j : ℕ, S₁ j < 1 / 2 :=
      (mul_le_mul_of_nonneg_left hS₁_le (by positivity)).trans_lt hK₂
    have h2 : (q.den : ℝ) * ∑' i : ℕ, S₂ i < 1 / 2 :=
      (mul_le_mul_of_nonneg_left hS₂_le (Nat.cast_nonneg _)).trans_lt hK₁
    linarith
  linarith

/-- **Chen–Ruzsa Irrationality Theorem (set form)**: for `r ≥ 2`, `ℓ ≥ 2`, and an infinite set
`A` of positive integers each either `r`-free or squarefull (`2`-full), the series
`∑' m : A, ((m : ℕ) : ℝ) * (ℓ : ℝ) ^ (-((m : ℕ) : ℤ))` is irrational. -/
theorem irrational_tsum_set_mul_pow_neg_of_isRFree_or_isSquarefull {r ℓ : ℕ}
    (hr : 2 ≤ r) (hℓ : 2 ≤ ℓ) (A : Set ℕ) (hA_inf : A.Infinite)
    (hA_pos : ∀ m ∈ A, 0 < m) (hA_mem : ∀ m ∈ A, IsRFree r m ∨ IsRFull 2 m) :
    Irrational (∑' m : A, ((m : ℕ) : ℝ) * (ℓ : ℝ) ^ (-((m : ℕ) : ℤ))) := by
  rw [tsum_subtype A (fun k : ℕ ↦ (k : ℝ) * (ℓ : ℝ) ^ (-(k : ℤ)))]
  exact irrational_tsum_indicator_mul_pow_neg_of_isRFree_or_isSquarefull
    hr hℓ A hA_inf hA_pos hA_mem

/-- **Chen–Ruzsa Irrationality Theorem**: for `r ≥ 2`, `ℓ ≥ 2`, and an injective sequence
`a : ℕ → ℕ` of positive integers each either `r`-free or squarefull (`2`-full), the series
`∑' n : ℕ, (a n : ℝ) * (ℓ : ℝ) ^ (-(a n : ℤ))` is irrational. -/
theorem irrational_tsum_mul_pow_neg_of_isRFree_or_isSquarefull {r ℓ : ℕ}
    (hr : 2 ≤ r) (hℓ : 2 ≤ ℓ) {a : ℕ → ℕ} (ha_inj : Function.Injective a)
    (ha_pos : ∀ n, 0 < a n) (ha_mem : ∀ n, IsRFree r (a n) ∨ IsRFull 2 (a n)) :
    Irrational (∑' n : ℕ, (a n : ℝ) * (ℓ : ℝ) ^ (-(a n : ℤ))) := by
  have heq :
      ∑' n : ℕ, (a n : ℝ) * (ℓ : ℝ) ^ (-(a n : ℤ)) =
        ∑' m : Set.range a, ((m : ℕ) : ℝ) * (ℓ : ℝ) ^ (-((m : ℕ) : ℤ)) :=
    (Equiv.ofInjective a ha_inj).tsum_eq
      (fun m : Set.range a ↦ ((m : ℕ) : ℝ) * (ℓ : ℝ) ^ (-((m : ℕ) : ℤ)))
  rw [heq]
  refine irrational_tsum_set_mul_pow_neg_of_isRFree_or_isSquarefull
    hr hℓ (Set.range a) (Set.infinite_range_of_injective ha_inj) ?_ ?_
  · rintro _ ⟨n, rfl⟩
    exact ha_pos n
  · rintro _ ⟨n, rfl⟩
    exact ha_mem n

/-- **Chen–Ruzsa Irrationality Theorem (division form)**: for `r ≥ 2`, `ℓ ≥ 2`, and an injective
sequence `a : ℕ → ℕ` of positive integers each either `r`-free or squarefull (`2`-full), the
series `∑' n : ℕ, (a n : ℝ) / (ℓ : ℝ) ^ (a n)` is irrational. -/
theorem irrational_tsum_div_pow_of_isRFree_or_isSquarefull {r ℓ : ℕ}
    (hr : 2 ≤ r) (hℓ : 2 ≤ ℓ) {a : ℕ → ℕ} (ha_inj : Function.Injective a)
    (ha_pos : ∀ n, 0 < a n) (ha_mem : ∀ n, IsRFree r (a n) ∨ IsRFull 2 (a n)) :
    Irrational (∑' n : ℕ, (a n : ℝ) / (ℓ : ℝ) ^ (a n)) := by
  have heq :
      (∑' n : ℕ, (a n : ℝ) / (ℓ : ℝ) ^ (a n)) =
        ∑' n : ℕ, (a n : ℝ) * (ℓ : ℝ) ^ (-(a n : ℤ)) := by
    refine tsum_congr fun n ↦ ?_
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
  rw [heq]
  exact irrational_tsum_mul_pow_neg_of_isRFree_or_isSquarefull hr hℓ ha_inj ha_pos ha_mem

end MainTheorem

/-! ### Witnesses -/

section Witnesses

/-- Witness: the prime binary series
`∑' p : Nat.Primes, ((p : ℕ) : ℝ) * (2 : ℝ) ^ (-((p : ℕ) : ℤ))` is irrational. -/
theorem irrational_tsum_prime_mul_pow_neg_two :
    Irrational (∑' p : Nat.Primes, ((p : ℕ) : ℝ) * (2 : ℝ) ^ (-((p : ℕ) : ℤ))) := by
  let e : Nat.Primes ≃ ({p : ℕ | p.Prime} : Set ℕ) :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  have heq :
      (∑' p : Nat.Primes, ((p : ℕ) : ℝ) * (2 : ℝ) ^ (-((p : ℕ) : ℤ))) =
        ∑' m : ({p : ℕ | p.Prime} : Set ℕ), ((m : ℕ) : ℝ) * (2 : ℝ) ^ (-((m : ℕ) : ℤ)) :=
    (e.tsum_eq fun m : ({p : ℕ | p.Prime} : Set ℕ) ↦
      ((m : ℕ) : ℝ) * (2 : ℝ) ^ (-((m : ℕ) : ℤ))).symm
  rw [heq]
  refine irrational_tsum_set_mul_pow_neg_of_isRFree_or_isSquarefull
    le_rfl le_rfl {p : ℕ | p.Prime} Nat.infinite_setOfPred_prime ?_ ?_
  · intro p hp
    exact (Set.mem_ofPred_eq.mp hp).pos
  · intro p hp
    exact Or.inl (isRFree_prime (Set.mem_ofPred_eq.mp hp) le_rfl)

/-- Witness: the square binary series
`∑' n : ℕ, (((n + 1) ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-((((n + 1) ^ 2 : ℕ) : ℤ)))` is irrational. -/
theorem irrational_tsum_square_mul_pow_neg_two :
    Irrational (∑' n : ℕ, (((n + 1) ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-((((n + 1) ^ 2 : ℕ) : ℤ)))) := by
  refine irrational_tsum_mul_pow_neg_of_isRFree_or_isSquarefull (r := 2) (ℓ := 2)
    le_rfl le_rfl (a := fun n ↦ (n + 1) ^ 2) ?_ (fun n ↦ Nat.pow_pos (Nat.succ_pos n)) ?_
  · intro m n hmn
    have hsq : (m + 1) ^ 2 = (n + 1) ^ 2 := hmn
    nlinarith
  · intro n
    refine Or.inr ?_
    rw [isRFull_iff]
    intro p hp hpdvd
    exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpdvd) 2

end Witnesses

end PaperLib.Nat
