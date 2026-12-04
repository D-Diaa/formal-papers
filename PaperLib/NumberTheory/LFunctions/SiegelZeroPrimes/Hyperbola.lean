module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.Analytic.PolyaVinogradov
import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
import PaperLib.NumberTheory.LFunctions.LandauSiegel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate

/-!
# Dirichlet Convolution $1 * \chi$ and Hyperbola Asymptotics at a Siegel Zero

This module develops the real-variable Dirichlet hyperbola infrastructure underlying the
Heath-Brown / Germán–Kátai prime-sum bound at a real Siegel zero $\beta \in (1/2, 1)$ of a
primitive quadratic nonprincipal Dirichlet character $\chi$ modulo $q \ge 3$:

1. **The Dirichlet convolution $1 * \chi$** (`DirichletCharacter.dirichletConvOne`):
   $(1 * \chi)(n) = \sum_{d \mid n} \chi(d)$ is multiplicative on coprime arguments, real and
   nonnegative when $\chi$ is quadratic, satisfies $(1 * \chi)(1) = 1$, and satisfies
   $(1 * \chi)(p m) \ge (1 * \chi)(m)$ whenever $p$ is prime with $\chi(p) = 1$ and $m \ge 1$,
   together with a $q = 3$ non-vacuity witness (`exists_dirichletConvOne_witness_mod_three`).
2. **Real-variable Euler–Maclaurin summation**: quantitative error bound for
   $\sum_{b \le M} b^{-\beta} = M^{1 - \beta} / (1 - \beta) + C(\beta) + O(M^{-\beta})$.
3. **Pólya–Vinogradov Abel summation**: tail and truncation estimate
   `DirichletCharacter.norm_LFunction_real_sub_sum_le` for $\chi.LFunction (\sigma : \mathbb{C})$
   at real $\sigma > 0$.
4. **Dirichlet hyperbola asymptotic**: the weighted sum
   `DirichletCharacter.convBetaSum χ β Y` $= \sum_{1 \le n \le Y} \mathrm{Re}((1 * \chi)(n))\,
   n^{-\beta}$, its positivity lower bound `DirichletCharacter.one_le_convBetaSum`, and its
   quantitative main-term asymptotic `DirichletCharacter.abs_convBetaSum_sub_main_le` when
   `χ.LFunction (β : ℂ) = 0`.

## Main declarations

* `DirichletCharacter.dirichletConvOne`, `DirichletCharacter.dirichletConvOne_def`,
  `DirichletCharacter.dirichletConvOne_zero`, `DirichletCharacter.dirichletConvOne_one`,
  `DirichletCharacter.dirichletConvOne_mul_of_coprime`,
  `DirichletCharacter.dirichletConvOne_im_eq_zero_of_isQuadratic`,
  `DirichletCharacter.dirichletConvOne_nonneg_of_isQuadratic`,
  `DirichletCharacter.dirichletConvOne_le_mul_prime_of_apply_eq_one`,
  `DirichletCharacter.exists_dirichletConvOne_witness_mod_three`.
* `DirichletCharacter.norm_LFunction_real_sub_sum_le`.
* `DirichletCharacter.convBetaSum`, `DirichletCharacter.convBetaSum_def`,
  `DirichletCharacter.one_le_convBetaSum`, `DirichletCharacter.abs_convBetaSum_sub_main_le`.
-/

@[expose] public section

open Complex Real Filter Finset MeasureTheory
open scoped Topology

namespace DirichletCharacter

/-! ### Section 1: The Dirichlet convolution $1 * \chi$ -/

/-- The Dirichlet convolution $(1 * \chi)(n) = \sum_{d \mid n} \chi(d)$ of the constant function
$1$ with a complex Dirichlet character $\chi$ modulo $q$. -/
noncomputable def dirichletConvOne (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, χ d

/-- Definitional expansion of `dirichletConvOne`. -/
theorem dirichletConvOne_def (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) :
    dirichletConvOne q χ n = ∑ d ∈ n.divisors, χ d := rfl

/-- At `n = 0`, `dirichletConvOne q χ 0 = 0`. -/
@[simp]
theorem dirichletConvOne_zero (q : ℕ) (χ : DirichletCharacter ℂ q) :
    dirichletConvOne q χ 0 = 0 := by simp [dirichletConvOne]

/-- At `n = 1`, `dirichletConvOne q χ 1 = 1`. -/
@[simp]
theorem dirichletConvOne_one (q : ℕ) (χ : DirichletCharacter ℂ q) :
    dirichletConvOne q χ 1 = 1 := by simp [dirichletConvOne]

private lemma dirichletConvOne_eq_zetaMul {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    dirichletConvOne q χ n = χ.zetaMul n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [dirichletConvOne_def, zetaMul, ArithmeticFunction.coe_zeta_mul_apply]
    exact Finset.sum_congr rfl fun d hd ↦
      χ.apply_eq_toArithmeticFunction_apply (Nat.pos_of_mem_divisors hd).ne'

/-- `dirichletConvOne q χ` is multiplicative on coprime natural numbers. -/
theorem dirichletConvOne_mul_of_coprime {q : ℕ} (χ : DirichletCharacter ℂ q) {m n : ℕ}
    (hcop : m.Coprime n) :
    dirichletConvOne q χ (m * n) = dirichletConvOne q χ m * dirichletConvOne q χ n := by
  simp only [dirichletConvOne_eq_zetaMul]
  exact χ.isMultiplicative_zetaMul.map_mul_of_coprime hcop

/-- For any quadratic complex Dirichlet character `χ`, `dirichletConvOne q χ n` has zero imaginary
part for every `n : ℕ`. -/
theorem dirichletConvOne_im_eq_zero_of_isQuadratic {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsQuadratic) (n : ℕ) : (dirichletConvOne q χ n).im = 0 := by
  rw [dirichletConvOne_def, Complex.im_sum]
  exact Finset.sum_eq_zero fun d _ ↦ im_apply_eq_zero_of_isQuadratic hχ d

/-- For any quadratic complex Dirichlet character `χ`, the real part of `dirichletConvOne q χ n`
is nonnegative for every `n : ℕ`. -/
theorem dirichletConvOne_nonneg_of_isQuadratic {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsQuadratic) (n : ℕ) : 0 ≤ (dirichletConvOne q χ n).re := by
  rw [dirichletConvOne_eq_zetaMul]
  exact (Complex.le_def.mp (χ.zetaMul_nonneg (MulChar.isQuadratic_iff_sq_eq_one.mp hχ) n)).1

/-- For a quadratic character `χ`, a prime `p` with `χ p = 1`, and any `m ≥ 1`, we have
`(dirichletConvOne q χ m).re ≤ (dirichletConvOne q χ (p * m)).re`. -/
theorem dirichletConvOne_le_mul_prime_of_apply_eq_one {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsQuadratic) {p m : ℕ} (hp : p.Prime) (hχp : χ p = 1) (hm : 1 ≤ m) :
    (dirichletConvOne q χ m).re ≤ (dirichletConvOne q χ (p * m)).re := by
  have hm0 : m ≠ 0 := by omega
  set a : ℕ := m.factorization p
  set m' : ℕ := ordCompl[p] m
  have hdecomp : p ^ a * m' = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hcop : p.Coprime m' := Nat.coprime_ordCompl hp hm0
  have hpow_eval (k : ℕ) : dirichletConvOne q χ (p ^ k) = ((k + 1 : ℕ) : ℂ) := by
    rw [dirichletConvOne_def, Nat.sum_divisors_prime_pow hp]; simp [hχp]
  rw [show p * m = p ^ (a + 1) * m' by rw [← hdecomp, pow_succ']; ring,
    dirichletConvOne_mul_of_coprime χ (hcop.pow_left (a + 1)), hpow_eval (a + 1)]
  conv_lhs => rw [← hdecomp, dirichletConvOne_mul_of_coprime χ (hcop.pow_left a), hpow_eval a]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (a + 1))
    (dirichletConvOne_nonneg_of_isQuadratic hχ m')

/-- Concrete non-vacuity witness for `dirichletConvOne`: there exists a real primitive nonprincipal
character `χ` modulo `3` with `dirichletConvOne 3 χ 1 = 1` and `0 ≤ (dirichletConvOne 3 χ n).re`
for all `n : ℕ`. -/
theorem exists_dirichletConvOne_witness_mod_three :
    ∃ χ : DirichletCharacter ℂ 3, χ.IsPrimitive ∧ χ.IsQuadratic ∧ χ ≠ 1 ∧
      dirichletConvOne 3 χ 1 = 1 ∧ ∀ n : ℕ, 0 ≤ (dirichletConvOne 3 χ n).re := by
  obtain ⟨χ, hprim, hsq, hne⟩ := exists_real_primitive_nonprincipal_mod_three
  have hquad : χ.IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr hsq
  exact ⟨χ, hprim, hquad, hne, dirichletConvOne_one 3 χ,
    fun n ↦ dirichletConvOne_nonneg_of_isQuadratic hquad n⟩

/-! ### Section 2: Real-variable Euler–Maclaurin estimate for $\sum_{b \le M} b^{-\beta}$ -/

private lemma integral_rpow_neg_bounds {β a b : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, t ^ (-β) = (b ^ (1 - β) - a ^ (1 - β)) / (1 - β) ∧
      (b - a) * b ^ (-β) ≤ ∫ t in a..b, t ^ (-β) ∧
      ∫ t in a..b, t ^ (-β) ≤ (b - a) * a ^ (-β) := by
  have h0_not : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]; rintro ⟨h, _⟩; linarith
  have hint_eq : ∫ t in a..b, t ^ (-β) = (b ^ (1 - β) - a ^ (1 - β)) / (1 - β) := by
    rw [integral_rpow (Or.inr ⟨by linarith, h0_not⟩), show -β + 1 = 1 - β by ring]
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-β)) (Set.Icc a b) := fun t ht ↦
    (Real.continuousAt_rpow_const t (-β) (Or.inl (ha.trans_le ht.1).ne')).continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (-β)) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hlo := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun t ht ↦
    Real.rpow_le_rpow_of_nonpos (ha.trans_le ht.1) ht.2 (by linarith)
  have hhi := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun t ht ↦
    Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
  exact ⟨hint_eq, hlo, hhi⟩

private noncomputable def eulerMaclaurinTerm (β : ℝ) (b : ℕ) : ℝ :=
  if b = 0 then 0
  else (b : ℝ) ^ (-β) - (((b + 1 : ℕ) : ℝ) ^ (1 - β) - (b : ℝ) ^ (1 - β)) / (1 - β)

private lemma eulerMaclaurinTerm_bounds {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {b : ℕ} (hb : 1 ≤ b) :
    0 ≤ eulerMaclaurinTerm β b ∧
      eulerMaclaurinTerm β b ≤ (b : ℝ) ^ (-β) - ((b + 1 : ℕ) : ℝ) ^ (-β) := by
  have hb0 : b ≠ 0 := by omega
  have hb_le : (b : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ b
  obtain ⟨heq, hlo, hhi⟩ := integral_rpow_neg_bounds hβ0 hβ1 (Nat.cast_pos.mpr hb) hb_le
  rw [show ((b + 1 : ℕ) : ℝ) - (b : ℝ) = 1 by push_cast; ring, one_mul] at hlo hhi
  simp only [eulerMaclaurinTerm, hb0, ↓reduceIte, ← heq]
  exact ⟨sub_nonneg.mpr hhi, by linarith⟩

private lemma summable_eulerMaclaurinTerm {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Summable (eulerMaclaurinTerm β) := by
  have htel : Summable (fun b : ℕ ↦
      if b = 0 then (0 : ℝ) else (b : ℝ) ^ (-β) - ((b + 1 : ℕ) : ℝ) ^ (-β)) := by
    have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (-β))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hβ0).comp tendsto_natCast_atTop_atTop
    have hsum : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-β) - ((n + 2 : ℕ) : ℝ) ^ (-β)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · simp_rw [Finset.sum_range_sub' (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-β))]
        simpa using tendsto_const_nhds.sub (htend.comp (tendsto_add_atTop_nat 1))
      · exact fun n ↦ sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos
          (Nat.cast_pos.mpr (Nat.succ_pos n)) (by exact_mod_cast Nat.le_succ (n + 1)) (by linarith))
    rw [← summable_nat_add_iff 1]
    refine hsum.summable.congr fun n ↦ ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      show (n + 2 : ℕ) = n + 1 + 1 by omega]
  refine Summable.of_nonneg_of_le (fun b ↦ ?_) (fun b ↦ ?_) htel <;>
    rcases eq_or_ne b 0 with rfl | hb
  · simp [eulerMaclaurinTerm]
  · exact (eulerMaclaurinTerm_bounds hβ0 hβ1 (Nat.pos_of_ne_zero hb)).1
  · simp [eulerMaclaurinTerm]
  · simpa [hb] using (eulerMaclaurinTerm_bounds hβ0 hβ1 (Nat.pos_of_ne_zero hb)).2

private noncomputable def eulerMaclaurinConst (β : ℝ) : ℝ :=
  (∑' b : ℕ, eulerMaclaurinTerm β b) - 1 / (1 - β)

private lemma eulerMaclaurinConst_bounds {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    eulerMaclaurinConst β ≤ 0 ∧ |eulerMaclaurinConst β| ≤ 1 / (1 - β) := by
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have htsum_nonneg : 0 ≤ ∑' b : ℕ, eulerMaclaurinTerm β b := tsum_nonneg fun b ↦ by
    rcases eq_or_ne b 0 with rfl | hb
    · simp [eulerMaclaurinTerm]
    · exact (eulerMaclaurinTerm_bounds hβ0 hβ1 (Nat.pos_of_ne_zero hb)).1
  have htsum_le : ∑' b : ℕ, eulerMaclaurinTerm β b ≤ 1 := by
    refine le_of_tendsto (summable_eulerMaclaurinTerm hβ0 hβ1).hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ ?_)
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
      have hbound (m : ℕ) : ∑ b ∈ range (m + 1), eulerMaclaurinTerm β b ≤
          1 - ((m + 1 : ℕ) : ℝ) ^ (-β) := by
        induction m with
        | zero => simp [eulerMaclaurinTerm]
        | succ n ih =>
          rw [Finset.sum_range_succ]
          linarith [(eulerMaclaurinTerm_bounds hβ0 hβ1 (by omega : 1 ≤ n + 1)).2]
      linarith [hbound k, Real.rpow_nonneg (Nat.cast_nonneg (k + 1)) (-β)]
  have h1_le_inv : 1 ≤ 1 / (1 - β) := (le_div_iff₀ h1mβ).mpr (by linarith)
  rw [eulerMaclaurinConst]; exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma abs_sum_rpow_neg_sub_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {M : ℝ} (hM : 1 ≤ M) :
    |(∑ b ∈ Icc 1 ⌊M⌋₊, (b : ℝ) ^ (-β)) - (M ^ (1 - β) / (1 - β) + eulerMaclaurinConst β)| ≤
      2 * M ^ (-β) := by
  set m : ℕ := ⌊M⌋₊
  have hm1 : 1 ≤ m := Nat.floor_pos.mpr hM
  have hM_pos : 0 < M := by linarith
  have hM_lt_m1 : M < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one M
  have hpart : ∑ b ∈ Icc 1 m, eulerMaclaurinTerm β b =
      (∑ b ∈ Icc 1 m, (b : ℝ) ^ (-β)) - (((m + 1 : ℕ) : ℝ) ^ (1 - β) - 1) / (1 - β) := by
    have htel : ∑ b ∈ Icc 1 m, ((((b + 1 : ℕ) : ℝ) ^ (1 - β) - (b : ℝ) ^ (1 - β)) / (1 - β)) =
        (((m + 1 : ℕ) : ℝ) ^ (1 - β) - 1) / (1 - β) := by
      rw [← Finset.sum_div, ← Finset.Ico_add_one_right_eq_Icc,
        Finset.sum_Ico_sub (fun b : ℕ ↦ (b : ℝ) ^ (1 - β)) (by omega)]
      norm_num
    rw [← htel, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb0 : b ≠ 0 := by simp only [mem_Icc] at hb; omega
    simp [eulerMaclaurinTerm, hb0]
  have hsumm := summable_eulerMaclaurinTerm hβ0 hβ1
  have htsum_split : ∑' b : ℕ, eulerMaclaurinTerm β b =
      (∑ b ∈ range (m + 1), eulerMaclaurinTerm β b) +
        ∑' k : ℕ, eulerMaclaurinTerm β (k + (m + 1)) :=
    (hsumm.sum_add_tsum_nat_add (m + 1)).symm
  have hrange_eq : ∑ b ∈ range (m + 1), eulerMaclaurinTerm β b =
      ∑ b ∈ Icc 1 m, eulerMaclaurinTerm β b := by
    have hset : range (m + 1) = insert 0 (Icc 1 m) := by
      ext b; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hset, sum_insert (by simp)]; simp [eulerMaclaurinTerm]
  have htail_nonneg : 0 ≤ ∑' k : ℕ, eulerMaclaurinTerm β (k + (m + 1)) :=
    tsum_nonneg fun k ↦ (eulerMaclaurinTerm_bounds hβ0 hβ1 (by omega)).1
  have htail_le : ∑' k : ℕ, eulerMaclaurinTerm β (k + (m + 1)) ≤ ((m + 1 : ℕ) : ℝ) ^ (-β) := by
    refine le_of_tendsto ((summable_nat_add_iff (m + 1)).mpr hsumm).hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ ?_)
    have hstep (K : ℕ) : ∑ k ∈ range K, eulerMaclaurinTerm β (k + (m + 1)) ≤
        ((m + 1 : ℕ) : ℝ) ^ (-β) - ((K + (m + 1) : ℕ) : ℝ) ^ (-β) := by
      induction K with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ]
        have hb := (eulerMaclaurinTerm_bounds hβ0 hβ1 (by omega : 1 ≤ k + (m + 1))).2
        have hc : ((k + (m + 1) + 1 : ℕ) : ℝ) = ((k + 1 + (m + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k + (m + 1) + 1 = k + 1 + (m + 1))
        rw [hc] at hb; linarith
    exact (hstep N).trans (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  obtain ⟨heq, hlo, hhi⟩ := integral_rpow_neg_bounds hβ0 hβ1 hM_pos hM_lt_m1.le
  have hdiff_nn : 0 ≤ (((m + 1 : ℕ) : ℝ) ^ (1 - β) - M ^ (1 - β)) / (1 - β) := by
    rw [← heq]
    exact le_trans (mul_nonneg (sub_nonneg.mpr hM_lt_m1.le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hlo
  have hdiff_le : (((m + 1 : ℕ) : ℝ) ^ (1 - β) - M ^ (1 - β)) / (1 - β) ≤ M ^ (-β) := by
    rw [← heq]
    have hlen : ((m + 1 : ℕ) : ℝ) - M ≤ 1 := by push_cast; linarith [Nat.floor_le hM_pos.le]
    exact hhi.trans (mul_le_of_le_one_left (Real.rpow_nonneg hM_pos.le _) hlen)
  have hm1_rpow_le : ((m + 1 : ℕ) : ℝ) ^ (-β) ≤ M ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos hM_pos hM_lt_m1.le (by linarith)
  have hdiff_eq : (∑ b ∈ Icc 1 m, (b : ℝ) ^ (-β)) -
      (M ^ (1 - β) / (1 - β) + eulerMaclaurinConst β) =
      (((m + 1 : ℕ) : ℝ) ^ (1 - β) - M ^ (1 - β)) / (1 - β) -
        ∑' k : ℕ, eulerMaclaurinTerm β (k + (m + 1)) := by
    rw [eulerMaclaurinConst, htsum_split, hrange_eq, hpart]; ring
  rw [hdiff_eq, abs_le]; constructor <;> linarith

private lemma sum_rpow_neg_le_add_two {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {M : ℝ} (hM : 1 ≤ M) :
    ∑ b ∈ Icc 1 ⌊M⌋₊, (b : ℝ) ^ (-β) ≤ M ^ (1 - β) / (1 - β) + 2 := by
  have h1 := (abs_le.mp (abs_sum_rpow_neg_sub_le hβ0 hβ1 hM)).2
  have h2 := (eulerMaclaurinConst_bounds hβ0 hβ1).1
  have h3 : M ^ (-β) ≤ 1 := by simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hM (by linarith)
  linarith

/-! ### Section 3: Pólya–Vinogradov Abel summation and $L$-function truncation -/

private lemma norm_sum_Ioc_nat_le_polyaVinogradov {q : ℕ} (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (A B : ℕ) :
    ‖∑ n ∈ Finset.Ioc A B, χ n‖ ≤ Real.sqrt q * (1 + Real.log q) := by
  have hbij : ∑ n ∈ Finset.Ioc A B, χ n = ∑ n ∈ Finset.Ioc (A : ℤ) (B : ℤ), χ n := by
    refine Finset.sum_nbij (fun m : ℕ ↦ (m : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ by simp)
    · intro m hm; simp only [mem_Ioc] at hm ⊢; omega
    · intro m₁ _ m₂ _ h; exact Int.ofNat.inj h
    · intro n hn; simp only [mem_coe, mem_Ioc] at hn
      exact ⟨n.toNat, by simp only [mem_coe, mem_Ioc]; omega, by dsimp; omega⟩
  rw [hbij]; exact hχ.norm_sum_Ioc_le_polyaVinogradov hq A B

private lemma norm_sum_Ioc_mul_rpow_neg_le {q : ℕ} (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {β : ℝ} (hβ : 0 < β)
    {A B : ℕ} (hA : 1 ≤ A) :
    ‖∑ a ∈ Finset.Ioc A B, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ)‖ ≤
      2 * (Real.sqrt q * (1 + Real.log q)) * (A : ℝ) ^ (-β) := by
  set P : ℝ := Real.sqrt q * (1 + Real.log q)
  have hP_nonneg : 0 ≤ P := mul_nonneg (Real.sqrt_nonneg _)
    (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q) : (1 : ℝ) ≤ q)])
  have hA_pos : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  by_cases hAB : B ≤ A
  · rw [Finset.Ioc_eq_empty (not_lt.mpr hAB), Finset.sum_empty, norm_zero]; positivity
  · push Not at hAB
    set S : ℕ → ℂ := fun k ↦ ∑ j ∈ Finset.Ioc A k, χ j
    have hS_bound (k : ℕ) : ‖S k‖ ≤ P := norm_sum_Ioc_nat_le_polyaVinogradov hq hχ A k
    have habel : ∀ n : ℕ, A < n →
        ∑ a ∈ Finset.Ioc A n, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ) =
          S n * (((n : ℝ) ^ (-β) : ℝ) : ℂ) +
            ∑ k ∈ Finset.Ioc A (n - 1),
              S k * ((((k : ℝ) ^ (-β) - ((k + 1 : ℕ) : ℝ) ^ (-β) : ℝ) : ℂ)) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        have hIoc : Finset.Ioc A (A + 1) = {A + 1} := by
          ext x; simp only [mem_Ioc, mem_singleton]; omega
        simp [S, hIoc]
      | succ k hk ih =>
        have hIoc_k : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
          ext x; simp only [mem_Ioc, mem_insert]; omega
        have hSk1 : S (k + 1) = S k + χ ((k + 1 : ℕ) : ZMod q) := by
          dsimp only [S]; rw [hIoc_k, sum_insert (by simp), add_comm]
        have hIoc_sub : Finset.Ioc A k = insert k (Finset.Ioc A (k - 1)) := by
          ext x; simp only [mem_Ioc, mem_insert]; omega
        rw [hIoc_k, sum_insert (by simp), ih, Nat.add_sub_cancel, hIoc_sub,
          sum_insert (by simp only [mem_Ioc]; omega), hSk1, Complex.ofReal_sub]
        ring
    have htel : ∑ k ∈ Finset.Ioc A (B - 1), ((k : ℝ) ^ (-β) - ((k + 1 : ℕ) : ℝ) ^ (-β)) =
        ((A + 1 : ℕ) : ℝ) ^ (-β) - (B : ℝ) ^ (-β) := by
      have hsub : Finset.Ioc A (B - 1) = Finset.Ico (A + 1) B := by
        ext k; simp only [mem_Ioc, mem_Ico]; omega
      have hneg : ∑ k ∈ Finset.Ico (A + 1) B, ((k : ℝ) ^ (-β) - ((k + 1 : ℕ) : ℝ) ^ (-β)) =
          -(∑ k ∈ Finset.Ico (A + 1) B, (((k + 1 : ℕ) : ℝ) ^ (-β) - (k : ℝ) ^ (-β))) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsub, hneg, Finset.sum_Ico_sub (fun k : ℕ ↦ (k : ℝ) ^ (-β)) (by omega : A + 1 ≤ B)]
      ring
    rw [habel B hAB]
    have hnorm1 : ‖S B * (((B : ℝ) ^ (-β) : ℝ) : ℂ)‖ ≤ P * (B : ℝ) ^ (-β) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg B) _)]
      exact mul_le_mul_of_nonneg_right (hS_bound B) (Real.rpow_nonneg (Nat.cast_nonneg B) _)
    have hnorm2 : ‖∑ k ∈ Finset.Ioc A (B - 1),
        S k * ((((k : ℝ) ^ (-β) - ((k + 1 : ℕ) : ℝ) ^ (-β) : ℝ) : ℂ))‖ ≤
        P * ((A : ℝ) ^ (-β) - (B : ℝ) ^ (-β)) := by
      have hA1_le : ((A + 1 : ℕ) : ℝ) ^ (-β) ≤ (A : ℝ) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos hA_pos (by exact_mod_cast Nat.le_succ A) (by linarith)
      calc ‖∑ k ∈ Finset.Ioc A (B - 1),
              S k * ((((k : ℝ) ^ (-β) - ((k + 1 : ℕ) : ℝ) ^ (-β) : ℝ) : ℂ))‖
          ≤ ∑ k ∈ Finset.Ioc A (B - 1), P * ((k : ℝ) ^ (-β) - ((k + 1 : ℕ) : ℝ) ^ (-β)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
            simp only [mem_Ioc] at hk
            have hdiff_nn : 0 ≤ (k : ℝ) ^ (-β) - ((k + 1 : ℕ) : ℝ) ^ (-β) :=
              sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega))
                (by exact_mod_cast Nat.le_succ k) (by linarith))
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_right (hS_bound k) hdiff_nn
        _ = P * (((A + 1 : ℕ) : ℝ) ^ (-β) - (B : ℝ) ^ (-β)) := by rw [← Finset.mul_sum, htel]
        _ ≤ P * ((A : ℝ) ^ (-β) - (B : ℝ) ^ (-β)) :=
            mul_le_mul_of_nonneg_left (by linarith) hP_nonneg
    have hPA_nn : 0 ≤ P * (A : ℝ) ^ (-β) := mul_nonneg hP_nonneg (Real.rpow_nonneg hA_pos.le _)
    linarith [norm_add_le (S B * (((B : ℝ) ^ (-β) : ℝ) : ℂ))
      (∑ k ∈ Finset.Ioc A (B - 1),
        S k * ((((k : ℝ) ^ (-β) - ((k + 1 : ℕ) : ℝ) ^ (-β) : ℝ) : ℂ)))]

/-- Pólya–Vinogradov partial-summation truncation bound for `χ.LFunction (σ : ℂ)` at real
`σ > 0` for a primitive nonprincipal complex Dirichlet character `χ` modulo `q ≥ 2`. -/
theorem norm_LFunction_real_sub_sum_le {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ_prim : χ.IsPrimitive) (hχ_ne : χ ≠ 1)
    {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : 1 ≤ N) :
    ‖χ.LFunction (σ : ℂ) - ∑ a ∈ Finset.Icc 1 N, χ a * (((a : ℝ) ^ (-σ) : ℝ) : ℂ)‖ ≤
      2 * (Real.sqrt q * (1 + Real.log q)) * (N : ℝ) ^ (-σ) := by
  set P : ℝ := Real.sqrt q * (1 + Real.log q)
  have hs_re : 0 < (σ : ℂ).re := by simpa using hσ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, χ k) =O[atTop] fun n ↦ (n : ℝ) ^ (0 : ℝ) :=
    Asymptotics.isBigO_iff.mpr ⟨q, Eventually.of_forall fun n ↦ by
      simpa using χ.norm_sum_Icc_le_level hχ_ne n⟩
  have hint : IntegrableOn
      (fun t : ℝ ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((σ : ℂ) + 1))) (Set.Ioi 1) :=
    TauCeti.LSeries.integrableOn_sum_mul_cpow_of_isBigO (fun k ↦ χ k) hO hs_re
  have hsplit : ∫ t in Set.Ioi (1 : ℝ),
        (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((σ : ℂ) + 1)) =
      (∫ t in Set.Ioc (1 : ℝ) (N : ℝ),
        (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((σ : ℂ) + 1))) +
      (∫ t in Set.Ioi (N : ℝ),
        (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((σ : ℂ) + 1))) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hN1, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
      (hint.mono_set (Set.Ioi_subset_Ioi hN1))]
  have hfin (M : ℕ) (hM : 1 ≤ M) :
      (σ : ℂ) * ∫ t in (1 : ℝ)..(M : ℝ),
          (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((σ : ℂ) + 1)) =
        (∑ a ∈ Icc 1 M, χ a * (((a : ℝ) ^ (-σ) : ℝ) : ℂ)) -
          (∑ k ∈ Icc 1 M, χ k) * (((M : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hstep : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          (∑ j ∈ Icc 1 ⌊t⌋₊, χ j) * (t : ℂ) ^ (-((σ : ℂ) + 1)) =
          (∑ j ∈ Icc 1 k, χ j) *
            ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t : ℂ) ^ (-((σ : ℂ) + 1)) := by
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le hk_le, intervalIntegral.integral_of_le hk_le]
        have hne_pt : ({((k + 1 : ℕ) : ℝ)} : Set ℝ)ᶜ ∈ ae volume :=
          compl_mem_ae_iff.mpr (measure_singleton _)
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne_pt]
          with t ht hneq
        have hlt : t < (k : ℝ) + 1 := by
          have := lt_of_le_of_ne ht.2 hneq; push_cast at this; exact this
        rw [(Nat.floor_eq_iff (by linarith [ht.1])).mpr ⟨ht.1.le, hlt⟩]
      have hpow_int : (σ : ℂ) * ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t : ℂ) ^ (-((σ : ℂ) + 1)) =
          (((k : ℝ) ^ (-σ) : ℝ) : ℂ) - ((((k + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        have hcongr : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ (-((σ : ℂ) + 1)))
            (fun t : ℝ ↦ ((t ^ (-(σ + 1)) : ℝ) : ℂ)) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
          intro t ht; rw [Set.uIcc_of_le hk_le] at ht
          change (t : ℂ) ^ (-((σ : ℂ) + 1)) = ((t ^ (-(σ + 1)) : ℝ) : ℂ)
          rw [show -((σ : ℂ) + 1) = ((-(σ + 1) : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_cpow (hk_pos.trans_le ht.1).le]
        have h0_not : (0 : ℝ) ∉ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
          rw [Set.uIcc_of_le hk_le]; rintro ⟨h, _⟩; linarith
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal,
          integral_rpow (Or.inr ⟨by linarith, h0_not⟩), show -(σ + 1) + 1 = -σ by ring,
          ← Complex.ofReal_mul, ← Complex.ofReal_sub]
        congr 1; field_simp [hσ.ne']; ring
      have hint1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hk1).mpr
        (hint.mono_set Set.Ioc_subset_Ioi_self)
      have hint2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hk_le).mpr
        (hint.mono_set fun t ht ↦ lt_of_le_of_lt hk1 ht.1)
      have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext m; simp only [mem_Icc, mem_insert]; omega
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, mul_add, ih, hstep,
        show (σ : ℂ) * ((∑ j ∈ Icc 1 k, χ j) *
          ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t : ℂ) ^ (-((σ : ℂ) + 1))) =
          (∑ j ∈ Icc 1 k, χ j) * ((σ : ℂ) *
            ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t : ℂ) ^ (-((σ : ℂ) + 1))) by ring,
        hpow_int, hIcc, sum_insert (by simp), sum_insert (by simp)]
      ring
  have hS_bound (n : ℕ) : ‖∑ k ∈ Icc 1 n, χ k‖ ≤ P := by
    have hI : Icc 1 n = Ioc 0 n := by ext k; simp only [mem_Icc, mem_Ioc]; omega
    rw [hI]; exact norm_sum_Ioc_nat_le_polyaVinogradov hq hχ_prim 0 n
  have heq : χ.LFunction (σ : ℂ) - ∑ a ∈ Finset.Icc 1 N, χ a * (((a : ℝ) ^ (-σ) : ℝ) : ℂ) =
      -((∑ k ∈ Icc 1 N, χ k) * (((N : ℝ) ^ (-σ) : ℝ) : ℂ)) +
        (σ : ℂ) * ∫ t in Set.Ioi (N : ℝ),
          (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((σ : ℂ) + 1)) := by
    rw [χ.LFunction_eq_mul_integral hχ_ne hs_re, hsplit, mul_add,
      ← intervalIntegral.integral_of_le hN1, hfin N hN]; ring
  rw [heq]
  have hterm1 : ‖-((∑ k ∈ Icc 1 N, χ k) * (((N : ℝ) ^ (-σ) : ℝ) : ℂ))‖ ≤ P * (N : ℝ) ^ (-σ) := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
    exact mul_le_mul_of_nonneg_right (hS_bound N) (Real.rpow_nonneg hN_pos.le _)
  have hterm2 : ‖(σ : ℂ) * ∫ t in Set.Ioi (N : ℝ),
      (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((σ : ℂ) + 1))‖ ≤ P * (N : ℝ) ^ (-σ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.le]
    have hint_N := hint.mono_set (Set.Ioi_subset_Ioi hN1)
    have hdom : IntegrableOn (fun t : ℝ ↦ P * t ^ (-(σ + 1))) (Set.Ioi (N : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hN_pos).const_mul P
    have hint_le : ‖∫ t in Set.Ioi (N : ℝ),
        (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((σ : ℂ) + 1))‖ ≤ P * ((N : ℝ) ^ (-σ) / σ) := by
      refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hint_N.norm hdom
        measurableSet_Ioi fun t ht ↦ ?_).trans_eq ?_)
      · have ht_pos : 0 < t := hN_pos.trans ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos,
          show (-((σ : ℂ) + 1)).re = -(σ + 1) by simp]
        exact mul_le_mul_of_nonneg_right (hS_bound ⌊t⌋₊) (Real.rpow_nonneg ht_pos.le _)
      · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hN_pos,
          show -(σ + 1) + 1 = -σ by ring]; ring
    calc σ * ‖∫ t in Set.Ioi (N : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((σ : ℂ) + 1))‖
        ≤ σ * (P * ((N : ℝ) ^ (-σ) / σ)) := mul_le_mul_of_nonneg_left hint_le hσ.le
      _ = P * (N : ℝ) ^ (-σ) := by field_simp [hσ.ne']
  linarith [norm_add_le (-((∑ k ∈ Icc 1 N, χ k) * (((N : ℝ) ^ (-σ) : ℝ) : ℂ)))
    ((σ : ℂ) * ∫ t in Set.Ioi (N : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((σ : ℂ) + 1)))]

/-! ### Section 4: Dirichlet hyperbola asymptotic for $\sum_{n \le Y} f(n) n^{-\beta}$ -/

/-- Weighted partial sum $\sum_{1 \le n \le Y} \mathrm{Re}((1 * \chi)(n))\,n^{-\beta}$ used in
Dirichlet's hyperbola method. -/
noncomputable def convBetaSum {q : ℕ} (χ : DirichletCharacter ℂ q) (β Y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (dirichletConvOne q χ n).re * (n : ℝ) ^ (-β)

/-- Definitional expansion of `convBetaSum`. -/
theorem convBetaSum_def {q : ℕ} (χ : DirichletCharacter ℂ q) (β Y : ℝ) :
    convBetaSum χ β Y =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (dirichletConvOne q χ n).re * (n : ℝ) ^ (-β) := rfl

/-- For any quadratic character `χ`, `β : ℝ`, and `1 ≤ Y`, we have `1 ≤ convBetaSum χ β Y`. -/
theorem one_le_convBetaSum {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ.IsQuadratic)
    (β : ℝ) {Y : ℝ} (hY : 1 ≤ Y) : 1 ≤ convBetaSum χ β Y := by
  rw [convBetaSum_def]
  refine le_trans (by simp : (1 : ℝ) ≤ (dirichletConvOne q χ 1).re * ((1 : ℕ) : ℝ) ^ (-β))
    (Finset.single_le_sum (fun n _ ↦ mul_nonneg (dirichletConvOne_nonneg_of_isQuadratic hχ n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      (Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_pos.mpr hY⟩))

private lemma floor_div_natCast_eq_floor_div {Y : ℝ} (hY : 0 ≤ Y) {d : ℕ} (hd : 1 ≤ d) :
    ⌊Y / (d : ℝ)⌋₊ = ⌊Y⌋₊ / d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hd]
    have h1 : (⌊Y / (d : ℝ)⌋₊ : ℝ) * (d : ℝ) ≤ Y :=
      (le_div_iff₀ hd_pos).mp (Nat.floor_le (div_nonneg hY hd_pos.le))
    exact Nat.le_floor (by exact_mod_cast h1)
  · refine Nat.le_floor ((le_div_iff₀ hd_pos).mpr ?_)
    have h1 : ((⌊Y⌋₊ / d * d : ℕ) : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self ⌊Y⌋₊ d
    push_cast at h1; exact h1.trans (Nat.floor_le hY)

private lemma convBetaSum_eq_hyperbola {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsQuadratic) {β Y : ℝ} (hY : 1 ≤ Y) :
    ((convBetaSum χ β Y : ℝ) : ℂ) =
      (∑ a ∈ Finset.Icc 1 ⌊Real.sqrt Y⌋₊,
          χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ) *
            ((∑ b ∈ Finset.Icc 1 ⌊Y / (a : ℝ)⌋₊, (b : ℝ) ^ (-β) : ℝ) : ℂ)) +
      (∑ b ∈ Finset.Icc 1 ⌊Real.sqrt Y⌋₊,
          (((b : ℝ) ^ (-β) : ℝ) : ℂ) *
            ∑ a ∈ Finset.Ioc ⌊Real.sqrt Y⌋₊ ⌊Y / (b : ℝ)⌋₊,
              χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ)) := by
  set M : ℕ := ⌊Y⌋₊
  set K : ℕ := ⌊Real.sqrt Y⌋₊
  have hY0 : 0 ≤ Y := by linarith
  have hfloor_div (d : ℕ) (hd : 1 ≤ d) : ⌊Y / (d : ℝ)⌋₊ = M / d :=
    floor_div_natCast_eq_floor_div hY0 hd
  have hK_le_M : K ≤ M := Nat.floor_mono <|
    (le_mul_of_one_le_right (by positivity) ((Real.one_le_sqrt).mpr hY)).trans_eq
      (Real.mul_self_sqrt hY0)
  have hreal_eq : ((convBetaSum χ β Y : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 M, dirichletConvOne q χ n * (((n : ℝ) ^ (-β) : ℝ) : ℂ) := by
    rw [convBetaSum_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.ofReal_mul]; congr 1
    exact Complex.ext rfl (by simp [dirichletConvOne_im_eq_zero_of_isQuadratic hχ n])
  rw [hreal_eq]
  let S_all : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter (fun p ↦ p.1 * p.2 ≤ M)
  let S_left : Finset (ℕ × ℕ) := S_all.filter (fun p ↦ p.1 ≤ K)
  let S_right : Finset (ℕ × ℕ) := S_all.filter (fun p ↦ K < p.1)
  have hpair_sum : ∑ n ∈ Finset.Icc 1 M, dirichletConvOne q χ n * (((n : ℝ) ^ (-β) : ℝ) : ℂ) =
      ∑ p ∈ S_all, χ p.1 * (((p.1 : ℝ) ^ (-β) : ℝ) : ℂ) * (((p.2 : ℝ) ^ (-β) : ℝ) : ℂ) := by
    have h1 : ∑ n ∈ Finset.Icc 1 M, dirichletConvOne q χ n * (((n : ℝ) ^ (-β) : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors, χ d * (((n : ℝ) ^ (-β) : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun n _ ↦ by rw [dirichletConvOne_def, Finset.sum_mul]
    rw [h1, Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x ↦ (x.2, x.1 / x.2)) (fun p ↦ ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_sigma, mem_Icc, Nat.mem_divisors] at hx
      rcases hx with ⟨⟨hn1, hnM⟩, ⟨hdn, _⟩⟩
      have hd1 : 1 ≤ x.2 := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hq1 : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd1
      have hmul : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hdn
      simp only [S_all, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨hd1, (Nat.le_of_dvd (by omega) hdn).trans hnM⟩,
        ⟨hq1, (Nat.div_le_self x.1 x.2).trans hnM⟩⟩, by omega⟩
    · intro p hp; simp only [S_all, mem_filter, mem_product, mem_Icc] at hp
      rcases hp with ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hab⟩
      simp only [Finset.mem_sigma, mem_Icc, Nat.mem_divisors]
      exact ⟨⟨Nat.mul_pos ha1 hb1, hab⟩, dvd_mul_right p.1 p.2, (Nat.mul_pos ha1 hb1).ne'⟩
    · intro x hx; simp only [Finset.mem_sigma, mem_Icc, Nat.mem_divisors] at hx
      exact Sigma.ext (Nat.mul_div_cancel' hx.2.1) (heq_of_eq rfl)
    · intro p hp; simp only [S_all, mem_filter, mem_product, mem_Icc] at hp
      exact Prod.ext rfl (Nat.mul_div_cancel_left p.2 hp.1.1.1)
    · intro x hx; simp only [Finset.mem_sigma, mem_Icc, Nat.mem_divisors] at hx
      have hmulR : (x.1 : ℝ) = (x.2 : ℝ) * ((x.1 / x.2 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hx.2.1).symm
      rw [hmulR, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Complex.ofReal_mul,
        mul_assoc]
  have hpart_disj : S_all = S_left ∪ S_right := by
    ext p; simp only [S_left, S_right, mem_union, mem_filter]
    exact ⟨fun hp ↦ if h : p.1 ≤ K then Or.inl ⟨hp, h⟩ else Or.inr ⟨hp, not_le.mp h⟩,
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint S_left S_right := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S_left, S_right, mem_filter] at h1 h2; omega
  rw [hpair_sum, hpart_disj, Finset.sum_union hdisj]
  congr 1
  · have hleft_eq :
        ∑ p ∈ S_left, χ p.1 * (((p.1 : ℝ) ^ (-β) : ℝ) : ℂ) * (((p.2 : ℝ) ^ (-β) : ℝ) : ℂ) =
        ∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 (M / a),
          χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ) * (((b : ℝ) ^ (-β) : ℝ) : ℂ) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij' (fun p ↦ ⟨p.1, p.2⟩) (fun x ↦ (x.1, x.2)) ?_ ?_
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      · intro p hp; simp only [S_left, S_all, mem_filter, mem_product, mem_Icc] at hp
        simp only [Finset.mem_sigma, mem_Icc]
        exact ⟨⟨hp.1.1.1.1, hp.2⟩, ⟨hp.1.1.2.1,
          (Nat.le_div_iff_mul_le hp.1.1.1.1).mpr (by rw [mul_comm]; exact hp.1.2)⟩⟩
      · intro x hx; simp only [Finset.mem_sigma, mem_Icc] at hx
        simp only [S_left, S_all, mem_filter, mem_product, mem_Icc]
        exact ⟨⟨⟨⟨hx.1.1, hx.1.2.trans hK_le_M⟩, ⟨hx.2.1, hx.2.2.trans (Nat.div_le_self M x.1)⟩⟩,
          by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hx.1.1).mp hx.2.2⟩, hx.1.2⟩
    rw [hleft_eq]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [hfloor_div a (mem_Icc.mp ha).1, ← Finset.mul_sum, Complex.ofReal_sum]
  · have hM_lt_K1 : M < (K + 1) * (K + 1) := by
      have hlt : Real.sqrt Y < ((K + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_floor_add_one (Real.sqrt Y)
      have hsq : Y < ((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) := by
        calc Y = Real.sqrt Y * Real.sqrt Y := (Real.mul_self_sqrt hY0).symm
          _ < _ := mul_lt_mul'' hlt hlt (Real.sqrt_nonneg Y) (Real.sqrt_nonneg Y)
      exact_mod_cast (Nat.floor_le hY0).trans_lt hsq
    have hright_eq :
        ∑ p ∈ S_right, χ p.1 * (((p.1 : ℝ) ^ (-β) : ℝ) : ℂ) * (((p.2 : ℝ) ^ (-β) : ℝ) : ℂ) =
        ∑ b ∈ Finset.Icc 1 K, ∑ a ∈ Finset.Ioc K (M / b),
          (((b : ℝ) ^ (-β) : ℝ) : ℂ) * (χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ)) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun x ↦ (x.2, x.1)) ?_ ?_
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ by ring)
      · intro p hp; simp only [S_right, S_all, mem_filter, mem_product, mem_Icc] at hp
        have hbK : p.2 ≤ K := by
          by_contra hgt
          have := Nat.mul_le_mul (by omega : K + 1 ≤ p.1) (by omega : K + 1 ≤ p.2); omega
        simp only [Finset.mem_sigma, mem_Icc, mem_Ioc]
        exact ⟨⟨hp.1.1.2.1, hbK⟩, ⟨hp.2, (Nat.le_div_iff_mul_le hp.1.1.2.1).mpr hp.1.2⟩⟩
      · intro x hx; simp only [Finset.mem_sigma, mem_Icc, mem_Ioc] at hx
        simp only [S_right, S_all, mem_filter, mem_product, mem_Icc]
        exact ⟨⟨⟨⟨by omega, hx.2.2.trans (Nat.div_le_self M x.1)⟩,
          ⟨hx.1.1, hx.1.2.trans hK_le_M⟩⟩, (Nat.le_div_iff_mul_le hx.1.1).mp hx.2.2⟩, hx.2.1⟩
    rw [hright_eq]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [hfloor_div b (mem_Icc.mp hb).1, ← Finset.mul_sum]

/-- Quantitative Dirichlet hyperbola asymptotic for `convBetaSum χ β Y` at a real zero
`β ∈ (1 / 2, 1)` of `χ.LFunction` for a primitive quadratic nonprincipal character `χ` modulo
`q ≥ 3` and `4 ≤ Y`. -/
theorem abs_convBetaSum_sub_main_le {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ_prim : χ.IsPrimitive) (hχ_quad : χ.IsQuadratic)
    (hχ_ne : χ ≠ 1) {β : ℝ} (hβ_lo : 1 / 2 < β) (hβ_hi : β < 1)
    (hzero : χ.LFunction (β : ℂ) = 0) {Y : ℝ} (hY : 4 ≤ Y) :
    |convBetaSum χ β Y - Y ^ (1 - β) / (1 - β) * (χ.LFunction 1).re| ≤
      24 * (Real.sqrt q * (1 + Real.log q)) * (Y ^ (1 - β) / (1 - β)) * Y ^ (-(1 / 2 : ℝ)) +
        4 * Y ^ (1 / 2 - β) := by
  set δ : ℝ := 1 - β
  set P : ℝ := Real.sqrt q * (1 + Real.log q)
  set K : ℕ := ⌊Real.sqrt Y⌋₊
  have hδ : 0 < δ := sub_pos.mpr hβ_hi
  have hβ0 : 0 < β := by linarith
  have hY_pos : 0 < Y := by linarith
  have hsqrtY_ge2 : 2 ≤ Real.sqrt Y := by
    rw [Real.le_sqrt (by norm_num) hY_pos.le]; norm_num; exact hY
  have hK1 : 1 ≤ K := by have : 2 ≤ K := Nat.le_floor hsqrtY_ge2; omega
  have hK_le : (K : ℝ) ≤ Real.sqrt Y := Nat.floor_le (Real.sqrt_nonneg Y)
  have hhalf_sqrt_le_K : Real.sqrt Y / 2 ≤ (K : ℝ) := by
    have hlt : Real.sqrt Y < (K : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt Y)
    have hK_ge2 : (2 : ℝ) ≤ K := by exact_mod_cast Nat.le_floor hsqrtY_ge2
    linarith
  have hP_nonneg : 0 ≤ P := mul_nonneg (Real.sqrt_nonneg _)
    (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q) : (1 : ℝ) ≤ q)])
  have hL1_im : (χ.LFunction 1).im = 0 := by
    simpa using LFunction_im_eq_zero_of_isQuadratic hχ_quad 1 (Or.inr hχ_ne)
  have hL1_eq : (((χ.LFunction 1).re : ℝ) : ℂ) = χ.LFunction 1 := Complex.ext rfl (by simp [hL1_im])
  have hnorm_diff : ‖((convBetaSum χ β Y : ℝ) : ℂ) -
        ((Y ^ δ / δ : ℝ) : ℂ) * χ.LFunction 1‖ ≤
      24 * P * (Y ^ δ / δ) * Y ^ (-(1 / 2 : ℝ)) + 4 * Y ^ (1 / 2 - β) := by
    rw [convBetaSum_eq_hyperbola hχ_quad (by linarith)]
    let errB : ℕ → ℝ := fun a ↦
      (∑ b ∈ Icc 1 ⌊Y / (a : ℝ)⌋₊, (b : ℝ) ^ (-β)) -
        ((Y / (a : ℝ)) ^ δ / δ + eulerMaclaurinConst β)
    have herrB_le (a : ℕ) (ha : a ∈ Icc 1 K) : |errB a| ≤ 2 * (Y / (a : ℝ)) ^ (-β) := by
      rcases mem_Icc.mp ha with ⟨ha1, haK⟩
      have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
      have hYa : 1 ≤ Y / (a : ℝ) := by
        rw [le_div_iff₀ ha_pos, one_mul]
        calc (a : ℝ) ≤ K := by exact_mod_cast haK
          _ ≤ Real.sqrt Y := hK_le
          _ ≤ Y := by nlinarith [Real.mul_self_sqrt hY_pos.le]
      exact abs_sum_rpow_neg_sub_le hβ0 hβ_hi hYa
    have hsum1_split :
        (∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ) *
            ((∑ b ∈ Icc 1 ⌊Y / (a : ℝ)⌋₊, (b : ℝ) ^ (-β) : ℝ) : ℂ)) =
        ((Y ^ δ / δ : ℝ) : ℂ) * (∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ)) +
          ((eulerMaclaurinConst β : ℝ) : ℂ) * (∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ)) +
          ∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ) * ((errB a : ℝ) : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (mem_Icc.mp ha).1
      have hpow_a : (a : ℝ) ^ (-β) * ((Y / (a : ℝ)) ^ δ / δ) =
          (Y ^ δ / δ) * (a : ℝ) ^ (-1 : ℝ) := by
        rw [Real.div_rpow hY_pos.le ha_pos.le,
          show (a : ℝ) ^ (-β) * (Y ^ δ / (a : ℝ) ^ δ / δ) =
            (Y ^ δ / δ) * ((a : ℝ) ^ (-β) * ((a : ℝ) ^ δ)⁻¹) by ring,
          ← Real.rpow_neg ha_pos.le, ← Real.rpow_add ha_pos, show -β + -δ = -1 by dsimp [δ]; ring]
      have hpow_aC : (((a : ℝ) ^ (-β) : ℝ) : ℂ) * (((Y / (a : ℝ)) ^ δ / δ : ℝ) : ℂ) =
          ((Y ^ δ / δ : ℝ) : ℂ) * (((a : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hpow_a]
      rw [show (∑ b ∈ Icc 1 ⌊Y / (a : ℝ)⌋₊, (b : ℝ) ^ (-β)) =
          (Y / (a : ℝ)) ^ δ / δ + eulerMaclaurinConst β + errB a by dsimp [errB]; ring,
        Complex.ofReal_add, Complex.ofReal_add]
      calc χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ) *
              ((((Y / (a : ℝ)) ^ δ / δ : ℝ) : ℂ) + (eulerMaclaurinConst β : ℂ) + (errB a : ℂ))
          = χ a * ((((a : ℝ) ^ (-β) : ℝ) : ℂ) * (((Y / (a : ℝ)) ^ δ / δ : ℝ) : ℂ)) +
              (eulerMaclaurinConst β : ℂ) * (χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ)) +
              χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ) * (errB a : ℂ) := by ring
        _ = _ := by rw [hpow_aC]; ring
    rw [hsum1_split]
    have hK_inv : (K : ℝ) ^ (-1 : ℝ) ≤ 2 * Y ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg_one, Real.rpow_neg hY_pos.le, ← Real.sqrt_eq_rpow]
      exact (inv_anti₀ (by positivity) hhalf_sqrt_le_K).trans_eq (by field_simp)
    have hK_neg_β : (K : ℝ) ^ (-β) ≤ 2 * Y ^ (-(β / 2)) := by
      have h1 : (K : ℝ) ^ (-β) ≤ (Real.sqrt Y / 2) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hhalf_sqrt_le_K (by linarith)
      have h2 : (Real.sqrt Y / 2) ^ (-β) = (2 : ℝ) ^ β * Y ^ (-(β / 2)) := by
        rw [Real.div_rpow (Real.sqrt_nonneg Y) (by norm_num),
          Real.rpow_neg (x := 2) (by norm_num), div_inv_eq_mul, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hY_pos.le, show (1 / 2 : ℝ) * (-β) = -(β / 2) by ring, mul_comm]
      have h2β : (2 : ℝ) ^ β ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ_hi.le).trans_eq (Real.rpow_one 2)
      exact (h2 ▸ h1).trans (mul_le_mul_of_nonneg_right h2β (Real.rpow_nonneg hY_pos.le _))
    have hT1 : ‖((Y ^ δ / δ : ℝ) : ℂ) *
        ((∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ)) - χ.LFunction 1)‖ ≤
        4 * P * (Y ^ δ / δ) * Y ^ (-(1 / 2 : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_sub_rev]
      have htr := norm_LFunction_real_sub_sum_le (by omega) hχ_prim hχ_ne zero_lt_one hK1
      simp only [Complex.ofReal_one] at htr
      calc (Y ^ δ / δ) * ‖χ.LFunction 1 - ∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ)‖
          ≤ (Y ^ δ / δ) * (2 * P * (K : ℝ) ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_left htr (by positivity)
        _ ≤ (Y ^ δ / δ) * (2 * P * (2 * Y ^ (-(1 / 2 : ℝ)))) := by gcongr
        _ = 4 * P * (Y ^ δ / δ) * Y ^ (-(1 / 2 : ℝ)) := by ring
    have hY_β_half : Y ^ (-(β / 2)) ≤ Y ^ δ * Y ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hY_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [δ]; linarith)
    have hT2 : ‖((eulerMaclaurinConst β : ℝ) : ℂ) *
        (∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ))‖ ≤
        8 * P * (Y ^ δ / δ) * Y ^ (-(1 / 2 : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have htr := norm_LFunction_real_sub_sum_le (by omega) hχ_prim hχ_ne hβ0 hK1
      rw [hzero, zero_sub, norm_neg] at htr
      have hc_le : |eulerMaclaurinConst β| ≤ 2 / δ :=
        (eulerMaclaurinConst_bounds hβ0 hβ_hi).2.trans
          (div_le_div_of_nonneg_right (by norm_num) hδ.le)
      calc |eulerMaclaurinConst β| * ‖∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ)‖
          ≤ (2 / δ) * (2 * P * (K : ℝ) ^ (-β)) :=
            mul_le_mul hc_le htr (norm_nonneg _) (by positivity)
        _ ≤ (2 / δ) * (2 * P * (2 * Y ^ (-(β / 2)))) := by gcongr
        _ ≤ (2 / δ) * (2 * P * (2 * (Y ^ δ * Y ^ (-(1 / 2 : ℝ))))) := by gcongr
        _ = 8 * P * (Y ^ δ / δ) * Y ^ (-(1 / 2 : ℝ)) := by ring
    have hT3 : ‖∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ) * ((errB a : ℝ) : ℂ)‖ ≤
        4 * Y ^ (1 / 2 - β) := by
      calc ‖∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ) * ((errB a : ℝ) : ℂ)‖
          ≤ ∑ _a ∈ Icc 1 K, (2 * Y ^ (-β)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
            have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (mem_Icc.mp ha).1
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg ha_pos.le _), Real.norm_eq_abs]
            have h1 : ‖χ a‖ ≤ 1 := χ.norm_le_one a
            have h2 := herrB_le a ha
            calc ‖χ a‖ * (a : ℝ) ^ (-β) * |errB a|
                ≤ 1 * (a : ℝ) ^ (-β) * (2 * (Y / (a : ℝ)) ^ (-β)) := by gcongr
              _ = 2 * Y ^ (-β) := by
                  rw [one_mul, Real.div_rpow hY_pos.le ha_pos.le]
                  field_simp [(Real.rpow_pos_of_pos ha_pos (-β)).ne']
        _ = (K : ℝ) * (2 * Y ^ (-β)) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ Real.sqrt Y * (2 * Y ^ (-β)) := by gcongr
        _ = 2 * Y ^ (1 / 2 - β) := by
            rw [Real.sqrt_eq_rpow, show Y ^ (1 / 2 : ℝ) * (2 * Y ^ (-β)) =
              2 * (Y ^ (1 / 2 : ℝ) * Y ^ (-β)) by ring, ← Real.rpow_add hY_pos,
              show (1 / 2 : ℝ) + -β = 1 / 2 - β by ring]
        _ ≤ 4 * Y ^ (1 / 2 - β) := by linarith [Real.rpow_nonneg hY_pos.le (1 / 2 - β)]
    have hT4 : ‖∑ b ∈ Icc 1 K, (((b : ℝ) ^ (-β) : ℝ) : ℂ) *
          ∑ a ∈ Ioc K ⌊Y / (b : ℝ)⌋₊, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ)‖ ≤
        12 * P * (Y ^ δ / δ) * Y ^ (-(1 / 2 : ℝ)) := by
      have hsumB : ∑ b ∈ Icc 1 K, (b : ℝ) ^ (-β) ≤ 2 * (Y ^ (δ / 2) / δ) := by
        have h1 : ∑ b ∈ Icc 1 K, (b : ℝ) ^ (-β) ≤ (Real.sqrt Y) ^ δ / δ + 2 :=
          sum_rpow_neg_le_add_two hβ0 hβ_hi (by linarith : 1 ≤ Real.sqrt Y)
        have hsqrt_pow : (Real.sqrt Y) ^ δ = Y ^ (δ / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hY_pos.le]; congr 1; ring
        rw [hsqrt_pow] at h1
        have h2_le : (2 : ℝ) ≤ Y ^ (δ / 2) / δ := by
          rw [le_div_iff₀ hδ]
          have hge1 : (1 : ℝ) ≤ Y ^ (δ / 2) := Real.one_le_rpow (by linarith) (by positivity)
          have h2δ : 2 * δ ≤ 1 := by dsimp [δ]; linarith
          linarith
        linarith
      calc ‖∑ b ∈ Icc 1 K, (((b : ℝ) ^ (-β) : ℝ) : ℂ) *
              ∑ a ∈ Ioc K ⌊Y / (b : ℝ)⌋₊, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ)‖
          ≤ ∑ b ∈ Icc 1 K, (b : ℝ) ^ (-β) * (2 * P * (K : ℝ) ^ (-β)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg b) _)]
            exact mul_le_mul_of_nonneg_left
              (norm_sum_Ioc_mul_rpow_neg_le (by omega) hχ_prim hβ0 hK1)
              (Real.rpow_nonneg (Nat.cast_nonneg b) _)
        _ = (∑ b ∈ Icc 1 K, (b : ℝ) ^ (-β)) * (2 * P * (K : ℝ) ^ (-β)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * (Y ^ (δ / 2) / δ)) * (2 * P * (2 * Y ^ (-(β / 2)))) :=
            mul_le_mul hsumB (by gcongr) (by positivity) (by positivity)
        _ = 8 * P * (Y ^ δ / δ) * Y ^ (-(1 / 2 : ℝ)) := by
            rw [show (2 * (Y ^ (δ / 2) / δ)) * (2 * P * (2 * Y ^ (-(β / 2)))) =
              8 * P * (Y ^ (δ / 2) * Y ^ (-(β / 2)) / δ) by ring, ← Real.rpow_add hY_pos,
              show δ / 2 + -(β / 2) = δ + -(1 / 2 : ℝ) by dsimp [δ]; ring,
              Real.rpow_add hY_pos]; ring
        _ ≤ 12 * P * (Y ^ δ / δ) * Y ^ (-(1 / 2 : ℝ)) := by
            have : 0 ≤ P * (Y ^ δ / δ) * Y ^ (-(1 / 2 : ℝ)) := by positivity
            linarith
    have hrearr :
        (((Y ^ δ / δ : ℝ) : ℂ) * (∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ)) +
          ((eulerMaclaurinConst β : ℝ) : ℂ) * (∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ)) +
          (∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ) * ((errB a : ℝ) : ℂ)) +
          (∑ b ∈ Icc 1 K, (((b : ℝ) ^ (-β) : ℝ) : ℂ) *
            ∑ a ∈ Ioc K ⌊Y / (b : ℝ)⌋₊, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ))) -
          ((Y ^ δ / δ : ℝ) : ℂ) * χ.LFunction 1 =
        ((Y ^ δ / δ : ℝ) : ℂ) *
          ((∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ)) - χ.LFunction 1) +
        ((eulerMaclaurinConst β : ℝ) : ℂ) * (∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ)) +
        (∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ) * ((errB a : ℝ) : ℂ)) +
        (∑ b ∈ Icc 1 K, (((b : ℝ) ^ (-β) : ℝ) : ℂ) *
          ∑ a ∈ Ioc K ⌊Y / (b : ℝ)⌋₊, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ)) := by ring
    rw [hrearr]
    have htri : ‖((Y ^ δ / δ : ℝ) : ℂ) *
          ((∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ)) - χ.LFunction 1) +
        ((eulerMaclaurinConst β : ℝ) : ℂ) * (∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ)) +
        (∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ) * ((errB a : ℝ) : ℂ)) +
        (∑ b ∈ Icc 1 K, (((b : ℝ) ^ (-β) : ℝ) : ℂ) *
          ∑ a ∈ Ioc K ⌊Y / (b : ℝ)⌋₊, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ))‖ ≤
        ‖((Y ^ δ / δ : ℝ) : ℂ) *
          ((∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ)) - χ.LFunction 1)‖ +
        ‖((eulerMaclaurinConst β : ℝ) : ℂ) *
          (∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ))‖ +
        ‖∑ a ∈ Icc 1 K, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ) * ((errB a : ℝ) : ℂ)‖ +
        ‖∑ b ∈ Icc 1 K, (((b : ℝ) ^ (-β) : ℝ) : ℂ) *
          ∑ a ∈ Ioc K ⌊Y / (b : ℝ)⌋₊, χ a * (((a : ℝ) ^ (-β) : ℝ) : ℂ)‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith [htri, hT1, hT2, hT3, hT4]
  have hcast_eq : (((convBetaSum χ β Y - Y ^ δ / δ * (χ.LFunction 1).re : ℝ) : ℂ)) =
      ((convBetaSum χ β Y : ℝ) : ℂ) - ((Y ^ δ / δ : ℝ) : ℂ) * χ.LFunction 1 := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, hL1_eq]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast_eq]; exact hnorm_diff

end DirichletCharacter
