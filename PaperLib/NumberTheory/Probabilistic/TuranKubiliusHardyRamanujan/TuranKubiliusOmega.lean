module

public import PaperLib.NumberTheory.Probabilistic.Core.TuranKubiliusInequality

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharper Turán–Kubilius Inequality, Mertens Asymptotics, and Hardy–Ramanujan Normal Order

This module extends `PaperLib.NumberTheory.Probabilistic.Core.TuranKubiliusInequality` with:

- Real-valued and `AddCommGroup`-valued API for additive and strongly additive arithmetic
  functions, prime-factor decompositions for strongly and completely additive functions, and
  comparison properties of `ω` and `Ω` (`ω n ≤ Ω n`, additivity of `Ω - ω`, equality on
  squarefree integers).
- Effective Mertens second theorem and its explicit `O(1 / log x)` asymptotic error with the
  Meissel–Mertens constant.
- A direct prime-power covariance cancellation proof of a sharper real-valued Turán–Kubilius
  variance inequality (constant `56`), together with its unweighted-mean (`114`), strongly
  additive prime-only (`226`), and two-function covariance (`56`) forms.
- A general Hardy–Ramanujan normal order theorem for bounded nonnegative strongly additive
  functions, the classical `log (log x)` normal order theorems for `ω(n)` and `Ω(n)`, and the
  normal order bound for `Ω(n) - ω(n)` via its exact first moment `≤ 1`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

open Filter Finset
open scoped Asymptotics Topology ArithmeticFunction.omega ArithmeticFunction.Omega

namespace NumberTheory.PlunneckePellKubilius

open NumberTheory.TuranKubilius

/-! ### Additive and strongly additive arithmetic functions -/

section AdditiveFunctions

/-- Real-valued characterization of `IsAdditiveArithFn`. -/
theorem isAdditiveArithFn_real_iff {f : ℕ → ℝ} :
    IsAdditiveArithFn f ↔
      f 1 = 0 ∧ ∀ ⦃m n : ℕ⦄, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n :=
  isAdditiveArithFn_iff

/-- Real-valued characterization of `IsStronglyAdditiveArithFn`. -/
theorem isStronglyAdditiveArithFn_real_iff {f : ℕ → ℝ} :
    IsStronglyAdditiveArithFn f ↔
      IsAdditiveArithFn f ∧ ∀ ⦃p k : ℕ⦄, p.Prime → 1 ≤ k → f (p ^ k) = f p :=
  isStronglyAdditiveArithFn_iff

/-- Negation preserves additivity for arithmetic functions valued in an `AddCommGroup`. -/
theorem IsAdditiveArithFn.neg {M : Type*} [AddCommGroup M] {f : ℕ → M}
    (hf : IsAdditiveArithFn f) : IsAdditiveArithFn (fun n ↦ -f n) :=
  ⟨by dsimp only; rw [hf.map_one, neg_zero], fun m n hm hn hc ↦ by
    dsimp only; rw [hf.map_mul_of_coprime hm hn hc, neg_add]⟩

/-- Pointwise difference of two additive arithmetic functions valued in an `AddCommGroup`. -/
theorem IsAdditiveArithFn.sub {M : Type*} [AddCommGroup M] {f g : ℕ → M}
    (hf : IsAdditiveArithFn f) (hg : IsAdditiveArithFn g) :
    IsAdditiveArithFn (fun n ↦ f n - g n) := by
  simpa only [sub_eq_add_neg] using hf.add (IsAdditiveArithFn.neg hg)

/-- Negation preserves strong additivity in an `AddCommGroup`. -/
theorem IsStronglyAdditiveArithFn.neg {M : Type*} [AddCommGroup M] {f : ℕ → M}
    (hf : IsStronglyAdditiveArithFn f) : IsStronglyAdditiveArithFn (fun n ↦ -f n) :=
  ⟨IsAdditiveArithFn.neg hf.isAdditiveArithFn, fun p k hp hk ↦ by
    dsimp only; rw [hf.map_prime_pow hp hk]⟩

/-- Pointwise difference of two strongly additive arithmetic functions in an `AddCommGroup`. -/
theorem IsStronglyAdditiveArithFn.sub {M : Type*} [AddCommGroup M] {f g : ℕ → M}
    (hf : IsStronglyAdditiveArithFn f) (hg : IsStronglyAdditiveArithFn g) :
    IsStronglyAdditiveArithFn (fun n ↦ f n - g n) := by
  simpa only [sub_eq_add_neg] using hf.add (IsStronglyAdditiveArithFn.neg hg)

/-- Prime-factor sum decomposition of a strongly additive function on nonzero naturals. -/
theorem IsStronglyAdditiveArithFn.sum_primeFactors_eq {M : Type*} [AddCommMonoid M]
    {f : ℕ → M} (hf : IsStronglyAdditiveArithFn f) {n : ℕ} (hn : n ≠ 0) :
    f n = ∑ p ∈ n.primeFactors, f p :=
  hf.sum_primeFactors hn

/-- Prime-factor decomposition of a completely additive function on nonzero naturals. -/
theorem completelyAdditive_sum_primeFactors_eq {M : Type*} [AddCommMonoid M]
    {f : ℕ → M} (hf1 : f 1 = 0)
    (hfmul : ∀ ⦃m n : ℕ⦄, m ≠ 0 → n ≠ 0 → f (m * n) = f m + f n)
    {n : ℕ} (hn : n ≠ 0) :
    f n = ∑ p ∈ n.primeFactors, n.factorization p • f p := by
  have hadd : IsAdditiveArithFn f := ⟨hf1, fun m n hm hn _ ↦ hfmul hm hn⟩
  have hpow : ∀ {p : ℕ}, p ≠ 0 → ∀ k : ℕ, f (p ^ k) = k • f p := by
    intro p hp k; induction k with
    | zero => simp [hf1]
    | succ k ih => rw [pow_succ, hfmul (pow_ne_zero k hp) hp, ih, succ_nsmul]
  rw [hadd.sum_primeFactors hn]
  exact sum_congr rfl fun p hp ↦ hpow (Nat.prime_of_mem_primeFactors hp).ne_zero _

/-- The real-valued prime-factor counting function `n ↦ (ω n : ℝ)` is strongly additive. -/
theorem isStronglyAdditiveArithFn_omega_real :
    IsStronglyAdditiveArithFn (fun n : ℕ ↦ (ω n : ℝ)) :=
  isStronglyAdditiveArithFn_cardDistinctFactors.comp_addMonoidHom (Nat.castAddMonoidHom ℝ)

/-- The real-valued prime-factor-with-multiplicity function `n ↦ (Ω n : ℝ)` is additive. -/
theorem isAdditiveArithFn_bigOmega_real :
    IsAdditiveArithFn (fun n : ℕ ↦ (Ω n : ℝ)) :=
  isAdditiveArithFn_cardFactors.comp_addMonoidHom (Nat.castAddMonoidHom ℝ)

/-- The real-valued excess multiplicity function `n ↦ (Ω n : ℝ) - (ω n : ℝ)` is additive. -/
theorem isAdditiveArithFn_bigOmega_sub_omega :
    IsAdditiveArithFn (fun n : ℕ ↦ (Ω n : ℝ) - (ω n : ℝ)) :=
  IsAdditiveArithFn.sub isAdditiveArithFn_bigOmega_real
    isStronglyAdditiveArithFn_omega_real.isAdditiveArithFn

private lemma bigOmega_eq_sum_factorization {n : ℕ} (hn : n ≠ 0) :
    Ω n = ∑ p ∈ n.primeFactors, n.factorization p := by
  have h := completelyAdditive_sum_primeFactors_eq (f := fun k ↦ Ω k)
    (by simp) (fun a b ha hb ↦ ArithmeticFunction.cardFactors_mul ha hb) hn
  exact h.trans (sum_congr rfl fun p hp ↦ by
    rw [smul_eq_mul, ArithmeticFunction.cardFactors_apply_prime
      (Nat.prime_of_mem_primeFactors hp), mul_one])

/-- Every natural number satisfies `ω n ≤ Ω n`. -/
theorem omega_le_bigOmega (n : ℕ) : ω n ≤ Ω n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [isStronglyAdditiveArithFn_cardDistinctFactors.sum_primeFactors hn,
      bigOmega_eq_sum_factorization hn]
    refine sum_le_sum fun p hp ↦ ?_
    rw [ArithmeticFunction.cardDistinctFactors_apply_prime (Nat.prime_of_mem_primeFactors hp)]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))

/-- On every squarefree natural number, `ω n = Ω n`. -/
theorem omega_eq_bigOmega_of_squarefree {n : ℕ} (hn : Squarefree n) : ω n = Ω n := by
  have hn0 : n ≠ 0 := hn.ne_zero
  rw [isStronglyAdditiveArithFn_cardDistinctFactors.sum_primeFactors hn0,
    bigOmega_eq_sum_factorization hn0]
  refine sum_congr rfl fun p hp ↦ ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  rw [ArithmeticFunction.cardDistinctFactors_apply_prime hpr]
  have hpos : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
  have hle1 : n.factorization p ≤ 1 := by
    by_contra hgt
    have hsq : p * p ∣ n := by
      rw [← sq]; exact (hpr.pow_dvd_iff_le_factorization hn0).mpr (by omega)
    exact hpr.ne_one (Nat.isUnit_iff.mp (hn p hsq))
  omega

/-- Concrete separation witness showing `ω 12 = 2 < 3 = Ω 12` and `(Ω 12 : ℝ) - (ω 12 : ℝ) = 1`. -/
theorem additive_omega_bigOmega_separation_witness :
    ω 12 = 2 ∧ Ω 12 = 3 ∧ ω 12 < Ω 12 ∧ (Ω 12 : ℝ) - (ω 12 : ℝ) = 1 := by
  have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
  have hw : ω 12 = 2 := by
    rw [h12, isStronglyAdditiveArithFn_cardDistinctFactors.map_mul_of_coprime
      (by decide) (by decide) (by decide : (2 ^ 2).Coprime 3),
      ArithmeticFunction.cardDistinctFactors_apply_prime_pow Nat.prime_two (by decide),
      ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_three]
  have hW : Ω 12 = 3 := by
    rw [h12, ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two,
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_three]
  exact ⟨hw, hW, by omega, by rw [hw, hW]; norm_num⟩

end AdditiveFunctions

/-! ### Mertens's second theorem and effective `O(1 / log x)` error -/

section MertensSecondEffective

/-- Quantitative Mertens second theorem with the Meissel–Mertens constant for all `x ≥ 2`:
`|mertensSecondSum x - log (log x) - meisselMertensConstant| ≤ 15 / log x`. -/
theorem mertensSecond_effective_error_le {x : ℝ} (hx : 2 ≤ x) :
    |EulerProduct.mertensSecondSum x - Real.log (Real.log x) -
      EulerProduct.meisselMertensConstant| ≤ 15 / Real.log x :=
  EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx

/-- Explicit `O(1 / log x)` asymptotic form of Mertens's second theorem:
`mertensSecondSum x - log (log x) - meisselMertensConstant = O(1 / log x)` as `x → ∞`. -/
theorem mertensSecond_asymptotic_invLog :
    (fun x : ℝ ↦ EulerProduct.mertensSecondSum x - Real.log (Real.log x) -
      EulerProduct.meisselMertensConstant) =O[atTop] (fun x : ℝ ↦ 1 / Real.log x) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨15, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hlog_pos), mul_one_div]
  exact mertensSecond_effective_error_le hx

/-- Mertens's prime reciprocal sum diverges to `+∞` as `x → ∞`. -/
theorem mertensSecondSum_tendsto_atTop :
    Tendsto EulerProduct.mertensSecondSum atTop atTop :=
  (EulerProduct.tendsto_mertensSecondSum_sub_log_log.add_atTop
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).congr fun x ↦ by
      dsimp only [Function.comp_def]; ring

end MertensSecondEffective

/-! ### Sharper Turán–Kubilius inequality via prime-power covariance cancellation -/

section SharperTuranKubilius

private lemma sum_Ico_one_two_pow_inv_le (r : ℕ) :
    ∑ k ∈ Ico (1 : ℕ) (2 ^ r), (1 : ℝ) / (k : ℝ) ≤ (r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : Ico (1 : ℕ) (2 ^ (r + 1)) =
        Ico (1 : ℕ) (2 ^ r) ∪ Ico ((2 : ℕ) ^ r) (2 ^ (r + 1)) := by
      ext k; simp only [mem_Ico, mem_union]
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have h2 : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ r)
      omega
    have hdisj : Disjoint (Ico (1 : ℕ) (2 ^ r)) (Ico ((2 : ℕ) ^ r) (2 ^ (r + 1))) :=
      disjoint_left.mpr fun k hk1 hk2 ↦ by
        have := (mem_Ico.mp hk1).2; have := (mem_Ico.mp hk2).1; omega
    have hblock : ∑ k ∈ Ico ((2 : ℕ) ^ r) (2 ^ (r + 1)), (1 : ℝ) / (k : ℝ) ≤ 1 := by
      have hpow_pos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
      calc ∑ k ∈ Ico ((2 : ℕ) ^ r) (2 ^ (r + 1)), (1 : ℝ) / (k : ℝ)
          ≤ ∑ _k ∈ Ico ((2 : ℕ) ^ r) (2 ^ (r + 1)), (1 : ℝ) / (2 ^ r : ℝ) :=
            sum_le_sum fun k hk ↦ one_div_le_one_div_of_le hpow_pos
              (by exact_mod_cast (mem_Ico.mp hk).1)
        _ = ((Ico ((2 : ℕ) ^ r) (2 ^ (r + 1))).card : ℝ) * (1 / (2 ^ r : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
        _ = 1 := by
            rw [Nat.card_Ico, show 2 ^ (r + 1) - 2 ^ r = 2 ^ r by rw [pow_succ]; omega,
              Nat.cast_pow, Nat.cast_ofNat]
            field_simp [hpow_pos.ne']
    rw [hsplit, sum_union hdisj, Nat.cast_succ]; linarith

private lemma sum_primes_gt_sqrt_inv_le_nine {x : ℝ} (hx : 1 ≤ x) :
    ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)),
      (1 : ℝ) / (p : ℝ) ≤ 9 := by
  by_cases hx64 : x < 64
  · have hfl : ⌊x⌋₊ < 64 := (Nat.floor_lt (by linarith)).mpr (by exact_mod_cast hx64)
    have hsub : (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)) ⊆
        Ico (1 : ℕ) (2 ^ 6) := fun p hp ↦ by
      have hpm := Nat.mem_primesLE.mp (mem_filter.mp hp).1
      exact mem_Ico.mpr ⟨hpm.2.pos, by omega⟩
    have hle := (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_Ico_one_two_pow_inv_le 6)
    linarith [show ((6 : ℕ) : ℝ) ≤ 9 by norm_num]
  · have hx64' : 64 ≤ x := le_of_not_gt hx64
    have hsqrt2 : 2 ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
    have hsqrt_le : Real.sqrt x ≤ x :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_mul_self (by linarith))
    have hlogx : 4.15 < Real.log x := by
      have h64 : Real.log 64 = 6 * Real.log 2 := by
        rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_le_log (by norm_num) hx64', Real.log_two_gt_d9]
    have hlog_sq_pos : 0 < Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt (by linarith)]; linarith
    have hflt_sub : (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)) ⊆
        Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊Real.sqrt x⌋₊ := fun p hp ↦
      mem_sdiff.mpr ⟨(mem_filter.mp hp).1, fun hps ↦ by
        linarith [(mem_filter.mp hp).2, (Nat.cast_le.mpr (Nat.mem_primesLE.mp hps).1).trans
          (Nat.floor_le (by positivity))]⟩
    have h1 : ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)),
          (1 : ℝ) / (p : ℝ) ≤ (1 / Real.log (Real.sqrt x)) *
          ∑ p ∈ Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊Real.sqrt x⌋₊,
            Real.log (p : ℝ) / (p : ℝ) := by
      calc _ ≤ ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)),
              (1 / Real.log (Real.sqrt x)) * (Real.log (p : ℝ) / (p : ℝ)) :=
            sum_le_sum fun p hp ↦ by
              have hlt := Real.log_le_log (by positivity) (mem_filter.mp hp).2.le
              rw [show (1 / Real.log (Real.sqrt x)) * (Real.log (p : ℝ) / (p : ℝ)) =
                  (Real.log (p : ℝ) / Real.log (Real.sqrt x)) * (1 / (p : ℝ)) by ring]
              exact le_mul_of_one_le_left (by positivity) ((one_le_div hlog_sq_pos).mpr hlt)
        _ = (1 / Real.log (Real.sqrt x)) * _ := (mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hflt_sub fun p _ _ ↦
              div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)) (by positivity)
    have hdiff_le : ∑ p ∈ Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊Real.sqrt x⌋₊,
        Real.log (p : ℝ) / (p : ℝ) ≤ Real.log x / 2 + 14 := by
      have hm_x := (abs_le.mp (abs_sum_primesLE_log_div_sub_log_le (by linarith : 2 ≤ x))).2
      have hm_sq := (abs_le.mp (abs_sum_primesLE_log_div_sub_log_le hsqrt2)).1
      rw [sum_sdiff_eq_sub fun p hp ↦ Nat.mem_primesLE.mpr
        ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_mono hsqrt_le),
          (Nat.mem_primesLE.mp hp).2⟩, Real.log_sqrt (by linarith)] at *
      linarith
    have h2 : (1 / Real.log (Real.sqrt x)) * (Real.log x / 2 + 14) = 1 + 28 / Real.log x := by
      rw [Real.log_sqrt (by linarith)]; have hl : Real.log x ≠ 0 := by linarith
      field_simp; ring
    have h28 : 28 / Real.log x ≤ 8 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith [h1.trans (mul_le_mul_of_nonneg_left hdiff_le (by positivity))]

/-- Sharp large prime-power reciprocal bound: for every `x ≥ 1`,
`∑_{q ∈ primePowersLE x, √x < q} 1 / q ≤ 10`. -/
theorem sum_large_primePowers_inv_le_sharp {x : ℝ} (hx : 1 ≤ x) :
    ∑ q ∈ (primePowersLE x).filter (fun q : ℕ ↦ Real.sqrt x < (q : ℝ)),
      (1 : ℝ) / (q : ℝ) ≤ 10 := by
  let L := (primePowersLE x).filter (fun q : ℕ ↦ Real.sqrt x < (q : ℝ))
  have hL1 : L.filter Nat.Prime ⊆
      (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)) := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hqL, hp⟩; rcases mem_filter.mp hqL with ⟨hqx, hgt⟩
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(mem_primePowersLE.mp hqx).1, hp⟩, hgt⟩
  have hL2 : L.filter (fun q ↦ ¬ q.Prime) ⊆ (primePowersLE x).filter (fun q ↦ ¬ q.Prime) :=
    fun q hq ↦ mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
  have hb1 := (sum_le_sum_of_subset_of_nonneg hL1 fun _ _ _ ↦ by positivity).trans
    (sum_primes_gt_sqrt_inv_le_nine hx)
  have hb2 := (sum_le_sum_of_subset_of_nonneg hL2 fun _ _ _ ↦ by positivity).trans
    (sum_higher_primePowers_inv_le x)
  change ∑ q ∈ L, (1 : ℝ) / (q : ℝ) ≤ 10
  rw [← filter_union_filter_not_eq Nat.Prime L,
    sum_union (disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
  linarith

private lemma sum_primesLE_inv_mul_pred_le_one (M : ℕ) :
    ∑ p ∈ Nat.primesLE M, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
  have hIcc : ∑ m ∈ Icc 2 M, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 := by
    rcases lt_or_ge M 2 with hM | hM
    · rw [Icc_eq_empty (by omega), sum_empty]; exact zero_le_one
    · have htele : ∑ m ∈ Icc 2 M, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) = 1 - 1 / (M : ℝ) := by
        induction M, hM using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          rw [sum_Icc_succ_top (by omega), ih]; push_cast
          rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring]
          field_simp [show (k : ℝ) ≠ 0 by positivity, show (k : ℝ) + 1 ≠ 0 by positivity]; ring
      linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
  exact (sum_le_sum_of_subset_of_nonneg
    (fun p hp ↦ mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le, (Nat.mem_primesLE.mp hp).1⟩)
    fun m hm _ ↦ by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
      exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))).trans hIcc

private lemma sum_Icc_two_geom_inv_pow_le {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ k ∈ Icc 2 K, (1 : ℝ) / (p : ℝ) ^ k ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  simp_rw [← one_div_pow, pow_add, ← mul_sum]
  rw [geom_sum_eq (by rw [one_div, inv_ne_one]; exact hp1.ne'),
    show ((1 / (p : ℝ)) ^ (Order.succ K - 2) - 1) / (1 / (p : ℝ) - 1) =
      (1 - (1 / (p : ℝ)) ^ (Order.succ K - 2)) / (1 - 1 / (p : ℝ)) by
        rw [← neg_sub (1 : ℝ), ← neg_sub (1 : ℝ), neg_div_neg_eq]]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_self 1 (by positivity))
    (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp1.le))) (sq_nonneg _)).trans_eq ?_
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]

private lemma sum_Icc_one_geom_inv_pow_le {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ k ∈ Icc 1 K, (1 : ℝ) / (p : ℝ) ^ k ≤ 1 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  · rw [← add_sum_Ioc_eq_sum_Icc (Nat.one_le_iff_ne_zero.mpr hK), pow_one,
      show Ioc 1 K = Icc 2 K by ext k; simp only [mem_Ioc, mem_Icc]; omega]
    have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have h2 := sum_Icc_two_geom_inv_pow_le hp K
    have h3 : (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 2 := by
      rw [one_div_le_one_div (mul_pos (by linarith) (by linarith)) (by norm_num)]; nlinarith
    linarith

private lemma sum_primePowersLE_eq_sigma {M : Type*} [AddCommMonoid M] (g : ℕ → M) (x : ℝ) :
    ∑ q ∈ primePowersLE x, g q =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ k ∈ Icc 1 (Nat.log p ⌊x⌋₊), g (p ^ k) := by
  let N : ℕ := ⌊x⌋₊
  have hbij : ∑ q ∈ primePowersLE x, g q =
      ∑ u ∈ (Nat.primesLE N).sigma fun p ↦ Icc 1 (Nat.log p N), g (u.1 ^ u.2) := by
    refine sum_nbij' (fun q ↦ ⟨q.minFac, q.factorization q.minFac⟩) (fun u ↦ u.1 ^ u.2)
      (fun q hq ↦ ?_) (fun u hu ↦ ?_)
      (fun q hq ↦ (mem_primePowersLE.mp hq).2.minFac_pow_factorization_eq) (fun u hu ↦ ?_)
      (fun q hq ↦ by rw [(mem_primePowersLE.mp hq).2.minFac_pow_factorization_eq])
    · rcases mem_primePowersLE.mp hq with ⟨hqN, hpp⟩
      have hp := Nat.minFac_prime hpp.ne_one
      exact mem_sigma.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.minFac_le hpp.pos).trans hqN, hp⟩,
        mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Nat.factorization_minFac_ne_zero hpp.one_lt),
          Nat.le_log_of_pow_le hp.one_lt (hpp.minFac_pow_factorization_eq.le.trans hqN)⟩⟩
    · rcases mem_sigma.mp hu with ⟨hpN, hk⟩
      have hpr := (Nat.mem_primesLE.mp hpN).2
      have hN0 : N ≠ 0 := by have := hpr.two_le; have := (Nat.mem_primesLE.mp hpN).1; omega
      exact mem_primePowersLE.mpr ⟨(Nat.pow_le_pow_right hpr.pos (mem_Icc.mp hk).2).trans
        (Nat.pow_log_le_self u.1 hN0), hpr.isPrimePow.pow (by have := (mem_Icc.mp hk).1; omega)⟩
    · rcases mem_sigma.mp hu with ⟨hpN, hk⟩
      have hpr := (Nat.mem_primesLE.mp hpN).2
      have hk0 : u.2 ≠ 0 := by have := (mem_Icc.mp hk).1; omega
      ext <;> dsimp
      · exact hpr.pow_minFac hk0
      · rw [hpr.pow_minFac hk0, Nat.factorization_pow_self hpr]
  rw [hbij, sum_sigma']

private lemma sum_filter_minFac_inv_le_one (Q : Finset ℕ) (hQ : ∀ q ∈ Q, IsPrimePow q)
    {p : ℕ} (hp : p.Prime) :
    ∑ q ∈ Q with q.minFac = p, (1 : ℝ) / (q : ℝ) ≤ 1 := by
  let S := Q.filter (fun q ↦ q.minFac = p)
  let K := S.sup (fun q ↦ q.factorization p)
  let emb : ℕ → ℕ := fun q ↦ q.factorization p
  have hmaps : ∀ q ∈ S, emb q ∈ Icc 1 K := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hqQ, hmf⟩
    have hpos : 1 ≤ emb q := by
      dsimp [emb]; rw [← hmf]
      exact Nat.pos_of_ne_zero (Nat.factorization_minFac_ne_zero (hQ q hqQ).one_lt)
    exact mem_Icc.mpr ⟨hpos, Finset.le_sup (f := emb) hq⟩
  have hinj : ∀ q₁ ∈ S, ∀ q₂ ∈ S, emb q₁ = emb q₂ → q₁ = q₂ := fun q₁ hq₁ q₂ hq₂ heq ↦ by
    rw [← (hQ q₁ (mem_filter.mp hq₁).1).minFac_pow_factorization_eq,
      ← (hQ q₂ (mem_filter.mp hq₂).1).minFac_pow_factorization_eq,
      (mem_filter.mp hq₁).2, (mem_filter.mp hq₂).2]
    exact congrArg (p ^ ·) heq
  exact ((sum_congr rfl fun q hq ↦ by
    have heq := (hQ q (mem_filter.mp hq).1).minFac_pow_factorization_eq
    rw [(mem_filter.mp hq).2] at heq; dsimp [emb]; rw [← Nat.cast_pow, heq]).trans
    (sum_image (f := fun k ↦ (1 : ℝ) / (p : ℝ) ^ k) hinj).symm).trans_le
    ((sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps)
      fun _ _ _ ↦ by positivity).trans (sum_Icc_one_geom_inv_pow_le hp K))

private lemma sq_sum_div_le_mul_sum_inv {S : Finset ℕ} (hS : ∀ q ∈ S, (0 : ℝ) < (q : ℝ))
    (a : ℕ → ℝ) :
    (∑ q ∈ S, a q / (q : ℝ)) ^ 2 ≤
      (∑ q ∈ S, (a q) ^ 2 / (q : ℝ)) * ∑ q ∈ S, (1 : ℝ) / (q : ℝ) := by
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun q ↦ a q / Real.sqrt q) (fun q ↦ 1 / Real.sqrt q)
  have hL : ∑ q ∈ S, (a q / Real.sqrt q) * (1 / Real.sqrt q) = ∑ q ∈ S, a q / (q : ℝ) :=
    sum_congr rfl fun q hq ↦ by rw [div_mul_div_comm, mul_one, ← sq, Real.sq_sqrt (hS q hq).le]
  have hR1 : ∑ q ∈ S, (a q / Real.sqrt q) ^ 2 = ∑ q ∈ S, (a q) ^ 2 / (q : ℝ) :=
    sum_congr rfl fun q hq ↦ by rw [div_pow, Real.sq_sqrt (hS q hq).le]
  have hR2 : ∑ q ∈ S, (1 / Real.sqrt q) ^ 2 = ∑ q ∈ S, (1 : ℝ) / (q : ℝ) :=
    sum_congr rfl fun q hq ↦ by rw [div_pow, one_pow, Real.sq_sqrt (hS q hq).le]
  rwa [hL, hR1, hR2] at hcs

private lemma card_filter_dvd_Icc (N d : ℕ) (hd : 0 < d) :
    ((Icc 1 N).filter (d ∣ ·)).card = N / d := by
  have himg : (Icc 1 N).filter (d ∣ ·) = (Icc 1 (N / d)).image (d * ·) := by
    ext k; simp only [mem_filter, mem_Icc, mem_image]; constructor
    · rintro ⟨⟨hk1, hkN⟩, ⟨j, rfl⟩⟩
      exact ⟨j, ⟨by rcases eq_or_ne j 0 with rfl | _ <;> [simp at hk1; omega],
        (Nat.le_div_iff_mul_le hd).mpr (mul_comm d j ▸ hkN)⟩, rfl⟩
    · rintro ⟨j, ⟨hj1, hjM⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd hj1, mul_comm d j ▸ (Nat.le_div_iff_mul_le hd).mp hjM⟩,
        dvd_mul_right d j⟩
  rw [himg, card_image_of_injective _ (mul_right_injective₀ hd.ne'), Nat.card_Icc,
    Nat.add_sub_cancel]

private noncomputable def divRem (N d : ℕ) : ℝ := ((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)

private lemma divRem_bounds (N d : ℕ) (hd : 0 < d) : -1 ≤ divRem N d ∧ divRem N d ≤ 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlo : (N : ℝ) < (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
    exact_mod_cast (mul_comm d (N / d + 1) ▸ Nat.lt_mul_div_succ N hd)
  have hhi : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N d
  have hlt : (N : ℝ) / (d : ℝ) - 1 < ((N / d : ℕ) : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]; linarith
  have hle : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := (le_div_iff₀ hd_pos).mpr hhi
  rw [divRem]; constructor <;> linarith

private noncomputable def centeredInd (q n : ℕ) : ℝ :=
  (if exactPrimePowDvd q n then (1 : ℝ) else 0) - primePowerDensity q

private lemma indicator_exactPrimePowDvd_eq {q : ℕ} (hq : IsPrimePow q) (n : ℕ) :
    (if exactPrimePowDvd q n then (1 : ℝ) else 0) =
      (if q ∣ n then (1 : ℝ) else 0) - (if q.minFac * q ∣ n then (1 : ℝ) else 0) := by
  by_cases hmq : q.minFac * q ∣ n
  · simp [exactPrimePowDvd_iff, hmq, dvd_trans (dvd_mul_left q q.minFac) hmq]
  · by_cases hq_dvd : q ∣ n <;> simp [exactPrimePowDvd_iff, hq, hmq, hq_dvd]

private lemma abs_sum_centeredInd_le_one (N : ℕ) {q : ℕ} (hq : IsPrimePow q) :
    |∑ n ∈ Icc 1 N, centeredInd q n| ≤ 1 := by
  have hsum : ∑ n ∈ Icc 1 N, centeredInd q n = divRem N q - divRem N (q.minFac * q) := by
    simp_rw [centeredInd, sum_sub_distrib, indicator_exactPrimePowDvd_eq hq, sum_sub_distrib,
      ← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel,
      card_filter_dvd_Icc N q hq.pos,
      card_filter_dvd_Icc N (q.minFac * q) (Nat.mul_pos (Nat.minFac_pos q) hq.pos)]
    rw [primePowerDensity_def, divRem, divRem]; ring
  have h1 := divRem_bounds N q hq.pos
  have h2 := divRem_bounds N (q.minFac * q) (Nat.mul_pos (Nat.minFac_pos q) hq.pos)
  rw [hsum, abs_le]; constructor <;> linarith

private lemma coprime_of_minFac_ne {q₁ q₂ : ℕ} (hq₁ : IsPrimePow q₁) (hq₂ : IsPrimePow q₂)
    (hne : q₁.minFac ≠ q₂.minFac) :
    q₁.Coprime q₂ ∧ (q₁.minFac * q₁).Coprime q₂ ∧
      q₁.Coprime (q₂.minFac * q₂) ∧ (q₁.minFac * q₁).Coprime (q₂.minFac * q₂) := by
  have hcop := (Nat.coprime_primes (Nat.minFac_prime hq₁.ne_one)
    (Nat.minFac_prime hq₂.ne_one)).mpr hne
  have h12 : q₁.Coprime q₂ := by
    rw [← hq₁.minFac_pow_factorization_eq, ← hq₂.minFac_pow_factorization_eq]; exact hcop.pow _ _
  have hp12 : q₁.minFac.Coprime q₂ := by
    rw [← hq₂.minFac_pow_factorization_eq]; exact hcop.pow_right _
  have h1p2 : q₁.Coprime q₂.minFac := by
    rw [← hq₁.minFac_pow_factorization_eq]; exact hcop.pow_left _
  exact ⟨h12, hp12.mul_left h12, h1p2.mul_right h12,
    (hcop.mul_left h1p2).mul_right (hp12.mul_left h12)⟩

private lemma prod_dvd_Icc_card_eq (N a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    ((Icc 1 N).filter (fun n ↦ a ∣ n ∧ b ∣ n)).card = N / (a * b) := by
  have hflt : (Icc 1 N).filter (fun n ↦ a ∣ n ∧ b ∣ n) = (Icc 1 N).filter (a * b ∣ ·) := by
    ext n; simp only [mem_filter]
    exact and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ hcop.mul_dvd_of_dvd_of_dvd h1 h2,
      fun h ↦ ⟨dvd_trans (dvd_mul_right a b) h, dvd_trans (dvd_mul_left b a) h⟩⟩
  rw [hflt, card_filter_dvd_Icc N (a * b) (Nat.mul_pos ha hb)]

private lemma abs_sum_centeredInd_mul_le_sharp (N : ℕ) {q₁ q₂ : ℕ}
    (hq₁ : IsPrimePow q₁) (hq₂ : IsPrimePow q₂) :
    |∑ n ∈ Icc 1 N, centeredInd q₁ n * centeredInd q₂ n| ≤
      3 + (if q₁ = q₂ then (N : ℝ) / (q₁ : ℝ) else 0) +
        (if q₁.minFac = q₂.minFac then (N : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) else 0) := by
  let δ₁ := primePowerDensity q₁; let δ₂ := primePowerDensity q₂
  let E₁ := ∑ n ∈ Icc 1 N, centeredInd q₁ n; let E₂ := ∑ n ∈ Icc 1 N, centeredInd q₂ n
  have hE₁ := abs_sum_centeredInd_le_one N hq₁; have hE₂ := abs_sum_centeredInd_le_one N hq₂
  have hδ₁_nn := primePowerDensity_nonneg q₁; have hδ₂_nn := primePowerDensity_nonneg q₂
  have hδ₁_half := primePowerDensity_le_half hq₁; have hδ₂_half := primePowerDensity_le_half hq₂
  have hδ₁_inv := primePowerDensity_le_inv q₁; have hδ₂_inv := primePowerDensity_le_inv q₂
  have hs_ind (q : ℕ) : ∑ n ∈ Icc 1 N, (if exactPrimePowDvd q n then (1 : ℝ) else 0) =
      (N : ℝ) * primePowerDensity q + ∑ n ∈ Icc 1 N, centeredInd q n := by
    simp_rw [centeredInd, sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]; ring
  have hexp : ∑ n ∈ Icc 1 N, centeredInd q₁ n * centeredInd q₂ n =
      (∑ n ∈ Icc 1 N, (if exactPrimePowDvd q₁ n then (1 : ℝ) else 0) *
        (if exactPrimePowDvd q₂ n then (1 : ℝ) else 0)) -
      (N : ℝ) * δ₁ * δ₂ - δ₂ * E₁ - δ₁ * E₂ := by
    have hs1 := hs_ind q₁; have hs2 := hs_ind q₂
    simp_rw [centeredInd, sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    dsimp [E₁, E₂, δ₁, δ₂]; rw [hs1, hs2]; ring
  have ht2 : |δ₂ * E₁| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hδ₂_nn]; nlinarith [abs_nonneg E₁]
  have ht3 : |δ₁ * E₂| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hδ₁_nn]; nlinarith [abs_nonneg E₂]
  by_cases hqq : q₁ = q₂
  · subst hqq
    have hind : ∑ n ∈ Icc 1 N, (if exactPrimePowDvd q₁ n then (1 : ℝ) else 0) *
        (if exactPrimePowDvd q₁ n then (1 : ℝ) else 0) = (N : ℝ) * δ₁ + E₁ := by
      simp_rw [show ∀ n, (if exactPrimePowDvd q₁ n then (1 : ℝ) else 0) *
          (if exactPrimePowDvd q₁ n then (1 : ℝ) else 0) =
          (if exactPrimePowDvd q₁ n then (1 : ℝ) else 0) from fun n ↦ by split_ifs <;> ring]
      exact hs_ind q₁
    rw [hexp, hind, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), show (N : ℝ) * δ₁ + E₁ - (N : ℝ) * δ₁ * δ₂ -
      δ₂ * E₁ - δ₁ * E₂ = (N : ℝ) * δ₁ * (1 - δ₁) + (1 - 2 * δ₁) * E₁ by
      dsimp [δ₁, δ₂, E₁, E₂]; ring]
    have ht1 : |(N : ℝ) * δ₁ * (1 - δ₁)| ≤ (N : ℝ) / (q₁ : ℝ) := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hδ₁_nn) (by linarith))]
      calc _ ≤ (N : ℝ) * δ₁ * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ (N : ℝ) * (1 / (q₁ : ℝ)) := by nlinarith [hδ₁_inv]
        _ = (N : ℝ) / (q₁ : ℝ) := by ring
    have htE : |(1 - 2 * δ₁) * E₁| ≤ 1 := by
      rw [abs_mul]; have h12 : |1 - 2 * δ₁| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg (1 - 2 * δ₁), abs_nonneg E₁]
    linarith [abs_add_le ((N : ℝ) * δ₁ * (1 - δ₁)) ((1 - 2 * δ₁) * E₁),
      show (0 : ℝ) ≤ (N : ℝ) / ((q₁ : ℝ) * (q₁ : ℝ)) by positivity]
  · by_cases hmf : q₁.minFac = q₂.minFac
    · have hind : ∑ n ∈ Icc 1 N, (if exactPrimePowDvd q₁ n then (1 : ℝ) else 0) *
          (if exactPrimePowDvd q₂ n then (1 : ℝ) else 0) = 0 := sum_eq_zero fun n hn ↦ by
        have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
        by_cases h1 : exactPrimePowDvd q₁ n <;> by_cases h2 : exactPrimePowDvd q₂ n
        · have e1 := (h1.eq_pow_factorization hn0).2; have e2 := (h2.eq_pow_factorization hn0).2
          rw [hmf] at e1; exact absurd (e1.trans e2.symm) hqq
        all_goals simp [h1, h2]
      rw [hexp, hind, ite_eq_right_iff.mpr (fun h ↦ absurd h hqq),
        ite_eq_left_iff.mpr (fun h ↦ absurd hmf h)]
      have ht1 : |-((N : ℝ) * δ₁ * δ₂)| ≤ (N : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
        rw [abs_neg, abs_of_nonneg (by positivity)]
        calc (N : ℝ) * δ₁ * δ₂ = (N : ℝ) * (δ₁ * δ₂) := by ring
          _ ≤ (N : ℝ) * ((1 / (q₁ : ℝ)) * (1 / (q₂ : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hδ₁_inv hδ₂_inv hδ₂_nn (by positivity))
                (Nat.cast_nonneg N)
          _ = (N : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by ring
      rw [show (0 : ℝ) - (N : ℝ) * δ₁ * δ₂ - δ₂ * E₁ - δ₁ * E₂ =
        -((N : ℝ) * δ₁ * δ₂) - δ₂ * E₁ - δ₁ * E₂ by ring]
      linarith [abs_sub (-((N : ℝ) * δ₁ * δ₂) - δ₂ * E₁) (δ₁ * E₂),
        abs_sub (-((N : ℝ) * δ₁ * δ₂)) (δ₂ * E₁)]
    · rcases coprime_of_minFac_ne hq₁ hq₂ hmf with ⟨hc12, hc32, hc14, hc34⟩
      let p₁ := q₁.minFac; let p₂ := q₂.minFac
      have hpq₁0 := Nat.mul_pos (Nat.minFac_pos q₁) hq₁.pos
      have hpq₂0 := Nat.mul_pos (Nat.minFac_pos q₂) hq₂.pos
      let R := divRem N (q₁ * q₂) + divRem N ((p₁ * q₁) * (p₂ * q₂)) -
        divRem N ((p₁ * q₁) * q₂) - divRem N (q₁ * (p₂ * q₂))
      have hprod_sum : ∑ n ∈ Icc 1 N, (if exactPrimePowDvd q₁ n then (1 : ℝ) else 0) *
          (if exactPrimePowDvd q₂ n then (1 : ℝ) else 0) = (N : ℝ) * δ₁ * δ₂ + R := by
        have hpt (n : ℕ) : (if exactPrimePowDvd q₁ n then (1 : ℝ) else 0) *
              (if exactPrimePowDvd q₂ n then (1 : ℝ) else 0) =
            (if q₁ ∣ n ∧ q₂ ∣ n then (1 : ℝ) else 0) -
              (if p₁ * q₁ ∣ n ∧ q₂ ∣ n then (1 : ℝ) else 0) -
              (if q₁ ∣ n ∧ p₂ * q₂ ∣ n then (1 : ℝ) else 0) +
              (if p₁ * q₁ ∣ n ∧ p₂ * q₂ ∣ n then (1 : ℝ) else 0) := by
          rw [indicator_exactPrimePowDvd_eq hq₁ n, indicator_exactPrimePowDvd_eq hq₂ n]
          by_cases h1 : q₁ ∣ n <;> by_cases h2 : p₁ * q₁ ∣ n <;>
            by_cases h3 : q₂ ∣ n <;> by_cases h4 : p₂ * q₂ ∣ n <;> simp [p₁, p₂, h1, h2, h3, h4]
        simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
          mul_one, prod_dvd_Icc_card_eq N q₁ q₂ hq₁.pos hq₂.pos hc12,
          prod_dvd_Icc_card_eq N (p₁ * q₁) q₂ hpq₁0 hq₂.pos hc32,
          prod_dvd_Icc_card_eq N q₁ (p₂ * q₂) hq₁.pos hpq₂0 hc14,
          prod_dvd_Icc_card_eq N (p₁ * q₁) (p₂ * q₂) hpq₁0 hpq₂0 hc34, R, divRem]
        dsimp [δ₁, δ₂, p₁, p₂]; rw [primePowerDensity_def q₁, primePowerDensity_def q₂]
        push_cast; ring
      have hrem_abs : |R| ≤ 2 := by
        have ha := divRem_bounds N (q₁ * q₂) (Nat.mul_pos hq₁.pos hq₂.pos)
        have hb := divRem_bounds N ((p₁ * q₁) * (p₂ * q₂)) (Nat.mul_pos hpq₁0 hpq₂0)
        have hc := divRem_bounds N ((p₁ * q₁) * q₂) (Nat.mul_pos hpq₁0 hq₂.pos)
        have hd := divRem_bounds N (q₁ * (p₂ * q₂)) (Nat.mul_pos hq₁.pos hpq₂0)
        rw [abs_le]; constructor <;> linarith
      rw [hexp, hprod_sum, ite_eq_right_iff.mpr (fun h ↦ absurd h hqq),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hmf), add_zero, add_zero,
        show (N : ℝ) * δ₁ * δ₂ + R - (N : ℝ) * δ₁ * δ₂ - δ₂ * E₁ - δ₁ * E₂ =
          R - δ₂ * E₁ - δ₁ * E₂ by ring]
      linarith [abs_sub (R - δ₂ * E₁) (δ₁ * E₂), abs_sub R (δ₂ * E₁)]

private lemma sum_small_primePowers_sq_le_five {x : ℝ} (hx : 1 ≤ x)
    (Q : Finset ℕ) (hQ : Q ⊆ (primePowersLE x).filter (fun q : ℕ ↦ (q : ℝ) ≤ Real.sqrt x))
    (a : ℕ → ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (∑ q ∈ Q, a q * centeredInd q n) ^ 2 ≤
      5 * x * ∑ q ∈ Q, (a q) ^ 2 / (q : ℝ) := by
  let N : ℕ := ⌊x⌋₊; have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hQ_pp : ∀ q ∈ Q, IsPrimePow q := fun q hq ↦
    (mem_primePowersLE.mp (mem_filter.mp (hQ hq)).1).2
  have hQ_pos : ∀ q ∈ Q, (0 : ℝ) < (q : ℝ) := fun q hq ↦ Nat.cast_pos.mpr (hQ_pp q hq).pos
  let B : ℝ := ∑ q ∈ Q, (a q) ^ 2 / (q : ℝ)
  have hB_nn : 0 ≤ B := sum_nonneg fun _ _ ↦ by positivity
  have hexpand : ∑ n ∈ Icc 1 N, (∑ q ∈ Q, a q * centeredInd q n) ^ 2 ≤
      ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, |a q₁| * |a q₂| *
        (3 + (if q₁ = q₂ then (N : ℝ) / (q₁ : ℝ) else 0) +
          (if q₁.minFac = q₂.minFac then (N : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) else 0)) := by
    calc ∑ n ∈ Icc 1 N, (∑ q ∈ Q, a q * centeredInd q n) ^ 2
        = ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, a q₁ * a q₂ * (∑ n ∈ Icc 1 N,
          centeredInd q₁ n * centeredInd q₂ n) := by
          simp_rw [sq, sum_mul_sum]; rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ ?_
          rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ ?_; rw [mul_sum]
          exact sum_congr rfl fun _ _ ↦ by ring
      _ ≤ _ := sum_le_sum fun q₁ hq₁ ↦ sum_le_sum fun q₂ hq₂ ↦
          ((le_abs_self _).trans_eq (by rw [abs_mul, abs_mul])).trans
            (mul_le_mul_of_nonneg_left
              (abs_sum_centeredInd_mul_le_sharp N (hQ_pp q₁ hq₁) (hQ_pp q₂ hq₂)) (by positivity))
  have hdiag : ∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
      |a q₁| * |a q₂| * (if q₁ = q₂ then (N : ℝ) / (q₁ : ℝ) else 0) ≤ x * B := by
    calc _ = ∑ q₁ ∈ Q, |a q₁| * |a q₁| * ((N : ℝ) / (q₁ : ℝ)) :=
          sum_congr rfl fun q₁ hq₁ ↦ by
            simp_rw [mul_ite, mul_zero]
            rw [sum_ite_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hq₁ h)]
      _ = (N : ℝ) * B := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by rw [← sq, sq_abs]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hNx hB_nn
  have hconst : ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, |a q₁| * |a q₂| * (3 : ℝ) ≤ 3 * x * B := by
    have hcs := sum_mul_sq_le_sq_mul_sq Q (fun q ↦ |a q| / Real.sqrt (q : ℝ)) (fun q ↦ Real.sqrt q)
    have hL : ∑ q ∈ Q, (|a q| / Real.sqrt (q : ℝ)) * Real.sqrt (q : ℝ) = ∑ q ∈ Q, |a q| :=
      sum_congr rfl fun q hq ↦ div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hQ_pos q hq)).ne'
    have hR1 : ∑ q ∈ Q, (|a q| / Real.sqrt (q : ℝ)) ^ 2 = B :=
      sum_congr rfl fun q hq ↦ by rw [div_pow, sq_abs, Real.sq_sqrt (hQ_pos q hq).le]
    have hcard : (Q.card : ℝ) ≤ Real.sqrt x :=
      (Nat.cast_le.mpr ((card_le_card fun q hq ↦ mem_Icc.mpr ⟨(hQ_pp q hq).pos,
        Nat.le_floor (mem_filter.mp (hQ hq)).2⟩).trans_eq
        (by rw [Nat.card_Icc, Nat.add_sub_cancel]))).trans (Nat.floor_le (Real.sqrt_nonneg x))
    have hR2 : ∑ q ∈ Q, (Real.sqrt (q : ℝ)) ^ 2 ≤ x := by
      calc _ = ∑ q ∈ Q, (q : ℝ) := sum_congr rfl fun q hq ↦ Real.sq_sqrt (hQ_pos q hq).le
        _ ≤ (Q.card : ℝ) * Real.sqrt x := by
            rw [← nsmul_eq_mul, ← sum_const]
            exact sum_le_sum fun q hq ↦ (mem_filter.mp (hQ hq)).2
        _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg x)
        _ ≤ x := (Real.mul_self_sqrt (by linarith)).le
    have hsum_eq : ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, |a q₁| * |a q₂| * (3 : ℝ) =
        3 * (∑ q ∈ Q, |a q|) ^ 2 := by
      rw [sq, sum_mul_sum, mul_sum]; refine sum_congr rfl fun _ _ ↦ ?_
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hL, hR1] at hcs; rw [hsum_eq]; nlinarith [hcs.trans (mul_le_mul_of_nonneg_left hR2 hB_nn)]
  have hsame : ∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
      |a q₁| * |a q₂| * (if q₁.minFac = q₂.minFac then (N : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) else 0) ≤
      x * B := by
    let P := Nat.primesLE N
    have hpart : ∀ q ∈ Q, q.minFac ∈ P := fun q hq ↦ by
      have hqm := mem_primePowersLE.mp (mem_filter.mp (hQ hq)).1
      exact Nat.mem_primesLE.mpr ⟨(Nat.minFac_le hqm.2.pos).trans hqm.1,
        Nat.minFac_prime hqm.2.ne_one⟩
    have hsum_p : ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, |a q₁| * |a q₂| *
          (if q₁.minFac = q₂.minFac then (N : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) else 0) =
        (N : ℝ) * ∑ p ∈ P, (∑ q ∈ Q with q.minFac = p, |a q| / (q : ℝ)) ^ 2 := by
      calc _ = ∑ q₁ ∈ Q, (N : ℝ) * ∑ p ∈ P, if q₁.minFac = p then
              ∑ q₂ ∈ Q with q₂.minFac = p, (|a q₁| / (q₁ : ℝ)) * (|a q₂| / (q₂ : ℝ)) else 0 := by
            refine sum_congr rfl fun q₁ hq₁ ↦ ?_
            rw [sum_ite_eq P q₁.minFac _, ite_eq_left_iff.mpr (fun h ↦ absurd (hpart q₁ hq₁) h),
              mul_sum, sum_filter]
            refine sum_congr rfl fun q₂ _ ↦ ?_
            by_cases h : q₁.minFac = q₂.minFac <;> [ (simp [h]; ring); simp [h, Ne.symm h] ]
        _ = (N : ℝ) * ∑ p ∈ P, ∑ q₁ ∈ Q with q₁.minFac = p,
              ∑ q₂ ∈ Q with q₂.minFac = p, (|a q₁| / (q₁ : ℝ)) * (|a q₂| / (q₂ : ℝ)) := by
            rw [← mul_sum]; congr 1; rw [sum_comm]
            exact sum_congr rfl fun _ _ ↦ by rw [← sum_filter]
        _ = _ := by congr 1; exact sum_congr rfl fun _ _ ↦ by rw [sq, sum_mul_sum]
    have hcs_p : ∀ p ∈ P, (∑ q ∈ Q with q.minFac = p, |a q| / (q : ℝ)) ^ 2 ≤
        ∑ q ∈ Q with q.minFac = p, (a q) ^ 2 / (q : ℝ) := fun p hp ↦ by
      have hcs := @sq_sum_div_le_mul_sum_inv (Q.filter (fun q ↦ q.minFac = p))
        (fun q hq ↦ hQ_pos q (mem_filter.mp hq).1) (fun q ↦ |a q|)
      simp_rw [sq_abs] at hcs
      exact (hcs.trans (mul_le_mul_of_nonneg_left (sum_filter_minFac_inv_le_one Q hQ_pp
        (Nat.mem_primesLE.mp hp).2) (sum_nonneg fun _ _ ↦ by positivity))).trans_eq (mul_one _)
    have hfib : ∑ p ∈ P, ∑ q ∈ Q with q.minFac = p, (a q) ^ 2 / (q : ℝ) = B := by
      simp_rw [sum_filter]; rw [sum_comm]
      exact sum_congr rfl fun q hq ↦ by
        rw [sum_ite_eq P q.minFac (fun _ ↦ (a q) ^ 2 / (q : ℝ)),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hpart q hq) h)]
    rw [hsum_p]
    exact ((mul_le_mul_of_nonneg_left (sum_le_sum hcs_p) (Nat.cast_nonneg N)).trans_eq
      (by rw [hfib])).trans (mul_le_mul_of_nonneg_right hNx hB_nn)
  simp only [mul_add, sum_add_distrib] at hexpand; linarith

/-- **Sharper Turán–Kubilius Variance Inequality**: for every real-valued additive arithmetic
function `f` and every `x ≥ 1`,
`x⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, (f n - A(f, x)) ^ 2 ≤ 56 * ∑ q ∈ primePowersLE x, (f q) ^ 2 / q`,
proved directly via prime-power covariance cancellation on `q ≤ √x` and the sharp large-prime-power
bound on `q > √x`. -/
theorem turanKubilius_additiveFunction_variance {f : ℕ → ℝ} (hf : IsAdditiveArithFn f)
    {x : ℝ} (hx : 1 ≤ x) :
    x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (f n - ∑ q ∈ primePowersLE x, f q * primePowerDensity q) ^ 2 ≤
      56 * ∑ q ∈ primePowersLE x, (f q) ^ 2 / (q : ℝ) := by
  have hx_pos : 0 < x := by linarith
  rw [inv_mul_le_iff₀ hx_pos, mul_comm x _]
  let N : ℕ := ⌊x⌋₊; have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  let Q := primePowersLE x
  let Qs := Q.filter (fun q : ℕ ↦ (q : ℝ) ≤ Real.sqrt x)
  let Ql := Q.filter (fun q : ℕ ↦ Real.sqrt x < (q : ℝ))
  have hdisj : Disjoint Qs Ql := disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt.mpr h1 h2
  have hunion : Qs ∪ Ql = Q := by
    ext q; simp only [Qs, Ql, mem_union, mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hq ↦
      (le_or_gt (q : ℝ) (Real.sqrt x)).elim (fun h ↦ Or.inl ⟨hq, h⟩) (fun h ↦ Or.inr ⟨hq, h⟩)⟩
  let Bs : ℝ := ∑ q ∈ Qs, (f q) ^ 2 / (q : ℝ); let Bl : ℝ := ∑ q ∈ Ql, (f q) ^ 2 / (q : ℝ)
  have hBs_nn : 0 ≤ Bs := sum_nonneg fun _ _ ↦ by positivity
  have hBl_nn : 0 ≤ Bl := sum_nonneg fun _ _ ↦ by positivity
  have hB_eq : ∑ q ∈ Q, (f q) ^ 2 / (q : ℝ) = Bs + Bl := by rw [← hunion, sum_union hdisj]
  let fs : ℕ → ℝ := fun n ↦ ∑ q ∈ Qs with exactPrimePowDvd q n, f q
  let fl : ℕ → ℝ := fun n ↦ ∑ q ∈ Ql with exactPrimePowDvd q n, f q
  let As : ℝ := ∑ q ∈ Qs, f q * primePowerDensity q
  let Al : ℝ := ∑ q ∈ Ql, f q * primePowerDensity q
  have hsmall : ∑ n ∈ Icc 1 N, (fs n - As) ^ 2 ≤ 5 * x * Bs := by
    have hdiff (n : ℕ) : fs n - As = ∑ q ∈ Qs, f q * centeredInd q n := by
      dsimp [fs, As, centeredInd]; rw [sum_filter, ← sum_sub_distrib]
      exact sum_congr rfl fun q _ ↦ by
        by_cases h : exactPrimePowDvd q n <;> [simp [h, mul_sub]; simp [h]]
    simp_rw [hdiff]; exact sum_small_primePowers_sq_le_five hx Qs Subset.rfl f
  have hlarge_fl : ∑ n ∈ Icc 1 N, (fl n) ^ 2 ≤ x * Bl := by
    have hcard_one : ∀ n ∈ Icc 1 N, (Ql.filter (fun q ↦ exactPrimePowDvd q n)).card ≤ 1 := by
      intro n hn; have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
      refine card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ ?_; by_contra hne
      rcases mem_filter.mp hq₁ with ⟨hq₁l, hex₁⟩; rcases mem_filter.mp hq₂ with ⟨hq₂l, hex₂⟩
      have hne_mf : q₁.minFac ≠ q₂.minFac := fun hmf ↦ by
        have e1 := (hex₁.eq_pow_factorization hn0).2; have e2 := (hex₂.eq_pow_factorization hn0).2
        rw [hmf] at e1; exact hne (e1.trans e2.symm)
      have hle_x : ((q₁ * q₂ : ℕ) : ℝ) ≤ x := (Nat.cast_le.mpr ((Nat.le_of_dvd (mem_Icc.mp hn).1
        ((coprime_of_minFac_ne hex₁.1 hex₂.1 hne_mf).1.mul_dvd_of_dvd_of_dvd hex₁.2.1
          hex₂.2.1)).trans (mem_Icc.mp hn).2)).trans hNx
      have hmul_gt : x < (q₁ : ℝ) * (q₂ : ℝ) := (Real.mul_self_sqrt (by linarith)).symm.trans_lt
        (mul_lt_mul' (mem_filter.mp hq₁l).2.le (mem_filter.mp hq₂l).2 (Real.sqrt_nonneg x)
          ((Real.sqrt_pos.mpr hx_pos).trans (mem_filter.mp hq₁l).2))
      push_cast at hle_x; linarith
    have hpt (n : ℕ) (hn : n ∈ Icc 1 N) : (fl n) ^ 2 ≤ ∑ q ∈ Ql with q ∣ n, (f q) ^ 2 := by
      dsimp [fl]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hcard_one n hn) with h0 | h1
      · rw [card_eq_zero.mp h0, sum_empty, zero_pow (by decide)]
        exact sum_nonneg fun _ _ ↦ sq_nonneg _
      · obtain ⟨q, hq_eq⟩ := card_eq_one.mp h1
        have hq_mem : q ∈ Ql.filter (fun q ↦ exactPrimePowDvd q n) := by rw [hq_eq, mem_singleton]
        rw [hq_eq, sum_singleton]
        exact Finset.single_le_sum (f := fun q ↦ (f q) ^ 2) (fun _ _ ↦ sq_nonneg _)
          (mem_filter.mpr ⟨(mem_filter.mp hq_mem).1, (mem_filter.mp hq_mem).2.2.1⟩)
    calc ∑ n ∈ Icc 1 N, (fl n) ^ 2 ≤ ∑ n ∈ Icc 1 N, ∑ q ∈ Ql with q ∣ n, (f q) ^ 2 :=
          sum_le_sum hpt
      _ = ∑ q ∈ Ql, (f q) ^ 2 * (((Icc 1 N).filter (q ∣ ·)).card : ℝ) := by
          simp_rw [sum_filter]; rw [sum_comm]
          exact sum_congr rfl fun _ _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ Ql, (f q) ^ 2 * (x / (q : ℝ)) := sum_le_sum fun q hq ↦ by
          have hqn := (mem_primePowersLE.mp (mem_filter.mp hq).1).2.pos
          have hqp : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqn
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [card_filter_dvd_Icc N q hqn]
          exact ((le_div_iff₀ hqp).mpr (by exact_mod_cast Nat.div_mul_le_self N q)).trans
            (div_le_div_of_nonneg_right hNx hqp.le)
      _ = x * Bl := by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  have hlarge_mean : Al ^ 2 ≤ 10 * Bl := by
    have htri : |Al| ≤ ∑ q ∈ Ql, |f q| / (q : ℝ) :=
      (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun q _ ↦ by
        rw [abs_mul, abs_of_nonneg (primePowerDensity_nonneg q), ← mul_one_div]
        exact mul_le_mul_of_nonneg_left (primePowerDensity_le_inv q) (abs_nonneg _)
    have hcs := @sq_sum_div_le_mul_sum_inv Ql
      (fun q hq ↦ Nat.cast_pos.mpr (mem_primePowersLE.mp (mem_filter.mp hq).1).2.pos)
      (fun q ↦ |f q|)
    simp_rw [sq_abs] at hcs
    have hsq := pow_le_pow_left₀ (abs_nonneg Al) htri 2; rw [sq_abs] at hsq
    exact hsq.trans (hcs.trans (mul_le_mul_of_nonneg_left (sum_large_primePowers_inv_le_sharp hx)
      hBl_nn) |>.trans_eq (mul_comm _ _))
  have hlarge : ∑ n ∈ Icc 1 N, (fl n - Al) ^ 2 ≤ 22 * x * Bl := by
    calc _ ≤ ∑ n ∈ Icc 1 N, (2 * (fl n) ^ 2 + 2 * Al ^ 2) :=
          sum_le_sum fun n _ ↦ by nlinarith [sq_nonneg (fl n + Al)]
      _ = 2 * (∑ n ∈ Icc 1 N, (fl n) ^ 2) + 2 * ((N : ℝ) * Al ^ 2) := by
          simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul]
      _ ≤ 2 * (x * Bl) + 2 * (x * (10 * Bl)) := by gcongr
      _ = 22 * x * Bl := by ring
  have hsplit_main : ∑ n ∈ Icc 1 N, (f n - ∑ q ∈ Q, f q * primePowerDensity q) ^ 2 ≤
      2 * (∑ n ∈ Icc 1 N, (fs n - As) ^ 2) + 2 * (∑ n ∈ Icc 1 N, (fl n - Al) ^ 2) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; refine sum_le_sum fun n hn ↦ ?_
    have hfn : f n = fs n + fl n := by
      rw [hf.eq_sum_exactPrimePowDvd hn]
      change ∑ q ∈ Q with exactPrimePowDvd q n, f q = fs n + fl n
      rw [← hunion, filter_union]
      exact sum_union (hdisj.mono (filter_subset _ _) (filter_subset _ _))
    have hAn : ∑ q ∈ Q, f q * primePowerDensity q = As + Al := by rw [← hunion, sum_union hdisj]
    rw [show f n - ∑ q ∈ Q, f q * primePowerDensity q = (fs n - As) + (fl n - Al) by
      rw [hfn, hAn]; ring]
    nlinarith [sq_nonneg ((fs n - As) - (fl n - Al))]
  have h1 := mul_nonneg hx_pos.le hBs_nn; have h2 := mul_nonneg hx_pos.le hBl_nn
  rw [show 56 * (∑ q ∈ Q, (f q) ^ 2 / (q : ℝ)) * x = 56 * x * (Bs + Bl) by rw [hB_eq]; ring]
  linarith

private lemma shift_mean_second_moment_le {x : ℝ} (hx : 0 < x) (f : ℕ → ℝ) (A A' : ℝ) :
    x⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, (f n - A') ^ 2 ≤
      2 * (x⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, (f n - A) ^ 2) + 2 * (A - A') ^ 2 := by
  have hpt : ∑ n ∈ Icc 1 ⌊x⌋₊, (f n - A') ^ 2 ≤
      2 * (∑ n ∈ Icc 1 ⌊x⌋₊, (f n - A) ^ 2) + 2 * ((⌊x⌋₊ : ℝ) * (A - A') ^ 2) := by
    calc _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, (2 * (f n - A) ^ 2 + 2 * (A - A') ^ 2) :=
          sum_le_sum fun n _ ↦ by
            rw [show f n - A' = (f n - A) + (A - A') by ring]
            nlinarith [sq_nonneg ((f n - A) - (A - A'))]
      _ = _ := by
          simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul]
  have hfl : x⁻¹ * ((⌊x⌋₊ : ℝ) * (A - A') ^ 2) ≤ (A - A') ^ 2 := by
    calc _ ≤ x⁻¹ * (x * (A - A') ^ 2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Nat.floor_le hx.le) (sq_nonneg _)) (by positivity)
      _ = _ := by field_simp [hx.ne']
  have hsc := mul_le_mul_of_nonneg_left hpt (inv_nonneg.mpr hx.le)
  have hrew : x⁻¹ * (2 * ∑ n ∈ Icc 1 ⌊x⌋₊, (f n - A) ^ 2 + 2 * ((⌊x⌋₊ : ℝ) * (A - A') ^ 2)) =
      2 * (x⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, (f n - A) ^ 2) + 2 * (x⁻¹ * ((⌊x⌋₊ : ℝ) * (A - A') ^ 2)) := by
    ring
  linarith

/-- The weighted prime-power mean `A(f, x) = ∑ f(q) δ(q)` and the unweighted mean
`A₀(f, x) = ∑ f(q) / q` differ by at most `√(B(f, x)²)`. -/
theorem abs_primePowerMean_sub_unweightedMean_le (f : ℕ → ℝ) (x : ℝ) :
    |(∑ q ∈ primePowersLE x, f q * primePowerDensity q) -
      ∑ q ∈ primePowersLE x, f q / (q : ℝ)| ≤
      Real.sqrt (∑ q ∈ primePowersLE x, (f q) ^ 2 / (q : ℝ)) := by
  let Q := primePowersLE x
  have hB_nn : 0 ≤ ∑ q ∈ Q, (f q) ^ 2 / (q : ℝ) := sum_nonneg fun _ _ ↦ by positivity
  have hdiff : (∑ q ∈ Q, f q * primePowerDensity q) - ∑ q ∈ Q, f q / (q : ℝ) =
      -(∑ q ∈ Q, f q / ((q.minFac * q : ℕ) : ℝ)) := by
    rw [← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun q _ ↦ by rw [primePowerDensity_def]; ring
  have hcs := sum_mul_sq_le_sq_mul_sq Q
    (fun q ↦ f q / Real.sqrt (q : ℝ)) (fun q ↦ 1 / ((q.minFac : ℝ) * Real.sqrt (q : ℝ)))
  have hL : ∑ q ∈ Q, (f q / Real.sqrt (q : ℝ)) *
      (1 / ((q.minFac : ℝ) * Real.sqrt (q : ℝ))) =
      ∑ q ∈ Q, f q / ((q.minFac * q : ℕ) : ℝ) := by
    refine sum_congr rfl fun q hq ↦ ?_
    have hqp : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (mem_primePowersLE.mp hq).2.pos
    rw [Nat.cast_mul, div_mul_div_comm, mul_one,
      show Real.sqrt (q : ℝ) * ((q.minFac : ℝ) * Real.sqrt (q : ℝ)) =
        (q.minFac : ℝ) * (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) by ring,
      Real.mul_self_sqrt hqp.le]
  have hR1 : ∑ q ∈ Q, (f q / Real.sqrt (q : ℝ)) ^ 2 = ∑ q ∈ Q, (f q) ^ 2 / (q : ℝ) :=
    sum_congr rfl fun q _ ↦ by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
  have hR2 : ∑ q ∈ Q, (1 / ((q.minFac : ℝ) * Real.sqrt (q : ℝ))) ^ 2 ≤ 1 := by
    have hrewrite : ∑ q ∈ Q, (1 / ((q.minFac : ℝ) * Real.sqrt (q : ℝ))) ^ 2 =
        ∑ q ∈ Q, (1 : ℝ) / ((q.minFac : ℝ) ^ 2 * (q : ℝ)) :=
      sum_congr rfl fun q _ ↦ by rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
    rw [hrewrite, sum_primePowersLE_eq_sigma]
    refine (sum_le_sum fun p hp ↦ ?_).trans (sum_primesLE_inv_mul_pred_le_one ⌊x⌋₊)
    have hpr := (Nat.mem_primesLE.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    calc ∑ k ∈ Icc 1 (Nat.log p ⌊x⌋₊), (1 : ℝ) / (((p ^ k).minFac : ℝ) ^ 2 * ((p ^ k : ℕ) : ℝ))
        = (1 / (p : ℝ) ^ 2) * ∑ k ∈ Icc 1 (Nat.log p ⌊x⌋₊), (1 : ℝ) / (p : ℝ) ^ k := by
          rw [mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
          rw [hpr.pow_minFac (by have := (mem_Icc.mp hk).1; omega), Nat.cast_pow]; ring
      _ ≤ (1 / (p : ℝ) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (sum_Icc_one_geom_inv_pow_le hpr _) (by positivity)
      _ = 1 / (p : ℝ) ^ 2 := mul_one _
      _ ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) :=
          one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith)) (by nlinarith)
  rw [hL, hR1] at hcs
  have hsq : ((∑ q ∈ Q, f q * primePowerDensity q) - ∑ q ∈ Q, f q / (q : ℝ)) ^ 2 ≤
      ∑ q ∈ Q, (f q) ^ 2 / (q : ℝ) := by
    rw [hdiff, neg_sq]
    exact (hcs.trans (mul_le_mul_of_nonneg_left hR2 hB_nn)).trans_eq (mul_one _)
  exact Real.abs_le_sqrt hsq

/-- **Unweighted-Mean Turán–Kubilius Variance Inequality**: replacing the exact density mean
`∑ f(q) δ(q)` by the unweighted mean `∑ f(q) / q` yields the constant `114`. -/
theorem turanKubilius_unweightedMean_variance {f : ℕ → ℝ} (hf : IsAdditiveArithFn f)
    {x : ℝ} (hx : 1 ≤ x) :
    x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (f n - ∑ q ∈ primePowersLE x, f q / (q : ℝ)) ^ 2 ≤
      114 * ∑ q ∈ primePowersLE x, (f q) ^ 2 / (q : ℝ) := by
  let A := ∑ q ∈ primePowersLE x, f q * primePowerDensity q
  let A0 := ∑ q ∈ primePowersLE x, f q / (q : ℝ)
  let B2 := ∑ q ∈ primePowersLE x, (f q) ^ 2 / (q : ℝ)
  have hB2_nn : 0 ≤ B2 := sum_nonneg fun _ _ ↦ by positivity
  have htk := turanKubilius_additiveFunction_variance hf hx
  have hdiff_sq : (A - A0) ^ 2 ≤ B2 := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_primePowerMean_sub_unweightedMean_le f x) 2
    rwa [sq_abs, Real.sq_sqrt hB2_nn] at h2
  linarith [shift_mean_second_moment_le (by linarith : 0 < x) f A A0]

private lemma sum_Icc_one_telescope_density (p K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Icc 1 K, ((1 : ℝ) / (p : ℝ) ^ k - (1 : ℝ) / (p : ℝ) ^ (k + 1)) =
      (1 : ℝ) / (p : ℝ) - (1 : ℝ) / (p : ℝ) ^ (K + 1) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [sum_Icc_succ_top (by omega), ih]; ring

/-- **Strongly Additive Prime-Only Turán–Kubilius Variance Inequality**: for any real-valued
strongly additive function `f` and any `x ≥ 1`, both the mean and the variance sum can be
restricted to primes `p ≤ x`. -/
theorem turanKubilius_stronglyAdditive_variance {f : ℕ → ℝ} (hf : IsStronglyAdditiveArithFn f)
    {x : ℝ} (hx : 1 ≤ x) :
    x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (f n - ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p / (p : ℝ)) ^ 2 ≤
      226 * ∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p) ^ 2 / (p : ℝ) := by
  let P := Nat.primesLE ⌊x⌋₊
  let A := ∑ q ∈ primePowersLE x, f q * primePowerDensity q
  let Ap := ∑ p ∈ P, f p / (p : ℝ)
  let B2 := ∑ q ∈ primePowersLE x, (f q) ^ 2 / (q : ℝ)
  let Bp2 := ∑ p ∈ P, (f p) ^ 2 / (p : ℝ)
  have hBp2_nn : 0 ≤ Bp2 := sum_nonneg fun _ _ ↦ by positivity
  have htk := turanKubilius_additiveFunction_variance hf.isAdditiveArithFn hx
  have hB_le : B2 ≤ 2 * Bp2 := by
    dsimp [B2, Bp2]; rw [sum_primePowersLE_eq_sigma, mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    have hpr := (Nat.mem_primesLE.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hinner : ∑ k ∈ Icc 1 (Nat.log p ⌊x⌋₊), (f (p ^ k)) ^ 2 / ((p ^ k : ℕ) : ℝ) =
        (f p) ^ 2 * ∑ k ∈ Icc 1 (Nat.log p ⌊x⌋₊), (1 : ℝ) / (p : ℝ) ^ k := by
      rw [mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
      rw [hf.map_prime_pow hpr (mem_Icc.mp hk).1, Nat.cast_pow]; ring
    rw [hinner]
    have hgeom : ∑ k ∈ Icc 1 (Nat.log p ⌊x⌋₊), (1 : ℝ) / (p : ℝ) ^ k ≤ 2 / (p : ℝ) := by
      have hlog1 := Nat.log_pos hpr.one_lt (Nat.mem_primesLE.mp hp).1
      rw [← add_sum_Ioc_eq_sum_Icc hlog1, pow_one,
        show Ioc 1 (Nat.log p ⌊x⌋₊) = Icc 2 (Nat.log p ⌊x⌋₊) by
          ext k; simp only [mem_Ioc, mem_Icc]; omega]
      have htail := sum_Icc_two_geom_inv_pow_le hpr (Nat.log p ⌊x⌋₊)
      have hinv : (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / (p : ℝ) :=
        one_div_le_one_div_of_le (by linarith) (by nlinarith)
      calc (1 : ℝ) / (p : ℝ) + ∑ k ∈ Icc 2 (Nat.log p ⌊x⌋₊), (1 : ℝ) / (p : ℝ) ^ k
          ≤ (1 : ℝ) / (p : ℝ) + (1 : ℝ) / (p : ℝ) := by linarith
        _ = 2 / (p : ℝ) := by ring
    calc (f p) ^ 2 * ∑ k ∈ Icc 1 (Nat.log p ⌊x⌋₊), (1 : ℝ) / (p : ℝ) ^ k
        ≤ (f p) ^ 2 * (2 / (p : ℝ)) := mul_le_mul_of_nonneg_left hgeom (sq_nonneg _)
      _ = 2 * ((f p) ^ 2 / (p : ℝ)) := by ring
  have hmean_diff : (A - Ap) ^ 2 ≤ Bp2 := by
    have hA_eq : A = ∑ p ∈ P, f p * ((1 : ℝ) / (p : ℝ) -
        (1 : ℝ) / (p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1)) := by
      dsimp [A]; rw [sum_primePowersLE_eq_sigma]
      refine sum_congr rfl fun p hp ↦ ?_
      have hpr := (Nat.mem_primesLE.mp hp).2
      have hlog1 := Nat.log_pos hpr.one_lt (Nat.mem_primesLE.mp hp).1
      rw [← sum_Icc_one_telescope_density p (Nat.log p ⌊x⌋₊) hlog1, mul_sum]
      refine sum_congr rfl fun k hk ↦ ?_
      rw [hf.map_prime_pow hpr (mem_Icc.mp hk).1, primePowerDensity_prime_pow hpr (mem_Icc.mp hk).1]
    have hsub : A - Ap = -(∑ p ∈ P, f p / (p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1)) := by
      rw [hA_eq]; dsimp [Ap]; rw [← sum_sub_distrib, ← sum_neg_distrib]
      exact sum_congr rfl fun p _ ↦ by ring
    have hcs := sum_mul_sq_le_sq_mul_sq P (fun p ↦ f p / Real.sqrt (p : ℝ))
      (fun p ↦ Real.sqrt (p : ℝ) / (p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1))
    have hL : ∑ p ∈ P, (f p / Real.sqrt (p : ℝ)) *
        (Real.sqrt (p : ℝ) / (p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1)) =
        ∑ p ∈ P, f p / (p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1) := by
      refine sum_congr rfl fun p hp ↦ ?_
      have hpp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.mem_primesLE.mp hp).2.pos
      have hsq : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpp).ne'
      field_simp [hsq]
    have hR1 : ∑ p ∈ P, (f p / Real.sqrt (p : ℝ)) ^ 2 = Bp2 :=
      sum_congr rfl fun p _ ↦ by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    have hR2 : ∑ p ∈ P, (Real.sqrt (p : ℝ) / (p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1)) ^ 2 ≤ 1 := by
      refine (sum_le_sum fun p hp ↦ ?_).trans (sum_primesLE_inv_mul_pred_le_one ⌊x⌋₊)
      have hpr := (Nat.mem_primesLE.mp hp).2
      have hlog1 := Nat.log_pos hpr.one_lt (Nat.mem_primesLE.mp hp).1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hp_pow : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1) := by
        exact_mod_cast Nat.pow_le_pow_right hpr.pos (by omega : 2 ≤ Nat.log p ⌊x⌋₊ + 1)
      have hp_sq_pow : (p : ℝ) ^ 4 ≤ ((p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1)) ^ 2 := by
        calc (p : ℝ) ^ 4 = ((p : ℝ) ^ 2) ^ 2 := by ring
          _ ≤ ((p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) hp_pow 2
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
      calc (p : ℝ) / ((p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1)) ^ 2
          ≤ (p : ℝ) / (p : ℝ) ^ 4 :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hp_sq_pow
        _ = 1 / (p : ℝ) ^ 3 := by field_simp [show (p : ℝ) ≠ 0 by linarith]
        _ ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) :=
            one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith)) (by nlinarith)
    rw [hL, hR1] at hcs; rw [hsub, neg_sq]
    exact (hcs.trans (mul_le_mul_of_nonneg_left hR2 hBp2_nn)).trans_eq (mul_one _)
  linarith [shift_mean_second_moment_le (by linarith : 0 < x) f A Ap]

/-- **Two-Function Turán–Kubilius Covariance Inequality**: for any two real-valued additive
arithmetic functions `f, g` and any `x ≥ 1`,
`|x⁻¹ ∑_{n=1}^{⌊x⌋} (f n - A(f, x)) (g n - A(g, x))| ≤ 56 √(B(f, x)²) √(B(g, x)²)`. -/
theorem turanKubilius_additiveFunction_covariance {f g : ℕ → ℝ}
    (hf : IsAdditiveArithFn f) (hg : IsAdditiveArithFn g) {x : ℝ} (hx : 1 ≤ x) :
    |x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (f n - ∑ q ∈ primePowersLE x, f q * primePowerDensity q) *
        (g n - ∑ q ∈ primePowersLE x, g q * primePowerDensity q)| ≤
      56 * Real.sqrt (∑ q ∈ primePowersLE x, (f q) ^ 2 / (q : ℝ)) *
        Real.sqrt (∑ q ∈ primePowersLE x, (g q) ^ 2 / (q : ℝ)) := by
  have hx_pos : 0 < x := by linarith
  let u : ℕ → ℝ := fun n ↦ f n - ∑ q ∈ primePowersLE x, f q * primePowerDensity q
  let v : ℕ → ℝ := fun n ↦ g n - ∑ q ∈ primePowersLE x, g q * primePowerDensity q
  let Bf2 := ∑ q ∈ primePowersLE x, (f q) ^ 2 / (q : ℝ)
  let Bg2 := ∑ q ∈ primePowersLE x, (g q) ^ 2 / (q : ℝ)
  have hBf_nn : 0 ≤ Bf2 := sum_nonneg fun _ _ ↦ by positivity
  have hBg_nn : 0 ≤ Bg2 := sum_nonneg fun _ _ ↦ by positivity
  have hsq : (x⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, u n * v n) ^ 2 ≤
      (56 * Real.sqrt Bf2 * Real.sqrt Bg2) ^ 2 := by
    calc (x⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, u n * v n) ^ 2
        = (x⁻¹) ^ 2 * (∑ n ∈ Icc 1 ⌊x⌋₊, u n * v n) ^ 2 := by ring
      _ ≤ (x⁻¹) ^ 2 * ((∑ n ∈ Icc 1 ⌊x⌋₊, (u n) ^ 2) * (∑ n ∈ Icc 1 ⌊x⌋₊, (v n) ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq (Icc 1 ⌊x⌋₊) u v) (sq_nonneg _)
      _ = (x⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, (u n) ^ 2) * (x⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, (v n) ^ 2) := by ring
      _ ≤ (56 * Bf2) * (56 * Bg2) :=
          mul_le_mul (turanKubilius_additiveFunction_variance hf hx)
            (turanKubilius_additiveFunction_variance hg hx)
            (mul_nonneg (inv_nonneg.mpr hx_pos.le) (sum_nonneg fun _ _ ↦ sq_nonneg _))
            (by positivity)
      _ = (56 * Real.sqrt Bf2 * Real.sqrt Bg2) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hBf_nn, Real.sq_sqrt hBg_nn]; ring
  have hsqrt := Real.abs_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity)] at hsqrt

end SharperTuranKubilius

/-! ### Hardy–Ramanujan normal order theorems and witnesses -/

section HardyRamanujanNormalOrder

private lemma chebyshev_deviation_density_le {x A C ψx : ℝ} (hx : 0 < x) (hA : 0 < A)
    (hψ : 0 < ψx) (g : ℕ → ℝ) (hmom : x⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, (g n - A) ^ 2 ≤ C * A) :
    (((Icc 1 ⌊x⌋₊).filter (fun n ↦ |g n - A| > ψx * Real.sqrt A)).card : ℝ) / x ≤
      C / ψx ^ 2 := by
  let S := (Icc 1 ⌊x⌋₊).filter (fun n ↦ |g n - A| > ψx * Real.sqrt A)
  have hcheb : (S.card : ℝ) * (ψx ^ 2 * A) ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, (g n - A) ^ 2 := by
    calc _ = ∑ _n ∈ S, (ψx * Real.sqrt A) ^ 2 := by
          rw [sum_const, nsmul_eq_mul, mul_pow, Real.sq_sqrt hA.le]
      _ ≤ ∑ n ∈ S, (g n - A) ^ 2 := sum_le_sum fun n hn ↦ by
          rw [← sq_abs (g n - A)]; exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hn).2.le 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hbound : ∑ n ∈ Icc 1 ⌊x⌋₊, (g n - A) ^ 2 ≤ C * x * A := by
    have h1 := (inv_mul_le_iff₀ hx).mp hmom; linarith
  have hcancel := le_of_mul_le_mul_right (show
    ((S.card : ℝ) * ψx ^ 2) * A ≤ (C * x) * A by linarith [hcheb.trans hbound]) hA
  rw [div_le_div_iff₀ hx (by positivity)]; exact hcancel

/-- **General Normal Order Theorem for Bounded Nonnegative Strongly Additive Functions**:
if `f : ℕ → ℝ` is strongly additive, `0 ≤ f p ≤ M` on primes, and its prime reciprocal mean
`A_f(x) = ∑_{p ≤ x} f(p) / p` diverges to `+∞`, then for every `ψ(x) → ∞`, the density of
`n ≤ x` with `|f(n) - A_f(x)| > ψ(x) √(A_f(x))` tends to `0`. -/
theorem stronglyAdditive_bounded_normalOrder {f : ℕ → ℝ} (hf : IsStronglyAdditiveArithFn f)
    {M : ℝ} (hf_nonneg : ∀ p : ℕ, p.Prime → 0 ≤ f p) (hf_le : ∀ p : ℕ, p.Prime → f p ≤ M)
    (hA : Tendsto (fun x : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p / (p : ℝ)) atTop atTop)
    {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        |f n - ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p / (p : ℝ)| >
          ψ x * Real.sqrt (∑ p ∈ Nat.primesLE ⌊x⌋₊, f p / (p : ℝ)))).card : ℝ) / x)
      atTop (𝓝 0) := by
  have hlim_zero : Tendsto (fun x : ℝ ↦ (226 * M) / (ψ x) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((Tendsto.atTop_mul_atTop₀ hψ hψ).congr fun x ↦ by rw [sq])
  refine squeeze_zero' (Eventually.of_forall fun x ↦ ?_) ?_ hlim_zero
  · by_cases hx0 : 0 ≤ x
    · exact div_nonneg (Nat.cast_nonneg _) hx0
    · simp [Nat.floor_of_nonpos (le_of_not_ge hx0)]
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hA.eventually_ge_atTop 1,
      hψ.eventually_ge_atTop 1] with x hx1 hAx1 hψ1
    let A := ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p / (p : ℝ)
    have hvar_le : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p) ^ 2 / (p : ℝ) ≤ M * A := by
      dsimp [A]; rw [mul_sum]
      refine sum_le_sum fun p hp ↦ ?_
      have hpr := (Nat.mem_primesLE.mp hp).2
      rw [sq, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (hf_le p hpr)
        (div_nonneg (hf_nonneg p hpr) (Nat.cast_nonneg p))
    have hmom : x⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, (f n - A) ^ 2 ≤ (226 * M) * A := by
      calc _ ≤ 226 * ∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p) ^ 2 / (p : ℝ) :=
            turanKubilius_stronglyAdditive_variance hf hx1
        _ ≤ 226 * (M * A) := mul_le_mul_of_nonneg_left hvar_le (by norm_num)
        _ = (226 * M) * A := by ring
    exact chebyshev_deviation_density_le (by linarith) (by linarith) (by linarith) f hmom

private lemma one_le_log_log_of_twentyone_le {x : ℝ} (hx : 21 ≤ x) :
    1 ≤ Real.log (Real.log x) := by
  have hee : Real.exp (Real.exp 1) < 21 := by
    have h1 : Real.exp 1 < 2.75 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr (by linarith)
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have h4 : (Real.exp 1) ^ 3 < 2.75 ^ 3 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.75 : ℝ) ^ 3 < 21 by norm_num]
  rw [← Real.log_exp 1]; refine Real.log_le_log (Real.exp_pos 1) ?_
  rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) (hee.le.trans hx)

private lemma normalOrder_logLog_of_sharper_turanKubilius {g : ℕ → ℝ}
    (hg : IsAdditiveArithFn g) {K₁ K₂ : ℝ}
    (hmean : ∀ x : ℝ, 2 ≤ x →
      |(∑ q ∈ primePowersLE x, g q * primePowerDensity q) -
        EulerProduct.mertensSecondSum x| ≤ K₁)
    (hvar : ∀ x : ℝ, ∑ q ∈ primePowersLE x, (g q) ^ 2 / (q : ℝ) ≤
      EulerProduct.mertensSecondSum x + K₂)
    {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        |g n - Real.log (Real.log x)| >
          ψ x * Real.sqrt (Real.log (Real.log x)))).card : ℝ) / x)
      atTop (𝓝 0) := by
  let B₀ := 15 / Real.log 2 + |EulerProduct.meisselMertensConstant|
  let D := K₁ + B₀
  let C := 112 * (1 + |K₂| + B₀) + 2 * D ^ 2 + 1
  have hC_pos : 0 < C := by positivity
  have hlim_zero : Tendsto (fun x : ℝ ↦ (2 * C) / (ψ x) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((Tendsto.atTop_mul_atTop₀ hψ hψ).congr fun x ↦ by rw [sq])
  refine squeeze_zero' (Eventually.of_forall fun x ↦ ?_) ?_ hlim_zero
  · by_cases hx0 : 0 ≤ x
    · exact div_nonneg (Nat.cast_nonneg _) hx0
    · simp [Nat.floor_of_nonpos (le_of_not_ge hx0)]
  · filter_upwards [eventually_ge_atTop (21 : ℝ), hψ.eventually_ge_atTop 1] with x hx21 hψ1
    have hx2 : 2 ≤ x := by linarith
    have hll1 : 1 ≤ Real.log (Real.log x) := one_le_log_log_of_twentyone_le hx21
    have htk := turanKubilius_additiveFunction_variance hg (by linarith : 1 ≤ x)
    have hmert_diff : |EulerProduct.mertensSecondSum x - Real.log (Real.log x)| ≤ B₀ := by
      have hm := mertensSecond_effective_error_le hx2
      have h15 : 15 / Real.log x ≤ 15 / Real.log 2 := div_le_div_of_nonneg_left (by norm_num)
        (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx2)
      simpa [B₀] using (abs_add_le _ EulerProduct.meisselMertensConstant).trans
        (add_le_add (hm.trans h15) le_rfl)
    let μ := ∑ q ∈ primePowersLE x, g q * primePowerDensity q
    have hmean_diff : |μ - Real.log (Real.log x)| ≤ D := by
      simpa only [sub_add_sub_cancel, D] using (abs_add_le _ _).trans
        (add_le_add (hmean x hx2) hmert_diff)
    have hvar_le : ∑ q ∈ primePowersLE x, (g q) ^ 2 / (q : ℝ) ≤
        (1 + |K₂| + B₀) * (Real.log (Real.log x) + 1) := by
      have hm_le : EulerProduct.mertensSecondSum x ≤ Real.log (Real.log x) + B₀ := by
        linarith [(abs_le.mp hmert_diff).2]
      have h1 : ∑ q ∈ primePowersLE x, (g q) ^ 2 / (q : ℝ) ≤
          Real.log (Real.log x) + B₀ + |K₂| := by linarith [hvar x, le_abs_self K₂]
      exact h1.trans (by nlinarith [show 0 ≤ B₀ by positivity, abs_nonneg K₂])
    have hsq_D : (μ - Real.log (Real.log x)) ^ 2 ≤ D ^ 2 := by
      rw [← sq_abs (μ - Real.log (Real.log x))]
      exact pow_le_pow_left₀ (abs_nonneg _) hmean_diff 2
    have hmom : x⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, (g n - Real.log (Real.log x)) ^ 2 ≤
        (2 * C) * Real.log (Real.log x) := by
      have hshift := shift_mean_second_moment_le (by linarith : 0 < x) g μ (Real.log (Real.log x))
      have hD_scale : 2 * D ^ 2 ≤ 2 * D ^ 2 * (Real.log (Real.log x) + 1) := by
        nlinarith [sq_nonneg D]
      have h1 : x⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, (g n - Real.log (Real.log x)) ^ 2 ≤
          C * (Real.log (Real.log x) + 1) := by dsimp [C]; nlinarith
      nlinarith
    exact chebyshev_deviation_density_le (by linarith) (by linarith) (by linarith) g hmom

/-- **Hardy–Ramanujan Normal Order Theorem for `ω(n)`**: derived from the sharper
Turán–Kubilius variance inequality (`C = 56`), Mertens's effective error bound, and Chebyshev's
inequality. -/
theorem hardyRamanujan_omega_normalOrder_logLog {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        |(ω n : ℝ) - Real.log (Real.log x)| >
          ψ x * Real.sqrt (Real.log (Real.log x)))).card : ℝ) / x)
      atTop (𝓝 0) := by
  refine normalOrder_logLog_of_sharper_turanKubilius
    isStronglyAdditiveArithFn_omega_real.isAdditiveArithFn (K₁ := 1) (K₂ := 1) ?_ ?_ hψ
  · intro x _
    have h := abs_primePowerMean_omega_sub_mertens_le x
    rwa [show (primePowerMean (fun n ↦ (ω n : ℂ)) x).re =
        ∑ q ∈ primePowersLE x, (ω q : ℝ) * primePowerDensity q by
      rw [primePowerMean_def, Complex.re_sum]; exact sum_congr rfl fun _ _ ↦ by simp] at h
  · intro x
    have h := primePowerVarianceSq_omega_le x
    rwa [show primePowerVarianceSq (fun n ↦ (ω n : ℂ)) x =
        ∑ q ∈ primePowersLE x, (ω q : ℝ) ^ 2 / (q : ℝ) by
      rw [primePowerVarianceSq_def]; exact sum_congr rfl fun _ _ ↦ by simp] at h

/-- **Hardy–Ramanujan Normal Order Theorem for `Ω(n)`**: derived from the sharper
Turán–Kubilius variance inequality (`C = 56`), Mertens's effective error bound, and Chebyshev's
inequality. -/
theorem hardyRamanujan_bigOmega_normalOrder_logLog {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        |(Ω n : ℝ) - Real.log (Real.log x)| >
          ψ x * Real.sqrt (Real.log (Real.log x)))).card : ℝ) / x)
      atTop (𝓝 0) := by
  refine normalOrder_logLog_of_sharper_turanKubilius
    isAdditiveArithFn_bigOmega_real (K₁ := 2) (K₂ := 32) ?_ ?_ hψ
  · intro x _
    have h := abs_primePowerMean_bigOmega_sub_mertens_le x
    rwa [show (primePowerMean (fun n ↦ (Ω n : ℂ)) x).re =
        ∑ q ∈ primePowersLE x, (Ω q : ℝ) * primePowerDensity q by
      rw [primePowerMean_def, Complex.re_sum]; exact sum_congr rfl fun _ _ ↦ by simp] at h
  · intro x
    have h := primePowerVarianceSq_bigOmega_le x
    rwa [show primePowerVarianceSq (fun n ↦ (Ω n : ℂ)) x =
        ∑ q ∈ primePowersLE x, (Ω q : ℝ) ^ 2 / (q : ℝ) by
      rw [primePowerVarianceSq_def]; exact sum_congr rfl fun _ _ ↦ by simp] at h

private lemma bigOmega_sub_omega_eq_sum_higher_primePowers {x : ℝ} {n : ℕ}
    (hn : n ∈ Icc 1 ⌊x⌋₊) :
    ((Ω n : ℝ) - (ω n : ℝ)) =
      ∑ q ∈ (primePowersLE x).filter (fun q ↦ ¬ q.Prime),
        if q ∣ n then (1 : ℝ) else 0 := by
  have hn1 : 1 ≤ n := (mem_Icc.mp hn).1; have hn_fl : n ≤ ⌊x⌋₊ := (mem_Icc.mp hn).2
  have hn0 : n ≠ 0 := by omega
  have hbig : (Ω n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) := by
    rw [bigOmega_eq_sum_factorization hn0, Nat.cast_sum]
  have hdist : (ω n : ℝ) = ∑ _p ∈ n.primeFactors, (1 : ℝ) := by
    rw [isStronglyAdditiveArithFn_cardDistinctFactors.sum_primeFactors hn0, Nat.cast_sum]
    exact sum_congr rfl fun p hp ↦ by
      rw [ArithmeticFunction.cardDistinctFactors_apply_prime
        (Nat.prime_of_mem_primeFactors hp), Nat.cast_one]
  rw [hbig, hdist, ← sum_sub_distrib, sum_filter, sum_primePowersLE_eq_sigma]
  have hrhs_inner : ∀ p ∈ Nat.primesLE ⌊x⌋₊,
      ∑ k ∈ Icc 1 (Nat.log p ⌊x⌋₊),
        (if ¬ (p ^ k).Prime then if p ^ k ∣ n then (1 : ℝ) else 0 else 0) =
      if p ∈ n.primeFactors then ((n.factorization p : ℝ) - 1) else 0 := fun p hp ↦ by
    have hpr := (Nat.mem_primesLE.mp hp).2
    have hlog1 := Nat.log_pos hpr.one_lt (Nat.mem_primesLE.mp hp).1
    rw [← add_sum_Ioc_eq_sum_Icc hlog1, pow_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd hpr h), zero_add,
      show Ioc 1 (Nat.log p ⌊x⌋₊) = Icc 2 (Nat.log p ⌊x⌋₊) by
        ext k; simp only [mem_Ioc, mem_Icc]; omega]
    have hnotp : ∀ k ∈ Icc 2 (Nat.log p ⌊x⌋₊), ¬ (p ^ k).Prime := fun k hk hpk ↦ by
      have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
      rcases hpk.eq_one_or_self_of_dvd p (dvd_pow_self p (by omega)) with h1 | hself
      · exact hpr.ne_one h1
      · have hlt : p ^ 1 < p ^ k := Nat.pow_lt_pow_right hpr.one_lt (by omega)
        rw [pow_one] at hlt; omega
    rw [sum_congr rfl fun k hk ↦ by rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hnotp k hk) h)]]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    by_cases hpn : p ∈ n.primeFactors
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpn h)]
      have hfac_pos : 1 ≤ n.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hpn))
      have hfac_le : n.factorization p ≤ Nat.log p ⌊x⌋₊ :=
        Nat.le_log_of_pow_le hpr.one_lt ((Nat.le_of_dvd hn1 (Nat.ordProj_dvd n p)).trans hn_fl)
      have hflt : (Icc 2 (Nat.log p ⌊x⌋₊)).filter (fun k ↦ p ^ k ∣ n) =
          Icc 2 (n.factorization p) := by
        ext k; simp only [mem_filter, mem_Icc, hpr.pow_dvd_iff_le_factorization hn0]; omega
      rw [hflt, Nat.card_Icc, show n.factorization p + 1 - 2 = n.factorization p - 1 by omega,
        Nat.cast_sub hfac_pos, Nat.cast_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpn)]
      have hfac0 : n.factorization p = 0 := by
        by_contra hne
        exact hpn (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hne)
      have hemp : (Icc 2 (Nat.log p ⌊x⌋₊)).filter (fun k ↦ p ^ k ∣ n) = ∅ := by
        ext k; simp only [mem_filter, mem_Icc, hpr.pow_dvd_iff_le_factorization hn0,
          notMem_empty, iff_false]; omega
      rw [hemp, card_empty, Nat.cast_zero]
  rw [sum_congr rfl hrhs_inner, ← sum_filter]
  have hsub_eq : (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ∈ n.primeFactors) = n.primeFactors := by
    ext p; simp only [mem_filter, Nat.mem_primesLE, and_iff_right_iff_imp]
    intro hp
    exact ⟨(Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp)).trans hn_fl,
      Nat.prime_of_mem_primeFactors hp⟩
  rw [hsub_eq]

/-- Exact first-moment bound for the excess prime multiplicity `Ω(n) - ω(n)`: for every `x > 0`,
`x⁻¹ * ∑_{n=1}^{⌊x⌋₊} (Ω(n) - ω(n)) ≤ 1`. -/
theorem firstMoment_bigOmega_sub_omega_le_one {x : ℝ} (hx : 0 < x) :
    x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Ω n : ℝ) - (ω n : ℝ)) ≤ 1 := by
  rw [inv_mul_le_iff₀ hx, mul_one]
  let H := (primePowersLE x).filter (fun q ↦ ¬ q.Prime)
  calc ∑ n ∈ Icc 1 ⌊x⌋₊, ((Ω n : ℝ) - (ω n : ℝ))
      = ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ q ∈ H, if q ∣ n then (1 : ℝ) else 0 :=
        sum_congr rfl fun n hn ↦ bigOmega_sub_omega_eq_sum_higher_primePowers hn
    _ = ∑ q ∈ H, ∑ n ∈ Icc 1 ⌊x⌋₊, if q ∣ n then (1 : ℝ) else 0 := sum_comm
    _ = ∑ q ∈ H, (((Icc 1 ⌊x⌋₊).filter (q ∣ ·)).card : ℝ) :=
        sum_congr rfl fun _ _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ q ∈ H, x / (q : ℝ) := sum_le_sum fun q hq ↦ by
        have hqpos := (mem_primePowersLE.mp (mem_filter.mp hq).1).2.pos
        have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqpos
        rw [card_filter_dvd_Icc ⌊x⌋₊ q hqpos]
        exact ((le_div_iff₀ hqr).mpr (by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ q)).trans
          (div_le_div_of_nonneg_right (Nat.floor_le hx.le) hqr.le)
    _ = x * ∑ q ∈ H, (1 : ℝ) / (q : ℝ) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ x * 1 := mul_le_mul_of_nonneg_left (sum_higher_primePowers_inv_le x) hx.le
    _ = x := mul_one x

/-- **Hardy–Ramanujan Normal Order for `Ω(n) - ω(n)`**: for every diverging function
`ψ(x) → ∞`, the proportion of integers `n ≤ x` with `Ω(n) - ω(n) > ψ(x)` tends to `0`. -/
theorem hardyRamanujan_bigOmega_sub_omega_normalOrder {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ (Ω n : ℝ) - (ω n : ℝ) > ψ x)).card : ℝ) / x)
      atTop (𝓝 0) := by
  have hlim_zero : Tendsto (fun x : ℝ ↦ 1 / ψ x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hψ
  refine squeeze_zero' (Eventually.of_forall fun x ↦ ?_) ?_ hlim_zero
  · by_cases hx0 : 0 ≤ x
    · exact div_nonneg (Nat.cast_nonneg _) hx0
    · simp [Nat.floor_of_nonpos (le_of_not_ge hx0)]
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hψ.eventually_ge_atTop 1] with x hx1 hψ1
    have hx_pos : 0 < x := by linarith
    have hψ_pos : 0 < ψ x := by linarith
    let S := (Icc 1 ⌊x⌋₊).filter (fun n ↦ (Ω n : ℝ) - (ω n : ℝ) > ψ x)
    have hmarkov : (S.card : ℝ) * ψ x ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, ((Ω n : ℝ) - (ω n : ℝ)) := by
      calc (S.card : ℝ) * ψ x = ∑ _n ∈ S, ψ x := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ S, ((Ω n : ℝ) - (ω n : ℝ)) := sum_le_sum fun n hn ↦ (mem_filter.mp hn).2.le
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ ↦
            sub_nonneg.mpr (Nat.cast_le.mpr (omega_le_bigOmega n))
    have hmom : ∑ n ∈ Icc 1 ⌊x⌋₊, ((Ω n : ℝ) - (ω n : ℝ)) ≤ x := by
      have h1 := firstMoment_bigOmega_sub_omega_le_one hx_pos
      rwa [inv_mul_le_iff₀ hx_pos, mul_one] at h1
    rw [div_le_div_iff₀ hx_pos hψ_pos, one_mul]; exact hmarkov.trans hmom

/-- Concrete witness for a squarefree integer with three distinct prime factors:
`ω 30 = Ω 30 = 3`. -/
theorem squarefree_omega_eq_bigOmega_witness :
    Squarefree 30 ∧ ω 30 = 3 ∧ Ω 30 = 3 ∧ ω 30 = Ω 30 := by
  have h30 : (30 : ℕ) = 2 * 3 * 5 := by norm_num
  have hsf : Squarefree 30 := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have hp2 : 2 ≤ p := hp.two_le
    have hle : p * p ≤ 30 := Nat.le_of_dvd (by decide) hdvd
    have hp5 : p ≤ 5 := by nlinarith
    interval_cases p <;> norm_num at hp hdvd
  have hw : ω 30 = 3 := by
    rw [h30, isStronglyAdditiveArithFn_cardDistinctFactors.map_mul_of_coprime
      (by decide) (by decide) (by decide : (2 * 3 : ℕ).Coprime 5),
      isStronglyAdditiveArithFn_cardDistinctFactors.map_mul_of_coprime
      (by decide) (by decide) (by decide : (2 : ℕ).Coprime 3),
      ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_two,
      ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_three,
      ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_five]
  have hW : Ω 30 = 3 := by rw [← omega_eq_bigOmega_of_squarefree hsf, hw]
  exact ⟨hsf, hw, hW, by rw [hw, hW]⟩

/-- Concrete non-degenerate growth witness for Mertens's sum and `log (log x)` at `x = 21`. -/
theorem mertens_logLog_growth_witness :
    (2 : ℝ) ≤ 21 ∧ 1 ≤ Real.log (Real.log 21) ∧ 1 / 2 ≤ EulerProduct.mertensSecondSum 21 := by
  refine ⟨by norm_num, one_le_log_log_of_twentyone_le le_rfl, ?_⟩
  rw [← EulerProduct.mertensSecondSum_two]
  exact EulerProduct.mertensSecondSum_mono (by norm_num)

end HardyRamanujanNormalOrder

end NumberTheory.PlunneckePellKubilius
