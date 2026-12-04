module

public import PaperLib.NumberTheory.Divisor.DirichletHyperbolaShiu.DavenportAbundantDensity

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.OddAbundancy
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Davenport's Natural-Density Theorems for Abundant and $k$-Free Abundant Integers

Completes Harold Davenport's (1933) natural asymptotic density theorems for the abundancy index
$I(n) = \sigma_1(n) / n$ on top of `DavenportAbundantDensity`:
1. Divisor-tail decomposition and Markov $L^1$ bound
   `sum_Icc_abundancyIndex_sub_cappedAbundancy_le`.
2. Cauchy convergence (`tendsto_truncKFreeAbundantDensity`) and continuity
   (`continuous_kFreeAbundantDistribution`) of `kFreeAbundantDistribution k` ($k \ge 2$).
3. Natural densities (`hasNaturalDensity_abundancyIndex_ge`, `hasNaturalDensity_abundant`,
   `hasNaturalDensity_nat_abundant`, `hasNaturalDensity_perfect_zero`,
   `hasNaturalDensity_kFree_abundancyIndex_ge`, `hasNaturalDensity_kFreeAbundant`) and bounds
   $1/12 \le D(2) \le \pi^2/6 - 1$ and $1/300 \le D_k(2) \le 1/\mathrm{Re}\,\zeta(k) < 1$.
-/

public section

namespace PaperLib.NumberTheory.HyperbolaSatakeProth

/-! ### 1. Divisor-Tail Decomposition and Markov `L¹` Approximation -/

private lemma factorization_prod_prime_pow (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (f : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ s, p ^ f p).factorization q = if q ∈ s then f q else 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert p t hpt ih =>
    have hp := hs p (Finset.mem_insert_self p t)
    have ht : ∀ r ∈ t, r.Prime := fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)
    have htn : (∏ r ∈ t, r ^ f r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ hr ↦ pow_ne_zero _ (ht _ hr).ne_zero
    rw [Finset.prod_insert hpt, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) htn,
      Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_apply, ih ht]
    by_cases hpq : p = q
    · subst hpq; simp [hpt]
    · simp [hpq, Ne.symm hpq]

private lemma prod_primesLE_ne_zero (y : ℕ) (f : ℕ → ℕ) : (∏ p ∈ Nat.primesLE y, p ^ f p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp ↦ pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).ne_zero

private lemma cappedAbundancy_eq_abundancyIndex_prod (y A n : ℕ) :
    cappedAbundancy y A n = (∏ p ∈ Nat.primesLE y, p ^ min (n.factorization p) A).abundancyIndex :=
  (Nat.abundancyIndex_prod_prime_pow (fun _ hp ↦ Nat.prime_of_mem_primesLE hp) _).symm

private lemma prod_primesLE_pow_dvd_self {y A n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ Nat.primesLE y, p ^ min (n.factorization p) A) ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (prod_primesLE_ne_zero y _) hn]
  intro q; rw [factorization_prod_prime_pow _ (fun _ hp ↦ Nat.prime_of_mem_primesLE hp)]
  split_ifs <;> [exact min_le_left _ _; exact Nat.zero_le _]

private lemma prod_primesLE_pow_dvd_of_le {y₁ y₂ : ℕ} (hy : y₁ ≤ y₂) (A n : ℕ) :
    (∏ p ∈ Nat.primesLE y₁, p ^ min (n.factorization p) A) ∣
      (∏ p ∈ Nat.primesLE y₂, p ^ min (n.factorization p) A) := by
  rw [← Nat.factorization_le_iff_dvd (prod_primesLE_ne_zero y₁ _) (prod_primesLE_ne_zero y₂ _)]
  intro q; simp only [factorization_prod_prime_pow _ (fun _ hp ↦ Nat.prime_of_mem_primesLE hp)]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (Nat.primesLE_mono hy h1) h2
  all_goals exact Nat.zero_le _

private lemma exists_prime_mem_divisors_sdiff {y A n B d : ℕ}
    (hd : d ∈ B.divisors \ (∏ p ∈ Nat.primesLE y, p ^ min (n.factorization p) A).divisors) :
    0 < d ∧ d ∣ B ∧ ∃ q : ℕ, q.Prime ∧ q ∣ d ∧
      (if q ∈ Nat.primesLE y then min (n.factorization q) A else 0) < d.factorization q := by
  obtain ⟨hdB, hdP⟩ := Finset.mem_sdiff.mp hd; have hd0 := Nat.pos_of_mem_divisors hdB
  have hnd : ¬ d ∣ ∏ p ∈ Nat.primesLE y, p ^ min (n.factorization p) A :=
    fun h ↦ hdP (Nat.mem_divisors.mpr ⟨h, prod_primesLE_ne_zero y _⟩)
  have hex : ∃ q : ℕ, (∏ p ∈ Nat.primesLE y, p ^ min (n.factorization p) A).factorization q <
      d.factorization q := by
    by_contra hle; push Not at hle
    exact hnd ((Nat.factorization_le_iff_dvd hd0.ne' (prod_primesLE_ne_zero y _)).mp hle)
  obtain ⟨q, hq⟩ := hex
  have hq0 : 0 < d.factorization q := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors
    (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr hq0.ne')
  rw [factorization_prod_prime_pow _ (fun _ hp ↦ Nat.prime_of_mem_primesLE hp)] at hq
  exact ⟨hd0, Nat.dvd_of_mem_divisors hdB, q, hqp,
    (hqp.dvd_iff_one_le_factorization hd0.ne').mpr hq0, hq⟩

private lemma sum_divisors_sdiff_filter_gt {A B n L : ℕ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : A ∣ B) (hBn : B ∣ n) (hn : n ≠ 0) (hL : ∀ d ∈ B.divisors \ A.divisors, L < d) :
    (B.abundancyIndex : ℝ) - (A.abundancyIndex : ℝ) ≤
      ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ L < d), (1 : ℝ) / (d : ℝ) := by
  rw [Nat.cast_abundancyIndex_eq_sum_one_div_divisors_real hB,
    Nat.cast_abundancyIndex_eq_sum_one_div_divisors_real hA,
    ← Finset.sum_sdiff (Nat.divisors_subset_of_dvd hB hAB), add_sub_cancel_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦
    Finset.mem_filter.mpr ⟨Nat.divisors_subset_of_dvd hn hBn (Finset.mem_sdiff.mp hd).1, hL d hd⟩)
    fun _ _ _ ↦ by positivity

private lemma cappedAbundancy_sub_cappedAbundancy_le {y₁ y₂ A n : ℕ} (hy : y₁ ≤ y₂) (hn : n ≠ 0) :
    (cappedAbundancy y₂ A n : ℝ) - (cappedAbundancy y₁ A n : ℝ) ≤
      ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ y₁ < d), (1 : ℝ) / (d : ℝ) := by
  rw [cappedAbundancy_eq_abundancyIndex_prod, cappedAbundancy_eq_abundancyIndex_prod]
  refine sum_divisors_sdiff_filter_gt (prod_primesLE_ne_zero y₁ _) (prod_primesLE_ne_zero y₂ _)
    (prod_primesLE_pow_dvd_of_le hy A n) (prod_primesLE_pow_dvd_self hn) hn fun d hd ↦ ?_
  obtain ⟨hd0, hd2, q, hqp, hqd, hlt⟩ := exists_prime_mem_divisors_sdiff hd
  have hqn : q ∉ Nat.primesLE y₁ := fun hm ↦ by
    have hdq := (Nat.factorization_le_iff_dvd hd0.ne' (prod_primesLE_ne_zero y₂ _)).mpr hd2 q
    rw [factorization_prod_prime_pow _ (fun _ hp ↦ Nat.prime_of_mem_primesLE hp),
      ite_eq_left_iff.mpr fun h ↦ absurd (Nat.primesLE_mono hy hm) h] at hdq
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h] at hlt; omega
  exact (not_le.mp fun hle ↦ hqn (Nat.mem_primesLE.mpr ⟨hle, hqp⟩)).trans_le (Nat.le_of_dvd hd0 hqd)

private lemma abundancyIndex_sub_cappedAbundancy_le (y A : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (n.abundancyIndex : ℝ) - (cappedAbundancy y A n : ℝ) ≤
      ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ min y (2 ^ A) < d), (1 : ℝ) / (d : ℝ) := by
  rw [cappedAbundancy_eq_abundancyIndex_prod]
  refine sum_divisors_sdiff_filter_gt (prod_primesLE_ne_zero y _) hn
    (prod_primesLE_pow_dvd_self hn) dvd_rfl hn fun d hd ↦ ?_
  obtain ⟨hd0, hdn, q, hqp, hqd, hlt⟩ := exists_prime_mem_divisors_sdiff hd
  by_cases hqy : q ∈ Nat.primesLE y
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hqy h] at hlt
    have hdn_le := (Nat.factorization_le_iff_dvd hd0.ne' hn).mpr hdn q
    have hA_lt : A + 1 ≤ d.factorization q := by
      rcases min_cases (n.factorization q) A with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hle_d : 2 ^ (A + 1) ≤ d := (Nat.pow_le_pow_left hqp.two_le (A + 1)).trans
      (Nat.le_of_dvd hd0 (hqp.pow_dvd_iff_le_factorization hd0.ne' |>.mpr hA_lt))
    have h2A : 1 ≤ 2 ^ A := Nat.one_le_pow A 2 (by decide)
    exact (min_le_right y (2 ^ A)).trans_lt (lt_of_lt_of_le (by rw [pow_succ]; omega) hle_d)
  · exact (min_le_left y (2 ^ A)).trans_lt
      ((not_le.mp fun hle ↦ hqy (Nat.mem_primesLE.mpr ⟨hle, hqp⟩)).trans_le (Nat.le_of_dvd hd0 hqd))

private lemma abundancyIndex_sub_cappedAbundancy_kFree_le {k y n : ℕ} (hk : 1 ≤ k) (hn : n ≠ 0)
    (hkfree : ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) :
    (n.abundancyIndex : ℝ) - (cappedAbundancy y (k - 1) n : ℝ) ≤
      ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ y < d), (1 : ℝ) / (d : ℝ) := by
  rw [cappedAbundancy_eq_abundancyIndex_prod]
  refine sum_divisors_sdiff_filter_gt (prod_primesLE_ne_zero y _) hn
    (prod_primesLE_pow_dvd_self hn) dvd_rfl hn fun d hd ↦ ?_
  obtain ⟨hd0, hdn, q, hqp, hqd, hlt⟩ := exists_prime_mem_divisors_sdiff hd
  have hdn_le := (Nat.factorization_le_iff_dvd hd0.ne' hn).mpr hdn q
  have hnq_lt : n.factorization q < k := by
    by_contra hge; push Not at hge
    exact hkfree q hqp (hqp.pow_dvd_iff_le_factorization hn |>.mpr hge)
  have hqy : q ∉ Nat.primesLE y := fun hm ↦ by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h] at hlt; omega
  exact (not_le.mp fun hle ↦ hqy (Nat.mem_primesLE.mpr ⟨hle, hqp⟩)).trans_le (Nat.le_of_dvd hd0 hqd)

private lemma card_filter_Icc_dvd_nat (N d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter (d ∣ ·)).card = N / d := by
  rw [show (Finset.Icc 1 N).filter (d ∣ ·) = (Finset.Icc 1 (N / d)).image (d * ·) from by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]; constructor
    · rintro ⟨⟨_, hnN⟩, k, rfl⟩; exact ⟨k, ⟨Nat.pos_of_ne_zero (by rintro rfl; omega),
        (Nat.le_div_iff_mul_le hd).mpr (by linarith)⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd hk1, by linarith [(Nat.le_div_iff_mul_le hd).mp hkN]⟩, ⟨k, rfl⟩⟩,
    Finset.card_image_of_injective _ (fun _ _ h ↦ mul_left_cancel₀ (by omega) h),
    Nat.card_Icc, Nat.add_sub_cancel]

private lemma sum_Icc_sum_divisors_filter_gt_le {L : ℕ} (hL : 1 ≤ L) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ L < d), (1 : ℝ) / (d : ℝ) ≤
      (N : ℝ) / (L : ℝ) := by
  classical
  have hrew : ∀ n ∈ Finset.Icc 1 N,
      ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ L < d), (1 : ℝ) / (d : ℝ) =
        ∑ d ∈ Finset.Ioc L N, if d ∣ n then (1 : ℝ) / (d : ℝ) else 0 := fun n hn ↦ by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
    exact ⟨fun ⟨⟨hd, _⟩, hLd⟩ ↦ ⟨⟨hLd, (Nat.le_of_dvd (by omega) hd).trans hn.2⟩, hd⟩,
      fun ⟨⟨hLd, _⟩, hd⟩ ↦ ⟨⟨hd, by omega⟩, hLd⟩⟩
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  calc ∑ d ∈ Finset.Ioc L N, ∑ n ∈ Finset.Icc 1 N, (if d ∣ n then (1 : ℝ) / (d : ℝ) else 0)
      = ∑ d ∈ Finset.Ioc L N, ((N / d : ℕ) : ℝ) / (d : ℝ) := Finset.sum_congr rfl fun d hd ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div,
            card_filter_Icc_dvd_nat N d (by have := (Finset.mem_Ioc.mp hd).1; omega)]
    _ ≤ (N : ℝ) * ∑ d ∈ Finset.Ioc L N, (1 : ℝ) / (d : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun d _ ↦ (div_le_div_of_nonneg_right
          (Nat.cast_div_le (m := N) (n := d) (α := ℝ)) (Nat.cast_nonneg d)).trans_eq (by ring)
    _ ≤ (N : ℝ) / (L : ℝ) := (mul_le_mul_of_nonneg_left (sum_Ioc_one_div_sq_le hL)
        (Nat.cast_nonneg N)).trans_eq (by ring)

/-- Quantitative $L^1$ divisor-tail bound for the approximation of `Nat.abundancyIndex` by
`cappedAbundancy`. -/
theorem sum_Icc_abundancyIndex_sub_cappedAbundancy_le {y A : ℕ} (hy : 1 ≤ y) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((n.abundancyIndex : ℝ) - (cappedAbundancy y A n : ℝ)) ≤
      (N : ℝ) / ((min y (2 ^ A) : ℕ) : ℝ) :=
  (Finset.sum_le_sum fun _ hn ↦ abundancyIndex_sub_cappedAbundancy_le y A
    (by have := (Finset.mem_Icc.mp hn).1; omega)).trans
    (sum_Icc_sum_divisors_filter_gt_le (le_min hy (Nat.one_le_pow A 2 (by decide))) N)

private lemma density_le_add_of_subset {S₁ S₂ : Set ℕ} {d₁ d₂ : ℝ} (c : ℝ)
    (h₁ : HasNaturalDensity S₁ d₁) (h₂ : HasNaturalDensity S₂ d₂) (Bad : ℕ → Finset ℕ)
    (hsub : ∀ N, 1 ≤ N → ∀ n ∈ Finset.Icc 1 N, n ∈ S₁ → n ∈ S₂ ∨ n ∈ Bad N)
    (hbad : ∀ N, 1 ≤ N → ((Bad N).card : ℝ) / (N : ℝ) ≤ c) : d₁ ≤ d₂ + c := by
  classical
  refine le_of_tendsto_of_tendsto (hasNaturalDensity_iff.mp h₁)
    ((hasNaturalDensity_iff.mp h₂).add_const c) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hc : (((Finset.Icc 1 N).filter (· ∈ S₁)).card : ℝ) ≤
      (((Finset.Icc 1 N).filter (· ∈ S₂)).card : ℝ) + ((Bad N).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card fun n hn ↦ by
      simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
      rcases hsub N hN n hn.1 hn.2 with h | h <;> [exact Or.inl ⟨hn.1, h⟩; exact Or.inr h]).trans
      (Finset.card_union_le _ _)
  linarith [hbad N hN, (div_le_div_of_nonneg_right hc hN0.le).trans_eq (add_div _ _ _)]

private lemma card_filter_Icc_gt_le_sum_div {N : ℕ} {f : ℕ → ℝ} (hf : ∀ n ∈ Finset.Icc 1 N, 0 ≤ f n)
    {η : ℝ} (hη : 0 < η) :
    (((Finset.Icc 1 N).filter (fun n ↦ η < f n)).card : ℝ) ≤ (∑ n ∈ Finset.Icc 1 N, f n) / η := by
  classical
  have h1 : (((Finset.Icc 1 N).filter (fun n ↦ η < f n)).card : ℝ) * η ≤
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ η < f n), f n := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun n hn ↦ (Finset.mem_filter.mp hn).2.le
  exact (le_div_iff₀ hη).mpr (h1.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun n hn _ ↦ hf n hn))

private lemma card_filter_Icc_divisors_gt_div_le {y : ℕ} (hy : 1 ≤ y) {η : ℝ} (hη : 0 < η)
    {N : ℕ} (hN : 1 ≤ N) :
    (((Finset.Icc 1 N).filter (fun (n : ℕ) ↦
        η < ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ y < d), (1 : ℝ) / (d : ℝ))).card : ℝ) / (N : ℝ) ≤
      1 / (η * (y : ℝ)) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  exact (div_le_div_of_nonneg_right ((card_filter_Icc_gt_le_sum_div
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hη).trans
    (div_le_div_of_nonneg_right (sum_Icc_sum_divisors_filter_gt_le hy N) hη.le)) hN0.le).trans_eq
    (by field_simp [hN0.ne', hη.ne'])

private lemma card_biUnion_Ioc_mul_sq_div_le {c L : ℕ} (hc : 1 ≤ c) (hL : 1 ≤ L) {N : ℕ}
    (hN : 1 ≤ N) {B : Finset ℕ}
    (hsub : B ⊆ (Finset.Ioc L N).biUnion (fun d ↦ (Finset.Icc 1 N).filter (c * d ^ 2 ∣ ·))) :
    (B.card : ℝ) / (N : ℝ) ≤ 1 / ((c : ℝ) * (L : ℝ)) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hle : (B.card : ℝ) ≤ (N : ℝ) / ((c : ℝ) * (L : ℝ)) :=
    calc (B.card : ℝ)
        ≤ ∑ d ∈ Finset.Ioc L N, (((Finset.Icc 1 N).filter (c * d ^ 2 ∣ ·)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ = ∑ d ∈ Finset.Ioc L N, ((N / (c * d ^ 2) : ℕ) : ℝ) := Finset.sum_congr rfl fun d hd ↦ by
          rw [card_filter_Icc_dvd_nat N (c * d ^ 2)
            (Nat.mul_pos hc (pow_pos (by have := (Finset.mem_Ioc.mp hd).1; omega) 2))]
      _ ≤ ((N : ℝ) / (c : ℝ)) * ∑ d ∈ Finset.Ioc L N, (1 : ℝ) / (d : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun d _ ↦ (Nat.cast_div_le
            (m := N) (n := c * d ^ 2) (α := ℝ)).trans_eq (by push_cast; ring)
      _ ≤ (N : ℝ) / ((c : ℝ) * (L : ℝ)) :=
          (mul_le_mul_of_nonneg_left (sum_Ioc_one_div_sq_le hL) (by positivity)).trans_eq (by ring)
  exact (div_le_div_of_nonneg_right hle hN0.le).trans_eq (by field_simp [hN0.ne', hc0.ne'])

private lemma exists_nat_inv_mul_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ n : ℕ, 1 ≤ n ∧ 1 / (b * (n : ℝ)) < a := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (mul_pos ha hb)
  have hm0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  refine ⟨m + 1, Nat.succ_pos m, (div_lt_iff₀ (mul_pos hb hm0)).mpr ?_⟩
  linarith [(div_lt_iff₀ hm0).mp (by push_cast; exact hm : 1 / ((m + 1 : ℕ) : ℝ) < a * b)]

/-! ### 2. Convergence and Continuity of `kFreeAbundantDistribution` -/

private lemma card_filter_Icc_prime_pow_tail_div_le {k y : ℕ} (hk : 2 ≤ k) (hy : 1 ≤ y)
    {N : ℕ} (hN : 1 ≤ N) :
    (((Finset.Icc 1 N).filter (fun n ↦ ∃ p ∈ Finset.Ioc y N, p.Prime ∧ p ^ k ∣ n)).card : ℝ) /
        (N : ℝ) ≤ 1 / (y : ℝ) := by
  refine (card_biUnion_Ioc_mul_sq_div_le le_rfl hy hN (c := 1) fun n hn ↦ ?_).trans_eq (by ring)
  obtain ⟨hnI, p, hpI, _, hpk⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_biUnion.mpr ⟨p, hpI, Finset.mem_filter.mpr
    ⟨hnI, by simpa using (Nat.pow_dvd_pow p hk).trans hpk⟩⟩

private lemma truncKFreeAbundantDensity_sub_le_of_le {k y₁ y₂ : ℕ} (hk : 2 ≤ k) (hy1 : 1 ≤ y₁)
    (hy : y₁ ≤ y₂) (t : ℝ) :
    truncKFreeAbundantDensity k y₁ t - truncKFreeAbundantDensity k y₂ t ≤ 1 / (y₁ : ℝ) := by
  have hle := density_le_add_of_subset (1 / (y₁ : ℝ))
    (hasNaturalDensity_truncKFreeAbundant k y₁ t) (hasNaturalDensity_truncKFreeAbundant k y₂ t)
    (fun N ↦ (Finset.Icc 1 N).filter (fun n ↦ ∃ p ∈ Finset.Ioc y₁ N, p.Prime ∧ p ^ k ∣ n))
    (fun N _ n hnI hn ↦ by
      simp only [Set.mem_ofPred_eq, Finset.mem_filter] at hn ⊢
      by_cases hbad : ∃ p ∈ Finset.Ioc y₁ N, p.Prime ∧ p ^ k ∣ n
      · exact Or.inr ⟨hnI, hbad⟩
      · refine Or.inl ⟨hn.1, fun p hp ↦ ?_,
          hn.2.2.trans (Rat.cast_le.mpr (cappedAbundancy_mono_left hy (k - 1) n))⟩
        by_cases hpy1 : p ≤ y₁
        · exact hn.2.1 p (Nat.mem_primesLE.mpr ⟨hpy1, Nat.prime_of_mem_primesLE hp⟩)
        · exact fun hdvd ↦ hbad ⟨p, Finset.mem_Ioc.mpr ⟨not_le.mp hpy1, (Nat.le_self_pow
            (by omega : k ≠ 0) p).trans ((Nat.le_of_dvd hn.1 hdvd).trans
              (Finset.mem_Icc.mp hnI).2)⟩, Nat.prime_of_mem_primesLE hp, hdvd⟩)
    (fun N hN ↦ card_filter_Icc_prime_pow_tail_div_le hk hy1 hN)
  linarith

private lemma truncKFreeAbundantDensity_le_of_le {k y₁ y₂ : ℕ} (hy1 : 1 ≤ y₁) (hy : y₁ ≤ y₂)
    (t : ℝ) {η : ℝ} (hη : 0 < η) :
    truncKFreeAbundantDensity k y₂ t ≤
      truncKFreeAbundantDensity k y₁ (t - η) + 1 / (η * (y₁ : ℝ)) :=
  density_le_add_of_subset (1 / (η * (y₁ : ℝ))) (hasNaturalDensity_truncKFreeAbundant k y₂ t)
    (hasNaturalDensity_truncKFreeAbundant k y₁ (t - η))
    (fun N ↦ (Finset.Icc 1 N).filter (fun (n : ℕ) ↦
      η < ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ y₁ < d), (1 : ℝ) / (d : ℝ)))
    (fun N _ n hnI hn ↦ by
      simp only [Set.mem_ofPred_eq, Finset.mem_filter] at hn ⊢
      if hlow : t - η ≤ (cappedAbundancy y₁ (k - 1) n : ℝ) then
        exact Or.inl ⟨hn.1, fun p hp ↦ hn.2.1 p (Nat.primesLE_mono hy hp), hlow⟩
      else exact Or.inr ⟨hnI, (by linarith [hn.2.2] :
          η < (cappedAbundancy y₂ (k - 1) n : ℝ) - (cappedAbundancy y₁ (k - 1) n : ℝ)).trans_le
        (cappedAbundancy_sub_cappedAbundancy_le (A := k - 1) hy (by have := hn.1; omega))⟩)
    (fun N hN ↦ card_filter_Icc_divisors_gt_div_le hy1 hη hN)

/-- Convergence of `truncKFreeAbundantDensity k y t` to `kFreeAbundantDistribution k t` as
`y → ∞` for `k ≥ 2`. -/
theorem tendsto_truncKFreeAbundantDensity {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    Filter.Tendsto (fun y : ℕ ↦ truncKFreeAbundantDensity k y t) Filter.atTop
      (nhds (kFreeAbundantDistribution k t)) := by
  have hcauchy : CauchySeq (fun y : ℕ ↦ truncKFreeAbundantDensity k y t) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨B, Y, η, hB, hη, hB_eps, hY_eps, hgap⟩ := exists_crt_cutoff hε
    obtain ⟨M₁, hM₁_1, hM₁⟩ := exists_nat_inv_mul_lt (show 0 < ε / 2 by linarith) one_pos
    obtain ⟨M₂, hM₂_1, hM₂⟩ := exists_nat_inv_mul_lt (show 0 < ε / 2 by linarith) hη
    set Y₀ := max Y (max M₁ M₂)
    have hpair : ∀ {a b : ℕ}, Y₀ ≤ a → a ≤ b →
        |truncKFreeAbundantDensity k a t - truncKFreeAbundantDensity k b t| < ε :=
      fun {a b} ha hab ↦ by
        have ha1 : 1 ≤ a := hM₁_1.trans ((le_max_left M₁ M₂).trans ((le_max_right Y _).trans ha))
        have h1 : 1 / (a : ℝ) < ε / 2 := (one_div_le_one_div_of_le (Nat.cast_pos.mpr hM₁_1)
          (Nat.cast_le.mpr ((le_max_left M₁ M₂).trans ((le_max_right Y _).trans ha)))).trans_lt
          (by simpa using hM₁)
        have h2 := truncKFreeAbundantDensity_sub_lt hk hB ((le_max_left Y _).trans ha)
          hB_eps hY_eps hgap (t - η) t (by linarith) (by linarith)
        have h3 : 1 / (η * (a : ℝ)) ≤ 1 / (η * (M₂ : ℝ)) := one_div_le_one_div_of_le
          (mul_pos hη (Nat.cast_pos.mpr hM₂_1)) (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr ((le_max_right M₁ M₂).trans ((le_max_right Y _).trans ha))) hη.le)
        rw [abs_lt]; constructor <;> linarith [truncKFreeAbundantDensity_sub_le_of_le hk ha1 hab t,
          truncKFreeAbundantDensity_le_of_le (k := k) ha1 hab t hη]
    refine ⟨Y₀, fun m hm n hn ↦ ?_⟩; rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm <;> [exact hpair hm hmn;
      · rw [abs_sub_comm]; exact hpair hn hnm]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  rwa [show kFreeAbundantDistribution k t = L from by
    rw [kFreeAbundantDistribution_def]; exact hL.limsup_eq]

/-- Nonnegativity of `kFreeAbundantDistribution`. -/
theorem kFreeAbundantDistribution_nonneg (k : ℕ) (t : ℝ) : 0 ≤ kFreeAbundantDistribution k t := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk <;> [simp; simp;
    exact ge_of_tendsto (tendsto_truncKFreeAbundantDensity hk t)
      (Filter.Eventually.of_forall fun y ↦ truncKFreeAbundantDensity_nonneg k y t)]

/-- Upper bound `kFreeAbundantDistribution k t ≤ 1`. -/
theorem kFreeAbundantDistribution_le_one (k : ℕ) (t : ℝ) : kFreeAbundantDistribution k t ≤ 1 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk <;> [simp; simp;
    exact le_of_tendsto (tendsto_truncKFreeAbundantDensity hk t)
      (Filter.Eventually.of_forall fun y ↦ truncKFreeAbundantDensity_le_one k y t)]

/-- Antitonicity of `kFreeAbundantDistribution k` on `ℝ`. -/
theorem kFreeAbundantDistribution_antitone (k : ℕ) : Antitone (kFreeAbundantDistribution k) := by
  intro t₁ t₂ ht
  rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk <;> [simp; simp;
    exact le_of_tendsto_of_tendsto (tendsto_truncKFreeAbundantDensity hk t₂)
      (tendsto_truncKFreeAbundantDensity hk t₁)
      (Filter.Eventually.of_forall fun y ↦ truncKFreeAbundantDensity_antitone k y ht)]

/-- Continuity of `kFreeAbundantDistribution k` for `k ≥ 2`. -/
theorem continuous_kFreeAbundantDistribution {k : ℕ} (hk : 2 ≤ k) :
    Continuous (kFreeAbundantDistribution k) := by
  rw [Metric.continuous_iff]; intro t ε hε
  obtain ⟨B, Y, η, hB, hη, hB_eps, hY_eps, hgap⟩ := exists_crt_cutoff hε
  refine ⟨η, hη, fun t' ht' ↦ ?_⟩; rw [Real.dist_eq] at ht' ⊢
  have hdiff : ∀ {a b : ℝ}, a < b → b - a < η →
      kFreeAbundantDistribution k a - kFreeAbundantDistribution k b < ε := fun hab hba ↦ by
    have hle := le_of_tendsto ((tendsto_truncKFreeAbundantDensity hk _).sub
      (tendsto_truncKFreeAbundantDensity hk _)) (Filter.eventually_atTop.mpr ⟨Y, fun y hy ↦
        (truncKFreeAbundantDensity_sub_lt hk hB hy hB_eps hY_eps hgap _ _ hab hba.le).le⟩)
    linarith
  rcases lt_trichotomy t t' with hlt | rfl | hgt
  · rw [abs_of_nonpos (sub_nonpos.mpr (kFreeAbundantDistribution_antitone k hlt.le)), neg_sub]
    exact hdiff hlt (by rw [abs_of_pos (sub_pos.mpr hlt)] at ht'; exact ht')
  · simpa using hε
  · rw [abs_of_nonneg (sub_nonneg.mpr (kFreeAbundantDistribution_antitone k hgt.le))]
    exact hdiff hgt (by rw [abs_of_neg (sub_neg.mpr hgt), neg_sub] at ht'; exact ht')

/-! ### 3. Davenport's Natural-Density Theorems and Quantitative Bounds -/

private lemma hasNaturalDensity_of_approx {S : Set ℕ} {d : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (S₁ S₂ : Set ℕ) (d₁ d₂ r₁ r₂ : ℝ) (B₁ B₂ : ℕ → Finset ℕ),
      HasNaturalDensity S₁ d₁ ∧ HasNaturalDensity S₂ d₂ ∧ d - ε < d₁ - r₁ ∧ d₂ + r₂ < d + ε ∧
      (∀ N, 1 ≤ N → ∀ n ∈ Finset.Icc 1 N, n ∈ S₁ → n ∈ S ∨ n ∈ B₁ N) ∧
      (∀ N, 1 ≤ N → ∀ n ∈ Finset.Icc 1 N, n ∈ S → n ∈ S₂ ∨ n ∈ B₂ N) ∧
      (∀ N, 1 ≤ N → ((B₁ N).card : ℝ) / (N : ℝ) ≤ r₁) ∧
      (∀ N, 1 ≤ N → ((B₂ N).card : ℝ) / (N : ℝ) ≤ r₂)) :
    HasNaturalDensity S d := by
  classical
  rw [hasNaturalDensity_iff, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨S₁, S₂, d₁, d₂, r₁, r₂, B₁, B₂, hS₁, hS₂, hlo, hhi, hsub₁, hsub₂, hb₁, hb₂⟩ := h ε hε
  set η := min ((d₁ - r₁) - (d - ε)) ((d + ε) - (d₂ + r₂))
  have hη : 0 < η := lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hasNaturalDensity_iff.mp hS₁) η hη
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hasNaturalDensity_iff.mp hS₂) η hη
  refine ⟨max 1 (max N₁ N₂), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left 1 _).trans hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have h1 := hN₁ N ((le_max_left N₁ N₂).trans ((le_max_right 1 _).trans hN))
  have h2 := hN₂ N ((le_max_right N₁ N₂).trans ((le_max_right 1 _).trans hN))
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
  have mk : ∀ (A B : Set ℕ) (Bad : Finset ℕ),
      (∀ n ∈ Finset.Icc 1 N, n ∈ A → n ∈ B ∨ n ∈ Bad) →
      (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) / (N : ℝ) ≤
        (((Finset.Icc 1 N).filter (· ∈ B)).card : ℝ) / (N : ℝ) + (Bad.card : ℝ) / (N : ℝ) := by
    intro A B Bad hs
    have hc : (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) ≤
        (((Finset.Icc 1 N).filter (· ∈ B)).card : ℝ) + (Bad.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card fun n hn ↦ by
        simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
        rcases hs n hn.1 hn.2 with h | h <;> [exact Or.inl ⟨hn.1, h⟩; exact Or.inr h]).trans
        (Finset.card_union_le _ _)
    exact (div_le_div_of_nonneg_right hc hN0.le).trans_eq (add_div _ _ _)
  have hd₁ := mk S₁ S (B₁ N) (hsub₁ N hN1)
  have hd₂ := mk S S₂ (B₂ N) (hsub₂ N hN1)
  constructor <;> linarith [hb₁ N hN1, hb₂ N hN1, min_le_left ((d₁ - r₁) - (d - ε))
    ((d + ε) - (d₂ + r₂)), min_le_right ((d₁ - r₁) - (d - ε)) ((d + ε) - (d₂ + r₂))]

private lemma hasNaturalDensity_set_gt_of_continuous_ge {P : ℕ → Prop} {D : ℝ → ℝ}
    (hcont : Continuous D)
    (hge : ∀ s : ℝ, HasNaturalDensity {n : ℕ | P n ∧ s ≤ (n.abundancyIndex : ℝ)} (D s))
    (t : ℝ) : HasNaturalDensity {n : ℕ | P n ∧ t < (n.abundancyIndex : ℝ)} (D t) := by
  refine hasNaturalDensity_of_approx fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hc⟩ := Metric.continuous_iff.mp hcont t ε hε
  have hDs : D t - ε < D (t + δ / 2) := by
    have hd := hc (t + δ / 2) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity : 0 < δ / 2)]; linarith)
    rw [Real.dist_eq, abs_lt] at hd; linarith
  refine ⟨{n : ℕ | P n ∧ t + δ / 2 ≤ (n.abundancyIndex : ℝ)},
    {n : ℕ | P n ∧ t ≤ (n.abundancyIndex : ℝ)}, D (t + δ / 2), D t, 0, 0,
    fun _ ↦ ∅, fun _ ↦ ∅, hge (t + δ / 2), hge t, by linarith, by linarith,
    fun _ _ _ _ hn ↦ Or.inl ⟨hn.1, (by linarith : t < t + δ / 2).trans_le hn.2⟩,
    fun _ _ _ _ hn ↦ Or.inl ⟨hn.1, hn.2.le⟩, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

private lemma hasNaturalDensity_set_eq_of_continuous_ge {P : ℕ → Prop} {D : ℝ → ℝ}
    (hcont : Continuous D)
    (hge : ∀ s : ℝ, HasNaturalDensity {n : ℕ | P n ∧ s ≤ (n.abundancyIndex : ℝ)} (D s))
    (t : ℝ) : HasNaturalDensity {n : ℕ | P n ∧ (n.abundancyIndex : ℝ) = t} 0 := by
  have heq : {n : ℕ | P n ∧ (n.abundancyIndex : ℝ) = t} =
      {n : ℕ | P n ∧ t ≤ (n.abundancyIndex : ℝ)} \
        {n : ℕ | P n ∧ t < (n.abundancyIndex : ℝ)} := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; constructor
    · rintro ⟨hP, rfl⟩; exact ⟨⟨hP, le_rfl⟩, fun h ↦ h.2.ne rfl⟩
    · rintro ⟨⟨hP, hle⟩, hnot⟩; exact ⟨hP, le_antisymm (not_lt.mp fun hgt ↦ hnot ⟨hP, hgt⟩) hle⟩
  rw [heq, show (0 : ℝ) = D t - D t by ring]
  exact hasNaturalDensity_sdiff_of_subset (fun _ h ↦ ⟨h.1, h.2.le⟩)
    (hasNaturalDensity_set_gt_of_continuous_ge hcont hge t) (hge t)

/-- Davenport's theorem (1933): for every `t : ℝ`, `{n ≥ 1 | t ≤ I(n)}` has natural asymptotic
density `abundantDistribution t`. -/
theorem hasNaturalDensity_abundancyIndex_ge (t : ℝ) :
    HasNaturalDensity {n : ℕ | 1 ≤ n ∧ t ≤ (n.abundancyIndex : ℝ)} (abundantDistribution t) := by
  refine hasNaturalDensity_of_approx fun ε hε ↦ ?_
  obtain ⟨y₀, hy₀⟩ := exists_lt_of_lt_ciSup
    (show abundantDistribution t - ε < abundantDistribution t by linarith)
  obtain ⟨A₀, hA₀⟩ := exists_lt_of_lt_ciSup hy₀
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp continuous_abundantDistribution t (ε / 2)
    (by linarith)
  have hη : 0 < δ / 2 := by positivity
  have hD_diff : abundantDistribution (t - δ / 2) - abundantDistribution t < ε / 2 := by
    have hd := hcont (t - δ / 2) (by
      rw [Real.dist_eq, show (t - δ / 2) - t = -(δ / 2) by ring, abs_neg, abs_of_pos hη]; linarith)
    exact (abs_lt.mp (Real.dist_eq _ _ ▸ hd)).2
  obtain ⟨L, hL1, htail⟩ := exists_nat_inv_mul_lt (show 0 < ε / 2 by linarith) hη
  have hmin : min L (2 ^ L) = L := min_eq_left (Nat.lt_pow_self (by decide : 1 < 2)).le
  refine ⟨{n : ℕ | 1 ≤ n ∧ t ≤ (cappedAbundancy y₀ A₀ n : ℝ)},
    {n : ℕ | 1 ≤ n ∧ t - δ / 2 ≤ (cappedAbundancy L L n : ℝ)},
    truncAbundantDensity y₀ A₀ t, truncAbundantDensity L L (t - δ / 2), 0,
    1 / ((δ / 2) * (L : ℝ)), fun _ ↦ ∅, fun N ↦ (Finset.Icc 1 N).filter
      (fun n ↦ δ / 2 < (n.abundancyIndex : ℝ) - (cappedAbundancy L L n : ℝ)),
    hasNaturalDensity_truncAbundant y₀ A₀ t, hasNaturalDensity_truncAbundant L L (t - δ / 2),
    by linarith, by linarith [truncAbundantDensity_le_abundantDistribution L L (t - δ / 2)],
    fun _ _ n _ hn ↦ Or.inl ⟨hn.1, hn.2.trans (Rat.cast_le.mpr
      (cappedAbundancy_le_abundancyIndex y₀ A₀ n (by have := hn.1; omega)))⟩,
    fun N _ n hnI hn ↦ if hlow : t - δ / 2 ≤ (cappedAbundancy L L n : ℝ) then
      Or.inl ⟨hn.1, hlow⟩ else Or.inr (Finset.mem_filter.mpr ⟨hnI, by linarith [hn.2]⟩),
    fun _ _ ↦ by simp, fun N hN ↦ ?_⟩
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hBad := (card_filter_Icc_gt_le_sum_div (fun n hn ↦ sub_nonneg.mpr (Rat.cast_le.mpr
    (cappedAbundancy_le_abundancyIndex L L n (by have := (Finset.mem_Icc.mp hn).1; omega))))
    hη).trans (div_le_div_of_nonneg_right
      ((sum_Icc_abundancyIndex_sub_cappedAbundancy_le hL1 N).trans_eq (by rw [hmin])) hη.le)
  exact (div_le_div_of_nonneg_right hBad hN0.le).trans_eq (by field_simp [hN0.ne', hη.ne'])

/-- Natural asymptotic density for `{n ≥ 1 | t < I(n)}` equals `abundantDistribution t`. -/
theorem hasNaturalDensity_abundancyIndex_gt (t : ℝ) :
    HasNaturalDensity {n : ℕ | 1 ≤ n ∧ t < (n.abundancyIndex : ℝ)} (abundantDistribution t) :=
  hasNaturalDensity_set_gt_of_continuous_ge continuous_abundantDistribution
    hasNaturalDensity_abundancyIndex_ge t

/-- Every level set `{n ≥ 1 | I(n) = t}` has natural asymptotic density `0`. -/
theorem hasNaturalDensity_abundancyIndex_eq (t : ℝ) :
    HasNaturalDensity {n : ℕ | 1 ≤ n ∧ (n.abundancyIndex : ℝ) = t} 0 :=
  hasNaturalDensity_set_eq_of_continuous_ge continuous_abundantDistribution
    hasNaturalDensity_abundancyIndex_ge t

/-- Existence of the natural asymptotic density of non-deficient integers `{n ≥ 1 | 2 ≤ I(n)}`. -/
theorem hasNaturalDensity_abundant :
    HasNaturalDensity {n : ℕ | 1 ≤ n ∧ 2 ≤ (n.abundancyIndex : ℝ)} (abundantDistribution 2) :=
  hasNaturalDensity_abundancyIndex_ge 2

/-- Existence of the natural asymptotic density of abundant integers `{n : ℕ | n.Abundant}`. -/
theorem hasNaturalDensity_nat_abundant :
    HasNaturalDensity {n : ℕ | n.Abundant} (abundantDistribution 2) := by
  rw [show {n : ℕ | n.Abundant} = {n : ℕ | 1 ≤ n ∧ (2 : ℝ) < (n.abundancyIndex : ℝ)} from by
    ext n; simp only [Set.mem_ofPred_eq, Nat.abundant_iff_two_lt_abundancyIndex]
    exact ⟨fun h ↦ ⟨Nat.pos_of_two_le_abundancyIndex h.le, by exact_mod_cast h⟩,
      fun ⟨_, h⟩ ↦ by exact_mod_cast h⟩]
  exact hasNaturalDensity_abundancyIndex_gt 2

/-- The set of perfect numbers `{n ≥ 1 | I(n) = 2}` has natural asymptotic density `0`. -/
theorem hasNaturalDensity_perfect_zero :
    HasNaturalDensity {n : ℕ | 1 ≤ n ∧ (n.abundancyIndex : ℝ) = 2} 0 :=
  hasNaturalDensity_abundancyIndex_eq 2

/-- The set `{n : ℕ | n.Perfect}` has natural asymptotic density `0`. -/
theorem hasNaturalDensity_perfect : HasNaturalDensity {n : ℕ | n.Perfect} 0 := by
  rw [show {n : ℕ | n.Perfect} = {n : ℕ | 1 ≤ n ∧ (n.abundancyIndex : ℝ) = 2} from by
    ext n; simp only [Set.mem_ofPred_eq, Nat.perfect_iff_abundancyIndex_eq_two]
    exact ⟨fun h ↦ ⟨Nat.pos_of_two_le_abundancyIndex h.ge, by exact_mod_cast h⟩,
      fun ⟨_, h⟩ ↦ by exact_mod_cast h⟩]
  exact hasNaturalDensity_perfect_zero

/-- Davenport's theorem for `k`-free integers (`k ≥ 2`): for every `t : ℝ`,
`{n ≥ 1 | IsKFree k n ∧ t ≤ I(n)}` has natural density `kFreeAbundantDistribution k t`. -/
theorem hasNaturalDensity_kFree_abundancyIndex_ge {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    HasNaturalDensity
      {n : ℕ | 1 ≤ n ∧ (∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) ∧ t ≤ (n.abundancyIndex : ℝ)}
      (kFreeAbundantDistribution k t) := by
  refine hasNaturalDensity_of_approx fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp (continuous_kFreeAbundantDistribution hk) t
    (ε / 3) (by linarith)
  have hη : 0 < δ / 2 := by positivity
  have hDk_diff : kFreeAbundantDistribution k (t - δ / 2) -
      kFreeAbundantDistribution k t < ε / 3 := (abs_lt.mp (Real.dist_eq _ _ ▸ hcont (t - δ / 2) (by
    rw [Real.dist_eq, show (t - δ / 2) - t =
      -(δ / 2) by ring, abs_neg, abs_of_pos hη]; linarith))).2
  obtain ⟨M₁, hM₁_1, hM₁⟩ := exists_nat_inv_mul_lt (show 0 < ε / 2 by linarith) one_pos
  obtain ⟨M₂, hM₂_1, hM₂⟩ := exists_nat_inv_mul_lt (show 0 < ε / 3 by linarith) hη
  obtain ⟨Y₁, hY₁⟩ := Metric.tendsto_atTop.mp (tendsto_truncKFreeAbundantDensity hk t)
    (ε / 2) (by linarith)
  obtain ⟨Y₂, hY₂⟩ := Metric.tendsto_atTop.mp (tendsto_truncKFreeAbundantDensity hk (t - δ / 2))
    (ε / 3) (by linarith)
  set y := max (max M₁ M₂) (max Y₁ Y₂)
  have hy1 : 1 ≤ y := hM₁_1.trans (le_trans (le_max_left _ _) (le_max_left _ _))
  have hinv_y : 1 / (y : ℝ) < ε / 2 := (one_div_le_one_div_of_le (Nat.cast_pos.mpr hM₁_1)
    (Nat.cast_le.mpr ((le_max_left M₁ M₂).trans (le_max_left _ _)))).trans_lt (by simpa using hM₁)
  have htail_lt : 1 / ((δ / 2) * (y : ℝ)) < ε / 3 := (one_div_le_one_div_of_le
    (mul_pos hη (Nat.cast_pos.mpr hM₂_1)) (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((le_max_right M₁ M₂).trans (le_max_left _ _))) hη.le)).trans_lt hM₂
  have hy_t := abs_lt.mp (Real.dist_eq _ _ ▸ hY₁ y ((le_max_left Y₁ Y₂).trans (le_max_right _ _)))
  have hy_th := abs_lt.mp (Real.dist_eq _ _ ▸ hY₂ y ((le_max_right Y₁ Y₂).trans (le_max_right _ _)))
  refine ⟨{n : ℕ | 1 ≤ n ∧ (∀ p ∈ Nat.primesLE y, ¬ p ^ k ∣ n) ∧
      t ≤ (cappedAbundancy y (k - 1) n : ℝ)},
    {n : ℕ | 1 ≤ n ∧ (∀ p ∈ Nat.primesLE y, ¬ p ^ k ∣ n) ∧
      t - δ / 2 ≤ (cappedAbundancy y (k - 1) n : ℝ)},
    truncKFreeAbundantDensity k y t, truncKFreeAbundantDensity k y (t - δ / 2),
    1 / (y : ℝ), 1 / ((δ / 2) * (y : ℝ)),
    fun N ↦ (Finset.Icc 1 N).filter (fun n ↦ ∃ p ∈ Finset.Ioc y N, p.Prime ∧ p ^ k ∣ n),
    fun N ↦ (Finset.Icc 1 N).filter
      (fun (n : ℕ) ↦ δ / 2 < ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ y < d), (1 : ℝ) / (d : ℝ)),
    hasNaturalDensity_truncKFreeAbundant k y t,
    hasNaturalDensity_truncKFreeAbundant k y (t - δ / 2),
    by linarith, by linarith, ?_, ?_,
    fun _ hN ↦ card_filter_Icc_prime_pow_tail_div_le hk hy1 hN,
    fun _ hN ↦ card_filter_Icc_divisors_gt_div_le hy1 hη hN⟩
  · intro N _ n hnI hn
    by_cases hbad : ∃ p ∈ Finset.Ioc y N, p.Prime ∧ p ^ k ∣ n
    · exact Or.inr (Finset.mem_filter.mpr ⟨hnI, hbad⟩)
    · refine Or.inl ⟨hn.1, fun p hp ↦ ?_, hn.2.2.trans (Rat.cast_le.mpr
        (cappedAbundancy_le_abundancyIndex y (k - 1) n (by have := hn.1; omega)))⟩
      by_cases hpy : p ≤ y
      · exact hn.2.1 p (Nat.mem_primesLE.mpr ⟨hpy, hp⟩)
      · exact fun hdvd ↦ hbad ⟨p, Finset.mem_Ioc.mpr ⟨not_le.mp hpy, (Nat.le_self_pow
          (by omega : k ≠ 0) p).trans ((Nat.le_of_dvd hn.1 hdvd).trans (Finset.mem_Icc.mp hnI).2)⟩,
          hp, hdvd⟩
  · intro N _ n hnI hn
    by_cases hlow : t - δ / 2 ≤ (cappedAbundancy y (k - 1) n : ℝ)
    · exact Or.inl ⟨hn.1, fun p hp ↦ hn.2.1 p (Nat.prime_of_mem_primesLE hp), hlow⟩
    · exact Or.inr (Finset.mem_filter.mpr ⟨hnI, (by linarith [hn.2.2] :
          δ / 2 < (n.abundancyIndex : ℝ) - (cappedAbundancy y (k - 1) n : ℝ)).trans_le
        (abundancyIndex_sub_cappedAbundancy_kFree_le (by omega)
          (by have := (Finset.mem_Icc.mp hnI).1; omega) hn.2.1)⟩)

private lemma kFree_ge_assoc {k : ℕ} (hk : 2 ≤ k) (s : ℝ) :
    HasNaturalDensity
      {n : ℕ | (1 ≤ n ∧ ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) ∧ s ≤ (n.abundancyIndex : ℝ)}
      (kFreeAbundantDistribution k s) := by
  rw [show {n : ℕ | (1 ≤ n ∧ ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) ∧ s ≤ (n.abundancyIndex : ℝ)} =
      {n : ℕ | 1 ≤ n ∧ (∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) ∧ s ≤ (n.abundancyIndex : ℝ)} from by
        ext n; simp only [Set.mem_ofPred_eq, and_assoc]]
  exact hasNaturalDensity_kFree_abundancyIndex_ge hk s

/-- Natural asymptotic density for `{n ≥ 1 | IsKFree k n ∧ t < I(n)}` (`k ≥ 2`). -/
theorem hasNaturalDensity_kFree_abundancyIndex_gt {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    HasNaturalDensity
      {n : ℕ | 1 ≤ n ∧ (∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) ∧ t < (n.abundancyIndex : ℝ)}
      (kFreeAbundantDistribution k t) := by
  rw [show {n : ℕ | 1 ≤ n ∧ (∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) ∧ t < (n.abundancyIndex : ℝ)} =
      {n : ℕ | (1 ≤ n ∧ ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) ∧ t < (n.abundancyIndex : ℝ)} from by
        ext n; simp only [Set.mem_ofPred_eq, and_assoc]]
  exact hasNaturalDensity_set_gt_of_continuous_ge (continuous_kFreeAbundantDistribution hk)
    (kFree_ge_assoc hk) t

/-- Natural density of `k`-free integers with `I(n) = t` vanishes (`k ≥ 2`). -/
theorem hasNaturalDensity_kFree_abundancyIndex_eq {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    HasNaturalDensity
      {n : ℕ | 1 ≤ n ∧ (∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) ∧ (n.abundancyIndex : ℝ) = t} 0 := by
  rw [show {n : ℕ | 1 ≤ n ∧ (∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) ∧ (n.abundancyIndex : ℝ) = t} =
      {n : ℕ | (1 ≤ n ∧ ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) ∧ (n.abundancyIndex : ℝ) = t} from by
        ext n; simp only [Set.mem_ofPred_eq, and_assoc]]
  exact hasNaturalDensity_set_eq_of_continuous_ge (continuous_kFreeAbundantDistribution hk)
    (kFree_ge_assoc hk) t

/-- Existence of the natural asymptotic density of `k`-free non-deficient integers (`k ≥ 2`). -/
theorem hasNaturalDensity_kFreeAbundant {k : ℕ} (hk : 2 ≤ k) :
    HasNaturalDensity
      {n : ℕ | 1 ≤ n ∧ (∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) ∧ 2 ≤ (n.abundancyIndex : ℝ)}
      (kFreeAbundantDistribution k 2) :=
  hasNaturalDensity_kFree_abundancyIndex_ge hk 2

/-- Existence of the natural asymptotic density of `k`-free abundant integers (`k ≥ 2`). -/
theorem hasNaturalDensity_kFree_nat_abundant {k : ℕ} (hk : 2 ≤ k) :
    HasNaturalDensity {n : ℕ | (∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) ∧ n.Abundant}
      (kFreeAbundantDistribution k 2) := by
  rw [show {n : ℕ | (∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) ∧ n.Abundant} =
      {n : ℕ | 1 ≤ n ∧ (∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) ∧ (2 : ℝ) < (n.abundancyIndex : ℝ)} from by
    ext n; simp only [Set.mem_ofPred_eq, Nat.abundant_iff_two_lt_abundancyIndex]
    exact ⟨fun ⟨hkf, h⟩ ↦ ⟨Nat.pos_of_two_le_abundancyIndex h.le, hkf, by exact_mod_cast h⟩,
      fun ⟨_, hkf, h⟩ ↦ ⟨hkf, by exact_mod_cast h⟩⟩]
  exact hasNaturalDensity_kFree_abundancyIndex_gt hk 2

private lemma hasNaturalDensity_dvd {m : ℕ} (hm : 1 ≤ m) :
    HasNaturalDensity {n : ℕ | 1 ≤ n ∧ m ∣ n} (1 / (m : ℝ)) := by
  classical
  set S : Set ℕ := {n : ℕ | 1 ≤ n ∧ m ∣ n}
  have h := hasNaturalDensity_periodic (S := S) hm fun a b ha hb hmod ↦ by
    change (1 ≤ a ∧ m ∣ a) ↔ (1 ≤ b ∧ m ∣ b)
    simp only [ha, hb, true_and, Nat.dvd_iff_mod_eq_zero, hmod]
  have hc : ((Finset.Icc 1 m).filter (· ∈ S)).card = 1 := by
    rw [show (Finset.Icc 1 m).filter (· ∈ S) = {m} from by
      ext n; simp only [S, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq,
        Finset.mem_singleton]
      exact ⟨fun ⟨⟨_, hnm⟩, hn1, hd⟩ ↦ le_antisymm hnm (Nat.le_of_dvd hn1 hd),
        by rintro rfl; exact ⟨⟨hm, le_rfl⟩, hm, dvd_rfl⟩⟩, Finset.card_singleton]
  rw [hc, Nat.cast_one] at h; exact h

/-- Concrete lower bound `1 / 12 ≤ abundantDistribution 2` via positive multiples of `12`. -/
theorem one_div_twelve_le_abundantDistribution_two : (1 : ℝ) / 12 ≤ abundantDistribution 2 := by
  have h12 : (2 : ℚ) ≤ (12 : ℕ).abundancyIndex := by
    rw [Nat.abundancyIndex_eq_sigma_one_div]
    norm_num [show ArithmeticFunction.sigma 1 12 = 28 by decide]
  have hsub : {n : ℕ | 1 ≤ n ∧ 12 ∣ n} ⊆ {n : ℕ | 1 ≤ n ∧ 2 ≤ (n.abundancyIndex : ℝ)} :=
    fun _ hn ↦ ⟨hn.1, by exact_mod_cast (h12.trans
      (Nat.abundancyIndex_le_of_dvd (by have := hn.1; omega) hn.2) : (2 : ℚ) ≤ _)⟩
  exact (hasNaturalDensity_mono hsub (hasNaturalDensity_dvd (by decide : 1 ≤ 12))
    hasNaturalDensity_abundant).trans_eq' (by norm_num)

/-- Concrete upper bound `abundantDistribution 2 ≤ π² / 6 - 1` via Markov on `I(n) - 1`. -/
theorem abundantDistribution_two_le_piSqOverSix_sub_one :
    abundantDistribution 2 ≤ Real.pi ^ 2 / 6 - 1 := by
  classical
  have hlim_err : Filter.Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ) + 4) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    simpa [add_div] using ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Filter.Tendsto (fun N : ℕ ↦ (4 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0))
  refine le_of_tendsto_of_tendsto (hasNaturalDensity_iff.mp hasNaturalDensity_abundant)
    (by simpa using tendsto_const_nhds.add hlim_err) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let E := (Finset.Icc 1 N).filter (· ∈ {n : ℕ | 1 ≤ n ∧ 2 ≤ (n.abundancyIndex : ℝ)})
  have hcard_le : (E.card : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, ((n.abundancyIndex : ℝ) - 1) := by
    have h1 : (E.card : ℝ) ≤ ∑ n ∈ E, ((n.abundancyIndex : ℝ) - 1) := by
      rw [← mul_one (E.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun n hn ↦ by
        have := (Finset.mem_filter.mp hn).2; simp only [Set.mem_ofPred_eq] at this; linarith
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ ↦ by
      have h1n : (1 : ℝ) ≤ (n.abundancyIndex : ℝ) := by exact_mod_cast (by
        simpa [Nat.abundancyIndex_one] using Nat.abundancyIndex_le_of_dvd
          (by have := (Finset.mem_Icc.mp hn).1; omega) (one_dvd n) : 1 ≤ n.abundancyIndex)
      linarith)
  have herr := summatoryAbundancy_piSqOverSix_error hN1; rw [Nat.floor_natCast, abs_le] at herr
  have hsum_le : ∑ n ∈ Finset.Icc 1 N, ((n.abundancyIndex : ℝ) - 1) ≤
      (Real.pi ^ 2 / 6 - 1) * (N : ℝ) + (Real.log (N : ℝ) + 4) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_one]; linarith [herr.2]
  exact (div_le_div_of_nonneg_right (hcard_le.trans hsum_le) hN0.le).trans_eq
    (by rw [add_div, mul_div_cancel_right₀ _ hN0.ne'])

/-- Strict positivity `0 < abundantDistribution 2`. -/
theorem abundantDistribution_two_pos : 0 < abundantDistribution 2 :=
  lt_of_lt_of_le (by norm_num) one_div_twelve_le_abundantDistribution_two

/-- Strict upper bound `abundantDistribution 2 < 1`. -/
theorem abundantDistribution_two_lt_one : abundantDistribution 2 < 1 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2; have hpi0 := Real.pi_pos
  have hsq : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith
  linarith [abundantDistribution_two_le_piSqOverSix_sub_one,
    show (3.15 : ℝ) ^ 2 / 6 - 1 < 1 by norm_num]

/-- Concrete positive lower bound `1 / 300 ≤ kFreeAbundantDistribution k 2` for `k ≥ 2`. -/
theorem one_div_threeHundred_le_kFreeAbundantDistribution_two {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) / 300 ≤ kFreeAbundantDistribution k 2 := by
  classical
  set S₃₀ : Set ℕ := {n : ℕ | 1 ≤ n ∧ 30 ∣ n ∧ ¬ 4 ∣ n ∧ ¬ 9 ∣ n ∧ ¬ 25 ∣ n}
  have hS₃₀_dens := hasNaturalDensity_periodic (S := S₃₀) (by decide : 1 ≤ 900)
    fun a b ha hb hm ↦ by
      have hmd : ∀ m : ℕ, m ∣ 900 → (m ∣ a ↔ m ∣ b) := fun m h ↦ by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd a h,
          ← Nat.mod_mod_of_dvd b h, hm]
      change (1 ≤ a ∧ 30 ∣ a ∧ ¬ 4 ∣ a ∧ ¬ 9 ∣ a ∧ ¬ 25 ∣ a) ↔
        (1 ≤ b ∧ 30 ∣ b ∧ ¬ 4 ∣ b ∧ ¬ 9 ∣ b ∧ ¬ 25 ∣ b)
      simp only [ha, hb, true_and, hmd 30 (by decide), hmd 4 (by decide),
        hmd 9 (by decide), hmd 25 (by decide)]
  have hcard : ((Finset.Icc 1 900).filter (· ∈ S₃₀)).card = 8 := by
    let T := (Finset.Icc 1 30).filter (fun m ↦ ¬ 2 ∣ m ∧ ¬ 3 ∣ m ∧ ¬ 5 ∣ m)
    have hbij : ((Finset.Icc 1 900).filter (· ∈ S₃₀)) = T.image (30 * ·) := by
      ext n; simp only [S₃₀, T, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
        Set.mem_ofPred_eq]; constructor
      · rintro ⟨⟨_, hn9⟩, _, ⟨m, rfl⟩, h4, h9, h25⟩
        exact ⟨m, ⟨⟨by omega, by omega⟩, fun ⟨t, _⟩ ↦ h4 ⟨15 * t, by linarith⟩,
          fun ⟨t, _⟩ ↦ h9 ⟨10 * t, by linarith⟩, fun ⟨t, _⟩ ↦ h25 ⟨6 * t, by linarith⟩⟩, rfl⟩
      · rintro ⟨m, ⟨⟨_, _⟩, h2, h3, h5⟩, rfl⟩
        refine ⟨⟨by omega, by omega⟩, by omega, ⟨m, rfl⟩,
          fun ⟨t, _⟩ ↦ h2 ((Nat.Prime.dvd_mul Nat.prime_two).mp ⟨t, show 15 * m = 2 * t by omega⟩
            |>.resolve_left (by decide)),
          fun ⟨t, _⟩ ↦ h3 ((Nat.Prime.dvd_mul Nat.prime_three).mp
            ⟨t, show 10 * m = 3 * t by omega⟩ |>.resolve_left (by decide)),
          fun ⟨t, _⟩ ↦ h5 ((Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp
            ⟨t, show 6 * m = 5 * t by omega⟩ |>.resolve_left (by decide))⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ mul_left_cancel₀ (by decide) h),
      show T.card = 8 by decide]
  rw [hcard] at hS₃₀_dens
  have h30_ab : (2 : ℚ) ≤ (30 : ℕ).abundancyIndex := by
    rw [Nat.abundancyIndex_eq_sigma_one_div]
    norm_num [show ArithmeticFunction.sigma 1 30 = 72 by decide]
  let Bad₇ : ℕ → Finset ℕ := fun N ↦
    (Finset.Icc 1 N).filter (fun n ↦ 30 ∣ n ∧ ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ^ 2 ∣ n)
  have hle := density_le_add_of_subset ((1 : ℝ) / 180) hS₃₀_dens
    (hasNaturalDensity_kFree_abundancyIndex_ge hk 2) Bad₇ (fun N _ n hnI hn ↦ by
    change 1 ≤ n ∧ 30 ∣ n ∧ ¬ 4 ∣ n ∧ ¬ 9 ∣ n ∧ ¬ 25 ∣ n at hn
    by_cases hbad : ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ^ 2 ∣ n
    · exact Or.inr (Finset.mem_filter.mpr ⟨hnI, hn.2.1, hbad⟩)
    · refine Or.inl ⟨hn.1, fun p hp hpk ↦ ?_, by exact_mod_cast (h30_ab.trans
          (Nat.abundancyIndex_le_of_dvd (by omega) hn.2.1) : (2 : ℚ) ≤ n.abundancyIndex)⟩
      have hp2 : p ^ 2 ∣ n := (Nat.pow_dvd_pow p hk).trans hpk
      by_cases hp7 : 7 ≤ p
      · exact hbad ⟨p, hp, hp7, hp2⟩
      · have hnot : p ≠ 4 ∧ p ≠ 6 := ⟨by rintro rfl; exact absurd hp (by decide),
          by rintro rfl; exact absurd hp (by decide)⟩
        rcases (by have := hp.two_le; omega : p = 2 ∨ p = 3 ∨ p = 5) with rfl | rfl | rfl <;>
          first | exact hn.2.2.1 (by simpa using hp2) | exact hn.2.2.2.1 (by simpa using hp2) |
            exact hn.2.2.2.2 (by simpa using hp2))
    (fun N hN ↦ (card_biUnion_Ioc_mul_sq_div_le (by decide : 1 ≤ 30) (by decide : 1 ≤ 6) hN
      fun n hn ↦ by
        dsimp only [Bad₇] at hn; obtain ⟨hnI, h30, p, hp, hp7, hp2⟩ := Finset.mem_filter.mp hn
        have hnot_dvd : ¬ p ∣ 30 := fun hd ↦ by
          have := Nat.le_of_dvd (by decide) hd; interval_cases p <;> contradiction
        have hcop : Nat.Coprime 30 (p ^ 2) := (hp.coprime_iff_not_dvd.mpr hnot_dvd).symm.pow_right 2
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Ioc.mpr ⟨by omega,
          (Nat.le_self_pow (by decide : 2 ≠ 0) p).trans ((Nat.le_of_dvd
            (Finset.mem_Icc.mp hnI).1 hp2).trans (Finset.mem_Icc.mp hnI).2)⟩,
          Finset.mem_filter.mpr ⟨hnI, hcop.mul_dvd_of_dvd_of_dvd h30 hp2⟩⟩).trans_eq (by norm_num))
  linarith

/-- Upper bound `kFreeAbundantDistribution k t ≤ 1 / Re ζ(k)` for `k ≥ 2` and all `t : ℝ`. -/
theorem kFreeAbundantDistribution_le_inv_zeta {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    kFreeAbundantDistribution k t ≤ 1 / (riemannZeta (k : ℂ)).re := by
  have hsub : {n : ℕ | 1 ≤ n ∧ (∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) ∧ t ≤ (n.abundancyIndex : ℝ)} ⊆
      {n : ℕ | Nat.IsKFree k n} := fun _ hn ↦ Nat.isKFree_iff.mpr hn.2.1
  exact hasNaturalDensity_mono hsub (hasNaturalDensity_kFree_abundancyIndex_ge hk t)
    (hasAsymptoticDensity_kFree hk)

/-- Strict positivity `0 < kFreeAbundantDistribution k 2` for `k ≥ 2`. -/
theorem kFreeAbundantDistribution_two_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < kFreeAbundantDistribution k 2 :=
  lt_of_lt_of_le (by norm_num) (one_div_threeHundred_le_kFreeAbundantDistribution_two hk)

/-- Strict upper bound `kFreeAbundantDistribution k 2 < 1` for `k ≥ 2`. -/
theorem kFreeAbundantDistribution_two_lt_one {k : ℕ} (hk : 2 ≤ k) :
    kFreeAbundantDistribution k 2 < 1 := by
  have hsub : {n : ℕ | 1 ≤ n ∧ (∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) ∧ 2 ≤ (n.abundancyIndex : ℝ)} ⊆
      {n : ℕ | 1 ≤ n ∧ 2 ^ k ∣ n}ᶜ := fun _ hn hmem ↦ hn.2.1 2 Nat.prime_two hmem.2
  have hle : kFreeAbundantDistribution k 2 ≤ 1 - 1 / ((2 ^ k : ℕ) : ℝ) :=
    hasNaturalDensity_mono hsub (hasNaturalDensity_kFreeAbundant hk)
      (hasNaturalDensity_compl (hasNaturalDensity_dvd (Nat.one_le_pow k 2 (by decide))))
  have hpos : (0 : ℝ) < 1 / ((2 ^ k : ℕ) : ℝ) := by positivity
  linarith

end PaperLib.NumberTheory.HyperbolaSatakeProth
