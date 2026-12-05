module

public import PaperLib.NumberTheory.Prime.Goldbach.Basic
public import PaperLib.NumberTheory.Prime.GoldbachTwin
public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
public import PaperLib.NumberTheory.Sieve.SelbergMultiplicative

import PaperLib.NumberTheory.Sieve.LinearFormSieve
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.NormNum.Prime

/-!
# Optimal Diagonalized Selberg Sieve, Sharp Brun--Titchmarsh, and Two-Form Upper Bounds

Diagonalized Selberg $\Lambda^2$ quadratic form and optimal weights on `BoundingSieve`, interval
Selberg $\Lambda^2$ upper bounds with $\tau_3$-weighted remainder, the sharp $(2 + \varepsilon)$
Brun--Titchmarsh inequality in intervals $(x, x + y]$, and singular-series upper bounds for
$h$-shift prime pairs, twin primes, and binary Goldbach representations.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry` and zero megatheorem axioms.
-/

public section

namespace BoundingSieve

open scoped ArithmeticFunction.Moebius
open Finset (Icc mem_filter filter_subset sum_congr mul_sum sum_comm sum_ite_eq' sum_subset
  sum_eq_zero sum_le_sum_of_subset_of_nonneg prod_singleton sum_insert sum_singleton)

/-- Diagonalized Selberg quadratic form
$Q_s(w) := \sum_{l \mid P} h(l)^{-1} \bigl(\sum_{d \mid P,\, l \mid d} \nu(d)\,w(d)\bigr)^2$. -/
noncomputable def selbergQuadForm (s : BoundingSieve) (w : ℕ → ℝ) : ℝ :=
  s.prodPrimes.divisors.selbergQuadForm (fun l ↦ (s.selbergTerms l)⁻¹)
    (fun l ↦ ∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0)

/-- Definitional unfolding of `BoundingSieve.selbergQuadForm`. -/
theorem selbergQuadForm_def (s : BoundingSieve) (w : ℕ → ℝ) :
    s.selbergQuadForm w = s.prodPrimes.divisors.selbergQuadForm (fun l ↦ (s.selbergTerms l)⁻¹)
      (fun l ↦ ∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0) := by rfl

/-- At the zero weight function, `BoundingSieve.selbergQuadForm` vanishes. -/
@[simp, grind =] lemma selbergQuadForm_zero (s : BoundingSieve) : s.selbergQuadForm 0 = 0 := by
  simp [selbergQuadForm_def, Finset.selbergQuadForm_def]

/-- Nonnegativity of `BoundingSieve.selbergQuadForm` for every weight sequence $w$. -/
lemma selbergQuadForm_nonneg (s : BoundingSieve) (w : ℕ → ℝ) : 0 ≤ s.selbergQuadForm w :=
  Finset.selbergQuadForm_nonneg _ _ fun _ hl ↦
    inv_nonneg.mpr (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).le

/-- Identification of `BoundingSieve.selbergQuadForm` with `s.mainSum (lambdaSquared w)`. -/
theorem selbergQuadForm_eq_mainSum_lambdaSquared (s : BoundingSieve) (w : ℕ → ℝ) :
    s.selbergQuadForm w = s.mainSum (lambdaSquared w) := by
  rw [selbergQuadForm_def, Finset.selbergQuadForm_def, s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]

/-- Variational Selberg lower bound: for $z > 1$, every weight $w$ supported on
$\{d \mid P : d < z\}$ with $w(1) = 1$ satisfies $1 / V(z) \le Q_s(w)$. -/
theorem inv_selbergStrictSum_le_selbergQuadForm (s : BoundingSieve) {z : ℝ} (_hz : 1 < z)
    {w : ℕ → ℝ} (hw1 : w 1 = 1) (hsupp : ∀ d : ℕ, d ∣ s.prodPrimes → z ≤ (d : ℝ) → w d = 0) :
    1 / s.selbergStrictSum z ≤ s.selbergQuadForm w := by
  let D := s.prodPrimes.divisors.filter fun l : ℕ ↦ (l : ℝ) < z
  let y (l : ℕ) := ∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0
  let g (l : ℕ) := (s.selbergTerms l)⁻¹; let y' (l : ℕ) := (μ l : ℝ) * y l
  have hy_sum : ∑ l ∈ D, y' l = 1 := by
    rw [sum_subset (filter_subset _ _) fun l hl hnl ↦ by
      have hnl' : z ≤ (l : ℝ) := not_lt.mp fun hlt ↦ hnl (mem_filter.mpr ⟨hl, hlt⟩)
      refine mul_eq_zero_of_right _ (sum_eq_zero fun d hd ↦ ?_)
      split_ifs with hld
      · rw [hsupp d (Nat.dvd_of_mem_divisors hd) (hnl'.trans (by
          exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) hld))), mul_zero]
      · rfl]
    dsimp only [y', y]; simp_rw [mul_sum]
    have hinner : ∀ d ∈ s.prodPrimes.divisors,
        (∑ l ∈ s.prodPrimes.divisors, (μ l : ℝ) * if l ∣ d then s.nu d * w d else 0) =
          if d = 1 then 1 else 0 := fun d hd ↦ by
      have hm := ArithmeticFunction.sum_moebius_divisors_dvd_dvd (l := 1) s.prodPrimes_squarefree hd
      simp only [one_dvd, true_and, ArithmeticFunction.moebius_apply_one, Int.cast_one] at hm
      have hfac : (∑ l ∈ s.prodPrimes.divisors, (μ l : ℝ) * if l ∣ d then s.nu d * w d else 0) =
          (s.nu d * w d) * ∑ l ∈ s.prodPrimes.divisors, if l ∣ d then (μ l : ℝ) else 0 := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      rw [hfac, hm]
      split_ifs with hd1 <;> simp [hd1, s.nu_mult.map_one, hw1]
    rw [sum_comm, sum_congr rfl hinner, sum_ite_eq']
    simp [s.prodPrimes_ne_zero]
  have hQ_eq : D.selbergQuadForm g y' = D.selbergQuadForm g y := sum_congr rfl fun l hl ↦ by
    dsimp [y']; rw [mul_pow, show (μ l : ℝ) ^ 2 = 1 by rw [← sq_abs, ← Int.cast_abs,
      ArithmeticFunction.abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes
        (Nat.dvd_of_mem_divisors (mem_filter.mp hl).1))]; norm_num, one_mul]
  rw [← (by simp [Finset.selbergRecipSum_def, g, selbergStrictSum_def, D] :
    D.selbergRecipSum g = s.selbergStrictSum z), one_div]
  exact (Finset.inv_selbergRecipSum_le_selbergQuadForm D (fun _ hl ↦ inv_pos.mpr
    (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hl).1))) hy_sum).trans
    (hQ_eq.le.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ hl _ ↦
      mul_nonneg (inv_nonneg.mpr (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).le)
        (sq_nonneg _)))

/-- Optimal diagonalized Selberg weight $w_z^*(d)$ minimizing `BoundingSieve.selbergQuadForm`. -/
noncomputable def selbergDiagWeight (s : BoundingSieve) (z : ℝ) (d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes then ((μ d : ℝ) / (s.nu d * s.selbergStrictSum z)) *
    ∑ m ∈ s.prodPrimes.divisors with d ∣ m ∧ (m : ℝ) < z, s.selbergTerms m else 0

/-- Definitional unfolding of `BoundingSieve.selbergDiagWeight`. -/
theorem selbergDiagWeight_def (s : BoundingSieve) (z : ℝ) (d : ℕ) :
    s.selbergDiagWeight z d = if d ∣ s.prodPrimes then ((μ d : ℝ) / (s.nu d *
      s.selbergStrictSum z)) * ∑ m ∈ s.prodPrimes.divisors with d ∣ m ∧ (m : ℝ) < z,
        s.selbergTerms m else 0 := by rfl

/-- Vanishing of `BoundingSieve.selbergDiagWeight` when $d \nmid P$. -/
lemma selbergDiagWeight_of_not_dvd (s : BoundingSieve) (z : ℝ) {d : ℕ}
    (hd : ¬ d ∣ s.prodPrimes) : s.selbergDiagWeight z d = 0 := by simp [selbergDiagWeight_def, hd]

/-- At $d = 0$, `BoundingSieve.selbergDiagWeight` vanishes. -/
@[simp, grind =] lemma selbergDiagWeight_zero_right (s : BoundingSieve) (z : ℝ) :
    s.selbergDiagWeight z 0 = 0 := s.selbergDiagWeight_of_not_dvd z (by simp [s.prodPrimes_ne_zero])

/-- Support cutoff property: `s.selbergDiagWeight z d = 0` whenever $z \le d$. -/
lemma selbergDiagWeight_of_le (s : BoundingSieve) {z : ℝ} {d : ℕ} (hzd : z ≤ (d : ℝ)) :
    s.selbergDiagWeight z d = 0 := by
  rw [selbergDiagWeight_def]; split_ifs
  · exact mul_eq_zero_of_right _ (sum_eq_zero fun m hm ↦ by
      have h := mem_filter.mp hm
      linarith only [hzd, h.2.2,
        (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_mem_divisors h.1) h.2.1 : (d : ℝ) ≤ m)])
  · rfl

/-- For cutoffs $z \le 1$, `BoundingSieve.selbergDiagWeight` vanishes identically. -/
@[simp, grind =] lemma selbergDiagWeight_of_le_one (s : BoundingSieve) {z : ℝ} (hz : z ≤ 1)
    (d : ℕ) : s.selbergDiagWeight z d = 0 :=
  Nat.eq_zero_or_pos d |>.elim (fun h ↦ h ▸ s.selbergDiagWeight_zero_right z)
    fun hd ↦ s.selbergDiagWeight_of_le (hz.trans (by exact_mod_cast hd))

/-- At cutoff $z = 0$, `BoundingSieve.selbergDiagWeight` vanishes. -/
lemma selbergDiagWeight_zero_left (s : BoundingSieve) (d : ℕ) : s.selbergDiagWeight 0 d = 0 :=
  s.selbergDiagWeight_of_le_one zero_le_one d

/-- Bridge equating `selbergDiagWeight z` ($z > 0$) with `selbergWeight (⌈z⌉₊ - 1)`. -/
theorem selbergDiagWeight_eq_selbergWeight (s : BoundingSieve) {z : ℝ} (hz : 0 < z) (d : ℕ) :
    s.selbergDiagWeight z d = s.selbergWeight (⌈z⌉₊ - 1) d := by
  have hceil : 0 < ⌈z⌉₊ := Nat.ceil_pos.mpr hz
  rw [selbergDiagWeight_def, selbergWeight_def, s.selbergStrictSum_eq_selbergSum_ceil_sub_one hz]
  split_ifs
  · congr 2; ext m; simp only [mem_filter]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by rw [← Nat.lt_ceil]; omega
  · rfl

/-- Normalization $w_z^*(1) = 1$ for $z > 1$. -/
theorem selbergDiagWeight_one (s : BoundingSieve) {z : ℝ} (hz : 1 < z) :
    s.selbergDiagWeight z 1 = 1 := by
  have : 2 ≤ ⌈z⌉₊ := Nat.lt_ceil.mpr (by simpa using hz)
  rw [s.selbergDiagWeight_eq_selbergWeight (zero_lt_one.trans hz)]
  exact s.selbergWeight_one (by omega)

/-- Uniform bound $|w_z^*(d)| \le 1$ on `BoundingSieve.selbergDiagWeight`. -/
theorem abs_selbergDiagWeight_le_one (s : BoundingSieve) (z : ℝ) (d : ℕ) :
    |s.selbergDiagWeight z d| ≤ 1 := by
  by_cases hz : 0 < z
  · rw [s.selbergDiagWeight_eq_selbergWeight hz]; exact s.abs_selbergWeight_le_one (⌈z⌉₊ - 1) d
  · rw [s.selbergDiagWeight_of_le_one ((not_lt.mp hz).trans zero_le_one), abs_zero]; norm_num

/-- Optimal diagonalized quadratic-form identity $Q_s(w_z^*) = 1 / V(z)$. -/
theorem selbergQuadForm_selbergDiagWeight_eq (s : BoundingSieve) (z : ℝ) :
    s.selbergQuadForm (s.selbergDiagWeight z) = 1 / s.selbergStrictSum z := by
  by_cases hz : 1 < z
  · have : 2 ≤ ⌈z⌉₊ := Nat.lt_ceil.mpr (by simpa using hz)
    rw [selbergQuadForm_eq_mainSum_lambdaSquared, show s.selbergDiagWeight z = s.selbergWeight
      (⌈z⌉₊ - 1) from funext fun d ↦ s.selbergDiagWeight_eq_selbergWeight (zero_lt_one.trans hz) d,
      s.mainSum_lambdaSquared_selbergWeight (by omega),
      ← s.selbergStrictSum_eq_selbergSum_ceil_sub_one (zero_lt_one.trans hz), inv_eq_one_div]
  · have hz1 := not_lt.mp hz; rw [show s.selbergDiagWeight z = 0 from funext fun d ↦
      s.selbergDiagWeight_of_le_one hz1 d, selbergQuadForm_zero, s.selbergStrictSum_of_le_one hz1,
      div_zero]

/-- Concrete witness for `selbergDiagWeight` and `selbergQuadForm` at $P = 6, z = 4$. -/
theorem exists_selbergQuadForm_witness_six :
    ∃ s : BoundingSieve, s.prodPrimes = 6 ∧ s.selbergStrictSum 4 = 5 / 2 ∧
      s.selbergDiagWeight 4 1 = 1 ∧ s.selbergDiagWeight 4 6 = 0 ∧
      s.selbergDiagWeight 4 5 = 0 ∧ s.selbergQuadForm (s.selbergDiagWeight 4) = 2 / 5 := by
  have hnu : ∀ p : ℕ, p.Prime →
      ArithmeticFunction.prodPrimeFactors (fun q ↦ 1 / (q : ℝ)) p = 1 / (p : ℝ) := fun p hp ↦ by
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]
  let s : BoundingSieve :=
    { support := Icc 1 10, prodPrimes := 6, prodPrimes_squarefree := (Nat.squarefree_mul_iff.mpr
        ⟨by decide, Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩ : Squarefree (2 * 3)),
      weights := fun _ ↦ 1, weights_nonneg := fun _ ↦ zero_le_one, totalMass := 10,
      nu := ArithmeticFunction.prodPrimeFactors (fun p ↦ 1 / (p : ℝ)), nu_mult := by arith_mult,
      nu_pos_of_prime := fun p hp _ ↦ hnu p hp ▸ one_div_pos.mpr (by exact_mod_cast hp.pos),
      nu_lt_one_of_prime := fun p hp _ ↦ hnu p hp ▸ (div_lt_one (by exact_mod_cast hp.pos)).mpr
        (by exact_mod_cast hp.one_lt) }
  have hsel : ∀ p : ℕ, p.Prime → s.selbergTerms p = (1 / (p : ℝ)) / (1 - 1 / (p : ℝ)) :=
    fun p hp ↦ by rw [selbergTerms_apply, hp.primeFactors, prod_singleton,
      show s.nu p = 1 / (p : ℝ) from hnu p hp, ← div_eq_mul_inv]
  have hV : s.selbergStrictSum 4 = 5 / 2 := by
    rw [selbergStrictSum_def, show (6 : ℕ).divisors.filter (fun l : ℕ ↦ (l : ℝ) < 4) = {1, 2, 3}
      by simpa only [show ∀ l : ℕ, (l : ℝ) < 4 ↔ l < 4 from fun _ ↦ by exact_mod_cast Iff.rfl]
        using (by decide : (6 : ℕ).divisors.filter (· < 4) = {1, 2, 3}), sum_insert (by decide),
      sum_insert (by decide), sum_singleton, s.selbergTerms_isMultiplicative.map_one,
      hsel 2 Nat.prime_two, hsel 3 Nat.prime_three]; norm_num
  refine ⟨s, rfl, hV, s.selbergDiagWeight_one (by norm_num), s.selbergDiagWeight_of_le
    (by norm_num), s.selbergDiagWeight_of_not_dvd 4 (by change ¬ 5 ∣ 6; decide), ?_⟩
  rw [s.selbergQuadForm_selbergDiagWeight_eq, hV]; norm_num

end BoundingSieve

namespace Finset

/-- Interval Selberg $\Lambda^2$ upper-bound sieve on `Finset.Icc M N` with $\tau_3$ remainder. -/
theorem siftedSum_Icc_le_selberg_div_add (s : BoundingSieve) (M N : ℕ) {a : ℕ → ℝ}
    (hsup : s.support = Finset.Icc M N) (hwt : ∀ n ∈ Finset.Icc M N, s.weights n = a n)
    {z : ℝ} (hz : 1 < z) :
    (Finset.Icc M N).siftedSum a (Nat.gcd s.prodPrimes) ≤ s.totalMass / s.selbergStrictSum z +
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z ^ 2), (Nat.tauThree d : ℝ) *
        |(∑ n ∈ Finset.Icc M N with d ∣ n, a n) - s.nu d * s.totalMass| := by
  rw [show (Finset.Icc M N).siftedSum a (Nat.gcd s.prodPrimes) = s.siftedSum by
    rw [s.siftedSum_eq_finset_siftedSum, hsup, siftedSum_def, siftedSum_def]
    exact sum_congr rfl fun n hn ↦ (hwt n (mem_filter.mp hn).1).symm]
  refine (s.siftedSum_le_div_selbergStrictSum_add hz).trans_eq (congrArg _ (sum_congr rfl fun d _ ↦
    ?_)); rw [BoundingSieve.rem, BoundingSieve.multSum, hsup, sum_filter]
  exact congrArg (fun u ↦ (Nat.tauThree d : ℝ) * |u - s.nu d * s.totalMass|)
    (sum_congr rfl fun n hn ↦ by split_ifs <;> simp [hwt n hn])

end Finset

namespace Nat

open Finset (Icc Ico mem_filter mem_Icc mem_image mem_Ico mem_sdiff mem_insert mem_singleton
  mem_coe mem_range mem_univ mem_insert_self mem_insert_of_mem mem_union_left mem_union_right
  sum_congr sum_le_sum sum_le_sum_of_subset_of_nonneg sum_filter sum_comm sum_mul mul_sum sum_const
  sum_const_zero sum_ite sum_boole sum_nonneg sum_image sum_sdiff sum_filter_add_sum_filter_not
  prod_congr prod_nonneg prod_insert prod_singleton prod_union prod_empty one_le_prod₀
  prod_le_prod_of_subset_of_one_le₀ dvd_prod_of_mem prod_dvd_prod_of_subset card_le_card
  card_union_le card_sdiff_of_subset card_image_le card_filter_le card_eq_zero card_singleton
  card_pair filter_subset filter_subset_filter filter_eq_empty_iff filter_union filter_singleton
  Icc_subset_Icc_right univ sdiff_subset notMem_empty notMem_singleton singleton_union
  pair_eq_singleton)

private lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) :=
  Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hne ↦ Nat.coprime_iff_isRelPrime.mp
    ((Nat.coprime_primes (hS _ hp) (hS _ hq)).mpr hne)) fun _ hp ↦ (hS _ hp).squarefree

/-- Three-fold divisor partial sum bound
$\sum_{d = 1}^M \tau_3(d) \le M (1 + \log M)^2$ for $M \ge 1$. -/
theorem sum_Icc_tauThree_le {M : ℕ} (hM : 1 ≤ M) :
    (∑ d ∈ Finset.Icc 1 M, (tauThree d : ℝ)) ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) ^ 2 := by
  let I : Finset ℕ := Icc 1 M; have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ M := hMpos.le
  have hflt : ∀ d ∈ I, I.filter (· ∣ d) = d.divisors := fun d hd ↦ by
    have h := mem_Icc.mp hd; ext a; simp only [mem_filter, Nat.mem_divisors]
    exact ⟨fun ⟨_, ha⟩ ↦ ⟨ha, (by omega : d ≠ 0)⟩, fun ⟨ha, _⟩ ↦
      ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos ha h.1, (Nat.le_of_dvd h.1 ha).trans h.2⟩, ha⟩⟩
  have h12 : ∑ d ∈ I, (tauThree d : ℝ) ≤
      (M : ℝ) * ∑ a ∈ I, (a.divisors.card : ℝ) * (a : ℝ)⁻¹ := by
    rw [sum_congr rfl fun d hd ↦ by
        rw [tauThree_eq_sum_divisors_card, Nat.cast_sum, ← hflt d hd, sum_filter],
      sum_comm, mul_sum]; refine sum_le_sum fun a ha ↦ ?_
    have hc := Nat.card_filter_dvd_Icc_le (mem_Icc.mp ha).1 hM0
    rw [Nat.floor_natCast] at hc; rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans_eq (by ring)
  have h3 : ∑ a ∈ I, (a.divisors.card : ℝ) * (a : ℝ)⁻¹ ≤ (∑ k ∈ I, (k : ℝ)⁻¹) ^ 2 := by
    rw [sum_congr rfl fun a ha ↦ by rw [← nsmul_eq_mul, ← sum_const, ← hflt a ha, sum_filter],
      sum_comm, sq, sum_mul]; refine sum_le_sum fun b hb ↦ ?_
    have hinj : Set.InjOn (· / b) ↑(I.filter (b ∣ ·)) := fun _ h₁ _ h₂ heq ↦ by
      dsimp only at heq
      rw [← Nat.mul_div_cancel' (mem_filter.mp (mem_coe.mp h₁)).2,
        ← Nat.mul_div_cancel' (mem_filter.mp (mem_coe.mp h₂)).2, heq]
    have hsub : (I.filter (b ∣ ·)).image (· / b) ⊆ I := fun c hc ↦ by
      rcases mem_image.mp hc with ⟨a, ha, rfl⟩; have haI := mem_Icc.mp (mem_filter.mp ha).1
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd haI.1 (mem_filter.mp ha).2)
        (mem_Icc.mp hb).1, (Nat.div_le_self a b).trans haI.2⟩
    rw [← sum_filter, show ∑ a ∈ I.filter (b ∣ ·), (a : ℝ)⁻¹ = (b : ℝ)⁻¹ *
        ∑ c ∈ (I.filter (b ∣ ·)).image (· / b), (c : ℝ)⁻¹ by
      rw [mul_sum, sum_image hinj]; exact sum_congr rfl fun a ha ↦ by
        conv_lhs => rw [← Nat.mul_div_cancel' (mem_filter.mp ha).2]
        rw [Nat.cast_mul, mul_inv]]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
      (by positivity)
  have hharm : ∑ k ∈ I, (k : ℝ)⁻¹ ≤ 1 + Real.log (M : ℝ) := by
    have hh : ((harmonic M : ℚ) : ℝ) ≤ 1 + Real.log (M : ℝ) := harmonic_le_one_add_log M
    rw [harmonic_eq_sum_Icc] at hh
    push_cast at hh
    exact hh
  exact h12.trans (mul_le_mul_of_nonneg_left (h3.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by
    positivity) hharm 2)) hM0)

private lemma abs_card_Ioc_filter_modEq_sub_le {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hcop : d.Coprime k) (a : ℤ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(((Icc (⌊x⌋₊ + 1) ⌊x + y⌋₊).filter (fun n : ℕ ↦ d ∣ n ∧ (n : ℤ) ≡ a [ZMOD k])).card : ℝ) -
        (1 / (d : ℝ)) * (y / (k : ℝ))| ≤ 2 := by
  let m := d * k; have hm : 1 ≤ m := Nat.mul_pos hd hk
  have : NeZero d := ⟨by omega⟩; have : NeZero k := ⟨by omega⟩; have : NeZero m := ⟨by omega⟩
  let r : ℕ := ((ZMod.chineseRemainder hcop).symm (0, (a : ZMod k))).val
  let C (u : ℝ) := Int.linearFormsCongruenceCount 1 (fun _ ↦ 1) (fun _ ↦ -(r : ℤ)) u m
  let A (u : ℝ) := (Icc 1 ⌊u⌋₊).filter (fun n : ℕ ↦ d ∣ n ∧ (n : ℤ) ≡ a [ZMOD k])
  have hset_eq : ∀ u : ℝ, (A u).card = C u := fun u ↦ by
    dsimp only [A, C]; rw [Int.linearFormsCongruenceCount_def]; congr 2; ext n
    let e := ZMod.chineseRemainder hcop
    have hen : e (n : ZMod m) = ((n : ZMod d), (n : ZMod k)) := by rw [map_natCast]; rfl
    rw [← ZMod.natCast_eq_zero_iff n d, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast,
      Fin.prod_univ_one, one_mul, ← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_add, Int.cast_natCast, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val,
      ← sub_eq_add_neg, sub_eq_zero]
    exact ⟨fun h ↦ e.injective (by rw [hen, e.apply_symm_apply]; exact Prod.ext h.1 h.2), fun h ↦ by
      have h' := congrArg e h; rw [hen, e.apply_symm_apply, Prod.ext_iff] at h'; exact h'⟩
  have hsub : A x ⊆ A (x + y) :=
    filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono (by linarith only [hy])))
  have hsdiff : A (x + y) \ A x =
      (Icc (⌊x⌋₊ + 1) ⌊x + y⌋₊).filter (fun n : ℕ ↦ d ∣ n ∧ (n : ℤ) ≡ a [ZMOD k]) := by
    ext n; simp only [A, mem_sdiff, mem_filter, mem_Icc]
    by_cases h : d ∣ n ∧ (n : ℤ) ≡ a [ZMOD (k : ℤ)] <;> simp [h]; omega
  have hbd : ∀ {u : ℝ}, 0 ≤ u → |(C u : ℝ) - u / (m : ℝ)| ≤ 1 := fun hu ↦ by
    simpa [C, show Int.linearFormSolutionCount 1 (fun _ ↦ 1) (fun _ ↦ -(r : ℤ)) m = 1 by
      simpa using Int.linearFormSolutionCount_one_eq_one_of_coprime hm (Nat.coprime_one_right m) _]
      using Int.abs_linearFormsCongruenceCount_sub_le 1 (fun _ ↦ 1) (fun _ ↦ -(r : ℤ)) hu hm
  rw [show (((Icc (⌊x⌋₊ + 1) ⌊x + y⌋₊).filter (fun n : ℕ ↦ d ∣ n ∧
      (n : ℤ) ≡ a [ZMOD k])).card : ℝ) = (C (x + y) : ℝ) - (C x : ℝ) by
    rw [← hsdiff, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), hset_eq, hset_eq],
    show (1 / (d : ℝ)) * (y / (k : ℝ)) = (x + y) / m - x / m by dsimp [m]; push_cast; ring, abs_le]
  have h1 := abs_le.mp (hbd (add_nonneg hx hy)); have h2 := abs_le.mp (hbd hx)
  constructor <;> linarith only [h1, h2]

private lemma bt_analytic_bounds {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ht : Real.exp ((40 / ε) ^ 2) ≤ t) :
    let z := Real.sqrt t / (Real.log t) ^ 2
    1600 ≤ Real.log t ∧ 2 ≤ z ∧ Real.log t / (2 + ε / 2) ≤ Real.log z ∧
      z ≤ (ε / 4) * (t / Real.log t) ∧ 8 * t / (Real.log t) ^ 2 ≤ (ε / 4) * (t / Real.log t) ∧
      2 * (z ^ 2 * (1 + Real.log (z ^ 2)) ^ 2) ≤ 8 * t / (Real.log t) ^ 2 := by
  have ht_pos : 0 < t := (Real.exp_pos _).trans_le ht
  have hlogt_ge : (40 / ε) ^ 2 ≤ Real.log t := by simpa using Real.log_le_log (Real.exp_pos _) ht
  have h40 : (40 : ℝ) ≤ 40 / ε := (le_div_iff₀ hε0).mpr (by nlinarith only [hε1])
  have hlogt_1600 : 1600 ≤ Real.log t :=
    (by nlinarith only [h40] : (1600 : ℝ) ≤ (40 / ε) ^ 2).trans hlogt_ge
  have hlogt_pos : 0 < Real.log t := by linarith only [hlogt_1600]
  let z := Real.sqrt t / (Real.log t) ^ 2
  have hz_ge2 : 2 ≤ z := by
    have hu4 := Real.pow_div_factorial_le_exp (Real.log t / 2) (by positivity) 4
    have hsqrt : Real.exp (Real.log t / 2) = Real.sqrt t := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht_pos]; congr 1; ring
    have h4fac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    rw [hsqrt, div_pow, h4fac] at hu4
    have hu4' : Real.log t ^ 4 / 384 ≤ Real.sqrt t := by linarith only [hu4]
    have hlog2 : 768 ≤ (Real.log t) ^ 2 := by nlinarith only [hlogt_1600]
    have hlog4 : 768 * (Real.log t) ^ 2 ≤ (Real.log t) ^ 4 := by
      calc 768 * (Real.log t) ^ 2 ≤ (Real.log t) ^ 2 * (Real.log t) ^ 2 :=
            mul_le_mul_of_nonneg_right hlog2 (sq_nonneg _)
        _ = (Real.log t) ^ 4 := by ring
    have h2sq : 2 * (Real.log t) ^ 2 ≤ Real.sqrt t := by linarith only [hu4', hlog4]
    exact (le_div_iff₀ (pow_pos hlogt_pos 2)).mpr h2sq
  have hlogz_lb : Real.log t / (2 + ε / 2) ≤ Real.log z := by
    have hloglog : Real.log (Real.log t) ≤ 2 * Real.sqrt (Real.log t) := by
      linarith only [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogt_pos),
        show Real.log (Real.log t) = 2 * Real.log (Real.sqrt (Real.log t)) by rw [show (2 : ℝ) =
          ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt hlogt_pos.le]]
    have hmul : 4 * Real.sqrt (Real.log t) ≤ (ε / 10) * Real.log t := by
      have hsq : 40 / ε ≤ Real.sqrt (Real.log t) := Real.le_sqrt_of_sq_le hlogt_ge
      have hpos : 0 ≤ (ε / 10) * Real.sqrt (Real.log t) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hsq hpos
      rw [show (ε / 10) * Real.sqrt (Real.log t) * (40 / ε) = 4 * Real.sqrt (Real.log t) by
        field_simp [hε0.ne']; ring, mul_assoc, Real.mul_self_sqrt hlogt_pos.le] at h1
      exact h1
    have hz_log : Real.log z = Real.log t / 2 - 2 * Real.log (Real.log t) := by
      dsimp only [z]; rw [Real.log_div (Real.sqrt_pos.mpr ht_pos).ne' (pow_pos hlogt_pos 2).ne',
        Real.sqrt_eq_rpow, Real.log_rpow ht_pos, Real.log_pow, Nat.cast_ofNat]; ring
    have hfrac : 1 / (2 + ε / 2) ≤ 1 / 2 - ε / 10 := by
      rw [one_div, inv_le_iff_one_le_mul₀ (by linarith only [hε0])]
      nlinarith only [hε0, hε1, show (1 / 2 - ε / 10) * (2 + ε / 2) = 1 + ε * (1 - ε) / 20 by ring]
    have hmul2 : Real.log t / (2 + ε / 2) ≤ (1 / 2 - ε / 10) * Real.log t := by
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_right hfrac hlogt_pos.le
    linarith only [hloglog, hmul, hz_log, hmul2]
  have hrem_eps : 8 * t / (Real.log t) ^ 2 ≤ (ε / 4) * (t / Real.log t) := by
    have h32 : 32 / ε ≤ Real.log t := by
      have hinv : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
      have hle : 32 / ε ≤ (40 / ε) ^ 2 := by
        rw [div_eq_mul_inv, div_pow, div_eq_mul_inv, ← inv_pow]
        nlinarith only [hinv, sq_nonneg ε⁻¹]
      exact hle.trans hlogt_ge
    have h32' : 8 ≤ (ε / 4) * Real.log t := by
      have := mul_le_mul_of_nonneg_left h32 (by positivity : 0 ≤ ε / 4)
      rwa [show (ε / 4) * (32 / ε) = 8 by field_simp [hε0.ne']; norm_num] at this
    calc 8 * t / (Real.log t) ^ 2
        = 8 * (t / (Real.log t) ^ 2) := by ring
      _ ≤ ((ε / 4) * Real.log t) * (t / (Real.log t) ^ 2) :=
          mul_le_mul_of_nonneg_right h32' (div_nonneg ht_pos.le (sq_nonneg _))
      _ = (ε / 4) * (t / Real.log t) := by field_simp [hlogt_pos.ne']
  have hz_le_rem : z ≤ 8 * t / (Real.log t) ^ 2 := by
    have h1t : (1 : ℝ) ≤ t := (Real.one_le_exp (sq_nonneg _)).trans ht
    have hsqrt_le : Real.sqrt t ≤ 8 * t := by
      have hs : Real.sqrt t ≤ t := Real.sqrt_le_iff.mpr ⟨ht_pos.le, by nlinarith only [h1t]⟩
      linarith only [hs, ht_pos]
    exact div_le_div_of_nonneg_right hsqrt_le (sq_nonneg _)
  have hz2_eq : z ^ 2 = t / (Real.log t) ^ 4 := by
    dsimp only [z]; rw [div_pow, Real.sq_sqrt ht_pos.le]; ring
  have htau : 2 * (z ^ 2 * (1 + Real.log (z ^ 2)) ^ 2) ≤ 8 * t / (Real.log t) ^ 2 := by
    have hz2_pos : 0 < z ^ 2 := sq_pos_of_pos (by linarith only [hz_ge2])
    have hz2_ge1 : (1 : ℝ) ≤ z ^ 2 := one_le_pow₀ (by linarith only [hz_ge2])
    have hz2_le_t : z ^ 2 ≤ t := by
      rw [hz2_eq]
      exact _root_.div_le_self ht_pos.le (one_le_pow₀ (by linarith only [hlogt_1600]))
    have hlog_z2_nn : 0 ≤ 1 + Real.log (z ^ 2) := by linarith only [Real.log_nonneg hz2_ge1]
    have hlog_z2_le : 1 + Real.log (z ^ 2) ≤ 2 * Real.log t := by
      linarith only [hlogt_1600, Real.log_le_log hz2_pos hz2_le_t]
    calc 2 * (z ^ 2 * (1 + Real.log (z ^ 2)) ^ 2)
        ≤ 2 * (z ^ 2 * (2 * Real.log t) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hlog_z2_nn hlog_z2_le 2) (sq_nonneg z)) zero_le_two
      _ = 8 * t / (Real.log t) ^ 2 := by
          rw [hz2_eq]; field_simp [hlogt_pos.ne']; ring
  exact ⟨hlogt_1600, hz_ge2, hlogz_lb, hz_le_rem.trans hrem_eps, hrem_eps, htau⟩

private lemma bt_coprime_denom_lb {k P : ℕ} (hk : 1 ≤ k) (hP_sq : Squarefree P) {z : ℝ}
    (hz1 : 1 < z) (hPz : ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬ p ∣ k → p ∣ P) :
    ((k.totient : ℝ) / (k : ℝ)) * Real.log z ≤ ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z),
      ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let S := k.primeFactors; have hS : ∀ p ∈ S, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  have htot : (k.totient : ℝ) / k = ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
    have hm : (k.totient : ℝ) = (k : ℝ) * ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ)) := by
      simpa [one_div] using congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors k)
    rw [hm, mul_div_cancel_left₀ _ hk_pos.ne']
  have hS_nn : (0 : ℝ) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := prod_nonneg fun p hp ↦ sub_nonneg.mpr
    ((div_le_one (by exact_mod_cast (hS p hp).pos)).mpr (by exact_mod_cast (hS p hp).one_le))
  have hchain := (mul_le_mul_of_nonneg_left (Real.log_le_sum_Ico_inv hz1.le) hS_nn).trans
    ((Finset.prod_one_sub_inv_mul_sum_Ico_le_sum_Ico_coprime S hS z).trans
      (Finset.sum_Ico_coprime_inv_le_sum_squarefree_prod_inv_sub_one S z))
  rw [← htot] at hchain; refine hchain.trans (sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_)
    fun d _ _ ↦ prod_nonneg fun p hp ↦ div_nonneg zero_le_one (by
      linarith only [show (2 : ℝ) ≤ p by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le]))
  rcases mem_filter.mp hd with ⟨hdIco, hd_sq, hdS⟩
  have hd1 := (mem_Ico.mp hdIco).1; have hdz := Nat.lt_ceil.mp (mem_Ico.mp hdIco).2
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hP_sq.ne_zero⟩, hdz⟩
  rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
  refine (prod_dvd_prod_of_subset _ _ id fun p hp ↦ ?_).trans (Nat.prod_primeFactors_dvd P)
  have hp_pr := Nat.prime_of_mem_primeFactors hp; have hpd := Nat.dvd_of_mem_primeFactors hp
  exact Nat.mem_primeFactors.mpr ⟨hp_pr, hPz p hp_pr ((by exact_mod_cast Nat.le_of_dvd hd1 hpd :
    (p : ℝ) ≤ d).trans_lt hdz) fun h ↦ hdS p (Nat.mem_primeFactors.mpr ⟨hp_pr, h,
      (by omega : k ≠ 0)⟩) hpd, hP_sq.ne_zero⟩

private lemma bt_remainder_le {P : ℕ} {z t : ℝ} (hz2 : 2 ≤ z) {r : ℕ → ℝ}
    (hr : ∀ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z ^ 2), |r d| ≤ 2)
    (htau : 2 * (z ^ 2 * (1 + Real.log (z ^ 2)) ^ 2) ≤ 8 * t / (Real.log t) ^ 2) :
    ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z ^ 2), (tauThree d : ℝ) * |r d| ≤
      8 * t / (Real.log t) ^ 2 := by
  let Q := ⌈z ^ 2⌉₊ - 1; have hQ_pos : 1 ≤ Q := by
    have : 4 ≤ ⌈z ^ 2⌉₊ := Nat.lt_ceil.mpr (by push_cast; nlinarith only [hz2]); omega
  have hQ_le : (Q : ℝ) ≤ z ^ 2 := by
    have : (Q : ℝ) + 1 ≤ ⌈z ^ 2⌉₊ := by exact_mod_cast (by omega : Q + 1 ≤ ⌈z ^ 2⌉₊)
    linarith only [this, Nat.ceil_lt_add_one (sq_nonneg z)]
  have hQ_posR : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
  have hlogQ_le : 1 + Real.log (Q : ℝ) ≤ 1 + Real.log (z ^ 2) := by
    linarith only [Real.log_le_log hQ_posR hQ_le]
  have hsum_tau : (∑ d ∈ Icc 1 Q, (tauThree d : ℝ)) ≤ z ^ 2 * (1 + Real.log (z ^ 2)) ^ 2 :=
    (sum_Icc_tauThree_le hQ_pos).trans (mul_le_mul hQ_le (pow_le_pow_left₀
      (by linarith only [Real.log_natCast_nonneg Q]) hlogQ_le 2) (by positivity) (sq_nonneg z))
  have hsub : P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z ^ 2) ⊆ Icc 1 Q := fun d hd ↦
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, by
      dsimp only [Q]; have := Nat.lt_ceil.mpr (mem_filter.mp hd).2; omega⟩
  calc ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z ^ 2), (tauThree d : ℝ) * |r d|
      ≤ ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z ^ 2), 2 * (tauThree d : ℝ) :=
          sum_le_sum fun d hd ↦ (mul_le_mul_of_nonneg_left (hr d hd)
            (Nat.cast_nonneg _)).trans_eq (mul_comm _ 2)
    _ ≤ ∑ d ∈ Icc 1 Q, 2 * (tauThree d : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = 2 * ∑ d ∈ Icc 1 Q, (tauThree d : ℝ) := by rw [← mul_sum]
    _ ≤ 2 * (z ^ 2 * (1 + Real.log (z ^ 2)) ^ 2) := mul_le_mul_of_nonneg_left hsum_tau zero_le_two
    _ ≤ 8 * t / (Real.log t) ^ 2 := htau

private lemma primeCountingMod_sub_eq_card_Ioc {k : ℕ} (a : ℤ) {x y : ℝ} (hy : 0 ≤ y) :
    (primeCountingMod (x + y) k a : ℝ) - (primeCountingMod x k a : ℝ) =
      (((Icc (⌊x⌋₊ + 1) ⌊x + y⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD k])).card : ℝ) := by
  let Pset (u : ℝ) := (Icc 1 ⌊u⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD k])
  have hsub : Pset x ⊆ Pset (x + y) :=
    filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono (by linarith only [hy])))
  have hsdiff : Pset (x + y) \ Pset x =
      (Icc (⌊x⌋₊ + 1) ⌊x + y⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD k]) := by
    ext p; simp only [Pset, mem_sdiff, mem_filter, mem_Icc]
    by_cases hp : p.Prime <;> by_cases hm : (p : ℤ) ≡ a [ZMOD (k : ℤ)] <;> simp [hp, hm]
    have := hp.one_le; omega
  rw [primeCountingMod_def, primeCountingMod_def, ← hsdiff, card_sdiff_of_subset hsub,
    Nat.cast_sub (card_le_card hsub)]

private lemma primeCountingMod_interval_coprime_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (a : ℤ) {x y : ℝ} (hx : 0 ≤ x)
    (hy : Real.exp ((40 / ε) ^ 2) * (k : ℝ) ≤ y) :
    (primeCountingMod (x + y) k a : ℝ) - (primeCountingMod x k a : ℝ) ≤
      (2 + ε) * y / ((k.totient : ℝ) * Real.log (y / (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have htot_pos : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr hk
  have htot_le : (k.totient : ℝ) ≤ k := by exact_mod_cast Nat.totient_le k
  let t := y / k; have ht_ge : Real.exp ((40 / ε) ^ 2) ≤ t := (le_div_iff₀ hk_pos).mpr hy
  have ht_pos : 0 < t := (Real.exp_pos _).trans_le ht_ge
  have hy_nn : 0 ≤ y := (mul_pos ht_pos hk_pos).le.trans_eq (div_mul_cancel₀ y hk_pos.ne')
  let z := Real.sqrt t / (Real.log t) ^ 2
  obtain ⟨hlogt_1600, hz_ge2, hlogz_lb, hz_le, hrem_eps, htau_bound⟩ :=
    bt_analytic_bounds hε0 hε1 ht_ge
  have hz1 : 1 < z := by linarith only [hz_ge2]
  let I := Icc (⌊x⌋₊ + 1) ⌊x + y⌋₊
  have hlogt_pos : 0 < Real.log t := by linarith only [hlogt_1600]
  let P : ℕ := ∏ p ∈ (Ico 1 ⌈z⌉₊).filter (fun p : ℕ ↦ p.Prime ∧ ¬ p ∣ k), p
  have hP_sq : Squarefree P := squarefree_prod_primes _ fun _ hp ↦ (mem_filter.mp hp).2.1
  have hP_cop_k : P.Coprime k := Nat.Coprime.prod_left fun _ hp ↦
    (mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2
  let w_mod : ℕ → ℝ := fun n ↦ if (n : ℤ) ≡ a [ZMOD k] then 1 else 0
  let Dset := I.filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD k])
  have hA_split : (Dset.card : ℝ) ≤ z + ∑ n ∈ I, if P.Coprime n then w_mod n else 0 := by
    let S₂ := I.filter (fun p : ℕ ↦ P.Coprime p ∧ (p : ℤ) ≡ a [ZMOD k])
    have hsub : Dset ⊆ Icc 1 ⌊z⌋₊ ∪ S₂ := fun p hp ↦ by
      rcases mem_filter.mp hp with ⟨hpMN, hp_pr, hmod⟩; by_cases hpz : (p : ℝ) < z
      · exact mem_union_left _ (mem_Icc.mpr ⟨hp_pr.one_le, Nat.le_floor hpz.le⟩)
      · refine mem_union_right _ (mem_filter.mpr ⟨hpMN, Nat.Coprime.symm
          (hp_pr.coprime_iff_not_dvd.mpr fun hpP ↦ hpz ?_), hmod⟩)
        rcases (hp_pr.prime.dvd_finsetProd_iff id).mp hpP with ⟨q, hqS, hpq⟩
        exact (((mem_filter.mp hqS).2.1.dvd_iff_eq hp_pr.ne_one).mp hpq).symm ▸
          Nat.lt_ceil.mp (mem_Ico.mp (mem_filter.mp hqS).1).2
    have hS₂ : (S₂.card : ℝ) = ∑ n ∈ I, if P.Coprime n then w_mod n else 0 := by
      rw [← sum_boole]; exact sum_congr rfl fun n _ ↦ by
        by_cases hc : P.Coprime n <;> by_cases hm : (n : ℤ) ≡ a [ZMOD (k : ℤ)] <;>
          simp [w_mod, hc, hm]
    linarith only [(by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _) :
      (Dset.card : ℝ) ≤ ((Icc 1 ⌊z⌋₊).card : ℝ) + S₂.card), hS₂,
      show ((Icc 1 ⌊z⌋₊).card : ℝ) ≤ z by simpa using Nat.floor_le (by positivity : 0 ≤ z)]
  let S := k.primeFactors; have hS : ∀ p ∈ S, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  let h (d : ℕ) := ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1))
  let r (d : ℕ) := (∑ n ∈ I, if d ∣ n then w_mod n else 0) - (1 / (d : ℝ)) * t
  have hsift := Finset.siftedSum_le_div_sum_selberg_add I (a := w_mod)
    (fun n ↦ by simp only [w_mod]; split_ifs <;> norm_num) hP_sq hS
    (fun p hp ↦ (hS p hp).coprime_iff_not_dvd.mp ((hP_cop_k.coprime_dvd_right
      (Nat.dvd_of_mem_primeFactors hp)).symm)) t (g := fun d : ℕ ↦ 1 / (d : ℝ)) (h := h) (r := r)
    (by simp) (fun _ _ _ _ _ _ _ ↦ by push_cast; ring) (fun p hp _ ↦ one_div_pos.mpr
      (by exact_mod_cast hp.pos)) (fun p hp _ ↦ (div_lt_one (by exact_mod_cast hp.pos)).mpr
      (by exact_mod_cast hp.one_lt)) (fun d _ ↦ prod_congr rfl fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      field_simp [show (p : ℝ) ≠ 0 by linarith only [hp2],
        show (p : ℝ) - 1 ≠ 0 by linarith only [hp2]])
    (fun d _ ↦ by dsimp only [r]; ring) (one_lt_pow₀ hz1 (by decide : 2 ≠ 0))
  rw [Real.sqrt_sq (by positivity)] at hsift
  have hV_lb := bt_coprime_denom_lb hk hP_sq hz1 fun p hp hpz hpk ↦ dvd_prod_of_mem id
    (mem_filter.mpr ⟨mem_Ico.mpr ⟨hp.one_le, Nat.lt_ceil.mpr hpz⟩, hp, hpk⟩)
  have hmain_term : t * (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), h d)⁻¹ ≤
      (2 + ε / 2) * y / ((k.totient : ℝ) * Real.log t) := by
    have hlogz_pos := Real.log_pos hz1
    have h1 : t * (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), h d)⁻¹ ≤
        y / ((k.totient : ℝ) * Real.log z) := by
      rw [← div_eq_mul_inv]; exact (div_le_div_of_nonneg_left ht_pos.le
        (mul_pos (_root_.div_pos htot_pos hk_pos) hlogz_pos) hV_lb).trans_eq
        (by dsimp only [t]; field_simp [hk_pos.ne', htot_pos.ne', hlogz_pos.ne'])
    refine h1.trans ?_
    rw [div_le_div_iff₀ (mul_pos htot_pos hlogz_pos) (mul_pos htot_pos hlogt_pos)]
    have hlogt_mul : Real.log t ≤ (2 + ε / 2) * Real.log z := by
      simpa [mul_comm] using (div_le_iff₀ (by positivity : 0 < 2 + ε / 2)).mp hlogz_lb
    nlinarith only [hlogt_mul, mul_nonneg hy_nn htot_pos.le]
  have hrem_term : ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z ^ 2),
      (tauThree d : ℝ) * |r d| ≤ 8 * t / (Real.log t) ^ 2 := by
    refine bt_remainder_le hz_ge2 (fun d hd ↦ ?_) htau_bound
    have hr_eq : r d = ((I.filter (fun n : ℕ ↦ d ∣ n ∧ (n : ℤ) ≡ a [ZMOD k])).card : ℝ) -
        (1 / (d : ℝ)) * t := by
      dsimp only [r, w_mod]; congr 1; rw [← sum_boole]; refine sum_congr rfl fun n _ ↦ ?_
      by_cases hdn : d ∣ n <;> by_cases hmod : (n : ℤ) ≡ a [ZMOD (k : ℤ)] <;> simp [hdn, hmod]
    rw [hr_eq]
    exact abs_card_Ioc_filter_modEq_sub_le hk (Nat.pos_of_mem_divisors (mem_filter.mp hd).1)
      (hP_cop_k.coprime_dvd_left (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)) a hx hy_nn
  have htk : t / Real.log t ≤ y / ((k.totient : ℝ) * Real.log t) := by
    dsimp only [t]; rw [div_div]; exact div_le_div_of_nonneg_left hy_nn
      (mul_pos htot_pos hlogt_pos) (mul_le_mul_of_nonneg_right htot_le hlogt_pos.le)
  rw [primeCountingMod_sub_eq_card_Ioc a hy_nn]
  linarith only [hA_split, hsift, hmain_term, hrem_term,
    hz_le.trans (mul_le_mul_of_nonneg_left htk (by positivity)),
    hrem_eps.trans (mul_le_mul_of_nonneg_left htk (by positivity)),
    show (ε / 4) * (y / ((k.totient : ℝ) * Real.log t)) + ((2 + ε / 2) * y /
      ((k.totient : ℝ) * Real.log t) + (ε / 4) * (y / ((k.totient : ℝ) * Real.log t))) =
      (2 + ε) * y / ((k.totient : ℝ) * Real.log (y / (k : ℝ))) by dsimp only [t]; ring]

/-- Sharp Brun--Titchmarsh $(2 + \varepsilon)$ inequality on intervals $(x, x + y]$. -/
theorem exists_primeCountingMod_interval_le_two_add_mul_div :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 2 ≤ C ∧ ∀ (k : ℕ), 1 ≤ k → ∀ (a : ℤ) (x y : ℝ),
      0 ≤ x → C * (k : ℝ) ≤ y →
      (primeCountingMod (x + y) k a : ℝ) - (primeCountingMod x k a : ℝ) ≤
        (2 + ε) * y / ((k.totient : ℝ) * Real.log (y / (k : ℝ))) := by
  intro ε hε; let δ := min ε 1; have hδ0 : 0 < δ := lt_min hε zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right ε 1; have hδε : δ ≤ ε := min_le_left ε 1
  let C := Real.exp ((40 / δ) ^ 2)
  have h40 : (40 : ℝ) ≤ 40 / δ := (le_div_iff₀ hδ0).mpr (by nlinarith only [hδ1])
  have hC_sq : (1 : ℝ) ≤ (40 / δ) ^ 2 := by nlinarith only [h40]
  have hC2 : 2 ≤ C := by linarith only [Real.add_one_le_exp ((40 / δ) ^ 2), hC_sq]
  refine ⟨C, hC2, fun k hk a x y hx hy ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have htot_pos : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr hk
  have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos (by linarith only [hC2]) hk_pos) hy
  have hlog_pos : 0 < Real.log (y / (k : ℝ)) :=
    Real.log_pos ((one_lt_div hk_pos).mpr (by nlinarith only [hC2, hk_pos, hy]))
  by_cases hcop : IsCoprime a (k : ℤ)
  · exact (primeCountingMod_interval_coprime_le hδ0 hδ1 hk a hx hy).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hδε]) hy_pos.le)
        (mul_pos htot_pos hlog_pos).le)
  · have htot_le : (k.totient : ℝ) ≤ k := by exact_mod_cast Nat.totient_le k
    have hg_ne1 : Int.gcd a (k : ℤ) ≠ 1 := fun h1 ↦ hcop (Int.isCoprime_iff_gcd_eq_one.mpr h1)
    have hdiff_le_one : (primeCountingMod (x + y) k a : ℝ) - (primeCountingMod x k a : ℝ) ≤ 1 := by
      rw [primeCountingMod_sub_eq_card_Ioc a hy_pos.le]
      exact_mod_cast (card_le_card (t := {Int.gcd a (k : ℤ)}) fun p hp ↦ by
        rcases mem_filter.mp hp with ⟨_, hp_pr, hmod⟩
        exact mem_singleton.mpr ((hp_pr.dvd_iff_eq hg_ne1).mp (Int.natCast_dvd.mp (by
          simpa using dvd_add ((Int.gcd_dvd_right a (k : ℤ)).trans
            (Int.modEq_iff_dvd.mp hmod.symm)) (Int.gcd_dvd_left a k))))).trans (by simp)
    have hlog_le := Real.log_le_sub_one_of_pos (_root_.div_pos hy_pos hk_pos)
    refine hdiff_le_one.trans ((one_le_div (mul_pos htot_pos hlog_pos)).mpr ?_)
    exact (mul_le_mul htot_le (by linarith only [hlog_le]) hlog_pos.le hk_pos.le).trans
      ((mul_div_cancel₀ y hk_pos.ne').le.trans (by nlinarith only [hε, hy_pos]))

/-- Sharp Brun--Titchmarsh $(2 + \varepsilon)$ inequality on $[0, y]$. -/
theorem primeCountingMod_le_two_add_mul_div :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 2 ≤ C ∧ ∀ (k : ℕ), 1 ≤ k → ∀ (a : ℤ) (y : ℝ),
      C * (k : ℝ) ≤ y → (primeCountingMod y k a : ℝ) ≤
        (2 + ε) * y / ((k.totient : ℝ) * Real.log (y / (k : ℝ))) := by
  intro ε hε; obtain ⟨C, hC2, hbound⟩ := exists_primeCountingMod_interval_le_two_add_mul_div ε hε
  exact ⟨C, hC2, fun k hk a y hy ↦ by
    simpa [zero_add, primeCountingMod_zero_left] using hbound k hk a 0 y le_rfl hy⟩

/-- Concrete witness: between $10$ and $20$, there are $2$ primes $\equiv 1 \pmod 4$. -/
theorem primeCountingMod_twenty_four_one_sub :
    primeCountingMod 20 4 1 - primeCountingMod 10 4 1 = 2 := by
  rw [primeCountingMod_def, primeCountingMod_def, (by simp : ⌊(20 : ℝ)⌋₊ = 20),
    (by simp : ⌊(10 : ℝ)⌋₊ = 10)]; decide

/-! ### Shifted prime pairs, singular factor, and Goldbach upper bounds -/

/-- Counting function $\Pi_h(x) := \#\{1 \le p \le \lfloor x \rfloor_+ : p \text{ and } p + h
\text{ prime}\}$. -/
noncomputable def primeShiftCount (h : ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun p : ℕ ↦ p.Prime ∧ (p + h).Prime).card

/-- Definitional unfolding of `Nat.primeShiftCount`. -/
theorem primeShiftCount_def (h : ℕ) (x : ℝ) : primeShiftCount h x =
    ((Finset.Icc 1 ⌊x⌋₊).filter fun p : ℕ ↦ p.Prime ∧ (p + h).Prime).card := by rfl

/-- For cutoffs $x < 2$, `Nat.primeShiftCount` vanishes. -/
@[simp, grind =] lemma primeShiftCount_of_lt_two (h : ℕ) {x : ℝ} (hx : x < 2) :
    primeShiftCount h x = 0 := by
  rw [primeShiftCount_def, Finset.card_eq_zero, filter_eq_empty_iff]
  intro p hp hp_pr; have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.1.two_le
  by_cases hx0 : 0 ≤ x
  · linarith only [hp2, hx, (Nat.le_floor_iff hx0).mp (mem_Icc.mp hp).2]
  · rw [Nat.floor_of_nonpos (not_le.mp hx0).le] at hp; simp at hp

/-- At cutoff $x = 0$, `Nat.primeShiftCount` vanishes. -/
lemma primeShiftCount_zero_right (h : ℕ) : primeShiftCount h 0 = 0 :=
  primeShiftCount_of_lt_two h (by norm_num)

/-- For nonpositive cutoffs $x \le 0$, `Nat.primeShiftCount` vanishes. -/
lemma primeShiftCount_of_nonpos (h : ℕ) {x : ℝ} (hx : x ≤ 0) : primeShiftCount h x = 0 :=
  primeShiftCount_of_lt_two h (by linarith only [hx])

/-- Monotonicity of `Nat.primeShiftCount` in the real cutoff $x$. -/
theorem primeShiftCount_mono_right (h : ℕ) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    primeShiftCount h x₁ ≤ primeShiftCount h x₂ :=
  card_le_card (filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono hx)))

/-- Identification of `Nat.primeShiftCount 2 x` with
`Nat.count PaperLib.Nat.IsLowerTwinPrime (⌊x⌋₊ + 1)`. -/
theorem primeShiftCount_two_eq_count_isLowerTwinPrime (x : ℝ) :
    primeShiftCount 2 x = Nat.count PaperLib.Nat.IsLowerTwinPrime (⌊x⌋₊ + 1) := by
  rw [primeShiftCount_def, Nat.count_eq_card_filter_range]; congr 1; ext p
  simp only [mem_filter, mem_Icc, mem_range, PaperLib.Nat.isLowerTwinPrime_iff]
  exact ⟨fun ⟨⟨_, hpx⟩, hp⟩ ↦ ⟨by omega, hp⟩, fun ⟨_, hp⟩ ↦ ⟨⟨hp.1.one_le, by omega⟩, hp⟩⟩

/-- For any odd shift $h$, at most one prime pair $(p, p + h)$ exists up to $x$. -/
theorem primeShiftCount_le_one_of_odd {h : ℕ} (hh : Odd h) (x : ℝ) : primeShiftCount h x ≤ 1 := by
  rw [primeShiftCount_def]; refine (card_le_card (t := {2}) fun p hp ↦ ?_).trans (by simp)
  rcases (mem_filter.mp hp).2 with ⟨hp1, hp2⟩; rcases hp1.eq_two_or_odd' with rfl | hodd_p
  · exact mem_singleton.mpr rfl
  · have := hp1.two_le; have h2 : p + h = 2 := (Nat.Prime.even_iff hp2).mp (hodd_p.add_odd hh)
    rcases hh with ⟨m, rfl⟩; omega

/-- Concrete twin-prime count witness: $\Pi_2(12) = 3$. -/
theorem primeShiftCount_two_twelve : primeShiftCount 2 12 = 3 := by
  rw [primeShiftCount_def, (by simp : ⌊(12 : ℝ)⌋₊ = 12)]; decide

/-- Concrete odd-shift positive witness: $\Pi_3(20) = 1$. -/
theorem primeShiftCount_three_twenty : primeShiftCount 3 20 = 1 := by
  rw [primeShiftCount_def, (by simp : ⌊(20 : ℝ)⌋₊ = 20)]; decide

/-- Concrete odd-shift zero witness: $\Pi_7(20) = 0$. -/
theorem primeShiftCount_seven_twenty : primeShiftCount 7 20 = 0 := by
  rw [primeShiftCount_def, (by simp : ⌊(20 : ℝ)⌋₊ = 20)]; decide

/-- Odd-prime singular-series factor
$\mathfrak{S}_{\mathrm{odd}}(n) := \prod_{p \mid n,\, p > 2} \frac{p - 1}{p - 2}$. -/
noncomputable def oddShiftSingularFactor (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors with 2 < p, ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- Definitional unfolding of `Nat.oddShiftSingularFactor`. -/
theorem oddShiftSingularFactor_def (n : ℕ) : oddShiftSingularFactor n =
    ∏ p ∈ n.primeFactors with 2 < p, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by rfl

/-- Evaluation `Nat.oddShiftSingularFactor 0 = 1`. -/
@[simp, grind =] lemma oddShiftSingularFactor_zero : oddShiftSingularFactor 0 = 1 := by
  simp [oddShiftSingularFactor_def]

/-- Evaluation `Nat.oddShiftSingularFactor 1 = 1`. -/
@[simp, grind =] lemma oddShiftSingularFactor_one : oddShiftSingularFactor 1 = 1 := by
  simp [oddShiftSingularFactor_def]

/-- Evaluation `Nat.oddShiftSingularFactor (2 ^ k) = 1` for every $k \in \mathbb{N}$. -/
@[simp, grind =] lemma oddShiftSingularFactor_two_pow (k : ℕ) :
    oddShiftSingularFactor (2 ^ k) = 1 := by
  rw [oddShiftSingularFactor_def]; rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.primeFactors_pow 2 hk.ne', Nat.prime_two.primeFactors,
      filter_eq_empty_iff.mpr (by decide), prod_empty]

/-- Evaluation `Nat.oddShiftSingularFactor 2 = 1`. -/
lemma oddShiftSingularFactor_two : oddShiftSingularFactor 2 = 1 := by
  simpa using oddShiftSingularFactor_two_pow 1

/-- Evaluation of `Nat.oddShiftSingularFactor` at an odd prime $p > 2$. -/
theorem oddShiftSingularFactor_prime_of_two_lt {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    oddShiftSingularFactor p = ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  simp only [oddShiftSingularFactor_def, hp.primeFactors, filter_singleton, hp2, ↓reduceIte,
    prod_singleton]

/-- Coprime multiplicativity of `Nat.oddShiftSingularFactor`. -/
theorem oddShiftSingularFactor_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    oddShiftSingularFactor (m * n) = oddShiftSingularFactor m * oddShiftSingularFactor n := by
  rw [oddShiftSingularFactor_def, oddShiftSingularFactor_def, oddShiftSingularFactor_def,
    hcop.primeFactors_mul, filter_union]
  exact prod_union (hcop.disjoint_primeFactors.mono (filter_subset _ _) (filter_subset _ _))

private lemma one_le_oddShift_term {p : ℕ} (hp : 2 < p) :
    1 ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  exact (one_le_div (by linarith only [hp3])).mpr (by linarith only [hp3])

/-- Lower bound $1 \le \mathfrak{S}_{\mathrm{odd}}(n)$ for all $n \in \mathbb{N}$. -/
theorem one_le_oddShiftSingularFactor (n : ℕ) : 1 ≤ oddShiftSingularFactor n :=
  one_le_prod₀ fun _ hp ↦ one_le_oddShift_term (mem_filter.mp hp).2

/-- Strict positivity $0 < \mathfrak{S}_{\mathrm{odd}}(n)$ for all $n \in \mathbb{N}$. -/
theorem oddShiftSingularFactor_pos (n : ℕ) : 0 < oddShiftSingularFactor n :=
  lt_of_lt_of_le zero_lt_one (one_le_oddShiftSingularFactor n)

/-- Divisibility monotonicity of `Nat.oddShiftSingularFactor` for nonzero multiples. -/
theorem oddShiftSingularFactor_dvd_le {m n : ℕ} (hn : n ≠ 0) (hdvd : m ∣ n) :
    oddShiftSingularFactor m ≤ oddShiftSingularFactor n :=
  prod_le_prod_of_subset_of_one_le₀ (filter_subset_filter _ (Nat.primeFactors_mono hdvd hn))
    (fun _ hp ↦ zero_le_one.trans (one_le_oddShift_term (mem_filter.mp hp).2))
    fun _ hp _ ↦ one_le_oddShift_term (mem_filter.mp hp).2

/-- Concrete positive witness: `Nat.oddShiftSingularFactor 15 = 8 / 3`. -/
theorem oddShiftSingularFactor_fifteen : oddShiftSingularFactor 15 = 8 / 3 := by
  rw [show (15 : ℕ) = 3 * 5 by rfl, oddShiftSingularFactor_mul_of_coprime (by decide),
    oddShiftSingularFactor_prime_of_two_lt Nat.prime_three (by decide),
    oddShiftSingularFactor_prime_of_two_lt (by norm_num : Nat.Prime 5) (by decide)]; norm_num

/-- Concrete trivial-shift witness: `Nat.oddShiftSingularFactor 8 = 1`. -/
theorem oddShiftSingularFactor_eight : oddShiftSingularFactor 8 = 1 := by
  simpa using oddShiftSingularFactor_two_pow 3

private noncomputable def twoFormWeight (S : Finset ℕ) (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, if p ∈ S then 1 / ((p : ℝ) - 1) else 2 / ((p : ℝ) - 2)

private lemma sum_twoFormWeight_insert_le {P q : ℕ} {z : ℝ} (hP : Squarefree P) (hP2 : ¬ 2 ∣ P)
    (hq_pr : q.Prime) (hq2 : 2 < q) {S : Finset ℕ} (hqS : q ∉ S) :
    let Dz := P.divisors.filter fun d : ℕ ↦ (d : ℝ) < z
    ∑ d ∈ Dz, twoFormWeight S d ≤
      (((q : ℝ) - 1) / ((q : ℝ) - 2)) * ∑ d ∈ Dz, twoFormWeight (insert q S) d := by
  classical
  dsimp only; let W := twoFormWeight; let Dz := P.divisors.filter fun d : ℕ ↦ (d : ℝ) < z
  let D₀ := Dz.filter (¬ q ∣ ·); let D₁ := Dz.filter (q ∣ ·); let D₁' := D₁.image (· / q)
  have hD₁_pf : ∀ d ∈ D₁, ¬ q ∣ d / q ∧ d.primeFactors = insert q (d / q).primeFactors ∧
      q ∉ (d / q).primeFactors := fun d hd ↦ by
    have hqd := (mem_filter.mp hd).2
    have hdP := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_filter.mp hd).1).1
    have hq_ndvd : ¬ q ∣ d / q := fun hqu ↦ hq_pr.ne_one (isUnit_iff_eq_one.mp
      ((hP.squarefree_of_dvd hdP) q (by
        simpa [sq, Nat.mul_div_cancel' hqd] using Nat.mul_dvd_mul_left q hqu)))
    exact ⟨hq_ndvd, by
      conv_lhs => rw [← Nat.mul_div_cancel' hqd]
      rw [(hq_pr.coprime_iff_not_dvd.mpr hq_ndvd).primeFactors_mul, hq_pr.primeFactors,
        singleton_union], fun h ↦ hq_ndvd (Nat.dvd_of_mem_primeFactors h)⟩
  have hsub : D₁' ⊆ D₀ := fun u hu ↦ by
    rcases mem_image.mp hu with ⟨d, hd, rfl⟩; have hdDz := (mem_filter.mp hd).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd
      (mem_filter.mp hd).2).trans (Nat.dvd_of_mem_divisors (mem_filter.mp hdDz).1), hP.ne_zero⟩,
      (by exact_mod_cast Nat.div_le_self d q : ((d / q : ℕ) : ℝ) ≤ d).trans_lt
        (mem_filter.mp hdDz).2⟩, (hD₁_pf d hd).1⟩
  have hinj : Set.InjOn (· / q) ↑D₁ := fun d₁ hd₁ d₂ hd₂ heq ↦ by
    dsimp only at heq
    rw [← Nat.mul_div_cancel' (mem_filter.mp (mem_coe.mp hd₁)).2,
      ← Nat.mul_div_cancel' (mem_filter.mp (mem_coe.mp hd₂)).2, heq]
  have hD₀_eq : ∑ u ∈ D₀, W S u = ∑ u ∈ D₀, W (insert q S) u :=
    sum_congr rfl fun u hu ↦ prod_congr rfl fun p hp ↦ by
      have hpq : p ≠ q := fun h ↦ (mem_filter.mp hu).2 (h ▸ Nat.dvd_of_mem_primeFactors hp)
      by_cases hpS : p ∈ S <;> simp [hpS, hpq]
  have hD₁_eval : ∀ T : Finset ℕ, (T = S ∨ T = insert q S) → ∑ d ∈ D₁, W T d =
      (if q ∈ T then 1 / ((q : ℝ) - 1) else 2 / ((q : ℝ) - 2)) *
        ∑ u ∈ D₁', W (insert q S) u := fun T hT ↦ by
    rw [mul_sum, sum_image hinj]; refine sum_congr rfl fun d hd ↦ ?_
    obtain ⟨_, hpf, hqu⟩ := hD₁_pf d hd; dsimp only [W, twoFormWeight]; rw [hpf, prod_insert hqu]
    refine congrArg _ (prod_congr rfl fun p hp ↦ ?_); have hpq : p ≠ q := fun h ↦ hqu (h ▸ hp)
    rcases hT with hTS | hTS
    · rw [hTS]; by_cases hpS : p ∈ S <;> simp [hpS, hpq]
    · rw [hTS]
  let A := ∑ u ∈ D₁', W (insert q S) u; let B := ∑ u ∈ D₀ \ D₁', W (insert q S) u
  have hB_nn : 0 ≤ B := sum_nonneg fun u hu ↦ prod_nonneg fun p hp ↦ by
    have huP := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_filter.mp (sdiff_subset hu)).1).1
    have hp_ne2 : p ≠ 2 := fun h ↦ hP2 (h ▸ (Nat.dvd_of_mem_primeFactors hp).trans huP)
    have hp3 : (3 : ℝ) ≤ p := by
      exact_mod_cast (by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega : 3 ≤ p)
    split_ifs <;> exact div_nonneg (by norm_num) (by linarith only [hp3])
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq2
  have hidA : 2 / ((q : ℝ) - 2) * A + A =
      (((q : ℝ) - 1) / ((q : ℝ) - 2)) * (1 / ((q : ℝ) - 1) * A + A) := by
    field_simp [show (q : ℝ) - 1 ≠ 0 by linarith only [hq3],
      show (q : ℝ) - 2 ≠ 0 by linarith only [hq3]]; ring
  have hD₁_S := hD₁_eval S (Or.inl rfl); simp only [hqS, ↓reduceIte] at hD₁_S
  have hD₁_ins := hD₁_eval (insert q S) (Or.inr rfl)
  simp only [mem_insert, true_or, ↓reduceIte] at hD₁_ins
  rw [(sum_filter_add_sum_filter_not Dz (q ∣ ·) (W S)).symm,
    (sum_filter_add_sum_filter_not Dz (q ∣ ·) (W (insert q S))).symm, hD₀_eq, hD₁_S, hD₁_ins,
    ← sum_sdiff hsub]
  change 2 / ((q : ℝ) - 2) * A + (B + A) ≤
    (((q : ℝ) - 1) / ((q : ℝ) - 2)) * (1 / ((q : ℝ) - 1) * A + (B + A))
  linarith only [hidA, (mul_le_mul_of_nonneg_right (one_le_oddShift_term hq2) hB_nn).trans_eq'
    (one_mul B)]

/-- Shared dimension-two Selberg denominator lower bound with odd-prime singular factor. -/
theorem exists_selberg_two_form_singular_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ {P : ℕ}, Squarefree P → ¬ 2 ∣ P →
      ∀ {z : ℝ}, 1 ≤ z → (∀ p : ℕ, p.Prime → (p : ℝ) < z → 2 < p → p ∣ P) →
      c * (Real.log z) ^ 2 ≤
        oddShiftSingularFactor n *
          ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z),
            ∏ p ∈ d.primeFactors,
              (if p ∣ n then 1 / ((p : ℝ) - 1) else 2 / ((p : ℝ) - 2)) := by
  classical
  obtain ⟨c, hc, hlow⟩ := hasSelbergPrimeDensity_two_div_nat.exists_pos_mul_log_sq_le_sum_selberg
    (by simp [Nat.prime_two] : ∀ p ∈ ({2} : Finset ℕ), p.Prime)
  refine ⟨c, hc, fun {n} hn {P} hP hP2 {z} hz hPz ↦ ?_⟩
  let Dz := P.divisors.filter fun d : ℕ ↦ (d : ℝ) < z
  have hh₂ : ∀ d : ℕ, d ∣ P →
      twoFormWeight ∅ d = ∏ p ∈ d.primeFactors, ((2 / (p : ℝ)) / (1 - 2 / (p : ℝ))) := fun d hdP ↦
    prod_congr rfl fun p hp ↦ by
      have hp_ne2 : p ≠ 2 := fun h ↦ hP2 (h ▸ (Nat.dvd_of_mem_primeFactors hp).trans hdP)
      have hp3 : (3 : ℝ) ≤ p := by
        exact_mod_cast (by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega : 3 ≤ p)
      simp only [notMem_empty, ↓reduceIte]
      field_simp [show (p : ℝ) ≠ 0 by linarith only [hp3],
        show (p : ℝ) - 2 ≠ 0 by linarith only [hp3]]
  have hc_le := hlow hP (by simpa using hP2) hh₂ hz fun p hp hpz hpS ↦
    hPz p hp hpz (by have := hp.two_le; have := notMem_singleton.mp hpS; omega)
  have hind : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2 < p) → ∑ d ∈ Dz, twoFormWeight ∅ d ≤
      (∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2)) * ∑ d ∈ Dz, twoFormWeight S d := by
    intro S; induction S using Finset.induction with
    | empty => intro _; simp
    | @insert q S hqS ih =>
      intro hqS_pr; obtain ⟨hq_pr, hq2⟩ := hqS_pr q (mem_insert_self q S)
      have hS_pr : ∀ p ∈ S, p.Prime ∧ 2 < p := fun p hp ↦ hqS_pr p (mem_insert_of_mem hp)
      rw [prod_insert hqS]; exact (ih hS_pr).trans ((mul_le_mul_of_nonneg_left
        (sum_twoFormWeight_insert_le (z := z) hP hP2 hq_pr hq2 hqS) (prod_nonneg fun p hp ↦
          zero_le_one.trans (one_le_oddShift_term (hS_pr p hp).2))).trans_eq (by ring))
  let Sn := n.primeFactors.filter (2 < ·)
  have hSn_eq : ∑ d ∈ Dz, twoFormWeight Sn d = ∑ d ∈ Dz, ∏ p ∈ d.primeFactors,
      (if p ∣ n then 1 / ((p : ℝ) - 1) else 2 / ((p : ℝ) - 2)) :=
    sum_congr rfl fun d hd ↦ prod_congr rfl fun p hp ↦ by
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_ne2 : p ≠ 2 := fun h ↦ hP2 (h ▸ (Nat.dvd_of_mem_primeFactors hp).trans
        (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1))
      have hn0 : n ≠ 0 := by omega
      simp [Sn, Nat.mem_primeFactors, hp_pr, hn0, show 2 < p by have := hp_pr.two_le; omega]
  rw [oddShiftSingularFactor_def, ← hSn_eq]
  exact hc_le.trans (hind Sn fun p hp ↦
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)

private noncomputable def oddPrimesProd (z : ℕ) : ℕ := ∏ p ∈ (Icc 3 z).filter Nat.Prime, p

private lemma oddPrimesProd_spec (z : ℕ) :
    Squarefree (oddPrimesProd z) ∧ ¬ 2 ∣ oddPrimesProd z ∧
      (∀ p : ℕ, p.Prime → p ∣ oddPrimesProd z → 3 ≤ p ∧ p ≤ z) ∧
      (∀ p : ℕ, p.Prime → (p : ℝ) < (z : ℝ) → 2 < p → p ∣ oddPrimesProd z) := by
  have hsq := squarefree_prod_primes ((Icc 3 z).filter Nat.Prime) fun _ hp ↦ (mem_filter.mp hp).2
  have hdvd : ∀ p : ℕ, p.Prime → p ∣ oddPrimesProd z → 3 ≤ p ∧ p ≤ z := fun p hp hpP ↦ by
    rcases (hp.prime.dvd_finsetProd_iff id).mp hpP with ⟨r, hrS, hpr⟩
    rw [(((mem_filter.mp hrS).2.dvd_iff_eq hp.ne_one).mp hpr).symm]
    exact mem_Icc.mp (mem_filter.mp hrS).1
  refine ⟨hsq, fun h2 ↦ by have := (hdvd 2 Nat.prime_two h2).1; omega, hdvd, fun p hp hpz hp2 ↦
    dvd_prod_of_mem id (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp2, by exact_mod_cast hpz.le⟩, hp⟩)⟩

private lemma coprime_mul_oddPrimesProd {z p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpz : z < p) (hqz : z < q) : (p * q).Coprime (oddPrimesProd z) :=
  Nat.coprime_of_dvd fun r hr hr_pq hrP ↦ by
    have hrz := ((oddPrimesProd_spec z).2.2.1 r hr hrP).2
    rcases hr.dvd_mul.mp hr_pq with hrp | hrq
    · have := ((hp.dvd_iff_eq hr.ne_one).mp hrp).symm; omega
    · have := ((hq.dvd_iff_eq hr.ne_one).mp hrq).symm; omega

private lemma linearFormSolutionCount_two_eq {n : ℕ} {a₁ b₁ : ℤ} (ha₁ : a₁ = 1 ∨ a₁ = -1)
    (hb₁ : ∀ p : ℕ, p.Prime → 2 < p → ((p : ℤ) ∣ b₁ ↔ p ∣ n)) {p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) :
    Int.linearFormSolutionCount 2 ![1, a₁] ![0, b₁] p = if p ∣ n then 1 else 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩; have : Fact p.Prime := ⟨hp⟩
  rw [Int.linearFormSolutionCount_eq_card_zmod]
  have hset : (univ.filter fun x : ZMod p ↦
      ∏ i : Fin 2, ((![1, a₁] i : ZMod p) * x + (![0, b₁] i : ZMod p)) = 0) =
      {0, -((a₁ : ZMod p) * (b₁ : ZMod p))} := by
    ext x; simp only [mem_filter, mem_univ, true_and, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one, one_mul, Int.cast_zero,
      add_zero, _root_.mul_eq_zero, mem_insert, mem_singleton]
    refine or_congr_right ?_; rcases ha₁ with rfl | rfl
    · simp [add_eq_zero_iff_eq_neg]
    · simp [neg_add_eq_zero]
  have hdiv : -((a₁ : ZMod p) * (b₁ : ZMod p)) = 0 ↔ p ∣ n := by
    rw [neg_eq_zero, show ((a₁ : ZMod p) * (b₁ : ZMod p) = 0) ↔ (b₁ : ZMod p) = 0 by
      rcases ha₁ with rfl | rfl <;> simp, ZMod.intCast_zmod_eq_zero_iff_dvd, hb₁ p hp hp2]
  rw [hset]; split_ifs with hpn
  · rw [hdiv.mpr hpn, pair_eq_singleton, card_singleton]
  · exact card_pair fun h0 ↦ hpn (hdiv.mp h0.symm)

private lemma linearFormSolutionCount_two_bounds {n z : ℕ} {a₁ b₁ : ℤ} (ha₁ : a₁ = 1 ∨ a₁ = -1)
    (hb₁ : ∀ p : ℕ, p.Prime → 2 < p → ((p : ℤ) ∣ b₁ ↔ p ∣ n)) :
    let f := Int.linearFormSolutionCount 2 ![1, a₁] ![0, b₁]
    (∀ p, p.Prime → p ∣ oddPrimesProd z → 0 < f p) ∧
      (∀ p, p.Prime → p ∣ oddPrimesProd z → f p < p) := by
  refine ⟨fun p hp hP ↦ ?_, fun p hp hP ↦ ?_⟩ <;>
    (have hp3 := ((oddPrimesProd_spec z).2.2.1 p hp hP).1
     rw [linearFormSolutionCount_two_eq ha₁ hb₁ hp (by omega)]; split_ifs <;> omega)

private lemma linearFormsSiftedCount_two_big_le :
    ∃ C > 0, ∀ (n : ℕ), 1 ≤ n → ∀ (a₁ b₁ : ℤ), (a₁ = 1 ∨ a₁ = -1) →
      (∀ p : ℕ, p.Prime → 2 < p → ((p : ℤ) ∣ b₁ ↔ p ∣ n)) → ∀ (y : ℝ), Real.exp 30 ≤ y →
        let z : ℕ := ⌊y ^ (1 / 10 : ℝ)⌋₊
        (2 * (z : ℝ) + Int.linearFormsSiftedCount 2 ![1, a₁] ![0, b₁] y (oddPrimesProd z) : ℝ) ≤
          C * oddShiftSingularFactor n * (y / (Real.log y) ^ 2) := by
  obtain ⟨c, hc, hlow⟩ := exists_selberg_two_form_singular_lower
  refine ⟨400 / c + 3, by positivity, fun n hn a₁ b₁ ha₁ hb₁ y hy_big ↦ ?_⟩
  dsimp only; let z : ℕ := ⌊y ^ (1 / 10 : ℝ)⌋₊; let P := oddPrimesProd z
  let f := Int.linearFormSolutionCount 2 ![1, a₁] ![0, b₁]
  let L := Real.log y; let S := oddShiftSingularFactor n
  have hy_pos : 0 < y := (Real.exp_pos 30).trans_le hy_big
  have hL30 : 30 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 30) hy_big
  have hLpos : 0 < L := by linarith only [hL30]
  let r := y ^ (1 / 10 : ℝ); have hz_r : (z : ℝ) ≤ r := Nat.floor_le (by positivity)
  have hr_exp : r = Real.exp (L / 10) := by
    dsimp [r, L]; rw [Real.rpow_def_of_pos hy_pos]; congr 1; ring
  have hr4 : (4 : ℝ) ≤ r := by
    rw [hr_exp]; linarith only [hL30, Real.add_one_le_exp (L / 10)]
  have hz4 : 4 ≤ z := Nat.le_floor hr4
  have h1z : (1 : ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
  have hlogz_lb : L / 20 ≤ Real.log (z : ℝ) := by
    have hexp_eq : Real.exp (L / 20) * (Real.exp (L / 20) / 2) = r / 2 := by
      rw [hr_exp, mul_div_assoc', ← Real.exp_add]; ring_nf
    have hhalf_ge1 : 1 ≤ Real.exp (L / 20) / 2 := by
      linarith only [hL30, Real.add_one_le_exp (L / 20)]
    have hlt_floor : r < (z : ℝ) + 1 := Nat.lt_floor_add_one r
    have hhalf_le_z : r / 2 ≤ (z : ℝ) := by linarith only [hlt_floor, h1z]
    have hexp : Real.exp (L / 20) ≤ (z : ℝ) :=
      (le_mul_of_one_le_right (Real.exp_pos _).le hhalf_ge1).trans
        (hexp_eq.trans_le hhalf_le_z)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  obtain ⟨hP_sq, hP2, hP_bd, hP_mem⟩ := oddPrimesProd_spec z
  obtain ⟨hpos, hlt⟩ := linearFormSolutionCount_two_bounds (n := n) (z := z) ha₁ hb₁
  let s := Int.linearFormsBoundingSieve 2 ![1, a₁] ![0, b₁] y P hP_sq hpos hlt
  let D := P.divisors.filter (· ≤ z)
  have hsift : (Int.linearFormsSiftedCount 2 ![1, a₁] ![0, b₁] y P : ℝ) ≤
      y / s.selbergSum z + ∑ d₁ ∈ D, ∑ d₂ ∈ D, (f (d₁.lcm d₂) : ℝ) := by
    simpa [f, max_eq_left hy_pos.le] using Int.linearFormsSiftedCount_le_div_selbergSum_add 2
      ![1, a₁] ![0, b₁] y P hP_sq hpos hlt (by omega : 1 ≤ z)
  have hV_ge : c * (Real.log (z : ℝ)) ^ 2 ≤ S * s.selbergSum z := by
    refine (hlow hn hP_sq hP2 h1z hP_mem).trans
      (mul_le_mul_of_nonneg_left ?_ (oddShiftSingularFactor_pos n).le)
    rw [s.selbergSum_def, Int.linearFormsBoundingSieve_prodPrimes]
    refine (sum_le_sum fun d hd ↦ le_of_eq ?_).trans (sum_le_sum_of_subset_of_nonneg
      (fun d hd ↦ mem_filter.mpr ⟨(mem_filter.mp hd).1, (Nat.cast_lt.mp (mem_filter.mp hd).2).le⟩)
      fun d hd _ ↦ (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)).le)
    have hdP := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree (hP_sq.squarefree_of_dvd hdP)]
    rw [s.selbergTerms_isMultiplicative.map_prod_of_subset_primeFactors d d.primeFactors subset_rfl]
    refine (prod_congr rfl fun p hp ↦ ?_).symm; have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp3 := (hP_bd p hp_pr ((Nat.dvd_of_mem_primeFactors hp).trans hdP)).1
    have hnu : s.nu p = (if p ∣ n then (1 : ℝ) else 2) / (p : ℝ) := by
      simp only [s, Int.linearFormsBoundingSieve_nu, Int.linearFormNu_apply, hp_pr.ne_zero,
        ↓reduceIte, linearFormSolutionCount_two_eq ha₁ hb₁ hp_pr (by omega)]; split_ifs <;> simp
    rw [BoundingSieve.selbergTerms_apply, hp_pr.primeFactors, prod_singleton, hnu]
    have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    split_ifs <;> field_simp [show (p : ℝ) ≠ 0 by linarith only [hp3r],
      show (p : ℝ) - 1 ≠ 0 by linarith only [hp3r], show (p : ℝ) - 2 ≠ 0 by linarith only [hp3r]]
  have hmain_le : y / s.selbergSum z ≤ (400 / c) * S * (y / L ^ 2) := by
    have hden : (c / 400) * L ^ 2 ≤ S * s.selbergSum z := by
      linarith only [mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity : 0 ≤ L / 20) hlogz_lb 2) hc.le, hV_ge]
    rw [div_le_iff₀ (zero_lt_one.trans_le (s.one_le_selbergSum (by omega)))]
    exact ((mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ y / ((c / 400) * L ^ 2))).trans_eq'
      (by field_simp [hc.ne', hLpos.ne'])).trans_eq (by field_simp [hc.ne', hLpos.ne'])
  have hrem_le : ∑ d₁ ∈ D, ∑ d₂ ∈ D, (f (d₁.lcm d₂) : ℝ) ≤ (z : ℝ) ^ 4 := by
    have hD_nat : D.card ≤ z := (card_le_card (t := Icc 1 z) fun d hd ↦
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩).trans
      (by rw [Nat.card_Icc]; omega)
    have hD : (D.card : ℝ) ≤ z := by exact_mod_cast hD_nat
    have hinner : ∀ d₁ ∈ D, ∑ d₂ ∈ D, (f (d₁.lcm d₂) : ℝ) ≤ (z : ℝ) ^ 3 := fun d₁ hd₁ ↦ by
      have hterm : ∀ d₂ ∈ D, (f (d₁.lcm d₂) : ℝ) ≤ (z : ℝ) ^ 2 := fun d₂ hd₂ ↦ by
        have hsol : f (d₁.lcm d₂) ≤ z ^ 2 := by
          have h1 : f (d₁.lcm d₂) ≤ d₁.lcm d₂ := by
            dsimp [f]; rw [Int.linearFormSolutionCount_def]
            exact (card_filter_le _ _).trans (by simp)
          have h2 : d₁.lcm d₂ ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors
            (mem_filter.mp hd₁).1) (Nat.pos_of_mem_divisors (mem_filter.mp hd₂).1))
            (Nat.lcm_dvd_mul d₁ d₂)
          exact h1.trans (h2.trans ((Nat.mul_le_mul (mem_filter.mp hd₁).2
            (mem_filter.mp hd₂).2).trans_eq (sq z).symm))
        exact_mod_cast hsol
      refine (sum_le_sum hterm).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hD (sq_nonneg _)).trans_eq (by ring)
    refine (sum_le_sum hinner).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hD (by positivity)).trans_eq (by ring)
  have hz4_le : (z : ℝ) ^ 4 ≤ y ^ (2 / 5 : ℝ) := (pow_le_pow_left₀ (Nat.cast_nonneg z) hz_r 4
    ).trans_eq (by rw [hr_exp, ← Real.exp_nat_mul, Real.rpow_def_of_pos hy_pos]; congr 1; ring)
  have hy25_le : y ^ (2 / 5 : ℝ) ≤ y / L ^ 2 := by
    have hu3 := Real.pow_div_factorial_le_exp ((3 / 5 : ℝ) * L) (by positivity) 3
    rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num] at hu3; rw [le_div_iff₀ (pow_pos hLpos 2)]
    exact (mul_le_mul_of_nonneg_left ((by nlinarith only [hL30] :
      L ^ 2 ≤ ((3 / 5 : ℝ) * L) ^ 3 / 6).trans hu3) (Real.rpow_nonneg hy_pos.le _)).trans_eq (by
        dsimp [L]; rw [Real.rpow_def_of_pos hy_pos, ← Real.exp_add]; ring_nf
        exact Real.exp_log hy_pos)
  have h3_le : (3 : ℝ) * (y / L ^ 2) ≤ 3 * S * (y / L ^ 2) := by
    nlinarith only [one_le_oddShiftSingularFactor n, show (0 : ℝ) ≤ y / L ^ 2 by positivity]
  linarith only [hsift, hrem_le, hz4_le, le_self_pow₀ h1z (by decide : 4 ≠ 0), hmain_le,
    mul_le_mul_of_nonneg_left hy25_le (by norm_num : (0 : ℝ) ≤ 3), h3_le,
    show (400 / c + 3) * S * (y / L ^ 2) = 3 * S * (y / L ^ 2) + (400 / c) * S * (y / L ^ 2) by
      ring]

private lemma exists_linearFormsSiftedCount_two_le :
    ∃ C > 0, ∀ (n : ℕ), 1 ≤ n → ∀ (a₁ b₁ : ℤ), (a₁ = 1 ∨ a₁ = -1) →
      (∀ p : ℕ, p.Prime → 2 < p → ((p : ℤ) ∣ b₁ ↔ p ∣ n)) → ∀ (y : ℝ), 3 ≤ y →
        let z : ℕ := ⌊y ^ (1 / 10 : ℝ)⌋₊
        (2 * (z : ℝ) + Int.linearFormsSiftedCount 2 ![1, a₁] ![0, b₁] y (oddPrimesProd z) : ℝ) ≤
          C * oddShiftSingularFactor n * (y / (Real.log y) ^ 2) := by
  obtain ⟨C₁, hC₁, hbig⟩ := linearFormsSiftedCount_two_big_le
  refine ⟨max 2700 C₁, by positivity, fun n hn a₁ b₁ ha₁ hb₁ y hy ↦ ?_⟩
  dsimp only; let z : ℕ := ⌊y ^ (1 / 10 : ℝ)⌋₊; let L := Real.log y; let P := oddPrimesProd z
  have hy_pos : 0 < y := by linarith only [hy]
  have hlog3 : 1 ≤ L := by
    simpa [L] using Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hy)
  have hLpos : 0 < L := by linarith only [hlog3]
  have hdiv_nn : 0 ≤ y / L ^ 2 := div_nonneg hy_pos.le (sq_nonneg _)
  by_cases hy_big : Real.exp 30 ≤ y
  · exact (hbig n hn a₁ b₁ ha₁ hb₁ y hy_big).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (oddShiftSingularFactor_pos n).le) hdiv_nn)
  · have hL30 : L ≤ 30 := by simpa [L] using (Real.log_lt_log hy_pos (not_le.mp hy_big)).le
    have hzr : (z : ℝ) ≤ y := (Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hy] : (1 : ℝ) ≤ y)
        (by norm_num : (1 / 10 : ℝ) ≤ 1)).trans_eq (Real.rpow_one y))
    have hsift_y : (Int.linearFormsSiftedCount 2 ![1, a₁] ![0, b₁] y P : ℝ) ≤ y := by
      rw [Int.linearFormsSiftedCount_def]
      exact (by exact_mod_cast (card_filter_le _ _).trans (by simp) : _ ≤ (⌊y⌋₊ : ℝ)).trans
        (Nat.floor_le hy_pos.le)
    have hL2 : L ^ 2 ≤ 900 := (pow_le_pow_left₀ hLpos.le hL30 2).trans_eq (by norm_num)
    have h3y : 3 * y ≤ 2700 * (y / L ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (pow_pos hLpos 2)]
      nlinarith only [hy_pos, hL2]
    linarith only [hzr, hsift_y, h3y, mul_le_mul_of_nonneg_right ((le_max_left (2700 : ℝ) C₁).trans
      (le_mul_of_one_le_right (by positivity) (one_le_oddShiftSingularFactor n))) hdiv_nn]

/-- Unconditional Selberg upper bound for general $h$-shift prime pairs: there exists $C > 0$
such that $\Pi_h(x) \le C\,\mathfrak{S}_{\mathrm{odd}}(h)\,\frac{x}{(\log x)^2}$ for even $h \ge 2$
and $x \ge 3$. -/
theorem exists_primeShiftCount_le :
    ∃ C > 0, ∀ (h : ℕ) (x : ℝ), Even h → 2 ≤ h → 3 ≤ x →
      (primeShiftCount h x : ℝ) ≤ C * oddShiftSingularFactor h * (x / (Real.log x) ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_linearFormsSiftedCount_two_le
  refine ⟨C, hC, fun h x _hh hh hx ↦ ?_⟩; let z : ℕ := ⌊x ^ (1 / 10 : ℝ)⌋₊; let P := oddPrimesProd z
  have hred : primeShiftCount h x ≤
      2 * z + Int.linearFormsSiftedCount 2 ![1, 1] ![0, (h : ℤ)] x P := by
    rw [primeShiftCount_def, Int.linearFormsSiftedCount_def]
    refine (card_le_card (t := Icc 1 z ∪ (Icc 1 ⌊x⌋₊).filter fun p : ℕ ↦
          (∏ i : Fin 2, (![1, 1] i * (p : ℤ) + ![0, (h : ℤ)] i)).natAbs.gcd P = 1)
        fun p hp ↦ ?_).trans ((card_union_le _ _).trans (Nat.add_le_add (by simp; omega) le_rfl))
    rcases mem_filter.mp hp with ⟨hpI, hp1, hp2⟩; by_cases hpz : p ≤ z
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp hpI).1, hpz⟩)
    · refine mem_union_right _ (mem_filter.mpr ⟨hpI, ?_⟩)
      rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, add_zero, ← Int.natCast_add, ← Int.natCast_mul,
        Int.natAbs_natCast]
      exact coprime_mul_oddPrimesProd hp1 hp2 (not_le.mp hpz) (by omega)
  exact (by exact_mod_cast hred : (primeShiftCount h x : ℝ) ≤ _).trans
    (hbound h (by omega) 1 (h : ℤ) (Or.inl rfl) (fun p _ _ ↦ Int.natCast_dvd_natCast) x hx)

/-- Unconditional Selberg upper bound for twin primes
$\pi_2(x) \le C\,x / (\log x)^2$ ($x \ge 3$). -/
theorem exists_twin_prime_count_le :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x →
      (Nat.count PaperLib.Nat.IsLowerTwinPrime (⌊x⌋₊ + 1) : ℝ) ≤ C * (x / (Real.log x) ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_primeShiftCount_le; refine ⟨C, hC, fun x hx ↦ ?_⟩
  have h := hbound 2 x even_two le_rfl hx
  rwa [primeShiftCount_two_eq_count_isLowerTwinPrime, oddShiftSingularFactor_two, mul_one] at h

/-- **Brun's theorem**: the reciprocal sum over lower twin primes converges in $\mathbb{R}$. -/
theorem summable_inv_isLowerTwinPrime :
    Summable (fun p : ℕ ↦ if PaperLib.Nat.IsLowerTwinPrime p then (p : ℝ)⁻¹ else 0) := by
  let f : ℕ → ℝ := fun p ↦ if PaperLib.Nat.IsLowerTwinPrime p then (p : ℝ)⁻¹ else 0
  have hf_nn : ∀ p, 0 ≤ f p := fun p ↦ by dsimp [f]; split_ifs <;> positivity
  obtain ⟨C, hC, hcount⟩ := exists_twin_prime_count_le
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  refine summable_of_sum_range_le (c := 8 + 2 * C / (3 * (Real.log 2) ^ 2)) hf_nn fun N ↦ ?_
  have hsub : Finset.range N ⊆ Finset.range 8 ∪
      (Finset.range N).biUnion (fun k ↦ Finset.Ico (2 ^ (k + 3)) (2 ^ (k + 4))) := by
    intro p hp; rw [Finset.mem_range] at hp
    by_cases hp8 : p < 8
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hp8)
    · push Not at hp8
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Nat.log 2 p - 3, ?_, ?_⟩)
      · have h2p : 3 ≤ Nat.log 2 p :=
          (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (by simpa using hp8)
        have hlt : Nat.log 2 p - 3 + 3 < N + 3 := by
          refine (Nat.pow_lt_pow_iff_right one_lt_two).mp ?_
          rw [Nat.sub_add_cancel h2p]
          exact (Nat.pow_log_le_self 2 (by omega)).trans_lt
            (hp.trans (Nat.lt_pow_self one_lt_two |>.trans_le
              (Nat.pow_le_pow_right two_pos (by omega))))
        exact Finset.mem_range.mpr (by omega)
      · have h2p : 3 ≤ Nat.log 2 p :=
          (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (by simpa using hp8)
        rw [Finset.mem_Ico, Nat.sub_add_cancel h2p, show Nat.log 2 p - 3 + 4 = Nat.log 2 p + 1 by
          omega]
        exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self one_lt_two p⟩
  have hhead : ∑ p ∈ Finset.range 8, f p ≤ 8 :=
    (Finset.sum_le_sum fun p _ ↦ by
      dsimp [f]; split_ifs with hp
      · exact inv_le_one_of_one_le₀ (by exact_mod_cast (by have := hp.three_le; omega : 1 ≤ p))
      · exact zero_le_one).trans_eq (by simp)
  have hblock : ∀ k : ℕ, ∑ p ∈ Finset.Ico (2 ^ (k + 3)) (2 ^ (k + 4)), f p ≤
      2 * C / (Real.log 2) ^ 2 * (((k + 3 : ℕ) : ℝ)⁻¹ - ((k + 4 : ℕ) : ℝ)⁻¹) := fun k ↦ by
    let S := (Finset.Ico (2 ^ (k + 3)) (2 ^ (k + 4))).filter PaperLib.Nat.IsLowerTwinPrime
    have hsum_eq : ∑ p ∈ Finset.Ico (2 ^ (k + 3)) (2 ^ (k + 4)), f p =
        ∑ p ∈ S, (p : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
    have hcard : (S.card : ℝ) ≤ C * ((2 ^ (k + 4) : ℝ) / (Real.log (2 ^ (k + 4) : ℝ)) ^ 2) := by
      have hsubS : S ⊆
          (Finset.range (⌊(2 ^ (k + 4) : ℝ)⌋₊ + 1)).filter PaperLib.Nat.IsLowerTwinPrime := by
        intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpI, hpT⟩
        have hlt : p < 2 ^ (k + 4) := (Finset.mem_Ico.mp hpI).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hpT⟩
        have hfl : ⌊(2 ^ (k + 4) : ℝ)⌋₊ = 2 ^ (k + 4) := by exact_mod_cast Nat.floor_natCast _
        omega
      have hS_le : S.card ≤ Nat.count PaperLib.Nat.IsLowerTwinPrime (⌊(2 ^ (k + 4) : ℝ)⌋₊ + 1) := by
        rw [Nat.count_eq_card_filter_range]
        exact Finset.card_le_card hsubS
      refine (Nat.cast_le.mpr hS_le).trans ?_
      refine hcount (2 ^ (k + 4) : ℝ) ?_
      have h16 : (16 : ℕ) ≤ 2 ^ (k + 4) := by
        simpa using Nat.pow_le_pow_right two_pos (by omega : 4 ≤ k + 4)
      exact_mod_cast (by omega : 3 ≤ 2 ^ (k + 4))
    have hterm : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ (S.card : ℝ) * ((2 ^ (k + 3) : ℝ))⁻¹ := by
      refine (Finset.sum_le_sum fun p hp ↦ ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
      have hp_ge : (2 ^ (k + 3) : ℝ) ≤ (p : ℝ) := by
        simpa using (Nat.cast_le (α := ℝ)).mpr
          (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      exact inv_anti₀ (by positivity) hp_ge
    have hpow_div : (2 ^ (k + 4) : ℝ) * ((2 ^ (k + 3) : ℝ))⁻¹ = 2 := by
      rw [show k + 4 = (k + 3) + 1 by omega, pow_succ]; field_simp
    have hlog_eq : Real.log ((2 ^ (k + 4) : ℝ)) = ((k + 4 : ℕ) : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
    have htele : ((k + 4 : ℕ) : ℝ) ^ (-2 : ℤ) ≤
        ((k + 3 : ℕ) : ℝ)⁻¹ - ((k + 4 : ℕ) : ℝ)⁻¹ := by
      have hk3 : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
      have hk4 : (0 : ℝ) < ((k + 4 : ℕ) : ℝ) := by positivity
      rw [zpow_neg, zpow_two, inv_sub_inv hk3.ne' hk4.ne', show ((k + 4 : ℕ) : ℝ) -
        ((k + 3 : ℕ) : ℝ) = 1 by push_cast; ring, one_div, inv_le_inv₀ (by positivity)
        (by positivity)]
      push_cast; nlinarith
    calc ∑ p ∈ Finset.Ico (2 ^ (k + 3)) (2 ^ (k + 4)), f p = ∑ p ∈ S, (p : ℝ)⁻¹ := hsum_eq
      _ ≤ (S.card : ℝ) * ((2 ^ (k + 3) : ℝ))⁻¹ := hterm
      _ ≤ C * ((2 ^ (k + 4) : ℝ) / (Real.log (2 ^ (k + 4) : ℝ)) ^ 2) *
            ((2 ^ (k + 3) : ℝ))⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * C / (Real.log 2) ^ 2 * ((k + 4 : ℕ) : ℝ) ^ (-2 : ℤ) := by
          rw [hlog_eq, mul_pow, zpow_neg, zpow_two]; linear_combination
            (C / (((k + 4 : ℕ) : ℝ) ^ 2 * (Real.log 2) ^ 2)) * hpow_div
      _ ≤ 2 * C / (Real.log 2) ^ 2 * (((k + 3 : ℕ) : ℝ)⁻¹ - ((k + 4 : ℕ) : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left htele (by positivity)
  have hsum_union : ∀ A B : Finset ℕ, ∑ p ∈ A ∪ B, f p ≤ ∑ p ∈ A, f p + ∑ p ∈ B, f p :=
    fun A B ↦ by
      have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
      have h2 : 0 ≤ ∑ p ∈ A ∩ B, f p := Finset.sum_nonneg fun p _ ↦ hf_nn p
      linarith only [h1, h2]
  have hbi : ∑ p ∈ (Finset.range N).biUnion
      (fun k ↦ Finset.Ico (2 ^ (k + 3)) (2 ^ (k + 4))), f p ≤
      2 * C / (3 * (Real.log 2) ^ 2) := by
    have hbi_le : ∀ T : Finset ℕ,
        ∑ p ∈ T.biUnion (fun k ↦ Finset.Ico (2 ^ (k + 3)) (2 ^ (k + 4))), f p ≤
          ∑ k ∈ T, ∑ p ∈ Finset.Ico (2 ^ (k + 3)) (2 ^ (k + 4)), f p := fun T ↦ by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert k T hk ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hk]
        calc ∑ p ∈ Finset.Ico (2 ^ (k + 3)) (2 ^ (k + 4)) ∪
              T.biUnion (fun k ↦ Finset.Ico (2 ^ (k + 3)) (2 ^ (k + 4))), f p
            ≤ ∑ p ∈ Finset.Ico (2 ^ (k + 3)) (2 ^ (k + 4)), f p +
                ∑ p ∈ T.biUnion (fun k ↦ Finset.Ico (2 ^ (k + 3)) (2 ^ (k + 4))), f p :=
              hsum_union _ _
          _ ≤ ∑ p ∈ Finset.Ico (2 ^ (k + 3)) (2 ^ (k + 4)), f p +
                ∑ k ∈ T, ∑ p ∈ Finset.Ico (2 ^ (k + 3)) (2 ^ (k + 4)), f p :=
              by linarith only [ih]
    refine (hbi_le (Finset.range N)).trans ((Finset.sum_le_sum fun k _ ↦ hblock k).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k : ℕ ↦ ((k + 3 : ℕ) : ℝ)⁻¹) N]
    have hsub_le : ((0 + 3 : ℕ) : ℝ)⁻¹ - ((N + 3 : ℕ) : ℝ)⁻¹ ≤ 1 / 3 := by
      have : (0 : ℝ) ≤ ((N + 3 : ℕ) : ℝ)⁻¹ := by positivity
      norm_num; linarith
    exact (mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans_eq (by ring)
  calc ∑ p ∈ Finset.range N, f p
      ≤ ∑ p ∈ Finset.range 8 ∪
          (Finset.range N).biUnion (fun k ↦ Finset.Ico (2 ^ (k + 3)) (2 ^ (k + 4))), f p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hf_nn p
    _ ≤ ∑ p ∈ Finset.range 8, f p +
          ∑ p ∈ (Finset.range N).biUnion (fun k ↦ Finset.Ico (2 ^ (k + 3)) (2 ^ (k + 4))), f p :=
          hsum_union _ _
    _ ≤ 8 + 2 * C / (3 * (Real.log 2) ^ 2) := by linarith only [hhead, hbi]

/-- **Positivity of Brun's twin-prime constant** (witnessed by $p = 3$). -/
theorem tsum_inv_isLowerTwinPrime_pos :
    0 < ∑' p : ℕ, if PaperLib.Nat.IsLowerTwinPrime p then (p : ℝ)⁻¹ else 0 :=
  summable_inv_isLowerTwinPrime.tsum_pos (fun p ↦ by split_ifs <;> positivity) 3
    (by rw [ite_eq_left PaperLib.Nat.isLowerTwinPrime_three]; norm_num)

end Nat

namespace Goldbach

open Finset (Icc mem_filter mem_Icc mem_image mem_union_left mem_union_right card_le_card
  card_union_le card_image_le)

/-- Unconditional Selberg singular-series upper bound for binary Goldbach representations:
$\mathrm{repCount}(2 N) \le C\,\mathfrak{S}_{\mathrm{odd}}(N)\,\frac{N}{(\log N)^2}$ ($N \ge 2$). -/
theorem exists_repCount_le :
    ∃ C > 0, ∀ N : ℕ, 2 ≤ N →
      (PaperLib.Goldbach.repCount (2 * N) : ℝ) ≤
        C * Nat.oddShiftSingularFactor N * ((N : ℝ) / (Real.log N) ^ 2) := by
  obtain ⟨C₀, hC₀, hbound⟩ := Nat.exists_linearFormsSiftedCount_two_le
  refine ⟨max 1 (2 * C₀), by positivity, fun N hN ↦ ?_⟩
  rcases eq_or_lt_of_le hN with rfl | hN3
  · rw [show 2 * 2 = 4 by rfl, PaperLib.Goldbach.repCount_four, Nat.oddShiftSingularFactor_two,
      mul_one, Nat.cast_one]
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
    have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos two_pos]
    have hdiv2 : 1 ≤ ((2 : ℕ) : ℝ) / (Real.log ((2 : ℕ) : ℝ)) ^ 2 := by
      rw [Nat.cast_ofNat]
      exact (one_le_div (sq_pos_of_pos hlog2_pos)).mpr (by nlinarith only [hlog2_pos, hlog2_le])
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hdiv2
  · let y : ℝ := (2 * N : ℝ); let z : ℕ := ⌊y ^ (1 / 10 : ℝ)⌋₊; let P := Nat.oddPrimesProd z
    have hy6 : 3 ≤ y := by dsimp [y]; exact_mod_cast (by omega : 3 ≤ 2 * N)
    have hred : PaperLib.Goldbach.repCount (2 * N) ≤
        2 * z + Int.linearFormsSiftedCount 2 ![1, -1] ![0, (2 * N : ℤ)] y P := by
      rw [PaperLib.Goldbach.repCount_def, Int.linearFormsSiftedCount_def]
      let S₁ := Icc 1 z; let S₂ := (Icc 1 z).image (2 * N - ·)
      let S₃ := (Icc 1 ⌊y⌋₊).filter fun p : ℕ ↦
        (∏ i : Fin 2, (![1, -1] i * (p : ℤ) + ![0, (2 * N : ℤ)] i)).natAbs.gcd P = 1
      have hsub : PaperLib.Goldbach.primesFinset (2 * N) ⊆ (S₁ ∪ S₂) ∪ S₃ := fun p hp ↦ by
        rcases PaperLib.Goldbach.mem_primesFinset_iff.mp hp with ⟨hp1, hp2⟩
        have hp_le :=
          PaperLib.Goldbach.le_of_mem_primes (PaperLib.Goldbach.mem_primes_iff.mpr ⟨hp1, hp2⟩)
        by_cases hpz : p ≤ z
        · exact mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨hp1.one_le, hpz⟩))
        · by_cases hqz : 2 * N - p ≤ z
          · exact mem_union_left _ (mem_union_right _
              (mem_image.mpr ⟨2 * N - p, mem_Icc.mpr ⟨hp2.one_le, hqz⟩, by omega⟩))
          · refine mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr
              ⟨hp1.one_le, Nat.le_floor (by dsimp [y]; exact_mod_cast hp_le)⟩, ?_⟩)
            rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, one_mul, add_zero, neg_mul]
            rw [show -(p : ℤ) + 2 * (N : ℤ) = ((2 * N - p : ℕ) : ℤ) by omega,
              ← Int.natCast_mul, Int.natAbs_natCast]
            exact Nat.coprime_mul_oddPrimesProd hp1 hp2 (not_le.mp hpz) (not_le.mp hqz)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le S₁ S₂).trans (by
          have hS2 := card_image_le (f := (2 * N - ·)) (s := Icc 1 z)
          simp only [S₁, S₂, Nat.card_Icc] at *; omega)) le_rfl))
    have hdiv_iff : ∀ p : ℕ, p.Prime → 2 < p → ((p : ℤ) ∣ (2 * N : ℤ) ↔ p ∣ N) := fun p hp _ ↦ by
      rw [show (2 * N : ℤ) = ((2 * N : ℕ) : ℤ) by push_cast; ring, Int.natCast_dvd_natCast]
      exact ⟨fun h ↦ (hp.dvd_mul.mp h).resolve_left (fun h2 ↦ by
        have := Nat.le_of_dvd (by decide) h2; omega), fun h ↦ h.trans (dvd_mul_left N 2)⟩
    have hmain := (by exact_mod_cast hred : (PaperLib.Goldbach.repCount (2 * N) : ℝ) ≤ _).trans
      (hbound N (by omega) (-1) (2 * N : ℤ) (Or.inr rfl) hdiv_iff y hy6)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hdiv_le : y / (Real.log y) ^ 2 ≤ 2 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlogN_pos)
        (pow_le_pow_left₀ hlogN_pos.le (Real.log_le_log (by exact_mod_cast (by omega : 0 < N))
          (by dsimp [y]; linarith only [show (0 : ℝ) ≤ N by positivity])) 2)).trans_eq
        (by dsimp [y]; ring)
    have hfac_nn := (Nat.oddShiftSingularFactor_pos N).le
    exact hmain.trans (((mul_le_mul_of_nonneg_left hdiv_le (mul_nonneg hC₀.le hfac_nn)).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hfac_nn)
        (div_nonneg (Nat.cast_nonneg N) (sq_nonneg _))))

/-- Concrete Goldbach count witness: $\mathrm{repCount}(12) = 2$ (ordered $(5, 7)$ and $(7, 5)$). -/
theorem repCount_twelve : PaperLib.Goldbach.repCount 12 = 2 := by
  rw [PaperLib.Goldbach.repCount_def, PaperLib.Goldbach.primesFinset_def]; decide

end Goldbach
