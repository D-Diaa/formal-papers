module

public import PaperLib.NumberTheory.Analytic.PrimeExpSum
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Vinogradov's Ternary Singular Series and Circle Orthogonality

This module establishes the complex Farey major/minor arc dissection on $[0, 1]$, defines
Vinogradov's ternary prime singular-series terms $B(q, N) = \frac{\mu(q)^3}{\varphi(q)^3} c_q(N)$
and series $\mathfrak{S}_3(N) = \sum_{q=1}^\infty B(q, N)$ with vanishing at even $N$ and uniform
positivity $\frac{1}{2} < \mathrm{Re}(\mathfrak{S}_3(N))$ for odd $N$, and proves the circle
orthogonality identity for the weighted ternary Goldbach representation count $R_3(N)$.

## Main declarations

- `PaperLib.CircleMethod.integral_zero_one_eq_farey_decomp_complex`: complex $[0, 1]$ Farey
  major/minor arc integral dissection for continuous $1$-periodic functions.
- `PaperLib.CircleMethod.vinogradovSingularTerm`, `PaperLib.CircleMethod.vinogradovSingularSeries`:
  ternary prime singular-series terms and series, with Euler-product vanishing at even $N$
  (`PaperLib.CircleMethod.vinogradovSingularSeries_eq_zero_of_even`) and uniform lower bound
  (`PaperLib.CircleMethod.half_lt_vinogradovSingularSeries_of_odd`).
- `PaperLib.CircleMethod.vonMangoldtTernaryCount`,
  `PaperLib.CircleMethod.vonMangoldtTernaryCount_eq_integral`: weighted ternary Goldbach count
  $R_3(N)$ and its circle integral identity.
-/

public section

namespace PaperLib.CircleMethod

open _root_.CircleMethod

/-! ### Complex Farey major/minor arc dissection -/

private lemma setIntegral_majorArc_complex_eq {q a : ℕ} {K : ℝ} {g : ℝ → ℂ}
    (hq1 : 1 ≤ q) (ha : a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q))
    (hK2 : 2 < K) (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) :
    ∫ α in majorArc q a K, g α =
      ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)), g ((a : ℝ) / q + β) := by
  rw [Finset.mem_filter, Finset.mem_Icc] at ha; rcases ha with ⟨⟨ha1, haq⟩, hcop⟩
  by_cases hq_eq : q = 1
  · subst hq_eq
    obtain rfl : a = 1 := le_antisymm haq ha1; have hK_pos : 0 < K := by linarith
    have h1K_pos : 0 < 1 / K := one_div_pos.mpr hK_pos
    have hdisj : Disjoint (Set.Icc 0 (1 / K)) (Set.Ico (1 - 1 / K) 1) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        linarith [h₁.2, h₂.1, (one_div_lt_one_div hK_pos two_pos).mpr hK2]
    rw [majorArc_one_one_eq_union hK2, MeasureTheory.setIntegral_union hdisj measurableSet_Ico
      hg_cont.continuousOn.integrableOn_Icc
      (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)]
    have hI₁ : ∫ α in Set.Icc 0 (1 / K), g α = ∫ β in (0 : ℝ)..(1 / K), g (1 + β) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1K_pos.le]
      exact intervalIntegral.integral_congr fun β _ ↦ by simpa [add_comm] using (hg_per β).symm
    have hI₂ : ∫ α in Set.Ico (1 - 1 / K) 1, g α = ∫ β in (-(1 / K))..0, g (1 + β) := by
      rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : 1 - 1 / K ≤ 1),
        intervalIntegral.integral_comp_add_left g 1 (a := -(1 / K)) (b := 0)]
      simp [sub_eq_add_neg]
    rw [hI₁, hI₂, add_comm]; simp only [Nat.cast_one, div_one, one_mul]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hg_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      ((hg_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
  · have hq2 : 2 ≤ q := by omega
    have ha_lt : a < q := lt_of_le_of_ne haq (by rintro rfl; rw [Nat.coprime_self] at hcop; omega)
    have hrad_nn : 0 ≤ 1 / ((q : ℝ) * K) := by positivity
    rw [majorArc_eq_Icc hq2 ha1 ha_lt hK2.le, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_left g ((a : ℝ) / q)
        (a := -(1 / ((q : ℝ) * K))) (b := 1 / ((q : ℝ) * K)), sub_eq_add_neg]

/-- Farey major/minor arc integral dissection for continuous $1$-periodic complex-valued
functions on $[0, 1]$ whenever $K > 2Q$. -/
theorem integral_zero_one_eq_farey_decomp_complex {Q : ℕ} {K : ℝ} {g : ℝ → ℂ}
    (hK : 2 * (Q : ℝ) < K) (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) :
    ∫ α in (0 : ℝ)..1, g α =
      (∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)), g ((a : ℝ) / q + β)) +
      ∫ α in minorArcs Q K, g α := by
  have hint_Ico : MeasureTheory.IntegrableOn g (Set.Ico 0 1) :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  rw [intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Ico_eq_integral_Ioc, ← majorArcUnion_union_minorArcs Q K,
    MeasureTheory.setIntegral_union (disjoint_majorArcUnion_minorArcs Q K)
      (measurableSet_minorArcs Q K)
      (hint_Ico.mono_set (majorArcUnion_subset_Ico Q K))
      (hint_Ico.mono_set (minorArcs_subset_Ico Q K))]
  congr 1
  set idx : Finset (Σ _q : ℕ, ℕ) :=
    (Finset.Icc 1 Q).sigma fun q ↦ (Finset.Icc 1 q).filter (Nat.Coprime · q)
  have hunion_eq : majorArcUnion Q K = ⋃ p ∈ idx, majorArc p.1 p.2 K := by
    ext α; rw [mem_majorArcUnion_iff]
    simp only [idx, Set.mem_iUnion, Finset.mem_sigma, Finset.mem_filter, Sigma.exists]
    exact ⟨fun ⟨q, hq, a, ha, hcop, hα⟩ ↦ ⟨q, a, ⟨hq, ha, hcop⟩, hα⟩,
      fun ⟨q, a, ⟨hq, ha, hcop⟩, hα⟩ ↦ ⟨q, hq, a, ha, hcop, hα⟩⟩
  have hdisj : Set.Pairwise (idx : Set (Σ _q : ℕ, ℕ))
      (Function.onFun Disjoint fun p ↦ majorArc p.1 p.2 K) := by
    intro p₁ hp₁ p₂ hp₂ hne
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, idx] at hp₁ hp₂
    exact disjoint_majorArc hp₁.1 hp₂.1 hp₁.2.1 hp₂.2.1 hp₁.2.2 hp₂.2.2 hK fun hprod ↦
      hne (Sigma.ext (Prod.mk.inj hprod).1 (heq_of_eq (Prod.mk.inj hprod).2))
  rw [hunion_eq, MeasureTheory.integral_biUnion_finset idx
      (fun p _ ↦ measurableSet_majorArc p.1 p.2 K) hdisj
      (fun p _ ↦ hint_Ico.mono_set (majorArc_subset_Ico p.1 p.2 K)), Finset.sum_sigma]
  refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_Icc] at hq; have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hq.1.trans hq.2
  exact setIntegral_majorArc_complex_eq hq.1 ha (by linarith) hg_cont hg_per

/-! ### Vinogradov's singular series -/

/-- The $q$-th term $B(q, N) = \frac{\mu(q)^3}{\varphi(q)^3} c_q(N)$ in Vinogradov's ternary
prime singular series. -/
noncomputable def vinogradovSingularTerm (q N : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℂ) ^ 3 / (q.totient : ℂ) ^ 3) *
    (ZMod.intRamanujanSum q (N : ℤ) : ℂ)

/-- Defining equation for `PaperLib.CircleMethod.vinogradovSingularTerm`. -/
theorem vinogradovSingularTerm_def (q N : ℕ) :
    vinogradovSingularTerm q N =
      ((ArithmeticFunction.moebius q : ℂ) ^ 3 / (q.totient : ℂ) ^ 3) *
        (ZMod.intRamanujanSum q (N : ℤ) : ℂ) := by rfl

/-- Vinogradov's singular series $\mathfrak{S}_3(N) = \sum_{q=1}^\infty B(q, N)$ for the
ternary Goldbach problem. -/
noncomputable def vinogradovSingularSeries (N : ℕ) : ℂ :=
  ∑' q : ℕ, vinogradovSingularTerm q N

/-- Defining equation for `PaperLib.CircleMethod.vinogradovSingularSeries`. -/
theorem vinogradovSingularSeries_def (N : ℕ) :
    vinogradovSingularSeries N = ∑' q : ℕ, vinogradovSingularTerm q N := by rfl

/-- At modulus $q = 0$, `PaperLib.CircleMethod.vinogradovSingularTerm` vanishes. -/
@[simp]
theorem vinogradovSingularTerm_zero_mod (N : ℕ) :
    vinogradovSingularTerm 0 N = 0 := by
  simp [vinogradovSingularTerm_def]

/-- At modulus $q = 1$, `PaperLib.CircleMethod.vinogradovSingularTerm 1 N` equals $1$. -/
@[simp]
theorem vinogradovSingularTerm_one (N : ℕ) :
    vinogradovSingularTerm 1 N = 1 := by
  simp [vinogradovSingularTerm_def]

private lemma vinogradovSingularTerm_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) (N : ℕ) :
    vinogradovSingularTerm (m * n) N =
      vinogradovSingularTerm m N * vinogradovSingularTerm n N := by
  simp only [vinogradovSingularTerm_def,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    Nat.totient_mul hcop, ZMod.intRamanujanSum_mul_of_coprime hcop]
  push_cast
  ring

/-- Reality of `PaperLib.CircleMethod.vinogradovSingularTerm q N`: its imaginary part vanishes. -/
@[simp]
theorem vinogradovSingularTerm_im_eq_zero (q N : ℕ) :
    (vinogradovSingularTerm q N).im = 0 := by
  have hreal : vinogradovSingularTerm q N =
      Complex.ofReal (((ArithmeticFunction.moebius q : ℝ) ^ 3 / (q.totient : ℝ) ^ 3) *
        (ZMod.intRamanujanSum q (N : ℤ) : ℝ)) := by
    rw [vinogradovSingularTerm_def]
    simp [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
  rw [hreal, Complex.ofReal_im]

private lemma squarefree_cube_le_sixteen_totient_pow_four {q : ℕ} (hq : Squarefree q) :
    q ^ 3 ≤ 16 * q.totient ^ 4 := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hprod_q : q = ∏ p ∈ q.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hq).symm
  have hprod_phi : q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, ← hprod_q,
      Nat.div_self (Nat.pos_of_ne_zero hq0), one_mul]
  let w : ℕ → ℕ := fun p ↦ if p = 2 then 8 else if p = 3 then 2 else 1
  have hprime_bound : ∀ p ∈ q.primeFactors, p ^ 3 ≤ w p * (p - 1) ^ 4 := fun p hp ↦ by
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    dsimp [w]; split_ifs with h2 h3
    · subst h2; norm_num
    · subst h3; norm_num
    · have h4 : p ≠ 4 := fun h ↦ by subst h; exact absurd hp_prime (by decide)
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (by have := hp_prime.two_le; omega : 5 ≤ p)
      have hid : (4 + r) ^ 4 =
          (5 + r) ^ 3 + (131 + 181 * r + 81 * r ^ 2 + 15 * r ^ 3 + r ^ 4) := by ring
      rw [show 5 + r - 1 = 4 + r by omega, one_mul]; omega
  have hprod_w : ∏ p ∈ q.primeFactors, w p ≤ 16 := by
    have hsub : q.primeFactors.filter (fun p ↦ w p ≠ 1) ⊆ ({2, 3} : Finset ℕ) := fun p hp ↦ by
      have hw := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra h; push Not at h; simp [w, h.1, h.2] at hw
    have hw1 : ∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ w p ≠ 1), w p = 1 :=
      Finset.prod_eq_one fun p hp ↦ by simpa using (Finset.mem_filter.mp hp).2
    rw [← Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p ↦ w p ≠ 1), hw1, mul_one]
    calc ∏ p ∈ q.primeFactors.filter (fun p ↦ w p ≠ 1), w p
        ≤ ∏ p ∈ ({2, 3} : Finset ℕ), w p :=
          Finset.prod_le_prod_of_subset_of_one_le hsub fun p _ _ ↦ by dsimp [w]; split_ifs <;> omega
      _ = 16 := by norm_num [w]
  calc q ^ 3 = (∏ p ∈ q.primeFactors, p) ^ 3 := by rw [← hprod_q]
    _ = ∏ p ∈ q.primeFactors, p ^ 3 := (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ p ∈ q.primeFactors, (w p * (p - 1) ^ 4) := Finset.prod_le_prod hprime_bound
    _ = (∏ p ∈ q.primeFactors, w p) * q.totient ^ 4 := by
        rw [Finset.prod_mul_distrib, hprod_phi, Finset.prod_pow]
    _ ≤ 16 * q.totient ^ 4 := Nat.mul_le_mul_right _ hprod_w

/-- Uniform bound $|\mu(m)| \le 1$ on the Möbius function. -/
theorem abs_moebius_le_one (m : ℕ) : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
  by_cases hm : Squarefree m
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hm]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hm]; simp

/-- Decay bound $\|B(q, N)\| \le 4 q^{-3/2}$ on the ternary singular-series terms for $q \ge 1$. -/
theorem norm_vinogradovSingularTerm_le {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    ‖vinogradovSingularTerm q N‖ ≤ 4 / (q : ℝ) ^ (3 / 2 : ℝ) := by
  by_cases hsq : Squarefree q
  · have : NeZero q := ⟨by omega⟩
    have hphi_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have hmu_le : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := abs_moebius_le_one q
    have hram_le : |(ZMod.intRamanujanSum q (N : ℤ) : ℝ)| ≤ (q.totient : ℝ) := by
      rw [ZMod.intRamanujanSum_eq_holder, Int.cast_mul, Int.cast_natCast, abs_mul]
      have hmu2 : |(ArithmeticFunction.moebius (q / Int.gcd (N : ℤ) q) : ℝ)| ≤ 1 :=
        abs_moebius_le_one _
      have hnn : (0 : ℝ) ≤ ((q.totient / (q / Int.gcd (N : ℤ) q).totient : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      rw [abs_of_nonneg hnn]
      have hdiv_le : ((q.totient / (q / Int.gcd (N : ℤ) q).totient : ℕ) : ℝ) ≤ (q.totient : ℝ) := by
        exact_mod_cast Nat.div_le_self q.totient _
      nlinarith
    have hnorm_term : ‖vinogradovSingularTerm q N‖ ≤ 1 / (q.totient : ℝ) ^ 2 := by
      rw [vinogradovSingularTerm_def, norm_mul, norm_div, norm_pow, norm_pow,
        Complex.norm_intCast, Complex.norm_natCast, Complex.norm_intCast]
      have hmu3 : |(ArithmeticFunction.moebius q : ℝ)| ^ 3 ≤ 1 := by
        calc |(ArithmeticFunction.moebius q : ℝ)| ^ 3 ≤ 1 ^ 3 :=
              pow_le_pow_left₀ (abs_nonneg _) hmu_le 3
          _ = 1 := one_pow 3
      calc |(ArithmeticFunction.moebius q : ℝ)| ^ 3 / (q.totient : ℝ) ^ 3 *
              |(ZMod.intRamanujanSum q (N : ℤ) : ℝ)|
            ≤ 1 / (q.totient : ℝ) ^ 3 * (q.totient : ℝ) := by
              refine mul_le_mul (div_le_div_of_nonneg_right hmu3 (by positivity))
                hram_le (abs_nonneg _) (by positivity)
          _ = 1 / (q.totient : ℝ) ^ 2 := by field_simp [hphi_pos.ne']
    have hq_phi : (q : ℝ) ^ (3 / 2 : ℝ) ≤ 4 * (q.totient : ℝ) ^ 2 := by
      have hnat : ((q ^ 3 : ℕ) : ℝ) ≤ ((16 * q.totient ^ 4 : ℕ) : ℝ) := by
        exact_mod_cast squarefree_cube_le_sixteen_totient_pow_four hsq
      push_cast at hnat
      have hsqrt := Real.sqrt_le_sqrt hnat
      rw [show (16 : ℝ) * (q.totient : ℝ) ^ 4 = (4 * (q.totient : ℝ) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)] at hsqrt
      have hpow : (q : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt ((q : ℝ) ^ 3) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (q : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg q)]
        norm_num
      rwa [hpow]
    refine hnorm_term.trans ?_
    have hq_pos : (0 : ℝ) < (q : ℝ) ^ (3 / 2 : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) hq_pos]
    nlinarith
  · rw [vinogradovSingularTerm_def, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, zero_mul, norm_zero]
    positivity

private lemma summable_norm_vinogradovSingularTerm (N : ℕ) :
    Summable fun q : ℕ ↦ ‖vinogradovSingularTerm q N‖ := by
  have hbase : Summable fun q : ℕ ↦ 4 * ((q : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hbase
  rcases eq_or_ne q 0 with rfl | hq
  · simp [vinogradovSingularTerm_zero_mod]
  · simpa [div_eq_mul_inv] using norm_vinogradovSingularTerm_le (Nat.pos_of_ne_zero hq) N

/-- Reality of `PaperLib.CircleMethod.vinogradovSingularSeries N`: its imaginary part vanishes. -/
@[simp]
theorem vinogradovSingularSeries_im_eq_zero (N : ℕ) :
    (vinogradovSingularSeries N).im = 0 := by
  rw [vinogradovSingularSeries_def]
  change Complex.imCLM (∑' q : ℕ, vinogradovSingularTerm q N) = 0
  rw [Complex.imCLM.map_tsum (summable_norm_vinogradovSingularTerm N).of_norm]
  simp [vinogradovSingularTerm_im_eq_zero]

/-- Quantitative truncation tail bound for Vinogradov's singular series for $Q \ge 1$. -/
theorem norm_vinogradovSingularSeries_tail_le {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ) :
    ‖vinogradovSingularSeries N - ∑ q ∈ Finset.Icc 1 Q, vinogradovSingularTerm q N‖ ≤
      8 / Real.sqrt Q := by
  have hsum := summable_norm_vinogradovSingularTerm N
  have hsplit : vinogradovSingularSeries N =
      (∑ q ∈ Finset.range (Q + 1), vinogradovSingularTerm q N) +
        ∑' n : ℕ, vinogradovSingularTerm (n + (Q + 1)) N := by
    rw [vinogradovSingularSeries_def, ← hsum.of_norm.sum_add_tsum_nat_add (Q + 1)]
  have hrange_eq : ∑ q ∈ Finset.range (Q + 1), vinogradovSingularTerm q N =
      ∑ q ∈ Finset.Icc 1 Q, vinogradovSingularTerm q N := by
    have hsplit0 : Finset.range (Q + 1) = insert 0 (Finset.Icc 1 Q) := by
      ext x; simp only [Finset.mem_range, Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit0, Finset.sum_insert (by simp), vinogradovSingularTerm_zero_mod, zero_add]
  rw [hsplit, hrange_eq, add_sub_cancel_left]
  have htail_sum : Summable fun n : ℕ ↦ ‖vinogradovSingularTerm (n + (Q + 1)) N‖ :=
    (summable_nat_add_iff (Q + 1)).mpr hsum
  have hdiff_id : ∀ x : ℝ, 0 < x → 1 / Real.sqrt x - 1 / Real.sqrt (x + 1) =
      1 / (Real.sqrt x * Real.sqrt (x + 1) * (Real.sqrt x + Real.sqrt (x + 1))) := fun x hx ↦ by
    have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hs2 : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr (by linarith)
    have hconj : (Real.sqrt (x + 1) - Real.sqrt x) * (Real.sqrt x + Real.sqrt (x + 1)) = 1 := by
      nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt (by linarith : 0 ≤ x + 1)]
    rw [div_sub_div _ _ hs1.ne' hs2.ne', div_eq_div_iff (by positivity) (by positivity)]
    linear_combination hconj * (Real.sqrt x * Real.sqrt (x + 1))
  have htele_step : ∀ n : ℕ, ‖vinogradovSingularTerm (n + (Q + 1)) N‖ ≤
      8 / Real.sqrt (n + Q) - 8 / Real.sqrt (n + Q + 1) := fun n ↦ by
    set m : ℕ := n + (Q + 1)
    have hx_pos : (0 : ℝ) < (n : ℝ) + Q := by exact_mod_cast (by omega : 0 < n + Q)
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm_eq : (m : ℝ) = (n : ℝ) + Q + 1 := by dsimp [m]; push_cast; ring
    have hsq_le : Real.sqrt ((n : ℝ) + Q) ≤ Real.sqrt m :=
      Real.sqrt_le_sqrt (by linarith)
    have hm32 : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * Real.sqrt m := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hm_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hstep : 4 / (m : ℝ) ^ (3 / 2 : ℝ) ≤ 8 / Real.sqrt ((n : ℝ) + Q) - 8 / Real.sqrt m := by
      rw [hm_eq, show 8 / Real.sqrt ((n : ℝ) + Q) - 8 / Real.sqrt ((n : ℝ) + Q + 1) =
        8 * (1 / Real.sqrt ((n : ℝ) + Q) - 1 / Real.sqrt ((n : ℝ) + Q + 1)) by ring,
        hdiff_id _ hx_pos, ← hm_eq, mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), hm32]
      have hprod : Real.sqrt ((n : ℝ) + Q) * Real.sqrt m *
          (Real.sqrt ((n : ℝ) + Q) + Real.sqrt m) ≤ 2 * ((m : ℝ) * Real.sqrt m) := by
        calc Real.sqrt ((n : ℝ) + Q) * Real.sqrt m * (Real.sqrt ((n : ℝ) + Q) + Real.sqrt m)
            ≤ Real.sqrt m * Real.sqrt m * (Real.sqrt m + Real.sqrt m) := by gcongr
          _ = 2 * ((m : ℝ) * Real.sqrt m) := by rw [Real.mul_self_sqrt hm_pos.le]; ring
      linarith
    rw [← hm_eq]
    exact (norm_vinogradovSingularTerm_le (by omega) N).trans hstep
  have htele_sum : Summable fun n : ℕ ↦ 8 / Real.sqrt (n + Q) - 8 / Real.sqrt (n + Q + 1) := by
    refine Summable.of_nonneg_of_le (fun n ↦ (norm_nonneg _).trans (htele_step n)) (fun n ↦ ?_)
      ((summable_nat_add_iff (Q + 1)).mpr
        ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 16))
    have hq_ge : (1 : ℝ) ≤ (n + Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + Q)
    have hq_pos : (0 : ℝ) < (n + Q : ℝ) := by positivity
    have hq1_pos : (0 : ℝ) < (n + Q + 1 : ℝ) := by positivity
    rw [show 8 / Real.sqrt (n + Q) - 8 / Real.sqrt (n + Q + 1) =
      8 * (1 / Real.sqrt (n + Q) - 1 / Real.sqrt (n + Q + 1)) by ring, hdiff_id _ hq_pos,
      mul_one_div, show (16 : ℝ) * (((n + (Q + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ =
        16 / ((n + (Q + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ) by ring,
      div_le_div_iff₀ (by positivity) (by positivity),
      show ((n + (Q + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ) = (n + Q + 1 : ℝ) * Real.sqrt (n + Q + 1) by
        rw [show ((n + (Q + 1) : ℕ) : ℝ) = (n + Q + 1 : ℝ) by push_cast; ring,
          show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hq1_pos, Real.rpow_one,
          Real.sqrt_eq_rpow]]
    have hsq_le : Real.sqrt (n + Q) ≤ Real.sqrt (n + Q + 1) := Real.sqrt_le_sqrt (by linarith)
    have hlower : (n + Q + 1 : ℝ) ≤ 2 * (Real.sqrt (n + Q) *
        (Real.sqrt (n + Q) + Real.sqrt (n + Q + 1))) := by
      have hmul : Real.sqrt (n + Q) * Real.sqrt (n + Q) ≤
          Real.sqrt (n + Q) * Real.sqrt (n + Q + 1) :=
        mul_le_mul_of_nonneg_left hsq_le (Real.sqrt_nonneg _)
      nlinarith [Real.mul_self_sqrt hq_pos.le]
    nlinarith [Real.sqrt_pos.mpr hq1_pos]
  have htelescoping : ∑' n : ℕ, (8 / Real.sqrt (n + Q) - 8 / Real.sqrt (n + Q + 1)) =
      8 / Real.sqrt Q := by
    have ht0 : Filter.Tendsto (fun M : ℕ ↦ 8 / Real.sqrt (Q : ℝ) - 8 / Real.sqrt ((M + Q : ℕ) : ℝ))
        Filter.atTop (nhds (8 / Real.sqrt Q - 0)) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil (B ^ 2), fun M hM ↦ ?_⟩))
      calc B ≤ Real.sqrt (B ^ 2) := Real.le_sqrt_of_sq_le le_rfl
        _ ≤ Real.sqrt ((M + Q : ℕ) : ℝ) := Real.sqrt_le_sqrt
            ((Nat.le_ceil _).trans (by exact_mod_cast hM.trans (Nat.le_add_right M Q)))
    rw [sub_zero] at ht0
    refine tendsto_nhds_unique htele_sum.hasSum.tendsto_sum_nat (ht0.congr fun M ↦ ?_)
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ← ih]; push_cast; ring
  calc ‖∑' n : ℕ, vinogradovSingularTerm (n + (Q + 1)) N‖
      ≤ ∑' n : ℕ, ‖vinogradovSingularTerm (n + (Q + 1)) N‖ := norm_tsum_le_tsum_norm htail_sum
    _ ≤ ∑' n : ℕ, (8 / Real.sqrt (n + Q) - 8 / Real.sqrt (n + Q + 1)) :=
        Summable.tsum_le_tsum htele_step htail_sum htele_sum
    _ = 8 / Real.sqrt Q := htelescoping

/-- Uniform upper bound $\|\mathfrak{S}_3(N)\| \le 9$ on Vinogradov's singular series. -/
theorem norm_vinogradovSingularSeries_le (N : ℕ) :
    ‖vinogradovSingularSeries N‖ ≤ 9 := by
  have h1 := norm_vinogradovSingularSeries_tail_le (le_rfl : 1 ≤ 1) N
  simp only [Finset.Icc_self, Finset.sum_singleton, vinogradovSingularTerm_one, Nat.cast_one,
    Real.sqrt_one, div_one] at h1
  have htri : ‖vinogradovSingularSeries N‖ - ‖(1 : ℂ)‖ ≤
      ‖vinogradovSingularSeries N - 1‖ := norm_sub_norm_le _ _
  simp only [norm_one] at htri
  linarith

private lemma tsum_vinogradovSingularTerm_prime_pow {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑' e : ℕ, vinogradovSingularTerm (p ^ e) N = 1 + vinogradovSingularTerm p N := by
  have hsum : Summable fun e : ℕ ↦ vinogradovSingularTerm (p ^ e) N :=
    (summable_norm_vinogradovSingularTerm N).of_norm.comp_injective
      (Nat.pow_right_injective hp.two_le)
  rw [← hsum.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
    pow_one, vinogradovSingularTerm_one]
  have hzero : ∑' k : ℕ, vinogradovSingularTerm (p ^ (k + 2)) N = 0 := by
    have hfun : (fun k : ℕ ↦ vinogradovSingularTerm (p ^ (k + 2)) N) = fun _ ↦ 0 := by
      ext k
      have hnot_sq : ¬ Squarefree (p ^ (k + 2)) := fun hsq ↦
        hp.ne_one (Nat.isUnit_iff.mp (hsq p ⟨p ^ k, by ring⟩))
      simp [vinogradovSingularTerm_def,
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]
    rw [hfun, tsum_zero]
  rw [hzero, add_zero]

private lemma vinogradovLocalFactor_prime_re {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (1 + vinogradovSingularTerm p N).re =
      if p ∣ N then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 + 1 / ((p : ℝ) - 1) ^ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hram : (ZMod.intRamanujanSum p (N : ℤ) : ℂ) = if p ∣ N then (p : ℂ) - 1 else -1 := by
    have h1 := ZMod.ramanujanSum_intCast_eq_intRamanujanSum p (N : ℤ)
    rw [ZMod.ramanujanSum_prime] at h1
    have hdvd_iff : ((N : ℤ) : ZMod p) = 0 ↔ p ∣ N := by
      norm_cast
      exact ZMod.natCast_eq_zero_iff N p
    by_cases hdvd : p ∣ N
    · have hz : ((N : ℤ) : ZMod p) = 0 := hdvd_iff.mpr hdvd
      simp only [hdvd, hz, ↓reduceIte] at h1 ⊢
      rw [← h1, Nat.cast_sub hp.one_le, Nat.cast_one]
    · have hz : ((N : ℤ) : ZMod p) ≠ 0 := mt hdvd_iff.mp hdvd
      simp only [hdvd, hz, ↓reduceIte] at h1 ⊢
      exact h1.symm
  rw [Complex.add_re, Complex.one_re, vinogradovSingularTerm_def,
    ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp, hram]
  split_ifs with hdvd
  · have heq : (((-1 : ℤ) : ℂ) ^ 3 / (((p - 1 : ℕ) : ℂ) ^ 3)) * ((p : ℂ) - 1) =
        ((-(1 / ((p : ℝ) - 1) ^ 2) : ℝ) : ℂ) := by
      rw [Nat.cast_sub hp.one_le]
      push_cast
      field_simp [hp_pos.ne']
    rw [heq, Complex.ofReal_re]
    ring
  · have heq : (((-1 : ℤ) : ℂ) ^ 3 / (((p - 1 : ℕ) : ℂ) ^ 3)) * (-1 : ℂ) =
        (((1 / ((p : ℝ) - 1) ^ 3) : ℝ) : ℂ) := by
      rw [Nat.cast_sub hp.one_le]
      push_cast
      field_simp [hp_pos.ne']
    rw [heq, Complex.ofReal_re]

/-- Vanishing of Vinogradov's singular series $\mathfrak{S}_3(N) = 0$ for every even
natural number $N$. -/
theorem vinogradovSingularSeries_eq_zero_of_even {N : ℕ} (hN : Even N) :
    vinogradovSingularSeries N = 0 := by
  have hep := EulerProduct.eulerProduct (vinogradovSingularTerm_one N)
    (fun hcop ↦ vinogradovSingularTerm_mul_of_coprime hcop N)
    (summable_norm_vinogradovSingularTerm N) (vinogradovSingularTerm_zero_mod N)
  rw [← vinogradovSingularSeries_def] at hep
  have h2_zero : (∑' e : ℕ, vinogradovSingularTerm (2 ^ e) N) = 0 := by
    rw [tsum_vinogradovSingularTerm_prime_pow Nat.prime_two N]
    apply Complex.ext
    · rw [vinogradovLocalFactor_prime_re Nat.prime_two N]
      simp only [even_iff_two_dvd.mp hN, ↓reduceIte]
      norm_num
    · simp [vinogradovSingularTerm_im_eq_zero]
  have hev : Filter.Tendsto
      (fun n : ℕ ↦ ∏ p ∈ n.primesBelow, ∑' e : ℕ, vinogradovSingularTerm (p ^ e) N)
      Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with P hP3
    have h2_mem : 2 ∈ P.primesBelow := Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
    exact (Finset.prod_eq_zero h2_mem h2_zero).symm
  exact tendsto_nhds_unique hep hev

/-- At $N = 0$, Vinogradov's singular series vanishes. -/
@[simp]
theorem vinogradovSingularSeries_zero : vinogradovSingularSeries 0 = 0 :=
  vinogradovSingularSeries_eq_zero_of_even Even.zero

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu0 : ∀ x ∈ s, 0 ≤ u x) (hu1 : ∀ x ∈ s, u x ≤ 1) :
    1 - ∑ x ∈ s, u x ≤ ∏ x ∈ s, (1 - u x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ u a := hu0 a (Finset.mem_insert_self a s)
    have ha1 : u a ≤ 1 := hu1 a (Finset.mem_insert_self a s)
    have hih := ih (fun x hx ↦ hu0 x (Finset.mem_insert_of_mem hx))
      (fun x hx ↦ hu1 x (Finset.mem_insert_of_mem hx))
    have hs0 : 0 ≤ ∑ x ∈ s, u x :=
      Finset.sum_nonneg fun x hx ↦ hu0 x (Finset.mem_insert_of_mem hx)
    have hprod_ge : (1 - u a) * (1 - ∑ x ∈ s, u x) ≤ (1 - u a) * ∏ x ∈ s, (1 - u x) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith [mul_nonneg ha0 hs0]

private lemma sum_inv_sq_primes_ge_five_le (P : ℕ) :
    ∑ p ∈ ((Finset.range P).filter Nat.Prime).filter (5 ≤ ·), 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 3 := by
  let S : Finset ℕ := ((Finset.range P).filter Nat.Prime).filter (5 ≤ ·)
  have hinj : Set.InjOn (fun p ↦ p - 1) (S : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ h
    have h1 : 5 ≤ p₁ := (Finset.mem_filter.mp hp₁).2
    have h2 : 5 ≤ p₂ := (Finset.mem_filter.mp hp₂).2
    dsimp only at h
    omega
  have hsub : S.image (fun p ↦ p - 1) ⊆ Finset.Icc 4 (max 4 P) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
    have hp_mem := Finset.mem_filter.mp hp
    have hp_lt := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem.1).1
    simp only [Finset.mem_Icc]
    omega
  have hsum_img : ∑ p ∈ S, 1 / ((p : ℝ) - 1) ^ 2 =
      ∑ m ∈ S.image (fun p : ℕ ↦ p - 1), 1 / (m : ℝ) ^ 2 := by
    rw [Finset.sum_image (f := fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2) hinj]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp5 : 5 ≤ p := (Finset.mem_filter.mp hp).2
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hsum_img]
  calc ∑ m ∈ S.image (fun p : ℕ ↦ p - 1), 1 / (m : ℝ) ^ 2
      ≤ ∑ m ∈ Finset.Icc 4 (max 4 P), 1 / (m : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ ∑ m ∈ Finset.Icc 4 (max 4 P), (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
        have hm_pos : (0 : ℝ) < m := by linarith
        have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
        rw [div_sub_div _ _ hm1_pos.ne' hm_pos.ne',
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ = 1 / 3 - 1 / ((max 4 P : ℕ) : ℝ) := by
        have htele : ∀ d : ℕ,
            ∑ m ∈ Finset.Icc 4 (4 + d), (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
              1 / 3 - 1 / ((4 + d : ℕ) : ℝ) := fun d ↦ by
          induction d with
          | zero => simp; norm_num
          | succ d ih =>
            have hsplit : Finset.Icc 4 (4 + (d + 1)) =
                insert (4 + (d + 1)) (Finset.Icc 4 (4 + d)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp), ih]
            push_cast
            ring
        have hM4 : max 4 P = 4 + (max 4 P - 4) := by omega
        conv_lhs => rw [hM4]
        conv_rhs => rw [hM4]
        exact htele (max 4 P - 4)
    _ ≤ 1 / 3 := by
        have : 0 ≤ 1 / ((max 4 P : ℕ) : ℝ) := by positivity
        linarith

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx)))
      (Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Uniform positivity $\frac{1}{2} < \mathrm{Re}(\mathfrak{S}_3(N))$ of Vinogradov's singular
series for every odd natural number $N$. -/
theorem half_lt_vinogradovSingularSeries_of_odd {N : ℕ} (hN : Odd N) :
    (1 / 2 : ℝ) < (vinogradovSingularSeries N).re := by
  have hep := EulerProduct.eulerProduct (vinogradovSingularTerm_one N)
    (fun hcop ↦ vinogradovSingularTerm_mul_of_coprime hcop N)
    (summable_norm_vinogradovSingularTerm N) (vinogradovSingularTerm_zero_mod N)
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hep
  rw [← vinogradovSingularSeries_def] at hre
  have hge_one : (1 : ℝ) ≤ (vinogradovSingularSeries N).re := by
    refine ge_of_tendsto hre ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with P hP4
    dsimp only [Function.comp_apply]
    have hpb : P.primesBelow = (Finset.range P).filter Nat.Prime := rfl
    rw [hpb]
    have hprod_re :
        (∏ p ∈ (Finset.range P).filter Nat.Prime,
            ∑' e : ℕ, vinogradovSingularTerm (p ^ e) N).re =
          ∏ p ∈ (Finset.range P).filter Nat.Prime, (1 + vinogradovSingularTerm p N).re := by
      have hreal_prod :
          (∏ p ∈ (Finset.range P).filter Nat.Prime,
              ∑' e : ℕ, vinogradovSingularTerm (p ^ e) N) =
            ((∏ p ∈ (Finset.range P).filter Nat.Prime,
              (1 + vinogradovSingularTerm p N).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        rw [tsum_vinogradovSingularTerm_prime_pow (Finset.mem_filter.mp hp).2 N]
        apply Complex.ext
        · simp
        · simp [vinogradovSingularTerm_im_eq_zero]
      rw [hreal_prod, Complex.ofReal_re]
    rw [hprod_re]
    let S : Finset ℕ := (Finset.range P).filter Nat.Prime
    have h2_mem : 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
    have h3_mem : 3 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_three⟩
    have hsplit23 : ∏ p ∈ S, (1 + vinogradovSingularTerm p N).re =
        (1 + vinogradovSingularTerm 2 N).re *
          ((1 + vinogradovSingularTerm 3 N).re *
            ∏ p ∈ S.filter (5 ≤ ·), (1 + vinogradovSingularTerm p N).re) := by
      rw [← Finset.mul_prod_erase S _ h2_mem]
      congr 1
      have h3_mem' : 3 ∈ S.erase 2 := Finset.mem_erase.mpr ⟨by omega, h3_mem⟩
      rw [← Finset.mul_prod_erase (S.erase 2) _ h3_mem']
      congr 2
      ext p
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, S]
      refine ⟨fun ⟨h3, h2, hp_r, hp_p⟩ ↦ ⟨⟨hp_r, hp_p⟩, ?_⟩,
        fun ⟨⟨hp_r, hp_p⟩, hp5⟩ ↦ ⟨by omega, by omega, hp_r, hp_p⟩⟩
      have h4 : p ≠ 4 := fun h ↦ by subst h; exact absurd hp_p (by decide)
      have := hp_p.two_le
      omega
    rw [hsplit23]
    have h2_val : (1 + vinogradovSingularTerm 2 N).re = 2 := by
      rw [vinogradovLocalFactor_prime_re Nat.prime_two N,
        ite_eq_right_iff.mpr fun h ↦ absurd (even_iff_two_dvd.mpr h) (Nat.not_even_iff_odd.mpr hN)]
      norm_num
    have h3_ge : (3 / 4 : ℝ) ≤ (1 + vinogradovSingularTerm 3 N).re := by
      rw [vinogradovLocalFactor_prime_re Nat.prime_three N]
      split_ifs <;> norm_num
    have htail_ge : (2 / 3 : ℝ) ≤ ∏ p ∈ S.filter (5 ≤ ·), (1 + vinogradovSingularTerm p N).re := by
      have hterm_ge : ∀ p ∈ S.filter (5 ≤ ·),
          1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ (1 + vinogradovSingularTerm p N).re := by
        intro p hp
        have hp_mem := Finset.mem_filter.mp hp
        have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hp_mem.2
        have hpm1 : 0 < (p : ℝ) - 1 := by linarith
        rw [vinogradovLocalFactor_prime_re (Finset.mem_filter.mp hp_mem.1).2 N]
        split_ifs
        · exact le_rfl
        · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 + 1 / ((p : ℝ) - 1) ^ 3 := by positivity
          linarith
      calc (2 / 3 : ℝ) ≤ 1 - ∑ p ∈ S.filter (5 ≤ ·), 1 / ((p : ℝ) - 1) ^ 2 := by
            linarith [sum_inv_sq_primes_ge_five_le P]
        _ ≤ ∏ p ∈ S.filter (5 ≤ ·), (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
            one_sub_sum_le_prod_one_sub _ _
              (fun _ _ ↦ by positivity)
              (fun p hp ↦ by
                have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
                have hpm1 : 0 < (p : ℝ) - 1 := by linarith
                rw [div_le_one (by positivity)]
                nlinarith)
        _ ≤ ∏ p ∈ S.filter (5 ≤ ·), (1 + vinogradovSingularTerm p N).re :=
            prod_le_prod_of_nonneg (S.filter (5 ≤ ·)) (fun p hp ↦ by
              have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
              have hpm1 : 0 < (p : ℝ) - 1 := by linarith
              rw [sub_nonneg, div_le_one (by positivity)]
              nlinarith) hterm_ge
    rw [h2_val]
    have htail_nonneg : 0 ≤ ∏ p ∈ S.filter (5 ≤ ·), (1 + vinogradovSingularTerm p N).re :=
      by linarith
    nlinarith
  linarith

/-! ### Weighted ternary Goldbach count and circle integral identity -/

/-- Weighted ternary Goldbach representation count
$R_3(N) = \sum_{n_1 + n_2 + n_3 = N} \Lambda(n_1)\Lambda(n_2)\Lambda(n_3)$. -/
noncomputable def vonMangoldtTernaryCount (N : ℕ) : ℝ :=
  ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N,
    if n₁ + n₂ + n₃ = N then
      ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ *
        ArithmeticFunction.vonMangoldt n₃
    else 0

/-- Defining equation for `PaperLib.CircleMethod.vonMangoldtTernaryCount`. -/
theorem vonMangoldtTernaryCount_def (N : ℕ) :
    vonMangoldtTernaryCount N =
      ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N,
        if n₁ + n₂ + n₃ = N then
          ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ *
            ArithmeticFunction.vonMangoldt n₃
        else 0 := by rfl

private lemma vonMangoldtTernaryCount_eq_zero_of_le_two {N : ℕ} (hN : N ≤ 2) :
    vonMangoldtTernaryCount N = 0 := by
  rw [vonMangoldtTernaryCount_def]
  refine Finset.sum_eq_zero fun n₁ hn₁ ↦ Finset.sum_eq_zero fun n₂ hn₂ ↦
    Finset.sum_eq_zero fun n₃ hn₃ ↦ ?_
  have h1 := (Finset.mem_Icc.mp hn₁).1
  have h2 := (Finset.mem_Icc.mp hn₂).1
  have h3 := (Finset.mem_Icc.mp hn₃).1
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- At $N = 0$, `PaperLib.CircleMethod.vonMangoldtTernaryCount` vanishes. -/
@[simp]
theorem vonMangoldtTernaryCount_zero : vonMangoldtTernaryCount 0 = 0 :=
  vonMangoldtTernaryCount_eq_zero_of_le_two (by decide)

/-- At $N = 1$, `PaperLib.CircleMethod.vonMangoldtTernaryCount` vanishes. -/
@[simp]
theorem vonMangoldtTernaryCount_one : vonMangoldtTernaryCount 1 = 0 :=
  vonMangoldtTernaryCount_eq_zero_of_le_two (by decide)

/-- At $N = 2$, `PaperLib.CircleMethod.vonMangoldtTernaryCount` vanishes. -/
@[simp]
theorem vonMangoldtTernaryCount_two : vonMangoldtTernaryCount 2 = 0 :=
  vonMangoldtTernaryCount_eq_zero_of_le_two (by decide)

/-- Integer-frequency orthogonality integral $\int_0^1 e(m\alpha)\,d\alpha = \mathbf{1}_{m=0}$. -/
theorem integral_zero_one_stdExp_int (m : ℤ) :
    ∫ α in (0 : ℝ)..1, stdExp ((m : ℝ) * α) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc_ne : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hm)
    set F : ℝ → ℂ := fun α ↦ stdExp ((m : ℝ) * α) / c
    have hF_cont : ContinuousOn F (Set.Icc 0 1) := by dsimp [F]; fun_prop
    have hF_deriv : ∀ α ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (stdExp ((m : ℝ) * α)) α := fun α _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t) ((m : ℝ) * 1) α :=
        (hasDerivAt_id α).const_mul (m : ℝ)
      have hdiv := ((hasDerivAt_stdExp ((m : ℝ) * α)).scomp α hlin).div_const c
      have hd_eq : (((m : ℝ) * 1) • (2 * Real.pi * Complex.I * stdExp ((m : ℝ) * α))) / c =
          stdExp ((m : ℝ) * α) := by
        rw [Complex.real_smul]; dsimp [c]; push_cast; field_simp [hc_ne]
      simpa only [Function.comp_def, hd_eq] using hdiv
    have hint : IntervalIntegrable (fun α : ℝ ↦ stdExp ((m : ℝ) * α)) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun α : ℝ ↦ stdExp ((m : ℝ) * α)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv hint]
    dsimp [F]; simp [mul_one, mul_zero]

/-- Circle-method orthogonality identity expressing $R_3(N)$ as
$\int_0^1 S_N(\alpha)^3 e(-N\alpha)\,d\alpha$. -/
theorem vonMangoldtTernaryCount_eq_integral (N : ℕ) :
    (vonMangoldtTernaryCount N : ℂ) =
      ∫ α in (0 : ℝ)..1, primeExpSum N α ^ 3 * stdExp (-((N : ℝ) * α)) := by
  have hfloor : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
  have hexpand : ∀ α : ℝ, primeExpSum N α ^ 3 * stdExp (-((N : ℝ) * α)) =
      ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ *
            ArithmeticFunction.vonMangoldt n₃ : ℝ) : ℂ) *
          stdExp (((((n₁ + n₂ + n₃ : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := fun α ↦ by
    rw [primeExpSum_def, hfloor, pow_three]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦
      Finset.sum_congr rfl fun n₃ _ ↦ ?_
    have hexp : stdExp ((n₁ : ℝ) * α) * stdExp ((n₂ : ℝ) * α) * stdExp ((n₃ : ℝ) * α) *
        stdExp (-((N : ℝ) * α)) =
        stdExp (((((n₁ + n₂ + n₃ : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
      rw [← stdExp_add, ← stdExp_add, ← stdExp_add]
      congr 1; push_cast; ring
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    calc ((ArithmeticFunction.vonMangoldt n₁ : ℂ) * stdExp ((n₁ : ℝ) * α)) *
          ((ArithmeticFunction.vonMangoldt n₂ : ℂ) * stdExp ((n₂ : ℝ) * α) *
            ((ArithmeticFunction.vonMangoldt n₃ : ℂ) * stdExp ((n₃ : ℝ) * α))) *
          stdExp (-((N : ℝ) * α))
        = (ArithmeticFunction.vonMangoldt n₁ : ℂ) * (ArithmeticFunction.vonMangoldt n₂ : ℂ) *
            (ArithmeticFunction.vonMangoldt n₃ : ℂ) *
            (stdExp ((n₁ : ℝ) * α) * stdExp ((n₂ : ℝ) * α) * stdExp ((n₃ : ℝ) * α) *
              stdExp (-((N : ℝ) * α))) := by ring
      _ = (ArithmeticFunction.vonMangoldt n₁ : ℂ) * (ArithmeticFunction.vonMangoldt n₂ : ℂ) *
            (ArithmeticFunction.vonMangoldt n₃ : ℂ) *
            stdExp (((((n₁ + n₂ + n₃ : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by rw [hexp]
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum fun n₁ _ ↦
    (by fun_prop : Continuous fun α : ℝ ↦
      ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ *
            ArithmeticFunction.vonMangoldt n₃ : ℝ) : ℂ) *
          stdExp (((((n₁ + n₂ + n₃ : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * α)).intervalIntegrable 0 1]
  rw [vonMangoldtTernaryCount_def]
  simp_rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun n₂ _ ↦
    (by fun_prop : Continuous fun α : ℝ ↦
      ∑ n₃ ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ *
            ArithmeticFunction.vonMangoldt n₃ : ℝ) : ℂ) *
          stdExp (((((n₁ + n₂ + n₃ : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * α)).intervalIntegrable 0 1]
  refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun n₃ _ ↦
    (by fun_prop : Continuous fun α : ℝ ↦
      ((ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ *
          ArithmeticFunction.vonMangoldt n₃ : ℝ) : ℂ) *
        stdExp (((((n₁ + n₂ + n₃ : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * α)).intervalIntegrable 0 1]
  refine Finset.sum_congr rfl fun n₃ _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_zero_one_stdExp_int]
  split_ifs with h1 h2 h2
  · simp
  · omega
  · omega
  · simp

end PaperLib.CircleMethod
