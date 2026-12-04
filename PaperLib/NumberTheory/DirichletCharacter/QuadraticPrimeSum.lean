module

public import PaperLib.NumberTheory.DirichletCharacter.OddSquareSum
public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.MellinTransform

import PaperLib.NumberTheory.LFunctions.DirichletSmoothedExplicit
import PaperLib.NumberTheory.LFunctions.GranvilleSoundararajan
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Chebyshev

/-!
# Smoothed Quadratic Prime Character Sums Under the Generalized Riemann Hypothesis

Develops the dyadic smooth bump weight `dyadicBumpIooOneTwo` supported on $(1, 2)$ and equal to
$1$ on $[5/4, 7/4]$, evaluates the Mellin transform $\widehat{\Phi}(1)$ as the interval integral
$\int_1^2 \Phi(t)\,dt$, defines the smoothed prime character sum
`quadraticPrimeLogSum c Φ X` over odd primes $q$ twisted by $\chi_{8q}(c)$, and proves under
`GeneralizedRiemannHypothesis` the asymptotic bound for general $C^2$ compactly supported test
functions and for `dyadicBumpIooOneTwo`, together with concrete non-vacuity and cancellation
witnesses, under standard Lean axioms.

## Main declarations

- **Dyadic smooth bump function and Mellin evaluation**:
  `DirichletCharacter.dyadicBumpIooOneTwo`, `DirichletCharacter.dyadicBumpIooOneTwo_def`,
  `DirichletCharacter.dyadicBumpIooOneTwo_contDiff`,
  `DirichletCharacter.dyadicBumpIooOneTwo_nonneg`, `DirichletCharacter.dyadicBumpIooOneTwo_le_one`,
  `DirichletCharacter.support_dyadicBumpIooOneTwo`,
  `DirichletCharacter.dyadicBumpIooOneTwo_eq_one_of_mem_Icc`,
  `DirichletCharacter.dyadicBumpIooOneTwoSchwartz`,
  `DirichletCharacter.mellin_ofReal_eq_intervalIntegral`,
  `DirichletCharacter.mellin_dyadicBumpIooOneTwo_one`,
  `DirichletCharacter.half_le_integral_dyadicBumpIooOneTwo`,
  `DirichletCharacter.integral_dyadicBumpIooOneTwo_pos`.
- **Smoothed quadratic prime character sums**:
  `DirichletCharacter.quadraticPrimeLogSum`, `DirichletCharacter.quadraticPrimeLogSum_def`,
  `DirichletCharacter.quadraticPrimeLogSum_zero_weight`,
  `DirichletCharacter.quadraticPrimeLogSum_eq_zero_of_lt_three_halves`,
  `DirichletCharacter.quadraticPrimeLogSum_eq_sum_quadraticCharEight`,
  `DirichletCharacter.quadraticPrimeLogSum_eq_tsum`,
  `DirichletCharacter.summable_quadraticPrimeLogSum_term`.
- **Conditional GRH asymptotic**:
  `DirichletCharacter.exists_abs_quadraticPrimeLogSum_sub_le`,
  `DirichletCharacter.exists_abs_quadraticPrimeLogSum_dyadicBump_sub_le`.
- **Non-vacuity and cancellation witnesses**:
  `DirichletCharacter.quadraticPrimeLogSum_dyadicBump_one_two`,
  `DirichletCharacter.quadraticPrimeLogSum_dyadicBump_three_two`,
  `DirichletCharacter.quadraticPrimeLogSum_dyadicBump_seven_two`,
  `DirichletCharacter.mainTerm_dyadicBump_one_pos`,
  `DirichletCharacter.tendsto_quadraticPrimeLogSum_dyadicBump_div_one`,
  `DirichletCharacter.tendsto_quadraticPrimeLogSum_dyadicBump_div_three_zero`.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology

namespace DirichletCharacter

open PaperLib.DirichletCharacter

/-! ### 1. Dyadic bump function on $(1, 2)$ and Mellin transform at $1$ -/

section DyadicBump

/-- Explicit smooth bump function centered at $3/2$ with inner radius $1/4$ and outer radius $1/2$,
so that it takes values in $[0, 1]$, has support $(1, 2)$, and equals $1$ on $[5/4, 7/4]$. -/
@[expose] noncomputable def dyadicBumpIooOneTwo : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

theorem dyadicBumpIooOneTwo_def :
    dyadicBumpIooOneTwo = (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (3 / 2 : ℝ)) :=
  rfl

@[simp]
theorem dyadicBumpIooOneTwo_rIn : dyadicBumpIooOneTwo.rIn = 1 / 4 := rfl

@[simp]
theorem dyadicBumpIooOneTwo_rOut : dyadicBumpIooOneTwo.rOut = 1 / 2 := rfl

/-- `dyadicBumpIooOneTwo` is $C^n$-smooth for every $n \in \mathbb{N} \cup \{\infty\}$. -/
theorem dyadicBumpIooOneTwo_contDiff (n : ℕ∞) :
    ContDiff ℝ n (dyadicBumpIooOneTwo : ℝ → ℝ) :=
  dyadicBumpIooOneTwo.contDiff

/-- `dyadicBumpIooOneTwo` is pointwise nonnegative. -/
theorem dyadicBumpIooOneTwo_nonneg (t : ℝ) : 0 ≤ dyadicBumpIooOneTwo t :=
  dyadicBumpIooOneTwo.nonneg

/-- `dyadicBumpIooOneTwo` is bounded above by $1$. -/
theorem dyadicBumpIooOneTwo_le_one (t : ℝ) : dyadicBumpIooOneTwo t ≤ 1 :=
  dyadicBumpIooOneTwo.le_one

/-- `|dyadicBumpIooOneTwo t| ≤ 1` for all $t \in \mathbb{R}$. -/
theorem abs_dyadicBumpIooOneTwo_le_one (t : ℝ) : |dyadicBumpIooOneTwo t| ≤ 1 :=
  abs_le.mpr ⟨by linarith [dyadicBumpIooOneTwo_nonneg t], dyadicBumpIooOneTwo_le_one t⟩

/-- The exact support of `dyadicBumpIooOneTwo` is the open dyadic interval $(1, 2)$. -/
theorem support_dyadicBumpIooOneTwo :
    Function.support (dyadicBumpIooOneTwo : ℝ → ℝ) = Set.Ioo 1 2 := by
  rw [dyadicBumpIooOneTwo.support_eq, Real.ball_eq_Ioo, dyadicBumpIooOneTwo_rOut]
  norm_num

/-- The support of `dyadicBumpIooOneTwo` is contained in $(1, 2)$. -/
theorem support_dyadicBumpIooOneTwo_subset_Ioo :
    Function.support (dyadicBumpIooOneTwo : ℝ → ℝ) ⊆ Set.Ioo 1 2 :=
  support_dyadicBumpIooOneTwo.subset

/-- The support of `dyadicBumpIooOneTwo` is contained in $[1, 2]$. -/
theorem support_dyadicBumpIooOneTwo_subset_Icc :
    Function.support (dyadicBumpIooOneTwo : ℝ → ℝ) ⊆ Set.Icc 1 2 :=
  support_dyadicBumpIooOneTwo_subset_Ioo.trans Set.Ioo_subset_Icc_self

/-- `dyadicBumpIooOneTwo` vanishes outside $(1, 2)$. -/
theorem dyadicBumpIooOneTwo_eq_zero_of_notMem_Ioo {t : ℝ} (ht : t ∉ Set.Ioo 1 2) :
    dyadicBumpIooOneTwo t = 0 :=
  Function.notMem_support.mp (fun h ↦ ht (support_dyadicBumpIooOneTwo_subset_Ioo h))

/-- `dyadicBumpIooOneTwo` equals $1$ identically on $[5/4, 7/4]$. -/
theorem dyadicBumpIooOneTwo_eq_one_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (5 / 4 : ℝ) (7 / 4)) :
    dyadicBumpIooOneTwo t = 1 := by
  refine dyadicBumpIooOneTwo.one_of_mem_closedBall ?_
  rw [Real.closedBall_eq_Icc, dyadicBumpIooOneTwo_rIn]
  norm_num
  exact ht

@[simp]
theorem dyadicBumpIooOneTwo_three_halves : dyadicBumpIooOneTwo (3 / 2) = 1 :=
  dyadicBumpIooOneTwo_eq_one_of_mem_Icc ⟨by norm_num, by norm_num⟩

/-- `dyadicBumpIooOneTwo` has compact support. -/
theorem dyadicBumpIooOneTwo_hasCompactSupport :
    HasCompactSupport (dyadicBumpIooOneTwo : ℝ → ℝ) :=
  dyadicBumpIooOneTwo.hasCompactSupport

/-- `dyadicBumpIooOneTwo` packaged as a real-valued Schwartz function. -/
@[expose] noncomputable def dyadicBumpIooOneTwoSchwartz : SchwartzMap ℝ ℝ :=
  dyadicBumpIooOneTwo_hasCompactSupport.toSchwartzMap (dyadicBumpIooOneTwo_contDiff ⊤)

theorem dyadicBumpIooOneTwoSchwartz_def :
    dyadicBumpIooOneTwoSchwartz =
      dyadicBumpIooOneTwo_hasCompactSupport.toSchwartzMap (dyadicBumpIooOneTwo_contDiff ⊤) :=
  rfl

@[simp]
theorem dyadicBumpIooOneTwoSchwartz_apply (t : ℝ) :
    dyadicBumpIooOneTwoSchwartz t = dyadicBumpIooOneTwo t :=
  rfl

/-- For any real-valued function $\Phi$ supported in $[1, 2]$, the complex Mellin transform at
$s = 1$ equals the interval integral $\int_1^2 \Phi(t)\,dt$ cast to $\mathbb{C}$. -/
theorem mellin_ofReal_eq_intervalIntegral {Φ : ℝ → ℝ} (hsupp : Function.support Φ ⊆ Set.Icc 1 2) :
    mellin (fun x ↦ (Φ x : ℂ)) 1 = ((∫ t in (1 : ℝ)..2, Φ t : ℝ) : ℂ) := by
  have hzero : ∀ t ∉ Set.Icc (1 : ℝ) 2, (Φ t : ℂ) = 0 := fun t ht ↦ by
    rw [Function.notMem_support.mp fun h ↦ ht (hsupp h), Complex.ofReal_zero]
  have hmellin : mellin (fun x ↦ (Φ x : ℂ)) 1 = ∫ t in Set.Ioi (0 : ℝ), (Φ t : ℂ) := by
    rw [mellin]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [sub_self, Complex.cpow_zero, one_smul]
  rw [hmellin, MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
      hzero t fun hmem ↦ ht (lt_of_lt_of_le zero_lt_one hmem.1),
    ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  exact intervalIntegral.integral_ofReal

/-- Evaluation of the Mellin transform of `dyadicBumpIooOneTwo` at $s = 1$. -/
theorem mellin_dyadicBumpIooOneTwo_one :
    mellin (fun x ↦ (dyadicBumpIooOneTwo x : ℂ)) 1 =
      ((∫ t in (1 : ℝ)..2, dyadicBumpIooOneTwo t : ℝ) : ℂ) :=
  mellin_ofReal_eq_intervalIntegral support_dyadicBumpIooOneTwo_subset_Icc

/-- Lower bound $\frac{1}{2} \le \int_1^2 \Phi(t)\,dt$ for `dyadicBumpIooOneTwo`. -/
theorem half_le_integral_dyadicBumpIooOneTwo :
    (1 / 2 : ℝ) ≤ ∫ t in (1 : ℝ)..2, dyadicBumpIooOneTwo t := by
  have hc : Continuous (dyadicBumpIooOneTwo : ℝ → ℝ) := dyadicBumpIooOneTwo.continuous
  have h12 : (∫ t in (1 : ℝ)..(5 / 4), dyadicBumpIooOneTwo t) +
      (∫ t in (5 / 4 : ℝ)..(7 / 4), dyadicBumpIooOneTwo t) =
      ∫ t in (1 : ℝ)..(7 / 4), dyadicBumpIooOneTwo t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  have h23 : (∫ t in (1 : ℝ)..(7 / 4), dyadicBumpIooOneTwo t) +
      (∫ t in (7 / 4 : ℝ)..2, dyadicBumpIooOneTwo t) =
      ∫ t in (1 : ℝ)..2, dyadicBumpIooOneTwo t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  have hleft : 0 ≤ ∫ t in (1 : ℝ)..(5 / 4), dyadicBumpIooOneTwo t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ dyadicBumpIooOneTwo_nonneg t
  have hright : 0 ≤ ∫ t in (7 / 4 : ℝ)..2, dyadicBumpIooOneTwo t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ dyadicBumpIooOneTwo_nonneg t
  have hmid : ∫ t in (5 / 4 : ℝ)..(7 / 4), dyadicBumpIooOneTwo t = 1 / 2 := by
    have hcongr : ∫ t in (5 / 4 : ℝ)..(7 / 4), dyadicBumpIooOneTwo t =
        ∫ _t in (5 / 4 : ℝ)..(7 / 4), (1 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num : (5 / 4 : ℝ) ≤ 7 / 4)] at ht
        exact dyadicBumpIooOneTwo_eq_one_of_mem_Icc ht
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  linarith

/-- Strict positivity of $\int_1^2 \Phi(t)\,dt$ for `dyadicBumpIooOneTwo`. -/
theorem integral_dyadicBumpIooOneTwo_pos :
    0 < ∫ t in (1 : ℝ)..2, dyadicBumpIooOneTwo t :=
  lt_of_lt_of_le (by norm_num) half_le_integral_dyadicBumpIooOneTwo

/-- The whole-line integral of `dyadicBumpIooOneTwoSchwartz` equals its interval integral over
$[1, 2]$. -/
theorem integral_dyadicBumpIooOneTwoSchwartz_eq :
    (∫ t : ℝ, dyadicBumpIooOneTwoSchwartz t) = ∫ t in (1 : ℝ)..2, dyadicBumpIooOneTwo t := by
  have hzero : ∀ t ∉ Set.Icc (1 : ℝ) 2, dyadicBumpIooOneTwo t = 0 := fun t ht ↦
    Function.notMem_support.mp fun h ↦ ht (support_dyadicBumpIooOneTwo_subset_Icc h)
  calc (∫ t : ℝ, dyadicBumpIooOneTwoSchwartz t)
      = ∫ t : ℝ, dyadicBumpIooOneTwo t := rfl
    _ = ∫ t in Set.Icc (1 : ℝ) 2, dyadicBumpIooOneTwo t :=
        (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = ∫ t in Set.Ioc (1 : ℝ) 2, dyadicBumpIooOneTwo t :=
        (MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc).symm
    _ = ∫ t in (1 : ℝ)..2, dyadicBumpIooOneTwo t :=
        (intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)).symm

end DyadicBump

/-! ### 2. Smoothed quadratic prime character sums
$\sum_{(q, 2) = 1} (\log q)\,\chi_{8q}(c)\,\Phi(q / X)$ -/

section PrimeLogSum

/-- The smoothed prime character sum
$\sum_{q \text{ odd prime}} (\log q)\,\chi_{8q}(c)\,\Phi(q / X)$ truncated to $3 \le q \le 2X$. -/
@[expose] noncomputable def quadraticPrimeLogSum (c : ℕ) (Φ : ℝ → ℝ) (X : ℝ) : ℝ :=
  ∑ q ∈ (Finset.Icc 3 (Nat.floor (2 * X))).filter Nat.Prime,
    Real.log q * (TauCeti.kroneckerSym (8 * (q : ℤ)) c : ℝ) * Φ ((q : ℝ) / X)

theorem quadraticPrimeLogSum_def (c : ℕ) (Φ : ℝ → ℝ) (X : ℝ) :
    quadraticPrimeLogSum c Φ X =
      ∑ q ∈ (Finset.Icc 3 (Nat.floor (2 * X))).filter Nat.Prime,
        Real.log q * (TauCeti.kroneckerSym (8 * (q : ℤ)) c : ℝ) * Φ ((q : ℝ) / X) :=
  rfl

@[simp, grind =]
theorem quadraticPrimeLogSum_zero_weight (c : ℕ) (X : ℝ) :
    quadraticPrimeLogSum c 0 X = 0 := by
  simp [quadraticPrimeLogSum_def]

/-- When $X < 3 / 2$, there are no odd primes $q \le 2X$, so `quadraticPrimeLogSum c Φ X = 0`. -/
theorem quadraticPrimeLogSum_eq_zero_of_lt_three_halves {c : ℕ} {Φ : ℝ → ℝ} {X : ℝ}
    (hX : X < 3 / 2) : quadraticPrimeLogSum c Φ X = 0 := by
  have hfl : Nat.floor (2 * X) < 3 := (Nat.floor_lt' (by norm_num)).mpr (by norm_num; linarith)
  have hemp : (Finset.Icc 3 (Nat.floor (2 * X))).filter Nat.Prime = ∅ := by
    rw [Finset.Icc_eq_empty (by omega), Finset.filter_empty]
  rw [quadraticPrimeLogSum_def, hemp, Finset.sum_empty]

/-- Expresses `quadraticPrimeLogSum` directly via `DirichletCharacter.quadraticCharEight`. -/
theorem quadraticPrimeLogSum_eq_sum_quadraticCharEight (c : ℕ) (Φ : ℝ → ℝ) (X : ℝ) :
    quadraticPrimeLogSum c Φ X =
      ∑ q ∈ (Finset.Icc 3 (Nat.floor (2 * X))).filter Nat.Prime,
        if hq : IsOddSquarefree q then
          Real.log q * quadraticCharEight ℝ q hq c * Φ ((q : ℝ) / X)
        else 0 := by
  rw [quadraticPrimeLogSum_def]
  refine Finset.sum_congr rfl fun q hqmem ↦ ?_
  have hmem := Finset.mem_filter.mp hqmem
  have hq3 : 3 ≤ q := (Finset.mem_Icc.mp hmem.1).1
  have hq_sf : IsOddSquarefree q := isOddSquarefree_prime hmem.2 (by omega)
  rw [dite_eq_left hq_sf, quadraticCharEight_natCast]

private noncomputable def oddPrimesUpToSubtype (Y : ℝ) : Finset Nat.Primes :=
  ((Finset.Icc 3 (Nat.floor Y)).filter Nat.Prime).attach.map
    ⟨fun q ↦ ⟨q.1, (Finset.mem_filter.mp q.2).2⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩

private lemma mem_oddPrimesUpToSubtype_iff {Y : ℝ} (hY : 0 ≤ Y) {q : Nat.Primes} :
    q ∈ oddPrimesUpToSubtype Y ↔ (q : ℕ) ≠ 2 ∧ (q : ℝ) ≤ Y := by
  simp only [oddPrimesUpToSubtype, Finset.mem_map, Finset.mem_attach, true_and]
  refine ⟨fun ⟨⟨p, hp⟩, hpq⟩ ↦ ?_, fun ⟨hq2, hqY⟩ ↦ ?_⟩
  · have hval : p = (q : ℕ) := Subtype.mk.inj hpq
    subst hval
    have hm := Finset.mem_filter.mp hp
    have hIcc := Finset.mem_Icc.mp hm.1
    exact ⟨by omega, (Nat.cast_le.mpr hIcc.2).trans (Nat.floor_le hY)⟩
  · have hq3 : 3 ≤ (q : ℕ) := by have := q.2.two_le; omega
    exact ⟨⟨(q : ℕ), Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hq3, (Nat.le_floor_iff hY).mpr hqY⟩, q.2⟩⟩, Subtype.ext rfl⟩

/-- When $\mathrm{supp}(\Phi) \subseteq [1, 2]$ and $X > 0$, the prime series for
`quadraticPrimeLogSum` over `Nat.Primes` has finite support and is unconditionally summable. -/
theorem summable_quadraticPrimeLogSum_term {c : ℕ} {Φ : ℝ → ℝ}
    (hsupp : Function.support Φ ⊆ Set.Icc 1 2) {X : ℝ} (hX : 0 < X) :
    Summable (fun q : Nat.Primes ↦
      if hq2 : (q : ℕ) ≠ 2 then
        Real.log (q : ℕ) *
          quadraticCharEight ℝ (q : ℕ) (isOddSquarefree_prime q.2 hq2) c *
          Φ (((q : ℕ) : ℝ) / X)
      else 0) := by
  refine summable_of_ne_finset_zero (s := oddPrimesUpToSubtype (2 * X)) fun q hq ↦ ?_
  by_cases hq2 : (q : ℕ) ≠ 2
  · rw [dite_eq_left hq2]
    have hgt : 2 * X < ((q : ℕ) : ℝ) := by
      by_contra! hle
      exact hq ((mem_oddPrimesUpToSubtype_iff (by positivity)).mpr ⟨hq2, hle⟩)
    have hdiv : 2 < ((q : ℕ) : ℝ) / X := (lt_div_iff₀ hX).mpr (by linarith)
    have hΦ0 : Φ (((q : ℕ) : ℝ) / X) = 0 :=
      Function.notMem_support.mp fun h ↦ by linarith [(hsupp h).2]
    rw [hΦ0, mul_zero]
  · rw [dite_eq_right hq2]

/-- Equivalence between `quadraticPrimeLogSum c Φ X` and the infinite sum over `Nat.Primes`
whenever $\mathrm{supp}(\Phi) \subseteq [1, 2]$ and $X > 0$. -/
theorem quadraticPrimeLogSum_eq_tsum {c : ℕ} {Φ : ℝ → ℝ}
    (hsupp : Function.support Φ ⊆ Set.Icc 1 2) {X : ℝ} (hX : 0 < X) :
    quadraticPrimeLogSum c Φ X =
      ∑' q : Nat.Primes,
        if hq2 : (q : ℕ) ≠ 2 then
          Real.log (q : ℕ) *
            quadraticCharEight ℝ (q : ℕ) (isOddSquarefree_prime q.2 hq2) c *
            Φ (((q : ℕ) : ℝ) / X)
        else 0 := by
  rw [tsum_eq_sum (s := oddPrimesUpToSubtype (2 * X))]
  · rw [oddPrimesUpToSubtype, Finset.sum_map, quadraticPrimeLogSum_eq_sum_quadraticCharEight]
    rw [← Finset.sum_attach ((Finset.Icc 3 (Nat.floor (2 * X))).filter Nat.Prime)
      (fun q ↦ if hq : IsOddSquarefree q then
        Real.log q * quadraticCharEight ℝ q hq c * Φ ((q : ℝ) / X) else 0)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hm := Finset.mem_filter.mp q.2
    have hq3 : 3 ≤ q.1 := (Finset.mem_Icc.mp hm.1).1
    have hq2 : q.1 ≠ 2 := by omega
    have hq_sf : IsOddSquarefree q.1 := isOddSquarefree_prime hm.2 hq2
    change (if hq : IsOddSquarefree q.1 then
        Real.log q.1 * quadraticCharEight ℝ q.1 hq c * Φ ((q.1 : ℝ) / X) else 0) =
      if hq2' : q.1 ≠ 2 then
        Real.log (q.1 : ℕ) *
          quadraticCharEight ℝ q.1 (isOddSquarefree_prime hm.2 hq2') c *
          Φ (((q.1 : ℕ) : ℝ) / X)
      else 0
    rw [dite_eq_left hq_sf, dite_eq_left hq2]
  · intro q hq
    by_cases hq2 : (q : ℕ) ≠ 2
    · rw [dite_eq_left hq2]
      have hgt : 2 * X < ((q : ℕ) : ℝ) := by
        by_contra! hle
        exact hq ((mem_oddPrimesUpToSubtype_iff (by positivity)).mpr ⟨hq2, hle⟩)
      have hdiv : 2 < ((q : ℕ) : ℝ) / X := (lt_div_iff₀ hX).mpr (by linarith)
      have hΦ0 : Φ (((q : ℕ) : ℝ) / X) = 0 :=
        Function.notMem_support.mp fun h ↦ by linarith [(hsupp h).2]
      rw [hΦ0, mul_zero]
    · rw [dite_eq_right hq2]

end PrimeLogSum

/-! ### 3. Conditional GRH estimate for smoothed quadratic prime sums -/

section GRHBound

private lemma eq_zero_of_notMem_Icc {Φ : ℝ → ℝ} (hsupp : Function.support Φ ⊆ Set.Icc 1 2)
    {t : ℝ} (ht : t ∉ Set.Icc 1 2) : Φ t = 0 :=
  Function.notMem_support.mp fun h ↦ ht (hsupp h)

private lemma deriv_eq_zero_of_lt_one {Φ : ℝ → ℝ} (hsupp : Function.support Φ ⊆ Set.Icc 1 2)
    {t : ℝ} (ht : t < 1) : deriv Φ t = 0 := by
  have hev : Φ =ᶠ[𝓝 t] 0 := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with u (hu : u < 1)
    exact eq_zero_of_notMem_Icc hsupp fun h ↦ by linarith [h.1]
  exact hev.deriv_eq.trans (by simp)

private lemma deriv_eq_zero_of_two_lt {Φ : ℝ → ℝ} (hsupp : Function.support Φ ⊆ Set.Icc 1 2)
    {t : ℝ} (ht : 2 < t) : deriv Φ t = 0 := by
  have hev : Φ =ᶠ[𝓝 t] 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 2 < u)
    exact eq_zero_of_notMem_Icc hsupp fun h ↦ by linarith [h.2]
  exact hev.deriv_eq.trans (by simp)

private lemma boundary_vanish_of_contDiff_two {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hsupp : Function.support Φ ⊆ Set.Icc 1 2) :
    Φ 1 = 0 ∧ Φ 2 = 0 ∧ deriv Φ 1 = 0 ∧ deriv Φ 2 = 0 := by
  have hcont₀ : Continuous Φ := hΦ.continuous
  have hcont₁ : Continuous (deriv Φ) := hΦ.continuous_deriv (by norm_num)
  have hΦ1 : Φ 1 = 0 := by
    have ht1 : Tendsto Φ (𝓝[<] 1) (𝓝 (Φ 1)) := hcont₀.continuousWithinAt
    have ht0 : Tendsto Φ (𝓝[<] 1) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun t (ht : t < 1) ↦
        (eq_zero_of_notMem_Icc hsupp fun h ↦ by linarith [h.1]).symm)
    exact tendsto_nhds_unique ht1 ht0
  have hΦ2 : Φ 2 = 0 := by
    have ht1 : Tendsto Φ (𝓝[>] 2) (𝓝 (Φ 2)) := hcont₀.continuousWithinAt
    have ht0 : Tendsto Φ (𝓝[>] 2) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun t (ht : 2 < t) ↦
        (eq_zero_of_notMem_Icc hsupp fun h ↦ by linarith [h.2]).symm)
    exact tendsto_nhds_unique ht1 ht0
  have hdΦ1 : deriv Φ 1 = 0 := by
    have ht1 : Tendsto (deriv Φ) (𝓝[<] 1) (𝓝 (deriv Φ 1)) := hcont₁.continuousWithinAt
    have ht0 : Tendsto (deriv Φ) (𝓝[<] 1) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun t (ht : t < 1) ↦
        (deriv_eq_zero_of_lt_one hsupp ht).symm)
    exact tendsto_nhds_unique ht1 ht0
  have hdΦ2 : deriv Φ 2 = 0 := by
    have ht1 : Tendsto (deriv Φ) (𝓝[>] 2) (𝓝 (deriv Φ 2)) := hcont₁.continuousWithinAt
    have ht0 : Tendsto (deriv Φ) (𝓝[>] 2) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun t (ht : 2 < t) ↦
        (deriv_eq_zero_of_two_lt hsupp ht).symm)
    exact tendsto_nhds_unique ht1 ht0
  exact ⟨hΦ1, hΦ2, hdΦ1, hdΦ2⟩

private lemma eq_zero_of_le_one_or_two_le {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hsupp : Function.support Φ ⊆ Set.Icc 1 2) {t : ℝ} (ht : t ≤ 1 ∨ 2 ≤ t) : Φ t = 0 := by
  obtain ⟨hΦ1, hΦ2, -, -⟩ := boundary_vanish_of_contDiff_two hΦ hsupp
  rcases ht with ht1 | ht2
  · rcases lt_or_eq_of_le ht1 with hlt | rfl
    · exact eq_zero_of_notMem_Icc hsupp fun h ↦ by linarith [h.1]
    · exact hΦ1
  · rcases lt_or_eq_of_le ht2 with hgt | rfl
    · exact eq_zero_of_notMem_Icc hsupp fun h ↦ by linarith [h.2]
    · exact hΦ2

private lemma deriv_div_const_eq (Φ : ℝ → ℝ) (X t : ℝ) :
    deriv (fun u : ℝ ↦ Φ (u / X)) t = X⁻¹ * deriv Φ (t / X) := by
  simpa only [div_eq_inv_mul, smul_eq_mul] using deriv_comp_mul_left X⁻¹ Φ t

private lemma iteratedDeriv_two_div_const_eq {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (X t : ℝ) :
    iteratedDeriv 2 (fun u : ℝ ↦ Φ (u / X)) t = (X⁻¹) ^ 2 * iteratedDeriv 2 Φ (t / X) := by
  simpa only [div_eq_inv_mul] using
    congrFun (iteratedDeriv_comp_const_mul (n := 2) hΦ X⁻¹) t

private lemma kroneckerSym_eight_mul_eq_ite_of_isSquare {c q : ℕ} (hc1 : 1 ≤ c)
    (hc_odd : _root_.Odd c) (hsq : IsSquare c) (hq : q.Prime) :
    TauCeti.kroneckerSym (8 * (q : ℤ)) c = if q ∣ c then 0 else 1 := by
  by_cases hqd : q ∣ c
  · rw [ite_eq_left hqd, TauCeti.kroneckerSym_eq_zero_iff,
      show 8 * (q : ℤ) = ((8 * q : ℕ) : ℤ) by push_cast; ring, Int.gcd_natCast_natCast]
    have hdvd : q ∣ Nat.gcd (8 * q) c := Nat.dvd_gcd ⟨8, by ring⟩ hqd
    intro h1
    rw [h1] at hdvd
    have hq_le : q ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd
    exact absurd hq_le (by linarith [hq.two_le])
  · rw [ite_eq_right hqd, TauCeti.kroneckerSym_eq_jacobiSym _ hc_odd]
    obtain ⟨k, rfl⟩ := hsq
    have hk0 : k ≠ 0 := fun h0 ↦ by simp [h0] at hc1
    have hqk : ¬ q ∣ k := fun h ↦ hqd (dvd_mul_of_dvd_left h k)
    have hcop_qk : q.Coprime k := hq.coprime_iff_not_dvd.mpr hqk
    have hk_odd : _root_.Odd k := by
      by_contra he
      rw [Nat.not_odd_iff_even] at he
      exact (Nat.not_even_iff_odd.mpr hc_odd) (he.mul_left k)
    have hcop_2k : Nat.Coprime 2 k := Nat.coprime_two_left.mpr hk_odd
    have hcop_8qk : Int.gcd (8 * (q : ℤ)) (k : ℤ) = 1 := by
      rw [show 8 * (q : ℤ) = ((8 * q : ℕ) : ℤ) by push_cast; ring, Int.gcd_natCast_natCast,
        show (8 : ℕ) * q = 2 ^ 3 * q by norm_num]
      exact (hcop_2k.pow_left 3).mul_left hcop_qk
    rw [jacobiSym.mul_right' _ hk0 hk0, ← sq]
    rcases jacobiSym.trichotomy (8 * (q : ℤ)) k with h0 | h1 | hm1
    · exact absurd hcop_8qk (jacobiSym.eq_zero_iff.mp h0).2
    · simp [h1]
    · simp [hm1]

private lemma sum_primeFactors_log_le {c : ℕ} (hc1 : 1 ≤ c) :
    ∑ q ∈ c.primeFactors, Real.log q ≤ Real.log ((c : ℝ) + 2) := by
  have hprod_pos : (0 : ℝ) < ((∏ q ∈ c.primeFactors, q : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos
  calc ∑ q ∈ c.primeFactors, Real.log q
      = Real.log ((∏ q ∈ c.primeFactors, q : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          exact fun q hq ↦ by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
    _ ≤ Real.log (c : ℝ) :=
        Real.log_le_log hprod_pos
          (by exact_mod_cast Nat.le_of_dvd hc1 (Nat.prod_primeFactors_dvd c))
    _ ≤ Real.log ((c : ℝ) + 2) :=
        Real.log_le_log (by exact_mod_cast hc1) (by linarith)

private lemma log_sq_le_of_pos {ε y : ℝ} (hε : 0 < ε) (hy : 1 ≤ y) :
    (Real.log y) ^ 2 ≤ (4 / ε ^ 2) * y ^ ε := by
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy
  have hle : Real.log y ≤ (2 / ε) * y ^ (ε / 2) := by
    have h1 := Real.log_le_rpow_div (by linarith : 0 ≤ y) (half_pos hε)
    linarith [show y ^ (ε / 2) / (ε / 2) = (2 / ε) * y ^ (ε / 2) by ring]
  calc (Real.log y) ^ 2
      ≤ ((2 / ε) * y ^ (ε / 2)) ^ 2 := sq_le_sq' (by linarith) hle
    _ = (4 / ε ^ 2) * (y ^ (ε / 2)) ^ 2 := by ring
    _ = (4 / ε ^ 2) * y ^ ε := by
        rw [← Real.rpow_natCast (y ^ (ε / 2)) 2, ← Real.rpow_mul (by linarith)]
        norm_num

private lemma one_le_log_add_two_div_log_three {c : ℕ} (hc1 : 1 ≤ c) :
    1 ≤ Real.log ((c : ℝ) + 2) / Real.log 3 := by
  rw [one_le_div (Real.log_pos (by norm_num))]
  have hc_ge1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
  exact Real.log_le_log (by norm_num) (by linarith)

private lemma abs_quadraticPrimeLogSum_sub_isSquare_le
    (hRH : _root_.RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ℕ), 1 ≤ c → _root_.Odd c → IsSquare c →
      ∀ (X : ℝ), 1 ≤ X → ∀ (Φ : ℝ → ℝ) (M₀ M₁ M₂ : ℝ),
        ContDiff ℝ 2 Φ → Function.support Φ ⊆ Set.Icc 1 2 →
        (∀ t ∈ Set.Icc 1 2, |Φ t| ≤ M₀ ∧ |deriv Φ t| ≤ M₁ ∧ |iteratedDeriv 2 Φ t| ≤ M₂) →
        |quadraticPrimeLogSum c Φ X - (∫ t in (1 : ℝ)..2, Φ t) * X| ≤
          C * (M₀ + M₁ + M₂) * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) := by
  obtain ⟨C_th, hC_th, hth⟩ := Chebyshev.exists_abs_theta_sub_self_le_of_riemannHypothesis
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set C_eps : ℝ := (4 * 2 ^ (1 / 2 + ε)) / ε ^ 2
  set C_sq : ℝ := (Real.log 2 + Real.log 3 + 2) / Real.log 3 + 1 + C_th * C_eps / Real.log 3
  refine ⟨C_sq, by positivity, fun c hc1 hc_odd hsq X hX Φ M₀ M₁ M₂ hΦ hsupp hbd ↦ ?_⟩
  have hX0 : 0 < X := by linarith
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hbd 1 ⟨le_rfl, by norm_num⟩).1
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hbd 1 ⟨le_rfl, by norm_num⟩).2.1
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (hbd 1 ⟨le_rfl, by norm_num⟩).2.2
  have hΦ_bd : ∀ u : ℝ, |Φ u| ≤ M₀ := fun u ↦ by
    by_cases hu : u ∈ Set.Icc (1 : ℝ) 2
    · exact (hbd u hu).1
    · rw [eq_zero_of_notMem_Icc hsupp hu, abs_zero]; exact hM₀
  have hlogc_ge1 : 1 ≤ Real.log ((c : ℝ) + 2) / Real.log 3 :=
    one_le_log_add_two_div_log_three hc1
  have hlogc_nn : 0 ≤ Real.log ((c : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) c])
  have hX_pow_ge1 : 1 ≤ X ^ (1 / 2 + ε) := Real.one_le_rpow hX (by positivity)
  have hΦ_int_bd : |∫ t in (1 : ℝ)..2, Φ t| ≤ M₀ := by
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := 2)
      (f := Φ) (C := M₀) fun t _ ↦ by rw [Real.norm_eq_abs]; exact hΦ_bd t
    rw [Real.norm_eq_abs, show |(2 : ℝ) - 1| = 1 by norm_num, mul_one] at hint
    exact hint
  rcases lt_or_ge X 2 with hX2 | hX2
  · have hfl3 : Nat.floor (2 * X) ≤ 3 :=
      Nat.lt_succ_iff.mp ((Nat.floor_lt (by linarith)).mpr (by norm_num; linarith))
    have hsum_sub : ((Finset.Icc 3 (Nat.floor (2 * X))).filter Nat.Prime) ⊆ {3} := fun q hq ↦ by
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
      exact Finset.mem_singleton.mpr (by omega)
    have hsum_bd : |quadraticPrimeLogSum c Φ X| ≤ Real.log 3 * M₀ := by
      rw [quadraticPrimeLogSum_def]
      calc |∑ q ∈ (Finset.Icc 3 (Nat.floor (2 * X))).filter Nat.Prime,
              Real.log q * (TauCeti.kroneckerSym (8 * (q : ℤ)) c : ℝ) * Φ ((q : ℝ) / X)|
          ≤ ∑ q ∈ (Finset.Icc 3 (Nat.floor (2 * X))).filter Nat.Prime,
              |Real.log q * (TauCeti.kroneckerSym (8 * (q : ℤ)) c : ℝ) * Φ ((q : ℝ) / X)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ q ∈ (Finset.Icc 3 (Nat.floor (2 * X))).filter Nat.Prime, Real.log q * M₀ := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
            have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
            rw [abs_mul, abs_mul, abs_of_nonneg hlogq]
            have hkr : |(TauCeti.kroneckerSym (8 * (q : ℤ)) c : ℝ)| ≤ 1 := by
              rcases TauCeti.kroneckerSym_trichotomy (8 * (q : ℤ)) c with h0 | h1 | hm1
              · simp [h0]
              · simp [h1]
              · rw [hm1]; norm_num
            calc Real.log q * |(TauCeti.kroneckerSym (8 * (q : ℤ)) c : ℝ)| * |Φ ((q : ℝ) / X)|
                ≤ Real.log q * 1 * M₀ := mul_le_mul (mul_le_mul_of_nonneg_left hkr hlogq)
                  (hΦ_bd _) (abs_nonneg _) (mul_nonneg hlogq zero_le_one)
              _ = Real.log q * M₀ := by ring
        _ ≤ ∑ q ∈ ({3} : Finset ℕ), Real.log q * M₀ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsum_sub fun _ _ _ ↦ by positivity
        _ = Real.log 3 * M₀ := by simp
    have hmain_bd : |(∫ t in (1 : ℝ)..2, Φ t) * X| ≤ 2 * M₀ := by
      rw [abs_mul, abs_of_pos hX0]
      nlinarith
    have htot : |quadraticPrimeLogSum c Φ X - (∫ t in (1 : ℝ)..2, Φ t) * X| ≤
        (Real.log 3 + 2) * M₀ := by
      calc |_ - _| ≤ |quadraticPrimeLogSum c Φ X| + |(∫ t in (1 : ℝ)..2, Φ t) * X| :=
            abs_sub _ _
        _ ≤ Real.log 3 * M₀ + 2 * M₀ := add_le_add hsum_bd hmain_bd
        _ = (Real.log 3 + 2) * M₀ := by ring
    have h1 : (Real.log 3 + 2) * M₀ ≤
        ((Real.log 2 + Real.log 3 + 2) / Real.log 3) * M₀ * Real.log ((c : ℝ) + 2) := by
      have hle : Real.log 3 + 2 ≤
          ((Real.log 2 + Real.log 3 + 2) / Real.log 3) * Real.log ((c : ℝ) + 2) := by
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        calc Real.log 3 + 2 ≤ Real.log 2 + Real.log 3 + 2 := by linarith
          _ ≤ (Real.log 2 + Real.log 3 + 2) * (Real.log ((c : ℝ) + 2) / Real.log 3) :=
              le_mul_of_one_le_right (by positivity) hlogc_ge1
          _ = ((Real.log 2 + Real.log 3 + 2) / Real.log 3) * Real.log ((c : ℝ) + 2) := by ring
      calc (Real.log 3 + 2) * M₀
          ≤ (((Real.log 2 + Real.log 3 + 2) / Real.log 3) * Real.log ((c : ℝ) + 2)) * M₀ :=
            mul_le_mul_of_nonneg_right hle hM₀
        _ = ((Real.log 2 + Real.log 3 + 2) / Real.log 3) * M₀ * Real.log ((c : ℝ) + 2) := by ring
    have hM_le : M₀ ≤ (M₀ + M₁ + M₂) * X ^ (1 / 2 + ε) :=
      (by linarith : M₀ ≤ M₀ + M₁ + M₂).trans
        (le_mul_of_one_le_right (by linarith) hX_pow_ge1)
    have h2 : ((Real.log 2 + Real.log 3 + 2) / Real.log 3) * M₀ * Real.log ((c : ℝ) + 2) ≤
        C_sq * (M₀ + M₁ + M₂) * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) := by
      have hC_le : (Real.log 2 + Real.log 3 + 2) / Real.log 3 ≤ C_sq := by
        dsimp only [C_sq]; linarith [show 0 ≤ 1 + C_th * C_eps / Real.log 3 by positivity]
      calc ((Real.log 2 + Real.log 3 + 2) / Real.log 3) * M₀ * Real.log ((c : ℝ) + 2)
          ≤ C_sq * ((M₀ + M₁ + M₂) * X ^ (1 / 2 + ε)) * Real.log ((c : ℝ) + 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hC_le hM_le hM₀ (by positivity)) hlogc_nn
        _ = C_sq * (M₀ + M₁ + M₂) * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) := by ring
    exact htot.trans (h1.trans h2)
  · set P3 := (Finset.Icc 3 (Nat.floor (2 * X))).filter Nat.Prime
    set P2 := (Finset.Icc 2 (Nat.floor (2 * X))).filter Nat.Prime
    have h2_mem : 2 ∈ P2 := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by norm_num; linarith)⟩, Nat.prime_two⟩
    have h2_not : 2 ∉ P3 := fun h ↦ by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1; omega
    have hP2_eq : P2 = insert 2 P3 := by
      ext p
      simp only [P2, P3, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hp2, hpfl⟩, hp_pr⟩
        rcases eq_or_ne p 2 with rfl | hpne
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨by omega, hpfl⟩, hp_pr⟩
      · rintro (rfl | ⟨⟨hp3, hpfl⟩, hp_pr⟩)
        · exact ⟨⟨le_rfl, Nat.le_floor (by norm_num; linarith)⟩, Nat.prime_two⟩
        · exact ⟨⟨by omega, hpfl⟩, hp_pr⟩
    have hsplit_kron : quadraticPrimeLogSum c Φ X =
        (∑ p ∈ P3, Real.log p * Φ ((p : ℝ) / X)) -
        ∑ p ∈ P3.filter (· ∣ c), Real.log p * Φ ((p : ℝ) / X) := by
      rw [quadraticPrimeLogSum_def]
      have hterm : ∑ p ∈ P3, Real.log p * (TauCeti.kroneckerSym (8 * (p : ℤ)) c : ℝ) *
            Φ ((p : ℝ) / X) =
          ∑ p ∈ P3, (if p ∣ c then 0 else Real.log p * Φ ((p : ℝ) / X)) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hm := Finset.mem_filter.mp hp
        rw [kroneckerSym_eight_mul_eq_ite_of_isSquare hc1 hc_odd hsq hm.2]
        split_ifs <;> simp
      rw [hterm, Finset.sum_filter (p := (· ∣ c)), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> ring
    have hdiv_bd : |∑ p ∈ P3.filter (· ∣ c), Real.log p * Φ ((p : ℝ) / X)| ≤
        M₀ * Real.log ((c : ℝ) + 2) := by
      have hsub : P3.filter (· ∣ c) ⊆ c.primeFactors := fun p hp ↦ by
        have hm := Finset.mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hm.1).2, hm.2, by omega⟩
      calc |∑ p ∈ P3.filter (· ∣ c), Real.log p * Φ ((p : ℝ) / X)|
          ≤ ∑ p ∈ P3.filter (· ∣ c), |Real.log p * Φ ((p : ℝ) / X)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ P3.filter (· ∣ c), Real.log p * M₀ := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hp_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp_pr.one_le))]
            exact mul_le_mul_of_nonneg_left (hΦ_bd _)
              (Real.log_nonneg (by exact_mod_cast hp_pr.one_le))
        _ ≤ ∑ p ∈ c.primeFactors, Real.log p * M₀ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
              mul_nonneg (Real.log_nonneg (by exact_mod_cast
                (Nat.prime_of_mem_primeFactors hp).one_le)) hM₀
        _ = (∑ p ∈ c.primeFactors, Real.log p) * M₀ := (Finset.sum_mul _ _ _).symm
        _ ≤ Real.log ((c : ℝ) + 2) * M₀ :=
            mul_le_mul_of_nonneg_right (sum_primeFactors_log_le hc1) hM₀
        _ = M₀ * Real.log ((c : ℝ) + 2) := by ring
    have hp2_bd : |Real.log 2 * Φ (2 / X)| ≤ Real.log 2 * M₀ := by
      rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by norm_num))]
      exact mul_le_mul_of_nonneg_left (hΦ_bd _) (Real.log_nonneg (by norm_num))
    let a : ℕ → ℝ := fun k ↦ if k.Prime then Real.log k else 0
    have ha_sum : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k = Chebyshev.theta t := fun t ↦ by
      rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
    let f : ℝ → ℝ := fun t ↦ Φ (t / X)
    have hf_diff : ContDiff ℝ 2 f := hΦ.comp (contDiff_id.div_const X)
    have hf_cont : Continuous f := hf_diff.continuous
    have hf'_cont : Continuous (deriv f) := hf_diff.continuous_deriv (by norm_num)
    obtain ⟨hΦ1, hΦ2, -, -⟩ := boundary_vanish_of_contDiff_two hΦ hsupp
    have hfX : f X = 0 := by simp [f, div_self hX0.ne', hΦ1]
    have hf2X : f (2 * X) = 0 := by
      simp [f, show 2 * X / X = 2 by field_simp [hX0.ne'], hΦ2]
    have hP2_eq_Ioc : ∑ p ∈ P2, Real.log p * Φ ((p : ℝ) / X) =
        ∑ k ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, f k * a k := by
      have hIoc0 : ∑ p ∈ P2, Real.log p * Φ ((p : ℝ) / X) =
          ∑ k ∈ Finset.Ioc 0 ⌊2 * X⌋₊, f k * a k := by
        have hP2_sub : P2 ⊆ Finset.Ioc 0 ⌊2 * X⌋₊ := fun p hp ↦ by
          have hm := Finset.mem_filter.mp hp
          have hI := Finset.mem_Icc.mp hm.1
          exact Finset.mem_Ioc.mpr ⟨by omega, hI.2⟩
        rw [← Finset.sum_subset hP2_sub]
        · refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp_pr := (Finset.mem_filter.mp hp).2
          simp only [a, hp_pr, ↓reduceIte, f]; ring
        · intro k hk hk_not
          simp only [P2, Finset.mem_filter, Finset.mem_Icc] at hk_not
          have hkI := Finset.mem_Ioc.mp hk
          by_cases hk_pr : k.Prime
          · exact absurd ⟨⟨hk_pr.two_le, hkI.2⟩, hk_pr⟩ hk_not
          · simp [a, hk_pr]
      have hfl_le : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
      have hIoc_union : Finset.Ioc 0 ⌊2 * X⌋₊ = Finset.Ioc 0 ⌊X⌋₊ ∪ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hIoc_disj : Disjoint (Finset.Ioc 0 ⌊X⌋₊) (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊) :=
        Finset.disjoint_left.mpr fun k h1 h2 ↦ by
          simp only [Finset.mem_Ioc] at h1 h2; omega
      have hIoc_split : ∑ k ∈ Finset.Ioc 0 ⌊2 * X⌋₊, f k * a k =
          (∑ k ∈ Finset.Ioc 0 ⌊X⌋₊, f k * a k) +
          ∑ k ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, f k * a k := by
        rw [hIoc_union, Finset.sum_union hIoc_disj]
      have hhead0 : ∑ k ∈ Finset.Ioc 0 ⌊X⌋₊, f k * a k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk_le : (k : ℝ) ≤ X :=
          (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (Nat.floor_le hX0.le)
        have hdiv_le : (k : ℝ) / X ≤ 1 := (div_le_one hX0).mpr hk_le
        rw [show f k = 0 from eq_zero_of_le_one_or_two_le hΦ hsupp (.inl hdiv_le), zero_mul]
      rw [hIoc0, hIoc_split, hhead0, zero_add]
    have hAbel : ∑ k ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, f k * a k =
        - ∫ t in Set.Ioc X (2 * X), deriv f t * Chebyshev.theta t := by
      have hraw := sum_mul_eq_sub_sub_integral_mul a (a := X) (b := 2 * X)
        hX0.le (by linarith) (fun t _ ↦ hf_diff.differentiable (by norm_num) t)
        hf'_cont.continuousOn.integrableOn_Icc
      simp_rw [ha_sum] at hraw
      rw [hf2X, hfX, zero_mul, zero_mul, sub_zero, zero_sub] at hraw
      exact hraw
    have hIBP : - ∫ t in Set.Ioc X (2 * X), deriv f t * t =
        (∫ t in (1 : ℝ)..2, Φ t) * X := by
      have hderiv_ft : ∀ t : ℝ, HasDerivAt (fun u ↦ f u * u) (deriv f t * t + f t) t := fun t ↦ by
        have hdf : HasDerivAt f (deriv f t) t :=
          (hf_diff.differentiable (by norm_num) t).hasDerivAt
        exact (hdf.mul (hasDerivAt_id' t)).congr_deriv (by ring)
      have hcont_sum : Continuous (fun t : ℝ ↦ deriv f t * t + f t) :=
        (hf'_cont.mul continuous_id').add hf_cont
      have hftc : ∫ t in X..(2 * X), (deriv f t * t + f t) =
          f (2 * X) * (2 * X) - f X * X :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv_ft t)
          (hcont_sum.intervalIntegrable X (2 * X))
      have hsum_int : ∫ t in X..(2 * X), (deriv f t * t + f t) =
          (∫ t in X..(2 * X), deriv f t * t) + ∫ t in X..(2 * X), f t :=
        intervalIntegral.integral_add
          ((hf'_cont.mul continuous_id').intervalIntegrable X (2 * X))
          (hf_cont.intervalIntegrable X (2 * X))
      rw [hf2X, hfX, zero_mul, zero_mul, sub_zero, hsum_int] at hftc
      have hcomp : ∫ t in X..(2 * X), f t = (∫ t in (1 : ℝ)..2, Φ t) * X := by
        have hc := intervalIntegral.integral_comp_div Φ hX0.ne' (a := X) (b := 2 * X)
        rw [div_self hX0.ne', show 2 * X / X = 2 by field_simp [hX0.ne'], smul_eq_mul] at hc
        linarith
      rw [← intervalIntegral.integral_of_le (by linarith : X ≤ 2 * X)]
      linarith
    have hP2_diff : (∑ p ∈ P2, Real.log p * Φ ((p : ℝ) / X)) - (∫ t in (1 : ℝ)..2, Φ t) * X =
        - ∫ t in Set.Ioc X (2 * X), deriv f t * (Chebyshev.theta t - t) := by
      rw [hP2_eq_Ioc, hAbel, ← hIBP]
      have hi1 : IntegrableOn (fun t ↦ deriv f t * Chebyshev.theta t) (Set.Ioc X (2 * X)) := by
        have h := integrableOn_mul_sum_Icc (m := 0) a hX0.le
          (hf'_cont.continuousOn.integrableOn_Icc (a := X) (b := 2 * X))
        simp_rw [ha_sum] at h
        exact h.mono_set Set.Ioc_subset_Icc_self
      have hi2 : IntegrableOn (fun t ↦ deriv f t * t) (Set.Ioc X (2 * X)) :=
        (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      have heq : (fun t ↦ deriv f t * (Chebyshev.theta t - t)) =
          fun t ↦ deriv f t * Chebyshev.theta t - deriv f t * t := by
        ext t; ring
      rw [heq, MeasureTheory.integral_sub hi1 hi2]
      ring
    have hP2_bd : |(∑ p ∈ P2, Real.log p * Φ ((p : ℝ) / X)) - (∫ t in (1 : ℝ)..2, Φ t) * X| ≤
        (C_th * C_eps) * M₁ * X ^ (1 / 2 + ε) := by
      rw [hP2_diff, abs_neg]
      have hpt : ∀ t ∈ Set.Ioc X (2 * X),
          ‖deriv f t * (Chebyshev.theta t - t)‖ ≤
            (M₁ / X) * (C_th * (2 * X) ^ (1 / 2 : ℝ) * (Real.log (2 * X)) ^ 2) := fun t ht ↦ by
        have ht_ge2 : 2 ≤ t := by linarith [ht.1]
        have ht_le : t ≤ 2 * X := ht.2
        have ht_div : t / X ∈ Set.Icc (1 : ℝ) 2 :=
          ⟨(le_div_iff₀ hX0).mpr (by linarith [ht.1]), (div_le_iff₀ hX0).mpr (by linarith [ht.2])⟩
        have hdf_bd : |deriv f t| ≤ M₁ / X := by
          rw [deriv_div_const_eq, abs_mul, abs_inv, abs_of_pos hX0, inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (hbd (t / X) ht_div).2.1 hX0.le
        have hth_bd : |Chebyshev.theta t - t| ≤
            C_th * (2 * X) ^ (1 / 2 : ℝ) * (Real.log (2 * X)) ^ 2 := by
          have h1 := hth hRH t ht_ge2
          have hpow : t ^ (1 / 2 : ℝ) ≤ (2 * X) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by linarith) ht_le (by norm_num)
          have hlog : (Real.log t) ^ 2 ≤ (Real.log (2 * X)) ^ 2 := by
            have hlt : Real.log t ≤ Real.log (2 * X) := Real.log_le_log (by linarith) ht_le
            have h0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
            exact sq_le_sq' (by linarith) hlt
          exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC_th.le) hlog
            (sq_nonneg _) (by positivity))
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hdf_bd hth_bd (abs_nonneg _) (by positivity)
      have hmeas : (MeasureTheory.volume.real (Set.Ioc X (2 * X))) = X := by
        rw [MeasureTheory.measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * X - X)]
        ring
      have hfin_vol : MeasureTheory.volume (Set.Ioc X (2 * X)) < ⊤ := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      have hint_bd := MeasureTheory.norm_setIntegral_le_of_norm_le_const hfin_vol hpt
      rw [Real.norm_eq_abs, hmeas] at hint_bd
      have hrpow_log : (2 * X) ^ (1 / 2 : ℝ) * (Real.log (2 * X)) ^ 2 ≤
          C_eps * X ^ (1 / 2 + ε) := by
        have hlsq := log_sq_le_of_pos hε (by linarith : (1 : ℝ) ≤ 2 * X)
        calc (2 * X) ^ (1 / 2 : ℝ) * (Real.log (2 * X)) ^ 2
            ≤ (2 * X) ^ (1 / 2 : ℝ) * ((4 / ε ^ 2) * (2 * X) ^ ε) :=
              mul_le_mul_of_nonneg_left hlsq (by positivity)
          _ = (4 / ε ^ 2) * ((2 * X) ^ (1 / 2 : ℝ) * (2 * X) ^ ε) := by ring
          _ = (4 / ε ^ 2) * (2 * X) ^ (1 / 2 + ε) := by
              rw [← Real.rpow_add (by linarith)]
          _ = (4 / ε ^ 2) * (2 ^ (1 / 2 + ε) * X ^ (1 / 2 + ε)) := by
              rw [Real.mul_rpow (by norm_num) hX0.le]
          _ = C_eps * X ^ (1 / 2 + ε) := by dsimp only [C_eps]; ring
      calc |∫ t in Set.Ioc X (2 * X), deriv f t * (Chebyshev.theta t - t)|
          ≤ (M₁ / X) * (C_th * (2 * X) ^ (1 / 2 : ℝ) * (Real.log (2 * X)) ^ 2) * X := hint_bd
        _ = C_th * M₁ * ((2 * X) ^ (1 / 2 : ℝ) * (Real.log (2 * X)) ^ 2) := by
            field_simp [hX0.ne']
        _ ≤ C_th * M₁ * (C_eps * X ^ (1 / 2 + ε)) :=
            mul_le_mul_of_nonneg_left hrpow_log (by positivity)
        _ = (C_th * C_eps) * M₁ * X ^ (1 / 2 + ε) := by ring
    have hP3_eq : ∑ p ∈ P3, Real.log p * Φ ((p : ℝ) / X) =
        (∑ p ∈ P2, Real.log p * Φ ((p : ℝ) / X)) - Real.log 2 * Φ (2 / X) := by
      rw [hP2_eq, Finset.sum_insert h2_not, Nat.cast_ofNat]; ring
    have hdecomp : quadraticPrimeLogSum c Φ X - (∫ t in (1 : ℝ)..2, Φ t) * X =
        ((∑ p ∈ P2, Real.log p * Φ ((p : ℝ) / X)) - (∫ t in (1 : ℝ)..2, Φ t) * X) -
          Real.log 2 * Φ (2 / X) - ∑ p ∈ P3.filter (· ∣ c), Real.log p * Φ ((p : ℝ) / X) := by
      rw [hsplit_kron, hP3_eq]; ring
    rw [hdecomp]
    have htri : |_ - _ - _| ≤
        |(∑ p ∈ P2, Real.log p * Φ ((p : ℝ) / X)) - (∫ t in (1 : ℝ)..2, Φ t) * X| +
          |Real.log 2 * Φ (2 / X)| + |∑ p ∈ P3.filter (· ∣ c), Real.log p * Φ ((p : ℝ) / X)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have h1 : (C_th * C_eps) * M₁ * X ^ (1 / 2 + ε) ≤
        (C_th * C_eps / Real.log 3) * M₁ * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) := by
      calc (C_th * C_eps) * M₁ * X ^ (1 / 2 + ε)
          ≤ ((C_th * C_eps) * M₁ * X ^ (1 / 2 + ε)) * (Real.log ((c : ℝ) + 2) / Real.log 3) :=
            le_mul_of_one_le_right (by positivity) hlogc_ge1
        _ = (C_th * C_eps / Real.log 3) * M₁ * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) := by ring
    have h2 : Real.log 2 * M₀ ≤
        ((Real.log 2 + Real.log 3 + 2) / Real.log 3) * M₀ *
          X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) := by
      have hlog2_le : Real.log 2 ≤
          ((Real.log 2 + Real.log 3 + 2) / Real.log 3) * Real.log ((c : ℝ) + 2) := by
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        calc Real.log 2 ≤ Real.log 2 + Real.log 3 + 2 := by linarith [hlog3]
          _ ≤ (Real.log 2 + Real.log 3 + 2) * (Real.log ((c : ℝ) + 2) / Real.log 3) :=
              le_mul_of_one_le_right (by positivity) hlogc_ge1
          _ = ((Real.log 2 + Real.log 3 + 2) / Real.log 3) * Real.log ((c : ℝ) + 2) := by ring
      calc Real.log 2 * M₀
          ≤ (((Real.log 2 + Real.log 3 + 2) / Real.log 3) * Real.log ((c : ℝ) + 2)) * M₀ :=
            mul_le_mul_of_nonneg_right hlog2_le hM₀
        _ ≤ (((Real.log 2 + Real.log 3 + 2) / Real.log 3) * Real.log ((c : ℝ) + 2)) * M₀ *
              X ^ (1 / 2 + ε) :=
            le_mul_of_one_le_right (by positivity) hX_pow_ge1
        _ = _ := by ring
    have h3 : M₀ * Real.log ((c : ℝ) + 2) ≤
        1 * M₀ * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) := by
      rw [one_mul]
      calc M₀ * Real.log ((c : ℝ) + 2)
          ≤ (M₀ * Real.log ((c : ℝ) + 2)) * X ^ (1 / 2 + ε) :=
            le_mul_of_one_le_right (by positivity) hX_pow_ge1
        _ = M₀ * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) := by ring
    calc |_ - _ - _|
        ≤ (C_th * C_eps) * M₁ * X ^ (1 / 2 + ε) + Real.log 2 * M₀ +
            M₀ * Real.log ((c : ℝ) + 2) :=
          htri.trans (add_le_add (add_le_add hP2_bd hp2_bd) hdiv_bd)
      _ ≤ (C_th * C_eps / Real.log 3) * M₁ * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) +
            ((Real.log 2 + Real.log 3 + 2) / Real.log 3) * M₀ * X ^ (1 / 2 + ε) *
              Real.log ((c : ℝ) + 2) +
            1 * M₀ * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) :=
          add_le_add (add_le_add h1 h2) h3
      _ ≤ (C_th * C_eps / Real.log 3) * (M₀ + M₁ + M₂) * X ^ (1 / 2 + ε) *
            Real.log ((c : ℝ) + 2) +
            ((Real.log 2 + Real.log 3 + 2) / Real.log 3) * (M₀ + M₁ + M₂) * X ^ (1 / 2 + ε) *
              Real.log ((c : ℝ) + 2) +
            1 * (M₀ + M₁ + M₂) * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) := by
          gcongr <;> linarith
      _ = C_sq * (M₀ + M₁ + M₂) * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) := by
          dsimp only [C_sq]; ring

private lemma intervalIntegral_iteratedDeriv_two_mul_max_sub_zero
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hsupp : Function.support Φ ⊆ Set.Icc 1 2)
    {X : ℝ} (hX : 0 < X) (p : ℕ) (hp : (p : ℝ) ≤ 2 * X) :
    ∫ t in X..(2 * X),
        iteratedDeriv 2 (fun u : ℝ ↦ Φ (u / X)) t * max (t - (p : ℝ)) 0 =
      Φ ((p : ℝ) / X) := by
  let f : ℝ → ℝ := fun u ↦ Φ (u / X)
  have hf_diff : ContDiff ℝ 2 f := hΦ.comp (contDiff_id.div_const X)
  have hf''_cont : Continuous (iteratedDeriv 2 f) :=
    hf_diff.continuous_iteratedDeriv 2 (by norm_num)
  obtain ⟨hΦ1, hΦ2, hdΦ1, hdΦ2⟩ := boundary_vanish_of_contDiff_two hΦ hsupp
  have hfX : f X = 0 := by simp [f, div_self hX.ne', hΦ1]
  have hf2X : f (2 * X) = 0 := by
    simp [f, show 2 * X / X = 2 by field_simp [hX.ne'], hΦ2]
  have hdfX : deriv f X = 0 := by
    rw [deriv_div_const_eq, div_self hX.ne', hdΦ1, mul_zero]
  have hdf2X : deriv f (2 * X) = 0 := by
    rw [deriv_div_const_eq, show 2 * X / X = 2 by field_simp [hX.ne'], hdΦ2, mul_zero]
  let G : ℝ → ℝ := fun t ↦ deriv f t * (t - (p : ℝ)) - f t
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (iteratedDeriv 2 f t * (t - (p : ℝ))) t := fun t ↦ by
    have h1 : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
      have hd1 := (hf_diff.differentiable_iteratedDeriv 1 (by norm_num) t).hasDerivAt
      rw [← iteratedDeriv_succ, iteratedDeriv_one] at hd1
      exact hd1
    have h2 : HasDerivAt (fun u : ℝ ↦ u - (p : ℝ)) 1 t :=
      (hasDerivAt_id' t).sub_const (p : ℝ)
    have h3 : HasDerivAt f (deriv f t) t := (hf_diff.differentiable (by norm_num) t).hasDerivAt
    exact ((h1.mul h2).sub h3).congr_deriv (by ring)
  have hG'_cont : Continuous (fun t : ℝ ↦ iteratedDeriv 2 f t * (t - (p : ℝ))) :=
    hf''_cont.mul (continuous_id'.sub continuous_const)
  have hint_G : ∀ a b : ℝ,
      ∫ t in a..b, iteratedDeriv 2 f t * (t - (p : ℝ)) = G b - G a := fun a b ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hG_deriv t)
      (hG'_cont.intervalIntegrable a b)
  rcases le_or_gt (p : ℝ) X with hpX | hXp
  · have hcongr : ∫ t in X..(2 * X), iteratedDeriv 2 f t * max (t - (p : ℝ)) 0 =
        ∫ t in X..(2 * X), iteratedDeriv 2 f t * (t - (p : ℝ)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith : X ≤ 2 * X)] at ht
      rw [max_eq_left (by linarith [ht.1])]
    have hp_div : (p : ℝ) / X ≤ 1 := (div_le_one hX).mpr hpX
    rw [hcongr, hint_G X (2 * X)]
    simp only [G, hf2X, hdf2X, hfX, hdfX, zero_mul, sub_zero]
    exact (eq_zero_of_le_one_or_two_le hΦ hsupp (.inl hp_div)).symm
  · have hcont_max : Continuous (fun t : ℝ ↦ iteratedDeriv 2 f t * max (t - (p : ℝ)) 0) :=
      hf''_cont.mul ((continuous_id.sub continuous_const).max continuous_const)
    have hsplit : ∫ t in X..(2 * X), iteratedDeriv 2 f t * max (t - (p : ℝ)) 0 =
        (∫ t in X..(p : ℝ), iteratedDeriv 2 f t * max (t - (p : ℝ)) 0) +
          ∫ t in (p : ℝ)..(2 * X), iteratedDeriv 2 f t * max (t - (p : ℝ)) 0 :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_max.intervalIntegrable _ _) (hcont_max.intervalIntegrable _ _)).symm
    have hleft0 : ∫ t in X..(p : ℝ), iteratedDeriv 2 f t * max (t - (p : ℝ)) 0 = 0 := by
      have hcongr : ∫ t in X..(p : ℝ), iteratedDeriv 2 f t * max (t - (p : ℝ)) 0 =
          ∫ _t in X..(p : ℝ), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hXp.le] at ht
        rw [max_eq_right (by linarith [ht.2]), mul_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    have hright : ∫ t in (p : ℝ)..(2 * X), iteratedDeriv 2 f t * max (t - (p : ℝ)) 0 =
        Φ ((p : ℝ) / X) := by
      have hcongr : ∫ t in (p : ℝ)..(2 * X), iteratedDeriv 2 f t * max (t - (p : ℝ)) 0 =
          ∫ t in (p : ℝ)..(2 * X), iteratedDeriv 2 f t * (t - (p : ℝ)) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hp] at ht
        rw [max_eq_left (by linarith [ht.1])]
      rw [hcongr, hint_G (p : ℝ) (2 * X)]
      simp only [G, hf2X, hdf2X, sub_self, mul_zero, zero_sub]
      simp [f]
    rw [hsplit, hleft0, zero_add, hright]

private lemma intervalIntegral_finset_sum_complex {ι : Type*} (s : Finset ι)
    (g : ι → ℝ → ℂ) {a b : ℝ} (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    ∫ t in a..b, (∑ i ∈ s, g i t) = ∑ i ∈ s, ∫ t in a..b, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hi_int : IntervalIntegrable (g i) volume a b := hg i (Finset.mem_insert_self i s)
    have hs_int : IntervalIntegrable (fun t ↦ ∑ j ∈ s, g j t) volume a b := by
      have hsub : ∀ j ∈ s, IntervalIntegrable (g j) volume a b := fun j hj ↦
        hg j (Finset.mem_insert_of_mem hj)
      clear hi_int ih hg hi
      induction s using Finset.induction_on with
      | empty => simp [intervalIntegrable_const]
      | insert j s hj ihs =>
        simp_rw [Finset.sum_insert hj]
        exact (hsub j (Finset.mem_insert_self j s)).add
          (ihs fun k hk ↦ hsub k (Finset.mem_insert_of_mem hk))
    rw [intervalIntegral.integral_add hi_int hs_int,
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

private lemma abs_quadraticPrimeLogSum_not_isSquare_le
    (hgrh : GeneralizedRiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ℕ), 1 ≤ c → _root_.Odd c → ¬ IsSquare c →
      ∀ (X : ℝ), 1 ≤ X → ∀ (Φ : ℝ → ℝ) (M₀ M₁ M₂ : ℝ),
        ContDiff ℝ 2 Φ → Function.support Φ ⊆ Set.Icc 1 2 →
        (∀ t ∈ Set.Icc 1 2, |Φ t| ≤ M₀ ∧ |deriv Φ t| ≤ M₁ ∧ |iteratedDeriv 2 Φ t| ≤ M₂) →
        |quadraticPrimeLogSum c Φ X| ≤
          C * (M₀ + M₁ + M₂) * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) := by
  obtain ⟨C_wt, hC_wt, hwt⟩ :=
    exists_norm_weightedTheta_le_of_modQuasiRiemannHypothesis (σ₀ := 1 / 2) le_rfl (by norm_num)
  refine ⟨8 * C_wt, by positivity, fun c hc1 hc_odd hnsq X hX Φ M₀ M₁ M₂ hΦ hsupp hbd ↦ ?_⟩
  have hX0 : 0 < X := by linarith
  have hc3 : 3 ≤ c := by
    by_contra! hlt
    have hc12 : c = 1 ∨ c = 2 := by omega
    rcases hc12 with rfl | rfl
    · exact hnsq IsSquare.one
    · exact (Nat.not_even_iff_odd.mpr hc_odd) even_two
  have : NeZero c := ⟨by omega⟩
  have : NeZero (2 * c) := ⟨by omega⟩
  let χ : DirichletCharacter ℂ (2 * c) := jacobiEvenChar c
  have hχ_ne : χ ≠ 1 := (jacobiEvenChar_eq_one_iff_isSquare hc_odd).not.mpr hnsq
  have hQRH : ModQuasiRiemannHypothesis (2 * c) (1 / 2) :=
    hgrh.modQuasiRiemannHypothesis (2 * c) le_rfl
  have hlog2c : 0 ≤ Real.log ((2 * c : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * c))
  have hwt_all : ∀ t : ℝ, 0 ≤ t →
      ‖weightedTheta t χ‖ ≤ C_wt * t ^ (1 / 2 : ℝ) * Real.log ((2 * c : ℕ) : ℝ) := fun t ht ↦ by
    rcases lt_or_ge t 2 with ht2 | ht2
    · rw [weightedTheta_eq_zero_of_lt_two ht2, norm_zero]
      exact mul_nonneg (mul_nonneg hC_wt.le (Real.rpow_nonneg ht _)) hlog2c
    · exact hwt (2 * c) (by omega) hQRH χ hχ_ne t ht2
  let P2 : Finset ℕ := (Finset.Iic (Nat.floor (2 * X))).filter Nat.Prime
  have hsum_eq : (quadraticPrimeLogSum c Φ X : ℂ) =
      (jacobiSym 8 c : ℂ) *
        ∑ p ∈ P2, (Φ ((p : ℝ) / X) : ℂ) * χ p * (Real.log p : ℂ) := by
    rw [quadraticPrimeLogSum_def, Complex.ofReal_sum, Finset.mul_sum]
    have hP3_sub : (Finset.Icc 3 (Nat.floor (2 * X))).filter Nat.Prime ⊆ P2 := fun p hp ↦ by
      have hm := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Finset.mem_Icc.mp hm.1).2, hm.2⟩
    rw [← Finset.sum_subset hP3_sub]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hm := Finset.mem_filter.mp hp
      have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hm.1).1
      have hp_odd : _root_.Odd p := hm.2.odd_of_ne_two (by omega)
      have hχp : χ p = (jacobiSym (p : ℤ) c : ℂ) := by
        simp [χ, jacobiEvenChar_natCast, hp_odd]
      rw [hχp, TauCeti.kroneckerSym_eq_jacobiSym _ hc_odd, jacobiSym.mul_left]
      push_cast; ring
    · intro p hp hp_not
      have hm := Finset.mem_filter.mp hp
      have hp2 : p = 2 := by
        have := hm.2.two_le
        simp only [Finset.mem_filter, Finset.mem_Icc, hm.2, and_true, not_and, not_le] at hp_not
        have hfl := Finset.mem_Iic.mp hm.1
        omega
      subst hp2
      have hχ2 : χ ((2 : ℕ) : ZMod (2 * c)) = 0 := by
        dsimp only [χ]; rw [jacobiEvenChar_natCast]; simp
      rw [hχ2, mul_zero, zero_mul, mul_zero]
  let f : ℝ → ℝ := fun u ↦ Φ (u / X)
  have hf_diff : ContDiff ℝ 2 f := hΦ.comp (contDiff_id.div_const X)
  have hf''_cont : Continuous (iteratedDeriv 2 f) :=
    hf_diff.continuous_iteratedDeriv 2 (by norm_num)
  let g : ℕ → ℝ → ℂ := fun p t ↦
    ((iteratedDeriv 2 f t * max (t - (p : ℝ)) 0 : ℝ) : ℂ) * (χ p * (Real.log p : ℂ))
  have hg_int : ∀ p ∈ P2, IntervalIntegrable (g p) volume X (2 * X) := fun p _ ↦ by
    have hcont_re : Continuous (fun t : ℝ ↦ iteratedDeriv 2 f t * max (t - (p : ℝ)) 0) :=
      hf''_cont.mul ((continuous_id.sub continuous_const).max continuous_const)
    exact ((Complex.continuous_ofReal.comp hcont_re).mul continuous_const).intervalIntegrable _ _
  have hterm_eq : ∀ p ∈ P2,
      (Φ ((p : ℝ) / X) : ℂ) * χ p * (Real.log p : ℂ) = ∫ t in X..(2 * X), g p t := fun p hp ↦ by
    have hp_le : (p : ℝ) ≤ 2 * X :=
      (Nat.cast_le.mpr (Finset.mem_Iic.mp (Finset.mem_filter.mp hp).1)).trans
        (Nat.floor_le (by linarith))
    have hint_re := intervalIntegral_iteratedDeriv_two_mul_max_sub_zero hΦ hsupp hX0 p hp_le
    have hint_c : ∫ t in X..(2 * X), ((iteratedDeriv 2 f t * max (t - (p : ℝ)) 0 : ℝ) : ℂ) =
        (Φ ((p : ℝ) / X) : ℂ) := by
      rw [intervalIntegral.integral_ofReal, hint_re]
    dsimp only [g]
    rw [intervalIntegral.integral_mul_const, hint_c]
    ring
  have hsum_int : (∑ p ∈ P2, (Φ ((p : ℝ) / X) : ℂ) * χ p * (Real.log p : ℂ)) =
      ∫ t in X..(2 * X), ∑ p ∈ P2, g p t := by
    rw [Finset.sum_congr rfl hterm_eq, ← intervalIntegral_finset_sum_complex P2 g hg_int]
  have hintegrand_eq : ∀ t ∈ Set.Icc X (2 * X),
      (∑ p ∈ P2, g p t) =
        ((iteratedDeriv 2 f t : ℝ) : ℂ) * ((t : ℂ) * weightedTheta t χ) := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have hrew : (∑ p ∈ P2, g p t) = ((iteratedDeriv 2 f t : ℝ) : ℂ) *
        ∑ p ∈ P2, ((max (t - (p : ℝ)) 0 : ℝ) : ℂ) * χ p * (Real.log p : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [g]
      push_cast; ring
    rw [hrew]; congr 1
    have hPt_sub : (Finset.Iic ⌊t⌋₊).filter Nat.Prime ⊆ P2 := fun p hp ↦ by
      have hm := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr
        ((Finset.mem_Iic.mp hm.1).trans (Nat.floor_mono ht.2)), hm.2⟩
    rw [← Finset.sum_subset hPt_sub]
    · rw [weightedTheta_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_le_t : (p : ℝ) ≤ t :=
        (Nat.cast_le.mpr (Finset.mem_Iic.mp (Finset.mem_filter.mp hp).1)).trans
          (Nat.floor_le ht_pos.le)
      have hmax : max (t - (p : ℝ)) 0 = t - (p : ℝ) := max_eq_left (by linarith)
      rw [hmax]
      have hcoeff : ((t - (p : ℝ) : ℝ) : ℂ) = (t : ℂ) * ((1 - (p : ℝ) / t : ℝ) : ℂ) := by
        push_cast; field_simp [ht_pos.ne']
      rw [hcoeff]; ring
    · intro p _ hp_not
      have hgt : t < (p : ℝ) := by
        by_contra! hle
        exact hp_not (Finset.mem_filter.mpr
          ⟨Finset.mem_Iic.mpr ((Nat.le_floor_iff ht_pos.le).mpr hle),
            (Finset.mem_filter.mp ‹_›).2⟩)
      rw [max_eq_right (by linarith), Complex.ofReal_zero, zero_mul, zero_mul]
  have hint_congr : ∫ t in X..(2 * X), (∑ p ∈ P2, g p t) =
      ∫ t in X..(2 * X), ((iteratedDeriv 2 f t : ℝ) : ℂ) * ((t : ℂ) * weightedTheta t χ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith : X ≤ 2 * X)] at ht
    exact hintegrand_eq t ht
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hbd 1 ⟨le_rfl, by norm_num⟩).1
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hbd 1 ⟨le_rfl, by norm_num⟩).2.1
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (hbd 1 ⟨le_rfl, by norm_num⟩).2.2
  have hpt_norm : ∀ t ∈ Set.uIoc X (2 * X),
      ‖((iteratedDeriv 2 f t : ℝ) : ℂ) * ((t : ℂ) * weightedTheta t χ)‖ ≤
        (M₂ / X ^ 2) * ((2 * X) * (C_wt * (2 * X) ^ (1 / 2 : ℝ) *
          Real.log ((2 * c : ℕ) : ℝ))) := fun t ht ↦ by
    rw [Set.uIoc_of_le (by linarith : X ≤ 2 * X)] at ht
    have ht_div : t / X ∈ Set.Icc (1 : ℝ) 2 :=
      ⟨(le_div_iff₀ hX0).mpr (by linarith [ht.1]), (div_le_iff₀ hX0).mpr ht.2⟩
    have hf''_bd : ‖((iteratedDeriv 2 f t : ℝ) : ℂ)‖ ≤ M₂ / X ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, iteratedDeriv_two_div_const_eq hΦ X t, abs_mul,
        abs_pow, abs_inv, abs_of_pos hX0, inv_pow, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hbd (t / X) ht_div).2.2 (sq_nonneg X)
    have ht_bd : ‖(t : ℂ)‖ ≤ 2 * X := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1])]
      exact ht.2
    have hwt_bd : ‖weightedTheta t χ‖ ≤
        C_wt * (2 * X) ^ (1 / 2 : ℝ) * Real.log ((2 * c : ℕ) : ℝ) :=
      (hwt_all t (by linarith [ht.1])).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith [ht.1]) ht.2 (by norm_num)) hC_wt.le) hlog2c)
    rw [norm_mul]
    exact mul_le_mul hf''_bd
      (by rw [norm_mul]
          exact mul_le_mul ht_bd hwt_bd (norm_nonneg (weightedTheta t χ)) (by positivity))
      (norm_nonneg ((t : ℂ) * weightedTheta t χ)) (by positivity)
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hpt_norm
  rw [show |(2 * X) - X| = X by rw [show 2 * X - X = X by ring, abs_of_pos hX0]] at hint_norm
  have hjac_bd : ‖(jacobiSym 8 c : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    rcases jacobiSym.trichotomy 8 c with h0 | h1 | hm1
    · simp [h0]
    · simp [h1]
    · rw [hm1]; norm_num
  have hsqrt2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hlog_mul : Real.log ((2 * c : ℕ) : ℝ) ≤ 2 * Real.log ((c : ℝ) + 2) := by
    have hc_r : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
    have hsq_le : ((2 * c : ℕ) : ℝ) ≤ ((c : ℝ) + 2) ^ 2 := by
      push_cast
      nlinarith
    calc Real.log ((2 * c : ℕ) : ℝ)
        ≤ Real.log (((c : ℝ) + 2) ^ 2) := Real.log_le_log (by positivity) hsq_le
      _ = 2 * Real.log ((c : ℝ) + 2) := by rw [Real.log_pow]; ring
  have hX_eps : X ^ (1 / 2 : ℝ) ≤ X ^ (1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hcalc : (M₂ / X ^ 2) * ((2 * X) * (C_wt * (2 * X) ^ (1 / 2 : ℝ) *
        Real.log ((2 * c : ℕ) : ℝ))) * X ≤
      8 * C_wt * M₂ * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) := by
    have h1 : (2 * X) ^ (1 / 2 : ℝ) ≤ 2 * X ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hX0.le]
      exact mul_le_mul_of_nonneg_right hsqrt2 (by positivity)
    have h2 : (2 * X) * (C_wt * (2 * X) ^ (1 / 2 : ℝ) * Real.log ((2 * c : ℕ) : ℝ)) ≤
        8 * C_wt * X * X ^ (1 / 2 : ℝ) * Real.log ((c : ℝ) + 2) := by
      calc (2 * X) * (C_wt * (2 * X) ^ (1 / 2 : ℝ) * Real.log ((2 * c : ℕ) : ℝ))
          ≤ (2 * X) * (C_wt * (2 * X ^ (1 / 2 : ℝ)) * (2 * Real.log ((c : ℝ) + 2))) := by
            gcongr
        _ = 8 * C_wt * X * X ^ (1 / 2 : ℝ) * Real.log ((c : ℝ) + 2) := by ring
    calc (M₂ / X ^ 2) * ((2 * X) * (C_wt * (2 * X) ^ (1 / 2 : ℝ) *
            Real.log ((2 * c : ℕ) : ℝ))) * X
        ≤ (M₂ / X ^ 2) * (8 * C_wt * X * X ^ (1 / 2 : ℝ) * Real.log ((c : ℝ) + 2)) * X := by
          gcongr
      _ = 8 * C_wt * M₂ * X ^ (1 / 2 : ℝ) * Real.log ((c : ℝ) + 2) := by
          field_simp [hX0.ne']
      _ ≤ 8 * C_wt * M₂ * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) := by
          gcongr; exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) c])
  calc |quadraticPrimeLogSum c Φ X|
      = ‖(quadraticPrimeLogSum c Φ X : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖(jacobiSym 8 c : ℂ)‖ *
          ‖∫ t in X..(2 * X), ((iteratedDeriv 2 f t : ℝ) : ℂ) * ((t : ℂ) * weightedTheta t χ)‖ := by
          rw [hsum_eq, hsum_int, hint_congr, norm_mul]
    _ ≤ 1 * ((M₂ / X ^ 2) * ((2 * X) * (C_wt * (2 * X) ^ (1 / 2 : ℝ) *
            Real.log ((2 * c : ℕ) : ℝ))) * X) :=
          mul_le_mul hjac_bd hint_norm (norm_nonneg _) zero_le_one
    _ ≤ 8 * C_wt * M₂ * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) := by
          simpa only [one_mul] using hcalc
    _ ≤ 8 * C_wt * (M₀ + M₁ + M₂) * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) := by
          gcongr
          · exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) c])
          · linarith

/-- **Smoothed prime character sum bound under GRH**: for any $\varepsilon > 0$ and any $C^2$
function $\Phi : \mathbb{R} \to \mathbb{R}$ supported in $[1, 2]$ with derivative bounds
$M_0, M_1, M_2$ on $[1, 2]$, assuming `GeneralizedRiemannHypothesis`,
$$
  \left\lvert
    \sum_{(q, 2) = 1} (\log q)\,\chi_{8q}(c)\,\Phi\!\left(\frac{q}{X}\right)
    - \mathbf{1}_{c = \square} \left(\int_1^2 \Phi(t)\,dt\right) X
  \right\rvert
  \le C(\varepsilon)\,(M_0 + M_1 + M_2)\,X^{1/2 + \varepsilon}\log(c + 2)
$$
uniformly for all odd $c \ge 1$ and $X \ge 1$. -/
theorem exists_abs_quadraticPrimeLogSum_sub_le
    (hgrh : GeneralizedRiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ℕ), 1 ≤ c → _root_.Odd c → ∀ (X : ℝ), 1 ≤ X →
      ∀ (Φ : ℝ → ℝ) (M₀ M₁ M₂ : ℝ),
        ContDiff ℝ 2 Φ →
        Function.support Φ ⊆ Set.Icc 1 2 →
        (∀ t ∈ Set.Icc 1 2, |Φ t| ≤ M₀ ∧ |deriv Φ t| ≤ M₁ ∧ |iteratedDeriv 2 Φ t| ≤ M₂) →
        |quadraticPrimeLogSum c Φ X -
          (if IsSquare c then (∫ t in (1 : ℝ)..2, Φ t) * X else 0)| ≤
          C * (M₀ + M₁ + M₂) * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) := by
  obtain ⟨C₁, hC₁, hsq_bd⟩ := abs_quadraticPrimeLogSum_sub_isSquare_le hgrh.riemannHypothesis hε
  obtain ⟨C₂, hC₂, hnsq_bd⟩ := abs_quadraticPrimeLogSum_not_isSquare_le hgrh hε
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
    fun c hc1 hc_odd X hX Φ M₀ M₁ M₂ hΦ hsupp hbd ↦ ?_⟩
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hbd 1 ⟨le_rfl, by norm_num⟩).1
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hbd 1 ⟨le_rfl, by norm_num⟩).2.1
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (hbd 1 ⟨le_rfl, by norm_num⟩).2.2
  have hnonneg : 0 ≤ (M₀ + M₁ + M₂) * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) c]))
  by_cases hsq : IsSquare c
  · rw [ite_eq_left hsq]
    have hC_le : C₁ ≤ max C₁ C₂ := le_max_left C₁ C₂
    exact (hsq_bd c hc1 hc_odd hsq X hX Φ M₀ M₁ M₂ hΦ hsupp hbd).trans
      (by gcongr; exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) c]))
  · rw [ite_eq_right hsq, sub_zero]
    have hC_le : C₂ ≤ max C₁ C₂ := le_max_right C₁ C₂
    exact (hnsq_bd c hc1 hc_odd hsq X hX Φ M₀ M₁ M₂ hΦ hsupp hbd).trans
      (by gcongr; exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) c]))

/-- Direct specialization of `exists_abs_quadraticPrimeLogSum_sub_le` to the dyadic smooth bump
`dyadicBumpIooOneTwo`. -/
theorem exists_abs_quadraticPrimeLogSum_dyadicBump_sub_le
    (hgrh : GeneralizedRiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ℕ), 1 ≤ c → _root_.Odd c → ∀ (X : ℝ), 1 ≤ X →
      |quadraticPrimeLogSum c dyadicBumpIooOneTwo X -
        (if IsSquare c then (∫ t in (1 : ℝ)..2, dyadicBumpIooOneTwo t) * X else 0)| ≤
        C * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_quadraticPrimeLogSum_sub_le hgrh hε
  have hΦ2 : ContDiff ℝ 2 (dyadicBumpIooOneTwo : ℝ → ℝ) := dyadicBumpIooOneTwo_contDiff 2
  have hcont₁ : Continuous (deriv (dyadicBumpIooOneTwo : ℝ → ℝ)) :=
    hΦ2.continuous_deriv (by norm_num)
  have hcont₂ : Continuous (iteratedDeriv 2 (dyadicBumpIooOneTwo : ℝ → ℝ)) :=
    hΦ2.continuous_iteratedDeriv 2 (by norm_num)
  obtain ⟨M₁, hM₁⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (1 : ℝ) 2)).exists_bound_of_continuousOn hcont₁.continuousOn
  obtain ⟨M₂, hM₂⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (1 : ℝ) 2)).exists_bound_of_continuousOn hcont₂.continuousOn
  let M₀ : ℝ := 1
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 1 ⟨le_rfl, by norm_num⟩)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 1 ⟨le_rfl, by norm_num⟩)
  refine ⟨C * (M₀ + M₁ + M₂), by positivity, fun c hc1 hc_odd X hX ↦ ?_⟩
  have hbd' := hbd c hc1 hc_odd X hX dyadicBumpIooOneTwo M₀ M₁ M₂ hΦ2
    support_dyadicBumpIooOneTwo_subset_Icc fun t ht ↦
      ⟨abs_dyadicBumpIooOneTwo_le_one t,
        by simpa only [Real.norm_eq_abs] using hM₁ t ht,
        by simpa only [Real.norm_eq_abs] using hM₂ t ht⟩
  linarith [show C * (M₀ + M₁ + M₂) * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) =
    (C * (M₀ + M₁ + M₂)) * X ^ (1 / 2 + ε) * Real.log ((c : ℝ) + 2) by ring]

end GRHBound

/-! ### 4. Concrete non-vacuity, exact evaluation, and cancellation witnesses -/

section Witnesses

private lemma primes_Icc_three_four :
    (Finset.Icc 3 (Nat.floor (2 * (2 : ℝ)))).filter Nat.Prime = {3} := by
  rw [show Nat.floor (2 * (2 : ℝ)) = 4 by norm_num]
  decide

/-- Concrete exact evaluation at $c = 1$ and $X = 2$: the unique active odd prime is $q = 3$,
where `dyadicBumpIooOneTwo (3 / 2) = 1` and $(24 / 1) = 1$, giving value $\log 3 > 0$. -/
theorem quadraticPrimeLogSum_dyadicBump_one_two :
    quadraticPrimeLogSum 1 dyadicBumpIooOneTwo 2 = Real.log 3 := by
  rw [quadraticPrimeLogSum_def, primes_Icc_three_four, Finset.sum_singleton]
  have hk : TauCeti.kroneckerSym (8 * ((3 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = 1 := by simp
  rw [hk, Int.cast_one, mul_one, show ((3 : ℕ) : ℝ) / 2 = 3 / 2 by norm_num,
    dyadicBumpIooOneTwo_three_halves, mul_one, Nat.cast_ofNat]

/-- Concrete exact evaluation at $c = 3$ and $X = 2$: since $3 \mid 24$, $(24 / 3) = 0$, so
`quadraticPrimeLogSum 3 dyadicBumpIooOneTwo 2 = 0`. -/
theorem quadraticPrimeLogSum_dyadicBump_three_two :
    quadraticPrimeLogSum 3 dyadicBumpIooOneTwo 2 = 0 := by
  rw [quadraticPrimeLogSum_def, primes_Icc_three_four, Finset.sum_singleton]
  have hk : TauCeti.kroneckerSym (8 * ((3 : ℕ) : ℤ)) ((3 : ℕ) : ℤ) = 0 := by
    rw [TauCeti.kroneckerSym_eq_zero_iff,
      show 8 * ((3 : ℕ) : ℤ) = ((24 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
    norm_num
  rw [hk, Int.cast_zero, mul_zero, zero_mul]

/-- Concrete negative evaluation at the odd non-square $c = 7$ and $X = 2$: $(24 / 7) = -1$, so
`quadraticPrimeLogSum 7 dyadicBumpIooOneTwo 2 = -Real.log 3 < 0`. -/
theorem quadraticPrimeLogSum_dyadicBump_seven_two :
    quadraticPrimeLogSum 7 dyadicBumpIooOneTwo 2 = -Real.log 3 := by
  rw [quadraticPrimeLogSum_def, primes_Icc_three_four, Finset.sum_singleton]
  have hk : TauCeti.kroneckerSym (8 * ((3 : ℕ) : ℤ)) ((7 : ℕ) : ℤ) = -1 := by
    rw [TauCeti.kroneckerSym_eq_jacobiSym _ ⟨3, by norm_num⟩, jacobiSym.mod_left,
      show (8 * ((3 : ℕ) : ℤ)) % ((7 : ℕ) : ℤ) = ((3 : ℕ) : ℤ) by norm_num,
      jacobiSym.quadratic_reciprocity_three_mod_four (by norm_num) (by norm_num),
      jacobiSym.mod_left, show ((7 : ℕ) : ℤ) % ((3 : ℕ) : ℤ) = 1 by norm_num,
      jacobiSym.one_left]
  rw [hk, Int.cast_neg, Int.cast_one, show ((3 : ℕ) : ℝ) / 2 = 3 / 2 by norm_num,
    dyadicBumpIooOneTwo_three_halves, Nat.cast_ofNat]
  ring

/-- Non-vacuity of the main term at $c = 1$: the asymptotic slope $\int_1^2 \Phi(t)\,dt$ for
`dyadicBumpIooOneTwo` is strictly positive (at least $1/2$). -/
theorem mainTerm_dyadicBump_one_pos :
    0 < (∫ t in (1 : ℝ)..2, dyadicBumpIooOneTwo t) :=
  integral_dyadicBumpIooOneTwo_pos

private lemma tendsto_rpow_neg_quarter_atTop' :
    Tendsto (fun X : ℝ ↦ X ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
  tendsto_rpow_neg_atTop (by norm_num)

/-- Under `GeneralizedRiemannHypothesis`, at the odd square $c = 1$ with weight
`dyadicBumpIooOneTwo`, $X^{-1}\,\sum_{(q, 2) = 1} (\log q)\,\chi_{8q}(1)\,\Phi(q / X) \to
\int_1^2 \Phi(t)\,dt > 0$ as $X \to \infty$. -/
theorem tendsto_quadraticPrimeLogSum_dyadicBump_div_one (hgrh : GeneralizedRiemannHypothesis) :
    Tendsto (fun X : ℝ ↦ quadraticPrimeLogSum 1 dyadicBumpIooOneTwo X / X)
      atTop (𝓝 (∫ t in (1 : ℝ)..2, dyadicBumpIooOneTwo t)) := by
  obtain ⟨C, _, hbd⟩ :=
    exists_abs_quadraticPrimeLogSum_dyadicBump_sub_le hgrh (ε := 1 / 4) (by norm_num)
  rw [Metric.tendsto_nhds]; intro δ hδ
  have htend : Tendsto (fun X : ℝ ↦ C * Real.log 3 * X ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_rpow_neg_quarter_atTop'.const_mul (C * Real.log 3)
  filter_upwards [eventually_ge_atTop (1 : ℝ), Metric.tendsto_nhds.mp htend δ hδ] with X hX1 hXδ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hXδ
  rw [Real.dist_eq]
  have hX0 : 0 < X := by linarith
  have h1 := hbd 1 le_rfl odd_one X hX1
  simp only [IsSquare.one, ↓reduceIte] at h1
  rw [show ((1 : ℕ) : ℝ) + 2 = 3 by norm_num] at h1
  have hsub : quadraticPrimeLogSum 1 dyadicBumpIooOneTwo X / X -
      (∫ t in (1 : ℝ)..2, dyadicBumpIooOneTwo t) =
      (quadraticPrimeLogSum 1 dyadicBumpIooOneTwo X -
        (∫ t in (1 : ℝ)..2, dyadicBumpIooOneTwo t) * X) / X := by
    field_simp [hX0.ne']
  rw [hsub, abs_div, abs_of_pos hX0]
  have hpow : X ^ (1 / 2 + (1 / 4 : ℝ)) / X = X ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_sub_one hX0.ne']; congr 1; norm_num
  calc |_| / X ≤ (C * X ^ (1 / 2 + (1 / 4 : ℝ)) * Real.log 3) / X :=
        div_le_div_of_nonneg_right h1 hX0.le
    _ = C * Real.log 3 * (X ^ (1 / 2 + (1 / 4 : ℝ)) / X) := by ring
    _ = C * Real.log 3 * X ^ (-(1 / 4 : ℝ)) := by rw [hpow]
    _ < δ := hXδ

/-- Under `GeneralizedRiemannHypothesis`, at the odd non-square $c = 3$ with weight
`dyadicBumpIooOneTwo`, square-root cancellation holds:
$X^{-1}\,\sum_{(q, 2) = 1} (\log q)\,\chi_{8q}(3)\,\Phi(q / X) \to 0$ as $X \to \infty$. -/
theorem tendsto_quadraticPrimeLogSum_dyadicBump_div_three_zero
    (hgrh : GeneralizedRiemannHypothesis) :
    Tendsto (fun X : ℝ ↦ quadraticPrimeLogSum 3 dyadicBumpIooOneTwo X / X) atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ :=
    exists_abs_quadraticPrimeLogSum_dyadicBump_sub_le hgrh (ε := 1 / 4) (by norm_num)
  have hnsq3 : ¬ IsSquare (3 : ℕ) := fun ⟨k, hk⟩ ↦ by
    rcases le_or_gt k 1 with hk1 | hk2 <;> nlinarith
  rw [Metric.tendsto_nhds]; intro δ hδ
  have htend : Tendsto (fun X : ℝ ↦ C * Real.log 5 * X ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_rpow_neg_quarter_atTop'.const_mul (C * Real.log 5)
  filter_upwards [eventually_ge_atTop (1 : ℝ), Metric.tendsto_nhds.mp htend δ hδ] with X hX1 hXδ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hXδ
  rw [Real.dist_eq, sub_zero]
  have hX0 : 0 < X := by linarith
  have h3 := hbd 3 (by norm_num) ⟨1, by norm_num⟩ X hX1
  simp only [hnsq3, ↓reduceIte, sub_zero] at h3
  rw [show ((3 : ℕ) : ℝ) + 2 = 5 by norm_num] at h3
  have hpow : X ^ (1 / 2 + (1 / 4 : ℝ)) / X = X ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_sub_one hX0.ne']; congr 1; norm_num
  rw [abs_div, abs_of_pos hX0]
  calc |_| / X ≤ (C * X ^ (1 / 2 + (1 / 4 : ℝ)) * Real.log 5) / X :=
        div_le_div_of_nonneg_right h3 hX0.le
    _ = C * Real.log 5 * (X ^ (1 / 2 + (1 / 4 : ℝ)) / X) := by ring
    _ = C * Real.log 5 * X ^ (-(1 / 4 : ℝ)) := by rw [hpow]
    _ < δ := hXδ

end Witnesses

end DirichletCharacter
